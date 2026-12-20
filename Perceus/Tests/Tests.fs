module Tests

module S = Source
module T = Target
module H = heap
module Sig = signalStore
module R = Runtime
module Test = TestHelpers

open Elaborator

// In this file are sections:
// - setup
// - tests for elaborator
// - tests for interpreter
// - tests for Advancement
// - tests for the whole process (using Init and Runner)

// === SETUP ===
let x = S.Varr "x"
let y = S.Varr "y"
let f = S.Varr "f"

let s = S.Varr "s"

let unitValue = S.Cons(S.Constructor "Unit", [])

let emptyState: R.State = {
        Heap = H.empty;
        HeapNow = Sig.empty;
        HeapEarlier = Sig.empty;
        NextId = 0;
        Functions = Map.empty;
        }


let mapDefinition =
    let nil = S.Cons(S.Constructor "Nil", [])

    let cons head tail =
        S.Cons(S.Constructor "Cons", [ head; tail ])

    S.Lambda(
        f,
        S.Lambda(
            S.Varr "xs",
            S.Match(
                S.Varr "xs",
                [ { Pattern = S.Pattern(S.Constructor "Nil", [])
                    Body = nil }
                  { Pattern = S.Pattern(S.Constructor "Cons", [ S.Variable(S.Varr "head"); S.Variable(S.Varr "tail") ])
                    Body =
                      cons
                          (S.App(S.Var(S.Varr "f"), S.Var(S.Varr "head")))
                          (S.App(S.App(S.Function "map", S.Var(S.Varr "f")), S.Var(S.Varr "tail"))) } ]
            )
        )
    )

let mapSignalDefinition =

    S.Lambda(f,
        S.Lambda(s,
            S.SignalCons(
                S.App(S.Var f, S.Head(S.Var s)),
                S.ApplyWhenV(
                    S.Delay(S.App(S.Function "mapSig", S.Var f)),
                    S.Tail(S.Var s)))))

let mapFunctions: T.FunctionContext = Map.ofList [ "map", elaborate mapDefinition ]

let mapSignalFunctions : T.FunctionContext = Map.ofList [ "mapSig", elaborate mapSignalDefinition ]


let increment =
        S.Lambda(S.Varr "n", S.Cons(S.Constructor "Succ", [ S.Var(S.Varr "n") ]))


let zero = S.Cons(S.Constructor "Zero", [])
let nil = S.Cons(S.Constructor "Nil", [])


// === TESTS ===



// =================== Tests for elaborator ======================
//Elaborator doesnt change anything
let testVar = S.Var x

// Elaborator adds empty captures as first argument of Lambda
let testLambdaUsed = S.Lambda(x, S.Var x)

// Elaborator adds empty captures as first argument of Lambda and adds Drop since x is not used
let testLambdaUnused = S.Lambda(x, S.Lambda(y, S.Var y))

// The added captures now contain "Varr "y""
let testLambdaWithCaptures = 
    let pair = Test.Pair x y
    S.Lambda(x, pair)

// Remains unchanged
let testApp = S.App(S.Var f, S.Var x)

// Elaborates map
let testMap = mapDefinition


// =================== Tests for interpreter ======================

// applies identity function to Unit 
// checks if as a result Unit is allocated in the heap
let runIdentityFunctionTest () =
    let identity = S.Lambda(S.Varr "x", S.Var(S.Varr "x"))
    let functions: T.FunctionContext = Map.ofList [ "identity", elaborate identity ]

    let source = S.App(S.Function "identity", unitValue)

    let state: R.State = {emptyState with Functions = functions}

    let result, memory=
        Evaluator.runWithLimit 100 (elaborate source) state

    Test.expect (Test.value result memory.Heap = H.ConstructorValue(T.Constructor "Unit", [])) "Identity test failed"
    printfn "Interpreter: PASSED identity test. Applying identity function to unit results in heap: %A" memory.Heap


// Source expression for map test - applying increment to the table of 2 zeros
let mapTest =

    let cons head tail =
        S.Cons(S.Constructor "Cons", [ head; tail ])

    S.Let(S.Varr "x", cons zero (cons zero nil), S.App(S.App(S.Function "map", increment), S.Var(S.Varr "x")))


// test for the map function. Tests applying increment to the table of 2 zeros
// checks against [1, 1] and prints a resulting Heap
let runMapTest () =
    let target = elaborate mapTest

    let state: R.State = {emptyState with Functions = mapFunctions}

    let result, memory =
        Evaluator.runWithLimit 10000 target state

    let resultReference = result
    let answer = Test.readList memory.Heap resultReference

    if answer <> [ 1; 1 ] then
        failwithf "Expected [1; 1], got %A" answer


    printfn "Interpreter: PASSED map test. Mapping increment on [0,0] gave: %A" answer




// =================== Tests for advancement ======================


// an event carrying 0 produces 1 (by applying delayed increment function) 
let runApplyWhenVTest () = 

    let chanT = S.Chan "t"
    
    let source = S.ApplyWhenV(S.Delay increment, S.Wait chanT)
    
    let target = elaborate source

    let state: R.State = {emptyState with Functions = mapFunctions}

    let result, memory =
        Evaluator.runWithLimit 10000 target state

    // finding channel that is already allocated in the Heap
    let channelRef = Test.findChannel result memory.Heap

    let inputRef, memoryWithInput =
        Evaluator.run
            (T.Cons(T.Constructor "Zero", []))
            memory

    let event =     
        {Evaluator.IncomingEvent.Channel =  channelRef
         Evaluator.IncomingEvent.Value =  inputRef }

    let advancedRef, advancedState = Advancement.advance result event memoryWithInput

    Test.expect (Test.readNat advancedState.Heap advancedRef = 1) "ApplyWhenV should increment Zero"

    let answer = Test.readNat advancedState.Heap advancedRef 

    printfn "Advancement: PASSED delayed increment test. Delayed increment on 0 gave: %A" answer


// tests advancement for delayed Application of map and increment for [0;0] (the outcome should be [1,1])
let runDelayedMapTest () = 

    let source = S.ApplyWhenV(S.Delay (S.App(S.Function "map", increment)), S.Wait (S.Chan "input"))
    
    let target = elaborate source

    let state: R.State = {emptyState with Functions = mapFunctions}

    let delayedRef, state =
        Evaluator.run target state

    let channelRef = Test.findChannel delayedRef state.Heap

    let input = S.Cons(S.Constructor "Cons", [ zero; S.Cons(S.Constructor "Cons", [zero;nil])])

    let inputRef, state =
        Evaluator.run (elaborate input) state

    let event: Evaluator.IncomingEvent =
        { Channel = channelRef
          Value = inputRef }

    let resultRef, advancedState =
        Advancement.advance delayedRef event state

    let answer =
        Test.readList advancedState.Heap resultRef

    Test.expect
        (answer = [1; 1])
        "Delayed map should return [1; 1]"

    printfn "Advancement: PASSED delayed map increment test. Mapping increment on [0,0] gave: %A" answer


// =================== Tests for the whole thing ======================

let one = S.Cons(S.Constructor "Succ", [zero])

let two = S.Cons(S.Constructor "Succ", [one])

//There is a signal whose future waits for channel 'c'. The event comes on signal c carring [0,0]
let runDelayedMapTest2 () = 

    let incoming = S.Varr "incoming"
    
    let source = S.SignalCons (nil , S.ApplyWhenV(S.Delay (S.Lambda(incoming, S.SignalCons(S.App(S.App(S.Function "map", increment), S.Var incoming), S.Never))), S.Wait (S.Chan "input")))
    
    let sigRef, state = Init.initialize source mapFunctions

    let signal = Sig.lookup sigRef state.HeapNow

    let channelRef = Test.findChannel signal.Future state.Heap

    let input = S.Cons(S.Constructor "Cons", [ zero; S.Cons(S.Constructor "Cons", [zero;nil])])

    let finalState = IncomingEventRunner.processEvent channelRef input state
    
    let updatedSignal = Sig.lookup sigRef finalState.HeapNow

    let answer = Test.readList finalState.Heap updatedSignal.Current

    Test.expect
        (answer = [1; 1])
        "Delayed map should return [1; 1]"

    Test.expect
        updatedSignal.Updated
        "Expected the signal to be marked updated"
    
    Test.expect
        (List.isEmpty finalState.HeapEarlier)
        "Expected all signal updates to be finished"

    Test.printHeap finalState.Heap

    printfn "Whole System: PASSED delayed map increment test. Mapping increment on [0,0] gave: %A, the signal was updated and  heapEarlier is empty." answer


// two events arrive each update different channel, we are checking if the right values get updated
let runTwoEventsTest () =
    let incoming = S.Varr "incoming"

    // Each signal receives one number, then stops updating.
    let makeSignal channelName =
        S.SignalCons(
            zero,
            S.ApplyWhenV(
                S.Delay(
                    S.Lambda(
                        incoming,
                        S.SignalCons(S.Var incoming, S.Never)
                    )
                ),
                S.Wait(S.Chan channelName)
            )
        )

    let source =
        S.Cons(
            S.Constructor "Pair",
            [makeSignal "first"; makeSignal "second"]
        )

    let pairRef, state = Init.initialize source Map.empty

    let firstRef, secondRef =
        match (H.lookup pairRef state.Heap).Value with
        | H.ConstructorValue(
            T.Constructor "Pair",
            [first; second]
          ) ->
            first, second
        | _ ->
            failwith "Expected a pair of signals"

    // Follow a signal's future to find its input channel.
    
    let signal1 = Sig.lookup firstRef state.HeapNow
    let signal2 = Sig.lookup secondRef state.HeapNow

        

    let firstChannel = Test.findChannel signal1.Future state.Heap
    let secondChannel = Test.findChannel signal2.Future state.Heap


    // round 1

    let state1 =
        IncomingEventRunner.processEvent firstChannel one state

    let first1 = Sig.lookup firstRef state1.HeapNow
    let second1 = Sig.lookup secondRef state1.HeapNow

    Test.expect
        (first1.Updated && not second1.Updated)
        "Round 1: only the first signal should update"

    Test.expect
        (Test.readNat state1.Heap first1.Current = 1
         && Test.readNat state1.Heap second1.Current = 0)
        "Round 1: expected values 1 and 0"

    Test.expect
        (List.isEmpty state1.HeapEarlier)
        "Round 1: HeapEarlier should be empty"

    printfn "\nROUND 1: first = 1, second = 0"
    Test.printHeap state1.Heap

    // round 2

    let state2 =
        IncomingEventRunner.processEvent secondChannel two state1

    let first2 = Sig.lookup firstRef state2.HeapNow
    let second2 = Sig.lookup secondRef state2.HeapNow

    Test.expect
        (not first2.Updated && second2.Updated)
        "Round 2: only the second signal should update"

    Test.expect
        (Test.readNat state2.Heap first2.Current = 1
         && Test.readNat state2.Heap second2.Current = 2)
        "Round 2: expected values 1 and 2"

    Test.expect
        (first2.Current = first1.Current
         && first2.Future = first1.Future)
        "Round 2: the first signal's fields should stay unchanged"

    Test.expect
        (not (Map.containsKey second1.Current state2.Heap)
         && not (Map.containsKey second1.Future state2.Heap))
        "Round 2: the second signal's old fields should be released"

    Test.expect
        (List.isEmpty state2.HeapEarlier
         && List.length state2.HeapNow = 2)
        "Round 2: expected exactly the two original signals in HeapNow"

    // Pair + two signals + two Never objects
    // + two objects for 1 + three objects for 2.
    Test.expect
        (Map.count state2.Heap = 10)
        "Expected ten surviving heap objects"

    Test.expect
        (state2.Heap
         |> Map.forall (fun _ entry -> entry.RefCount = 1))
        "Expected each surviving object to have one owner"

    printfn "\nROUND 2: first = 1, second = 2"
    Test.printHeap state2.Heap

//signal constructed and then no longer used
// swithch that switches behaviour of the signal and after the switch the first one should be garbage collected

//Test:
// Create an old signal starting with 0.
// Use switch to follow it.
// Send an old-channel event carrying 1 and check that the output becomes 1.
// Trigger a replacement signal starting at 2.
// Check that the old signal is released, even though it was still waiting for input.
// Send a new-channel event carrying 3 and check that the output becomes 3.

let runSwitchTest() = 
    
    let s = S.Varr "signal"
    let s2 = S.Varr "signalDelayedReplacement"
    let result = S.Varr "result"
    let l = S.Varr "switchOneResult"
    let xs = S.Varr "switchNextSignal"
    let replacement = S.Varr "switchReplacement"
    let p = S.Varr "switchBothResults"
    let ignored = S.Varr "switchIgnoredSignal"
    let bothReplacement = S.Varr "switchBothReplacement"


    let switchDefinition = 
        
        let continuation =
            S.Lambda(result,
                S.Match(result,
                    [ { Pattern = S.Pattern(S.Constructor "Inl", [S.Variable l])
                        Body =
                            S.Match(l,
                                [ { Pattern = S.Pattern(S.Constructor "Inl", [S.Variable xs])
                                    Body =
                                        S.App(
                                            S.App(S.Function "switch", S.Var xs),
                                            S.Var s2) }
                                  { Pattern = S.Pattern(S.Constructor "Inr", [S.Variable replacement])
                                    Body = S.Var replacement } ]) }
                      { Pattern = S.Pattern(S.Constructor "Inr", [S.Variable p])
                        Body =
                            S.Match(p,
                                [ { Pattern =
                                        S.Pattern(S.Constructor "Pair",
                                            [S.Variable ignored; S.Variable bothReplacement])
                                    Body = S.Var bothReplacement } ]) } ])
                        )
        
        S.Lambda (s,
            S.Lambda(s2, 
                S.SignalCons(
                    S.Head(S.Var s),
                    S.ApplyWhenV(
                        S.Delay continuation,
                        S.Sync(S.Tail(S.Var s), S.Var s2))

                    )
                ) 
            )

    let switchFunctions = Map.ofList["switch", elaborate switchDefinition]

    let three = S.Cons(S.Constructor "Succ", [two])

    let oldChannel= S.Varr "oldChannel"
    let oldIncoming= S.Varr "oldIncoming"
    let newIncoming = S.Varr "newIncoming"
    let trigger = S.Varr "trigger"

    // When a new number arrives on old channel produce a signal whose current value is that value and future in nextFuture
    let receiveOld nextFuture = 
        S.ApplyWhenV(
            S.Delay(S.Lambda (oldIncoming, S.SignalCons(S.Var oldIncoming , nextFuture ))), 
            S.Wait (S.Var oldChannel)
        )

    // The old signal can receive two numbers.
    // We switch away after the first, while it is still waiting.
    let oldSignal = S.Let (oldChannel, S.Chan "oldChannel", S.SignalCons(zero, receiveOld (receiveOld S.Never )))

    let newSignal = 
        S.SignalCons(two, 
            S.ApplyWhenV(
                S.Delay(S.Lambda (newIncoming, S.SignalCons(S.Var newIncoming , S.Never ))), 
                S.Wait (S.Chan "newChannel")
            )
        )

    //trigger that requests the switch
    let replace = S.ApplyWhenV(
        S.Delay(S.Lambda(trigger, newSignal)), S.Wait ( S.Chan "switchChannel")
    )

    let source = S.App(S.App(S.Function "switch", oldSignal), replace)

    let outputRef, state = Init.initialize source switchFunctions

    let outputSignal =  Sig.lookup outputRef state.HeapNow

    Test.expect
        (Test.readNat state.Heap outputSignal.Current = 0)
        "Expect the output signal to be initialized to 0"

    printfn "\nInitial heap"
    Test.printHeap state.Heap

    let oldEntry =  List.find (fun (t:signalStore.SignalStoreEntry) -> t.Reference <> outputRef) state.HeapNow

    let oldChannelRef = Test.findChannel oldEntry.Future state.Heap



    // round 1 - event carrying one arrives on old channel

    let state1 =
        IncomingEventRunner.processEvent oldChannelRef one state

    let old1 = Sig.lookup oldEntry.Reference state1.HeapNow
    let output1 = Sig.lookup outputRef state1.HeapNow

    Test.expect
        (old1.Updated && output1.Updated)
        "Round 1: the old signal and output signal should update"

    Test.expect
        (Test.readNat state1.Heap old1.Current = 1 && Test.readNat state1.Heap output1.Current = 1)
        "Round 1: old signal received 1, and output signal is following"

    Test.expect
        (List.isEmpty state1.HeapEarlier)
        "Round 1: HeapEarlier should be empty"

    Test.expect
        ((H.lookup old1.Future state1.Heap).Value <> H.NeverValue)
        "The old signal should still have pending behaviour before switching"

    printfn "\nROUND 1: old signal updated to 1, output signal is following (also updates to 1)"
    Test.printHeap state1.Heap



    // round 2 - unit value arrives on the swich channel and triggers the replacement

    let switchChannelRef =
        match (H.lookup output1.Future state1.Heap).Value with
        | H.ApplyWhenVValue(_, argumentRef) ->
            match (H.lookup argumentRef state1.Heap).Value with
            | H.SyncValue(_, right) ->
                Test.findChannel right state1.Heap
            | _ ->
                failwith "Expected SyncValue"
        | _ ->
            failwith "Expected ApplyWhenVValue"

    let state2 =
        IncomingEventRunner.processEvent switchChannelRef unitValue state1

    let output2 = Sig.lookup outputRef state2.HeapNow

    Test.expect
        ( output2.Updated)
        "Round 2: output signal should update"

    Test.expect
        (Test.readNat state2.Heap output2.Current = 2)
        "Round 2: output should contain the replacement's initial value 2"

    Test.expect
        (List.isEmpty state2.HeapEarlier)
        "Round 2: HeapEarlier should be empty"

    
    Test.expect
        (not (Map.containsKey old1.Current state2.Heap)
         && not (Map.containsKey old1.Future state2.Heap))
        "Round 2: the old signal's old fields should be released"

    Test.expect
        (not (Map.containsKey oldEntry.Reference state2.Heap))
        "Round 2: old signal should be removed from the heap"

    Test.expect
        (state2.HeapNow
        |> List.forall (fun entry ->
            entry.Reference <> oldEntry.Reference))
        "Round 2: old signal should be removed from the signal store"

    printfn "\nROUND 2: output switched to 2; old signal released"
    Test.printHeap state2.Heap

    // Round 3: send 3 on the replacement's channel.
    let newChannelRef =
        Test.findChannel output2.Future state2.Heap

    let state3 =
        IncomingEventRunner.processEvent newChannelRef three state2

    let output3 =
        Sig.lookup outputRef state3.HeapNow

    Test.expect
        output3.Updated
        "Round 3: output signal should update"

    Test.expect
        (Test.readNat state3.Heap output3.Current = 3)
        "Round 3: output should follow the new signal and contain 3"

    Test.expect
        (List.isEmpty state3.HeapEarlier)
        "Round 3: HeapEarlier should be empty"

    printfn "\nROUND 3: output follows the new channel and updates to 3"
    Test.printHeap state3.Heap


//Tests mapping the increment function over a signal initially containing 0 and receiving two consecutive inputs, 2 and 5, on the same channel.    
let runMapSignalTest () =
    let channel = S.Varr "channel"
    let input = S.Varr "input"

    let receive name future =
        let n = S.Varr name

        S.ApplyWhenV(
            S.Delay(
                S.Lambda(n,
                    S.SignalCons(S.Var n, future))),
            S.Wait(S.Var channel))

    let inputSignal =
        S.Let(channel, S.Chan "input",
            S.SignalCons(
                zero,
                receive "first" (receive "second" S.Never)))

    let mapped =
        S.App(
            S.App(S.Function "mapSig", increment),
            S.Var input)

    let source =
        S.Let(input, inputSignal,
            S.Cons(
                S.Constructor "Pair",
                [S.Var input; mapped]))

    let pairRef, initial =
        Init.initialize source mapSignalFunctions

    // Obtain references to both signals.
    let inputRef, outputRef =
        match Test.value pairRef initial.Heap with
        | H.ConstructorValue(T.Constructor "Pair", [a; b]) ->
            a, b
        | _ ->
            failwith "Expected a pair of signals"

    // Find the channel on which the input signal waits.
    let channelRef =
        Test.findChannel
            (Sig.lookup inputRef initial.HeapNow).Future
            initial.Heap

    // Print the runtime state and check both signals.
    let check stage (state: R.State) expected =
        printfn "\n=== mapSig %s ===" stage

        Test.printHeap state.Heap
        Test.printSignalStore state.HeapNow

        let read r =
            Test.readNat
                state.Heap
                (Sig.lookup r state.HeapNow).Current

        let actual = read inputRef, read outputRef

        Test.expect
            (actual = expected)
            (sprintf "Expected %A, got %A" expected actual)

        Test.expect
            (List.length state.HeapNow = 2)
            "Expected only the input and mapped signals"

        printfn "mapSig (input, output) = %A" actual

    let succ n = S.Cons(S.Constructor "Succ", [n])
    let five = succ (succ (succ two))

    // Initialisation
    check "after initialisation" initial (0, 1)

    // First event
    let afterFirst =
        IncomingEventRunner.processEvent channelRef two initial

    check "after receiving 2" afterFirst (2, 3)

    // Second event
    let afterSecond =
        IncomingEventRunner.processEvent channelRef five afterFirst

    check "after receiving 5" afterSecond (5, 6)



// Tests mapping the increment function over a continuously updating signal receiving one million alternating inputs of 1 and 0 on the same channel.
let runLongMapSignalTest () =
    let d = S.Varr "d"
    let x = S.Varr "x"
    let input = S.Varr "input"

    // Continuously receive values and construct a signal.
    let mkSigDefinition =
        S.Lambda(d,
            S.ApplyWhenV(
                S.Delay(
                    S.Lambda(x,
                        S.SignalCons(S.Var x,
                            S.App(S.Function "mkSig", S.Var d)))),
                S.Var d))

    let functions =
        Map.add "mkSig" (elaborate mkSigDefinition) mapSignalFunctions

    // Initially 0, then continuously receive inputs.
    let inputSignal =
        S.SignalCons(zero,
            S.App(S.Function "mkSig", S.Wait(S.Chan "input")))

    let mapped =
        S.App(S.App(S.Function "mapSig", increment), S.Var input)

    // Return both the original and mapped signals.
    let source =
        S.Let(input, inputSignal,
            S.Cons(S.Constructor "Pair", [S.Var input; mapped]))

    let pairRef, initial = Init.initialize source functions

    let inputRef, outputRef =
        match Test.value pairRef initial.Heap with
        | H.ConstructorValue(T.Constructor "Pair", [a; b]) -> a, b
        | _ -> failwith "Expected a pair of signals"

    let channelRef =
        Test.findChannel (Sig.lookup inputRef initial.HeapNow).Future initial.Heap

    let waitRef =
        match Test.value (Sig.lookup inputRef initial.HeapNow).Future initial.Heap with
        | H.ApplyWhenVValue(_, w) -> w
        | _ -> failwith "Expected a delayed application"

    // Only print results at selected steps.
    let checkpoints = set [0; 1; 10; 1_000; 100_000; 1_000_000]

    let rec loop step (state: R.State) maximum =
        let a = Sig.lookup inputRef state.HeapNow
        let b = Sig.lookup outputRef state.HeapNow

        // Check the current values of both signals.
        let actual =
            Test.readNat state.Heap a.Current,
            Test.readNat state.Heap b.Current

        let n = step % 2

        if actual <> (n, n + 1) then
            failwithf "Step %d: unexpected values %A" step actual

        // Check the signal store.
        if state.HeapNow.Length <> 2 || not state.HeapEarlier.IsEmpty then
            failwithf "Step %d: unexpected signal store" step

        // Check the heap size (13 is when value is 0)
        let size = Map.count state.Heap

        if size <> 13 + n then
            failwithf "Step %d: unexpected heap size %d" step size

        // Check the reference counts of all heap entries.
        for KeyValue(r, entry) in state.Heap do
            let expected =
                if r = inputRef || r = a.Current || r = waitRef then
                    2
                else
                    1

            if entry.RefCount <> expected then
                failwithf "Step %d: unexpected count at %A" step r

        // Record the maximum observed heap size.
        let peak = max maximum size

        if Set.contains step checkpoints then
            printfn "Step %d | values %A | heap %d | signals %d"
                step actual size state.HeapNow.Length

        // Alternate between inputs 1 and 0.
        if step = 1_000_000 then
            printfn "Maximum heap entries after a step: %d" peak
        else
            let value = if n = 0 then one else zero

            let next =
                IncomingEventRunner.processEvent channelRef value state

            loop (step + 1) next peak

    loop 0 initial 0
    
    

