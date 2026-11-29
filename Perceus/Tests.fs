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
        S.Varr "f",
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

let mapFunctions: T.FunctionContext = Map.ofList [ "map", elaborate mapDefinition ]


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
        Interpreter.runWithLimit 100 (elaborate source) state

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
        Interpreter.runWithLimit 10000 target state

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
        Interpreter.runWithLimit 10000 target state

    // finding channel that is already allocated in the Heap
    let channelRef = Test.findChannel result memory.Heap

    let inputRef, memoryWithInput =
        Interpreter.run
            (T.Cons(T.Constructor "Zero", []))
            memory

    let event =     
        {Interpreter.IncomingEvent.Channel =  channelRef
         Interpreter.IncomingEvent.Value =  inputRef }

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
        Interpreter.run target state

    let channelRef = Test.findChannel delayedRef state.Heap

    let input = S.Cons(S.Constructor "Cons", [ zero; S.Cons(S.Constructor "Cons", [zero;nil])])

    let inputRef, state =
        Interpreter.run (elaborate input) state

    let event: Interpreter.IncomingEvent =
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

    let one = S.Cons(S.Constructor "Succ", [zero])

    let two = S.Cons(S.Constructor "Succ", [one])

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

    // Continue with state1, not the initial state.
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
