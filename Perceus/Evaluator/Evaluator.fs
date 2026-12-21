module Evaluator

module T = Target

module H = heap

module Sig = signalStore

module R = Runtime

exception InterpreterError of string

type IncomingEvent = {
    Channel : T.Var
    Value : T.Var
}

let defaultStepLimit = 10000


let rec newId nextId =
    T.Varr(string nextId), nextId + 1


let isReference expr =
    match expr with
    | T.Var _ -> true
    | _ -> false

let getReference expr =
    match expr with
    | T.Var ref -> ref
    | _ -> raise (InterpreterError "expected a reference")



let rec dupMany references body =
    match references with
    | [] -> body
    | x :: rest -> T.Dup(x, dupMany rest body)

let rec dropMany references body =
    match references with
    | [] -> body
    | x :: rest -> T.Drop(x, dropMany rest body)

let rec reduce expr (state: R.State) =
    match expr with
    | T.Var reference ->
        H.lookup reference state.Heap |> ignore // we just want to know if the reference is there

        expr, state
    //lamr - we are allocating the closure
    | T.Lambda(captures, param, body) ->
        let ref, nextId' = newId state.NextId
        let newHeap = H.allocate ref (H.Closure(captures, param, body)) state.Heap
        T.Var ref, { state with Heap = newHeap; NextId = nextId' }
    //conr
    | T.Cons(name, fields) ->
        if List.forall isReference fields then
            let references = List.map getReference fields
            let ref, nextId' = newId state.NextId
            let newHeap = H.allocate ref (H.ConstructorValue(name, references)) state.Heap
            T.Var ref, { state with Heap = newHeap; NextId = nextId' }
        else
            // in case there are fields that are not references - we reduce one field at a time
            let rec reduceField remaining =
                match remaining with
                | T.Var x :: rest ->
                    let rest', state' = reduceField rest
                    T.Var x :: rest', state'
                | current :: rest ->
                    let current', state' =
                        reduce current state

                    current' :: rest, state'
                | [] -> raise (InterpreterError "No constructor field to reduce.")

            let fields', state' = reduceField fields
            T.Cons(name, fields'), state'
    //bindr
    | T.Let(x, value, body) ->
        match value with
        | T.Var reference ->
            //do not change the heap, just replace stuff
            let body' = Substitution.substituteOne x reference body
            body', state
        | _ ->
            let value', state' =
                reduce value state

            T.Let(x, value', body), state'
    //appr
    | T.App(left, right) ->
        match left, right with
        | T.Var leftRef, T.Var rightRef ->
            let entry = H.lookup leftRef state.Heap

            match entry.Value with
            | H.Closure(captures, parameter, body) ->
                let body' = Substitution.substituteOne parameter rightRef body
                let expr' = dupMany captures (T.Drop(leftRef, body'))
                expr', state
            | _ -> raise (InterpreterError "Expected a closure for function application.")
        | T.Var _, _ -> //left side ready, right not yet
            let right', state' =
                reduce right state

            T.App(left, right'), state'
        | _, _ ->
            let left', state' =
                reduce left state

            T.App(left', right), state'
    //matchr
    | T.MatchExpr(x, branches) ->

        match x with
        | T.Var ref ->
            let entry = H.lookup ref state.Heap

            match entry.Value with
            | H.ConstructorValue(name, fields) ->
                let selected =
                    branches
                    |> List.tryFind (fun branch ->
                        let (T.Pattern(patternName, _)) = branch.Pattern
                        patternName = name)

                match selected with
                | None -> raise (InterpreterError "No matching pattern.")
                | Some branch ->
                    let (T.Pattern(_, binders)) = branch.Pattern

                    let bindings =
                        List.zip binders fields
                        |> List.choose (fun (binder, fieldRef) ->
                            match binder with
                            | T.Variable variable ->
                                Some(variable, fieldRef)
                            | T.Wildcard ->
                                None)

                    let replacements =
                        Map.ofList bindings
                    let body' = Substitution.substitute replacements branch.Body
                    let boundFields = List.map snd bindings
                    let expr' = dupMany boundFields (T.Drop(ref, body'))
                    expr', state
            | _ -> raise (InterpreterError "Expected a constructor value for pattern matching.")
        | _ ->
            let x', state' =
                reduce x state

            T.MatchExpr(x', branches), state'

    | T.Dup(ref, body) ->
        let heap' = H.dup ref state.Heap
        body, { state with Heap = heap' }

    | T.Drop(ref, body) ->
        let heap', outcome = H.drop ref state.Heap

        match outcome with
        | H.Decrement -> body, { state with Heap = heap' }
        | H.DropLastClosure captures -> dropMany captures body, { state with Heap = heap' }
        | H.DropLastConstructor fields -> dropMany fields body, { state with Heap = heap' }
        | H.DropLastValue chanRef -> T.Drop(chanRef, body), { state with Heap = heap' }
        | H.DropLastDelayedOperation(t, t') -> dropMany [ t; t' ] body, { state with Heap = heap' }
        | H.DropLastSignalValue ->
            let heapNow', outcome = Sig.drop ref state.HeapNow

            match outcome with
            | Sig.DropSignalStoreValue(currentRef, futureRef) ->
                let body' = dropMany [ currentRef; futureRef ] body
                body', { state with Heap = heap'; HeapNow = heapNow' }

        | H.DropLastClean -> body, { state with Heap = heap' }


    | T.Function name ->
        match Map.tryFind name state.Functions with
        | Some definition -> definition, state
        | None -> raise (InterpreterError "Unknown function looked up in FunctionContext")

    | T.Never ->
        let ref, nextId' = newId state.NextId
        let newHeap = H.allocate ref (H.NeverValue) state.Heap
        T.Var ref, { state with Heap = newHeap; NextId = nextId' }

    | T.Chan name ->
        let ref, nextId' = newId state.NextId
        let newHeap = H.allocate ref (H.ChannelValue name) state.Heap
        T.Var ref, { state with Heap = newHeap; NextId = nextId' }

    | T.Wait t ->
        match t with
        | T.Var chanRef ->
            match (H.lookup chanRef state.Heap).Value with
            | H.ChannelValue _ ->
                let ref, nextId' = newId state.NextId
                let newHeap = H.allocate ref (H.WaitingValue chanRef) state.Heap
                T.Var ref, { state with Heap = newHeap; NextId = nextId' }
            | _ -> raise (InterpreterError "Wait expects a channel")
        | _ ->
            let t', state' =
                reduce t state

            T.Wait t', state'

    | T.Delay(captures, t) ->
        let ref, nextId' = newId state.NextId
        let newHeap = H.allocate ref (H.DelayValue(captures, t)) state.Heap
        T.Var ref, { state with Heap = newHeap; NextId = nextId' }

    | T.ApplyWhenV(left, right) ->
        match left, right with
        | T.Var leftRef, T.Var rightRef ->
            let leftEntry = H.lookup leftRef state.Heap
            let rightEntry = H.lookup rightRef state.Heap
            let ref, nextId' = newId state.NextId
            let newHeap = H.allocate ref (H.ApplyWhenVValue(leftRef, rightRef)) state.Heap
            T.Var ref, { state with Heap = newHeap; NextId = nextId' }
        | T.Var _, _ -> //left side ready, right not yet
            let right', state' =
                reduce right state

            T.ApplyWhenV(left, right'), state'
        | _, _ ->
            let left', state' =
                reduce left state

            T.ApplyWhenV(left', right), state'

    | T.Sync(left, right) ->
        match left, right with
        | T.Var leftRef, T.Var rightRef ->
            let leftEntry = H.lookup leftRef state.Heap
            let rightEntry = H.lookup rightRef state.Heap
            let ref, nextId' = newId state.NextId
            let newHeap = H.allocate ref (H.SyncValue(leftRef, rightRef)) state.Heap
            T.Var ref, { state with Heap = newHeap; NextId = nextId' }

        | T.Var _, _ -> //left side ready, right not yet
            let right', state' =
                reduce right state

            T.Sync(left, right'), state'
        | _, _ ->
            let left', state' =
                reduce left state

            T.Sync(left', right), state'
    | T.ApplyLater(left, right) ->
        match left, right with
        | T.Var leftRef, T.Var rightRef ->
            let leftEntry = H.lookup leftRef state.Heap

            let rightEntry = H.lookup rightRef state.Heap

            let ref, nextId' = newId state.NextId
            let newHeap = H.allocate ref (H.DelayAppValue(leftRef, rightRef)) state.Heap
            T.Var ref, { state with Heap = newHeap; NextId = nextId' }
        | T.Var _, _ -> //left side ready, right not yet
            let right', state' =
                reduce right state

            T.ApplyLater(left, right'), state'
        | _, _ ->
            let left', state' =
                reduce left state

            T.ApplyLater(left', right), state'

    | T.SignalCons(left, right) ->
        match left, right with
        | T.Var leftRef, T.Var rightRef ->
            let rightEntry = H.lookup rightRef state.Heap
            let ref, nextId' = newId state.NextId
            let newHeapNow = Sig.allocate ref leftRef rightRef false state.HeapNow
            let newHeap = H.allocate ref H.SignalValue state.Heap
            T.Var ref, { state with Heap = newHeap; HeapNow = newHeapNow; NextId = nextId' }

        | T.Var _, _ ->
            let (right': Target.Expr), state' =
                reduce right state

            T.SignalCons(left, right'), state'
        | _, _ ->
            let left', state' =
                reduce left state

            T.SignalCons(left', right), state'

    | T.Head t ->
        match t with
        | T.Var ref ->
            match (H.lookup ref state.Heap).Value with
            | H.SignalValue ->
                let x = Sig.lookup ref state.HeapNow
                T.Dup(x.Current, T.Drop(ref, T.Var x.Current)), state
            | _ -> raise (InterpreterError "Argument for Head is supposed to have a reference to signal")
        | _ ->
            let t', state' =
                reduce t state

            T.Head t', state'

    | T.BorrowedHead ref ->
            match (H.lookup ref state.Heap).Value with
            | H.SignalValue ->
                let x = Sig.lookup ref state.HeapNow
                T.Dup(x.Current, T.Var x.Current), state
            | _ -> raise (InterpreterError "Argument for Head is supposed to have a reference to signal")

    | T.Tail t ->
        match t with
        | T.Var ref ->
            match (H.lookup ref state.Heap).Value with
            | H.SignalValue ->
                let tailRef, nextId' = newId state.NextId
                let newHeap = H.allocate tailRef (H.TailValue ref) state.Heap
                T.Var tailRef, { state with Heap = newHeap; NextId = nextId' }
            | _ -> raise (InterpreterError "Argument for Tail is supposed to have a reference to signal")
        | _ ->
            let t', state' =
                reduce t state

            T.Tail t', state'

    | T.Watch t ->
        match t with
        | T.Var ref ->
            match (H.lookup ref state.Heap).Value with
            | H.SignalValue ->
                let watchRef, nextId' = newId state.NextId
                let newHeap = H.allocate watchRef (H.WatchValue ref) state.Heap
                T.Var watchRef, { state with Heap = newHeap; NextId = nextId' }
            | _ -> raise (InterpreterError "Argument for watch is supposed to have a reference to signal")
        | _ ->
            let t', state' =
                reduce t state

            T.Watch t', state'






let rec runWithLimit stepleftlimit expr (state: R.State) =
    match expr with
    | T.Var ref ->
        H.lookup ref state.Heap |> ignore
        ref, state 
    | _ ->
        if stepleftlimit <= 0 then
            raise (InterpreterError "Step limit reached.")

        let expr', state' =
            reduce expr state
        // printfn "\nHeap: %d entries" (Map.count state.Heap) - debugging

        runWithLimit (stepleftlimit - 1) expr' state'

let run expr state = runWithLimit defaultStepLimit expr state
