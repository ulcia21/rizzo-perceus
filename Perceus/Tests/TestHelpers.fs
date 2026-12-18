module TestHelpers

module S = Source
module T = Target
module H = heap
module Sig = signalStore
module R = Runtime

open Elaborator

// =========== functions that are useful in Tests ============

let runElaboratorTest name expr =
    try
        let result = elaborateOpen expr
        printfn "%s:" name
        printfn "Expression before elaboration: %A" expr
        printfn "Result: %A" result
        printfn ""
    with ElaborationError msg ->
        printfn "%s FAILED: %s" name msg


let Pair x y  = S.Cons(S.Constructor "Pair", [S.Var x; S.Var y])

let value reference memory = (H.lookup reference memory).Value

let expect condition message =
    if not condition then
        failwith message


// Print heap helper
let printHeap (memory: H.Heap) =
    printfn "\nHeap: %d entries" (Map.count memory)

    for KeyValue(reference, entry) in memory do
        let (T.Varr name) = reference

        printfn "%s | count=%d | %A"
            name entry.RefCount entry.Value

    printfn "\n--- Summary: ---"

    memory
    |> Map.toList
    |> List.countBy (fun (_, entry) ->
        match entry.Value with
        | H.ConstructorValue(T.Constructor name, _) ->
            "Constructor " + name
        | H.Closure _ -> "Closure"
        | H.ChannelValue _ -> "Channel"
        | H.WaitingValue _ -> "Wait"
        | H.DelayValue _ -> "Delay"
        | H.ApplyWhenVValue _ -> "ApplyWhenV"
        | H.SyncValue _ -> "Sync"
        | H.DelayAppValue _ -> "ApplyLater"
        | H.TailValue _ -> "Tail"
        | H.WatchValue _ -> "Watch"
        | H.SignalValue -> "Signal"
        | H.NeverValue -> "Never")
    |> List.iter (fun (name, count) ->
        printfn "%s: %d" name count)

    printfn "----------------\n"

let printSignalStore (store: Sig.SignalStore) =
    printfn "\nSignal store: %d entries" (List.length store)

    for entry in store do
        let (T.Varr reference) = entry.Reference
        let (T.Varr current) = entry.Current
        let (T.Varr future) = entry.Future

        printfn "%s | Current = %s | Future = %s | Updated = %b"
            reference current future entry.Updated

// Read natural numbers and lists from the resulting heap.
let rec readNat memory reference =
    match value reference memory with
    | H.ConstructorValue(T.Constructor "Zero", []) -> 0
    | H.ConstructorValue(T.Constructor "Succ", [ n ]) -> 1 + readNat memory n
    | _ -> failwith "Expected a natural number."

let rec readList memory reference =
    match value reference memory with
    | H.ConstructorValue(T.Constructor "Nil", []) -> []
    | H.ConstructorValue(T.Constructor "Cons", [ head; tail ]) -> readNat memory head :: readList memory tail
    | _ -> failwith "Expected a list."


let findChannel ref heap = 
    match (H.lookup ref heap).Value with
        | H.ApplyWhenVValue(_, argumentRef) ->
            match (H.lookup argumentRef heap).Value with
            | H.WaitingValue channelRef -> channelRef
            | _ -> failwith "Expected a waiting argument"
        | _ -> failwith "Expected ApplyWhenVValue"