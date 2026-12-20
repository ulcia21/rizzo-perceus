module FreeAndBoundVars

module S = Source

//bound variables - the variables introduced by pattern as new local bindings
// Wildcard says: There is a value in this position, but I do not want to give it a variable name.
let boundVars (S.Pattern(_, binders)) =
    binders
    |> List.choose (function
        | S.Variable x -> Some x
        | S.Wildcard -> None)
    |> Set.ofList



// finding free variables of a given expression
// x is free when there is no binder around x in the expression.
let rec freeVarsExpr expr =
    match expr with
    | S.Var x -> Set.singleton x
    | S.Lambda(x, body) -> Set.remove x (freeVarsExpr body)
    | S.Cons(_, exprl) -> exprl |> List.map freeVarsExpr |> Set.unionMany
    | S.App(e1, e2) -> Set.union (freeVarsExpr e1) (freeVarsExpr e2)
    | S.Let(x, e1, e2) -> Set.union (Set.remove x (freeVarsExpr e2)) (freeVarsExpr e1)
    | S.Match(x, branches) ->
        let branchFreeVars =
            branches
            |> List.map (fun branch -> Set.difference (freeVarsExpr branch.Body) (boundVars branch.Pattern))
            |> Set.unionMany

        Set.add x branchFreeVars
    | S.Function _ -> Set.empty
    | S.Chan _ -> Set.empty
    | S.Never -> Set.empty
    | S.Head t -> freeVarsExpr t
    | S.Tail t -> freeVarsExpr t
    | S.Wait t -> freeVarsExpr t
    | S.Watch t -> freeVarsExpr t
    | S.SignalCons(e1, e2) -> Set.union (freeVarsExpr e1) (freeVarsExpr e2)
    | S.Sync(e1, e2) -> Set.union (freeVarsExpr e1) (freeVarsExpr e2)
    | S.ApplyWhenV(e1, e2) -> Set.union (freeVarsExpr e1) (freeVarsExpr e2)
    | S.ApplyLater(e1, e2) -> Set.union (freeVarsExpr e1) (freeVarsExpr e2)
    | S.Delay t -> freeVarsExpr t

