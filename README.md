# Rizzo with Perceus-style Reference Counting

An F# interpreter combining Rizzo’s reactive semantics
with Perceus-style reference counting.


## Main files

- `Source.fs`, `Target.fs` — source and target expression representations.
- `Elaborator/Elaborator.fs` — translation with explicit `dup` and `drop`.
- `Elaborator/FreeAndBoundVars.fs` — free and bound variable analysis.
- `Evaluator/Evaluator.fs` — ordinary small-step evaluation including reference-counting operations.
- `Evaluator/Heap.fs` — runtime values and reference counts.
- `Evaluator/SignalStore.fs` — ordered signal entries.
- `Evaluator/Runtime.fs` — runtime state.
- `Evaluator/Substitution.fs` — substitution of variables with heap references.
- `Reactive/Ticking.fs` — checks whether the clocks of delayed computations tick.
- `Reactive/Advancement.fs` — advancement of delayed computations.
- `Reactive/Update.fs` — signal updates and reference counting during reactive execution.
- `Running/Init.fs` — program elaboration and initial evaluation.
- `Running/IncomingEventRunner.fs` — processing incoming events.
- `Running/Program.fs` — entry point and test execution.
- `Tests/Tests.fs` — example programs and tests.
- `Tests/TestHelpers.fs` — auxiliary functions for testing and inspecting the runtime state.

## Running

Requires the .NET 9 SDK.

From the repository root (runs tests):

    dotnet run --project Perceus/Perceus.fsproj

## Tests

The tests cover elaboration, evaluation, advancement of delayed
computations and reactive execution.

For elaboration, the source expressions and their translations
are printed for inspection. The remaining tests use assertions
to check the results of execution, including signal updates,
heap contents and reference counts.

The reactive tests include mapping a function over a signal,
processing events on different channels and switching between
signals.

The last test, `runLongMapSignalTest`, maps the increment function
over a signal receiving one million alternating inputs of 1 and 0.
It checks the current values of both signals, the sizes of the main
heap and signal store, and the reference counts of all heap entries
after initialisation and after each reactive step.

Results are printed at selected steps. This test may take some
time to complete.

## Scope and references

The implementation follows the Rizzo and Perceus papers, extending
the elaboration and evaluation rules of Perceus to cover signals
and delayed computations. It also introduces reference-counting
operations for advancement and signal updates.

Programs are constructed directly using the F# representation
of the source language. The implementation assumes well-typed
input and does not include a type checker.

Perceus optimisations such as drop specialisation, reuse analysis
and reuse specialisation are outside the scope of this project.


Relevant references:

- *Simple Modal Types for Functional Reactive Programming* —
  especially Figures 8–10.
- *Perceus: Garbage Free Reference Counting with Reuse* —
  especially Figures 7–8.
