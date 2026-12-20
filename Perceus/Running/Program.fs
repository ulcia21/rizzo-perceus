// For more information see https://aka.ms/fsharp-console-apps
module Perceus
module Test = TestHelpers

Test.runElaboratorTest "Elaborator: variable" Tests.testVar

Test.runElaboratorTest "Elaborator: lambda used" Tests.testLambdaUsed
// Expected: Lambda ([],Varr "x", Var (Varr "x"))

Test.runElaboratorTest "Elaborator: lambda unused" Tests.testLambdaUnused
// Expected: Lambda ([],Varr "x", Drop (Varr "x", Lambda (Varr "y", Var (Varr "y"))))

Test.runElaboratorTest "Elaborator: application" Tests.testApp
// Expected: App (Var (Varr "f"), Var (Varr "x"))

Test.runElaboratorTest "Elaborator: testLambdaWithCaptures" Tests.testLambdaWithCaptures

Test.runElaboratorTest "Elaborator: map" Tests.testMap

Test.runElaboratorTest "Elaborator: mapSig" Tests.mapSignalDefinition

Tests.runIdentityFunctionTest ()

Tests.runMapTest ()

Tests.runApplyWhenVTest()

Tests.runDelayedMapTest()


Tests.runDelayedMapTest2()

Tests.runTwoEventsTest()

Tests.runSwitchTest()


Tests.runMapSignalTest()

Tests.runLongMapSignalTest()