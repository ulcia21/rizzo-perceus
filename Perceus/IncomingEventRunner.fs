module IncomingEventRunner


// creates the event from source language value and given channel reference 
// then runs the process of updating the whole thing
let processEvent channelRef inputValue (state: Runtime.State) = 
    let inputRef, stateWithInput = Interpreter.run (Elaborator.elaborate inputValue) state

    let event: Interpreter.IncomingEvent = 
        {
            Channel = channelRef
            Value = inputRef
        }

    Update.reactToEvent event stateWithInput
