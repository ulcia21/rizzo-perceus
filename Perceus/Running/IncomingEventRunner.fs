module IncomingEventRunner


// creates the event from source language value and given channel reference 
// then runs the process of updating the whole thing
let processEvent channelRef inputValue (state: Runtime.State) = 
    let inputRef, stateWithInput = Evaluator.run (Elaborator.elaborate inputValue) state

    let event: Evaluator.IncomingEvent = 
        {
            Channel = channelRef
            Value = inputRef
        }

    Update.reactToEvent event stateWithInput
