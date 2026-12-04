theory Client_Imperative
  imports
    "HOL-Imperative_HOL.Ref"
    "HOL-Library.Code_Target_Nat"
begin


section ‹Message type›

datatype exec_msg =
    Counter nat
  | Ping
  | Pong
  | Stop


section ‹Imperative client state›

type_synonym client_state =
  "nat ref × bool ref"


section ‹Initial state›

definition initial_client :: "client_state Heap" where
  "initial_client = do {
      counter ← ref 0;
      active ← ref False;
      return (counter, active)
   }"


section ‹Client transition›

fun client_step ::
    "client_state ⇒ exec_msg ⇒ unit Heap"
where

  "client_step (counter, active) (Counter n) =
      Ref.update counter n"

| "client_step (counter, active) Ping =
      Ref.update active True"

| "client_step (counter, active) Pong =
      Ref.update active False"

| "client_step (counter, active) Stop =
      return ()"


section ‹Observation functions›

definition client_counter ::
    "client_state ⇒ nat Heap"
where
  "client_counter (counter, active) =
      Ref.lookup counter"


definition client_active ::
    "client_state ⇒ bool Heap"
where
  "client_active (counter, active) =
      Ref.lookup active"


section ‹Code export›

export_code
    initial_client
    client_step
    client_counter
    client_active
    Counter
    Ping
    Pong
    Stop
  in Haskell
  module_name ClientAutomaton
  file "ClientAutomaton"

end