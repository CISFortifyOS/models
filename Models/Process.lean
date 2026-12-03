module

public import Mathlib.Data.Finset.Basic

public abbrev ProcessId := Nat

public structure Process where
  pid : ProcessId
  children: Finset ProcessId
  parent : Option ProcessId
  handles : Finset ProcessId
  deriving DecidableEq
