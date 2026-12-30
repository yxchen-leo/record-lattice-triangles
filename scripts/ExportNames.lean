module

import LeanExport.Basic
import LeanExport.Parse
meta import LeanExport.Basic
meta import LeanExport.Parse

/-!
# Named export using the pinned Lean exporter

This is a file-based front end to LeanExport.dumpEnv. The full list of
declaration names exceeds the Windows command-line limit. One name on
each line has the same role as an argument after the double dash in
leanexport. This process does not read the other side of the comparison.
-/

open Lean LeanExport

public def main (args : List String) : IO Unit := do
  let [mod, file] := args | throw (IO.userError "expected a module and a list of declarations")
  let names ← IO.FS.lines file
  if names.isEmpty || names.any String.isEmpty then
    throw (IO.userError "empty declaration name or list")
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := mod.toName }] {}
  dumpEnv env (some (names.toList.map String.toName))
