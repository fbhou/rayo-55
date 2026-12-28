import Rayo.Edge.Dump
def main (args : List String) : IO Unit := do
  match args with
  | [dir, i, total] => Rayo.Edge.dump dir i.toNat! total.toNat!
  | _ => throw (IO.userError "expected output-directory part-index part-count")
