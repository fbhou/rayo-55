import Rayo.Checker.Packed
open Rayo55 Rayo Rayo.Checker Rayo.Checker.Tape
universe u
namespace Rayo.Proofs

def exceptions : Array Block :=
  blocks (include_str "../evidence/exceptions.dat")

end Rayo.Proofs
