import Rayo.Edge.Survey
open Rayo55 Rayo Rayo.Checker Rayo.Edge
universe u
namespace Rayo.BoundaryProofs

def exceptions : Array Block :=
  Tape.blocks (include_str "../evidence55/exceptions.dat")

end Rayo.BoundaryProofs
