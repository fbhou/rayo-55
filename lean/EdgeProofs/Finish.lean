import EdgeProofs.Coverage
import EdgeProofs.Templates
import EdgeProofs.Standards
import Proofs.Result

/-! Exact value at 55, using the independent lower-bound computation for
smaller budgets and the separate list with total weight exactly 58. -/
namespace Rayo.BoundaryProofs
open Rayo55 Rayo55.Frame Rayo.Checker
universe u

def solutions : String := include_str "../evidence55/solutions.dat"

def family : List Edge.Example :=
  templates ++ Proofs.templates.map Edge.Example.ofRef

variable (S : Type u) [Frame S] [Images S] [Unions S] [Boundary.Extra S]

theorem family_ok : Edge.Certified S family :=
  Edge.combine_families templates_checked Proofs.templates_checked

theorem exceptions_checked : Edge.AllLarger S exceptions :=
  Edge.finish_ok (s := solutions) standards_ok (family_ok S) (by native_decide)

theorem exact_value : rayo S 55 = 3 :=
  Edge.combine ((Proofs.enumeration (Proofs.exceptions_checked S)).all Proofs.covered_count)
    (tested_of_exceptions (exceptions_checked S))

end Rayo.BoundaryProofs

namespace Rayo
open Rayo55
universe u
noncomputable instance Iterative.extra : Boundary.Extra Iterative.V.{u} where
  join := Unions.join
  power := Iterative.power
  images := image sing
  remove x y := Examples.select x (fun t => ¬Frame.mem t y)
  join_iff _ _ := Unions.spec _ _
  pow_iff _ _ := Iterative.pow_iff _ _
  images_iff _ _ := in_image
  remove_iff _ _ _ := Examples.sel

theorem global_value : rayo Iterative.V.{u} 55 = 3 :=
  BoundaryProofs.exact_value _

end Rayo
