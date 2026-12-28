import EdgeProofs.Gaps
open Rayo55 Rayo Rayo.Checker Rayo.Edge
universe u
namespace Rayo.BoundaryProofs

theorem Run000 {S : Type u} [Frame S] [Images S] [Unions S]
    (h : AllLarger S exceptions) : Done S 0 22 :=
  packed_ok (d := include_str "../evidence55/Run000.dict")
    (t := include_str "../evidence55/Run000.idx") h (by native_decide)

end Rayo.BoundaryProofs
