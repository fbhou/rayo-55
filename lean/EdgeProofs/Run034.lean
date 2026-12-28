import EdgeProofs.Gaps
open Rayo55 Rayo Rayo.Checker Rayo.Edge
universe u
namespace Rayo.BoundaryProofs

theorem Run034 {S : Type u} [Frame S] [Images S] [Unions S]
    (h : AllLarger S exceptions) : Done S 448 465 :=
  packed_ok (d := include_str "../evidence55/Run034.dict")
    (t := include_str "../evidence55/Run034.idx") h (by native_decide)

end Rayo.BoundaryProofs
