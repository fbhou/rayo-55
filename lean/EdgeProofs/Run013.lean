import EdgeProofs.Gaps
open Rayo55 Rayo Rayo.Checker Rayo.Edge
universe u
namespace Rayo.BoundaryProofs

theorem Run013 {S : Type u} [Frame S] [Images S] [Unions S]
    (h : AllLarger S exceptions) : Done S 161 170 :=
  packed_ok (d := include_str "../evidence55/Run013.dict")
    (t := include_str "../evidence55/Run013.idx") h (by native_decide)

end Rayo.BoundaryProofs
