import EdgeProofs.Gaps
open Rayo55 Rayo Rayo.Checker Rayo.Edge
universe u
namespace Rayo.BoundaryProofs

theorem Run021 {S : Type u} [Frame S] [Images S] [Unions S]
    (h : AllLarger S exceptions) : Done S 251 262 :=
  packed_ok (d := include_str "../evidence55/Run021.dict")
    (t := include_str "../evidence55/Run021.idx") h (by native_decide)

end Rayo.BoundaryProofs
