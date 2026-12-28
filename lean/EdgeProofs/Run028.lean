import EdgeProofs.Gaps
open Rayo55 Rayo Rayo.Checker Rayo.Edge
universe u
namespace Rayo.BoundaryProofs

theorem Run028 {S : Type u} [Frame S] [Images S] [Unions S]
    (h : AllLarger S exceptions) : Done S 330 350 :=
  packed_ok (d := include_str "../evidence55/Run028.dict")
    (t := include_str "../evidence55/Run028.idx") h (by native_decide)

end Rayo.BoundaryProofs
