import EdgeProofs.Gaps
open Rayo55 Rayo Rayo.Checker Rayo.Edge
universe u
namespace Rayo.BoundaryProofs

theorem Run014 {S : Type u} [Frame S] [Images S] [Unions S]
    (h : AllLarger S exceptions) : Done S 170 184 :=
  packed_ok (d := include_str "../evidence55/Run014.dict")
    (t := include_str "../evidence55/Run014.idx") h (by native_decide)

end Rayo.BoundaryProofs
