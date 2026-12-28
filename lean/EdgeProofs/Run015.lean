import EdgeProofs.Gaps
open Rayo55 Rayo Rayo.Checker Rayo.Edge
universe u
namespace Rayo.BoundaryProofs

theorem Run015 {S : Type u} [Frame S] [Images S] [Unions S]
    (h : AllLarger S exceptions) : Done S 184 206 :=
  packed_ok (d := include_str "../evidence55/Run015.dict")
    (t := include_str "../evidence55/Run015.idx") h (by native_decide)

end Rayo.BoundaryProofs
