import EdgeProofs.Gaps
open Rayo55 Rayo Rayo.Checker Rayo.Edge
universe u
namespace Rayo.BoundaryProofs

theorem Run009 {S : Type u} [Frame S] [Images S] [Unions S]
    (h : AllLarger S exceptions) : Done S 135 141 :=
  packed_ok (d := include_str "../evidence55/Run009.dict")
    (t := include_str "../evidence55/Run009.idx") h (by native_decide)

end Rayo.BoundaryProofs
