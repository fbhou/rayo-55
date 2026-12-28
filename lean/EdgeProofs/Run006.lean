import EdgeProofs.Gaps
open Rayo55 Rayo Rayo.Checker Rayo.Edge
universe u
namespace Rayo.BoundaryProofs

theorem Run006 {S : Type u} [Frame S] [Images S] [Unions S]
    (h : AllLarger S exceptions) : Done S 111 126 :=
  packed_ok (d := include_str "../evidence55/Run006.dict")
    (t := include_str "../evidence55/Run006.idx") h (by native_decide)

end Rayo.BoundaryProofs
