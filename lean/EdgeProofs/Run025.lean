import EdgeProofs.Gaps
open Rayo55 Rayo Rayo.Checker Rayo.Edge
universe u
namespace Rayo.BoundaryProofs

theorem Run025 {S : Type u} [Frame S] [Images S] [Unions S]
    (h : AllLarger S exceptions) : Done S 288 299 :=
  packed_ok (d := include_str "../evidence55/Run025.dict")
    (t := include_str "../evidence55/Run025.idx") h (by native_decide)

end Rayo.BoundaryProofs
