import Proofs.Gaps
open Rayo55 Rayo Rayo.Checker Rayo.Checker.Tape
universe u
namespace Rayo.Proofs

theorem Run029 {S : Type u} [Frame S] [Images S] [Unions S]
    (h : AllAvoid S exceptions) : Done S 136 158 :=
  packed_ok (d := include_str "../evidence/Run029.dict")
    (t := include_str "../evidence/Run029.idx") h (by native_decide)

end Rayo.Proofs
