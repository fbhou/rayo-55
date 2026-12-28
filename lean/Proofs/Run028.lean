import Proofs.Gaps
open Rayo55 Rayo Rayo.Checker Rayo.Checker.Tape
universe u
namespace Rayo.Proofs

theorem Run028 {S : Type u} [Frame S] [Images S] [Unions S]
    (h : AllAvoid S exceptions) : Done S 114 136 :=
  packed_ok (d := include_str "../evidence/Run028.dict")
    (t := include_str "../evidence/Run028.idx") h (by native_decide)

end Rayo.Proofs
