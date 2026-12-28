import Proofs.Gaps
open Rayo55 Rayo Rayo.Checker Rayo.Checker.Tape
universe u
namespace Rayo.Proofs

theorem Run023 {S : Type u} [Frame S] [Images S] [Unions S]
    (h : AllAvoid S exceptions) : Done S 91 93 :=
  packed_ok (d := include_str "../evidence/Run023.dict")
    (t := include_str "../evidence/Run023.idx") h (by native_decide)

end Rayo.Proofs
