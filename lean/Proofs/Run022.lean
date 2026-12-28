import Proofs.Gaps
open Rayo55 Rayo Rayo.Checker Rayo.Checker.Tape
universe u
namespace Rayo.Proofs

theorem Run022 {S : Type u} [Frame S] [Images S] [Unions S]
    (h : AllAvoid S exceptions) : Done S 86 91 :=
  packed_ok (d := include_str "../evidence/Run022.dict")
    (t := include_str "../evidence/Run022.idx") h (by native_decide)

end Rayo.Proofs
