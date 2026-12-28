import Proofs.Gaps
open Rayo55 Rayo Rayo.Checker Rayo.Checker.Tape
universe u
namespace Rayo.Proofs

theorem Run003 {S : Type u} [Frame S] [Images S] [Unions S]
    (h : AllAvoid S exceptions) : Done S 28 31 :=
  packed_ok (d := include_str "../evidence/Run003.dict")
    (t := include_str "../evidence/Run003.idx") h (by native_decide)

end Rayo.Proofs
