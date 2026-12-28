import Proofs.RefsA
import Proofs.RefsB
import Proofs.RefsC
import Proofs.RefsD
import Proofs.RefsE
import Proofs.RefsF
import Proofs.RefsG

open Rayo Rayo55 Rayo55.Frame Rayo.Checker
universe u
namespace Rayo.Proofs
def templates : List Ref := refsA ++ refsB ++ refsC ++ refsD ++ refsE ++ refsF ++ refsG
theorem templates_checked {S : Type u} [Frame S] [Images S] [Unions S] :
    ∀ r ∈ templates, Ref.Valid S r := by
  simp only [templates,List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨⟨refsA_checked,refsB_checked⟩,refsC_checked⟩,refsD_checked⟩,refsE_checked⟩,refsF_checked⟩,refsG_checked⟩

end Rayo.Proofs
