import EdgeProofs.CasesA
import EdgeProofs.CasesB
import EdgeProofs.CasesC
import EdgeProofs.CasesD
import EdgeProofs.CasesE
import EdgeProofs.CasesF
import EdgeProofs.CasesG
import EdgeProofs.CasesH
import EdgeProofs.CasesI

open Rayo Rayo55 Rayo55.Frame Rayo.Edge
universe u
namespace Rayo.BoundaryProofs
def templates : List Example := refsA ++ refsB ++ refsC ++ refsD ++ refsE ++ refsF ++ refsG ++ refsH ++ refsI
theorem templates_checked {S : Type u} [Frame S] [Images S] [Unions S] [Boundary.Extra S] :
    Certified S templates := by
  simp only [Certified,templates,List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨refsA_checked,refsB_checked⟩,refsC_checked⟩,refsD_checked⟩,refsE_checked⟩,refsF_checked⟩,refsG_checked⟩,refsH_checked⟩,refsI_checked⟩

end Rayo.BoundaryProofs
