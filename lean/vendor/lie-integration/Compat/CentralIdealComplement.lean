module

public import Compat.AdjointCasimir
public import TauCeti.Algebra.Lie.Quotient

public section

noncomputable section
open LieAlgebra LieModule
namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L]

theorem _root_.LieIdeal.exists_isCompl_of_le_center (I : LieIdeal K L)
    [IsKilling K (L ⧸ I)] (hI : I ≤ center K L) :
    ∃ J : LieIdeal K L, IsCompl I J := by
  classical
  let Q := L ⧸ I
  have hker : I ≤ (toEnd K L L).ker := by
    intro z hz
    rw [LieHom.mem_ker]
    ext y
    change ⁅z, y⁆ = 0
    simpa only [lie_skew, neg_zero] using
      congrArg Neg.neg ((mem_maxTrivSubmodule K L L z).mp (hI hz) y)
  let ρ : Q →ₗ⁅K⁆ Module.End K L := I.liftQ (toEnd K L L) hker
  let _ : LieRingModule Q L := LieRingModule.compLieHom L ρ
  have : LieModule K Q L := LieModule.compLieHom L ρ
  have hact (x y : L) : ⁅I.mkQ x, y⁆ = ⁅x, y⁆ := by
    simp only [ρ, LieRingModule.compLieHom_apply, LieIdeal.mkQ_apply, Module.End.lie_apply]
    rw [LieIdeal.liftQ_apply I (toEnd K L L) hker x, toEnd_apply_apply]
  let π : L →ₗ⁅K,Q⁆ Q :=
    { I.mkQ.toLinearMap with
      map_lie' := by
        intro x y
        obtain ⟨x, rfl⟩ := I.surjective_mkQ x
        rw [hact]
        exact I.mkQ.map_lie x y }
  let C : Module.End K L :=
    UniversalEnvelopingAlgebra.representation K Q L (casimirElement K Q)
  have hqC (x : L) : I.mkQ (C x) = I.mkQ x := by
    have h := map_representation_casimirElement π x
    change I.mkQ (C x) =
      UniversalEnvelopingAlgebra.representation K Q Q (casimirElement K Q) (I.mkQ x) at h
    exact h.trans (representation_casimirElement_adjoint _)
  have hactI (z : L) (hz : z ∈ I) (x : Q) : ⁅x, z⁆ = 0 := by
    obtain ⟨x, rfl⟩ := I.surjective_mkQ x
    rw [hact]
    exact (mem_maxTrivSubmodule K L L z).mp (hI hz) x
  have hCI (z : L) (hz : z ∈ I) : C z = 0 := by
    change UniversalEnvelopingAlgebra.representation K Q L (casimirElement K Q) z = 0
    rw [casimirElement_eq_sum (Module.finBasis K Q), map_sum, LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro i hi
    rw [map_mul, Module.End.mul_apply,
      UniversalEnvelopingAlgebra.representation_ι_apply,
      UniversalEnvelopingAlgebra.representation_ι_apply, hactI z hz, lie_zero]
  have hdiff (x : L) : x - C x ∈ I := by
    rw [← I.mkQ_eq_zero, map_sub, hqC, sub_self]
  have hCC (x : L) : C (C x) = C x := by
    have h := hCI (x - C x) (hdiff x)
    rw [map_sub, sub_eq_zero] at h
    exact h.symm
  let C' : L →ₗ⁅K,L⁆ L :=
    { C with
      map_lie' := by
        intro x y
        have h := representation_casimirElement_lie (K := K) (L := Q) (I.mkQ x) y
        change C ⁅I.mkQ x, y⁆ = ⁅I.mkQ x, C y⁆ at h
        rw [hact, hact] at h
        exact h }
  refine ⟨C'.range, ⟨?_, ?_⟩⟩
  · rw [disjoint_iff]
    apply le_antisymm
    · intro x hx
      obtain ⟨y, rfl⟩ := hx.2
      change C y = 0
      exact (hCC y).symm.trans (hCI (C y) hx.1)
    · exact bot_le
  · rw [codisjoint_iff]
    apply top_unique
    intro x hx
    rw [show x = (x - C x) + C x from (sub_add_cancel x (C x)).symm]
    apply add_mem
    · exact LieSubmodule.mem_sup_left (hdiff x)
    · exact LieSubmodule.mem_sup_right ⟨x, rfl⟩

end TauCeti

