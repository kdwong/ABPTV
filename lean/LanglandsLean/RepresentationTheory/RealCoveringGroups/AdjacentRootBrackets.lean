import LanglandsLean.RepresentationTheory.RealCoveringGroups.DerivedCartanRootComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCartanWeights
import Mathlib.Algebra.Lie.Weights.RootSystem

/-!
# Adjacent root brackets in the original reductive Lie algebra

The root-string calculation is made in the actual derived ideal. Restriction
to its Cartan and the original inclusion then preserve the full ambient root
spaces and their brackets, allowing a nonzero ambient center.
-/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

set_option maxHeartbeats 1800000

private theorem exists_lie_ne_zero_of_rootSpace_add_ne_bot
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (α β : Weight ℝ a L) (hα : α.IsNonZero)
    (hadd : rootSpace a ((α : a → ℝ) + (β : a → ℝ)) ≠ ⊥) :
    ∃ x ∈ rootSpace a (α : a → ℝ), ∃ y ∈ rootSpace a (β : a → ℝ), ⁅x, y⁆ ≠ 0 := by
  classical
  let p := chainTopCoeff α β
  have hp : p ≠ 0 := by
    intro hp
    have h := genWeightSpace_chainTopCoeff_add_one_nsmul_add α β hα
    change genWeightSpace L ((p + 1) • (α : a → ℝ) + (β : a → ℝ)) = ⊥ at h
    apply hadd
    simpa only [hp, zero_add, one_nsmul] using h
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp
  obtain ⟨v, hv, hv0⟩ := (chainTop α β).exists_ne_zero
  obtain ⟨h, e, f, ht, he, hf⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
  obtain rfl := ht.h_eq_coroot hα he hf
  have prim : ht.HasPrimitiveVectorWith v (IsKilling.chainLength α β : ℝ) :=
    have hv' := lie_mem_genWeightSpace_of_mem_genWeightSpace he hv
    ⟨hv0, (IsKilling.chainLength_smul α β hv).symm, by
      rwa [genWeightSpace_add_chainTop α β hα] at hv'⟩
  let y := (toEnd ℝ L L f ^ p) v
  have hy : y ∈ rootSpace a (β : a → ℝ) := by
    have hym := toEnd_pow_apply_mem hf hv p
    have heq : p • (-(α : a → ℝ)) + (chainTop α β : a → ℝ) = (β : a → ℝ) := by
      rw [coe_chainTop', smul_neg]
      change -(p • (α : a → ℝ)) + (p • (α : a → ℝ) + (β : a → ℝ)) = (β : a → ℝ)
      abel
    simpa only [heq] using hym
  have hlen : p ≤ IsKilling.chainLength α β := IsKilling.chainTopCoeff_le_chainLength α β
  have hnon : ⁅e, y⁆ ≠ 0 := by
    have hreal : (k : ℝ) < (IsKilling.chainLength α β : ℝ) := by
      exact_mod_cast (show k < IsKilling.chainLength α β by omega)
    have hcoeff : ((k + 1 : ℝ) * ((IsKilling.chainLength α β : ℝ) - k)) ≠ 0 :=
      mul_ne_zero (by positivity) (ne_of_gt (sub_pos.mpr hreal))
    have hvec := prim.pow_toEnd_f_ne_zero_of_eq_nat rfl
      (show k ≤ IsKilling.chainLength α β by omega)
    change ⁅e, (toEnd ℝ L L f ^ p) v⁆ ≠ 0
    rw [hk, prim.lie_e_pow_succ_toEnd_f]
    exact smul_ne_zero hcoeff hvec
  exact ⟨e, he, y, hy, hnon⟩

/-- If the sum of two original roots is an original root, their root spaces
contain vectors with nonzero bracket. The ambient solvable radical may be
nonzero, provided it is central.

Blueprint: unitary_shimura.borel_cartan_comparison
-/
theorem exists_rootSpace_lie_ne_zero_of_add
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [HasCentralRadical ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (α β γ : a.root)
    (hadd : (α.1 : a → ℝ) + (β.1 : a → ℝ) = (γ.1 : a → ℝ)) :
    ∃ x ∈ rootSpace a (α.1 : a → ℝ), ∃ y ∈ rootSpace a (β.1 : a → ℝ),
      ⁅x, y⁆ ≠ 0 := by
  classical
  let D := derivedSeries ℝ L 1
  let b := a.comap D.incl
  let : b.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries a
  let : IsTriangularizable ℝ b D := Langlands.RootData.isTriangularizable_comap_ideal a D
  let : IsKilling ℝ D := isKilling_derivedSeries
  have hD : (center ℝ L).toSubmodule ⊔ D.toSubmodule = ⊤ :=
    center_sup_derived_toSubmodule
  obtain ⟨q, hq⟩ := exists_rootEquiv_derivedCartan a
  have hres : ((q α).1 : b → ℝ) + ((q β).1 : b → ℝ) = ((q γ).1 : b → ℝ) := by
    funext h
    change (q α).1 h + (q β).1 h = (q γ).1 h
    rw [hq α h, hq β h, hq γ h]
    exact congrFun hadd ⟨h.1.1, h.2⟩
  have haddD : rootSpace b (((q α).1 : b → ℝ) + ((q β).1 : b → ℝ)) ≠ ⊥ := by
    rw [hres]
    exact (q γ).1.genWeightSpace_ne_bot
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_lie_ne_zero_of_rootSpace_add_ne_bot b
    (q α).1 (q β).1 (b.isNonZero_coe_root (q α)) haddD
  have hlift (δ : a.root) (z : D) (hz : z ∈ rootSpace b ((q δ).1 : b → ℝ)) :
      (z : L) ∈ rootSpace a (δ.1 : a → ℝ) := by
    have hzW : z ∈ weightSpace D (fun h : b ↦ δ.1 ⟨h.1.1, h.2⟩) := by
      apply (mem_weightSpace (M := D) _ _).mpr
      intro h
      have he := IsKilling.lie_eq_smul_of_mem_rootSpace hz h
      change ⁅(h : D), z⁆ = (q δ).1 h • z at he
      rw [hq δ h] at he
      exact he
    have hχ : ∀ z : a, (z : L) ∈ center ℝ L → (δ.1 : a →ₗ[ℝ] ℝ) z = 0 :=
      fun z hz ↦ root_apply_center_eq_zero a δ z hz
    have hzL := (Langlands.RootData.mem_weightSpace_comap_ideal_iff a D hD
      (δ.1 : a →ₗ[ℝ] ℝ) hχ z).mp hzW
    exact weightSpace_le_genWeightSpace (M := L) (δ.1 : a → ℝ) hzL
  refine ⟨(x : L), hlift α x hx, (y : L), hlift β y hy, ?_⟩
  intro h
  exact hxy (Subtype.ext h)

/-- The roots whose full root spaces lie in a Lie subalgebra are closed
under root addition in the original reductive Lie algebra.

Blueprint: unitary_shimura.borel_cartan_comparison
-/
theorem rootSpace_le_lieSubalgebra_of_add
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [HasCentralRadical ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (b : LieSubalgebra ℝ L) (α β γ : a.root)
    (hadd : (α.1 : a → ℝ) + (β.1 : a → ℝ) = (γ.1 : a → ℝ))
    (hα : (rootSpace a (α.1 : a → ℝ)).toSubmodule ≤ b.toSubmodule)
    (hβ : (rootSpace a (β.1 : a → ℝ)).toSubmodule ≤ b.toSubmodule) :
    (rootSpace a (γ.1 : a → ℝ)).toSubmodule ≤ b.toSubmodule := by
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_rootSpace_lie_ne_zero_of_add a α β γ hadd
  have hz : ⁅x, y⁆ ∈ rootSpace a (γ.1 : a → ℝ) := by
    rw [← hadd]
    exact lie_mem_genWeightSpace_of_mem_genWeightSpace hx hy
  have hzb : ⁅x, y⁆ ∈ b := b.lie_mem (hα hx) (hβ hy)
  have hdim := (finrank_rootSpace_and_le_derivedSeries_of_hasCentralRadical a
    (γ.1 : a → ℝ) (a.isNonZero_coe_root γ) γ.1.genWeightSpace_ne_bot).1
  have hzne : (⟨⁅x, y⁆, hz⟩ : rootSpace a (γ.1 : a → ℝ)) ≠ 0 := by
    intro h
    exact hxy (congrArg Subtype.val h)
  intro z hz'
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero'
    (⟨⁅x, y⁆, hz⟩ : rootSpace a (γ.1 : a → ℝ)) hzne).mp hdim ⟨z, hz'⟩
  have he : c • ⁅x, y⁆ = z := congrArg Subtype.val hc
  rw [← he]
  exact b.smul_mem c hzb

end Langlands.RealCoveringGroups
