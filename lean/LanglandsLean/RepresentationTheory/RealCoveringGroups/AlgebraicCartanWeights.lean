import LanglandsLean.AlgebraicGroups.RootData.DerivedCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveRootNormalization
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Cartans and roots from a differentiated weight decomposition

This is the Lie-algebra constituent of `unitary_shimura.algebraic_cartan_lie_comparison`.
The given decomposition is expressed in the ordinary adjoint weight spaces of the original Lie
algebra. The comparison with the adjoint representation of the algebraic torus is a separate step.
-/

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- A spanning finite family of adjoint weights with zero weight space
equal to the Cartan gives an element whose centralizer is that Cartan.

Blueprint: unitary_shimura.algebraic_cartan_lie_comparison
-/
theorem exists_element_centralizer_eq_of_weight_decomposition
    {L ι : Type*} [LieRing L] [LieAlgebra ℝ L] [Finite ι]
    (a : LieSubalgebra ℝ L) (χ : ι → Module.Dual ℝ a)
    (hspan : ⨆ i, (weightSpace L (χ i)).toSubmodule = ⊤)
    (hzero : (weightSpace L (0 : a → ℝ)).toSubmodule = a.toSubmodule) :
    ∃ H : a, ∀ X : L, ⁅(H : L), X⁆ = 0 ↔ X ∈ a := by
  let R := {i : ι // χ i ≠ 0}
  have hn (i : R) : ∃ x : a, χ i.1 x ≠ 0 := by
    by_contra! h
    apply i.property
    exact LinearMap.ext h
  obtain ⟨H, hH⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists (fun i : R ↦ χ i.1) hn
  let D := LieAlgebra.ad ℝ L (H : L)
  let V (t : ℝ) := ⨆ i : {i : ι // χ i H = t}, (weightSpace L (χ i.1)).toSubmodule
  have hle (t : ℝ) : V t ≤ D.eigenspace t := by
    refine iSup_le fun i X hX ↦ Module.End.mem_eigenspace_iff.mpr ?_
    have h := (mem_weightSpace (χ i.1) X).mp hX H
    exact h.trans (congrArg (fun s : ℝ ↦ s • X) i.property)
  have htop : ⨆ t, V t = ⊤ := by
    apply top_unique
    rw [← hspan]
    refine iSup_le fun i ↦ ?_
    exact (le_iSup (fun j : {j : ι // χ j H = χ i H} ↦ (weightSpace L (χ j.1)).toSubmodule)
      ⟨i, rfl⟩).trans (le_iSup V (χ i H))
  have heq := (D.eigenspaces_iSupIndep.le_iff_eq_of_iSup_eq_top htop).mp hle
  have hV₀ : V 0 ≤ a.toSubmodule := by
    refine iSup_le fun i ↦ ?_
    have hχ : χ i.1 = 0 := by
      by_contra h
      exact hH ⟨i.1, h⟩ i.property
    rw [hχ]
    exact hzero.le
  refine ⟨H, fun X ↦ ⟨?_, ?_⟩⟩
  · intro h
    apply hV₀
    rw [congrFun heq 0, Module.End.eigenspace_zero, LinearMap.mem_ker]
    exact h
  · intro h
    have hX : X ∈ (weightSpace L (0 : a → ℝ)).toSubmodule := hzero.symm ▸ h
    have hh := (mem_weightSpace (0 : a → ℝ) X).mp hX H
    change ⁅(H : L), X⁆ = (0 : ℝ) • X at hh
    simpa only [zero_smul] using hh

section

variable {K L Λ : Type*} [Field K] [LieRing L] [LieAlgebra K L] (a : LieSubalgebra K L)
  [LieRing.IsNilpotent a]

/-- If ordinary adjoint weight spaces span, the ordinary and generalized root spaces coincide. -/
theorem rootSpace_eq_weightSpace_of_iSup_eq_top (χ : Λ → a → K)
    (hspan : ⨆ i, (weightSpace L (χ i)).toSubmodule = ⊤) (ψ : a → K) :
    rootSpace a ψ = weightSpace L ψ := by
  have htop : ⨆ η : a → K, (weightSpace L η).toSubmodule = ⊤ := by
    apply top_unique
    rw [← hspan]
    exact iSup_le fun i ↦ le_iSup (fun η : a → K ↦ (weightSpace L η).toSubmodule) (χ i)
  have hind : iSupIndep (fun η : a → K ↦ (rootSpace a η).toSubmodule) :=
    LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace K a L)
  have heq := (hind.le_iff_eq_of_iSup_eq_top htop).mp
    (fun η ↦ show (weightSpace L η).toSubmodule ≤ (rootSpace a η).toSubmodule from
      weightSpace_le_genWeightSpace L η)
  exact (LieSubmodule.toSubmodule_injective (congrFun heq ψ)).symm

end

variable {L Λ : Type*} [LieRing L] [LieAlgebra ℝ L] (a : LieSubalgebra ℝ L)
  [LieRing.IsNilpotent a]

/-- A spanning family of subspaces on which the adjoint action has distinct scalar
weights gives the corresponding Lie root spaces. -/
theorem rootSpace_eq_of_le_weightSpace_of_iSup_eq_top
    (χ : Λ → a → ℝ) (hχ : Function.Injective χ) (W : Λ → Submodule ℝ L)
    (hW : ∀ i, W i ≤ (weightSpace L (χ i)).toSubmodule)
    (hspan : ⨆ i, W i = ⊤) (i : Λ) :
    (rootSpace a (χ i)).toSubmodule = W i := by
  have hind : iSupIndep (fun ψ : a → ℝ ↦ (rootSpace a ψ).toSubmodule) :=
    LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace ℝ a L)
  have hle (j : Λ) : W j ≤ (rootSpace a (χ j)).toSubmodule :=
    (hW j).trans (weightSpace_le_genWeightSpace L (χ j))
  exact (congrFun ((hind.comp hχ).le_iff_eq_of_iSup_eq_top hspan |>.mp hle) i).symm

/-- A spanning family of ordinary weights with zero space equal to the given nilpotent
subalgebra makes that subalgebra a splitting Cartan. -/
theorem isCartanSubalgebra_and_isTriangularizable_of_weight_decomposition
    (χ : Λ → a → ℝ) (hspan : ⨆ i, (weightSpace L (χ i)).toSubmodule = ⊤)
    (hzero : (weightSpace L (0 : a → ℝ)).toSubmodule = a.toSubmodule) :
    a.IsCartanSubalgebra ∧ IsTriangularizable ℝ a L := by
  constructor
  · apply is_cartan_of_zeroRootSubalgebra_eq ℝ L a
    rw [← LieSubalgebra.toSubmodule_inj, coe_zeroRootSubalgebra,
      rootSpace_eq_weightSpace_of_iSup_eq_top a χ hspan, hzero]
  · constructor
    intro x
    apply top_unique
    rw [← hspan]
    refine iSup_le fun i ↦ le_trans ?_ (le_iSup (fun z ↦ (toEnd ℝ a L x).maxGenEigenspace z) (χ i x))
    apply le_trans _ Module.End.eigenspace_le_maxGenEigenspace
    exact iInf_le (fun y : a ↦ (toEnd ℝ a L y).eigenspace (χ i y)) x

/-- In a spanning family with distinct weights, the nonzero weights with nonzero
ordinary weight spaces parametrize precisely the nonzero Lie roots. -/
theorem bijOn_lieRoots_of_spanning_weights (χ : Λ → a → ℝ) (hχ : Function.Injective χ)
    (hspan : ⨆ i, (weightSpace L (χ i)).toSubmodule = ⊤) :
    Set.BijOn χ {i | χ i ≠ 0 ∧ weightSpace L (χ i) ≠ ⊥} {ψ | ψ ≠ 0 ∧ rootSpace a ψ ≠ ⊥} := by
  have hind : iSupIndep (fun ψ : a → ℝ ↦ (rootSpace a ψ).toSubmodule) :=
    LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace ℝ a L)
  have htop : ⨆ ψ ∈ Set.range χ, (rootSpace a ψ).toSubmodule = ⊤ := by
    apply top_unique
    rw [← hspan]
    refine iSup_le fun i ↦ le_trans ?_ (le_iSup₂ (f := fun ψ _ ↦ (rootSpace a ψ).toSubmodule)
      (χ i) ⟨i, rfl⟩)
    exact weightSpace_le_genWeightSpace L _
  refine ⟨?_, hχ.injOn, ?_⟩
  · intro i hi
    refine ⟨hi.1, ?_⟩
    rw [rootSpace_eq_weightSpace_of_iSup_eq_top a χ hspan]
    exact hi.2
  · intro ψ hψ
    obtain ⟨i, rfl⟩ := hind.mem_of_biSup_eq_top htop
      (show (rootSpace a ψ).toSubmodule ≠ ⊥ from fun hb ↦
        hψ.2 (LieSubmodule.toSubmodule_injective hb))
    refine ⟨i, ⟨hψ.1, ?_⟩, rfl⟩
    rw [← rootSpace_eq_weightSpace_of_iSup_eq_top a χ hspan]
    exact hψ.2

/-- If every index except the one at the zero weight occurs, all those indices
parametrize the nonzero Lie roots. -/
theorem bijOn_lieRoots_of_weight_decomposition (χ : Λ → a → ℝ) (hχ : Function.Injective χ)
    (i₀ : Λ) (hχ₀ : χ i₀ = 0) (hspan : ⨆ i, (weightSpace L (χ i)).toSubmodule = ⊤)
    (hweight : ∀ i ≠ i₀, weightSpace L (χ i) ≠ ⊥) :
    Set.BijOn χ {i | i ≠ i₀} {ψ | ψ ≠ 0 ∧ rootSpace a ψ ≠ ⊥} := by
  have hindex : {i | χ i ≠ 0 ∧ weightSpace L (χ i) ≠ ⊥} = {i | i ≠ i₀} := by
    ext i
    exact ⟨fun hi h ↦ hi.1 (h.symm ▸ hχ₀), fun hi ↦
      ⟨fun hz ↦ hi (hχ (hz.trans hχ₀.symm)), hweight i hi⟩⟩
  simpa only [hindex] using bijOn_lieRoots_of_spanning_weights a χ hχ hspan

/-- A one-dimensional ordinary weight space at a nonzero weight gives the corresponding
one-dimensional Lie root space in the derived ideal. -/
theorem finrank_rootSpace_and_le_derivedSeries_of_weight_decomposition
    (χ : Λ → a → ℝ) (hspan : ⨆ i, (weightSpace L (χ i)).toSubmodule = ⊤)
    (ψ : a → ℝ) (hψ : ψ ≠ 0) (hdim : Module.finrank ℝ (weightSpace L ψ) = 1) :
    Module.finrank ℝ (rootSpace a ψ) = 1 ∧
      (rootSpace a ψ).toSubmodule ≤ (derivedSeries ℝ L 1).toSubmodule := by
  exact ⟨by rwa [rootSpace_eq_weightSpace_of_iSup_eq_top a χ hspan],
    rootSpace_le_derivedSeries a ψ hψ⟩

/-- A nonzero root of a splitting Cartan in a finite-dimensional real Lie algebra
with central radical has a one-dimensional root space in the original derived ideal. -/
theorem finrank_rootSpace_and_le_derivedSeries_of_hasCentralRadical
    [FiniteDimensional ℝ L] [HasCentralRadical ℝ L] [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a L] (ψ : a → ℝ) (hψ : ψ ≠ 0) (hroot : rootSpace a ψ ≠ ⊥) :
    Module.finrank ℝ (rootSpace a ψ) = 1 ∧
      (rootSpace a ψ).toSubmodule ≤ (derivedSeries ℝ L 1).toSubmodule := by
  let D := derivedSeries ℝ L 1
  let b := a.comap D.incl
  have hD : (center ℝ L).toSubmodule ⊔ D.toSubmodule = ⊤ := by
    exact (LieSubmodule.isCompl_toSubmodule.mpr (isCompl_center_derivedSeries (K := ℝ) (L := L))).sup_eq_top
  let : b.IsCartanSubalgebra := Langlands.RootData.isCartanSubalgebra_comap_ideal a D hD
  let : IsTriangularizable ℝ b D := Langlands.RootData.isTriangularizable_comap_ideal a D
  let : IsKilling ℝ D := isKilling_derivedSeries
  let φ (y : b) := ψ ⟨y.1.1, y.2⟩
  have hle := rootSpace_le_derivedSeries a ψ hψ
  let f : rootSpace a ψ →ₗ[ℝ] rootSpace b φ := {
    toFun X := ⟨⟨X.1, hle X.2⟩,
      Langlands.RootData.mem_rootSpace_comap_ideal_of_mem a D hD ψ ⟨X.1, hle X.2⟩ X.2⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hf : Function.Injective f := fun X Y h ↦ Subtype.ext
    (congrArg (fun Z : rootSpace b φ ↦ (Z.1 : L)) h)
  let : Nontrivial (rootSpace a ψ) := (LieSubmodule.nontrivial_iff_ne_bot ℝ a L).2 hroot
  have hφ : rootSpace b φ ≠ ⊥ := by
    let : Nontrivial (rootSpace b φ) := hf.nontrivial
    exact (LieSubmodule.nontrivial_iff_ne_bot ℝ b D).1 inferInstance
  let α : Weight ℝ b D := ⟨φ, hφ⟩
  have hα : α.IsNonZero := by
    intro hz
    obtain ⟨X, hX, hbracket⟩ := exists_forall_lie_eq_smul ℝ a L (⟨ψ, hroot⟩ : Weight ℝ a L)
    apply hψ
    funext h
    obtain ⟨z, hz', y, hy, heq⟩ := Langlands.RootData.exists_mem_center_add_mem_cartan_comap a D hD h
    have hcentral : ⁅z, X⁆ = 0 := by
      rw [← lie_skew, (mem_maxTrivSubmodule ℝ L L z).mp hz' X, neg_zero]
    have hy0 : ψ ⟨(y : L), hy⟩ = 0 := congrFun hz.eq (⟨y, hy⟩ : b)
    have hb := hbracket h
    have hby := hbracket (⟨(y : L), hy⟩ : a)
    change ⁅(h : L), X⁆ = ψ h • X at hb
    change ⁅(y : L), X⁆ = ψ ⟨(y : L), hy⟩ • X at hby
    rw [heq, add_lie, hcentral, zero_add, hby, hy0, zero_smul] at hb
    exact (smul_eq_zero.mp hb.symm).resolve_right hX
  have hdim : Module.finrank ℝ (rootSpace b φ) = 1 := IsKilling.finrank_rootSpace_eq_one α hα
  have hub := f.finrank_le_finrank_of_injective hf
  rw [hdim] at hub
  have hlb := (Module.finrank_pos_iff_of_free ℝ (rootSpace a ψ)).2 inferInstance
  exact ⟨Nat.le_antisymm hub hlb, hle⟩

omit [LieRing.IsNilpotent a] in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- An abelian split Cartan of a reductive real Lie algebra is the
centralizer of one of its elements.

Blueprint: unitary_shimura.algebraic_cartan_lie_comparison
-/
theorem exists_element_centralizer_eq_of_splitCartan
    [FiniteDimensional ℝ L] [HasCentralRadical ℝ L]
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (hab : ∀ x y : a, ⁅(x : L), (y : L)⁆ = 0) :
    ∃ H : a, ∀ X : L, ⁅(H : L), X⁆ = 0 ↔ X ∈ a := by
  classical
  let χ : Option a.root → Module.Dual ℝ a := fun j ↦ j.elim 0 fun i ↦ i.1
  have hzero : (weightSpace L (0 : a → ℝ)).toSubmodule = a.toSubmodule := by
    apply le_antisymm
    · intro X hX
      have h : X ∈ rootSpace a (0 : a → ℝ) := weightSpace_le_genWeightSpace L _ hX
      rw [rootSpace_zero_eq] at h
      exact h
    · intro X hX
      refine (mem_weightSpace (0 : a → ℝ) X).mpr fun Y ↦ ?_
      change ⁅(Y : L), X⁆ = (0 : ℝ) • X
      rw [zero_smul]
      exact hab Y ⟨X, hX⟩
  have hspan : ⨆ i, (weightSpace L (χ i)).toSubmodule = ⊤ := by
    apply top_unique
    rw [← LieSubmodule.top_toSubmodule (L := a), ← iSup_genWeightSpace_eq_top' ℝ a L,
      LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun α X hX ↦ ?_
    change X ∈ rootSpace a (α : a → ℝ) at hX
    by_cases hα : (α : a → ℝ) = 0
    · rw [hα, rootSpace_zero_eq] at hX
      apply Submodule.mem_iSup_of_mem none
      change X ∈ (weightSpace L (0 : a → ℝ)).toSubmodule
      rwa [hzero]
    · let i : a.root := ⟨α, by
        simpa only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and] using
          (show α.IsNonZero from hα)⟩
      obtain ⟨v, hv, hwt⟩ := exists_forall_lie_eq_smul ℝ a L α
      have hvw : v ∈ weightSpace L (α : a → ℝ) := (mem_weightSpace _ _).mpr hwt
      let w : rootSpace a (α : a → ℝ) := ⟨v, weightSpace_le_genWeightSpace L _ hvw⟩
      have hw : w ≠ 0 := fun h ↦ hv (congrArg Subtype.val h)
      have hd := (finrank_rootSpace_and_le_derivedSeries_of_hasCentralRadical
        a (α : a → ℝ) hα α.genWeightSpace_ne_bot).1
      obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' w hw).mp hd ⟨X, hX⟩
      have he : r • v = X := congrArg Subtype.val hr
      apply Submodule.mem_iSup_of_mem (some i)
      change X ∈ (weightSpace L (α : a → ℝ)).toSubmodule
      rw [← he]
      exact (weightSpace L (α : a → ℝ)).toSubmodule.smul_mem _ hvw
  exact exists_element_centralizer_eq_of_weight_decomposition a χ hspan hzero

end Langlands.RealCoveringGroups
