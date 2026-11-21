import LanglandsLean.RepresentationTheory.RealCoveringGroups.WeylWeightMultiplicity
import Mathlib.LinearAlgebra.Basis.Submodule

/-!
# Finite Cartan weight bases

The indices of a weight basis above a given weight form a basis of
the corresponding weight space. Weyl invariance of weight dimensions
therefore yields a permutation of the basis indices for each Weyl element.
-/

noncomputable section

open LieModule

namespace Langlands.RealCoveringGroups

universe v

variable {g : Type*} {V : Type v} [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]

/-- A spanning family in a finite-dimensional space has a finite basis subfamily.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem exists_basis_subfamily_of_finite_of_span_eq_top
    [Module.Finite ℂ V] {S : Type*} (f : S → V)
    (hspan : Submodule.span ℂ (Set.range f) = ⊤) :
    ∃ (I : Type v) (_ : Fintype I) (B : Module.Basis I ℂ V) (j : I → S),
      ∀ i, B i = f (j i) := by
  classical
  have ht : ⊤ ≤ Submodule.span ℂ (Set.range f) := le_of_eq hspan.symm
  let B := Module.Basis.ofSpan ht
  have hB (i : _) : ∃ s, f s = B i := Module.Basis.ofSpan_subset ht ⟨i, rfl⟩
  choose j hj using hB
  exact ⟨_, Fintype.ofFinite _, B, j, fun i ↦ (hj i).symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- The multiplicity of a weight equals the number of basis vectors of that weight.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem finrank_weightSpace_eq_card_basis_fiber
    {I : Type*} [Fintype I] (h : LieSubalgebra ℂ g)
    (B : Module.Basis I ℂ V) (weights : I → Module.Dual ℂ h)
    (hB : ∀ i (Y : h), ⁅(Y : g), B i⁆ = weights i Y • B i)
    (ξ : Module.Dual ℂ h) :
    letI := Classical.decEq (Module.Dual ℂ h)
    Module.finrank ℂ (weightSpace V (ξ : h → ℂ)) = Fintype.card {i : I // weights i = ξ} := by
  classical
  let J := {i : I // weights i = ξ}
  let W := (weightSpace V (ξ : h → ℂ)).toSubmodule
  have hBW (i : J) : B i.1 ∈ W := by
    apply (mem_weightSpace (ξ : h → ℂ) _).mpr
    intro Y
    change ⁅(Y : g), B i.1⁆ = _
    rw [hB, i.property]
  have hcoeff (v : W) (i : I) (hi : B.repr (v : V) i ≠ 0) : weights i = ξ := by
    ext Y
    let D := toEnd ℂ g V (Y : g)
    have hD : (B.coord i).comp D = (weights i Y) • B.coord i := by
      apply B.ext
      intro j
      change B.coord i ⁅(Y : g), B j⁆ = _
      rw [hB, map_smul, LinearMap.smul_apply]
      by_cases he : i = j
      · subst j
        rfl
      · simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne he]
    have he := DFunLike.congr_fun hD (v : V)
    change B.coord i ⁅(Y : g), (v : V)⁆ = weights i Y * B.repr (v : V) i at he
    have hv : ⁅(Y : g), (v : V)⁆ = ξ Y • (v : V) :=
      (mem_weightSpace (ξ : h → ℂ) (v : V)).mp v.property Y
    rw [hv, map_smul, smul_eq_mul] at he
    exact (mul_right_cancel₀ hi he).symm
  let b (i : J) : W := ⟨B i.1, hBW i⟩
  have hbi : LinearIndependent ℂ b := by
    apply LinearIndependent.of_comp W.subtype
    exact B.linearIndependent.comp Subtype.val Subtype.val_injective
  have hbs : ⊤ ≤ Submodule.span ℂ (Set.range b) := by
    intro v _
    let P := Submodule.span ℂ (Set.range b)
    change v ∈ P
    have hv : v = ∑ i ∈ (B.repr (v : V)).support.attach,
        B.repr (v : V) (i : I) • b ⟨i, hcoeff v i (Finsupp.mem_support_iff.mp i.property)⟩ := by
      apply Subtype.ext
      change (v : V) = W.subtype (∑ i ∈ (B.repr (v : V)).support.attach, _)
      rw [map_sum]
      simp only [map_smul, Submodule.subtype_apply]
      change (v : V) = ∑ i ∈ (B.repr (v : V)).support.attach, B.repr (v : V) i • B i
      rw [Finset.sum_attach _ (fun i : I ↦ B.repr (v : V) i • B i)]
      simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using (B.linearCombination_repr (v : V)).symm
    rw [hv]
    exact P.sum_mem fun i _ ↦ P.smul_mem _ (Submodule.subset_span ⟨_, rfl⟩)
  let BW := Module.Basis.mk hbi hbs
  exact (Module.finrank_eq_card_basis BW)

/-- A nonzero Cartan weight vector has a weight occurring in every finite Cartan weight basis.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem exists_cartan_weight_basis_index_of_nonzero_weight_vector
    [Module.Finite ℂ V] {I : Type*} [Fintype I] (h : LieSubalgebra ℂ g)
    (B : Module.Basis I ℂ V) (weights : I → Module.Dual ℂ h)
    (hB : ∀ i (Y : h), ⁅(Y : g), B i⁆ = weights i Y • B i)
    (ξ : Module.Dual ℂ h) (v : V) (hv : v ≠ 0)
    (hξ : ∀ Y : h, ⁅(Y : g), v⁆ = ξ Y • v) :
    ∃ i, weights i = ξ := by
  classical
  have hm : v ∈ weightSpace V (ξ : h → ℂ) := (mem_weightSpace _ _).mpr hξ
  have hpos : 0 < Module.finrank ℂ (weightSpace V (ξ : h → ℂ)) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨v, hm⟩, fun h ↦ hv (congrArg Subtype.val h)⟩
  rw [finrank_weightSpace_eq_card_basis_fiber h B weights hB] at hpos
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hpos
  exact ⟨i.1, i.2⟩

set_option backward.isDefEq.respectTransparency false in
/-- Each Weyl element permutes the weights attached to the indices of a finite weight basis.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem exists_perm_of_cartan_weight_basis_weyl
    [Module.Finite ℂ g] [LieAlgebra.IsKilling ℂ g] [Module.Finite ℂ V]
    {I : Type*} [Fintype I] (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
    (b : (LieAlgebra.IsKilling.rootSystem h).Base)
    (w : (LieAlgebra.IsKilling.rootSystem h).weylGroup)
    (B : Module.Basis I ℂ V) (weights : I → Module.Dual ℂ h)
    (hB : ∀ i (Y : h), ⁅(Y : g), B i⁆ = weights i Y • B i) :
    ∃ e : Equiv.Perm I, ∀ i,
      RootPairing.Equiv.weightHom (LieAlgebra.IsKilling.rootSystem h) w.1 (weights i) =
        weights (e i) := by
  classical
  let a := (RootPairing.Equiv.weightHom (LieAlgebra.IsKilling.rootSystem h) w.1).toEquiv
  let f := a ∘ weights
  have hcard (x : Module.Dual ℂ h) :
      Fintype.card {i : I // f i = x} = Fintype.card {i : I // weights i = x} := by
    let E : {i : I // f i = x} ≃ {i : I // weights i = a.symm x} :=
      Equiv.subtypeEquivRight fun i ↦ a.eq_symm_apply.symm
    rw [Fintype.card_congr E, ← finrank_weightSpace_eq_card_basis_fiber h B weights hB,
      ← finrank_weightSpace_eq_card_basis_fiber h B weights hB]
    have he := finrank_weightSpace_weyl_invariant (V := V) h b w (a.symm x)
    change Module.finrank ℂ (weightSpace V (a.symm x : h → ℂ)) =
      Module.finrank ℂ (weightSpace V (a (a.symm x) : h → ℂ)) at he
    rwa [Equiv.apply_symm_apply] at he
  let E (x : Module.Dual ℂ h) : {i : I // f i = x} ≃ {i : I // weights i = x} :=
    Fintype.equivOfCardEq (hcard x)
  let e := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv weights))
  exact ⟨e, fun i ↦ (E (f i) ⟨i, rfl⟩).property.symm⟩

end Langlands.RealCoveringGroups
