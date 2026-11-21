import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootTriangularDecomposition
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.LinearAlgebra.DFinsupp

/-!
# A weight basis of the negative root subalgebra

Choosing a nonzero vector in each negative root space gives the
basis of the inducing complement used for the Verma module.
-/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2150000 in
/-- The negative root subalgebra has a basis of Cartan weight vectors
whose weights have negative real value at the chosen Cartan element.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem exists_negativeRootSubalgebra_weight_basis
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [IsKilling ℂ g]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h) :
    let n := positiveRootSubalgebra h (-H)
    ∃ (m : ℕ) (B : Module.Basis (Fin m) ℂ n) (weights : Fin m → Module.Dual ℂ h),
      (∀ i, (weights i H).re < 0) ∧
      ∀ i (Y : h), ⁅(Y : g), (B i : g)⁆ = weights i Y • (B i : g) := by
  classical
  intro n
  let I := {β : h.root // (β.1 H).re < 0}
  let α (i : I) : Module.Dual ℂ h := i.1.1
  let A (i : I) := (rootSpace h (α i : h → ℂ)).toSubmodule
  have hAeq : n.toSubmodule = ⨆ i : I, A i := by
    simp only [n, positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
    apply le_antisymm
    · apply iSup_le
      intro a
      apply iSup_le
      intro ha
      by_cases hz : rootSpace h (a : h → ℂ) = ⊥
      · rw [hz, LieSubmodule.bot_toSubmodule]
        exact bot_le
      · have han : a ≠ 0 := by
          intro he
          rw [he, LinearMap.zero_apply, Complex.zero_re] at ha
          exact (lt_irrefl 0) ha
        let β : Weight ℂ h g := ⟨a, hz⟩
        have hβ : β.IsNonZero := fun he ↦ han (DFunLike.coe_injective he)
        let γ : h.root := ⟨β, by simpa [LieSubalgebra.root] using hβ⟩
        have hneg : (γ.1 H).re < 0 := by
          change (a H).re < 0
          simpa only [map_neg, Complex.neg_re, neg_pos] using ha
        exact le_iSup A ⟨γ, hneg⟩
    · apply iSup_le
      intro i
      have hi : 0 < (α i (-H)).re := by
        simpa only [map_neg, Complex.neg_re, neg_pos] using (show (α i H).re < 0 from i.property)
      exact le_iSup_of_le (α i) (le_iSup_of_le hi le_rfl)
  have hx (i : I) : ∃ x : g, x ∈ A i ∧ x ≠ 0 := by
    obtain ⟨Y, e, f, ht, he, hf⟩ :=
      IsKilling.exists_isSl2Triple_of_weight_isNonZero (h.isNonZero_coe_root i.1)
    exact ⟨e, he, ht.e_ne_zero⟩
  choose e he hne using hx
  have hAe (i : I) : ℂ ∙ e i = A i := by
    apply Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr (he i))
    rw [finrank_span_singleton (hne i)]
    exact (IsKilling.finrank_rootSpace_eq_one i.1.1 (h.isNonZero_coe_root i.1)).symm
  have hle (i : I) : A i ≤ n.toSubmodule := hAeq.symm ▸ le_iSup A i
  let x (i : I) : n := ⟨e i, hle i (he i)⟩
  have hspan : Submodule.span ℂ (Set.range e) = n.toSubmodule := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      intro z hz
      obtain ⟨i, hi⟩ := hz
      rw [← hi]
      exact hle i (he i)
    · rw [hAeq]
      apply iSup_le
      intro i
      rw [← hAe i]
      exact Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨i, rfl⟩)
  have hα : Function.Injective (fun i : I ↦ (α i : h → ℂ)) := by
    intro i j hij
    exact Subtype.ext ((IsKilling.rootSystem h).root.injective (DFunLike.coe_injective hij))
  have hAind : iSupIndep A :=
    (LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace ℂ h g)).comp hα
  have heind : LinearIndependent ℂ e := hAind.linearIndependent A he hne
  have hxind : LinearIndependent ℂ x := LinearIndependent.of_comp n.toSubmodule.subtype heind
  have hxspan : Submodule.span ℂ (Set.range x) = ⊤ := by
    have himage : n.toSubmodule.subtype '' Set.range x = Set.range e := by
      ext z
      constructor
      · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨x i, ⟨i, rfl⟩, rfl⟩
    apply Submodule.map_injective_of_injective n.toSubmodule.subtype_injective
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, himage]
    exact hspan
  let B : Module.Basis I ℂ n := Module.Basis.mk hxind (by rw [hxspan])
  have hB (i : I) : B i = x i := by rw [Module.Basis.mk_apply]
  let : Fintype I := Fintype.ofFinite I
  let q := Fintype.equivFin I
  refine ⟨Fintype.card I, B.reindex q, α ∘ q.symm, fun i ↦ (q.symm i).property, ?_⟩
  intro i Y
  rw [Module.Basis.reindex_apply, hB]
  exact IsKilling.lie_eq_smul_of_mem_rootSpace (he (q.symm i)) Y

/-- A nonzero Cartan eigenvector with nonzero weight determines a root.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem exists_root_of_nonzero_root_eigenvector
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
    (a : Module.Dual ℂ h) (ha : a ≠ 0) (X : g) (hX : X ≠ 0)
    (he : ∀ Y : h, ⁅(Y : g), X⁆ = a Y • X) :
    ∃ α : h.root, (α.1 : Module.Dual ℂ h) = a := by
  have hw : X ∈ LieModule.weightSpace g (a : h → ℂ) :=
    (LieModule.mem_weightSpace (M := g) (a : h → ℂ) X).mpr he
  have hroot : X ∈ rootSpace h (a : h → ℂ) := weightSpace_le_genWeightSpace g _ hw
  have hn : rootSpace h (a : h → ℂ) ≠ ⊥ := by
    intro hbot
    rw [hbot, LieSubmodule.mem_bot] at hroot
    exact hX hroot
  let β : Weight ℂ h g := ⟨a, hn⟩
  have hβ : β.IsNonZero := fun hz ↦ ha (DFunLike.coe_injective hz)
  exact ⟨⟨β, by simpa [LieSubalgebra.root] using hβ⟩, rfl⟩

end Langlands.RealCoveringGroups
