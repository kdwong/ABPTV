import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.DerivedCartanRootComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SelfCentralizingCompactRoots

/-! # Compact root centralizers in a split reductive Lie algebra -/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
open scoped Classical in
/-- For an automorphism acting on the compact generators by signs specified
by an additive subgroup of the split Cartan dual, a family of fixed compact
generators spans its own centralizer in the joint fixed Lie algebra. The
chosen generators also commute with the diagonal elements for distinct
members of the family.

Blueprint: unitary_shimura.self_centralizing_compact_root_span
-/
theorem exists_selfCentralizing_compactRootSpan_of_reductive_sign
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [HasCentralRadical ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (ϑ d : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ h : a, ϑ (h : L) = -(h : L))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L) (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace L (j.1 : a → ℝ))
    (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = ϑ (φ j X))
    (U : AddSubgroup (Module.Dual ℝ a))
    (hU : ∀ j : a.root, d (normalizedRootGenerator (φ j)) =
      if (j.1 : Module.Dual ℝ a) ∈ U then normalizedRootGenerator (φ j)
      else -normalizedRootGenerator (φ j)) :
    let z (j : a.root) := normalizedRootGenerator (φ j)
    ∃ S : Finset a.root, (∀ j ∈ S, d (z j) = z j) ∧
      (↑S : Set a.root).Pairwise (fun i j ↦ ⁅z i, z j⁆ = 0 ∧ ⁅z i, φ j sl2H⁆ = 0) ∧
      ∀ X ∈ fixedLieSubalgebra ϑ, d X = X →
        ((∀ j ∈ S, ⁅z j, X⁆ = 0) ↔ X ∈ Submodule.span ℝ (z '' (↑S : Set a.root))) := by
  classical
  let D := derivedSeries ℝ L 1
  let b := a.comap D.incl
  let : b.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries a
  let : IsTriangularizable ℝ b D := Langlands.RootData.isTriangularizable_comap_ideal a D
  let : IsKilling ℝ D := isKilling_derivedSeries
  let : HasCentralRadical ℝ D := hasCentralRadical_of_radical_le ℝ D (by
    rw [radical_eq_bot]
    exact bot_le)
  let P := IsKilling.rootSystem b
  let z (j : a.root) := normalizedRootGenerator (φ j)
  obtain ⟨q, hq⟩ := exists_rootEquiv_derivedCartan a
  let R := Set.range fun i : a.root ↦ (i.1 : Module.Dual ℝ a)
  obtain ⟨e, he'⟩ := exists_rootSpanEquiv_dual_derivedCartan a (LinearEquiv.refl ℝ a)
    R (by simp [R])
  let U' := U.comap ((Submodule.span ℝ R).subtype.comp e.symm.toLinearMap).toAddMonoidHom
  have hmem (i : a.root) : P.root (q i) ∈ U' ↔ (i.1 : Module.Dual ℝ a) ∈ U := by
    let w : Submodule.span ℝ R := ⟨i.1, Submodule.subset_span ⟨i, rfl⟩⟩
    have hw : e w = P.root (q i) := by
      ext H
      rw [he']
      change i.1 ⟨H.1.1, H.2⟩ = (q i).1 H
      exact (hq i H).symm
    change (e.symm (P.root (q i)) : Module.Dual ℝ a) ∈ U ↔ _
    rw [← hw, e.symm_apply_apply]
  let ψ (j : b.root) := sl2HomDerived (φ (q.symm j))
  let y (j : b.root) := normalizedRootGenerator (ψ j)
  let ϑ' := derivedLieEquiv ϑ
  let d' := derivedLieEquiv d
  have hψ (j : b.root) : ψ j ≠ 0 :=
    (sl2HomDerived_ne_zero_iff _).mpr (hφ (q.symm j))
  have hτ' (j : b.root) (X : SpecialLinear.sl (Fin 2) ℝ) :
      ψ j (sl2NegativeTranspose X) = ϑ' (ψ j X) :=
    (sl2HomDerived_cartan_iff ϑ _).mpr (hτ (q.symm j)) X
  have hb (H : b) : ϑ' (H : D) = -(H : D) :=
    Subtype.ext (ha ⟨H.1.1, H.2⟩)
  have hE (j : b.root) : ψ j sl2E ∈ weightSpace D (j.1 : b → ℝ) := by
    apply (mem_weightSpace (M := D) _ _).mpr
    intro H
    apply Subtype.ext
    have h := (mem_weightSpace (M := L) _ _).mp (he (q.symm j)) ⟨H.1.1, H.2⟩
    rwa [← hq (q.symm j) H, q.apply_symm_apply] at h
  have hy (i : a.root) : (y (q i) : L) = z i := by
    dsimp only [y, ψ]
    rw [q.symm_apply_apply]
    rfl
  have hd (j : b.root) : d' (y j) = if P.root j ∈ U' then y j else -y j := by
    obtain ⟨i, rfl⟩ := q.surjective j
    apply Subtype.ext
    by_cases h : P.root (q i) ∈ U'
    · rw [if_pos h]
      change d (↑(y (q i))) = (y (q i) : L)
      rw [hy]
      exact (hU i).trans (if_pos ((hmem i).mp h))
    · rw [if_neg h]
      change d (↑(y (q i))) = -(y (q i) : L)
      rw [hy]
      exact (hU i).trans (if_neg (fun hi ↦ h ((hmem i).mpr hi)))
  obtain ⟨T, hTU, hT, hcent⟩ :=
    exists_stronglyOrthogonal_centralizer_in_compactRootSpanInAddSubgroup
      b (P.posRootForm ℤ) U' ϑ' hb ψ hψ hE hτ'
  let S := T.map q.symm.toEmbedding
  have hST (i : a.root) : i ∈ S ↔ q i ∈ T := by simp [S]
  have hbracket (i j : a.root) (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
      ⁅z i, z j⁆ = 0 ∧ ⁅z i, φ j sl2H⁆ = 0 := by
    have h := normalizedRootGenerator_lie_eq_zero_of_stronglyOrthogonal b ϑ' hb (q i) (q j)
      (hT ((hST i).mp hi) ((hST j).mp hj) (q.injective.ne hij))
      (ψ (q i)) (ψ (q j)) (hψ _) (hE _) (hE _) (hτ' _) (hτ' _)
    refine ⟨?_, ?_⟩
    · have h' := congrArg (fun X : D ↦ (X : L)) h.1
      change ⁅(y (q i) : L), (y (q j) : L)⁆ = 0 at h'
      simpa only [hy] using h'
    · have h' := congrArg (fun X : D ↦ (X : L)) h.2
      change ⁅(y (q i) : L), φ (q.symm (q j)) sl2H⁆ = 0 at h'
      simpa only [hy, q.symm_apply_apply] using h'
  refine ⟨S, fun i hi ↦ (hU i).trans (if_pos ((hmem i).mp (hTU _ ((hST i).mp hi)))),
    fun i hi j hj hij ↦ hbracket i j hi hj hij, ?_⟩
  intro X hX hdX
  let X' : D := ⟨X, fixedLieSubalgebra_le_derivedSeries_of_neg_cartan a ϑ ha hX⟩
  have hX' : X' ∈ compactRootSpanInAddSubgroup b ψ U' := by
    rw [← compactRootSpanInAddSubgroup_eq_inf_fixed b ψ U' d'.toLinearEquiv.toLinearMap hd,
      span_normalizedRootGenerators_eq_fixed b ϑ' hb ψ hψ hE hτ']
    refine ⟨(mem_fixedLieSubalgebra _ _).mpr (Subtype.ext ((mem_fixedLieSubalgebra _ _).mp hX)), ?_⟩
    exact sub_eq_zero.mpr (Subtype.ext hdX)
  constructor
  · intro h
    have hy' (j : b.root) : (y j : L) = z (q.symm j) := by
      simpa only [q.apply_symm_apply] using hy (q.symm j)
    have hspan := hcent X' hX' (fun j hj ↦ Subtype.ext (by
      change ⁅(y j : L), X⁆ = 0
      rw [hy']
      have h' := h (q.symm j) ((hST _).mpr (by simpa only [q.apply_symm_apply] using hj))
      exact h'))
    have hm : (Submodule.span ℝ (y '' (↑T : Set b.root))).map D.incl.toLinearMap ≤
        Submodule.span ℝ (z '' (↑S : Set a.root)) := by
      rw [Submodule.map_span]
      apply Submodule.span_mono
      rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      have hj' : j ∈ T := hj
      refine ⟨q.symm j, (hST _).mpr (by simpa only [q.apply_symm_apply] using hj'), ?_⟩
      exact (hy' j).symm
    exact hm ⟨X', hspan, rfl⟩
  · intro h i hi
    have hz : Submodule.span ℝ (z '' (↑S : Set a.root)) ≤ (LieAlgebra.ad ℝ L (z i)).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      change ⁅z i, z j⁆ = 0
      by_cases h : i = j
      · subst j
        exact lie_self _
      · exact (hbracket i j hi hj h).1
    exact hz h

end Langlands.RealCoveringGroups
