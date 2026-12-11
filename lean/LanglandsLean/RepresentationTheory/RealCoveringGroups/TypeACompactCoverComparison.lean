import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteLiftedPlanes

/-! # Comparisons of connected orthogonal double covers

Home node: `unitary_shimura.type_a_genuine_petite_compact_types`.
-/

noncomputable section

open Matrix LieAlgebra
open scoped ContDiff Manifold LieGroup Matrix.Norms.Operator TensorProduct BigOperators

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

/-- The compact projection to the special orthogonal group is a covering
map in its matrix topology. -/
theorem typeACompactOrthogonalCover_isCoveringMap
    {n : ℕ} {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    (C : RealCoveringGroup.AlgebraicDoubleCover (Matrix.SpecialLinearGroup (Fin n) ℝ) E)
    (hp : IsCoveringMap (C.proj : E → Matrix.SpecialLinearGroup (Fin n) ℝ)) :
    IsCoveringMap ((typeACompactOrthogonalCover C).proj :
      C.preimage (specialLinearOrthogonalSubgroup (Fin n)) →
        Matrix.specialOrthogonalGroup (Fin n) ℝ) := by
  exact (preimage_proj_isCoveringMap C (specialLinearOrthogonalSubgroup (Fin n)) hp).homeomorph_comp
    (specialOrthogonalHomeomorphSpecialLinearOrthogonalSubgroup (J := Fin n)).symm

open scoped SpecialOrthogonalCayley

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]

local notation "J" => Fin (n + 1)
local notation "P" => Fin ((n + 1) / 2)
local notation "Mat" => Matrix J J ℝ
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "PlaneEquiv" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₒ" => 𝓘(ℝ, ↥S)

variable (C : RealCoveringGroup.AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) L)
  (hp : IsCoveringMap (C.proj : L → (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ)))

open LieGroups
open scoped SpecialLinearCofactor

variable [T2Space L] [ConnectedSpace L]

local notation "Iₘ" => 𝓘(ℝ, Mat)
local notation "𝔨" => GroupLieAlgebra Iₒ SO
local notation "𝔩" => GroupLieAlgebra Iₒ L

section CoverComparison

open RealCoveringGroup Langlands.ClassicalAndExceptionalGroups

private def specialOrthogonalPlaneLoop (e : PlaneEquiv) : Path (1 : SO) 1 :=
  ((Path.segment (0 : ℝ) (2 * Real.pi)).map
    (contMDiff_typeACompactPlaneRotation_cayley e).continuous).cast
      (typeACompactPlaneRotation_zero e).symm (typeACompactPlaneRotation_two_pi e).symm

private theorem liftPath_specialOrthogonalPlaneLoop
    (e : PlaneEquiv) :
    hp.liftPath (specialOrthogonalPlaneLoop e) 1
      ((specialOrthogonalPlaneLoop e).source.trans C.proj.map_one.symm) 1 = C.z := by
  let s := Path.segment (0 : ℝ) (2 * Real.pi)
  let r := typeACoveredCompactPlaneRotation C hp e
  let R : C(unitInterval, L) := ⟨r ∘ s, r.continuous.comp s.continuous⟩
  have hR : R = hp.liftPath (specialOrthogonalPlaneLoop e) 1
      ((specialOrthogonalPlaneLoop e).source.trans C.proj.map_one.symm) := by
    apply (hp.eq_liftPath_iff' _).mpr
    refine ⟨funext fun t ↦ typeACoveredCompactPlaneRotation_proj C hp e (s t), ?_⟩
    change r (s 0) = 1
    rw [s.source]; exact typeACoveredCompactPlaneRotation_zero C hp e
  rw [← hR]
  change r (s 1) = C.z
  rw [s.target]
  exact typeACoveredCompactPlaneRotation_two_pi_eq_z C hp e

include hp in
/-- Any two connected double covers of a real special orthogonal group of
    dimension at least two are isomorphic over the group. The isomorphism
    identifies their distinguished covering involutions. -/
theorem exists_specialOrthogonal_doubleCover_equiv
    {R : Type*} [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
    [T2Space R] [ConnectedSpace R] (D : AlgebraicDoubleCover SO R)
    (hD : IsCoveringMap (D.proj : R → SO))
    (hn : 1 ≤ n) : ∃ e : L ≃ₜ* R, (∀ x, D.proj (e x) = C.proj x) ∧ e C.z = D.z := by
  classical
  letI : LocallyPathConnectedSpace SO := ChartedSpace.locallyPathConnectedSpace ↥S SO
  let i : J := ⟨0, by omega⟩
  let j : J := ⟨1, by omega⟩
  obtain ⟨u, _, _⟩ := exists_typeA_planeIndexEquiv i j
    (fun h ↦ Nat.zero_ne_one (congrArg Fin.val h))
  obtain ⟨e, he⟩ := DoubleCoverDifference.exists_equiv_of_agrees_on_detecting_loops
    C D hp hD (fun _ : Unit ↦ specialOrthogonalPlaneLoop u)
    (fun _ ↦ by simp only [liftPath_specialOrthogonalPlaneLoop, C.z_ne_one, D.z_ne_one])
    (by
      dsimp only
      intro hconn
      letI := hconn
      exact ⟨(), by
        rw [liftPath_specialOrthogonalPlaneLoop]
        exact (DoubleCoverDifference.cover C D).z_ne_one⟩)
  refine ⟨e, he, ((D.kernel_iff _).mp ((he C.z).trans C.proj_z)).resolve_left ?_⟩
  intro h
  exact C.z_ne_one (e.injective (h.trans e.map_one.symm))

include hp in
/-- Every connected double cover of the special orthogonal group is the
    actual definite spin cover, with the same vector projection. -/
theorem exists_specialOrthogonal_cover_spin_equiv
    (hn : 1 ≤ n)
    [TopologicalSpace (CliffordAlgebra
      (QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))))]
    [IsModuleTopology ℝ (CliffordAlgebra
      (QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))))] :
    ∃ e : L ≃ₜ* spinGroup (QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))),
      (e C.z : CliffordAlgebra
        (QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ)))) = -1 ∧
      ∀ x, (C.proj x).val = LinearMap.toMatrixAlgEquiv'
        (spinVectorAction (QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ)))
          (e x) : Module.End ℝ (J → ℝ)) := by
  let Q := QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))
  have hdim : 1 < Fintype.card J := by rw [Fintype.card_fin]; omega
  letI : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  letI : IsTopologicalGroup (spinGroup Q) := isTopologicalGroup_spinGroup Q
  letI : PathConnectedSpace (spinGroup Q) :=
    pathConnectedSpace_definite_spinGroup (-1) (Or.inr rfl) hdim
  obtain ⟨D, hD, hz, hx, _, hT2, _⟩ := exists_definiteSpin_actualCover (-1) (Or.inr rfl) hdim
  letI := hT2
  obtain ⟨e, he, hez⟩ := exists_specialOrthogonal_doubleCover_equiv C hp D hD hn
  exact ⟨e, (congrArg (fun x : spinGroup Q ↦ (x : CliffordAlgebra Q)) hez).trans hz,
    fun x ↦ (congrArg Subtype.val (he x)).symm.trans (hx (e x))⟩

end CoverComparison

end Langlands.RealCoveringGroups
