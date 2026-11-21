import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactLieGroupImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixReferenceIntegration

/-! # The compact matrix subgroup of the reference group -/

noncomputable section

open LieGroups Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

variable {ι E F G K : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [Group K] [TopologicalSpace K] [T2Space K] [ConnectedSpace K] [CompactSpace K]
  [ChartedSpace F K] [LieGroup 𝓘(ℝ, F) ∞ K]

local notation "M" => Matrix ι ι ℝ
local notation "Iₘ" => 𝓘(ℝ, M)
local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)
local instance (priority := 2000) referenceCompactMatrixTopology : TopologicalSpace M :=
  let n : NormedAddCommGroup M := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
local instance referenceCompactMatrixComplete : CompleteSpace M := FiniteDimensional.complete ℝ _
attribute [local instance] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
/-- A smooth matrix homomorphism with differential in the reference
matrix Lie algebra lifts to the faithful reference group.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_referenceMatrixHom
    (l : LieSubalgebra ℝ M) (R : G →* Mˣ) (hR : ContMDiff I Iₘ ∞ R)
    (hRi : Function.Injective R)
    (d : GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ l)
    (hd : ∀ v, (d v : M) = matrixGroupLieDifferential R hR v)
    (Q : K →* Mˣ) (hQ : ContMDiff J Iₘ ∞ Q)
    (hLie : ∀ v, matrixGroupLieDifferential Q hQ v ∈ l) :
    ∃ (q : K →* G) (hq : ContMDiff J I ∞ q), R.comp q = Q ∧
      ∀ v, (d (homLieDifferential («I» := J) («J» := I) q v) : M) =
        matrixGroupLieDifferential Q hQ v := by
  let D := matrixGroupLieDifferential Q hQ
  let f : GroupLieAlgebra J K →ₗ⁅ℝ⁆ l :=
    { toFun := fun v ↦ ⟨D v, hLie v⟩
      map_add' := fun v w ↦ Subtype.ext (D.map_add v w)
      map_smul' := fun t v ↦ Subtype.ext (D.map_smul t v)
      map_lie' := fun {v w} ↦ Subtype.ext (D.map_lie v w) }
  let φ := d.symm.toLieHom.comp f
  have hφ (v : GroupLieAlgebra J K) :
      homLieDifferential («I» := I) («J» := Iₘ) R (φ v) =
        homLieDifferential («I» := J) («J» := Iₘ) Q v := by
    apply (unitsLieAlgebraEquiv (A := M)).injective
    change matrixGroupLieDifferential R hR (d.symm (f v)) = D v
    rw [← hd]
    exact congrArg Subtype.val (d.apply_symm_apply (f v))
  obtain ⟨q, hq, heq, hdiff⟩ := exists_smoothHom_lift_of_injective R hR hRi Q hQ φ hφ
  refine ⟨q, hq, heq, fun v ↦ ?_⟩
  rw [hdiff]
  exact congrArg Subtype.val (d.apply_symm_apply (f v))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- A faithful compact matrix group with the indicated tangent
subalgebra gives the compact structure on its actual reference
subgroup. Both directions of the compact identification are smooth.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_referenceCompact_lieStructure
    (l : LieSubalgebra ℝ M) (R : G →* Mˣ) (hR : ContMDiff I Iₘ ∞ R)
    (hRi : Function.Injective R)
    (d : GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ l)
    (hd : ∀ v, (d v : M) = matrixGroupLieDifferential R hR v)
    (N : Subgroup G) (Q : K →* Mˣ) (hQ : ContMDiff J Iₘ ∞ Q) (hQi : Function.Injective Q)
    (hN : N.map R = Q.range)
    (hLie : ∀ v, matrixGroupLieDifferential Q hQ v ∈ l) :
    CompactSpace N ∧ ConnectedSpace N ∧
    ∃ (c : ChartedSpace F N) (e : K ≃* N),
      letI := c
      LieGroup J ∞ N ∧ ContMDiff J J ∞ e ∧ ContMDiff J J ∞ e.symm ∧
        ContMDiff J I ∞ N.subtype ∧ ∀ x, R (e x).val = Q x := by
  obtain ⟨q, hq, heq, _⟩ := exists_referenceMatrixHom l R hR hRi d hd Q hQ hLie
  have hqQ (x : K) : R (q x) = Q x := DFunLike.congr_fun heq x
  have hqN (x : K) : q x ∈ N := by
    have hm : R (q x) ∈ N.map R := by
      rw [hN, hqQ]
      exact ⟨x, rfl⟩
    obtain ⟨y, hy, hxy⟩ := hm
    rwa [← hRi hxy]
  let q₀ := q.codRestrict N hqN
  have hbij : Function.Bijective q₀ := by
    constructor
    · intro x y h
      apply hQi
      exact (hqQ x).symm.trans ((congrArg (fun z : N ↦ R z.val) h).trans (hqQ y))
    · intro y
      have hm : R y.val ∈ Q.range := hN ▸
        (show R y.val ∈ N.map R from ⟨y.val, y.property, rfl⟩)
      obtain ⟨x, hx⟩ := hm
      exact ⟨x, Subtype.ext (hRi ((hqQ x).trans hx))⟩
  let e := MulEquiv.ofBijective q₀ hbij
  have he : Continuous e := hq.continuous.subtype_mk hqN
  obtain ⟨c, hLg, hs, hi⟩ := exists_lieGroup_chartedSpace_of_compact_mulEquiv («I» := J) e he
  letI := c
  letI := hLg
  have hin : ContMDiff J I ∞ N.subtype := by
    apply (hq.comp hi).congr
    intro y
    exact (congrArg Subtype.val (e.apply_symm_apply y)).symm
  exact ⟨e.surjective.compactSpace he, e.surjective.connectedSpace he,
    c, e, hLg, hs, hi, hin, hqQ⟩

end Langlands.RealCoveringGroups
