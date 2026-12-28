import LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.LieRegularity
import LieGroups.GraphIntegrationLocalDiffeomorph
import LieGroups.HomomorphismUniqueness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixGroupLieDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixInverseTransposeDifferential
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactLieGroupImage

/-! # The compact matrix subgroup of the reference group -/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open LieGroups
open scoped ContDiff Manifold

variable {E F V G H K : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [Group G] [TopologicalSpace G] [T2Space G] [ConnectedSpace G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [Group H] [TopologicalSpace H] [T2Space H]
  [ChartedSpace F H] [LieGroup 𝓘(ℝ, F) ∞ H]
  [Group K] [TopologicalSpace K] [T2Space K]
  [ChartedSpace V K] [LieGroup 𝓘(ℝ, V) ∞ K]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)
local notation "L" => 𝓘(ℝ, V)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- A smooth homomorphism from a connected Lie group lifts through a
faithful smooth homomorphism when its Lie homomorphism factors there.
The lift has the specified differential.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_smoothHom_lift_of_injective
    (p : H →* K) (hp : ContMDiff J L ∞ p) (hpi : Function.Injective p)
    (r : G →* K) (hr : ContMDiff I L ∞ r)
    (φ : GroupLieAlgebra I G →ₗ⁅ℝ⁆ GroupLieAlgebra J H)
    (hφ : ∀ v, homLieDifferential («I» := J) («J» := L) p (φ v) =
      homLieDifferential («I» := I) («J» := L) r v) :
    ∃ q : G →* H, ContMDiff I J ∞ q ∧ p.comp q = r ∧
      ∀ v, homLieDifferential («I» := I) («J» := J) q v = φ v := by
  obtain ⟨A⟩ := nonempty_lieHomomorphismGraphIntegration φ
  let Iₐ := 𝓘(ℝ, lieSubalgebraModelSubmodule (lieHomomorphismGraph φ))
  let a := A.sourceHom
  let b := A.targetHom
  have ha : ContMDiff Iₐ I ∞ a := A.contMDiff_sourceHom
  have hb : ContMDiff Iₐ J ∞ b := A.contMDiff_targetHom
  have hcomm : p.comp b = r.comp a := by
    apply hom_eq_of_homLieDifferential_eq (p.comp b) (r.comp a) (hp.comp hb) (hr.comp ha)
    ext v
    rw [homLieDifferential_comp b p hb hp, homLieDifferential_comp a r ha hr,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change homLieDifferential («I» := J) («J» := L) p
      (homLieDifferential («I» := Iₐ) («J» := J) A.targetHom v) =
        homLieDifferential («I» := I) («J» := L) r
          (homLieDifferential («I» := Iₐ) («J» := I) A.sourceHom v)
    rw [A.differential_relation, hφ]
  have hbi : Function.Bijective a := by
    refine ⟨?_, A.sourceHom_surjective⟩
    intro x y hxy
    apply A.presentation.injective
    apply Prod.ext
    · exact hxy
    · apply hpi
      calc
        p (b x) = r (a x) := DFunLike.congr_fun hcomm x
        _ = r (a y) := congrArg r hxy
        _ = p (b y) := (DFunLike.congr_fun hcomm y).symm
  let e := MulEquiv.ofBijective a hbi
  let D := A.isLocalDiffeomorph_sourceHom.diffeomorphOfBijective hbi
  have hE : ContMDiff Iₐ I ∞ e := ha
  have hE' : ContMDiff I Iₐ ∞ e.symm := by
    have heq : (fun x ↦ e.symm x) = D.symm := by
      funext x
      apply hbi.injective
      exact (e.apply_symm_apply x).trans (D.apply_symm_apply x).symm
    change ContMDiff I Iₐ ∞ (fun x ↦ e.symm x)
    rw [heq]
    exact D.contMDiff_invFun
  let q := b.comp e.symm.toMonoidHom
  refine ⟨q, hb.comp hE', ?_, ?_⟩
  · ext x
    change p (b (e.symm x)) = r x
    rw [show p (b (e.symm x)) = r (e (e.symm x)) from DFunLike.congr_fun hcomm _,
      e.apply_symm_apply]
  · intro v
    change homLieDifferential («I» := I) («J» := J) (b.comp e.symm.toMonoidHom) v = φ v
    rw [homLieDifferential_comp e.symm.toMonoidHom b hE' hb, ContinuousLinearMap.comp_apply]
    change homLieDifferential («I» := Iₐ) («J» := J) A.targetHom
      (homLieDifferential («I» := I) («J» := Iₐ) e.symm.toMonoidHom v) = φ v
    rw [A.differential_relation]
    have hinv := congrArg (fun T : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G ↦ T v)
      (homLieDifferential_symm_comp («I» := I) («J» := Iₐ) e.symm hE' hE)
    change homLieDifferential («I» := Iₐ) («J» := I) A.sourceHom
      (homLieDifferential («I» := I) («J» := Iₐ) e.symm.toMonoidHom v) = v at hinv
    rw [hinv]

end

section

open LieGroups Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "M" => Matrix ι ι ℝ
local notation "Iₘ" => 𝓘(ℝ, M)

attribute [local instance] LieRing.ofAssociativeRing
local instance (priority := 2000) referenceMatrixTopology : TopologicalSpace M :=
  let n : NormedAddCommGroup M := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
local instance referenceMatrixComplete : CompleteSpace M := FiniteDimensional.complete ℝ _

private def inverseTransposeUnit (x : Mˣ) : Mˣ where
  val := (↑x⁻¹ : M)ᵀ
  inv := (x : M)ᵀ
  val_inv := by rw [← transpose_mul, Units.mul_inv, transpose_one]
  inv_val := by rw [← transpose_mul, Units.inv_mul, transpose_one]

private theorem inverseTransposeUnit_involutive : Function.Involutive
    (inverseTransposeUnit (ι := ι)) := by
  intro x
  apply Units.ext
  exact transpose_transpose (x : M)

private def matrixUnitsInverseTranspose : MulAut Mˣ where
  toFun := inverseTransposeUnit
  invFun := inverseTransposeUnit
  left_inv := inverseTransposeUnit_involutive
  right_inv := inverseTransposeUnit_involutive
  map_mul' x y := by
    apply Units.ext
    change (↑((x * y)⁻¹) : M)ᵀ = (↑x⁻¹ : M)ᵀ * (↑y⁻¹ : M)ᵀ
    rw [_root_.mul_inv_rev, Units.val_mul, transpose_mul]

private theorem contMDiff_matrixUnitsInverseTranspose :
    ContMDiff Iₘ Iₘ ∞ (matrixUnitsInverseTranspose (ι := ι)) := by
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  let T := (Matrix.transposeLinearEquiv ι ι ℝ ℝ).toLinearMap.toContinuousLinearMap
  change ContMDiff Iₘ Iₘ ∞ (fun x : Mˣ ↦ T (↑x⁻¹ : M))
  exact T.contDiff.contMDiff.comp
    (Units.contMDiff_val.comp (contMDiff_inv Iₘ ∞))

private theorem unitsLieAlgebraEquiv_inverseTranspose_differential
    (v : GroupLieAlgebra Iₘ Mˣ) :
    unitsLieAlgebraEquiv (A := M)
      (homLieDifferential (I := Iₘ) (J := Iₘ) matrixUnitsInverseTranspose.toMonoidHom v) =
        -(unitsLieAlgebraEquiv (A := M) v)ᵀ := by
  let τ := matrixUnitsInverseTranspose (ι := ι)
  let T := (Matrix.transposeLinearEquiv ι ι ℝ ℝ).toLinearMap.toContinuousLinearMap
  have hu (z : GroupLieAlgebra Iₘ Mˣ) : unitsLieAlgebraEquiv (A := M) z =
      mfderiv Iₘ Iₘ (fun x : Mˣ ↦ (x : M)) 1 z :=
    DFunLike.congr_fun (LieGroups.units_lieAlgebraModelEquiv_eq_mfderiv_val (A := M)) z
  rw [hu, hu]
  exact mfderiv_comp_inv_linear (I := Iₘ) (fun x : Mˣ ↦ (x : M)) Units.contMDiff_val T
    τ contMDiff_matrixUnitsInverseTranspose (map_one τ) (fun _ ↦ rfl) v

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- A matrix Lie algebra stable under negative transpose has a connected
faithful realization whose involution and Lie differential are the
specified ones.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_matrixReferenceIntegration
    (l : LieSubalgebra ℝ M) (ξ : l ≃ₗ⁅ℝ⁆ l)
    (hξ : ∀ X : l, (ξ X : M) = -(X : M)ᵀ) :
    let u := unitsLieAlgebraEquiv (A := M)
    let s := l.comap u.toLieHom
    ∃ C : LieSubalgebraIntegration s,
      let I := 𝓘(ℝ, lieSubalgebraModelSubmodule s)
      let R := C.presentation.toMonoidHom
      ∃ (d : GroupLieAlgebra I C.Carrier ≃ₗ⁅ℝ⁆ l) (θ : MulAut C.Carrier),
        (∀ v, (d v : M) = u (homLieDifferential (I := I) (J := Iₘ) R v)) ∧
        ContMDiff I I ∞ θ ∧ Function.Involutive θ ∧
        (∀ x, (R (θ x) : M) = (↑((R x)⁻¹) : M)ᵀ) ∧
        ∀ v, d (homLieDifferential (I := I) (J := I) θ.toMonoidHom v) = ξ (d v) := by
  intro u s
  obtain ⟨C⟩ := nonempty_lieSubalgebraIntegration s
  let I := 𝓘(ℝ, lieSubalgebraModelSubmodule s)
  let R := C.presentation.toMonoidHom
  have hR : ContMDiff I Iₘ ∞ R := C.presentation.contMDiff
  let : CompleteSpace (lieSubalgebraModelSubmodule s) := FiniteDimensional.complete ℝ _
  let d₀ := matrixGroupLieDifferential R hR
  have hm (v : GroupLieAlgebra I C.Carrier) :
      homLieDifferential (I := I) (J := Iₘ) R v ∈ C.presentation.lieAlgebra := ⟨v, rfl⟩
  have hm' (v : GroupLieAlgebra I C.Carrier) : d₀ v ∈ l := by
    have h := hm v
    rw [C.lieAlgebra_eq] at h
    exact h
  let d₁ : GroupLieAlgebra I C.Carrier →ₗ⁅ℝ⁆ l :=
    { toFun := fun v ↦ ⟨d₀ v, hm' v⟩
      map_add' := fun x y ↦ Subtype.ext (map_add d₀ x y)
      map_smul' := fun c x ↦ Subtype.ext (map_smul d₀ c x)
      map_lie' := fun {x y} ↦ Subtype.ext (d₀.map_lie x y) }
  have hbi : Function.Bijective d₁ := by
    constructor
    · intro v w h
      apply C.presentation.homLieDifferential_injective
      apply u.injective
      exact congrArg Subtype.val h
    · intro X
      have h : u.symm (X : M) ∈ C.presentation.lieAlgebra := by
        rw [C.lieAlgebra_eq]
        change u (u.symm (X : M)) ∈ l
        simpa only [LieEquiv.apply_symm_apply] using X.property
      obtain ⟨v, hv⟩ := (C.presentation.mem_lieAlgebra _).mp h
      exact ⟨v, Subtype.ext ((congrArg u hv).trans (u.apply_symm_apply _))⟩
  let d := LieEquiv.ofBijective d₁ hbi
  let τ := matrixUnitsInverseTranspose (ι := ι)
  let r := τ.toMonoidHom.comp R
  have hr : ContMDiff I Iₘ ∞ r := contMDiff_matrixUnitsInverseTranspose.comp hR
  let φ := d.symm.toLieHom.comp (ξ.toLieHom.comp d.toLieHom)
  have hφ' (v : GroupLieAlgebra I C.Carrier) : d (φ v) = ξ (d v) :=
    d.apply_symm_apply _
  have hφ (v : GroupLieAlgebra I C.Carrier) :
      homLieDifferential (I := I) (J := Iₘ) R (φ v) =
        homLieDifferential (I := I) (J := Iₘ) r v := by
    apply u.injective
    change u (homLieDifferential (I := I) (J := Iₘ) R (φ v)) =
      u (homLieDifferential (I := I) (J := Iₘ) (τ.toMonoidHom.comp R) v)
    rw [homLieDifferential_comp R τ.toMonoidHom hR contMDiff_matrixUnitsInverseTranspose,
      ContinuousLinearMap.comp_apply, unitsLieAlgebraEquiv_inverseTranspose_differential]
    change (d (φ v) : M) = -(d v : M)ᵀ
    rw [hφ']
    exact hξ _
  obtain ⟨q, hq, he, hd⟩ :=
    exists_smoothHom_lift_of_injective R hR C.presentation.injective r hr φ hφ
  have hqR (x : C.Carrier) : R (q x) = τ (R x) := DFunLike.congr_fun he x
  have hinv : Function.Involutive q := by
    intro x
    apply C.presentation.injective
    rw [hqR, hqR]
    exact inverseTransposeUnit_involutive _
  let θ : MulAut C.Carrier :=
    { toFun := q, invFun := q, left_inv := hinv, right_inv := hinv, map_mul' := q.map_mul }
  refine ⟨C, d, θ, fun _ ↦ rfl, hq, hinv, ?_, ?_⟩
  · intro x
    exact congrArg Units.val (hqR x)
  · intro v
    change d (homLieDifferential (I := I) (J := I) q v) = ξ (d v)
    rw [hd]
    exact hφ' v

end

open LieGroups Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator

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
