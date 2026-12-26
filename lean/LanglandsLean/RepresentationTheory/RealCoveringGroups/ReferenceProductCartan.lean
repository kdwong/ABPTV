import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSplitCentralFactor
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CommonCoverCartanCompactIdentity

/-! # The Cartan and the involution of the reference product -/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator

local instance (priority := 2000) referenceBlockMatrixTopology
    {ι : Type*} [Fintype ι] [DecidableEq ι] : TopologicalSpace (Matrix ι ι ℝ) :=
  let n : NormedAddCommGroup (Matrix ι ι ℝ) := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

section Product

variable {ι κ E F X Y G H : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] {I : ModelWithCorners ℝ E X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Y] {J : ModelWithCorners ℝ F Y}
  [Group G] [TopologicalSpace G] [ChartedSpace X G]
  [Group H] [TopologicalSpace H] [ChartedSpace Y H]

local notation "A" => Matrix ι ι ℝ
local notation "B" => Matrix κ κ ℝ
local notation "D" => Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ

private def diagonalBlocks : (A × B) →ₗ[ℝ] D where
  toFun p := fromBlocks p.1 0 0 p.2
  map_add' x y := by
    change fromBlocks (x.1 + y.1) 0 0 (x.2 + y.2) =
      fromBlocks x.1 0 0 x.2 + fromBlocks y.1 0 0 y.2
    rw [fromBlocks_add, zero_add, zero_add]
  map_smul' c x := by
    change fromBlocks (c • x.1) 0 0 (c • x.2) = c • fromBlocks x.1 0 0 x.2
    rw [fromBlocks_smul, smul_zero, smul_zero]

/-- The block diagonal representation of the product is faithful and
realizes the product involution by inverse transpose.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_product_faithfulCartanMatrix
    (θ : MulAut G) (ϑ : MulAut H) (R : G →* Aˣ) (Q : H →* Bˣ)
    (hR : ContMDiff I 𝓘(ℝ, A) ∞ (fun g ↦ (R g : A)))
    (hQ : ContMDiff J 𝓘(ℝ, B) ∞ (fun h ↦ (Q h : B)))
    (hRi : Function.Injective R) (hQi : Function.Injective Q)
    (hRθ : ∀ g, (R (θ g) : A) = (↑((R g)⁻¹) : A)ᵀ)
    (hQϑ : ∀ h, (Q (ϑ h) : B) = (↑((Q h)⁻¹) : B)ᵀ) :
    let k := Fintype.card (ι ⊕ κ)
    let M := Matrix (Fin k) (Fin k) ℝ
    ∃ U : (G × H) →* Mˣ,
      ContMDiff (I.prod J) 𝓘(ℝ, M) ∞ (fun x ↦ (U x : M)) ∧
      Function.Injective U ∧
      ∀ x, (U ((θ.prodCongr ϑ) x) : M) = (↑((U x)⁻¹) : M)ᵀ := by
  classical
  intro k M
  let S : (G × H) →* Dˣ :=
    (show (G × H) →* D from
      { toFun := fun x ↦ fromBlocks (R x.1 : A) 0 0 (Q x.2 : B)
        map_one' := by simp [fromBlocks_one]
        map_mul' := by
          intro x y
          simp [fromBlocks_multiply] }).toHomUnits
  let e : (ι ⊕ κ) ≃ Fin k := Fintype.equivFin _
  let d : D ≃ₐ[ℝ] M := Matrix.reindexAlgEquiv ℝ ℝ e
  let U := (Units.map d.toMonoidHom).comp S
  refine ⟨U, ?_, ?_, ?_⟩
  · exact d.toLinearMap.toContinuousLinearMap.contDiff.contMDiff.comp
      (diagonalBlocks.toContinuousLinearMap.contDiff.contMDiff.comp
        ((hR.comp contMDiff_fst).prodMk_space (hQ.comp contMDiff_snd)))
  · intro x y h
    have hS : (S x : D) = (S y : D) := d.injective (congrArg Units.val h)
    apply Prod.ext
    · exact hRi (Units.ext (congrArg Matrix.toBlocks₁₁ hS))
    · exact hQi (Units.ext (congrArg Matrix.toBlocks₂₂ hS))
  · intro x
    rw [← U.map_inv]
    change Matrix.reindex e e (fromBlocks (R (θ x.1) : A) 0 0 (Q (ϑ x.2) : B)) =
      (Matrix.reindex e e (fromBlocks (R (x.1⁻¹) : A) 0 0 (Q (x.2⁻¹) : B)))ᵀ
    rw [hRθ, hQϑ, R.map_inv, Q.map_inv]
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
    rcases e.symm i with a | a <;> rcases e.symm j with b | b <;> rfl

end Product

section SplitCentre

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Negation on the positive split central vector group. -/
def splitCenterInvolution : MulAut (Multiplicative V) where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' x y := by rw [_root_.mul_inv_rev, mul_comm]

attribute [local instance] realVectorGroupChartedSpace realVectorGroupLieGroup

theorem contMDiff_splitCenterInvolution :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (splitCenterInvolution V) :=
  contMDiff_inv 𝓘(ℝ, V) ∞

/-- The fixed subgroup of the positive split centre is trivial.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem cartanFixedSubgroup_splitCenterInvolution :
    cartanFixedSubgroup (splitCenterInvolution V) = ⊥ := by
  apply bot_unique
  intro x hx
  change x⁻¹ = x at hx
  have hx' : -x.toAdd = x.toAdd := congrArg Multiplicative.toAdd hx
  have ht : (2 : ℝ) • x.toAdd = 0 := by
    rw [two_smul]
    exact (congrArg (fun z ↦ z + x.toAdd) hx'.symm).trans (neg_add_cancel _)
  change x = 1
  exact congrArg Multiplicative.ofAdd ((smul_eq_zero.mp ht).resolve_left (by norm_num))

/-- Coordinatewise exponentiation gives a faithful smooth positive
diagonal representation of the split central vector group.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_splitCenter_faithfulCartanMatrix (n : ℕ) :
    let V := Fin n → ℝ
    let M := Matrix (Fin n) (Fin n) ℝ
    ∃ R : Multiplicative V →* Mˣ,
      ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, M) ∞ (fun x ↦ (R x : M)) ∧
      Function.Injective R ∧
      ∀ x, (R (splitCenterInvolution V x) : M) = (↑((R x)⁻¹) : M)ᵀ := by
  intro V M
  let R : Multiplicative V →* Mˣ :=
    (show Multiplicative V →* M from
      { toFun := fun x ↦ diagonal (fun i ↦ Real.exp (x.toAdd i))
        map_one' := by
          change diagonal (fun _ : Fin n ↦ Real.exp 0) = 1
          simp only [Real.exp_zero, diagonal_one]
        map_mul' := by
          intro x y
          change diagonal (fun i ↦ Real.exp (x.toAdd i + y.toAdd i)) =
            diagonal (fun i ↦ Real.exp (x.toAdd i)) * diagonal (fun i ↦ Real.exp (y.toAdd i))
          rw [diagonal_mul_diagonal]
          exact congrArg diagonal (funext fun i ↦ Real.exp_add (x.toAdd i) (y.toAdd i)) }).toHomUnits
  refine ⟨R, ?_, ?_, ?_⟩
  · change ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, M) ∞
      (fun x : V ↦ diagonal (fun i ↦ Real.exp (x i)))
    let d := Matrix.diagonalLinearMap (Fin n) ℝ ℝ
    exact (d.toContinuousLinearMap.contDiff.comp (contDiff_pi.mpr fun i ↦
      Real.contDiff_exp.comp (ContinuousLinearMap.proj i).contDiff)).contMDiff
  · intro x y h
    have hd := congrArg (fun z : Mˣ ↦ (z : M).diag) h
    change (diagonal (fun i ↦ Real.exp (x.toAdd i))).diag =
      (diagonal (fun i ↦ Real.exp (y.toAdd i))).diag at hd
    rw [diag_diagonal, diag_diagonal] at hd
    exact congrArg Multiplicative.ofAdd
      (funext fun i ↦ Real.exp_injective (congrFun hd i))
  · intro x
    rw [← R.map_inv]
    change diagonal (fun i ↦ Real.exp (x⁻¹.toAdd i)) =
      (diagonal (fun i ↦ Real.exp (x⁻¹.toAdd i)))ᵀ
    rw [diagonal_transpose]

end SplitCentre

end

open LieGroups
open scoped ContDiff Manifold

/-- The literal compact subgroup product carries the transported
product Lie structure under its canonical coordinate isomorphism.

Blueprint: unitary_shimura.product_spherical_petite_classification
-/
theorem exists_productCompactLieStructure
    {G H E F X Y : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [T2Space G] [T2Space H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Y]
    (I : ModelWithCorners ℝ E X) (J : ModelWithCorners ℝ F Y)
    (K : Subgroup G) (L : Subgroup H)
    [ChartedSpace X K] [LieGroup I ∞ K] [CompactSpace K]
    [ChartedSpace Y L] [LieGroup J ∞ L] [CompactSpace L] :
    CompactSpace ↥(K.prod L) ∧
      ∃ c : ChartedSpace (ModelProd X Y) ↥(K.prod L),
        let := c
        LieGroup (I.prod J) ∞ ↥(K.prod L) ∧
          ContMDiff (I.prod J) (I.prod J) ∞ (K.prodEquiv L) ∧
          ContMDiff (I.prod J) (I.prod J) ∞ (K.prodEquiv L).symm := by
  let e := K.prodEquiv L
  have he : Continuous e.symm :=
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  obtain ⟨c, hLie, hs, hi⟩ :=
    exists_lieGroup_chartedSpace_of_compact_mulEquiv (I := I.prod J) e.symm he
  exact ⟨e.symm.surjective.compactSpace he, c, hLie, hi, hs⟩

section Product

variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [Group H] [TopologicalSpace H] [ChartedSpace F H] [LieGroup 𝓘(ℝ, F) ∞ H]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)
local notation "Iₚ" => ModelWithCorners.prod I J
local notation "𝔤" => GroupLieAlgebra I G
local notation "𝔥" => GroupLieAlgebra J H
local notation "𝔭" => GroupLieAlgebra Iₚ (G × H)

/-- The two projection differentials identify the product tangent Lie algebra.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
def groupLieAlgebraProdEquiv : 𝔭 ≃ₗ⁅ℝ⁆ (𝔤 × 𝔥) := by
  let p : 𝔭 →ₗ⁅ℝ⁆ (𝔤 × 𝔥) :=
    (productSourceLieHom («I» := I) («J» := J)).prod (productTargetLieHom («I» := I) («J» := J))
  have hp (v : 𝔭) : p v = (v.1, v.2) :=
    Prod.ext (productSourceLieHom_apply v) (productTargetLieHom_apply v)
  refine LieEquiv.ofBijective p ⟨?_, fun w ↦ ⟨(w.1, w.2), hp _⟩⟩
  intro v w h
  rw [hp v, hp w] at h
  exact Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

@[simp]
theorem groupLieAlgebraProdEquiv_apply (v : 𝔭) :
    groupLieAlgebraProdEquiv v = (v.1, v.2) := by
  change (productSourceLieHom («I» := I) («J» := J) v,
    productTargetLieHom («I» := I) («J» := J) v) = (v.1, v.2)
  rw [productSourceLieHom_apply, productTargetLieHom_apply]
  rfl

/-- The differential of the product automorphism acts by the two factor
differentials.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem homLieDifferential_prodCongr (θ : MulAut G) (ϑ : MulAut H)
    (hθ : ContMDiff I I ∞ θ) (hϑ : ContMDiff J J ∞ ϑ) (v : 𝔭) :
    groupLieAlgebraProdEquiv (homLieDifferential («I» := Iₚ) («J» := Iₚ)
      (θ.prodCongr ϑ).toMonoidHom v) =
      (homLieDifferential («I» := I) («J» := I) θ.toMonoidHom v.1,
        homLieDifferential («I» := J) («J» := J) ϑ.toMonoidHom v.2) := by
  let ρ := (θ.prodCongr ϑ).toMonoidHom
  have hs : ContMDiff Iₚ Iₚ ∞ ρ :=
    (hθ.comp contMDiff_fst).prodMk (hϑ.comp contMDiff_snd)
  have h₁ : (MonoidHom.fst G H).comp ρ = θ.toMonoidHom.comp (MonoidHom.fst G H) :=
    MonoidHom.ext fun _ ↦ rfl
  have h₂ : (MonoidHom.snd G H).comp ρ = ϑ.toMonoidHom.comp (MonoidHom.snd G H) :=
    MonoidHom.ext fun _ ↦ rfl
  have h₁' := congrArg (fun f ↦ homLieDifferential («I» := Iₚ) («J» := I) f v) h₁
  have h₂' := congrArg (fun f ↦ homLieDifferential («I» := Iₚ) («J» := J) f v) h₂
  rw [homLieDifferential_comp ρ (MonoidHom.fst G H) hs contMDiff_fst,
    homLieDifferential_comp (MonoidHom.fst G H) θ.toMonoidHom contMDiff_fst hθ] at h₁'
  rw [homLieDifferential_comp ρ (MonoidHom.snd G H) hs contMDiff_snd,
    homLieDifferential_comp (MonoidHom.snd G H) ϑ.toMonoidHom contMDiff_snd hϑ] at h₂'
  change productSourceLieHom («I» := I) («J» := J)
    (homLieDifferential («I» := Iₚ) («J» := Iₚ) ρ v) =
      homLieDifferential («I» := I) («J» := I) θ.toMonoidHom
        (productSourceLieHom («I» := I) («J» := J) v) at h₁'
  change productTargetLieHom («I» := I) («J» := J)
    (homLieDifferential («I» := Iₚ) («J» := Iₚ) ρ v) =
      homLieDifferential («I» := J) («J» := J) ϑ.toMonoidHom
        (productTargetLieHom («I» := I) («J» := J) v) at h₂'
  rw [groupLieAlgebraProdEquiv_apply]
  apply Prod.ext
  · rw [productSourceLieHom_apply, productSourceLieHom_apply] at h₁'
    exact h₁'
  · rw [productTargetLieHom_apply, productTargetLieHom_apply] at h₂'
    exact h₂'

/-- The product fixed subgroup is the product of the fixed subgroups.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem cartanFixedSubgroup_prodCongr (θ : MulAut G) (ϑ : MulAut H) :
    cartanFixedSubgroup (θ.prodCongr ϑ) =
      (cartanFixedSubgroup θ).prod (cartanFixedSubgroup ϑ) := by
  ext x
  change (θ x.1, ϑ x.2) = x ↔ θ x.1 = x.1 ∧ ϑ x.2 = x.2
  exact Prod.ext_iff

variable [T2Space G] [T2Space H]

private theorem lieGroupExp_prod (v : 𝔭) :
    lieGroupExp («I» := Iₚ) v = (lieGroupExp («I» := I) v.1, lieGroupExp («I» := J) v.2) := by
  apply Prod.ext
  · have h := lieGroupExp_naturality («I» := Iₚ) («J» := I)
      (MonoidHom.fst G H) contMDiff_fst v
    change (lieGroupExp («I» := Iₚ) v).1 =
      lieGroupExp («I» := I) (productSourceLieHom («I» := I) («J» := J) v) at h
    simpa only [productSourceLieHom_apply] using h
  · have h := lieGroupExp_naturality («I» := Iₚ) («J» := J)
      (MonoidHom.snd G H) contMDiff_snd v
    change (lieGroupExp («I» := Iₚ) v).2 =
      lieGroupExp («I» := J) (productTargetLieHom («I» := I) («J» := J) v) at h
    simpa only [productTargetLieHom_apply] using h

/-- Centralizing the product Cartan exponential subgroup is equivalent
to centralizing its factor exponential subgroups.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem centralizer_exponentialSubgroup_prod (a : Submodule ℝ 𝔤) (b : Submodule ℝ 𝔥) :
    let e : 𝔭 ≃ₗ⁅ℝ⁆ (𝔤 × 𝔥) := groupLieAlgebraProdEquiv
    Subgroup.centralizer (exponentialSubgroup (M := Iₚ) ((a.prod b).comap e.toLinearMap) :
      Set (G × H)) =
    (Subgroup.centralizer (exponentialSubgroup (M := I) a : Set G)).prod
      (Subgroup.centralizer (exponentialSubgroup (M := J) b : Set H)) := by
  intro e
  let X := (lieGroupExp («I» := I)) '' (a : Set 𝔤)
  let Y := (lieGroupExp («I» := J)) '' (b : Set 𝔥)
  have he (v : 𝔭) : v ∈ (a.prod b).comap e.toLinearMap ↔ v.1 ∈ a ∧ v.2 ∈ b := by
    change e v ∈ a.prod b ↔ _
    rw [show e v = (v.1, v.2) from groupLieAlgebraProdEquiv_apply v]
    rfl
  have hset : (lieGroupExp («I» := Iₚ)) '' (((a.prod b).comap e.toLinearMap) : Set 𝔭) =
      X ×ˢ Y := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨hv₁, hv₂⟩ := (he v).mp hv
      rw [lieGroupExp_prod]
      exact ⟨⟨v.1, hv₁, rfl⟩, ⟨v.2, hv₂, rfl⟩⟩
    · rintro ⟨⟨v, hv, h₁⟩, ⟨w, hw, h₂⟩⟩
      let u : 𝔭 := (v, w)
      refine ⟨u, (he u).mpr ⟨hv, hw⟩, ?_⟩
      rw [lieGroupExp_prod (E := E) (F := F) (G := G) (H := H)]
      exact Prod.ext h₁ h₂
  simp only [exponentialSubgroup, Subgroup.centralizer_closure, hset]
  exact SetLike.coe_injective (Set.centralizer_prod
    (show X.Nonempty from ⟨_, 0, a.zero_mem, rfl⟩)
    (show Y.Nonempty from ⟨_, 0, b.zero_mem, rfl⟩))

end Product

end Langlands.RealCoveringGroups
