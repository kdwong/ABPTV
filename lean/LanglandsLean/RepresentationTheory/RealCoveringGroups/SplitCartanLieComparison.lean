import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCartanEmbedded
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCartanPositivity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicAdjointComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricTorusZeroWeight

/-!
# The split Cartan and its algebraic roots in the real Lie algebra

The home entry is `unitary_shimura.algebraic_cartan_lie_comparison`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Topology Opposite Module
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori LieAlgebra
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj ContDiff Manifold MonoidalCategory

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "E" Y:arg => (Fin (realPointsDimension (Over.left (Grp.X Y))) → ℝ)
local notation "Chart" Y:arg => 𝓘(ℝ, E Y)

local instance (Y : Grp (Over (Spec R))) : Y.X.left.Over (Spec R) := ⟨Y.X.hom⟩
local instance (Y : Grp (Over (Spec R))) : GrpObj (Y.X.left.asOver (Spec R)) := Y.grp
local instance (Y : Grp (Over (Spec R))) : TopologicalSpace (S ⟶ Y.X) :=
  realPointsTopology Y.X.left
local instance (Y : Grp (Over (Spec R))) [h : Smooth Y.X.hom] :
    Smooth (Y.X.left ↘ Spec R) := h
local instance (Y : Grp (Over (Spec R))) [IsAffine Y.X.left] [Smooth Y.X.hom] :
    ChartedSpace (E Y) (S ⟶ Y.X) := realPointsChartedSpace Y.X.left
local instance (Y : Grp (Over (Spec R))) [IsAffine Y.X.left] [Smooth Y.X.hom] :
    LieGroup (Chart Y) ∞ (S ⟶ Y.X) := realPoints_lieGroup Y.X.left
local instance (Y : Grp (Over (Spec R))) [IsAffine Y.X.left] :
    T2Space (S ⟶ Y.X) := realPoints_t2Space Y.X.left
local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

section Prescribed

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
variable [ChartedSpace W (S ⟶ G.X)] [LieGroup 𝓘(ℝ, W) ∞ (S ⟶ G.X)]

local notation "J₁" => 𝓘(ℝ, W)
local notation "V" => GroupLieAlgebra J₁ (S ⟶ G.X)
local notation "V₀" => GroupLieAlgebra (Chart G) (S ⟶ G.X)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_prescribed_cartanDifferential
    [GeometricallyConnected (G.X.left ↘ Spec R)]
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
    (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z}) :
    ∃ dθ : V ≃ₗ⁅ℝ⁆ V, ContMDiff J₁ J₁ ∞ θ ∧
      (∀ X, dθ X = mfderiv J₁ J₁ θ (1 : S ⟶ G.X) X) ∧
      Function.Involutive (derivedLieEquiv dθ) ∧
      (cartanForm (derivedLieEquiv dθ)).toQuadraticMap.PosDef ∧ HasCentralRadical ℝ V := by
  let k := ϑ.hom.hom.left
  let : k.IsOver (Spec R) := ⟨Over.w ϑ.hom.hom⟩
  let : IsMonHom (k.asOver (Spec R)) := inferInstanceAs (IsMonHom ϑ.hom.hom)
  have hcont : Continuous θ := by
    rw [show (θ : (S ⟶ G.X) → (S ⟶ G.X)) = realPointsMap k from funext hθ]
    exact continuous_realPointsMap k
  have hs : ContMDiff J₁ J₁ ∞ θ := TauCeti.Lie.contMDiff_of_continuous_monoidHom θ hcont
  have hinv : Function.Involutive θ := by
    intro x
    rw [hθ, hθ, Category.assoc, ← Grp.comp_hom_hom, hϑ, Grp.id_hom_hom, Category.comp_id]
  have hsi : ContMDiff J₁ J₁ ∞ θ.symm := by
    rw [show (θ.symm : (S ⟶ G.X) → (S ⟶ G.X)) = θ from funext (fun x ↦
      θ.injective ((θ.apply_symm_apply x).trans (hinv x).symm))]
    exact hs
  let dθ := mulAutDifferential θ hs hsi
  let : IsAlgebraicGroup G.X.left (Spec R) := {
    toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
    toLocallyOfFiniteType := inferInstance }
  have hsep := compactRealForm_separates_of_complexification_isDomain G.X.left ϑ hϑ
    (isDomain_complexification_of_geometricallyConnected G.X.left)
  obtain ⟨n, f, Q, _, hcont, hinj, hρ⟩ :=
    exists_faithful_cartanMatrix_of_compact_realForm_of_separates G.X.left ϑ hc hsep
  let ρ := (MulAut.conj Q).toMonoidHom.comp (generalLinearRealPointHom G.X.left n f)
  have hp : (cartanForm (derivedLieEquiv dθ)).toQuadraticMap.PosDef :=
    posDef_derived_cartanForm_of_faithful_group θ hs hsi ρ hinj hcont fun x ↦ by
      rw [hθ]
      exact hρ x
  let : FiniteDimensional ℝ V := ‹FiniteDimensional ℝ W›
  exact ⟨dθ, hs, fun _ ↦ rfl, derivedLieEquiv_involutive dθ (mfderiv_one_involutive θ hs hinv),
    hp, hasCentralRadical_of_posDef_derived_cartanForm dθ hp⟩

variable (P : Subobject G)
local notation "T" => (P : Grp (Over (Spec R)))
local notation "U" => GroupLieAlgebra (Chart T) (S ⟶ Grp.X T)
local notation "Ξ" => CharacterGroup R T

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The original embedded split Cartan and the correspondence of its algebraic
and Lie roots in the prescribed real Lie group structure.

Blueprint: unitary_shimura.algebraic_cartan_lie_comparison
-/
theorem exists_splitCartan_lie_comparison
    [GeometricallyConnected (G.X.left ↘ Spec R)]
    (hP : IsGeometricMaximalTorus ℝ ℂ G P) (hT : IsSplitTorus ℝ T)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
    (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom) (B : Subgroup (S ⟶ G.X))
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G P S)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z}) :
    let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    let : IsAffine (T).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth (T).X.hom := hT.smooth
    let : Scheme.Hom.IsOver P.arrow.hom.hom.left (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
    let i : (S ⟶ (T).X) →* (S ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op S)).hom
    let A := borelThetaIntersection θ B
    ∃ (n : ℕ) (c : ChartedSpace (Fin n → ℝ) A),
      let := c
      let K := 𝓘(ℝ, Fin n → ℝ)
      ∃ (hLie : LieGroup K ∞ A) (hj : ContMDiff K J₁ ∞ A.subtype),
        let := hLie
        IsEmbedding (A.subtype : A → (S ⟶ G.X)) ∧
        (∀ x : A, Function.Injective (mfderiv K J₁ A.subtype x)) ∧
        let dj := LieGroups.homLieHom A.subtype hj
        let a := dj.range
        ∃ (e : V₀ ≃ₗ⁅ℝ⁆ V) (eA : U ≃ₗ⁅ℝ⁆ a) (dθ : V ≃ₗ⁅ℝ⁆ V),
          (∀ X, e X = mfderiv (Chart G) J₁ id (1 : S ⟶ G.X) X) ∧
          (∀ v, ((eA v : a) : V) = mfderiv (Chart T) J₁ i (1 : S ⟶ (T).X) v) ∧
          (∀ X, dθ X = mfderiv J₁ J₁ θ (1 : S ⟶ G.X) X) ∧
          Function.Involutive (derivedLieEquiv dθ) ∧
          (cartanForm (derivedLieEquiv dθ)).toQuadraticMap.PosDef ∧ HasCentralRadical ℝ V ∧
          (∀ h : a, dθ h = -(h : V)) ∧
          ∃ (_ : a.IsCartanSubalgebra), LieModule.IsTriangularizable ℝ a V ∧
            let d (χ : Ξ) (h : a) : ℝ :=
              mvfderiv (Chart T) (fun t ↦ (characterRealUnit χ t : ℝ)) 1 (eA.symm h)
            let Φ := {χ : Ξ | χ ≠ (0 : T ⟶ 𝔾ₘ R) ∧
              ∃ X : V₀, X ≠ 0 ∧ IsAlgebraicAdjointWeight G.X.left (T).X.left
                P.arrow.hom.hom.left χ X}
            let roots := {ψ : a → ℝ | ψ ≠ 0 ∧ LieAlgebra.rootSpace a ψ ≠ ⊥}
            Set.BijOn d Φ roots ∧
              (∀ χ X, X ∈ LieAlgebra.rootSpace a (d χ) ↔
                IsAlgebraicAdjointWeight G.X.left (T).X.left P.arrow.hom.hom.left χ (e.symm X)) ∧
              ∀ ψ ∈ roots, finrank ℝ (LieAlgebra.rootSpace a ψ) = 1 ∧
                (LieAlgebra.rootSpace a ψ).toSubmodule ≤ (derivedSeries ℝ V 1).toSubmodule := by
  classical
  let : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
  let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
  let : IsAffine (T).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (T).X.hom := hT.smooth
  let : Smooth ((T).X.left ↘ Spec R) := hT.smooth
  let k := P.arrow.hom.hom.left
  let : k.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
  let : IsMonHom (k.asOver (Spec R)) := inferInstanceAs (IsMonHom P.arrow.hom.hom)
  let j : (S ⟶ (T).X) →* (S ⟶ G.X) := realPointsMap k
  let A := borelThetaIntersection θ B
  obtain ⟨n, c, hLie, _, hemb, hj, hd⟩ :=
    exists_lieGroup_borelThetaIntersection_prescribed (W := W) G P hP.1 hT ϑ hϑ θ hθ B hA hc
  let K := 𝓘(ℝ, Fin n → ℝ)
  let := c
  let := hLie
  let dj := LieGroups.homLieHom A.subtype hj
  let a := dj.range
  let : FiniteDimensional ℝ V := ‹FiniteDimensional ℝ W›
  have hg : ContMDiff (Chart G) J₁ ∞ (id : (S ⟶ G.X) → (S ⟶ G.X)) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom (MonoidHom.id _) continuous_id
  have hgi : ContMDiff J₁ (Chart G) ∞ (id : (S ⟶ G.X) → (S ⟶ G.X)) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom (MonoidHom.id _) continuous_id
  let e := LieGroups.equivLieEquiv (MulEquiv.refl (S ⟶ G.X)) hg hgi
  obtain ⟨hclosed, hj₀, _⟩ := realPointsMap_smoothClosedEmbedding (T).X.left k
  change IsClosedEmbedding j at hclosed
  change ContMDiff (Chart T) (Chart G) ∞ j at hj₀
  have hrange : A = j.range := hA
  have hmem (t : S ⟶ (T).X) : j t ∈ A := by
    rw [hrange]
    exact ⟨t, rfl⟩
  let r := j.codRestrict A hmem
  have hr : Function.Bijective r := by
    refine ⟨fun x y h ↦ hclosed.isEmbedding.injective (congrArg Subtype.val h), ?_⟩
    intro y
    have hy : (y : S ⟶ G.X) ∈ j.range := by
      rw [← hrange]
      exact y.property
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩
  let q := MulEquiv.ofBijective r hr
  have hq : ContMDiff (Chart T) K ∞ q := by
    apply TauCeti.Lie.contMDiff_of_continuous_monoidHom q
    exact hemb.continuous_iff.mpr hj₀.continuous
  have hqi : ContMDiff K (Chart T) ∞ q.symm := by
    apply TauCeti.Lie.contMDiff_of_continuous_monoidHom q.symm
    apply hclosed.isEmbedding.continuous_iff.mpr
    have heq (x : A) : j (q.symm x) = (x : S ⟶ G.X) :=
      congrArg Subtype.val (q.apply_symm_apply x)
    simpa only [Function.comp_def, heq] using (continuous_subtype_val : Continuous (A.subtype))
  let dq := LieGroups.equivLieEquiv q hq hqi
  let dj₀ := LieGroups.homLieHom j hj₀
  have hzero (X : V₀) : X ∈ dj₀.toLinearMap.range ↔ ∀ v : U, ⁅dj₀ v, X⁆ = 0 :=
    mem_range_torusDifferential_iff_lieBracket_zero_of_geometricMaximality P hP hT
      ϑ hϑ θ hθ B hA hc X
  have hdiff (v : U) : dj (dq v) = e (dj₀ v) := by
    have h₁ := LieGroups.homLieHom_comp q.toMonoidHom A.subtype hq hj
    have h₂ := LieGroups.homLieHom_comp j (MonoidHom.id (S ⟶ G.X)) hj₀ hg
    have hqj : A.subtype.comp q.toMonoidHom = j := rfl
    have hij : (MonoidHom.id (S ⟶ G.X)).comp j = j := rfl
    simp only [hqj, hij] at h₁ h₂
    exact (DFunLike.congr_fun h₁ v).symm.trans (DFunLike.congr_fun h₂ v)
  let eA := dq.trans (LieEquiv.ofInjective dj (hd (1 : A)))
  have heA (v : U) : (eA v : V) = e (dj₀ v) := hdiff v
  obtain ⟨dθ, hs, hdθ, hinv, hp, hrad⟩ :=
    exists_prescribed_cartanDifferential (W := W) G ϑ hϑ θ hθ hc
  let : HasCentralRadical ℝ V := hrad
  have hneg (h : a) : dθ h = -(h : V) := by
    obtain ⟨v, hv⟩ := h.property
    have h := mfderiv_neg_on_borelThetaIntersection G P hP.1 hT ϑ hϑ θ hθ B hA hc hj hs v
    rw [hdθ, ← hv]
    exact h
  let dT (χ : Ξ) := mvfderiv (Chart T) (fun t ↦ (characterRealUnit χ t : ℝ)) (1 : S ⟶ (T).X)
  let d (χ : Ξ) (h : a) := dT χ (eA.symm h)
  have hweight (χ : Ξ) (X : V) :
      X ∈ LieModule.weightSpace V (d χ) ↔
        IsAlgebraicAdjointWeight G.X.left (T).X.left k χ (e.symm X) := by
    have halg := (lieAdjoint_weight_iff_dualNumber_conjugation
      G.X.left (T).X.left k hT χ (e.symm X)).symm.trans
        (lieAdjoint_weight_iff_lieBracket_weight G.X.left (T).X.left k hT χ (e.symm X))
    change IsAlgebraicAdjointWeight G.X.left (T).X.left k χ (e.symm X) ↔
      ∀ v : U, ⁅dj₀ v, e.symm X⁆ = dT χ v • e.symm X at halg
    rw [halg, LieModule.mem_weightSpace]
    constructor
    · intro hx v
      have hv := hx (eA v)
      change ⁅(eA v : V), X⁆ = dT χ (eA.symm (eA v)) • X at hv
      rw [heA, eA.symm_apply_apply] at hv
      have hv' := congrArg e.symm hv
      simpa only [LieEquiv.map_lie, map_smul, e.symm_apply_apply] using hv'
    · intro hx h
      obtain ⟨v, rfl⟩ := eA.surjective h
      have hv := congrArg e (hx v)
      change ⁅(eA v : V), X⁆ = dT χ (eA.symm (eA v)) • X
      rw [heA, eA.symm_apply_apply]
      simpa only [LieEquiv.map_lie, map_smul, e.apply_symm_apply] using hv
  have hspan : ⨆ χ, (LieModule.weightSpace V (d χ)).toSubmodule = ⊤ := by
    apply top_unique
    intro X _
    obtain ⟨m, χ, w, hX, hw⟩ :=
      exists_character_adjoint_weight_sum G.X.left (T).X.left k hT (e.symm X)
    have hX' : X = ∑ i, e (w i) := by
      simpa only [map_sum, e.apply_symm_apply] using congrArg e hX
    rw [hX']
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem (χ i)
      ((hweight _ _).mpr ((lieAdjoint_weight_iff_dualNumber_conjugation
        G.X.left (T).X.left k hT _ _).mp (by simpa only [e.symm_apply_apply] using (hw i).1)))
  have hzero' : (LieModule.weightSpace V (0 : a → ℝ)).toSubmodule = a.toSubmodule := by
    ext X
    change X ∈ LieModule.weightSpace V (0 : a → ℝ) ↔ X ∈ a
    rw [LieModule.mem_weightSpace]
    simp only [Pi.zero_apply, zero_smul]
    constructor
    · intro hx
      have hcomm (v : U) : ⁅dj₀ v, e.symm X⁆ = 0 := by
        have h := hx (eA v)
        change ⁅(eA v : V), X⁆ = 0 at h
        rw [heA] at h
        simpa only [LieEquiv.map_lie, e.symm_apply_apply, map_zero] using congrArg e.symm h
      obtain ⟨v, hv⟩ := (hzero (e.symm X)).mpr hcomm
      change dj₀ v = e.symm X at hv
      have heq : (eA v : V) = X := by
        rw [heA, hv, e.apply_symm_apply]
      exact heq ▸ (eA v).property
    · intro hx h
      obtain ⟨v, rfl⟩ := eA.surjective h
      obtain ⟨w, hw⟩ := eA.surjective (⟨X, hx⟩ : a)
      have hmem : e.symm X ∈ dj₀.toLinearMap.range := by
        refine ⟨w, e.injective ?_⟩
        change e (dj₀ w) = e (e.symm X)
        rw [e.apply_symm_apply, ← heA]
        exact congrArg (fun h : a ↦ (h : V)) hw
      have hz := (hzero (e.symm X)).mp hmem v
      change ⁅dj₀ v, e.symm X⁆ = 0 at hz
      change ⁅(eA v : V), X⁆ = 0
      rw [heA]
      simpa only [LieEquiv.map_lie, e.apply_symm_apply, map_zero] using congrArg e hz
  have hab : IsLieAbelian a := ⟨fun x y ↦ Subtype.ext (by
    have hy : (y : V) ∈ LieModule.weightSpace V (0 : a → ℝ) := by
      change (y : V) ∈ (LieModule.weightSpace V (0 : a → ℝ)).toSubmodule
      rw [hzero']
      exact y.property
    exact ((LieModule.mem_weightSpace _ _).mp hy x).trans (zero_smul ℝ _))⟩
  let := hab
  obtain ⟨hCartan, hsplit⟩ :=
    isCartanSubalgebra_and_isTriangularizable_of_weight_decomposition a d hspan hzero'
  let := hCartan
  let := hsplit
  have hinj : Function.Injective d := by
    intro χ ψ h
    apply characterRealValue_mvfderiv_injective T hT
    ext v
    simpa only [d, eA.symm_apply_apply] using congrFun h (eA v)
  have hd₀ : d (0 : T ⟶ 𝔾ₘ R) = 0 := by
    funext h
    let χ : Ξ := (0 : T ⟶ 𝔾ₘ R)
    have hpoint (t : S ⟶ (T).X) : t ≫ χ.hom.hom = gmRealPoint 1 := by
      rw [gmRealPoint_one]
      change t ≫ (toUnit _ ≫ η) = _
      rw [comp_toUnit_assoc]
      rfl
    have heval : (fun t : S ⟶ (T).X ↦ (characterRealUnit χ t : ℝ)) = fun _ ↦ 1 := by
      funext t
      rw [characterRealUnit_val]
      let b := (Scheme.ΓSpecIso (.of (LaurentPolynomial ℝ))).inv (LaurentPolynomial.T 1)
      change (Scheme.ΓSpecIso R).hom (t.left.appTop (χ.hom.hom.left.appTop b)) = 1
      have he := gmRealPoint_appTop_eq_eval (1 : ℝˣ) b
      rw [← hpoint t, Over.comp_left, Scheme.Hom.comp_appTop] at he
      exact he.trans (by simp [b, LaurentPolynomial.eval₂_T])
    change mvfderiv (Chart T) _ (1 : S ⟶ (T).X) (eA.symm h) = 0
    rw [heval, mvfderiv_const, zero_apply]
  have hsource : {χ : Ξ | d χ ≠ 0 ∧ LieModule.weightSpace V (d χ) ≠ ⊥} =
      {χ : Ξ | χ ≠ (0 : T ⟶ 𝔾ₘ R) ∧ ∃ X : V₀, X ≠ 0 ∧
        IsAlgebraicAdjointWeight G.X.left (T).X.left k χ X} := by
    ext χ
    apply and_congr (not_congr ⟨fun h ↦ hinj (h.trans hd₀.symm), fun h ↦ h.symm ▸ hd₀⟩)
    rw [ne_eq, LieSubmodule.eq_bot_iff]
    push Not
    constructor
    · rintro ⟨X, hX, hn⟩
      exact ⟨e.symm X, fun h ↦ hn (e.symm.injective (h.trans (e.symm.map_zero).symm)),
        (hweight χ X).mp hX⟩
    · rintro ⟨X, hn, hX⟩
      refine ⟨e X, (hweight χ (e X)).mpr (by simpa only [e.symm_apply_apply] using hX), ?_⟩
      exact fun h ↦ hn (e.injective (h.trans e.map_zero.symm))
  have hb := bijOn_lieRoots_of_spanning_weights a d hinj hspan
  rw [hsource] at hb
  refine ⟨n, c, hLie, hj, hemb, hd, e, eA, dθ, fun _ ↦ rfl, ?_, hdθ, hinv,
    hp, hrad, hneg, hCartan, hsplit, hb, ?_, ?_⟩
  · intro v
    rw [heA]
    have h := LieGroups.homLieDifferential_comp j (MonoidHom.id (S ⟶ G.X)) hj₀ hg
    exact (DFunLike.congr_fun h v).symm
  · intro χ X
    rw [rootSpace_eq_weightSpace_of_iSup_eq_top a d hspan]
    exact hweight χ X
  · intro ψ hψ
    exact finrank_rootSpace_and_le_derivedSeries_of_hasCentralRadical a ψ hψ.1 hψ.2

end Prescribed

end Langlands.RealCoveringGroups
