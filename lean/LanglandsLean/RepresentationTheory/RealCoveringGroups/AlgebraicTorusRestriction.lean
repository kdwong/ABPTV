import LanglandsLean.AlgebraicGroups.Tori.SplitTorusRealPoints
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicAdjointComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CorootReflectionRealPoints
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealPointsLieStructure
import TauCeti.Geometry.Lie.Exponential.Classification

/-!
# Restriction to an original split torus from tangent invariance

An endomorphism preserving the tangent image of a closed split torus
maps squares of its real points into the torus. This suffices to
restrict the endomorphism to the closed subgroup scheme.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open CategoryTheory.CartesianMonoidalCategory
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj MonoidalCategory ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ

set_option backward.isDefEq.respectTransparency false in
/-- The algebraic reflection identity gives the character action with the
integral character–cocharacter pairing and its normalization on the root. -/
theorem exists_character_action_of_normalized_torus_reflection
    {A : Grp (Over (Spec R))} (s : A ⟶ A) (α : CharacterGroup R A) (c : CocharacterGroup R A)
    (hs : s.hom.hom = (𝟙 A.X) * (α.hom.hom ≫ c.hom.hom)⁻¹)
    (hα : c.hom.hom ≫ α.hom.hom = (𝟙 (multiplicativeGroup R)) ^ 2) :
    ∃ m : CharacterGroup R A → ℤ,
      (∀ χ, c.hom.hom ≫ χ.hom.hom = (𝟙 (multiplicativeGroup R)) ^ m χ) ∧
      (∀ χ, s.hom.hom ≫ χ.hom.hom = χ.hom.hom * α.hom.hom ^ (-m χ)) ∧ m α = 2 := by
  classical
  choose m hm using fun χ : CharacterGroup R A ↦ exists_multiplicativeGroup_hom_eq_zpow (c ≫ χ)
  let p : CharacterGroup R A → ℤ := fun χ ↦ if χ = α then 2 else m χ
  have hp (χ : CharacterGroup R A) : c.hom.hom ≫ χ.hom.hom = (𝟙 (multiplicativeGroup R)) ^ p χ := by
    by_cases h : χ = α
    · subst χ
      simpa only [p, if_pos rfl, zpow_ofNat] using hα
    · simpa only [p, if_neg h, Grp.comp_hom_hom] using hm χ
  exact ⟨p, hp, fun χ ↦ reflection_character_eq_of_hom_eq s α c hs χ (p χ) (hp χ), if_pos rfl⟩

section TangentProduct

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

set_option backward.isDefEq.respectTransparency false in
/-- At the identity, the differential of $t\mapsto t q(t)^{-1}$ is
the identity minus the differential of the smooth homomorphism $q$. -/
private theorem mfderiv_id_mul_inv_hom_one
    (q : G →* G) (hq : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q)
    (v : GroupLieAlgebra 𝓘(ℝ, E) G) :
    @Eq E (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun t ↦ t * (q t)⁻¹) (1 : G) v)
      ((fun x y : E ↦ x - y) v (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q (1 : G) v)) := by
  let I := 𝓘(ℝ, E)
  have hi := mfderiv_comp_apply_of_eq (I := I) (I' := I) (I'' := I)
    (f := (q : G → G)) (g := fun t : G ↦ t⁻¹) (1 : G)
    ((contMDiff_inv I ∞).mdifferentiableAt (x := (1 : G)) (by simp))
    (hq.mdifferentiableAt (by simp)) q.map_one v
  have hneg : @Eq E (mfderiv I I (fun t ↦ (q t)⁻¹) (1 : G) v)
      (-(mfderiv I I q (1 : G) v : E)) :=
    hi.trans (GroupLieAlgebra.mfderiv_inv_one_apply (I := I) _)
  have hid : @Eq E (mfderiv I I (id : G → G) (1 : G) v) v := by
    rw [mfderiv_id]
    rfl
  have hmul := mfderiv_mul_of_eq_one (E := E) (F := E) (A := G) (G := G)
    id (fun t ↦ (q t)⁻¹) contMDiff_id hq.inv rfl (by simp only [map_one, inv_one]) v
  exact hmul.trans ((congrArg₂ (fun x y : E ↦ x + y) hid hneg).trans (sub_eq_add_neg _ _).symm)

end TangentProduct

section UnitComposition

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]

set_option backward.isDefEq.respectTransparency false in
private theorem mfderiv_realUnit_comp_apply
    (f : M → ℝˣ) (g : ℝˣ → N) (p : M)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ g)
    (hp : f p = 1) (v : TangentSpace 𝓘(ℝ, E) p) :
    @Eq F (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (g ∘ f) p v)
      ((fun (r : ℝ) (z : F) ↦ r • z)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f p v)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) g (1 : ℝˣ) (1 : ℝ))) := by
  have hchain := mfderiv_comp_apply_of_eq p
    (hg.mdifferentiableAt (x := (1 : ℝˣ)) (by simp))
    (hf.mdifferentiableAt (x := p) (by simp)) hp v
  let r : ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f p v
  let dg : ℝ →L[ℝ] F := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) g (1 : ℝˣ)
  have hscale : dg r = r • dg 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  exact hchain.trans hscale

end UnitComposition

set_option backward.isDefEq.respectTransparency false in
/-- Factorization through a closed immersion can be tested on the squares of
real points of a split torus. -/
theorem exists_factor_of_comp_squareRealPoints (T : Grp (Over (Spec R))) (hT : IsSplitTorus ℝ T)
    {Y Z : Over (Spec R)} [IsAffine Z.left] (i : Y ⟶ Z) [IsClosedImmersion i.left]
    (f : T.X ⟶ Z)
    (h : ∀ p : S ⟶ T.X, ∃ q : S ⟶ Y, q ≫ i = (p ^ 2) ≫ f) :
    ∃ g : T.X ⟶ Y, g ≫ i = f := by
  obtain ⟨hY, hi⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine i.left
  let := hY
  have hk : RingHom.ker i.left.appTop.hom ≤ RingHom.ker f.left.appTop.hom := by
    intro a ha
    change i.left.appTop a = 0 at ha
    change f.left.appTop a = 0
    apply regular_eq_zero_of_eval_squareRealPoints T hT
    intro p
    obtain ⟨q, hq⟩ := h p
    have hz := congrArg
      (fun k : S ⟶ Z ↦ (Scheme.ΓSpecIso R).hom (k.left.appTop a)) hq
    simp only [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ha,
      map_zero] at hz
    exact hz.symm
  obtain ⟨g, hg⟩ := affine_factor_of_ker_le i.left hi f.left hk
  refine ⟨Over.homMk g ?_, Over.OverMorphism.ext hg⟩
  rw [← Over.w i, ← Category.assoc, hg, Over.w f]

set_option backward.isDefEq.respectTransparency false in
/-- A group homomorphism out of a split torus factors through a closed subgroup
if the squares of all its real points factor through that subgroup. -/
theorem exists_groupHom_factor_of_comp_squareRealPoints (T : Grp (Over (Spec R)))
    (hT : IsSplitTorus ℝ T) {Y Z : Grp (Over (Spec R))} [IsAffine Z.X.left]
    (i : Y ⟶ Z) [IsClosedImmersion i.hom.hom.left] (f : T ⟶ Z)
    (h : ∀ p : S ⟶ T.X, ∃ q : S ⟶ Y.X, q ≫ i.hom.hom = (p ^ 2) ≫ f.hom.hom) :
    ∃ g : T ⟶ Y, g ≫ i = f := by
  obtain ⟨g, hg⟩ := exists_factor_of_comp_squareRealPoints T hT i.hom.hom f.hom.hom h
  let : Mono i.hom.hom := Over.mono_of_mono_left i.hom.hom
  let : IsMonHom g := {
    one_hom := by
      apply (cancel_mono i.hom.hom).mp
      rw [Category.assoc, hg, IsMonHom.one_hom, IsMonHom.one_hom]
    mul_hom := by
      apply (cancel_mono i.hom.hom).mp
      rw [Category.assoc, hg, IsMonHom.mul_hom, Category.assoc, IsMonHom.mul_hom,
        MonoidalCategory.tensorHom_comp_tensorHom_assoc, hg] }
  exact ⟨Grp.homMk g, Grp.hom_ext _ _ hg⟩

local instance torusRestrictionOver (Q : Grp (Over (Spec R))) : Q.X.left.Over (Spec R) :=
  ⟨Q.X.hom⟩
local instance torusRestrictionGrpObj (Q : Grp (Over (Spec R))) :
    GrpObj (Q.X.left.asOver (Spec R)) := Q.grp
local instance torusRestrictionTopology (Q : Grp (Over (Spec R))) :
    TopologicalSpace (S ⟶ Q.X) := realPointsTopology Q.X.left
local instance torusRestrictionT2 (Q : Grp (Over (Spec R))) [IsAffine Q.X.left] :
    T2Space (S ⟶ Q.X) := realPoints_t2Space Q.X.left

local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)

local instance torusRestrictionCharts (Q : Grp (Over (Spec R))) [IsAffine Q.X.left]
    [Smooth (Q.X.left ↘ Spec R)] : ChartedSpace (Model Q) (S ⟶ Q.X) :=
  realPointsChartedSpace Q.X.left
local instance torusRestrictionLieGroup (Q : Grp (Over (Spec R))) [IsAffine Q.X.left]
    [Smooth (Q.X.left ↘ Spec R)] : LieGroup (Chart Q) ∞ (S ⟶ Q.X) :=
  realPoints_lieGroup Q.X.left

variable {A G : Grp (Over (Spec R))} [IsAffine A.X.left] [IsAffine G.X.left]
  [Smooth (A.X.left ↘ Spec R)] [Smooth (G.X.left ↘ Spec R)]

set_option backward.isDefEq.respectTransparency false in
private theorem contMDiff_yonedaGrp_realPoints (f : A ⟶ G) :
    ContMDiff (Chart A) (Chart G) ∞
      (show (S ⟶ A.X) →* (S ⟶ G.X) from ((yonedaGrp.map f).app (op S)).hom) := by
  let k := f.hom.hom.left
  let : k.IsOver (Spec R) := ⟨Over.w f.hom.hom⟩
  let : IsMonHom (k.asOver (Spec R)) := by
    change IsMonHom f.hom.hom
    infer_instance
  exact contMDiff_realPointsMap A.X.left k

set_option backward.isDefEq.respectTransparency false in
/-- Every square real point of a split torus is an exponential in that torus. -/
theorem square_eq_torus_lieGroupExp (hA : IsSplitTorus ℝ A) (p : S ⟶ A.X) :
    ∃ v : GroupLieAlgebra (Chart A) (S ⟶ A.X), p ^ 2 = lieGroupExp (I := Chart A) v := by
  obtain ⟨c, hcont, hzero, hone, hadd⟩ := square_exists_oneParameter A hA p
  let c' : ContinuousMonoidHom (Multiplicative ℝ) (S ⟶ A.X) :=
    { toFun := fun t ↦ c t.toAdd
      map_one' := hzero
      map_mul' := fun t u ↦ hadd t.toAdd u.toAdd
      continuous_toFun := hcont }
  obtain ⟨v, hv⟩ := exists_eq_mulInvariantOneParameterSubgroup (I := Chart A) c'
  let : LieGroup (Chart A) (minSmoothness ℝ 3) (S ⟶ A.X) :=
    LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)
  have hc : ContMDiff 𝓘(ℝ, ℝ) (Chart A) ∞ c := by
    have he : c = fun t : ℝ ↦ mulInvariantOneParameterSubgroup v (Multiplicative.ofAdd t) :=
      funext fun t ↦ DFunLike.congr_fun hv (Multiplicative.ofAdd t)
    rw [he]
    exact contMDiff_mulInvariantOneParameterSubgroup v
  refine ⟨mfderiv 𝓘(ℝ, ℝ) (Chart A) c 0 (1 : ℝ), ?_⟩
  rw [← hone, oneParameter_eq_lieGroupExp hc hzero hadd, one_smul]

set_option backward.isDefEq.respectTransparency false in
/-- Two algebraic homomorphisms from a split real torus into a smooth affine
real group are equal if their tangent maps at the identity agree. -/
theorem splitTorusHom_eq_of_mfderiv_eq (hA : IsSplitTorus ℝ A) (f g : A ⟶ G)
    (h : let fR : (S ⟶ A.X) →* (S ⟶ G.X) := ((yonedaGrp.map f).app (op S)).hom
         let gR : (S ⟶ A.X) →* (S ⟶ G.X) := ((yonedaGrp.map g).app (op S)).hom
         mfderiv (Chart A) (Chart G) fR (1 : S ⟶ A.X) =
           mfderiv (Chart A) (Chart G) gR (1 : S ⟶ A.X)) : f = g := by
  let fR : (S ⟶ A.X) →* (S ⟶ G.X) := ((yonedaGrp.map f).app (op S)).hom
  let gR : (S ⟶ A.X) →* (S ⟶ G.X) := ((yonedaGrp.map g).app (op S)).hom
  have hf : ContMDiff (Chart A) (Chart G) ∞ fR := contMDiff_yonedaGrp_realPoints f
  have hg : ContMDiff (Chart A) (Chart G) ∞ gR := contMDiff_yonedaGrp_realPoints g
  apply Grp.hom_ext
  apply eq_of_comp_squareRealPoints A hA
  intro p
  obtain ⟨v, hv⟩ := square_eq_torus_lieGroupExp hA p
  change fR (p ^ 2) = gR (p ^ 2)
  rw [hv, lieGroupExp_naturality fR hf v, lieGroupExp_naturality gR hg v]
  change mfderiv (Chart A) (Chart G) fR (1 : S ⟶ A.X) =
    mfderiv (Chart A) (Chart G) gR (1 : S ⟶ A.X) at h
  rw [h]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- If $ds=1-dq$ at the identity of a split torus, then $s(t)=tq(t)^{-1}$
as morphisms of the original torus. -/
theorem splitTorus_reflection_hom_eq_of_tangent_sub (hA : IsSplitTorus ℝ A) (s q : A ⟶ A)
    (h : let sR : (S ⟶ A.X) →* (S ⟶ A.X) := ((yonedaGrp.map s).app (op S)).hom
         let qR : (S ⟶ A.X) →* (S ⟶ A.X) := ((yonedaGrp.map q).app (op S)).hom
         ∀ v : GroupLieAlgebra (Chart A) (S ⟶ A.X),
           @Eq (Model A) (mfderiv (Chart A) (Chart A) sR (1 : S ⟶ A.X) v)
             ((fun x y : Model A ↦ x - y) v (mfderiv (Chart A) (Chart A) qR (1 : S ⟶ A.X) v))) :
    s.hom.hom = (𝟙 A.X) * (q.hom.hom)⁻¹ := by
  obtain ⟨w, hw⟩ := hA.exists_id_mul_inv_hom q
  let qR : (S ⟶ A.X) →* (S ⟶ A.X) := ((yonedaGrp.map q).app (op S)).hom
  let wR : (S ⟶ A.X) →* (S ⟶ A.X) := ((yonedaGrp.map w).app (op S)).hom
  have hwR : (wR : (S ⟶ A.X) → (S ⟶ A.X)) = fun t ↦ t * (qR t)⁻¹ := by
    funext t
    change t ≫ w.hom.hom = t * (t ≫ q.hom.hom)⁻¹
    rw [hw, MonObj.comp_mul, Category.comp_id, GrpObj.comp_inv]
  have hq : ContMDiff (Chart A) (Chart A) ∞ qR := contMDiff_yonedaGrp_realPoints q
  have hwd (v : GroupLieAlgebra (Chart A) (S ⟶ A.X)) :
      @Eq (Model A) (mfderiv (Chart A) (Chart A) wR (1 : S ⟶ A.X) v)
        ((fun x y : Model A ↦ x - y) v (mfderiv (Chart A) (Chart A) qR (1 : S ⟶ A.X) v)) := by
    have hwD := congrArg (fun f : (S ⟶ A.X) → (S ⟶ A.X) ↦
      (mfderiv (Chart A) (Chart A) f (1 : S ⟶ A.X) v : Model A)) hwR
    exact hwD.trans (mfderiv_id_mul_inv_hom_one qR hq v)
  have hsw : s = w := splitTorusHom_eq_of_mfderiv_eq hA s w
    (ContinuousLinearMap.ext fun v ↦ (h v).trans (hwd v).symm)
  exact (congrArg (fun g : A ⟶ A ↦ g.hom.hom) hsw).trans hw


set_option backward.isDefEq.respectTransparency false in
/-- The normalized tangent reflection formula for a root and a cocharacter
implies their reflection formula on the original algebraic torus. -/
theorem splitTorus_reflection_hom_eq_of_coroot_tangent (hA : IsSplitTorus ℝ A) (s : A ⟶ A)
    (α : CharacterGroup R A) (c : CocharacterGroup R A)
    (h : let sR : (S ⟶ A.X) →* (S ⟶ A.X) := ((yonedaGrp.map s).app (op S)).hom
         ∀ v : GroupLieAlgebra (Chart A) (S ⟶ A.X),
           @Eq (Model A) (mfderiv (Chart A) (Chart A) sR (1 : S ⟶ A.X) v)
             ((fun (x y : Model A) (r : ℝ) ↦ x - r • y) v
               (mfderiv 𝓘(ℝ, ℝ) (Chart A) (cocharacterRealMap c) (1 : ℝˣ) (1 : ℝ))
               (mfderiv (Chart A) 𝓘(ℝ, ℝ) (characterRealUnit α) (1 : S ⟶ A.X) v))) :
    s.hom.hom = (𝟙 A.X) * (α.hom.hom ≫ c.hom.hom)⁻¹ := by
  have hc : ContMDiff 𝓘(ℝ, ℝ) (Chart A) ∞ (cocharacterRealMap c) := by
    let : TopologicalSpace (points ℝ A.X.left ℝ) := realPointsTopology A.X.left
    let : ChartedSpace (Model A) (points ℝ A.X.left ℝ) := realPointsChartedSpace A.X.left
    let : LieGroup (Chart A) ∞ (points ℝ A.X.left ℝ) := realPoints_lieGroup A.X.left
    exact contMDiff_cocharacterRealMap A.X.left c
  have hα : ContMDiff (Chart A) 𝓘(ℝ, ℝ) ∞ (characterRealUnit α) := contMDiff_characterRealUnit A α
  let qR : (S ⟶ A.X) →* (S ⟶ A.X) := ((yonedaGrp.map (α ≫ c)).app (op S)).hom
  have he : (qR : (S ⟶ A.X) → (S ⟶ A.X)) = cocharacterRealMap c ∘ characterRealUnit α := by
    funext t
    change t ≫ (α ≫ c).hom.hom = gmRealPoint (characterRealUnit α t) ≫ c.hom.hom
    rw [Grp.comp_hom_hom, gmRealPoint_characterRealUnit, Category.assoc]
  change s.hom.hom = (𝟙 A.X) * ((α ≫ c).hom.hom)⁻¹
  apply splitTorus_reflection_hom_eq_of_tangent_sub hA s (α ≫ c)
  dsimp only
  intro v
  have hchain := mfderiv_realUnit_comp_apply (characterRealUnit α) (cocharacterRealMap c)
    (1 : S ⟶ A.X) hα hc (characterRealUnit_one A α) v
  let r : ℝ := mfderiv (Chart A) 𝓘(ℝ, ℝ) (characterRealUnit α) (1 : S ⟶ A.X) v
  let dc : ℝ →L[ℝ] (Model A) := mfderiv 𝓘(ℝ, ℝ) (Chart A) (cocharacterRealMap c) (1 : ℝˣ)
  have hdq : @Eq (Model A) (mfderiv (Chart A) (Chart A) qR (1 : S ⟶ A.X) v)
      (r • dc 1) := (congrArg (fun f : (S ⟶ A.X) → (S ⟶ A.X) ↦
        (mfderiv (Chart A) (Chart A) f (1 : S ⟶ A.X) v : Model A)) he).trans hchain
  exact (h v).trans (congrArg (fun z : Model A ↦ (fun x y : Model A ↦ x - y) v z) hdq.symm)


set_option backward.isDefEq.respectTransparency false in
/-- An algebraic homomorphism from a split torus factors through a
closed smooth subgroup when its tangent image lies in the tangent image
of the subgroup. The factorization therefore holds on all real points.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_splitTorus_factor_of_tangent_range
    {T : Grp (Over (Spec R))} [IsAffine T.X.left] [Smooth (T.X.left ↘ Spec R)]
    (hA : IsSplitTorus ℝ A) (i : T ⟶ G) [IsClosedImmersion i.hom.hom.left] (f : A ⟶ G)
    (hstable :
      let j : (S ⟶ T.X) →* (S ⟶ G.X) := ((yonedaGrp.map i).app (op S)).hom
      let k : (S ⟶ A.X) →* (S ⟶ G.X) := ((yonedaGrp.map f).app (op S)).hom
      ∀ v : GroupLieAlgebra (Chart A) (S ⟶ A.X),
        ∃ w : GroupLieAlgebra (Chart T) (S ⟶ T.X),
          @Eq (Model G)
            (mfderiv (Chart A) (Chart G) k (1 : S ⟶ A.X) v)
            (mfderiv (Chart T) (Chart G) j (1 : S ⟶ T.X) w)) :
    ∃ s : A ⟶ T, s ≫ i = f := by
  let j : (S ⟶ T.X) →* (S ⟶ G.X) := ((yonedaGrp.map i).app (op S)).hom
  let k : (S ⟶ A.X) →* (S ⟶ G.X) := ((yonedaGrp.map f).app (op S)).hom
  have hj : ContMDiff (Chart T) (Chart G) ∞ j := contMDiff_yonedaGrp_realPoints i
  have hk : ContMDiff (Chart A) (Chart G) ∞ k := contMDiff_yonedaGrp_realPoints f
  apply exists_groupHom_factor_of_comp_squareRealPoints A hA i f
  intro p
  obtain ⟨v, hv⟩ := square_eq_torus_lieGroupExp hA p
  obtain ⟨w, hw⟩ := hstable v
  refine ⟨lieGroupExp (I := Chart T) w, ?_⟩
  change j (lieGroupExp w) = k (p ^ 2)
  rw [hv, lieGroupExp_naturality j hj w, lieGroupExp_naturality k hk v, hw]

set_option backward.isDefEq.respectTransparency false in
/-- An endomorphism preserving the tangent image of a closed split torus
restricts to a homomorphism of the original torus scheme. -/
theorem exists_torus_restriction_of_tangent_range (hA : IsSplitTorus ℝ A)
    (i : A ⟶ G) [IsClosedImmersion i.hom.hom.left] (f : G ⟶ G)
    (hstable :
      let j : (S ⟶ A.X) →* (S ⟶ G.X) := ((yonedaGrp.map i).app (op S)).hom
      let k : (S ⟶ G.X) →* (S ⟶ G.X) := ((yonedaGrp.map f).app (op S)).hom
      ∀ v : GroupLieAlgebra (Chart A) (S ⟶ A.X),
        ∃ w : GroupLieAlgebra (Chart A) (S ⟶ A.X),
          @Eq (Model G)
            (mfderiv (Chart G) (Chart G) k (1 : S ⟶ G.X)
              (mfderiv (Chart A) (Chart G) j (1 : S ⟶ A.X) v))
            (mfderiv (Chart A) (Chart G) j (1 : S ⟶ A.X) w)) :
    ∃ s : A ⟶ A, s ≫ i = i ≫ f := by
  let j : (S ⟶ A.X) →* (S ⟶ G.X) := ((yonedaGrp.map i).app (op S)).hom
  let k : (S ⟶ G.X) →* (S ⟶ G.X) := ((yonedaGrp.map f).app (op S)).hom
  have hj : ContMDiff (Chart A) (Chart G) ∞ j := contMDiff_yonedaGrp_realPoints i
  have hk : ContMDiff (Chart G) (Chart G) ∞ k := contMDiff_yonedaGrp_realPoints f
  have hcomp : ((yonedaGrp.map (i ≫ f)).app (op S)).hom = k.comp j := by
    apply MonoidHom.ext
    intro x
    change x ≫ (i ≫ f).hom.hom = (x ≫ i.hom.hom) ≫ f.hom.hom
    rw [Grp.comp_hom_hom, Category.assoc]
  apply exists_splitTorus_factor_of_tangent_range hA i (i ≫ f)
  dsimp only
  intro v
  obtain ⟨w, hw⟩ := hstable v
  refine ⟨w, ?_⟩
  rw [hcomp]
  exact (mfderiv_comp_apply_of_eq (x := (1 : S ⟶ A.X))
    (hk.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp)) j.map_one v).trans hw

set_option backward.isDefEq.respectTransparency false in
/-- If the smooth adjoint action of a real point preserves the tangent image
of a closed split torus, its algebraic conjugation restricts to the original torus. -/
theorem exists_torus_conjugation_of_tangent_range (hA : IsSplitTorus ℝ A)
    (i : A ⟶ G) [IsClosedImmersion i.hom.hom.left] (g : S ⟶ G.X)
    (hstable :
      let j : (S ⟶ A.X) →* (S ⟶ G.X) := ((yonedaGrp.map i).app (op S)).hom
      ∀ v : GroupLieAlgebra (Chart A) (S ⟶ A.X),
        ∃ w : GroupLieAlgebra (Chart A) (S ⟶ A.X),
          @Eq (Model G)
            (LieGroups.lieAdjoint (I := Chart G) g
              (mfderiv (Chart A) (Chart G) j (1 : S ⟶ A.X) v))
            (mfderiv (Chart A) (Chart G) j (1 : S ⟶ A.X) w)) :
    ∃ s : A ⟶ A, s.hom.hom ≫ i.hom.hom =
      i.hom.hom ≫ conjugationByRealPoint G.X.left g := by
  let f : G ⟶ G := Grp.homMk (conjugationByRealPoint G.X.left g)
  let k : (S ⟶ G.X) →* (S ⟶ G.X) := ((yonedaGrp.map f).app (op S)).hom
  have hk : (k : (S ⟶ G.X) → (S ⟶ G.X)) = MulAut.conj g :=
    funext (realPoint_comp_conjugationByRealPoint G.X.left g)
  obtain ⟨s, hs⟩ := exists_torus_restriction_of_tangent_range hA i f (by
    dsimp only
    intro v
    obtain ⟨w, hw⟩ := hstable v
    refine ⟨w, ?_⟩
    change mfderiv (Chart G) (Chart G) k (1 : S ⟶ G.X) _ = _
    rw [hk]
    exact hw)
  exact ⟨s, congrArg (fun a : A ⟶ G ↦ a.hom.hom) hs⟩

set_option backward.isDefEq.respectTransparency false in
/-- An involution induced by an ambient adjoint action on the tangent space
of a closed split torus is induced by an involution of the original torus. -/
theorem exists_torus_conjugationIso_of_involutive_tangent (hA : IsSplitTorus ℝ A)
    (i : A ⟶ G) [IsClosedImmersion i.hom.hom.left] (g : S ⟶ G.X)
    (r : GroupLieAlgebra (Chart A) (S ⟶ A.X) →L[ℝ] GroupLieAlgebra (Chart A) (S ⟶ A.X))
    (hr : Function.Involutive r)
    (hact :
      let j : (S ⟶ A.X) →* (S ⟶ G.X) := ((yonedaGrp.map i).app (op S)).hom
      let D := LieGroups.homLieDifferential (I := Chart A) (J := Chart G) j
      ∀ v, LieGroups.lieAdjoint (I := Chart G) g (D v) = D (r v)) :
    ∃ s : A ≅ A, s.hom.hom.hom ≫ i.hom.hom = i.hom.hom ≫ conjugationByRealPoint G.X.left g ∧
      let sR : (S ⟶ A.X) →* (S ⟶ A.X) := ((yonedaGrp.map s.hom).app (op S)).hom
      LieGroups.homLieDifferential (I := Chart A) (J := Chart A) sR = r := by
  obtain ⟨s, hs⟩ := exists_torus_conjugation_of_tangent_range hA i g (by
    dsimp only
    intro v
    exact ⟨r v, hact v⟩)
  let j : (S ⟶ A.X) →* (S ⟶ G.X) := ((yonedaGrp.map i).app (op S)).hom
  let sR : (S ⟶ A.X) →* (S ⟶ A.X) := ((yonedaGrp.map s).app (op S)).hom
  let c := (MulAut.conj g).toMonoidHom
  let D := LieGroups.homLieDifferential (I := Chart A) (J := Chart G) j
  let d := LieGroups.homLieDifferential (I := Chart A) (J := Chart A) sR
  have hj : ContMDiff (Chart A) (Chart G) ∞ j := contMDiff_yonedaGrp_realPoints i
  have hsR : ContMDiff (Chart A) (Chart A) ∞ sR := contMDiff_yonedaGrp_realPoints s
  have hc : ContMDiff (Chart G) (Chart G) ∞ c := LieGroups.contMDiff_conjugation g
  have hjinj : Function.Injective D := by
    let f := i.hom.hom.left
    let : f.IsOver (Spec R) := ⟨Over.w i.hom.hom⟩
    let : IsMonHom (f.asOver (Spec R)) := by
      change IsMonHom i.hom.hom
      infer_instance
    exact injective_mfderiv_realPointsMap_one A.X.left f
  have he : j.comp sR = c.comp j := by
    apply MonoidHom.ext
    intro p
    change (p ≫ s.hom.hom) ≫ i.hom.hom = MulAut.conj g (p ≫ i.hom.hom)
    rw [Category.assoc, hs, ← Category.assoc]
    exact realPoint_comp_conjugationByRealPoint G.X.left g (p ≫ i.hom.hom)
  have hdiff : D.comp d = (LieGroups.lieAdjoint (I := Chart G) g).comp D := by
    rw [← LieGroups.homLieDifferential_comp sR j hsR hj, he,
      LieGroups.homLieDifferential_comp j c hj hc]
    rfl
  have hd : d = r := by
    apply ContinuousLinearMap.ext
    intro v
    apply hjinj
    exact (DFunLike.congr_fun hdiff v).trans (hact v)
  have hss : s ≫ s = 𝟙 A := by
    apply splitTorusHom_eq_of_mfderiv_eq hA
    change LieGroups.homLieDifferential (I := Chart A) (J := Chart A) (sR.comp sR) =
      LieGroups.homLieDifferential (I := Chart A) (J := Chart A) (MonoidHom.id (S ⟶ A.X))
    rw [LieGroups.homLieDifferential_comp sR sR hsR hsR, LieGroups.homLieDifferential_id]
    change d.comp d = ContinuousLinearMap.id _ _
    rw [hd]
    exact ContinuousLinearMap.ext hr
  exact ⟨⟨s, s, hss, hss⟩, hs, hd⟩

section RootReflection

local notation "𝔞₀" => GroupLieAlgebra (Chart A) (S ⟶ A.X)
local notation "𝔤" => GroupLieAlgebra (Chart G) (S ⟶ G.X)

local instance torusRestrictionLieGroupMinSmoothness (Q : Grp (Over (Spec R))) [IsAffine Q.X.left]
    [Smooth (Q.X.left ↘ Spec R)] : LieGroup (Chart Q) (minSmoothness ℝ 3) (S ⟶ Q.X) :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

local instance : FiniteDimensional ℝ 𝔞₀ := by
  change FiniteDimensional ℝ (Model A)
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- A real point inducing a normalized reflection on the ambient Cartan acts
on the original closed split torus by an algebraic involution. -/
theorem exists_torus_conjugationIso_of_ambient_reflection (hA : IsSplitTorus ℝ A)
    (i : A ⟶ G) [IsClosedImmersion i.hom.hom.left]
    (a : LieSubalgebra ℝ 𝔤) (e : 𝔞₀ ≃ₗ[ℝ] a)
    (he : let j : (S ⟶ A.X) →* (S ⟶ G.X) := ((yonedaGrp.map i).app (op S)).hom
          ∀ v : 𝔞₀, (e v : 𝔤) = LieGroups.homLieDifferential (I := Chart A) (J := Chart G) j v)
    (n : S ⟶ G.X) (α : a →ₗ[ℝ] ℝ) (H : a) (hαH : α H = 2)
    (hn : ∀ x : a, LieGroups.lieAdjoint (I := Chart G) n x = (x : 𝔤) - α x • (H : 𝔤)) :
    ∃ s : A ≅ A, s.hom.hom.hom ≫ i.hom.hom = i.hom.hom ≫ conjugationByRealPoint G.X.left n ∧
      let sR : (S ⟶ A.X) →* (S ⟶ A.X) := ((yonedaGrp.map s.hom).app (op S)).hom
      ∀ v : 𝔞₀, LieGroups.homLieDifferential (I := Chart A) (J := Chart A) sR v =
        v - α (e v) • e.symm H := by
  let h : 𝔞₀ := e.symm H
  let χ : 𝔞₀ →L[ℝ] ℝ := (α.comp e.toLinearMap).toContinuousLinearMap
  let r : 𝔞₀ →L[ℝ] 𝔞₀ := ContinuousLinearMap.id ℝ 𝔞₀ - χ.smulRight h
  have hr_apply (v : 𝔞₀) : r v = v - χ v • h := rfl
  have hχH : χ h = 2 := by
    change α (e (e.symm H)) = 2
    rw [e.apply_symm_apply, hαH]
  have hr : Function.Involutive r := by
    intro v
    simp only [hr_apply, map_sub, map_smul, hχH, smul_eq_mul]
    module
  let j : (S ⟶ A.X) →* (S ⟶ G.X) := ((yonedaGrp.map i).app (op S)).hom
  let dj := LieGroups.homLieDifferential (I := Chart A) (J := Chart G) j
  have hH : dj h = (H : 𝔤) := (he h).symm.trans (congrArg Subtype.val (e.apply_symm_apply H))
  have hact (v : 𝔞₀) : LieGroups.lieAdjoint (I := Chart G) n (dj v) = dj (r v) := by
    calc
      _ = LieGroups.lieAdjoint (I := Chart G) n (e v) := congrArg _ (he v).symm
      _ = (e v : 𝔤) - χ v • (H : 𝔤) := hn (e v)
      _ = _ := by rw [hr_apply, map_sub, map_smul, he v, hH]
  obtain ⟨s, hs, hd⟩ := exists_torus_conjugationIso_of_involutive_tangent hA i n r hr hact
  exact ⟨s, hs, fun v ↦ (DFunLike.congr_fun hd v).trans (hr_apply v)⟩

set_option backward.isDefEq.respectTransparency false in
/-- A normalized reflection and a cocharacter with its prescribed differential
give the algebraic coroot identities on the original split torus. -/
theorem algebraic_coroot_identities_of_tangent_reflection (hA : IsSplitTorus ℝ A)
    (i : A ⟶ G) [IsClosedImmersion i.hom.hom.left]
    (a : LieSubalgebra ℝ 𝔤) (e : 𝔞₀ ≃ₗ[ℝ] a)
    (he : let j : (S ⟶ A.X) →* (S ⟶ G.X) := ((yonedaGrp.map i).app (op S)).hom
          ∀ v : 𝔞₀, (e v : 𝔤) = LieGroups.homLieDifferential (I := Chart A) (J := Chart G) j v)
    (α : CharacterGroup R A) (c : CocharacterGroup R A) (n : S ⟶ G.X) (H : 𝔞₀)
    (hα : @Eq ℝ (mfderiv (Chart A) 𝓘(ℝ, ℝ) (characterRealUnit α) (1 : S ⟶ A.X) H) 2)
    (hc : @Eq (Model A) (mfderiv 𝓘(ℝ, ℝ) (Chart A) (cocharacterRealMap c) (1 : ℝˣ) (1 : ℝ)) H)
    (hn : ∀ x : a, LieGroups.lieAdjoint (I := Chart G) n x = (x : 𝔤) -
      (mfderiv (Chart A) 𝓘(ℝ, ℝ) (characterRealUnit α) (1 : S ⟶ A.X) (e.symm x) : ℝ) • (e H : 𝔤)) :
    (c.hom.hom ≫ α.hom.hom = (𝟙 (multiplicativeGroup R)) ^ 2) ∧
      ∃ s : A ≅ A, s.hom ≠ 𝟙 A ∧
        s.hom.hom.hom ≫ i.hom.hom = i.hom.hom ≫ conjugationByRealPoint G.X.left n ∧
        s.hom.hom.hom = (𝟙 A.X) * (α.hom.hom ≫ c.hom.hom)⁻¹ ∧
        (realBaseStructureMap A.X ≫ n) * i.hom.hom * (realBaseStructureMap A.X ≫ n)⁻¹ =
          i.hom.hom * (α.hom.hom ≫ (c ≫ i).hom.hom)⁻¹ := by
  let l : 𝔞₀ →L[ℝ] ℝ := mfderiv (Chart A) 𝓘(ℝ, ℝ) (characterRealUnit α) (1 : S ⟶ A.X)
  let f : a →ₗ[ℝ] ℝ := l.toLinearMap.comp e.symm.toLinearMap
  have hl : l H = 2 := hα
  have hf : f (e H) = 2 := by
    change l (e.symm (e H)) = 2
    rw [e.symm_apply_apply, hl]
  obtain ⟨s, hsn, hs⟩ := exists_torus_conjugationIso_of_ambient_reflection hA i a e he n f (e H) hf hn
  have hnon : s.hom ≠ 𝟙 A := by
    intro h
    have hd := hs H
    rw [h] at hd
    change @Eq (Model A)
      (LieGroups.homLieDifferential (I := Chart A) (J := Chart A) (MonoidHom.id (S ⟶ A.X)) H)
      ((H : Model A) - l (e.symm (e H)) • (e.symm (e H) : Model A)) at hd
    rw [LieGroups.homLieDifferential_id, ContinuousLinearMap.id_apply] at hd
    rw [e.symm_apply_apply] at hd
    have h := congrArg (fun z : Model A ↦ l z) hd
    rw [map_sub, map_smul, hl] at h
    norm_num [smul_eq_mul] at h
  have hpair := character_cocharacter_pair_eq_zpow_of_differential A α c 2 (by
    change l (mfderiv 𝓘(ℝ, ℝ) (Chart A) (cocharacterRealMap c) (1 : ℝˣ) (1 : ℝ)) = ((2 : ℤ) : ℝ)
    rw [hc]
    exact hα)
  have hformula : s.hom.hom.hom = (𝟙 A.X) * (α.hom.hom ≫ c.hom.hom)⁻¹ := by
    apply splitTorus_reflection_hom_eq_of_coroot_tangent hA s.hom α c
    dsimp only
    intro v
    have h := hs v
    change @Eq (Model A) _ ((v : Model A) - l (e.symm (e v)) • (e.symm (e H) : Model A)) at h
    simp only [e.symm_apply_apply] at h
    rw [hc]
    exact h
  have hbase : i.hom.hom ≫ realBaseStructureMap G.X = realBaseStructureMap A.X :=
    Over.OverMorphism.ext (Over.w i.hom.hom)
  have hconj : i.hom.hom ≫ conjugationByRealPoint G.X.left n =
      (realBaseStructureMap A.X ≫ n) * i.hom.hom * (realBaseStructureMap A.X ≫ n)⁻¹ := by
    rw [conjugationByRealPoint, ← Category.assoc, comp_lift]
    change lift (i.hom.hom ≫ (realBaseStructureMap G.X ≫ n)) (i.hom.hom ≫ 𝟙 G.X) ≫
      GrpObj.conj G.X = _
    rw [Category.comp_id, GrpObj.lift_conj_eq_mul_mul_inv, ← Category.assoc, hbase]
  refine ⟨by simpa only [zpow_ofNat] using hpair, s, hnon, hsn, hformula, ?_⟩
  rw [← hconj, ← hsn, hformula, MonObj.mul_comp, Category.id_comp, GrpObj.inv_comp,
    Category.assoc, Grp.comp_hom_hom]

end RootReflection

set_option backward.isDefEq.respectTransparency false in
/-- A representative of the algebraic reflection centralizes the root
kernel on points over every test scheme. -/
theorem conjugationByRealPoint_fixes_character_kernel
    (i : A ⟶ G) (s : A ⟶ A) (n : S ⟶ G.X)
    (α : CharacterGroup R A) (c : CocharacterGroup R A)
    (hn : s.hom.hom ≫ i.hom.hom = i.hom.hom ≫ conjugationByRealPoint G.X.left n)
    (hs : s.hom.hom = (𝟙 A.X) * (α.hom.hom ≫ c.hom.hom)⁻¹)
    {X : Over (Spec R)} (p : X ⟶ A.X) (hp : p ≫ α.hom.hom = (1 : X ⟶ (𝔾ₘ R).X)) :
    (p ≫ i.hom.hom) ≫ conjugationByRealPoint G.X.left n = p ≫ i.hom.hom := by
  calc
    _ = (p ≫ s.hom.hom) ≫ i.hom.hom := by simp only [Category.assoc, hn]
    _ = _ := congrArg (fun q : X ⟶ A.X ↦ q ≫ i.hom.hom)
      (reflection_fixes_character_kernel s α c hs p hp)

end Langlands.RealCoveringGroups
