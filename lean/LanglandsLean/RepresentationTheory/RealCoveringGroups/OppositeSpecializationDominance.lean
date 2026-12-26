import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecializationGroupComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponentialPower
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OppositeSpecializationProduct
import LanglandsLean.AlgebraicGroups.Tori.SplitTorusSmooth

/-!
# Dominance of opposite multiplication and connectedness of the Levi

The home entry is `unitary_shimura.cocharacter_conjugation`.
The opposite product has surjective differential at the identity.
Dominance and universal injectivity give irreducibility of the filtration
after extending scalars to any algebraically closed field.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite TauCeti
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.AlgHomPointsPresheaf Langlands.Tori
open scoped CategoryTheory.MonObj MonoidalCategory TensorProduct ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsTopology
  originalCompactComponentsSmooth

local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local notation "Tangent" Q:arg => GroupLieAlgebra (Chart Q) (pt ⟶ Grp.X Q)

attribute [local instance] originalCompactComponentsCharted originalCompactComponentsLieGroup originalCompactComponentsT2
  finiteDimensionalGroupLieAlgebra

open CategoryTheory.CartesianMonoidalCategory Filter

set_option backward.isDefEq.respectTransparency false in
private theorem opposite_mfderiv_exp_zero_apply
    (Q : Grp (Over S)) [IsAffine Q.X.left] [Smooth Q.X.hom] (v : Model Q) :
    @Eq (Model Q) (mfderiv 𝓘(ℝ, Model Q) (Chart Q)
      (fun z : Model Q ↦ lieGroupExp (I := Chart Q) (G := pt ⟶ Q.X) z) 0 v) v := by
  let e : Model Q → (pt ⟶ Q.X) := fun z ↦ lieGroupExp (I := Chart Q) z
  have he : ContMDiff 𝓘(ℝ, Model Q) (Chart Q) ∞ e := contMDiff_lieGroupExp
  let l : ℝ →L[ℝ] Model Q := (1 : ℝ →L[ℝ] ℝ).smulRight v
  have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Model Q) l 0 = l :=
    l.hasFDerivAt.hasMFDerivAt.mfderiv
  have hl : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Model Q) ∞ l := l.contMDiff
  have h := mfderiv_comp_apply_of_eq (0 : ℝ) (he.mdifferentiableAt (x := 0) (by simp))
    (hl.mdifferentiableAt (x := 0) (by simp)) (map_zero l) (1 : ℝ)
  rw [hd] at h
  have hcurve : e ∘ l = fun t : ℝ ↦ lieGroupExp (I := Chart Q) (t • v) := rfl
  rw [hcurve, mfderiv_lieGroupExp_smul_zero] at h
  have h1 : l (1 : ℝ) = v := by
    change (1 : ℝ) • v = v
    exact one_smul ℝ v
  exact (congrArg (fun z : Model Q ↦ mfderiv 𝓘(ℝ, Model Q) (Chart Q) e 0 z) h1.symm).trans h.symm

set_option backward.isDefEq.respectTransparency false in
private theorem opposite_expImage_comp_differential
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U G : Grp (Over S)} [IsAffine U.X.left] [Smooth U.X.hom]
    [IsAffine G.X.left] [Smooth G.X.hom] (i : U ⟶ G) (p : P →L[ℝ] Model U) :
    let f : P → (pt ⟶ G.X) := fun v ↦ realGroupHom i (lieGroupExp (I := Chart U) (p v))
    ContMDiff 𝓘(ℝ, P) (Chart G) ∞ f ∧ f 0 = 1 ∧
      ∀ v, @Eq (Model G) (mfderiv 𝓘(ℝ, P) (Chart G) f 0 v)
        (LieGroups.homLieDifferential (I := Chart U) (J := Chart G) (realGroupHom i) (p v)) := by
  intro f
  let e : Model U → (pt ⟶ U.X) := fun x ↦ lieGroupExp (I := Chart U) x
  have he : ContMDiff 𝓘(ℝ, Model U) (Chart U) ∞ e := contMDiff_lieGroupExp
  have h₀ : e (p 0) = 1 := by rw [map_zero]; exact lieGroupExp_zero
  have hi := realGroupHom_smooth i
  refine ⟨hi.comp (he.comp p.contMDiff), ?_, ?_⟩
  · change realGroupHom i (e (p 0)) = 1
    rw [h₀, map_one]
  · intro v
    have hpSmooth : ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, Model U) ∞ p := p.contMDiff
    have hp := mfderiv_comp_apply_of_eq (0 : P) (he.mdifferentiableAt (x := 0) (by simp))
      (hpSmooth.mdifferentiableAt (x := 0) (by simp)) (map_zero p) v
    have hdp : mfderiv 𝓘(ℝ, P) 𝓘(ℝ, Model U) p 0 = p :=
      p.hasFDerivAt.hasMFDerivAt.mfderiv
    rw [hdp] at hp
    have hep : @Eq (Model U) (mfderiv 𝓘(ℝ, P) (Chart U) (e ∘ p) 0 v) (p v) :=
      hp.trans (opposite_mfderiv_exp_zero_apply U (p v))
    have hi' := mfderiv_comp_apply_of_eq (0 : P) (hi.mdifferentiableAt (x := 1) (by simp))
      ((he.comp p.contMDiff).mdifferentiableAt (x := 0) (by simp)) h₀ v
    rw [hep] at hi'
    exact hi'

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- If the differential images of two smooth affine real algebraic groups
span the tangent space of the ambient group, their multiplication morphism
is dominant after extension of scalars to any field.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem isDominant_scalarExtension_subgroupMultiplication_of_differential_sup_eq_top
    (k : Type) [Field k] [Algebra ℝ k]
    {U P G : Grp (Over S)}
    [IsAffine U.X.left] [Smooth U.X.hom] [IsAffine P.X.left] [Smooth P.X.hom]
    [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    (i : U ⟶ G) (j : P ⟶ G)
    (h : (LieGroups.homLieDifferential (I := Chart U) (J := Chart G) (realGroupHom i)).toLinearMap.range ⊔
      (LieGroups.homLieDifferential (I := Chart P) (J := Chart G) (realGroupHom j)).toLinearMap.range = ⊤) :
    let f : U.X ⊗ P.X ⟶ G.X :=
      (fst U.X P.X ≫ i.hom.hom) * (snd U.X P.X ≫ j.hom.hom)
    IsDominant (((Over.pullback (Spec.map
      (CommRingCat.ofHom (algebraMap ℝ k)))).map f).left) := by
  intro f
  let E := Model U × Model P
  let a : E →L[ℝ] Model U := ContinuousLinearMap.fst ℝ (Model U) (Model P)
  let b : E →L[ℝ] Model P := ContinuousLinearMap.snd ℝ (Model U) (Model P)
  let F : E → (pt ⟶ G.X) := fun v ↦
    realGroupHom i (lieGroupExp (I := Chart U) (a v)) *
      realGroupHom j (lieGroupExp (I := Chart P) (b v))
  obtain ⟨hi, hi₀, hdi⟩ := opposite_expImage_comp_differential i a
  obtain ⟨hj, hj₀, hdj⟩ := opposite_expImage_comp_differential j b
  have hF : ContMDiff 𝓘(ℝ, E) (Chart G) ∞ F := hi.mul hj
  have hF₀ : F 0 = 1 := by
    exact (congrArg₂ (· * ·) hi₀ hj₀).trans (one_mul _)
  have hdF : Function.Surjective (mfderiv 𝓘(ℝ, E) (Chart G) F 0) := by
    intro z
    have hz : z ∈ (⊤ : Submodule ℝ (Tangent G)) := trivial
    rw [← h] at hz
    obtain ⟨_, ⟨u, rfl⟩, _, ⟨p, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hz
    refine ⟨(u, p), ?_⟩
    change @Eq (Model G) (mfderiv 𝓘(ℝ, E) (Chart G) F 0 (u, p)) _
    rw [mfderiv_mul_at_zero_apply hi hj hi₀ hj₀, hdi, hdj]
    rfl
  obtain ⟨V, hV, ho, h1⟩ := mem_nhds_iff.mp
    (range_mem_nhds_of_surjective_mfderiv hF hF₀ hdF)
  let : IsAffineHom U.X.hom := isAffineHom_of_isAffine _
  let : IsAffineHom P.X.hom := isAffineHom_of_isAffine _
  let : IsAffine (U.X ⊗ P.X).left := by rw [Over.tensorObj_left]; infer_instance
  let : GeometricallyConnected (G.X.left ↘ S) := inferInstanceAs (GeometricallyConnected G.X.hom)
  apply isDominant_scalarExtension_of_open_realPoints_range k G.X.left f ho ⟨1, h1⟩
  intro y hy
  obtain ⟨v, rfl⟩ := hV hy
  refine ⟨lift (lieGroupExp (I := Chart U) (a v)) (lieGroupExp (I := Chart P) (b v)), ?_⟩
  change lift _ _ ≫ ((fst U.X P.X ≫ i.hom.hom) * (snd U.X P.X ≫ j.hom.hom)) = F v
  simp only [MonObj.comp_mul, ← Category.assoc, lift_fst, lift_snd]
  rfl

open LieAlgebra LieModule

open LieAlgebra LieModule

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- After extension to an algebraically closed field, the second subgroup
in a dominant universally injective product is irreducible.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem irreducibleSpace_scalarExtension_of_dominant_universallyInjective_subgroupProduct
    (k : Type) [Field k] [Algebra ℝ k] [IsAlgClosed k]
    {U P G : Grp (Over S)} (i : U ⟶ G) (j : P ⟶ G)
    [IsAffine U.X.left] [IsAffine P.X.left]
    [LocallyOfFiniteType U.X.hom] [LocallyOfFiniteType P.X.hom] :
    let b := Spec.map (CommRingCat.ofHom (algebraMap ℝ k))
    let F := Over.pullback b
    let f : U.X ⊗ P.X ⟶ G.X :=
      (fst U.X P.X ≫ i.hom.hom) * (snd U.X P.X ≫ j.hom.hom)
    IrreducibleSpace (F.obj G.X).left → IsDominant (F.map f).left →
      UniversallyInjective f.left → IrreducibleSpace (F.obj P.X).left := by
  intro b F f hG hdom hinj
  let U' := F.mapGrp.obj U
  let P' := F.mapGrp.obj P
  let G' := F.mapGrp.obj G
  let i' := F.mapGrp.map i
  let j' := F.mapGrp.map j
  let D := U.X ⊗ P.X
  let D' := U'.X ⊗ P'.X
  let E : D' ≅ F.obj D := Functor.Monoidal.μIso F U.X P.X
  let g : D' ⟶ G'.X :=
    (fst U'.X P'.X ≫ i'.hom.hom) * (snd U'.X P'.X ≫ j'.hom.hom)
  let : GrpObj (F.obj G.X) := G'.grp
  have he : E.hom ≫ F.map f = g := by
    change Functor.LaxMonoidal.μ F U.X P.X ≫ F.map
      ((fst U.X P.X ≫ i.hom.hom) * (snd U.X P.X ≫ j.hom.hom)) = _
    rw [Functor.map_mul, MonObj.comp_mul]
    simp only [Functor.map_comp, ← Category.assoc, Functor.Monoidal.μ_fst,
      Functor.Monoidal.μ_snd]
    rfl
  let : IsIso E.hom.left := Functor.map_isIso (Over.forget (Spec (.of k))) E.hom
  have he' : E.hom.left ≫ (F.map f).left = g.left :=
    congrArg (fun q : D' ⟶ G'.X ↦ q.left) he
  let : IsDominant (F.map f).left := hdom
  have hg : IsDominant g.left := he' ▸ inferInstanceAs (IsDominant (E.hom.left ≫ (F.map f).left))
  have hs : (F.map f).left ≫ pullback.snd G.X.hom b = pullback.snd D.hom b := by
    simp only [F, Over.pullback_map_left, pullback.lift_snd]
    rfl
  have hf : (F.map f).left ≫ pullback.fst G.X.hom b = pullback.fst D.hom b ≫ f.left := by
    simp only [F, Over.pullback_map_left, pullback.lift_fst]
    rfl
  have hp := IsPullback.of_right (h₁₁ := (F.map f).left) (h₂₁ := f.left) (by
    rw [hs, Over.w f]
    exact (IsPullback.of_hasPullback D.hom b).flip) hf
    (IsPullback.of_hasPullback G.X.hom b).flip
  let : UniversallyInjective (F.map f).left :=
    MorphismProperty.of_isPullback (P := @UniversallyInjective) hp.flip hinj
  have hgi : Function.Injective g.left := by
    rw [← he']
    exact (F.map f).left.injective.comp E.hom.left.homeomorph.injective
  let : IsAffineHom U.X.hom := isAffineHom_of_isAffine _
  let : IsAffineHom P.X.hom := isAffineHom_of_isAffine _
  let : IsAffine U'.X.left := inferInstanceAs (IsAffine (pullback U.X.hom b))
  let : IsAffine P'.X.left := inferInstanceAs (IsAffine (pullback P.X.hom b))
  let : IsAffineHom U'.X.hom := isAffineHom_of_isAffine _
  let : IsAffineHom P'.X.hom := isAffineHom_of_isAffine _
  let : IsAffine D'.left := by change IsAffine (U'.X ⊗ P'.X).left; rw [Over.tensorObj_left]; infer_instance
  let : LocallyOfFiniteType U'.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd U.X.hom b))
  let : LocallyOfFiniteType P'.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd P.X.hom b))
  let : LocallyOfFiniteType D'.hom := by
    change LocallyOfFiniteType (pullback.fst U'.X.hom P'.X.hom ≫ U'.X.hom)
    infer_instance
  let : IsNoetherian D'.left := { __ := LocallyOfFiniteType.isLocallyNoetherian D'.hom }
  let : IrreducibleSpace G'.X.left := hG
  let : IrreducibleSpace D'.left :=
    irreducibleSpace_of_dominant_injective_subgroup_multiplication i' j' hg hgi
  let q : D' ⟶ P'.X := snd U'.X P'.X
  let s : P'.X ⟶ D' := lift (1 : P'.X ⟶ U'.X) (𝟙 P'.X)
  have hq : Function.Surjective q.left := by
    intro z
    refine ⟨s.left z, ?_⟩
    have hsq : s ≫ q = 𝟙 P'.X := lift_snd _ _
    have hsq' : s.left ≫ q.left = 𝟙 P'.X.left := congrArg (fun p : P'.X ⟶ P'.X ↦ p.left) hsq
    rw [← Scheme.Hom.comp_apply, hsq']
    rfl
  exact hq.irreducibleSpace q.left.continuous

set_option backward.isDefEq.respectTransparency false in
/-- It suffices to test geometric connectedness over algebraically closed
field extensions of the base field.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem geometricallyConnected_of_connected_algClosed_scalarExtension
    {X : Scheme} {k : Type} [Field k] (f : X ⟶ Spec (.of k))
    (h : ∀ (B : Type) [Field B] [Algebra k B] [IsAlgClosed B],
      ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k B))))) :
    GeometricallyConnected f := by
  rw [GeometricallyConnected.eq_geometrically,
    geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro B _ _
  let b := Spec.map (CommRingCat.ofHom (algebraMap k B))
  let e := Spec.map (CommRingCat.ofHom (algebraMap B (AlgebraicClosure B)))
  have hb : e ≫ b = Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure B))) := by
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact (IsScalarTower.algebraMap_eq k B (AlgebraicClosure B)).symm
  let E := pullbackLeftPullbackSndIso f b e
  have h' : ConnectedSpace ↥(pullback f (e ≫ b)) := hb ▸ h (AlgebraicClosure B)
  let : ConnectedSpace ↥(pullback (pullback.snd f b) e) :=
    E.hom.homeomorph.connectedSpace_iff.mpr h'
  let p := pullback.fst (pullback.snd f b) e
  let : Surjective e := inferInstanceAs (Surjective
    (Spec.map (CommRingCat.ofHom (algebraMap B (AlgebraicClosure B)))))
  let : Surjective p := MorphismProperty.pullback_fst (P := @Surjective) _ _ inferInstance
  exact p.surjective.connectedSpace p.continuous

end Langlands.RealCoveringGroups
