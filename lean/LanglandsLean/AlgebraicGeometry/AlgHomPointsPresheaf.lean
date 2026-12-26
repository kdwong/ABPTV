import LanglandsLean.AlgebraicGeometry.AlgHomGroup
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Over
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# The group of points of a commutative Hopf algebra

For an affine group scheme, evaluation on a scheme over the base identifies
its points with the convolution group of algebra homomorphisms into global sections.
The group law on the spectrum is determined by Yoneda.
-/

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Langlands.AlgebraicGeometry.AlgHomGroup

namespace Langlands.AlgebraicGeometry.AlgHomPointsPresheaf

universe u

variable (R : CommRingCat.{u})
variable (A : Type u) [CommRing A] [HopfAlgebra R A]

/-- For `T` a scheme over `Spec R`, the structure morphism
`T.hom : T.left ⟶ Spec R` induces a ring map `R ⟶ Γ(T.left, ⊤)` by
`Γ ∘ Spec`-adjunction (concretely, by composing the inverse of the
`ΓSpec` iso with the application on global sections).

Blueprint: affine_group_schemes.hopf_spec_grpobj_via_yoneda
-/
noncomputable def overGammaMap (T : Over (Scheme.Spec.obj (op R))) :
    R ⟶ CommRingCat.of (Γ(T.left, ⊤)) :=
  (Scheme.ΓSpecIso R).inv ≫ T.hom.appTop

/-- `T : Over (Spec R)` makes `Γ(T.left, ⊤)` into an `R`-algebra via
`overGammaMap`.

Blueprint: affine_group_schemes.hopf_spec_grpobj_via_yoneda
-/
noncomputable def gammaAlgebra (T : Over (Scheme.Spec.obj (op R))) :
    Algebra R (Γ(T.left, ⊤)) :=
  (overGammaMap R T).hom.toAlgebra

/-- The object component of the points presheaf: send a scheme `T` over
`Spec R` to the convolution group `A →ₐ[R] Γ(T.left, ⊤)`.

Blueprint: affine_group_schemes.hopf_spec_grpobj_via_yoneda
-/
noncomputable def pointsObj (T : Over (Scheme.Spec.obj (op R))) : GrpCat.{u} :=
  letI : Algebra R (Γ(T.left, ⊤)) := gammaAlgebra R T
  GrpCat.of (A →ₐ[R] Γ(T.left, ⊤))

/-- The ring map `Γ(T.left) → Γ(T'.left)` induced by a morphism
`g : T' ⟶ T` of schemes over `Spec R`, packaged as an `R`-algebra hom
with respect to the `gammaAlgebra` structures.

Blueprint: affine_group_schemes.hopf_spec_grpobj_via_yoneda
-/
noncomputable def gammaAlgHom {T T' : Over (Scheme.Spec.obj (op R))}
    (g : T' ⟶ T) :
    letI := gammaAlgebra R T
    letI := gammaAlgebra R T'
    Γ(T.left, ⊤) →ₐ[R] Γ(T'.left, ⊤) :=
  letI := gammaAlgebra R T
  letI := gammaAlgebra R T'
  { __ := g.left.appTop.hom
    commutes' := by
      intro r
      -- algebraMap R Γ(T.left) r = (overGammaMap R T).hom r
      -- algebraMap R Γ(T'.left) r = (overGammaMap R T').hom r
      -- g.w : g.left ≫ T.hom = T'.hom, applied to .appTop:
      --   T.hom.appTop ≫ g.left.appTop = T'.hom.appTop.
      change (g.left.appTop.hom) ((overGammaMap R T).hom r) =
        (overGammaMap R T').hom r
      have hw : g.left ≫ T.hom = T'.hom := Over.w g
      have happ : T.hom.appTop ≫ g.left.appTop = T'.hom.appTop := by
        rw [← Scheme.Hom.comp_appTop, hw]
      have hcomp : (Scheme.ΓSpecIso R).inv ≫ T.hom.appTop ≫ g.left.appTop =
          (Scheme.ΓSpecIso R).inv ≫ T'.hom.appTop := by
        rw [happ]
      have := congrArg (fun (h : R ⟶ _) => h.hom r) hcomp
      simp only [CommRingCat.comp_apply, overGammaMap] at this ⊢
      convert this using 1 }

/-- The full points presheaf: `(Over (Spec R))ᵒᵖ ⥤ GrpCat`. Sends
`T : Over (Spec R)` to the convolution group `A →ₐ[R] Γ(T.left, ⊤)`,
and a morphism `g : T' ⟶ T` to post-composition by `gammaAlgHom g`.

Blueprint: affine_group_schemes.hopf_spec_grpobj_via_yoneda
-/
noncomputable def pointsPresheaf :
    (Over (Scheme.Spec.obj (op R)))ᵒᵖ ⥤ GrpCat.{u} where
  obj T := pointsObj R A T.unop
  map {T T'} g :=
    letI := gammaAlgebra R T.unop
    letI := gammaAlgebra R T'.unop
    GrpCat.ofHom
      { toFun := fun f => (gammaAlgHom R g.unop).comp f
        map_one' := by
          ext a
          exact (gammaAlgHom R g.unop).commutes (CoalgebraStruct.counit a)
        map_mul' := fun f₁ f₂ ↦ AlgHom.comp_convMul_distrib (gammaAlgHom R g.unop)
          (WithConv.toConv f₁) (WithConv.toConv f₂) }
  map_id T := by
    letI := gammaAlgebra R T.unop
    apply GrpCat.ext
    intro f
    show (gammaAlgHom R (𝟙 T.unop)).comp f = f
    apply AlgHom.ext
    intro a
    show (gammaAlgHom R (𝟙 T.unop)).toRingHom (f a) = f a
    -- gammaAlgHom of identity is the identity (since 𝟙.left.appTop = 𝟙).
    have hid : ((𝟙 T.unop : T.unop ⟶ T.unop).left.appTop).hom =
        RingHom.id _ := by
      apply RingHom.ext
      intro x
      change (𝟙 T.unop : T.unop ⟶ T.unop).left.appTop.hom x = x
      simp
    have : (gammaAlgHom R (𝟙 T.unop)).toRingHom = RingHom.id _ := by
      apply RingHom.ext
      intro x
      change ((𝟙 T.unop : T.unop ⟶ T.unop).left.appTop).hom x = x
      rw [hid]; rfl
    rw [this]; rfl
  map_comp {T T' T''} g h := by
    letI := gammaAlgebra R T.unop
    letI := gammaAlgebra R T'.unop
    letI := gammaAlgebra R T''.unop
    apply GrpCat.ext
    intro f
    show (gammaAlgHom R (g ≫ h).unop).comp f =
      (gammaAlgHom R h.unop).comp ((gammaAlgHom R g.unop).comp f)
    apply AlgHom.ext
    intro a
    show (gammaAlgHom R (g ≫ h).unop).toRingHom (f a) =
      (gammaAlgHom R h.unop).toRingHom ((gammaAlgHom R g.unop).toRingHom (f a))
    -- (g ≫ h).unop = h.unop ≫ g.unop in the underlying category, and
    -- the appTop functor reverses composition; gammaAlgHom underlying
    -- is just g.left.appTop, so the composition unfolds correctly.
    have hop : (g ≫ h).unop = h.unop ≫ g.unop := rfl
    have hcomp : ((g ≫ h).unop).left.appTop =
        g.unop.left.appTop ≫ h.unop.left.appTop := by
      rw [hop]; show (h.unop.left ≫ g.unop.left).appTop = _
      rw [Scheme.Hom.comp_appTop]
    -- The underlying ring map of (g ≫ h).unop's gammaAlgHom is g.unop.left.appTop.hom
    show (g ≫ h).unop.left.appTop.hom (f a) =
      h.unop.left.appTop.hom (g.unop.left.appTop.hom (f a))
    rw [hcomp]
    rfl

/-! ### Step 3: Representability witness

`Spec A` viewed as a scheme over `Spec R` via the structure morphism
`algebraMap R A`. The forgetful image of `pointsPresheaf` (i.e.,
`T ↦ A →ₐ[R] Γ(T.left, ⊤)` as a set) is naturally isomorphic to the
Yoneda functor `Hom_{Over(Spec R)}(-, Spec A)`, hence representable by
`specObjOver R A`.

The natural bijection comes from the `Γ ⊣ Spec` adjunction restricted
to morphisms over `Spec R`.
-/

/-- `Spec A` regarded as a scheme over `Spec R` via the structure
morphism `algebraMap R A`.

Blueprint: affine_group_schemes.hopf_spec_grpobj_via_yoneda
-/
noncomputable def specObjOver : Over (Scheme.Spec.obj (op R)) :=
  Over.mk (Scheme.Spec.map (op (CommRingCat.ofHom (algebraMap R A))))

set_option backward.isDefEq.respectTransparency.types false in
/-- Forward map: a morphism `T ⟶ specObjOver R A` in `Over (Spec R)`
yields an `R`-algebra hom `A →ₐ[R] Γ(T.left, ⊤)` by applying `Γ`
(i.e., `f.left.appTop`) and pre-composing with the `ΓSpec` iso.

Blueprint: affine_group_schemes.spec_representability_via_global_sections
-/
noncomputable def homOverToAlgHom (T : Over (Scheme.Spec.obj (op R)))
    (f : T ⟶ specObjOver R A) :
    letI := gammaAlgebra R T
    A →ₐ[R] Γ(T.left, ⊤) :=
  letI := gammaAlgebra R T
  { __ := ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ f.left.appTop).hom
    commutes' := by
      intro r
      -- The R-algebra structure on Γ(T.left) is by overGammaMap R T.
      -- We need to show:
      --   φ (algebraMap R A r) = algebraMap R Γ(T.left) r
      -- where φ = (ΓSpecIso A).inv ≫ f.left.appTop.
      -- Both sides factor through T.hom.appTop and (ΓSpecIso R).inv,
      -- using f.left ≫ specObjOver.hom = T.hom (the Over.w of f).
      change (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
          f.left.appTop)).hom (algebraMap R A r) =
        (overGammaMap R T).hom r
      have hw : f.left ≫ (specObjOver R A).hom = T.hom := Over.w f
      -- specObjOver.hom = Spec.map (op (algebraMap R A)).
      -- T.hom.appTop = (f.left ≫ specObjOver.hom).appTop
      --              = specObjOver.hom.appTop ≫ f.left.appTop.
      have happ : (specObjOver R A).hom.appTop ≫ f.left.appTop = T.hom.appTop := by
        rw [← Scheme.Hom.comp_appTop, hw]
      -- Now algebraMap R A factored: (ΓSpecIso R).inv ≫ Spec.map(algebraMap).appTop
      --                            = (ΓSpecIso A).inv ≫ algebraMap (via naturality).
      -- The key naturality: (ΓSpecIso R).inv ≫ Spec.map(g).appTop
      --                   = g ≫ (ΓSpecIso A).inv for g : R ⟶ A.
      -- This is `Scheme.ΓSpecIso_inv_naturality`.
      have hnat : (Scheme.ΓSpecIso R).inv ≫
          (Scheme.Spec.map (op (CommRingCat.ofHom (algebraMap R A)))).appTop =
            CommRingCat.ofHom (algebraMap R A) ≫
              (Scheme.ΓSpecIso (CommRingCat.of A)).inv :=
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R A))).symm
      -- Now compute both sides at r.
      have key : (overGammaMap R T).hom r =
          (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
            f.left.appTop).hom) (algebraMap R A r) := by
        -- overGammaMap R T = (ΓSpecIso R).inv ≫ T.hom.appTop
        --   = (ΓSpecIso R).inv ≫ (specObjOver.hom).appTop ≫ f.left.appTop
        --   [by happ]
        --   = (CommRingCat.ofHom (algebraMap R A)) ≫ (ΓSpecIso A).inv ≫ f.left.appTop
        --   [by hnat — note specObjOver.hom = Spec.map (...)]
        change ((Scheme.ΓSpecIso R).inv ≫ T.hom.appTop).hom r = _
        rw [← happ, ← Category.assoc]
        show ((Scheme.ΓSpecIso R).inv ≫
          (Scheme.Spec.map (op (CommRingCat.ofHom (algebraMap R A)))).appTop ≫
            f.left.appTop).hom r = _
        rw [← Category.assoc, hnat, Category.assoc]
        rfl
      exact key.symm }

set_option backward.isDefEq.respectTransparency false in
/-- Backward map: an R-algebra hom `φ : A →ₐ[R] Γ(T.left, ⊤)` yields a
morphism `T ⟶ specObjOver R A` in `Over (Spec R)` via the `Γ ⊣ Spec`
adjunction.

Blueprint: affine_group_schemes.spec_representability_via_global_sections
-/
noncomputable def algHomToHomOver (T : Over (Scheme.Spec.obj (op R)))
    (φ : letI := gammaAlgebra R T; A →ₐ[R] Γ(T.left, ⊤)) :
    T ⟶ specObjOver R A :=
  letI := gammaAlgebra R T
  Over.homMk
    (ΓSpec.adjunction.homEquiv T.left (op (CommRingCat.of A))
      (op (CommRingCat.ofHom φ.toRingHom)))
    (by
      -- Required: f.left ≫ (specObjOver R A).hom = T.hom.
      letI := gammaAlgebra R T
      -- Step 1: the composite of the algebra-structure ring hom with φ
      -- (as ring homs) is the overGammaMap, because φ is an R-algebra hom.
      have hcompose :
          (CommRingCat.ofHom (algebraMap R A) ≫
            CommRingCat.ofHom φ.toRingHom) = overGammaMap R T := by
        ext r
        change φ ((algebraMap (↑R) A) r) = (overGammaMap R T).hom r
        rw [φ.commutes r]
        rfl
      -- Step 2: (homEquiv).symm T.hom = op (overGammaMap R T).
      -- This uses the formula (homEquiv).symm h = F.map h ≫ counit.app Y.
      have hSymm : (ΓSpec.adjunction.homEquiv T.left (op R)).symm T.hom =
          op (overGammaMap R T) := by
        rw [Adjunction.homEquiv_counit, ΓSpec.adjunction_counit_app]
        -- The LHS is now: Γ.rightOp.map T.hom ≫ op (ΓSpecIso R).inv
        --   = op T.hom.appTop ≫ op (ΓSpecIso R).inv
        --   = op ((ΓSpecIso R).inv ≫ T.hom.appTop)
        --   = op (overGammaMap R T)
        rfl
      -- Therefore: homEquiv (op (overGammaMap R T)) = T.hom.
      have hTHom : (ΓSpec.adjunction.homEquiv T.left (op R))
          (op (overGammaMap R T)) = T.hom := by
        have := congrArg (ΓSpec.adjunction.homEquiv T.left (op R)) hSymm
        rw [Equiv.apply_symm_apply] at this
        exact this.symm
      -- Final composition: f.left ≫ specObjOver.hom by adjunction naturality_right.
      show (ΓSpec.adjunction.homEquiv T.left (op (CommRingCat.of A)))
          (op (CommRingCat.ofHom φ.toRingHom)) ≫
          (specObjOver R A).hom = T.hom
      change (ΓSpec.adjunction.homEquiv T.left (op (CommRingCat.of A)))
          (op (CommRingCat.ofHom φ.toRingHom)) ≫
          Scheme.Spec.map (op (CommRingCat.ofHom (algebraMap R A))) = T.hom
      rw [← Adjunction.homEquiv_naturality_right]
      -- (op φ.toRingHom) ≫ (op (algebraMap R A)) = op (algebraMap R A ≫ φ.toRingHom)
      --                                            = op (overGammaMap R T).
      have hop :
          (op (CommRingCat.ofHom φ.toRingHom) ≫
            op (CommRingCat.ofHom (algebraMap R A)) :
            op Γ(T.left, ⊤) ⟶ op R) =
          (op (overGammaMap R T) : op Γ(T.left, ⊤) ⟶ op R) := by
        show op (CommRingCat.ofHom (algebraMap R A) ≫
            CommRingCat.ofHom φ.toRingHom) = op (overGammaMap R T)
        rw [hcompose]
      rw [hop]
      exact hTHom)

set_option backward.isDefEq.respectTransparency false in
/-- The representability witness: the forgetful image of
`pointsPresheaf` is naturally isomorphic to `Hom_{Over Spec R}(-, Spec A)`,
hence representable by `specObjOver R A`.

Blueprint: affine_group_schemes.spec_representability_via_global_sections
-/
noncomputable def specRepresentability :
    (pointsPresheaf R A ⋙ forget GrpCat).RepresentableBy (specObjOver R A) where
  homEquiv {T : Over (Scheme.Spec.obj (op R))} :=
    letI := gammaAlgebra R T
    { toFun := homOverToAlgHom R A T
      invFun := algHomToHomOver R A T
      left_inv := by
        intro f
        -- Roundtrip: algHomToHomOver ∘ homOverToAlgHom on f reduces
        -- to f via the adjunction's (homEquiv).apply_symm_apply on f.left.
        apply Over.OverMorphism.ext
        show ΓSpec.adjunction.homEquiv T.left (op (CommRingCat.of A))
            (op (CommRingCat.ofHom
              ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ f.left.appTop).hom))
            = f.left
        -- This is `(homEquiv).apply_symm_apply f.left`, with the symm
        -- formula unfolded.
        have hSymm :
            (ΓSpec.adjunction.homEquiv T.left (op (CommRingCat.of A))).symm
              f.left =
            op (CommRingCat.ofHom
              ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ f.left.appTop).hom) := by
          rw [Adjunction.homEquiv_counit,
            ΓSpec.adjunction_counit_app]
          rfl
        rw [← hSymm, Equiv.apply_symm_apply]
      right_inv := by
        intro φ
        -- Roundtrip: homOverToAlgHom ∘ algHomToHomOver on φ reduces to φ
        -- via (homEquiv).symm_apply_apply on op (φ.toRingHom).
        apply AlgHom.ext
        intro a
        -- Use symm_apply_apply for the adjunction homEquiv.
        have happ :=
          (ΓSpec.adjunction.homEquiv T.left (op (CommRingCat.of A))).symm_apply_apply
            (op (CommRingCat.ofHom φ.toRingHom))
        rw [Adjunction.homEquiv_counit, ΓSpec.adjunction_counit_app] at happ
        -- happ : op (...) ≫ op (ΓSpecIso A).inv = op (CommRingCat.ofHom φ.toRingHom).
        -- Take .unop to get a CommRingCat hom equality.
        have hunop := congrArg Quiver.Hom.unop happ
        -- Apply both sides at a (as functions, via CommRingCat hom coercion).
        have := congrArg (fun (r : CommRingCat.of A ⟶
            CommRingCat.of (Γ(T.left, ⊤) : CommRingCat)) => r.hom a) hunop
        -- The LHS reduces to ((ΓSpecIso A).inv ≫ ...).hom a,
        -- the RHS to (CommRingCat.ofHom φ.toRingHom).hom a = φ a.
        simpa [homOverToAlgHom, algHomToHomOver] using this }
  homEquiv_comp := by
    intro X X' g f
    -- Naturality of the homEquiv: both sides reduce to the AlgHom
    -- with underlying ring hom `(ΓSpecIso A).inv ≫ f.left.appTop ≫ g.left.appTop`.
    letI := gammaAlgebra R X
    letI := gammaAlgebra R X'
    apply AlgHom.ext
    intro a
    show ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        (g ≫ f).left.appTop).hom a =
      ((gammaAlgHom R g).comp
        (homOverToAlgHom R A X' f)) a
    -- Unfold gammaAlgHom and homOverToAlgHom: both sides are
    -- g.left.appTop ((ΓSpecIso A).inv ≫ f.left.appTop applied to a).
    show ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        (g ≫ f).left.appTop).hom a =
      g.left.appTop.hom (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        f.left.appTop).hom a)
    -- (g ≫ f).left = g.left ≫ f.left in Over; appTop is contravariant.
    have hcomp : (g ≫ f).left.appTop = f.left.appTop ≫ g.left.appTop := by
      show (g.left ≫ f.left).appTop = _
      rw [Scheme.Hom.comp_appTop]
    rw [hcomp]
    rfl

/-- The group object structure on `Spec A` over `Spec R`, constructed
via the Yoneda lemma from the convolution group on
`A →ₐ[R] Γ(T.left, ⊤)`.

Blueprint: affine_group_schemes.hopf_spec_grpobj_via_yoneda
-/
noncomputable instance hopfSpecGrpObj : GrpObj (specObjOver R A) :=
  GrpObj.ofRepresentableBy (specObjOver R A) (pointsPresheaf R A)
    (specRepresentability R A)

end Langlands.AlgebraicGeometry.AlgHomPointsPresheaf
