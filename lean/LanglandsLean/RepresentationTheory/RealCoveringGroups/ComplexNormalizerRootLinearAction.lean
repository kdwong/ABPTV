import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexNormalizerTorusAction
import Mathlib.LinearAlgebra.Dual.Defs

/-! # The complex normalizer action on the real root functionals -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

local notation "R" => CommRingCat.of ℝ
local notation "SR" => specOver ℝ ℝ
local notation "SC" => specOver ℝ ℂ
local notation "b" => specOverHom ℝ (Algebra.ofId ℝ ℂ)

local instance rootLinearOver (A : Grp (Over (Spec R))) : A.X.left.Over (Spec R) := ⟨A.X.hom⟩
local instance rootLinearGrpObj (A : Grp (Over (Spec R))) :
    GrpObj (A.X.left.asOver (Spec R)) := A.grp
local instance rootLinearSmooth (A : Grp (Over (Spec R))) [h : Smooth A.X.hom] :
    Smooth (A.X.left ↘ Spec R) := h
local instance rootLinearTopology (A : Grp (Over (Spec R))) :
    TopologicalSpace (SR ⟶ A.X) := realPointsTopology A.X.left
local instance rootLinearCharts (A : Grp (Over (Spec R))) [IsAffine A.X.left] [Smooth A.X.hom] :
    ChartedSpace (Fin (realPointsDimension A.X.left) → ℝ) (SR ⟶ A.X) :=
  realPointsChartedSpace A.X.left

local notation "Chart" A:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X A))) → ℝ)
local notation "Tangent" A:arg => GroupLieAlgebra (Chart A) (SR ⟶ Grp.X A)

local instance rootLinearLieGroup (A : Grp (Over (Spec R))) [IsAffine A.X.left] [Smooth A.X.hom] :
    LieGroup (Chart A) ∞ (SR ⟶ A.X) := realPoints_lieGroup A.X.left
local instance rootLinearT2 (A : Grp (Over (Spec R))) [IsAffine A.X.left] :
    T2Space (SR ⟶ A.X) := realPoints_t2Space A.X.left
local instance rootLinearMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

section RealTangent

variable (A : Grp (Over (Spec R))) [IsAffine A.X.left] [Smooth A.X.hom]

set_option backward.isDefEq.respectTransparency false in
private def realPointAut : Aut A →* MulAut (SR ⟶ A.X) where
  toFun s := ((yonedaGrp.mapIso s).app (op SR)).groupIsoToMulEquiv
  map_one' := by
    apply MulEquiv.ext
    intro p
    change (p : SR ⟶ A.X) ≫ (𝟙 A : A ⟶ A).hom.hom = p
    simp only [Grp.id_hom_hom, Category.comp_id]
  map_mul' s t := by
    apply MulEquiv.ext
    intro p
    change p ≫ (s * t).hom.hom.hom = (p ≫ t.hom.hom.hom) ≫ s.hom.hom.hom
    rw [Aut.Aut_mul_def, Iso.trans_hom, Grp.comp_hom_hom, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem contMDiff_realPointAut (s : Aut A) :
    ContMDiff (Chart A) (Chart A) ∞ (realPointAut A s) := by
  let f := s.hom.hom.hom.left
  let : f.IsOver (Spec R) := ⟨Over.w s.hom.hom.hom⟩
  let : IsMonHom (f.asOver (Spec R)) := inferInstanceAs (IsMonHom s.hom.hom.hom)
  exact contMDiff_realPointsMap A.X.left f

set_option backward.isDefEq.respectTransparency false in
/-- Algebraic automorphisms act on the original real tangent space by
differentiation at the identity.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
def realPointTangentAut : Aut A →* (Tangent A ≃ₗ[ℝ] Tangent A) where
  toFun s := (LieGroups.equivLieEquiv (realPointAut A s) (contMDiff_realPointAut A s)
    (by
      change ContMDiff (Chart A) (Chart A) ∞ (⇑((realPointAut A s)⁻¹))
      rw [← map_inv]
      exact contMDiff_realPointAut A s⁻¹)).toLinearEquiv
  map_one' := by
    apply LinearEquiv.ext
    intro v
    change LieGroups.homLieDifferential (I := Chart A) (J := Chart A)
      (realPointAut A 1).toMonoidHom v = v
    rw [map_one]
    exact DFunLike.congr_fun (LieGroups.homLieDifferential_id (I := Chart A)) v
  map_mul' s t := by
    apply LinearEquiv.ext
    intro v
    let D (f : (SR ⟶ A.X) →* (SR ⟶ A.X)) :=
      LieGroups.homLieDifferential (I := Chart A) (J := Chart A) f
    change D (realPointAut A (s * t)).toMonoidHom v =
      D (realPointAut A s).toMonoidHom (D (realPointAut A t).toMonoidHom v)
    rw [map_mul]
    exact DFunLike.congr_fun (LieGroups.homLieDifferential_comp
      (realPointAut A t).toMonoidHom (realPointAut A s).toMonoidHom
      (contMDiff_realPointAut A t) (contMDiff_realPointAut A s)) v

/-- Evaluation of the tangent action is the differential of the algebraic
automorphism on the original real points. -/
theorem realPointTangentAut_apply (s : Aut A) (v : Tangent A) :
    let f : (SR ⟶ A.X) →* (SR ⟶ A.X) := ((yonedaGrp.map s.hom).app (op SR)).hom
    realPointTangentAut A s v =
      LieGroups.homLieDifferential (I := Chart A) (J := Chart A) f v := rfl

/-- The induced action on the real dual tangent space is pullback by the
inverse differential.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
def realPointTangentDualAut :
    Aut A →* (Module.Dual ℝ (Tangent A) ≃ₗ[ℝ] Module.Dual ℝ (Tangent A)) where
  toFun s := (realPointTangentAut A s).symm.dualMap
  map_one' := by
    rw [map_one]
    apply LinearEquiv.ext
    intro f
    apply LinearMap.ext
    intro v
    rfl
  map_mul' s t := by
    rw [map_mul]
    apply LinearEquiv.ext
    intro f
    apply LinearMap.ext
    intro v
    rfl

/-- The differential at the identity of the real scalar values of an
algebraic character. -/
def characterTangentFunctional (χ : CharacterGroup R A) : Module.Dual ℝ (Tangent A) :=
  (mvfderiv (Chart A) (fun t : SR ⟶ A.X ↦ (characterRealUnit χ t : ℝ)) 1).toLinearMap

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The differentials of the characters trivial at a given point of the
original split real torus form an additive subgroup of its dual Lie algebra.
An algebraic character has differential in this subgroup exactly when
it is trivial at that point.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem exists_addSubgroup_characterTangentFunctional_trivial
    (hA : IsSplitTorus ℝ A) (x : SR ⟶ A.X) :
    ∃ U : AddSubgroup (Module.Dual ℝ (Tangent A)), ∀ χ : CharacterGroup R A,
      characterTangentFunctional A χ ∈ U ↔ characterRealUnit χ x = 1 := by
  let : Smooth (A.X.left ↘ Spec R) := inferInstanceAs (Smooth A.X.hom)
  let : IsCommMonObj (𝔾ₘ R).X :=
    (isSplitTorus_splitTorus ℝ (FGModuleCat.of ℤ ℤ)).isCommMonObj
  let d (χ : A ⟶ 𝔾ₘ R) := characterTangentFunctional A χ
  have hd : Function.Injective d := by
    intro χ ψ h
    apply characterRealValue_mvfderiv_injective A hA
    apply ContinuousLinearMap.ext
    intro v
    exact DFunLike.congr_fun h v
  have hmul (χ ψ : A ⟶ 𝔾ₘ R) : d (χ * ψ) = d χ + d ψ := by
    let f (ξ : A ⟶ 𝔾ₘ R) (t : SR ⟶ A.X) : ℝ := characterRealUnit ξ t
    have hs (ξ : A ⟶ 𝔾ₘ R) : ContMDiff (Chart A) 𝓘(ℝ, ℝ) ∞ (f ξ) :=
      Units.contMDiff_val.comp (contMDiff_characterRealUnit A ξ)
    have h₁ (ξ : A ⟶ 𝔾ₘ R) : f ξ 1 = 1 :=
      congrArg Units.val (characterRealUnit_one A ξ)
    have he : f (χ * ψ) = f χ * f ψ :=
      funext fun t ↦ congrArg Units.val (characterRealUnit_mul A χ ψ t)
    apply LinearMap.ext
    intro v
    change mvfderiv (Chart A) (f (χ * ψ)) 1 v =
      mvfderiv (Chart A) (f χ) 1 v + mvfderiv (Chart A) (f ψ) 1 v
    rw [he, mvfderiv_mul ((hs χ).mdifferentiableAt (by simp))
      ((hs ψ).mdifferentiableAt (by simp)), h₁, h₁]
    simp only [one_smul, add_apply, add_comm]
  have hzero : d 1 = 0 := by
    have h := hmul 1 1
    rw [one_mul, ← add_zero (d 1)] at h
    exact (add_left_cancel (show d 1 + 0 = d 1 + d 1 by simpa only [add_zero] using h)).symm
  let D : (A ⟶ 𝔾ₘ R) →* Multiplicative (Module.Dual ℝ (Tangent A)) :=
    { toFun := fun χ ↦ Multiplicative.ofAdd (d χ)
      map_one' := hzero
      map_mul' := hmul }
  let ev : (A ⟶ 𝔾ₘ R) →* ℝˣ :=
    { toFun := fun χ ↦ characterRealUnit χ x
      map_one' := characterRealUnit_trivial A x
      map_mul' := fun χ ψ ↦ characterRealUnit_mul A χ ψ x }
  refine ⟨(ev.ker.map D).toAddSubgroup, fun χ ↦ ?_⟩
  change D χ ∈ ev.ker.map D ↔ ev χ = 1
  constructor
  · rintro ⟨ψ, hψ, he⟩
    have h : ψ = χ := hd (congrArg Multiplicative.toAdd he)
    exact MonoidHom.mem_ker.mp (h ▸ hψ)
  · intro h
    exact ⟨χ, MonoidHom.mem_ker.mpr h, rfl⟩

set_option backward.isDefEq.respectTransparency false in
private theorem characterTangentFunctional_comp (s : Aut A) (χ : CharacterGroup R A)
    (v : Tangent A) :
    characterTangentFunctional A (s.hom ≫ χ) v =
      characterTangentFunctional A χ (realPointTangentAut A s v) := by
  let e := realPointAut A s
  let : Smooth (A.X.left ↘ Spec R) := inferInstanceAs (Smooth A.X.hom)
  let f (t : SR ⟶ A.X) : ℝ := characterRealUnit χ t
  have hf : ContMDiff (Chart A) 𝓘(ℝ, ℝ) ∞ f :=
    Units.contMDiff_val.comp (contMDiff_characterRealUnit A χ)
  have hval (t : SR ⟶ A.X) : (characterRealUnit (s.hom ≫ χ) t : ℝ) = f (e t) := by
    change (characterRealUnit (s.hom ≫ χ) t : ℝ) =
      (characterRealUnit χ (t ≫ s.hom.hom.hom) : ℝ)
    rw [characterRealUnit_val, characterRealUnit_val]
    change pointAlgHom A.X.left t (characterCoordinate R (s.hom ≫ χ)) =
      pointAlgHom A.X.left (t ≫ s.hom.hom.hom) (characterCoordinate R χ)
    rw [pointAlgHom_postcomp, characterCoordinate, Grp.comp_hom_hom, Over.comp_left,
      Scheme.Hom.comp_appTop]
    rfl
  change mvfderiv (Chart A) (fun t : SR ⟶ A.X ↦ (characterRealUnit (s.hom ≫ χ) t : ℝ)) 1 v = _
  rw [show (fun t : SR ⟶ A.X ↦ (characterRealUnit (s.hom ≫ χ) t : ℝ)) = f ∘ e from funext hval]
  have hderiv := mvfderiv_comp_apply_of_eq (I := Chart A) (I' := Chart A)
    (1 : SR ⟶ A.X) (hf.mdifferentiableAt (by simp))
    ((contMDiff_realPointAut A s).mdifferentiableAt (by simp)) e.map_one v
  exact hderiv

set_option backward.isDefEq.respectTransparency false in
/-- The action on the differentiated character agrees with transport of the
original algebraic character by the inverse torus automorphism.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem realPointTangentDualAut_characterTangentFunctional (s : Aut A) (χ : CharacterGroup R A) :
    realPointTangentDualAut A s (characterTangentFunctional A χ) =
      characterTangentFunctional A (s.inv ≫ χ) := by
  apply LinearMap.ext
  intro v
  change characterTangentFunctional A χ ((realPointTangentAut A s).symm v) =
    characterTangentFunctional A (s.inv ≫ χ) v
  change characterTangentFunctional A χ ((realPointTangentAut A s)⁻¹ v) = _
  rw [← map_inv]
  exact (characterTangentFunctional_comp A s⁻¹ χ v).symm

end RealTangent

private def restrictLinearAction {D V : Type*} [Group D] [AddCommGroup V] [Module ℝ V]
    (a : D →* (V ≃ₗ[ℝ] V)) (U : Submodule ℝ V)
    (hU : ∀ q, U.map (a q).toLinearMap = U) : D →* (U ≃ₗ[ℝ] U) where
  toFun q := (a q).ofSubmodules U U (hU q)
  map_one' := by
    apply LinearEquiv.ext
    intro v
    apply Subtype.ext
    change a 1 (v : V) = v
    rw [map_one]
    rfl
  map_mul' q q' := by
    apply LinearEquiv.ext
    intro v
    apply Subtype.ext
    change a (q * q') (v : V) = a q (a q' v)
    rw [map_mul, LinearEquiv.mul_apply]

section ComplexNormalizer

variable (G : Grp (Over (Spec R))) (P : Subobject G) [IsAffine G.X.left] [Smooth G.X.hom]

local notation "T" => (P : Grp (Over (Spec R)))
local notation "j" => P.arrow.hom.hom
local notation "TC" => subgroupSchemePoints G P SC
local notation "NN" => ((⊤ : Subgroup (SC ⟶ G.X)) ⊓ Subgroup.normalizer (TC : Set (SC ⟶ G.X)))
local notation "W" => (↥NN ⧸ (TC).subgroupOf NN)

variable [IsAffine (Subobject.underlying.obj P).X.left]
  [Smooth (Subobject.underlying.obj P).X.hom]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The complex normalizer quotient acts on the dual of the original real
torus tangent space.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
def complexNormalizerQuotientLinearAction
    (hP : IsClosedSubgroupScheme G P) (hT : IsSplitTorus ℝ T) :
    W →* (Module.Dual ℝ (Tangent T) ≃ₗ[ℝ] Module.Dual ℝ (Tangent T)) :=
  (realPointTangentDualAut T).comp (complexNormalizerQuotientTorusAction G P hP hT)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
theorem complexNormalizerQuotientLinearAction_mk
    (hP : IsClosedSubgroupScheme G P) (hT : IsSplitTorus ℝ T)
    (n : ↥NN) :
    complexNormalizerQuotientLinearAction G P hP hT (QuotientGroup.mk n) =
      realPointTangentDualAut T (complexNormalizerTorusAction G P hP hT n) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The linear action on a differentiated character agrees with the
original complex normalizer action on its algebraic character.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem complexNormalizerQuotientLinearAction_character
    (hP : IsClosedSubgroupScheme G P) (hT : IsSplitTorus ℝ T)
    (n : ↥NN) (χ : CharacterGroup R T) :
    complexNormalizerQuotientLinearAction G P hP hT (QuotientGroup.mk n)
        (characterTangentFunctional T χ) =
      characterTangentFunctional T ((complexNormalizerTorusAction G P hP hT n).inv ≫ χ) := by
  rw [complexNormalizerQuotientLinearAction_mk, realPointTangentDualAut_characterTangentFunctional]

local instance rootLinearAlgebraicGroup : IsAlgebraicGroup G.X.left (Spec R) := inferInstance

set_option backward.isDefEq.respectTransparency false in
/-- The real differentials of the original nontrivial algebraic adjoint
characters. -/
def differentiatedAdjointRoots : Set (Module.Dual ℝ (Tangent T)) :=
  let : (j).left.IsOver (Spec R) := ⟨Over.w j⟩
  characterTangentFunctional T '' {χ : CharacterGroup R T | χ ≠ (0 : T ⟶ 𝔾ₘ R) ∧
    ∃ X : Tangent G, X ≠ 0 ∧ IsAlgebraicAdjointWeight G.X.left (T).X.left (j).left χ X}

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The action of the full complex normalizer quotient permutes the real
differentials of the original nontrivial algebraic adjoint characters.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem complexNormalizerQuotientLinearAction_bijOn_differentiatedAdjointRoots
    (hP : IsClosedSubgroupScheme G P) (hT : IsSplitTorus ℝ T)
    (q : W) :
    Set.BijOn (complexNormalizerQuotientLinearAction G P hP hT q)
      (differentiatedAdjointRoots G P) (differentiatedAdjointRoots G P) := by
  let : (j).left.IsOver (Spec R) := ⟨Over.w j⟩
  let Φ := {χ : CharacterGroup R T | χ ≠ (0 : T ⟶ 𝔾ₘ R) ∧
    ∃ X : Tangent G, X ≠ 0 ∧ IsAlgebraicAdjointWeight G.X.left (T).X.left (j).left χ X}
  change Set.BijOn _ (characterTangentFunctional T '' Φ) (characterTangentFunctional T '' Φ)
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective q
  let s := complexNormalizerTorusAction G P hP hT n
  have hs : Set.BijOn (fun χ : CharacterGroup R T ↦ (s.inv ≫ χ : CharacterGroup R T)) Φ Φ :=
    complexNormalizerTorusAction_bijOn_algebraicAdjointRoots G P hP hT n
  refine ⟨?_, (complexNormalizerQuotientLinearAction G P hP hT (QuotientGroup.mk n)).injective.injOn, ?_⟩
  · rintro _ ⟨χ, hχ, rfl⟩
    exact ⟨s.inv ≫ χ, hs.1 hχ,
      (complexNormalizerQuotientLinearAction_character G P hP hT n χ).symm⟩
  · rintro _ ⟨χ, hχ, rfl⟩
    obtain ⟨ξ, hξ, hξχ⟩ := hs.2.2 hχ
    refine ⟨characterTangentFunctional T ξ, ⟨ξ, hξ, rfl⟩, ?_⟩
    rw [complexNormalizerQuotientLinearAction_character]
    exact congrArg (characterTangentFunctional T) hξχ

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The complex normalizer quotient acts on the real span of the
differentiated roots, including when the original torus has central directions.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
def complexNormalizerQuotientRootSpanAction
    (hP : IsClosedSubgroupScheme G P) (hT : IsSplitTorus ℝ T) :
    let U := Submodule.span ℝ (differentiatedAdjointRoots G P)
    W →* (U ≃ₗ[ℝ] U) := by
  intro U
  let a := complexNormalizerQuotientLinearAction G P hP hT
  have hU (q : W) : U.map (a q).toLinearMap = U := by
    dsimp only [U]
    rw [Submodule.map_span]
    exact congrArg (Submodule.span ℝ)
      (complexNormalizerQuotientLinearAction_bijOn_differentiatedAdjointRoots G P hP hT q).image_eq
  exact restrictLinearAction a U hU

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The action on the root span agrees with the action on the full dual
tangent space. -/
theorem complexNormalizerQuotientRootSpanAction_apply
    (hP : IsClosedSubgroupScheme G P) (hT : IsSplitTorus ℝ T) (q : W)
    (x : Submodule.span ℝ (differentiatedAdjointRoots G P)) :
    (complexNormalizerQuotientRootSpanAction G P hP hT q x : Module.Dual ℝ (Tangent T)) =
      complexNormalizerQuotientLinearAction G P hP hT q x := rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- A real representative whose ambient adjoint action is the normalized
reflection induces its dual reflection on the original torus functionals.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem complexNormalizerQuotientLinearAction_real_reflection_apply
    (hP : IsClosedSubgroupScheme G P) (hT : IsSplitTorus ℝ T)
    (a : LieSubalgebra ℝ (Tangent G)) (e : Tangent T ≃ₗ[ℝ] a)
    (he : let r : (SR ⟶ (T).X) →* (SR ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op SR)).hom
      ∀ v : Tangent T, (e v : Tangent G) =
        LieGroups.homLieDifferential (I := Chart T) (J := Chart G) r v)
    (g : SR ⟶ G.X) (n : ↥NN) (hn : n.val = b ≫ g)
    (α : a →ₗ[ℝ] ℝ) (H : a) (hαH : α H = 2)
    (hg : ∀ x : a, LieGroups.lieAdjoint (I := Chart G) g x = (x : Tangent G) - α x • (H : Tangent G))
    (f : Module.Dual ℝ (Tangent T)) (v : Tangent T) :
    complexNormalizerQuotientLinearAction G P hP hT (QuotientGroup.mk n) f v =
      f v - f (e.symm H) * α (e v) := by
  let : IsClosedImmersion (j).left := hP
  let : Smooth ((T).X.left ↘ Spec R) := inferInstanceAs (Smooth (T).X.hom)
  let : Smooth (G.X.left ↘ Spec R) := inferInstanceAs (Smooth G.X.hom)
  obtain ⟨s, hs, hd⟩ := exists_torus_conjugationIso_of_ambient_reflection hT P.arrow a e he g α H hαH hg
  have hS := complexNormalizerTorusAction_eq_of_real_conjugationIso G P hP hT n g hn s hs
  let E := realPointTangentAut T s
  have hE (x : Tangent T) : E x = x - α (e x) • e.symm H :=
    (realPointTangentAut_apply T s x).trans (hd x)
  have hInv : E.symm v = E v := by
    apply E.injective
    rw [E.apply_symm_apply, hE (E v), hE v]
    simp only [map_sub, map_smul, e.apply_symm_apply, hαH, smul_eq_mul]
    module
  rw [complexNormalizerQuotientLinearAction_mk, hS]
  change f (E.symm v) = _
  rw [hInv, hE, map_sub, map_smul, smul_eq_mul, mul_comm (α (e v))]

end ComplexNormalizer

end Langlands.RealCoveringGroups
