import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitTorusCompactCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupHomSmooth
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitRealRootDatumCharacters
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.ImaginaryParameterCentralizer

/-!
# The differential of the associated Cartan map

The home entry is `unitary_shimura.associated_cartan_differential`.
The parameter map uses the differential on the real points of the
algebraic torus homomorphism.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite Module
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.AlgHomPointsPresheaf Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ
local notation "Torus" T:arg => Subobject.underlying.obj T
local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local notation "IU" => 𝓘(ℝ, ℝ)

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsTopology
  RealGroupPoints.smoothHom originalCompactComponentsCharted originalCompactComponentsLieGroup

section Differentiation

variable {A B : Grp (Over S)} [IsAffine A.X.left] [IsAffine B.X.left]
  [Smooth (A.X.left ↘ S)] [Smooth (B.X.left ↘ S)]

/-- The image of the unit tangent vector under the differential of an
algebraic cocharacter at the identity.

Blueprint: unitary_shimura.associated_cartan_differential
-/
def cocharacterTangent (c : CocharacterGroup R A) : Model A :=
  mfderiv IU (Chart A) (cocharacterRealMap c) (1 : ℝˣ) (1 : ℝ)

/-- The differential at the identity on the actual real points of a Cartan map.

Blueprint: unitary_shimura.associated_cartan_differential
-/
def cartanMapDifferential (f : A ⟶ B) : Model A →ₗ[ℝ] Model B :=
  let fR : (pt ⟶ A.X) →* (pt ⟶ B.X) := ((yonedaGrp.map f).app (op pt)).hom
  (mfderiv (Chart A) (Chart B) fR (1 : pt ⟶ A.X)).toLinearMap

/-- The pullback of complex-valued Cartan parameters along the differential
of the torus homomorphism on real points.

Blueprint: unitary_shimura.associated_cartan_differential
-/
def cartanParameterPullback (f : A ⟶ B) :
    (Model B →ₗ[ℝ] ℂ) →ₗ[ℂ] (Model A →ₗ[ℝ] ℂ) :=
  LinearMap.lcomp ℂ _ (cartanMapDifferential f)

/-- The parameter pullback is a complex-linear equivalence when the real
Cartan differential is invertible.

Blueprint: unitary_shimura.associated_cartan_differential
-/
theorem exists_cartanParameterPullback_equiv (f : A ⟶ B)
    (e : Model A ≃ₗ[ℝ] Model B) (he : e.toLinearMap = cartanMapDifferential f) :
    ∃ E : (Model B →ₗ[ℝ] ℂ) ≃ₗ[ℂ] (Model A →ₗ[ℝ] ℂ),
      E.toLinearMap = cartanParameterPullback f := by
  refine ⟨LinearEquiv.congrLeft ℂ ℂ e.symm, ?_⟩
  apply LinearMap.ext
  intro ν
  apply LinearMap.ext
  intro v
  change ν (e v) = ν (cartanMapDifferential f v)
  exact congrArg ν (DFunLike.congr_fun he v)

set_option backward.isDefEq.respectTransparency false in
private theorem cartanMapDifferential_comp (f : A ⟶ B) (g : B ⟶ A) :
    cartanMapDifferential (f ≫ g) = (cartanMapDifferential g).comp (cartanMapDifferential f) := by
  let fR : (pt ⟶ A.X) →* (pt ⟶ B.X) := ((yonedaGrp.map f).app (op pt)).hom
  let gR : (pt ⟶ B.X) →* (pt ⟶ A.X) := ((yonedaGrp.map g).app (op pt)).hom
  let hR : (pt ⟶ A.X) →* (pt ⟶ A.X) := ((yonedaGrp.map (f ≫ g)).app (op pt)).hom
  have he : (⇑hR : (pt ⟶ A.X) → (pt ⟶ A.X)) = gR ∘ fR := by
    funext p
    change p ≫ (f.hom.hom ≫ g.hom.hom) = (p ≫ f.hom.hom) ≫ g.hom.hom
    rw [Category.assoc]
  apply LinearMap.ext
  intro v
  change (mfderiv (Chart A) (Chart A) hR (1 : pt ⟶ A.X) v : Model A) = _
  rw [he]
  exact mfderiv_comp_apply_of_eq (1 : pt ⟶ A.X)
    ((realGroupHom_smooth g).mdifferentiableAt (x := (1 : pt ⟶ B.X)) (by simp))
    ((realGroupHom_smooth f).mdifferentiableAt (by simp)) (map_one fR) v

set_option backward.isDefEq.respectTransparency false in
private theorem cartanMapDifferential_of_square (h : A ⟶ A)
    (hh : h.hom.hom = (𝟙 A.X) * (𝟙 A.X)) :
    cartanMapDifferential h = (2 : ℝ) • LinearMap.id := by
  let hR : (pt ⟶ A.X) →* (pt ⟶ A.X) := ((yonedaGrp.map h).app (op pt)).hom
  have he : (⇑hR : (pt ⟶ A.X) → (pt ⟶ A.X)) = fun p ↦ p * p := by
    funext p
    change p ≫ h.hom.hom = p * p
    rw [hh, MonObj.comp_mul, Category.comp_id]
  apply LinearMap.ext
  intro v
  change (mfderiv (Chart A) (Chart A) hR (1 : pt ⟶ A.X) v : Model A) = (2 : ℝ) • v
  rw [he]
  have hd := mfderiv_mul_of_eq_one (E := Model A) (F := Model A)
    (id : (pt ⟶ A.X) → (pt ⟶ A.X)) id
    contMDiff_id contMDiff_id rfl rfl v
  simpa [mfderiv_id, two_smul] using hd
end Differentiation

section CharacterPairing

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {D : RootDatum I X Y} {G : Grp (Over S)} {T : Subobject G}

set_option backward.isDefEq.respectTransparency false in
private theorem character_double_hom (d : SplitRealRootDatum D G T) (x : X) :
    (d.character (x + x)).hom.hom = (d.character x).hom.hom * (d.character x).hom.hom := by
  let : IsCommMonObj (𝔾ₘ R).X :=
    (isSplitTorus_splitTorus ℝ (FGModuleCat.of ℤ ℤ)).isCommMonObj
  let q : (𝔾ₘ R).X ⟶ (𝔾ₘ R).X := (𝟙 (𝔾ₘ R).X) * (𝟙 (𝔾ₘ R).X)
  let : IsMonHom q := by
    dsimp only [q]
    rw [CategoryTheory.Hom.mul_def]
    infer_instance
  let s : 𝔾ₘ R ⟶ 𝔾ₘ R := Grp.homMk q
  let χ : CharacterGroup R (Torus T) := d.character x ≫ s
  have hsq : χ.hom.hom = (d.character x).hom.hom * (d.character x).hom.hom := by
    change (d.character x).hom.hom ≫ q = _
    rw [show q = _ from rfl, MonObj.comp_mul, Category.comp_id]
  have h : χ = d.character (x + x) := by
    apply SplitRealRootDatum.character_eq_of_pairing d
    intro y
    rw [hsq, MonObj.comp_mul, d.pairing, map_add, LinearMap.add_apply, zpow_add]
  exact (congrArg (fun k : CharacterGroup R (Torus T) ↦ k.hom.hom) h).symm.trans hsq

end CharacterPairing

section TorusIsogeny

variable {I J X Y X' Y' : Type*}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  {D : RootDatum I X Y} {D' : RootDatum J X' Y'}
  {G G' : Grp (Over S)} {T : Subobject G} {T' : Subobject G'}

set_option backward.isDefEq.respectTransparency false in
private theorem torusHom_ext_of_cocharacters (d : SplitRealRootDatum D G T)
    (d' : SplitRealRootDatum D' G' T') (f g : Torus T ⟶ Torus T')
    (h : ∀ y, d.cocharacter y ≫ f = d.cocharacter y ≫ g) : f = g := by
  apply Grp.hom_ext
  apply d'.split.hom_ext_of_characters
  intro χ
  obtain ⟨x, hx⟩ := d.character.surjective (g ≫ χ)
  have hχ : f ≫ χ = d.character x := by
    apply SplitRealRootDatum.character_eq_of_pairing d
    intro y
    change (d.cocharacter y ≫ (f ≫ χ)).hom.hom = _
    rw [← Category.assoc, h y, Category.assoc, ← hx]
    exact d.pairing x y
  change (f ≫ χ).hom.hom = (g ≫ χ).hom.hom
  rw [hχ, hx]

set_option backward.isDefEq.respectTransparency false in
private theorem hom_eq_square_of_cocharacters (d : SplitRealRootDatum D G T)
    (f : Torus T ⟶ Torus T)
    (hf : ∀ y, d.cocharacter y ≫ f = d.cocharacter (y + y)) :
    f.hom.hom = (𝟙 (Torus T).X) * (𝟙 (Torus T).X) := by
  let : IsCommMonObj (Torus T).X := d.split.isCommMonObj
  let q : (Torus T).X ⟶ (Torus T).X := (𝟙 (Torus T).X) * (𝟙 (Torus T).X)
  let : IsMonHom q := by
    dsimp only [q]
    rw [CategoryTheory.Hom.mul_def]
    infer_instance
  let s : Torus T ⟶ Torus T := Grp.homMk q
  have hs : ∀ y, d.cocharacter y ≫ s = d.cocharacter (y + y) := by
    intro y
    apply Grp.hom_ext
    change (d.cocharacter y).hom.hom ≫ q = _
    rw [SplitRealRootDatum.cocharacter_add_hom, show q = _ from rfl, MonObj.comp_mul, Category.comp_id]
  exact congrArg (fun h : Torus T ⟶ Torus T ↦ h.hom.hom)
    (torusHom_ext_of_cocharacters d d f s (fun y ↦ (hf y).trans (hs y).symm))

set_option backward.isDefEq.respectTransparency false in
private theorem exists_cartanMapDifferential_equiv [Module.Free ℤ Y'] [Module.Finite ℤ Y']
    [IsAffine (Torus T).X.left] [Smooth ((Torus T).X.left ↘ S)]
    [IsAffine (Torus T').X.left] [Smooth ((Torus T').X.left ↘ S)]
    (d : SplitRealRootDatum D G T) (d' : SplitRealRootDatum D' G' T')
    (f : Torus T ⟶ Torus T') (ψ : Y →ₗ[ℤ] Y') (hi : Function.Injective ψ)
    (hf : ∀ y, d.cocharacter y ≫ f = d'.cocharacter (ψ y))
    (h2 : ∀ z : Y', (2 : ℤ) • z ∈ ψ.range) :
    ∃ e : Model (Torus T) ≃ₗ[ℝ] Model (Torus T'), e.toLinearMap = cartanMapDifferential f := by
  let φ := (LinearEquiv.ofInjective ψ hi).symm.toLinearMap.comp
    (((2 : ℤ) • LinearMap.id : Y' →ₗ[ℤ] Y').codRestrict ψ.range h2)
  have hφ (z : Y') : ψ (φ z) = (2 : ℤ) • z :=
    congrArg Subtype.val ((LinearEquiv.ofInjective ψ hi).apply_symm_apply ⟨(2 : ℤ) • z, h2 z⟩)
  obtain ⟨g, hg⟩ := d'.exists_torusHom d φ
  have hfg : (f ≫ g).hom.hom = (𝟙 (Torus T).X) * (𝟙 (Torus T).X) := by
    apply hom_eq_square_of_cocharacters d
    intro y
    have hy : φ (ψ y) = y + y := hi (by rw [hφ, map_add, two_smul])
    rw [← Category.assoc, hf, hg, hy]
  have hgf : (g ≫ f).hom.hom = (𝟙 (Torus T').X) * (𝟙 (Torus T').X) := by
    apply hom_eq_square_of_cocharacters d'
    intro y
    rw [← Category.assoc, hg, hf, hφ, two_smul]
  have hdfg := (cartanMapDifferential_comp f g).symm.trans
    (cartanMapDifferential_of_square (f ≫ g) hfg)
  have hdgf := (cartanMapDifferential_comp g f).symm.trans
    (cartanMapDifferential_of_square (g ≫ f) hgf)
  let inv := (2 : ℝ)⁻¹ • cartanMapDifferential g
  have hleft : inv.comp (cartanMapDifferential f) = LinearMap.id := by
    change (((2 : ℝ)⁻¹ • cartanMapDifferential g).comp (cartanMapDifferential f)) = _
    rw [LinearMap.smul_comp, hdfg, smul_smul]
    norm_num
  have hright : (cartanMapDifferential f).comp inv = LinearMap.id := by
    change (cartanMapDifferential f).comp ((2 : ℝ)⁻¹ • cartanMapDifferential g) = _
    rw [LinearMap.comp_smul, hdgf, smul_smul]
    norm_num
  exact ⟨LinearEquiv.ofLinearMap _ inv hright hleft, rfl⟩

end TorusIsogeny

section CharacterDifferentiation

variable {A B : Grp (Over S)} [IsAffine A.X.left] [IsAffine B.X.left]
  [Smooth (A.X.left ↘ S)] [Smooth (B.X.left ↘ S)]

end CharacterDifferentiation

section Associated

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module ℚ X] [Module ℚ Y]
  (P : RootPairing I ℚ X Y) [Fintype I] [P.IsRootSystem]
  {G G' : Grp (Over S)} {T : Subobject G} {T' : Subobject G'}
  [IsAffine (Torus T).X.left] [Smooth ((Torus T).X.left ↘ S)]
  [IsAffine (Torus T').X.left] [Smooth ((Torus T').X.left ↘ S)]

local notation "Original" => rootDatumOnCoweightLattice P (P.corootSpan ℤ)
  (corootSpan_le_integralCoweightLattice P) le_rfl

attribute [local instance] latticeFree

omit [Fintype I] [P.IsRootSystem] in
private theorem double_mem_range_of_coroots {L : Type*} [AddCommGroup L] [Module ℤ L]
    (ψ : L →ₗ[ℤ] P.corootSpan ℤ)
    (h : ∀ i, (2 : ℤ) • P.corootSpanMem ℤ i ∈ ψ.range) (z : P.corootSpan ℤ) :
    (2 : ℤ) • z ∈ ψ.range := by
  have hz (y : Y) (hy : y ∈ P.corootSpan ℤ) : (2 : ℤ) • (⟨y, hy⟩ : P.corootSpan ℤ) ∈ ψ.range := by
    induction hy using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨i, rfl⟩ := hy
      exact h i
    | zero =>
      change (2 : ℤ) • (0 : P.corootSpan ℤ) ∈ ψ.range
      rw [smul_zero]
      exact ψ.range.zero_mem
    | add x y hx hy ihx ihy =>
      change (2 : ℤ) • ((⟨x, hx⟩ : P.corootSpan ℤ) + ⟨y, hy⟩) ∈ ψ.range
      rw [smul_add]
      exact add_mem ihx ihy
    | smul r y hy ih =>
      change (2 : ℤ) • (r • (⟨y, hy⟩ : P.corootSpan ℤ)) ∈ ψ.range
      rw [smul_comm]
      exact Submodule.smul_mem _ _ ih
  exact hz z z.property

set_option backward.isDefEq.respectTransparency false in
/-- The actual associated torus map for the retained datum has invertible
differential on its real points.

Blueprint: unitary_shimura.associated_cartan_differential
-/
theorem exists_associatedCartanDifferential_equiv_retained [P.IsCrystallographic]
    (original : SplitRealRootDatum Original G T)
    (sharp : SplitRealRootDatum (associatedRootDatum P) G' T')
    (f : Torus T' ⟶ Torus T)
    (hf : ∀ y, sharp.cocharacter y ≫ f = original.cocharacter
      (associatedLatticeMap P (associatedScaling : Y ≃ₗ[ℚ] Y).toLinearMap (P.corootSpan ℤ) y)) :
    ∃ e : Model (Torus T') ≃ₗ[ℝ] Model (Torus T), e.toLinearMap = cartanMapDifferential f := by
  let σ : Y ≃ₗ[ℚ] Y := associatedScaling
  let ψ := associatedLatticeMap P σ.toLinearMap (P.corootSpan ℤ)
  have hinj : Function.Injective ψ := fun _ _ h ↦
    Subtype.ext (σ.injective (congrArg Subtype.val h))
  apply exists_cartanMapDifferential_equiv sharp original f ψ hinj hf
  apply double_mem_range_of_coroots P ψ
  intro i
  refine ⟨(associatedRootDatum P).coroot i, Subtype.ext ?_⟩
  change (2 : ℚ) • P.coroot i = (2 : ℤ) • P.coroot i
  rw [← Int.cast_smul_eq_zsmul ℚ]
  norm_num

set_option backward.isDefEq.respectTransparency false in
/-- The actual associated torus map for the dual datum has invertible
differential on its real points.

Blueprint: unitary_shimura.associated_cartan_differential
-/
theorem exists_associatedCartanDifferential_equiv_dual [P.IsNotG2] (long : I)
    (hmax : ∀ j, P.RootForm (P.root j) (P.root j) ≤ P.RootForm (P.root long) (P.root long))
    (original : SplitRealRootDatum Original G T)
    (sharp : SplitRealRootDatum (associatedDualRootDatum P long hmax) G' T')
    (f : Torus T' ⟶ Torus T)
    (hf : ∀ y, sharp.cocharacter y ≫ f = original.cocharacter
      (associatedLatticeMap P.flip (associatedDualScaling P long).toLinearMap (P.corootSpan ℤ) y)) :
    ∃ e : Model (Torus T') ≃ₗ[ℝ] Model (Torus T), e.toLinearMap = cartanMapDifferential f := by
  let σ := associatedDualScaling P long
  let ψ := associatedLatticeMap P.flip σ.toLinearMap (P.corootSpan ℤ)
  have hinj : Function.Injective ψ := fun _ _ h ↦
    Subtype.ext (σ.injective (congrArg Subtype.val h))
  apply exists_cartanMapDifferential_equiv sharp original f ψ hinj hf
  apply double_mem_range_of_coroots P ψ
  intro i
  let y := (associatedDualRootDatum P long hmax).coroot i
  have hscale : (ψ y : Y) = (2 * relativeRootLength P long i) • P.coroot i :=
    associatedDualScaling_root P long i
  rcases relativeRootLength_eq_one_or_half P long hmax i with h | h
  · refine ⟨y, Subtype.ext ?_⟩
    change (ψ y : Y) = (2 : ℤ) • P.coroot i
    rw [hscale, h, mul_one, ← Int.cast_smul_eq_zsmul ℚ]
    norm_num
  · have hsingle : ψ y = P.corootSpanMem ℤ i := by
      apply Subtype.ext
      change (ψ y : Y) = P.coroot i
      rw [hscale, h]
      norm_num
    exact ⟨(2 : ℤ) • y, by rw [map_smul, hsingle]⟩

set_option backward.isDefEq.respectTransparency false in
omit [IsAffine (Torus T).X.left] [Smooth ((Torus T).X.left ↘ S)]
  [IsAffine (Torus T').X.left] [Smooth ((Torus T').X.left ↘ S)] in
/-- For the retained datum, the pullback of the original root character
is the square of the corresponding associated root character.

Blueprint: unitary_shimura.associated_cartan_differential
-/
theorem associatedRootCharacter_pullback_retained [P.IsCrystallographic]
    (original : SplitRealRootDatum Original G T)
    (sharp : SplitRealRootDatum (associatedRootDatum P) G' T')
    (f : Torus T' ⟶ Torus T)
    (hf : ∀ y, sharp.cocharacter y ≫ f = original.cocharacter
      (associatedLatticeMap P (associatedScaling : Y ≃ₗ[ℚ] Y).toLinearMap (P.corootSpan ℤ) y))
    (i : I) :
    f.hom.hom ≫ (original.character ((Original).root i)).hom.hom =
      (sharp.character ((associatedRootDatum P).root i)).hom.hom ^ 2 := by
  let x := (associatedRootDatum P).root i
  let ψ := associatedLatticeMap P (associatedScaling : Y ≃ₗ[ℚ] Y).toLinearMap (P.corootSpan ℤ)
  have hχ : (f ≫ original.character ((Original).root i)) = sharp.character (x + x) := by
    apply SplitRealRootDatum.character_eq_of_pairing sharp
    intro y
    change (sharp.cocharacter y).hom.hom ≫
      (f.hom.hom ≫ (original.character ((Original).root i)).hom.hom) = _
    rw [← Category.assoc]
    change (sharp.cocharacter y ≫ f).hom.hom ≫ _ = _
    rw [hf, original.pairing]
    congr 1
    apply Int.cast_injective (α := ℚ)
    rw [map_add, LinearMap.add_apply, Int.cast_add]
    change (rootOnCoweightLattice P _ (corootSpan_le_integralCoweightLattice P) i (ψ y) : ℚ) =
      (rootOnCoweightLattice P _ inf_le_left i y : ℚ) + (rootOnCoweightLattice P _ inf_le_left i y : ℚ)
    simp only [cast_rootOnCoweightLattice, associatedLatticeMap_coe, ψ,
      LinearEquiv.coe_coe, associatedScaling_apply, map_smul, smul_eq_mul, two_mul]
  change (f ≫ original.character ((Original).root i)).hom.hom = _
  rw [hχ, character_double_hom, pow_two]

set_option backward.isDefEq.respectTransparency false in
omit [IsAffine (Torus T).X.left] [Smooth ((Torus T).X.left ↘ S)]
  [IsAffine (Torus T').X.left] [Smooth ((Torus T').X.left ↘ S)] in
/-- For the dual datum, the pullback of an original root character is
the corresponding associated character to the power twice the relative
squared root length.

Blueprint: unitary_shimura.associated_cartan_differential
-/
theorem associatedRootCharacter_pullback_dual [P.IsNotG2] (long : I)
    (hmax : ∀ j, P.RootForm (P.root j) (P.root j) ≤ P.RootForm (P.root long) (P.root long))
    (original : SplitRealRootDatum Original G T)
    (sharp : SplitRealRootDatum (associatedDualRootDatum P long hmax) G' T')
    (f : Torus T' ⟶ Torus T)
    (hf : ∀ y, sharp.cocharacter y ≫ f = original.cocharacter
      (associatedLatticeMap P.flip (associatedDualScaling P long).toLinearMap (P.corootSpan ℤ) y))
    (i : I) :
    ∃ n : ℕ, (n = 1 ∨ n = 2) ∧ (n : ℚ) = 2 * relativeRootLength P long i ∧
      f.hom.hom ≫ (original.character ((Original).root i)).hom.hom =
        (sharp.character ((associatedDualRootDatum P long hmax).root i)).hom.hom ^ n := by
  let x := (associatedDualRootDatum P long hmax).root i
  let ψ := associatedLatticeMap P.flip (associatedDualScaling P long).toLinearMap (P.corootSpan ℤ)
  obtain ⟨n, hn, hnq⟩ : ∃ n : ℕ, (n = 1 ∨ n = 2) ∧
      (n : ℚ) = 2 * relativeRootLength P long i := by
    rcases relativeRootLength_eq_one_or_half P long hmax i with h | h
    · exact ⟨2, Or.inr rfl, by norm_num [h]⟩
    · exact ⟨1, Or.inl rfl, by norm_num [h]⟩
  have hχ : (f ≫ original.character ((Original).root i)) = sharp.character (n • x) := by
    apply SplitRealRootDatum.character_eq_of_pairing sharp
    intro y
    change (sharp.cocharacter y).hom.hom ≫
      (f.hom.hom ≫ (original.character ((Original).root i)).hom.hom) = _
    rw [← Category.assoc]
    change (sharp.cocharacter y ≫ f).hom.hom ≫ _ = _
    rw [hf, original.pairing]
    congr 1
    apply Int.cast_injective (α := ℚ)
    simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
    change (rootOnCoweightLattice P _ (corootSpan_le_integralCoweightLattice P) i (ψ y) : ℚ) =
      (n : ℚ) * (rootOnCoweightLattice P.flip _ inf_le_left i y : ℚ)
    simp only [cast_rootOnCoweightLattice]
    change P.toLinearMap (P.root i) (associatedDualScaling P long (y : X)) =
      (n : ℚ) * P.toLinearMap (y : X) (P.coroot i)
    rw [associatedDualScaling_apply, map_smul, smul_eq_mul,
      pairing_normalizedWeightToCoweight_symm, normalizedWeightToCoweight_root,
      map_smul, smul_eq_mul, hnq, mul_assoc]
  refine ⟨n, hn, hnq, ?_⟩
  change (f ≫ original.character ((Original).root i)).hom.hom = _
  rw [hχ]
  rcases hn with h | h
  · simp [h, x]
  · rw [h, two_nsmul, character_double_hom, pow_two]
end Associated

end Langlands.RealCoveringGroups
