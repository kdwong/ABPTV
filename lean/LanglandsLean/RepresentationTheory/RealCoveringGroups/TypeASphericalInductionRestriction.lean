import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASphericalInducingCharacter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASpecialLinearRetraction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGeneralLinearOrthogonal
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InducedActionReparametrization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OpenSubgroupInductionRestriction

/-! # Restriction of spherical inducing functions from GL to SL -/

noncomputable section

open Matrix Representation
open scoped ContDiff Manifold Matrix.Norms.Operator LieGroup TensorProduct

namespace Langlands.RealCoveringGroups

open scoped SpecialLinearCofactor

variable {J : Type*} [Fintype J] [LinearOrder J]

set_option quotPrecheck false

local notation "M" => Matrix J J ℝ
local notation "GL" => Matrix.GeneralLinearGroup J ℝ
local notation "SL" => Matrix.SpecialLinearGroup J ℝ
local notation "u" => (SpecialLinearGroup.toGL : SL →* GL)
local notation "B" => typeAUpperTriangularSubgroup J
local notation "D" => (B).comap u
local notation "q" => (u).subgroupComap B
local notation "Iₘ" => 𝓘(ℝ, M)
local notation "Iₗ" j => 𝓘(ℝ, ↥(specialLinearCofactorSpace j))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- Restriction of spherical inducing functions intertwines the special
linear action, preserves smoothness in both directions, and has inverse
given by composition with the determinant normalization.

Blueprint: unitary_shimura.type_a_spherical_inducing_character
-/
theorem exists_equiv_typeASphericalInductionRestriction (j : J)
    (ν : (J → ℝ) →ₗ[ℝ] ℂ) (hν : ν 1 = 0)
    (roots : Finset ((J → ℝ) →ₗ[ℝ] ℝ)) (hroots : ∀ a ∈ roots, a 1 = 0) :
    let σ := normalizedInducingRepresentation (1 : B →* Unit) typeAUpperTriangularLog
      (Representation.trivial ℂ Unit ℂ) roots ν
    ∃ e : Representation.Equiv ((coind (B).subtype σ).comp u) (coind (D).subtype (σ.comp q)),
      (∀ f s, (e f).val s = f.val (u s)) ∧
      (∀ f g, (e.symm f).val g = f.val (typeASpecialLinearRetraction j g)) ∧
      (∀ f, ContMDiff Iₘ 𝓘(ℝ, ℂ) ∞ f.val ↔ ContMDiff (Iₗ j) 𝓘(ℝ, ℂ) ∞ (e f).val) := by
  dsimp only
  let σ := normalizedInducingRepresentation (1 : B →* Unit) typeAUpperTriangularLog
    (Representation.trivial ℂ Unit ℂ) roots ν
  let R := typeASpecialLinearRetraction j
  have hfactors (g : GL) : ∃ b : B, σ b = 1 ∧ (b : GL) * u (R g) = g := by
    obtain ⟨d, hd, hc, hmul⟩ := exists_typeASpecialLinearRetraction_diagonal_factor j g
    let b : B := ⟨d, fun i k h ↦ hd (ne_of_gt h)⟩
    exact ⟨b, normalizedInducingRepresentation_typeA_eq_one_of_diag_abs ν hν roots hroots b
      (|(g : M).det| ^ ((Fintype.card J : ℝ)⁻¹)) hc, hmul⟩
  choose b hb hmul using hfactors
  let A : IntertwiningMap ((coind (B).subtype σ).comp u) (coind (D).subtype (σ.comp q)) :=
    ⟨{ toFun := fun f ↦ ⟨fun s ↦ f.val (u s), fun d s ↦ by
         change f.val (u (d.val * s)) = σ (q d) (f.val (u s))
         rw [map_mul]
         exact f.property (q d) (u s)⟩
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl },
      fun _ ↦ LinearMap.ext fun f ↦
        Subtype.ext (funext fun _ ↦ congrArg f.val ((u).map_mul _ _).symm)⟩
  have hview (f : coindV (B).subtype σ) (g : GL) : f.val g = f.val (u (R g)) := by
    have he := f.property (b g) (u (R g))
    rw [show (B).subtype (b g) * u (R g) = g from hmul g, hb g, Module.End.one_apply] at he
    exact he
  let C (f : coindV (D).subtype (σ.comp q)) : coindV (B).subtype σ :=
    ⟨fun g ↦ f.val (R g), fun p g ↦ by
      let z := (B).subtype p * g
      have he : u (R z * (R g)⁻¹) = ((b z)⁻¹ * (p * b g) : B).val := by
        rw [map_mul, map_inv]
        change u (R z) * (u (R g))⁻¹ = (b z : GL)⁻¹ * ((p : GL) * (b g : GL))
        have hh : (b z : GL) * u (R z) = (p : GL) * ((b g : GL) * u (R g)) :=
          (hmul z).trans (congrArg (fun x : GL ↦ (p : GL) * x) (hmul g).symm)
        calc
          _ = ((b z : GL)⁻¹ * ((b z : GL) * u (R z))) * (u (R g))⁻¹ := by
            rw [inv_mul_cancel_left]
          _ = (((b z : GL)⁻¹ * ((p : GL) * (b g : GL))) * u (R g)) * (u (R g))⁻¹ := by
            rw [hh]
            simp only [mul_assoc]
          _ = _ := mul_inv_cancel_right _ _
      let d : D := ⟨R z * (R g)⁻¹, by
        change u (R z * (R g)⁻¹) ∈ B
        rw [he]
        exact ((b z)⁻¹ * (p * b g)).property⟩
      have hd : q d = (b z)⁻¹ * (p * b g) := Subtype.ext he
      have hp : σ (q d) = σ p := by
        have hi : σ ((b z)⁻¹) = 1 := by
          have h := σ.map_mul ((b z)⁻¹) (b z)
          rw [inv_mul_cancel, map_one, hb z, mul_one] at h
          exact h.symm
        rw [hd, map_mul, map_mul, hi, hb g, one_mul, mul_one]
      have hF := f.property d (R g)
      change f.val ((R z * (R g)⁻¹) * R g) = σ (q d) (f.val (R g)) at hF
      rw [inv_mul_cancel_right, hp] at hF
      exact hF⟩
  have hAC (f : coindV (D).subtype (σ.comp q)) : A (C f) = f := by
    apply Subtype.ext
    funext s
    change f.val (R (u s)) = f.val s
    exact congrArg f.val (typeASpecialLinearRetraction_toGL j s)
  have hi : Function.Injective A := by
    intro f f' he
    apply Subtype.ext
    funext g
    rw [hview f g, hview f' g]
    exact congrArg (fun w : coindV (D).subtype (σ.comp q) ↦ w.val (R g)) he
  let e := A.ofBijective ⟨hi, fun f ↦ ⟨C f, hAC f⟩⟩
  have he (f : coindV (D).subtype (σ.comp q)) : e.symm f = C f :=
    e.injective ((e.apply_symm_apply f).trans (hAC f).symm)
  have hu : ContMDiff (Iₗ j) Iₘ ∞ u := by
    apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    exact contMDiff_specialLinearCofactor_val j
  refine ⟨e, fun _ _ ↦ rfl, fun f g ↦ ?_, fun f ↦ ⟨fun hf ↦ hf.comp hu, ?_⟩⟩
  · rw [he]
  · intro hf
    have h := hf.comp (contMDiff_typeASpecialLinearRetraction j)
    have h₁ : f = C (e f) := (e.symm_apply_apply f).symm.trans (he (e f))
    rw [h₁]
    exact h

local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "d" => (GeneralLinearGroup.det.comp (K).subtype)
local notation "H" => (d).ker
local notation "p" => (typeASpecialOrthogonalToDeterminantKernel (J := J))
local notation "i" => specialOrthogonalToSpecialLinear J
local notation "κ" => ((H).subtype.comp p)

private theorem contMDiff_typeASpecialLinear_toGL (j : J) :
    ContMDiff (Iₗ j) Iₘ ∞ u := by
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  exact contMDiff_specialLinearCofactor_val j

set_option backward.isDefEq.respectTransparency false in
private theorem rightTranslationDerivative_typeASpecialLinear (j : J) (f : GL → ℂ)
    (hf : ContMDiff Iₘ 𝓘(ℝ, ℂ) ∞ f) (s : SL)
    (X : GroupLieAlgebra (Iₗ j) SL) :
    rightTranslationDerivative (Iₗ j) X (f ∘ u) s =
      rightTranslationDerivative Iₘ
        (LieGroups.homLieDifferential (I := Iₗ j) (J := Iₘ) u X) f (u s) := by
  let a (g : GL) := f (u s * g)
  have ha : ContMDiff Iₘ 𝓘(ℝ, ℂ) ∞ a := hf.comp contMDiff_mul_left
  have hc := mfderiv_comp_apply_of_eq (f := u) (g := a) (x := (1 : SL))
    (ha.mdifferentiableAt (by simp))
    ((contMDiff_typeASpecialLinear_toGL j).mdifferentiableAt (by simp))
    ((u).map_one) X
  have he : (fun t : SL ↦ (f ∘ u) (s * t)) = a ∘ u := by
    funext t
    simp only [Function.comp_def, map_mul, a]
  change mvfderiv (Iₗ j) (fun t : SL ↦ (f ∘ u) (s * t)) (1 : SL) X = _
  rw [he]
  exact hc

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- Restriction identifies the spherical principal series of the general
linear group at a scalar-trivial parameter with the restricted inducing
character on the special linear group. It intertwines the special
orthogonal action and the complexified differential of inclusion.

Blueprint: unitary_shimura.type_a_spherical_inducing_character
-/
theorem exists_equiv_typeASphericalPrincipalSeriesRestriction (j : J)
    (ν : (J → ℝ) →ₗ[ℝ] ℂ) (hν : ν 1 = 0)
    (roots : Finset ((J → ℝ) →ₗ[ℝ] ℝ)) (hroots : ∀ a ∈ roots, a 1 = 0) :
    let σ := normalizedInducingRepresentation (1 : B →* Unit) typeAUpperTriangularLog
      (Representation.trivial ℂ Unit ℂ) roots ν
    let F := smoothFiniteCoinducedSubrepresentation Iₘ (K).subtype (B).subtype σ
    let Fₛ := smoothFiniteCoinducedSubrepresentation (Iₗ j) i (D).subtype (σ.comp q)
    ∃ e : Representation.Equiv (F.toRepresentation.comp κ) Fₛ.toRepresentation,
      (∀ f s, (e f).val.val s = f.val.val (u s)) ∧
      ∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra (Iₗ j) SL) f,
        e (differentiatedInducedAction (I := Iₘ) (K).subtype (B).subtype σ
          (TensorProduct.map LinearMap.id
            (LieGroups.homLieDifferential (I := Iₗ j) (J := Iₘ) u).toLinearMap X) f) =
          differentiatedInducedAction (I := Iₗ j) i (D).subtype (σ.comp q) X (e f) := by
  dsimp only
  let σ := normalizedInducingRepresentation (1 : B →* Unit) typeAUpperTriangularLog
    (Representation.trivial ℂ Unit ℂ) roots ν
  let ρ := (coind (B).subtype σ).comp (K).subtype
  let τ := (coind (D).subtype (σ.comp q)).comp i
  let F := smoothFiniteCoinducedSubrepresentation Iₘ (K).subtype (B).subtype σ
  let Fₛ := smoothFiniteCoinducedSubrepresentation (Iₗ j) i (D).subtype (σ.comp q)
  obtain ⟨e, he, _, hsm⟩ := exists_equiv_typeASphericalInductionRestriction j ν hν roots hroots
  let E : Representation.Equiv (ρ.comp κ) τ :=
    Representation.Equiv.mk e.toLinearEquiv
      (fun k ↦ e.toIntertwiningMap.isIntertwining' (i k))
  let : (H).FiniteIndex := finiteIndex_typeAOrthogonalDeterminantKernel
  have hfin (f : coindV (B).subtype σ) :
      f ∈ kFiniteVectors (ρ.comp κ) ↔ f ∈ kFiniteVectors ρ :=
    (mem_kFiniteVectors_comp_iff_of_surjective (ρ.comp (H).subtype) p
      typeASpecialOrthogonalToDeterminantKernel_surjective f).trans
      (mem_kFiniteVectors_comp_subtype_iff ρ H f)
  let L : F.toSubmodule ≃ₗ[ℂ] Fₛ.toSubmodule :=
    { toFun := fun f ↦ ⟨E f.val, (hsm f.val).mp f.property.1,
        map_mem_kFiniteVectors E.toIntertwiningMap ((hfin f.val).mpr f.property.2)⟩
      invFun := fun f ↦ ⟨E.symm f.val, by
        apply ((hsm (e.symm f.val))).mpr
        rw [e.apply_symm_apply]
        exact f.property.1,
        (hfin _).mp (map_mem_kFiniteVectors E.symm.toIntertwiningMap f.property.2)⟩
      left_inv := fun f ↦ Subtype.ext (E.symm_apply_apply f.val)
      right_inv := fun f ↦ Subtype.ext (E.apply_symm_apply f.val)
      map_add' := fun f g ↦ Subtype.ext (E.map_add f.val g.val)
      map_smul' := fun c f ↦ Subtype.ext (E.toLinearEquiv.map_smul c f.val) }
  let eₛ : Representation.Equiv (F.toRepresentation.comp κ) Fₛ.toRepresentation :=
    Representation.Equiv.mk L
      (fun k ↦ LinearMap.ext fun f ↦ Subtype.ext (E.toIntertwiningMap.isIntertwining _ _ k f.val))
  have heₛ (f : F.toSubmodule) (s : SL) : (eₛ f).val.val s = f.val.val (u s) := he f.val s
  refine ⟨eₛ, heₛ, ?_⟩
  intro X f
  induction X using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]
  | tmul z X =>
    apply Subtype.ext
    apply Subtype.ext
    funext s
    rw [heₛ, TensorProduct.map_tmul, LinearMap.id_apply,
      differentiatedInducedAction_tmul_apply, differentiatedInducedAction_tmul_apply]
    have hfun : (eₛ f).val.val = f.val.val ∘ u := funext (heₛ f)
    rw [hfun, rightTranslationDerivative_typeASpecialLinear j _ f.property.1]
    rfl

end Langlands.RealCoveringGroups
