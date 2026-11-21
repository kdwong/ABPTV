import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalBlockSubgroup
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeADeterminantKernelAtlas
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OpenSubgroupInductionRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InducedActionReparametrization
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RepresentationTheory.Irreducible

/-! # The original real Grassmannian functions under special orthogonal restriction -/

noncomputable section

open Matrix Representation
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

set_option quotPrecheck false

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "SO" => ↥(Matrix.specialOrthogonalGroup J ℝ)
local notation "N" => (GeneralLinearGroup.det.comp (K).subtype).ker
local notation "ιₛ" => ((N).subtype.comp (typeASpecialOrthogonalToDeterminantKernel (J := J)))
local notation "Iₛ" => 𝓘(ℝ, ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)))

private theorem reflection_mem_typeAOrthogonalBlock (A : Finset J) (j : J) :
    typeAOrthogonalReflection j ∈ typeAOrthogonalBlockSubgroup A := by
  apply (mem_typeAOrthogonalBlockSubgroup_iff A _).mpr
  intro a b hab
  change Matrix.diagonal (fun i : J ↦ if i = j then (-1 : ℝ) else 1) a b = 0
  exact Matrix.diagonal_apply_ne _ (fun he ↦ hab (by rw [he]))

/-- Every orthogonal element is a block element times a special
orthogonal element.

Blueprint: unitary_shimura.type_a_orthogonal_grassmann_restriction
-/
theorem typeAOrthogonalBlock_factor_specialOrthogonal (A : Finset J) (j : J) (g : K) :
    ∃ b : typeAOrthogonalBlockSubgroup A, ∃ s : SO, (b : K) * ιₛ s = g := by
  rcases typeAOrthogonal_mem_kernel_or_translate j g with hg | hg
  · obtain ⟨s, hs⟩ := typeASpecialOrthogonalToDeterminantKernel_surjective ⟨g, hg⟩
    exact ⟨1, s, (one_mul _).trans (congrArg Subtype.val hs)⟩
  · let r := typeAOrthogonalReflection j
    have hr : r ∈ typeAOrthogonalBlockSubgroup A := reflection_mem_typeAOrthogonalBlock A j
    obtain ⟨s, hs⟩ := typeASpecialOrthogonalToDeterminantKernel_surjective ⟨r⁻¹ * g, hg⟩
    have he : ιₛ s = r⁻¹ * g := congrArg Subtype.val hs
    exact ⟨⟨r, hr⟩, s, by change r * ιₛ s = g; rw [he, mul_inv_cancel_left]⟩

/-- Restricting a left-invariant function to the standard special
orthogonal subgroup intertwines the right translation actions.

Blueprint: unitary_shimura.type_a_orthogonal_grassmann_restriction
-/
def typeARestrictOrthogonalGrassmannFunctions (A : Finset J) :
    let B := typeAOrthogonalBlockSubgroup A
    let H := B.comap ιₛ
    Representation.IntertwiningMap ((coind B.subtype (Representation.trivial ℂ B ℂ)).comp ιₛ)
      (coind H.subtype (Representation.trivial ℂ H ℂ)) := by
  intro B H
  let τ := Representation.trivial ℂ B ℂ
  let W := coindV H.subtype (Representation.trivial ℂ H ℂ)
  let F : coindV B.subtype τ →ₗ[ℂ] (SO → ℂ) :=
    { toFun := fun f s ↦ f.val (ιₛ s)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨F.codRestrict W (fun f a s ↦ by
    change f.val (ιₛ ((a : SO) * s)) = f.val (ιₛ s)
    rw [map_mul]
    exact f.property (⟨ιₛ a.val, a.property⟩ : B) (ιₛ s)), fun s ↦ ?_⟩
  ext f t
  change f.val (ιₛ t * ιₛ s) = f.val (ιₛ (t * s))
  rw [map_mul]

/-- The restricted Grassmannian function determines the original
function on both orthogonal determinant components.

Blueprint: unitary_shimura.type_a_orthogonal_grassmann_restriction
-/
theorem typeARestrictOrthogonalGrassmannFunctions_injective (A : Finset J) (j : J) :
    Function.Injective (typeARestrictOrthogonalGrassmannFunctions A) := by
  intro f g hfg
  apply Subtype.ext
  funext k
  obtain ⟨b, s, rfl⟩ := typeAOrthogonalBlock_factor_specialOrthogonal A j k
  have hf := f.property b (ιₛ s)
  have hg := g.property b (ιₛ s)
  have he := congrArg (fun u ↦ u.val s) hfg
  exact hf.trans (he.trans hg.symm)

set_option backward.isDefEq.respectTransparency false in
/-- A special orthogonal Grassmannian function extends to the orthogonal
Grassmannian and its extension is smooth whenever the function is smooth.

Blueprint: unitary_shimura.type_a_orthogonal_grassmann_restriction
-/
theorem exists_typeAOrthogonalGrassmannExtension (A : Finset J) (j : J) :
    let := typeAOrthogonalChartedSpace j
    let B := typeAOrthogonalBlockSubgroup A
    let H := B.comap ιₛ
    ∀ f : coindV H.subtype (Representation.trivial ℂ H ℂ),
      ∃ g : coindV B.subtype (Representation.trivial ℂ B ℂ),
        typeARestrictOrthogonalGrassmannFunctions A g = f ∧
        (ContMDiff Iₛ 𝓘(ℝ, ℂ) ∞ f.val → ContMDiff Iₛ 𝓘(ℝ, ℂ) ∞ g.val) := by
  classical
  intro atlas B H f
  let := atlas
  obtain ⟨s, hsm, hs₀⟩ := exists_typeAOrthogonalSmooth_specialOrthogonalFactor j
  have hfac (g : K) : ∃ b : B, (b : K) * ιₛ (s g) = g := by
    rcases hs₀ g with hg | hg
    · exact ⟨1, (one_mul _).trans hg⟩
    · exact ⟨⟨typeAOrthogonalReflection j, reflection_mem_typeAOrthogonalBlock A j⟩, hg⟩
  choose b hs using hfac
  have hval (g : K) (b' : B) (t : SO) (ht : (b' : K) * ιₛ t = g) :
      f.val (s g) = f.val t := by
    have he : ιₛ (s g * t⁻¹) = ((b g : B) : K)⁻¹ * (b' : K) := by
      rw [map_mul, map_inv]
      calc
        ιₛ (s g) * (ιₛ t)⁻¹ =
            ((b g : B) : K)⁻¹ * (↑(b g) * ιₛ (s g)) * (ιₛ t)⁻¹ := by group
        _ = ((b g : B) : K)⁻¹ * ((b' : K) * ιₛ t) * (ιₛ t)⁻¹ := by rw [hs, ht]
        _ = _ := by group
    have hm : s g * t⁻¹ ∈ H := by
      change ιₛ (s g * t⁻¹) ∈ B
      rw [he]
      exact B.mul_mem (B.inv_mem (b g).property) b'.property
    have hf := f.property (⟨s g * t⁻¹, hm⟩ : H) t
    change f.val (s g * t⁻¹ * t) = f.val t at hf
    simpa only [inv_mul_cancel_right] using hf
  let F : coindV B.subtype (Representation.trivial ℂ B ℂ) :=
    ⟨fun g ↦ f.val (s g), fun a g ↦ by
      change f.val (s ((a : K) * g)) = f.val (s g)
      exact hval ((a : K) * g) (a * b g) (s g) (by
        change ((a : K) * ↑(b g)) * ιₛ (s g) = _
        rw [mul_assoc, hs])⟩
  refine ⟨F, Subtype.ext (funext fun t ↦ ?_), fun hf ↦ hf.comp hsm⟩
  change f.val (s (ιₛ t)) = f.val t
  exact hval (ιₛ t) 1 t (by simp)

/-- Every special orthogonal Grassmannian function is the restriction
of an orthogonal Grassmannian function.

Blueprint: unitary_shimura.type_a_orthogonal_grassmann_restriction
-/
theorem typeARestrictOrthogonalGrassmannFunctions_surjective (A : Finset J) (j : J) :
    Function.Surjective (typeARestrictOrthogonalGrassmannFunctions A) := by
  intro f
  obtain ⟨g, hg, _⟩ := exists_typeAOrthogonalGrassmannExtension A j f
  exact ⟨g, hg⟩

set_option backward.isDefEq.respectTransparency false in
/-- Extending from the special orthogonal quotient preserves
smoothness and compact finiteness for the full orthogonal action.

Blueprint: unitary_shimura.type_a_orthogonal_grassmann_restriction
-/
theorem exists_typeAOrthogonalGrassmannCompactFiniteExtension (A : Finset J) (j : J) :
    let := typeAOrthogonalChartedSpace j
    let B := typeAOrthogonalBlockSubgroup A
    let H := B.comap ιₛ
    let ρ := coind B.subtype (Representation.trivial ℂ B ℂ)
    let σ := coind H.subtype (Representation.trivial ℂ H ℂ)
    ∀ f : coindV H.subtype (Representation.trivial ℂ H ℂ),
      ContMDiff Iₛ 𝓘(ℝ, ℂ) ∞ f.val → f ∈ kFiniteVectors σ →
      ∃ g : coindV B.subtype (Representation.trivial ℂ B ℂ),
        typeARestrictOrthogonalGrassmannFunctions A g = f ∧
          ContMDiff Iₛ 𝓘(ℝ, ℂ) ∞ g.val ∧ g ∈ kFiniteVectors ρ := by
  intro atlas B H ρ σ f hsm hf
  let := atlas
  obtain ⟨g, hg, hgs⟩ := exists_typeAOrthogonalGrassmannExtension A j f
  let U := coindV B.subtype (Representation.trivial ℂ B ℂ)
  let V := coindV H.subtype (Representation.trivial ℂ H ℂ)
  let : AddCommGroup U := Submodule.addCommGroup (R := ℂ) (M := K → ℂ) _
  let : AddCommGroup V := Submodule.addCommGroup (R := ℂ) (M := SO → ℂ) _
  let e : Representation.Equiv (ρ.comp ιₛ) σ :=
    IntertwiningMap.ofBijective (typeARestrictOrthogonalGrassmannFunctions A)
      ⟨typeARestrictOrthogonalGrassmannFunctions_injective A j,
        typeARestrictOrthogonalGrassmannFunctions_surjective A j⟩
  have he : e g = f := hg
  have hg' : g ∈ kFiniteVectors (ρ.comp ιₛ) := by
    have h := map_mem_kFiniteVectors e.symm.toIntertwiningMap hf
    change e.symm f ∈ kFiniteVectors (ρ.comp ιₛ) at h
    rwa [← he, e.symm_apply_apply] at h
  let : (N).FiniteIndex := finiteIndex_typeAOrthogonalDeterminantKernel (J := J)
  have hn : g ∈ kFiniteVectors (ρ.comp (N).subtype) :=
    (mem_kFiniteVectors_comp_iff_of_surjective (ρ.comp (N).subtype)
      (typeASpecialOrthogonalToDeterminantKernel (J := J))
      typeASpecialOrthogonalToDeterminantKernel_surjective g).mp hg'
  exact ⟨g, hg, hgs hsm, (mem_kFiniteVectors_comp_subtype_iff ρ N g).mp hn⟩

/-- Every special orthogonal subrepresentation of an irreducible
orthogonal type occurring on the real Grassmannian also occurs in
the restricted Grassmannian functions.

Blueprint: unitary_shimura.type_a_orthogonal_grassmann_restriction
-/
theorem exists_typeASpecialOrthogonalGrassmannIntertwiner_of_restriction
    (A : Finset J) (j : J) {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ K V) [Representation.IsIrreducible ρ]
    (σ : Representation ℂ SO W) (u : IntertwiningMap σ (ρ.comp ιₛ)) (hu : u ≠ 0) :
    let B := typeAOrthogonalBlockSubgroup A
    let H := B.comap ιₛ
    ∀ f : ρ.IntertwiningMap (coind B.subtype (Representation.trivial ℂ B ℂ)), f ≠ 0 →
      ∃ e : σ.IntertwiningMap (coind H.subtype (Representation.trivial ℂ H ℂ)),
        e ≠ 0 ∧ (Function.Injective u → Function.Injective e) := by
  intro B H f hf
  let τ := coind B.subtype (Representation.trivial ℂ B ℂ)
  let f' : IntertwiningMap (ρ.comp ιₛ) (τ.comp ιₛ) :=
    ⟨f.toLinearMap, fun s ↦ f.isIntertwining' (ιₛ s)⟩
  let g := (typeARestrictOrthogonalGrassmannFunctions A).comp f'
  have hfi : Function.Injective f := (IsIrreducible.injective_or_eq_zero f).resolve_right hf
  have hgi : Function.Injective g := (typeARestrictOrthogonalGrassmannFunctions_injective A j).comp hfi
  refine ⟨g.comp u, fun h ↦ hu ?_, fun hi ↦ hgi.comp hi⟩
  ext w
  apply hgi
  exact (DFunLike.congr_fun h w).trans (map_zero g).symm

end Langlands.RealCoveringGroups
