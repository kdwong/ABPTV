import LanglandsLean.RepresentationTheory.RealCoveringGroups.WeylOperators
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MultiplicityFreeEmbedding
import Mathlib.RepresentationTheory.Maschke
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Positivity of Weyl operators and irreducible constituents

Home entry: `unitary_shimura.petite_positivity_transfer`.
An intertwining map commutes with every ordered Weyl operator. Consequently,
for symmetric ordinary operators, positivity depends only on the set of
irreducible constituents, without any condition on their multiplicities.
The proof uses semisimplicity and the finite-dimensional spectral theorem.
No invariant inner product or isometric choice of an intertwining map is assumed.
-/

noncomputable section

open Representation
open scoped MonoidAlgebra InnerProductSpace ComplexOrder

namespace Langlands.RealCoveringGroups

variable {Γ ι X Y E F : Type*} [Group Γ]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

/-- Every equivariant linear map commutes with a normalized simple Weyl factor. -/
theorem normalizedWeylFactor_intertwining
    {ρ : Representation ℂ Γ E} {σ : Representation ℂ Γ F}
    (f : IntertwiningMap ρ σ) (g : Γ) (z : ℂ) (v : E) :
    f (normalizedWeylFactor (ρ g) z v) = normalizedWeylFactor (σ g) z (f v) := by
  simp [normalizedWeylFactor, f.isIntertwining ρ σ g]

/-- Every equivariant linear map commutes with the complete ordered Weyl product.

Blueprint: unitary_shimura.petite_positivity_transfer
-/
theorem weylWordOperator_intertwining
    (P : RootPairing ι ℚ X Y) {ρ : Representation ℂ Γ E} {σ : Representation ℂ Γ F}
    (f : IntertwiningMap ρ σ) (s : ι → Γ) (τ : ι → ℚ)
    (word : List ι) (ν : Y →ₗ[ℚ] ℂ) (v : E) :
    f (weylWordOperator P ρ s τ word ν v) =
      weylWordOperator P σ s τ word ν (f v) := by
  induction word generalizing ν v with
  | nil => rfl
  | cons i word ih =>
    simp only [weylWordOperator, Module.End.mul_apply]
    rw [ih, normalizedWeylFactor_intertwining]

/-- Pullback of the group representation and pullback of the reflection labels
give exactly the same Weyl operator. -/
theorem weylWordOperator_representation_comp
    {Δ : Type*} [Group Δ] (P : RootPairing ι ℚ X Y)
    (ρ : Representation ℂ Δ E) (q : Γ →* Δ) (s : ι → Γ) (τ : ι → ℚ)
    (word : List ι) (ν : Y →ₗ[ℚ] ℂ) :
    weylWordOperator P (ρ.comp q) s τ word ν =
      weylWordOperator P ρ (fun i ↦ q (s i)) τ word ν := by
  induction word generalizing ν with
  | nil => rfl
  | cons i word ih => simp only [weylWordOperator, ih]; rfl

section Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

/-- Nonnegative real eigenvalues imply positivity for a symmetric operator. -/
theorem isPositive_of_nonnegative_eigenvalues (T : Module.End ℂ E) (hT : T.IsSymmetric)
    (h : ∀ a : ℝ, Module.End.HasEigenvalue T (a : ℂ) → 0 ≤ a) : T.IsPositive := by
  let b := hT.eigenvectorBasis rfl
  apply (LinearMap.posSemidef_toMatrix_iff b).mp
  rw [hT.toMatrix_eigenvectorBasis rfl]
  apply Matrix.PosSemidef.diagonal
  intro i
  change 0 ≤ (hT.eigenvalues rfl i : ℂ)
  exact_mod_cast h _ (hT.hasEigenvalue_eigenvalues rfl i)

/-- A negative real number cannot be an eigenvalue of a nonnegative operator.
Symmetry is not needed for this implication. -/
theorem eq_zero_of_negative_eigenvector
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (T : Module.End ℂ F) (hT : ∀ v, 0 ≤ (inner ℂ v (T v)).re)
    (a : ℝ) (ha : a < 0) (v : F) (hv : T v = (a : ℂ) • v) : v = 0 := by
  by_contra hn
  have hp := hT v
  have hp' : 0 ≤ a * (inner ℂ v v).re := by
    simpa only [hv, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] using hp
  have hn' : 0 < (inner ℂ v v).re := (re_inner_self_pos (𝕜 := ℂ)).mpr hn
  exact (not_le_of_gt (mul_neg_of_neg_of_pos ha hn')) hp'

end Spectral

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- A symmetric Weyl operator is nonnegative if every irreducible constituent
embeds in a representation on which the same operator is nonnegative.
The target may depend on the constituent, and its multiplicity is immaterial.

Blueprint: unitary_shimura.petite_positivity_transfer
-/
theorem nonnegative_of_irreducible_embeddings
    {J E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (ρ : Representation ℂ Γ E)
    [IsSemisimpleRepresentation ρ]
    (F : J → Type*) [∀ j, NormedAddCommGroup (F j)] [∀ j, InnerProductSpace ℂ (F j)]
    (σ : ∀ j, Representation ℂ Γ (F j))
    (T : Module.End ℂ E) (B : ∀ j, Module.End ℂ (F j)) (hsym : T.IsSymmetric)
    (hcomm : ∀ f : IntertwiningMap ρ ρ, ∀ x, f (T x) = T (f x))
    (hnatural : ∀ j (f : IntertwiningMap ρ (σ j)) x, f (T x) = B j (f x))
    (hocc : ∀ S : Subrepresentation ρ, IsIrreducible S.toRepresentation →
      ∃ j, ∃ f : IntertwiningMap S.toRepresentation (σ j), Function.Injective f)
    (hpos : ∀ j v, 0 ≤ (inner ℂ v (B j v)).re) :
    ∀ v, 0 ≤ (inner ℂ v (T v)).re := by
  have hnonneg : ∀ a : ℝ, Module.End.HasEigenvalue T (a : ℂ) → 0 ≤ a := by
    intro a ha
    by_contra hn
    have hneg : a < 0 := lt_of_not_ge hn
    let L := T - (a : ℂ) • (1 : Module.End ℂ E)
    let U : Submodule ℂ ρ.asModule := L.range.comap ρ.asModuleEquiv.toLinearMap
    let : IsSemisimpleModule ℂ[Γ] ρ.asModule :=
      (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp inferInstance
    have ht := congrArg (Submodule.restrictScalars ℂ)
      (IsSemisimpleModule.sSup_simples_eq_top ℂ[Γ] ρ.asModule)
    rw [Submodule.restrictScalars_sSup, Submodule.restrictScalars_top] at ht
    have htop : (⊤ : Submodule ℂ ρ.asModule) ≤ U := by
      rw [← ht]
      apply sSup_le
      rintro _ ⟨R, hR, rfl⟩ x hx
      let : IsSimpleModule ℂ[Γ] R := hR
      let S := Subrepresentation.ofSubmodule' R
      have hS : IsIrreducible S.toRepresentation :=
        (irreducible_iff_isSimpleModule_asModule _).mpr
          (IsSimpleModule.congr (subrepresentationOfSubmoduleModuleEquiv ρ R))
      obtain ⟨j, f, hf⟩ := hocc S hS
      let inc : IntertwiningMap S.toRepresentation ρ :=
        ⟨S.toSubmodule.subtype, fun _ ↦ by ext; rfl⟩
      let k := IntertwiningMap.equivLinearMapAsModule S.toRepresentation ρ inc
      have hk : Function.Injective k := Subtype.val_injective
      obtain ⟨N, hN⟩ := exists_isCompl (LinearMap.range k)
      let p : IntertwiningMap ρ S.toRepresentation :=
        (IntertwiningMap.equivLinearMapAsModule ρ S.toRepresentation).symm
          (k.linearProjOfIsCompl N hk hN)
      have hp (y : S.toSubmodule) : p (inc y) = y :=
        LinearMap.linearProjOfIsCompl_apply_left N k hk hN y
      let TS : Module.End ℂ S.toSubmodule :=
        p.toLinearMap.comp (T.comp inc.toLinearMap)
      have hinc (y : S.toSubmodule) : inc (TS y) = T (inc y) := by
        have he := hcomm (inc.comp p) (inc y)
        simpa only [TS, LinearMap.comp_apply, IntertwiningMap.toLinearMap_apply,
          IntertwiningMap.comp_apply, hp] using he
      have hfun (y : S.toSubmodule) : f (TS y) = B j (f y) := by
        have he := hnatural j (f.comp p) (inc y)
        simpa only [TS, LinearMap.comp_apply, IntertwiningMap.toLinearMap_apply,
          IntertwiningMap.comp_apply, hp] using he
      let LS := TS - (a : ℂ) • (1 : Module.End ℂ S.toSubmodule)
      have hLS : Function.Injective LS := by
        apply (LinearMap.ker_eq_bot).mp
        apply bot_unique
        intro y hy
        have hy' : TS y = (a : ℂ) • y := by
          have he := LinearMap.mem_ker.mp hy
          simpa only [LS, LinearMap.sub_apply, LinearMap.smul_apply,
            Module.End.one_apply, sub_eq_zero] using he
        have he : B j (f y) = (a : ℂ) • f y := by
          rw [← hfun, hy', map_smul]
        have hz := eq_zero_of_negative_eigenvector _ (hpos j) a hneg (f y) he
        exact hf (by simpa only [map_zero] using hz)
      have hsurj : Function.Surjective LS :=
        (LinearMap.injective_iff_surjective).mp hLS
      obtain ⟨y, hy⟩ := hsurj (⟨x, hx⟩ : S.toSubmodule)
      change ρ.asModuleEquiv x ∈ L.range
      refine ⟨(y : E), ?_⟩
      have he := congrArg (fun z : S.toSubmodule ↦ (z : E)) hy
      change T (y : E) - (a : ℂ) • (y : E) = ρ.asModuleEquiv x
      have hincy : (TS y : E) = T (y : E) := hinc y
      have hxval : ρ.asModuleEquiv x = (show E from x) := rfl
      rw [← hincy, hxval]
      simpa only [LS, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.one_apply, Submodule.coe_sub, Submodule.coe_smul,
        Representation.asModuleEquiv, LinearEquiv.refl_apply] using he
    have hsurj : Function.Surjective L := by
      intro x
      exact htop (Submodule.mem_top (x := ρ.asModuleEquiv.symm x))
    have hinj : Function.Injective L :=
      (LinearMap.injective_iff_surjective).mpr hsurj
    obtain ⟨v, hv, hvne⟩ := ha.exists_hasEigenvector
    apply hvne
    apply hinj
    simpa only [L, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      map_zero, sub_eq_zero] using Module.End.mem_eigenspace_iff.mp hv
  exact (isPositive_of_nonnegative_eigenvalues T hsym hnonneg).re_inner_nonneg_right

/-- The preceding criterion applied to the ordered Weyl products. -/
theorem weylWordOperator_nonnegative_of_irreducible_embeddings
    {J E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (ρ : Representation ℂ Γ E)
    [IsSemisimpleRepresentation ρ]
    (F : J → Type*) [∀ j, NormedAddCommGroup (F j)] [∀ j, InnerProductSpace ℂ (F j)]
    (σ : ∀ j, Representation ℂ Γ (F j))
    (P : RootPairing ι ℚ X Y) (s : ι → Γ) (τ : ι → ℚ)
    (word : List ι) (ν : Y →ₗ[ℚ] ℂ)
    (hsym : (weylWordOperator P ρ s τ word ν).IsSymmetric)
    (hocc : ∀ S : Subrepresentation ρ, IsIrreducible S.toRepresentation →
      ∃ j, ∃ f : IntertwiningMap S.toRepresentation (σ j), Function.Injective f)
    (hpos : ∀ j v, 0 ≤ (inner ℂ v (weylWordOperator P (σ j) s τ word ν v)).re) :
    ∀ v, 0 ≤ (inner ℂ v (weylWordOperator P ρ s τ word ν v)).re :=
  nonnegative_of_irreducible_embeddings ρ F σ _ _ hsym
    (fun f x ↦ weylWordOperator_intertwining P f s τ word ν x)
    (fun _ f x ↦ weylWordOperator_intertwining P f s τ word ν x) hocc hpos

end Langlands.RealCoveringGroups
