import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalGrassmannRestriction

/-! # Odd-dimensional orthogonal Grassmannian types -/

noncomputable section

open Matrix Representation

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "M" => Matrix J J ℝ
local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "SO" => ↥(Matrix.specialOrthogonalGroup J ℝ)
local notation "d" => GeneralLinearGroup.det.comp (K).subtype
local notation "ιₛ" => (d).ker.subtype.comp (typeASpecialOrthogonalToDeterminantKernel (J := J))

private def negativeIdentity : K :=
  let g : Matrix.orthogonalGroup J ℝ :=
    ⟨-(1 : M), (Matrix.mem_orthogonalGroup_iff J ℝ).mpr (by simp)⟩
  ⟨typeAOrthogonalToGeneralLinear J g, ⟨g, rfl⟩⟩

private theorem negativeIdentity_mul (g : K) :
    negativeIdentity * g = g * negativeIdentity := by
  apply Subtype.ext
  apply Units.ext
  change (-(1 : M)) * (g.val : M) = (g.val : M) * (-(1 : M))
  simp

private theorem negativeIdentity_mem_block (A : Finset J) :
    negativeIdentity ∈ typeAOrthogonalBlockSubgroup A := by
  apply (mem_typeAOrthogonalBlockSubgroup_iff A _).mpr
  intro a b hab
  change -((1 : M) a b) = 0
  rw [Matrix.one_apply_ne (fun he ↦ hab (by rw [he])), neg_zero]

private theorem det_negativeIdentity (hodd : Odd (Fintype.card J)) :
    (d) (negativeIdentity (J := J)) = -1 := by
  apply Units.ext
  change (-(1 : M)).det = -1
  rw [Matrix.det_neg, Matrix.det_one, mul_one, hodd.neg_one_pow]

private theorem exists_odd_orthogonal_factor (hodd : Odd (Fintype.card J)) (j : J) (g : K) :
    ∃ s : SO, ιₛ s = g ∨ negativeIdentity * ιₛ s = g := by
  rcases typeAOrthogonal_mem_kernel_or_translate j g with hg | hg
  · obtain ⟨s, hs⟩ := typeASpecialOrthogonalToDeterminantKernel_surjective ⟨g, hg⟩
    exact ⟨s, Or.inl (congrArg Subtype.val hs)⟩
  · have hg' : (d) ((typeAOrthogonalReflection j)⁻¹ * g) = 1 := hg
    have hgd : (d) g = -1 := by
      rw [map_mul, map_inv, inv_mul_eq_one] at hg'
      refine hg'.symm.trans (Units.ext ?_)
      exact typeAOrthogonalDeterminantRepresentative_det j
    have hm : negativeIdentity⁻¹ * g ∈ (d).ker := by
      show (d) (negativeIdentity⁻¹ * g) = 1
      rw [map_mul, map_inv, det_negativeIdentity hodd, hgd, inv_mul_cancel]
    obtain ⟨s, hs⟩ := typeASpecialOrthogonalToDeterminantKernel_surjective
      ⟨negativeIdentity⁻¹ * g, hm⟩
    have he : ιₛ s = negativeIdentity⁻¹ * g := congrArg Subtype.val hs
    exact ⟨s, Or.inr (by rw [he, mul_inv_cancel_left])⟩

local notation "B[" A "]" => typeAOrthogonalBlockSubgroup A
local notation "H[" A "]" => (B[A]).comap ιₛ
local notation "C[" A "]" => coind (B[A]).subtype (Representation.trivial ℂ (B[A]) ℂ)
local notation "D[" A "]" => coind (H[A]).subtype (Representation.trivial ℂ (H[A]) ℂ)

private theorem oddGrassmann_negIdentity_fixed (A : Finset J)
    (f : coindV (B[A]).subtype (Representation.trivial ℂ (B[A]) ℂ)) :
    C[A] negativeIdentity f = f := by
  apply Subtype.ext
  funext g
  change f.val (g * negativeIdentity) = f.val g
  rw [← negativeIdentity_mul g]
  exact f.property ⟨negativeIdentity, negativeIdentity_mem_block A⟩ g

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private theorem oddGrassmann_type_negIdentity_fixed (A : Finset J)
    (ρ : Representation ℂ K V) [IsIrreducible ρ]
    (f : ρ.IntertwiningMap C[A]) (hf : f ≠ 0) (v : V) :
    ρ negativeIdentity v = v :=
  ((IsIrreducible.injective_or_eq_zero f).resolve_right hf)
    ((f.isIntertwining ρ C[A] negativeIdentity v).trans
      (oddGrassmann_negIdentity_fixed A (f v)))

set_option backward.isDefEq.respectTransparency false in
/-- In odd dimension an irreducible orthogonal Grassmannian type
restricts irreducibly to the special orthogonal group.

Blueprint: unitary_shimura.type_a_odd_grassmann_orthogonal_types
-/
theorem isIrreducible_typeAOddGrassmannRestriction (A : Finset J) (j : J)
    (hodd : Odd (Fintype.card J)) (ρ : Representation ℂ K V) [IsIrreducible ρ]
    (f : ρ.IntertwiningMap C[A]) (hf : f ≠ 0) :
    IsIrreducible (ρ.comp ιₛ) := by
  let T (S : Subrepresentation (ρ.comp ιₛ)) : Subrepresentation ρ := {
    toSubmodule := S.toSubmodule
    apply_mem_toSubmodule := fun g v hv ↦ by
      obtain ⟨s, hs | hs⟩ := exists_odd_orthogonal_factor hodd j g
      · rw [← hs]
        exact S.apply_mem_toSubmodule s hv
      · rw [← hs, ρ.map_mul, Module.End.mul_apply, oddGrassmann_type_negIdentity_fixed A ρ f hf]
        exact S.apply_mem_toSubmodule s hv }
  have hne : (⊥ : Subrepresentation (ρ.comp ιₛ)) ≠ ⊤ := by
    intro h
    exact (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤) (congrArg T h)
  refine { exists_pair_ne := ⟨⊥, ⊤, hne⟩, eq_bot_or_eq_top := fun S ↦ (eq_bot_or_eq_top (T S)).imp ?_ ?_ }
  · intro h
    apply Subrepresentation.toSubmodule_injective
    exact congrArg (fun U : Subrepresentation ρ ↦ U.toSubmodule) h
  · intro h
    apply Subrepresentation.toSubmodule_injective
    exact congrArg (fun U : Subrepresentation ρ ↦ U.toSubmodule) h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- In odd dimension an embedding of the restriction of an orthogonal
Grassmannian type into another special orthogonal Grassmannian extends
uniquely to an orthogonal embedding.

Blueprint: unitary_shimura.type_a_odd_grassmann_orthogonal_types
-/
theorem existsUnique_typeAOddGrassmannIntertwiner_of_specialOrthogonal
    (A A' : Finset J) (j : J) (hodd : Odd (Fintype.card J))
    (ρ : Representation ℂ K V) [IsIrreducible ρ] (f : ρ.IntertwiningMap C[A]) (hf : f ≠ 0)
    (u : IntertwiningMap (ρ.comp ιₛ) D[A']) (hu : Function.Injective u) :
    ∃! e : ρ.IntertwiningMap C[A'], Function.Injective e ∧
      ∀ v, typeARestrictOrthogonalGrassmannFunctions A' (e v) = u v := by
  let R := typeARestrictOrthogonalGrassmannFunctions A'
  let E := R.ofBijective ⟨typeARestrictOrthogonalGrassmannFunctions_injective A' j,
    typeARestrictOrthogonalGrassmannFunctions_surjective A' j⟩
  let vmap := E.symm.toIntertwiningMap.comp u
  let e : ρ.IntertwiningMap C[A'] := ⟨vmap.toLinearMap, fun g ↦ LinearMap.ext fun v ↦ by
    change vmap (ρ g v) = C[A'] g (vmap v)
    obtain ⟨s, hs | hs⟩ := exists_odd_orthogonal_factor hodd j g
    · rw [← hs]
      exact vmap.isIntertwining _ _ s v
    · rw [← hs, ρ.map_mul, Module.End.mul_apply, oddGrassmann_type_negIdentity_fixed A ρ f hf]
      rw [C[A'].map_mul, Module.End.mul_apply, oddGrassmann_negIdentity_fixed]
      exact vmap.isIntertwining _ _ s v⟩
  refine ⟨e, ⟨E.symm.injective.comp hu, fun v ↦ E.apply_symm_apply (u v)⟩, ?_⟩
  intro e' he'
  apply DFunLike.ext
  intro v
  apply typeARestrictOrthogonalGrassmannFunctions_injective A' j
  exact (he'.2 v).trans (E.apply_symm_apply (u v)).symm

set_option backward.isDefEq.respectTransparency false in
/-- A connected equivalence between two odd-dimensional Grassmannian
types intertwines the full orthogonal group.

Blueprint: unitary_shimura.type_a_odd_grassmann_orthogonal_types
-/
theorem typeAOddGrassmannEquiv_of_specialOrthogonalEquiv
    (A A' : Finset J) (j : J) (hodd : Odd (Fintype.card J))
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ K V) [IsIrreducible ρ]
    (σ : Representation ℂ K W) [IsIrreducible σ]
    (f : ρ.IntertwiningMap C[A]) (f' : σ.IntertwiningMap C[A'])
    (hf : f ≠ 0) (hf' : f' ≠ 0)
    (e : Representation.Equiv (ρ.comp ιₛ) (σ.comp ιₛ)) : Nonempty (ρ.Equiv σ) := by
  let a : ρ.IntertwiningMap σ := ⟨e.toIntertwiningMap.toLinearMap, fun g ↦ LinearMap.ext fun v ↦ by
    change e (ρ g v) = σ g (e v)
    obtain ⟨s, hs | hs⟩ := exists_odd_orthogonal_factor hodd j g
    · rw [← hs]
      exact e.toIntertwiningMap.isIntertwining _ _ s v
    · rw [← hs, ρ.map_mul, Module.End.mul_apply, oddGrassmann_type_negIdentity_fixed A ρ f hf,
        σ.map_mul, Module.End.mul_apply, oddGrassmann_type_negIdentity_fixed A' σ f' hf']
      exact e.toIntertwiningMap.isIntertwining _ _ s v⟩
  exact ⟨a.ofBijective e.bijective⟩

end Langlands.RealCoveringGroups
