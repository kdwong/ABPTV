import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.RationalRestriction
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Regular vector-valued functions on an affine group -/

noncomputable section

open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace Langlands.HarishChandra

variable {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  (G : ComplexAffineGroup K)

/-- Regular maps to a vector space are finite sums of regular functions
times fixed vectors. Equivalently they have finite-dimensional span of
values and regular scalar coefficients.

Blueprint: harish_chandra.regular_functions
-/
def regularFunctions (E : Type*) [AddCommGroup E] [Module ℂ E] :
    Submodule ℂ (K → E) where
  carrier := {f | (∃ S : Submodule ℂ E, Module.Finite ℂ S ∧ ∀ k, f k ∈ S) ∧
    ∀ l : Module.Dual ℂ E, G.Regular (fun k ↦ l (f k))}
  zero_mem' := ⟨⟨⊥, inferInstance, fun _ ↦ Submodule.zero_mem _⟩,
    fun l ↦ ⟨0, fun _ ↦ by simp⟩⟩
  add_mem' := by
    rintro f g ⟨⟨S, hS, hs⟩, hf⟩ ⟨⟨T, hT, ht⟩, hg⟩
    refine ⟨⟨S ⊔ T, inferInstance, fun k ↦ Submodule.mem_sup.mpr
      ⟨f k, hs k, g k, ht k, rfl⟩⟩, fun l ↦ ?_⟩
    obtain ⟨a, ha⟩ := hf l
    obtain ⟨b, hb⟩ := hg l
    exact ⟨a + b, fun k ↦ by simp only [map_add, ha, hb, Pi.add_apply]⟩
  smul_mem' := by
    rintro c f ⟨⟨S, hS, hs⟩, hf⟩
    refine ⟨⟨S, hS, fun k ↦ S.smul_mem c (hs k)⟩, fun l ↦ ?_⟩
    obtain ⟨a, ha⟩ := hf l
    exact ⟨c • a, fun k ↦ by simp only [map_smul, ha, Pi.smul_apply]⟩

namespace regularFunctions

variable {G} {E : Type*} [AddCommGroup E] [Module ℂ E] {f : K → E}

/-- Linear maps of the value spaces preserve regularity.

Blueprint: harish_chandra.regular_functions
-/
theorem postcompose (hf : f ∈ regularFunctions G E) (p : E →ₗ[ℂ] V) :
    p ∘ f ∈ regularFunctions G V := by
  obtain ⟨⟨S, hS, hs⟩, hr⟩ := hf
  exact ⟨⟨LinearMap.range (p.comp S.subtype), inferInstance,
    fun k ↦ ⟨⟨f k, hs k⟩, rfl⟩⟩, fun l ↦ hr (l.comp p)⟩

/-- Right translates of regular functions are regular.

Blueprint: harish_chandra.regular_functions
-/
theorem right (hf : f ∈ regularFunctions G E) (x : K) :
    (fun k ↦ f (k * x)) ∈ regularFunctions G E := by
  obtain ⟨⟨S, hS, hs⟩, hr⟩ := hf
  refine ⟨⟨S, hS, fun k ↦ hs _⟩, fun l ↦ ?_⟩
  obtain ⟨a, ha⟩ := hr l
  exact ⟨_, fun k ↦ (G.point_mul k x a).symm.trans (ha _)⟩

private theorem coefficient (a : G.Coord) (v : E) :
    (fun x k ↦ G.point (k*x) a • v) ∈ regularFunctions G (K → E) := by
  simp_rw [G.point_mul]
  generalize Coalgebra.comul (R := ℂ) a = t
  induction t using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero, zero_smul]
    exact (regularFunctions G (K → E)).zero_mem
  | add t u ht hu =>
    simp only [map_add, add_smul]
    exact (regularFunctions G (K → E)).add_mem ht hu
  | tmul p q =>
    let y := fun k ↦ G.point k p • v
    have he : (fun x k ↦ G.point k (TensorProduct.rid ℂ G.Coord
        ((G.point x).toLinearMap.lTensor G.Coord (p ⊗ₜ[ℂ] q))) • v) =
        fun x ↦ G.point x q • y := by
      ext x k
      simp [y, smul_smul]
    rw [he]
    refine ⟨⟨Submodule.span ℂ {y}, inferInstance,
      fun x ↦ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton y))⟩, fun l ↦ ?_⟩
    exact ⟨q * algebraMap ℂ G.Coord (l y), fun x ↦ by
      simp only [map_mul, AlgHom.commutes, map_smul, smul_eq_mul]
      rfl⟩

/-- The whole family of right translates is a regular function of the
translating element with values in a finite-dimensional space of functions.

Blueprint: harish_chandra.regular_functions
-/
theorem translate (hf : f ∈ regularFunctions G E) :
    (fun x k ↦ f (k * x)) ∈ regularFunctions G (K → E) := by
  obtain ⟨⟨S, hS, hs⟩, hr⟩ := hf
  obtain ⟨p, hp⟩ := S.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr S.subtype_injective)
  let b := Module.finBasis ℂ S
  choose a ha using fun i ↦ hr ((b.coord i).comp p)
  have he : (fun x k ↦ f (k*x)) = ∑ i, (fun x k ↦ G.point (k*x) (a i) • (b i).val) := by
    ext x k
    simp only [Finset.sum_apply, ha, LinearMap.comp_apply]
    have eq := congrArg S.subtype (b.sum_repr (p (f (k*x))))
    rw [map_sum] at eq
    simp only [map_smul, Submodule.subtype_apply] at eq
    exact (congrArg Subtype.val
      (LinearMap.congr_fun hp (⟨_, hs (k*x)⟩ : S))).symm.trans eq.symm
  rw [he]
  exact Submodule.sum_mem _ fun _ _ ↦ coefficient _ _

/-- Regularity of orbit maps can be tested after a linear inclusion.

Blueprint: harish_chandra.regular_functions
-/
theorem rational {ρ : Representation ℂ K V} (i : V →ₗ[ℂ] E)
    (hi : Function.Injective i) (h : ∀ v, (fun k ↦ i (ρ k v)) ∈ regularFunctions G E) :
    G.IsRational ρ := by
  obtain ⟨p, hp⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have hh (v : V) : (fun k ↦ ρ k v) ∈ regularFunctions G V := by
    have he : (fun k ↦ ρ k v) = p ∘ (fun k ↦ i (ρ k v)) :=
      funext fun k ↦ (LinearMap.congr_fun hp (ρ k v)).symm
    rw [he]
    exact postcompose (h v) p
  exact ⟨ComplexAffineGroup.locallyFinite_of_orbits (fun v ↦ (hh v).1), fun v ↦ (hh v).2⟩

end regularFunctions

end Langlands.HarishChandra
