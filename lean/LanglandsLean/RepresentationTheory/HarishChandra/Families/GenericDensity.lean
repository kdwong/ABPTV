import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompressedDensity
import LanglandsLean.RepresentationTheory.HarishChandra.Families.GenericSpan

/-! # Density for all but finitely many parameters on each compact summand -/

noncomputable section

open Langlands.RealCoveringGroups Representation Module

namespace Langlands.HarishChandra

variable {K V M U : Type*} [Group K] [Monoid M] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
  {G : ComplexAffineGroup K} {ρ : Representation ℂ K V}

local notation "R" => Algebra.adjoin ℂ (Set.range (fun l : Dual ℂ ℂ ↦ (l : ℂ → ℂ)))

/-- A functional on endomorphisms of a finite dimensional space is a
sum of matrix coefficients.

Blueprint: harish_chandra.generic_density
-/
theorem polynomial_endomorphism {Ω : Type*} (S : Subalgebra ℂ (Ω → ℂ))
    (A : Ω → End ℂ U) (h : ∀ u (f : Dual ℂ U), (fun z ↦ f (A z u)) ∈ S)
    (l : Dual ℂ (End ℂ U)) : (fun z ↦ l (A z)) ∈ S := by
  let b := finBasis ℂ U
  let j : Fin (finrank ℂ U) → U →ₗ[ℂ] End ℂ U := fun i ↦ LinearMap.smulRightₗ (b.coord i)
  have he (T : End ℂ U) : T = ∑ i, j i (T (b i)) := by
    apply LinearMap.ext
    intro x
    have eq := congrArg T (b.sum_repr x)
    rw [LinearMap.sum_apply]
    simp only [map_sum,map_smul] at eq
    exact eq.symm
  have eq : (fun z ↦ l (A z)) = ∑ i, (fun z ↦ (l.comp (j i)) (A z (b i))) := by
    funext z
    simp only [Finset.sum_apply,LinearMap.comp_apply,← map_sum,← he]
  rw [eq]
  exact S.sum_mem fun i _ ↦ h (b i) (l.comp (j i))

set_option maxHeartbeats 700000 in
/-- The compressions span all endomorphisms off a finite set.

Blueprint: harish_chandra.generic_density
-/
theorem generic_density (hG : G.IsReductive) (h : G.IsRational ρ) (ha : G.FiniteMultiplicities ρ)
    (π : ℂ → Representation ℂ M V) (z₀ : ℂ) [(π z₀).IsIrreducible]
    (hk : ∀ k, ∃ m, ρ k = π z₀ m)
    (hπ : ∀ m v (f : Dual ℂ V), (fun z ↦ f (π z m v)) ∈ R)
    (j : U →ₗ[ℂ] V) (p : V →ₗ[ℂ] U) (hp : ∀ u, p (j u) = u) :
    {z | Submodule.span ℂ (Set.range fun m ↦ p.comp ((π z m).comp j)) ≠ ⊤}.Finite := by
  refine generic_span (fun m z ↦ p.comp ((π z m).comp j))
    (fun m ↦ polynomial_endomorphism _ _ fun u f ↦ hπ m (j u) (f.comp p)) z₀ ?_
  intro l hl
  apply LinearMap.ext
  intro T
  obtain ⟨r,rfl⟩ := compressed_density hG h ha (π z₀) hk j p hp T
  change l (p.comp (((π z₀).asAlgebraHom r).comp j)) = 0
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,LinearMap.add_comp,LinearMap.comp_add,hx,hy,add_zero]
  | single m c =>
    rw [asAlgebraHom_single,LinearMap.smul_comp,LinearMap.comp_smul,map_smul,hl,smul_zero]

end Langlands.HarishChandra
