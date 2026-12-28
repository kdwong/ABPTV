import LanglandsLean.RepresentationTheory.HarishChandra.Families.SpectralLine
import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.ScalarNormalization
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.FiniteMultiplicity
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularVectors

/-! # Simultaneous normalization on a finite set of generators -/

noncomputable section

open Langlands.RealCoveringGroups Representation Module Polynomial

namespace Langlands.HarishChandra

local notation "R" => Algebra.adjoin ℂ (Set.range (fun l : Dual ℂ ℂ ↦ (l : ℂ → ℂ)))

variable {K V ι : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  {G : ComplexAffineGroup K} {ρ : Representation ℂ K V} [Fintype ι]
  (hG : G.IsReductive) (hr : G.IsRational ρ) (ha : G.FiniteMultiplicities ρ)

include hG hr ha

set_option maxHeartbeats 550000 in
/-- A common normalization on the images of finitely many compact vectors.

Blueprint: harish_chandra.generator_normalization
-/
theorem generator_normalization
    {S : Set ℂ} {z₀ : ℂ} (h₀ : z₀ ∈ S) (A : ℂ → ρ.IntertwiningMap ρ)
    (c : ℂ → ℂ) (hc : ∀ z ∈ S, c z ≠ 0)
    (hrel : ∀ v (f : Dual ℂ V), ∃ p ∈ R, ∃ q ∈ R, p z₀ ≠ 0 ∧
      ∀ z ∈ S, p z * f (A z v) = q z * c z)
    (u : ι → V) (hne : ∃ i, A z₀ (u i) ≠ 0) (x : ℂ) :
    ∃ (p : Polynomial ℂ) (m : ℕ), p.eval z₀ ≠ 0 ∧
      let T : ℂ → ρ.IntertwiningMap ρ := fun z ↦ (p.eval z / (c z * (z-x)^m)) • A z
      (∀ i (f : Dual ℂ V), ∃ a, HasRegularValue R (S \ {x}) x (fun z ↦ f (T z (u i))) a) ∧
      (∃ i, ∃ f : Dual ℂ V, ∃ a, HasRegularValue R (S \ {x}) x (fun z ↦ f (T z (u i))) a ∧
        a ≠ 0) := by
  classical
  have hfin (i) : ∃ U : Submodule ℂ V, Module.Finite ℂ U ∧ ∀ z, A z (u i) ∈ U := by
    obtain ⟨U, hU, h⟩ := finite_images hG ha hr (u i)
    exact ⟨U, hU, fun z ↦ h (A z)⟩
  choose n e l he _hzero using fun i ↦ finite_expansion (fun z ↦ A z (u i)) (hfin i) 0
  let I := Σ i, Fin (n i)
  let F := fun (a : I) z ↦ l a.1 a.2 (A z (u a.1))
  have hn : ∃ a, F a z₀ ≠ 0 := by
    obtain ⟨i, hi⟩ := hne
    by_contra! h
    apply hi
    rw [he i z₀]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [show l i j (A z₀ (u i)) = 0 from h ⟨i, j⟩,
      zero_smul]
  have h (a : I) : ∃ p q : Polynomial ℂ, p.eval z₀ ≠ 0 ∧
      ∀ z ∈ S, p.eval z * F a z = q.eval z * c z := by
    obtain ⟨p, hp, q, hq, hp₀, h⟩ := hrel (u a.1) (l a.1 a.2)
    obtain ⟨P, hP⟩ := (mem_polynomial_line _).mp hp
    obtain ⟨Q, hQ⟩ := (mem_polynomial_line _).mp hq
    exact ⟨P, Q, by rwa [← hP], fun z hz ↦ by rw [← hP, ← hQ]; exact h z hz⟩
  obtain ⟨p, m, B, hp, hB, a, ha⟩ := scalar_normalization h₀ F c hc hn h x
  let T : ℂ → ρ.IntertwiningMap ρ := fun z ↦ (p.eval z / (c z * (z-x)^m)) • A z
  have hval (i) (j : Fin (n i)) :
      HasRegularValue R (S \ {x}) x (fun z ↦ l i j (T z (u i))) ((B ⟨i, j⟩).eval x) := by
    have hb : (fun z ↦ (B ⟨i,j⟩).eval z) ∈ R := (mem_polynomial_line _).mpr ⟨_, fun _ ↦ rfl⟩
    refine (HasRegularValue.of_mem hb).congr fun z hz ↦ ?_
    change _ = l i j ((p.eval z / (c z * (z-x)^m)) • A z (u i))
    rw [map_smul, smul_eq_mul]
    exact (hB ⟨i, j⟩ z hz).symm
  refine ⟨p, m, hp, fun i f ↦ ?_, a.1, l a.1 a.2, _, hval a.1 a.2, ha⟩
  have hsum := HasRegularValue.sum Finset.univ (fun j z ↦ l i j (T z (u i)) * f (e i j))
    (fun j ↦ (B ⟨i, j⟩).eval x * f (e i j))
    (fun j _ ↦ (hval i j).mul (HasRegularValue.const _))
  refine ⟨_, hsum.congr fun z _ ↦ ?_⟩
  have exp : T z (u i) = ∑ j, l i j (T z (u i)) • e i j := by
    let r := p.eval z / (c z * (z-x)^m)
    change r • A z (u i) = ∑ j, l i j (r • A z (u i)) • e i j
    exact (congrArg (r • ·) (he i z)).trans
      (by simp only [Finset.smul_sum, map_smul, smul_assoc])
  exact ((congrArg f exp).trans (by simp only [map_sum, map_smul, smul_eq_mul])).symm

end Langlands.HarishChandra
