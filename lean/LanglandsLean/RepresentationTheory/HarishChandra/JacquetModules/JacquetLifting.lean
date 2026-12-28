import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPolynomial
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetCompletion

/-! # Polynomial projection to the leading weight in the completion -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  {A : End ℂ V} {N : Set (End ℂ V)} {χ : ℂ} {q : V →ₗ[ℂ] W}
  (ha : ∀ n, power N n ≤ (power N n).comap A)

/-- Weight χ in the inverse limit. The operator induced on every
quotient acts by χ on the corresponding component.

Blueprint: harish_chandra.jacquet_lifting
-/
def weightSpace (χ : ℂ) : Submodule ℂ (completion N) :=
  ⨅ n, LinearMap.ker ((((power N n).mapQ (power N n) A (ha n)).comp (component N n)) -
    χ • component N n)

/-- Verification on arbitrary representatives of the components.

Blueprint: harish_chandra.jacquet_lifting
-/
theorem mem_weightSpace (z : completion N) :
    z ∈ weightSpace ha χ ↔ ∀ n v, (power N n).mkQ v = component N n z →
      A v - χ • v ∈ power N n := by
  simp only [weightSpace, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.smul_apply]
  constructor
  · intro h n v hv
    have hs := h n
    rw [← hv] at hs
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (power N n).mkQ (A v - χ • v) = 0
    rw [map_sub, map_smul]
    exact hs
  · intro h n
    obtain ⟨v,hv⟩ := (power N n).mkQ_surjective (component N n z)
    have hs := (Submodule.Quotient.mk_eq_zero _).mpr (h n v hv)
    change (power N n).mkQ (A v - χ • v) = 0 at hs
    rw [map_sub, map_smul] at hs
    rw [← hv]
    exact hs

variable (hq : ∀ v, q (A v) = χ • q v) (p : ℕ → Polynomial ℂ)
  (hp : ∀ n, (p n).eval χ = 1)
  (hk : ∀ n v, q v = 0 → aeval A (p n) v ∈ power N n)

include hq hp hk in
private theorem project_compatible (i j : ℕ) (hij : i ≤ j) (v : V) :
    aeval A (p j) v - aeval A (p i) v ∈ power N i := by
  have ht (n) : q (v - aeval A (p n) v) = 0 := by
    rw [map_sub, polynomial_weight hq, hp, one_smul, sub_self]
  have h₁ := antitone N hij (hk j _ (ht i))
  have h₂ := hk i _ (ht j)
  have he : aeval A (p j) (aeval A (p i) v) = aeval A (p i) (aeval A (p j) v) := by
    rw [← End.mul_apply, ← End.mul_apply, ← map_mul, ← map_mul, mul_comm]
  rw [map_sub, he] at h₁
  rw [map_sub] at h₂
  simpa only [sub_sub_sub_cancel_right] using (power N i).sub_mem h₁ h₂

/-- Simultaneous projection at every finite level of the filtration.

Blueprint: harish_chandra.jacquet_lifting
-/
def project : V →ₗ[ℂ] completion N :=
  of_maps (fun n ↦ (power N n).mkQ.comp (aeval A (p n))) fun i j hij v ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.factor_mk]
    exact (Submodule.Quotient.eq _).mpr (project_compatible hq p hp hk i j hij v)

include hq hp hk

/-- Each component is given by the corresponding polynomial.

Blueprint: harish_chandra.jacquet_lifting
-/
theorem project_component (n : ℕ) (v : V) :
    component N n (project hq p hp hk v) = (power N n).mkQ (aeval A (p n) v) := rfl

/-- The map factors through the given evaluation.

Blueprint: harish_chandra.jacquet_lifting
-/
theorem project_kernel {v : V} (hv : q v = 0) : project hq p hp hk v = 0 := by
  refine ext fun n ↦ ?_
  rw [map_zero, project_component]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (hk n v hv)

/-- Its image lies in the leading eigenspace.

Blueprint: harish_chandra.jacquet_lifting
-/
theorem project_weight (v : V) : project hq p hp hk v ∈ weightSpace ha χ := by
  refine (mem_weightSpace ha _).mpr fun n w hw ↦ ?_
  rw [project_component] at hw
  have he : w - aeval A (p n) v ∈ power N n := (Submodule.Quotient.eq _).mp hw
  have h₁ : A (w - aeval A (p n) v) ∈ power N n := ha n he
  have h₂ := hk n (A v - χ • v) (by rw [map_sub, hq, map_smul, sub_self])
  rw [map_sub, polynomial_intertwine (A := A) (B := A) (T := A)
    (fun _ ↦ rfl) (p n) v] at h₁
  rw [map_sub, map_smul] at h₂
  have h₃ := (power N n).smul_mem χ he
  rw [smul_sub] at h₃
  have h₄ := (power N n).sub_mem ((power N n).add_mem h₁ h₂) h₃
  simpa only [sub_add_sub_cancel, sub_sub_sub_cancel_right] using h₄

end Langlands.HarishChandra.Jacquet
