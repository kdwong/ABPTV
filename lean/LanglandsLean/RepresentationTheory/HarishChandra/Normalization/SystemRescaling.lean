import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.StandardSystem
import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.NormalizeAlong

/-! # Scalar changes of a simultaneous rational normalization -/

noncomputable section

open Langlands.RealCoveringGroups Module Representation

namespace Langlands.HarishChandra.IsStandardSystem

variable {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]

variable {ι K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V}

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  {J₀ : Type*} {C : J₀ → Finset ι} {x w : Ω}
  {π : J₀ → Ω → g →ₗ⁅ℂ⁆ End ℂ V}
  {D : ∀ i j, Hom ρ (π i x) ρ (π j x)}
  (hd : IsStandardSystem ρ π C w x D)

include hd

/-- Scalar ratios preserve every normalization line and the common cocycle.

Blueprint: harish_chandra.system_rescaling
-/
theorem rescale (c : J₀ → ℂ) (hc : ∀ i, c i ≠ 0)
    (B : ∀ i j, Hom ρ (π i x) ρ (π j x))
    (h : ∀ i j, C i ⊆ C j → B i j = (c j / c i) • D i j) :
    IsStandardSystem ρ π C w x B := by
  constructor
  · intro i j hij
    obtain ⟨hn,hr,hu⟩ := hd.regular _ _ hij
    have ht := div_ne_zero (hc j) (hc i)
    rw [h i j hij]
    refine ⟨smul_ne_zero ht hn,hr.smul _,fun U hU ↦ ?_⟩
    obtain ⟨a,he,_⟩ := hu _ hU
    have hz : U = (a / (c j / c i)) • (c j / c i) • D i j := by
      rw [he,smul_smul,div_mul_cancel₀ _ ht]
    exact ⟨_,hz,fun _ he' ↦ smul_left_injective ℂ (smul_ne_zero ht hn) (he'.symm.trans hz)⟩
  · intro i
    rw [h i i (Finset.Subset.refl _),div_self (hc i),one_smul,hd.identity]
  · intro i j k hij hjk
    rw [h i k (hij.trans hjk),h j k hjk,h i j hij,hd.product i j k hij hjk]
    refine DFunLike.ext _ _ fun v ↦ ?_
    change (c k / c i) • D j k (D i j v) = (c k / c j) • D j k ((c j / c i) • D i j v)
    rw [map_smul,smul_smul,div_mul_div_cancel₀ (hc j)]
  obtain ⟨S,A,hs,ha,hv⟩ := hd.cocycle
  refine ⟨S,fun i j z ↦ (c j / c i) • A i j z,hs,⟨?_,?_,?_,?_⟩,?_⟩
  · intro i j v f
    obtain ⟨y,hy,he⟩ := ha.rational i j v ((c j / c i) • f)
    refine ⟨y,hy,?_⟩
    convert he using 1
    ext z
    exact map_smul f (c j / c i) (A i j z v)
  · intro i j z hz X v
    change (c j / c i) • A i j z (π i z X v) = π j z X ((c j / c i) • A i j z v)
    rw [map_smul,ha.lie i j z hz]
  · intro i z hz
    rw [div_self (hc i),one_smul,ha.identity i z hz]
  · intro i j k z hz
    refine DFunLike.ext _ _ fun v ↦ ?_
    change (c k / c i) • A i k z v = (c k / c j) • A j k z ((c j / c i) • A i j z v)
    rw [ha.comp i j k z hz,map_smul,smul_smul,div_mul_div_cancel₀ (hc j)]
    rfl
  intro i j hij v f
  rw [h i j hij]
  change HasRegularValue _ _ _ (fun z ↦ f ((c j / c i) • A i j z v)) (f ((c j / c i) • D i j v))
  simp only [map_smul,smul_eq_mul]
  exact (HasRegularValue.const _).mul (hv i j hij v f)

end Langlands.HarishChandra.IsStandardSystem
