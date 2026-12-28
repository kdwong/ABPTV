import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.PrescribeEndpoints
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.WeylProducts

/-! # Weyl products with independent end realizations -/

noncomputable section

open scoped Classical
open RootPairing TauCeti
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P₀ : RootPairing ι ℝ X Y} [P₀.IsCrystallographic] [P₀.IsReduced]
  {b : P₀.Base} {R : Set ι} {ξ : X}
  {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]
  {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}
  {g : Type*} [LieRing g] [LieAlgebra ℂ g] {o w : Ω}
  {σ : RelativeChamber P₀ R ξ → Ω → g →ₗ⁅ℂ⁆ Module.End ℂ V}
  {F : ∀ i j, Hom ρ (σ i o) ρ (σ j o)}
  {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {π : Representation ℂ (FreeMonoid (K ⊕ g)) A} {τ : Representation ℂ (FreeMonoid (K ⊕ g)) B}

/-- Products on the common module and their application in the given end modules.

Blueprint: unitary_shimura.weyl_endpoints
-/
theorem weyl_endpoints (s t : RelativeChamber P₀ R ξ)
    (hF : IsStandardSystem ρ σ (fun i ↦ i.val) w o F)
    (α : (joint ρ (σ s o)).Equiv π) (β : (joint ρ (σ t o)).Equiv τ)
    (T : IntertwiningMap π τ) (he : transport α β 1 (F s t) = T)
    (n : ℕ) (u v : ℕ → P₀.weylGroup) (L : ℕ → RelativeChamber P₀ R ξ)
    (hu₀ : u 0 = 1) (hm : ∀ i < n, u (i+1) = v i * u i)
    (hl : (inversions P₀ b (u n)).ncard = ∑ i ∈ Finset.range n, (inversions P₀ b (v i)).ncard)
    (hw : ∀ i ≤ n, IsWeylChamber P₀ R ξ b (u i) (L i)) :
    F (L 0) (L n) = string (V := fun _ ↦ V) (π := fun i ↦ joint ρ (σ i o)) F L n ∧
      (L 0 = s → L n = t → ∀ v,
        β (string (V := fun _ ↦ V) (π := fun i ↦ joint ρ (σ i o)) F L n v) = T (α v)) := by
  have hp := weyl_product (V := fun _ ↦ V) (π := fun i ↦ joint ρ (σ i o))
    (w := u) (v := v) (n := n) (Q := L) hu₀ hm hl hw F hF.identity hF.product
  refine ⟨hp,fun h₀ hn v ↦ ?_⟩
  rw [← hp,h₀,hn,← he,transport_apply,one_smul,Representation.Equiv.symm_apply_apply]

end Langlands.RealCoveringGroups.StandardIntegral
