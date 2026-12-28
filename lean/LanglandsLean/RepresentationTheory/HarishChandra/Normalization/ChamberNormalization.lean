import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberIntervals
import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.CoherentSpecialization

/-! # Coherent scalar normalizations for parabolics with a common Levi -/

noncomputable section

open Module Relation Representation

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup A] [Module ℝ A]
  (α : ι → Module.Dual ℝ A) (hα : Function.Injective α) (p : A) (hp : ∀ t, α t p = 1)

variable {Ω I K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {ρ : ∀ i, Representation ℂ K (V i)}
  {σ : ∀ i, Ω → g →ₗ⁅ℂ⁆ End ℂ (V i)}
  {G : ComplexAffineGroup K} (hG : G.IsReductive) (hr : ∀ i, G.IsRational (ρ i))
  (ha : ∀ i, G.FiniteMultiplicities (ρ i))
  {R : Subalgebra ℂ (Ω → ℂ)} {S : Set Ω} {x : Ω}
  {N : Set (FreeMonoid (K ⊕ g))} {u : FreeMonoid (K ⊕ g)} {χ : ℂ}
  (C : I → Finset ι) (hC : Function.Injective C)
  (hx : ∀ i, ∃ y, (∀ t, α t y ≠ 0) ∧ (∀ t, t ∈ C i ↔ α t y < 0))
  (hy : ∀ y, (∀ t, α t y ≠ 0) → ∃ i, ∀ t, t ∈ C i ↔ α t y < 0)

include hα hp hG hr ha hC hx hy

set_option maxHeartbeats 850000 in
/-- The regular specialization lines have representatives satisfying
all increasing triple identities simultaneously.

Blueprint: unitary_shimura.chamber_normalization
-/
theorem chamber_normalization (a b : I) (ha₀ : C a = ∅) (hb : C b = Finset.univ)
    (hstep : ∀ i j, C i ⊆ C j → (C j \ C i).card = 1 →
      ∃ T : Hom (ρ i) (σ i x) (ρ j) (σ j x), IsRegularSpecialization R S x (σ i) (σ j) T ∧
        Set.InjOn T.toLinearMap.dualMap (eigenforms (joint (ρ j) (σ j x)) N u χ : Set _))
    (he : eigenforms (joint (ρ b) (σ b x)) N u χ ≠ ⊥)
    (hd : ∀ t ∈ R, (∀ z ∈ S, t z = 0) → t x = 0)
    (hs : ∀ i, ∀ z ∈ S, (joint (ρ i) (σ i z)).IsIrreducible) :
    ∃ B : ∀ i j, Hom (ρ i) (σ i x) (ρ j) (σ j x),
      (∀ i j, C i ⊆ C j → B i j ≠ 0 ∧ IsRegularSpecialization R S x (σ i) (σ j) (B i j) ∧
        Set.InjOn (B i j).toLinearMap.dualMap (eigenforms (joint (ρ j) (σ j x)) N u χ : Set _) ∧
        ∀ U : Hom (ρ i) (σ i x) (ρ j) (σ j x), IsRegularSpecialization R S x (σ i) (σ j) U →
          ∃! c : ℂ, U = c • B i j) ∧
      (∀ i, B i i = IntertwiningMap.id _) ∧
      ∀ i j k, C i ⊆ C j → C j ⊆ C k → B i k = (B j k).comp (B i j) := by
  let r := fun i j ↦ C i ⊆ C j ∧ (C j \ C i).card = 1
  have H (i j) : ReflTransGen r i j ↔ C i ⊆ C j :=
    chamber_interval α hα p hp C hC hx hy i j
  have h₁ (i) := (H a i).mpr (by rw [ha₀]; exact Finset.empty_subset _)
  have h₂ (i) := (H i b).mpr (by rw [hb]; exact Finset.subset_univ _)
  obtain ⟨B,hB,hi,hm⟩ := IsRegularSpecialization.coherent (r := r)
    hG hr ha (fun i j h ↦ hstep i j h.1 h.2) a b h₁ h₂ he hd hs
  exact ⟨B,fun i j h ↦ hB i j ((H _ _).mpr h),hi,
    fun i j k hij hjk ↦ hm i j k ((H _ _).mpr hij) ((H _ _).mpr hjk)⟩

end Langlands.RealCoveringGroups.StandardIntegral
