import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.GalleryValue

/-! # Increasing intervals of separating wall sets -/

noncomputable section

open Langlands.RealCoveringGroups Module Representation

namespace Langlands.HarishChandra

variable {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]
local notation "𝓟" => Algebra.adjoin ℂ (Set.range (fun b : Dual ℂ Ω ↦ (b : Ω → ℂ)))
local notation "𝓛" => Algebra.adjoin ℂ (Set.range (fun b : Dual ℂ ℂ ↦ (b : ℂ → ℂ)))

variable {ι K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  {G : ComplexAffineGroup K} {ρ : Representation ℂ K V}
  {α : ι → Dual ℂ Ω} {x w : Ω} {I J : Finset ι}
  {A B : Ω → ρ.IntertwiningMap ρ}

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  {σ δ ε : Ω → g →ₗ⁅ℂ⁆ End ℂ V}
  {T : Hom ρ (σ x) ρ (δ x)} {U : Hom ρ (δ x) ρ (ε x)}

variable [DecidableEq ι]

/-- Containment of separating sets gives the required disjointness.

Blueprint: harish_chandra.gallery_intervals
-/
theorem IsGalleryValue.interval_comp {M : Finset ι} (hIJ : I ⊆ J) (hJM : J ⊆ M)
    (h : IsGalleryValue α w x (M \ J) δ ε U)
    (k : IsGalleryValue α w x (J \ I) σ δ T) :
    IsGalleryValue α w x (M \ I) σ ε (U.comp T) := by
  have hd : Disjoint (J \ I) (M \ J) :=
    Finset.disjoint_left.mpr fun _ hi hj ↦ (Finset.mem_sdiff.mp hj).2 (Finset.mem_sdiff.mp hi).1
  have he : M \ I = (J \ I) ∪ (M \ J) := by
    ext i
    simp only [Finset.mem_sdiff,Finset.mem_union]
    by_cases h : i ∈ J
    · simp [h,hJM h]
    · simp [h,show i ∉ I from fun hi ↦ h (hIJ hi)]
  rw [he]
  exact h.comp k hd

open Relation

variable {ι₀ : Type*} {C : ι₀ → Finset ι}
  {π : ι₀ → Ω → g →ₗ⁅ℂ⁆ End ℂ V}

/-- Adjacent values supply a value on every interval.

Blueprint: harish_chandra.gallery_intervals
-/
theorem gallery_interval
    (hstep : ∀ i j, C i ⊆ C j → (C j \ C i).card = 1 →
      ∃ T : Hom ρ (π i x) ρ (π j x), IsGalleryValue α w x (C j \ C i) (π i) (π j) T)
    (i j : ι₀)
    (hp : ReflTransGen (fun i j ↦ C i ⊆ C j ∧ (C j \ C i).card = 1) i j) :
    C i ⊆ C j ∧ ∃ T : Hom ρ (π i x) ρ (π j x),
      IsGalleryValue α w x (C j \ C i) (π i) (π j) T := by
  induction hp with
  | refl =>
    rw [Finset.sdiff_self]
    exact ⟨Finset.Subset.refl _,_,IsGalleryValue.identity⟩
  | tail _ h ih =>
    obtain ⟨hi,F,hF⟩ := ih
    obtain ⟨D,hD⟩ := hstep _ _ h.1 h.2
    exact ⟨hi.trans h.1,_,hD.interval_comp hi h.1 hF⟩

/-- A gallery can be extended at both ends.

Blueprint: harish_chandra.gallery_intervals
-/
theorem gallery_interval_nonzero
    (h : ∀ i j, C i ⊆ C j → ∃ T : Hom ρ (π i x) ρ (π j x),
      IsGalleryValue α w x (C j \ C i) (π i) (π j) T)
    (s t : ι₀) (hs : ∀ i, C s ⊆ C i) (ht : ∀ i, C i ⊆ C t)
    (hn : ∀ T : Hom ρ (π s x) ρ (π t x), IsGalleryValue α w x (C t \ C s) (π s) (π t) T →
      T ≠ 0)
    (i j) (hij : C i ⊆ C j) (T : Hom ρ (π i x) ρ (π j x))
    (hT : IsGalleryValue α w x (C j \ C i) (π i) (π j) T) : T ≠ 0 := by
  obtain ⟨A,hA⟩ := h s i (hs i)
  obtain ⟨B,hB⟩ := h j t (ht j)
  intro he
  apply hn _ (hB.interval_comp (hs j) (ht j) (hT.interval_comp (hs i) hij hA))
  rw [he]
  exact DFunLike.ext _ _ fun v ↦ map_zero B

end Langlands.HarishChandra
