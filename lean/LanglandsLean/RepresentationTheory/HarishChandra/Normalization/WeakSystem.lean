import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.SystemCoefficients
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.WeakLeviValue

/-! # Exact normalization of a system given by scalar limits -/

noncomputable section

open Filter Topology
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
  (s t : J₀) (hs : ∀ i, C s ⊆ C i) (ht : ∀ i, C i ⊆ C t)

variable {H l E : Type*} [Group H] [LieRing l] [LieAlgebra ℂ l]
  [AddCommGroup E] [Module ℂ E] {Q : HarishChandraPair H l}
  {η : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ End ℂ E}
  {G : ComplexAffineGroup K}

set_option quotPrecheck false
local notation "F" => (finitePart η.dual).toSubmodule

include hd hs ht

set_option maxHeartbeats 3100000 in
/-- The tested limits first recover individual maps. One nonzero scalar
coefficient then determines whether these maps are already coherent.

Blueprint: harish_chandra.weak_system
-/
theorem weak_system
    (hG : G.IsReductive) (hr : G.IsRational ρ) (ha : G.FiniteMultiplicities ρ)
    (hη : IsGKModule Q η d) (q : V →ₗ[ℂ] E)
    (hq : ∀ v, (∀ k, q (ρ k v) = 0) → v = 0)
    (hπ : ∀ i, IsGenericAlong w {z | (joint ρ (π i z)).IsIrreducible})
    (L : J₀ → J₀ → V → F → ℂ)
    (hl : ∀ i j, C i ⊆ C j →
      (∃ v f, L i j v f ≠ 0) ∧
      ∃ (U : Set ℂ) (A : ℂ → ρ.IntertwiningMap ρ),
        (∀ Z : Set ℂ, Z.Countable → (𝓝[U \ Z] (0 : ℂ)).NeBot) ∧
        (∀ᶠ r in 𝓝[U] 0, ∀ X v, A r (π i (x + r • w) X v) = π j (x + r • w) X (A r v)) ∧
        ∀ v (f : F), Tendsto (fun r ↦ f.val (q (A r v))) (𝓝[U] 0) (𝓝 (L i j v f))) :
    ∃ B : ∀ i j, Hom ρ (π i x) ρ (π j x),
      (∀ i j, C i ⊆ C j → B i j ≠ 0 ∧ IsRegularAlong w x (π i) (π j) (B i j) ∧
        (∀ v (f : F), f.val (q (B i j v)) = L i j v f) ∧
        ∀ T : Hom ρ (π i x) ρ (π j x), (∀ v (f : F), f.val (q (T v)) = L i j v f) →
          T = B i j) ∧
      ∀ v f, L s t v f ≠ 0 →
        let m := fun j ↦ L j t (B s j v) f
        let n := fun i j ↦ L j t (B i j (B s i v)) f
        (∀ j, m j ≠ 0) ∧ (∀ i j, C i ⊆ C j → n i j ≠ 0) ∧
        IsStandardSystem ρ π C w x (fun i j ↦ (m j / n i j) • B i j) ∧
        (IsStandardSystem ρ π C w x B ↔ ∀ i j, C i ⊆ C j → n i j = m j) := by
  have hh (i j) : ∃ b : Hom ρ (π i x) ρ (π j x), C i ⊆ C j →
      b ≠ 0 ∧ IsRegularAlong w x (π i) (π j) b ∧
      (∀ v (f : F), f.val (q (b v)) = L i j v f) ∧
      ∀ T : Hom ρ (π i x) ρ (π j x), (∀ v (f : F), f.val (q (T v)) = L i j v f) → T = b := by
    by_cases hij : C i ⊆ C j
    · obtain ⟨hn,U,A,hU,hA,hv⟩ := hl i j hij
      obtain ⟨hne,ht',_⟩ := hd.regular i j hij
      obtain ⟨b,hb⟩ := ht'.weak_levi_value hG hr ha hη q hq (hπ i) (hπ j)
        hne U hU A (L i j) hA hv hn
      exact ⟨b,fun _ ↦ hb⟩
    exact ⟨0,fun h ↦ (hij h).elim⟩
  choose B hB using hh
  have hb := fun i j hij ↦ And.intro (hB i j hij).1 (hB i j hij).2.1
  refine ⟨B,hB,fun v f hv ↦ ?_⟩
  let a := f.val.comp q
  have h₀ : a (B s t v) ≠ 0 := by
    change f.val (q (B s t v)) ≠ 0
    rwa [(hB s t (hs t)).2.2.1]
  obtain ⟨c,hc,he,h⟩ := hd.coefficient_normalization s t hs ht B hb
  obtain ⟨hm,hn,_,hN⟩ := h v a h₀
  have he₀ (j u) : L j t u f = a (B j t u) := ((hB j t (ht j)).2.2.1 _ _).symm
  dsimp only
  simp only [he₀]
  exact ⟨hm,hn,hN,hd.coherent_iff s t hs ht B hb v a h₀⟩

end Langlands.HarishChandra.IsStandardSystem
