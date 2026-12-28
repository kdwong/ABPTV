import LanglandsLean.RepresentationTheory.HarishChandra.Families.GenericDensity
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.FiniteSaturation

/-! # Generic irreducibility with an admissible compact action -/

noncomputable section

open Langlands.RealCoveringGroups Representation Module

namespace Langlands.HarishChandra

local notation "R" => Algebra.adjoin ℂ (Set.range (fun l : Dual ℂ ℂ ↦ (l : ℂ → ℂ)))

variable {K V M : Type*} [Group K] [Monoid M] [AddCommGroup V] [Module ℂ V]
  {G : ComplexAffineGroup K} {ρ : Representation ℂ K V}
  (hG : G.IsReductive) (h : G.IsRational ρ) (ha : G.FiniteMultiplicities ρ)
  (π : ℂ → Representation ℂ M V) (z₀ : ℂ) [(π z₀).IsIrreducible]
  (hk : ∀ k, ∃ m, ρ k = π z₀ m)
  (hπ : ∀ m v (f : Dual ℂ V), (fun z ↦ f (π z m v)) ∈ R)
  {ι : Type*} [Countable ι] (v : ι → V) (hv : Submodule.span ℂ (Set.range v) = ⊤)

include hG h ha hk hπ hv

set_option maxHeartbeats 950000 in
/-- The exceptional set for all compact submodules at once is countable.

Blueprint: harish_chandra.generic_invariant
-/
theorem generic_invariant :
    ∃ S : Set ℂ, S.Countable ∧ ∀ z ∉ S, ∀ B : Subrepresentation ρ,
      (∀ m x, x ∈ B → π z m x ∈ B) → B = ⊥ ∨ B = ⊤ := by
  choose U hU h₁ h₂ p hp hc using fun i j ↦ finite_projection hG h ha (v i) (v j)
  let D := fun i j ↦ {z | Submodule.span ℂ (Set.range fun m ↦
    (p i j).toLinearMap.comp ((π z m).comp (U i j).toSubmodule.subtype)) ≠ ⊤}
  have hd (i j) : (D i j).Finite :=
    generic_density hG h ha π z₀ hk hπ _ _ (hp i j)
  refine ⟨⋃ i, ⋃ j, D i j, Set.countable_iUnion fun i ↦
    Set.countable_iUnion fun j ↦ (hd i j).countable, ?_⟩
  intro z hz B hB
  obtain ⟨r,hr⟩ := equivariant_retraction (h.semisimple hG) B
  let b : B.toRepresentation.IntertwiningMap ρ := ⟨B.toSubmodule.subtype,fun _ ↦ rfl⟩
  by_cases he : ∀ i, r (v i) = 0
  · left
    have hr' : r.toLinearMap = 0 := by
      refine LinearMap.ext fun x ↦ LinearMap.eqOn_span (s := Set.range v) ?_
        (hv.symm ▸ (show x ∈ (⊤ : Submodule ℂ V) from Submodule.mem_top))
      rintro _ ⟨i,rfl⟩
      exact he i
    refine bot_unique fun x hx ↦ ?_
    have hx' : r.toLinearMap x = ⟨x,hx⟩ := hr ⟨x,hx⟩
    rw [hr'] at hx'
    exact congrArg Subtype.val hx'.symm
  right
  obtain ⟨i,hi⟩ := not_forall.mp he
  apply top_unique
  have ht : ⊤ ≤ B.toSubmodule := by
    rw [← hv,Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    have hs : z ∉ D i j := fun hh ↦ hz
      (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,hh⟩⟩)
    let u := p i j (r (v i)).val
    have hu : u.val = (r (v i)).val := by
      have eq := hc i j (b.comp r) (v i)
      rw [show p i j (v i) = ⟨_,h₁ i j⟩ from hp i j ⟨_,h₁ i j⟩] at eq
      exact eq.symm
    have hb : u.val ∈ B := hu.symm ▸ (r (v i)).property
    have hn : u ≠ 0 := fun h' ↦ hi (Subtype.ext (hu.symm.trans (congrArg Subtype.val h')))
    exact saturate_projection (h.semisimple hG) (p i j) (hc i j) B (π z) hB
      (not_not.mp hs) u hb hn (h₂ i j)
  exact ht

/-- It suffices that invariant subspaces for the given actions are stable
under the polynomial family outside a countable exceptional set.

Blueprint: harish_chandra.generic_invariant
-/
theorem generic_irreducible {D : Type*} [Monoid D] (η : ℂ → Representation ℂ D V)
    (hρ : ∀ z k, ∃ d, ρ k = η z d) {L : Set ℂ} (hl : L.Countable)
    (hs : ∀ z ∉ L, ∀ B : Subrepresentation (η z), ∀ m x, x ∈ B → π z m x ∈ B) :
    {z | ¬(η z).IsIrreducible}.Countable := by
  obtain ⟨S,hS,ht⟩ := generic_invariant hG h ha π z₀ hk hπ v hv
  refine (hS.union hl).mono ?_
  intro z hz
  by_contra hc
  apply hz
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ M) (π z₀).asModule
  have : Nontrivial (Subrepresentation (η z)) := by
    obtain ⟨x,hx⟩ := exists_ne (0 : V)
    exact ⟨⊥,⊤,fun he ↦ hx (show x ∈ (⊥ : Subrepresentation (η z)) from
      he.symm ▸ Submodule.mem_top)⟩
  constructor
  intro B
  let A : Subrepresentation ρ := ⟨B.toSubmodule,fun k x hx ↦ by
    obtain ⟨d,hd⟩ := hρ z k
    rw [hd]
    exact B.apply_mem_toSubmodule d hx⟩
  rcases ht z (fun h ↦ hc (.inl h)) A (hs z (fun h ↦ hc (.inr h)) B) with h'|h'
  · exact .inl (Subrepresentation.toSubmodule_injective (congrArg (fun C : Subrepresentation ρ ↦ C.toSubmodule) h'))
  · exact .inr (Subrepresentation.toSubmodule_injective (congrArg (fun C : Subrepresentation ρ ↦ C.toSubmodule) h'))

end Langlands.HarishChandra
