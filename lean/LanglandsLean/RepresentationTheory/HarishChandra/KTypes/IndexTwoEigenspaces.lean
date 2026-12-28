import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RepresentationTheory.Irreducible

/-!
# Eigenspaces for a sign-equivariant involution

Home node: `unitary_shimura.signed_subset_representations`.

If an involution intertwines an irreducible representation with its twist
by a sign character, each of its nonzero eigenspaces is irreducible over the
kernel of the character. The projection onto one eigenspace annihilates
the translates of its vectors by elements of sign minus one.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

/-- An operator commuting with the kernel of a character has invariant
eigenspaces over that kernel. -/
def signEquivariantEigenspace (ρ : Representation ℂ G V) (χ : G →* ℂ)
    (T : Module.End ℂ V)
    (h : ∀ g v, T (ρ g v) = χ g • ρ g (T v)) (t : ℂ) :
    Subrepresentation (ρ.comp χ.ker.subtype) where
  toSubmodule := T.eigenspace t
  apply_mem_toSubmodule g v hv := by
    have hg : χ (g : G) = 1 := g.2
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    change T (ρ (g : G) v) = t • ρ (g : G) v
    rw [h, hg, one_smul, hv, map_smul]

/-- The nonzero eigenspaces of a sign-equivariant involution on an irreducible
representation are irreducible over the kernel of the sign character.

Blueprint: unitary_shimura.signed_subset_representations
-/
theorem signEquivariantEigenspace_irreducible (ρ : Representation ℂ G V)
    [Representation.IsIrreducible ρ] (χ : G →* ℂ)
    (hχ : ∀ g, χ g = 1 ∨ χ g = -1) (T : Module.End ℂ V)
    (hT : ∀ v, T (T v) = v) (h : ∀ g v, T (ρ g v) = χ g • ρ g (T v))
    (t : ℂ) (ht : t * t = 1) (hn : T.eigenspace t ≠ ⊥) :
    Representation.IsIrreducible (signEquivariantEigenspace ρ χ T h t).toRepresentation := by
  classical
  let E := signEquivariantEigenspace ρ χ T h t
  let σ := E.toRepresentation
  change IsSimpleOrder (Subrepresentation σ)
  obtain ⟨a, ha, ha₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have : Nontrivial E.toSubmodule :=
    ⟨⟨a, ha⟩, 0, fun he ↦ ha₀ (congrArg Subtype.val he)⟩
  have : Nontrivial (Subrepresentation σ) :=
    ⟨⊥, ⊤, fun he ↦ bot_ne_top (congrArg Subrepresentation.toSubmodule he)⟩
  let P : V →ₗ[ℂ] V := (1 / 2 : ℂ) • (LinearMap.id + t • T)
  have hP (v : V) : P v = (1 / 2 : ℂ) • (v + t • T v) := rfl
  have hPE (v : V) : P v ∈ E.toSubmodule := by
    change P v ∈ T.eigenspace t
    rw [Module.End.mem_eigenspace_iff, hP, map_smul, map_add, map_smul, hT,
      smul_comm t (1 / 2 : ℂ), smul_add t, smul_smul, ht, one_smul, add_comm]
  let p := P.codRestrict E.toSubmodule hPE
  have hp (v : E.toSubmodule) : p v = v := by
    apply Subtype.ext
    have hv : T v = t • (v : V) := Module.End.mem_eigenspace_iff.mp v.2
    change P v = (v : V)
    rw [hP, hv, smul_smul, ht, one_smul]
    module
  refine ⟨fun L ↦ ?_⟩
  by_cases hL : L = ⊥
  · exact Or.inl hL
  right
  have hLb : L.toSubmodule ≠ ⊥ :=
    fun he ↦ hL (Subrepresentation.toSubmodule_injective he)
  obtain ⟨v, hv, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hLb
  let B := Submodule.span ℂ (Set.range fun g : G ↦ ρ g (v : V))
  let S : Subrepresentation ρ :=
    { toSubmodule := B
      apply_mem_toSubmodule := fun g _ hw ↦ by
        apply (show B ≤ B.comap (ρ g) from Submodule.span_le.mpr ?_) hw
        rintro _ ⟨x, rfl⟩
        apply Submodule.subset_span
        refine ⟨g * x, ?_⟩
        change ρ (g * x) (v : V) = ρ g (ρ x (v : V))
        rw [map_mul, Module.End.mul_apply] }
  have hS : S ≠ ⊥ := by
    intro he
    have hm : (v : V) ∈ S := by
      apply Submodule.subset_span
      exact ⟨1, by simp⟩
    rw [he] at hm
    change (v : V) ∈ (⊥ : Submodule ℂ V) at hm
    exact hv₀ (Subtype.ext (by simpa using hm))
  have hB : B = ⊤ :=
    congrArg Subrepresentation.toSubmodule ((eq_bot_or_eq_top S).resolve_left hS)
  have hspan : B ≤ L.toSubmodule.comap p := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    change p (ρ g (v : V)) ∈ L.toSubmodule
    rcases hχ g with hg | hg
    · let g₀ : χ.ker := ⟨g, hg⟩
      have he : p (ρ g (v : V)) = σ g₀ v := hp (σ g₀ v)
      rw [he]
      exact L.apply_mem_toSubmodule g₀ hv
    · have he : p (ρ g (v : V)) = 0 := by
        apply Subtype.ext
        change P (ρ g (v : V)) = 0
        have hv' : T (v : V) = t • (v : V) := Module.End.mem_eigenspace_iff.mp v.2
        rw [hP, h, hg, hv', map_smul, neg_one_smul, smul_neg, smul_smul, ht, one_smul,
          add_neg_cancel, smul_zero]
      rw [he]
      exact L.toSubmodule.zero_mem
  apply Subrepresentation.toSubmodule_injective
  change L.toSubmodule = ⊤
  apply top_unique
  intro w _
  have hw : (w : V) ∈ B := by rw [hB]; trivial
  have hw' : p w ∈ L.toSubmodule := hspan hw
  rwa [hp] at hw'

end Langlands.RealCoveringGroups
