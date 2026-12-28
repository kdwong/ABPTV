import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.RegularInduction
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.SectionRelations

/-! # Scalar identities in the Iwasawa decomposition -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p l g E V : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {τ : Representation ℂ H E}
  (P : HarishChandraPair K g) (η : Module.Dual ℂ g)
  (σ : ℂ → g →ₗ⁅ℂ⁆ Module.End ℂ V)

variable {P σ η} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {A : Splitting e p} {ν : ℂ → LieCharacter ℂ l} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  {q : IntertwiningMap (ρ.comp e.i) τ}
  (h : IsCompactFamily P A.j A.r ν (fun _ ↦ d) σ q)
  (hν : ∀ Y, ∃ a : Module.Dual ℂ ℂ, ∀ z, ν z Y - ν 0 Y = a z)
  (hp : ∀ Y, η (A.j Y) = ν 1 (A.r Y) - ν 0 (A.r Y)) (hk : ∀ Z, η (P.embedding Z) = 0)

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
  {Φ : (ℂ → V) →ₗ[ℂ] M} {T : Module.End ℂ M} {F : Submodule ℂ M}

include h hk

set_option maxHeartbeats 750000 in
/-- Translating the rescaled infinitesimal action separates the orbit coordinate.

Blueprint: harish_chandra.iwasawa_symbol
-/
theorem IsCompactFamily.translated_section (X : g) (k : K)
    {Y : g} {Z : P.group.Lie} (he : P.adjoint k X = Y + P.embedding Z)
    (c : ℂ) (x : ℂ → V) :
    let w := sectionTranslate ρ k x
    sectionTranslate ρ k (fun t ↦ affineSymbol η σ X (x t) + t • σ 0 X (x t)) =
      orbitCoordinate P η X k • w +
      ((fun t ↦ affineSymbol η σ Y (w t)) + (fun t ↦ t • (σ 0 Y - c • 1) (w t)) +
        (fun t ↦ t • (c • w t + σ 0 (P.embedding Z) (w t)))) := by
  have hd : σ 1 (P.embedding Z) = σ 0 (P.embedding Z) :=
    P.group.differential_unique ((h.compatible 1).2.2 Z) ((h.compatible 0).2.2 Z)
  funext t
  change ρ k (σ 1 X (x t) - σ 0 X (x t) - η X • x t + t • σ 0 X (x t)) =
    (η (P.adjoint k X) - η X) • ρ k (x t) +
      ((σ 1 Y (ρ k (x t)) - σ 0 Y (ρ k (x t)) - η Y • ρ k (x t)) +
      t • (σ 0 Y (ρ k (x t)) - c • ρ k (x t)) +
      t • (c • ρ k (x t) + σ 0 (P.embedding Z) (ρ k (x t))))
  rw [map_add,map_sub,map_sub,map_smul,map_smul,(h.compatible 1).2.1,(h.compatible 0).2.1,
    he,map_add (σ 1),map_add (σ 0),map_add η,hk,add_zero,hd]
  simp only [LinearMap.add_apply,smul_sub,smul_add,sub_smul]
  abel

include hp hν

set_option maxHeartbeats 950000 in
/-- First order identities in the noncompact directions imply the symbol identities
on all translates of all regular sections.

Blueprint: harish_chandra.iwasawa_symbol
-/
theorem IsCompactFamily.iwasawa_symbol
    (hg : ∀ x : ℂ → V, Φ (fun t ↦ t • x t) = T (Φ x))
    (hs : ∀ X : g, ∃ (Y : g) (Z : P.group.Lie) (c : ℂ), X = Y + P.embedding Z ∧
      ∀ v, Φ (fun _ ↦ affineSymbol η σ Y v) +
        T (Φ (fun _ ↦ (σ 0 Y - c • 1) v)) ∈ (regularSpan T F).map T)
    (X : g) (x : ℂ → V) (hx : x ∈ regularSections ρ Φ (regularSpan T F)) :
    HasSectionSymbol ρ q.toLinearMap Φ T F (orbitCoordinate P η X) x
      (fun t ↦ affineSymbol η σ X (x t) + t • σ 0 X (x t)) := by
  refine ⟨(polynomialVectors V).add_mem (polynomialVectors.post _ hx.1)
    (polynomialVectors.parameter (polynomialVectors.post _ hx.1)),fun k ↦ ?_,fun k ↦ ?_⟩
  · simp only [zero_smul,add_zero]
    exact (h.symbol_lift hν hp hk X).value k (x 0)
  obtain ⟨Y,Z,c,he,hy⟩ := hs (P.adjoint k X)
  let w := sectionTranslate ρ k x
  have hw : w ∈ regularSections ρ Φ (regularSpan T F) := regularSections.translate hx k
  have hw₁ : Φ w ∈ regularSpan T F := hx.2 k
  have hw₂ := regularSections.compact_differential (h.compatible 0) hw Z
  have hu := regularSections.relation hg (affineSymbol η σ Y) (σ 0 Y - c • 1) hy hw.1
  have he' : sectionTranslate ρ k (fun t ↦ affineSymbol η σ X (x t) + t • σ 0 X (x t)) =
      orbitCoordinate P η X k • w +
      ((fun t ↦ affineSymbol η σ Y (w t)) + (fun t ↦ t • (σ 0 Y - c • 1) (w t)) +
        (fun t ↦ t • (c • w t + σ 0 (P.embedding Z) (w t)))) :=
    h.translated_section hk X k he c x
  rw [he',map_add,map_smul,show sectionTranslate ρ k x = w from rfl,add_sub_cancel_left,
    map_add,map_add,hg (fun t ↦ (σ 0 Y - c • 1) (w t)),
    hg (fun t ↦ c • w t + σ 0 (P.embedding Z) (w t))]
  apply Submodule.add_mem _ hu
  apply Submodule.mem_map_of_mem
  change Φ (c • w + (fun t ↦ σ 0 (P.embedding Z) (w t))) ∈ regularSpan T F
  rw [map_add,map_smul]
  exact Submodule.add_mem _ (Submodule.smul_mem _ c hw₁) hw₂

end Langlands.HarishChandra.Parabolic
