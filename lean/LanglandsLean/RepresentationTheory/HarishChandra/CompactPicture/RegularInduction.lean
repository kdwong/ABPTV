import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.SectionLevi
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactFibre
import LanglandsLean.RepresentationTheory.HarishChandra.Families.CompactReduction
import LanglandsLean.RepresentationTheory.HarishChandra.Families.GenericInduction

/-! # Regular scalar values on all compact sections -/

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

include h hν hp hk

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The affine infinitesimal identities imply regularity on every constant section.

Blueprint: harish_chandra.regular_induction
-/
theorem IsCompactFamily.regular_induction [(joint τ d).IsIrreducible] (ha : Q.group.FiniteMultiplicities τ)
    (hm : ∀ f, P.group.Regular f → (∀ a k, f (e.i a * k) = f k) →
      f ∈ Algebra.adjoin ℂ (Set.range (orbitCoordinate P η)))
    (hl : let F := orbitCoordinate P η
          ∀ Y, F (e.b Y) ∈ Submodule.span ℂ
            {g | ∃ X Z, ∃ a ∈ Algebra.adjoin ℂ (Set.range F), g = F X * (F Z * a)})
    (hg : ∀ x : ℂ → V, Φ (fun t ↦ t • x t) = T (Φ x)) (ht : Function.Injective T)
    (hne : ∃ v ∈ regularSections.values ρ Φ (regularSpan T F), v ≠ 0)
    (hL : ∀ X, ∀ x ∈ regularSections ρ Φ (regularSpan T F),
      HasSectionSymbol ρ q.toLinearMap Φ T F (orbitCoordinate P η X) x
        (fun t ↦ affineSymbol η σ X (x t) + t • σ 0 X (x t))) :
    ∀ v, Φ (fun _ ↦ v) ∈ regularSpan T F := by
  have hi := regular_restriction e.i e.pull e.point
  have had := admissible_of_evaluation (L := P.group) e.i hi Q.reductive ha
    q.toLinearMap (q.isIntertwining _ _) h.separates
  let W := regularSections.values ρ Φ (regularSpan T F)
  have hz (X v) : q.toLinearMap (affineSymbol η σ X v) = 0 := by
    have he := (h.symbol_lift hν hp hk X).at_one v
    simpa only [orbitCoordinate,map_one,Module.End.one_apply,sub_self,zero_smul] using! he
  refine regularSections.constant_values P.reductive (h.compatible 0).1 had hg
    (full_of_fibre (h.compatible 0).1 Q.reductive hi q h.separates d W hne ?_ ?_)
  · intro Y v hv
    obtain ⟨w,hw,he⟩ := HasSectionSymbol.fibre (D := σ 0) hL hz
      (h.symbol_differential hν hp hk) h.separates hg ht (e.b Y) (hl Y) hv
    change q w = q (σ 0 (e.b Y) v) at he
    rw [← A.jt,h.parabolic] at he
    refine ⟨_,W.toSubmodule.sub_mem hw
      (W.toSubmodule.smul_mem (ν 0 Y + halfTrace A.r (A.t Y)) hv),?_⟩
    rw [map_sub,map_smul,he]
    change d (A.r (A.t Y)) (q v) + (ν 0 (A.r (A.t Y)) + halfTrace A.r (A.t Y)) • q v -
      (ν 0 Y + halfTrace A.r (A.t Y)) • q v = _
    rw [A.rt,add_sub_cancel_right]
  intro a ha₀ ha' v hv
  obtain ⟨x,hx,rfl⟩ := regularSections.mem_values.mp hv
  obtain ⟨y,hy⟩ := HasSectionSymbol.adjoin (D := σ 0) hL (hm a ha₀ ha') x hx
  exact ⟨_,regularSections.mem_values.mpr ⟨y,hy.regular hx,rfl⟩,hy.value⟩

end Langlands.HarishChandra.Parabolic
