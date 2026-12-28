import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.SubmoduleEigenform

/-! # Evaluation from a submodule to minimal Levi coinvariants -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

open Jacquet PairInduction
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

variable {H K p l g E : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  (A : Splitting e p) (ν : LieCharacter ℂ l)
  {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ End ℂ E} [(joint τ d).IsIrreducible]
  {a : l} {ω : ℂ}

set_option quotPrecheck false
local notation "I" => (Parabolic.induction A.r ν τ d P e.i A.j)
local notation "ε" => (compact_evaluation P e.i A.j A.r ν τ d)
local notation "χ" => (ν a + halfTrace A.r (A.t a) + ω)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


/-- The normalized twist vanishes on the nonzero weight spaces of a Levi element.

Blueprint: harish_chandra.minimal_evaluation
-/
theorem Splitting.action_root (d : l →ₗ⁅ℂ⁆ End ℂ E)
    {Y : l} (h : ∃ (Z : l) (c : ℂ), c ≠ 0 ∧ ⁅Z,Y⁆ = c • Y) :
    action A.r ν d (A.t Y) = d Y := by
  obtain ⟨Z,c,hc,he⟩ := h
  have hν := lieCharacter_apply_lie ν Z Y
  rw [he,map_smul,smul_eq_mul] at hν
  have hρ := lieCharacter_apply_lie (halfTrace A.r) (A.t Z) (A.t Y)
  rw [← A.t.map_lie,he,map_smul,map_smul,smul_eq_mul] at hρ
  have h₁ := (mul_eq_zero.mp hν).resolve_left hc
  have h₂ := (mul_eq_zero.mp hρ).resolve_left hc
  simp [action,A.rt,h₁,h₂]

set_option maxHeartbeats 1600000 in
/-- A nonzero map into the induction gives an ordinary eigenform for
the minimal radical even when the grading is singular on Levi roots.

Blueprint: harish_chandra.minimal_evaluation
-/
theorem Splitting.minimal_eigenform {V : Type*} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (FreeMonoid (K ⊕ g)) V}
    (hω : ∀ x, d a x = ω • x)
    (M : Set l) (hM : ∀ Y ∈ M, ∃ (Z : l) (c : ℂ), c ≠ 0 ∧ ⁅Z,Y⁆ = c • Y)
    (hz : power (d '' M) 1 ≠ ⊤)
    (T : IntertwiningMap π (I).obj.ρ) (hn : T ≠ 0) :
    eigenforms π ((fun X ↦ FreeMonoid.of (.inr X)) '' (A.positiveDirections a ∪ e.b '' M))
      (FreeMonoid.of (.inr (e.b a))) χ ≠ ⊥ := by
  obtain ⟨x,hx⟩ : ∃ x, x ∉ power (d '' M) 1 := by
    by_contra! h
    exact hz (top_unique fun y _ ↦ h y)
  obtain ⟨f,hf,he'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  have := irreducible A.r ν τ d (fun x ↦ ⟨_,A.rt x⟩)
  have hT : T.range _ _ ≠ ⊥ := by
    intro h
    apply hn
    refine DFunLike.ext _ _ fun z ↦ ?_
    have hz : T z ∈ T.range _ _ := ⟨z,rfl⟩
    rw [h] at hz
    exact hz
  obtain ⟨_,⟨v,rfl⟩,he⟩ := evaluate_submodule P (inclusion e.i A.j)
    (joint τ (action A.r ν d)) (T.range _ _) hT x
  change ε (T v) = x at he
  refine (Submodule.ne_bot_iff _).mpr
    ⟨f.comp ((ε).toLinearMap.comp T.toLinearMap),mem_eigenforms.mpr ⟨?_,?_⟩,fun h ↦ ?_⟩
  · rintro _ ⟨Z,hZ,rfl⟩ u
    change f (ε (T (π (FreeMonoid.of (.inr Z)) u))) = 0
    rw [T.isIntertwining]
    change f (ε ((I).differential Z (T u))) = 0
    rcases hZ with ⟨Y,⟨hy,c,hc,he₀⟩,rfl⟩ | ⟨Y,hY,rfl⟩
    · have hz := contracting_action A.r ν d (-(A.t a)) Y hy
        (neg_neg_of_pos hc) (by rw [neg_lie,he₀,Complex.ofReal_neg,neg_smul])
      rw [compact_evaluation_lie,hz,LinearMap.zero_apply,map_zero]
    · rw [← A.jt Y,compact_evaluation_lie,A.action_root ν d (hM Y hY)]
      have hm : f (d Y (ε (T u))) ∈ (power (d '' M) 1).map f :=
        ⟨_,apply_mem (Set.mem_image_of_mem d hY)
          (show ε (T u) ∈ power (d '' M) 0 from Submodule.mem_top),rfl⟩
      rwa [he', Submodule.mem_bot] at hm
  · intro u
    change f (ε (T (π (FreeMonoid.of (.inr (e.b a))) u))) = χ • f (ε (T u))
    rw [T.isIntertwining]
    change f (ε ((I).differential (e.b a) (T u))) = _
    rw [← A.jt,compact_evaluation_lie]
    change f (d (A.r (A.t a)) (ε (T u)) + (ν (A.r (A.t a)) +
      halfTrace A.r (A.t a)) • ε (T u)) = _
    rw [A.rt,hω,add_smul (ν a + _),add_comm,map_add,map_smul,map_smul]
  · have hz : f (ε (T v)) = 0 := LinearMap.congr_fun h v
    exact hf (he ▸ hz)

end Langlands.HarishChandra.Parabolic
