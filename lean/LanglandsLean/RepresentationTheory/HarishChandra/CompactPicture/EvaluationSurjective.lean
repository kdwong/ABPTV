import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.RegularAction
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactValues
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualSeparation

/-! # Surjectivity of evaluation for a closed compact Levi -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Representation

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

section Regular

variable {H K E : Type*} [Group H] [Group K] [AddCommGroup E] [Module ℂ E]
  {G : ComplexAffineGroup K} {D : ComplexAffineGroup H} (i : H →* K)
  {τ : Representation ℂ H E} (hτ : D.IsRational τ)
  (φ : G.Coord →ₐ[ℂ] D.Coord) (hi : ∀ h a, D.point h (φ a) = G.point (i h) a)
  (hφ : Function.Surjective φ)

include hτ hi hφ in
/-- Extend the orbit map to the ambient affine group.

Blueprint: harish_chandra.evaluation_surjective
-/
theorem extend_orbit (v : E) :
    ∃ f ∈ regularFunctions G E, ∀ h, f (i h) = τ h v := by
  obtain ⟨S, hv, hS⟩ := hτ.1 v
  obtain ⟨p, hp⟩ := S.toSubmodule.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr S.toSubmodule.subtype_injective)
  let b := Module.finBasis ℂ S.toSubmodule
  choose a ha using fun j ↦ hτ.2 v ((b.coord j).comp p)
  choose u hu using fun j ↦ hφ (a j)
  let f := fun k ↦ ∑ j, G.point k (u j) • (b j).val
  refine ⟨f, ?_, fun h ↦ ?_⟩
  · have eq : f = ∑ j, (fun k ↦ G.point k (u j) • (b j).val) := by
      ext k
      simp only [f, Finset.sum_apply]
    rw [eq]
    apply Submodule.sum_mem
    intro j _
    refine ⟨⟨S.toSubmodule, hS, fun k ↦ S.toSubmodule.smul_mem _ (b j).property⟩, fun l ↦ ?_⟩
    exact ⟨u j * algebraMap ℂ G.Coord (l (b j).val), fun k ↦ by
      simp only [map_mul, AlgHom.commutes, map_smul, smul_eq_mul]
      rfl⟩
  · dsimp only [f]
    simp only [← hi, hu, ha, LinearMap.comp_apply]
    have eq := congrArg S.toSubmodule.subtype (b.sum_repr (p (τ h v)))
    rw [map_sum] at eq
    simp only [map_smul, Submodule.subtype_apply] at eq
    exact eq.trans (congrArg Subtype.val (LinearMap.congr_fun hp
      (⟨_, S.apply_mem_toSubmodule h hv⟩ : S.toSubmodule)))

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

include hτ hi hφ in
/-- Evaluation is onto for regular equivariant sections.

Blueprint: harish_chandra.evaluation_surjective
-/
theorem section_at_identity (hD : D.IsReductive) (v : E) :
    ∃ f, IsCompactSection G i τ f ∧ f 1 = v := by
  let R := regularFunctions.rightAction G E
  have hR := regularFunctions.rational_rightAction G E
  have hH := regularFunctions.rational_restriction i (regular_restriction i φ hi) hR
  let U : Subrepresentation (R.comp i) :=
    { toSubmodule :=
        { carrier := {f | ∀ h, f.val (i h) = τ h (f.val 1)}
          zero_mem' := fun h ↦ (map_zero _).symm
          add_mem' := fun {f g} hf hg h ↦
            (congrArg₂ (· + ·) (hf h) (hg h)).trans (map_add _ _ _).symm
          smul_mem' := fun c f hf h ↦
            (congrArg (c • ·) (hf h)).trans (map_smul _ _ _).symm }
      apply_mem_toSubmodule := fun h f hf k ↦ by
        change f.val (i k * i h) = τ k (f.val (1 * i h))
        change ∀ h, f.val (i h) = τ h (f.val 1) at hf
        rw [← map_mul, hf, one_mul, hf, map_mul, Module.End.mul_apply] }
  obtain ⟨p, hp⟩ := equivariant_retraction (hH.semisimple hD) U
  let q := ((LinearMap.proj 1).comp (regularFunctions G E).subtype).comp
    (U.toSubmodule.subtype.comp p.toLinearMap)
  have hq (h : H) (f : regularFunctions G E) : q (R (i h) f) = τ h (q f) := by
    change (p ((R.comp i) h f)).val.val 1 = τ h ((p f).val.val 1)
    rw [p.isIntertwining]
    change (p f).val.val (1 * i h) = _
    rw [one_mul]
    exact (p f).property h
  obtain ⟨f, hf, he⟩ := extend_orbit i hτ φ hi hφ v
  let x : regularFunctions G E := ⟨f, hf⟩
  have h1 : f 1 = v := by simpa using he 1
  have hx : x ∈ U := fun h ↦ (he h).trans (congrArg (τ h) h1.symm)
  obtain ⟨W, hw, hW⟩ := hR.1 x
  refine ⟨fun k ↦ q (R k x), ⟨?_, ⟨LinearMap.range (q.comp W.toSubmodule.subtype),
    inferInstance, fun k ↦ ⟨⟨_, W.apply_mem_toSubmodule k hw⟩, rfl⟩⟩,
    fun l ↦ hR.2 x (l.comp q)⟩, ?_⟩
  · intro h k
    rw [map_mul, Module.End.mul_apply, hq]
  · change q (R 1 x) = v
    rw [map_one, Module.End.one_apply]
    exact (congrArg (fun y : U.toSubmodule ↦ y.val.val 1) (hp ⟨x, hx⟩)).trans h1

end Regular

variable {K H g p l E : Type*} [Group K] [Group H]
  [LieRing g] [LieAlgebra ℂ g] [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l]
  [AddCommGroup E] [Module ℂ E] (P : HarishChandraPair K g) (i : H →* K)
  (j : p →ₗ⁅ℂ⁆ g) (r : p →ₗ⁅ℂ⁆ l) (ν : LieCharacter ℂ l)
  (η : Representation ℂ H E) (d : l →ₗ⁅ℂ⁆ Module.End ℂ E)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

local notation "I" => (induction r ν η d P i j)
local notation "M₀" => (joint η (action r ν d))
local notation "J" => (inclusion i j)

/-- Evaluation is onto for the normalized algebraic induction.

Blueprint: harish_chandra.evaluation_surjective
-/
theorem evaluation_surjective {M : HarishChandraPair H l} (h : IsGKModule M η d)
    (φ : P.group.Coord →ₐ[ℂ] M.group.Coord)
    (hi : ∀ k a, M.group.point k (φ a) = P.group.point (i k) a)
    (hs : ∀ A, ∃ Y Z, A = j Y + P.embedding Z)
    (ha : ∀ Y Z, j Y = P.embedding Z → ∃ A, r Y = M.embedding A ∧
      ν (r Y) + halfTrace r Y = 0 ∧ ∀ f, M.group.tangent A (φ f) = P.group.tangent Z f)
    (hc : ∀ k Y, ∃ W, j W = P.adjoint (i k) (j Y) ∧ r W = M.adjoint k (r Y) ∧
      ν (r W) + halfTrace r W = ν (r Y) + halfTrace r Y)
    (hφ : Function.Surjective φ) :
    Function.Surjective (compact_evaluation P i j r ν η d) := by
  intro v
  obtain ⟨f, hf, hv⟩ := section_at_identity i h.1 φ hi hφ M.reductive v
  obtain ⟨x, hx⟩ := compact_values P i j r ν η d h φ hi hs ha hc f hf
  exact ⟨x, by simpa only [map_one, Module.End.one_apply] using (hx 1).trans hv⟩

end Langlands.HarishChandra.Parabolic
