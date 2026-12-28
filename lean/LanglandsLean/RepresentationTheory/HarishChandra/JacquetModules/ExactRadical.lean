import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.NormalizeRelative
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.OppositeAction

/-! # The radical equation on all sections at the inducing weight -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra

/-- A commutator with nonzero degree removes the restriction on the argument.

Blueprint: harish_chandra.exact_radical
-/
theorem Jacquet.exact_radical {V : Type*} [AddCommGroup V] [Module ℂ V]
    (U : Submodule ℂ V) (A X : Module.End ℂ V) (f : Module.Dual ℂ V)
    (χ t : ℂ) (ht : t ≠ 0) (hc : ∀ v, A (X v) - X (A v) = t • X v)
    (ha : ∀ v, A v - χ • v ∈ U) (hx : ∀ v, X v ∈ U)
    (hf : ∀ v ∈ U, f (A v) = χ • f v) (hu : ∀ v ∈ U, f (X v) = 0) :
    ∀ v, f (X v) = 0 := by
  intro v
  have he := hu _ (ha v)
  rw [map_sub,map_smul,map_sub,map_smul,sub_eq_zero] at he
  have h := congrArg f (hc v)
  rw [map_sub,map_smul,hf _ (hx v),he,sub_self] at h
  exact (smul_eq_zero.mp h.symm).resolve_left ht

namespace Parabolic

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

open Jacquet

variable {J : Set l} (hJ : ∀ Y ∈ J, ∃ (Z : l) (c : ℂ), c ≠ 0 ∧ ⁅Z,Y⁆ = c • Y)
  {a : l} {u : Type*} [LieRing u] [LieAlgebra ℂ u] {i : u →ₗ⁅ℂ⁆ g}
  (hi : Submodule.span ℂ (Set.range i) =
    Submodule.span ℂ (A.positiveDirections a ∪ e.b '' J))
  {p' : Type*} [LieRing p'] [LieAlgebra ℂ p'] {B : Splitting e p'} (ho : Opposite A B a)

include hi ho in
/-- Every radical element acts through the minimal nilpotent algebra.

Blueprint: harish_chandra.exact_radical
-/
theorem Opposite.radical_in_minimal (W : p) (hW : W ∈ A.r.ker) : ∃ X, i X = A.j W := by
  have hle : Submodule.span ℂ (Set.range i) ≤ LinearMap.range i.toLinearMap :=
    Submodule.span_le.mpr fun _ hx ↦ hx
  have h : LinearMap.ker A.r.toLinearMap ≤
      (LinearMap.range i.toLinearMap).comap A.j.toLinearMap := by
    refine ho.positive.trans (Submodule.span_le.mpr fun Y hY ↦ ?_)
    exact hle (hi.ge (Submodule.subset_span (Or.inl (Set.mem_image_of_mem A.j hY))))
  exact h hW

include hi hp hJ in
/-- The affine character slope vanishes on the whole minimal algebra.

Blueprint: harish_chandra.exact_radical
-/
theorem Splitting.minimal_slope (Y : u) : η (i Y) = 0 := by
  have h : Submodule.span ℂ (Set.range i) ≤ LinearMap.ker η := by
    rw [hi]
    apply Submodule.span_le.mpr
    rintro _ (⟨X,⟨hx,_⟩,rfl⟩ | ⟨X,hX,rfl⟩)
    · change η (A.j X) = 0
      rw [hp,hx,map_zero,map_zero,sub_self]
    obtain ⟨Z,t,ht,he⟩ := hJ X hX
    have hh (z : ℂ) : ν z X = 0 := by
      have h := lieCharacter_apply_lie (ν z) Z X
      rw [he,map_smul,smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_left ht
    change η (e.b X) = 0
    rw [← A.jt,hp,A.rt,hh,hh,sub_self]
  exact h (Submodule.subset_span (Set.mem_range_self _))

variable {ω : ℂ} (hω : ∀ x, d a x = ω • x)

include h hω

/-- The scalar on the evaluation quotient includes the half trace.

Blueprint: harish_chandra.exact_radical
-/
theorem IsCompactFamily.evaluation_weight (z : ℂ) (v : V) :
    q (σ z (e.b a) v) = (ν z a + halfTrace A.r (A.t a) + ω) • q v := by
  rw [← A.jt,h.parabolic]
  change d (A.r (A.t a)) (q v) + (ν z (A.r (A.t a)) + halfTrace A.r (A.t a)) • q v = _
  rw [A.rt,hω,add_comm (ν z a + halfTrace A.r (A.t a)) ω,add_smul ω]

include hi ho in
set_option maxHeartbeats 1050000 in
/-- At the inducing weight the full radical equation is automatic.

Blueprint: harish_chandra.exact_radical
-/
theorem IsCompactFamily.exact_radical (z : ℂ) (f : Module.Dual ℂ V)
    (hf : ∀ v, q v = 0 → f (σ z (e.b a) v) = (ν z a + halfTrace A.r (A.t a) + ω) • f v)
    (hu : ∀ Y v, q v = 0 → f (σ z (i Y) v) = 0) :
    ∀ W ∈ A.r.ker, ∀ v, f (σ z (A.j W) v) = 0 := by
  intro W hW v
  let F := f.comp ((LinearMap.applyₗ v).comp ((σ z).comp A.j).toLinearMap)
  have hle : LinearMap.ker A.r.toLinearMap ≤ LinearMap.ker F := by
    refine ho.positive.trans (Submodule.span_le.mpr ?_)
    rintro Y ⟨hy,c,hc,he⟩
    have hY : Y ∈ A.r.ker := LieHom.mem_ker.mpr hy
    obtain ⟨X,hX⟩ := ho.radical_in_minimal hi Y hY
    change f (σ z (A.j Y) v) = 0
    refine Jacquet.exact_radical (LinearMap.ker q.toLinearMap) (σ z (e.b a)) (σ z (A.j Y)) f
      (ν z a + halfTrace A.r (A.t a) + ω) (c : ℂ) (Complex.ofReal_ne_zero.mpr hc.ne') ?_ ?_ ?_ hf ?_ v
    · intro w
      have hh := congrArg (σ z) (show ⁅e.b a,A.j Y⁆ = (c : ℂ) • A.j Y from by
        rw [← A.jt,← A.j.map_lie,he,map_smul])
      rw [(σ z).map_lie,LieRing.of_associative_ring_bracket,map_smul] at hh
      exact LinearMap.congr_fun hh w
    · intro w
      change q (σ z (e.b a) w - (ν z a + halfTrace A.r (A.t a) + ω) • w) = 0
      rw [map_sub,map_smul,h.evaluation_weight hω,sub_self]
    · intro w
      change q (σ z (A.j Y) w) = 0
      rw [h.parabolic]
      exact ho.symm.radical_zero (ν z) d ⟨Y,hY⟩ _
    · rw [← hX]
      exact hu X
  exact hle hW

end Parabolic

end Langlands.HarishChandra
