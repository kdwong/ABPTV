import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.SimpleParameter
import TauCeti.Algebra.Lie.UniversalEnveloping.Basic

/-! # The centre of a derived algebra on an irreducible admissible pair module -/

noncomputable section

open Langlands.RealCoveringGroups Module UniversalEnvelopingAlgebra

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {s V : Type*} [LieRing s] [LieAlgebra ℂ s] [AddCommGroup V] [Module ℂ V]

/-- Covariance on arbitrary products of Lie algebra elements.

Blueprint: harish_chandra.derived_centre
-/
theorem enveloping_conjugation (d : s →ₗ⁅ℂ⁆ End ℂ V) (T : End ℂ V) (a : s →ₗ⁅ℂ⁆ s)
    (h : ∀ X v, T (d X v) = d (a X) (T v)) (A : UniversalEnvelopingAlgebra ℂ s →ₐ[ℂ]
      UniversalEnvelopingAlgebra ℂ s) (hA : ∀ X, A (ι ℂ X) = ι ℂ (a X))
    (z : UniversalEnvelopingAlgebra ℂ s) (v : V) :
    T (lift ℂ d z v) = lift ℂ d (A z) (T v) := by
  induction z using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing v with
  | ι X => rw [hA,lift_ι_apply,lift_ι_apply,h]
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | add x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
  | mul x y hx hy => rw [map_mul,map_mul,map_mul,End.mul_apply,End.mul_apply,hx,hy]

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- The compact invariance condition concerns only the adjoint action on the centre.

Blueprint: harish_chandra.derived_centre
-/
theorem derived_centre (j : s →ₗ⁅ℂ⁆ g)
    (hj : ∀ X : g, ∃ Y : s, ∀ Z, ⁅X - j Y,j Z⁆ = 0)
    (hk : ∀ k, ∃ a : s →ₗ⁅ℂ⁆ s, (∀ X, P.adjoint k (j X) = j (a X)) ∧
      ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ s),
        UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp a) z.val = z.val)
    (h : IsGKModule P ρ σ) (ha : P.group.FiniteMultiplicities ρ) [(joint ρ σ).IsIrreducible]
    (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ s)) :
    ∃ c : ℂ, ∀ v, lift ℂ (σ.comp j) z.val v = c • v := by
  let D := lift ℂ (σ.comp j)
  have hK (k v) : D z.val (ρ k v) = ρ k (D z.val v) := by
    obtain ⟨a,hk',hz⟩ := hk k
    have he := enveloping_conjugation (σ.comp j) (ρ k) a
      (fun X v ↦ (h.2.1 k (j X) v).trans (by rw [hk']; rfl))
      (lift ℂ ((ι ℂ).comp a)) (fun X ↦ lift_ι_apply _ _ _) z.val v
    rw [hz] at he
    exact he.symm
  have hL (X v) : D z.val (σ X v) = σ X (D z.val v) := by
    obtain ⟨Y,hY⟩ := hj X
    have hc (Z w) : σ (X-j Y) ((σ.comp j) Z w) = (σ.comp j) Z (σ (X-j Y) w) := by
      have he := congrArg σ (hY Z)
      rw [map_zero,σ.map_lie,LieRing.of_associative_ring_bracket,sub_eq_zero] at he
      exact LinearMap.congr_fun he w
    have hh := enveloping_conjugation (σ.comp j) (σ (X-j Y)) (LieHom.id)
      hc (AlgHom.id ℂ _) (fun _ ↦ rfl) z.val v
    have hY' : σ (j Y) * D z.val = D z.val * σ (j Y) := by
      simpa only [D,map_mul,lift_ι_apply,LieHom.comp_apply] using
        congrArg D ((Subalgebra.mem_center_iff.mp z.property) (ι ℂ Y))
    change σ (X-j Y) (D z.val v) = D z.val (σ (X-j Y) v) at hh
    rw [map_sub,LinearMap.sub_apply,LinearMap.sub_apply,map_sub,
      show σ (j Y) (D z.val v) = D z.val (σ (j Y) v) from LinearMap.congr_fun hY' v,
      sub_left_inj] at hh
    exact hh.symm
  exact scalar_endomorphism P.reductive h.1 ha (mkHom (D z.val) hK hL)

end Langlands.HarishChandra
