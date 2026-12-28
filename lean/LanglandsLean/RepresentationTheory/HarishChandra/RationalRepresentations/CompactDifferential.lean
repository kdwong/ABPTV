import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.RationalRestriction

/-! # Differentiation of rational representations and compact covariance -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra

variable {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  {G : ComplexAffineGroup K} {ρ : Representation ℂ K V} (h : G.IsRational ρ)

private theorem deriv_spec (Y : G.Lie) :
    G.HasDifferential ρ Y (h.existsUnique_differential Y).choose :=
  (h.existsUnique_differential Y).choose_spec.1

/-- Differentiation at the identity, as a linear map of the tangent variable.

Blueprint: harish_chandra.compact_differential
-/
def compactDifferential : G.Lie →ₗ[ℂ] Module.End ℂ V where
  toFun Y := (h.existsUnique_differential Y).choose
  map_add' Y Z := by
    apply G.differential_unique (deriv_spec h (Y+Z))
    intro v l
    obtain ⟨a, ha, he⟩ := deriv_spec h Y v l
    obtain ⟨b, hb, hf⟩ := deriv_spec h Z v l
    have : b = a := G.separates fun k ↦ (hb k).trans (ha k).symm
    subst b
    refine ⟨a, ha, ?_⟩
    rw [LinearMap.add_apply, map_add, ← he, ← hf]
    exact map_add (Coalgebra.counit (R := ℂ)) (Y.val a) (Z.val a)
  map_smul' c Y := by
    apply G.differential_unique (deriv_spec h (c • Y))
    intro v l
    obtain ⟨a, ha, he⟩ := deriv_spec h Y v l
    refine ⟨a, ha, ?_⟩
    rw [RingHom.id_apply, LinearMap.smul_apply, map_smul, ← he]
    exact map_smul (Coalgebra.counit (R := ℂ)) c (Y.val a)

/-- The differential recovers the tangent of every coefficient.

Blueprint: harish_chandra.compact_differential
-/
theorem compactDifferential_spec (Y : G.Lie) :
    G.HasDifferential ρ Y (compactDifferential h Y) := deriv_spec h Y

/-- Conjugating a tangent vector conjugates the differential.

Blueprint: harish_chandra.compact_differential
-/
theorem compactDifferential_conjugate (k : K) (Y Z : G.Lie)
    (hc : G.IsConjugateTangent k Y Z) (v : V) :
    compactDifferential h Z (ρ k v) = ρ k (compactDifferential h Y v) := by
  apply sub_eq_zero.mp
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun l ↦ ?_
  obtain ⟨a, ha, he⟩ := compactDifferential_spec h Z (ρ k v) l
  obtain ⟨b, hb, hf⟩ := hc a
  obtain ⟨c, hc', ht⟩ := compactDifferential_spec h Y v (l.comp (ρ k))
  have hbc : b = c := G.separates fun x ↦ by
    rw [hb, ha, hc', LinearMap.comp_apply, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right,
      map_mul, Module.End.mul_apply]
  rw [map_sub, sub_eq_zero, ← he, ← hf, hbc]
  exact ht

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {P : HarishChandraPair K g}

/-- Differentiate compact covariance before verifying the full Lie bracket.

Blueprint: harish_chandra.compact_differential
-/
theorem differentiate_covariance (hr : P.group.IsRational ρ)
    (L : g →ₗ[ℂ] Module.End ℂ V)
    (hc : ∀ k A v, ρ k (L A v) = L (P.adjoint k A) (ρ k v))
    (Y : P.group.Lie) (A : g) (v : V) :
    compactDifferential hr Y (L A v) = L ⁅P.embedding Y,A⁆ v + L A (compactDifferential hr Y v) := by
  apply sub_eq_zero.mp
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun l ↦ ?_
  let B : g →ₗ[ℂ] Module.Dual ℂ V := ((LinearMap.llcomp ℂ V V ℂ) l).comp L
  obtain ⟨a, ha, he⟩ := ComplexAffineGroup.bilinear_differential P.rational
    (P.differential Y) (compactDifferential_spec hr Y) B A v
  obtain ⟨b, hb, ht⟩ := compactDifferential_spec hr Y (L A v) l
  have hba : b = a := P.group.separates fun k ↦ by rw [hb, ha, hc]; rfl
  rw [map_sub, sub_eq_zero, map_add, ← ht, hba]
  exact he

end Langlands.HarishChandra
