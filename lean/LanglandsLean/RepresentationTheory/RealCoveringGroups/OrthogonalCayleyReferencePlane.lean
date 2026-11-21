import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCayleyExteriorPower
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationLevelRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactPlaneSpectrum
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAHighestWeightPairing

/-! # An exterior realization from a single reference plane -/

noncomputable section

open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

variable {J U X : Type*} [Fintype J] [DecidableEq J] [LinearOrder J]
  [Fintype U] [DecidableEq U] [AddCommGroup X] [Module ℂ X] [Module ℝ X]
  [IsScalarTower ℝ ℂ X]

local notation "K" => Matrix.specialOrthogonalGroup J ℝ
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₛ" => 𝓘(ℝ, ↥S)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- A bound of one on a reference plane gives a compact embedding in
one exterior power, of degree at most half the coordinate dimension.
A bound of zero on the reference plane makes the action trivial.

Blueprint: unitary_shimura.orthogonal_exterior_weights
-/
theorem exists_specialOrthogonalCayleyIntertwiner_to_exteriorPower_of_reference_bound
    (e : (Fin 2 ⊕ U) ≃ J)
    (hX : Module.Finite ℂ X) (ρ : Representation ℂ ↥K X) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := Iₛ) hX ρ) (q : ℤ) (hq : q ≤ 1)
    (hl : ∀ z, (imaginaryFiniteRepresentationDifferential hX ρ hρ
      (rootCompactGenerator (I := Iₛ) (typeACompactPlaneRotation e)
        (typeACompactPlaneRotation_zero e))).HasEigenvalue z → ‖z‖ ≤ (q : ℝ)) :
    let Q : K →* Matrix J J ℂ :=
      (algebraMap ℝ ℂ).mapMatrix.toMonoidHom.comp (Matrix.specialOrthogonalGroup J ℝ).subtype
    ∃ r ≤ Fintype.card J / 2, ∃ f : ρ.IntertwiningMap (matrixExteriorPowerRepresentation Q r),
      Function.Injective f ∧ (q = 0 → r = 0 ∧ ρ = 1) := by
  classical
  intro Q
  let : Nonempty J := ⟨e (.inl 0)⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := J))
  let f : Fin (n + 1) ≃ J := (Fintype.equivFinOfCardEq hn).symm
  obtain ⟨opp, ho, p, h, F, b, _, _, hh, hinj, hpos, hsurj, _, hF, hb, heig⟩ :=
    exists_typeA_consecutivePairing_height_comparison (n := n)
  let op := f ∘ opp ∘ f.symm
  let p' := p.trans f.toEmbedding
  let h' := h ∘ f.symm
  have ho' : Function.Involutive op := by
    intro x
    simp only [op, Function.comp_apply, Equiv.symm_apply_apply, ho _, Equiv.apply_symm_apply]
  obtain ⟨G, c, hG, _, hGc⟩ := exists_orthogonalPairedPlanes_reindex f opp ho p F hF b hb heig
  have hh' (x : J) : h' (op x) = -h' x := by
    simp only [h', op, Function.comp_apply, Equiv.symm_apply_apply, hh]
  have hpos' (i : Fin ((n + 1) / 2)) : 0 < h' (p' i) := by
    change 0 < h (f.symm (f (p i)))
    rw [Equiv.symm_apply_apply]
    exact hpos i
  have hsurj' (x : J) (hx : 0 < h' x) : ∃ i, p' i = x := by
    obtain ⟨i, hi⟩ := hsurj (f.symm x) hx
    exact ⟨i, (congrArg f hi).trans (f.apply_symm_apply x)⟩
  have hne (i : Fin ((n + 1) / 2)) : op (p' i) ≠ p' i := by
    intro hi
    have hn := hh' (p' i)
    rw [hi] at hn
    linarith [hpos' i]
  choose E hE₀ hE₁ using fun i ↦ exists_typeA_planeIndexEquiv (op (p' i)) (p' i) (hne i)
  have hbound (i : Fin ((n + 1) / 2)) : ∀ z,
      (imaginaryFiniteRepresentationDifferential hX ρ hρ
        (rootCompactGenerator (I := Iₛ) (typeACompactPlaneRotation (E i))
          (typeACompactPlaneRotation_zero (E i)))).HasEigenvalue z → ‖z‖ ≤ (q : ℝ) := by
    obtain ⟨g, u, hu, hg⟩ := exists_typeACompactPlaneRotation_conjugate e (E i)
    exact rotationSpectralNormBound_of_conjugate_time_sign hX ρ hρ
      (typeACompactPlaneRotation e) (typeACompactPlaneRotation (E i))
      (contMDiff_typeACompactPlaneRotation_cayley e) (contMDiff_typeACompactPlaneRotation_cayley (E i))
      (typeACompactPlaneRotation_zero e) (typeACompactPlaneRotation_zero (E i))
      g u hu hg (q : ℝ) hl
  obtain ⟨r, hr, j, hj, hz⟩ :=
    exists_specialOrthogonalCayleyIntertwiner_to_exteriorPower_of_bound ho' p' h' hh'
      (hinj.comp f.symm.injective) hpos' hsurj' E hE₀ hE₁ G hG c hGc hX ρ hρ q hq hbound
  refine ⟨r, ?_, j, hj, hz⟩
  simpa only [Fintype.card_fin, hn] using hr

end Langlands.RealCoveringGroups
