import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.AmbientLongForm
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.ReflectionCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.OriginalMultiplicityPairing
import LanglandsLean.RepresentationTheory.RealCoveringGroups.WeylOperatorPositivity

/-! # The reflection obstruction in Lemma 14.8

On the finite multiplicity space the sum over the Weyl group gives a positive
invariant form. Reversing the expression for the longest element shows that
the long operator is self-adjoint for this form at every dominant parameter
satisfying opposition. No inverse of a simple operator occurs.
-/

noncomputable section

open RootPairing TauCeti Matrix Module
open scoped TensorProduct ComplexOrder

namespace Langlands.RealCoveringGroups

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

private theorem exists_invariant_multiplicity_pairing {W : Type*} [Group W] [Finite W]
    (σ : Representation ℂ W M) (c : InnerProductSpace.Core ℂ M) :
    ∃ d : InnerProductSpace.Core ℂ M, ∀ w x y, d.inner (σ w x) (σ w y) = d.inner x y := by
  classical
  let := Fintype.ofFinite W
  let e := Pi.basisFun ℂ W
  let Φ : M →ₗ[ℂ] ((W → ℂ) →ₗ[ℂ] M) :=
    (e.constr ℂ).toLinearMap.comp (LinearMap.pi fun w ↦ σ w)
  have hΦ (x : M) (w : W) : Φ x (e w) = σ w x := by simp [Φ]
  obtain ⟨d, hd⟩ := exists_multiplicity_pairing_of_original_compact_pairing c e Φ (by
    intro x y h
    simpa only [hΦ, map_one, Module.End.one_apply] using DFunLike.congr_fun h (e 1))
  refine ⟨d, fun w x y ↦ ?_⟩
  simp only [hd, hΦ]
  exact Fintype.sum_equiv (Equiv.mulRight w) _ _ (fun g ↦ by simp [map_mul])

private theorem nonnegative_of_symmetric_for_other_pairing [FiniteDimensional ℂ M]
    (c d : InnerProductSpace.Core ℂ M) (T : Module.End ℂ M)
    (hs : ∀ x y, d.inner (T x) y = d.inner x (T y))
    (hp : ∀ x, 0 ≤ c.inner x (T x)) : ∀ x, 0 ≤ d.inner x (T x) := by
  have hev (a : ℝ) (ha : T.HasEigenvalue (a : ℂ)) : 0 ≤ a := by
    let : NormedAddCommGroup M := c.toNormedAddCommGroup
    let : InnerProductSpace ℂ M := InnerProductSpace.ofCore c.toCore
    obtain ⟨v, hv, hn⟩ := ha.exists_hasEigenvector
    by_contra! h
    exact hn (eq_zero_of_negative_eigenvector T
      (fun x ↦ (Complex.nonneg_iff.mp (hp x)).1) a h v (Module.End.mem_eigenspace_iff.mp hv))
  let : NormedAddCommGroup M := d.toNormedAddCommGroup
  let : InnerProductSpace ℂ M := InnerProductSpace.ofCore d.toCore
  exact (isPositive_of_nonnegative_eigenvalues T hs hev).inner_nonneg_right

private theorem symmetric_normalized_factor {W : Type*} [Group W]
    (σ : Representation ℂ W M) (d : InnerProductSpace.Core ℂ M)
    (hd : ∀ w x y, d.inner (σ w x) (σ w y) = d.inner x y)
    (s : W) (hs : s⁻¹ = s) (a : ℝ) (x y : M) :
    let R := normalizedWeylFactor (σ s) (a : ℂ)
    d.inner (R x) y = d.inner x (R y) := by
  let : NormedAddCommGroup M := d.toNormedAddCommGroup
  let : InnerProductSpace ℂ M := InnerProductSpace.ofCore d.toCore
  have h : inner ℂ (σ s x) y = inner ℂ x (σ s y) := by
    have he := hd s x (σ s y)
    have hss : s * s = 1 := by simpa only [hs] using inv_mul_cancel s
    rw [← Module.End.mul_apply, ← map_mul, hss, map_one, Module.End.one_apply] at he
    exact he
  intro R
  change inner ℂ (R x) y = inner ℂ x (R y)
  simp only [R, normalizedWeylFactor, LinearMap.smul_apply, LinearMap.add_apply,
    Module.End.one_apply, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, h]
  simp

variable {ι X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y) (b : P.Base)

/-- Reversal carries the coroot index at each position to the negative of its
image under the full product. -/
private theorem reverse_coroot_indices (l : List b.support) :
    let := P.indexNeg
    reducedWeylFactors P b l.reverse = (reducedWeylFactors P b l).reverse.map
      (fun f ↦ (f.1, P.weylGroupToPerm (wordProd P b l) (-f.2))) := by
  let := P.indexNeg
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.reverse_cons, reducedWeylFactors_append, ih, List.map_map,
      reducedWeylFactors, List.map_append, List.map_cons, List.map_nil, wordProd_cons,
      wordProd_nil, mul_one, inv_one, map_one, Equiv.Perm.one_apply,
      RootPairing.weylGroup.ofIdx_inv_eq, Function.comp_def, map_mul, Equiv.Perm.mul_apply]
    simp

variable [FiniteDimensional ℂ M] [Fintype ι] [P.IsRootSystem] [P.IsCrystallographic]
  [P.IsReduced] [P.flip.IsReduced]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1250000 in
/-- A dominant parameter with a simple coroot value exceeding one cannot
give a nonnegative long multiplicity form. The initial positive pairing
is arbitrary. -/
theorem reflection_multiplicity_fpp_obstruction
    (σ : Representation ℂ P.weylGroup M)
    (e : (ℂ ⊗[ℝ] X) ≃ₗ[ℂ] M)
    (h12_5 : ∀ w v,
      e ((P.weylGroupRootRep w).baseChange ℂ v) = σ w (e v))
    (c : InnerProductSpace.Core ℂ M)
    (w₀ : P.weylGroup)
    (hw₀ : ∀ i, b.IsPos i → ¬ b.IsPos (P.weylGroupToPerm w₀ i))
    (Q : b.support → ℂ → Module.End ℂ M)
    (h13_7_19 : ∀ i (z : ℝ), 0 ≤ z →
      Q i (z : ℂ) = normalizedWeylFactor (σ (RootPairing.weylGroup.ofIdx P i)) (z : ℂ))
    (T : X → Module.End ℂ M)
    (h13_12 : ∀ (uL lL : List b.support),
      wordProd P b uL * wordProd P b lL = w₀ →
      uL.length = (inversions P b (wordProd P b uL)).ncard →
      lL.length = (inversions P b (wordProd P b lL)).ncard →
      uL.length + lL.length = (inversions P b w₀).ncard →
      ∀ q, (∀ i : b.support, 0 ≤ P.toLinearMap q (P.coroot i)) →
      T q =
        ((reducedWeylFactors P b uL).map (fun f ↦
          Q f.1 ((P.toLinearMap q (P.coroot
            (P.weylGroupToPerm (wordProd P b lL)⁻¹ f.2)) : ℝ) : ℂ))).prod *
        ((reducedWeylFactors P b lL).map (fun f ↦
          Q f.1 ((P.toLinearMap q (P.coroot f.2) : ℝ) : ℂ))).prod)
    (ν : X) (hdom : ∀ i : b.support, 0 ≤ P.toLinearMap ν (P.coroot i))
    (hopp : w₀ • ν = -ν) (hbad : ∃ i : b.support, 1 < P.toLinearMap ν (P.coroot i)) :
    ¬ ∀ v, 0 ≤ c.inner v (T ν v) := by
  classical
  let : Finite P.weylGroup := RootPairing.finite_weylGroup P
  obtain ⟨d, hd⟩ := exists_invariant_multiplicity_pairing σ c
  obtain ⟨l, hl, hlen⟩ := exists_word_length_eq_inversion_count P b w₀
  have hinv : w₀⁻¹ = w₀ := inv_eq_of_mul_eq_one_right
    (longest_levi_square_eq_one P b 0 (by simp) w₀ (by simp [MulAction.mem_stabilizer_iff])
      (fun i hi ↦ iff_of_true (hw₀ i hi) (by simp)))
  have hsym (q : X) (hq : ∀ i : b.support, 0 ≤ P.toLinearMap q (P.coroot i))
      (hop : w₀ • q = -q) (x y : M) : d.inner (T q x) y = d.inner x (T q y) := by
    let := P.indexNeg
    let R : b.support × ι → Module.End ℂ M :=
      fun f ↦ Q f.1 (P.toLinearMap q (P.coroot f.2) : ℂ)
    have factor (u : List b.support) (hu : wordProd P b u = w₀) (hu' : u.length = l.length) :
        T q = ((reducedWeylFactors P b u).map R).prod := by
      have h := h13_12 u [] (by simpa using hu) (by rw [hu, hu', hlen]) (by simp)
        (by simp [hu', hlen]) q hq
      simpa [reducedWeylFactors, R] using h
    have harg (j : ι) : P.toLinearMap q (P.coroot (P.weylGroupToPerm w₀ (-j))) =
        P.toLinearMap q (P.coroot j) := by
      have h := P.coroot'_weylGroupToPerm_smul w₀ (-j) q
      change P.toLinearMap (w₀ • q) (P.coroot (P.weylGroupToPerm w₀ (-j))) =
        P.toLinearMap q (P.coroot (-j)) at h
      rw [hop, map_neg, LinearMap.neg_apply, show P.coroot (-j) = -P.coroot j from
        (P.coroot_reflectionPerm _ _).trans (P.coreflection_apply_self _), map_neg] at h
      exact neg_injective h
    have hrev : T q = (((reducedWeylFactors P b l).map R).reverse).prod := by
      rw [factor l.reverse (by rw [wordProd_reverse, hl, hinv]) List.length_reverse,
        reverse_coroot_indices, hl, List.map_map, List.map_reverse]
      simp only [Function.comp_def, R, harg]
    have hprod (L : List (b.support × ι)) (hL : ∀ f ∈ L, f ∈ reducedWeylFactors P b l)
        (v u : M) : d.inner ((L.map R).prod v) u = d.inner v ((L.map R).reverse.prod u) := by
      induction L generalizing v u with
      | nil => rfl
      | cons f L ih =>
        have hpos := (reducedWeylFactors_mem_inversions P b l (by rw [hl, hlen]) f
          (hL f List.mem_cons_self)).1
        have hnonneg := nonneg_coroot_pairing_of_positive P b q hq hpos
        have hR (a b : M) : d.inner (R f a) b = d.inner a (R f b) := by
          dsimp only [R]
          rw [h13_7_19 _ _ hnonneg]
          exact symmetric_normalized_factor σ d hd _ (RootPairing.weylGroup.ofIdx_inv_eq P f.1) _ a b
        rw [List.map_cons, List.prod_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
          Module.End.mul_apply, Module.End.mul_apply, hR]
        exact ih (fun a ha ↦ hL a (List.mem_cons_of_mem f ha)) _ _
    exact (congrArg (fun t : Module.End ℂ M ↦ d.inner (t x) y) (factor l hl rfl)).trans
      ((hprod _ (fun _ h ↦ h) x y).trans
        (congrArg (fun t : Module.End ℂ M ↦ d.inner x (t y)) hrev.symm))
  have hadj (q : X) (hq : ∀ i : b.support, 0 ≤ P.toLinearMap q (P.coroot i))
      (hop : w₀ • q = -q) (x y : M) : d.inner x (T q y) = star (d.inner y (T q x)) :=
    (hsym q hq hop x y).symm.trans (d.conj_inner_symm _ _).symm
  obtain ⟨o, ρ, j, hj, hρj, hmetric, _, hnorm⟩ :=
    exists_reflection_orthonormal_coordinates P.weylGroupRootRep e d
  have heq (w : P.weylGroup) :
      (e.conjAlgEquiv ℂ) ((P.weylGroupRootRep w).baseChange ℂ) = σ w := by
    ext v
    change e ((P.weylGroupRootRep w).baseChange ℂ (e.symm v)) = σ w v
    rw [h12_5, e.apply_symm_apply]
  have hQ (i : b.support) (z : ℝ) (hz : 0 ≤ z) (v) :
      Q i (z : ℂ) (o v) = o (LinearMap.toMatrix'
        (normalizedWeylFactor (Matrix.toLin' (ρ (RootPairing.weylGroup.ofIdx P i)))
          (z : ℂ)) *ᵥ v) := by
    rw [h13_7_19 i z hz, hnorm]
    change _ = normalizedWeylFactor
      ((e.conjAlgEquiv ℂ) ((P.weylGroupRootRep _).baseChange ℂ)) _ _
    rw [heq]
  intro hpos
  exact original_long_form_fpp_obstruction P b ρ j hj hρj o.toLinearMap o.injective
    d hmetric w₀ hw₀ Q hQ T hadj h13_12 ν hdom hopp hbad
    (nonnegative_of_symmetric_for_other_pairing c d (T ν) (hsym ν hdom hopp) hpos)

end Langlands.RealCoveringGroups
