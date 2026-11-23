import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.FiniteCartanReflectionFactors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.AmbientLongForm
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.OriginalFactorizationCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.OriginalSphericalFPP

/-! # Spherical FPP from the original finite multiplicity forms -/

noncomputable section

open Representation Module RootPairing TauCeti Matrix Filter
open scoped ComplexOrder Topology

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

variable {G U A Y ι : Type*} [Group G]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup A] [Module ℝ A] [AddCommGroup Y] [Module ℝ Y]
  [Fintype ι]
  (B K : Subgroup G) (ρ : Representation ℂ K U)

local notation "CM" => CompactMultiplicity B K (Representation.trivial ℂ ↥(B ⊓ K) ℂ) ρ
local notation "R[" S "," z "]" =>
  LinearMap.toMatrix' (normalizedWeylFactor (Matrix.toLin' S) z)

section LongForms

variable (P : RootPairing ι ℝ (Dual ℝ Y) Y) [P.IsRootSystem] [P.IsCrystallographic]
  (b : P.Base) (cA : Y →ₗ[ℝ] A)

local notation "restrictParam" => fun ξ : A →ₗ[ℝ] ℂ ↦ Complex.reLm.comp (ξ.comp cA)

/-- Reduced factorization of the long operator along each positive real direction, as in (13.12). -/
def HasSphericalReducedFactorization {V : Type*} [AddCommGroup V] [Module ℂ V]
    (w₀ : P.weylGroup) (Q : b.support → ℂ → Module.End ℂ V)
    (T : (A →ₗ[ℝ] ℂ) → Module.End ℂ V) : Prop :=
    let r := restrictParam
    ∀ d : A →ₗ[ℝ] ℂ, (∀ X, (d X).im = 0) →
      (∀ i, b.IsPos i → 0 < P.toLinearMap (r d) (P.coroot i)) →
      ∀ ν : A →ₗ[ℝ] ℂ, (∀ X, (ν X).im = 0) →
      (∀ i : b.support, 0 ≤ (ν (cA (P.coroot i))).re) →
      ∀ l : List b.support, wordProd P b l = w₀ →
        l.length = (inversions P b w₀).ncard →
        (fun z : ℂ ↦ T (ν + z • d)) =ᶠ[𝓝[≠] 0]
          (fun z ↦ ((reducedWeylFactors P b l).map (fun f ↦
            Q f.1 ((P.toLinearMap (r ν) (P.coroot f.2) : ℂ) +
              (P.toLinearMap (r d) (P.coroot f.2) : ℂ) * z))).prod)

/-- The ordinary long operator is its canonical meromorphic value in the closed chamber. -/
def HasSphericalOrdinaryValues (T : (A →ₗ[ℝ] ℂ) → Module.End ℂ CM) : Prop :=
    let r := restrictParam
    ∀ d : A →ₗ[ℝ] ℂ, (∀ X, (d X).im = 0) →
      (∀ i, b.IsPos i → 0 < P.toLinearMap (r d) (P.coroot i)) →
      ∀ ν : A →ₗ[ℝ] ℂ, (∀ X, (ν X).im = 0) →
      (∀ i : b.support, 0 ≤ (ν (cA (P.coroot i))).re) → ∀ f v,
        toMeromorphicNFAt (fun z : ℂ ↦ T (ν + z • d) f v) 0 0 = T ν f v

/-- The invariant long form is Hermitian on the zero-central opposition locus of Theorem 13.10. -/
def IsHermitianSphericalLongForm {V : Type*} [AddCommGroup V] [Module ℂ V]
    (zeroCenter : (A →ₗ[ℝ] ℂ) → Prop) (c : InnerProductSpace.Core ℂ V)
    (w₀ : P.weylGroup) (T : (A →ₗ[ℝ] ℂ) → Module.End ℂ V) : Prop :=
    let r := restrictParam
    ∀ ξ : A →ₗ[ℝ] ℂ, (∀ X, (ξ X).im = 0) →
      (∀ i : b.support, 0 ≤ (ξ (cA (P.coroot i))).re) → zeroCenter ξ →
      w₀ • r ξ = -(r ξ) → ∀ f g, c.inner f (T ξ g) = star (c.inner g (T ξ f))

end LongForms

section PrincipalSeries

open scoped Manifold ContDiff Classical

variable {F M : Type*} [Group M] [TopologicalSpace G] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
  [ChartedSpace F G] [LieGroup 𝓘(ℝ, F) ∞ G]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The Section 13 form criterion and the restriction of the simple operators
to the derived Cartan imply spherical FPP for the normalized principal series.

Blueprint: unitary_shimura.spherical_fpp
-/
theorem sphericalFPP_of_multiplicity_forms [DecidableEq A]
    (m : B →* M) (logA : B →* Multiplicative A) (roots : Finset (A →ₗ[ℝ] ℝ))
    (P : RootPairing ι ℝ (Dual ℝ Y) Y)
    [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] [P.flip.IsReduced]
    (hpair : ∀ q H, P.toLinearMap q H = q H) (b : P.Base) (cA : Y →ₗ[ℝ] A)
    (lift : Dual ℝ Y → A →ₗ[ℝ] ℂ) (hliftReal : ∀ q X, (lift q X).im = 0)
    (hlift : ∀ q H, lift q (cA H) = (q H : ℂ))
    (zeroCenter : (A →ₗ[ℝ] ℂ) → Prop) (hcenter : ∀ q, zeroCenter (lift q))
    (c : InnerProductSpace.Core ℂ CM) (w₀ : P.weylGroup)
    (hw₀ : ∀ i, b.IsPos i → ¬ b.IsPos (P.weylGroupToPerm w₀ i))
    (Q : b.support → ℂ → Module.End ℂ CM)
    (hmer : ∀ i f v, MeromorphicOn (fun z : ℂ ↦ Q i z f v) Set.univ)
    (hCartan : HasFiniteCartanReflectionFactors P c (fun i : b.support ↦ i.val) Q)
    (T : (A →ₗ[ℝ] ℂ) → Module.End ℂ CM)
    (hfactor : HasSphericalReducedFactorization P b cA w₀ Q T)
    (hordinary : HasSphericalOrdinaryValues B K ρ P b cA T)
    (hform : IsHermitianSphericalLongForm P b cA zeroCenter c w₀ T)
    (hunitary : ∀ ν : A →ₗ[ℝ] ℂ, (∀ X, (ν X).im = 0) →
      (∀ i : b.support, 0 ≤ (ν (cA (P.coroot i))).re) →
      SphericalPrincipalSeriesUnitarizable (F := F) B K m logA roots ν →
      let q := Complex.reLm.comp (ν.comp cA)
      w₀ • q = -q ∧ ∀ f, 0 ≤ c.inner f (T ν f)) :
    SphericalFPP (F := F) B K m logA roots (b.support.image (cA ∘ P.coroot)) := by
  classical
  obtain ⟨d₀, σ, j, J, hJ, hj, hσj, hmetric, hQreal⟩ := hCartan
  let n := Fin d₀
  let r := fun ξ : A →ₗ[ℝ] ℂ ↦ Complex.reLm.comp (ξ.comp cA)
  intro ν hreal hd hu H hmem
  have hdom (i : b.support) := hd _ (Finset.mem_image_of_mem (cA ∘ P.coroot) i.property)
  obtain ⟨hopp, hpos⟩ := hunitary ν hreal hdom hu
  have hrlift (q : Dual ℝ Y) : r (lift q) = q := by
    ext H
    change (lift q (cA H)).re = q H
    rw [hlift, Complex.ofReal_re]
  have hdlift (q : Dual ℝ Y) (hq : ∀ i : b.support, 0 ≤ P.toLinearMap q (P.coroot i))
      (i : b.support) : 0 ≤ (lift q (cA (P.coroot i))).re := by
    rw [hlift]
    simpa only [Complex.ofReal_re, hpair] using hq i
  obtain ⟨d, hd⟩ := exists_weight_with_simple_coroot_values P b (fun _ ↦ 1)
  have hdpos (i : ι) (hi : b.IsPos i) : 0 < P.toLinearMap d (P.coroot i) := by
    have hi' := (RootPairing.Base.isPos_flip_iff P b i).2 hi
    refine hi'.induction_on_add (p := fun j ↦ 0 < P.toLinearMap d (P.coroot j)) ?_ ?_
    · intro j hj
      rw [hd ⟨j, hj⟩]
      exact zero_lt_one
    · intro j k l hsum hj hk
      change P.coroot l = P.coroot j + P.coroot k at hsum
      rw [hsum, map_add, hd ⟨k, hk⟩]
      linarith
  let D (q : Dual ℝ Y) (uL lL : List b.support) : Matrix n n ℂ :=
    ((reducedWeylFactors P b uL).map (fun f ↦
      R[σ (RootPairing.weylGroup.ofIdx P f.1),
        (P.toLinearMap q (P.coroot (P.weylGroupToPerm (wordProd P b lL)⁻¹ f.2)) : ℂ)])).prod *
    ((reducedWeylFactors P b lL).map (fun f ↦
      R[σ (RootPairing.weylGroup.ofIdx P f.1), (P.toLinearMap q (P.coroot f.2) : ℂ)])).prod
  have hrestriction (ξ : A →ₗ[ℝ] ℂ) (hr : ∀ X, (ξ X).im = 0)
      (hξ : ∀ i : b.support, 0 ≤ (ξ (cA (P.coroot i))).re)
      (uL lL : List b.support) (hp : wordProd P b uL * wordProd P b lL = w₀)
      (_hu : uL.length = (inversions P b (wordProd P b uL)).ncard)
      (_hl : lL.length = (inversions P b (wordProd P b lL)).ncard)
      (hlen : uL.length + lL.length = (inversions P b w₀).ncard) (x : n → ℂ) :
      T ξ (J x) = J (D (r ξ) uL lL *ᵥ x) := by
    let l := uL ++ lL
    have hlprod : wordProd P b l = w₀ := by simpa only [l, wordProd_append] using hp
    have hllen : l.length = (inversions P b w₀).ncard := by
      simpa only [l, List.length_append] using hlen
    have hllen' : (inversions P b (wordProd P b l)).ncard = l.length := by
      rw [hlprod, hllen]
    let word := reducedWeylFactors P b l
    have hpositive (f : b.support × ι) (hf : f ∈ word) : b.IsPos f.2 :=
      (reducedWeylFactors_mem_inversions P b l hllen' f hf).1
    have hdomP (i : b.support) : 0 ≤ P.toLinearMap (r ξ) (P.coroot i) := by
      rw [hpair]
      exact hξ i
    have hden (f : b.support × ι) (hf : f ∈ word) :
        1 + (P.toLinearMap (r ξ) (P.coroot f.2) : ℂ) ≠ 0 := by
      have ht := nonneg_coroot_pairing_of_positive P b (r ξ) hdomP (hpositive f hf)
      have ht' : (1 : ℝ) + P.toLinearMap (r ξ) (P.coroot f.2) ≠ 0 := by linarith
      exact_mod_cast ht'
    have hd' : ∀ i, b.IsPos i → 0 < P.toLinearMap (r (lift d)) (P.coroot i) := by
      simpa only [hrlift] using hdpos
    have hfac := hfactor (lift d) (hliftReal d) hd' ξ hr hξ l hlprod hllen
    simp only [show Complex.reLm.comp ((lift d).comp cA) = d from hrlift d] at hfac
    have hfacJ : (fun z : ℂ ↦ (T (ξ + z • lift d)).comp J) =ᶠ[𝓝[≠] 0]
        (fun z ↦ ((word.map (fun f ↦ Q f.1
          ((P.toLinearMap (r ξ) (P.coroot f.2) : ℂ) +
            (P.toLinearMap d (P.coroot f.2) : ℂ) * z))).prod).comp J) := by
      filter_upwards [hfac] with z hz
      exact congrArg (fun t : Module.End ℂ CM ↦ t.comp J) hz
    have hv := original_factored_long_operator_on_cartan B K ρ J word
      (fun f ↦ σ (RootPairing.weylGroup.ofIdx P f.1)) (fun f ↦ Q f.1)
      (fun f _ ↦ hmer f.1) (fun f _ ↦ hQreal f.1)
      (fun f ↦ (P.toLinearMap (r ξ) (P.coroot f.2) : ℂ))
      (fun f ↦ (P.toLinearMap d (P.coroot f.2) : ℂ))
      (fun f hf ↦ by exact_mod_cast ne_of_gt (hdpos f.2 (hpositive f hf))) hden
      (fun z ↦ T (ξ + z • lift d)) (T ξ) hfacJ
      (hordinary (lift d) (hliftReal d) hd' ξ hr hξ) x
    simpa only [D, word, l, reducedWeylFactors_append, List.map_append,
      List.prod_append, List.map_map, Function.comp_def] using hv
  obtain ⟨l₀, hl₀, hlen₀⟩ := exists_word_length_eq_inversion_count P b w₀
  have hlen₀' : l₀.length = (inversions P b (wordProd P b l₀)).ncard := by rwa [hl₀]
  let A₀ (q : Dual ℝ Y) : Matrix n n ℂ :=
    ((reducedWeylFactors P b l₀).map (fun f ↦
      R[σ (RootPairing.weylGroup.ofIdx P f.1), (P.toLinearMap q (P.coroot f.2) : ℂ)])).prod
  have hTA (ξ : A →ₗ[ℝ] ℂ) (hr : ∀ X, (ξ X).im = 0)
      (hξ : ∀ i : b.support, 0 ≤ (ξ (cA (P.coroot i))).re) (x : n → ℂ) :
      T ξ (J x) = J (A₀ (r ξ) *ᵥ x) := by
    have h := hrestriction ξ hr hξ l₀ [] (by simpa using hl₀) hlen₀' (by simp)
      (by simpa using hlen₀) x
    simpa [D, A₀, reducedWeylFactors] using h
  have hH (q : Dual ℝ Y) (hq : ∀ i : b.support, 0 ≤ P.toLinearMap q (P.coroot i))
      (hop : w₀ • q = -q) : (A₀ q).IsHermitian := by
    apply isHermitian_matrix_of_original_form J c hmetric (T (lift q)) (A₀ q)
    · intro x
      simpa only [hrlift] using hTA (lift q) (hliftReal q) (hdlift q hq) x
    · exact hform (lift q) (hliftReal q) (hdlift q hq) (hcenter q)
        (by change w₀ • r (lift q) = -(r (lift q)); rwa [hrlift])
  have hfactor (uL lL : List b.support)
      (hp : wordProd P b uL * wordProd P b lL = w₀)
      (hu : uL.length = (inversions P b (wordProd P b uL)).ncard)
      (hl : lL.length = (inversions P b (wordProd P b lL)).ncard)
      (hlen : uL.length + lL.length = (inversions P b w₀).ncard)
      (q : Dual ℝ Y) (hq : ∀ i : b.support, 0 ≤ P.toLinearMap q (P.coroot i)) :
      A₀ q = D q uL lL := by
    apply matrix_eq_of_original_restriction J hJ (T (lift q))
    · intro x
      simpa only [hrlift] using hTA (lift q) (hliftReal q) (hdlift q hq) x
    · intro x
      simpa only [hrlift] using
        hrestriction (lift q) (hliftReal q) (hdlift q hq) uL lL hp hu hl hlen x
  have hdomP (i : b.support) : 0 ≤ P.toLinearMap (r ν) (P.coroot i) := by
    rw [hpair]
    exact hdom i
  have hpositive : (A₀ (r ν)).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hH (r ν) hdomP hopp)
    intro x
    have hx := hpos (J x)
    rwa [hTA ν hreal hdom, hmetric] at hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hmem
  by_contra hbad
  apply (canonical_cartan_fpp_obstruction P b σ j hj hσj w₀ hw₀ A₀ hH hfactor
    (r ν) hdomP hopp ?_) hpositive
  refine ⟨⟨i, hi⟩, ?_⟩
  rw [hpair]
  exact lt_of_not_ge hbad

end PrincipalSeries
end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.sphericalFPP_of_multiplicity_forms
