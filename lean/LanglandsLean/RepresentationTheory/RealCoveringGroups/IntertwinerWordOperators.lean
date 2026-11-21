import LanglandsLean.RepresentationTheory.RealCoveringGroups.WeylOperators
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Ordered compositions of simple intertwining operators

The home entry is `unitary_shimura.petite_intertwining_formula`.
The first root in a list acts first. The parameter in each later factor is
transformed by the preceding coreflections. An ordered composition of supplied
simple operators is not a definition of the standard operator for a Weyl element.
The identification with that operator uses the explicitly assumed factorization
theorem (13.12).
-/

noncomputable section

open Filter Set
open scoped Topology

namespace Langlands.RealCoveringGroups

variable {F E Γ ι X Y : Type*} [Field F] [Algebra ℚ F]
  [AddCommGroup E] [Module F E] [Monoid Γ]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]

/-- The ordered composition of the supplied simple intertwining operators,
with each later parameter transformed by the preceding coreflections.

Blueprint: unitary_shimura.petite_intertwining_formula
-/
def intertwinerWordOperator (P : RootPairing ι ℚ X Y)
    (S : ι → F → Module.End F E) : List ι → (Y →ₗ[ℚ] F) → Module.End F E
  | [], _ => 1
  | i :: word, ν =>
    intertwinerWordOperator P S word (ν.comp (P.coreflection i).toLinearMap) *
      S i (ν (P.coroot i))

/-- Equality of the simple ordinary factors gives equality of their complete
ordered compositions on the stated ordinary domain.

Blueprint: unitary_shimura.petite_intertwining_formula
-/
theorem intertwinerWordOperator_eq_weylWordOperator
    (P : RootPairing ι ℚ X Y) (σ : Representation F Γ E)
    (s : ι → Γ) (τ : ι → ℚ) (S : ι → F → Module.End F E)
    (hS : ∀ i z, 1 + algebraMap ℚ F (τ i) * z ≠ 0 →
      S i z = normalizedWeylFactor (σ (s i)) (algebraMap ℚ F (τ i) * z))
    (word : List ι) (ν : Y →ₗ[ℚ] F) (hν : WeylWordRegular P τ word ν) :
    intertwinerWordOperator P S word ν = weylWordOperator P σ s τ word ν := by
  induction word generalizing ν with
  | nil => rfl
  | cons i word ih =>
    obtain ⟨hden, htail⟩ := hν
    simp only [intertwinerWordOperator, weylWordOperator]
    rw [ih _ htail, hS i _ hden]

section ComplexLines

variable {E Γ : Type*} [AddCommGroup E] [Module ℂ E] [Monoid Γ]

/-- An affine denominator is nonzero on a punctured neighborhood of every
point unless it is identically zero; the constant term here is one. -/
theorem eventually_ne_zero_one_add_mul (a z : ℂ) :
    ∀ᶠ t in 𝓝[≠] z, 1 + t * a ≠ 0 := by
  by_cases hz : 1 + z * a = 0
  · have ha : a ≠ 0 := by
      intro ha
      simp [ha] at hz
    filter_upwards [self_mem_nhdsWithin] with t ht
    intro htzero
    apply ht
    apply mul_right_cancel₀ ha
    linear_combination htzero - hz
  · have hc : ContinuousAt (fun t : ℂ ↦ 1 + t * a) z := by fun_prop
    exact (hc.tendsto.eventually (eventually_ne_nhds hz)).filter_mono nhdsWithin_le_nhds

/-- Every complex line through zero meets the excluded hyperplanes in at most
finitely many points. In particular the ordinary domain contains a punctured
neighborhood of every point of that line.

Blueprint: unitary_shimura.petite_intertwining_formula
-/
theorem weylWordRegular_smul_eventually (P : RootPairing ι ℚ X Y)
    (τ : ι → ℚ) (word : List ι) (ν : Y →ₗ[ℚ] ℂ) (z : ℂ) :
    ∀ᶠ t in 𝓝[≠] z, WeylWordRegular P τ word (t • ν) := by
  induction word generalizing ν with
  | nil => exact Filter.Eventually.of_forall fun _ ↦ trivial
  | cons i word ih =>
    have hden := eventually_ne_zero_one_add_mul
      ((τ i : ℂ) * ν (P.coroot i)) z
    have htail := ih (ν.comp (P.coreflection i).toLinearMap)
    filter_upwards [hden, htail] with t ht htail
    constructor
    · simpa [mul_assoc, mul_left_comm, mul_comm] using ht
    · simpa only [LinearMap.smul_comp] using htail

/-- Equality on the ordinary domain implies equality on punctured
neighborhoods along every complex line through the origin.

Blueprint: unitary_shimura.petite_intertwining_formula
-/
theorem weylWordOperator_eventuallyEq_of_regular
    (P : RootPairing ι ℚ X Y) (σ : Representation ℂ Γ E)
    (s : ι → Γ) (τ : ι → ℚ) (word : List ι)
    (T : (Y →ₗ[ℚ] ℂ) → Module.End ℂ E)
    (hT : ∀ ν, WeylWordRegular P τ word ν → T ν = weylWordOperator P σ s τ word ν)
    (ν : Y →ₗ[ℚ] ℂ) (z : ℂ) :
    (fun t ↦ T (t • ν)) =ᶠ[𝓝[≠] z]
      (fun t ↦ weylWordOperator P σ s τ word (t • ν)) := by
  filter_upwards [weylWordRegular_smul_eventually P τ word ν z] with t ht
  exact hT _ ht

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]

/-- Ordinary continuous representatives of the same operator-valued
meromorphic expression have equal values, also at removable singularities.
The map `L` may be any linear evaluation of the operator space.

Blueprint: unitary_shimura.petite_intertwining_formula
-/
theorem weylWordOperator_eq_of_continuous_representatives
    (P : RootPairing ι ℚ X Y) (σ : Representation ℂ Γ E)
    (s : ι → Γ) (τ : ι → ℚ) (word : List ι)
    (T : (Y →ₗ[ℚ] ℂ) → Module.End ℂ E)
    (hT : ∀ ν, WeylWordRegular P τ word ν → T ν = weylWordOperator P σ s τ word ν)
    (ν : Y →ₗ[ℚ] ℂ) (L : Module.End ℂ E →ₗ[ℂ] D)
    (f g : ℂ → D)
    (hf : f =ᶠ[𝓝[≠] (1 : ℂ)] (fun t ↦ L (T (t • ν))))
    (hg : g =ᶠ[𝓝[≠] (1 : ℂ)]
      (fun t ↦ L (weylWordOperator P σ s τ word (t • ν))))
    (hfc : ContinuousAt f 1) (hgc : ContinuousAt g 1) : f 1 = g 1 := by
  have he := weylWordOperator_eventuallyEq_of_regular P σ s τ word T hT ν 1
  have hfg : f =ᶠ[𝓝[≠] (1 : ℂ)] g := by
    filter_upwards [hf, hg, he] with t hft hgt het
    rw [hft, hgt, het]
  exact tendsto_nhds_unique_of_eventuallyEq
    (hfc.tendsto.mono_left nhdsWithin_le_nhds)
    (hgc.tendsto.mono_left nhdsWithin_le_nhds) hfg

/-- Along every complex line, every linear evaluation of the rational Weyl
product is meromorphic. No topology on the multiplicity space is required.

Blueprint: unitary_shimura.petite_intertwining_formula
-/
theorem weylWordOperator_smul_meromorphic (P : RootPairing ι ℚ X Y)
    (σ : Representation ℂ Γ E) (s : ι → Γ) (τ : ι → ℚ)
    (word : List ι) (ν : Y →ₗ[ℚ] ℂ) (φ : E) (L : E →ₗ[ℂ] D) :
    MeromorphicOn (fun t : ℂ ↦ L (weylWordOperator P σ s τ word (t • ν) φ)) univ := by
  induction word generalizing ν φ with
  | nil => simpa only [weylWordOperator, Module.End.one_apply] using
      (MeromorphicOn.const (L φ) : MeromorphicOn (fun _ : ℂ ↦ L φ) univ)
  | cons i word ih =>
    let η := ν.comp (P.coreflection i).toLinearMap
    let a : ℂ := (τ i : ℂ) * ν (P.coroot i)
    have h₁ := ih η φ
    have h₂ := ih η (σ (s i) φ)
    have ha : MeromorphicOn (fun t : ℂ ↦ t * a) univ :=
      MeromorphicOn.id.mul (MeromorphicOn.const a)
    have hh := ((MeromorphicOn.const 1).add ha).inv.smul (h₁.add (ha.smul h₂))
    convert hh using 1
    funext t
    simp [weylWordOperator, normalizedWeylFactor, LinearMap.smul_comp, η, a,
      map_add, map_smul, mul_left_comm]

/-- The standard operator identified on the ordinary domain has the same
meromorphic continuation along every complex line, after every linear evaluation.

Blueprint: unitary_shimura.petite_intertwining_formula
-/
theorem intertwiner_smul_meromorphic_of_regular
    (P : RootPairing ι ℚ X Y) (σ : Representation ℂ Γ E)
    (s : ι → Γ) (τ : ι → ℚ) (word : List ι)
    (T : (Y →ₗ[ℚ] ℂ) → Module.End ℂ E)
    (hT : ∀ ν, WeylWordRegular P τ word ν → T ν = weylWordOperator P σ s τ word ν)
    (ν : Y →ₗ[ℚ] ℂ) (φ : E) (L : E →ₗ[ℂ] D) :
    MeromorphicOn (fun t : ℂ ↦ L (T (t • ν) φ)) univ := by
  intro z _
  apply (weylWordOperator_smul_meromorphic P σ s τ word ν φ L z (mem_univ z)).congr
  filter_upwards [weylWordOperator_eventuallyEq_of_regular P σ s τ word T hT ν z]
    with t ht
  rw [ht]

end ComplexLines

end Langlands.RealCoveringGroups
