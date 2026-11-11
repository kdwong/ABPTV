import LanglandsLean.RepresentationTheory.RealCoveringGroups.PrescribedCompactPositiveBase
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ActualCompactCartanNormalizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRootReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerHighestWeightBounds

/-!
# Highest-weight bounds for the prescribed compact base

Home node: unitary_shimura.prescribed_compact_highest_weight_bounds.
The original compact group supplies the reflections. The given highest
vector and the prescribed base supply subtraction. All sources in this
draft pass remain unverified until the final theorem has been drafted.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule Module
open scoped Manifold ContDiff TensorProduct

namespace Langlands.RealCoveringGroups

/-- An ordinary compact root takes real values on imaginary vectors of
the original complexified real Cartan.

Blueprint: unitary_shimura.prescribed_compact_highest_weight_bounds
-/
theorem im_root_on_imaginary_cartan_eq_zero
    {U : Type*} [LieRing U] [LieAlgebra ℝ U] [FiniteDimensional ℝ U]
    (B : LinearMap.BilinForm ℝ U) (hs : B.IsSymm)
    (hn : ∀ X ≠ 0, B X X < 0) (hinv : B.lieInvariant U)
    (a : LieSubalgebra ℝ U) [(complexifiedLieSubalgebra a).IsCartanSubalgebra]
    (hroot : ∀ χ : complexifiedLieSubalgebra a → ℂ,
      rootSpace (complexifiedLieSubalgebra a) χ = weightSpace (ℂ ⊗[ℝ] U) χ)
    (β : (complexifiedLieSubalgebra a).root) (X : complexifiedLieSubalgebra a)
    (hX : complexificationPart Complex.reLm (X : ℂ ⊗[ℝ] U) = 0) :
    (β.1 X).im = 0 := by
  let A := complexifiedLieSubalgebra a
  let t : a := ⟨complexificationPart Complex.imLm (X : ℂ ⊗[ℝ] U),
    ((mem_complexifiedLieSubalgebra_iff a _).mp X.property).2⟩
  have ht : (1 : ℂ) ⊗ₜ[ℝ] (t : U) ∈ A := by
    apply (mem_complexifiedLieSubalgebra_iff a _).mpr
    simpa [complexificationPart_tmul] using And.intro t.property a.zero_mem
  let T : A := ⟨(1 : ℂ) ⊗ₜ[ℝ] (t : U), ht⟩
  have hparts : X = Complex.I • T := by
    apply Subtype.ext
    have hp := complexification_eq_parts (X : ℂ ⊗[ℝ] U)
    simpa [hX, T, t, TensorProduct.smul_tmul'] using hp
  obtain ⟨E, hE, hne⟩ := β.1.exists_ne_zero
  have he : E ∈ weightSpace (ℂ ⊗[ℝ] U) (β.1 : A → ℂ) :=
    hroot (β.1 : A → ℂ) ▸ hE
  have hreal := re_weight_on_real_cartan_eq_zero B hs hn hinv a
    (β.1 : Dual ℂ A) E hne he t ht
  rw [hparts, map_smul]
  simpa only [Weight.toLinear_apply, smul_eq_mul, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] using hreal

attribute [local instance] LieRing.ofAssociativeRing

local instance prescribedCompactBoundsRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {E H K V L R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [LieGroup I ∞ K] [T2Space K] [ConnectedSpace K]
  [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [LieAlgebra.IsSemisimple ℝ L]

local instance prescribedCompactBoundsTangentFinite :
    FiniteDimensional ℝ (GroupLieAlgebra I K) := by
  change FiniteDimensional ℝ E
  infer_instance

/-- The prescribed base and usual highest vector imply the weight-norm
criterion on an imaginary finite invariant set in the actual compact Cartan.
The reflection, positive-functional, and subtraction hypotheses are derived.

Blueprint: unitary_shimura.prescribed_compact_highest_weight_bounds
-/
theorem weight_norm_le_iff_prescribed_highestWeight_le
    (f : K →* Rˣ) (hf : ContMDiff I 𝓘(ℝ, R) ∞ f) [Finite f.ker]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution θ)
    (d : GroupLieAlgebra I K →ₗ⁅ℝ⁆ L) (hd : Function.Injective d)
    (hr : LinearMap.range d.toLinearMap = (fixedLieSubalgebra θ).toSubmodule)
    (b : LieSubalgebra ℝ L) [b.IsCartanSubalgebra]
    (hcent : ∀ x : fixedLieSubalgebra θ,
      (∀ y ∈ b ⊓ fixedLieSubalgebra θ, ⁅(x : L), y⁆ = 0) ↔ (x : L) ∈ b) :
    let A := complexifiedLieSubalgebra (b.comap d)
    let : A.IsCartanSubalgebra :=
      let : (b.comap d).IsCartanSubalgebra :=
        isCartanSubalgebra_comap_of_fixed_range θ hθ d hd hr b hcent
      isCartanSubalgebra_complexifiedLieSubalgebra (b.comap d)
    ∀ {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
      (P : RootPairing A.root ℂ M N) (Δ : P.Base) (H₀ : A),
      (∀ i : A.root, i.1 H₀ = (Δ.height i : ℂ)) →
      ∀ (D : Set A), D.Finite → (∀ X ∈ D, -X ∈ D) →
      (∀ X ∈ D, complexificationPart Complex.reLm
        (X : ℂ ⊗[ℝ] GroupLieAlgebra I K) = 0) →
      (∀ g : compactCartanNormalizer (I := I) A, ∀ X ∈ D,
        cartanNormalizerAdjointHom A (compactCartanNormalizer (I := I) A)
          (compactCartanNormalizer_preserves A) g X ∈ D) →
      let dρ := complexifiedFiniteRepresentationLieHom hV ρ hρ
      let : LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I K) V := LieRingModule.compLieHom V dρ
      let : LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I K) V := LieModule.compLieHom V dρ
      ∀ (highest : Dual ℂ A) (v : V),
        IsHighestWeightVector A (positiveRootSubalgebra A H₀) highest v →
        (∀ X ∈ D, ∀ ξ : Dual ℂ A, weightSpace V (ξ : A → ℂ) ≠ ⊥ →
          (ξ X).im = 0) → ∀ k : ℝ,
        (∀ X ∈ D, ∀ ξ : Dual ℂ A,
          weightSpace V (ξ : A → ℂ) ≠ ⊥ → ‖ξ X‖ ≤ k) ↔
          ∀ X ∈ D, (highest X).re ≤ k := by
  classical
  dsimp only
  let : (b.comap d).IsCartanSubalgebra :=
    isCartanSubalgebra_comap_of_fixed_range θ hθ d hd hr b hcent
  let A := complexifiedLieSubalgebra (b.comap d)
  let : A.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra (b.comap d)
  intro M N _ _ _ _ P Δ H₀ hheight D hfinite hneg himag hstable
  let dρ := complexifiedFiniteRepresentationLieHom hV ρ hρ
  let : LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I K) V := LieRingModule.compLieHom V dρ
  let : LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I K) V := LieModule.compLieHom V dρ
  let : Module.Finite ℂ V := hV
  let : LieModule.IsIrreducible ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I K) V :=
    isIrreducible_complexifiedFiniteRepresentation hV ρ hρ
  intro highest v hv hreal k
  let J := {i : A.root // Δ.IsPos i}
  let β : J → A.root := Subtype.val
  let α : J → Dual ℂ A := fun j ↦ (β j).1
  have hpositive (j : J) : 0 < ((β j).1 H₀).re := by
    rw [hheight (β j), Complex.intCast_re]
    exact_mod_cast j.property
  obtain ⟨r, g, q, hreflection⟩ :=
    exists_compact_root_reflections_with_positive_functional f hf
      θ hθ d hd hr b hcent β H₀ hpositive
  let B : LinearMap.BilinForm ℝ (GroupLieAlgebra I K) :=
    (killingForm ℝ L).compl₁₂ d.toLinearMap d.toLinearMap
  have hfix (x : GroupLieAlgebra I K) : θ (d x) = d x := by
    apply (mem_fixedLieSubalgebra θ (d x)).mp
    change d x ∈ (fixedLieSubalgebra θ).toSubmodule
    rw [← hr]
    exact ⟨x, rfl⟩
  have hs : B.IsSymm := ⟨fun x y ↦ LieModule.traceForm_comm ℝ L L (d x) (d y)⟩
  have hn (x : GroupLieAlgebra I K) (hx : x ≠ 0) : B x x < 0 :=
    hθ.killingForm_neg ((mem_fixedLieSubalgebra θ (d x)).mpr (hfix x))
      (fun he ↦ hx (hd (he.trans d.map_zero.symm)))
  have hi : B.lieInvariant (GroupLieAlgebra I K) := by
    intro x y z
    change killingForm ℝ L (d ⁅x, y⁆) (d z) = -killingForm ℝ L (d y) (d ⁅x, z⁆)
    rw [d.map_lie, d.map_lie]
    exact LieModule.traceForm_apply_lie_apply' ℝ L L _ _ _
  have hroot := rootSpace_complexified_comap_eq_weightSpace d hd b
  have hrootneg := rootSpace_neg_ne_bot_complexified_comap_of_fixed_image
    θ hθ d hd hfix b
  have hhighest : weightSpace V (highest : A → ℂ) ≠ ⊥ := by
    intro he
    exact hv.1 (by simpa only [he, LieSubmodule.mem_bot] using hv.2.1)
  have hsubtract (ξ : Dual ℂ A) (hξ : weightSpace V (ξ : A → ℂ) ≠ ⊥) :
      highest - ξ ∈ AddSubmonoid.closure (Set.range α) :=
    IsHighestWeightVector.sub_weight_mem_closure_of_base_height A P Δ H₀ hheight
      hroot hrootneg highest v hv ξ hξ
  apply weight_norm_le_iff_highestWeight_le_of_normalizer_reflections hV ρ hρ A
    (compactCartanNormalizer (I := I) A) (compactCartanNormalizer_preserves A)
    D hfinite hneg hstable α r q (fun j ↦ (hreflection j).2.1)
    _ highest hhighest hsubtract hreal k
  intro j
  let s : compactCartanNormalizer (I := I) A :=
    ⟨g j, (hreflection j).2.2.2.2⟩
  refine ⟨s, fun X hX ↦ ?_⟩
  apply Subtype.ext
  have he := (hreflection j).2.2.2.1 X
  have hz := im_root_on_imaginary_cartan_eq_zero B hs hn hi (b.comap d)
    hroot (β j) X (himag X hX)
  have hscalar : α j X = ((α j X).re : ℂ) := Complex.ext rfl hz
  change complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) (g j))
    (X : ℂ ⊗[ℝ] GroupLieAlgebra I K) =
      (X : _) - (α j X).re • (r j : _)
  rw [he, show (β j).1 X = α j X from rfl, hscalar]
  rfl

end Langlands.RealCoveringGroups
