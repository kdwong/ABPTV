import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRootTriple
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupAdjointCubic
import Mathlib.Tactic.Module

/-!
# Compact-root reflections in the original identity component

Home node: unitary_shimura.compact_root_reflection.
The original exponential of pi times the real root-vector part acts by
reflection on the whole complex Cartan. The cubic identity is derived from
the normalized triple, and the representative normalizes that same Cartan.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule
open scoped Manifold ContDiff TensorProduct

namespace Langlands.RealCoveringGroups

private theorem compact_root_ad_cubic
    {C : Type*} [LieRing C] [LieAlgebra ℂ C]
    (H E F Y X : C) (ht : IsSl2Triple H E F)
    (hY : Y = (2⁻¹ : ℂ) • (E - F)) (c : ℂ)
    (hXE : ⁅X, E⁆ = c • E) (hXF : ⁅X, F⁆ = (-c) • F) :
    ⁅Y, ⁅Y, ⁅Y, X⁆⁆⁆ = -⁅Y, X⁆ ∧
      X + (2 : ℂ) • ⁅Y, ⁅Y, X⁆⁆ = X - c • H := by
  have hFE : ⁅F, E⁆ = -H := by rw [← lie_skew F E, ht.lie_e_f]
  have hEH : ⁅E, H⁆ = -((2 : ℂ) • E) := by
    rw [← lie_skew E H, ht.lie_h_e_smul (R := ℂ)]
  have hFH : ⁅F, H⁆ = (2 : ℂ) • F := by
    rw [← lie_skew F H, ht.lie_lie_smul_f (R := ℂ), neg_neg]
  have hYS : ⁅Y, E + F⁆ = H := by
    simp only [hY, smul_lie, sub_lie, lie_add, lie_self, ht.lie_e_f, hFE]
    module
  have hYH : ⁅Y, H⁆ = -(E + F) := by
    rw [hY, smul_lie, sub_lie, hEH, hFH]
    module
  have hEX : ⁅E, X⁆ = -(c • E) := by rw [← lie_skew E X, hXE]
  have hFX : ⁅F, X⁆ = c • F := by rw [← lie_skew F X, hXF, neg_smul, neg_neg]
  have hYX : ⁅Y, X⁆ = (-(c / 2)) • (E + F) := by
    rw [hY, smul_lie, sub_lie, hEX, hFX]
    module
  have hYYX : ⁅Y, ⁅Y, X⁆⁆ = (-(c / 2)) • H := by rw [hYX, lie_smul, hYS]
  constructor
  · rw [hYYX, lie_smul, hYH, hYX]
    module
  · rw [hYYX]
    module

local instance compactRootReflectionRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {E H K R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [LieGroup I ∞ K] [T2Space K]
  [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

local instance compactRootReflectionComplete : CompleteSpace E := FiniteDimensional.complete ℝ E

local instance compactRootReflectionTangentFinite :
    FiniteDimensional ℝ (GroupLieAlgebra I K) := by
  change FiniteDimensional ℝ E
  infer_instance

/-- A normalized compact root triple gives its reflection by the actual
exponential in the original identity component, on the whole complex Cartan.

Blueprint: unitary_shimura.compact_root_reflection
-/
theorem exists_identityComponent_compact_root_reflection
    (ρ : K →* Rˣ) (hρ : ContMDiff I 𝓘(ℝ, R) ∞ ρ) [Finite ρ.ker]
    (a : LieSubalgebra ℝ (GroupLieAlgebra I K))
    [(complexifiedLieSubalgebra a).IsCartanSubalgebra]
    (hroot : ∀ χ : complexifiedLieSubalgebra a → ℂ,
      rootSpace (complexifiedLieSubalgebra a) χ =
        weightSpace (ℂ ⊗[ℝ] GroupLieAlgebra I K) χ)
    (β : (complexifiedLieSubalgebra a).root)
    (u v : GroupLieAlgebra I K) (Hβ : complexifiedLieSubalgebra a)
    (ht : IsSl2Triple (Hβ : ℂ ⊗[ℝ] GroupLieAlgebra I K)
      ((1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v)
      (-((1 : ℂ) ⊗ₜ[ℝ] u) + Complex.I ⊗ₜ[ℝ] v))
    (he : ((1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v) ∈
      rootSpace (complexifiedLieSubalgebra a) (β.1 : _ → ℂ))
    (hf : (-((1 : ℂ) ⊗ₜ[ℝ] u) + Complex.I ⊗ₜ[ℝ] v) ∈
      rootSpace (complexifiedLieSubalgebra a) (-(β.1 : _ → ℂ))) (hvalue : β.1 Hβ = 2) :
    ∃ g : K, g ∈ connectedComponent (1 : K) ∧
      (∀ X : complexifiedLieSubalgebra a,
        complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) g)
          (X : ℂ ⊗[ℝ] GroupLieAlgebra I K) = (X : _) - β.1 X • (Hβ : _)) ∧
      (complexifiedLieSubalgebra a).map
        (complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) g)).toLieHom =
          complexifiedLieSubalgebra a := by
  let C := ℂ ⊗[ℝ] GroupLieAlgebra I K
  let A := complexifiedLieSubalgebra a
  let ep := (1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v
  let fp := -((1 : ℂ) ⊗ₜ[ℝ] u) + Complex.I ⊗ₜ[ℝ] v
  let Y := (1 : ℂ) ⊗ₜ[ℝ] u
  have hY : Y = (2⁻¹ : ℂ) • (ep - fp) := by dsimp only [Y, ep, fp]; module
  have hc (X : A) : ⁅Y, ⁅Y, ⁅Y, (X : C)⁆⁆⁆ = -⁅Y, (X : C)⁆ ∧
      (X : C) + (2 : ℂ) • ⁅Y, ⁅Y, (X : C)⁆⁆ = (X : C) - β.1 X • (Hβ : C) := by
    have hXE := (mem_weightSpace _ _).mp (hroot (β.1 : A → ℂ) ▸ he) X
    have hXF := (mem_weightSpace _ _).mp (hroot (-(β.1 : A → ℂ)) ▸ hf) X
    exact compact_root_ad_cubic (Hβ : C) ep fp Y X ht hY (β.1 X) hXE hXF
  let g := lieGroupExp (I := I) (Real.pi • u)
  let Lg := complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) g)
  let f : A →ₗ[ℂ] C := Lg.toLinearMap.comp A.incl.toLinearMap - A.incl.toLinearMap +
    (β.1 : A →ₗ[ℂ] ℂ).smulRight (Hβ : C)
  have hf0 : f = 0 := by
    apply complexifiedLieSubalgebra_linearMap_eq_zero_of_one_tmul a
    intro t htmem
    let X : A := ⟨_, htmem⟩
    have hcc := (hc X).1
    change ⁅(1 : ℂ) ⊗ₜ[ℝ] u, ⁅(1 : ℂ) ⊗ₜ[ℝ] u,
      ⁅(1 : ℂ) ⊗ₜ[ℝ] u, (1 : ℂ) ⊗ₜ[ℝ] (t : GroupLieAlgebra I K)⁆⁆⁆ =
        -⁅(1 : ℂ) ⊗ₜ[ℝ] u, (1 : ℂ) ⊗ₜ[ℝ] (t : GroupLieAlgebra I K)⁆ at hcc
    have hcr : ⁅u, ⁅u, ⁅u, (t : GroupLieAlgebra I K)⁆⁆⁆ =
        -⁅u, (t : GroupLieAlgebra I K)⁆ := by
      have hh := congrArg (complexificationPart Complex.reLm) hcc
      simpa only [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, map_neg,
        complexificationPart_tmul, show Complex.reLm 1 = (1 : ℝ) from rfl,
        one_smul] using hh
    have had := lieAdjoint_lieGroupExp_smul_eq_of_cubic_of_finite_ker ρ hρ u
      (t : GroupLieAlgebra I K) hcr Real.pi
    have had' : LieGroups.lieAdjoint (I := I) g (t : GroupLieAlgebra I K) =
        (t : GroupLieAlgebra I K) + (2 : ℝ) • ⁅u, ⁅u, (t : GroupLieAlgebra I K)⁆⁆ := by
      simpa only [Real.sin_pi, Real.cos_pi, zero_smul, add_zero,
        show (1 : ℝ) - -1 = 2 by norm_num] using had
    have hadC : Lg ((1 : ℂ) ⊗ₜ[ℝ] (t : GroupLieAlgebra I K)) =
        (1 : ℂ) ⊗ₜ[ℝ] (t : GroupLieAlgebra I K) + (2 : ℂ) •
          ⁅Y, ⁅Y, (1 : ℂ) ⊗ₜ[ℝ] (t : GroupLieAlgebra I K)⁆⁆ := by
      change complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) g)
        ((1 : ℂ) ⊗ₜ[ℝ] (t : GroupLieAlgebra I K)) = _
      rw [complexificationLieEquiv_tmul, LieGroups.lieAdjointEquiv_apply, had']
      simp only [Y, LieAlgebra.ExtendScalars.bracket_tmul, one_mul,
        TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      norm_num
    change Lg ((1 : ℂ) ⊗ₜ[ℝ] (t : GroupLieAlgebra I K)) -
      (1 : ℂ) ⊗ₜ[ℝ] (t : GroupLieAlgebra I K) + β.1 X • (Hβ : C) = 0
    rw [hadC, (hc X).2]
    abel
  have hact (X : A) : Lg (X : C) = (X : C) - β.1 X • (Hβ : C) := by
    have hh := LinearMap.congr_fun hf0 X
    change Lg (X : C) - (X : C) + β.1 X • (Hβ : C) = 0 at hh
    apply eq_sub_iff_add_eq.mpr
    calc
      Lg (X : C) + β.1 X • (Hβ : C) =
          (Lg (X : C) - (X : C) + β.1 X • (Hβ : C)) + (X : C) := by abel
      _ = (X : C) := by rw [hh, zero_add]
  have hg : g ∈ connectedComponent (1 : K) := by
    have h := (contMDiff_lieGroupExp_smul (I := I) u).continuous.mapsTo_connectedComponent
      (0 : ℝ) (show Real.pi ∈ connectedComponent (0 : ℝ) by
        rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)
    simpa only [zero_smul, lieGroupExp_zero] using h
  refine ⟨g, hg, hact, ?_⟩
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    change Lg x ∈ A
    rw [hact (⟨x, hx⟩ : A)]
    exact A.sub_mem hx (A.smul_mem _ Hβ.property)
  · intro hz
    let X : A := ⟨z, hz⟩
    let W : A := X - β.1 X • Hβ
    refine ⟨(W : C), W.property, ?_⟩
    change Lg (W : C) = z
    rw [hact W]
    have hW : β.1 W = -β.1 X := by
      change (β.1 : A →ₗ[ℂ] ℂ) (X - β.1 X • Hβ) = _
      rw [map_sub, map_smul, Weight.toLinear_apply, Weight.toLinear_apply, hvalue]
      change β.1 X - β.1 X * 2 = -β.1 X
      ring
    rw [hW]
    change (X : C) - β.1 X • (Hβ : C) - (-β.1 X) • (Hβ : C) = (X : C)
    rw [neg_smul]
    abel

/-- Every root of the actual inverse-image compact Cartan has an original
identity-component reflection representative and the constructed positive
coroot pairing, allowing a center in the compact Lie algebra.

Blueprint: unitary_shimura.compact_root_reflection
-/
theorem exists_identityComponent_compact_root_reflection_of_fixed_range
    (ρ : K →* Rˣ) (hρ : ContMDiff I 𝓘(ℝ, R) ∞ ρ) [Finite ρ.ker]
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [LieAlgebra.IsSemisimple ℝ L]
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
    let B : LinearMap.BilinForm ℝ (GroupLieAlgebra I K) :=
      (killingForm ℝ L).compl₁₂ d.toLinearMap d.toLinearMap
    ∀ β : A.root, ∃ (Hβ : A) (g : K) (s : ℝ),
      g ∈ connectedComponent (1 : K) ∧ 0 < s ∧ β.1 Hβ = 2 ∧
      (∀ X : A, complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) g)
        (X : ℂ ⊗[ℝ] GroupLieAlgebra I K) = (X : _) - β.1 X • (Hβ : _)) ∧
      A.map (complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) g)).toLieHom = A ∧
      ∀ X : A, B.baseChange ℂ (X : ℂ ⊗[ℝ] GroupLieAlgebra I K)
        (Hβ : ℂ ⊗[ℝ] GroupLieAlgebra I K) = (s : ℂ) * β.1 X := by
  dsimp only
  let : (b.comap d).IsCartanSubalgebra :=
    isCartanSubalgebra_comap_of_fixed_range θ hθ d hd hr b hcent
  let : (complexifiedLieSubalgebra (b.comap d)).IsCartanSubalgebra :=
    isCartanSubalgebra_complexifiedLieSubalgebra (b.comap d)
  intro β
  obtain ⟨u, v, _, Hβ, _, ht, he, hf, hvalue, s, hs, hpair⟩ :=
    exists_normalized_compact_root_triple_of_fixed_range θ hθ d hd hr b hcent β
  obtain ⟨g, hg, hact, hmap⟩ := exists_identityComponent_compact_root_reflection ρ hρ
    (b.comap d) (rootSpace_complexified_comap_eq_weightSpace d hd b) β u v Hβ ht he hf hvalue
  exact ⟨Hβ, g, s, hg, hs, hvalue, hact, hmap, hpair⟩

/-- A positive Cartan element gives one real linear functional positive on
all the constructed compact coroots, with their original group reflections.

Blueprint: unitary_shimura.compact_root_reflection
-/
theorem exists_compact_root_reflections_with_positive_functional
    (ρ : K →* Rˣ) (hρ : ContMDiff I 𝓘(ℝ, R) ∞ ρ) [Finite ρ.ker]
    {L J : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [LieAlgebra.IsSemisimple ℝ L]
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
    ∀ (β : J → A.root) (H₀ : A), (∀ j, 0 < ((β j).1 H₀).re) →
      ∃ (r : J → A) (g : J → K) (q : Module.Dual ℝ A), ∀ j,
        g j ∈ connectedComponent (1 : K) ∧ 0 < q (r j) ∧ (β j).1 (r j) = 2 ∧
        (∀ X : A, complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) (g j))
          (X : ℂ ⊗[ℝ] GroupLieAlgebra I K) = (X : _) - (β j).1 X • (r j : _)) ∧
        A.map (complexificationLieEquiv
          (LieGroups.lieAdjointEquiv (I := I) (g j))).toLieHom = A := by
  classical
  dsimp only
  let : (b.comap d).IsCartanSubalgebra :=
    isCartanSubalgebra_comap_of_fixed_range θ hθ d hd hr b hcent
  let : (complexifiedLieSubalgebra (b.comap d)).IsCartanSubalgebra :=
    isCartanSubalgebra_complexifiedLieSubalgebra (b.comap d)
  intro β H₀ hpositive
  let A := complexifiedLieSubalgebra (b.comap d)
  let B : LinearMap.BilinForm ℝ (GroupLieAlgebra I K) :=
    (killingForm ℝ L).compl₁₂ d.toLinearMap d.toLinearMap
  let q : Module.Dual ℝ A := Complex.reLm.comp
    ((((B.baseChange ℂ) (H₀ : ℂ ⊗[ℝ] GroupLieAlgebra I K)).restrictScalars ℝ).comp
      (A.incl.toLinearMap.restrictScalars ℝ))
  choose r g s hg hs hvalue hact hmap hpair using fun j ↦
    exists_identityComponent_compact_root_reflection_of_fixed_range ρ hρ
      θ hθ d hd hr b hcent (β j)
  refine ⟨r, g, q, fun j ↦ ⟨hg j, ?_, hvalue j, hact j, hmap j⟩⟩
  change 0 < ((B.baseChange ℂ) (H₀ : ℂ ⊗[ℝ] GroupLieAlgebra I K)
    (r j : ℂ ⊗[ℝ] GroupLieAlgebra I K)).re
  rw [hpair j H₀, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  exact mul_pos (hs j) (hpositive j)

end Langlands.RealCoveringGroups
