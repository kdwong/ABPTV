import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalIdealLongCorootComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalIdealWeylTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExceptionalIdealRootGeometry
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OddTypeBStronglyOrthogonal
import LanglandsLean.AlgebraicGroups.RootData.StandardTypeCoordinates

/-!
# Original ideal generators in odd B and G2

Home node: unitary_shimura.original_ideal_exceptional_comparisons.
All conjugating elements belong to the original connected compact group.
Draft: verification is deferred until all remaining proofs are written.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

local instance originalIdealExceptionalGeneratorRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {EG HG G EK HK K A : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] [T2Space G]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} [IK.Boundaryless]
  [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K]
  [T2Space K] [CompactSpace K] [ConnectedSpace K]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]

local notation "L" => GroupLieAlgebra IG G

local instance originalIdealExceptionalGeneratorTargetFinite : FiniteDimensional ℝ L := by
  change FiniteDimensional ℝ EG
  infer_instance

variable (p : K →* G) (hp : ContMDiff IK IG ∞ p)
  (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
  (θ : MulAut G) (hs : ContMDiff IG IG ∞ θ) (hi : ContMDiff IG IG ∞ θ.symm)
  (hpf : ∀ k, θ (p k) = p k)
  (hrange : LinearMap.range (LieGroups.homLieHom p hp).toLinearMap =
    (fixedLieSubalgebra (mulAutDifferential θ hs hi)).toSubmodule)
  (Q : LieIdeal ℝ (GroupLieAlgebra IG G)) [IsKilling ℝ Q] [LieAlgebra.IsSemisimple ℝ Q]
  (θQ : Q ≃ₗ⁅ℝ⁆ Q) (hCartan : IsCartanInvolution θQ)
  (hθincl : ∀ X : Q, (θQ X : GroupLieAlgebra IG G) =
    mulAutDifferential θ hs hi (X : GroupLieAlgebra IG G))
  (a : LieSubalgebra ℝ Q) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a Q]
  [(IsKilling.rootSystem a).IsIrreducible]
  (ha : ∀ H : a, θQ (H : Q) = -(H : Q))
  (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Q)
  (hφ : ∀ α, φ α ≠ 0)
  (he : ∀ α, φ α sl2E ∈ weightSpace Q (α.1 : a → ℝ))
  (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = θQ (φ α X))
  (b : LieSubalgebra ℝ Q) [b.IsCartanSubalgebra]
  (hcent : ∀ X : fixedLieSubalgebra θQ,
    (∀ Y ∈ b ⊓ fixedLieSubalgebra θQ, ⁅(X : Q), Y⁆ = 0) ↔ (X : Q) ∈ b)

set_option maxHeartbeats 800000 in
include hp hρ hρi hs hi hpf hrange hCartan hθincl ha hφ he hτ hcent in
/-- A spanning strongly orthogonal family meeting all root lengths gives
original compact conjugacy of every split generator to a noncompact coroot.

Blueprint: unitary_shimura.original_ideal_exceptional_comparisons
-/
theorem exists_compact_ideal_conjugates_generator_of_spanning_family
    (S : Finset a.root)
    (hS : (↑S : Set a.root).Pairwise (IsKilling.rootSystem a).IsStronglyOrthogonal)
    (hker : (⨅ j : S, LinearMap.ker (j.1.1 : a →ₗ[ℝ] ℝ)) = ⊥)
    (hselect : ∀ i : a.root, ∃ j ∈ S,
      ((IsKilling.rootSystem a).posRootForm ℤ).rootLength i =
        ((IsKilling.rootSystem a).posRootForm ℤ).rootLength j) (i : a.root) :
    let bC := complexifiedLieSubalgebra b
    let : bC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra b
    let : IsKilling ℂ (ℂ ⊗[ℝ] Q) := isKilling_complexification
    ∃ (k : K) (d : Q ≃ₗ⁅ℝ⁆ Q),
      (∀ X : Q, (d X : L) = LieGroups.lieAdjoint (I := IG) (p k) (X : L)) ∧
      ∃ β : bC.root, IsNoncompactImaginaryRoot bC (complexificationLieEquiv θQ) β ∧
        (((IsKilling.coroot β.1 : bC) : ℂ ⊗[ℝ] Q) =
            complexificationLieEquiv d (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ i)) ∨
          ((IsKilling.coroot β.1 : bC) : ℂ ⊗[ℝ] Q) =
            -complexificationLieEquiv d (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ i))) := by
  classical
  intro bC _ _
  let Z (j : a.root) := normalizedRootGenerator (φ j)
  obtain ⟨j, hj, hij⟩ := hselect i
  obtain ⟨c, b₁, hb₁, hsum, hb₁C, _, hc, hstable₁, hfix₁, _⟩ :=
    exists_cayley_realCartan_fixes_commonRootKernel a θQ ha S hS φ
      (fun j _ ↦ hφ j) (fun j _ ↦ he j) (fun j _ ↦ hτ j)
  let : b₁.IsCartanSubalgebra := hb₁
  have hbT : b₁.toSubmodule = Submodule.span ℝ (Z '' (↑S : Set a.root)) := by
    rw [hker, Submodule.map_bot, bot_sup_eq] at hsum
    exact hsum
  have hcent₁ (X : fixedLieSubalgebra θQ) :
      (∀ Y ∈ b₁ ⊓ fixedLieSubalgebra θQ, ⁅(X : Q), Y⁆ = 0) ↔ (X : Q) ∈ b₁ := by
    constructor
    · intro hX
      have hn : (X : Q) ∈ b₁.normalizer := by
        apply (b₁.mem_normalizer_iff (X : Q)).mpr
        intro Y hY
        have hYT : Y ∈ Submodule.span ℝ (Z '' (↑S : Set a.root)) := hbT ▸ hY
        have hYF : Y ∈ (b₁ ⊓ fixedLieSubalgebra θQ).toSubmodule := hfix₁.symm ▸ hYT
        rw [hX Y hYF]
        exact b₁.zero_mem
      rwa [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at hn
    · intro hX Y hY
      exact congrArg Subtype.val (trivial_lie_zero b₁ b₁ ⟨X, hX⟩ ⟨Y, hY.1⟩)
  obtain ⟨u, du, hdu, hub⟩ := exists_compact_maps_ideal_fundamentalCartan
    p hp ρ hρ hρi θ hs hi hpf hrange Q θQ hCartan hθincl b₁ b hcent₁ hcent
  have hcomm (X : Q) : θQ (du X) = du (θQ X) := by
    apply Subtype.ext
    rw [hθincl, hdu, hdu]
    change LieGroups.homLieDifferential (I := IG) (J := IG) θ.toMonoidHom
      (LieGroups.lieAdjoint (I := IG) (p u) (X : L)) = _
    rw [LieGroups.homLieDifferential_adjoint θ.toMonoidHom hs]
    change LieGroups.lieAdjoint (I := IG) (θ (p u))
        (mulAutDifferential θ hs hi (X : L)) =
      LieGroups.lieAdjoint (I := IG) (p u) (θQ X : L)
    rw [hpf u, ← hθincl]
  let aC := complexifiedLieSubalgebra a
  let : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  let t := aC.map c.toLieHom
  let : t.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
  let Θ := complexificationLieEquiv θQ
  let duC := complexificationLieEquiv du
  have htmap : t.map duC.toLieHom = bC := by
    change ((complexifiedLieSubalgebra a).map c.toLieHom).map
      (complexificationLieEquiv du).toLieHom = complexifiedLieSubalgebra b
    rw [← hb₁C, ← complexifiedLieSubalgebra_map_lieEquiv b₁ du, hub]
  have hstablet (X : t) : Θ (X : ℂ ⊗[ℝ] Q) ∈ t := by
    change complexificationLieEquiv θQ (X : ℂ ⊗[ℝ] Q) ∈
      (complexifiedLieSubalgebra a).map c.toLieHom
    rw [← hb₁C]
    exact complexificationLieEquiv_mem_complexifiedLieSubalgebra b₁ θQ hstable₁
      (by rw [hb₁C]; exact X.property)
  obtain ⟨F, _, hcorF, _, _⟩ := exists_cayleyCartan_rootEquiv_preserves_length a c
  have hcor : ((IsKilling.coroot (F j).1 : t) : ℂ ⊗[ℝ] Q) = Complex.I ⊗ₜ[ℝ] Z j :=
    (hcorF j).trans (hc j hj).1
  obtain ⟨_, hNC, _⟩ := noncompact_imaginary_root_of_normalized_cayley a θQ hCartan.1
    ha j (φ j) (hφ j) (he j) (hτ j) c (hc j hj).2 (F j) (hcorF j) hstablet
  obtain ⟨E, hcorE, _, _, hsign⟩ :=
    Langlands.RootData.exists_rootPairingEquiv_preserving_involution_signs
      t bC duC Θ (complexificationLieEquiv_commutes θQ du hcomm) htmap
  obtain ⟨w, hw⟩ := exists_compact_conjugates_ideal_generators_of_rootLength_eq
    p hp ρ hρ hρi θ hs hi hpf hrange Q θQ hθincl a ha φ hφ he hτ i j hij
  obtain ⟨dw, hdw⟩ := exists_ideal_adjoint_equiv_of_connected p hp ρ hρ hρi Q w
  have hweyl : dw (Z i) = Z j ∨ dw (Z i) = -Z j := by
    rcases hw with hw | hw
    · exact Or.inl (Subtype.ext ((hdw _).trans hw))
    · exact Or.inr (Subtype.ext ((hdw _).trans hw))
  let d := dw.trans du
  refine ⟨u * w, d, ?_, E.indexEquiv (F j), ?_, ?_⟩
  · intro X
    change (du (dw X) : L) = _
    rw [hdu, hdw, map_mul, LieGroups.lieAdjoint_mul, ContinuousLinearMap.comp_apply]
  · apply (isNoncompactImaginaryRoot_iff_rootSpace_sign bC Θ _).mpr
    simpa only [neg_one_smul] using (hsign (F j) (-1)).mp
      (by simpa only [neg_one_smul] using hNC)
  · rw [hcorE, hcor, complexificationLieEquiv_tmul, complexificationLieEquiv_tmul]
    change Complex.I ⊗ₜ[ℝ] du (Z j) = Complex.I ⊗ₜ[ℝ] du (dw (Z i)) ∨
      Complex.I ⊗ₜ[ℝ] du (Z j) = -(Complex.I ⊗ₜ[ℝ] du (dw (Z i)))
    rcases hweyl with hw | hw
    · exact Or.inl (by rw [hw])
    · exact Or.inr (by rw [hw, map_neg, TensorProduct.tmul_neg, neg_neg])

include hp hρ hρi hs hi hpf hrange hCartan hθincl ha hφ he hτ hcent in
/-- G2 provides the spanning family internally.

Blueprint: unitary_shimura.original_ideal_exceptional_comparisons
-/
theorem exists_compact_ideal_conjugates_g2_generator
    [(IsKilling.rootSystem a).IsG2] (i : a.root) :
    let bC := complexifiedLieSubalgebra b
    let : bC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra b
    let : IsKilling ℂ (ℂ ⊗[ℝ] Q) := isKilling_complexification
    ∃ (k : K) (d : Q ≃ₗ⁅ℝ⁆ Q),
      (∀ X : Q, (d X : L) = LieGroups.lieAdjoint (I := IG) (p k) (X : L)) ∧
      ∃ β : bC.root, IsNoncompactImaginaryRoot bC (complexificationLieEquiv θQ) β ∧
        (((IsKilling.coroot β.1 : bC) : ℂ ⊗[ℝ] Q) =
            complexificationLieEquiv d (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ i)) ∨
          ((IsKilling.coroot β.1 : bC) : ℂ ⊗[ℝ] Q) =
            -complexificationLieEquiv d (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ i))) := by
  classical
  obtain ⟨S, hS, hker, hselect⟩ := exists_g2_spanning_stronglyOrthogonal_family_intrinsic a
  exact exists_compact_ideal_conjugates_generator_of_spanning_family
    p hp ρ hρ hρi θ hs hi hpf hrange Q θQ hCartan hθincl a ha φ hφ he hτ
      b hcent S hS hker hselect i

include hp hρ hρi hs hi hpf hrange hCartan hθincl ha hφ he hτ hcent in
/-- Odd B provides both its canonical coordinates and the spanning family internally.

Blueprint: unitary_shimura.original_ideal_exceptional_comparisons
-/
theorem exists_compact_ideal_conjugates_odd_b_generator
    (Δ : (IsKilling.rootSystem a).Base) {m : ℕ} (hm : 0 < m)
    (ht : TauCeti.HasCartanType (IsKilling.rootSystem a) Δ (.B (2 * m + 1)))
    (i : a.root) :
    let bC := complexifiedLieSubalgebra b
    let : bC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra b
    let : IsKilling ℂ (ℂ ⊗[ℝ] Q) := isKilling_complexification
    ∃ (k : K) (d : Q ≃ₗ⁅ℝ⁆ Q),
      (∀ X : Q, (d X : L) = LieGroups.lieAdjoint (I := IG) (p k) (X : L)) ∧
      ∃ β : bC.root, IsNoncompactImaginaryRoot bC (complexificationLieEquiv θQ) β ∧
        (((IsKilling.coroot β.1 : bC) : ℂ ⊗[ℝ] Q) =
            complexificationLieEquiv d (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ i)) ∨
          ((IsKilling.coroot β.1 : bC) : ℂ ⊗[ℝ] Q) =
            -complexificationLieEquiv d (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ i))) := by
  classical
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨coords, scale, hscale, hroots, hform⟩ :=
    Langlands.RootData.exists_canonical_coordinates_of_hasCartanType_B_odd
      (IsKilling.rootSystem a) Δ hm ht
  obtain ⟨S, _, _, _, hS, hker, _, hselect⟩ :=
    exists_stronglyOrthogonal_family_with_short_of_rootSetB_odd
      a coords scale hscale (by
        intro i j
        by_cases hij : i = j <;> simpa only [hij, ↓reduceIte] using hform i j) hroots
  exact exists_compact_ideal_conjugates_generator_of_spanning_family
    p hp ρ hρ hρi θ hs hi hpf hrange Q θQ hCartan hθincl a ha φ hφ he hτ
      b hcent S hS hker hselect i

end Langlands.RealCoveringGroups
