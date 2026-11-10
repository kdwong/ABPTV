import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalIdealLongCorootComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalIdealWeylTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SelectedShortRootPlane
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactShortCoroot

/-!
# Strictly short split generators in an original ideal

Home node: unitary_shimura.original_ideal_short_generator.
The Cayley and short-string constructions occur in the original ideal;
all three conjugating elements belong to the original compact group.
Draft: verification is deferred until all remaining proofs are written.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

local instance originalIdealShortGeneratorRegularity :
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

local instance originalIdealShortGeneratorTargetFinite : FiniteDimensional ℝ L := by
  change FiniteDimensional ℝ EG
  infer_instance

set_option maxHeartbeats 1500000 in
/-- The original compact group conjugates every prescribed strictly short
generator in an original ideal to a compact strictly short imaginary coroot
at its prescribed fundamental Cartan, under the constructed all-long family.

Blueprint: unitary_shimura.original_ideal_short_generator
-/
theorem exists_compact_ideal_conjugates_short_generator
    (p : K →* G) (hp : ContMDiff IK IG ∞ p)
    (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
    (θ : MulAut G) (hs : ContMDiff IG IG ∞ θ) (hi : ContMDiff IG IG ∞ θ.symm)
    (hpf : ∀ k, θ (p k) = p k)
    (hrange : LinearMap.range (LieGroups.homLieHom p hp).toLinearMap =
      (fixedLieSubalgebra (mulAutDifferential θ hs hi)).toSubmodule)
    (Q : LieIdeal ℝ L) [IsKilling ℝ Q] [LieAlgebra.IsSemisimple ℝ Q]
    (θQ : Q ≃ₗ⁅ℝ⁆ Q) (hCartan : IsCartanInvolution θQ)
    (hθincl : ∀ X : Q, (θQ X : L) = mulAutDifferential θ hs hi (X : L))
    (a : LieSubalgebra ℝ Q) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a Q]
    [(IsKilling.rootSystem a).IsNotG2]
    (ha : ∀ H : a, θQ (H : Q) = -(H : Q))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Q)
    (hφ : ∀ α, φ α ≠ 0)
    (he : ∀ α, φ α sl2E ∈ weightSpace Q (α.1 : a → ℝ))
    (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = θQ (φ α X))
    (S : Finset a.root) (hS : (↑S : Set a.root).Pairwise
      (IsKilling.rootSystem a).IsStronglyOrthogonal)
    (hmax : ∀ j ∈ S, ∀ δ, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength δ ≤
      ((IsKilling.rootSystem a).posRootForm ℤ).rootLength j)
    (hself : ∀ X : fixedLieSubalgebra θQ,
      (∀ j ∈ S, ⁅normalizedRootGenerator (φ j), (X : Q)⁆ = 0) →
        (X : Q) ∈ Submodule.span ℝ
          ((fun j ↦ normalizedRootGenerator (φ j)) '' (↑S : Set a.root)))
    (b : LieSubalgebra ℝ Q) [b.IsCartanSubalgebra]
    (hcent : ∀ X : fixedLieSubalgebra θQ,
      (∀ Y ∈ b ⊓ fixedLieSubalgebra θQ, ⁅(X : Q), Y⁆ = 0) ↔ (X : Q) ∈ b) :
    let bC := complexifiedLieSubalgebra b
    let : bC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra b
    let : IsKilling ℂ (ℂ ⊗[ℝ] Q) := isKilling_complexification
    ∀ ξ : a.root,
      (∃ η, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength ξ <
        ((IsKilling.rootSystem a).posRootForm ℤ).rootLength η) →
      ∃ δ : bC.root,
        IsCompactImaginaryRoot bC (complexificationLieEquiv θQ) δ ∧
        (∃ η, ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength δ <
          ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength η) ∧
        ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength δ =
          ((IsKilling.rootSystem a).posRootForm ℤ).rootLength ξ ∧
        ∃ (k : K) (d : Q ≃ₗ⁅ℝ⁆ Q),
          (∀ X : Q, (d X : L) = LieGroups.lieAdjoint (I := IG) (p k) (X : L)) ∧
          (((IsKilling.coroot δ.1 : bC) : ℂ ⊗[ℝ] Q) =
              complexificationLieEquiv d (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ ξ)) ∨
            ((IsKilling.coroot δ.1 : bC) : ℂ ⊗[ℝ] Q) =
              -complexificationLieEquiv d (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ ξ))) := by
  classical
  intro bC _ _ ξ hshort
  let Z (j : a.root) := normalizedRootGenerator (φ j)
  obtain ⟨c, b₁, hb₁, _, hb₁C, hcU, hc, hstable₁, hfix₁, _⟩ :=
    exists_cayley_realCartan_fixes_commonRootKernel a θQ ha S hS φ
      (fun j _ ↦ hφ j) (fun j _ ↦ he j) (fun j _ ↦ hτ j)
  let : b₁.IsCartanSubalgebra := hb₁
  have hcentral₁ (X : fixedLieSubalgebra θQ) :
      (∀ Y ∈ b₁ ⊓ fixedLieSubalgebra θQ, ⁅(X : Q), Y⁆ = 0) ↔ (X : Q) ∈ b₁ := by
    constructor
    · intro hX
      let W := Submodule.span ℝ (Z '' (↑S : Set a.root))
      have hXW : (X : Q) ∈ W := hself X (by
        intro j hj
        have hjW : Z j ∈ W := Submodule.subset_span ⟨j, hj, rfl⟩
        have hjb : Z j ∈ (b₁ ⊓ fixedLieSubalgebra θQ).toSubmodule := hfix₁.symm ▸ hjW
        rw [← lie_skew, hX _ hjb, neg_zero])
      have hXF : (X : Q) ∈ (b₁ ⊓ fixedLieSubalgebra θQ).toSubmodule :=
        hfix₁.symm ▸ hXW
      exact (show (X : Q) ∈ b₁ ∧ (X : Q) ∈ fixedLieSubalgebra θQ from hXF).1
    · intro hX Y hY
      exact congrArg Subtype.val (trivial_lie_zero b₁ b₁ ⟨X, hX⟩ ⟨Y, hY.1⟩)
  obtain ⟨u, du, hdu, hub⟩ := exists_compact_maps_ideal_fundamentalCartan
    p hp ρ hρ hρi θ hs hi hpf hrange Q θQ hCartan hθincl b₁ b hcentral₁ hcent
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
  let duC := complexificationLieEquiv du
  let Θ := complexificationLieEquiv θQ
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
  obtain ⟨E, hcorE, _, hlength, hsign⟩ :=
    Langlands.RootData.exists_rootPairingEquiv_preserving_involution_signs
      t bC duC Θ (complexificationLieEquiv_commutes θQ du hcomm) htmap
  obtain ⟨α, γ, q₁, hq₁, q₂, hq₂, hq₁q₂, hαlen, hγlen,
      hq₁Root, hq₂Root, hq₁γ, hq₂γ, hq₁α, hq₂α, hαq₁, hαq₂⟩ :=
    exists_short_string_in_selfCentralizing_maximal_family a θQ ha φ hφ he hτ
      S hS hmax hself ξ hshort
  obtain ⟨β, hcorβ, _, hcompβ, hβlen⟩ :=
    exists_compact_imaginary_short_coroot_of_normalized_cayley a θQ hCartan ha φ hφ he hτ
      ((IsKilling.rootSystem a).posRootForm ℤ) S hS hmax γ α q₁ q₂
        hq₁ hq₂ hq₁q₂ hq₁Root hq₂Root hq₁γ hq₂γ hq₁α hq₂α hαq₁ hαq₂
        c hcU (fun j hj ↦ (hc j hj).1) (fun j hj ↦ (hc j hj).2) hstablet
  obtain ⟨r, s, hr, hs', hbr, hsq, _⟩ :=
    exists_brackets_normalizedShortGenerators_both a θQ hCartan ha φ hφ he hτ γ α q₁ q₂
      hq₁Root hq₂Root hq₁γ hq₂γ hq₁α hq₂α hαq₁ hαq₂
  have hfixγ : θQ (Z γ) = Z γ := by
    simpa only [Z, normalizedRootGenerator, sl2NegativeTranspose_compactGenerator] using
      (hτ γ sl2CompactGenerator).symm
  obtain ⟨v, dv, hdv, _, hrot⟩ := exists_compact_ideal_adjoint_eq_half_bracket
    p hp ρ hρ hρi θ hs hi hpf hrange Q θQ hθincl (Z γ) (Z α) hfixγ hsq
  obtain ⟨w, hweyl⟩ := exists_compact_conjugates_ideal_generators_of_rootLength_eq
    p hp ρ hρ hρi θ hs hi hpf hrange Q θQ hθincl a ha φ hφ he hτ ξ α hαlen.symm
  obtain ⟨dw, hdw⟩ := exists_ideal_adjoint_equiv_of_connected p hp ρ hρ hρi Q w
  have hweyl' : dw (Z ξ) = Z α ∨ dw (Z ξ) = -Z α := by
    rcases hweyl with hweyl | hweyl
    · exact Or.inl (Subtype.ext ((hdw _).trans hweyl))
    · exact Or.inr (Subtype.ext ((hdw _).trans hweyl))
  let d := (dw.trans dv).trans du
  let k := u * v * w
  have hd (X : Q) : (d X : L) = LieGroups.lieAdjoint (I := IG) (p k) (X : L) := by
    change (du (dv (dw X)) : L) = _
    rw [hdu, hdv, hdw]
    have hprod : p (u * v * w) = (p u * p v) * p w := by
      rw [p.map_mul, p.map_mul]
    calc
      LieGroups.lieAdjoint (I := IG) (p u)
          (LieGroups.lieAdjoint (I := IG) (p v)
            (LieGroups.lieAdjoint (I := IG) (p w) (X : L))) =
          LieGroups.lieAdjoint (I := IG) (p u * p v)
            (LieGroups.lieAdjoint (I := IG) (p w) (X : L)) :=
        congrArg (fun F : L →L[ℝ] L ↦ F (LieGroups.lieAdjoint (I := IG) (p w) (X : L)))
          (LieGroups.lieAdjoint_mul (I := IG) (p u) (p v)).symm
      _ = LieGroups.lieAdjoint (I := IG) ((p u * p v) * p w) (X : L) :=
        congrArg (fun F : L →L[ℝ] L ↦ F (X : L))
          (LieGroups.lieAdjoint_mul (I := IG) (p u * p v) (p w)).symm
      _ = LieGroups.lieAdjoint (I := IG) (p k) (X : L) :=
        congrArg (fun g : G ↦ LieGroups.lieAdjoint (I := IG) g (X : L)) hprod.symm
  have hlen : ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength (E.indexEquiv β) =
      ((IsKilling.rootSystem a).posRootForm ℤ).rootLength ξ :=
    (hlength β).symm.trans (hβlen.trans hαlen)
  have hshort' : ∃ η : bC.root,
      ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength (E.indexEquiv β) <
        ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength η := by
    obtain ⟨η, hη⟩ := hshort
    obtain ⟨F, _, _, _, hlenF⟩ := exists_cayleyCartan_rootEquiv_preserves_length a c
    refine ⟨E.indexEquiv (F η), ?_⟩
    calc
      ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength (E.indexEquiv β) =
          ((IsKilling.rootSystem a).posRootForm ℤ).rootLength ξ := hlen
      _ < ((IsKilling.rootSystem a).posRootForm ℤ).rootLength η := hη
      _ = ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength (E.indexEquiv (F η)) :=
        (hlenF η).trans (hlength (F η))
  refine ⟨E.indexEquiv β, ?_, hshort', hlen, k, d, hd, ?_⟩
  · apply (isCompactImaginaryRoot_iff_rootSpace_sign bC Θ _).mpr
    simpa only [one_smul] using (hsign β 1).mp
      (by simpa only [one_smul] using hcompβ)
  · have hcor' : ((IsKilling.coroot (E.indexEquiv β).1 : bC) : ℂ ⊗[ℝ] Q) =
        Complex.I ⊗ₜ[ℝ] du ((2⁻¹ : ℝ) • ⁅Z γ, Z α⁆) := by
      rw [hcorE β, hcorβ, complexificationLieEquiv_tmul]
    rw [hcor', complexificationLieEquiv_tmul]
    change _ = Complex.I ⊗ₜ[ℝ] du (dv (dw (Z ξ))) ∨
      _ = -(Complex.I ⊗ₜ[ℝ] du (dv (dw (Z ξ))))
    rcases hweyl' with hw | hw
    · exact Or.inl (by rw [hw, hrot])
    · exact Or.inr (by rw [hw, map_neg, hrot, map_neg, TensorProduct.tmul_neg, neg_neg])

end Langlands.RealCoveringGroups
