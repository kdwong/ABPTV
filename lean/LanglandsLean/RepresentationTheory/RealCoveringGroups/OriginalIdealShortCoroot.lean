import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalIdealShortGenerator

/-!
# Compact strictly short coroots in an original ideal

Home node: unitary_shimura.original_ideal_short_coroot.
The root is pulled back by an actual original compact Cartan conjugacy.
The signed half bracket is rotated by another original compact element.
Draft: verification is deferred until all remaining proofs are written.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

local instance originalIdealShortCorootRegularity :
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

local instance originalIdealShortCorootTargetFinite : FiniteDimensional ℝ L := by
  change FiniteDimensional ℝ EG
  infer_instance

set_option maxHeartbeats 1500000 in
/-- Every compact strictly short coroot of the prescribed fundamental
Cartan of an original ideal is compared with an original normalized split
generator by an original compact adjoint action, under the constructed family.

Blueprint: unitary_shimura.original_ideal_short_coroot
-/
theorem exists_compact_ideal_conjugates_compact_short_coroot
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
    ∀ δ : bC.root,
      IsCompactImaginaryRoot bC (complexificationLieEquiv θQ) δ →
      (∃ η, ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength δ <
        ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength η) →
      ∃ α : a.root,
        ((IsKilling.rootSystem a).posRootForm ℤ).rootLength α =
          ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength δ ∧
        ∃ (k : K) (d : Q ≃ₗ⁅ℝ⁆ Q),
          (∀ X : Q, (d X : L) = LieGroups.lieAdjoint (I := IG) (p k) (X : L)) ∧
          (((IsKilling.coroot δ.1 : bC) : ℂ ⊗[ℝ] Q) =
              complexificationLieEquiv d (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α)) ∨
            ((IsKilling.coroot δ.1 : bC) : ℂ ⊗[ℝ] Q) =
              -complexificationLieEquiv d (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α))) := by
  classical
  intro bC _ _ δ hδ hδshort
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
  obtain ⟨η, rfl⟩ := E.indexEquiv.surjective δ
  have hηcomp : ∀ X ∈ rootSpace t (η.1 : t → ℂ), Θ X = X := by
    simpa only [one_smul] using (hsign η 1).mpr
      (by simpa only [one_smul] using hδ.2)
  have hηImag : ∀ H : t, ∃ H' : t, Θ (H : ℂ ⊗[ℝ] Q) = (H' : ℂ ⊗[ℝ] Q) ∧
      η.1 H' = η.1 H := by
    obtain ⟨X, hX, hXne⟩ := η.1.exists_ne_zero
    intro H
    let H' : t := ⟨Θ (H : ℂ ⊗[ℝ] Q), hstablet H⟩
    refine ⟨H', rfl, ?_⟩
    have h := congrArg Θ (IsKilling.lie_eq_smul_of_mem_rootSpace hX H)
    change Θ ⁅(H : ℂ ⊗[ℝ] Q), X⁆ = Θ (η.1 H • X) at h
    rw [Θ.map_lie, map_smul, hηcomp X hX] at h
    have h' : ⁅Θ (H : ℂ ⊗[ℝ] Q), X⁆ = η.1 H' • X :=
      IsKilling.lie_eq_smul_of_mem_rootSpace hX H'
    exact smul_left_injective ℂ hXne (h'.symm.trans h)
  have hηshort : ∃ γ : t.root, ((IsKilling.rootSystem t).posRootForm ℤ).rootLength η <
      ((IsKilling.rootSystem t).posRootForm ℤ).rootLength γ := by
    obtain ⟨γ, hγ⟩ := hδshort
    obtain ⟨γ, rfl⟩ := E.indexEquiv.surjective γ
    exact ⟨γ, by simpa only [hlength η, hlength γ] using hγ⟩
  obtain ⟨α, γ, hαlen, hfix, hsq, hsame⟩ :=
    exists_compact_short_coroot_eq_signed_half_bracket_of_cayley a θQ hCartan ha φ hφ he hτ
      S hS hmax c hcU (fun j hj ↦ (hc j hj).1) (fun j hj ↦ (hc j hj).2)
        hstablet η hηImag hηcomp hηshort
  obtain ⟨v, dv, hdv, _, hrot⟩ := exists_compact_ideal_adjoint_eq_half_bracket
    p hp ρ hρ hρi θ hs hi hpf hrange Q θQ hθincl (Z γ) (Z α) hfix hsq
  let d := dv.trans du
  let k := u * v
  have hd (X : Q) : (d X : L) = LieGroups.lieAdjoint (I := IG) (p k) (X : L) := by
    change (du (dv X) : L) = _
    rw [hdu, hdv, show k = u * v from rfl, map_mul,
      LieGroups.lieAdjoint_mul, ContinuousLinearMap.comp_apply]
  refine ⟨α, hαlen.trans (hlength η), k, d, hd, ?_⟩
  have hrotC : complexificationLieEquiv dv (Complex.I ⊗ₜ[ℝ] Z α) =
      Complex.I ⊗ₜ[ℝ] ((2⁻¹ : ℝ) • ⁅Z γ, Z α⁆) := by
    rw [complexificationLieEquiv_tmul, hrot]
  have hcompC : duC (complexificationLieEquiv dv (Complex.I ⊗ₜ[ℝ] Z α)) =
      complexificationLieEquiv d (Complex.I ⊗ₜ[ℝ] Z α) := by
    simp only [complexificationLieEquiv_tmul]
    rfl
  rcases hsame with hsame | hsame
  · exact Or.inl ((hcorE η).trans ((congrArg duC hsame).trans (by rw [← hrotC, hcompC])))
  · refine Or.inr ((hcorE η).trans ((congrArg duC hsame).trans ?_))
    rw [map_neg, ← hrotC, hcompC]

end Langlands.RealCoveringGroups
