import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalIdealLongCorootComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalIdealWeylTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SelectedShortRootPlane

/-!
# Strictly short split generators and compact coroots in an ideal

Home node: unitary_shimura.original_ideal_short_generator.
The Cayley and short-string constructions occur in the original ideal;
all three conjugating elements belong to the original compact group.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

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

attribute [local instance] finiteDimensionalGroupLieAlgebra

set_option maxHeartbeats 6000000 in
/-- Conjugacy in both directions between strictly short split generators
and compact strictly short imaginary coroots. Both directions use the
same conjugacy from the simultaneous Cayley Cartan to the given Cartan.

Blueprint: unitary_shimura.original_ideal_short_generator unitary_shimura.original_ideal_short_coroot
-/
theorem compact_ideal_short_generator_coroot_correspondence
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
    (∀ ξ : a.root,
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
              -complexificationLieEquiv d (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ ξ)))) ∧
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
  intro bC _ _
  let Z (j : a.root) := normalizedRootGenerator (φ j)
  obtain ⟨c, b₁, hb₁, _, hb₁C, hcU, hc, hstable₁, hfix₁, _⟩ :=
    exists_cayley_realCartan_fixes_commonRootKernel a θQ ha S hS φ
      (fun j _ ↦ hφ j) (fun j _ ↦ he j) (fun j _ ↦ hτ j)
  let : b₁.IsCartanSubalgebra := hb₁
  have hcentral₁ := centralizes_fixedPart_iff_mem_of_spanning_family θQ b₁ Z S hfix₁ hself
  obtain ⟨u, du, hdu, hub⟩ := exists_compact_maps_ideal_fundamentalCartan
    p hp ρ hρ hρi θ hs hi hpf hrange Q θQ hCartan hθincl b₁ b hcentral₁ hcent
  have hcomm := commutes_of_original_ideal_adjoint θ hs hi Q θQ hθincl (hpf u) du hdu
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
  constructor
  · intro ξ hshort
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
    refine (exists_compact_ideal_adjoint_eq_half_bracket
      p hp ρ hρ hρi θ hs hi hpf hrange Q θQ hθincl (Z γ) (Z α) hfixγ hsq).elim
        fun v h ↦ h.elim fun dv hv ↦ ?_
    obtain ⟨hdv, _, hrot⟩ := hv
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
  · intro δ hδ hδshort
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
    refine (exists_compact_ideal_adjoint_eq_half_bracket
      p hp ρ hρ hρi θ hs hi hpf hrange Q θQ hθincl (Z γ) (Z α) hfix hsq).elim
        fun v h ↦ h.elim fun dv hv ↦ ?_
    obtain ⟨hdv, _, hrot⟩ := hv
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
