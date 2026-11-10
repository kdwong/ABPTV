import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactShortCoroot
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupAdjointCubic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactAdjointConjugacy
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringDifferential

/-!
# Imaginary coroot comparison in the original central double cover

The original covering differential identifies the two tangent Lie algebras.
The compact subgroup is the inverse image of the fixed subgroup downstairs.
The finite-kernel pullback of a faithful representation of the base group
suffices for the compact adjoint rotations and fundamental Cartan conjugacy.

Home nodes: `unitary_shimura.compact_short_coroot_of_cayley` and
`unitary_shimura.highest_weight_spectral_comparison`.
-/

noncomputable section

open scoped ContDiff Manifold TensorProduct Matrix Matrix.Norms.Operator
open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance {G E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :=
  inferInstanceAs (FiniteDimensional ℝ E)

set_option backward.isDefEq.respectTransparency false in
private theorem cartanInvolution_of_intertwining_lieEquiv
    {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁] [FiniteDimensional ℝ L₁]
    [LieAlgebra.IsSemisimple ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] [FiniteDimensional ℝ L₂]
    [LieAlgebra.IsSemisimple ℝ L₂]
    (e : L₁ ≃ₗ⁅ℝ⁆ L₂) (ϑ : L₁ ≃ₗ⁅ℝ⁆ L₁) (θ : L₂ ≃ₗ⁅ℝ⁆ L₂)
    (hθ : IsCartanInvolution θ) (he : ∀ x, e (ϑ x) = θ (e x)) :
    IsCartanInvolution ϑ := by
  constructor
  · intro x
    exact e.injective ((he (ϑ x)).trans ((congrArg θ (he x)).trans (hθ.1 (e x))))
  · intro x hx
    have hxe : e x ≠ 0 := fun hz ↦ hx (e.injective (hz.trans e.map_zero.symm))
    have h := hθ.2 (e x) hxe
    change 0 < -killingForm ℝ L₂ (e x) (θ (e x)) at h
    change 0 < -killingForm ℝ L₁ x (ϑ x)
    rw [← LieAlgebra.killingForm_of_equiv_apply e x (ϑ x), he]
    exact h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The compact quarter-angle rotation lies in the identity component of the original
inverse-image fixed subgroup. A faithful representation is required only downstairs.

Blueprint: unitary_shimura.compact_short_coroot_of_cayley
-/
theorem exists_preimageIdentity_adjoint_eq_half_bracket_of_square
    {G D E F : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F D] [LieGroup 𝓘(ℝ, F) ∞ D]
    (C : RealCoveringGroup.AlgebraicDoubleCover D G)
    (hC : IsLieGroupDoubleCover (IG := 𝓘(ℝ, F)) (IE := 𝓘(ℝ, E)) C)
    (θ : MulAut D) (hs : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ θ)
    (hi : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ θ.symm)
    {n : ℕ} (ρ : D →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hρ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ ρ)
    (hρi : Function.Injective ρ)
    (Z X : GroupLieAlgebra 𝓘(ℝ, E) G)
    (hZ : mulAutDifferential θ hs hi (doubleCoverDifferential hC Z) =
      doubleCoverDifferential hC Z)
    (hXX : ⁅Z, ⁅Z, X⁆⁆ = (-4 : ℝ) • X) :
    ∃ u : C.preimage (cartanFixedSubgroup θ),
      u ∈ connectedComponent (1 : C.preimage (cartanFixedSubgroup θ)) ∧
      LieGroups.lieAdjoint (I := 𝓘(ℝ, E)) (u : G) X = (2⁻¹ : ℝ) • ⁅Z, X⁆ := by
  let I := 𝓘(ℝ, E)
  let J := 𝓘(ℝ, F)
  let L := GroupLieAlgebra I G
  let e := doubleCoverDifferential hC
  let ϑ := mulAutDifferential θ hs hi
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  let : CompleteSpace (Matrix (Fin n) (Fin n) ℝ) := FiniteDimensional.complete ℝ _
  let : Finite C.proj.ker := proj_ker_finite C
  let r := ρ.comp C.proj
  have hr : ContMDiff I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ r := hρ.comp hC.2
  let : Finite r.ker := by
    change Finite (ρ.comp C.proj).ker
    rw [MonoidHom.ker_comp_of_injective C.proj ρ hρi]
    infer_instance
  let Y : L := (2⁻¹ : ℝ) • Z
  have hY : ϑ (e Y) = e Y := by
    dsimp only [Y]
    rw [map_smul, map_smul, hZ]
  have hYX : ⁅Y, ⁅Y, X⁆⁆ = -X := by
    dsimp only [Y]
    rw [smul_lie, smul_lie, lie_smul, hXX]
    module
  have hCube : ⁅Y, ⁅Y, ⁅Y, X⁆⁆⁆ = -⁅Y, X⁆ := by rw [hYX, lie_neg]
  let K := C.preimage (cartanFixedSubgroup θ)
  let p (t : ℝ) := lieGroupExp (I := I) (t • Y)
  have hproj (t : ℝ) : C.proj (p t) = lieGroupExp (I := J) (t • e Y) := by
    rw [show p t = lieGroupExp (I := I) (t • Y) from rfl,
      lieGroupExp_naturality C.proj hC.2]
    change lieGroupExp (I := J) (e (t • Y)) = _
    rw [map_smul]
  have hp (t : ℝ) : p t ∈ K := by
    change C.proj (p t) ∈ cartanFixedSubgroup θ
    apply (mem_cartanFixedSubgroup θ (C.proj (p t))).mpr
    rw [hproj]
    have h := lieGroupExp_naturality θ.toMonoidHom hs (t • e Y)
    change θ (lieGroupExp (I := J) (t • e Y)) =
      lieGroupExp (I := J) (ϑ (t • e Y)) at h
    have hscale : ϑ (t • e Y) = t • e Y :=
      (ϑ.map_smul t (e Y)).trans (congrArg (fun z : GroupLieAlgebra J D ↦ t • z) hY)
    exact h.trans (congrArg (fun z : GroupLieAlgebra J D ↦ lieGroupExp (I := J) z) hscale)
  let q (t : ℝ) : K := ⟨p t, hp t⟩
  have hq : Continuous q := (contMDiff_lieGroupExp_smul (I := I) Y).continuous.subtype_mk _
  have hq₀ : q 0 = 1 := Subtype.ext (by simp [q, p, lieGroupExp_zero])
  have hpi : Real.pi / 2 ∈ connectedComponent (0 : ℝ) := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.mem_univ _
  refine ⟨q (Real.pi / 2), ?_, ?_⟩
  · simpa only [hq₀] using hq.mapsTo_connectedComponent 0 hpi
  · change LieGroups.lieAdjoint (I := I) (lieGroupExp (I := I) ((Real.pi / 2) • Y)) X = _
    rw [lieAdjoint_lieGroupExp_smul_eq_of_cubic_of_finite_ker r hr Y X hCube,
      Real.sin_pi_div_two, Real.cos_pi_div_two, hYX, one_smul, sub_zero, one_smul]
    dsimp only [Y]
    rw [smul_lie]
    abel


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- Every compact imaginary strictly short coroot at the supplied all-long Cayley Cartan
is conjugate, up to sign, to a same-length normalized split generator in the original
central double cover. A faithful representation is required only of the base group.

Blueprint: unitary_shimura.compact_short_coroot_of_cayley
-/
theorem exists_preimageIdentity_conjugates_compact_short_coroot_of_cayley
    {G D E F : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F D] [LieGroup 𝓘(ℝ, F) ∞ D]
    (C : RealCoveringGroup.AlgebraicDoubleCover D G)
    (hC : IsLieGroupDoubleCover (IG := 𝓘(ℝ, F)) (IE := 𝓘(ℝ, E)) C)
    (θ : MulAut D) (hs : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ θ)
    (hi : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ θ.symm)
    {n : ℕ} (ρ : D →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hρ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ ρ)
    (hρi : Function.Injective ρ)
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, F) D)]
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)]
    (hθ : IsCartanInvolution (mulAutDifferential θ hs hi))
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, E) G)]
    [(IsKilling.rootSystem a).IsNotG2]
    (ϑ : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G)
    (hϑ : ∀ x, doubleCoverDifferential hC (ϑ x) =
      mulAutDifferential θ hs hi (doubleCoverDifferential hC x))
    (ha : ∀ h : a, ϑ (h : GroupLieAlgebra 𝓘(ℝ, E) G) = -(h : GroupLieAlgebra 𝓘(ℝ, E) G))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace (GroupLieAlgebra 𝓘(ℝ, E) G) (j.1 : a → ℝ))
    (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = ϑ (φ j X))
    (S : Finset a.root) (hS : (↑S : Set a.root).Pairwise
      (IsKilling.rootSystem a).IsStronglyOrthogonal)
    (hmax : ∀ j ∈ S, ∀ δ, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength δ ≤
      ((IsKilling.rootSystem a).posRootForm ℤ).rootLength j)
    (c : (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G))
    (hcU : ∀ w ∈ (⨅ j : S, LinearMap.ker (j.1.1 : a →ₗ[ℝ] ℝ)),
      c ((1 : ℂ) ⊗ₜ[ℝ] (w : GroupLieAlgebra 𝓘(ℝ, E) G)) =
        (1 : ℂ) ⊗ₜ[ℝ] (w : GroupLieAlgebra 𝓘(ℝ, E) G))
    (hcH : ∀ j ∈ S, c ((1 : ℂ) ⊗ₜ[ℝ] ((IsKilling.coroot j.1 : a) : GroupLieAlgebra 𝓘(ℝ, E) G)) =
      Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ j))
    (hcE : ∀ j ∈ S, c ((1 : ℂ) ⊗ₜ[ℝ] φ j sl2E) = (1 : ℂ) ⊗ₜ[ℝ] φ j sl2E +
      Complex.I ⊗ₜ[ℝ] ((IsKilling.coroot j.1 : a) : GroupLieAlgebra 𝓘(ℝ, E) G) +
        (1 : ℂ) ⊗ₜ[ℝ] φ j sl2F) :
    let aC := complexifiedLieSubalgebra a
    letI : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
    let bC := aC.map c.toLieHom
    letI : bC.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
    letI : IsKilling ℂ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) := isKilling_complexification
    (∀ z : bC, complexificationLieEquiv ϑ (z : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) ∈ bC) →
      ∀ δ : bC.root,
        (∀ z : bC, ∃ z' : bC,
          complexificationLieEquiv (ϑ) (z : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) =
            (z' : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) ∧ δ.1 z' = δ.1 z) →
        (∀ y ∈ rootSpace bC (δ.1 : bC → ℂ),
          complexificationLieEquiv (ϑ) y = y) →
        (∃ η : bC.root, ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength δ <
          ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength η) →
        ∃ α : a.root,
          ((IsKilling.rootSystem a).posRootForm ℤ).rootLength α =
            ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength δ ∧
          ∃ k : C.preimage (cartanFixedSubgroup θ),
            k ∈ connectedComponent (1 : C.preimage (cartanFixedSubgroup θ)) ∧
            (((IsKilling.coroot δ.1 : bC) : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) =
              complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, E)) (k : G))
                (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α)) ∨
            ((IsKilling.coroot δ.1 : bC) : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) =
              -complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, E)) (k : G))
                (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α))) := by
  intro aC bC hstable δ hδImag hδC hδshort
  let L := GroupLieAlgebra 𝓘(ℝ, E) G
  let haC : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  let hbC : bC.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
  let hKC : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
  let e := doubleCoverDifferential hC
  have hCartan : IsCartanInvolution ϑ :=
    cartanInvolution_of_intertwining_lieEquiv e ϑ (mulAutDifferential θ hs hi) hθ hϑ
  obtain ⟨α, γ, hαlen, hfix, hsq, hsame⟩ :=
    exists_compact_short_coroot_eq_signed_half_bracket_of_cayley a ϑ hCartan ha φ hφ he hτ
      S hS hmax c hcU hcH hcE hstable δ hδImag hδC hδshort
  have hZ : mulAutDifferential θ hs hi (e (normalizedRootGenerator (φ γ))) =
      e (normalizedRootGenerator (φ γ)) :=
    (hϑ (normalizedRootGenerator (φ γ))).symm.trans (congrArg e hfix)
  obtain ⟨k, hk, hrot⟩ := exists_preimageIdentity_adjoint_eq_half_bracket_of_square
    C hC θ hs hi ρ hρ hρi (normalizedRootGenerator (φ γ))
      (normalizedRootGenerator (φ α)) hZ hsq
  have hrotC :
      complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, E)) (k : G))
        (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α)) = Complex.I ⊗ₜ[ℝ]
          ((2⁻¹ : ℝ) • ⁅normalizedRootGenerator (φ γ), normalizedRootGenerator (φ α)⁆) := by
    rw [complexificationLieEquiv_tmul]
    change Complex.I ⊗ₜ[ℝ] LieGroups.lieAdjoint (I := 𝓘(ℝ, E)) (k : G)
      (normalizedRootGenerator (φ α)) = _
    rw [hrot]
  refine ⟨α, hαlen, k, hk, ?_⟩
  rcases hsame with hsame | hsame
  · exact Or.inl (hsame.trans hrotC.symm)
  · exact Or.inr (hsame.trans (congrArg Neg.neg hrotC.symm))


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- Fundamental Cartan subalgebras in the original central double cover are conjugate
under the identity component of the original inverse-image compact subgroup.
Only the base group is required to have a faithful real matrix representation.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_preimageIdentity_maps_fundamentalCartan
    {G D E F : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F D] [LieGroup 𝓘(ℝ, F) ∞ D]
    (C : RealCoveringGroup.AlgebraicDoubleCover D G)
    (hC : IsLieGroupDoubleCover (IG := 𝓘(ℝ, F)) (IE := 𝓘(ℝ, E)) C)
    (θ : MulAut D) (hs : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ θ)
    (hi : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ θ.symm)
    [CompactSpace (cartanFixedSubgroup θ)]
    {n : ℕ} (ρ : D →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hρ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ ρ)
    (hρi : Function.Injective ρ)
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, F) D)]
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)]
    (hθ : IsCartanInvolution (mulAutDifferential θ hs hi))
    (ϑ : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G)
    (hϑ : ∀ x, doubleCoverDifferential hC (ϑ x) =
      mulAutDifferential θ hs hi (doubleCoverDifferential hC x))
    (b₁ b₂ : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    [b₁.IsCartanSubalgebra] [b₂.IsCartanSubalgebra]
    (h₁ : ∀ x : fixedLieSubalgebra ϑ,
      (∀ y ∈ b₁ ⊓ fixedLieSubalgebra ϑ, ⁅(x : _), y⁆ = 0) ↔
        (x : GroupLieAlgebra 𝓘(ℝ, E) G) ∈ b₁)
    (h₂ : ∀ x : fixedLieSubalgebra ϑ,
      (∀ y ∈ b₂ ⊓ fixedLieSubalgebra ϑ, ⁅(x : _), y⁆ = 0) ↔
        (x : GroupLieAlgebra 𝓘(ℝ, E) G) ∈ b₂) :
    ∃ u : C.preimage (cartanFixedSubgroup θ),
      u ∈ connectedComponent (1 : C.preimage (cartanFixedSubgroup θ)) ∧
      b₁.map (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, E)) (u : G)).toLieHom = b₂ := by
  let I := 𝓘(ℝ, E)
  let J := 𝓘(ℝ, F)
  let M := Matrix (Fin n) (Fin n) ℝ
  let IM := 𝓘(ℝ, M)
  let L := GroupLieAlgebra I G
  let e := doubleCoverDifferential hC
  let θd := mulAutDifferential θ hs hi
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let : Finite C.proj.ker := proj_ker_finite C
  let r := ρ.comp C.proj
  have hr : ContMDiff I IM ∞ r := hρ.comp hC.2
  let : Finite r.ker := by
    change Finite (ρ.comp C.proj).ker
    rw [MonoidHom.ker_comp_of_injective C.proj ρ hρi]
    infer_instance
  have hdi : Function.Injective (LieGroups.homLieDifferential (I := I) (J := IM) r) :=
    injective_mfderiv_of_finite_ker (I := I) (J := IM) r hr
  have hCartan : IsCartanInvolution ϑ :=
    cartanInvolution_of_intertwining_lieEquiv e ϑ θd hθ hϑ
  let U := fixedLieSubalgebra ϑ
  let B := -killingForm ℝ L
  have hBs : B.IsSymm := ⟨fun x y ↦ by
    change -traceForm ℝ L L x y = -traceForm ℝ L L y x
    rw [traceForm_comm]⟩
  have hskew (x y z : L) : B ⁅x, y⁆ z = -B y ⁅x, z⁆ := by
    change -traceForm ℝ L L ⁅x, y⁆ z = -(-traceForm ℝ L L y ⁅x, z⁆)
    rw [traceForm_apply_lie_apply']
  have hBpos (x : L) (hx : x ∈ U) (hn : x ≠ 0) : 0 < B x x :=
    neg_pos.mpr (hCartan.killingForm_neg hx hn)
  let K := C.preimage (cartanFixedSubgroup θ)
  let : CompactSpace K := preimage_compactSpace C (cartanFixedSubgroup θ) hC.1
  let K₀ := Subgroup.connectedComponentOfOne K
  let Q := K₀.map K.subtype
  have hQ : IsCompact (Q : Set G) :=
    isClosed_connectedComponent.isCompact.image continuous_subtype_val
  have hAd (g : G) (x : L) : e (LieGroups.lieAdjoint (I := I) g x) =
      LieGroups.lieAdjoint (I := J) (C.proj g) (e x) := by
    exact LieGroups.homLieDifferential_adjoint C.proj hC.2 g x
  have hcomm (g : G) (hg : g ∈ K) (x : L) :
      ϑ (LieGroups.lieAdjoint (I := I) g x) =
        LieGroups.lieAdjoint (I := I) g (ϑ x) := by
    apply e.injective
    have hgθ : θ (C.proj g) = C.proj g :=
      (mem_cartanFixedSubgroup θ (C.proj g)).mp hg
    have hd := LieGroups.homLieDifferential_adjoint θ.toMonoidHom hs (C.proj g) (e x)
    change θd (LieGroups.lieAdjoint (I := J) (C.proj g) (e x)) =
      LieGroups.lieAdjoint (I := J) (θ (C.proj g)) (θd (e x)) at hd
    rw [hgθ] at hd
    calc
      e (ϑ (LieGroups.lieAdjoint (I := I) g x)) =
          θd (e (LieGroups.lieAdjoint (I := I) g x)) := hϑ _
      _ = θd (LieGroups.lieAdjoint (I := J) (C.proj g) (e x)) := congrArg θd (hAd g x)
      _ = LieGroups.lieAdjoint (I := J) (C.proj g) (θd (e x)) := hd
      _ = LieGroups.lieAdjoint (I := J) (C.proj g) (e (ϑ x)) :=
        congrArg (fun z ↦ LieGroups.lieAdjoint (I := J) (C.proj g) z) (hϑ x).symm
      _ = e (LieGroups.lieAdjoint (I := I) g (ϑ x)) := (hAd g (ϑ x)).symm
  have hU (g : G) (hg : g ∈ Q) (x : L) (hx : x ∈ U) :
      LieGroups.lieAdjoint (I := I) g x ∈ U := by
    have hgK : g ∈ K := by obtain ⟨u, _, rfl⟩ := hg; exact u.property
    apply (mem_fixedLieSubalgebra ϑ _).mpr
    rw [hcomm g hgK x, (mem_fixedLieSubalgebra ϑ x).mp hx]
  have hexp (Z : L) (hZ : Z ∈ U) (t : ℝ) : lieGroupExp (I := I) (t • Z) ∈ Q := by
    let p (s : ℝ) : G := lieGroupExp (I := I) (s • Z)
    have hproj (s : ℝ) : C.proj (p s) = lieGroupExp (I := J) (s • e Z) := by
      rw [show p s = lieGroupExp (I := I) (s • Z) from rfl,
        lieGroupExp_naturality C.proj hC.2]
      change lieGroupExp (I := J) (e (s • Z)) = _
      rw [map_smul]
    have heZ : θd (e Z) = e Z :=
      (hϑ Z).symm.trans (congrArg e ((mem_fixedLieSubalgebra ϑ Z).mp hZ))
    have hpK (s : ℝ) : p s ∈ K := by
      apply (mem_cartanFixedSubgroup θ (C.proj (p s))).mpr
      rw [hproj]
      have h := lieGroupExp_naturality θ.toMonoidHom hs (s • e Z)
      change θ (lieGroupExp (I := J) (s • e Z)) =
        lieGroupExp (I := J) (θd (s • e Z)) at h
      have hscale : θd (s • e Z) = s • e Z :=
        (θd.map_smul s (e Z)).trans (congrArg (fun z ↦ s • z) heZ)
      exact h.trans (congrArg (fun z ↦ lieGroupExp (I := J) z) hscale)
    let q (s : ℝ) : K := ⟨p s, hpK s⟩
    have hq : Continuous q := (contMDiff_lieGroupExp_smul (I := I) Z).continuous.subtype_mk _
    have hq₀ : q 0 = 1 := Subtype.ext (by simp [q, p, lieGroupExp_zero])
    refine ⟨q t, ?_, rfl⟩
    change q t ∈ connectedComponent (1 : K)
    have ht : t ∈ connectedComponent (0 : ℝ) := by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact Set.mem_univ _
    simpa only [hq₀] using hq.mapsTo_connectedComponent 0 ht
  let t₁ := b₁ ⊓ U
  let t₂ := b₂ ⊓ U
  have hc₁ (x : L) (hx : x ∈ U) : (∀ y ∈ t₁, ⁅x, y⁆ = 0) ↔ x ∈ t₁ :=
    (h₁ ⟨x, hx⟩).trans (and_iff_left hx).symm
  have hc₂ (x : L) (hx : x ∈ U) : (∀ y ∈ t₂, ⁅x, y⁆ = 0) ↔ x ∈ t₂ :=
    (h₂ ⟨x, hx⟩).trans (and_iff_left hx).symm
  obtain ⟨g, hg, hmap⟩ := exists_lieAdjoint_maps_selfCentralizing_subalgebras
    r hr hdi B hBs hskew Q hQ U hBpos hexp hU t₁ t₂ inf_le_right inf_le_right hc₁ hc₂
  let A := LieGroups.lieAdjointEquiv (I := I) g
  change t₁.map A.toLieHom = t₂ at hmap
  have hcent₁ := centralizes_fixedPart_iff_mem_of_selfCentralizing_fixedPart ϑ hCartan b₁ h₁
  have hcent₂ := centralizes_fixedPart_iff_mem_of_selfCentralizing_fixedPart ϑ hCartan b₂ h₂
  have hb : b₁.map A.toLieHom = b₂ := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      apply (hcent₂ (A x)).mp
      intro y hy
      obtain ⟨z, hz, rfl⟩ : y ∈ t₁.map A.toLieHom := hmap.symm ▸ hy
      change ⁅A x, A z⁆ = 0
      rw [← A.map_lie, (hcent₁ x).mpr hx z hz, map_zero]
    · intro y hy
      refine ⟨A.symm y, (hcent₁ (A.symm y)).mp ?_, A.apply_symm_apply y⟩
      intro z hz
      have hz' : A z ∈ t₂ := hmap ▸ (show A z ∈ t₁.map A.toLieHom from ⟨z, hz, rfl⟩)
      apply A.injective
      change A ⁅A.symm y, z⁆ = A (0 : L)
      rw [A.map_lie, A.apply_symm_apply, map_zero]
      exact (hcent₂ y).mpr hy (A z) hz'
  obtain ⟨u, hu, rfl⟩ := hg
  exact ⟨u, hu, hb⟩



set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- A prescribed maximal-length split generator in the original central double cover
is compact-identity conjugate to a maximal-length noncompact imaginary coroot at any
prescribed fundamental Cartan. Only the base group has a faithful matrix representation.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_preimageIdentity_conjugates_maximal_split_generator
    {G D E F : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F D] [LieGroup 𝓘(ℝ, F) ∞ D]
    (C : RealCoveringGroup.AlgebraicDoubleCover D G)
    (hC : IsLieGroupDoubleCover (IG := 𝓘(ℝ, F)) (IE := 𝓘(ℝ, E)) C)
    (θ : MulAut D) (hs : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ θ)
    (hi : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ θ.symm)
    [CompactSpace (cartanFixedSubgroup θ)]
    {n : ℕ} (ρ : D →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hρ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ ρ)
    (hρi : Function.Injective ρ)
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, F) D)]
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)]
    (hθ : IsCartanInvolution (mulAutDifferential θ hs hi))
    (ϑ : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G)
    (hϑ : ∀ x, doubleCoverDifferential hC (ϑ x) =
      mulAutDifferential θ hs hi (doubleCoverDifferential hC x))
    (a b : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, E) G)]
    [b.IsCartanSubalgebra]
    (ha : ∀ x : a, ϑ (x : GroupLieAlgebra 𝓘(ℝ, E) G) = -(x : _))
    (hbStable : ∀ x ∈ b, ϑ x ∈ b)
    (hbCentral : ∀ x : fixedLieSubalgebra ϑ,
      (∀ y ∈ b ⊓ fixedLieSubalgebra ϑ, ⁅(x : _), y⁆ = 0) ↔
        (x : GroupLieAlgebra 𝓘(ℝ, E) G) ∈ b)
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace (GroupLieAlgebra 𝓘(ℝ, E) G) (j.1 : a → ℝ))
    (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = ϑ (φ j X))
    (i : a.root) (hmax : ∀ j, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength j ≤
      ((IsKilling.rootSystem a).posRootForm ℤ).rootLength i) :
    let L := GroupLieAlgebra 𝓘(ℝ, E) G
    let bC := complexifiedLieSubalgebra b
    letI : bC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra b
    letI : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
    ∃ u : C.preimage (cartanFixedSubgroup θ),
      u ∈ connectedComponent (1 : C.preimage (cartanFixedSubgroup θ)) ∧
      ∃ β : bC.root,
        ((IsKilling.coroot β.1 : bC) : ℂ ⊗[ℝ] L) =
          complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, E)) (u : G))
            (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ i)) ∧
        (∀ z : bC, ∃ z' : bC, complexificationLieEquiv ϑ (z : ℂ ⊗[ℝ] L) =
          (z' : ℂ ⊗[ℝ] L) ∧ β.1 z' = β.1 z) ∧
        (∀ z ∈ rootSpace bC (β.1 : bC → ℂ), complexificationLieEquiv ϑ z = -z) ∧
        ∀ δ : bC.root, ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength δ ≤
          ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength β := by
  intro L bC
  let : bC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra b
  let I := 𝓘(ℝ, E)
  let e := doubleCoverDifferential hC
  let θd := mulAutDifferential θ hs hi
  let ϑC := complexificationLieEquiv ϑ
  let hK : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
  obtain ⟨c, b₁, hb₁, _, hBC, hcentral, β, _, hcor, _, hNC, hlength⟩ :=
    exists_fundamentalCartan_with_prescribed_maximal_root a ϑ ha φ hφ he hτ i hmax
  let : b₁.IsCartanSubalgebra := hb₁
  obtain ⟨u, hu, huMap⟩ := exists_preimageIdentity_maps_fundamentalCartan C hC θ hs hi ρ hρ hρi
    hθ ϑ hϑ b₁ b hcentral hbCentral
  refine ⟨u, hu, ?_⟩
  let A := LieGroups.lieAdjointEquiv (I := I) (u : G)
  let AC := complexificationLieEquiv A
  have hAd (x : L) : e (A x) =
      LieGroups.lieAdjoint (I := 𝓘(ℝ, F)) (C.proj (u : G)) (e x) := by
    exact LieGroups.homLieDifferential_adjoint C.proj hC.2 (u : G) x
  have hcomm (x : L) : ϑ (A x) = A (ϑ x) := by
    apply e.injective
    have hgθ : θ (C.proj (u : G)) = C.proj (u : G) :=
      (mem_cartanFixedSubgroup θ (C.proj (u : G))).mp u.property
    have hd := LieGroups.homLieDifferential_adjoint θ.toMonoidHom hs
      (C.proj (u : G)) (e x)
    change θd (LieGroups.lieAdjoint (I := 𝓘(ℝ, F)) (C.proj (u : G)) (e x)) =
      LieGroups.lieAdjoint (I := 𝓘(ℝ, F)) (θ (C.proj (u : G))) (θd (e x)) at hd
    rw [hgθ] at hd
    calc
      e (ϑ (A x)) = θd (e (A x)) := hϑ _
      _ = θd (LieGroups.lieAdjoint (I := 𝓘(ℝ, F)) (C.proj (u : G)) (e x)) :=
        congrArg θd (hAd x)
      _ = LieGroups.lieAdjoint (I := 𝓘(ℝ, F)) (C.proj (u : G)) (θd (e x)) := hd
      _ = LieGroups.lieAdjoint (I := 𝓘(ℝ, F)) (C.proj (u : G)) (e (ϑ x)) :=
        congrArg (fun z ↦ LieGroups.lieAdjoint (I := 𝓘(ℝ, F)) (C.proj (u : G)) z)
          (hϑ x).symm
      _ = e (A (ϑ x)) := (hAd (ϑ x)).symm
  have hcommC (z : ℂ ⊗[ℝ] L) : ϑC (AC z) = AC (ϑC z) :=
    complexificationLieEquiv_commutes ϑ A hcomm z
  let aC := complexifiedLieSubalgebra a
  let : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  let t := aC.map c.toLieHom
  let : t.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
  let t' := t.map AC.toLieHom
  let : t'.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv t AC
  have hMap : t' = bC := calc
    t' = (complexifiedLieSubalgebra b₁).map AC.toLieHom :=
      congrArg (fun d : LieSubalgebra ℂ (ℂ ⊗[ℝ] L) ↦ d.map AC.toLieHom) hBC.symm
    _ = complexifiedLieSubalgebra (b₁.map A.toLieHom) :=
      (complexifiedLieSubalgebra_map_lieEquiv b₁ A).symm
    _ = bC := congrArg complexifiedLieSubalgebra huMap
  obtain ⟨F, hcorF, hspace, hlenF⟩ := exists_rootEquiv_of_complexCartan_map t AC
  have hstable : ∀ z : t', ϑC (z : ℂ ⊗[ℝ] L) ∈ t' := by
    intro z
    let w : ℂ ⊗[ℝ] L := z
    change ϑC w ∈ t'
    have hw : w ∈ bC := hMap ▸ (show w ∈ t' from z.property)
    exact hMap.symm ▸ complexificationLieEquiv_mem_complexifiedLieSubalgebra b ϑ hbStable hw
  have hNC' : ∀ z ∈ rootSpace t' ((F β).1 : t' → ℂ), ϑC z = -z := by
    intro z hz
    obtain ⟨x, rfl⟩ := AC.surjective z
    change ϑC (AC x) = -AC x
    rw [hcommC, hNC x ((hspace β x).mp hz), map_neg]
  have hβne := t'.isNonZero_coe_root (F β)
  obtain ⟨_, X, _, ht, hX, _⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hβne
  have hImag := (root_isImaginary_and_noncompact_of_neg_eigenvector
    t' (F β) X hX ht.e_ne_zero ϑC hstable (hNC' X hX)).1
  have hresult (d : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)) (hd : d = t') [d.IsCartanSubalgebra] :
      ∃ γ : d.root,
        ((IsKilling.coroot γ.1 : d) : ℂ ⊗[ℝ] L) =
          AC (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ i)) ∧
        (∀ z : d, ∃ z' : d, ϑC (z : ℂ ⊗[ℝ] L) = (z' : ℂ ⊗[ℝ] L) ∧ γ.1 z' = γ.1 z) ∧
        (∀ z ∈ rootSpace d (γ.1 : d → ℂ), ϑC z = -z) ∧
        ∀ δ : d.root, ((IsKilling.rootSystem d).posRootForm ℤ).rootLength δ ≤
          ((IsKilling.rootSystem d).posRootForm ℤ).rootLength γ := by
    subst d
    refine ⟨F β, (hcorF β).trans (congrArg AC hcor), hImag, hNC', fun δ ↦ ?_⟩
    obtain ⟨j, rfl⟩ := F.surjective δ
    rw [← hlenF j, ← hlenF β]
    exact hlength j
  exact hresult bC hMap.symm



set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- A vector negated by the Cartan involution on the original covering Lie algebra
is conjugate into the prescribed split Cartan under the original compact identity
component. Only a faithful representation of the base group is used.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_preimageIdentity_lieAdjoint_mem_of_splitCartan
    {G D E F : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F D] [LieGroup 𝓘(ℝ, F) ∞ D]
    (C : RealCoveringGroup.AlgebraicDoubleCover D G)
    (hC : IsLieGroupDoubleCover (IG := 𝓘(ℝ, F)) (IE := 𝓘(ℝ, E)) C)
    (θ : MulAut D) (hs : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ θ)
    (hi : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ θ.symm)
    [CompactSpace (cartanFixedSubgroup θ)]
    {n : ℕ} (ρ : D →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hρ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ ρ)
    (hρi : Function.Injective ρ)
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, F) D)]
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)]
    (hθ : IsCartanInvolution (mulAutDifferential θ hs hi))
    (ϑ : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G)
    (hϑ : ∀ x, doubleCoverDifferential hC (ϑ x) =
      mulAutDifferential θ hs hi (doubleCoverDifferential hC x))
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (ha : ∀ h : a, ϑ (h : GroupLieAlgebra 𝓘(ℝ, E) G) = -(h : _))
    (H : a) (hH : ∀ X : GroupLieAlgebra 𝓘(ℝ, E) G,
      ⁅(H : GroupLieAlgebra 𝓘(ℝ, E) G), X⁆ = 0 ↔ X ∈ a)
    (X : GroupLieAlgebra 𝓘(ℝ, E) G) (hX : ϑ X = -X) :
    ∃ u : C.preimage (cartanFixedSubgroup θ),
      u ∈ connectedComponent (1 : C.preimage (cartanFixedSubgroup θ)) ∧
      LieGroups.lieAdjoint (I := 𝓘(ℝ, E)) (u : G) X ∈ a := by
  let I := 𝓘(ℝ, E)
  let J := 𝓘(ℝ, F)
  let M := Matrix (Fin n) (Fin n) ℝ
  let IM := 𝓘(ℝ, M)
  let L := GroupLieAlgebra I G
  let e := doubleCoverDifferential hC
  let θd := mulAutDifferential θ hs hi
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let : Finite C.proj.ker := proj_ker_finite C
  let r := ρ.comp C.proj
  have hr : ContMDiff I IM ∞ r := hρ.comp hC.2
  let : Finite r.ker := by
    change Finite (ρ.comp C.proj).ker
    rw [MonoidHom.ker_comp_of_injective C.proj ρ hρi]
    infer_instance
  have hdi : Function.Injective (LieGroups.homLieDifferential (I := I) (J := IM) r) :=
    injective_mfderiv_of_finite_ker (I := I) (J := IM) r hr
  have hCartan : IsCartanInvolution ϑ :=
    cartanInvolution_of_intertwining_lieEquiv e ϑ θd hθ hϑ
  let U := fixedLieSubalgebra ϑ
  let B := killingForm ℝ L
  have hB (X Z Y : L) : B X ⁅Z, Y⁆ = -B ⁅X, Y⁆ Z := by
    change traceForm ℝ L L X ⁅Z, Y⁆ = -traceForm ℝ L L ⁅X, Y⁆ Z
    rw [traceForm_apply_lie_apply, ← lie_skew Z Y, map_neg]
  have hdef (Z : L) (hZ : ϑ Z = Z) (hz : B Z Z = 0) : Z = 0 := by
    by_contra hn
    exact (ne_of_lt (hCartan.killingForm_neg
      ((mem_fixedLieSubalgebra ϑ Z).mpr hZ) hn)) hz
  let K := C.preimage (cartanFixedSubgroup θ)
  let : CompactSpace K := preimage_compactSpace C (cartanFixedSubgroup θ) hC.1
  let K₀ := Subgroup.connectedComponentOfOne K
  let Q := K₀.map K.subtype
  have hQ : IsCompact (Q : Set G) :=
    isClosed_connectedComponent.isCompact.image continuous_subtype_val
  have hAd (g : G) (x : L) : e (LieGroups.lieAdjoint (I := I) g x) =
      LieGroups.lieAdjoint (I := J) (C.proj g) (e x) := by
    exact LieGroups.homLieDifferential_adjoint C.proj hC.2 g x
  have hcomm (g : G) (hg : g ∈ K) (x : L) :
      ϑ (LieGroups.lieAdjoint (I := I) g x) =
        LieGroups.lieAdjoint (I := I) g (ϑ x) := by
    apply e.injective
    have hgθ : θ (C.proj g) = C.proj g :=
      (mem_cartanFixedSubgroup θ (C.proj g)).mp hg
    have hd := LieGroups.homLieDifferential_adjoint θ.toMonoidHom hs (C.proj g) (e x)
    change θd (LieGroups.lieAdjoint (I := J) (C.proj g) (e x)) =
      LieGroups.lieAdjoint (I := J) (θ (C.proj g)) (θd (e x)) at hd
    rw [hgθ] at hd
    calc
      e (ϑ (LieGroups.lieAdjoint (I := I) g x)) =
          θd (e (LieGroups.lieAdjoint (I := I) g x)) := hϑ _
      _ = θd (LieGroups.lieAdjoint (I := J) (C.proj g) (e x)) := congrArg θd (hAd g x)
      _ = LieGroups.lieAdjoint (I := J) (C.proj g) (θd (e x)) := hd
      _ = LieGroups.lieAdjoint (I := J) (C.proj g) (e (ϑ x)) :=
        congrArg (fun z ↦ LieGroups.lieAdjoint (I := J) (C.proj g) z) (hϑ x).symm
      _ = e (LieGroups.lieAdjoint (I := I) g (ϑ x)) := (hAd g (ϑ x)).symm
  have hexp (Z : L) (hZ : Z ∈ U) (t : ℝ) : lieGroupExp (I := I) (t • Z) ∈ Q := by
    let p (s : ℝ) : G := lieGroupExp (I := I) (s • Z)
    have hproj (s : ℝ) : C.proj (p s) = lieGroupExp (I := J) (s • e Z) := by
      rw [show p s = lieGroupExp (I := I) (s • Z) from rfl,
        lieGroupExp_naturality C.proj hC.2]
      change lieGroupExp (I := J) (e (s • Z)) = _
      rw [map_smul]
    have heZ : θd (e Z) = e Z :=
      (hϑ Z).symm.trans (congrArg e ((mem_fixedLieSubalgebra ϑ Z).mp hZ))
    have hpK (s : ℝ) : p s ∈ K := by
      apply (mem_cartanFixedSubgroup θ (C.proj (p s))).mpr
      rw [hproj]
      have h := lieGroupExp_naturality θ.toMonoidHom hs (s • e Z)
      change θ (lieGroupExp (I := J) (s • e Z)) =
        lieGroupExp (I := J) (θd (s • e Z)) at h
      have hscale : θd (s • e Z) = s • e Z :=
        (θd.map_smul s (e Z)).trans (congrArg (fun z ↦ s • z) heZ)
      exact h.trans (congrArg (fun z ↦ lieGroupExp (I := J) z) hscale)
    let q (s : ℝ) : K := ⟨p s, hpK s⟩
    have hq : Continuous q := (contMDiff_lieGroupExp_smul (I := I) Z).continuous.subtype_mk _
    have hq₀ : q 0 = 1 := Subtype.ext (by simp [q, p, lieGroupExp_zero])
    refine ⟨q t, ?_, rfl⟩
    change q t ∈ connectedComponent (1 : K)
    have ht : t ∈ connectedComponent (0 : ℝ) := by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact Set.mem_univ _
    simpa only [hq₀] using hq.mapsTo_connectedComponent 0 ht
  obtain ⟨g, hg, hcent⟩ := exists_lieAdjoint_lie_eq_zero_of_cartan_involution
    r hr hdi ϑ B hB hdef Q hQ
    (fun Z hZ ↦ hexp Z ((mem_fixedLieSubalgebra ϑ Z).mpr hZ))
    (fun g hg ↦ hcomm g (by obtain ⟨u, _, rfl⟩ := hg; exact u.property))
    (H : L) X (ha H) hX
  obtain ⟨u, hu, rfl⟩ := hg
  exact ⟨u, hu, (hH _).mp hcent⟩


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- A maximal-length noncompact imaginary coroot is conjugate, up to sign, to a
normalized split generator by the compact identity component of the original
central double cover. No faithful representation of the total cover is required.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_preimageIdentity_conjugates_maximal_noncompact_coroot
    {G D E F : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F D] [LieGroup 𝓘(ℝ, F) ∞ D]
    (C : RealCoveringGroup.AlgebraicDoubleCover D G)
    (hC : IsLieGroupDoubleCover (IG := 𝓘(ℝ, F)) (IE := 𝓘(ℝ, E)) C)
    (θ : MulAut D) (hs : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ θ)
    (hi : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ θ.symm)
    [CompactSpace (cartanFixedSubgroup θ)]
    {n : ℕ} (ρ : D →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hρ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ ρ)
    (hρi : Function.Injective ρ)
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, F) D)]
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)]
    (hθ : IsCartanInvolution (mulAutDifferential θ hs hi))
    (ϑ : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G)
    (hϑ : ∀ x, doubleCoverDifferential hC (ϑ x) =
      mulAutDifferential θ hs hi (doubleCoverDifferential hC x))
    (a b : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, E) G)]
    [(complexifiedLieSubalgebra b).IsCartanSubalgebra]
    [IsKilling ℂ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G)]
    (ha : ∀ x : a, ϑ (x : GroupLieAlgebra 𝓘(ℝ, E) G) = -(x : _))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace (GroupLieAlgebra 𝓘(ℝ, E) G) (j.1 : a → ℝ))
    (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = ϑ (φ j X))
    (β : (complexifiedLieSubalgebra b).root)
    (B : (IsKilling.rootSystem (complexifiedLieSubalgebra b)).RootPositiveForm ℤ)
    (hmax : ∀ δ, B.rootLength δ ≤ B.rootLength β)
    (hNC : ∀ z ∈ rootSpace (complexifiedLieSubalgebra b) (β.1 : _ → ℂ),
      complexificationLieEquiv ϑ z = -z) :
    ∃ u : C.preimage (cartanFixedSubgroup θ),
      u ∈ connectedComponent (1 : C.preimage (cartanFixedSubgroup θ)) ∧
      ∃ α : a.root,
        let T := ((IsKilling.coroot β.1 : complexifiedLieSubalgebra b) :
          ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G)
        let A := complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, E)) (u : G))
        let Z := Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α)
        A T = Z ∨ A T = -Z := by
  let I := 𝓘(ℝ, E)
  let L := GroupLieAlgebra I G
  let e := doubleCoverDifferential hC
  let θd := mulAutDifferential θ hs hi
  have hCartan : IsCartanInvolution ϑ :=
    cartanInvolution_of_intertwining_lieEquiv e ϑ θd hθ hϑ
  let : HasCentralRadical ℝ L :=
    hasCentralRadical_of_radical_le ℝ _ (by rw [radical_eq_bot]; exact bot_le)
  obtain ⟨H₀, hH₀⟩ := exists_element_centralizer_eq_of_splitCartan a
    (fun x y ↦ congrArg Subtype.val (trivial_lie_zero a a x y))
  obtain ⟨H, X, Y, ht, hH, hXY, hT, hline⟩ :=
    exists_real_sl2Triple_of_maximal_noncompact_imaginaryCoroot b β B hmax ϑ hCartan hNC
  obtain ⟨u, hu, hua⟩ :=
    exists_preimageIdentity_lieAdjoint_mem_of_splitCartan C hC θ hs hi ρ hρ hρi
      hθ ϑ hϑ a ha H₀ hH₀ H hH
  let A := LieGroups.lieAdjointEquiv (I := I) (u : G)
  have hAd (x : L) : e (A x) =
      LieGroups.lieAdjoint (I := 𝓘(ℝ, F)) (C.proj (u : G)) (e x) := by
    exact LieGroups.homLieDifferential_adjoint C.proj hC.2 (u : G) x
  have hcomm (x : L) : ϑ (A x) = A (ϑ x) := by
    apply e.injective
    have hgθ : θ (C.proj (u : G)) = C.proj (u : G) :=
      (mem_cartanFixedSubgroup θ (C.proj (u : G))).mp u.property
    have hd := LieGroups.homLieDifferential_adjoint θ.toMonoidHom hs
      (C.proj (u : G)) (e x)
    change θd (LieGroups.lieAdjoint (I := 𝓘(ℝ, F)) (C.proj (u : G)) (e x)) =
      LieGroups.lieAdjoint (I := 𝓘(ℝ, F)) (θ (C.proj (u : G))) (θd (e x)) at hd
    rw [hgθ] at hd
    calc
      e (ϑ (A x)) = θd (e (A x)) := hϑ _
      _ = θd (LieGroups.lieAdjoint (I := 𝓘(ℝ, F)) (C.proj (u : G)) (e x)) :=
        congrArg θd (hAd x)
      _ = LieGroups.lieAdjoint (I := 𝓘(ℝ, F)) (C.proj (u : G)) (θd (e x)) := hd
      _ = LieGroups.lieAdjoint (I := 𝓘(ℝ, F)) (C.proj (u : G)) (e (ϑ x)) :=
        congrArg (fun z ↦ LieGroups.lieAdjoint (I := 𝓘(ℝ, F)) (C.proj (u : G)) z)
          (hϑ x).symm
      _ = e (A (ϑ x)) := (hAd (ϑ x)).symm
  let H' : a := ⟨A H, hua⟩
  have ht' : IsSl2Triple (H' : L) (A X) (A Y) := by
    refine ⟨fun hz ↦ ht.h_ne_zero (A.injective (hz.trans A.map_zero.symm)), ?_, ?_, ?_⟩
    · rw [← A.map_lie, ht.lie_e_f]
    · change ⁅A H, A X⁆ = _
      rw [← A.map_lie, ht.lie_h_e_nsmul, map_nsmul]
    · change ⁅A H, A Y⁆ = _
      rw [← A.map_lie, ht.lie_h_f_nsmul, map_neg, map_nsmul]
  have hXY' : ϑ (A X) = -A Y := by rw [hcomm, hXY, map_neg]
  have hline' (W : L) (hW : ⁅(H' : L), W⁆ = (2 : ℝ) • W) :
      ∃ r : ℝ, r • A X = W := by
    have hW' : ⁅H, A.symm W⁆ = (2 : ℝ) • A.symm W := by
      apply A.injective
      change A ⁅H, A.symm W⁆ = A ((2 : ℝ) • A.symm W)
      rw [A.map_lie, map_smul, A.apply_symm_apply]
      exact hW
    obtain ⟨r, hr⟩ := hline (A.symm W) hW'
    exact ⟨r, by rw [← map_smul, hr, A.apply_symm_apply]⟩
  obtain ⟨α, hz⟩ := exists_normalizedRootGenerator_eq_or_eq_neg_of_sl2Triple
    a ϑ hCartan.1 ha φ hφ he hτ H' (A X) (A Y) ht' hXY' hline'
  refine ⟨u, hu, α, ?_⟩
  dsimp only
  rw [hT, complexificationLieEquiv_tmul, map_sub]
  rcases hz with hz | hz
  · exact Or.inl (congrArg (fun V : L ↦ Complex.I ⊗ₜ[ℝ] V) hz)
  · exact Or.inr (by rw [hz, TensorProduct.tmul_neg])


end Langlands.RealCoveringGroups
