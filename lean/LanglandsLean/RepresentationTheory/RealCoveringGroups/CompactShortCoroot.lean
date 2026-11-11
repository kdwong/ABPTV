import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactShortRootPlane
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ShortRootRankTwo
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexSplitCartan

/-!
# Compact imaginary short coroots at a simultaneous Cayley Cartan

The home entry is `unitary_shimura.compact_short_coroot_of_cayley`.
The normalized compact bracket in a short-root plane gives an imaginary
compact coroot of the same root length as the prescribed short root.
-/

noncomputable section

open scoped TensorProduct
open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The root whose coroot is the transported normalized split coroot is
noncompact imaginary, as is its opposite, under the displayed Cayley formula.

Blueprint: unitary_shimura.compact_short_coroot_of_cayley
-/
theorem noncompact_imaginary_root_of_normalized_cayley
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (θ : L ≃ₗ⁅ℝ⁆ L) (hInv : Function.Involutive θ)
    (ha : ∀ h : a, θ (h : L) = -(h : L)) (α : a.root)
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L) (hφ : φ ≠ 0)
    (he : φ sl2E ∈ weightSpace L (α.1 : a → ℝ))
    (hτ : ∀ X, φ (sl2NegativeTranspose X) = θ (φ X))
    (c : (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L))
    (hcE : c ((1 : ℂ) ⊗ₜ[ℝ] φ sl2E) = (1 : ℂ) ⊗ₜ[ℝ] φ sl2E +
      Complex.I ⊗ₜ[ℝ] ((IsKilling.coroot α.1 : a) : L) + (1 : ℂ) ⊗ₜ[ℝ] φ sl2F) :
    let aC := complexifiedLieSubalgebra a
    letI : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
    let bC := aC.map c.toLieHom
    letI : bC.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
    letI : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
    ∀ β : bC.root,
      (((IsKilling.coroot β.1 : bC) : ℂ ⊗[ℝ] L) =
        c ((1 : ℂ) ⊗ₜ[ℝ] ((IsKilling.coroot α.1 : a) : L))) →
      (∀ z : bC, complexificationLieEquiv θ (z : ℂ ⊗[ℝ] L) ∈ bC) →
      (∀ z : bC, ∃ z' : bC, complexificationLieEquiv θ (z : ℂ ⊗[ℝ] L) =
        (z' : ℂ ⊗[ℝ] L) ∧ β.1 z' = β.1 z) ∧
        (∀ z ∈ rootSpace bC (β.1 : bC → ℂ), complexificationLieEquiv θ z = -z) ∧
        (∀ z ∈ rootSpace bC (-(β.1 : bC → ℂ)), complexificationLieEquiv θ z = -z) := by
  intro aC bC β hcorβ hstable
  let haC : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  let hbC : bC.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
  let hK : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
  have hH : φ sl2H = ((IsKilling.coroot α.1 : a) : L) :=
    cartan_root_hom_H_eq_coroot a θ ha α φ hφ he hτ
  have ht : IsSl2Triple ((IsKilling.coroot α.1 : a) : L) (φ sl2E) (φ sl2F) :=
    hH ▸ sl2Hom_imageTriple φ hφ
  have hE : φ sl2E ∈ rootSpace a (α.1 : a → ℝ) :=
    weightSpace_le_genWeightSpace L _ he
  have hF : φ sl2F ∈ rootSpace a (-(α.1 : a → ℝ)) :=
    cartan_root_hom_F_mem_rootSpace a θ ha α φ he hτ
  obtain ⟨αC, _, heC, hfC, hcorC, htC⟩ :=
    exists_complexified_root_of_sl2Triple a α (φ sl2E) (φ sl2F) hE hF ht
  obtain ⟨β', _, hcor', he'⟩ :=
    exists_transported_root_of_sl2Triple aC αC _ _ heC hfC htC c
  have heq : β' = β := by
    apply (IsKilling.rootSystem bC).coroot.injective
    apply Subtype.ext
    exact hcor'.trans ((congrArg c hcorC).trans hcorβ.symm)
  have hx : c ((1 : ℂ) ⊗ₜ[ℝ] φ sl2E) ∈ rootSpace bC (β.1 : bC → ℂ) := heq ▸ he'
  have hxne : c ((1 : ℂ) ⊗ₜ[ℝ] φ sl2E) ≠ 0 := by
    intro hz
    exact htC.e_ne_zero (c.injective (hz.trans c.map_zero.symm))
  have hθE : θ (φ sl2E) = -φ sl2F := by
    simpa only [sl2NegativeTranspose_E, map_neg] using (hτ sl2E).symm
  have hθF : θ (φ sl2F) = -φ sl2E := by
    simpa only [sl2NegativeTranspose_F, map_neg] using (hτ sl2F).symm
  have hθH : θ ((IsKilling.coroot α.1 : a) : L) = -((IsKilling.coroot α.1 : a) : L) :=
    ha (IsKilling.coroot α.1)
  have hθx : complexificationLieEquiv θ (c ((1 : ℂ) ⊗ₜ[ℝ] φ sl2E)) =
      -c ((1 : ℂ) ⊗ₜ[ℝ] φ sl2E) := by
    simp only [hcE, map_add, complexificationLieEquiv_tmul, hθE, hθF, hθH,
      TensorProduct.tmul_neg]
    abel
  obtain ⟨hImag, hNC⟩ := root_isImaginary_and_noncompact_of_neg_eigenvector bC β
    _ hx hxne (complexificationLieEquiv θ) hstable hθx
  have hInvC : Function.Involutive (complexificationLieEquiv θ) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a x => rw [complexificationLieEquiv_tmul, complexificationLieEquiv_tmul, hInv x]
    | add z w hz hw => simp only [map_add, hz, hw]
  exact ⟨hImag, hNC, opposite_root_is_noncompact_of_imaginary_noncompact bC β
    (complexificationLieEquiv θ) hInvC hImag hNC⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- The half bracket of the prescribed orthogonal short-root generators is
the imaginary multiple of a compact imaginary coroot at the simultaneous
Cayley Cartan. The resulting root has the original short root's length.

Blueprint: unitary_shimura.compact_short_coroot_of_cayley
-/
theorem exists_compact_imaginary_short_coroot_of_normalized_cayley
    [LieAlgebra.IsSemisimple ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    [(IsKilling.rootSystem a).IsNotG2]
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution θ)
    (ha : ∀ h : a, θ (h : L) = -(h : L))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace L (j.1 : a → ℝ))
    (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = θ (φ j X))
    (B : (IsKilling.rootSystem a).RootPositiveForm ℤ)
    (S : Finset a.root) (hS : (↑S : Set a.root).Pairwise
      (IsKilling.rootSystem a).IsStronglyOrthogonal)
    (hmax : ∀ j ∈ S, ∀ δ, B.rootLength δ ≤ B.rootLength j)
    (γ α u v : a.root) (huS : u ∈ S) (hvS : v ∈ S) (huv : u ≠ v)
    (hu : (u.1 : a →ₗ[ℝ] ℝ) = (γ.1 : a →ₗ[ℝ] ℝ) + (α.1 : a →ₗ[ℝ] ℝ))
    (hv : (v.1 : a →ₗ[ℝ] ℝ) = -(γ.1 : a →ₗ[ℝ] ℝ) + (α.1 : a →ₗ[ℝ] ℝ))
    (huγ : u.1 (IsKilling.coroot γ.1) = 2) (hvγ : v.1 (IsKilling.coroot γ.1) = -2)
    (huα : u.1 (IsKilling.coroot α.1) = 2) (hvα : v.1 (IsKilling.coroot α.1) = 2)
    (hαu : α.1 (IsKilling.coroot u.1) = 1) (hαv : α.1 (IsKilling.coroot v.1) = 1)
    (c : (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L))
    (hcU : ∀ w ∈ (⨅ j : S, LinearMap.ker (j.1.1 : a →ₗ[ℝ] ℝ)),
      c ((1 : ℂ) ⊗ₜ[ℝ] (w : L)) = (1 : ℂ) ⊗ₜ[ℝ] (w : L))
    (hcH : ∀ j ∈ S, c ((1 : ℂ) ⊗ₜ[ℝ] ((IsKilling.coroot j.1 : a) : L)) =
      Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ j))
    (hcE : ∀ j ∈ S, c ((1 : ℂ) ⊗ₜ[ℝ] φ j sl2E) = (1 : ℂ) ⊗ₜ[ℝ] φ j sl2E +
      Complex.I ⊗ₜ[ℝ] ((IsKilling.coroot j.1 : a) : L) + (1 : ℂ) ⊗ₜ[ℝ] φ j sl2F) :
    let aC := complexifiedLieSubalgebra a
    letI : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
    let bC := aC.map c.toLieHom
    letI : bC.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
    letI : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
    (∀ z : bC, complexificationLieEquiv θ (z : ℂ ⊗[ℝ] L) ∈ bC) →
      ∃ β : bC.root,
        ((IsKilling.coroot β.1 : bC) : ℂ ⊗[ℝ] L) = Complex.I ⊗ₜ[ℝ]
          ((2⁻¹ : ℝ) • ⁅normalizedRootGenerator (φ γ), normalizedRootGenerator (φ α)⁆) ∧
        (∀ z : bC, ∃ z' : bC, complexificationLieEquiv θ (z : ℂ ⊗[ℝ] L) =
          (z' : ℂ ⊗[ℝ] L) ∧ β.1 z' = β.1 z) ∧
        (∀ y ∈ rootSpace bC (β.1 : bC → ℂ), complexificationLieEquiv θ y = y) ∧
        ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength β =
          ((IsKilling.rootSystem a).posRootForm ℤ).rootLength α := by
  classical
  intro aC bC hstable
  let haC : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  let hbC : bC.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
  let hK : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
  let P := IsKilling.rootSystem a
  let Q := IsKilling.rootSystem bC
  have huP : P.root u = P.root γ + P.root α := hu
  have hvP : P.root v = -P.root γ + P.root α := hv
  have hαuP : P.pairing α u = 1 := hαu
  let e := aC.equivMapOfInjective (f := c.toLieHom) c.injective
  let Z (j : a.root) := normalizedRootGenerator (φ j)
  obtain ⟨f, hval, hcor, hpair, hlength⟩ := exists_cayleyCartan_rootEquiv_preserves_length a c
  obtain ⟨r, s, hr, hs, hbr, hAA, hBB⟩ :=
    exists_brackets_normalizedShortGenerators_both a θ hθ ha φ hφ he hτ γ α u v
      hu hv huγ hvγ huα hvα hαu hαv
  have hfix (j : a.root) : θ (Z j) = Z j := by
    simpa only [Z, normalizedRootGenerator, sl2NegativeTranspose_compactGenerator] using
      (hτ j sl2CompactGenerator).symm
  obtain ⟨x, hx, hθx, hDx, hcent⟩ := exists_fixed_minus_two_eigenvector_of_compact_plane θ
    (Z γ) (Z α) (normalizedRootGenerator_ne_zero (φ γ) (hφ γ))
      (hfix γ) (hfix α) hAA hBB
  have hD : (2⁻¹ : ℝ) • ⁅Z γ, Z α⁆ = r • Z u - s • Z v := by
    rw [hbr]
    module
  rw [hD] at hDx
  have hZcent (χ : a.root) (hplane : ∃ r s : ℝ, (χ.1 : a →ₗ[ℝ] ℝ) =
      r • (u.1 : a →ₗ[ℝ] ℝ) + s • (v.1 : a →ₗ[ℝ] ℝ)) :
      ∀ z : bC, (f u).1 z = 0 → (f v).1 z = 0 →
        ⁅(z : ℂ ⊗[ℝ] L), (1 : ℂ) ⊗ₜ[ℝ] Z χ⁆ = 0 := by
    obtain ⟨hU, hJ⟩ := normalizedRootGenerator_centralizes_orthogonal_plane_complement
      a θ ha φ he hτ B S hS hmax u v χ huS hvS hplane
    apply centralizes_commonRootKernel_of_cayley a S hS u v huS hvS huv c
      ((f u).1 : bC →ₗ[ℂ] ℂ) ((f v).1 : bC →ₗ[ℂ] ℂ) (hval u) (hval v)
      ((1 : ℂ) ⊗ₜ[ℝ] Z χ)
    · intro w hw
      have hU₀ : ⁅(w : L), Z χ⁆ = 0 := hU w hw
      rw [hcU w hw, LieAlgebra.ExtendScalars.bracket_tmul, one_mul,
        hU₀, TensorProduct.tmul_zero]
    · intro j hj hju hjv
      have hJ₀ : ⁅normalizedRootGenerator (φ j), Z χ⁆ = 0 := hJ j hj hju hjv
      rw [hcH j hj, LieAlgebra.ExtendScalars.bracket_tmul, mul_one,
        hJ₀, TensorProduct.tmul_zero]
  have hker (z : bC) (hp : (f u).1 z = 0) (hq : (f v).1 z = 0) :
      ⁅(z : ℂ ⊗[ℝ] L), x⁆ = 0 := by
    apply hcent (z : ℂ ⊗[ℝ] L)
    · apply hZcent γ _ z hp hq
      refine ⟨(2⁻¹ : ℝ), -(2⁻¹ : ℝ), ?_⟩
      rw [hu, hv]
      module
    · apply hZcent α _ z hp hq
      refine ⟨(2⁻¹ : ℝ), (2⁻¹ : ℝ), ?_⟩
      rw [hu, hv]
      module
  obtain ⟨δ, hδroot, hδcor⟩ := exists_root_coroot_eq_signed_long_sum P γ α u v
    hu hv huγ huα hαu r s hr hs
  let β := f δ
  have hsmul (t : ℝ) (z : ℂ ⊗[ℝ] L) : t • z = (t : ℂ) • z :=
    (IsScalarTower.algebraMap_smul (A := ℂ) t z).symm
  let J : a →ₗ[ℝ] (ℂ ⊗[ℝ] L) :=
    (c.toLinearEquiv.toLinearMap.restrictScalars ℝ).comp
      ((TensorProduct.mk ℝ ℂ L 1).comp a.incl.toLinearMap)
  have hJ (j : a.root) : J (P.coroot j) = ((IsKilling.coroot (f j).1 : bC) : ℂ ⊗[ℝ] L) :=
    (hcor j).symm
  have hcorβ : IsKilling.coroot β.1 =
      (r : ℂ) • IsKilling.coroot (f u).1 - (s : ℂ) • IsKilling.coroot (f v).1 := by
    apply Subtype.ext
    have h := congrArg J hδcor
    rw [map_sub, map_smul, map_smul, hJ, hJ, hJ, hsmul, hsmul] at h
    exact h
  have hcorD : ((IsKilling.coroot β.1 : bC) : ℂ ⊗[ℝ] L) =
      Complex.I ⊗ₜ[ℝ] (r • Z u - s • Z v) := by
    rw [hcorβ]
    change (r : ℂ) • ((IsKilling.coroot (f u).1 : bC) : ℂ ⊗[ℝ] L) -
      (s : ℂ) • ((IsKilling.coroot (f v).1 : bC) : ℂ ⊗[ℝ] L) = _
    rw [hcor u, hcor v, hcH u huS, hcH v hvS]
    simp only [TensorProduct.tmul_sub, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    rfl
  have hrootβ : Q.root β =
      ((r : ℂ) / 2) • Q.root (f u) - ((s : ℂ) / 2) • Q.root (f v) := by
    let D : aC →ₗ[ℂ] ℂ :=
      ((β.1 : bC →ₗ[ℂ] ℂ) - ((r : ℂ) / 2) • ((f u).1 : bC →ₗ[ℂ] ℂ) +
        ((s : ℂ) / 2) • ((f v).1 : bC →ₗ[ℂ] ℂ)).comp e.toLinearEquiv.toLinearMap
    have hDz : D = 0 := by
      apply complexifiedLieSubalgebra_linearMap_eq_zero_of_one_tmul a D
      intro w hw
      change (f δ).1 (e ⟨_, hw⟩) - ((r : ℂ) / 2) * (f u).1 (e ⟨_, hw⟩) +
        ((s : ℂ) / 2) * (f v).1 (e ⟨_, hw⟩) = 0
      rw [hval δ, hval u, hval v]
      have h := DFunLike.congr_fun hδroot w
      change δ.1 w = (r / 2) * u.1 w - (s / 2) * v.1 w at h
      have h' := congrArg (fun t : ℝ ↦ (t : ℂ)) h
      push_cast at h'
      linear_combination h'
    ext z
    obtain ⟨w, rfl⟩ := e.surjective z
    have h : D w = 0 := by rw [hDz, LinearMap.zero_apply]
    change (β.1 : bC →ₗ[ℂ] ℂ) (e w) =
      ((r : ℂ) / 2) * ((f u).1 : bC →ₗ[ℂ] ℂ) (e w) -
      ((s : ℂ) / 2) * ((f v).1 : bC →ₗ[ℂ] ℂ) (e w)
    change (β.1 : bC →ₗ[ℂ] ℂ) (e w) -
      ((r : ℂ) / 2) * ((f u).1 : bC →ₗ[ℂ] ℂ) (e w) +
      ((s : ℂ) / 2) * ((f v).1 : bC →ₗ[ℂ] ℂ) (e w) = 0 at h
    linear_combination h
  obtain ⟨hImagU, hNCU, hNCUn⟩ := noncompact_imaginary_root_of_normalized_cayley a θ hθ.1
    ha u (φ u) (hφ u) (he u) (hτ u) c (hcE u huS) (f u) (hcor u) hstable
  obtain ⟨hImagV, hNCV, hNCVn⟩ := noncompact_imaginary_root_of_normalized_cayley a θ hθ.1
    ha v (φ v) (hφ v) (he v) (hτ v) c (hcE v hvS) (f v) (hcor v) hstable
  have hImag : ∀ z : bC, ∃ z' : bC, complexificationLieEquiv θ (z : ℂ ⊗[ℝ] L) =
      (z' : ℂ ⊗[ℝ] L) ∧ β.1 z' = β.1 z := by
    intro z
    obtain ⟨z', hz', hp⟩ := hImagU z
    obtain ⟨z'', hz'', hq⟩ := hImagV z
    have heq : z'' = z' := Subtype.ext (hz''.symm.trans hz')
    subst z''
    refine ⟨z', hz', ?_⟩
    have hp' : Q.root (f u) z' = Q.root (f u) z := hp
    have hq' : Q.root (f v) z' = Q.root (f v) z := hq
    change Q.root β z' = Q.root β z
    rw [hrootβ, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, hp', hq']
  have hsigned (j : bC.root)
      (hNC : ∀ z ∈ rootSpace bC (j.1 : bC → ℂ), complexificationLieEquiv θ z = -z)
      (hNCn : ∀ z ∈ rootSpace bC (-(j.1 : bC → ℂ)), complexificationLieEquiv θ z = -z)
      (t : ℂ) (ht : t = 1 ∨ t = -1) :
      ∃ k : bC.root, Q.root k = t • Q.root j ∧ Q.coroot k = t • Q.coroot j ∧
        ∀ z ∈ rootSpace bC (k.1 : bC → ℂ), complexificationLieEquiv θ z = -z := by
    rcases ht with rfl | rfl
    · exact ⟨j, (one_smul _ _).symm, (one_smul _ _).symm, hNC⟩
    · refine ⟨Q.reflectionPerm j j, ?_, ?_, ?_⟩
      · rw [Q.root_reflectionPerm, Q.reflection_apply_self, neg_one_smul]
      · rw [Q.coroot_reflectionPerm, Q.coreflection_apply_self, neg_one_smul]
      · intro z hz
        apply hNCn z
        change z ∈ rootSpace bC ((Q.root (Q.reflectionPerm j j)) : bC → ℂ) at hz
        rw [Q.root_reflectionPerm, Q.reflection_apply_self, LinearMap.coe_neg] at hz
        exact hz
  have hrC : (r : ℂ) = 1 ∨ (r : ℂ) = -1 := by
    rcases hr with rfl | rfl <;> norm_num
  have hsC : -(s : ℂ) = 1 ∨ -(s : ℂ) = -1 := by
    rcases hs with rfl | rfl <;> norm_num
  obtain ⟨U, hUr, hUc, hUN⟩ := hsigned (f u) hNCU hNCUn (r : ℂ) hrC
  obtain ⟨V, hVr, hVc, hVN⟩ := hsigned (f v) hNCV hNCVn (-(s : ℂ)) hsC
  have hInt (i j : a.root) (n : ℤ) (h : P.pairing i j = (n : ℝ)) :
      P.pairingIn ℤ i j = n := by
    apply Int.cast_injective (α := ℝ)
    exact (P.algebraMap_pairingIn ℤ i j).trans h
  have hpair0 (i j : a.root) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
      Q.pairing (f i) (f j) = 0 := by
    obtain ⟨hn, hno, ha', hs'⟩ := hS hi hj hne
    have hp : P.pairing i j = 0 :=
      P.pairing_eq_zero_of_add_notMem_of_sub_notMem hn hno ha' hs'
    have hpInt := hInt i j 0 (by simpa only [Int.cast_zero] using hp)
    have hq := Q.algebraMap_pairingIn ℤ (f i) (f j)
    rw [← hpair i j, hpInt] at hq
    simpa only [map_zero] using hq.symm
  have huv0 : Q.pairing U V = 0 := by
    change Q.root U (Q.coroot V) = 0
    rw [hUr, hVc, LinearMap.smul_apply, map_smul]
    simp only [smul_eq_mul]
    change (r : ℂ) * (-(s : ℂ) * Q.pairing (f u) (f v)) = 0
    rw [hpair0 u v huS hvS huv]
    ring
  have hvu0 : Q.pairing V U = 0 := by
    change Q.root V (Q.coroot U) = 0
    rw [hVr, hUc, LinearMap.smul_apply, map_smul]
    simp only [smul_eq_mul]
    change (-(s : ℂ)) * ((r : ℂ) * Q.pairing (f v) (f u)) = 0
    rw [hpair0 v u hvS huS huv.symm]
    ring
  have hrootSum : Q.root U + Q.root V = (2 : ℂ) • Q.root β := by
    rw [hUr, hVr, hrootβ]
    module
  have hcorSum : IsKilling.coroot β.1 = IsKilling.coroot U.1 + IsKilling.coroot V.1 := by
    change Q.coroot β = Q.coroot U + Q.coroot V
    rw [hUc, hVc]
    change IsKilling.coroot β.1 = (r : ℂ) • IsKilling.coroot (f u).1 +
      (-(s : ℂ)) • IsKilling.coroot (f v).1
    rw [hcorβ]
    module
  have hbound (i j : bC.root) : Q.pairingIn ℤ i j ≤ 2 := by
    obtain ⟨i, rfl⟩ := f.surjective i
    obtain ⟨j, rfl⟩ := f.surjective j
    rw [← hpair i j]
    change P.pairingIn ℤ i j ≤ 2
    have h := RootPairing.IsNotG2.pairingIn_mem_zero_one_two (P := P) i j
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    omega
  have hInvC : Function.Involutive (complexificationLieEquiv θ) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul z w => rw [complexificationLieEquiv_tmul, complexificationLieEquiv_tmul, hθ.1 w]
    | add z w hz hw => simp only [map_add, hz, hw]
  have hComp : ∀ y ∈ rootSpace bC (β.1 : bC → ℂ), complexificationLieEquiv θ y = y := by
    apply compact_short_root_of_eigenvector_in_orthogonal_plane bC
      (complexificationLieEquiv θ) hInvC β U V huv0 hvu0 hrootSum hcorSum
      (fun j ↦ ⟨hbound j U, hbound j V⟩) hImag hUN hVN x hx hθx
    · rw [hcorD]
      exact hDx
    · intro z hzU hzV
      apply hker z
      · change Q.root U z = 0 at hzU
        rw [hUr, LinearMap.smul_apply, smul_eq_mul] at hzU
        exact (mul_eq_zero.mp hzU).resolve_left (by rcases hrC with h | h <;> rw [h] <;> norm_num)
      · change Q.root V z = 0 at hzV
        rw [hVr, LinearMap.smul_apply, smul_eq_mul] at hzV
        exact (mul_eq_zero.mp hzV).resolve_left (by rcases hsC with h | h <;> rw [h] <;> norm_num)
  have hγu : P.pairing γ u = 1 := by
    have h := DFunLike.congr_fun hu (IsKilling.coroot u.1)
    change u.1 (IsKilling.coroot u.1) =
      γ.1 (IsKilling.coroot u.1) + α.1 (IsKilling.coroot u.1) at h
    have hself := IsKilling.root_apply_coroot (a.isNonZero_coe_root u)
    change γ.1 (IsKilling.coroot u.1) = 1
    linarith
  let B₀ := P.posRootForm ℤ
  have hγα : B₀.rootLength γ = B₀.rootLength α := by
    have h₁ := B₀.pairingIn_mul_eq_pairingIn_mul_swap γ u
    have h₂ := B₀.pairingIn_mul_eq_pairingIn_mul_swap α u
    rw [hInt u γ 2 huγ, hInt γ u 1 (by simpa only [Int.cast_one] using hγu)] at h₁
    rw [hInt u α 2 huα, hInt α u 1 (by simpa only [Int.cast_one] using hαuP)] at h₂
    omega
  have hδlength : B₀.rootLength δ = B₀.rootLength α := by
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
    · have hd : δ = γ := P.root.injective (by rw [hδroot, huP, hvP]; module)
      rw [hd, hγα]
    · have hd : δ = α := P.root.injective (by rw [hδroot, huP, hvP]; module)
      rw [hd]
    · have hd : δ = P.reflectionPerm α α := P.root.injective (by
        rw [P.root_reflectionPerm, P.reflection_apply_self, hδroot, huP, hvP]; module)
      rw [hd, B₀.rootLength_reflectionPerm_self]
    · have hd : δ = P.reflectionPerm γ γ := P.root.injective (by
        rw [P.root_reflectionPerm, P.reflection_apply_self, hδroot, huP, hvP]; module)
      rw [hd, B₀.rootLength_reflectionPerm_self, hγα]
  refine ⟨β, ?_, hImag, hComp, ?_⟩
  · rw [hcorD, hD]
  · exact (hlength δ).symm.trans hδlength


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- Every prescribed compact coroot of the short length in the plane of
the two selected long coroots is the normalized compact half bracket, up to sign.

Blueprint: unitary_shimura.compact_short_coroot_of_cayley
-/
theorem compact_short_coroot_eq_or_eq_neg_half_bracket_of_normalized_cayley
    [LieAlgebra.IsSemisimple ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    [(IsKilling.rootSystem a).IsNotG2]
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution θ)
    (ha : ∀ h : a, θ (h : L) = -(h : L))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace L (j.1 : a → ℝ))
    (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = θ (φ j X))
    (B : (IsKilling.rootSystem a).RootPositiveForm ℤ)
    (S : Finset a.root) (hS : (↑S : Set a.root).Pairwise
      (IsKilling.rootSystem a).IsStronglyOrthogonal)
    (hmax : ∀ j ∈ S, ∀ δ, B.rootLength δ ≤ B.rootLength j)
    (γ α u v : a.root) (huS : u ∈ S) (hvS : v ∈ S) (huv : u ≠ v)
    (hu : (u.1 : a →ₗ[ℝ] ℝ) = (γ.1 : a →ₗ[ℝ] ℝ) + (α.1 : a →ₗ[ℝ] ℝ))
    (hv : (v.1 : a →ₗ[ℝ] ℝ) = -(γ.1 : a →ₗ[ℝ] ℝ) + (α.1 : a →ₗ[ℝ] ℝ))
    (huγ : u.1 (IsKilling.coroot γ.1) = 2) (hvγ : v.1 (IsKilling.coroot γ.1) = -2)
    (huα : u.1 (IsKilling.coroot α.1) = 2) (hvα : v.1 (IsKilling.coroot α.1) = 2)
    (hαu : α.1 (IsKilling.coroot u.1) = 1) (hαv : α.1 (IsKilling.coroot v.1) = 1)
    (c : (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L))
    (hcU : ∀ w ∈ (⨅ j : S, LinearMap.ker (j.1.1 : a →ₗ[ℝ] ℝ)),
      c ((1 : ℂ) ⊗ₜ[ℝ] (w : L)) = (1 : ℂ) ⊗ₜ[ℝ] (w : L))
    (hcH : ∀ j ∈ S, c ((1 : ℂ) ⊗ₜ[ℝ] ((IsKilling.coroot j.1 : a) : L)) =
      Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ j))
    (hcE : ∀ j ∈ S, c ((1 : ℂ) ⊗ₜ[ℝ] φ j sl2E) = (1 : ℂ) ⊗ₜ[ℝ] φ j sl2E +
      Complex.I ⊗ₜ[ℝ] ((IsKilling.coroot j.1 : a) : L) + (1 : ℂ) ⊗ₜ[ℝ] φ j sl2F) :
    let aC := complexifiedLieSubalgebra a
    letI : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
    let bC := aC.map c.toLieHom
    letI : bC.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
    letI : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
    (∀ z : bC, complexificationLieEquiv θ (z : ℂ ⊗[ℝ] L) ∈ bC) →
      ∀ δ : bC.root,
        ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength δ =
          ((IsKilling.rootSystem a).posRootForm ℤ).rootLength α →
        (∃ t w : ℂ, ((IsKilling.coroot δ.1 : bC) : ℂ ⊗[ℝ] L) =
          t • (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ u)) +
            w • (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ v))) →
        (∀ y ∈ rootSpace bC (δ.1 : bC → ℂ), complexificationLieEquiv θ y = y) →
        (((IsKilling.coroot δ.1 : bC) : ℂ ⊗[ℝ] L) = Complex.I ⊗ₜ[ℝ]
          ((2⁻¹ : ℝ) • ⁅normalizedRootGenerator (φ γ), normalizedRootGenerator (φ α)⁆) ∨
        ((IsKilling.coroot δ.1 : bC) : ℂ ⊗[ℝ] L) = -(Complex.I ⊗ₜ[ℝ]
          ((2⁻¹ : ℝ) • ⁅normalizedRootGenerator (φ γ), normalizedRootGenerator (φ α)⁆))) := by
  intro aC bC hstable δ hδlen hδplane hδC
  let haC : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  let hbC : bC.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
  let hK : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
  let P := IsKilling.rootSystem a
  let Q := IsKilling.rootSystem bC
  let Z (j : a.root) := normalizedRootGenerator (φ j)
  let D := (2⁻¹ : ℝ) • ⁅Z γ, Z α⁆
  obtain ⟨β, hβcor, hβImag, hβC, hβlen⟩ :=
    exists_compact_imaginary_short_coroot_of_normalized_cayley a θ hθ ha φ hφ he hτ
      B S hS hmax γ α u v huS hvS huv hu hv huγ hvγ huα hvα hαu hαv c
      hcU hcH hcE hstable
  obtain ⟨f, hval, hcor, hpair, hlength⟩ := exists_cayleyCartan_rootEquiv_preserves_length a c
  obtain ⟨huImag, huNC, _⟩ := noncompact_imaginary_root_of_normalized_cayley a θ hθ.1
    ha u (φ u) (hφ u) (he u) (hτ u) c (hcE u huS) (f u) (hcor u) hstable
  obtain ⟨hvImag, hvNC, _⟩ := noncompact_imaginary_root_of_normalized_cayley a θ hθ.1
    ha v (φ v) (hφ v) (he v) (hτ v) c (hcE v hvS) (f v) (hcor v) hstable
  have hInt (i j : a.root) (n : ℤ) (h : P.pairing i j = (n : ℝ)) :
      P.pairingIn ℤ i j = n := by
    apply Int.cast_injective (α := ℝ)
    exact (P.algebraMap_pairingIn ℤ i j).trans h
  have hpair0 (i j : a.root) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
      Q.pairing (f i) (f j) = 0 := by
    obtain ⟨hn, hno, ha', hs'⟩ := hS hi hj hne
    have hp : P.pairing i j = 0 :=
      P.pairing_eq_zero_of_add_notMem_of_sub_notMem hn hno ha' hs'
    have hpInt := hInt i j 0 (by simpa only [Int.cast_zero] using hp)
    have hq := Q.algebraMap_pairingIn ℤ (f i) (f j)
    rw [← hpair i j, hpInt] at hq
    simpa only [map_zero] using hq.symm
  let B₀ := P.posRootForm ℤ
  have hαuP : P.pairing α u = 1 := hαu
  have hαvP : P.pairing α v = 1 := hαv
  have huLength : B₀.rootLength u = 2 * B₀.rootLength α := by
    have h := B₀.pairingIn_mul_eq_pairingIn_mul_swap α u
    rw [hInt u α 2 huα, hInt α u 1 (by simpa only [Int.cast_one] using hαuP)] at h
    omega
  have hvLength : B₀.rootLength v = 2 * B₀.rootLength α := by
    have h := B₀.pairingIn_mul_eq_pairingIn_mul_swap α v
    rw [hInt v α 2 hvα, hInt α v 1 (by simpa only [Int.cast_one] using hαvP)] at h
    omega
  have huLengthQ : (Q.posRootForm ℤ).rootLength (f u) =
      2 * (Q.posRootForm ℤ).rootLength β := by
    calc
      (Q.posRootForm ℤ).rootLength (f u) = B₀.rootLength u := (hlength u).symm
      _ = 2 * B₀.rootLength α := huLength
      _ = 2 * (Q.posRootForm ℤ).rootLength β := by rw [hβlen]
  have hvLengthQ : (Q.posRootForm ℤ).rootLength (f v) =
      2 * (Q.posRootForm ℤ).rootLength β := by
    calc
      (Q.posRootForm ℤ).rootLength (f v) = B₀.rootLength v := (hlength v).symm
      _ = 2 * B₀.rootLength α := hvLength
      _ = 2 * (Q.posRootForm ℤ).rootLength β := by rw [hβlen]
  obtain ⟨r, s, hr, hs, hbr, hsq⟩ :=
    exists_brackets_normalizedShortGenerators a θ hθ ha φ hφ he hτ γ α u v
      hu hv huγ hvγ huα hvα hαu hαv
  have hD : D = r • Z u - s • Z v := by
    change (2⁻¹ : ℝ) • ⁅Z γ, Z α⁆ = _
    rw [hbr]
    module
  have hSigned : (r : ℂ) • ((IsKilling.coroot (f u).1 : bC) : ℂ ⊗[ℝ] L) -
      (s : ℂ) • ((IsKilling.coroot (f v).1 : bC) : ℂ ⊗[ℝ] L) =
        Complex.I ⊗ₜ[ℝ] D := by
    rw [hD, hcor u, hcor v, hcH u huS, hcH v hvS]
    simp only [TensorProduct.tmul_sub, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    rfl
  have hβplane : ∃ t w : ℂ, IsKilling.coroot β.1 =
      t • IsKilling.coroot (f u).1 + w • IsKilling.coroot (f v).1 := by
    refine ⟨(r : ℂ), -(s : ℂ), ?_⟩
    apply Subtype.ext
    change ((IsKilling.coroot β.1 : bC) : ℂ ⊗[ℝ] L) =
      (r : ℂ) • ((IsKilling.coroot (f u).1 : bC) : ℂ ⊗[ℝ] L) +
      (-(s : ℂ)) • ((IsKilling.coroot (f v).1 : bC) : ℂ ⊗[ℝ] L)
    calc
      ((IsKilling.coroot β.1 : bC) : ℂ ⊗[ℝ] L) = Complex.I ⊗ₜ[ℝ] D := hβcor
      _ = _ := by rw [← hSigned]; module
  have hδplane' : ∃ t w : ℂ, IsKilling.coroot δ.1 =
      t • IsKilling.coroot (f u).1 + w • IsKilling.coroot (f v).1 := by
    obtain ⟨t, w, htw⟩ := hδplane
    refine ⟨t, w, ?_⟩
    apply Subtype.ext
    change ((IsKilling.coroot δ.1 : bC) : ℂ ⊗[ℝ] L) =
      t • ((IsKilling.coroot (f u).1 : bC) : ℂ ⊗[ℝ] L) +
      w • ((IsKilling.coroot (f v).1 : bC) : ℂ ⊗[ℝ] L)
    rw [hcor u, hcor v, hcH u huS, hcH v hvS]
    exact htw
  have hInvC : Function.Involutive (complexificationLieEquiv θ) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul z w => rw [complexificationLieEquiv_tmul, complexificationLieEquiv_tmul, hθ.1 w]
    | add z w hz hw => simp only [map_add, hz, hw]
  have hsame := compact_short_coroot_eq_or_eq_neg_of_common_long_coroot_plane bC
    (complexificationLieEquiv θ) hInvC hstable (Q.posRootForm ℤ) β (f u) (f v) δ
    (hpair0 u v huS hvS huv) (hpair0 v u hvS huS huv.symm) huLengthQ hvLengthQ
    (hδlen.trans hβlen.symm) hβplane hδplane' hβImag hβC huImag hvImag huNC hvNC hδC
  rcases hsame with hsame | hsame
  · left
    exact (congrArg (fun z : bC ↦ (z : ℂ ⊗[ℝ] L)) hsame).trans hβcor
  · right
    have h := congrArg (fun z : bC ↦ (z : ℂ ⊗[ℝ] L)) hsame
    change ((IsKilling.coroot δ.1 : bC) : ℂ ⊗[ℝ] L) =
      -((IsKilling.coroot β.1 : bC) : ℂ ⊗[ℝ] L) at h
    exact h.trans (congrArg Neg.neg hβcor)


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- Every compact imaginary strictly short coroot at the Cayley Cartan
of a supplied maximal-length family is a normalized compact half bracket,
up to sign, with the required double-bracket identity.

Blueprint: unitary_shimura.compact_short_coroot_of_cayley
-/
theorem exists_compact_short_coroot_eq_signed_half_bracket_of_cayley
    [LieAlgebra.IsSemisimple ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    [(IsKilling.rootSystem a).IsNotG2]
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution θ)
    (ha : ∀ h : a, θ (h : L) = -(h : L))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace L (j.1 : a → ℝ))
    (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = θ (φ j X))
    (S : Finset a.root) (hS : (↑S : Set a.root).Pairwise
      (IsKilling.rootSystem a).IsStronglyOrthogonal)
    (hmax : ∀ j ∈ S, ∀ δ, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength δ ≤
      ((IsKilling.rootSystem a).posRootForm ℤ).rootLength j)
    (c : (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L))
    (hcU : ∀ w ∈ (⨅ j : S, LinearMap.ker (j.1.1 : a →ₗ[ℝ] ℝ)),
      c ((1 : ℂ) ⊗ₜ[ℝ] (w : L)) = (1 : ℂ) ⊗ₜ[ℝ] (w : L))
    (hcH : ∀ j ∈ S, c ((1 : ℂ) ⊗ₜ[ℝ] ((IsKilling.coroot j.1 : a) : L)) =
      Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ j))
    (hcE : ∀ j ∈ S, c ((1 : ℂ) ⊗ₜ[ℝ] φ j sl2E) = (1 : ℂ) ⊗ₜ[ℝ] φ j sl2E +
      Complex.I ⊗ₜ[ℝ] ((IsKilling.coroot j.1 : a) : L) + (1 : ℂ) ⊗ₜ[ℝ] φ j sl2F) :
    let aC := complexifiedLieSubalgebra a
    letI : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
    let bC := aC.map c.toLieHom
    letI : bC.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
    letI : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
    (∀ z : bC, complexificationLieEquiv θ (z : ℂ ⊗[ℝ] L) ∈ bC) →
      ∀ δ : bC.root,
        (∀ z : bC, ∃ z' : bC,
          complexificationLieEquiv (θ) (z : ℂ ⊗[ℝ] L) =
            (z' : ℂ ⊗[ℝ] L) ∧ δ.1 z' = δ.1 z) →
        (∀ y ∈ rootSpace bC (δ.1 : bC → ℂ),
          complexificationLieEquiv (θ) y = y) →
        (∃ η : bC.root, ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength δ <
          ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength η) →
        ∃ α γ : a.root,
          ((IsKilling.rootSystem a).posRootForm ℤ).rootLength α =
            ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength δ ∧
          θ (normalizedRootGenerator (φ γ)) = normalizedRootGenerator (φ γ) ∧
          ⁅normalizedRootGenerator (φ γ),
            ⁅normalizedRootGenerator (φ γ), normalizedRootGenerator (φ α)⁆⁆ =
              (-4 : ℝ) • normalizedRootGenerator (φ α) ∧
          (((IsKilling.coroot δ.1 : bC) : ℂ ⊗[ℝ] L) = Complex.I ⊗ₜ[ℝ]
            ((2⁻¹ : ℝ) • ⁅normalizedRootGenerator (φ γ), normalizedRootGenerator (φ α)⁆) ∨
          ((IsKilling.coroot δ.1 : bC) : ℂ ⊗[ℝ] L) = -(Complex.I ⊗ₜ[ℝ]
            ((2⁻¹ : ℝ) • ⁅normalizedRootGenerator (φ γ), normalizedRootGenerator (φ α)⁆))) := by
  classical
  intro aC bC hstable δ hδImag hδC hδshort
  let ϑ := θ
  let haC : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  let hbC : bC.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
  let hK : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
  let P := IsKilling.rootSystem a
  let Q := IsKilling.rootSystem bC
  let B₀ := P.posRootForm ℤ
  let e := aC.equivMapOfInjective (f := c.toLieHom) c.injective
  have hfix (j : a.root) : ϑ (normalizedRootGenerator (φ j)) =
      normalizedRootGenerator (φ j) := by
    simpa only [sl2NegativeTranspose_compactGenerator, normalizedRootGenerator] using
      (hτ j sl2CompactGenerator).symm
  have hH (j : a.root) (hj : j ∈ S) :
      complexificationLieEquiv ϑ
        (c ((1 : ℂ) ⊗ₜ[ℝ] ((IsKilling.coroot j.1 : a) : L))) =
      c ((1 : ℂ) ⊗ₜ[ℝ] ((IsKilling.coroot j.1 : a) : L)) := by
    rw [hcH j hj, complexificationLieEquiv_tmul, hfix]
  obtain ⟨ξ, hξval, hξImag⟩ := imaginary_root_coordinates_of_cayley a S hS ϑ ha c hcU hH
    (fun z hz ↦ hstable ⟨z, hz⟩) δ
  have hCoord := hξImag.mp hδImag
  obtain ⟨f, hval, hcor, hpair, hlength⟩ := exists_cayleyCartan_rootEquiv_preserves_length a c
  have hfξ : f ξ = δ := by
    apply Subtype.ext
    apply Weight.ext
    intro z
    obtain ⟨w, rfl⟩ := e.surjective z
    let d : aC →ₗ[ℂ] ℂ := ((f ξ).1 : bC →ₗ[ℂ] ℂ).comp e.toLinearMap -
      (δ.1 : bC →ₗ[ℂ] ℂ).comp e.toLinearMap
    have hd : d = 0 := by
      apply complexifiedLieSubalgebra_linearMap_eq_zero_of_one_tmul a
      intro v hv
      change (f ξ).1 (e ⟨_, hv⟩) - δ.1 (e ⟨_, hv⟩) = 0
      rw [hval ξ v hv, hξval v hv, sub_self]
    exact sub_eq_zero.mp (show d w = 0 by rw [hd, LinearMap.zero_apply])
  have hξlen : B₀.rootLength ξ = (Q.posRootForm ℤ).rootLength δ := by
    simpa only [hfξ] using hlength ξ
  have hSnonempty : S.Nonempty := by
    by_contra hn
    have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    rw [hSempty, Finset.sum_empty] at hCoord
    exact (a.isNonZero_coe_root ξ)
      (congrArg (fun p : a →ₗ[ℝ] ℝ ↦ (p : a → ℝ)) hCoord)
  obtain ⟨j₀, hj₀⟩ := hSnonempty
  obtain ⟨η, hη⟩ := hδshort
  obtain ⟨j, rfl⟩ := f.surjective η
  have hshort : B₀.rootLength ξ < B₀.rootLength j₀ := by
    have hξj : B₀.rootLength ξ < B₀.rootLength j := by
      calc
        B₀.rootLength ξ = (Q.posRootForm ℤ).rootLength δ := hξlen
        _ < (Q.posRootForm ℤ).rootLength (f j) := hη
        _ = B₀.rootLength j := (hlength j).symm
    exact lt_of_lt_of_le hξj (hmax j₀ hj₀ j)
  have htwo : B₀.rootLength j₀ = 2 * B₀.rootLength ξ :=
    rootLength_eq_two_mul_of_lt_of_isNotG2 P B₀ ξ j₀ hshort
  have hLength (j : a.root) (hj : j ∈ S) :
      B₀.rootLength j = 2 * B₀.rootLength ξ := by
    exact (le_antisymm (hmax j₀ hj₀ j) (hmax j hj j₀)).trans htwo
  obtain ⟨u, huS, v, hvS, huv, r, s, hr, hs', hξroot⟩ :=
    exists_two_signed_root_coordinates_of_double_rootLength a B₀ S ξ hLength hCoord
  obtain ⟨hn, hno, hadd, hsub⟩ := hS huS hvS huv
  have huv0 : P.pairing u v = 0 :=
    P.pairing_eq_zero_of_add_notMem_of_sub_notMem hn hno hadd hsub
  obtain ⟨hn', hno', hadd', hsub'⟩ := hS hvS huS huv.symm
  have hvu0 : P.pairing v u = 0 :=
    P.pairing_eq_zero_of_add_notMem_of_sub_notMem hn' hno' hadd' hsub'
  obtain ⟨α, hsum, hαlen⟩ := exists_root_half_sum_of_signed_half_sum P B₀ ξ u v
    huv0 hvu0 r s hr hs' hξroot
  have huLength : B₀.rootLength u = 2 * B₀.rootLength α := by
    rw [hαlen]
    exact hLength u huS
  have hvLength : B₀.rootLength v = 2 * B₀.rootLength α := by
    rw [hαlen]
    exact hLength v hvS
  obtain ⟨t, w, hξcor⟩ := (root_plane_iff_coroot_plane P ξ u v).mp
    ⟨r / 2, s / 2, hξroot⟩
  let J : a →ₗ[ℝ] (ℂ ⊗[ℝ] L) :=
    (c.toLinearEquiv.toLinearMap.restrictScalars ℝ).comp
      ((TensorProduct.mk ℝ ℂ L 1).comp a.incl.toLinearMap)
  have hJ (j : a.root) : J (P.coroot j) =
      ((IsKilling.coroot (f j).1 : bC) : ℂ ⊗[ℝ] L) := (hcor j).symm
  have hsmul (t : ℝ) (z : ℂ ⊗[ℝ] L) : t • z = (t : ℂ) • z :=
    (IsScalarTower.algebraMap_smul (A := ℂ) t z).symm
  have hδplane : ∃ t w : ℂ, ((IsKilling.coroot δ.1 : bC) : ℂ ⊗[ℝ] L) =
      t • (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ u)) +
        w • (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ v)) := by
    refine ⟨(t : ℂ), (w : ℂ), ?_⟩
    have h := congrArg J hξcor
    rw [map_add, map_smul, map_smul, hJ, hJ, hJ, hfξ, hsmul, hsmul,
      hcor u, hcor v, hcH u huS, hcH v hvS] at h
    exact h
  obtain ⟨γ, _, huEq, hvEq, huγ, hvγ, huα, hvα, hαu, hαv⟩ :=
    exists_short_string_of_half_sum_orthogonal_long_roots a B₀ α u v
      huLength hvLength huv0 hsum
  have hsame := compact_short_coroot_eq_or_eq_neg_half_bracket_of_normalized_cayley
    a θ hθ ha φ hφ he hτ B₀ S hS hmax γ α u v huS hvS huv
    huEq hvEq huγ hvγ huα hvα hαu hαv c hcU hcH hcE hstable δ
    (hξlen.symm.trans hαlen.symm) hδplane hδC
  obtain ⟨_, _, _, _, _, hsq⟩ :=
    exists_brackets_normalizedShortGenerators a θ hθ ha φ hφ he hτ γ α u v
      huEq hvEq huγ hvγ huα hvα hαu hαv
  exact ⟨α, γ, hαlen.trans hξlen, hfix γ, hsq, hsame⟩

end Langlands.RealCoveringGroups
