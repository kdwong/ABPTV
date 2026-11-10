import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveredShortCorootAtFundamentalCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveredRootWeylConjugacy
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SelectedShortRootPlane

/-!
# Split short generators at a prescribed fundamental Cartan

Home node: `unitary_shimura.short_generator_at_fundamental_cartan`.
The supplied maximal-length family has self-centralizing compact span.
The Cartan and conjugating elements are the original covering-group objects.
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
set_option maxHeartbeats 3600000 in
/-- Every strictly short split generator is compact-identity-component conjugate, up
to sign, to a compact imaginary coroot at the prescribed fundamental Cartan, under
the stated self-centralizing maximal-length-family hypothesis.

Blueprint: unitary_shimura.short_generator_at_fundamental_cartan
-/
theorem exists_preimageIdentity_conjugates_short_generator_at_fundamentalCartan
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
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, E) G)]
    [(IsKilling.rootSystem a).IsNotG2]
    (ha : ∀ x : a, ϑ (x : GroupLieAlgebra 𝓘(ℝ, E) G) = -(x : _))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root,
      φ j sl2E ∈ weightSpace (GroupLieAlgebra 𝓘(ℝ, E) G) (j.1 : a → ℝ))
    (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = ϑ (φ j X))
    (S : Finset a.root) (hS : (↑S : Set a.root).Pairwise
      (IsKilling.rootSystem a).IsStronglyOrthogonal)
    (hmax : ∀ j ∈ S, ∀ δ, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength δ ≤
      ((IsKilling.rootSystem a).posRootForm ℤ).rootLength j)
    (hcent : ∀ X : fixedLieSubalgebra ϑ,
      (∀ j ∈ S, ⁅normalizedRootGenerator (φ j), (X : GroupLieAlgebra 𝓘(ℝ, E) G)⁆ = 0) →
        (X : GroupLieAlgebra 𝓘(ℝ, E) G) ∈ Submodule.span ℝ
          ((fun j ↦ normalizedRootGenerator (φ j)) '' (↑S : Set a.root)))
    (b : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) [b.IsCartanSubalgebra]
    (hbStable : ∀ x ∈ b, ϑ x ∈ b)
    (hbCentral : ∀ x : fixedLieSubalgebra ϑ,
      (∀ y ∈ b ⊓ fixedLieSubalgebra ϑ, ⁅(x : _), y⁆ = 0) ↔
        (x : GroupLieAlgebra 𝓘(ℝ, E) G) ∈ b) :
    let bC := complexifiedLieSubalgebra b
    letI : bC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra b
    letI : IsKilling ℂ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) := isKilling_complexification
    ∀ ξ : a.root,
      (∃ η : a.root, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength ξ <
        ((IsKilling.rootSystem a).posRootForm ℤ).rootLength η) →
      ∃ δ : bC.root,
        (∀ z : bC, ∃ z' : bC,
          complexificationLieEquiv ϑ (z : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) =
            (z' : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) ∧ δ.1 z' = δ.1 z) ∧
        (∀ y ∈ rootSpace bC (δ.1 : bC → ℂ),
          complexificationLieEquiv ϑ y = y) ∧
        (∃ η : bC.root, ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength δ <
          ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength η) ∧
        ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength δ =
          ((IsKilling.rootSystem a).posRootForm ℤ).rootLength ξ ∧
        ∃ k : C.preimage (cartanFixedSubgroup θ),
          k ∈ connectedComponent (1 : C.preimage (cartanFixedSubgroup θ)) ∧
          (((IsKilling.coroot δ.1 : bC) : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) =
            complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, E)) (k : G))
              (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ ξ)) ∨
          ((IsKilling.coroot δ.1 : bC) : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) =
            -complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, E)) (k : G))
              (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ ξ))) := by
  intro bC
  let I := 𝓘(ℝ, E)
  let L := GroupLieAlgebra I G
  let e := doubleCoverDifferential hC
  let θd := mulAutDifferential θ hs hi
  let ϑC := complexificationLieEquiv ϑ
  let : bC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra b
  let : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
  have heϑ (x : L) : e (ϑ x) = θd (e x) := hϑ x
  let Z (j : a.root) := normalizedRootGenerator (φ j)
  obtain ⟨c, b₁, hb₁, _, hb₁C, hcU, hc, hstable₁, hfix₁, _⟩ :=
    exists_cayley_realCartan_fixes_commonRootKernel a ϑ ha S hS φ
      (fun j _ ↦ hφ j) (fun j _ ↦ he j) (fun j _ ↦ hτ j)
  let : b₁.IsCartanSubalgebra := hb₁
  have hcentral₁ (x : fixedLieSubalgebra ϑ) :
      (∀ y ∈ b₁ ⊓ fixedLieSubalgebra ϑ, ⁅(x : L), y⁆ = 0) ↔ (x : L) ∈ b₁ := by
    constructor
    · intro hx
      let T := Submodule.span ℝ (Z '' (↑S : Set a.root))
      have hxT : (x : L) ∈ T := hcent x (fun j hj ↦ by
        have hjT : Z j ∈ T := Submodule.subset_span ⟨j, hj, rfl⟩
        have hjB : Z j ∈ (b₁ ⊓ fixedLieSubalgebra ϑ).toSubmodule := hfix₁.symm ▸ hjT
        rw [← lie_skew, hx _ hjB, neg_zero])
      have hxB : (x : L) ∈ (b₁ ⊓ fixedLieSubalgebra ϑ).toSubmodule := hfix₁.symm ▸ hxT
      exact (show (x : L) ∈ b₁ ∧ (x : L) ∈ fixedLieSubalgebra ϑ from hxB).1
    · intro hx y hy
      have hyb : y ∈ b₁ := (show y ∈ b₁ ∧ y ∈ fixedLieSubalgebra ϑ from hy).1
      exact congrArg Subtype.val (trivial_lie_zero b₁ b₁ ⟨_, hx⟩ ⟨_, hyb⟩)
  obtain ⟨u, hu, huMap⟩ := exists_preimageIdentity_maps_fundamentalCartan
    C hC θ hs hi ρ hρ hρi hθ ϑ hϑ b₁ b hcentral₁ hbCentral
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
      e (ϑ (A x)) = θd (e (A x)) := heϑ _
      _ = θd (LieGroups.lieAdjoint (I := 𝓘(ℝ, F)) (C.proj (u : G)) (e x)) :=
        congrArg θd (hAd x)
      _ = LieGroups.lieAdjoint (I := 𝓘(ℝ, F)) (C.proj (u : G)) (θd (e x)) := hd
      _ = LieGroups.lieAdjoint (I := 𝓘(ℝ, F)) (C.proj (u : G)) (e (ϑ x)) :=
        congrArg (fun z ↦ LieGroups.lieAdjoint (I := 𝓘(ℝ, F)) (C.proj (u : G)) z)
          (heϑ x).symm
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
      congrArg (fun d : LieSubalgebra ℂ (ℂ ⊗[ℝ] L) ↦ d.map AC.toLieHom) hb₁C.symm
    _ = complexifiedLieSubalgebra (b₁.map A.toLieHom) :=
      (complexifiedLieSubalgebra_map_lieEquiv b₁ A).symm
    _ = bC := congrArg complexifiedLieSubalgebra huMap
  have hstablet (z : t) : ϑC (z : ℂ ⊗[ℝ] L) ∈ t := by
    change ϑC (z : ℂ ⊗[ℝ] L) ∈ (complexifiedLieSubalgebra a).map c.toLieHom
    rw [← hb₁C]
    exact complexificationLieEquiv_mem_complexifiedLieSubalgebra b₁ ϑ hstable₁
      (by rw [hb₁C]; exact z.property)
  obtain ⟨R, hcorR, hspaceR, hlenR⟩ := exists_rootEquiv_of_complexCartan_map t AC
  have hCartan : IsCartanInvolution ϑ :=
    cartanInvolution_of_intertwining_lieEquiv e ϑ θd hθ hϑ
  intro ξ hshort
  obtain ⟨α, γ, p, hp, q, hq, hpq, hαlen, hγlen,
      hpRoot, hqRoot, hpγ, hqγ, hpα, hqα, hαp, hαq⟩ :=
    exists_short_string_in_selfCentralizing_maximal_family a ϑ ha φ hφ he hτ
      S hS hmax hcent ξ hshort
  obtain ⟨β, hcorβ, hImagβ, hcompβ, hβlen⟩ :=
    exists_compact_imaginary_short_coroot_of_normalized_cayley a ϑ hCartan ha φ hφ he hτ
      ((IsKilling.rootSystem a).posRootForm ℤ) S hS hmax γ α p q hp hq hpq
      hpRoot hqRoot hpγ hqγ hpα hqα hαp hαq c hcU
      (fun j hj ↦ (hc j hj).1) (fun j hj ↦ (hc j hj).2) hstablet
  obtain ⟨r, s, hr, hs', hbr, hsq, _⟩ :=
    exists_brackets_normalizedShortGenerators_both a ϑ hCartan ha φ hφ he hτ γ α p q
      hpRoot hqRoot hpγ hqγ hpα hqα hαp hαq
  have hfixγ : ϑ (Z γ) = Z γ := by
    simpa only [Z, normalizedRootGenerator, sl2NegativeTranspose_compactGenerator]
      using (hτ γ sl2CompactGenerator).symm
  have hZγ : θd (e (Z γ)) = e (Z γ) :=
    (heϑ (Z γ)).symm.trans (congrArg e hfixγ)
  obtain ⟨v, hv, hrot⟩ := exists_preimageIdentity_adjoint_eq_half_bracket_of_square
    C hC θ hs hi ρ hρ hρi (Z γ) (Z α) hZγ hsq
  obtain ⟨w, hw, hweyl⟩ := exists_preimageIdentity_conjugates_generators_of_rootLength_eq
    C hC θ hs hi ρ hρ hρi a ϑ hϑ ha φ hφ he hτ ξ α hαlen.symm
  let K := C.preimage (cartanFixedSubgroup θ)
  let k : K := u * v * w
  have hk : k ∈ connectedComponent (1 : K) :=
    (Subgroup.connectedComponentOfOne K).mul_mem
      ((Subgroup.connectedComponentOfOne K).mul_mem hu hv) hw
  have hweylC :
      complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) (w : G))
          (Complex.I ⊗ₜ[ℝ] Z ξ) = Complex.I ⊗ₜ[ℝ] Z α ∨
      complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) (w : G))
          (Complex.I ⊗ₜ[ℝ] Z ξ) = -(Complex.I ⊗ₜ[ℝ] Z α) := by
    simp only [complexificationLieEquiv_tmul]
    exact hweyl.imp (congrArg (fun x : L ↦ Complex.I ⊗ₜ[ℝ] x))
      (fun h ↦ (congrArg (fun x : L ↦ Complex.I ⊗ₜ[ℝ] x) h).trans
        (TensorProduct.tmul_neg _ _))
  have hrotC :
      complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) (v : G))
          (Complex.I ⊗ₜ[ℝ] Z α) = ((IsKilling.coroot β.1 : t) : ℂ ⊗[ℝ] L) := by
    rw [hcorβ, complexificationLieEquiv_tmul]
    change Complex.I ⊗ₜ[ℝ] LieGroups.lieAdjoint (I := I) (v : G) (Z α) = _
    rw [hrot]
  have hmul : complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) (k : G))
        (Complex.I ⊗ₜ[ℝ] Z ξ) = AC
      (complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) (v : G))
        (complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) (w : G))
          (Complex.I ⊗ₜ[ℝ] Z ξ))) := by
    simp only [AC, complexificationLieEquiv_tmul]
    change Complex.I ⊗ₜ[ℝ] LieGroups.lieAdjoint (I := I) ((u * v * w : K) : G) (Z ξ) = _
    rw [Subgroup.coe_mul, Subgroup.coe_mul, LieGroups.lieAdjoint_mul,
      LieGroups.lieAdjoint_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    rfl
  have hcompR : ∀ y ∈ rootSpace t' ((R β).1 : t' → ℂ), ϑC y = y := by
    intro y hy
    obtain ⟨x, rfl⟩ := AC.surjective y
    exact (hcommC x).trans (congrArg AC (hcompβ x ((hspaceR β x).mp hy)))
  have hstableR (z : t') : ϑC (z : ℂ ⊗[ℝ] L) ∈ t' := by
    obtain ⟨x, hx, hxz⟩ := z.property
    have heq : AC x = (z : ℂ ⊗[ℝ] L) := hxz
    exact ⟨ϑC x, hstablet ⟨x, hx⟩, (hcommC x).symm.trans (congrArg ϑC heq)⟩
  obtain ⟨_, X, _, htX, hX, _⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero
    (t'.isNonZero_coe_root (R β))
  have hImagR : ∀ z : t', ∃ z' : t',
      ϑC (z : ℂ ⊗[ℝ] L) = (z' : ℂ ⊗[ℝ] L) ∧ (R β).1 z' = (R β).1 z := by
    intro z
    let z' : t' := ⟨ϑC (z : ℂ ⊗[ℝ] L), hstableR z⟩
    refine ⟨z', rfl, ?_⟩
    have h : ⁅(z' : ℂ ⊗[ℝ] L), X⁆ = (R β).1 z • X := calc
      ⁅(z' : ℂ ⊗[ℝ] L), X⁆ = ⁅ϑC (z : ℂ ⊗[ℝ] L), ϑC X⁆ :=
        congrArg (fun y : ℂ ⊗[ℝ] L ↦ ⁅ϑC (z : ℂ ⊗[ℝ] L), y⁆) (hcompR X hX).symm
      _ = ϑC ⁅(z : ℂ ⊗[ℝ] L), X⁆ := (ϑC.map_lie _ _).symm
      _ = ϑC ((R β).1 z • X) :=
        congrArg ϑC (IsKilling.lie_eq_smul_of_mem_rootSpace hX z)
      _ = (R β).1 z • ϑC X := ϑC.map_smul _ _
      _ = (R β).1 z • X := congrArg (fun y : ℂ ⊗[ℝ] L ↦ (R β).1 z • y) (hcompR X hX)
    have h' := IsKilling.lie_eq_smul_of_mem_rootSpace hX z'
    exact smul_left_injective ℂ htX.e_ne_zero (h'.symm.trans h)
  have hcorRsign : ((IsKilling.coroot (R β).1 : t') : ℂ ⊗[ℝ] L) =
      complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) (k : G))
        (Complex.I ⊗ₜ[ℝ] Z ξ) ∨
      ((IsKilling.coroot (R β).1 : t') : ℂ ⊗[ℝ] L) =
      -complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) (k : G))
        (Complex.I ⊗ₜ[ℝ] Z ξ) := by
    rcases hweylC with hweylC | hweylC
    · exact Or.inl ((hcorR β).trans (by rw [hmul, hweylC, hrotC]))
    · refine Or.inr ((hcorR β).trans ?_)
      rw [hmul, hweylC, map_neg, hrotC, map_neg, neg_neg]
  have hlen : ((IsKilling.rootSystem t').posRootForm ℤ).rootLength (R β) =
      ((IsKilling.rootSystem a).posRootForm ℤ).rootLength ξ :=
    (hlenR β).symm.trans (hβlen.trans hαlen)
  have hshortR : ∃ η : t'.root,
      ((IsKilling.rootSystem t').posRootForm ℤ).rootLength (R β) <
        ((IsKilling.rootSystem t').posRootForm ℤ).rootLength η := by
    obtain ⟨η, hη⟩ := hshort
    obtain ⟨F, _, _, _, hlenF⟩ := exists_cayleyCartan_rootEquiv_preserves_length a c
    refine ⟨R (F η), ?_⟩
    rw [hlen, ← hlenR (F η), ← hlenF η]
    exact hη
  have hresult : ∃ δ : t'.root,
      (∀ z : t', ∃ z' : t', ϑC (z : ℂ ⊗[ℝ] L) = (z' : ℂ ⊗[ℝ] L) ∧ δ.1 z' = δ.1 z) ∧
      (∀ y ∈ rootSpace t' (δ.1 : t' → ℂ), ϑC y = y) ∧
      (∃ η : t'.root, ((IsKilling.rootSystem t').posRootForm ℤ).rootLength δ <
        ((IsKilling.rootSystem t').posRootForm ℤ).rootLength η) ∧
      ((IsKilling.rootSystem t').posRootForm ℤ).rootLength δ =
        ((IsKilling.rootSystem a).posRootForm ℤ).rootLength ξ ∧
      ∃ k : K, k ∈ connectedComponent (1 : K) ∧
        (((IsKilling.coroot δ.1 : t') : ℂ ⊗[ℝ] L) =
          complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) (k : G))
            (Complex.I ⊗ₜ[ℝ] Z ξ) ∨
        ((IsKilling.coroot δ.1 : t') : ℂ ⊗[ℝ] L) =
          -complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) (k : G))
            (Complex.I ⊗ₜ[ℝ] Z ξ)) :=
    ⟨R β, hImagR, hcompR, hshortR, hlen, k, hk, hcorRsign⟩
  have htransport (d : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)) (hd : d = t')
      [d.IsCartanSubalgebra] : ∃ δ : d.root,
      (∀ z : d, ∃ z' : d, ϑC (z : ℂ ⊗[ℝ] L) = (z' : ℂ ⊗[ℝ] L) ∧ δ.1 z' = δ.1 z) ∧
      (∀ y ∈ rootSpace d (δ.1 : d → ℂ), ϑC y = y) ∧
      (∃ η : d.root, ((IsKilling.rootSystem d).posRootForm ℤ).rootLength δ <
        ((IsKilling.rootSystem d).posRootForm ℤ).rootLength η) ∧
      ((IsKilling.rootSystem d).posRootForm ℤ).rootLength δ =
        ((IsKilling.rootSystem a).posRootForm ℤ).rootLength ξ ∧
      ∃ k : K, k ∈ connectedComponent (1 : K) ∧
        (((IsKilling.coroot δ.1 : d) : ℂ ⊗[ℝ] L) =
          complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) (k : G))
            (Complex.I ⊗ₜ[ℝ] Z ξ) ∨
        ((IsKilling.coroot δ.1 : d) : ℂ ⊗[ℝ] L) =
          -complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) (k : G))
            (Complex.I ⊗ₜ[ℝ] Z ξ)) := by
    subst d
    exact hresult
  exact htransport bC hMap.symm

end Langlands.RealCoveringGroups
