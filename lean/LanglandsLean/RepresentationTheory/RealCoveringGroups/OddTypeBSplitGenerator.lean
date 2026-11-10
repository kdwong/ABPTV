import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveredRootWeylConjugacy
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OddTypeBStronglyOrthogonal

/-!
# Split generators and imaginary coroots in odd type B

Home node: `unitary_shimura.odd_type_b_generator_conjugacy`.
-/

noncomputable section

open scoped ContDiff Manifold TensorProduct Matrix Matrix.Norms.Operator
open LieAlgebra LieModule
open scoped Classical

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
set_option maxHeartbeats 3200000 in
/-- Every original split generator in standard odd-rank B coordinates is conjugate,
up to sign, to a noncompact imaginary coroot at the prescribed fundamental Cartan.
The original smooth double cover and its normalized generators are retained.

Blueprint: unitary_shimura.odd_type_b_generator_conjugacy
-/
theorem exists_preimageIdentity_conjugates_odd_type_b_split_generator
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
    [(IsKilling.rootSystem a).IsIrreducible]
    {J : Type*} [Fintype J] [Nonempty J]
    (coords : Module.Basis ((J × Fin 2) ⊕ Unit) ℝ (Module.Dual ℝ a))
    (scale : ℝ) (hscale : 0 < scale)
    (hform : ∀ i j, ((IsKilling.rootSystem a).posRootForm ℤ).form (coords i) (coords j) =
      if i = j then scale else 0)
    (hroots : Set.range (IsKilling.rootSystem a).root = Langlands.RootData.rootSetB coords)
    (i : a.root) :
    let L := GroupLieAlgebra 𝓘(ℝ, E) G
    let bC := complexifiedLieSubalgebra b
    letI : bC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra b
    letI : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
    ∃ k : C.preimage (cartanFixedSubgroup θ),
      k ∈ connectedComponent (1 : C.preimage (cartanFixedSubgroup θ)) ∧
      ∃ β : bC.root,
        (((IsKilling.coroot β.1 : bC) : ℂ ⊗[ℝ] L) =
          complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, E)) (k : G))
            (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ i)) ∨
        ((IsKilling.coroot β.1 : bC) : ℂ ⊗[ℝ] L) =
          -complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, E)) (k : G))
            (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ i))) ∧
        (∀ z : bC, ∃ z' : bC, complexificationLieEquiv ϑ (z : ℂ ⊗[ℝ] L) =
          (z' : ℂ ⊗[ℝ] L) ∧ β.1 z' = β.1 z) ∧
        (∀ z ∈ rootSpace bC (β.1 : bC → ℂ), complexificationLieEquiv ϑ z = -z) := by
  intro L bC
  let : bC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra b
  let I := 𝓘(ℝ, E)
  let e := doubleCoverDifferential hC
  let θd := mulAutDifferential θ hs hi
  let ϑC := complexificationLieEquiv ϑ
  let hK : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
  have hCartan : IsCartanInvolution ϑ :=
    cartanInvolution_of_intertwining_lieEquiv e ϑ θd hθ hϑ
  let Z (j : a.root) := normalizedRootGenerator (φ j)
  obtain ⟨S, _, _, _, hS, hker, _, hselect⟩ :=
    exists_stronglyOrthogonal_family_with_short_of_rootSetB_odd
      a coords scale hscale hform hroots
  obtain ⟨j, hj, hijlen⟩ := hselect i
  obtain ⟨w, hw, hW⟩ := exists_preimageIdentity_conjugates_generators_of_rootLength_eq
    C hC θ hs hi ρ hρ hρi a ϑ hϑ ha φ hφ he hτ i j hijlen
  obtain ⟨c, b₁, hb₁, hsum, hBC, _, hc, hstable₁, hfix, _⟩ :=
    exists_cayley_realCartan_fixes_commonRootKernel a ϑ ha S hS φ
      (fun j _ ↦ hφ j) (fun j _ ↦ he j) (fun j _ ↦ hτ j)
  let : b₁.IsCartanSubalgebra := hb₁
  have hbT : b₁.toSubmodule = Submodule.span ℝ (Z '' (↑S : Set a.root)) := by
    rw [hker, Submodule.map_bot, bot_sup_eq] at hsum
    exact hsum
  have hcentral (x : fixedLieSubalgebra ϑ) :
      (∀ y ∈ b₁ ⊓ fixedLieSubalgebra ϑ, ⁅(x : L), y⁆ = 0) ↔ (x : L) ∈ b₁ := by
    constructor
    · intro hx
      have hn : (x : L) ∈ b₁.normalizer := by
        apply (b₁.mem_normalizer_iff (x : L)).mpr
        intro y hy
        have hyT : y ∈ Submodule.span ℝ (Z '' (↑S : Set a.root)) := hbT ▸ hy
        have hyB : y ∈ (b₁ ⊓ fixedLieSubalgebra ϑ).toSubmodule := hfix.symm ▸ hyT
        rw [hx y hyB]
        exact b₁.zero_mem
      rwa [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at hn
    · intro hx y hy
      have hyB : y ∈ b₁ := (show y ∈ b₁ ∧ y ∈ fixedLieSubalgebra ϑ from hy).1
      exact congrArg Subtype.val (trivial_lie_zero b₁ b₁ ⟨_, hx⟩ ⟨_, hyB⟩)
  let aC := complexifiedLieSubalgebra a
  let : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  let t := aC.map c.toLieHom
  let : t.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
  have hstablet (z : t) : ϑC (z : ℂ ⊗[ℝ] L) ∈ t := by
    change ϑC (z : ℂ ⊗[ℝ] L) ∈ (complexifiedLieSubalgebra a).map c.toLieHom
    rw [← hBC]
    exact complexificationLieEquiv_mem_complexifiedLieSubalgebra b₁ ϑ hstable₁
      (by rw [hBC]; exact z.property)
  obtain ⟨f₀, _, hcor₀, _, _⟩ := exists_cayleyCartan_rootEquiv_preserves_length a c
  let β := f₀ j
  have hcor : ((IsKilling.coroot β.1 : t) : ℂ ⊗[ℝ] L) = Complex.I ⊗ₜ[ℝ] Z j :=
    (hcor₀ j).trans (hc j hj).1
  obtain ⟨_, hNC, _⟩ := noncompact_imaginary_root_of_normalized_cayley a ϑ hCartan.1
    ha j (φ j) (hφ j) (he j) (hτ j) c (hc j hj).2 β (hcor₀ j) hstablet
  obtain ⟨u, hu, huMap⟩ := exists_preimageIdentity_maps_fundamentalCartan C hC θ hs hi ρ hρ hρi
    hθ ϑ hϑ b₁ b hcentral hbCentral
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
  let K := C.preimage (cartanFixedSubgroup θ)
  let k : K := u * w
  have hk : k ∈ connectedComponent (1 : K) :=
    (Subgroup.connectedComponentOfOne K).mul_mem hu hw
  have hWC :
      complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) (w : G))
          (Complex.I ⊗ₜ[ℝ] Z i) = Complex.I ⊗ₜ[ℝ] Z j ∨
      complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) (w : G))
          (Complex.I ⊗ₜ[ℝ] Z i) = -(Complex.I ⊗ₜ[ℝ] Z j) := by
    simp only [complexificationLieEquiv_tmul]
    exact hW.imp (congrArg (fun X : L ↦ Complex.I ⊗ₜ[ℝ] X))
      (fun h ↦ (congrArg (fun X : L ↦ Complex.I ⊗ₜ[ℝ] X) h).trans
        (TensorProduct.tmul_neg _ _))
  have hmul : complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) (k : G))
        (Complex.I ⊗ₜ[ℝ] Z i) = AC
      (complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) (w : G))
        (Complex.I ⊗ₜ[ℝ] Z i)) := by
    simp only [AC, complexificationLieEquiv_tmul]
    change Complex.I ⊗ₜ[ℝ] LieGroups.lieAdjoint (I := I) ((u * w : K) : G) (Z i) = _
    rw [Subgroup.coe_mul, LieGroups.lieAdjoint_mul, ContinuousLinearMap.comp_apply]
    rfl
  have hresult (d : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)) (hd : d = t') [d.IsCartanSubalgebra] :
      ∃ γ : d.root,
        (((IsKilling.coroot γ.1 : d) : ℂ ⊗[ℝ] L) =
          complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) (k : G))
            (Complex.I ⊗ₜ[ℝ] Z i) ∨
        ((IsKilling.coroot γ.1 : d) : ℂ ⊗[ℝ] L) =
          -complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) (k : G))
            (Complex.I ⊗ₜ[ℝ] Z i)) ∧
        (∀ z : d, ∃ z' : d, ϑC (z : ℂ ⊗[ℝ] L) = (z' : ℂ ⊗[ℝ] L) ∧ γ.1 z' = γ.1 z) ∧
        (∀ z ∈ rootSpace d (γ.1 : d → ℂ), ϑC z = -z) := by
    subst d
    refine ⟨F β, ?_, hImag, hNC'⟩
    rcases hWC with hWC | hWC
    · exact Or.inl (by rw [hcorF β, hcor, hmul, hWC])
    · exact Or.inr (by rw [hcorF β, hcor, hmul, hWC, map_neg, neg_neg])
  exact ⟨k, hk, hresult bC hMap.symm⟩

end Langlands.RealCoveringGroups
