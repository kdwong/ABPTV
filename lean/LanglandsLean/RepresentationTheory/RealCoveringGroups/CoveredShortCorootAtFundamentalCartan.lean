import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveredImaginaryCorootConjugacy

/-!
# Compact short coroots at a prescribed fundamental Cartan

Home node: `unitary_shimura.compact_short_coroot_at_fundamental_cartan`.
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
set_option maxHeartbeats 3200000 in
/-- The compact short-coroot converse holds at any prescribed fundamental Cartan
of the original cover, given the stated self-centralizing maximal-length root family.

Blueprint: unitary_shimura.compact_short_coroot_at_fundamental_cartan
-/
theorem exists_preimageIdentity_conjugates_compact_short_coroot_at_fundamentalCartan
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
  have hresult (d : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)) (hd : d = t') [d.IsCartanSubalgebra] :
    ∀ δ : d.root,
      (∀ z : d, ∃ z' : d,
        complexificationLieEquiv (ϑ) (z : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) =
          (z' : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) ∧ δ.1 z' = δ.1 z) →
      (∀ y ∈ rootSpace d (δ.1 : d → ℂ),
        complexificationLieEquiv (ϑ) y = y) →
      (∃ η : d.root, ((IsKilling.rootSystem d).posRootForm ℤ).rootLength δ <
        ((IsKilling.rootSystem d).posRootForm ℤ).rootLength η) →
      ∃ α : a.root,
        ((IsKilling.rootSystem a).posRootForm ℤ).rootLength α =
          ((IsKilling.rootSystem d).posRootForm ℤ).rootLength δ ∧
        ∃ k : C.preimage (cartanFixedSubgroup θ),
          k ∈ connectedComponent (1 : C.preimage (cartanFixedSubgroup θ)) ∧
          (((IsKilling.coroot δ.1 : d) : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) =
            complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, E)) (k : G))
              (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α)) ∨
          ((IsKilling.coroot δ.1 : d) : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) =
            -complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, E)) (k : G))
              (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α))) := by
    subst d
    intro δ hδImag hδC hδshort
    clear hδImag
    obtain ⟨η, rfl⟩ := R.surjective δ
    have hηC (x : ℂ ⊗[ℝ] L) (hx : x ∈ rootSpace t (η.1 : t → ℂ)) : ϑC x = x := by
      apply AC.injective
      exact (hcommC x).symm.trans (hδC _ ((hspaceR η x).mpr hx))
    obtain ⟨_, X, _, ht, hX, _⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero
      (t.isNonZero_coe_root η)
    have hηImag : ∀ z : t, ∃ z' : t,
        ϑC (z : ℂ ⊗[ℝ] L) = (z' : ℂ ⊗[ℝ] L) ∧ η.1 z' = η.1 z := by
      intro z
      let z' : t := ⟨ϑC (z : ℂ ⊗[ℝ] L), hstablet z⟩
      refine ⟨z', rfl, ?_⟩
      have h : ⁅(z' : ℂ ⊗[ℝ] L), X⁆ = η.1 z • X := calc
        ⁅(z' : ℂ ⊗[ℝ] L), X⁆ =
            ⁅ϑC (z : ℂ ⊗[ℝ] L), ϑC X⁆ :=
          congrArg (fun y : ℂ ⊗[ℝ] L ↦ ⁅ϑC (z : ℂ ⊗[ℝ] L), y⁆) (hηC X hX).symm
        _ = ϑC ⁅(z : ℂ ⊗[ℝ] L), X⁆ := (ϑC.map_lie (z : ℂ ⊗[ℝ] L) X).symm
        _ = ϑC (η.1 z • X) :=
          congrArg ϑC (IsKilling.lie_eq_smul_of_mem_rootSpace hX z)
        _ = η.1 z • ϑC X := ϑC.map_smul (η.1 z) X
        _ = η.1 z • X := congrArg (fun y : ℂ ⊗[ℝ] L ↦ η.1 z • y) (hηC X hX)
      have h' := IsKilling.lie_eq_smul_of_mem_rootSpace hX z'
      exact smul_left_injective ℂ ht.e_ne_zero (h'.symm.trans h)
    have hηshort : ∃ ξ : t.root,
        ((IsKilling.rootSystem t).posRootForm ℤ).rootLength η <
          ((IsKilling.rootSystem t).posRootForm ℤ).rootLength ξ := by
      obtain ⟨ξ, hξ⟩ := hδshort
      obtain ⟨ξ, rfl⟩ := R.surjective ξ
      refine ⟨ξ, ?_⟩
      rw [hlenR η, hlenR ξ]
      exact hξ
    obtain ⟨α, hαlen, v, hv, hvcor⟩ :=
      exists_preimageIdentity_conjugates_compact_short_coroot_of_cayley
        C hC θ hs hi ρ hρ hρi hθ a ϑ hϑ ha φ hφ he hτ S hS hmax c hcU
          (fun j hj ↦ (hc j hj).1) (fun j hj ↦ (hc j hj).2)
          hstablet η hηImag hηC hηshort
    let K := C.preimage (cartanFixedSubgroup θ)
    have hmul : AC
        (complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) (v : G))
          (Complex.I ⊗ₜ[ℝ] Z α)) =
        complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) ((u * v : K) : G))
          (Complex.I ⊗ₜ[ℝ] Z α) := by
      simp only [AC, complexificationLieEquiv_tmul]
      change Complex.I ⊗ₜ[ℝ]
        LieGroups.lieAdjoint (I := I) (u : G) (LieGroups.lieAdjoint (I := I) (v : G) (Z α)) =
          Complex.I ⊗ₜ[ℝ] LieGroups.lieAdjoint (I := I) ((u * v : K) : G) (Z α)
      rw [Subgroup.coe_mul, LieGroups.lieAdjoint_mul, ContinuousLinearMap.comp_apply]
    refine ⟨α, hαlen.trans (hlenR η), u * v,
      (Subgroup.connectedComponentOfOne K).mul_mem hu hv, ?_⟩
    rcases hvcor with hvcor | hvcor
    · exact Or.inl ((hcorR η).trans ((congrArg AC hvcor).trans hmul))
    · refine Or.inr ((hcorR η).trans ((congrArg AC hvcor).trans ?_))
      rw [map_neg, hmul]
  exact hresult bC hMap.symm

end Langlands.RealCoveringGroups
