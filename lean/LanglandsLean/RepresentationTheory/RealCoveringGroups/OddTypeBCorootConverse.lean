import LanglandsLean.RepresentationTheory.RealCoveringGroups.OddTypeBNoncompactCoroot

/-!
# The full noncompact-coroot converse in odd type B

Home node: `unitary_shimura.odd_type_b_generator_conjugacy`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped ContDiff Manifold TensorProduct Matrix Matrix.Norms.Operator Classical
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

/-- Every noncompact imaginary coroot in standard odd-rank B coordinates is
conjugate up to sign to an original normalized split generator. The two root-length
cases are proved at the prescribed fundamental Cartan of the original double cover.

Blueprint: unitary_shimura.odd_type_b_generator_conjugacy
-/
theorem exists_preimageIdentity_conjugates_odd_type_b_noncompact_coroot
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
    {J : Type*} [Fintype J] [Nonempty J]
    (coords : Module.Basis ((J × Fin 2) ⊕ Unit) ℝ (Module.Dual ℝ a))
    (scale : ℝ) (hscale : 0 < scale)
    (hform : ∀ i j, ((IsKilling.rootSystem a).posRootForm ℤ).form (coords i) (coords j) =
      if i = j then scale else 0)
    (hroots : Set.range (IsKilling.rootSystem a).root = Langlands.RootData.rootSetB coords)
    :
    let L := GroupLieAlgebra 𝓘(ℝ, E) G
    let bC := complexifiedLieSubalgebra b
    letI : bC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra b
    letI : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
    ∀ η : bC.root,
      (∀ z ∈ rootSpace bC (η.1 : bC → ℂ), complexificationLieEquiv ϑ z = -z) →
      ∃ α : a.root, ∃ k : C.preimage (cartanFixedSubgroup θ),
        k ∈ connectedComponent (1 : C.preimage (cartanFixedSubgroup θ)) ∧
        (((IsKilling.coroot η.1 : bC) : ℂ ⊗[ℝ] L) =
          complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, E)) (k : G))
            (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α)) ∨
        ((IsKilling.coroot η.1 : bC) : ℂ ⊗[ℝ] L) =
          -complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, E)) (k : G))
            (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α))) := by
  intro L bC
  let I := 𝓘(ℝ, E)
  let : bC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra b
  let : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
  let Q := IsKilling.rootSystem bC
  intro η hηNC
  by_cases hmax : ∀ δ, (Q.posRootForm ℤ).rootLength δ ≤ (Q.posRootForm ℤ).rootLength η
  · obtain ⟨u, hu, α, hz⟩ := exists_preimageIdentity_conjugates_maximal_noncompact_coroot
      C hC θ hs hi ρ hρ hρi hθ ϑ hϑ a b ha φ hφ he hτ η (Q.posRootForm ℤ) hmax hηNC
    let K := C.preimage (cartanFixedSubgroup θ)
    let A := complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) (u : G))
    let Ainv := complexificationLieEquiv
      (LieGroups.lieAdjointEquiv (I := I) ((u⁻¹ : K) : G))
    let T : ℂ ⊗[ℝ] L := ((IsKilling.coroot η.1 : bC) : ℂ ⊗[ℝ] L)
    let Z := Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α)
    have hcancel (z : ℂ ⊗[ℝ] L) : Ainv (A z) = z := by
      induction z using TensorProduct.induction_on with
      | zero => simp [A, Ainv]
      | tmul c x =>
        change c ⊗ₜ[ℝ] LieGroups.lieAdjoint (I := I) ((u⁻¹ : K) : G)
          (LieGroups.lieAdjoint (I := I) (u : G) x) = c ⊗ₜ[ℝ] x
        congr 1
        change ((LieGroups.lieAdjoint (I := I) ((u⁻¹ : K) : G)).comp
          (LieGroups.lieAdjoint (I := I) (u : G))) x = x
        rw [← LieGroups.lieAdjoint_mul, Subgroup.coe_inv, inv_mul_cancel,
          LieGroups.lieAdjoint_one]
        rfl
      | add z w hz hw => simp only [map_add, hz, hw]
    refine ⟨α, u⁻¹, (Subgroup.connectedComponentOfOne K).inv_mem hu, ?_⟩
    change A T = Z ∨ A T = -Z at hz
    rcases hz with hz | hz
    · exact Or.inl ((hcancel T).symm.trans (congrArg Ainv hz))
    · refine Or.inr ((hcancel T).symm.trans ((congrArg Ainv hz).trans ?_))
      exact map_neg Ainv Z
  · have hshort : ∃ ξ, (Q.posRootForm ℤ).rootLength η < (Q.posRootForm ℤ).rootLength ξ := by
      obtain ⟨ξ, hξ⟩ := not_forall.mp hmax
      exact ⟨ξ, lt_of_not_ge hξ⟩
    obtain ⟨α, _, k, hk, hcor⟩ :=
      exists_preimageIdentity_conjugates_odd_type_b_noncompact_short_coroot
        C hC θ hs hi ρ hρ hρi hθ ϑ hϑ a b ha hbStable hbCentral φ hφ he hτ
          coords scale hscale hform hroots η hηNC hshort
    exact ⟨α, k, hk, hcor⟩

end Langlands.RealCoveringGroups
