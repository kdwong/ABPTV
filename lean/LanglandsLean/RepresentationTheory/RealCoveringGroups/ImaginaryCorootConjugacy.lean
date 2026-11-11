import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactShortCoroot
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ShortRootRankTwo
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupAdjointCubic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SimultaneousCayleyCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanComponents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCartanWeights

/-! # Compact conjugacy of noncompact imaginary coroots -/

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
set_option maxHeartbeats 1200000 in
/-- A maximal-length noncompact imaginary coroot is conjugate under the
compact identity component to the imaginary multiple of a prescribed split
root generator, up to sign.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_compactIdentity_conjugates_maximal_noncompact_coroot
    {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (θ : MulAut G) (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ)
    (hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ.symm)
    [CompactSpace (cartanFixedSubgroup θ)]
    {n : ℕ} (ρ : G →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ ρ)
    (hρi : Function.Injective ρ)
    (hρθ : ∀ g, (ρ (θ g) : Matrix (Fin n) (Fin n) ℝ) =
      (↑((ρ g)⁻¹) : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    (a b : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, E) G)]
    [(complexifiedLieSubalgebra b).IsCartanSubalgebra]
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)]
    [LieAlgebra.IsSemisimple ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)]
    [IsKilling ℂ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G)]
    (hθ : IsCartanInvolution (mulAutDifferential θ hs hi))
    (ha : ∀ x : a, mulAutDifferential θ hs hi (x : GroupLieAlgebra 𝓘(ℝ, E) G) = -(x : _))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace (GroupLieAlgebra 𝓘(ℝ, E) G) (j.1 : a → ℝ))
    (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = mulAutDifferential θ hs hi (φ j X))
    (β : (complexifiedLieSubalgebra b).root)
    (B : (IsKilling.rootSystem (complexifiedLieSubalgebra b)).RootPositiveForm ℤ)
    (hmax : ∀ δ, B.rootLength δ ≤ B.rootLength β)
    (hNC : ∀ z ∈ rootSpace (complexifiedLieSubalgebra b) (β.1 : _ → ℂ),
      complexificationLieEquiv (mulAutDifferential θ hs hi) z = -z) :
    ∃ u : cartanFixedSubgroup θ, u ∈ connectedComponent (1 : cartanFixedSubgroup θ) ∧
      ∃ α : a.root,
        let T := ((IsKilling.coroot β.1 : complexifiedLieSubalgebra b) :
          ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G)
        let A := complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, E)) (u : G))
        let Z := Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α)
        A T = Z ∨ A T = -Z := by
  let I := 𝓘(ℝ, E)
  let L := GroupLieAlgebra I G
  let ϑ := mulAutDifferential θ hs hi
  let : HasCentralRadical ℝ L :=
    hasCentralRadical_of_radical_le ℝ _ (by rw [radical_eq_bot]; exact bot_le)
  obtain ⟨H₀, hH₀⟩ := exists_element_centralizer_eq_of_splitCartan a
    (fun x y ↦ congrArg Subtype.val (trivial_lie_zero a a x y))
  obtain ⟨H, X, Y, ht, hH, hXY, hT, hline⟩ :=
    exists_real_sl2Triple_of_maximal_noncompact_imaginaryCoroot b β B hmax ϑ hθ hNC
  obtain ⟨u, hu, hua⟩ :=
    exists_compactIdentity_lieAdjoint_mem_of_splitCartan θ hs hi ρ hρ hρi hρθ a ha H₀ hH₀ H hH
  let A := LieGroups.lieAdjointEquiv (I := I) (u : G)
  have hcomm (V : L) : ϑ (A V) = A (ϑ V) := by
    change LieGroups.homLieDifferential (I := I) (J := I) θ.toMonoidHom
      (LieGroups.lieAdjoint (I := I) (u : G) V) = _
    rw [LieGroups.homLieDifferential_adjoint θ.toMonoidHom hs (u : G) V]
    change LieGroups.lieAdjoint (I := I) (θ (u : G)) (ϑ V) = _
    rw [(mem_cartanFixedSubgroup θ (u : G)).mp u.property]
    rfl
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
    a ϑ hθ.1 ha φ hφ he hτ H' (A X) (A Y) ht' hXY' hline'
  refine ⟨u, hu, α, ?_⟩
  dsimp only
  rw [hT, complexificationLieEquiv_tmul, map_sub]
  rcases hz with hz | hz
  · exact Or.inl (congrArg (fun V : L ↦ Complex.I ⊗ₜ[ℝ] V) hz)
  · exact Or.inr (by rw [hz, TensorProduct.tmul_neg])

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The compact identity component conjugates two Cartans whose compact
parts are maximal abelian in the fixed Lie algebra.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_compactIdentity_maps_fundamentalCartan
    {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (θ : MulAut G) (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ)
    (hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ.symm)
    [CompactSpace (cartanFixedSubgroup θ)]
    {n : ℕ} (ρ : G →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ ρ)
    (hρi : Function.Injective ρ)
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)]
    [LieAlgebra.IsSemisimple ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)]
    (hθ : IsCartanInvolution (mulAutDifferential θ hs hi))
    (b₁ b₂ : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    [b₁.IsCartanSubalgebra] [b₂.IsCartanSubalgebra]
    (h₁ : ∀ x : fixedLieSubalgebra (mulAutDifferential θ hs hi),
      (∀ y ∈ b₁ ⊓ fixedLieSubalgebra (mulAutDifferential θ hs hi), ⁅(x : _), y⁆ = 0) ↔
        (x : GroupLieAlgebra 𝓘(ℝ, E) G) ∈ b₁)
    (h₂ : ∀ x : fixedLieSubalgebra (mulAutDifferential θ hs hi),
      (∀ y ∈ b₂ ⊓ fixedLieSubalgebra (mulAutDifferential θ hs hi), ⁅(x : _), y⁆ = 0) ↔
        (x : GroupLieAlgebra 𝓘(ℝ, E) G) ∈ b₂) :
    ∃ u : cartanFixedSubgroup θ, u ∈ connectedComponent (1 : cartanFixedSubgroup θ) ∧
      b₁.map (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, E)) (u : G)).toLieHom = b₂ := by
  let I := 𝓘(ℝ, E)
  let M := Matrix (Fin n) (Fin n) ℝ
  let J := 𝓘(ℝ, M)
  let L := GroupLieAlgebra I G
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let : Finite ρ.ker := by rw [ρ.ker_eq_bot_iff.mpr hρi]; infer_instance
  have hdi : Function.Injective (LieGroups.homLieDifferential (I := I) (J := J) ρ) :=
    injective_mfderiv_of_finite_ker (I := I) (J := J) ρ hρ
  let ϑ := mulAutDifferential θ hs hi
  let U := fixedLieSubalgebra ϑ
  let B := - killingForm ℝ L
  have hBs : B.IsSymm := ⟨fun x y ↦ by
    change -traceForm ℝ L L x y = -traceForm ℝ L L y x
    rw [traceForm_comm]⟩
  have hskew (x y z : L) : B ⁅x, y⁆ z = -B y ⁅x, z⁆ := by
    change -traceForm ℝ L L ⁅x, y⁆ z = -(-traceForm ℝ L L y ⁅x, z⁆)
    rw [traceForm_apply_lie_apply']
  have hBpos (x : L) (hx : x ∈ U) (hn : x ≠ 0) : 0 < B x x :=
    neg_pos.mpr (hθ.killingForm_neg hx hn)
  let K := cartanFixedSubgroup θ
  let K₀ := Subgroup.connectedComponentOfOne K
  let C := K₀.map K.subtype
  have hC : IsCompact (C : Set G) :=
    isClosed_connectedComponent.isCompact.image continuous_subtype_val
  have hcomm (g : G) (hg : g ∈ K) (x : L) :
      ϑ (LieGroups.lieAdjoint (I := I) g x) = LieGroups.lieAdjoint (I := I) g (ϑ x) := by
    change LieGroups.homLieDifferential (I := I) (J := I) θ.toMonoidHom
      (LieGroups.lieAdjoint (I := I) g x) = _
    rw [LieGroups.homLieDifferential_adjoint θ.toMonoidHom hs g x]
    change LieGroups.lieAdjoint (I := I) (θ g) (ϑ x) = _
    rw [(mem_cartanFixedSubgroup θ g).mp hg]
  have hU (g : G) (hg : g ∈ C) (x : L) (hx : x ∈ U) :
      LieGroups.lieAdjoint (I := I) g x ∈ U := by
    have hgK : g ∈ K := by obtain ⟨u, _, rfl⟩ := hg; exact u.property
    apply (mem_fixedLieSubalgebra ϑ _).mpr
    rw [hcomm g hgK x, (mem_fixedLieSubalgebra ϑ x).mp hx]
  have hexp (Z : L) (hZ : Z ∈ U) (t : ℝ) : lieGroupExp (I := I) (t • Z) ∈ C := by
    let p (s : ℝ) : G := lieGroupExp (I := I) (s • Z)
    have hpK (s : ℝ) : p s ∈ K := by
      apply (mem_cartanFixedSubgroup θ (p s)).mpr
      have h := lieGroupExp_naturality θ.toMonoidHom hs (s • Z)
      change θ (p s) = lieGroupExp (I := I) (ϑ (s • Z)) at h
      rw [map_smul, (mem_fixedLieSubalgebra ϑ Z).mp hZ] at h
      exact h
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
    ρ hρ hdi B hBs hskew C hC U hBpos hexp hU t₁ t₂ inf_le_right inf_le_right hc₁ hc₂
  let A := LieGroups.lieAdjointEquiv (I := I) g
  change t₁.map A.toLieHom = t₂ at hmap
  have hcent₁ := centralizes_fixedPart_iff_mem_of_selfCentralizing_fixedPart ϑ hθ b₁ h₁
  have hcent₂ := centralizes_fixedPart_iff_mem_of_selfCentralizing_fixedPart ϑ hθ b₂ h₂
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
set_option maxHeartbeats 1500000 in
/-- If the square of the compact adjoint operator is minus four on a
vector, the angle-pi-over-four rotation acts on that vector by half
the compact bracket.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_compactIdentity_adjoint_eq_half_bracket_of_square
    {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (θ : MulAut G) (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ)
    (hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ.symm)
    {n : ℕ} (ρ : G →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ ρ)
    (hρi : Function.Injective ρ)
    (Z X : GroupLieAlgebra 𝓘(ℝ, E) G)
    (hZ : mulAutDifferential θ hs hi Z = Z)
    (hXX : ⁅Z, ⁅Z, X⁆⁆ = (-4 : ℝ) • X) :
    ∃ u : cartanFixedSubgroup θ, u ∈ connectedComponent (1 : cartanFixedSubgroup θ) ∧
      LieGroups.lieAdjoint (I := 𝓘(ℝ, E)) (u : G) X = (2⁻¹ : ℝ) • ⁅Z, X⁆ := by
  let I := 𝓘(ℝ, E)
  let L := GroupLieAlgebra I G
  let ϑ := mulAutDifferential θ hs hi
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : CompleteSpace (Matrix (Fin n) (Fin n) ℝ) := FiniteDimensional.complete ℝ _
  let D : L := (2⁻¹ : ℝ) • Z
  have hD : ϑ D = D := by dsimp only [D]; rw [map_smul, hZ]
  have hDX : ⁅D, ⁅D, X⁆⁆ = -X := by
    dsimp only [D]
    rw [smul_lie, smul_lie, lie_smul, hXX]
    module
  have hCube : ⁅D, ⁅D, ⁅D, X⁆⁆⁆ = -⁅D, X⁆ := by rw [hDX, lie_neg]
  let K := cartanFixedSubgroup θ
  let p (t : ℝ) := lieGroupExp (I := I) (t • D)
  have hp (t : ℝ) : p t ∈ K := by
    apply (mem_cartanFixedSubgroup θ (p t)).mpr
    have h := lieGroupExp_naturality θ.toMonoidHom hs (t • D)
    change θ (p t) = lieGroupExp (I := I) (ϑ (t • D)) at h
    rw [map_smul, hD] at h
    exact h
  let q (t : ℝ) : K := ⟨p t, hp t⟩
  have hq : Continuous q := (contMDiff_lieGroupExp_smul (I := I) D).continuous.subtype_mk _
  have hq₀ : q 0 = 1 := Subtype.ext (by simp [q, p, lieGroupExp_zero])
  have hpi : Real.pi / 2 ∈ connectedComponent (0 : ℝ) := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.mem_univ _
  refine ⟨q (Real.pi / 2), ?_, ?_⟩
  · simpa only [hq₀] using hq.mapsTo_connectedComponent 0 hpi
  · change LieGroups.lieAdjoint (I := I) (lieGroupExp (I := I) ((Real.pi / 2) • D)) X = _
    rw [lieAdjoint_lieGroupExp_smul_eq_of_cubic ρ hρ hρi D X hCube,
      Real.sin_pi_div_two, Real.cos_pi_div_two, hDX, one_smul, sub_zero, one_smul]
    dsimp only [D]
    rw [smul_lie]
    abel

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- At a prescribed fundamental Cartan, the imaginary multiple of a
maximal-length split generator is conjugate by the compact identity
component to a maximal-length noncompact imaginary coroot.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_compactIdentity_conjugates_maximal_split_generator
    {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (θ : MulAut G) (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ)
    (hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ.symm)
    [CompactSpace (cartanFixedSubgroup θ)]
    {n : ℕ} (ρ : G →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ ρ)
    (hρi : Function.Injective ρ)
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)]
    [LieAlgebra.IsSemisimple ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)]
    (hθ : IsCartanInvolution (mulAutDifferential θ hs hi))
    (a b : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, E) G)]
    [b.IsCartanSubalgebra]
    (ha : ∀ x : a, mulAutDifferential θ hs hi (x : GroupLieAlgebra 𝓘(ℝ, E) G) = -(x : _))
    (hbStable : ∀ x ∈ b, mulAutDifferential θ hs hi x ∈ b)
    (hbCentral : ∀ x : fixedLieSubalgebra (mulAutDifferential θ hs hi),
      (∀ y ∈ b ⊓ fixedLieSubalgebra (mulAutDifferential θ hs hi), ⁅(x : _), y⁆ = 0) ↔
        (x : GroupLieAlgebra 𝓘(ℝ, E) G) ∈ b)
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace (GroupLieAlgebra 𝓘(ℝ, E) G) (j.1 : a → ℝ))
    (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = mulAutDifferential θ hs hi (φ j X))
    (i : a.root) (hmax : ∀ j, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength j ≤
      ((IsKilling.rootSystem a).posRootForm ℤ).rootLength i) :
    let L := GroupLieAlgebra 𝓘(ℝ, E) G
    let bC := complexifiedLieSubalgebra b
    letI : bC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra b
    letI : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
    ∃ u : cartanFixedSubgroup θ, u ∈ connectedComponent (1 : cartanFixedSubgroup θ) ∧
      ∃ β : bC.root,
        ((IsKilling.coroot β.1 : bC) : ℂ ⊗[ℝ] L) =
          complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, E)) (u : G))
            (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ i)) ∧
        (∀ z : bC, ∃ z' : bC, complexificationLieEquiv (mulAutDifferential θ hs hi) (z : ℂ ⊗[ℝ] L) =
          (z' : ℂ ⊗[ℝ] L) ∧ β.1 z' = β.1 z) ∧
        (∀ z ∈ rootSpace bC (β.1 : bC → ℂ), complexificationLieEquiv (mulAutDifferential θ hs hi) z = -z) ∧
        ∀ δ : bC.root, ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength δ ≤
          ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength β := by
  intro L bC
  let : bC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra b
  let I := 𝓘(ℝ, E)
  let ϑ := mulAutDifferential θ hs hi
  let ϑC := complexificationLieEquiv ϑ
  let hK : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
  obtain ⟨c, b₁, hb₁, _, hC, hcentral, β, _, hcor, _, hNC, hlength⟩ :=
    exists_fundamentalCartan_with_prescribed_maximal_root a ϑ ha φ hφ he hτ i hmax
  let : b₁.IsCartanSubalgebra := hb₁
  obtain ⟨u, hu, huMap⟩ := exists_compactIdentity_maps_fundamentalCartan θ hs hi ρ hρ hρi
    hθ b₁ b hcentral hbCentral
  refine ⟨u, hu, ?_⟩
  let A := LieGroups.lieAdjointEquiv (I := I) (u : G)
  let AC := complexificationLieEquiv A
  have hcomm (x : L) : ϑ (A x) = A (ϑ x) := by
    change LieGroups.homLieDifferential (I := I) (J := I) θ.toMonoidHom
      (LieGroups.lieAdjoint (I := I) (u : G) x) = _
    rw [LieGroups.homLieDifferential_adjoint θ.toMonoidHom hs (u : G) x]
    change LieGroups.lieAdjoint (I := I) (θ (u : G)) (ϑ x) = _
    rw [(mem_cartanFixedSubgroup θ (u : G)).mp u.property]
    rfl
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
      congrArg (fun d : LieSubalgebra ℂ (ℂ ⊗[ℝ] L) ↦ d.map AC.toLieHom) hC.symm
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
set_option maxHeartbeats 1700000 in
/-- If a short root is the half-sum of two orthogonal long roots, the
compact identity component conjugates its prescribed split generator to
a signed sum of their prescribed split generators.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_compactIdentity_conjugates_short_generator_to_signed_long_sum
    {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (θ : MulAut G) (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ)
    (hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ.symm)
    {n : ℕ} (ρ : G →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ ρ)
    (hρi : Function.Injective ρ)
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)]
    [LieAlgebra.IsSemisimple ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)]
    (hθ : IsCartanInvolution (mulAutDifferential θ hs hi))
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, E) G)]
    [(IsKilling.rootSystem a).IsNotG2]
    (ha : ∀ x : a, mulAutDifferential θ hs hi (x : GroupLieAlgebra 𝓘(ℝ, E) G) = -(x : _))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace (GroupLieAlgebra 𝓘(ℝ, E) G) (j.1 : a → ℝ))
    (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = mulAutDifferential θ hs hi (φ j X))
    (B : (IsKilling.rootSystem a).RootPositiveForm ℤ) (α u v : a.root)
    (hu : B.rootLength u = 2 * B.rootLength α) (hv : B.rootLength v = 2 * B.rootLength α)
    (huv : (IsKilling.rootSystem a).pairing u v = 0)
    (hsum : (IsKilling.rootSystem a).root u + (IsKilling.rootSystem a).root v =
      (2 : ℝ) • (IsKilling.rootSystem a).root α) :
    let Z (j : a.root) := normalizedRootGenerator (φ j)
    ∃ k : cartanFixedSubgroup θ, k ∈ connectedComponent (1 : cartanFixedSubgroup θ) ∧
      ∃ r s : ℝ, (r = 1 ∨ r = -1) ∧ (s = 1 ∨ s = -1) ∧
        LieGroups.lieAdjoint (I := 𝓘(ℝ, E)) (k : G) (Z α) = r • Z u - s • Z v := by
  intro Z
  let ϑ := mulAutDifferential θ hs hi
  obtain ⟨γ, _, huEq, hvEq, huγ, hvγ, huα, hvα, hαu, hαv⟩ :=
    exists_short_string_of_half_sum_orthogonal_long_roots a B α u v hu hv huv hsum
  obtain ⟨r, s, hr, hs', hbr, hsq⟩ :=
    exists_brackets_normalizedShortGenerators a ϑ hθ ha φ hφ he hτ γ α u v
      huEq hvEq huγ hvγ huα hvα hαu hαv
  have hfix : ϑ (Z γ) = Z γ := by
    simpa only [sl2NegativeTranspose_compactGenerator, normalizedRootGenerator, Z] using
      (hτ γ sl2CompactGenerator).symm
  obtain ⟨k, hk, hrot⟩ := exists_compactIdentity_adjoint_eq_half_bracket_of_square
    θ hs hi ρ hρ hρi (Z γ) (Z α) hfix hsq
  refine ⟨k, hk, r, s, hr, hs', ?_⟩
  rw [hrot]
  rw [hbr]
  module

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- For a short root supported on two selected long roots, a compact
identity-component rotation conjugates its prescribed imaginary generator
to a compact imaginary coroot at the simultaneous Cayley Cartan.

Blueprint: unitary_shimura.compact_short_coroot_of_cayley
-/
theorem exists_compactIdentity_conjugates_short_generator_of_cayley
    {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (θ : MulAut G) (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ)
    (hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ.symm)
    {n : ℕ} (ρ : G →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ ρ)
    (hρi : Function.Injective ρ)
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)]
    [LieAlgebra.IsSemisimple ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)]
    (hθ : IsCartanInvolution (mulAutDifferential θ hs hi))
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, E) G)]
    [(IsKilling.rootSystem a).IsNotG2]
    (ha : ∀ h : a, mulAutDifferential θ hs hi (h : GroupLieAlgebra 𝓘(ℝ, E) G) = -(h : _))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace (GroupLieAlgebra 𝓘(ℝ, E) G) (j.1 : a → ℝ))
    (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = mulAutDifferential θ hs hi (φ j X))
    (B : (IsKilling.rootSystem a).RootPositiveForm ℤ)
    (S : Finset a.root) (hS : (↑S : Set a.root).Pairwise
      (IsKilling.rootSystem a).IsStronglyOrthogonal)
    (hmax : ∀ j ∈ S, ∀ δ, B.rootLength δ ≤ B.rootLength j)
    (α u v : a.root) (huS : u ∈ S) (hvS : v ∈ S) (huv : u ≠ v)
    (hu : B.rootLength u = 2 * B.rootLength α) (hv : B.rootLength v = 2 * B.rootLength α)
    (hsum : (IsKilling.rootSystem a).root u + (IsKilling.rootSystem a).root v =
      (2 : ℝ) • (IsKilling.rootSystem a).root α)
    (c : (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) ≃ₗ⁅ℂ⁆
      (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G))
    (hcU : ∀ w ∈ (⨅ j : S, LinearMap.ker (j.1.1 : a →ₗ[ℝ] ℝ)),
      c ((1 : ℂ) ⊗ₜ[ℝ] (w : GroupLieAlgebra 𝓘(ℝ, E) G)) =
        (1 : ℂ) ⊗ₜ[ℝ] (w : GroupLieAlgebra 𝓘(ℝ, E) G))
    (hcH : ∀ j ∈ S,
      c ((1 : ℂ) ⊗ₜ[ℝ] ((IsKilling.coroot j.1 : a) : GroupLieAlgebra 𝓘(ℝ, E) G)) =
      Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ j))
    (hcE : ∀ j ∈ S, c ((1 : ℂ) ⊗ₜ[ℝ] φ j sl2E) = (1 : ℂ) ⊗ₜ[ℝ] φ j sl2E +
      Complex.I ⊗ₜ[ℝ] ((IsKilling.coroot j.1 : a) : GroupLieAlgebra 𝓘(ℝ, E) G) +
        (1 : ℂ) ⊗ₜ[ℝ] φ j sl2F) :
    let L := GroupLieAlgebra 𝓘(ℝ, E) G
    let aC := complexifiedLieSubalgebra a
    letI : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
    let bC := aC.map c.toLieHom
    letI : bC.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
    letI : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
    (∀ z : bC, complexificationLieEquiv (mulAutDifferential θ hs hi) (z : ℂ ⊗[ℝ] L) ∈ bC) →
      ∃ k : cartanFixedSubgroup θ, k ∈ connectedComponent (1 : cartanFixedSubgroup θ) ∧
        ∃ β : bC.root,
          ((IsKilling.coroot β.1 : bC) : ℂ ⊗[ℝ] L) =
            complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, E)) (k : G))
              (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α)) ∧
          (∀ z : bC, ∃ z' : bC,
            complexificationLieEquiv (mulAutDifferential θ hs hi) (z : ℂ ⊗[ℝ] L) =
              (z' : ℂ ⊗[ℝ] L) ∧ β.1 z' = β.1 z) ∧
          (∀ y ∈ rootSpace bC (β.1 : bC → ℂ),
            complexificationLieEquiv (mulAutDifferential θ hs hi) y = y) ∧
          ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength β =
            ((IsKilling.rootSystem a).posRootForm ℤ).rootLength α := by
  intro L aC bC hstable
  let ϑ := mulAutDifferential θ hs hi
  let haC : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  let hbC : bC.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
  let hK : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
  obtain ⟨hn, hno, hadd, hsub⟩ := hS huS hvS huv
  have huv0 : (IsKilling.rootSystem a).pairing u v = 0 :=
    (IsKilling.rootSystem a).pairing_eq_zero_of_add_notMem_of_sub_notMem hn hno hadd hsub
  obtain ⟨γ, _, huEq, hvEq, huγ, hvγ, huα, hvα, hαu, hαv⟩ :=
    exists_short_string_of_half_sum_orthogonal_long_roots a B α u v hu hv huv0 hsum
  obtain ⟨β, hcor, hImag, hComp, hlen⟩ :=
    exists_compact_imaginary_short_coroot_of_normalized_cayley a ϑ hθ ha φ hφ he hτ
      B S hS hmax γ α u v huS hvS huv huEq hvEq huγ hvγ huα hvα hαu hαv c
      hcU hcH hcE hstable
  obtain ⟨_, _, _, _, _, hsq⟩ :=
    exists_brackets_normalizedShortGenerators a ϑ hθ ha φ hφ he hτ γ α u v
      huEq hvEq huγ hvγ huα hvα hαu hαv
  have hfix : ϑ (normalizedRootGenerator (φ γ)) = normalizedRootGenerator (φ γ) := by
    simpa only [sl2NegativeTranspose_compactGenerator, normalizedRootGenerator] using
      (hτ γ sl2CompactGenerator).symm
  obtain ⟨k, hk, hrot⟩ := exists_compactIdentity_adjoint_eq_half_bracket_of_square θ hs hi
    ρ hρ hρi (normalizedRootGenerator (φ γ)) (normalizedRootGenerator (φ α)) hfix hsq
  refine ⟨k, hk, β, ?_, hImag, hComp, hlen⟩
  rw [hcor, complexificationLieEquiv_tmul]
  change Complex.I ⊗ₜ[ℝ] ((2⁻¹ : ℝ) •
    ⁅normalizedRootGenerator (φ γ), normalizedRootGenerator (φ α)⁆) =
      Complex.I ⊗ₜ[ℝ] LieGroups.lieAdjoint (I := 𝓘(ℝ, E)) (k : G)
        (normalizedRootGenerator (φ α))
  rw [hrot]



set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- Every prescribed compact coroot of the short length in the selected
long-coroot plane is conjugate, up to sign, to the normalized split generator
by an element of the compact identity component.

Blueprint: unitary_shimura.compact_short_coroot_of_cayley
-/
theorem exists_compactIdentity_conjugates_prescribed_compact_short_coroot_of_cayley_plane
    {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (θ : MulAut G) (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ)
    (hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ.symm)
    {n : ℕ} (ρ : G →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ ρ)
    (hρi : Function.Injective ρ)
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)]
    [LieAlgebra.IsSemisimple ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)]
    (hθ : IsCartanInvolution (mulAutDifferential θ hs hi))
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, E) G)]
    [(IsKilling.rootSystem a).IsNotG2]
    (ha : ∀ h : a, mulAutDifferential θ hs hi (h : GroupLieAlgebra 𝓘(ℝ, E) G) = -(h : _))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace (GroupLieAlgebra 𝓘(ℝ, E) G) (j.1 : a → ℝ))
    (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = mulAutDifferential θ hs hi (φ j X))
    (B : (IsKilling.rootSystem a).RootPositiveForm ℤ)
    (S : Finset a.root) (hS : (↑S : Set a.root).Pairwise
      (IsKilling.rootSystem a).IsStronglyOrthogonal)
    (hmax : ∀ j ∈ S, ∀ δ, B.rootLength δ ≤ B.rootLength j)
    (α u v : a.root) (huS : u ∈ S) (hvS : v ∈ S) (huv : u ≠ v)
    (hu : B.rootLength u = 2 * B.rootLength α) (hv : B.rootLength v = 2 * B.rootLength α)
    (hsum : (IsKilling.rootSystem a).root u + (IsKilling.rootSystem a).root v =
      (2 : ℝ) • (IsKilling.rootSystem a).root α)
    (c : (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) ≃ₗ⁅ℂ⁆
      (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G))
    (hcU : ∀ w ∈ (⨅ j : S, LinearMap.ker (j.1.1 : a →ₗ[ℝ] ℝ)),
      c ((1 : ℂ) ⊗ₜ[ℝ] (w : GroupLieAlgebra 𝓘(ℝ, E) G)) =
        (1 : ℂ) ⊗ₜ[ℝ] (w : GroupLieAlgebra 𝓘(ℝ, E) G))
    (hcH : ∀ j ∈ S,
      c ((1 : ℂ) ⊗ₜ[ℝ] ((IsKilling.coroot j.1 : a) : GroupLieAlgebra 𝓘(ℝ, E) G)) =
      Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ j))
    (hcE : ∀ j ∈ S, c ((1 : ℂ) ⊗ₜ[ℝ] φ j sl2E) = (1 : ℂ) ⊗ₜ[ℝ] φ j sl2E +
      Complex.I ⊗ₜ[ℝ] ((IsKilling.coroot j.1 : a) : GroupLieAlgebra 𝓘(ℝ, E) G) +
        (1 : ℂ) ⊗ₜ[ℝ] φ j sl2F) :
    let L := GroupLieAlgebra 𝓘(ℝ, E) G
    let aC := complexifiedLieSubalgebra a
    letI : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
    let bC := aC.map c.toLieHom
    letI : bC.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
    letI : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
    (∀ z : bC, complexificationLieEquiv (mulAutDifferential θ hs hi) (z : ℂ ⊗[ℝ] L) ∈ bC) →
      ∀ δ : bC.root,
        ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength δ =
          ((IsKilling.rootSystem a).posRootForm ℤ).rootLength α →
        (∃ t w : ℂ, ((IsKilling.coroot δ.1 : bC) : ℂ ⊗[ℝ] L) =
          t • (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ u)) +
            w • (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ v))) →
        (∀ y ∈ rootSpace bC (δ.1 : bC → ℂ),
          complexificationLieEquiv (mulAutDifferential θ hs hi) y = y) →
        ∃ k : cartanFixedSubgroup θ, k ∈ connectedComponent (1 : cartanFixedSubgroup θ) ∧
          (((IsKilling.coroot δ.1 : bC) : ℂ ⊗[ℝ] L) =
            complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, E)) (k : G))
              (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α)) ∨
          ((IsKilling.coroot δ.1 : bC) : ℂ ⊗[ℝ] L) =
            -complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, E)) (k : G))
              (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α))) := by
  intro L aC bC hstable δ hδlen hδplane hδC
  let ϑ := mulAutDifferential θ hs hi
  let haC : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  let hbC : bC.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
  let hK : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
  obtain ⟨hn, hno, hadd, hsub⟩ := hS huS hvS huv
  have huv0 : (IsKilling.rootSystem a).pairing u v = 0 :=
    (IsKilling.rootSystem a).pairing_eq_zero_of_add_notMem_of_sub_notMem hn hno hadd hsub
  obtain ⟨γ, _, huEq, hvEq, huγ, hvγ, huα, hvα, hαu, hαv⟩ :=
    exists_short_string_of_half_sum_orthogonal_long_roots a B α u v hu hv huv0 hsum
  have hsame := compact_short_coroot_eq_or_eq_neg_half_bracket_of_normalized_cayley
    a ϑ hθ ha φ hφ he hτ B S hS hmax γ α u v huS hvS huv
    huEq hvEq huγ hvγ huα hvα hαu hαv c hcU hcH hcE hstable δ hδlen hδplane hδC
  obtain ⟨_, _, _, _, _, hsq⟩ :=
    exists_brackets_normalizedShortGenerators a ϑ hθ ha φ hφ he hτ γ α u v
      huEq hvEq huγ hvγ huα hvα hαu hαv
  have hfix : ϑ (normalizedRootGenerator (φ γ)) = normalizedRootGenerator (φ γ) := by
    simpa only [sl2NegativeTranspose_compactGenerator, normalizedRootGenerator] using
      (hτ γ sl2CompactGenerator).symm
  obtain ⟨k, hk, hrot⟩ := exists_compactIdentity_adjoint_eq_half_bracket_of_square θ hs hi
    ρ hρ hρi (normalizedRootGenerator (φ γ)) (normalizedRootGenerator (φ α)) hfix hsq
  have hrotC :
      complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, E)) (k : G))
        (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α)) = Complex.I ⊗ₜ[ℝ]
          ((2⁻¹ : ℝ) • ⁅normalizedRootGenerator (φ γ), normalizedRootGenerator (φ α)⁆) := by
    rw [complexificationLieEquiv_tmul]
    change Complex.I ⊗ₜ[ℝ] LieGroups.lieAdjoint (I := 𝓘(ℝ, E)) (k : G)
      (normalizedRootGenerator (φ α)) = _
    rw [hrot]
  refine ⟨k, hk, ?_⟩
  rcases hsame with hsame | hsame
  · exact Or.inl (hsame.trans hrotC.symm)
  · exact Or.inr (hsame.trans (congrArg Neg.neg hrotC.symm))


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- At the Cayley Cartan of a supplied family of maximal-length strongly
orthogonal roots, every compact imaginary strictly short coroot is conjugate,
up to sign, to a prescribed normalized split generator of the same root length
by an element of the compact identity component.

Blueprint: unitary_shimura.compact_short_coroot_of_cayley
-/
theorem exists_compactIdentity_conjugates_compact_short_coroot_of_cayley
    {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (θ : MulAut G) (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ)
    (hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ.symm)
    {n : ℕ} (ρ : G →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ ρ)
    (hρi : Function.Injective ρ)
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)]
    [LieAlgebra.IsSemisimple ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)]
    (hθ : IsCartanInvolution (mulAutDifferential θ hs hi))
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, E) G)]
    [(IsKilling.rootSystem a).IsNotG2]
    (ha : ∀ h : a, mulAutDifferential θ hs hi (h : GroupLieAlgebra 𝓘(ℝ, E) G) = -(h : _))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace (GroupLieAlgebra 𝓘(ℝ, E) G) (j.1 : a → ℝ))
    (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = mulAutDifferential θ hs hi (φ j X))
    (S : Finset a.root) (hS : (↑S : Set a.root).Pairwise
      (IsKilling.rootSystem a).IsStronglyOrthogonal)
    (hmax : ∀ j ∈ S, ∀ δ, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength δ ≤
      ((IsKilling.rootSystem a).posRootForm ℤ).rootLength j)
    (c : (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) ≃ₗ⁅ℂ⁆
      (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G))
    (hcU : ∀ w ∈ (⨅ j : S, LinearMap.ker (j.1.1 : a →ₗ[ℝ] ℝ)),
      c ((1 : ℂ) ⊗ₜ[ℝ] (w : GroupLieAlgebra 𝓘(ℝ, E) G)) =
        (1 : ℂ) ⊗ₜ[ℝ] (w : GroupLieAlgebra 𝓘(ℝ, E) G))
    (hcH : ∀ j ∈ S,
      c ((1 : ℂ) ⊗ₜ[ℝ] ((IsKilling.coroot j.1 : a) : GroupLieAlgebra 𝓘(ℝ, E) G)) =
      Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ j))
    (hcE : ∀ j ∈ S, c ((1 : ℂ) ⊗ₜ[ℝ] φ j sl2E) = (1 : ℂ) ⊗ₜ[ℝ] φ j sl2E +
      Complex.I ⊗ₜ[ℝ] ((IsKilling.coroot j.1 : a) : GroupLieAlgebra 𝓘(ℝ, E) G) +
        (1 : ℂ) ⊗ₜ[ℝ] φ j sl2F) :
    let L := GroupLieAlgebra 𝓘(ℝ, E) G
    let aC := complexifiedLieSubalgebra a
    letI : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
    let bC := aC.map c.toLieHom
    letI : bC.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
    letI : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
    (∀ z : bC, complexificationLieEquiv (mulAutDifferential θ hs hi) (z : ℂ ⊗[ℝ] L) ∈ bC) →
      ∀ δ : bC.root,
        (∀ z : bC, ∃ z' : bC,
          complexificationLieEquiv (mulAutDifferential θ hs hi) (z : ℂ ⊗[ℝ] L) =
            (z' : ℂ ⊗[ℝ] L) ∧ δ.1 z' = δ.1 z) →
        (∀ y ∈ rootSpace bC (δ.1 : bC → ℂ),
          complexificationLieEquiv (mulAutDifferential θ hs hi) y = y) →
        (∃ η : bC.root, ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength δ <
          ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength η) →
        ∃ α : a.root,
          ((IsKilling.rootSystem a).posRootForm ℤ).rootLength α =
            ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength δ ∧
          ∃ k : cartanFixedSubgroup θ, k ∈ connectedComponent (1 : cartanFixedSubgroup θ) ∧
            (((IsKilling.coroot δ.1 : bC) : ℂ ⊗[ℝ] L) =
              complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, E)) (k : G))
                (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α)) ∨
            ((IsKilling.coroot δ.1 : bC) : ℂ ⊗[ℝ] L) =
              -complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, E)) (k : G))
                (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α))) := by
  intro L aC bC hstable δ hδImag hδC hδshort
  let ϑ := mulAutDifferential θ hs hi
  let haC : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  let hbC : bC.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
  let hK : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
  obtain ⟨α, γ, hαlen, hfix, hsq, hsame⟩ :=
    exists_compact_short_coroot_eq_signed_half_bracket_of_cayley a ϑ hθ ha φ hφ he hτ
      S hS hmax c hcU hcH hcE hstable δ hδImag hδC hδshort
  obtain ⟨k, hk, hrot⟩ := exists_compactIdentity_adjoint_eq_half_bracket_of_square θ hs hi
    ρ hρ hρi (normalizedRootGenerator (φ γ)) (normalizedRootGenerator (φ α)) hfix hsq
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

end Langlands.RealCoveringGroups
