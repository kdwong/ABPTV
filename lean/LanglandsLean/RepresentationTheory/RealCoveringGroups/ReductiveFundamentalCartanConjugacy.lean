import LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryCorootConjugacy
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactDifferentialDerivedIdeal

/-!
# Fundamental Cartan conjugacy in the original reductive group

Home node: unitary_shimura.reductive_fundamental_cartan_conjugacy.
The original Lie group, its fixed subgroup, and both prescribed Cartans
are retained. Only the definiteness and centralizer arguments pass through
the actual derived ideal. Draft: all verification remains deferred.
-/

noncomputable section

open LieAlgebra LieModule
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

local instance reductiveFundamentalConjugacyRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance reductiveFundamentalConjugacyTangentFinite
    {G E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :=
  inferInstanceAs (FiniteDimensional ℝ E)

set_option backward.isDefEq.respectTransparency false in
/-- The original compact identity component conjugates the original
fundamental Cartans of a reductive algebra with split center.

Blueprint: unitary_shimura.reductive_fundamental_cartan_conjugacy
-/
theorem exists_compactIdentity_maps_reductive_fundamentalCartan
    {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (θ : MulAut G) (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ)
    (hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ.symm)
    [CompactSpace (cartanFixedSubgroup θ)]
    {n : ℕ} (ρ : G →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ ρ)
    (hρi : Function.Injective ρ)
    [HasCentralRadical ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)]
    (hZ : ∀ Z ∈ center ℝ (GroupLieAlgebra 𝓘(ℝ, E) G),
      mulAutDifferential θ hs hi Z = -Z)
    (hθ : IsCartanInvolution (derivedLieEquiv (mulAutDifferential θ hs hi)))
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
    neg_pos.mpr (killingForm_neg_on_fixed_of_reductive ϑ hZ hθ x hx hn)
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
  have hcent₁ := centralizes_fixedPart_iff_mem_of_reductive_selfCentralizing_fixedPart ϑ hZ hθ b₁ h₁
  have hcent₂ := centralizes_fixedPart_iff_mem_of_reductive_selfCentralizing_fixedPart ϑ hZ hθ b₂ h₂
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

end Langlands.RealCoveringGroups
