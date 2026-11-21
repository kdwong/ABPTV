import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductCartanKernel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactComponentMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalMultiplicityPullback
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalCentralQuotient

/-! # Spherical multiplicity under a split orthogonal matrix realization -/

noncomputable section

open Matrix Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {J T : Type*} [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]

local notation "SO[" I "]" => (Matrix.specialOrthogonalGroup I ℝ : Type _)
local notation "K₀" => SO[T] × SO[J]

universe u

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
private theorem exists_orthogonalProductSphericalMultiplicityEquiv_of_projection
    {G W : Type*} [Group G] [Group W]
    (A K : Subgroup G) (e : J ↪ T)
    (c : K →* K₀)
    (w : orthogonalProductSplitNormalizer e →* W)
    (hproj : let L := K ⊓ Subgroup.normalizer (A : Set G)
      ∃ p : L →* orthogonalProductSplitNormalizer e, Function.Surjective p ∧
        (∀ g, (p g).val = c (Subgroup.inclusion inf_le_left g)) ∧
        w.ker.comap p = A.subgroupOf L ∧ (A.subgroupOf L).map p = w.ker) :
    let L := K ⊓ Subgroup.normalizer (A : Set G)
    let N := orthogonalProductSplitNormalizer e
    ∃ q : L ⧸ A.subgroupOf L ≃* N ⧸ w.ker,
      (∀ (g : L) (n : N), c (Subgroup.inclusion inf_le_left g) = n.val →
        q (QuotientGroup.mk g) = QuotientGroup.mk n) ∧
      ∀ (X : Type u) [AddCommGroup X] [Module ℂ X] (ρ : Representation ℂ K₀ X),
        Nonempty (Representation.Equiv
        ((normalizerMultiplicityRepresentation w.ker (ρ.comp N.subtype)
          (Representation.trivial ℂ N ℂ)).comp q.toMonoidHom)
        (compactMultiplicityRepresentation (μ := ρ.comp c) (trivial_comp_cartan_inclusion A K))) := by
  intro L N
  obtain ⟨p, hp, hpc, hpre, hmap⟩ := hproj
  let π := QuotientGroup.mk' w.ker
  let F := π.comp p
  have hπ : Function.Surjective π := QuotientGroup.mk_surjective
  have hF : F.ker = A.subgroupOf L := by
    change π.ker.comap p = A.subgroupOf L
    rw [show π.ker = w.ker from QuotientGroup.ker_mk' _]
    exact hpre
  let q := (QuotientGroup.quotientMulEquivOfEq hF.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective F (hπ.comp hp))
  have hq (g : L) : q (QuotientGroup.mk g) = QuotientGroup.mk (p g) := by
    simp only [q, MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk]
    rfl
  refine ⟨q, fun g n hg ↦ (hq g).trans (congrArg QuotientGroup.mk (Subtype.ext ((hpc g).trans hg))),
    fun X _ _ ρ ↦ ?_⟩
  let M := A.subgroupOf L
  let q' := QuotientGroup.map M w.ker p ((Subgroup.map_le_iff_le_comap).mp (le_of_eq hmap))
  have hq' : q' = q.toMonoidHom := by
    apply MonoidHom.ext
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact (hq g).symm
  let ψ := ρ.comp N.subtype
  let E := normalizerSphericalMultiplicityEquiv_comp_of_map_eq M w.ker p hmap ψ
  have hρ : ψ.comp p = compactNormalizerTypeRestriction A K (ρ.comp c) := by
    apply MonoidHom.ext
    intro g
    exact congrArg ρ (hpc g)
  have E' : Representation.Equiv
      ((normalizerMultiplicityRepresentation w.ker ψ (Representation.trivial ℂ N ℂ)).comp
        q.toMonoidHom)
      (normalizerMultiplicityRepresentation M
        (compactNormalizerTypeRestriction A K (ρ.comp c)) (Representation.trivial ℂ L ℂ)) := by
    rw [← hq']
    exact hρ ▸ E
  exact ⟨E'.trans (compactMultiplicityRepresentationEquivNormalizer
    (trivial_comp_cartan_inclusion A K))⟩

/-- For a split orthogonal matrix realization with surjective compact
projection, the induced isomorphism of compact Weyl quotients identifies
the spherical multiplicities of a compact representation and its pullback.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem exists_orthogonalProductSphericalMultiplicityEquiv_of_matrix
    {G W X : Type*} [Group G] [Group W] [AddCommGroup X] [Module ℂ X]
    (A K : Subgroup G) (e : J ↪ T)
    (f : G →* (Matrix (T ⊕ J) (T ⊕ J) ℝ)ˣ)
    (hker : f.ker ≤ A)
    (hA : Set.range (fun a : A ↦ (f a.val : Matrix (T ⊕ J) (T ⊕ J) ℝ)) =
      orthogonalSplitCartanMatrices e)
    (c : K →* K₀) (hc : Function.Surjective c)
    (hblock : ∀ k : K, (f k.val : Matrix (T ⊕ J) (T ⊕ J) ℝ) = orthogonalProductBlockMatrix (c k))
    (w : orthogonalProductSplitNormalizer e →* W)
    (hwker : ∀ n, w n = 1 ↔ orthogonalProductBlockMatrix n.val ∈ orthogonalSplitCartanMatrices e) :
    let L := K ⊓ Subgroup.normalizer (A : Set G)
    let N := orthogonalProductSplitNormalizer e
    ∃ q : L ⧸ A.subgroupOf L ≃* N ⧸ w.ker,
      (∀ (g : L) (n : N), c (Subgroup.inclusion inf_le_left g) = n.val →
        q (QuotientGroup.mk g) = QuotientGroup.mk n) ∧
      ∀ ρ : Representation ℂ K₀ X, Nonempty (Representation.Equiv
        ((normalizerMultiplicityRepresentation w.ker (ρ.comp N.subtype)
          (Representation.trivial ℂ N ℂ)).comp q.toMonoidHom)
        (compactMultiplicityRepresentation (μ := ρ.comp c) (trivial_comp_cartan_inclusion A K))) := by
  obtain ⟨q, hq, hρ⟩ :=
    exists_orthogonalProductSphericalMultiplicityEquiv_of_projection A K e c w
      (exists_orthogonalProductNormalizerProjection_of_matrix A K e f hker hA c hc hblock w hwker)
  exact ⟨q, hq, hρ X⟩

/-- The isomorphism of Weyl quotients given by the compact projection identifies
spherical multiplicities for every complex coefficient space.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem exists_orthogonalProductSphericalMultiplicityEquiv_all_of_preimage
    {G W : Type*} [Group G] [Group W]
    (A K : Subgroup G) (e : J ↪ T)
    (f : G →* (Matrix (T ⊕ J) (T ⊕ J) ℝ)ˣ)
    (hmem : ∀ x : G, x ∈ A ↔
      (f x : Matrix (T ⊕ J) (T ⊕ J) ℝ) ∈ orthogonalSplitCartanMatrices e)
    (hdir : ∀ t : J → ℝ, ∃ a : A,
      (f a.val : Matrix (T ⊕ J) (T ⊕ J) ℝ).toBlocks₁₂ = orthogonalProductSplitDiagonal e t)
    (c : K →* K₀) (hc : Function.Surjective c)
    (hblock : ∀ k : K, (f k.val : Matrix (T ⊕ J) (T ⊕ J) ℝ) = orthogonalProductBlockMatrix (c k))
    (w : orthogonalProductSplitNormalizer e →* W)
    (hwker : ∀ n, w n = 1 ↔ orthogonalProductBlockMatrix n.val ∈ orthogonalSplitCartanMatrices e) :
    let L := K ⊓ Subgroup.normalizer (A : Set G)
    let N := orthogonalProductSplitNormalizer e
    ∃ q : L ⧸ A.subgroupOf L ≃* N ⧸ w.ker,
      (∀ (g : L) (n : N), c (Subgroup.inclusion inf_le_left g) = n.val →
        q (QuotientGroup.mk g) = QuotientGroup.mk n) ∧
      ∀ (X : Type u) [AddCommGroup X] [Module ℂ X] (ρ : Representation ℂ K₀ X),
        Nonempty (Representation.Equiv
        ((normalizerMultiplicityRepresentation w.ker (ρ.comp N.subtype)
          (Representation.trivial ℂ N ℂ)).comp q.toMonoidHom)
        (compactMultiplicityRepresentation (μ := ρ.comp c) (trivial_comp_cartan_inclusion A K))) :=
  exists_orthogonalProductSphericalMultiplicityEquiv_of_projection A K e c w
    (exists_orthogonalProductNormalizerProjection_of_preimage A K e f hmem hdir c hc hblock w hwker)

/-- Spherical multiplicities correspond when the actual Cartan is the
inverse image of the paired Cartan matrices and its upper-right blocks
exhaust the split directions.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem exists_orthogonalProductSphericalMultiplicityEquiv_of_preimage
    {G W X : Type*} [Group G] [Group W] [AddCommGroup X] [Module ℂ X]
    (A K : Subgroup G) (e : J ↪ T)
    (f : G →* (Matrix (T ⊕ J) (T ⊕ J) ℝ)ˣ)
    (hmem : ∀ x : G, x ∈ A ↔
      (f x : Matrix (T ⊕ J) (T ⊕ J) ℝ) ∈ orthogonalSplitCartanMatrices e)
    (hdir : ∀ t : J → ℝ, ∃ a : A,
      (f a.val : Matrix (T ⊕ J) (T ⊕ J) ℝ).toBlocks₁₂ = orthogonalProductSplitDiagonal e t)
    (c : K →* K₀) (hc : Function.Surjective c)
    (hblock : ∀ k : K, (f k.val : Matrix (T ⊕ J) (T ⊕ J) ℝ) = orthogonalProductBlockMatrix (c k))
    (w : orthogonalProductSplitNormalizer e →* W)
    (hwker : ∀ n, w n = 1 ↔ orthogonalProductBlockMatrix n.val ∈ orthogonalSplitCartanMatrices e) :
    let L := K ⊓ Subgroup.normalizer (A : Set G)
    let N := orthogonalProductSplitNormalizer e
    ∃ q : L ⧸ A.subgroupOf L ≃* N ⧸ w.ker,
      (∀ (g : L) (n : N), c (Subgroup.inclusion inf_le_left g) = n.val →
        q (QuotientGroup.mk g) = QuotientGroup.mk n) ∧
      ∀ ρ : Representation ℂ K₀ X, Nonempty (Representation.Equiv
        ((normalizerMultiplicityRepresentation w.ker (ρ.comp N.subtype)
          (Representation.trivial ℂ N ℂ)).comp q.toMonoidHom)
        (compactMultiplicityRepresentation (μ := ρ.comp c) (trivial_comp_cartan_inclusion A K))) := by
  obtain ⟨q, hq, hρ⟩ :=
    exists_orthogonalProductSphericalMultiplicityEquiv_all_of_preimage A K e f hmem hdir c hc hblock w hwker
  exact ⟨q, hq, hρ X⟩

section Descent

variable {G W X E H E₀ H₀ η : Type*} [Group G] [Group W]
  [AddCommGroup X] [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀}
  [TopologicalSpace (SO[T] × SO[J])] [ChartedSpace H₀ (SO[T] × SO[J])]
  [LieGroup I₀ ∞ (SO[T] × SO[J])]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
private theorem exists_orthogonalProductSphericalDescend_of_comparison
    (A K : Subgroup G) [TopologicalSpace ↥K] [ChartedSpace H ↥K] [LieGroup I ∞ ↥K]
    (e : J ↪ T) (f : G →* (Matrix (T ⊕ J) (T ⊕ J) ℝ)ˣ)
    (hker : f.ker ≤ A)
    (c : K →* K₀) (hc : Function.Surjective c)
    (hd : IsLocalDiffeomorph I I₀ ∞ c) (hcentral : c.ker ≤ Subgroup.center ↥K)
    (hblock : ∀ k : K, (f k.val : Matrix (T ⊕ J) (T ⊕ J) ℝ) = orthogonalProductBlockMatrix (c k))
    (w : orthogonalProductSplitNormalizer e →* W)
    (hcomparison :
      let L := K ⊓ Subgroup.normalizer (A : Set G)
      let N := orthogonalProductSplitNormalizer e
      ∃ q : L ⧸ A.subgroupOf L ≃* N ⧸ w.ker,
        (∀ (g : L) (n : N), c (Subgroup.inclusion inf_le_left g) = n.val →
          q (QuotientGroup.mk g) = QuotientGroup.mk n) ∧
        ∀ σ : Representation ℂ K₀ X, Nonempty (Representation.Equiv
          ((normalizerMultiplicityRepresentation w.ker (σ.comp N.subtype)
            (Representation.trivial ℂ N ℂ)).comp q.toMonoidHom)
          (compactMultiplicityRepresentation (μ := σ.comp c) (trivial_comp_cartan_inclusion A K))))
    (hX : Module.Finite ℂ X) (ρ : Representation ℂ K X) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hX ρ)
    (Z : η → GroupLieAlgebra I K) (l : ℝ) (hl : HasRepresentationLevelAtMost hX ρ hρ Z l)
    (v : X) (hv : v ≠ 0)
    (hfix : ∀ x : ↥(A ⊓ K), ρ (Subgroup.inclusion inf_le_right x) v = v) :
    let L := K ⊓ Subgroup.normalizer (A : Set G)
    let N := orthogonalProductSplitNormalizer e
    ∃ q : L ⧸ A.subgroupOf L ≃* N ⧸ w.ker,
      (∀ (g : L) (n : N), c (Subgroup.inclusion inf_le_left g) = n.val →
        q (QuotientGroup.mk g) = QuotientGroup.mk n) ∧
      ∃ (σ : Representation ℂ K₀ X) (hσ : IsSmoothFiniteRepresentation (I := I₀) hX σ),
        Representation.IsIrreducible σ ∧ σ.comp c = ρ ∧
        HasRepresentationLevelAtMost hX σ hσ
          (fun a ↦ LieGroups.homLieDifferential (I := I) (J := I₀) c (Z a)) l ∧
        Nonempty (Representation.Equiv
          ((normalizerMultiplicityRepresentation w.ker (σ.comp N.subtype)
            (Representation.trivial ℂ N ℂ)).comp q.toMonoidHom)
          (compactMultiplicityRepresentation (μ := ρ) (trivial_comp_cartan_inclusion A K))) := by
  intro L N
  obtain ⟨q, hq, hmult⟩ := hcomparison
  have hfixKer (z : c.ker) : ρ z.val v = v := by
    have hz : z.val.val ∈ f.ker := by
      change f z.val.val = 1
      apply Units.ext
      rw [hblock, show c z.val = 1 from z.property]
      exact Matrix.fromBlocks_one
    let x : ↥(A ⊓ K) := ⟨z.val.val, hker hz, z.val.property⟩
    exact hfix x
  obtain ⟨σ, hσi, hσρ⟩ := exists_irreducible_descend_of_central_ker_fixed c hc hcentral ρ v hv hfixKer
  subst ρ
  obtain ⟨hσ, hσlev⟩ :=
    exists_smooth_descend_level_iff_of_localDiffeomorph c hc hd hX σ hρ Z l
  exact ⟨q, hq, σ, hσ, hσi, rfl, hσlev.mp hl, hmult σ⟩

/-- In a split orthogonal matrix realization, a smooth spherical compact
representation descends along the compact projection when it is a surjective
local diffeomorphism with central kernel. The descent preserves the level bound
on the image family and the full spherical multiplicity under the Weyl isomorphism.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem exists_orthogonalProductSphericalDescend_of_matrix
    (A K : Subgroup G) [TopologicalSpace ↥K] [ChartedSpace H ↥K] [LieGroup I ∞ ↥K]
    (e : J ↪ T) (f : G →* (Matrix (T ⊕ J) (T ⊕ J) ℝ)ˣ)
    (hker : f.ker ≤ A)
    (hA : Set.range (fun a : A ↦ (f a.val : Matrix (T ⊕ J) (T ⊕ J) ℝ)) =
      orthogonalSplitCartanMatrices e)
    (c : K →* K₀) (hc : Function.Surjective c)
    (hd : IsLocalDiffeomorph I I₀ ∞ c) (hcentral : c.ker ≤ Subgroup.center ↥K)
    (hblock : ∀ k : K, (f k.val : Matrix (T ⊕ J) (T ⊕ J) ℝ) = orthogonalProductBlockMatrix (c k))
    (w : orthogonalProductSplitNormalizer e →* W)
    (hwker : ∀ n, w n = 1 ↔ orthogonalProductBlockMatrix n.val ∈ orthogonalSplitCartanMatrices e)
    (hX : Module.Finite ℂ X) (ρ : Representation ℂ K X) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hX ρ)
    (Z : η → GroupLieAlgebra I K) (l : ℝ) (hl : HasRepresentationLevelAtMost hX ρ hρ Z l)
    (v : X) (hv : v ≠ 0)
    (hfix : ∀ x : ↥(A ⊓ K), ρ (Subgroup.inclusion inf_le_right x) v = v) :
    let L := K ⊓ Subgroup.normalizer (A : Set G)
    let N := orthogonalProductSplitNormalizer e
    ∃ q : L ⧸ A.subgroupOf L ≃* N ⧸ w.ker,
      (∀ (g : L) (n : N), c (Subgroup.inclusion inf_le_left g) = n.val →
        q (QuotientGroup.mk g) = QuotientGroup.mk n) ∧
      ∃ (σ : Representation ℂ K₀ X) (hσ : IsSmoothFiniteRepresentation (I := I₀) hX σ),
        Representation.IsIrreducible σ ∧ σ.comp c = ρ ∧
        HasRepresentationLevelAtMost hX σ hσ
          (fun a ↦ LieGroups.homLieDifferential (I := I) (J := I₀) c (Z a)) l ∧
        Nonempty (Representation.Equiv
          ((normalizerMultiplicityRepresentation w.ker (σ.comp N.subtype)
            (Representation.trivial ℂ N ℂ)).comp q.toMonoidHom)
          (compactMultiplicityRepresentation (μ := ρ) (trivial_comp_cartan_inclusion A K))) :=
  exists_orthogonalProductSphericalDescend_of_comparison A K e f hker c hc hd hcentral hblock w
    (exists_orthogonalProductSphericalMultiplicityEquiv_of_matrix A K e f hker hA c hc hblock w hwker)
    hX ρ hρ Z l hl v hv hfix

/-- In the inverse image formulation of the split Cartan, descent under a
surjective local diffeomorphism with central kernel preserves both the level
and the entire spherical multiplicity.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem exists_orthogonalProductSphericalDescend_of_preimage
    (A K : Subgroup G) [TopologicalSpace ↥K] [ChartedSpace H ↥K] [LieGroup I ∞ ↥K]
    (e : J ↪ T) (f : G →* (Matrix (T ⊕ J) (T ⊕ J) ℝ)ˣ)
    (hmem : ∀ x : G, x ∈ A ↔
      (f x : Matrix (T ⊕ J) (T ⊕ J) ℝ) ∈ orthogonalSplitCartanMatrices e)
    (hdir : ∀ t : J → ℝ, ∃ a : A,
      (f a.val : Matrix (T ⊕ J) (T ⊕ J) ℝ).toBlocks₁₂ = orthogonalProductSplitDiagonal e t)
    (c : K →* K₀) (hc : Function.Surjective c)
    (hd : IsLocalDiffeomorph I I₀ ∞ c) (hcentral : c.ker ≤ Subgroup.center ↥K)
    (hblock : ∀ k : K, (f k.val : Matrix (T ⊕ J) (T ⊕ J) ℝ) = orthogonalProductBlockMatrix (c k))
    (w : orthogonalProductSplitNormalizer e →* W)
    (hwker : ∀ n, w n = 1 ↔ orthogonalProductBlockMatrix n.val ∈ orthogonalSplitCartanMatrices e)
    (hX : Module.Finite ℂ X) (ρ : Representation ℂ K X) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hX ρ)
    (Z : η → GroupLieAlgebra I K) (l : ℝ) (hl : HasRepresentationLevelAtMost hX ρ hρ Z l)
    (v : X) (hv : v ≠ 0)
    (hfix : ∀ x : ↥(A ⊓ K), ρ (Subgroup.inclusion inf_le_right x) v = v) :
    let L := K ⊓ Subgroup.normalizer (A : Set G)
    let N := orthogonalProductSplitNormalizer e
    ∃ q : L ⧸ A.subgroupOf L ≃* N ⧸ w.ker,
      (∀ (g : L) (n : N), c (Subgroup.inclusion inf_le_left g) = n.val →
        q (QuotientGroup.mk g) = QuotientGroup.mk n) ∧
      ∃ (σ : Representation ℂ K₀ X) (hσ : IsSmoothFiniteRepresentation (I := I₀) hX σ),
        Representation.IsIrreducible σ ∧ σ.comp c = ρ ∧
        HasRepresentationLevelAtMost hX σ hσ
          (fun a ↦ LieGroups.homLieDifferential (I := I) (J := I₀) c (Z a)) l ∧
        Nonempty (Representation.Equiv
          ((normalizerMultiplicityRepresentation w.ker (σ.comp N.subtype)
            (Representation.trivial ℂ N ℂ)).comp q.toMonoidHom)
          (compactMultiplicityRepresentation (μ := ρ) (trivial_comp_cartan_inclusion A K))) := by
  have hker : f.ker ≤ A := by
    intro x hx
    have h : f x = f 1 := hx.trans (map_one f).symm
    exact (hmem x).mpr (h.symm ▸ (hmem 1).mp A.one_mem)
  exact exists_orthogonalProductSphericalDescend_of_comparison A K e f hker c hc hd hcentral hblock w
    (exists_orthogonalProductSphericalMultiplicityEquiv_of_preimage A K e f hmem hdir c hc hblock w hwker)
    hX ρ hρ Z l hl v hv hfix

end Descent

end Langlands.RealCoveringGroups
