import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalSplitCartanRealization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanCentralizerGeometry
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRealLieSimplicity

/-! # The original split torus in paired orthogonal coordinates -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieAlgebra.Orthogonal LieModule
open Langlands.AlgebraicGeometry Langlands.Tori Matrix
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityAlgClosure LieRing.ofAssociativeRing

local notation "R" => CommRingCat.of ℝ
local notation "Sℝ" => specOver ℝ ℝ
local notation "E" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "IG" G:arg => 𝓘(ℝ, E G)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom]

local notation "𝔤" => GroupLieAlgebra (IG G) (Sℝ ⟶ G.X)

local instance originalOrthogonalSplitCartanFinite : FiniteDimensional ℝ 𝔤 :=
  inferInstanceAs (FiniteDimensional ℝ (E G))

local instance (priority := 2000) originalOrthogonalSplitCartanMatrixTopology
    (J : Type*) [Fintype J] : TopologicalSpace (Matrix J J ℝ) :=
  let n : NormedAddCommGroup (Matrix J J ℝ) := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3600000 in
/-- For an orthogonal realization on a finite-kernel lift of the original
real group, the inverse image of the original split torus is the paired
matrix Cartan and realizes every upper-right paired split direction.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem originalSplitTorus_orthogonal_preimage_and_directions
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec R))))
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [Group H] [TopologicalSpace H] [T2Space H] [IsTopologicalGroup H]
    [ChartedSpace V H] [LieGroup 𝓘(ℝ, V) ∞ H]
    (p : H →* (Sℝ ⟶ G.X)) [Finite p.ker]
    (hp : ContMDiff 𝓘(ℝ, V) (IG G) ∞ p)
    (hp' : Function.Bijective (LieGroups.homLieDifferential (I := 𝓘(ℝ, V)) (J := IG G) p))
    {T J : Type*} [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]
    (e : J ↪ T) [Subsingleton {i : T // i ∉ Set.range e}]
    (d : 𝔤 ≃ₗ⁅ℝ⁆ so' T J ℝ)
    (f : H →* (Matrix (T ⊕ J) (T ⊕ J) ℝ)ˣ)
    (hf : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, Matrix (T ⊕ J) (T ⊕ J) ℝ) ∞ f)
    (hform : ∀ h : H, (f h : Matrix (T ⊕ J) (T ⊕ J) ℝ)ᵀ *
      indefiniteDiagonal T J ℝ * (f h : Matrix (T ⊕ J) (T ⊕ J) ℝ) = indefiniteDiagonal T J ℝ)
    (hdet : ∀ h : H, (f h : Matrix (T ⊕ J) (T ⊕ J) ℝ).det = 1)
    (hd : ∀ X, matrixGroupLieDifferential f hf X =
      (d (LieGroups.homLieDifferential (I := 𝓘(ℝ, V)) (J := IG G) p X) :
        Matrix (T ⊕ J) (T ⊕ J) ℝ)) :
    let T₀ := (P : Grp (Over (Spec R)))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP
    let : IsAffine T₀.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T₀.X.hom := hT.smooth
    let j : (Sℝ ⟶ T₀.X) →* (Sℝ ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op Sℝ)).hom
    let A := (subgroupSchemePoints G P Sℝ).comap p
    ∀ (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤],
      (LieGroups.homLieDifferential (I := IG T₀) (J := IG G) j).toLinearMap.range = a.toSubmodule →
      ∀ x : a ≃ₗ[ℝ] (J → ℝ),
        (∀ X : a, (d (X : 𝔤) : Matrix (T ⊕ J) (T ⊕ J) ℝ) =
          Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal e (x X))
            (orthogonalProductSplitDiagonal e (x X))ᵀ 0) →
        (∀ g : H, g ∈ A ↔ (f g : Matrix (T ⊕ J) (T ⊕ J) ℝ) ∈
          orthogonalSplitCartanMatrices e) ∧
        ∀ b : J → ℝ, ∃ g : A,
          (f g.val : Matrix (T ⊕ J) (T ⊕ J) ℝ).toBlocks₁₂ = orthogonalProductSplitDiagonal e b := by
  intro T₀ _ _ _ j A a _ _ htor x hx
  let D := LieGroups.homLieHom p hp
  let aH := a.comap D
  have hW : aH.toSubmodule.map D.toLinearMap = a.toSubmodule := by
    ext Y
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact hX
    · intro hY
      obtain ⟨X, hX⟩ := hp'.surjective Y
      exact ⟨X, show D X ∈ a from hX.symm ▸ hY, hX⟩
  have hA : A = Subgroup.centralizer
      ((lieGroupExp (I := 𝓘(ℝ, V))) '' (aH : Set (GroupLieAlgebra 𝓘(ℝ, V) H))) := by
    rw [← Subgroup.centralizer_closure]
    exact (centralizer_exponentialSubgroup_eq_comap_original_splitTorus
      P hP hT p hp aH.toSubmodule a htor hW).symm
  have hi : Function.Injective (matrixGroupLieDifferential f hf) := by
    intro X Y h
    rw [hd, hd] at h
    exact hp'.injective (d.injective (Subtype.ext h))
  refine orthogonalSplitCartan_preimage_and_directions e A aH hA f hf hform hdet hi ?_
  ext Z
  constructor
  · rintro ⟨X, rfl⟩
    let Y : a := ⟨D (X : GroupLieAlgebra 𝓘(ℝ, V) H), X.property⟩
    refine ⟨x Y, ?_⟩
    change _ = matrixGroupLieDifferential f hf (X : GroupLieAlgebra 𝓘(ℝ, V) H)
    rw [hd]
    exact (hx Y).symm
  · rintro ⟨b, rfl⟩
    obtain ⟨X, hX⟩ := hp'.surjective (x.symm b : 𝔤)
    let X' : aH := ⟨X, show D X ∈ a from hX.symm ▸ (x.symm b).property⟩
    refine ⟨X', ?_⟩
    change matrixGroupLieDifferential f hf X = _
    rw [hd, hX, hx (x.symm b), x.apply_symm_apply]

end Langlands.RealCoveringGroups
