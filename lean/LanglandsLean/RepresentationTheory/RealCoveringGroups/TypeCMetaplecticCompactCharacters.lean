import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactDeterminantComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroups

/-!
Home node: unitary_shimura.metaplectic_determinant_twists.

# The determinant characters on the lifted compact subgroup
-/

noncomputable section

open Matrix RealCoveringGroup
open scoped BigOperators ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
attribute [local instance] LieRing.ofAssociativeRing

variable {J V G EG HG U A : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  [Group G] [TopologicalSpace G] [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [ChartedSpace HG G] [LieGroup IG ∞ G] [BoundarylessManifold IG G]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [T2Space U]

local notation "Sp" => symplecticGroup J ℝ
local notation "K" => symplecticOrthogonalSubgroup J
local notation "Iₖ" => 𝓘(ℝ, V)
local notation "β" => (typeCCompactCoordinatePhase (ι := J))
local notation "𝔨" => GroupLieAlgebra Iₖ K
local notation "𝔤" => GroupLieAlgebra IG G

variable [ChartedSpace V ↥(symplecticOrthogonalSubgroup J)]
  [LieGroup 𝓘(ℝ, V) ∞ ↥(symplecticOrthogonalSubgroup J)]
  [CompactSpace ↥(symplecticOrthogonalSubgroup J)]
  (C : AlgebraicDoubleCover (symplecticGroup J ℝ) U)
  [ConnectedSpace ↥(C.preimage (symplecticOrthogonalSubgroup J))]

local notation "D" => preimageCover C K

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
/-- The half-determinant characters on the literal compact preimage are
obtained by comparing the based coordinate phase lifts. -/
theorem exists_typeC_metaplectic_halfDeterminant_characters
    [FiniteDimensional ℝ 𝔤] [LieAlgebra.IsSemisimple ℝ 𝔤]
    (hC : IsCoveringMap (C.proj : U → Sp))
    (p : K →* G) (hp : ContMDiff Iₖ IG ∞ p)
    (hpD : Function.Injective (LieGroups.homLieDifferential (I := Iₖ) (J := IG) p))
    (θ : 𝔤 ≃ₗ⁅ℝ⁆ 𝔤) (hθ : IsCartanInvolution θ)
    (hfix : ∀ X : 𝔨, θ (LieGroups.homLieDifferential (I := Iₖ) (J := IG) p X) =
      LieGroups.homLieDifferential (I := Iₖ) (J := IG) p X)
    (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ)
    (hρD : Function.Injective (LieGroups.homLieDifferential (I := IG) (J := 𝓘(ℝ, A)) ρ))
    (hβ : ∀ i : J, ContMDiff 𝓘(ℝ, ℝ) Iₖ ∞ (β i))
    (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ Matrix J J ℂ)
    (he : ∀ i : J, e (Complex.I ⊗ₜ[ℝ]
      rootCompactGenerator (β i) (typeCCompactCoordinatePhase_zero i)) = Matrix.single i i 1)
    (F : Multiplicative (J → ℝ) →* U)
    (hF : Continuous (fun t : J → ℝ ↦ F (Multiplicative.ofAdd t)))
    (hFp : C.proj.comp F = symplecticCoordinateRotations)
    (hFfull : ∀ i, F (Multiplicative.ofAdd (Pi.single i (2 * Real.pi))) = C.z) :
    ∃ χ : Bool → (C.preimage K →* ℂˣ),
      (∀ ε, Continuous (χ ε)) ∧ (∀ ε, χ ε (D).z = -1) ∧
      (∀ ε u, (χ ε u : ℂ) ^ 2 =
        if ε then (symplecticCompactDeterminant J ((D).proj u) : ℂ)
        else ((symplecticCompactDeterminant J ((D).proj u) : ℂ))⁻¹) ∧
      ∀ ε (t : J → ℝ) (u : C.preimage K), (u : U) = F (Multiplicative.ofAdd t) →
        (χ ε u : ℂ) =
          Complex.exp ((if ε then -1 else 1) * (∑ j, (t j : ℂ)) * Complex.I / 2) := by
  let hK := preimage_proj_isCoveringMap C K hC
  let L : Multiplicative (J → ℝ) →* C.preimage K := F.codRestrict _ (fun t ↦ by
    change (C.proj.comp F) t ∈ K
    rw [hFp]
    exact (typeCCompactPhases t).property)
  have hL : Continuous (fun t : J → ℝ ↦ L (Multiplicative.ofAdd t)) := hF.subtype_mk _
  have hLp : (D).proj.comp L = typeCCompactPhases := by
    apply MonoidHom.ext
    intro t
    apply Subtype.ext
    change (C.proj.comp F) t = symplecticCoordinateRotations t
    rw [hFp]
  have hLfull (i : J) : L (Multiplicative.ofAdd (Pi.single i (2 * Real.pi))) = (D).z :=
    Subtype.ext (hFfull i)
  obtain ⟨g, hg, hgz⟩ := exists_typeC_compactDeterminantCover_equiv p hp hpD θ hθ hfix ρ hρ hρD
    hβ e he D hK L hL hLp hLfull
  let χ (ε : Bool) := (symplecticCompactHalfDeterminant J ε).comp g.toMonoidHom
  refine ⟨χ, ?_, ?_, ?_, ?_⟩
  · intro ε
    apply Continuous.comp _ g.continuous
    cases ε
    · exact continuous_inv.comp (continuous_subtype_val.snd)
    · exact continuous_subtype_val.snd
  · intro ε
    change symplecticCompactHalfDeterminant J ε (g (D).z) = -1
    rw [hgz, symplecticCompactHalfDeterminant_kernel]
  · intro ε u
    have hs := symplecticCompactHalfDeterminant_sq J ε (g u)
    have hgu : (g u).val.1 = (D).proj u := hg u
    rw [hgu] at hs
    change χ ε u ^ 2 = _ at hs
    have heq := congrArg (fun z : ℂˣ ↦ (z : ℂ)) hs
    cases ε <;> simpa only [Units.val_pow_eq_pow_val, Bool.false_eq_true, if_false, if_true,
      Units.val_inv_eq_inv_val] using heq
  · intro ε t u hu
    let Q := symplecticCompactDeterminantCover J
    let F' := symplecticCompactDeterminantCoverPhases J
    let : IsTopologicalGroup K := topologicalGroup_of_lieGroup Iₖ ∞
    have hQC := isTopologicalDoubleCover_symplecticCompactDeterminantCover J
    have hgLp : Q.proj.comp (g.toMonoidHom.comp L) = typeCCompactPhases := by
      apply MonoidHom.ext
      intro s
      change Q.proj (g (L s)) = typeCCompactPhases s
      rw [hg]
      exact DFunLike.congr_fun hLp s
    have hLQ : g.toMonoidHom.comp L = F' :=
      typeC_compactPhaseLift_unique Q hQC (g.toMonoidHom.comp L) F'
        (g.continuous.comp hL) (continuous_symplecticCompactDeterminantCoverPhases J)
        hgLp rfl
    have hgu : g u = F' (Multiplicative.ofAdd t) := by
      have hu' : u = L (Multiplicative.ofAdd t) := Subtype.ext hu
      rw [hu']
      exact DFunLike.congr_fun hLQ _
    exact (congrArg (fun x ↦ (symplecticCompactHalfDeterminant J ε x : ℂ)) hgu).trans
      (symplecticCompactHalfDeterminant_phases J ε t)

end Langlands.RealCoveringGroups
