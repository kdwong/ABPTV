import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanInvolutionTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalFixedReductiveCartanConjugacy

/-!
# The original involutions with the prescribed common negative vectors fixed

The target correction intertwines the full original involutions while
retaining the original prescribed equivalence on their common negative
vectors. This includes its original Cartan restriction when prescribed.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology LieAlgebra
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance prescribedCartanLieRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4500000 in
/-- Intertwine the original involutions by an actual target exponential
while retaining the prescribed original equivalence on every vector
negated by the first involution whose image is negated by the second.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_localLieEquiv_intertwining_fixing_common_negative
    {L E H G A : Type*}
    [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [BoundarylessManifold I G] [T2Space G]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (ρ : G →* Aˣ) (hρ : ContMDiff I 𝓘(ℝ, A) ∞ ρ)
    (hρd : Function.Injective (LieGroups.homLieDifferential (I := I) (J := 𝓘(ℝ, A)) ρ))
    (e₀ : L ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G)
    (θ₁ : L ≃ₗ⁅ℝ⁆ L)
    (θ₂ : GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G)
    (hinv₁ : Function.Involutive θ₁) (hinv₂ : Function.Involutive θ₂)
    (hpos₁ : (cartanForm (derivedLieEquiv θ₁)).toQuadraticMap.PosDef)
    (hpos₂ : (cartanForm (derivedLieEquiv θ₂)).toQuadraticMap.PosDef)
    (hZ₁ : ∀ Z ∈ center ℝ L, θ₁ Z = -Z)
    (hZ₂ : ∀ Z ∈ center ℝ (GroupLieAlgebra I G), θ₂ Z = -Z) :
    let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    ∃ (Y : derivedSeries ℝ (GroupLieAlgebra I G) 1)
      (e : L ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G),
      lieGroupExp (I := I) (Y : GroupLieAlgebra I G) ∈
        Subgroup.connectedComponentOfOne G ∧
      (∀ X : L, e X =
        (LieGroups.lieAdjointEquiv (I := I)
          (lieGroupExp (I := I) (Y : GroupLieAlgebra I G))).symm (e₀ X)) ∧
      (∀ X : L, e (θ₁ X) = θ₂ (e X)) ∧
      ∀ X : L, θ₁ X = -X → θ₂ (e₀ X) = -(e₀ X) → e X = e₀ X := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  dsimp only
  let M := GroupLieAlgebra I G
  let : FiniteDimensional ℝ M := inferInstanceAs (FiniteDimensional ℝ E)
  let η := e₀.symm.trans (θ₁.trans e₀)
  obtain ⟨_, hinvη, hposη, hZη⟩ :=
    derivedCartanProperties_transport e₀ θ₁ hinv₁ hpos₁ hZ₁
  let : IsKilling ℝ (derivedSeries ℝ M 1) :=
    isKilling_of_posDef_cartanForm (derivedLieEquiv θ₂) hpos₂
  let : HasCentralRadical ℝ M :=
    hasCentralRadical_of_posDef_derived_cartanForm θ₂ hpos₂
  have hcartanη : IsCartanInvolution (derivedLieEquiv η) := ⟨hinvη, hposη⟩
  have hcartan₂ : IsCartanInvolution (derivedLieEquiv θ₂) :=
    ⟨derivedLieEquiv_involutive θ₂ hinv₂, hpos₂⟩
  have hsum : (center ℝ M).toSubmodule ⊔ (derivedSeries ℝ M 1).toSubmodule = ⊤ :=
    center_sup_derived_toSubmodule
  obtain ⟨Y, hg, hintertwine, hfixed⟩ :=
    exists_original_inner_conjugates_reductive_cartanInvolutions_fixing_common_negative I ρ hρ hρd
      η θ₂ hcartanη hcartan₂ hZη hZ₂ hsum
  let C := LieGroups.lieAdjointEquiv (I := I) (lieGroupExp (I := I) (Y : M))
  let e := e₀.trans C.symm
  have he₀ (X : L) : e₀ (θ₁ X) = η (e₀ X) := by
    simp only [η, LieEquiv.trans_apply, e₀.symm_apply_apply]
  refine ⟨Y, e, hg, (fun _ ↦ rfl), ?_, ?_⟩
  · intro X
    apply C.injective
    calc
      C (e (θ₁ X)) = e₀ (θ₁ X) := C.apply_symm_apply _
      _ = η (e₀ X) := he₀ X
      _ = η (C (e X)) := by
        change η (e₀ X) = η (C (C.symm (e₀ X)))
        rw [C.apply_symm_apply]
      _ = C (θ₂ (e X)) := (hintertwine (e X)).symm
  · intro X hX₁ hX₂
    have hηX : η (e₀ X) = -(e₀ X) := by
      rw [← he₀, hX₁, map_neg]
    have hCX : C (e₀ X) = e₀ X := hfixed (e₀ X) hηX hX₂
    apply C.injective
    change C (C.symm (e₀ X)) = C (e₀ X)
    rw [C.apply_symm_apply, hCX]

end Langlands.RealCoveringGroups
