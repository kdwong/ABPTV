import LanglandsLean.RepresentationTheory.RealCoveringGroups.PositiveLieAutomorphismLogarithm
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanExponentialDeterminant

/-!
# Actual ambient inner conjugation of the original Cartan involutions

The original Killing ideal supplies the eigenbasis and the inner
logarithm. The actual ambient exponential acts on those same original
vectors. Its restriction to the original ideal and its intertwining
identity are derived from these actual adjoint-action formulas.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology LieAlgebra
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing


local instance originalCartanConjugacyFiniteDimension
    {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] :
    FiniteDimensional ℝ (GroupLieAlgebra I G) :=
  inferInstanceAs (FiniteDimensional ℝ E)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- An ambient exponential intertwines the two involutions on the Killing ideal and
fixes the fixed space of their product pointwise. -/
theorem exists_cartan_conjugator_fixing_product
    {E H G A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [BoundarylessManifold I G] [T2Space G]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (ρ : G →* Aˣ) (hρ : ContMDiff I 𝓘(ℝ, A) ∞ ρ)
    (hρd : Function.Injective (LieGroups.homLieDifferential (I := I) (J := 𝓘(ℝ, A)) ρ))
    (Q : LieIdeal ℝ (GroupLieAlgebra I G)) [LieAlgebra.IsKilling ℝ Q]
    (θ₁ θ₂ : Q ≃ₗ⁅ℝ⁆ Q)
    (hθ₁ : IsCartanInvolution θ₁) (hθ₂ : IsCartanInvolution θ₂) :
    let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    ∃ (Y : Q) (S : Q ≃ₗ⁅ℝ⁆ Q),
      lieGroupExp (I := I) (Y : GroupLieAlgebra I G) ∈
        Subgroup.connectedComponentOfOne G ∧
      (∀ Z : Q, (S Z : GroupLieAlgebra I G) =
        LieGroups.lieAdjoint (I := I)
          (lieGroupExp (I := I) (Y : GroupLieAlgebra I G)) (Z : GroupLieAlgebra I G)) ∧
      (∀ Z : Q, S (θ₂ Z) = θ₁ (S Z)) ∧
      ∀ Z : Q, θ₁ (θ₂ Z) = Z → S Z = Z := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  dsimp only
  let L := GroupLieAlgebra I G
  let : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
  let : FiniteDimensional ℝ Q := inferInstance
  obtain ⟨b, «λ», hpos, heig⟩ := exists_positive_eigenbasis_cartanProduct θ₁ θ₂ hθ₁ hθ₂
  let T := θ₂.trans θ₁
  obtain ⟨X, hX⟩ := exists_inner_logarithm_of_positive_eigenbasis T b «λ» hpos heig
  let Y : Q := (1 / 2 : ℝ) • X
  let g := lieGroupExp (I := I) (Y : L)
  let C := LieGroups.lieAdjointEquiv (I := I) g
  have hC (μ : ℝ) (Z : Q) (hZ : T Z = μ • Z) :
      C (Z : L) = Real.exp (Real.log μ / 2) • (Z : L) := by
    apply lieAdjoint_lieGroupExp_eq_exp_smul_of_lie_eq_smul ρ hρ hρd
    have hbr : ⁅(X : L), (Z : L)⁆ = Real.log μ • (Z : L) :=
      congrArg (fun W : Q ↦ (W : L)) (hX μ Z hZ)
    change ⁅(1 / 2 : ℝ) • (X : L), (Z : L)⁆ = _
    rw [smul_lie, hbr, smul_smul]
    congr 1
    ring
  let s (i : Fin (Module.finrank ℝ Q)) := Real.exp (Real.log («λ» i) / 2)
  let U : Q →ₗ[ℝ] Q := b.constr ℝ (fun i ↦ s i • b i)
  let V : Q →ₗ[ℝ] Q := b.constr ℝ (fun i ↦ (s i)⁻¹ • b i)
  have hs (i : Fin (Module.finrank ℝ Q)) : s i ≠ 0 := Real.exp_ne_zero _
  have hUb (i : Fin (Module.finrank ℝ Q)) : U (b i) = s i • b i :=
    b.constr_basis _ _ i
  have hVb (i : Fin (Module.finrank ℝ Q)) : V (b i) = (s i)⁻¹ • b i :=
    b.constr_basis _ _ i
  have hUV : U.comp V = LinearMap.id := by
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply, hVb, map_smul, hUb, smul_smul,
      inv_mul_cancel₀ (hs i), one_smul, LinearMap.id_apply]
  have hVU : V.comp U = LinearMap.id := by
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply, hUb, map_smul, hVb, smul_smul,
      mul_inv_cancel₀ (hs i), one_smul, LinearMap.id_apply]
  let e : Q ≃ₗ[ℝ] Q := {
    U with
    invFun := V
    left_inv := fun Z ↦ congrArg (fun f : Q →ₗ[ℝ] Q ↦ f Z) hVU
    right_inv := fun Z ↦ congrArg (fun f : Q →ₗ[ℝ] Q ↦ f Z) hUV }
  have hU : Q.incl.toLinearMap.comp U = C.toLinearMap.comp Q.incl.toLinearMap := by
    apply b.ext
    intro i
    change (U (b i) : L) = C (b i : L)
    rw [hUb, hC («λ» i) (b i) (heig i)]
    rfl
  have hUapply (Z : Q) : (e Z : L) = C (Z : L) :=
    congrArg (fun f : Q →ₗ[ℝ] L ↦ f Z) hU
  let S : Q ≃ₗ⁅ℝ⁆ Q := {
    e with
    map_lie' := by
      intro Z W
      apply Subtype.ext
      change (e ⁅Z, W⁆ : L) = ⁅(e Z : L), (e W : L)⁆
      rw [hUapply, hUapply, hUapply]
      change C ⁅(Z : L), (W : L)⁆ = ⁅C (Z : L), C (W : L)⁆
      exact C.map_lie (Z : L) (W : L) }
  have hrecip (i : Fin (Module.finrank ℝ Q)) :
      T (θ₁ (b i)) = («λ» i)⁻¹ • θ₁ (b i) := by
    have hh : «λ» i • T (θ₁ (b i)) = θ₁ (b i) := by
      calc
        «λ» i • T (θ₁ (b i)) = T (θ₁ («λ» i • b i)) := by rw [map_smul, map_smul]
        _ = T (θ₁ (T (b i))) := by
          have hTi : T (b i) = «λ» i • b i := heig i
          rw [hTi]
        _ = θ₁ (b i) := by
          change θ₁ (θ₂ (θ₁ (θ₁ (θ₂ (b i))))) = θ₁ (b i)
          rw [hθ₁.1, hθ₂.1]
    have hh' := congrArg (fun Z : Q ↦ («λ» i)⁻¹ • Z) hh
    simpa only [smul_smul, inv_mul_cancel₀ (hpos i).ne', one_smul] using hh'
  have hθ₂b (i : Fin (Module.finrank ℝ Q)) : θ₂ (b i) = «λ» i • θ₁ (b i) := by
    have hh := congrArg θ₁ (heig i)
    change θ₁ (θ₁ (θ₂ (b i))) = θ₁ («λ» i • b i) at hh
    rw [hθ₁.1, map_smul] at hh
    exact hh
  have hintertwine : S.toLinearMap.comp θ₂.toLinearMap =
      θ₁.toLinearMap.comp S.toLinearMap := by
    apply b.ext
    intro i
    apply Subtype.ext
    change (S (θ₂ (b i)) : L) = (θ₁ (S (b i)) : L)
    rw [hθ₂b, map_smul]
    change «λ» i • (e (θ₁ (b i)) : L) = (θ₁ (U (b i)) : L)
    rw [hUapply, hC ((«λ» i)⁻¹) (θ₁ (b i)) (hrecip i), hUb, map_smul]
    simp only [Real.log_inv, neg_div, smul_smul]
    have hscalar : «λ» i * Real.exp (-(Real.log («λ» i) / 2)) = s i := by
      calc
        «λ» i * Real.exp (-(Real.log («λ» i) / 2)) =
            Real.exp (Real.log («λ» i)) * Real.exp (-(Real.log («λ» i) / 2)) := by
          rw [Real.exp_log (hpos i)]
        _ = s i := by
          rw [← Real.exp_add]
          congr 1
          ring
    rw [hscalar]
    rfl
  have hg : g ∈ Subgroup.connectedComponentOfOne G := by
    change lieGroupExp (I := I) (Y : L) ∈ connectedComponent (1 : G)
    have hp := (contMDiff_lieGroupExp_smul (I := I) (Y : L)).continuous
    have ht : (1 : ℝ) ∈ connectedComponent (0 : ℝ) := by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      trivial
    simpa only [zero_smul, lieGroupExp_zero, one_smul] using
      hp.mapsTo_connectedComponent (0 : ℝ) ht
  refine ⟨Y, S, hg, hUapply,
    (fun Z ↦ congrArg (fun f : Q →ₗ[ℝ] Q ↦ f Z) hintertwine), ?_⟩
  intro Z hZ
  apply Subtype.ext
  change (e Z : L) = (Z : L)
  rw [hUapply]
  have he : T Z = (1 : ℝ) • Z := by
    change θ₁ (θ₂ Z) = (1 : ℝ) • Z
    simpa only [one_smul] using hZ
  simpa only [Real.log_one, zero_div, Real.exp_zero, one_smul] using hC 1 Z he

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- Two original Cartan involutions on the original Killing ideal are
intertwined by the actual adjoint action of an original ambient
exponential. The ambient realization is only required to have
injective actual differential.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_inner_conjugates_cartanInvolutions_on_ideal
    {E H G A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [BoundarylessManifold I G] [T2Space G]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (ρ : G →* Aˣ) (hρ : ContMDiff I 𝓘(ℝ, A) ∞ ρ)
    (hρd : Function.Injective (LieGroups.homLieDifferential (I := I) (J := 𝓘(ℝ, A)) ρ))
    (Q : LieIdeal ℝ (GroupLieAlgebra I G)) [LieAlgebra.IsKilling ℝ Q]
    (θ₁ θ₂ : Q ≃ₗ⁅ℝ⁆ Q)
    (hθ₁ : IsCartanInvolution θ₁) (hθ₂ : IsCartanInvolution θ₂) :
    let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    ∃ (Y : Q) (S : Q ≃ₗ⁅ℝ⁆ Q),
      lieGroupExp (I := I) (Y : GroupLieAlgebra I G) ∈
        Subgroup.connectedComponentOfOne G ∧
      (∀ Z : Q, (S Z : GroupLieAlgebra I G) =
        LieGroups.lieAdjoint (I := I)
          (lieGroupExp (I := I) (Y : GroupLieAlgebra I G)) (Z : GroupLieAlgebra I G)) ∧
      ∀ Z : Q, S (θ₂ Z) = θ₁ (S Z) := by
  obtain ⟨Y, S, hY, hS, hθ, _⟩ :=
    exists_cartan_conjugator_fixing_product I ρ hρ hρd Q θ₁ θ₂ hθ₁ hθ₂
  exact ⟨Y, S, hY, hS, hθ⟩

end Langlands.RealCoveringGroups
