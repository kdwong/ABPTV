import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedPrincipalSeries

/-!
# Maps of normalized principal series induced by maps of Cartan types

An injective intertwiner of inducing representations gives an injective
map of the actual normalized principal series by postcomposition on
equivariant functions. This map intertwines the compact action and the
complexified differentiated action, with the parameter and normalization
fixed.

`Multiplicative A` regards the additive split logarithm as a group homomorphism.
Home node: `unitary_shimura.distinguished_factor`.
-/

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E H G A W W' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (IG : ModelWithCorners ℝ E H)
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup IG ∞ G]
  [AddCommGroup A] [Module ℝ A]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [NormedSpace ℂ W']
  [IsScalarTower ℝ ℂ W'] [Module.Finite ℂ W']

local instance : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- An embedding of inducing Cartan types at the same normalized
parameter induces an embedding intertwining both actions. -/
theorem exists_injective_intertwiner_normalizedPrincipalSeries_of_inducing
    (B K M : Subgroup G) (m : B →* M) (logA : B →* Multiplicative A)
    (δ : Representation ℂ M W) (δ' : Representation ℂ M W')
    (a : δ.IntertwiningMap δ') (ha : Function.Injective a)
    (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) :
    let P := normalizedPrincipalSeries IG B K m logA δ positiveRoots ν
    let Q := normalizedPrincipalSeries IG B K m logA δ' positiveRoots ν
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    let : AddCommGroup Q.toSubmodule := Submodule.addCommGroup (R := ℂ) Q.toSubmodule
    let d := normalizedPrincipalSeriesLieAction IG B K m logA δ positiveRoots ν
    let d' := normalizedPrincipalSeriesLieAction IG B K m logA δ' positiveRoots ν
    ∃ F : P.toRepresentation.IntertwiningMap Q.toRepresentation,
      Function.Injective F ∧
      ∀ X v, F (d X v) = d' X (F v) := by
  intro P Q instP instQ d d'
  let σ := normalizedInducingRepresentation m logA δ positiveRoots ν
  let σ' := normalizedInducingRepresentation m logA δ' positiveRoots ν
  let ρ := (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ positiveRoots, α)
  let a' : σ.IntertwiningMap σ' :=
    ⟨a.toLinearMap, fun b ↦ by
      apply LinearMap.ext
      intro v
      let c := Complex.exp ((ν + ρ) (logA b).toAdd)
      change a.toLinearMap (c • δ (m b) v) = c • δ' (m b) (a v)
      rw [map_smul]
      exact congrArg (c • ·) (a.isIntertwining δ δ' (m b) v)⟩
  let f₀ := Representation.coindMap B.subtype a'
  let f : Representation.IntertwiningMap ((Representation.coind B.subtype σ).comp K.subtype)
      ((Representation.coind B.subtype σ').comp K.subtype) :=
    ⟨f₀.toLinearMap, fun k ↦ f₀.isIntertwining' (k : G)⟩
  let : FiniteDimensional ℝ W := FiniteDimensional.trans ℝ ℂ W
  let L : W →L[ℝ] W' := (a.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  have hmem (v : P.toSubmodule) : f v.val ∈ Q.toSubmodule :=
    ⟨L.contMDiff.comp v.property.1, map_mem_kFiniteVectors f v.property.2⟩
  let F : P.toRepresentation.IntertwiningMap Q.toRepresentation :=
    ⟨(f.toLinearMap.comp P.toSubmodule.subtype).codRestrict Q.toSubmodule hmem,
      fun k ↦ by
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        exact f.isIntertwining _ _ k v.val⟩
  have hF (v : P.toSubmodule) (x : G) : (F v).val.val x = a (v.val.val x) := rfl
  refine ⟨F, ?_, ?_⟩
  · intro v w h
    apply Subtype.ext
    apply Subtype.ext
    funext x
    exact ha (congrArg (fun u : Q.toSubmodule ↦ u.val.val x) h)
  intro X v
  induction X using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]
  | tmul z X =>
    apply Subtype.ext
    apply Subtype.ext
    funext x
    rw [hF]
    change a ((differentiatedInducedAction (I := IG) K.subtype B.subtype σ
        (z ⊗ₜ[ℝ] X) v).val.val x) =
      (differentiatedInducedAction (I := IG) K.subtype B.subtype σ'
        (z ⊗ₜ[ℝ] X) (F v)).val.val x
    rw [differentiatedInducedAction_tmul_apply, differentiatedInducedAction_tmul_apply]
    rw [show (F v).val.val = L ∘ v.val.val from funext (hF v), map_smul]
    apply congrArg (z • ·)
    have hsm : ContMDiff IG 𝓘(ℝ, W) ∞ (fun t ↦ v.val.val (x * t)) :=
      v.property.1.comp contMDiff_mul_left
    have hc := mfderiv_comp_apply (1 : G)
      L.hasFDerivAt.hasMFDerivAt.mdifferentiableAt (hsm.mdifferentiableAt (by simp)) X
    change L (mfderiv IG 𝓘(ℝ, W) (fun t ↦ v.val.val (x * t)) (1 : G) X) =
      mfderiv IG 𝓘(ℝ, W') (L ∘ fun t ↦ v.val.val (x * t)) (1 : G) X
    rw [hc, L.hasFDerivAt.hasMFDerivAt.mfderiv]
    rfl

end Langlands.RealCoveringGroups
