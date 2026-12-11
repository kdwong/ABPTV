import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteRepresentationIrreducibility
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DifferentiatedInduction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InfinitesimalCharacters
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothInducedCompactAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexPositiveRootSpaces

/-!
# Central evaluation and scalar action on the actual induced functions

The central error vector lies in the intersection of the kernels of
all algebra evaluations. Its actual finite compact orbit differential
preserves that subspace. Connected-group invariance therefore propagates
zero evaluation through the whole compact orbit. The original left
covariance then proves the scalar identity at every group point.

Smooth local finiteness and compact/Lie differential compatibility are
derived for the existing smooth induced functions. The real Cartan and
positive-root identities construct the normalized parameter character
through the original opposite Harish-Chandra projection, with the
prescribed parameter-plus-half-sum weight on the original real Cartan.

The existing coinduced functions and differentiated action are retained.
Tensor notation is ordinary complexification of the actual real Lie
algebra. Multiplicative A denotes the original additive Cartan coordinates
written multiplicatively. No ambient group action on the compact-finite
space by arbitrary right translation is assumed.

Home node: `unitary_shimura.infinitesimal_character`.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] isCartanSubalgebra_complexifiedLieSubalgebra

set_option backward.isDefEq.respectTransparency false in
/-- A central evaluation propagates along a connected finite-dimensional
orbit for any ring action by complex-linear operators. -/
theorem central_evaluation_zero_on_finite_connected_orbit_of_ringHom
    {EK HK K S A V W : Type*}
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [TopologicalSpace HK] (IK : ModelWithCorners ℝ EK HK) [IK.Boundaryless]
    [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K]
    [T2Space K] [ConnectedSpace K]
    [AddCommGroup S] [Module ℂ S] [Module ℝ S] [IsScalarTower ℝ ℂ S]
    [Ring A]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (hS : Module.Finite ℂ S) (τ : Representation ℂ K S)
    (hτ : IsSmoothFiniteRepresentation (I := IK) hS τ)
    (D : A →+* Module.End ℂ V) (j : S →ₗ[ℂ] V) (F : V →ₗ[ℂ] W)
    (κ : GroupLieAlgebra IK K → A)
    (hcompat : ∀ (X : GroupLieAlgebra IK K) (w : S),
      j (finiteRepresentationDifferential hS τ hτ X w) = D (κ X) (j w))
    (z : A) (hz : ∀ u : A, u * z = z * u) (c : ℂ)
    (hF : ∀ v : V, F (D z v) = c • F v)
    (e : S) (v : V) (he : j e = D z v - c • v) (k : K) :
    F (j (τ k e)) = 0 := by
  let N : Submodule ℂ S := ⨅ u : A, LinearMap.ker (F.comp ((D u).comp j))
  have memN (w : S) : w ∈ N ↔ ∀ u : A, F (D u (j w)) = 0 := by
    simp only [N, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply]
  have hN : ∀ X : GroupLieAlgebra IK K, ∀ w ∈ N,
      finiteRepresentationDifferential hS τ hτ X w ∈ N := by
    intro X w hw
    apply (memN _).mpr
    intro u
    rw [hcompat]
    have hu := (memN w).mp hw (u * κ X)
    simpa only [map_mul, Module.End.mul_apply] using hu
  have heN : e ∈ N := by
    apply (memN _).mpr
    intro u
    have hcomm : D u (D z v) = D z (D u v) := by
      have h := congrArg (fun a : A ↦ D a v) (hz u)
      simpa only [map_mul, Module.End.mul_apply] using h
    rw [he]
    simp only [map_sub, map_smul]
    rw [hcomm, hF, sub_self]
  have hk := submodule_invariant_of_finiteRepresentationDifferential hS τ hτ N hN k e heN
  have h := (memN _).mp hk (1 : A)
  simpa only [map_one, Module.End.one_apply] using h

set_option backward.isDefEq.respectTransparency false in
/-- A central scalar identity under linear evaluation forces zero
evaluation on the complete connected-group orbit of the central error,
using the actual finite-dimensional orbit differential. -/
theorem central_evaluation_zero_on_finite_connected_orbit
    {EK HK K S A V W : Type*}
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [TopologicalSpace HK] (IK : ModelWithCorners ℝ EK HK) [IK.Boundaryless]
    [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K]
    [T2Space K] [ConnectedSpace K]
    [AddCommGroup S] [Module ℂ S] [Module ℝ S] [IsScalarTower ℝ ℂ S]
    [Ring A] [Algebra ℂ A]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (hS : Module.Finite ℂ S) (τ : Representation ℂ K S)
    (hτ : IsSmoothFiniteRepresentation (I := IK) hS τ)
    (D : A →ₐ[ℂ] Module.End ℂ V) (j : S →ₗ[ℂ] V) (F : V →ₗ[ℂ] W)
    (κ : GroupLieAlgebra IK K → A)
    (hcompat : ∀ (X : GroupLieAlgebra IK K) (w : S),
      j (finiteRepresentationDifferential hS τ hτ X w) = D (κ X) (j w))
    (z : Subalgebra.center ℂ A) (c : ℂ)
    (hF : ∀ v : V, F (D (z : A) v) = c • F v)
    (e : S) (v : V) (he : j e = D (z : A) v - c • v) (k : K) :
    F (j (τ k e)) = 0 :=
  central_evaluation_zero_on_finite_connected_orbit_of_ringHom IK hS τ hτ
    D.toRingHom j F κ hcompat z (Subalgebra.mem_center_iff.mp z.property) c hF e v he k

local instance centralPropagationRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance centralPropagationFiniteDimensional
    {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Group G] [TopologicalSpace G] [ChartedSpace H G] :
    FiniteDimensional ℝ (GroupLieAlgebra I G) := by
  change FiniteDimensional ℝ E
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- A fixed central element acts by its scalar at the identity on the
actual smooth compact-finite induced functions.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem centralElement_smoothFiniteCoinduced_eq_scalar_of_identity_evaluation
    {E H G EK HK K B W A : Type*} [Ring A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [TopologicalSpace HK] (IK : ModelWithCorners ℝ EK HK) [IK.Boundaryless]
    [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K]
    [T2Space K] [ConnectedSpace K] [Monoid B]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
    (i : K →* G) (φ : B →* G) (σ : Representation ℂ B W)
    (hi : ContMDiff IK I ∞ i)
    (hBK : ∀ g : G, ∃ (b : B) (k : K), φ b * i k = g) :
    let P := smoothFiniteCoinducedSubrepresentation I i φ σ
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    let d := differentiatedInducedAction (I := I) i φ σ
    ∀ (D : A →+* Module.End ℂ P.toSubmodule)
      (κ : GroupLieAlgebra IK K → A)
      (z : A) (_hz : ∀ u : A, u * z = z * u) (c : ℂ),
      (∀ X, D (κ X) = d ((1 : ℂ) ⊗ₜ[ℝ] mfderiv IK I i 1 X)) →
      (∀ f : P.toSubmodule, (D z f).val.val 1 = c • f.val.val 1) →
      ∀ f : P.toSubmodule, D z f = c • f := by
  dsimp only
  intro D κ z hz c hκ hvalue f
  let P := smoothFiniteCoinducedSubrepresentation I i φ σ
  let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
  let d := differentiatedInducedAction (I := I) i φ σ
  let herror : P.toSubmodule := D z f - c • f
  have hLF : IsSmoothLocallyFinite (I := IK) P.toRepresentation :=
    isSmoothLocallyFinite_smoothFiniteCoinduced I IK i φ σ hi
  obtain ⟨S, heS, hS, hsm⟩ := hLF herror
  let : AddCommGroup S.toSubmodule := Submodule.addCommGroup (R := ℂ) S.toSubmodule
  have hsm : IsSmoothFiniteRepresentation (I := IK) hS S.toRepresentation :=
    smoothFiniteRepresentation_change_realScalars hS S.toRepresentation hsm
  let j : S.toSubmodule →ₗ[ℂ] P.toSubmodule := S.toSubmodule.subtype
  let F : P.toSubmodule →ₗ[ℂ] W := {
    toFun := fun w ↦ w.val.val 1
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  have hcompat (X : GroupLieAlgebra IK K) (w : S.toSubmodule) :
      j (finiteRepresentationDifferential hS S.toRepresentation hsm X w) = D (κ X) (j w) := by
    rw [hκ]
    exact differentiatedInducedAction_eq_finiteOrbitDerivative i φ σ hi S hS hsm w X
  have hK (k : K) : herror.val.val (i k) = 0 := by
    have hk := central_evaluation_zero_on_finite_connected_orbit_of_ringHom IK
      hS S.toRepresentation hsm D j F κ hcompat z hz c hvalue
      (⟨herror, heS⟩ : S.toSubmodule) f rfl k
    change herror.val.val (1 * i k) = 0 at hk
    simpa only [one_mul] using hk
  have hh : herror = 0 := by
    apply Subtype.ext
    apply Subtype.ext
    funext g
    change herror.val.val g = 0
    obtain ⟨b, k, hg⟩ := hBK g
    calc
      herror.val.val g = σ b (herror.val.val (i k)) := by
        rw [← hg]
        exact herror.val.property b (i k)
      _ = 0 := by rw [hK, map_zero]
  exact sub_eq_zero.mp hh

set_option backward.isDefEq.respectTransparency false in
/-- For a connected subgroup and a product decomposition, the character
under evaluation at the identity is the infinitesimal character on all
actual smooth induced functions with finite-dimensional subgroup orbits. -/
theorem hasInfinitesimalCharacter_induced_of_identity_evaluation
    {E H G EK HK K B W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [TopologicalSpace HK] (IK : ModelWithCorners ℝ EK HK) [IK.Boundaryless]
    [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K]
    [T2Space K] [ConnectedSpace K] [Monoid B]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
    (i : K →* G) (φ : B →* G) (σ : Representation ℂ B W)
    (hi : ContMDiff IK I ∞ i)
    (hBK : ∀ g : G, ∃ (b : B) (k : K), φ b * i k = g) :
    let P := smoothFiniteCoinducedSubrepresentation I i φ σ
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    let d := differentiatedInducedAction (I := I) i φ σ
    ∀ χ : Subalgebra.center ℂ
        (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) →ₐ[ℂ] ℂ,
      (∀ (z : Subalgebra.center ℂ
          (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)))
        (f : P.toSubmodule),
        (UniversalEnvelopingAlgebra.lift ℂ d z f).val.val 1 = χ z • f.val.val 1) →
      HasInfinitesimalCharacter d χ := by
  dsimp only
  intro χ hχ z
  let P := smoothFiniteCoinducedSubrepresentation I i φ σ
  let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
  let d := differentiatedInducedAction (I := I) i φ σ
  let A := UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)
  let D : A →ₐ[ℂ] Module.End ℂ P.toSubmodule := UniversalEnvelopingAlgebra.lift ℂ d
  let κ (X : GroupLieAlgebra IK K) : A :=
    UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] mfderiv IK I i 1 X)
  exact centralElement_smoothFiniteCoinduced_eq_scalar_of_identity_evaluation
    I IK i φ σ hi hBK D.toRingHom κ z (Subalgebra.mem_center_iff.mp z.property) (χ z)
    (fun X ↦ UniversalEnvelopingAlgebra.lift_ι_apply ℂ d _) (hχ z)

set_option backward.isDefEq.respectTransparency false in
/-- The original real Cartan and positive-root evaluation identities
construct the normalized parameter character through the ordinary
opposite projection and prove scalar action on every actual induced function. -/
theorem exists_normalizedPrincipalSeries_infinitesimal_character_of_real_identities
    {E H G EK HK A M W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G] [T2Space G]
    [LieAlgebra.IsKilling ℝ (GroupLieAlgebra I G)]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [TopologicalSpace HK] [AddCommGroup A] [Module ℝ A] [Group M]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
    (B K : Subgroup G) (IK : ModelWithCorners ℝ EK HK) [IK.Boundaryless]
    [ChartedSpace HK K] [LieGroup IK ∞ K] [ConnectedSpace K]
    (hi : ContMDiff IK I ∞ (K.subtype : K → G))
    (hBK : ∀ g : G, ∃ (b : B) (k : K), (b : G) * (k : G) = g)
    (a : LieSubalgebra ℝ (GroupLieAlgebra I G)) [a.IsCartanSubalgebra]
    [LieModule.IsTriangularizable ℝ a (GroupLieAlgebra I G)]
    (Hreal : a) (HC : complexifiedLieSubalgebra a)
    (hHC : (HC : ℂ ⊗[ℝ] GroupLieAlgebra I G) =
      (1 : ℂ) ⊗ₜ[ℝ] (Hreal : GroupLieAlgebra I G))
    (hreg : ∀ α : a.root, α.1 Hreal ≠ 0) (eA : a ≃ₗ[ℝ] A)
    (m : B →* M) (logA : B →* Multiplicative A) (δ : Representation ℂ M W)
    (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) :
    let P := normalizedPrincipalSeries I B K m logA δ roots ν
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    let d := normalizedPrincipalSeriesLieAction I B K m logA δ roots ν
    let ρ := (1 / 2 : ℝ) •
      (LinearMap.comp (Algebra.linearMap ℝ ℂ) (∑ α ∈ roots, α))
    (∀ (X : a) (f : P.toSubmodule),
      (d ((1 : ℂ) ⊗ₜ[ℝ] (X : GroupLieAlgebra I G)) f).val.val 1 =
        (ν + ρ) (eA X) • f.val.val 1) →
    (∀ X : GroupLieAlgebra I G,
      X ∈ (⨆ α : {α : a.root // 0 < α.1 Hreal},
        (LieAlgebra.rootSpace a (α.1.1 : a → ℝ)).toSubmodule) →
      ∀ f : P.toSubmodule, (d ((1 : ℂ) ⊗ₜ[ℝ] X) f).val.val 1 = 0) →
    let h := complexifiedLieSubalgebra a
    let U := UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)
    let inclusion := UniversalEnvelopingAlgebra.lift ℂ
      ((UniversalEnvelopingAlgebra.ι ℂ).comp h.incl)
    let positiveLeft := Submodule.span ℂ {u : U |
      ∃ (X : positiveRootSubalgebra h HC) (v : U),
        u = UniversalEnvelopingAlgebra.ι ℂ
          (X : ℂ ⊗[ℝ] GroupLieAlgebra I G) * v}
    ∃ («λ» : h →ₗ⁅ℂ⁆ ℂ) (p : Subalgebra.center ℂ U →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ h),
      (∀ (X : a) (Z : h),
        (Z : ℂ ⊗[ℝ] GroupLieAlgebra I G) = (1 : ℂ) ⊗ₜ[ℝ] (X : GroupLieAlgebra I G) →
          «λ» Z = (ν + ρ) (eA X)) ∧
      (∀ z : Subalgebra.center ℂ U, (z : U) - inclusion (p z) ∈ positiveLeft) ∧
      ∃ χ : Subalgebra.center ℂ U →ₐ[ℂ] ℂ,
        χ = (UniversalEnvelopingAlgebra.lift ℂ «λ»).comp p ∧
        HasInfinitesimalCharacter d χ := by
  dsimp only
  intro hCartan hpositive
  let P := normalizedPrincipalSeries I B K m logA δ roots ν
  let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
  let d := normalizedPrincipalSeriesLieAction I B K m logA δ roots ν
  let ρ := (1 / 2 : ℝ) •
    (LinearMap.comp (Algebra.linearMap ℝ ℂ) (∑ α ∈ roots, α))
  let F : P.toSubmodule →ₗ[ℂ] W := {
    toFun := fun f ↦ f.val.val 1
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  obtain ⟨«λ», p, hvalue, hcong, χ, hχ, heval⟩ :=
    exists_parameter_character_of_real_positive_evaluation a Hreal HC hHC hreg
      ((ν + ρ).comp eA.toLinearMap) d F hCartan hpositive
  refine ⟨«λ», p, hvalue, hcong, χ, hχ, ?_⟩
  exact hasInfinitesimalCharacter_induced_of_identity_evaluation I IK
    K.subtype B.subtype (normalizedInducingRepresentation m logA δ roots ν) hi hBK χ heval

end Langlands.RealCoveringGroups
