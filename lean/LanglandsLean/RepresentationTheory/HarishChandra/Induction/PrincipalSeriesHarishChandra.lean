import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactRealForm
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.HarishChandraSubquotients
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.ChosenDistinguishedConstituent
import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.UnitarySubquotients
import LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.HarishChandraCenter
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.NormalizedPrincipalSeries
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.JointRepresentationClasses

/-! # The Harish-Chandra action on the principal series and its simple subquotients -/

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

/-- The chosen ordinary quotient with its inherited compact and Lie actions.

Blueprint: harish_chandra.induced_actions, unitary_shimura.distinguished_factor
-/
def distinguishedJointRepresentation
    {K g U : Type*} {V : Type u} [Group K] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    {μ : Representation ℂ K U} {ρ : Representation ℂ K V}
    {d : g →ₗ⁅ℂ⁆ Module.End ℂ V} (hJ : HasDistinguishedJointTypeSubquotient μ ρ d) :
    JointRepresentation.{u} K g :=
  let J := distinguishedJointConstituent hJ
  ⟨ModuleCat.of ℂ J, algebraActionRepresentation (jointActionCompactHom ρ d) J,
    jointActionModuleLieHom ρ d J⟩

section PrincipalSeries

variable {A M : Type*} [AddCommGroup A] [Module ℝ A] [Group M]
variable {E H G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (IG : ModelWithCorners ℝ E H)
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup IG ∞ G]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
  [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]

variable [CompleteSpace E] [FiniteDimensional ℝ E]

set_option quotPrecheck false

variable {EK HK S Q : Type*}
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  [CompleteSpace EK] [FiniteDimensional ℝ EK]
  (B K : Subgroup G) (IK : ModelWithCorners ℝ EK HK) [ChartedSpace HK K]
  [LieGroup IK ∞ K] [T2Space K] [CompactSpace K]
  (m : B →* M) (logA : B →* Multiplicative A) (δ : Representation ℂ M W)
  (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)

local notation "P₀" => normalizedPrincipalSeries IG B K m logA δ positiveRoots ν
local notation "d₀" => normalizedPrincipalSeriesLieAction IG B K m logA δ positiveRoots ν
local notation "J₀" => jointActionAlgebra (P₀).toRepresentation d₀
local notation "κ₀" => jointActionCompactHom (P₀).toRepresentation d₀

attribute [local instance] normalizedPrincipalSeriesAddCommGroup

variable (D : ComplexifiedPair (IG := IG) (IC := IK) K.subtype)

set_option backward.isDefEq.respectTransparency false in
/-- The rational group action on the normalized principal series is uniquely
determined by compact translation. Its differential agrees with the Lie
action obtained by differentiation of the induced representation.

Blueprint: unitary_shimura.normalized_principal_series
-/
theorem normalizedPrincipalSeries_gk :
    ∃! π : Representation ℂ D.K (P₀).toSubmodule,
      IsGKModule D.pair π d₀ ∧ π.comp D.r = (P₀).toRepresentation := by
  let σ := normalizedInducingRepresentation m logA δ positiveRoots ν
  refine D.existsUnique_action (V := (P₀).toSubmodule) (σ := d₀)
    (isSmoothLocallyFinite_smoothFiniteCoinduced IG IK K.subtype B.subtype σ D.smooth_map) ?_ ?_
  · exact differentiatedInducedAction_covariant K.subtype B.subtype σ
  · exact differentiatedInducedAction_eq_finiteOrbitDerivative K.subtype B.subtype σ D.smooth_map

set_option backward.isDefEq.respectTransparency false in
/-- For the normalized principal series, finite generation over the
enveloping algebra is the remaining Harish-Chandra condition.

Blueprint: unitary_shimura.normalized_principal_series
-/
theorem isHarishChandraModule_normalizedPrincipalSeries_iff
    (hBK : ∀ g : G, ∃ (b : B) (k : K), (b : G) * (k : G) = g) :
    (∃! π : Representation ℂ D.K (P₀).toSubmodule,
      IsHarishChandraModule D.pair π d₀ ∧ π.comp D.r = (P₀).toRepresentation) ↔
        IsFinitelyGeneratedLieAction d₀ := by
  constructor
  · rintro ⟨π, ⟨h, _⟩, _⟩
    exact h.2.2
  · intro hg
    obtain ⟨π, ⟨hπ, he⟩, hu⟩ := normalizedPrincipalSeries_gk IG B K IK m logA δ positiveRoots ν D
    refine ⟨π, ⟨⟨hπ, (D.compact.admissible_iff hπ.1).mp ?_, hg⟩, he⟩,
      fun τ hτ ↦ hu τ ⟨hτ.1.1, hτ.2⟩⟩
    rw [he]
    exact isAdmissible_normalizedPrincipalSeries IG B K IK m logA δ positiveRoots ν hBK

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Every simple subquotient has a unique rational Harish-Chandra action
on the quotient space. The ambient module need not be finitely generated.

Blueprint: unitary_shimura.normalized_principal_series
-/
theorem normalizedPrincipalSeries_simpleSubquotient_isHarishChandraModule
    (hBK : ∀ g : G, ∃ (b : B) (k : K), (b : G) * (k : G) = g)
    [AddCommGroup S] [Module ℂ S]
    [AddCommGroup Q] [Module ℂ Q]
    [Module J₀ S] [IsScalarTower ℂ J₀ S] [Module J₀ Q] [IsScalarTower ℂ J₀ Q]
    [IsSimpleModule J₀ Q]
    (j : S →ₗ[J₀] (P₀).toSubmodule) (hj : Function.Injective j)
    (q : S →ₗ[J₀] Q) (hq : Function.Surjective q) :
    ∃! π : Representation ℂ D.K Q,
      IsHarishChandraModule D.pair π (jointActionModuleLieHom (P₀).toRepresentation d₀ Q) ∧
        π.comp D.r = algebraActionRepresentation (A := J₀) κ₀ Q := by
  obtain ⟨π, ⟨hπ, he⟩, _⟩ := normalizedPrincipalSeries_gk IG B K IK m logA δ positiveRoots ν D
  refine hπ.simple_subquotient D.compact.dense he ?_ j hj q hq
  apply (D.compact.admissible_iff hπ.1).mp
  rw [he]
  exact isAdmissible_normalizedPrincipalSeries IG B K IK m logA δ positiveRoots ν hBK

end PrincipalSeries

end Langlands.RealCoveringGroups
