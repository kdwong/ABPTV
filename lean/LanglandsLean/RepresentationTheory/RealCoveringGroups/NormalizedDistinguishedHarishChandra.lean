import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRealForm
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraSubquotients
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ChosenDistinguishedConstituent
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedConstituentActions
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraCenter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GenuinePrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.JointRepresentationClasses

/-! # The distinguished constituent with its infinitesimal character -/

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

/-- The chosen ordinary quotient with its inherited compact and Lie actions.

Blueprint: unitary_shimura.distinguished_factor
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


/-- On the distinguished quotient the simple action is genuine and retains
the given compact type and every infinitesimal character of the inducing
module. For each algebraic pair with the specified compact form, the action
extends uniquely to a Harish-Chandra module.

Blueprint: unitary_shimura.distinguished_factor
-/
def IsGenuineHarishChandraJointConstituent
    {G E EG EK U : Type*} {V : Type u} [Group G] [Group E] [TopologicalSpace E] [T2Space E]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
    [ChartedSpace EG E] [LieGroup 𝓘(ℝ, EG) ∞ E]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) (K : Subgroup G)
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [CompleteSpace EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK (C.preimage K)] [LieGroup 𝓘(ℝ, EK) ∞ (C.preimage K)] [CompactSpace (C.preimage K)]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    {μ : Representation ℂ (C.preimage K) U} {ρ : Representation ℂ (C.preimage K) V}
    {d : (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, EG) E) →ₗ⁅ℂ⁆ Module.End ℂ V}
    (hJ : HasDistinguishedJointTypeSubquotient μ ρ d)
    : Prop :=
  let X := distinguishedJointRepresentation (V := V) hJ
  IsSimpleModule (jointActionAlgebra X.compactAction X.lieAction) X.V ∧
  (preimageCover C K).IsGenuine X.compactAction ∧
  (∃ f : μ.IntertwiningMap X.compactAction, f ≠ 0) ∧
  (∀ χ, HasInfinitesimalCharacter d χ → HasInfinitesimalCharacter X.lieAction χ) ∧
  ∀ D : ComplexifiedPair (IG := 𝓘(ℝ, EG)) (IC := 𝓘(ℝ, EK)) (C.preimage K).subtype,
    ∃! π : Representation ℂ D.K X.V,
      IsHarishChandraModule D.pair π X.lieAction ∧ π.comp D.r = X.compactAction

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2900000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The chosen distinguished quotient is a genuine irreducible
Harish-Chandra module with the ambient infinitesimal character and
contains the prescribed compact type.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem normalized_distinguished_harishChandra_at_infinitesimalCharacter
    {G E EG EK A W : Type*} [Group G] [Group E] [TopologicalSpace E] [T2Space E]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
    [ChartedSpace EG E] [LieGroup 𝓘(ℝ, EG) ∞ E] [IsTopologicalGroup E]
    [AddCommGroup A] [Module ℝ A]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) (B K M : Subgroup G)
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [CompleteSpace EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK (C.preimage K)] [LieGroup 𝓘(ℝ, EK) ∞ (C.preimage K)]
    [CompactSpace (C.preimage K)]
    (m : C.preimage B →* C.preimage M) (logA : C.preimage B →* Multiplicative A)
    (δ : Representation ℂ (C.preimage M) W) (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)
    (hBK : ∀ x : E, ∃ (b : C.preimage B) (k : C.preimage K), (b : E) * (k : E) = x)
    (μ : Representation ℂ (C.preimage K) W) :
    let P := normalizedPrincipalSeries 𝓘(ℝ, EG) (C.preimage B) (C.preimage K) m logA δ roots ν
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    let ρ := P.toRepresentation
    let d := normalizedPrincipalSeriesLieAction 𝓘(ℝ, EG) (C.preimage B) (C.preimage K) m logA δ roots ν
    (preimageCover C K).IsGenuine ρ →
    ∀ hJ : HasDistinguishedJointTypeSubquotient (W := P.toSubmodule) μ ρ d,
      IsGenuineHarishChandraJointConstituent (EK := EK) (V := P.toSubmodule) C K hJ := by
  intro P instP ρ d hPg hJ
  let V := ↥P.toSubmodule
  let R : Subalgebra ℂ (Module.End ℂ V) := jointActionAlgebra ρ d
  let : Module R V := Subalgebra.moduleLeft R
  let : IsScalarTower ℂ R V := ⟨fun _ _ _ ↦ rfl⟩
  let κ : (C.preimage K) →* R := jointActionCompactHom ρ d
  let h : HasDistinguishedTypeSubquotient (A := R) (V := V) κ μ := hJ
  let U := h.numerator
  let : AddCommGroup U := @Submodule.addCommGroup R V inferInstance instP (Subalgebra.moduleLeft R) U
  let J := h.constituent
  let π : Representation ℂ (C.preimage K) J := algebraActionRepresentation (A := R) κ J
  let hs : IsSimpleModule R J := h.constituent_isSimple
  have hg : (preimageCover C K).IsGenuine (algebraActionRepresentation (A := R) κ V) := by
    rw [algebraActionRepresentation_jointActionCompactHom]
    exact hPg
  unfold IsGenuineHarishChandraJointConstituent
  dsimp only [distinguishedJointRepresentation]
  refine ⟨isSimpleModule_induced_jointActionAlgebra ρ d hs,
    isGenuine_algebraAction_subquotient (A := R) (V := V) C K κ hg U h.denominator,
    ?_, fun _ hχ ↦ hχ.of_jointActionModule ρ J, ?_⟩
  · by_contra! hz
    let : Subsingleton (μ.IntertwiningMap π) := ⟨fun f g ↦ (hz f).trans (hz g).symm⟩
    have hm := h.constituent_multiplicity
    change Module.finrank ℂ (μ.IntertwiningMap π) = 1 at hm
    rw [Module.finrank_zero_of_subsingleton] at hm
    exact Nat.zero_ne_one hm
  · intro D
    exact normalizedPrincipalSeries_simpleSubquotient_isHarishChandraModule (S := U) (Q := J)
      𝓘(ℝ, EG) (C.preimage B) (C.preimage K) 𝓘(ℝ, EK)
      m logA δ roots ν D hBK U.subtype Subtype.val_injective h.denominator.mkQ h.denominator.mkQ_surjective

end Langlands.RealCoveringGroups
