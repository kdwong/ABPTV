import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCoinductionExactness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedInducedConstituent
import LanglandsLean.RepresentationTheory.RealCoveringGroups.JointSubquotientRecognition

/-! # Recognition of an irreducible induced distinguished subquotient -/

noncomputable section

open Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance compactSubquotientModuleReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

local instance compactSubquotientScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

variable {C K EC HC EK HK V S Q U W g : Type*}
  [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [T2Space C] [CompactSpace C]
  [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
  {IC : ModelWithCorners ℝ EC HC} [ChartedSpace HC C]
  [Group K] [TopologicalSpace K] [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} [ChartedSpace HK K]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup S] [Module ℂ S]
  [AddCommGroup Q] [Module ℂ Q] [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
  [LieRing g] [LieAlgebra ℂ g]
  (i : C →* K)
  {ρ : Representation ℂ C V} {η : Representation ℂ C S} {π : Representation ℂ C Q}

set_option quotPrecheck false
local notation "W₀" => Subrepresentation.toSubmodule (smoothLocallyFinitePart IK (coind i ρ))
local notation "W₁" => Subrepresentation.toSubmodule (smoothLocallyFinitePart IK (coind i η))
local notation "W₂" => Subrepresentation.toSubmodule (smoothLocallyFinitePart IK (coind i π))
local notation "ρ₀" => Subrepresentation.toRepresentation (smoothLocallyFinitePart IK (coind i ρ))
local notation "ρ₁" => Subrepresentation.toRepresentation (smoothLocallyFinitePart IK (coind i η))
local notation "ρ₂" => Subrepresentation.toRepresentation (smoothLocallyFinitePart IK (coind i π))
local notation "J" f => smoothLocallyFinitePartMap IK (coindMap i f)

local instance : AddCommGroup W₀ :=
  Submodule.addCommGroup (R := ℂ) (M := coindV i ρ) W₀

local instance : AddCommGroup W₁ :=
  Submodule.addCommGroup (R := ℂ) (M := coindV i η) W₁

local instance : AddCommGroup W₂ :=
  Submodule.addCommGroup (R := ℂ) (M := coindV i π) W₂

variable (dV : g →ₗ⁅ℂ⁆ Module.End ℂ (smoothLocallyFinitePart IK (coind i ρ)).toSubmodule)
  (dS : g →ₗ⁅ℂ⁆ Module.End ℂ (smoothLocallyFinitePart IK (coind i η)).toSubmodule)
  (dQ : g →ₗ⁅ℂ⁆ Module.End ℂ (smoothLocallyFinitePart IK (coind i π)).toSubmodule)
  (ρG : Representation ℂ K W) (dG : g →ₗ⁅ℂ⁆ Module.End ℂ W)

local notation "A" => jointActionAlgebra ρG dG
local notation "κ" => jointActionCompactHom ρG dG

local instance compactSubquotientSubmoduleAddCommGroup (P : Submodule A W) : AddCommGroup P :=
  Submodule.addCommGroup (R := A) (M := W) P

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- If the induced maps for a pair of Levi subquotient maps are Lie
intertwiners, the jointly irreducible induced quotient is the distinguished
constituent whenever the inducing coefficient contains the restricted
distinguished compact type.

Blueprint: unitary_shimura.compact_coinduction_exactness
-/
theorem exists_equiv_distinguished_compactInduced_of_jointMaps
    (hi : ContMDiff IC IK ∞ i) (hη : IsSmoothLocallyFinite (I := IC) η)
    (j : η.IntertwiningMap ρ) (hj : Function.Injective j)
    (q : η.IntertwiningMap π) (hq : Function.Surjective q)
    (hjLie : ∀ X v, (J j) (dS X v) = dV X ((J j) v))
    (hqLie : ∀ X v, (J q) (dS X v) = dQ X ((J q) v))
    (eV : IntertwiningMap ρ₀ ρG) (heVi : Function.Injective eV)
    (heV : ∀ X v, eV (dV X v) = dG X (eV v))
    (hQ : IsSimpleModule (jointActionAlgebra ρ₂ dQ) W₂)
    (μ : Representation ℂ K U) (hU : Module.Finite ℂ U)
    (hμ : IsSmoothFiniteRepresentation (I := IK) hU μ)
    (f : IntertwiningMap (μ.comp i) π) (hf : f ≠ 0)
    (hD : HasDistinguishedJointTypeSubquotient μ ρG dG)
    (P : Submodule A W) (N : Submodule A P) (hP : IsSimpleModule A (P ⧸ N))
    (a : μ.IntertwiningMap (algebraActionRepresentation κ (P ⧸ N))) (ha : a ≠ 0) :
    ∃ e : Representation.Equiv (algebraActionRepresentation κ (P ⧸ N)) ρ₂,
      ∀ X v, e (jointActionModuleLieHom ρG dG (P ⧸ N) X v) = dQ X (e v) := by
  have hj' : Function.Injective (J j) := by
    intro v w h
    apply Subtype.ext
    apply Subtype.ext
    funext k
    exact hj (congrArg (fun z : W₀ ↦ z.val.val k) h)
  have hq' : Function.Surjective (J q) :=
    smoothLocallyFinitePartMap_coind_surjective i hi hη q hq
  let jG := eV.comp (J j)
  have hjG (X : g) (v : W₁) : jG (dS X v) = dG X (jG v) := by
    change eV ((J j) (dS X v)) = dG X (eV ((J j) v))
    rw [hjLie, heV]
  obtain ⟨P', N', e, hP', he⟩ :=
    exists_jointAction_simpleSubquotient_of_intertwiners ρG dG ρ₁ dS ρ₂ dQ
      hQ jG (heVi.comp hj') hjG (J q) hq' hqLie
  let eF := smoothCompactCoinducedIntertwiningEquiv (I := IK) i μ π hU hμ
  let b := eF.symm f
  have hb : b ≠ 0 := by
    intro h
    apply hf
    simpa only [b, LinearEquiv.apply_symm_apply, map_zero] using congrArg eF h
  let b' := e.symm.toIntertwiningMap.comp b
  have hb' : b' ≠ 0 := by
    intro h
    apply hb
    apply DFunLike.ext
    intro u
    change b u = (0 : W₂)
    have hu := congrArg e (DFunLike.congr_fun h u)
    change e (e.symm (b u)) = e 0 at hu
    simpa only [e.apply_symm_apply, map_zero] using hu
  rcases hD with ⟨_, _, _, _, huniq⟩
  obtain ⟨e₁⟩ := huniq P N hP a ha
  obtain ⟨e₂⟩ := huniq P' N' hP' b' hb'
  let c := e₁.symm.trans e₂
  let cK : Representation.Equiv (algebraActionRepresentation κ (P ⧸ N))
      (algebraActionRepresentation κ (P' ⧸ N')) :=
    Representation.Equiv.mk (c.restrictScalars ℂ)
      (fun k ↦ LinearMap.ext (fun v ↦ c.map_smul (κ k) v))
  refine ⟨cK.trans e, ?_⟩
  intro X v
  let x : A := ⟨dG X, Algebra.subset_adjoin (Or.inr ⟨X, rfl⟩)⟩
  change e (c (x • v)) = dQ X (e (c v))
  rw [c.map_smul]
  exact he X (c v)

end Langlands.RealCoveringGroups
