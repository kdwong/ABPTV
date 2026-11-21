import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactInductionNaturality

/-! # Pointwise formulas for differentiated compact parabolic induction -/

noncomputable section

open Representation
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

local instance parabolicMapModuleReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

local instance parabolicMapScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

variable {C K E H A B V W : Type*} [Group C] [Group K] [TopologicalSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H K]
  [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (i : C →* K) {ρ : Representation ℂ C V} {τ : Representation ℂ C W}

local notation "F" r => smoothLocallyFinitePart I (coind i r)
local notation "J" f => smoothLocallyFinitePartMap I (coindMap i f)
local notation "𝔨" => GroupLieAlgebra I K

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The pointwise map on the compact realization intertwines the ambient
differentiated actions when the coefficient map intertwines the inducing
differentials.

Blueprint: unitary_shimura.parabolic_compact_differential
-/
theorem parabolicCompactInduction_coindMap_intertwines
    (α : Representation ℂ K (ℂ ⊗[ℝ] A)) (a : B →ₗ[ℝ] A) (b : 𝔨 →ₗ[ℝ] A)
    (hs : Function.Surjective (a.coprod b))
    (dρ : (ℂ ⊗[ℝ] B) →ₗ[ℂ] Module.End ℂ V) (dτ : (ℂ ⊗[ℝ] B) →ₗ[ℂ] Module.End ℂ W)
    (Tρ : (ℂ ⊗[ℝ] A) →ₗ[ℂ] Module.End ℂ (F ρ).toSubmodule)
    (Tτ : (ℂ ⊗[ℝ] A) →ₗ[ℂ] Module.End ℂ (F τ).toSubmodule)
    (hρCov : ∀ k X v, (F ρ).toRepresentation k (Tρ X v) =
      Tρ (α k X) ((F ρ).toRepresentation k v))
    (hτCov : ∀ k X w, (F τ).toRepresentation k (Tτ X w) =
      Tτ (α k X) ((F τ).toRepresentation k w))
    (hρK : ∀ Z, Tρ (1 ⊗ₜ[ℝ] b Z) =
      smoothLocallyFiniteDifferential (isSmoothLocallyFinite_smoothLocallyFinitePart (I := I)
        (coind i ρ)) Z)
    (hτK : ∀ Z, Tτ (1 ⊗ₜ[ℝ] b Z) =
      smoothLocallyFiniteDifferential (isSmoothLocallyFinite_smoothLocallyFinitePart (I := I)
        (coind i τ)) Z)
    (hρP : ∀ Y v, (Tρ (1 ⊗ₜ[ℝ] a Y) v).val.val 1 = dρ (1 ⊗ₜ[ℝ] Y) (v.val.val 1))
    (hτP : ∀ Y w, (Tτ (1 ⊗ₜ[ℝ] a Y) w).val.val 1 = dτ (1 ⊗ₜ[ℝ] Y) (w.val.val 1))
    (q : ρ.IntertwiningMap τ)
    (hq : ∀ Y v, q (dρ (1 ⊗ₜ[ℝ] Y) v) = dτ (1 ⊗ₜ[ℝ] Y) (q v)) :
    ∀ X v, (J q) (Tρ X v) = Tτ X ((J q) v) :=
  parabolicCompactInduction_intertwines_of_evaluation i i α a b hs
    dρ dτ Tρ Tτ hρCov hτCov hρK hτK hρP hτP (J q) q.toLinearMap (fun _ ↦ rfl) hq

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- At each compact point, the adjoint translate of an ambient tangent
direction splits the evaluated operator into its normalized inducing
part and the compact orbit differential.

Blueprint: unitary_shimura.parabolic_compact_differential
-/
theorem parabolicCompactInduction_eval_of_tangent_sum
    (α : Representation ℂ K (ℂ ⊗[ℝ] A)) (a : B →ₗ[ℝ] A) (b : 𝔨 →ₗ[ℝ] A)
    (dρ : (ℂ ⊗[ℝ] B) →ₗ[ℂ] Module.End ℂ V)
    (Tρ : (ℂ ⊗[ℝ] A) →ₗ[ℂ] Module.End ℂ (F ρ).toSubmodule)
    (hCov : ∀ k X v, (F ρ).toRepresentation k (Tρ X v) =
      Tρ (α k X) ((F ρ).toRepresentation k v))
    (hK : ∀ Z, Tρ (1 ⊗ₜ[ℝ] b Z) =
      smoothLocallyFiniteDifferential (isSmoothLocallyFinite_smoothLocallyFinitePart (I := I)
        (coind i ρ)) Z)
    (hP : ∀ Y v, (Tρ (1 ⊗ₜ[ℝ] a Y) v).val.val 1 = dρ (1 ⊗ₜ[ℝ] Y) (v.val.val 1))
    (k : K) (X : A) (Y : B) (Z : 𝔨)
    (hX : α k (1 ⊗ₜ[ℝ] X) = (1 ⊗ₜ[ℝ] a Y) + (1 ⊗ₜ[ℝ] b Z))
    (v : (F ρ).toSubmodule) :
    (Tρ (1 ⊗ₜ[ℝ] X) v).val.val k =
      dρ (1 ⊗ₜ[ℝ] Y) (v.val.val k) +
        (smoothLocallyFiniteDifferential (isSmoothLocallyFinite_smoothLocallyFinitePart (I := I)
          (coind i ρ)) Z ((F ρ).toRepresentation k v)).val.val 1 := by
  let π := (F ρ).toRepresentation
  have he (w : (F ρ).toSubmodule) : (π k w).val.val 1 = w.val.val k := by
    change w.val.val (1 * k) = w.val.val k
    rw [one_mul]
  calc
    _ = (π k (Tρ (1 ⊗ₜ[ℝ] X) v)).val.val 1 := (he _).symm
    _ = (Tρ (α k (1 ⊗ₜ[ℝ] X)) (π k v)).val.val 1 :=
      congrArg (fun w : (F ρ).toSubmodule ↦ w.val.val 1) (hCov k (1 ⊗ₜ[ℝ] X) v)
    _ = _ := by
      rw [hX, map_add, LinearMap.add_apply]
      change (Tρ (1 ⊗ₜ[ℝ] a Y) (π k v)).val.val 1 +
        (Tρ (1 ⊗ₜ[ℝ] b Z) (π k v)).val.val 1 = _
      rw [hP, hK, he]

end Langlands.RealCoveringGroups
