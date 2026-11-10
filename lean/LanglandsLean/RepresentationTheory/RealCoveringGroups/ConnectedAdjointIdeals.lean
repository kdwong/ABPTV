import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupAdjointCubic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponentialLocal
import LieGroups.ConnectedGeneration
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# The original ideals and connected adjoint actions

Home node: unitary_shimura.connected_adjoint_ideals.
The target Lie algebra and the original homomorphism are unchanged.
No connected group for an individual simple ideal is introduced.
Draft: verification is deferred until all remaining proofs are written.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule
open scoped ContDiff Manifold Pointwise

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

section ExponentialConjugation

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

set_option backward.isDefEq.respectTransparency false in
/-- A commutator-stable subspace in a finite-dimensional normed algebra
is preserved by conjugation by the corresponding original exponential.

Blueprint: unitary_shimura.connected_adjoint_ideals
-/
theorem exp_conj_mem_of_lie_invariant_submodule [FiniteDimensional ℝ A]
    (P : Submodule ℝ A) (Y : A)
    (hP : ∀ X ∈ P, Y * X - X * Y ∈ P) (X : A) (hX : X ∈ P) (t : ℝ) :
    NormedSpace.exp (t • Y) * X * NormedSpace.exp ((-t) • Y) ∈ P := by
  let : IsTopologicalRing (A →L[ℝ] A) :=
    NonUnitalSeminormedRing.toIsTopologicalRing (α := A →L[ℝ] A)
  let T : A →L[ℝ] A :=
    (LinearMap.mulLeft ℝ Y - LinearMap.mulRight ℝ Y).toContinuousLinearMap
  let F (s : ℝ) := NormedSpace.exp (s • T) X
  have hF (s : ℝ) : HasDerivAt F (Y * F s - F s * Y) s := by
    have hd := (hasDerivAt_exp_smul_const' T s).clm_apply (hasDerivAt_const s X)
    simpa only [F, mul_apply_eq_comp, map_zero, add_zero, T,
      LinearMap.coe_toContinuousLinearMap', LinearMap.sub_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply] using hd
  have h0 : F 0 = X := by
    change (NormedSpace.exp ((0 : ℝ) • T)) X = X
    rw [zero_smul ℝ T, NormedSpace.exp_zero]
    rfl
  rw [← h0, ← eq_exp_conj_of_hasDerivAt_lie Y F hF t]
  have hp (n : ℕ) : ((t • T) ^ n) X ∈ P := by
    induction n with
    | zero => simpa using hX
    | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp]
        change t • (Y * (((t • T) ^ n) X) - (((t • T) ^ n) X) * Y) ∈ P
        exact P.smul_mem t (hP _ ih)
  let eval : (A →L[ℝ] A) →L[ℝ] A := ContinuousLinearMap.apply ℝ A X
  change eval (NormedSpace.exp (t • T)) ∈ P
  rw [NormedSpace.exp_eq_tsum ℝ,
    eval.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℝ) (t • T))]
  apply tsum_mem P.closed_of_finiteDimensional
  intro n
  rw [map_smul]
  change ((n.factorial : ℝ)⁻¹) • (((t • T) ^ n) X) ∈ P
  exact P.smul_mem ((n.factorial : ℝ)⁻¹) (hp n)

end ExponentialConjugation

local instance connectedAdjointIdealsRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {E HG G A : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ E HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] [T2Space G]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]

local instance connectedAdjointIdealsTangentFinite :
    FiniteDimensional ℝ (GroupLieAlgebra IG G) := by
  change FiniteDimensional ℝ E
  infer_instance

/-- The actual adjoint action of an original exponential preserves every
original Lie ideal. A faithful smooth realization is required only of G.

Blueprint: unitary_shimura.connected_adjoint_ideals
-/
theorem lieAdjoint_lieGroupExp_mem_ideal
    (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
    (I : LieIdeal ℝ (GroupLieAlgebra IG G))
    (Z X : GroupLieAlgebra IG G) (hX : X ∈ I) (t : ℝ) :
    LieGroups.lieAdjoint (I := IG) (lieGroupExp (I := IG) (t • Z)) X ∈ I := by
  let d := (LieGroups.unitsLieAlgebraEquiv (A := A)).toLieHom.comp
    (LieGroups.homLieHom ρ hρ)
  let : Finite ρ.ker := by
    rw [ρ.ker_eq_bot_iff.mpr hρi]
    infer_instance
  have hd : Function.Injective d := (LieGroups.unitsLieAlgebraEquiv (A := A)).injective.comp
    (injective_mfderiv_of_finite_ker (I := IG) (J := 𝓘(ℝ, A)) ρ hρ)
  let P := I.toSubmodule.map d.toLinearMap
  have hP (Y : A) (hY : Y ∈ P) : d Z * Y - Y * d Z ∈ P := by
    obtain ⟨W, hW, rfl⟩ := hY
    refine ⟨⁅Z, W⁆, I.lie_mem hW, ?_⟩
    exact d.map_lie Z W
  have hExp := exp_conj_mem_of_lie_invariant_submodule P (d Z) hP
    (d X) (show d X ∈ P from ⟨X, hX, rfl⟩) t
  have he := (lieAdjoint_lieGroupExp_smul_eq_iff ρ hρ hρi Z X
    (LieGroups.lieAdjoint (I := IG) (lieGroupExp (I := IG) (t • Z)) X) t).mp rfl
  rw [he] at hExp
  obtain ⟨Y, hY, hEq⟩ := hExp
  exact hd hEq ▸ hY

/-- The original adjoint action of the image of a connected Lie group
preserves every ideal of the target Lie algebra.

Blueprint: unitary_shimura.connected_adjoint_ideals
-/
theorem lieAdjoint_map_ideal_eq_of_connected
    {EH HH H : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
    [FiniteDimensional ℝ EH] [TopologicalSpace HH]
    {IH : ModelWithCorners ℝ EH HH} [IH.Boundaryless]
    [Group H] [TopologicalSpace H] [ChartedSpace HH H] [LieGroup IH ∞ H]
    [T2Space H] [ConnectedSpace H]
    (p : H →* G) (hp : ContMDiff IH IG ∞ p)
    (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
    (I : LieIdeal ℝ (GroupLieAlgebra IG G)) (h : H) :
    I.toSubmodule.map (LieGroups.lieAdjointEquiv (I := IG) (p h)).toLinearMap =
      I.toSubmodule := by
  let : CompleteSpace EH := FiniteDimensional.complete ℝ EH
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let R : H →* (GroupLieAlgebra IG G ≃ₗ[ℝ] GroupLieAlgebra IG G) :=
    { toFun := fun h ↦ (LieGroups.lieAdjointEquiv (I := IG) (p h)).toLinearEquiv
      map_one' := by ext X; simp
      map_mul' := by
        intro h k
        ext X
        change LieGroups.lieAdjoint (I := IG) (p (h * k)) X =
          LieGroups.lieAdjoint (I := IG) (p h)
            (LieGroups.lieAdjoint (I := IG) (p k) X)
        rw [map_mul, LieGroups.lieAdjoint_mul]
        rfl }
  have hexp (X : GroupLieAlgebra IH H) (Y : GroupLieAlgebra IG G) (hY : Y ∈ I) :
      R (LieGroups.lieExp X) Y ∈ I := by
    change LieGroups.lieAdjoint (I := IG) (p (LieGroups.lieExp X)) Y ∈ I
    rw [LieGroups.lieExp_map p hp, ← lieGroupExp_eq_lieExp]
    simpa only [one_smul] using lieAdjoint_lieGroupExp_mem_ideal ρ hρ hρi I
      (LieGroups.homLieDifferential p X) Y hY 1
  let S : Subgroup H :=
    (MulAction.stabilizer
      (GroupLieAlgebra IG G ≃ₗ[ℝ] GroupLieAlgebra IG G) I.toSubmodule).comap R
  have hS : S = ⊤ := by
    apply LieGroups.subgroup_eq_top_of_lieExp_mem (I := IH)
    intro X
    change R (LieGroups.lieExp X) ∈ MulAction.stabilizer _ I.toSubmodule
    rw [Submodule.mem_stabilizer_submodule_iff_map_eq]
    apply le_antisymm
    · rintro _ ⟨Y, hY, rfl⟩
      exact hexp X Y hY
    · intro Y hY
      refine ⟨R (LieGroups.lieExp (-X)) Y, hexp (-X) Y hY, ?_⟩
      change R (LieGroups.lieExp X) (R (LieGroups.lieExp (-X)) Y) = Y
      rw [LieGroups.lieExp_neg, map_inv]
      exact (R (LieGroups.lieExp X)).apply_symm_apply Y
  have hh : h ∈ S := hS ▸ Subgroup.mem_top h
  exact Submodule.mem_stabilizer_submodule_iff_map_eq.mp hh

/-- The ideal automorphism is the actual restriction of the original
adjoint action of the connected source, with its values unchanged.

Blueprint: unitary_shimura.connected_adjoint_ideals
-/
theorem exists_ideal_adjoint_equiv_of_connected
    {EH HH H : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
    [FiniteDimensional ℝ EH] [TopologicalSpace HH]
    {IH : ModelWithCorners ℝ EH HH} [IH.Boundaryless]
    [Group H] [TopologicalSpace H] [ChartedSpace HH H] [LieGroup IH ∞ H]
    [T2Space H] [ConnectedSpace H]
    (p : H →* G) (hp : ContMDiff IH IG ∞ p)
    (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
    (Q : LieIdeal ℝ (GroupLieAlgebra IG G)) (h : H) :
    ∃ c : Q ≃ₗ⁅ℝ⁆ Q, ∀ X : Q,
      (c X : GroupLieAlgebra IG G) =
        LieGroups.lieAdjoint (I := IG) (p h) (X : GroupLieAlgebra IG G) := by
  let a := LieGroups.lieAdjointEquiv (I := IG) (p h)
  have hQa : Q.toLieSubalgebra.map a.toLieHom = Q.toLieSubalgebra := by
    apply LieSubalgebra.toSubmodule_injective
    exact lieAdjoint_map_ideal_eq_of_connected p hp ρ hρ hρi Q h
  exact ⟨a.ofSubalgebras Q.toLieSubalgebra Q.toLieSubalgebra hQa, fun _ ↦ rfl⟩

end Langlands.RealCoveringGroups
