import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorOrbitWeyl
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactPlaneRotation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteRealization

/-! # Realization of the two-row Weyl classes in type A

Home node: unitary_shimura.type_a_spherical_petite_realization.
-/

noncomputable section

open Matrix Module Representation
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

variable {ι : Type} {β α E H F B : Type*}
  [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] [Fintype β] [DecidableEq β]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [TopologicalSpace (Matrix.SpecialLinearGroup ι ℝ)]
  [ChartedSpace H (Matrix.SpecialLinearGroup ι ℝ)]
  [LieGroup I ∞ (Matrix.SpecialLinearGroup ι ℝ)]
  [BoundarylessManifold I (Matrix.SpecialLinearGroup ι ℝ)] [T2Space (Matrix.SpecialLinearGroup ι ℝ)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace B]
  {IC : ModelWithCorners ℝ F B}
  [TopologicalSpace ↥(specialLinearOrthogonalSubgroup ι)]
  [ChartedSpace B ↥(specialLinearOrthogonalSubgroup ι)]
  [LieGroup IC ∞ ↥(specialLinearOrthogonalSubgroup ι)]
  [T2Space ↥(specialLinearOrthogonalSubgroup ι)] [CompactSpace ↥(specialLinearOrthogonalSubgroup ι)]

local notation "SLR" => Matrix.SpecialLinearGroup ι ℝ
local notation "A" => specialLinearDiagonalCartan ι
local notation "KC" => specialLinearOrthogonalSubgroup ι
local notation "J" => (Fin 2 ⊕ β)

local instance typeAPetiteTargetMinSmoothness : LieGroup I (minSmoothness ℝ 3) SLR :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)
local notation "W[" j "]" => (⋀[ℂ]^j (ι → ℂ))
local notation "V[" j "]" => (W[j] ⊗[ℂ] W[j])
local notation "L[" j "," x "]" => compactExteriorTensorOrbitSpan j x
set_option quotPrecheck false in
local notation "T[" k "]" => (twoRowDeletionKernel (ι := ι) k).toRepresentation.comp
  (typeACompactWeylEquiv (ι := ι)).toMonoidHom

local instance typeAPetiteOrbitModule (j : ℕ) (x : V[j]) : Module ℂ ↥(L[j,x]).toSubmodule :=
  (L[j,x]).toSubmodule.module

local instance typeAPetiteOrbitAddCommGroup (j : ℕ) (x : V[j]) :
    AddCommGroup ↥(L[j,x]).toSubmodule :=
  Module.addCommMonoidToAddCommGroup ℂ

local instance typeAPetiteOrbitRealModule (j : ℕ) (x : V[j]) :
    Module ℝ ↥(L[j,x]).toSubmodule := Module.restrictScalars ℝ ℂ _

local instance typeAPetiteOrbitScalarTower (j : ℕ) (x : V[j]) :
    IsScalarTower ℝ ℂ ↥(L[j,x]).toSubmodule := IsScalarTower.restrictScalars ℝ ℂ _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Every positive-degree two-row deletion representation for the actual
type A Weyl quotient belongs to the spherical petite Weyl constituent set,
under the matrix smoothness and normalized root integration hypotheses.

Blueprint: unitary_shimura.type_a_spherical_petite_realization
-/
theorem twoRowDeletionWeylType_mem_typeASphericalPetiteWeylConstituents
    (k : ℕ) (hcard : 2 * (k + 1) ≤ Fintype.card ι)
    (hEntry : ∀ a b, ContMDiff IC 𝓘(ℝ, ℝ) ∞ (fun g : KC ↦ g.val.val a b))
    (e : α → J ≃ ι)
    (φ : α → LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I SLR)
    (γ : α → ℝ → KC)
    (hγ : ∀ a, IsNormalizedRootRotation (IG := I) (IK := IC) (KC).subtype (φ a) (γ a))
    (hi : ContMDiff IC I ∞ (KC).subtype)
    (hf : ∀ a, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (typeASpecialLinearPlaneInclusion (e a)))
    (hdf : ∀ a (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I (typeASpecialLinearPlaneInclusion (e a)) 1 X =
        φ a (sl2TangentLieEquiv X)) :
    ∃ hT : IsIrreducible T[k], weylTypeMk A KC (FDRep.of T[k]) hT ∈
      petiteWeylConstituents A KC (fun a ↦ rootCompactGenerator (I := IC) (γ a) (hγ a).2.1)
        (Representation.trivial ℂ ↥(A ⊓ KC) ℂ) (trivial_comp_cartan_inclusion A KC) := by
  classical
  let : Finite ↥(A ⊓ KC) := finite_typeACompactCartanIntersection
  let q := typeACompactWeylEquiv (ι := ι)
  have hT : IsIrreducible T[k] :=
    (irreducible_comp_surjective_iff q.toMonoidHom q.surjective _).mpr
      (twoRowDeletionKernel_irreducible hcard)
  refine ⟨hT, ?_⟩
  obtain ⟨p⟩ : Nonempty (Fin (k + 1) × Bool ↪ ι) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Nat.mul_comm] using hcard)
  let c : Fin (k + 1) → ℂ := fun _ ↦ Complex.I
  have hc (i) : c i * c i = -1 := Complex.I_mul_I
  let w := coordinatePairWedge p c
  let x := w ⊗ₜ[ℂ] w
  let hV : Module.Finite ℂ V[k+1] := Module.Finite.of_basis
    (Basis.tensorProduct ((Pi.basisFun ℂ ι).exteriorPower (k + 1))
      ((Pi.basisFun ℂ ι).exteriorPower (k + 1)))
  let hL : Module.Finite ℂ ↥(L[k+1,x]).toSubmodule := by
    let : IsNoetherian ℂ V[k+1] :=
      @isNoetherian_of_isNoetherianRing_of_finite ℂ V[k+1] _ _ _ _ hV
    exact Module.Finite.of_injective (R := ℂ) (S := ℂ) (N := V[k+1])
      (L[k+1,x]).toSubmodule.subtype Subtype.val_injective
  obtain ⟨hμ, hlevel⟩ :=
    exists_smooth_level_two_typeACompactExteriorTensorOrbit (I := I) (IC := IC)
      (k + 1) x hV hL hEntry e φ γ hγ hi hf hdf
  exact weylTypeMk_mem_sphericalPetiteWeylConstituents_of_level A KC
    (typeACompactExteriorTensorOrbitRepresentation (k + 1) x) hL hμ _ hlevel _ hT
    (typeACompactExteriorTensorOrbitSphericalEquiv k p c hc hcard)

end Langlands.RealCoveringGroups
