import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFinite
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Actual differentials of finite-dimensional complex representations

The home node is `unitary_shimura.compact_representation_differential`, in
`RepresentationTheory.RealCoveringGroups`.

The differential is obtained from the actual orbit maps and the existing
`finiteOrbitDerivative`. Its linearity and naturality are proved after the
established comparison with any finite-dimensional normed target. No topology
on an infinite-dimensional representation is used.

## Conversion glossary

The real differential takes values in the existing `Module.End ℂ V`. Its
complex-linear extension uses `TensorProduct.AlgebraTensorModule.lift` on the
existing complexification `ℂ ⊗[ℝ] GroupLieAlgebra I K`. The imaginary
differential at `X` is its literal value on `Complex.I ⊗ₜ[ℝ] X`.
No Lie-bracket preservation or integration assertion is part of this file.
-/

noncomputable section
open scoped Manifold ContDiff TensorProduct
namespace Langlands.RealCoveringGroups
variable {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
private theorem orbitDerivative_add (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (v w : V) (X : GroupLieAlgebra I K) :
    finiteOrbitDerivative (I := I) hV ρ (v + w) X =
      finiteOrbitDerivative (I := I) hV ρ v X + finiteOrbitDerivative (I := I) hV ρ w X := by
  let := hV
  let e := (Module.finBasis ℂ V).equivFun
  apply e.injective
  rw [map_add]
  rw [finiteOrbitDerivative_map hV ρ e hρ, finiteOrbitDerivative_map hV ρ e hρ,
    finiteOrbitDerivative_map hV ρ e hρ]
  have hs := (isSmoothFiniteRepresentation_iff_contMDiff hV ρ e).mp hρ
  have hv := (hs v).mdifferentiableAt (x := (1 : K)) (by simp)
  have hw := (hs w).mdifferentiableAt (x := (1 : K)) (by simp)
  have heq : (fun k : K ↦ e (ρ k (v + w))) =
    (fun k : K ↦ e (ρ k v)) + (fun k : K ↦ e (ρ k w)) := by
    ext k j
    simp
  rw [heq, mfderiv_add hv hw]
  rfl


private theorem orbitDerivative_smul (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (a : ℂ) (v : V) (X : GroupLieAlgebra I K) :
    finiteOrbitDerivative (I := I) hV ρ (a • v) X =
      a • finiteOrbitDerivative (I := I) hV ρ v X := by
  let := hV
  let e := (Module.finBasis ℂ V).equivFun
  let F := Fin (Module.finrank ℂ V) → ℂ
  let m : F →L[ℝ] F :=
    ((a • (LinearMap.id : F →ₗ[ℂ] F)).restrictScalars ℝ).toContinuousLinearMap
  apply e.injective
  rw [map_smul, finiteOrbitDerivative_map hV ρ e hρ,
    finiteOrbitDerivative_map hV ρ e hρ]
  have hs := (isSmoothFiniteRepresentation_iff_contMDiff hV ρ e).mp hρ
  have hv := (hs v).mdifferentiableAt (x := (1 : K)) (by simp)
  have heq : (fun k : K ↦ e (ρ k (a • v))) = m ∘ (fun k : K ↦ e (ρ k v)) := by
    ext k j
    simp [m, Pi.smul_apply]
    rfl
  have hm : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) m (e (ρ 1 v)) = m :=
    m.hasFDerivAt.hasMFDerivAt.mfderiv
  rw [heq, mfderiv_comp (1 : K) m.hasFDerivAt.hasMFDerivAt.mdifferentiableAt hv, hm]
  rfl

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]

private theorem orbitDerivative_intertwines (hV : Module.Finite ℂ V) (hW : Module.Finite ℂ W)
    (ρ : Representation ℂ K V) (σ : Representation ℂ K W)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hσ : IsSmoothFiniteRepresentation (I := I) hW σ)
    (e : Representation.Equiv ρ σ) (v : V) (X : GroupLieAlgebra I K) :
    e (finiteOrbitDerivative (I := I) hV ρ v X) =
      finiteOrbitDerivative (I := I) hW σ (e v) X := by
  let := hV
  let := hW
  let d := (Module.finBasis ℂ W).equivFun
  apply d.injective
  rw [finiteOrbitDerivative_map hW σ d hσ]
  change (e.toLinearEquiv.trans d) (finiteOrbitDerivative (I := I) hV ρ v X) = _
  rw [finiteOrbitDerivative_map hV ρ (e.toLinearEquiv.trans d) hρ]
  congr 2
  ext k
  simp only [LinearEquiv.trans_apply]
  rw [Representation.Equiv.toLinearEquiv_apply, e.toIntertwiningMap.isIntertwining]
  rfl



private theorem orbitDerivative_add_tangent (hV : Module.Finite ℂ V)
    (ρ : Representation ℂ K V) (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (v : V) (X Y : GroupLieAlgebra I K) :
    finiteOrbitDerivative (I := I) hV ρ v (X + Y) =
      finiteOrbitDerivative (I := I) hV ρ v X + finiteOrbitDerivative (I := I) hV ρ v Y := by
  let := hV
  let e := (Module.finBasis ℂ V).equivFun
  apply e.injective
  rw [map_add, finiteOrbitDerivative_map hV ρ e hρ,
    finiteOrbitDerivative_map hV ρ e hρ, finiteOrbitDerivative_map hV ρ e hρ]
  exact map_add _ X Y

private theorem orbitDerivative_smul_tangent (hV : Module.Finite ℂ V)
    (ρ : Representation ℂ K V) (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (v : V) (a : ℝ) (X : GroupLieAlgebra I K) :
    finiteOrbitDerivative (I := I) hV ρ v (a • X) =
      a • finiteOrbitDerivative (I := I) hV ρ v X := by
  let := hV
  let e := (Module.finBasis ℂ V).equivFun
  apply e.injective
  have he : e (a • finiteOrbitDerivative (I := I) hV ρ v X) =
      a • e (finiteOrbitDerivative (I := I) hV ρ v X) :=
    (e.restrictScalars ℝ).map_smul a _
  rw [he, finiteOrbitDerivative_map hV ρ e hρ,
    finiteOrbitDerivative_map hV ρ e hρ]
  exact map_smul _ a X

/-- The actual orbit differential, real linear in the tangent variable and complex linear in the representation vector.

Blueprint: unitary_shimura.compact_representation_differential
-/
def finiteRepresentationDifferential (hV : Module.Finite ℂ V)
    (ρ : Representation ℂ K V) (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ) :
    GroupLieAlgebra I K →ₗ[ℝ] Module.End ℂ V where
  toFun X :=
    { toFun v := finiteOrbitDerivative (I := I) hV ρ v X
      map_add' := fun v w ↦ orbitDerivative_add hV ρ hρ v w X
      map_smul' := fun a v ↦ orbitDerivative_smul hV ρ hρ a v X }
  map_add' X Y := by
    ext v
    exact orbitDerivative_add_tangent hV ρ hρ v X Y
  map_smul' a X := by
    ext v
    exact orbitDerivative_smul_tangent hV ρ hρ v a X

/-- Evaluation of the differential is exactly the existing actual orbit derivative.

Blueprint: unitary_shimura.compact_representation_differential
-/
@[simp] theorem finiteRepresentationDifferential_apply (hV : Module.Finite ℂ V)
    (ρ : Representation ℂ K V) (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (X : GroupLieAlgebra I K) (v : V) :
    finiteRepresentationDifferential hV ρ hρ X v = finiteOrbitDerivative hV ρ v X := rfl

/-- The canonical complex-linear extension of the actual real orbit differential.

Blueprint: unitary_shimura.compact_representation_differential
-/
def complexifiedFiniteRepresentationDifferential (hV : Module.Finite ℂ V)
    (ρ : Representation ℂ K V) (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ) :
    (ℂ ⊗[ℝ] GroupLieAlgebra I K) →ₗ[ℂ] Module.End ℂ V :=
  TensorProduct.AlgebraTensorModule.lift
    ((LinearMap.lsmul ℂ (GroupLieAlgebra I K →ₗ[ℝ] Module.End ℂ V)).flip
      (finiteRepresentationDifferential hV ρ hρ))

/-- The complexified differential acts on a pure tensor by the prescribed complex scalar multiple.

Blueprint: unitary_shimura.compact_representation_differential
-/
@[simp] theorem complexifiedFiniteRepresentationDifferential_tmul (hV : Module.Finite ℂ V)
    (ρ : Representation ℂ K V) (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (z : ℂ) (X : GroupLieAlgebra I K) :
    complexifiedFiniteRepresentationDifferential hV ρ hρ (z ⊗ₜ[ℝ] X) =
      z • finiteRepresentationDifferential hV ρ hρ X := by
  simp [complexifiedFiniteRepresentationDifferential]

/-- The actual complexified differential evaluated at the imaginary multiple of a real tangent vector.

Blueprint: unitary_shimura.compact_representation_differential
-/
def imaginaryFiniteRepresentationDifferential (hV : Module.Finite ℂ V)
    (ρ : Representation ℂ K V) (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (X : GroupLieAlgebra I K) : Module.End ℂ V :=
  complexifiedFiniteRepresentationDifferential hV ρ hρ (Complex.I ⊗ₜ[ℝ] X)

/-- The imaginary differential is complex multiplication by `i` after the actual orbit derivative.

Blueprint: unitary_shimura.compact_representation_differential
-/
@[simp] theorem imaginaryFiniteRepresentationDifferential_apply (hV : Module.Finite ℂ V)
    (ρ : Representation ℂ K V) (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (X : GroupLieAlgebra I K) (v : V) :
    imaginaryFiniteRepresentationDifferential hV ρ hρ X v =
      Complex.I • finiteOrbitDerivative hV ρ v X := by
  simp [imaginaryFiniteRepresentationDifferential]

/-- An existing equivalence of representations intertwines their actual differentials.

Blueprint: unitary_shimura.compact_representation_differential
-/
theorem finiteRepresentationDifferential_intertwines
    (hV : Module.Finite ℂ V) (hW : Module.Finite ℂ W)
    (ρ : Representation ℂ K V) (σ : Representation ℂ K W)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hσ : IsSmoothFiniteRepresentation (I := I) hW σ)
    (e : Representation.Equiv ρ σ) (X : GroupLieAlgebra I K) (v : V) :
    e (finiteRepresentationDifferential hV ρ hρ X v) =
      finiteRepresentationDifferential hW σ hσ X (e v) :=
  orbitDerivative_intertwines hV hW ρ σ hρ hσ e v X

/-- The same existing equivalence intertwines the imaginary differentials.

Blueprint: unitary_shimura.compact_representation_differential
-/
theorem imaginaryFiniteRepresentationDifferential_intertwines
    (hV : Module.Finite ℂ V) (hW : Module.Finite ℂ W)
    (ρ : Representation ℂ K V) (σ : Representation ℂ K W)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hσ : IsSmoothFiniteRepresentation (I := I) hW σ)
    (e : Representation.Equiv ρ σ) (X : GroupLieAlgebra I K) (v : V) :
    e (imaginaryFiniteRepresentationDifferential hV ρ hρ X v) =
      imaginaryFiniteRepresentationDifferential hW σ hσ X (e v) := by
  simp only [imaginaryFiniteRepresentationDifferential_apply, map_smul]
  rw [orbitDerivative_intertwines hV hW ρ σ hρ hσ e v X]

/-- Negating a real tangent vector negates its imaginary differential.

Blueprint: unitary_shimura.compact_representation_differential
-/
@[simp] theorem imaginaryFiniteRepresentationDifferential_neg (hV : Module.Finite ℂ V)
    (ρ : Representation ℂ K V) (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (X : GroupLieAlgebra I K) :
    imaginaryFiniteRepresentationDifferential hV ρ hρ (-X) =
      -imaginaryFiniteRepresentationDifferential hV ρ hρ X := by
  simp only [imaginaryFiniteRepresentationDifferential,
    complexifiedFiniteRepresentationDifferential_tmul, map_neg, smul_neg]

end Langlands.RealCoveringGroups
