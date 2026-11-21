import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactAction
import Mathlib.Algebra.Group.PUnit

/-! # Scalar functions in coinduction from the trivial group -/

noncomputable section

open Representation
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

local instance (priority := 25) compactScalarModuleReal
    (W : Type*) [AddCommGroup W] [Module ℂ W] : Module ℝ W :=
  Module.restrictScalars ℝ ℂ W

local instance (priority := 25) compactScalarTower
    (W : Type*) [AddCommGroup W] [Module ℂ W] : IsScalarTower ℝ ℂ W :=
  IsScalarTower.restrictScalars ℝ ℂ W

variable {K E H : Type*} [Group K] [TopologicalSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H K]

local notation "i₀" => (1 : PUnit →* K)
local notation "τ₀" => Representation.trivial ℂ PUnit ℂ
local notation "ScalarPart" => smoothLocallyFinitePart I (coind (1 : PUnit →* K)
  (Representation.trivial ℂ PUnit ℂ))

/-- A scalar function on the group determines a vector in the
coinduction from the trivial subgroup.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
def trivialCoinducedScalar (f : K → ℂ) : coindV i₀ τ₀ :=
  ⟨f, fun c k ↦ by
    change f (1 * k) = f k
    rw [one_mul]⟩

/-- A coefficient of a smooth finite-dimensional representation gives a
smooth locally finite vector in the coinduction from the trivial group.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem matrixCoefficient_mem_smoothLocallyFinitePart_trivialCoinduced
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ K W) (hW : Module.Finite ℂ W)
    (hρ : IsSmoothFiniteRepresentation (I := I) hW ρ)
    (ℓ : W →ₗ[ℂ] ℂ) (v : W) :
    trivialCoinducedScalar (fun k ↦ ℓ (ρ k v)) ∈ ScalarPart := by
  let j : ρ.IntertwiningMap (coind i₀ τ₀) :=
    ⟨{ toFun := fun w ↦ trivialCoinducedScalar (fun k ↦ ℓ (ρ k w))
       map_add' := fun x y ↦ Subtype.ext (funext fun k ↦ by
         change ℓ (ρ k (x + y)) = ℓ (ρ k x) + ℓ (ρ k y)
         rw [map_add, map_add])
       map_smul' := fun z x ↦ Subtype.ext (funext fun k ↦ by
         change ℓ (ρ k (z • x)) = z • ℓ (ρ k x)
         rw [map_smul, map_smul]) }, fun k ↦ by
      ext w l
      change ℓ (ρ l (ρ k w)) = ℓ (ρ (l * k) w)
      rw [map_mul, Module.End.mul_apply]⟩
  exact ⟨j.range, ⟨v, rfl⟩, isSmoothFiniteRepresentation_intertwiningMap_range hW hρ j⟩

/-- Pointwise products preserve the smooth locally finite part of
scalar coinduction from the trivial group.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem mul_mem_smoothLocallyFinitePart_trivialCoinduced
    {f g : K → ℂ} (hf : trivialCoinducedScalar f ∈ ScalarPart)
    (hg : trivialCoinducedScalar g ∈ ScalarPart) :
    trivialCoinducedScalar (f * g) ∈ ScalarPart := by
  obtain ⟨S, hfS, hS, hs⟩ := hf
  obtain ⟨T, hgT, hT, ht⟩ := hg
  let : AddCommGroup S.toSubmodule :=
    Submodule.addCommGroup (R := ℂ) (M := coindV i₀ τ₀) S.toSubmodule
  let : AddCommGroup T.toSubmodule :=
    Submodule.addCommGroup (R := ℂ) (M := coindV i₀ τ₀) T.toSubmodule
  obtain ⟨hU, hu⟩ := isSmoothFiniteRepresentation_tprod
    (V := S.toSubmodule) (W := T.toSubmodule)
    S.toRepresentation T.toRepresentation hS hT hs ht
  let B : S.toSubmodule →ₗ[ℂ] T.toSubmodule →ₗ[ℂ] (coindV i₀ τ₀) :=
    LinearMap.mk₂ ℂ (fun x y ↦ trivialCoinducedScalar (x.val.val * y.val.val))
      (fun x y z ↦ Subtype.ext (funext fun k ↦ by
        change (x.val.val k + y.val.val k) * z.val.val k =
          x.val.val k * z.val.val k + y.val.val k * z.val.val k
        rw [add_mul]))
      (fun a x y ↦ Subtype.ext (funext fun k ↦ by
        change (a * x.val.val k) * y.val.val k = a * (x.val.val k * y.val.val k)
        rw [mul_assoc]))
      (fun x y z ↦ Subtype.ext (funext fun k ↦ by
        change x.val.val k * (y.val.val k + z.val.val k) =
          x.val.val k * y.val.val k + x.val.val k * z.val.val k
        rw [mul_add]))
      (fun a x y ↦ Subtype.ext (funext fun k ↦ by
        change x.val.val k * (a * y.val.val k) = a * (x.val.val k * y.val.val k)
        rw [mul_left_comm]))
  let m := TensorProduct.lift B
  have hm (x : S.toSubmodule) (y : T.toSubmodule) :
      m (x ⊗ₜ[ℂ] y) = trivialCoinducedScalar (x.val.val * y.val.val) :=
    TensorProduct.lift.tmul _ _
  let j : (S.toRepresentation.tprod T.toRepresentation).IntertwiningMap (coind i₀ τ₀) :=
    ⟨m, fun k ↦ by
      apply TensorProduct.ext'
      intro x y
      change m (S.toRepresentation k x ⊗ₜ[ℂ] T.toRepresentation k y) =
        coind i₀ τ₀ k (m (x ⊗ₜ[ℂ] y))
      rw [hm, hm]
      rfl⟩
  let x : S.toSubmodule := ⟨trivialCoinducedScalar f, hfS⟩
  let y : T.toSubmodule := ⟨trivialCoinducedScalar g, hgT⟩
  exact ⟨j.range, ⟨x ⊗ₜ[ℂ] y, hm x y⟩,
    isSmoothFiniteRepresentation_intertwiningMap_range hU hu j⟩

/-- Integral powers of a smooth locally finite scalar function are
smooth locally finite.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem pow_mem_smoothLocallyFinitePart_trivialCoinduced
    {f : K → ℂ} (hf : trivialCoinducedScalar f ∈ ScalarPart) (n : ℕ) :
    trivialCoinducedScalar (f^n) ∈ ScalarPart := by
  induction n with
  | zero =>
    rw [pow_zero]
    let τ := Representation.trivial ℂ K ℂ
    let hC : Module.Finite ℂ ℂ := inferInstance
    let e := (Module.finBasis ℂ ℂ).equivFun
    have ht : IsSmoothFiniteRepresentation (I := I) hC τ := by
      apply (isSmoothFiniteRepresentation_iff_contMDiff hC τ e).mpr
      intro v
      change ContMDiff I 𝓘(ℝ, Fin (Module.finrank ℂ ℂ) → ℂ) ∞ (fun _ : K ↦ e v)
      exact contMDiff_const
    exact matrixCoefficient_mem_smoothLocallyFinitePart_trivialCoinduced
      (I := I) τ hC ht LinearMap.id (1 : ℂ)
  | succ n hn =>
    rw [pow_succ]
    exact mul_mem_smoothLocallyFinitePart_trivialCoinduced hn hf

end Langlands.RealCoveringGroups
