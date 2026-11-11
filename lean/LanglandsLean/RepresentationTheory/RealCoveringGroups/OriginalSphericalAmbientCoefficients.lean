import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSphericalQuotientFunctional
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactFunctionalNaturality
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFiniteIntertwinerLifting

/-!
# The original spherical quotient coefficients in the ambient representation

Lift the original trivial-type map through the original quotient. Its
original ambient image is a nonzero multiple of the prescribed fixed
vector. Naturality of the original normalized functionals and the
original algebra-linear inclusion and quotient cancel that multiple.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E H K g V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  [ChartedSpace H K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V]

local instance ambientCoefficientRealModule (Z : Type*) [AddCommGroup Z] [Module ℂ Z] :
    Module ℝ Z := Module.restrictScalars ℝ ℂ Z
local instance ambientCoefficientRealTower (Z : Type*) [AddCommGroup Z] [Module ℂ Z] :
    IsScalarTower ℝ ℂ Z := IsScalarTower.restrictScalars ℝ ℂ Z

variable (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)

local instance ambientCoefficientSubmoduleAddCommGroup
    (P : Submodule (jointActionAlgebra ρ σ) V) : AddCommGroup P :=
  Submodule.addCommGroup (R := jointActionAlgebra ρ σ) P

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3600000 in
/-- The original quotient's normalized spherical coefficients equal the
coefficients of the original ambient representation, for every element
of its original generated action algebra.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem original_sphericalSubquotient_coefficients_eq_ambient
    (hρ : IsSmoothLocallyFinite (I := I) ρ) (hdim : Module.finrank ℂ ρ.invariants = 1)
    (v : ρ.invariants) (hv : v ≠ 0)
    (P : Submodule (jointActionAlgebra ρ σ) V)
    (N : Submodule (jointActionAlgebra ρ σ) P)
    (f : (Representation.trivial ℂ K ℂ).IntertwiningMap
      (algebraActionRepresentation (jointActionCompactHom ρ σ) (P ⧸ N))) (hf : f ≠ 0)
    (lV : V →ₗ[ℂ] ℂ) (lQ : (P ⧸ N) →ₗ[ℂ] ℂ)
    (hlV : lV (v : V) = 1) (hlQ : lQ (f 1) = 1)
    (hKV : ∀ (k : K) (x : V), lV (ρ k x) = lV x)
    (hKQ : ∀ (k : K) (x : P ⧸ N),
      lQ (algebraActionRepresentation (jointActionCompactHom ρ σ) (P ⧸ N) k x) = lQ x) :
    ∀ a : jointActionAlgebra ρ σ, lQ (a • f 1) = lV (a • (v : V)) := by
  let κ := jointActionCompactHom ρ σ
  let rP := algebraActionRepresentation κ P
  let rQ := algebraActionRepresentation κ (P ⧸ N)
  let j : rP.IntertwiningMap ρ :=
    ⟨P.subtype.restrictScalars ℂ, fun _ ↦ by ext x; rfl⟩
  let q : rP.IntertwiningMap rQ := algebraActionIntertwiner κ N.mkQ
  have hj : Function.Injective j := Subtype.val_injective
  have hq : Function.Surjective q := N.mkQ_surjective
  have hPsm : IsSmoothLocallyFinite (I := I) rP := hρ.of_injective j hj
  let μ := Representation.trivial ℂ K ℂ
  have hμ : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ ℂ) μ :=
    (isSmoothFiniteRepresentation_iff_contMDiff _ μ (LinearEquiv.refl ℂ ℂ)).mpr
      (fun z ↦ by simpa only [μ, Representation.trivial_apply, Module.End.one_apply,
        LinearEquiv.refl_apply] using (contMDiff_const (c := z)))
  obtain ⟨a, ha⟩ := exists_intertwining_lift_of_smoothLocallyFinite hμ hPsm q hq f
  have hf₁ : f 1 ≠ 0 := by
    intro hz
    apply hf
    apply DFunLike.ext
    intro c
    change f c = 0
    have hfc : f c = c • f 1 := by
      change f.toLinearMap c = c • f.toLinearMap 1
      simpa only [smul_eq_mul, mul_one] using f.map_smul c (1 : ℂ)
    rw [hfc, hz, smul_zero]
  let p : rP.invariants := ⟨a 1, fun k ↦ by
    simpa only [μ, Representation.trivial_apply, Module.End.one_apply] using
      (a.isIntertwining μ rP k (1 : ℂ)).symm⟩
  have hpq : q (p : P) = f 1 := ha 1
  have hp : p ≠ 0 := by
    intro hz
    apply hf₁
    rw [← hpq, show (p : P) = 0 from congrArg Subtype.val hz, map_zero]
  have hpV : ((p : P) : V) ≠ 0 := by
    intro hz
    apply hf₁
    rw [← hpq, show (p : P) = 0 from Subtype.ext hz, map_zero]
  let u : ρ.invariants := ⟨j (p : P), fun k ↦ by
    rw [← j.isIntertwining rP ρ k (p : P), p.property k]⟩
  obtain ⟨c, hcu⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp hdim u
  have hcuV : c • (v : V) = ((p : P) : V) := congrArg Subtype.val hcu
  have hc : c ≠ 0 := by
    intro hz
    apply hpV
    rw [← hcuV, hz, zero_smul]
  let idP : rP.IntertwiningMap rP :=
    ⟨LinearMap.id, fun _ ↦ by ext x; rfl⟩
  have hdimP : Module.finrank ℂ rP.invariants = 1 :=
    finrank_invariants_eq_one_of_subquotient hρ j hj idP Function.surjective_id hdim p hp
  let lP := lV.comp (P.subtype.restrictScalars ℂ)
  have hlP : lP (p : P) = c := by
    change lV ((p : P) : V) = c
    rw [← hcuV, map_smul, hlV, smul_eq_mul, mul_one]
  have hlq : lQ (q (p : P)) = 1 := by rw [hpq, hlQ]
  have hKP (k : K) (x : P) : lP (rP k x) = lP x := hKV k (x : V)
  have hcomp : lQ.comp q.toLinearMap = c⁻¹ • lP :=
    normalized_compactInvariant_functional_comp_equivariant
      rP rQ hPsm hdimP p hp q lP lQ c hc hlP hlq hKP hKQ
  intro b
  have hqb : q (b • (p : P)) = b • f 1 := by
    change N.mkQ (b • (p : P)) = b • f 1
    rw [map_smul, show N.mkQ (p : P) = f 1 from hpq]
  calc
    lQ (b • f 1) = (lQ.comp q.toLinearMap) (b • (p : P)) :=
      congrArg lQ hqb.symm
    _ = c⁻¹ • lV (b • ((p : P) : V)) := by rw [hcomp]; rfl
    _ = lV (b • (v : V)) := by
      rw [← hcuV, smul_comm b c, map_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]

end Langlands.RealCoveringGroups
