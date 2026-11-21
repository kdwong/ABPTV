import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralDoubleCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFinite

/-! # Faithful finite-dimensional representations of compact double covers -/

noncomputable section

open Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- The sum of a faithful representation downstairs pulled back to
a double cover and a nonzero genuine representation is faithful.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem injective_prod_pullback_of_genuine
    {K E V W : Type*} [Group K] [Group E]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [Nontrivial W]
    (C : RealCoveringGroup.AlgebraicDoubleCover K E)
    (ρ : Representation ℂ K V) (hρ : Function.Injective ρ)
    (τ : Representation ℂ E W) (hτ : C.IsGenuine τ) :
    Function.Injective (Representation.prod (ρ.comp C.proj) τ) := by
  intro x y hxy
  have hρxy : ρ (C.proj x) = ρ (C.proj y) := by
    apply LinearMap.ext
    intro v
    have h := DFunLike.congr_fun hxy (v, (0 : W))
    exact congrArg Prod.fst h
  have hτxy : τ x = τ y := by
    apply LinearMap.ext
    intro w
    have h := DFunLike.congr_fun hxy ((0 : V), w)
    exact congrArg Prod.snd h
  have hker : C.proj (x * y⁻¹) = 1 := by rw [map_mul, map_inv, hρ hρxy, mul_inv_cancel]
  have hτker : τ (x * y⁻¹) = 1 := by rw [map_mul, hτxy, ← map_mul, mul_inv_cancel, map_one]
  rcases (C.kernel_iff (x * y⁻¹)).mp hker with h | h
  · exact mul_inv_eq_one.mp h
  · obtain ⟨w, hw⟩ := exists_ne (0 : W)
    have hzw : τ C.z w = w := by rw [← h, hτker, Module.End.one_apply]
    have hneg : -w = w := (hτ w).symm.trans hzw
    have hsum : (2 : ℂ) • w = 0 := by
      calc
        (2 : ℂ) • w = w + w := two_smul ℂ w
        _ = -w + w := congrArg (fun v : W ↦ v + w) hneg.symm
        _ = 0 := neg_add_cancel _
    exact (hw ((smul_eq_zero.mp hsum).resolve_left (by norm_num))).elim

local instance (priority := 25) faithfulCoverModuleReal
    (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V

local instance (priority := 25) faithfulCoverScalarTower
    (V : Type*) [AddCommGroup V] [Module ℂ V] : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

/-- A finite direct sum of two smooth finite-dimensional representations
is smooth for the diagonal group action.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem isSmoothFiniteRepresentation_prod_of_smooth
    {K E H V W : Type*} [Group K] [TopologicalSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H K]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ K V) (τ : Representation ℂ K W)
    (hV : Module.Finite ℂ V) (hW : Module.Finite ℂ W)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hτ : IsSmoothFiniteRepresentation (I := I) hW τ) :
    ∃ h : Module.Finite ℂ (V × W), IsSmoothFiniteRepresentation (I := I) h (ρ.prod τ) := by
  let : Module.Finite ℂ V := hV
  let : Module.Finite ℂ W := hW
  let h : Module.Finite ℂ (V × W) := inferInstance
  let e := (Module.finBasis ℂ V).equivFun
  let f := (Module.finBasis ℂ W).equivFun
  refine ⟨h, (isSmoothFiniteRepresentation_iff_contMDiff h (ρ.prod τ) (e.prodCongr f)).mpr ?_⟩
  intro v
  exact ((isSmoothFiniteRepresentation_iff_contMDiff hV ρ e).mp hρ v.1).prodMk_space
    ((isSmoothFiniteRepresentation_iff_contMDiff hW τ f).mp hτ v.2)

end Langlands.RealCoveringGroups
