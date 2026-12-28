import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.SplitCartan

/-! # Fundamental weight coordinates on the complexified split Cartan -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Jacquet

variable {ι U W K J g : Type*} [Fintype ι]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
  {R : RootPairing ι ℝ U W} {Δ : R.Base}
  [Group K] [LieRing g] [LieAlgebra ℂ g] [Fintype J]
  {P : HarishChandraPair K g} {Z : J → P.group.Lie}

variable [R.IsRootSystem] (S : SplitCartan P Δ Z)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

omit [Fintype ι] in
set_option maxHeartbeats 1500000 in
/-- The simple coroot decomposition is the restriction of the Killing projection.

Blueprint: unitary_shimura.fundamental_projection
-/
theorem SplitCartan.fundamental_projection
    (hω : ∀ i j : Δ.support, R.coroot' j (S.ω i) = if i = j then 1 else 0)
    {V : g} (hv : V ∈ Submodule.span ℂ (Set.range S.A)) :
    V = ∑ i : Δ.support, killingForm ℂ g (S.A (S.d i)) V • S.A (R.coroot' i) := by
  let B := Δ.toCoweightBasis.map R.flip.toPerfPair
  have he (i : Δ.support) : B i = R.coroot' i := by
    simp only [B,Basis.map_apply,Δ.toCoweightBasis_apply]
    rfl
  have hy (y : Dual ℝ U) (i : Δ.support) : y (S.ω i) = B.repr y i := by
    have h := congrArg (fun z : Dual ℝ U ↦ z (S.ω i)) (B.sum_repr y)
    simpa [LinearMap.sum_apply,he,hω] using h.symm
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨y,rfl⟩ := h
    simpa only [map_sum,map_smul,he,S.metric,hy,Complex.coe_smul] using
      (congrArg S.A (B.sum_repr y)).symm
  | zero => simp
  | add v w _ _ h k =>
    simp only [map_add,add_smul,Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) h k
  | smul c v _ h =>
    simp only [map_smul, smul_eq_mul,← smul_smul,← Finset.smul_sum]
    exact congrArg (c • ·) h

end Langlands.RealCoveringGroups.StandardIntegral
