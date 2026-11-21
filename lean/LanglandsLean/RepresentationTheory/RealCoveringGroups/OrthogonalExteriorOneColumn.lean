import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalExteriorCompactRealization

/-! # Orthogonal highest weights of absolute value at most one -/

noncomputable section

open Module Set
open scoped BigOperators ContDiff Manifold MonoidAlgebra TensorProduct

namespace Langlands.RealCoveringGroups

section ExteriorDegreeZero

variable {K J : Type*} [Group K] [Fintype J] [DecidableEq J]

local notation "W[" r "]" => (⋀[ℂ]^r (J → ℂ))

/-- The zeroth exterior power has trivial action.

Blueprint: unitary_shimura.orthogonal_exterior_weights
-/
theorem matrixExteriorPowerRepresentation_degreeZero_eq_one (Q : K →* Matrix J J ℂ) :
    matrixExteriorPowerRepresentation Q 0 = 1 := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro v
  apply (exteriorPower.zeroEquiv ℂ (J → ℂ)).injective
  exact DFunLike.congr_fun (exteriorPower.zeroEquiv_naturality (Q g).toLin') v

/-- The degree-zero factor may be removed from the exterior tensor.

Blueprint: unitary_shimura.orthogonal_exterior_weights
-/
def matrixExteriorTensor_rightDegreeZeroEquiv (Q : K →* Matrix J J ℂ) (r : ℕ) :
    (matrixExteriorTensorOfDegrees Q Q r 0).Equiv (matrixExteriorPowerRepresentation Q r) := by
  let e : (W[r] ⊗[ℂ] W[0]) ≃ₗ[ℂ] W[r] :=
    (TensorProduct.congr (LinearEquiv.refl ℂ W[r]) (exteriorPower.zeroEquiv ℂ (J → ℂ))).trans
      (TensorProduct.rid ℂ W[r])
  refine Representation.Equiv.mk e fun g ↦ ?_
  apply TensorProduct.ext'
  intro u v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, matrixExteriorTensorOfDegrees,
    Representation.tprod_apply, TensorProduct.map_tmul,
    matrixExteriorPowerRepresentation_degreeZero_eq_one Q, MonoidHom.one_apply, Module.End.one_apply,
    e, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    TensorProduct.rid_tmul, map_smul]

private theorem eq_one_of_injective_exteriorPower_degree_zero
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ K V)
    (Q : K →* Matrix J J ℂ) (r : ℕ) (hr : r = 0)
    (f : ρ.IntertwiningMap (matrixExteriorPowerRepresentation Q r)) (hf : Function.Injective f) :
    ρ = 1 := by
  subst r
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro v
  apply hf
  simpa only [matrixExteriorPowerRepresentation_degreeZero_eq_one Q, MonoidHom.one_apply,
    Module.End.one_apply] using
      Representation.IntertwiningMap.isIntertwining ρ (matrixExteriorPowerRepresentation Q 0) f g v

end ExteriorDegreeZero

section CompactRealization

attribute [local instance] LieRing.ofAssociativeRing

variable {E H K V J ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [LieGroup I ∞ K] [IsTopologicalGroup K] [T2Space K] [ConnectedSpace K] [CompactSpace K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [Fintype J] [DecidableEq J] [LinearOrder J] [Fintype ι] {opp : J → J}

local notation "𝔨" => GroupLieAlgebra I K
local notation "𝔨ℂ" => (ℂ ⊗[ℝ] 𝔨)
local notation "L" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp)
local notation "W[" r "]" => (⋀[ℂ]^r (J → ℂ))
local notation "U[" r "," s "]" => (W[r] ⊗[ℂ] W[s])

local instance exteriorOneColumnLEInfty : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance exteriorOneColumnRegularity : LieGroup I (minSmoothness ℝ 3) K :=
  LieGroup.of_le (n := ∞) ENat.LEInfty.out

local instance exteriorOneColumnRealModule (r s : ℕ) : Module ℝ U[r,s] :=
  Module.restrictScalars ℝ ℂ _

local instance exteriorOneColumnScalarTower (r s : ℕ) : IsScalarTower ℝ ℂ U[r,s] :=
  IsScalarTower.restrictScalars ℝ ℂ _

local instance exteriorOneColumnAddCommGroup (r s : ℕ) : AddCommGroup U[r,s] :=
  Module.addCommMonoidToAddCommGroup ℂ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- An irreducible orthogonal compact representation with integral
paired weights of absolute value at most one embeds into an exterior
power of degree at most the number of pairs. If all paired weights
vanish, the degree is zero and the action is trivial.

Blueprint: unitary_shimura.orthogonal_exterior_weights
-/
theorem exists_orthogonalCompactIntertwiner_to_exteriorPower_of_bound
    (hopp : Function.Involutive opp) (p : ι ↪ J) (h : J → ℝ)
    (hh : ∀ x, h (opp x) = -h x) (hinj : Function.Injective h)
    (hpos : ∀ i, 0 < h (p i)) (hsurj : ∀ x, 0 < h x → ∃ i, p i = x)
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (e : 𝔨ℂ ≃ₗ⁅ℂ⁆ L) (Q : K →* Matrix J J ℂ)
    (hQ : ∀ a b, ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g : K ↦ Q g a b))
    (b : Basis J ℂ (J → ℂ)) (q : ℤ) (hq : q ≤ 1) :
    let R := fun i : ι ↦ orthogonalPairingRootVector opp hopp (p i) (p i)
    let D := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp e.symm.toLieHom
    let σ (r s : ℕ) := matrixExteriorTensorOfDegrees Q Q r s
    let B (r s : ℕ) := Basis.tensorProduct (b.exteriorPower r) (b.exteriorPower s)
    let hU (r s : ℕ) : Module.Finite ℂ U[r,s] := Module.Finite.of_basis (B r s)
    let hσ (r s : ℕ) := isSmoothFiniteRepresentation_matrixExteriorTensorOfDegrees Q Q r s
      (hU r s) hQ hQ
    let F (r s : ℕ) := (complexifiedFiniteRepresentationLieHom (hU r s) (σ r s)
      (hσ r s)).comp e.symm.toLieHom
    (⨆ m : {m : ι → ℤ // ∀ i, |m i| ≤ q}, ⨅ i, (D (R i)).eigenspace (m.val i : ℂ)) = ⊤ →
    (∀ r s i ST, F r s (R i) (B r s ST) =
      (orthogonalExteriorPairWeight p (opp ∘ p) ST.1.val ST.2.val i : ℂ) • B r s ST) →
    ∃ r ≤ Fintype.card ι, ∃ f : ρ.IntertwiningMap (matrixExteriorPowerRepresentation Q r),
      Function.Injective f ∧ (q = 0 → r = 0 ∧ ρ = 1) := by
  classical
  intro R D σ B hU hσ F hspan hF
  have hq₂ : q ≤ 2 := hq.trans (by norm_num)
  obtain ⟨m, r, s, hm, hr, hs, v, ST, f, hf, hv, hw⟩ :=
    exists_orthogonalCompactIntertwiner_to_exteriorTensor_of_bound hopp p h hh hinj hpos hsurj
      hV ρ hρ e Q hQ b q hq₂ hspan hF
  have hs₀ : s = 0 := by
    have he : (Finset.univ.filter fun i ↦ |m i| = 2) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro i _ hi
      have hd := (hm i).trans hq
      omega
    rw [hs, he, Finset.card_empty]
  clear hs
  subst s
  let j := matrixExteriorTensor_rightDegreeZeroEquiv Q r
  let f' := j.toIntertwiningMap.comp f
  have hf' : Function.Injective f' := j.injective.comp hf
  have hrle : r ≤ Fintype.card ι := by
    rw [hr]
    simpa only [Finset.card_univ] using (Finset.card_filter_le Finset.univ (fun i ↦ m i ≠ 0))
  refine ⟨r, hrle, f', hf', fun hq₀ ↦ ?_⟩
  have hzero (i : ι) : m i = 0 := by
    have hi := hm i
    rw [hq₀] at hi
    exact abs_eq_zero.mp (le_antisymm hi (abs_nonneg _))
  have hr₀ : r = 0 := by simp [hr, hzero]
  exact ⟨hr₀, eq_one_of_injective_exteriorPower_degree_zero ρ Q r hr₀ f' hf'⟩

end CompactRealization

end Langlands.RealCoveringGroups
