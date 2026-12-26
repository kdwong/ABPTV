import LieGroups.CoveringGroup
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneCoverHomomorphism
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.StronglyOrthogonalRotations
import TauCeti.Geometry.Lie.AutomaticSmoothness

/-! The original rank-one group and its connected double cover. -/

noncomputable section

namespace Langlands.RealCoveringGroups

section
open Matrix RealCoveringGroup

/-- A central element of the real special linear group of degree two
is either of its two scalar matrices. -/
theorem realSL2_mem_center_cases {g : RealSL 2}
    (hg : g ∈ Subgroup.center (RealSL 2)) : g = 1 ∨ g = -1 := by
  obtain ⟨a, ha, he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hg
  have hs : a ^ 2 = 1 := by simpa only [Fintype.card_fin] using ha
  rcases sq_eq_one_iff.mp hs with rfl | rfl
  · left
    apply Subtype.ext
    rw [← he]
    ext i j
    simp [Matrix.scalar_apply, Matrix.one_apply]
  · right
    apply Subtype.ext
    rw [← he]
    ext i j
    change (Matrix.scalar (Fin 2) (-1 : ℝ)) i j = (-(1 : Matrix (Fin 2) (Fin 2) ℝ)) i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, Matrix.one_apply, hij]

/-- A local homeomorphism homomorphism from the real special linear
group of degree two to a connected group is an isomorphism if it
does not kill the nonidentity scalar. -/
theorem exists_realSL2_mulHomeomorph_of_local_of_neg_one
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ConnectedSpace G]
    [ConnectedSpace (RealSL 2)] [IsTopologicalGroup (RealSL 2)]
    (f : RealSL 2 →* G) (hf : IsLocalHomeomorph (f : RealSL 2 → G))
    (hz : f (-1) ≠ 1) : ∃ e : RealSL 2 ≃ₜ* G, e.toMonoidHom = f := by
  have hs : Function.Surjective f := LieGroups.surjective_hom_of_isLocalHomeomorph f hf
  have hcov : IsCoveringMap (f : RealSL 2 → G) :=
    LieGroups.isCoveringMap_hom_of_isLocalHomeomorph f hf hs
  have hcent := LieGroups.ker_le_center_of_isCoveringMap f hcov
  have hi : Function.Injective f := by
    apply (f.ker_eq_bot_iff).mp
    apply bot_unique
    intro x hx
    rcases realSL2_mem_center_cases (hcent hx) with rfl | rfl
    · exact Subgroup.one_mem _
    · exact (hz hx).elim
  let e := MulEquiv.ofBijective f ⟨hi, hs⟩
  have he : Continuous e.symm := by
    apply continuous_def.mpr
    intro s hs'
    change IsOpen (e.toEquiv.symm ⁻¹' s)
    rw [← e.toEquiv.image_eq_preimage_symm]
    exact hf.isOpenMap s hs'
  exact ⟨⟨e, hf.continuous, he⟩, rfl⟩
end
open LieAlgebra LieAlgebra.Orthogonal Matrix Module RealCoveringGroup
open scoped ContDiff Manifold
attribute [local instance] LieRing.ofAssociativeRing

/-- The rank-one matrix Lie algebra of type B has dimension at most three. -/
theorem typeB_finrank_le_three_rank_one : Module.finrank ℝ (typeB (Fin 1) ℝ) ≤ 3 := by
  letI : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num); let U := Unit ⊕ Fin 1
  let I := U ⊕ Fin 1; let D : Matrix I I ℝ := indefiniteDiagonal U (Fin 1) ℝ
  let L := so' U (Fin 1) ℝ; let e : I ≃ Fin 3 := Fintype.equivOfCardEq (by simp [I, U])
  let B : L →ₗ[ℝ] Matrix I I ℝ := (LinearMap.mulLeft ℝ D).comp L.incl.toLinearMap
  have hDTranspose : Dᵀ = D := Matrix.diagonal_transpose _
  have hD : D * D = 1 := by
    let d : I → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
    change Matrix.diagonal d * Matrix.diagonal d = 1
    rw [Matrix.diagonal_mul_diagonal]
    have hd : (fun i ↦ d i * d i) = (fun _ ↦ (1 : ℝ)) := by
      funext i; cases i <;> norm_num [d]
    rw [hd, Matrix.diagonal_one]
  have hskew (x : L) : (B x)ᵀ = -(B x) := by
    have hx := x.property
    have hx' : x.valᵀ * D = D * (-x.val) := by
      simpa only [L, so', mem_skewAdjointMatricesLieSubalgebra,
        mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint,
        Matrix.IsAdjointPair] using hx
    change (D * x.val)ᵀ = -(D * x.val); rw [Matrix.transpose_mul, hDTranspose, hx', mul_neg]
  have hdiag (x : L) (j : I) : B x j j = 0 := by
    have h := congrArg (fun A : Matrix I I ℝ ↦ A j j) (hskew x)
    change B x j j = -B x j j at h; linarith
  have hrefl (x : L) (i j : I) : B x j i = -B x i j :=
    congrArg (fun A : Matrix I I ℝ ↦ A i j) (hskew x)
  let pick (i j : Fin 3) : L →ₗ[ℝ] ℝ :=
    (LinearMap.proj (e.symm j)).comp ((LinearMap.proj (e.symm i)).comp B)
  let T : L →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.pi ![pick 0 1, pick 0 2, pick 1 2]
  have hT : Function.Injective T := by
    intro x y h; have h01 : B x (e.symm 0) (e.symm 1) = B y (e.symm 0) (e.symm 1) := congrFun h 0
    have h02 : B x (e.symm 0) (e.symm 2) = B y (e.symm 0) (e.symm 2) := congrFun h 1
    have h12 : B x (e.symm 1) (e.symm 2) = B y (e.symm 1) (e.symm 2) := congrFun h 2
    have hxy : B x = B y := by
      apply Matrix.ext; intro i j; obtain ⟨i, rfl⟩ := e.symm.surjective i
      obtain ⟨j, rfl⟩ := e.symm.surjective j
      fin_cases i <;> fin_cases j <;> grind
    apply Subtype.ext
    have hx : D * (B x) = x.val := by change D * (D * x.val) = _; rw [← mul_assoc, hD, one_mul]
    have hy : D * (B y) = y.val := by change D * (D * y.val) = _; rw [← mul_assoc, hD, one_mul]
    rw [← hx, ← hy, hxy]
  let eB : typeB (Fin 1) ℝ ≃ₗ⁅ℝ⁆ L := typeBEquivSo' (Fin 1) ℝ
  rw [eB.toLinearEquiv.finrank_eq]; simpa using LinearMap.finrank_le_finrank_of_injective hT

end Langlands.RealCoveringGroups
