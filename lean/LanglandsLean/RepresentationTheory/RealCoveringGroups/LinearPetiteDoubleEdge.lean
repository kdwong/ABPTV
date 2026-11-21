import LanglandsLean.RepresentationTheory.RealCoveringGroups.LinearPetiteRotation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationGeneration

/-! # Exclusion of sign for a double edge -/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

section Endomorphisms

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private theorem shiftedEigenvector (A U : Module.End ℂ V) (c a : ℂ) (v : V)
    (h : ⁅A, U⁆ = c • U) (hv : A v = a • v) :
    A (U v) = (a + c) • U v := by
  have he := DFunLike.congr_fun h v
  change A (U v) - U (A v) = c • U v at he
  rw [hv, map_smul] at he
  rw [add_smul, add_comm, ← he, sub_add_cancel]

private theorem eq_zero_of_forbidden_eigenvalue (A : Module.End ℂ V) (a : ℂ)
    (h : ¬ A.HasEigenvalue a) (v : V) (hv : A v = a • v) : v = 0 := by
  by_contra hn
  exact h (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hv, hn⟩)

private def twoWeightProjection (A : Module.End ℂ V) (s : ℂ) (v : V) : V :=
  (1 / 4 : ℂ) • ((2 : ℂ) • v + s • A v)

private theorem twoWeightProjection_sum (A : Module.End ℂ V) (v : V) :
    v = twoWeightProjection A 1 v + twoWeightProjection A (-1) v := by
  dsimp only [twoWeightProjection]
  module

private theorem twoWeightProjection_eigen (A : Module.End ℂ V) (s : ℂ) (hs : s * s = 1)
    (v : V) (hv : A (A v) = (4 : ℂ) • v) :
    A (twoWeightProjection A s v) = (2 * s : ℂ) • twoWeightProjection A s v := by
  simp only [twoWeightProjection, map_smul, map_add, hv, smul_add, smul_smul]
  have h : (2 * s * (1 / 4 * s) : ℂ) = 1 / 2 := by
    calc
      _ = (1 / 2) * (s * s) := by ring
      _ = _ := by rw [hs, mul_one]
  rw [h]
  module

private theorem commute_twoWeightProjection (A B : Module.End ℂ V) (h : Commute A B)
    (s : ℂ) (v : V) :
    A (twoWeightProjection B s v) = twoWeightProjection B s (A v) := by
  have hh := DFunLike.congr_fun h.eq v
  change A (B v) = B (A v) at hh
  simp only [twoWeightProjection, map_smul, map_add, hh]

set_option maxHeartbeats 1300000 in
/-- For the short generator and the two signed long generators of a compact
double-edge subsystem, the spectral bound excludes a common vector of
squared imaginary eigenvalue four.

Blueprint: unitary_shimura.linear_petite_double_edge
-/
theorem eq_zero_of_compactDoubleEdge_squared_eigenvalues (A B C : Module.End ℂ V)
    (hBC : Commute B C) (hcentral : ⁅B + C, A⁆ = 0)
    (hB : ⁅B, ⁅B, A⁆⁆ = A)
    (hBp : ¬ B.HasEigenvalue 3) (hBm : ¬ B.HasEigenvalue (-3))
    (hCp : ¬ C.HasEigenvalue 3) (hCm : ¬ C.HasEigenvalue (-3))
    (hDp : ¬ (B - C).HasEigenvalue 4) (hDm : ¬ (B - C).HasEigenvalue (-4))
    (v : V) (hAv : A (A v) = (4 : ℂ) • v) (hBv : B (B v) = (4 : ℂ) • v)
    (hCv : C (C v) = (4 : ℂ) • v) : v = 0 := by
  let U := A + ⁅B, A⁆
  let L := A - ⁅B, A⁆
  have hU : ⁅B, U⁆ = U := by simp only [U, lie_add, hB, add_comm]
  have hL : ⁅B, L⁆ = -L := by rw [show L = A - ⁅B, A⁆ from rfl, lie_sub, hB, neg_sub]
  have hC : ⁅C, A⁆ = -⁅B, A⁆ := by
    rw [add_lie, add_eq_zero_iff_eq_neg'] at hcentral
    exact hcentral
  have hCU : ⁅C, U⁆ = -U := by
    have h : ⁅C, ⁅B, A⁆⁆ = -A := by
      rw [leibniz_lie, show ⁅C, B⁆ = 0 from sub_eq_zero.mpr hBC.symm.eq, zero_lie,
        zero_add, hC, lie_neg, hB]
    rw [show U = A + ⁅B, A⁆ from rfl, lie_add, hC, h, neg_add_rev]
  have hCL : ⁅C, L⁆ = L := by
    have h : ⁅C, ⁅B, A⁆⁆ = -A := by
      rw [leibniz_lie, show ⁅C, B⁆ = 0 from sub_eq_zero.mpr hBC.symm.eq, zero_lie,
        zero_add, hC, lie_neg, hB]
    rw [show L = A - ⁅B, A⁆ from rfl, lie_sub, hC, h, neg_sub_neg]
  have hA (x : V) : (1 / 2 : ℂ) • (U x + L x) = A x := by
    simp only [U, L, LinearMap.add_apply, LinearMap.sub_apply]
    module
  have hkill (x : V) (a b : ℂ) (hBx : B x = a • x) (hCx : C x = b • x)
      (ha : a = 2 ∨ a = -2) (hb : b = 2 ∨ b = -2) : A x = 0 := by
    have hBu := shiftedEigenvector B U 1 a x (by rw [hU, one_smul]) hBx
    have hBl := shiftedEigenvector B L (-1) a x (by rw [hL, neg_one_smul]) hBx
    have hCu := shiftedEigenvector C U (-1) b x (by rw [hCU, neg_one_smul]) hCx
    have hCl := shiftedEigenvector C L 1 b x (by rw [hCL, one_smul]) hCx
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · have hu := eq_zero_of_forbidden_eigenvalue B 3 hBp (U x) (by simpa only [show (2 : ℂ) + 1 = 3 by norm_num] using hBu)
      have hl := eq_zero_of_forbidden_eigenvalue C 3 hCp (L x) (by simpa only [show (2 : ℂ) + 1 = 3 by norm_num] using hCl)
      rw [← hA x, hu, hl, add_zero, smul_zero]
    · have hd : (B - C) x = (4 : ℂ) • x := by
        rw [LinearMap.sub_apply, hBx, hCx, ← sub_smul]
        norm_num
      rw [eq_zero_of_forbidden_eigenvalue _ 4 hDp x hd, map_zero]
    · have hd : (B - C) x = (-4 : ℂ) • x := by
        rw [LinearMap.sub_apply, hBx, hCx, ← sub_smul]
        norm_num
      rw [eq_zero_of_forbidden_eigenvalue _ (-4) hDm x hd, map_zero]
    · have hu := eq_zero_of_forbidden_eigenvalue C (-3) hCm (U x) (by simpa only [show (-2 : ℂ) + (-1) = -3 by norm_num] using hCu)
      have hl := eq_zero_of_forbidden_eigenvalue B (-3) hBm (L x) (by simpa only [show (-2 : ℂ) + (-1) = -3 by norm_num] using hBl)
      rw [← hA x, hu, hl, add_zero, smul_zero]
  have hjoint (s t : ℂ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
      A (twoWeightProjection C t (twoWeightProjection B s v)) = 0 := by
    let x := twoWeightProjection B s v
    have hx : B x = (2 * s : ℂ) • x :=
      twoWeightProjection_eigen B s (by rcases hs with rfl | rfl <;> norm_num) v hBv
    have hxC : C (C x) = (4 : ℂ) • x := by
      rw [show x = twoWeightProjection B s v from rfl,
        commute_twoWeightProjection C B hBC.symm, commute_twoWeightProjection C B hBC.symm, hCv]
      simp only [twoWeightProjection, map_smul, smul_add, smul_smul]
      module
    refine hkill _ (2 * s) (2 * t) ?_ ?_ ?_ ?_
    · rw [commute_twoWeightProjection B C hBC, hx]
      change (1 / 4 : ℂ) • ((2 : ℂ) • ((2 * s) • x) + t • C ((2 * s) • x)) =
        (2 * s) • ((1 / 4 : ℂ) • ((2 : ℂ) • x + t • C x))
      rw [map_smul]
      module
    · exact twoWeightProjection_eigen C t (by rcases ht with rfl | rfl <;> norm_num) x hxC
    · rcases hs with rfl | rfl <;> norm_num
    · rcases ht with rfl | rfl <;> norm_num
  have hz (s : ℂ) (hs : s = 1 ∨ s = -1) : A (twoWeightProjection B s v) = 0 := by
    calc
      _ = A (twoWeightProjection C 1 (twoWeightProjection B s v) +
          twoWeightProjection C (-1) (twoWeightProjection B s v)) :=
        congrArg A (twoWeightProjection_sum C _)
      _ = 0 := by rw [map_add, hjoint s 1 hs (Or.inl rfl), hjoint s (-1) hs (Or.inr rfl), add_zero]
  have ha₀ : A v = 0 := by
    calc
      _ = A (twoWeightProjection B 1 v + twoWeightProjection B (-1) v) :=
        congrArg A (twoWeightProjection_sum B v)
      _ = 0 := by rw [map_add, hz 1 (Or.inl rfl), hz (-1) (Or.inr rfl), add_zero]
  rw [ha₀, map_zero, eq_comm, smul_eq_zero] at hAv
  exact hAv.resolve_left (by norm_num)

end Endomorphisms


section Curves

variable {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [FiniteDimensional ℝ E] [I.Boundaryless] [LieGroup I ∞ K] [T2Space K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- For the compact double-edge subsystem, common negative quarter-rotation
eigenvectors vanish at level two when the signed long rotations satisfy
the specified conjugacy and bracket relations.

Blueprint: unitary_shimura.linear_petite_double_edge
-/
theorem eq_zero_of_compactDoubleEdge_quarterRotations_neg
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (α β γ : ℝ → K)
    (hα : ContMDiff 𝓘(ℝ, ℝ) I ∞ α) (hβ : ContMDiff 𝓘(ℝ, ℝ) I ∞ β)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hα₀ : α 0 = 1) (hβ₀ : β 0 = 1) (hγ₀ : γ 0 = 1)
    (ha : ∀ s t, α (s + t) = α s * α t) (hb : ∀ s t, β (s + t) = β s * β t)
    (hc : ∀ s t, γ (s + t) = γ s * γ t)
    (hαp : α (2 * Real.pi) = 1) (hβp : β (2 * Real.pi) = 1)
    (hαl : ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator α hα₀)).HasEigenvalue z → ‖z‖ ≤ 2)
    (hβl : ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator β hβ₀)).HasEigenvalue z → ‖z‖ ≤ 2)
    (hconj : ∀ t, γ t = α (Real.pi / 2) * β t * (α (Real.pi / 2))⁻¹)
    (u : K) (hdiff : ∀ t, β t * γ (-t) = u * α t * u⁻¹)
    (hbr : let X := rootCompactGenerator (I := I) α hα₀
           let Y := rootCompactGenerator (I := I) β hβ₀
           let Z := rootCompactGenerator (I := I) γ hγ₀
           ⁅Y, Z⁆ = 0 ∧ ⁅Y + Z, X⁆ = 0 ∧ ⁅Y, ⁅Y, X⁆⁆ = -X)
    (v : V) (hαv : ρ (α (Real.pi / 2)) v = -v) (hβv : ρ (β (Real.pi / 2)) v = -v) :
    v = 0 := by
  let X := rootCompactGenerator (I := I) α hα₀
  let Y := rootCompactGenerator (I := I) β hβ₀
  let Z := rootCompactGenerator (I := I) γ hγ₀
  let D := finiteRepresentationDifferential hV ρ hρ
  let J := imaginaryFiniteRepresentationDifferential hV ρ hρ
  let A := J X
  let B := J Y
  let C := J Z
  have hJ (T : GroupLieAlgebra I K) : J T = Complex.I • D T :=
    LinearMap.ext (fun w ↦ imaginaryFiniteRepresentationDifferential_apply hV ρ hρ T w)
  have hmap (T U : GroupLieAlgebra I K) : D ⁅T, U⁆ = ⁅D T, D U⁆ :=
    finiteRepresentationDifferential_map_lie hV ρ hρ T U
  have htwo (T U : GroupLieAlgebra I K) : ⁅J T, J U⁆ = -D ⁅T, U⁆ := by
    rw [hJ, hJ, smul_lie, lie_smul, smul_smul, Complex.I_mul_I, neg_one_smul, hmap]
  have hBC : Commute B C := by
    apply sub_eq_zero.mp
    change ⁅J Y, J Z⁆ = 0
    rw [htwo, hbr.1, map_zero, neg_zero]
  have hcentral : ⁅B + C, A⁆ = 0 := by
    have hsum : J (Y + Z) = B + C := by
      rw [hJ, map_add, smul_add, ← hJ, ← hJ]
    change ⁅B + C, J X⁆ = 0
    rw [← hsum, htwo, hbr.2.1, map_zero, neg_zero]
  have hB : ⁅B, ⁅B, A⁆⁆ = A := by
    change ⁅J Y, ⁅J Y, J X⁆⁆ = J X
    rw [htwo, hJ, lie_neg, smul_lie, ← hmap, hbr.2.2, map_neg, smul_neg, neg_neg, ← hJ]
  have hinv (g : K) (w : V) : ρ g⁻¹ (ρ g w) = w := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have hconjAct (η ζ : ℝ → K) (g : K)
      (h : ∀ t, ζ t = g * η t * g⁻¹) (t : ℝ) (w : V) :
      ρ g (ρ (η t) w) = ρ (ζ t) (ρ g w) := by
    simp only [h, map_mul, Module.End.mul_apply, hinv]
  have hC (w : V) : ρ (α (Real.pi / 2)) (B w) = C (ρ (α (Real.pi / 2)) w) :=
    imaginaryFiniteRepresentationDifferential_intertwines_of_curves
      hV hV ρ ρ hρ hρ β γ hβ hγ hβ₀ hγ₀ _ (hconjAct β γ _ hconj) w
  let η (t : ℝ) := β t * γ (-t)
  have hη : ContMDiff 𝓘(ℝ, ℝ) I ∞ η := hβ.mul (hγ.comp contDiff_neg.contMDiff)
  have hη₀ : η 0 = 1 := by simp [η, hβ₀, hγ₀]
  have hgen : rootCompactGenerator (I := I) η hη₀ = Y - Z := by
    have hγrev : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t ↦ γ (-t)) := hγ.comp contDiff_neg.contMDiff
    have hγrev₀ : γ (-(0 : ℝ)) = 1 := by simpa using hγ₀
    have hm := mfderiv_mul_at_zero_apply hβ hγrev hβ₀ hγrev₀ (1 : ℝ)
    change rootCompactGenerator (I := I) η hη₀ = Y +
      rootCompactGenerator (I := I) (fun t ↦ γ (-t)) hγrev₀ at hm
    rw [rootCompactGenerator_reverse γ hγ hγ₀, ← sub_eq_add_neg] at hm
    exact hm
  have hηDiff : J (rootCompactGenerator (I := I) η hη₀) = B - C := by
    rw [hgen, hJ, map_sub, smul_sub, ← hJ, ← hJ]
  have hD (w : V) : ρ u (A w) = (B - C) (ρ u w) := by
    have h := imaginaryFiniteRepresentationDifferential_intertwines_of_curves
      hV hV ρ ρ hρ hρ α η hα hη hα₀ hη₀ _ (hconjAct α η u hdiff) w
    change ρ u (A w) = J (rootCompactGenerator (I := I) η hη₀) (ρ u w) at h
    rwa [hηDiff] at h
  have hbound (T U : Module.End ℂ V) (g : K)
      (h : ∀ w, ρ g (T w) = U (ρ g w))
      (hl : ∀ z, T.HasEigenvalue z → ‖z‖ ≤ 2) (z : ℂ) (hz : U.HasEigenvalue z) :
      ‖z‖ ≤ 2 := by
    obtain ⟨w, hw, hw₀⟩ := hz.exists_hasEigenvector
    let x := ρ g⁻¹ w
    have hx : ρ g x = w := by simpa only [inv_inv, x] using hinv g⁻¹ w
    have hi : Function.Injective (ρ g) := (show Function.LeftInverse (ρ g⁻¹) (ρ g) from hinv g).injective
    apply hl z
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := x)
      ⟨Module.End.mem_eigenspace_iff.mpr (hi ?_), ?_⟩
    · rw [h, map_smul, hx]
      exact Module.End.mem_eigenspace_iff.mp hw
    · intro he
      apply hw₀
      rw [← hx, he, map_zero]
  have hCl : ∀ z, C.HasEigenvalue z → ‖z‖ ≤ 2 := hbound B C _ hC hβl
  have hDl : ∀ z, (B - C).HasEigenvalue z → ‖z‖ ≤ 2 := hbound A _ u hD hαl
  have hγp : γ (2 * Real.pi) = 1 := by rw [hconj, hβp, mul_one, mul_inv_cancel]
  have hγv : ρ (γ (Real.pi / 2)) v = -v := by
    have h := hconjAct β γ (α (Real.pi / 2)) hconj (Real.pi / 2) v
    rw [hβv, map_neg, hαv, neg_neg, map_neg] at h
    exact neg_eq_iff_eq_neg.mp h.symm
  apply eq_zero_of_compactDoubleEdge_squared_eigenvalues A B C hBC hcentral hB
  · intro h
    have hh := hβl 3 h
    norm_num at hh
  · intro h
    have hh := hβl (-3) h
    norm_num at hh
  · intro h
    have hh := hCl 3 h
    norm_num at hh
  · intro h
    have hh := hCl (-3) h
    norm_num at hh
  · intro h
    have hh := hDl 4 h
    norm_num at hh
  · intro h
    have hh := hDl (-4) h
    norm_num at hh
  · exact imaginaryDifferential_sq_apply_of_quarterRotation_neg hV ρ hρ α hα hα₀ ha hαp hαl v hαv
  · exact imaginaryDifferential_sq_apply_of_quarterRotation_neg hV ρ hρ β hβ hβ₀ hb hβp hβl v hβv
  · exact imaginaryDifferential_sq_apply_of_quarterRotation_neg hV ρ hρ γ hγ hγ₀ hc hγp hCl v hγv

end Curves

end Langlands.RealCoveringGroups
