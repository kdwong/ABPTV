import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# The level-two bound for compact rotations in type A₂

Home node: `unitary_shimura.linear_petite_rank_two`.

For infinitesimal rotations $X,Y$ about two coordinate axes of the compact
Lie algebra of type A₂, write $A=iX$ and $B=Y$. The compact bracket
relations give $[A,[A,B]]=B$ and $[B,[A,B]]=A$.
The operators $B+[A,B]$ and $B-[A,B]$ shift $A$-eigenvalues by $1$ and
$-1$, respectively. If $A$ has no eigenvalues $3,-3$, the relations
exclude a nonzero vector on which $A^2$ acts by $4$ and $B^2$ by $-4$.
-/

namespace Langlands.RealCoveringGroups

section LieAlgebra

variable {𝔤 : Type*} [LieRing 𝔤]

private theorem compact_double_bracket (e f u v : 𝔤)
    (heu : ⁅e, ⁅e, u⁆⁆ = 0) (hfv : ⁅f, ⁅f, v⁆⁆ = 0)
    (hev : ⁅e, v⁆ = 0) (hfu : ⁅f, u⁆ = 0)
    (hu : ⁅⁅e, f⁆, u⁆ = -u) (hv : ⁅⁅e, f⁆, v⁆ = v) :
    ⁅e - f, ⁅e - f, u - v⁆⁆ = -(u - v) := by
  have hu' : ⁅f, ⁅e, u⁆⁆ = u := by
    rw [lie_lie, hfu, lie_zero, zero_sub] at hu
    exact neg_inj.mp hu
  have hv' : ⁅e, ⁅f, v⁆⁆ = v := by
    rwa [lie_lie, hev, lie_zero, sub_zero] at hv
  simp only [sub_lie, lie_sub, heu, hfv, hev, hfu, hu', hv', sub_zero, zero_sub, lie_neg,
    neg_sub]
  abel

/-- For two simple root triples with the type $A_2$ Serre relations, the
compact generators given by the differences of positive and negative root
vectors satisfy the compact double-bracket relations.

Blueprint: unitary_shimura.linear_petite_rank_two
-/
theorem compactA2_double_brackets_of_serre (e f u v : 𝔤)
    (hev : ⁅e, v⁆ = 0) (hfu : ⁅f, u⁆ = 0)
    (heu : ⁅e, ⁅e, u⁆⁆ = 0) (hfv : ⁅f, ⁅f, v⁆⁆ = 0)
    (hue : ⁅u, ⁅u, e⁆⁆ = 0) (hvf : ⁅v, ⁅v, f⁆⁆ = 0)
    (hu : ⁅⁅e, f⁆, u⁆ = -u) (hv : ⁅⁅e, f⁆, v⁆ = v)
    (he : ⁅⁅u, v⁆, e⁆ = -e) (hf : ⁅⁅u, v⁆, f⁆ = f) :
    ⁅e - f, ⁅e - f, u - v⁆⁆ = -(u - v) ∧
      ⁅u - v, ⁅e - f, u - v⁆⁆ = e - f := by
  refine ⟨compact_double_bracket e f u v heu hfv hev hfu hu hv, ?_⟩
  have huf : ⁅u, f⁆ = 0 := by rw [← lie_skew, hfu, neg_zero]
  have hve : ⁅v, e⁆ = 0 := by rw [← lie_skew, hev, neg_zero]
  have h := compact_double_bracket u v e f hue hvf huf hve he hf
  calc
    _ = -⁅u - v, ⁅u - v, e - f⁆⁆ := by rw [← lie_skew (e - f) (u - v), lie_neg]
    _ = _ := by rw [h, neg_neg]

end LieAlgebra

attribute [local instance] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private theorem shifted_eigenvalue (A U : Module.End ℂ V) (c a : ℂ) (v : V)
    (h : ⁅A, U⁆ = c • U) (hv : A v = a • v) :
    A (U v) = (a + c) • U v := by
  have he := DFunLike.congr_fun h v
  change A (U v) - U (A v) = c • U v at he
  rw [hv, map_smul] at he
  rw [add_smul, add_comm, ← he, sub_add_cancel]

/-- The compact rank-two bracket relations and the absence of eigenvalues
three and minus three exclude a common vector of squared eigenvalues
four and minus four.

Blueprint: unitary_shimura.linear_petite_rank_two
-/
theorem eq_zero_of_compactA2_squared_eigenvalues (A B : Module.End ℂ V)
    (hA : ⁅A, ⁅A, B⁆⁆ = B) (hB : ⁅B, ⁅A, B⁆⁆ = A)
    (hp : ¬ A.HasEigenvalue 3) (hm : ¬ A.HasEigenvalue (-3))
    (v : V) (hAv : A (A v) = (4 : ℂ) • v) (hBv : B (B v) = (-4 : ℂ) • v) :
    v = 0 := by
  let R := B + ⁅A, B⁆
  let L := B - ⁅A, B⁆
  have hR : ⁅A, R⁆ = (1 : ℂ) • R := by
    rw [show R = B + ⁅A, B⁆ from rfl, lie_add, hA, one_smul, add_comm]
  have hL : ⁅A, L⁆ = (-1 : ℂ) • L := by
    rw [show L = B - ⁅A, B⁆ from rfl, lie_sub, hA, neg_one_smul, neg_sub]
  have hRL : ⁅R, L⁆ = -(A + A) := by
    calc
      ⁅R, L⁆ = -(⁅B, ⁅A, B⁆⁆ + ⁅B, ⁅A, B⁆⁆) := by
        dsimp [R, L]
        simp only [Ring.lie_def]
        noncomm_ring
      _ = _ := by rw [hB]
  have hsum : R + L = B + B := by dsimp [R, L]; abel
  let vp : V := (1 / 4 : ℂ) • (A v + (2 : ℂ) • v)
  let vm : V := (1 / 4 : ℂ) • ((2 : ℂ) • v - A v)
  have hsplit : vp + vm = v := by
    dsimp [vp, vm]
    module
  have hvp : A vp = (2 : ℂ) • vp := by
    dsimp [vp]
    rw [map_smul, map_add, map_smul, hAv]
    module
  have hvm : A vm = (-2 : ℂ) • vm := by
    dsimp [vm]
    rw [map_smul, map_sub, map_smul, hAv]
    module
  have hRp : R vp = 0 := by
    by_contra hn
    apply hp
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := R vp)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hn⟩
    convert shifted_eigenvalue A R 1 2 vp hR hvp using 1; norm_num
  have hLm : L vm = 0 := by
    by_contra hn
    apply hm
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := L vm)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hn⟩
    convert shifted_eigenvalue A L (-1) (-2) vm hL hvm using 1; norm_num
  have hp₁ : R (L vp) = (-4 : ℂ) • vp := by
    have he := DFunLike.congr_fun hRL vp
    change R (L vp) - L (R vp) = -(A vp + A vp) at he
    rw [hRp, map_zero, sub_zero, hvp] at he
    rw [he]
    module
  have hm₁ : L (R vm) = (-4 : ℂ) • vm := by
    have he := DFunLike.congr_fun hRL vm
    change R (L vm) - L (R vm) = -(A vm + A vm) at he
    rw [hLm, map_zero, zero_sub, neg_inj, hvm] at he
    rw [he]
    module
  have hp₂ : A (L (L vp)) = 0 := by
    have hp' : A (L vp) = (1 : ℂ) • L vp := by
      convert shifted_eigenvalue A L (-1) 2 vp hL hvp using 1; norm_num
    convert shifted_eigenvalue A L (-1) 1 (L vp) hL hp' using 1; norm_num
  have hm₂ : A (R (R vm)) = 0 := by
    have hm' : A (R vm) = (-1 : ℂ) • R vm := by
      convert shifted_eigenvalue A R 1 (-2) vm hR hvm using 1; norm_num
    convert shifted_eigenvalue A R 1 (-1) (R vm) hR hm' using 1; norm_num
  have hfour (u : V) :
      R (R u) + R (L u) + L (R u) + L (L u) = (4 : ℂ) • B (B u) := by
    have h := DFunLike.congr_fun (congrArg (fun T : Module.End ℂ V ↦ T * T) hsum) u
    simp only [Module.End.mul_apply, LinearMap.add_apply, map_add] at h
    calc
      _ = R (R u) + L (R u) + (R (L u) + L (L u)) := by abel
      _ = B (B u) + B (B u) + (B (B u) + B (B u)) := h
      _ = _ := by module
  have hp₃ : L (L vp) = (4 : ℂ) • (B (B vp) + vp) := by
    have h := hfour vp
    rw [hRp, map_zero, map_zero, zero_add, add_zero, hp₁] at h
    rw [smul_add, ← h]
    module
  have hm₃ : R (R vm) = (4 : ℂ) • (B (B vm) + vm) := by
    have h := hfour vm
    rw [hLm, map_zero, map_zero, add_zero, add_zero, hm₁] at h
    rw [smul_add, ← h]
    module
  have hh : L (L vp) + R (R vm) = (-12 : ℂ) • v := by
    rw [hp₃, hm₃, ← smul_add]
    rw [show B (B vp) + vp + (B (B vm) + vm) = B (B (vp + vm)) + (vp + vm) by
      simp only [map_add]
      abel]
    rw [hsplit, hBv]
    module
  have hz := congrArg A hh
  rw [map_add, hp₂, hm₂, add_zero, map_smul] at hz
  have hzero : A v = 0 := (smul_eq_zero.mp hz.symm).resolve_left (by norm_num)
  rw [hzero, map_zero] at hAv
  exact (smul_eq_zero.mp hAv.symm).resolve_left (by norm_num)

end Langlands.RealCoveringGroups

