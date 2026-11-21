import TauCeti.Algebra.Lie.Sl2.Spectrum
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.FieldTheory.Separable
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The real spectrum of a split Cartan in a finite-dimensional representation

The integral rank-one decomposition supplies real eigenspaces for the coroots.
Their joint eigenspaces span the representation and are eigenspaces for every
Cartan element. This also gives a real spectral decomposition of each matrix
exponential from the split Cartan.
-/

noncomputable section

open LieAlgebra LieModule Module.End Polynomial Matrix

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

private theorem semisimple_of_integral_eigenspaces {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] (f : Module.End ℝ V)
    (h : DirectSum.IsInternal fun z : ℤ ↦ f.eigenspace (z : ℝ)) :
    f.IsSemisimple := by
  classical
  let b := h.collectedBasis (fun z ↦ Module.finBasis ℝ (f.eigenspace (z : ℝ)))
  let j := b.indexEquiv (Module.finBasis ℝ V)
  let c := b.reindex j
  let w (i : Fin (Module.finrank ℝ V)) : ℝ := ((j.symm i).1 : ℤ)
  have hc (i : Fin (Module.finrank ℝ V)) : f (c i) = w i • c i := by
    exact mem_eigenspace_iff.mp (by
      simpa only [c, w, Module.Basis.reindex_apply] using h.collectedBasis_mem _ (j.symm i))
  let s : Finset ℝ := Finset.univ.image w
  let p : ℝ[X] := ∏ z ∈ s, (X - C z)
  have hp : p.Separable := separable_prod_X_sub_C_iff'.mpr (fun _ _ _ _ h ↦ h)
  apply isSemisimple_of_squarefree_aeval_eq_zero hp.squarefree
  apply c.ext
  intro i
  rw [aeval_apply_of_mem_apply_eq_smul (hc i), LinearMap.zero_apply]
  have hz : p.eval (w i) = 0 := by
    simp only [p, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (Finset.mem_image_of_mem w (Finset.mem_univ i)) (sub_self _)
  rw [hz, zero_smul]

/-- Each element of a split Cartan acts diagonalizably over the real numbers
in every finite-dimensional real representation of the ambient Lie algebra
with nondegenerate Killing form.

Blueprint: unitary_shimura.symplectic_compact_cartan
-/
theorem iSup_eigenspace_toEnd_eq_top_of_splitCartan
    {L V : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [IsKilling ℝ L] [AddCommGroup V] [Module ℝ V] [LieRingModule L V] [LieModule ℝ L V]
    [FiniteDimensional ℝ V]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L] (H : a) :
    (⨆ t : ℝ, (toEnd ℝ L V (H : L)).eigenspace t) = ⊤ := by
  classical
  let d := toEnd ℝ L V
  let c (α : a.root) : a := IsKilling.coroot α.1
  let f (α : a.root) : Module.End ℝ V := d (c α : L)
  have hs (α : a.root) : (f α).IsSemisimple ∧ (⨆ t : ℝ, (f α).eigenspace t) = ⊤ := by
    have hα : α.1.IsNonZero := a.isNonZero_coe_root α
    obtain ⟨h, e, g, ht, he, hg⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
    have hh : h = (c α : L) := ht.h_eq_coroot hα he hg
    have hT := TauCeti.isInternal_eigenspace_toEnd_intCast (K := ℝ) (L := L) (M := V) ht
    have hspan := TauCeti.iSup_eigenspace_toEnd_eq_top (K := ℝ) (L := L) (M := V) ht
    rw [hh] at hT hspan
    exact ⟨semisimple_of_integral_eigenspaces (f α) hT, hspan⟩
  have hcomm (α β : a.root) : Commute (f α) (f β) := by
    change Commute (d (c α : L)) (d (c β : L))
    rw [commute_iff_lie_eq, ← d.map_lie]
    have h : ⁅(c α : L), (c β : L)⁆ = 0 := by
      simpa only [LieSubalgebra.coe_bracket, ZeroMemClass.coe_zero] using
        congrArg (fun x : a ↦ (x : L)) (trivial_lie_zero a a (c α) (c β))
    rw [h, map_zero]
  let W (χ : a.root → ℝ) : Submodule ℝ V := ⨅ α, (f α).eigenspace (χ α)
  have hW : ⨆ χ, W χ = ⊤ := by
    have h := iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo f
      (fun α β t ↦ mapsTo_maxGenEigenspace_of_comm (hcomm β α) t)
      (fun α ↦ ((hs α).1.iSup_maxGenEigenspace_eq_top_iff).mpr (hs α).2)
    simpa only [W, fun α t ↦ (hs α).1.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace t]
      using h
  have hspan : Submodule.span ℝ (Set.range c) = ⊤ :=
    RootPairing.IsRootSystem.span_coroot_eq_top (P := IsKilling.rootSystem a)
  apply top_unique
  rw [← hW]
  refine iSup_le fun χ v hv ↦ ?_
  have hχ (Y : a) : ∃ t : ℝ, d (Y : L) v = t • v := by
    have hY : Y ∈ Submodule.span ℝ (Set.range c) := by
      rw [hspan]
      exact Submodule.mem_top
    induction hY using Submodule.span_induction with
    | mem Y hY =>
      obtain ⟨α, rfl⟩ := hY
      exact ⟨χ α, mem_eigenspace_iff.mp ((iInf_le (fun β ↦ (f β).eigenspace (χ β)) α) hv)⟩
    | zero => exact ⟨0, by simp⟩
    | add Y Z _ _ hY hZ =>
      obtain ⟨s, hs⟩ := hY
      obtain ⟨t, ht⟩ := hZ
      refine ⟨s + t, ?_⟩
      change d ((Y : L) + (Z : L)) v = _
      rw [map_add, LinearMap.add_apply, hs, ht, add_smul]
    | smul t Y _ hY =>
      obtain ⟨s, hs⟩ := hY
      refine ⟨t * s, ?_⟩
      change d (t • (Y : L)) v = _
      rw [map_smul, LinearMap.smul_apply, hs, smul_smul]
  obtain ⟨t, ht⟩ := hχ H
  exact (le_iSup (fun t : ℝ ↦ (d (H : L)).eigenspace t) t) (mem_eigenspace_iff.mpr ht)

open scoped Matrix.Norms.Operator

/-- Exponentiation preserves the spanning property of the real eigenspaces
of a real matrix.

Blueprint: unitary_shimura.symplectic_compact_cartan
-/
theorem iSup_eigenspace_toLin'_exp_eq_top {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ)
    (h : (⨆ t : ℝ, eigenspace (Matrix.toLin' A) t) = ⊤) :
    (⨆ t : ℝ, eigenspace (Matrix.toLin' (NormedSpace.exp A)) t) = ⊤ := by
  let M := Matrix ι ι ℝ
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  apply top_unique
  rw [← h]
  refine iSup_le fun t v hv ↦ ?_
  have ht : A *ᵥ v = t • v := mem_eigenspace_iff.mp hv
  have hp (k : ℕ) : A ^ k *ᵥ v = t ^ k • v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, ht, smul_smul, pow_succ]
  let L : M →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun B ↦ B *ᵥ v
      map_add' := fun B C ↦ Matrix.add_mulVec B C v
      map_smul' := fun a B ↦ Matrix.smul_mulVec a B v }
  have hA := L.toContinuousLinearMap.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A)
  have ht' := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) t).smul_const v
  change HasSum (fun k : ℕ ↦ (((k.factorial : ℝ)⁻¹) • A ^ k) *ᵥ v)
    (NormedSpace.exp A *ᵥ v) at hA
  simp only [Matrix.smul_mulVec, hp, smul_smul] at hA
  have he : NormedSpace.exp A *ᵥ v = Real.exp t • v := by
    simpa only [← Real.exp_eq_exp_ℝ] using hA.unique ht'
  exact (le_iSup (fun a : ℝ ↦ eigenspace (Matrix.toLin' (NormedSpace.exp A)) a)
    (Real.exp t)) (mem_eigenspace_iff.mpr he)

end Langlands.RealCoveringGroups
