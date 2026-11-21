import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteWeylSign
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteRankTwoRelations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteSimplyLacedRankTwo

/-! # Duality and rank-two sign exclusion -/

noncomputable section

open RootPairing

namespace Langlands.RealCoveringGroups

variable {ι M N V : Type*} [AddCommGroup M] [Module ℝ M]
  [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N)
  [FiniteDimensional ℝ M]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- For a pair of involutions satisfying the length-three braid relation,
the simultaneous negative eigenspace is nonzero on a finite-dimensional
space precisely when it is nonzero on the dual space.

Blueprint: unitary_shimura.petite_rank_two_relations
-/
theorem containsRootPairSign_dual_iff_of_braid
    (σ : Representation ℂ P.weylGroup V) (i j : ι)
    (hb : weylGroup.ofIdx P i * weylGroup.ofIdx P j * weylGroup.ofIdx P i =
      weylGroup.ofIdx P j * weylGroup.ofIdx P i * weylGroup.ofIdx P j) :
    ContainsRootPairSign P σ.dual i j ↔ ContainsRootPairSign P σ i j := by
  let u := weylGroup.ofIdx P i
  let v := weylGroup.ofIdx P j
  let s := σ u
  let t := σ v
  have hs : s * s = 1 := by
    change σ u * σ u = 1
    rw [← map_mul, weylGroup.ofIdx_mul_self, map_one]
  have ht : t * t = 1 := by
    change σ v * σ v = 1
    rw [← map_mul, weylGroup.ofIdx_mul_self, map_one]
  have hst : s * t * s = t * s * t := by
    simpa only [map_mul, s, t, u, v] using congrArg σ hb
  have hu : σ.dual u = s.dualMap := by
    rw [Representation.dual_apply, weylGroup.ofIdx_inv_eq]
    rfl
  have hv : σ.dual v = t.dualMap := by
    rw [Representation.dual_apply, weylGroup.ofIdx_inv_eq]
    rfl
  have hs' : σ.dual u * σ.dual u = 1 := by rw [← map_mul, weylGroup.ofIdx_mul_self, map_one]
  have ht' : σ.dual v * σ.dual v = 1 := by rw [← map_mul, weylGroup.ofIdx_mul_self, map_one]
  have hst' : σ.dual u * σ.dual v * σ.dual u = σ.dual v * σ.dual u * σ.dual v := by
    simpa only [map_mul, u, v] using congrArg σ.dual hb
  let p : Module.End ℂ V := 1 - s - t + s * t + t * s - s * t * s
  have hp : p.dualMap = 1 - σ.dual u - σ.dual v + σ.dual u * σ.dual v +
      σ.dual v * σ.dual u - σ.dual u * σ.dual v * σ.dual u := by
    apply LinearMap.ext
    intro l
    apply LinearMap.ext
    intro x
    rw [hu, hv]
    simp only [p, LinearMap.dualMap_apply, LinearMap.sub_apply, LinearMap.add_apply,
      Module.End.mul_apply, Module.End.one_apply, map_add, map_sub]
    abel
  have hinj : Function.Injective (fun f : Module.End ℂ V ↦ f.dualMap) := by
    intro f g h
    apply LinearMap.ext
    intro x
    apply (Module.evalEquiv ℂ V).injective
    apply LinearMap.ext
    intro l
    exact DFunLike.congr_fun (DFunLike.congr_fun h l) x
  have hzero : p.dualMap = 0 ↔ p = 0 := by
    have hz : (0 : Module.End ℂ V).dualMap = 0 := by ext l x; simp
    rw [← hz, hinj.eq_iff]
  rw [containsRootPairSign_iff_exists_negative_eigenvector,
    containsRootPairSign_iff_exists_negative_eigenvector]
  change (∃ l : Module.Dual ℂ V, l ≠ 0 ∧ σ.dual u l = -l ∧ σ.dual v l = -l) ↔
    ∃ x : V, x ≠ 0 ∧ s x = -x ∧ t x = -x
  have h₁ := rankTwo_alternating_sum_eq_zero_iff (σ.dual u) (σ.dual v) hs' ht' hst'
  have h₂ := rankTwo_alternating_sum_eq_zero_iff s t hs ht hst
  have heq := h₁.symm.trans ((hp ▸ hzero).trans h₂)
  have hneg := not_congr heq
  push Not at hneg
  exact ⟨fun ⟨l, hl, h₁, h₂⟩ ↦ by
      obtain ⟨x, hx₁, hx₂, hx⟩ := hneg.mp ⟨l, h₁, h₂, hl⟩
      exact ⟨x, hx, hx₁, hx₂⟩,
    fun ⟨x, hx, h₁, h₂⟩ ↦ by
      obtain ⟨l, hl₁, hl₂, hl⟩ := hneg.mpr ⟨x, h₁, h₂, hx⟩
      exact ⟨l, hl, hl₁, hl₂⟩⟩

/-- In a reduced crystallographic root system with one root length,
petiteness is preserved by taking the dual.

Blueprint: unitary_shimura.petite_rank_two_relations
-/
theorem isPetiteWeylRepresentation_dual_iff_of_equal_rootLengths
    [Fintype ι] [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (B : P.InvariantForm)
    (hlen : ∀ i j, B.form (P.root i) (P.root i) = B.form (P.root j) (P.root j))
    (b : P.Base) (σ : Representation ℂ P.weylGroup V) :
    IsPetiteWeylRepresentation P b σ.dual ↔ IsPetiteWeylRepresentation P b σ := by
  have hempty := isEmpty_embeddedG2_of_equal_rootLengths P B hlen
  have heq (i j : ι) (h : AreAdjacentRoots P i j) :
      ContainsRootPairSign P σ.dual i j ↔ ContainsRootPairSign P σ i j :=
    containsRootPairSign_dual_iff_of_braid P σ i j
      (weylGroup_braid_of_odd_pairingIn P B hlen i j
        ((not_even_pairingIn_iff_areAdjacentRoots P B hlen i j).mpr h))
  refine ⟨fun h ↦ ⟨?_, fun S ↦ isEmptyElim S⟩, fun h ↦ ⟨?_, fun S ↦ isEmptyElim S⟩⟩
  · exact fun i hi j hj ha ↦ (not_congr (heq i j ha)).mp (h.1 i hi j hj ha)
  · exact fun i hi j hj ha ↦ (not_congr (heq i j ha)).mpr (h.1 i hi j hj ha)

end Langlands.RealCoveringGroups
