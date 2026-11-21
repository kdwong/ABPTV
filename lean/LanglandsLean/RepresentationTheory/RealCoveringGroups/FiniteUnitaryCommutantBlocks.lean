import LanglandsLean.RepresentationTheory.RealCoveringGroups.ContinuousUnitaryIntertwiners
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.Tactic

/-!
# Blocks of the actual bounded commutant of a finite unitary sum

The algebra is the existing centralizer of the original bounded subgroup
operators. Coordinate projection and inclusion identify its blocks with
the existing continuous intertwining maps of the original coordinate
actions. Finite summation is the actual inverse. Continuous Schur derives
finite dimensionality of every block and of the original centralizer.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped BigOperators

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8500000 in
/-- The actual bounded commutant is linearly equivalent to the product
of its original continuous-intertwiner blocks. Its finite dimensionality
is derived from the original topologically irreducible unitary actions.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_finite_unitary_commutant_block_equiv
    {H I : Type*} [Group H] [Fintype I] [DecidableEq I]
    (W : I → Type*) [∀ i, NormedAddCommGroup (W i)]
    [∀ i, InnerProductSpace ℂ (W i)] [∀ i, CompleteSpace (W i)] [∀ i, Nontrivial (W i)]
    (κ : ∀ i, ContRepresentation ℂ H (W i))
    (hκ : ∀ i h v w, inner ℂ (κ i h v) (κ i h w) = inner ℂ v w)
    (hirr : ∀ i, ∀ S : Submodule ℂ (W i), IsClosed (S : Set (W i)) →
      (∀ h v, v ∈ S → κ i h v ∈ S) → S = ⊥ ∨ S = ⊤)
    (σ : ContRepresentation ℂ H (PiLp 2 W))
    (hσ : ∀ (h : H) (u : PiLp 2 W) (i : I), (σ h u) i = κ i h (u i)) :
    let B := Subalgebra.centralizer ℂ (Set.range σ)
    let M := ∀ p : I × I, ContIntertwiningMap (κ p.2) (κ p.1)
    let c := PiLp.continuousLinearEquiv 2 ℂ W
    ∃ e : B ≃ₗ[ℂ] M,
      (∀ (A : B) (p : I × I) (w : W p.2),
        e A p w = ((A : PiLp 2 W →L[ℂ] PiLp 2 W) (c.symm (Pi.single p.2 w))) p.1) ∧
      (∀ (T : M) (u : PiLp 2 W), (e.symm T : PiLp 2 W →L[ℂ] PiLp 2 W) u =
        ∑ p : I × I, c.symm (Pi.single p.1 (T p (u p.2)))) ∧
      Module.Finite ℂ B := by
  classical
  dsimp only
  let U := PiLp 2 W
  let B := Subalgebra.centralizer ℂ (Set.range σ)
  let M := ∀ p : I × I, ContIntertwiningMap (κ p.2) (κ p.1)
  let c := PiLp.continuousLinearEquiv 2 ℂ W
  let inc : ∀ i, W i →L[ℂ] U := fun i ↦
    c.symm.toContinuousLinearMap.comp (ContinuousLinearMap.single i)
  let ev : ∀ i, U →L[ℂ] W i := fun i ↦
    (ContinuousLinearMap.proj i).comp c.toContinuousLinearMap
  have hinc (i : I) (w : W i) (j : I) : inc i w j = Pi.single i w j := rfl
  have hev (i : I) (u : U) : ev i u = u i := rfl
  have hsum (u : U) : (∑ i : I, inc i (u i)) = u := by
    ext j
    simp [inc, c, Pi.single_apply]
  have hinccov (h : H) (i : I) (w : W i) : σ h (inc i w) = inc i (κ i h w) := by
    ext j
    rw [hσ, hinc, hinc]
    by_cases hji : j = i
    · subst j
      simp only [Pi.single_eq_same]
    · simp only [Pi.single_eq_of_ne hji, map_zero]
  have hcomm (A : B) (h : H) (u : U) : A.val (σ h u) = σ h (A.val u) := by
    have hA := Subalgebra.mem_centralizer_iff.mp A.property (σ h) ⟨h, rfl⟩
    exact (congrArg (fun T : U →L[ℂ] U ↦ T u) hA).symm
  let block : B →ₗ[ℂ] M := {
    toFun := fun A p ↦ {
      toContinuousLinearMap := (ev p.1).comp (A.val.comp (inc p.2))
      isIntertwining' := fun h ↦ by
        ext w
        change ev p.1 (A.val (inc p.2 (κ p.2 h w))) =
          κ p.1 h (ev p.1 (A.val (inc p.2 w)))
        rw [← hinccov, hcomm, hev, hσ, hev] }
    map_add' := fun A D ↦ by
      funext p
      apply ContIntertwiningMap.ext
      ext w
      simp only [ContinuousLinearMap.comp_apply, map_add, Subalgebra.coe_add]
    map_smul' := fun z A ↦ by
      funext p
      apply ContIntertwiningMap.ext
      ext w
      simp only [ContinuousLinearMap.comp_apply, map_smul, Subalgebra.coe_smul,
        RingHom.id_apply] }
  let assemble : M →ₗ[ℂ] B := {
    toFun := fun T ↦ ⟨∑ p : I × I,
      (inc p.1).comp ((T p).toContinuousLinearMap.comp (ev p.2)), by
        apply Subalgebra.mem_centralizer_iff.mpr
        rintro _ ⟨h, rfl⟩
        ext u
        simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sum_apply,
          ContinuousLinearMap.comp_apply, map_sum]
        apply Finset.sum_congr rfl
        intro p _
        rw [hinccov, hev, hev, hσ, (T p).isIntertwining]⟩
    map_add' := fun T R ↦ by
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro u
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
        ContIntertwiningMap.toContinuousLinearMap_add, ContinuousLinearMap.add_apply,
        Pi.add_apply, map_add, Finset.sum_add_distrib]
    map_smul' := fun z T ↦ by
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro u
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
        ContIntertwiningMap.toContinuousLinearMap_smul, ContinuousLinearMap.smul_apply,
        Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply] }
  have hleft (A : B) : assemble (block A) = A := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro u
    change (∑ p : I × I, inc p.1 ((A.val (inc p.2 (u p.2))) p.1)) = A.val u
    calc
      _ = ∑ j : I, A.val (inc j (u j)) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        exact hsum (A.val (inc j (u j)))
      _ = A.val (∑ j : I, inc j (u j)) := (map_sum A.val _ _).symm
      _ = A.val u := by rw [hsum]
  have hright (T : M) : block (assemble T) = T := by
    funext p
    apply ContIntertwiningMap.ext
    apply ContinuousLinearMap.ext
    intro w
    change (∑ r : I × I, inc r.1 (T r ((inc p.2 w) r.2))) p.1 = T p w
    simp [inc, ev, c, Fintype.sum_prod_type, Pi.single_apply]
  let e : B ≃ₗ[ℂ] M := {
    toFun := block
    invFun := assemble
    left_inv := hleft
    right_inv := hright
    map_add' := block.map_add
    map_smul' := block.map_smul }
  letI (p : I × I) : Module.Finite ℂ (ContIntertwiningMap (κ p.2) (κ p.1)) :=
    module_finite_continuous_unitary_intertwiners
      (κ p.2) (κ p.1) (hκ p.2) (hκ p.1) (hirr p.2) (hirr p.1)
  have hfinite : Module.Finite ℂ B := Module.Finite.of_injective e.toLinearMap e.injective
  refine ⟨e, (fun _ _ _ ↦ rfl), ?_, hfinite⟩
  intro T u
  rfl

end Langlands.RealCoveringGroups
