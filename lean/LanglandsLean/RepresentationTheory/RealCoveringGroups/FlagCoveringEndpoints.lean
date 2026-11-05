import LanglandsLean.RepresentationTheory.RealCoveringGroups.CWCoveringSections
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MetaplecticEndpointExistence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Covering.Quotient

/-! # Generation by the endpoints of lifted flag cells -/

noncomputable section

open Metric Set Topology

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [T2Space E] [CompactSpace E]

private def cosetProjection {A B : Subgroup E} (h : A ≤ B) : E ⧸ A → E ⧸ B :=
  Quotient.lift (QuotientGroup.mk (s := B)) fun _ _ hxy ↦
    Quotient.sound (QuotientGroup.leftRel_apply.mpr (h (QuotientGroup.leftRel_apply.mp hxy)))

private theorem isCoveringMap_cosetProjection {A B : Subgroup E} (h : A ≤ B)
    (hB : (B : Set E).Finite) : IsCoveringMap (cosetProjection h) := by
  have hA := hB.subset h
  let : IsClosed (A : Set E) := hA.isClosed
  let : IsClosed (B : Set E) := hB.isClosed
  let q := QuotientGroup.mk (s := A)
  have hq : IsCoveringMap q := (A.isQuotientCoveringMap hA.isDiscrete).isCoveringMap
  have hB' : IsCoveringMap (cosetProjection h ∘ q) :=
    (B.isQuotientCoveringMap hB.isDiscrete).isCoveringMap
  have hloc := (hB'.isLocalHomeomorph.isLocalHomeomorphOn (s := univ)).of_comp_right
    hq.isLocalHomeomorph.isLocalHomeomorphOn
  rw [image_univ, range_eq_univ.mpr QuotientGroup.mk_surjective] at hloc
  exact isLocalHomeomorph_iff_isCoveringMap.mp (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr hloc)

omit [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [CompactSpace E] in
private theorem mk_eq_identity_coset_iff (A : Subgroup E) (x : E) :
    QuotientGroup.mk x = (QuotientGroup.mk 1 : E ⧸ A) ↔ x ∈ A := by
  rw [eq_comm, Quotient.eq'', QuotientGroup.leftRel_apply, inv_one, one_mul]

/-- Let a finite subgroup act on a compact connected group by right
multiplication. Suppose the quotient has a finite-dimensional CW structure
with one vertex at the identity coset. If the characteristic map of every
one-cell lifts to a disk with both boundary values in a subgroup of the
given finite subgroup, then that subgroup is the entire finite subgroup.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem subgroup_eq_of_lifted_CW_oneCells [ConnectedSpace E] {X : Type*}
    [TopologicalSpace X] [T2Space X]
    (A B : Subgroup E) (h : A ≤ B) (hB : (B : Set E).Finite)
    (e : (E ⧸ B) ≃ₜ X)
    [CWComplex (univ : Set X)] [CWComplex.FiniteDimensional (univ : Set X)]
    (h₀ : (CWComplex.skeletonLT (univ : Set X) 1 : Set X) = {e (QuotientGroup.mk 1)})
    (hlifts : ∀ i : RelCWComplex.cell (univ : Set X) 1,
      ∃ g : C(↥(closedBall (0 : Fin 1 → ℝ) 1), E),
        (∀ u, e (QuotientGroup.mk (g u)) = RelCWComplex.map 1 i u.val) ∧
        ∀ u : ↥(sphere (0 : Fin 1 → ℝ) 1), g ⟨u.val, sphere_subset_closedBall u.property⟩ ∈ A) :
    A = B := by
  let : IsClosed (B : Set E) := hB.isClosed
  let q : E → E ⧸ A := QuotientGroup.mk
  let : ConnectedSpace (E ⧸ A) :=
    Function.Surjective.connectedSpace (f := q) QuotientGroup.mk_surjective QuotientGroup.continuous_mk
  have hbij := bijective_of_CW_oneCell_lifts ((isCoveringMap_cosetProjection h hB).homeomorph_comp e)
    (e (QuotientGroup.mk 1)) (q 1) rfl h₀ (by
      intro i
      obtain ⟨g, hg, hbd⟩ := hlifts i
      refine ⟨(⟨q, QuotientGroup.continuous_mk⟩ : C(E, E ⧸ A)).comp g, hg, ?_⟩
      intro u
      exact (mk_eq_identity_coset_iff A _).mpr (hbd u))
  apply le_antisymm h
  intro x hx
  apply (mk_eq_identity_coset_iff A x).mp
  apply hbij.injective
  exact congrArg e ((mk_eq_identity_coset_iff B x).mpr hx)

section CentralDoubleCover

variable {G : Type*} [Group G]
  (C : RealCoveringGroup.AlgebraicDoubleCover G E) (K M : Subgroup G)

local notation "B̃" => (C.preimage M).subgroupOf (C.preimage K)
local notation "X̃" => (↥(C.preimage K) ⧸ B̃)
local notation "D₁" => ↥(closedBall (0 : Fin 1 → ℝ) 1)

omit [CompactSpace E] [T2Space E] [IsTopologicalGroup E] in
/-- The compact flag quotient of a double cover is homeomorphic to the
original compact flag quotient, compatibly with the given projection.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem exists_homeomorph_coveringCompactFlag
    [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
    (hp : IsCoveringMap (C.proj : E → G))
    (hMK : M ≤ K) [Finite M] [CompactSpace (C.preimage K)] :
    ∃ e : X̃ ≃ₜ (↥K ⧸ M.subgroupOf K),
      ∀ x : C.preimage K, e (QuotientGroup.mk x) =
        QuotientGroup.mk (C.proj.subgroupComap K x) := by
  let A := B̃
  let B := M.subgroupOf K
  let f : C.preimage K →* K := C.proj.subgroupComap K
  have hrel (x y : C.preimage K) :
      QuotientGroup.leftRel A x y ↔ QuotientGroup.leftRel B (f x) (f y) := by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, ← map_inv, ← map_mul]
    rfl
  let F : (↥(C.preimage K) ⧸ A) → (↥K ⧸ B) :=
    Quotient.lift (fun x ↦ QuotientGroup.mk (f x)) fun x y h ↦
      Quotient.sound ((hrel x y).mp h)
  have hsurj : Function.Surjective F := by
    intro y
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨x, rfl⟩ := preimage_proj_surjective C K y
    exact ⟨QuotientGroup.mk x, rfl⟩
  have hinj : Function.Injective F := by
    intro x y h
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    exact Quotient.sound ((hrel x y).mpr (Quotient.exact h))
  have hc : Continuous F := by
    apply (QuotientGroup.isQuotientMap_mk A).continuous_iff.mpr
    exact QuotientGroup.continuous_mk.comp
      ((hp.continuous.comp continuous_subtype_val).subtype_mk _)
  let : Finite B := Finite.of_injective (Subgroup.subgroupOfEquivOfLe hMK)
    (Subgroup.subgroupOfEquivOfLe hMK).injective
  let : IsClosed (B : Set K) := (Set.toFinite (B : Set K)).isClosed
  exact ⟨(Equiv.ofBijective F ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hc hc.isClosedMap,
    fun _ ↦ rfl⟩

omit [CompactSpace E] in
/-- If the characteristic maps of the one-cells of the compact flag quotient
are the projected simple half-rotations, then some prescribed lifted endpoint
squares to the nonidentity element of the kernel.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem exists_endpoint_sq_eq_kernel_of_flag_cells {I : Type*} [Fintype I]
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (hMK : M ≤ K) [CompactSpace (C.preimage K)] [ConnectedSpace (C.preimage K)]
    [Finite (C.preimage M)] (e : X̃ ≃ₜ X)
    [CWComplex (univ : Set X)] [CWComplex.FiniteDimensional (univ : Set X)]
    (h₀ : (CWComplex.skeletonLT (univ : Set X) 1 : Set X) = {e (QuotientGroup.mk 1)})
    (γ : I → ℝ → C.preimage K) (hγ : ∀ i, Continuous (γ i))
    (m : I → C.preimage M) (hγ₀ : ∀ i, γ i 0 = 1)
    (hγπ : ∀ i, (γ i Real.pi : E) = m i)
    (hchar : ∀ j : RelCWComplex.cell (univ : Set X) 1, ∃ i : I, ∀ u : D₁,
      e (QuotientGroup.mk (γ i ((u.val 0 + 1) * Real.pi / 2))) = RelCWComplex.map 1 j u.val)
    (hcard : Nat.card M = 2 ^ Fintype.card I)
    (hsq : ∀ i, C.proj ((m i : E) ^ 2) = 1)
    (hconj : ∀ i j, m j * m i * (m j)⁻¹ = m i ∨
      m j * m i * (m j)⁻¹ = (m i)⁻¹) :
    ∃ i, (m i : E) ^ 2 = C.z := by
  let hMK' : C.preimage M ≤ C.preimage K := fun _ hx ↦ hMK hx
  let j := Subgroup.inclusion hMK'
  let A := Subgroup.closure (Set.range fun i ↦ j (m i))
  have hj : j.range = B̃ := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x.val, hx⟩, rfl⟩
  have hAB : A ≤ B̃ := (Subgroup.closure_le _).mpr (by
    rintro _ ⟨i, rfl⟩
    exact (m i).property)
  have hB : (B̃ : Set (C.preimage K)).Finite := by
    rw [← hj]
    exact Set.finite_range j
  have hA : A = B̃ := subgroup_eq_of_lifted_CW_oneCells A B̃ hAB hB e h₀ (by
    intro k
    obtain ⟨i, hi⟩ := hchar k
    have hc : Continuous (fun u : D₁ ↦ u.val 0) :=
      (continuous_apply (0 : Fin 1)).comp continuous_subtype_val
    let f : C(D₁, C.preimage K) :=
      ⟨fun u ↦ γ i ((u.val 0 + 1) * Real.pi / 2),
        (hγ i).comp (((hc.add continuous_const).mul continuous_const).div_const 2)⟩
    refine ⟨f, hi, ?_⟩
    intro u
    have hu : ‖(u.val : Fin 1 → ℝ)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
    have hval : |u.val 0| = 1 := by
      rw [← Real.norm_eq_abs]
      rw [Pi.norm_def, Finset.univ_unique, Finset.sup_singleton] at hu
      exact hu
    rcases eq_or_eq_neg_of_abs_eq (by simpa using hval : |u.val 0| = |(1 : ℝ)|) with h | h
    · have ht : (u.val 0 + 1) * Real.pi / 2 = Real.pi := by rw [h]; ring
      change γ i ((u.val 0 + 1) * Real.pi / 2) ∈ A
      rw [ht, show γ i Real.pi = j (m i) from Subtype.ext (hγπ i)]
      exact Subgroup.subset_closure ⟨i, rfl⟩
    · have ht : (u.val 0 + 1) * Real.pi / 2 = 0 := by rw [h]; ring
      change γ i ((u.val 0 + 1) * Real.pi / 2) ∈ A
      rw [ht, hγ₀ i]
      exact A.one_mem)
  have hgen : Subgroup.closure (Set.range m) = ⊤ := by
    apply Subgroup.map_injective (f := j) (Subgroup.inclusion_injective hMK')
    rw [MonoidHom.map_closure, ← Set.range_comp, ← MonoidHom.range_eq_map, hj]
    exact hA
  exact exists_endpoint_sq_eq_kernel_of_generates C M m hgen hcard hsq hconj

end CentralDoubleCover

end Langlands.RealCoveringGroups
