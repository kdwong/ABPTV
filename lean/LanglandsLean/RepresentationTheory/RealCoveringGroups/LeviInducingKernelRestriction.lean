import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Homotopy.Contractible

/-! # The finite Cartan retraction kernel in the original Levi -/

noncomputable section

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The original parabolic projection restricts to the Borel, preserves
its finite Cartan retraction, and exhibits the Levi retraction kernel
as a retract of the original Borel retraction kernel.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem exists_levi_inducingKernel_topology_of_parabolic_retraction
    {G : Type*} [Group G] [TopologicalSpace G] (B P L K : Subgroup G)
    (hBP : B ≤ P) (hLP : L ≤ P)
    (r : P →* L) (hr : Continuous r)
    (hrret : ∀ x : L, r (Subgroup.inclusion hLP x) = x)
    [ConnectedSpace r.ker] (hrB : ∀ x : r.ker, ((x : P) : G) ∈ B)
    [DiscreteTopology ↥(B ⊓ K)] (m : B →* ↥(B ⊓ K)) (hm : Continuous m)
    [ContractibleSpace m.ker] :
    let D := B.comap L.subtype
    let C := K.comap L.subtype
    let qD := L.subtype.subgroupComap B
    let qM : ↥(D ⊓ C) →* ↥(B ⊓ K) := L.subtype.subgroupComap (B ⊓ K)
    ∀ [LocallyPathConnectedSpace D] [DiscreteTopology ↥(D ⊓ C)]
      (mL : D →* ↥(D ⊓ C)) (hmL : Continuous mL), qM.comp mL = m.comp qD →
      ∃ R : B →* D,
        Continuous R ∧ (∀ x : B, (R x : L) = r (Subgroup.inclusion hBP x)) ∧
        (∀ y : D, R (qD y) = y) ∧ m.comp (qD.comp R) = m ∧
        ContractibleSpace mL.ker ∧ SimplyConnectedSpace mL.ker ∧
          LocallyPathConnectedSpace mL.ker := by
  intro D C qD qM _ _ mL hmL hcomm
  let iN : r.ker →* B := (P.subtype.comp r.ker.subtype).codRestrict B hrB
  have hiN : Continuous iN :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hN (x : r.ker) : m (iN x) = 1 := by
    have h := (isPreconnected_range (hm.comp hiN)).subsingleton
    have hconst : m (iN x) = m (iN 1) := h ⟨x, rfl⟩ ⟨1, rfl⟩
    simpa only [map_one] using hconst
  let jB := Subgroup.inclusion hBP
  let jL := Subgroup.inclusion hLP
  let rB := r.comp jB
  let n (x : B) : r.ker := ⟨jB x * (jL (rB x))⁻¹, by
    change r (jB x * (jL (rB x))⁻¹) = 1
    rw [map_mul, map_inv, hrret]
    exact mul_inv_cancel _⟩
  have hdom (x : B) : rB x ∈ D := by
    change ((rB x : L) : G) ∈ B
    have he : (n x : P)⁻¹ * jB x = jL (rB x) := by
      change (jB x * (jL (rB x))⁻¹)⁻¹ * jB x = jL (rB x)
      rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    have heG : (iN (n x) : G)⁻¹ * (x : G) = ((rB x : L) : G) :=
      congrArg Subtype.val he
    rw [← heG]
    exact B.mul_mem (B.inv_mem (iN (n x)).property) x.property
  let R := rB.codRestrict D hdom
  have hR : Continuous R := (hr.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  have hret (y : D) : R (qD y) = y := Subtype.ext (hrret (y : L))
  have hpres (x : B) : m (qD (R x)) = m x := by
    have hprod : iN (n x) * qD (R x) = x := by
      apply Subtype.ext
      change ((x : G) * (((rB x : L) : G)⁻¹)) * ((rB x : L) : G) = (x : G)
      exact inv_mul_cancel_right _ _
    calc
      m (qD (R x)) = m (iN (n x) * qD (R x)) := by rw [map_mul, hN, one_mul]
      _ = m x := congrArg m hprod
  have hmproj (y : D) : qM (mL y) = m (qD y) := DFunLike.congr_fun hcomm y
  have hqDc : Continuous qD :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hqMi : Function.Injective qM := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : ↥(B ⊓ K) ↦ (z : G)) h
  have hk (y : mL.ker) : qD y ∈ m.ker := by
    change m (qD y) = 1
    rw [← hmproj, show mL y = 1 from y.property, map_one]
  have hl (x : m.ker) : R x ∈ mL.ker := by
    change mL (R x) = 1
    apply hqMi
    rw [hmproj, hpres, show m x = 1 from x.property, map_one]
  let k : ContinuousMap mL.ker m.ker :=
    ⟨fun y ↦ ⟨qD y, hk y⟩, (hqDc.comp continuous_subtype_val).subtype_mk hk⟩
  let l : ContinuousMap m.ker mL.ker :=
    ⟨fun x ↦ ⟨R x, hl x⟩, (hR.comp continuous_subtype_val).subtype_mk hl⟩
  have hlk : l.comp k = ContinuousMap.id _ := by
    apply ContinuousMap.ext
    intro y
    exact Subtype.ext (hret (y : D))
  have hcontract : ContractibleSpace mL.ker := by
    apply (contractible_iff_id_nullhomotopic _).mpr
    rw [← hlk]
    exact ((id_nullhomotopic m.ker).comp_left k).comp_right l
  let : ContractibleSpace mL.ker := hcontract
  have hopen : IsOpen (mL.ker : Set D) :=
    (isOpen_discrete ({1} : Set ↥(D ⊓ C))).preimage hmL
  exact ⟨R, hR, fun _ ↦ rfl, hret, MonoidHom.ext hpres, hcontract, inferInstance,
    hopen.isOpenEmbedding_subtypeVal.locallyPathConnectedSpace⟩

end Langlands.RealCoveringGroups
