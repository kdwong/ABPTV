import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.ProperAction.Basic

/-! # Compact presentations of homogeneous spaces -/

open Set Topology
open scoped Pointwise

namespace Langlands.RealCoveringGroups

/-- Let `K` be a compact subgroup and `B` a closed subgroup of a connected
Hausdorff topological group. If `KB` contains an identity neighborhood, the
inclusion of `K` induces a homeomorphism from `K/(K ∩ B)` onto `G/B`.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem exists_homeomorph_compactFlag_of_mul_mem_nhds
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [ConnectedSpace G] (K B : Subgroup G) [CompactSpace K] (hB : IsClosed (B : Set G))
    (h : (K : Set G) * (B : Set G) ∈ 𝓝 1) :
    ∃ e : (K ⧸ B.subgroupOf K) ≃ₜ (G ⧸ B),
      ∀ x : K, e (QuotientGroup.mk x) = QuotientGroup.mk (x : G) := by
  let S := (K : Set G) * (B : Set G)
  have hK : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  have hclosed : IsClosed S := hB.mul_left_of_isCompact hK
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨k, hk, b, hb, rfl⟩ := Set.mem_mul.mp hx
    have hc : ContinuousAt (fun y : G ↦ k⁻¹ * y * b⁻¹) (k * b) :=
      ((continuous_const.mul continuous_id).mul continuous_const).continuousAt
    have h' : S ∈ 𝓝 (k⁻¹ * (k * b) * b⁻¹) := by simpa [mul_assoc] using h
    filter_upwards [hc.preimage_mem_nhds h'] with y hy
    obtain ⟨k', hk', b', hb', heq⟩ := Set.mem_mul.mp hy
    refine Set.mem_mul.mpr ⟨k * k', K.mul_mem hk hk', b' * b, B.mul_mem hb' hb, ?_⟩
    calc
      (k * k') * (b' * b) = k * (k' * b') * b := by simp only [mul_assoc]
      _ = y := by rw [heq]; simp [mul_assoc]
  have hS : S = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨1, mem_of_mem_nhds h⟩
  have hrel (x y : K) :
      QuotientGroup.leftRel (B.subgroupOf K) x y ↔ QuotientGroup.leftRel B (x : G) (y : G) := by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
    rfl
  let f : (K ⧸ B.subgroupOf K) → (G ⧸ B) :=
    Quotient.lift (fun x : K ↦ QuotientGroup.mk (x : G))
      (fun x y hxy ↦ Quotient.sound ((hrel x y).mp hxy))
  have hf : Function.Bijective f := by
    constructor
    · intro x y heq
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
      exact Quotient.sound ((hrel x y).mpr (Quotient.exact heq))
    · intro x
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      have hx : x ∈ S := hS.symm ▸ mem_univ x
      obtain ⟨k, hk, b, hb, rfl⟩ := Set.mem_mul.mp hx
      refine ⟨QuotientGroup.mk (⟨k, hk⟩ : K), Quotient.sound ?_⟩
      exact QuotientGroup.leftRel_apply.mpr (by simpa using hb)
  have hc : Continuous f :=
    (QuotientGroup.isQuotientMap_mk (B.subgroupOf K)).continuous_iff.mpr
      (QuotientGroup.continuous_mk.comp continuous_subtype_val)
  let : IsClosed (B : Set G) := hB
  exact ⟨(Equiv.ofBijective f hf).toHomeomorphOfContinuousClosed hc hc.isClosedMap,
    fun _ ↦ rfl⟩

end Langlands.RealCoveringGroups
