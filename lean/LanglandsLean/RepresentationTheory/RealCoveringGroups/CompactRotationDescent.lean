import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Homotopy.Lifting

/-!
# Smooth descent from agreement at rotation endpoints

The subgroup on which the actions agree contains the prescribed endpoint
elements. If it contains the kernel of the projection, the action descends.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

/-- A path-connected quotient covering is injective if a map into its base
surjects on the fundamental group and lifts continuously to the total space.

Blueprint: unitary_shimura.compact_rotation_product_periods
-/
theorem injective_cover_of_lifted_fundamentalGroup_surjective
    {D K T : Type*} [Group D] [Group K]
    [TopologicalSpace D] [TopologicalSpace K] [TopologicalSpace T] [PathConnectedSpace D]
    (q : D →* K) (hq : IsQuotientCoveringMap (q : D → K) q.ker)
    (s : C(T, D)) (t : T)
    (hπ : Function.Surjective (FundamentalGroup.map
      ((⟨q, hq.continuous⟩ : C(D, K)).comp s) t)) : Function.Injective q := by
  let Q : C(D, K) := ⟨q, hq.continuous⟩
  let z : q ⁻¹' ({q (s t)} : Set K) := ⟨s t, rfl⟩
  have hloop (γ : FundamentalGroup K (q (s t))) :
      γ ∈ (FundamentalGroup.mapOfEq Q z.2).range := by
    obtain ⟨β, hβ⟩ := hπ γ
    refine ⟨FundamentalGroup.map s t β, ?_⟩
    rw [← hβ]
    change (FundamentalGroup.mapOfEq Q (rfl : Q (s t) = q (s t)))
      (FundamentalGroup.map s t β) = _
    rw [FundamentalGroup.mapOfEq_apply]
    change (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.map β s) Q).cast rfl rfl =
      Path.Homotopic.Quotient.map β (Q.comp s)
    rw [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.map_comp]
  rw [← q.ker_eq_bot_iff]
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨γ, hγ⟩ := hq.fundamentalGroupToMulOpposite_surjective z (MulOpposite.op ⟨x, hx⟩)
  have hz : γ ∈ (hq.fundamentalGroupToMulOpposite z).ker := by
    rw [hq.ker_fundamentalGroupToMulOpposite, hq.ker_monodromyPerm z]
    exact hloop γ
  have hx₁ := hγ.symm.trans (MonoidHom.mem_ker.mp hz)
  exact Subgroup.mem_bot.mpr (congrArg (fun y : q.kerᵐᵒᵖ ↦ (y.unop : D)) hx₁)

/-- For a connected quotient covering of a Hausdorff group, injectivity on
a compact subgroup implies global injectivity when the inclusion of its
image surjects on the fundamental group.

Blueprint: unitary_shimura.compact_rotation_product_periods
-/
theorem injective_cover_of_compact_subgroup_fundamentalGroup_surjective
    {D K : Type*} [Group D] [Group K] [TopologicalSpace D] [TopologicalSpace K]
    [PathConnectedSpace D] [T2Space K]
    (q : D →* K) (hq : IsQuotientCoveringMap (q : D → K) q.ker)
    (T : Subgroup D) [CompactSpace T] (hT : Set.InjOn q T)
    (hπ : Function.Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(T.map q, K)) 1)) : Function.Injective q := by
  let r := q.subgroupMap T
  have hr : Continuous r := (hq.continuous.comp continuous_subtype_val).subtype_mk _
  have hi : Function.Injective r := fun x y h ↦ Subtype.ext
    (hT x.property y.property (congrArg (fun z : T.map q ↦ (z : K)) h))
  let e : T ≃ₜ T.map q :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective r ⟨hi, q.subgroupMap_surjective T⟩) hr
  let s : C(T.map q, D) := ⟨Subtype.val ∘ e.symm, continuous_subtype_val.comp e.symm.continuous⟩
  have hs : (⟨q, hq.continuous⟩ : C(D, K)).comp s =
      (⟨Subtype.val, continuous_subtype_val⟩ : C(T.map q, K)) := by
    ext x
    exact congrArg (fun z : T.map q ↦ (z : K)) (e.apply_symm_apply x)
  exact injective_cover_of_lifted_fundamentalGroup_surjective q hq s 1 (by rwa [hs])

private theorem mem_ker_of_endpoint_agreement
    {D K M A ι : Type*} [Group D] [Group K] [Group M] [Group A]
    (q : D →* K) (j : M →* K) (hj : Function.Injective j) (f : D →* A) (δ : M →* A)
    (x : ι → D) (m : ι → M)
    (hproj : ∀ i, q (x i) = j (m i)) (hact : ∀ i, f (x i) = δ (m i))
    {y : D} (hy : y ∈ q.ker) (hgen : y ∈ Subgroup.closure (Set.range x)) : y ∈ f.ker := by
  let S : Subgroup D :=
    { carrier := {y | ∃ a : M, q y = j a ∧ f y = δ a}
      one_mem' := ⟨1, by simp, by simp⟩
      mul_mem' := by
        rintro u v ⟨a, hqa, hfa⟩ ⟨b, hqb, hfb⟩
        exact ⟨a * b, by rw [map_mul, map_mul, hqa, hqb],
          by rw [map_mul, map_mul, hfa, hfb]⟩
      inv_mem' := by
        rintro u ⟨a, hqa, hfa⟩
        exact ⟨a⁻¹, by rw [map_inv, map_inv, hqa], by rw [map_inv, map_inv, hfa]⟩ }
  have hS : Subgroup.closure (Set.range x) ≤ S := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨m i, hproj i, hact i⟩
  obtain ⟨a, hqa, hfa⟩ := hS hgen
  have ha : a = 1 := hj (hqa.symm.trans ((MonoidHom.mem_ker.mp hy).trans (map_one j).symm))
  apply MonoidHom.mem_ker.mpr
  rw [hfa, ha, map_one]

/-- If the rotation endpoints generate a subgroup containing the kernel
of the first member of an injective pair, endpoint agreement makes the
first member injective.

Blueprint: unitary_shimura.compact_rotation_product_periods
-/
theorem injective_of_kernel_in_endpointSubgroup
    {D K M A ι : Type*} [Group D] [Group K] [Group M] [Group A]
    (q : D →* K) (f : D →* A) (hinj : Function.Injective (fun y ↦ (q y, f y)))
    (j : M →* K) (hj : Function.Injective j) (δ : M →* A)
    (x : ι → D) (m : ι → M)
    (hproj : ∀ i, q (x i) = j (m i)) (hact : ∀ i, f (x i) = δ (m i))
    (hk : q.ker ≤ Subgroup.closure (Set.range x)) : Function.Injective q := by
  rw [← q.ker_eq_bot_iff]
  apply le_antisymm _ bot_le
  intro y hy
  have hf := mem_ker_of_endpoint_agreement q j hj f δ x m hproj hact hy (hk hy)
  exact Subgroup.mem_bot.mpr (hinj (Prod.ext
    ((MonoidHom.mem_ker.mp hy).trans (map_one q).symm)
    ((MonoidHom.mem_ker.mp hf).trans (map_one f).symm)))

/-- For a covering given by the first projection of an embedded pair of
homomorphisms, endpoint agreement need only test the kernel on a compact
subgroup whose image carries the fundamental group of the base.

Blueprint: unitary_shimura.compact_rotation_product_periods
-/
theorem injective_cover_of_compact_subgroup_endpoint_agreement
    {D K M A ι : Type*} [Group D] [Group K] [Group M] [Group A]
    [TopologicalSpace D] [TopologicalSpace K] [PathConnectedSpace D] [T2Space K]
    (q : D →* K) (hq : IsQuotientCoveringMap (q : D → K) q.ker)
    (f : D →* A) (hinj : Function.Injective (fun y ↦ (q y, f y)))
    (T : Subgroup D) [CompactSpace T]
    (hπ : Function.Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(T.map q, K)) 1))
    (j : M →* K) (hj : Function.Injective j) (δ : M →* A) (x : ι → D) (m : ι → M)
    (hproj : ∀ i, q (x i) = j (m i)) (hact : ∀ i, f (x i) = δ (m i))
    (hker : T ⊓ q.ker ≤ Subgroup.closure (Set.range x)) : Function.Injective q := by
  apply injective_cover_of_compact_subgroup_fundamentalGroup_surjective q hq T _ hπ
  intro a ha b hb h
  have hab : a * b⁻¹ ∈ q.ker := by
    apply MonoidHom.mem_ker.mpr
    rw [map_mul, map_inv, h, mul_inv_cancel]
  have hgen := hker (show a * b⁻¹ ∈ T ⊓ q.ker from ⟨T.mul_mem ha (T.inv_mem hb), hab⟩)
  have hf := mem_ker_of_endpoint_agreement q j hj f δ x m hproj hact hab hgen
  apply mul_inv_eq_one.mp
  apply hinj
  exact Prod.ext ((MonoidHom.mem_ker.mp hab).trans (map_one q).symm)
    ((MonoidHom.mem_ker.mp hf).trans (map_one f).symm)

/-- A smooth homomorphism descends through a surjective local diffeomorphism
if the kernel lies in the subgroup generated by elements whose actions come
from the given embedded subgroup of the target.

Blueprint: unitary_shimura.compact_rotation_product_periods
-/
theorem existsUnique_smooth_descent_of_endpoint_agreement
    {D K M A ι ED HD EK HK EA HA : Type*}
    [Group D] [Group K] [Group M] [Group A]
    [NormedAddCommGroup ED] [NormedSpace ℝ ED] [TopologicalSpace HD]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    [NormedAddCommGroup EA] [NormedSpace ℝ EA] [TopologicalSpace HA]
    {ID : ModelWithCorners ℝ ED HD} {IK : ModelWithCorners ℝ EK HK}
    {IA : ModelWithCorners ℝ EA HA}
    [TopologicalSpace D] [ChartedSpace HD D]
    [TopologicalSpace K] [ChartedSpace HK K]
    [TopologicalSpace A] [ChartedSpace HA A]
    (q : D →* K) (hq : Function.Surjective q) (hqLoc : IsLocalDiffeomorph ID IK ∞ q)
    (j : M →* K) (hj : Function.Injective j)
    (f : D →* A) (hf : ContMDiff ID IA ∞ f) (δ : M →* A)
    (x : ι → D) (m : ι → M) (hk : q.ker ≤ Subgroup.closure (Set.range x))
    (hproj : ∀ i, q (x i) = j (m i)) (hact : ∀ i, f (x i) = δ (m i)) :
    ∃! g : K →* A, ContMDiff IK IA ∞ g ∧ g.comp q = f := by
  have hker : q.ker ≤ f.ker :=
    fun _ hy ↦ mem_ker_of_endpoint_agreement q j hj f δ x m hproj hact hy (hk hy)
  let g := q.liftOfSurjective hq ⟨f, hker⟩
  have hg : g.comp q = f := congrArg Subtype.val
    ((q.liftOfSurjective hq).symm_apply_apply ⟨f, hker⟩)
  have hgs : ContMDiff IK IA ∞ g := by
    intro y
    obtain ⟨z, rfl⟩ := hq y
    have hloc := hqLoc z
    apply (hf.contMDiffAt.comp (q z) hloc.localInverse_contMDiffAt).congr_of_eventuallyEq
    filter_upwards [hloc.localInverse_eventuallyEq_right] with w hw
    exact (congrArg g hw).symm.trans (DFunLike.congr_fun hg (hloc.localInverse w))
  refine ⟨g, ⟨hgs, hg⟩, fun g' hg' ↦ MonoidHom.ext fun y ↦ ?_⟩
  obtain ⟨z, rfl⟩ := hq y
  exact (DFunLike.congr_fun hg'.2 z).trans ((DFunLike.congr_fun hg z).symm)

end Langlands.RealCoveringGroups
