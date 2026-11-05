import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponentialLocal
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.RingTheory.Artinian.Module
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Connected.Clopen

/-! # The identity component of a centralizer from the local exponential -/

noncomputable section

open scoped ContDiff Manifold Topology
open Filter

namespace Langlands.RealCoveringGroups

private theorem exists_finset_fixed_iff {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (F : ι → V →ₗ[ℝ] V) :
    ∃ s : Finset ι, ∀ X : V, (∀ i ∈ s, F i X = X) ↔ ∀ i, F i X = X := by
  classical
  let W (s : Finset ι) : Submodule ℝ V := ⨅ i ∈ s, (F i - LinearMap.id).ker
  have hW (s : Finset ι) (X : V) : X ∈ W s ↔ ∀ i ∈ s, F i X = X := by
    simp only [W, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.id_apply, sub_eq_zero]
  obtain ⟨U, ⟨s, rfl⟩, hmin⟩ := IsArtinian.set_has_minimal (Set.range W) ⟨W ∅, ⟨∅, rfl⟩⟩
  refine ⟨s, fun X ↦ ⟨?_, fun h i _ ↦ h i⟩⟩
  intro h i
  have hle : W (insert i s) ≤ W s := by
    intro Y hy
    exact (hW s Y).mpr fun j hj ↦ (hW (insert i s) Y).mp hy j (Finset.mem_insert_of_mem hj)
  have heq : W (insert i s) = W s := by
    by_contra hne
    exact hmin _ ⟨insert i s, rfl⟩ (lt_of_le_of_ne hle hne)
  have hX : X ∈ W (insert i s) := heq.symm ▸ (hW s X).mpr h
  exact (hW (insert i s) X).mp hX i (Finset.mem_insert_self i s)

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G] [IsTopologicalGroup G]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- A connected abelian subgroup that contains the exponentials of every
vector fixed by its adjoint action is the identity component of its centralizer.

Blueprint: unitary_shimura.maximal_compact_rotation_subgroup
-/
theorem subgroupOf_centralizer_eq_connectedComponentOfOne_of_fixed_exp
    (T : Subgroup G) (hconn : IsConnected (T : Set G))
    (hcomm : ∀ x ∈ T, ∀ y ∈ T, Commute x y)
    (hexp : ∀ X : GroupLieAlgebra I G,
      (∀ g ∈ T, LieGroups.lieAdjoint (I := I) g X = X) → lieGroupExp X ∈ T) :
    T.subgroupOf (Subgroup.centralizer (T : Set G)) =
      Subgroup.connectedComponentOfOne (Subgroup.centralizer (T : Set G)) := by
  classical
  let : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  let C := Subgroup.centralizer (T : Set G)
  let J := T.subgroupOf C
  have hTC : T ≤ C := by
    intro x hx
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    exact (hcomm y hy x hx).eq
  let A (g : T) : GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G :=
    (LieGroups.lieAdjoint (I := I) (g : G)).toLinearMap
  obtain ⟨s, hs⟩ := exists_finset_fixed_iff A
  obtain ⟨Φ, hzero, hone, hΦ⟩ := exists_lieGroupExp_localHomeomorph (I := I) (G := G)
  let U := Φ.source ∩ ⋂ g ∈ s, (A g) ⁻¹' Φ.source
  have hU : IsOpen U := Φ.open_source.inter
    (isOpen_biInter_finset fun g _ ↦ Φ.open_source.preimage (A g).continuous_of_finiteDimensional)
  have hU0 : 0 ∈ U := by
    refine ⟨hzero, Set.mem_iInter₂.mpr fun g _ ↦ ?_⟩
    change A g 0 ∈ Φ.source
    rwa [map_zero]
  have hUV : U ⊆ Φ.source := Set.inter_subset_left
  let V := Φ '' U
  have hV : IsOpen V := Φ.isOpen_image_of_subset_source hU hUV
  have hV1 : (1 : G) ∈ V := ⟨0, hU0, hone⟩
  have hopen : IsOpen (J : Set C) := by
    apply J.isOpen_of_mem_nhds (g := 1)
    have hn : (Subtype.val : C → G) ⁻¹' V ∈ 𝓝 (1 : C) :=
      (hV.preimage continuous_subtype_val).mem_nhds hV1
    refine Filter.mem_of_superset hn fun x hx ↦ ?_
    obtain ⟨X, hX, heq⟩ := hx
    have hXexp : lieGroupExp (I := I) X = (x : G) := (hΦ (hUV hX)).trans heq
    have hfix (g : T) (hg : g ∈ s) : A g X = X := by
      have hAX : A g X ∈ Φ.source := Set.mem_iInter₂.mp hX.2 g hg
      have hnat : (MulAut.conj (g : G)) (lieGroupExp (I := I) X) = lieGroupExp (A g X) := by
        exact lieGroupExp_naturality (MulAut.conj (g : G)).toMonoidHom
          (LieGroups.contMDiff_conjugation (I := I) (g : G)) X
      have hcentral := Subgroup.mem_centralizer_iff.mp x.property (g : G) g.property
      have hconj : (MulAut.conj (g : G)) (lieGroupExp (I := I) X) = lieGroupExp X := by
        rw [hXexp, MulAut.conj_apply, hcentral, mul_inv_cancel_right]
      apply Φ.injOn hAX (hUV hX)
      exact (hΦ hAX).symm.trans (hnat.symm.trans (hconj.trans (hΦ (hUV hX))))
    have hfixAll := (hs X).mp hfix
    change (x : G) ∈ T
    rw [← hXexp]
    exact hexp X fun g hg ↦ hfixAll ⟨g, hg⟩
  let f (x : T) : C := ⟨x, hTC x.property⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have hrange : Set.range f = (J : Set C) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨(x : G), hx⟩, Subtype.ext rfl⟩
  let : ConnectedSpace T := isConnected_iff_connectedSpace.mp hconn
  have hJ : IsConnected (J : Set C) := hrange ▸ isConnected_range hf
  exact le_antisymm (hJ.isPreconnected.subset_connectedComponent J.one_mem)
    (IsClopen.connectedComponent_subset ⟨J.isClosed_of_isOpen hopen, hopen⟩ J.one_mem)

/-- A subgroup equal to the identity component of its centralizer has no
larger connected abelian subgroup.

Blueprint: unitary_shimura.maximal_compact_rotation_subgroup
-/
theorem eq_of_connected_abelian_of_centralizer_component
    {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] {T S : Subgroup K}
    (hT : T.subgroupOf (Subgroup.centralizer (T : Set K)) =
      Subgroup.connectedComponentOfOne (Subgroup.centralizer (T : Set K)))
    (hTS : T ≤ S) (hconn : IsConnected (S : Set K))
    (hab : ∀ x ∈ S, ∀ y ∈ S, Commute x y) : S = T := by
  let C := Subgroup.centralizer (T : Set K)
  have hSC : S ≤ C := by
    intro x hx
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    exact (hab y (hTS hy) x hx).eq
  let f (x : S) : C := ⟨x, hSC x.property⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  let : ConnectedSpace S := isConnected_iff_connectedSpace.mp hconn
  have hpre : IsPreconnected (Set.range f) := (isConnected_range hf).isPreconnected
  have h1 : (1 : C) ∈ Set.range f := ⟨1, Subtype.ext rfl⟩
  apply le_antisymm ?_ hTS
  intro x hx
  have hxc : (⟨x, hSC hx⟩ : C) ∈ Subgroup.connectedComponentOfOne C :=
    hpre.subset_connectedComponent h1 ⟨⟨x, hx⟩, rfl⟩
  have hxt : (⟨x, hSC hx⟩ : C) ∈ T.subgroupOf C := hT.symm ▸ hxc
  exact hxt

end Langlands.RealCoveringGroups
