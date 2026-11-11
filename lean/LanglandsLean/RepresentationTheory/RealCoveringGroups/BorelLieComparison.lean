import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponentialLocal
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootHomomorphisms
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2LieAlgebra
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneCoverConstruction
import Mathlib.LinearAlgebra.RootSystem.Chain
import Mathlib.GroupTheory.IsPerfect
import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Rank-one differential images in solvable groups

The home entry is `unitary_shimura.borel_cartan_comparison`.
-/

noncomputable section

open scoped BigOperators ContDiff Manifold
open LieAlgebra

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- Inclusion of differential images implies inclusion of the images of
smooth homomorphisms when the first source is connected.

Blueprint: unitary_shimura.borel_cartan_comparison
-/
theorem monoidHom_range_le_of_homLieDifferential_range_le
    {ES HS S EB HB B EG HG G : Type*}
    [NormedAddCommGroup ES] [NormedSpace ℝ ES] [CompleteSpace ES] [TopologicalSpace HS]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB] [TopologicalSpace HB]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [TopologicalSpace HG]
    {IS : ModelWithCorners ℝ ES HS} {IB : ModelWithCorners ℝ EB HB} {IG : ModelWithCorners ℝ EG HG}
    [Group S] [TopologicalSpace S] [ChartedSpace HS S] [LieGroup IS ∞ S]
    [Group B] [TopologicalSpace B] [ChartedSpace HB B] [LieGroup IB ∞ B]
    [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    [BoundarylessManifold IS S] [BoundarylessManifold IB B] [BoundarylessManifold IG G]
    [T2Space S] [T2Space B] [T2Space G] [ConnectedSpace S] [FiniteDimensional ℝ ES]
    (f : S →* G) (hf : ContMDiff IS IG ∞ f) (i : B →* G) (hi : ContMDiff IB IG ∞ i)
    (h : (LieGroups.homLieDifferential (I := IS) (J := IG) f).toLinearMap.range ≤
      (LieGroups.homLieDifferential (I := IB) (J := IG) i).toLinearMap.range) :
    f.range ≤ i.range := by
  let : IsTopologicalGroup S := topologicalGroup_of_lieGroup IS ∞
  let L := i.range.comap f
  let df := LieGroups.homLieDifferential (I := IS) (J := IG) f
  let di := LieGroups.homLieDifferential (I := IB) (J := IG) i
  obtain ⟨E, hE0, hE1, hE⟩ := exists_lieGroupExp_localHomeomorph (I := IS) (G := S)
  have h1 : (1 : S) ∈ E.target := hE1 ▸ E.map_source hE0
  have hV : E.target ⊆ (L : Set S) := by
    intro s hs
    let X := E.symm s
    have hX : lieGroupExp (I := IS) X = s :=
      (hE (E.map_target hs)).trans (E.right_inv hs)
    obtain ⟨Y, hY⟩ := h (show df X ∈ df.toLinearMap.range from ⟨X, rfl⟩)
    have hY' : di Y = df X := hY
    change f s ∈ i.range
    refine ⟨lieGroupExp (I := IB) Y, ?_⟩
    calc
      _ = lieGroupExp (I := IG) (di Y) := lieGroupExp_naturality i hi Y
      _ = lieGroupExp (I := IG) (df X) := congrArg (lieGroupExp (I := IG)) hY'
      _ = f (lieGroupExp (I := IS) X) := (lieGroupExp_naturality f hf X).symm
      _ = f s := congrArg f hX
  have hL : IsOpen (L : Set S) :=
    L.isOpen_of_mem_nhds (Filter.mem_of_superset (E.open_target.mem_nhds h1) hV)
  have hLtop : (L : Set S) = Set.univ :=
    IsClopen.eq_univ ⟨L.isClosed_of_isOpen hL, hL⟩ ⟨1, L.one_mem⟩
  rintro _ ⟨s, rfl⟩
  change s ∈ (L : Set S)
  rw [hLtop]
  exact Set.mem_univ _

set_option backward.isDefEq.respectTransparency false in
/-- A smooth homomorphism from a connected perfect group is trivial if its
differential image lies in that of a smooth homomorphism from a solvable group.

Blueprint: unitary_shimura.borel_cartan_comparison
-/
theorem monoidHom_eq_one_of_homLieDifferential_range_le_solvable
    {ES HS S EB HB B EG HG G : Type*}
    [NormedAddCommGroup ES] [NormedSpace ℝ ES] [CompleteSpace ES] [TopologicalSpace HS]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB] [TopologicalSpace HB]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [TopologicalSpace HG]
    {IS : ModelWithCorners ℝ ES HS} {IB : ModelWithCorners ℝ EB HB} {IG : ModelWithCorners ℝ EG HG}
    [Group S] [TopologicalSpace S] [ChartedSpace HS S] [LieGroup IS ∞ S]
    [Group B] [TopologicalSpace B] [ChartedSpace HB B] [LieGroup IB ∞ B]
    [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    [BoundarylessManifold IS S] [BoundarylessManifold IB B] [BoundarylessManifold IG G]
    [T2Space S] [T2Space B] [T2Space G] [ConnectedSpace S] [FiniteDimensional ℝ ES]
    [Group.IsPerfect S] [Group.IsSolvable B]
    (f : S →* G) (hf : ContMDiff IS IG ∞ f) (i : B →* G) (hi : ContMDiff IB IG ∞ i)
    (h : (LieGroups.homLieDifferential (I := IS) (J := IG) f).toLinearMap.range ≤
      (LieGroups.homLieDifferential (I := IB) (J := IG) i).toLinearMap.range) :
    f = 1 := by
  have hr := monoidHom_range_le_of_homLieDifferential_range_le f hf i hi h
  let k := f.codRestrict i.range (fun s ↦ hr ⟨s, rfl⟩)
  let : Group.IsSolvable i.range :=
    Group.isSolvable_of_surjective i.rangeRestrict_surjective
  obtain ⟨d, hd⟩ := Group.IsSolvable.solvable (G := i.range)
  have hk := map_derivedSeries_le_derivedSeries k d
  rw [Group.IsPerfect.derivedSeries_eq_top, hd, ← MonoidHom.range_eq_map] at hk
  ext x
  have hx : k x = 1 := Subgroup.mem_bot.mp (hk (show k x ∈ k.range from ⟨x, rfl⟩))
  exact congrArg Subtype.val hx

local notation "S₂" => RealCoveringGroup.RealSL 2
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ × ℝ)

private theorem sl2_eq_generator_sum (X : SpecialLinear.sl (Fin 2) ℝ) :
    X = X.val 0 0 • sl2H + X.val 0 1 • sl2E + X.val 1 0 • sl2F := by
  have ht : Matrix.trace X.val = 0 := X.property
  have hdiag : X.val 1 1 = -X.val 0 0 := by
    rw [Matrix.trace, Fin.sum_univ_two] at ht
    change X.val 0 0 + X.val 1 1 = 0 at ht
    linarith
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2H, sl2E, sl2F, SpecialLinear.val_singleSubSingle,
      SpecialLinear.val_single, Matrix.single, hdiag]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- The differential of a nontrivial smooth rank-one homomorphism cannot
have its three standard generators in the Lie image of a solvable group.

Blueprint: unitary_shimura.borel_cartan_comparison
-/
theorem not_rankOne_generators_mem_solvable_differential_range
    {EB HB B EG HG G : Type*}
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB] [TopologicalSpace HB]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [TopologicalSpace HG]
    {IB : ModelWithCorners ℝ EB HB} {IG : ModelWithCorners ℝ EG HG}
    [Group B] [TopologicalSpace B] [ChartedSpace HB B] [LieGroup IB ∞ B]
    [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    [BoundarylessManifold IB B] [BoundarylessManifold IG G]
    [T2Space B] [T2Space G] [Group.IsSolvable B]
    [ENat.LEInfty (minSmoothness ℝ 3)]
    (f : S₂ →* G) (hf : ContMDiff I₂ IG ∞ f) (hfn : f ≠ 1)
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
    (hφ : ∀ X : GroupLieAlgebra I₂ S₂,
      LieGroups.homLieDifferential (I := I₂) (J := IG) f X = φ (sl2TangentLieEquiv X))
    (i : B →* G) (hi : ContMDiff IB IG ∞ i) :
    let V := (LieGroups.homLieDifferential (I := IB) (J := IG) i).toLinearMap.range
    ¬ (φ sl2H ∈ V ∧ φ sl2E ∈ V ∧ φ sl2F ∈ V) := by
  let : ConnectedSpace S₂ :=
    sl2IwasawaHomeomorph.symm.surjective.connectedSpace sl2IwasawaHomeomorph.symm.continuous
  let : Group.IsPerfect S₂ :=
    ⟨Matrix.SL2.commutator_eq_top (a := (2 : ℝ)) (by norm_num) (by norm_num)⟩
  dsimp only
  rintro ⟨hH, hE, hF⟩
  apply hfn
  apply monoidHom_eq_one_of_homLieDifferential_range_le_solvable f hf i hi
  rintro _ ⟨X, rfl⟩
  change LieGroups.homLieDifferential (I := I₂) (J := IG) f X ∈ _
  rw [hφ]
  let Y := sl2TangentLieEquiv X
  change φ Y ∈ _
  let V := (LieGroups.homLieDifferential (I := IB) (J := IG) i).toLinearMap.range
  have he : φ Y = Y.val 0 0 • φ sl2H + Y.val 0 1 • φ sl2E + Y.val 1 0 • φ sl2F := by
    simpa only [map_add, map_smul] using congrArg φ (sl2_eq_generator_sum Y)
  rw [he]
  exact V.add_mem (V.add_mem (V.smul_mem _ hH) (V.smul_mem _ hE)) (V.smul_mem _ hF)

/-- The sum of an additively closed set of roots containing no opposite
pair has positive pairing with each coroot of the set.

Blueprint: unitary_shimura.borel_cartan_comparison
-/
theorem sum_pairingIn_pos_of_closedRootSet
    {ι M N : Type*} [Finite ι] [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    (P : RootPairing ι ℝ M N) [P.IsCrystallographic] [P.IsReduced]
    (A : Finset ι)
    (hadd : ∀ i ∈ A, ∀ j ∈ A, ∀ k, P.root k = P.root i + P.root j → k ∈ A)
    (hopp : ∀ i ∈ A, P.reflectionPerm i i ∉ A)
    (i : ι) (hi : i ∈ A) :
    0 < ∑ j ∈ A, P.pairingIn ℤ j i := by
  classical
  let p (j : ι) := P.pairingIn ℤ j i
  let s := P.reflectionPerm i
  have hpi : p i = 2 := P.pairingIn_same ℤ i
  have hps (j : ι) : p (s j) = -p j := by
    exact (P.pairingIn_reflectionPerm ℤ i j i).symm.trans
      (P.pairingIn_reflectionPerm_self_right ℤ j i)
  have hsA (j : ι) (hj : j ∈ A) (hpj : p j < 0) : s j ∈ A := by
    have hij : i ≠ j := by
      intro h
      subst j
      omega
    have hneg : P.root i ≠ -P.root j := by
      intro he
      have hsj : P.root (s i) = P.root j := by
        change P.root (P.reflectionPerm i i) = P.root j
        rw [P.root_reflectionPerm, P.reflection_apply_self, he, neg_neg]
      exact hopp i hi (P.root.injective hsj ▸ hj)
    have hind := RootPairing.IsReduced.linearIndependent P hij hneg
    let d := (-p j).toNat
    have hd : (d : ℤ) = -p j := Int.toNat_of_nonneg (by omega)
    have hr : P.root (s j) = P.root j + d • P.root i := by
      change P.root (P.reflectionPerm i j) = _
      rw [P.root_reflectionPerm, P.reflection_apply_root' ℤ, sub_eq_add_neg,
        ← neg_smul, ← natCast_zsmul, hd]
    have htop : d ≤ P.chainTopCoeff i j :=
      (P.root_add_nsmul_mem_range_iff_le_chainTopCoeff hind).mp ⟨s j, hr⟩
    have hstep (e : ℕ) (he : e ≤ d) :
        ∃ q ∈ A, P.root q = P.root j + e • P.root i := by
      induction e with
      | zero => exact ⟨j, hj, by simp⟩
      | succ e ih =>
        obtain ⟨q, hq, hqr⟩ := ih (by omega)
        obtain ⟨r, hr⟩ := (P.root_add_nsmul_mem_range_iff_le_chainTopCoeff hind).mpr
          (he.trans htop)
        refine ⟨r, hadd q hq i hi r ?_, hr⟩
        rw [hr, hqr, succ_nsmul, add_assoc]
    obtain ⟨q, hq, hqr⟩ := hstep d le_rfl
    exact P.root.injective (hqr.trans hr.symm) ▸ hq
  let D := A.filter fun j ↦ p j < 0
  let E := D.image s
  have hD : D ⊆ A := Finset.filter_subset _ _
  have hE : E ⊆ A := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    exact hsA k (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hk).2
  have hDneg (j : ι) (hj : j ∈ D) : p j < 0 := (Finset.mem_filter.mp hj).2
  have hEpos (j : ι) (hj : j ∈ E) : 0 < p j := by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    rw [hps]
    exact neg_pos.mpr (hDneg k hk)
  have hDE : Disjoint D E :=
    Finset.disjoint_left.mpr fun j hj hk ↦ (not_lt_of_ge (hEpos j hk).le) (hDneg j hj)
  have hcancel : ∑ j ∈ D ∪ E, p j = 0 := by
    rw [Finset.sum_union hDE, Finset.sum_image (fun j _ k _ h ↦ s.injective h)]
    simp only [hps, Finset.sum_neg_distrib, add_neg_cancel]
  have hiD : i ∉ D := by
    intro h
    have := hDneg i h
    omega
  have hiE : i ∉ E := by
    intro h
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp h
    have hsij : s i = j := by
      rw [← hji, show s (s j) = j from P.reflectionPerm_self i j]
    exact hopp i hi (hsij.symm ▸ hD hj)
  have hrest (j : ι) (hj : j ∈ A \ (D ∪ E)) : 0 ≤ p j := by
    by_contra! h
    have hm : j ∈ D := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1, h⟩
    exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_union.mpr (Or.inl hm))
  have hiRest : i ∈ A \ (D ∪ E) :=
    Finset.mem_sdiff.mpr ⟨hi, fun h ↦ (Finset.mem_union.mp h).elim hiD hiE⟩
  have hpos : 0 < ∑ j ∈ A \ (D ∪ E), p j := by
    refine lt_of_lt_of_le (show 0 < p i by omega) ?_
    exact Finset.single_le_sum hrest hiRest
  change 0 < ∑ j ∈ A, p j
  rw [← Finset.sum_sdiff (Finset.union_subset hD hE), hcancel, add_zero]
  exact hpos

set_option maxHeartbeats 1200000 in
/-- A Lie subalgebra containing the split Cartan is the sum of the Cartan
and the generalized root spaces that it contains, when the nonzero root
spaces are one-dimensional.

Blueprint: unitary_shimura.borel_cartan_comparison
-/
theorem lieSubalgebra_eq_cartan_sup_iSup_rootSpace
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [LieModule.IsTriangularizable ℝ a L]
    (hdim : ∀ α : a.root, Module.finrank ℝ (rootSpace a (α.1 : a → ℝ)) = 1)
    (b : LieSubalgebra ℝ L) (hab : a ≤ b) :
    b.toSubmodule = a.toSubmodule ⊔
      (⨆ α : {α : a.root // (rootSpace a (α.1 : a → ℝ)).toSubmodule ≤ b.toSubmodule},
        (rootSpace a (α.1.1 : a → ℝ)).toSubmodule) := by
  classical
  let W : LieSubmodule ℝ a L := {
    toSubmodule := b.toSubmodule
    lie_mem := by
      intro x y hy
      exact b.lie_mem (hab x.property) hy }
  refine le_antisymm ?_ (sup_le hab (iSup_le fun α ↦ α.2))
  change W.toSubmodule ≤ _
  have hd := congrArg LieSubmodule.toSubmodule
    (LieModule.eq_iSup_inf_genWeightSpace (N := W))
  rw [hd, LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun χ x hx ↦ ?_
  change x ∈ b ∧ x ∈ rootSpace a χ at hx
  by_cases hχ : (χ : a → ℝ) = 0
  · have hxa : x ∈ a := by
      have h := hx.2
      rw [hχ, rootSpace_zero_eq] at h
      exact h
    exact (show a.toSubmodule ≤ _ from le_sup_left) hxa
  · by_cases hxzero : x = 0
    · simp [hxzero]
    · let α : a.root := ⟨χ, by simpa [LieSubalgebra.root] using hχ⟩
      have hxne : (⟨x, hx.2⟩ : rootSpace a χ) ≠ 0 := by
        intro h
        exact hxzero (congrArg Subtype.val h)
      have hroot : (rootSpace a (α.1 : a → ℝ)).toSubmodule ≤ b.toSubmodule := by
        intro y hy
        obtain ⟨c, hc⟩ :=
          (finrank_eq_one_iff_of_nonzero' (⟨x, hx.2⟩ : rootSpace a χ) hxne).mp
            (hdim α) ⟨y, hy⟩
        have he : c • x = y := congrArg Subtype.val hc
        rw [← he]
        exact b.smul_mem c hx.1
      let β : {α : a.root // (rootSpace a (α.1 : a → ℝ)).toSubmodule ≤ b.toSubmodule} :=
        ⟨α, hroot⟩
      apply (show (⨆ α : {α : a.root //
        (rootSpace a (α.1 : a → ℝ)).toSubmodule ≤ b.toSubmodule},
        (rootSpace a (α.1.1 : a → ℝ)).toSubmodule) ≤ _ from le_sup_right)
      exact (le_iSup (fun α : {α : a.root //
        (rootSpace a (α.1 : a → ℝ)).toSubmodule ≤ b.toSubmodule} ↦
          (rootSpace a (α.1.1 : a → ℝ)).toSubmodule) β) hx.2

end Langlands.RealCoveringGroups
