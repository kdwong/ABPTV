import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.Algebra.Lie.Weights.Killing
import LanglandsLean.RepresentationTheory.RealCoveringGroups.VectorCharacterRootDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GenuineNormalizedInducingDifferential
import Mathlib.Tactic.Ring

/-! # Pairing the original normalized inducing differentials -/

noncomputable section

open scoped ContDiff Manifold ComplexConjugate

namespace Langlands.RealCoveringGroups

section BorelTrace

attribute [local instance] LieRing.ofAssociativeRing

open LieAlgebra LieModule
open scoped Classical


variable {EB HB B EG HG G A : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB] [CompleteSpace EB]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG] [CompleteSpace EG]
  [TopologicalSpace HB] [TopologicalSpace HG]
  (IB : ModelWithCorners ℝ EB HB) (IG : ModelWithCorners ℝ EG HG)
  [Group B] [TopologicalSpace B] [ChartedSpace HB B] [LieGroup IB ∞ B]
  [BoundarylessManifold IB B] [T2Space B]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

local instance originalBorelTraceTangentFiniteDimensional {E H Q : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [Group Q] [TopologicalSpace Q] [ChartedSpace H Q] :
    FiniteDimensional ℝ (GroupLieAlgebra I Q) :=
  inferInstanceAs (FiniteDimensional ℝ E)

variable [IsKilling ℝ (GroupLieAlgebra IG G)]
  (j : B →* G) (hj : ContMDiff IB IG ∞ j)
  (hji : Function.Injective (LieGroups.homLieDifferential (I := IB) (J := IG) j))
  (a : LieSubalgebra ℝ (GroupLieAlgebra IG G)) [a.IsCartanSubalgebra]
  [IsTriangularizable ℝ a (GroupLieAlgebra IG G)]
  (positive : Finset a.root) (c : a ≃ₗ[ℝ] A)
  (logA : B →* Multiplicative A)
  (hlog : ContMDiff IB 𝓘(ℝ, A) ∞ (fun b : B ↦ (logA b).toAdd))

variable
  (hImage : (LieGroups.homLieHom j hj).toLinearMap.range = a.toSubmodule ⊔
    ⨆ α : {α : a.root // α ∈ positive}, (rootSpace a α.1.1).toSubmodule)
  (hCartan : ∀ (Y : GroupLieAlgebra IB B) (hY : LieGroups.homLieHom j hj Y ∈ a),
    mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 Y =
      c ⟨(LieGroups.homLieHom j hj) Y, hY⟩)

include hji hlog hImage hCartan

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
omit [FiniteDimensional ℝ A] in
/-- The logarithmic sum of the original positive roots is the adjoint trace
on the original Borel Lie algebra. The homomorphism to the linear group may
be the Borel inclusion or the corresponding inclusion followed by the
covering projection.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem borel_logarithmic_root_sum_eq_trace_ad (Y : GroupLieAlgebra IB B) :
    (∑ α ∈ (positive.image fun α ↦
      (Weight.toLinear ℝ a (GroupLieAlgebra IG G) α.1).comp c.symm.toLinearMap), α)
      (mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 Y) =
      LinearMap.trace ℝ (GroupLieAlgebra IB B) (LieAlgebra.ad ℝ (GroupLieAlgebra IB B) Y) := by
  classical
  let P : Set a.root := ↑positive
  let αA (α : a.root) := (Weight.toLinear ℝ a (GroupLieAlgebra IG G) α.1).comp c.symm.toLinearMap
  let S : GroupLieAlgebra IB B →ₗ[ℝ] ℝ :=
    (∑ α ∈ (positive.image fun α ↦
      (Weight.toLinear ℝ a (GroupLieAlgebra IG G) α.1).comp c.symm.toLinearMap), α).comp ((mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) (1 : B))).toLinearMap
  have hαA : Function.Injective αA := by
    intro α β h
    apply Subtype.ext
    ext X
    have he := LinearMap.congr_fun h (c X)
    simpa only [αA, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, Weight.toLinear_apply] using he
  have hsum (X : a) : (∑ α ∈ (positive.image fun α ↦
      (Weight.toLinear ℝ a (GroupLieAlgebra IG G) α.1).comp c.symm.toLinearMap), α) (c X) =
      ∑ α : P, α.1.1 X := by
    rw [LinearMap.sum_apply]
    change ∑ α ∈ positive.image αA,
      α (c X) = _
    rw [Finset.sum_image (fun α _ β _ h ↦ hαA h)]
    simp only [αA, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      Weight.toLinear_apply]
    have he := Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset a.root))
      (p := fun α ↦ α ∈ positive) (fun α ↦ α.1 X)
    have hs : (Finset.univ : Finset a.root).filter (fun α ↦ α ∈ positive) = positive := by
      ext α
      simp
    rw [Finset.subtype_univ, hs] at he
    exact he.symm
  let f := LieGroups.homLieHom j hj
  let L := GroupLieAlgebra IB B
  let w : Option P → a → ℝ := fun i ↦ i.elim 0 (fun α ↦ α.1.1)
  have hw : Function.Injective w := by
    intro i j h
    cases i <;> cases j
    · rfl
    · exact (a.isNonZero_coe_root _ h.symm).elim
    · exact (a.isNonZero_coe_root _ h).elim
    · congr 1
      apply Subtype.ext
      apply Subtype.ext
      exact DFunLike.coe_injective h
  let R (i : Option P) := (rootSpace a (w i)).toSubmodule
  have hInd : iSupIndep R :=
    (LieSubmodule.iSupIndep_toSubmodule.mpr
      (iSupIndep_genWeightSpace ℝ a (GroupLieAlgebra IG G))).comp hw
  have hR : f.toLinearMap.range = ⨆ i, R i := by
    rw [iSup_option, hImage]
    change _ = (rootSpace a 0).toSubmodule ⊔ _
    rw [rootSpace_zero_eq]
    rfl
  let E := S - (LinearMap.trace ℝ L).comp (LieAlgebra.ad ℝ L).toLinearMap
  have hECartan (X : L) (hX : f X ∈ a) : E X = 0 := by
    let H : a := ⟨f X, hX⟩
    let F := LieAlgebra.ad ℝ (GroupLieAlgebra IG G) (f X)
    have heig (i : Option P) (y : GroupLieAlgebra IG G) (hy : y ∈ R i) :
        F y = w i H • y := IsKilling.lie_eq_smul_of_mem_rootSpace hy H
    have hF (i : Option P) : Set.MapsTo F (R i) (R i) := by
      intro y hy
      rw [heig i y hy]
      exact (R i).smul_mem _ hy
    have hrange : f.toLinearMap.range = ⨆ i ∈ (Finset.univ : Finset (Option P)), R i := by
      simpa only [Finset.mem_univ, iSup_pos] using hR
    have hind : iSupIndep (fun i : (Finset.univ : Finset (Option P)) ↦ R i.val) :=
      hInd.comp Subtype.val_injective
    have hstable : Set.MapsTo F f.toLinearMap.range f.toLinearMap.range := by
      intro y hy
      obtain ⟨Z, rfl⟩ := hy
      exact ⟨⁅X, Z⁆, f.map_lie X Z⟩
    let e := LinearEquiv.ofInjective f.toLinearMap hji
    have hconj : e.conj (LieAlgebra.ad ℝ L X) = F.restrict hstable := by
      apply LinearMap.ext
      intro y
      obtain ⟨Z, rfl⟩ := e.surjective y
      rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
      exact Subtype.ext (f.map_lie X Z)
    have htrace : LinearMap.trace ℝ L (LieAlgebra.ad ℝ L X) =
        ∑ i, w i H * (Module.finrank ℝ (R i) : ℝ) := by
      rw [← LinearMap.trace_conj' (LieAlgebra.ad ℝ L X) e, hconj,
        LinearMap.trace_eq_sum_trace_restrict_of_eq_biSup _ hind hF _ hrange hstable]
      apply Finset.sum_congr rfl
      intro i _
      have hblock : F.restrict (hF i) = w i H • LinearMap.id := by
        apply LinearMap.ext
        exact fun y ↦ Subtype.ext (heig i y y.property)
      rw [hblock, map_smul, LinearMap.trace_id, smul_eq_mul]
    apply sub_eq_zero.mpr
    change (∑ α ∈ positive.image αA, α)
      (mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 X) = LinearMap.trace ℝ L (LieAlgebra.ad ℝ L X)
    rw [hCartan X hX, hsum, htrace, Fintype.sum_option]
    change _ = 0 * _ + _
    rw [zero_mul, zero_add]
    apply Finset.sum_congr rfl
    intro α _
    change α.1.1 H = α.1.1 H * (Module.finrank ℝ (rootSpace a α.1.1) : ℝ)
    rw [IsKilling.finrank_rootSpace_eq_one α.1.1 (a.isNonZero_coe_root α.1), Nat.cast_one, mul_one]
  have hEBr (X Z : L) : E ⁅X, Z⁆ = 0 := by
    change (∑ α ∈ positive.image αA, α)
      (mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 ⁅X, Z⁆) -
      LinearMap.trace ℝ L (LieAlgebra.ad ℝ L ⁅X, Z⁆) = 0
    rw [vectorCharacter_mfderiv_bracket_eq_zero IB logA hlog, map_zero,
      (LieAlgebra.ad ℝ L).map_lie, LinearMap.trace_lie, sub_zero]
  have hA : a.toSubmodule ≤ f.toLinearMap.range := hImage.symm ▸ le_sup_left
  have hSpan : f.toLinearMap.range ≤ E.ker.map f.toLinearMap := by
    rw [hImage]
    refine sup_le ?_ (iSup_le fun α : P ↦ ?_)
    · intro x hx
      obtain ⟨X, hX⟩ := hA hx
      exact ⟨X, LinearMap.mem_ker.mpr (hECartan X (hX ▸ hx)), hX⟩
    · intro x hx
      have hroot : (rootSpace a α.1.1).toSubmodule ≤ f.toLinearMap.range :=
        hImage.symm ▸ (le_iSup (fun β : P ↦ (rootSpace a β.1.1).toSubmodule) α).trans le_sup_right
      obtain ⟨X, hX⟩ := hroot hx
      obtain ⟨H, hH⟩ : ∃ H : a, α.1.1 H ≠ 0 := by
        by_contra! h
        exact a.isNonZero_coe_root α.1 (funext h)
      obtain ⟨Z, hZ⟩ := hA H.property
      have hbr : ⁅Z, X⁆ = α.1.1 H • X := by
        apply hji
        change f ⁅Z, X⁆ = f (α.1.1 H • X)
        rw [f.map_lie, map_smul, show f Z = (H : GroupLieAlgebra IG G) from hZ, show f X = x from hX]
        exact IsKilling.lie_eq_smul_of_mem_rootSpace hx H
      have hz := hEBr Z X
      rw [hbr, map_smul, smul_eq_mul] at hz
      exact ⟨X, LinearMap.mem_ker.mpr ((mul_eq_zero.mp hz).resolve_left hH), hX⟩
  obtain ⟨X, hX, hXY⟩ := hSpan (LinearMap.mem_range_self f.toLinearMap Y)
  have hXY' : X = Y := hji hXY
  exact sub_eq_zero.mp (hXY' ▸ LinearMap.mem_ker.mp hX)


end BorelTrace

end Langlands.RealCoveringGroups
