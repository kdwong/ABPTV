import LieGroups.HomomorphismUniqueness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicAdjointTangent

/-!
# The split Cartan and root comparison for the algebraic adjoint action

The fixed space of the split torus identifies its differential image. This gives the
Cartan subalgebra, the correspondence of algebraic and Lie roots, and the scalar
comparison of complex conjugation on root vectors.
The home entries are `unitary_shimura.algebraic_cartan_lie_comparison` and
`unitary_shimura.root_endpoint_and_weyl_comparisons`.

This module retains the original entry point for the full adjoint comparison.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme
open Langlands.AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj MonoidalCategory Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

section DifferentiateWeight

attribute [local instance] LieRing.ofAssociativeRing adjointWeightMinSmoothness

section AlgebraicWeight

local notation "R" => CommRingCat.of ℝ

attribute [local instance] adjointWeightPointTopology adjointWeightPointChart
  adjointWeightPointLieGroup adjointWeightAmbientAffine adjointWeightAmbientT2

variable (G T : Scheme) [G.Over (Spec R)] [IsAlgebraicGroup G (Spec R)] [Smooth (G ↘ Spec R)]
  [T.Over (Spec R)] [GrpObj (T.asOver (Spec R))] [IsAffine T] [Smooth (T ↘ Spec R)]

local notation "IG" => 𝓘(ℝ, Fin (realPointsDimension G) → ℝ)
local notation "IT" => 𝓘(ℝ, Fin (realPointsDimension T) → ℝ)


set_option backward.isDefEq.respectTransparency false in
/-- The original split real torus fixes exactly the vectors commuting with the
image of its differential. -/
theorem lieAdjoint_fixed_iff_lieBracket_zero
    (j : T ⟶ G) [j.IsOver (Spec R)] [IsMonHom (j.asOver (Spec R))]
    (hT : Langlands.Tori.IsSplitTorus ℝ (Grp.mk (T.asOver (Spec R))))
    (X : GroupLieAlgebra IG (points ℝ G ℝ)) :
    (∀ t : points ℝ T ℝ, LieGroups.lieAdjoint (I := IG) (realPointsMap j t) X = X) ↔
    ∀ v : GroupLieAlgebra IT (points ℝ T ℝ),
      ⁅LieGroups.homLieDifferential (I := IT) (J := IG) (realPointsMap j) v, X⁆ = 0 := by
  let χ : Langlands.Tori.CharacterGroup R (Grp.mk (T.asOver (Spec R))) :=
    (0 : Grp.mk (T.asOver (Spec R)) ⟶ 𝔾ₘ R)
  have hvalue (t : points ℝ T ℝ) : (characterRealUnit χ t : ℝ) = 1 :=
    characterRealUnit_trivial_val T t
  have hd : (fun t : points ℝ T ℝ ↦ (characterRealUnit χ t : ℝ)) = fun _ ↦ 1 := funext hvalue
  simpa only [hd, hvalue, one_smul, mvfderiv_const, zero_apply, zero_smul]
    using lieAdjoint_weight_iff_lieBracket_weight G T j hT χ X

set_option backward.isDefEq.respectTransparency false in
/-- When the original split torus is its own algebraic centralizer, its
differential image is the fixed space of its adjoint action on the original tangent Lie algebra. -/
theorem mem_range_torusDifferential_iff_lieAdjoint_fixed
    (j : T ⟶ G) [j.IsOver (Spec R)] [IsMonHom (j.asOver (Spec R))] [IsClosedImmersion j]
    (hT : Langlands.Tori.IsSplitTorus ℝ (Grp.mk (T.asOver (Spec R))))
    (hcentralizer : ∀ g : points ℝ G ℝ,
      j.asOver (Spec R) ≫ conjugationByRealPoint G g = j.asOver (Spec R) →
        ∃ a : points ℝ T ℝ, realPointsMap j a = g)
    (X : GroupLieAlgebra IG (points ℝ G ℝ)) :
    X ∈ (LieGroups.homLieDifferential (I := IT) (J := IG) (realPointsMap j)).toLinearMap.range ↔
      ∀ a : points ℝ T ℝ, LieGroups.lieAdjoint (I := IG) (realPointsMap j a) X = X := by
  let i := realPointsMap j
  obtain ⟨hemb, hi, hinj⟩ := realPointsMap_smoothClosedEmbedding T j
  constructor
  · rintro ⟨v, rfl⟩ a
    have hc : (MulAut.conj a).toMonoidHom = MonoidHom.id (points ℝ T ℝ) := by
      apply MonoidHom.ext
      intro b
      change a * b * a⁻¹ = b
      rw [Langlands.Tori.realPoints_mul_comm (Grp.mk (T.asOver (Spec R))) hT a b,
        mul_inv_cancel_right]
    have hAd : LieGroups.lieAdjoint (I := IT) a v = v := by
      simp only [LieGroups.lieAdjoint, hc, LieGroups.homLieDifferential_id,
        ContinuousLinearMap.id_apply]
    have h := LieGroups.homLieDifferential_adjoint (I := IT) (J := IG) i hi a v
    rw [hAd] at h
    exact h.symm
  · intro hX
    obtain ⟨curve, ⟨hγs, hγ0, hγm, hγd⟩, _⟩ := exists_unique_smooth_oneParameter (I := IG) X
    have hcomm (a : points ℝ T ℝ) (s : ℝ) : i a * curve s = curve s * i a := by
      have h := smooth_oneParameter_fixed_of_mfderiv_fixed (MulAut.conj (i a))
        (LieGroups.contMDiff_conjugation (I := IG) (i a)) hγs hγ0 hγm (by
          rw [hγd]
          exact hX a) s
      change i a * curve s * (i a)⁻¹ = curve s at h
      exact mul_inv_eq_iff_eq_mul.mp h
    have hfactor (s : ℝ) : ∃ a : points ℝ T ℝ, i a = curve s := by
      apply hcentralizer (curve s)
      let : IsAffine (G.asOver (Spec R)).left := inferInstanceAs (IsAffine G)
      apply Langlands.Tori.eq_of_comp_squareRealPoints (Grp.mk (T.asOver (Spec R))) hT
      intro p
      rw [← Category.assoc, realPoint_comp_conjugationByRealPoint G]
      change curve s * i (p ^ 2) * (curve s)⁻¹ = i (p ^ 2)
      rw [← hcomm (p ^ 2) s, mul_inv_cancel_right]
    choose lifted hδ using hfactor
    have hδ0 : lifted 0 = 1 := hemb.isEmbedding.injective (by rw [hδ, hγ0, map_one])
    have hcomp : (i : points ℝ T ℝ → points ℝ G ℝ) ∘ lifted = curve := funext hδ
    have hδc : Continuous lifted := by
      apply hemb.isEmbedding.continuous_iff.mpr
      rw [hcomp]
      exact hγs.continuous
    have hδs : ContMDiffAt 𝓘(ℝ, ℝ) IT ∞ lifted 0 := by
      apply contMDiffAt_of_comp_of_injective_mfderiv (I := IT) (J := IG)
        (K := 𝓘(ℝ, ℝ)) (f := i)
      · exact hi.contMDiffAt
      · exact hinj (lifted 0)
      · exact hδc.continuousAt
      · rw [hcomp]
        exact hγs.contMDiffAt
    refine ⟨mfderiv 𝓘(ℝ, ℝ) IT lifted 0 (1 : ℝ), ?_⟩
    have hchain := mfderiv_comp_apply_of_eq (x := (0 : ℝ))
      (hi.mdifferentiableAt (x := (1 : points ℝ T ℝ)) (by simp))
      (hδs.mdifferentiableAt (by simp)) hδ0 (1 : ℝ)
    rw [hcomp, hγd] at hchain
    exact hchain.symm

/-- If the original split torus is its own algebraic centralizer, the zero
Lie weight space is the image of the differential of the torus inclusion. -/
theorem mem_range_torusDifferential_iff_lieBracket_zero
    (j : T ⟶ G) [j.IsOver (Spec R)] [IsMonHom (j.asOver (Spec R))] [IsClosedImmersion j]
    (hT : Langlands.Tori.IsSplitTorus ℝ (Grp.mk (T.asOver (Spec R))))
    (hcentralizer : ∀ g : points ℝ G ℝ,
      j.asOver (Spec R) ≫ conjugationByRealPoint G g = j.asOver (Spec R) →
        ∃ a : points ℝ T ℝ, realPointsMap j a = g)
    (X : GroupLieAlgebra IG (points ℝ G ℝ)) :
    X ∈ (LieGroups.homLieDifferential (I := IT) (J := IG) (realPointsMap j)).toLinearMap.range ↔
    ∀ v : GroupLieAlgebra IT (points ℝ T ℝ),
      ⁅LieGroups.homLieDifferential (I := IT) (J := IG) (realPointsMap j) v, X⁆ = 0 :=
  (mem_range_torusDifferential_iff_lieAdjoint_fixed G T j hT hcentralizer X).trans
    (lieAdjoint_fixed_iff_lieBracket_zero G T j hT X)

set_option backward.isDefEq.respectTransparency false in
/-- A point of a split torus in a connected real group is central exactly
when every nontrivial algebraic adjoint weight takes the value one there.
The weights and the point are those of the given algebraic torus.

Blueprint: unitary_shimura.algebraic_cartan_lie_comparison
-/
theorem realPointsMap_mem_center_iff_adjoint_weights
    [ConnectedSpace (points ℝ G ℝ)]
    (j : T ⟶ G) [j.IsOver (Spec R)] [IsMonHom (j.asOver (Spec R))]
    (hT : Langlands.Tori.IsSplitTorus ℝ (Grp.mk (T.asOver (Spec R))))
    (t : points ℝ T ℝ) :
    realPointsMap j t ∈ Subgroup.center (points ℝ G ℝ) ↔
      ∀ (χ : Langlands.Tori.CharacterGroup R (Grp.mk (T.asOver (Spec R))))
        (_ : χ ≠ (0 : Grp.mk (T.asOver (Spec R)) ⟶ 𝔾ₘ R))
        (X : GroupLieAlgebra IG (points ℝ G ℝ)),
        X ≠ 0 → IsAlgebraicAdjointWeight G T j χ X → characterRealUnit χ t = 1 := by
  let g := realPointsMap j t
  let V := GroupLieAlgebra IG (points ℝ G ℝ)
  let A := LieGroups.lieAdjoint (I := IG) g
  let c := (MulAut.conj g).toMonoidHom
  have hcentral : g ∈ Subgroup.center (points ℝ G ℝ) ↔ c = MonoidHom.id _ := by
    constructor
    · intro hg
      apply MonoidHom.ext
      intro x
      change g * x * g⁻¹ = x
      rw [← Subgroup.mem_center_iff.mp hg x, mul_assoc, mul_inv_cancel, mul_one]
    · intro hc
      apply Subgroup.mem_center_iff.mpr
      intro x
      have hx : g * x * g⁻¹ = x := DFunLike.congr_fun hc x
      simpa only [mul_assoc, inv_mul_cancel, mul_one] using
        (congrArg (fun y ↦ y * g) hx).symm
  have hdiff : c = MonoidHom.id _ ↔ A = ContinuousLinearMap.id ℝ V := by
    constructor
    · intro hc
      change LieGroups.homLieDifferential (I := IG) (J := IG) c = _
      rw [hc, LieGroups.homLieDifferential_id]
    · intro hA
      apply LieGroups.hom_eq_of_homLieDifferential_eq c (MonoidHom.id _)
        (LieGroups.contMDiff_conjugation (I := IG) g) contMDiff_id
      rw [LieGroups.homLieDifferential_id]
      exact hA
  change g ∈ Subgroup.center (points ℝ G ℝ) ↔ _
  rw [hcentral, hdiff]
  constructor
  · intro hA χ _ X hX hχ
    have he := (lieAdjoint_weight_iff_dualNumber_conjugation G T j hT χ X).mpr hχ t
    change A X = (characterRealUnit χ t : ℝ) • X at he
    rw [hA, ContinuousLinearMap.id_apply] at he
    apply Units.ext
    apply smul_left_injective ℝ hX
    simpa only [Units.val_one, one_smul] using he.symm
  · intro h
    apply ContinuousLinearMap.ext
    intro X
    obtain ⟨n, χ, w, hX, hw⟩ := exists_character_adjoint_weight_sum G T j hT X
    have hfixed (i : Fin n) : A (w i) = w i := by
      by_cases hw₀ : w i = 0
      · rw [hw₀, map_zero]
      have he := (hw i).1 t
      change A (w i) = (characterRealUnit (χ i) t : ℝ) • w i at he
      have hvalue : (characterRealUnit (χ i) t : ℝ) = 1 := by
        by_cases hχ₀ : χ i = (0 : Grp.mk (T.asOver (Spec R)) ⟶ 𝔾ₘ R)
        · rw [hχ₀]
          exact characterRealUnit_trivial_val T t
        · exact congrArg Units.val (h (χ i) hχ₀ (w i) hw₀
            ((lieAdjoint_weight_iff_dualNumber_conjugation G T j hT _ _).mp (hw i).1))
      rwa [hvalue, one_smul] at he
    change A X = X
    calc
      A X = ∑ i, A (w i) := by rw [hX, map_sum]
      _ = ∑ i, w i := Finset.sum_congr rfl fun i _ ↦ hfixed i
      _ = X := hX.symm



set_option backward.isDefEq.respectTransparency false in
/-- If a cocharacter pairs evenly with every algebraic adjoint root and
oddly with some algebraic character, its value at minus one is a nonidentity
central point of the given connected real group.

Blueprint: unitary_shimura.algebraic_cartan_lie_comparison
-/
theorem realPointsMap_cocharacter_neg_one_central_ne_one
    [ConnectedSpace (points ℝ G ℝ)]
    (j : T ⟶ G) [j.IsOver (Spec R)] [IsMonHom (j.asOver (Spec R))] [IsClosedImmersion j]
    (hT : Langlands.Tori.IsSplitTorus ℝ (Grp.mk (T.asOver (Spec R))))
    (c : Langlands.Tori.CocharacterGroup R (Grp.mk (T.asOver (Spec R))))
    (heven : ∀ (χ : Langlands.Tori.CharacterGroup R (Grp.mk (T.asOver (Spec R))))
        (_ : χ ≠ (0 : Grp.mk (T.asOver (Spec R)) ⟶ 𝔾ₘ R))
        (X : GroupLieAlgebra IG (points ℝ G ℝ)),
        X ≠ 0 → IsAlgebraicAdjointWeight G T j χ X →
        ∃ n : ℤ, Even n ∧ c.hom.hom ≫ χ.hom.hom = (𝟙 (multiplicativeGroup R)) ^ n)
    (ξ : Langlands.Tori.CharacterGroup R (Grp.mk (T.asOver (Spec R))))
    (n : ℤ) (hn : Odd n) (hξ : c.hom.hom ≫ ξ.hom.hom = (𝟙 (multiplicativeGroup R)) ^ n) :
    let x := realPointsMap j (Langlands.Tori.cocharacterRealMap c (-1))
    x ∈ Subgroup.center (points ℝ G ℝ) ∧ x ≠ 1 := by
  constructor
  · apply (realPointsMap_mem_center_iff_adjoint_weights G T j hT _).mpr
    intro χ hχ X hX hweight
    obtain ⟨k, hk, hpair⟩ := heven χ hχ X hX hweight
    rw [characterRealUnit_cocharacterRealMap_of_eq_zpow χ c k hpair]
    exact hk.neg_one_zpow
  · intro hx
    have ht : Langlands.Tori.cocharacterRealMap c (-1) = (1 : points ℝ T ℝ) :=
      (realPointsMap_smoothClosedEmbedding T j).1.injective (hx.trans (realPointsMap j).map_one.symm)
    have hv := characterRealUnit_cocharacterRealMap_of_eq_zpow ξ c n hξ (-1)
    rw [ht, characterRealUnit_one, hn.neg_one_zpow] at hv
    have h := congrArg Units.val hv
    norm_num at h

set_option backward.isDefEq.respectTransparency false in
private def torusDifferentialEquiv
    (j : T ⟶ G) [j.IsOver (Spec R)] [IsMonHom (j.asOver (Spec R))] [IsClosedImmersion j] :
    GroupLieAlgebra IT (points ℝ T ℝ) ≃ₗ⁅ℝ⁆
      (LieGroups.homLieHom (realPointsMap j) (contMDiff_realPointsMap T j)).range :=
  LieEquiv.ofInjective _ ((realPointsMap_smoothClosedEmbedding T j).2.2 (1 : points ℝ T ℝ))

set_option backward.isDefEq.respectTransparency false in
private theorem mem_weightSpace_torusDifferential_iff
    (j : T ⟶ G) [j.IsOver (Spec R)] [IsMonHom (j.asOver (Spec R))] [IsClosedImmersion j]
    (hT : Langlands.Tori.IsSplitTorus ℝ (Grp.mk (T.asOver (Spec R))))
    (χ : Langlands.Tori.CharacterGroup R (Grp.mk (T.asOver (Spec R))))
    (X : GroupLieAlgebra IG (points ℝ G ℝ)) :
    X ∈ LieModule.weightSpace (GroupLieAlgebra IG (points ℝ G ℝ)) (fun h ↦
      mvfderiv IT (fun t ↦ (characterRealUnit χ t : ℝ)) (1 : points ℝ T ℝ)
        ((torusDifferentialEquiv G T j).symm h)) ↔
      ∀ t : points ℝ T ℝ, LieGroups.lieAdjoint (realPointsMap j t) X = (characterRealUnit χ t : ℝ) • X := by
  let V := GroupLieAlgebra IG (points ℝ G ℝ)
  let dj := LieGroups.homLieHom (realPointsMap j) (contMDiff_realPointsMap T j)
  let e := torusDifferentialEquiv G T j
  rw [LieModule.mem_weightSpace, lieAdjoint_weight_iff_lieBracket_weight G T j hT]
  constructor
  · intro h v
    have hh := h (e v)
    change ⁅dj v, X⁆ =
      mvfderiv IT (fun t ↦ (characterRealUnit χ t : ℝ)) (1 : points ℝ T ℝ) (e.symm (e v)) • X at hh
    rwa [e.symm_apply_apply] at hh
  · intro h u
    have he : dj (e.symm u) = (u : V) := congrArg Subtype.val (e.apply_symm_apply u)
    change ⁅(u : V), X⁆ = _
    rw [← he]
    exact h (e.symm u)

set_option backward.isDefEq.respectTransparency false in
theorem iSup_weightSpace_torusDifferential_eq_top
    (j : T ⟶ G) [j.IsOver (Spec R)] [IsMonHom (j.asOver (Spec R))] [IsClosedImmersion j]
    (hT : Langlands.Tori.IsSplitTorus ℝ (Grp.mk (T.asOver (Spec R)))) :
    ⨆ χ : Langlands.Tori.CharacterGroup R (Grp.mk (T.asOver (Spec R))),
      (LieModule.weightSpace (GroupLieAlgebra IG (points ℝ G ℝ)) (fun h ↦
        mvfderiv IT (fun t ↦ (characterRealUnit χ t : ℝ)) (1 : points ℝ T ℝ)
          ((torusDifferentialEquiv G T j).symm h))).toSubmodule = ⊤ := by
  apply top_unique
  intro X _
  obtain ⟨n, χ, w, hX, hw⟩ := exists_character_adjoint_weight_sum G T j hT X
  rw [hX]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem (χ i)
    ((mem_weightSpace_torusDifferential_iff G T j hT (χ i) (w i)).2 (hw i).1)

set_option backward.isDefEq.respectTransparency false in
/-- If the zero weight space equals the differential image of a split torus,
that image is a splitting Cartan subalgebra. -/
theorem torusDifferential_range_isCartanSubalgebra_and_isTriangularizable_of_zero_weight
    (j : T ⟶ G) [j.IsOver (Spec R)] [IsMonHom (j.asOver (Spec R))] [IsClosedImmersion j]
    (hT : Langlands.Tori.IsSplitTorus ℝ (Grp.mk (T.asOver (Spec R))))
    (hzero :
      let dj := LieGroups.homLieHom (realPointsMap j) (contMDiff_realPointsMap T j)
      ∀ X : GroupLieAlgebra IG (points ℝ G ℝ), X ∈ dj.range ↔ ∀ v, ⁅dj v, X⁆ = 0) :
    let dj := LieGroups.homLieHom (realPointsMap j) (contMDiff_realPointsMap T j)
    dj.range.IsCartanSubalgebra ∧
      LieModule.IsTriangularizable ℝ dj.range (GroupLieAlgebra IG (points ℝ G ℝ)) := by
  let V := GroupLieAlgebra IG (points ℝ G ℝ)
  let dj := LieGroups.homLieHom (realPointsMap j) (contMDiff_realPointsMap T j)
  let a := dj.range
  let e := torusDifferentialEquiv G T j
  have he (h : a) : dj (e.symm h) = (h : V) :=
    congrArg Subtype.val (e.apply_symm_apply h)
  let : IsLieAbelian a := ⟨fun h k ↦ Subtype.ext (by
    change ⁅(h : V), (k : V)⁆ = 0
    rw [← he h]
    exact (hzero k).1 k.property (e.symm h))⟩
  let Ξ := Langlands.Tori.CharacterGroup R (Grp.mk (T.asOver (Spec R)))
  let d (χ : Ξ) (h : a) : ℝ :=
    mvfderiv IT (fun t ↦ (characterRealUnit χ t : ℝ)) (1 : points ℝ T ℝ) (e.symm h)
  have hspan : ⨆ χ, (LieModule.weightSpace V (d χ)).toSubmodule = ⊤ :=
    iSup_weightSpace_torusDifferential_eq_top G T j hT
  have hzero' : (LieModule.weightSpace V (0 : a → ℝ)).toSubmodule = a.toSubmodule := by
    ext X
    change X ∈ LieModule.weightSpace V (0 : a → ℝ) ↔ X ∈ a
    rw [LieModule.mem_weightSpace]
    simp only [Pi.zero_apply, zero_smul]
    refine ⟨fun h ↦ (hzero X).2 (fun v ↦ h (e v)), fun h u ↦ ?_⟩
    change ⁅(u : V), X⁆ = 0
    rw [← he u]
    exact (hzero X).1 h (e.symm u)
  exact isCartanSubalgebra_and_isTriangularizable_of_weight_decomposition a d hspan hzero'

set_option backward.isDefEq.respectTransparency false in
/-- A self-centralizing algebraic split torus gives a splitting Cartan
subalgebra in the Lie algebra of the original real-point group. -/
theorem torusDifferential_range_isCartanSubalgebra_and_isTriangularizable
    (j : T ⟶ G) [j.IsOver (Spec R)] [IsMonHom (j.asOver (Spec R))] [IsClosedImmersion j]
    (hT : Langlands.Tori.IsSplitTorus ℝ (Grp.mk (T.asOver (Spec R))))
    (hcentralizer : ∀ g : points ℝ G ℝ,
      j.asOver (Spec R) ≫ conjugationByRealPoint G g = j.asOver (Spec R) →
        ∃ a : points ℝ T ℝ, realPointsMap j a = g) :
    let dj := LieGroups.homLieHom (realPointsMap j) (contMDiff_realPointsMap T j)
    dj.range.IsCartanSubalgebra ∧
      LieModule.IsTriangularizable ℝ dj.range (GroupLieAlgebra IG (points ℝ G ℝ)) :=
  torusDifferential_range_isCartanSubalgebra_and_isTriangularizable_of_zero_weight G T j hT
    (mem_range_torusDifferential_iff_lieBracket_zero G T j hT hcentralizer)

set_option backward.isDefEq.respectTransparency false in
/-- Given the zero weight equality, differentiation bijects the occurring nontrivial
real-point adjoint characters with the nonzero Lie roots, with one-dimensional
root spaces in the derived ideal. -/
private theorem torusDifferential_bijOn_lieRoots_and_finrank_of_zero_weight
    (j : T ⟶ G) [j.IsOver (Spec R)] [IsMonHom (j.asOver (Spec R))] [IsClosedImmersion j]
    (hT : Langlands.Tori.IsSplitTorus ℝ (Grp.mk (T.asOver (Spec R))))
    (hzero :
      let dj := LieGroups.homLieHom (realPointsMap j) (contMDiff_realPointsMap T j)
      ∀ X : GroupLieAlgebra IG (points ℝ G ℝ), X ∈ dj.range ↔ ∀ v, ⁅dj v, X⁆ = 0)
    [LieAlgebra.HasCentralRadical ℝ (GroupLieAlgebra IG (points ℝ G ℝ))] :
    let V := GroupLieAlgebra IG (points ℝ G ℝ)
    let dj := LieGroups.homLieHom (realPointsMap j) (contMDiff_realPointsMap T j)
    let a := dj.range
    let e := torusDifferentialEquiv G T j
    let hC := torusDifferential_range_isCartanSubalgebra_and_isTriangularizable_of_zero_weight G T j hT hzero
    let := hC.1
    let A := Grp.mk (T.asOver (Spec R))
    let Ξ := Langlands.Tori.CharacterGroup R A
    let d (χ : Ξ) (h : a) : ℝ :=
      mvfderiv IT (fun t ↦ (characterRealUnit χ t : ℝ)) (1 : points ℝ T ℝ) (e.symm h)
    let roots := {ψ : a → ℝ | ψ ≠ 0 ∧ LieAlgebra.rootSpace a ψ ≠ ⊥}
    Set.BijOn d {χ : Ξ | χ ≠ (0 : A ⟶ 𝔾ₘ R) ∧ ∃ X : V, X ≠ 0 ∧
      ∀ t : points ℝ T ℝ, LieGroups.lieAdjoint (realPointsMap j t) X = (characterRealUnit χ t : ℝ) • X} roots ∧
    ∀ ψ ∈ roots, Module.finrank ℝ (LieAlgebra.rootSpace a ψ) = 1 ∧
      (LieAlgebra.rootSpace a ψ).toSubmodule ≤ (LieAlgebra.derivedSeries ℝ V 1).toSubmodule := by
  dsimp only
  let V := GroupLieAlgebra IG (points ℝ G ℝ)
  let dj := LieGroups.homLieHom (realPointsMap j) (contMDiff_realPointsMap T j)
  let a := dj.range
  let e := torusDifferentialEquiv G T j
  let hC := torusDifferential_range_isCartanSubalgebra_and_isTriangularizable_of_zero_weight G T j hT hzero
  let : a.IsCartanSubalgebra := hC.1
  let : LieModule.IsTriangularizable ℝ a V := hC.2
  let A := Grp.mk (T.asOver (Spec R))
  let Ξ := Langlands.Tori.CharacterGroup R A
  let d (χ : Ξ) (h : a) : ℝ :=
    mvfderiv IT (fun t ↦ (characterRealUnit χ t : ℝ)) (1 : points ℝ T ℝ) (e.symm h)
  let χ₀ : Ξ := (0 : A ⟶ 𝔾ₘ R)
  have hinj : Function.Injective d := by
    intro χ ξ h
    let : IsAffine A.X.left := inferInstanceAs (IsAffine T)
    let : Smooth (A.X.left ↘ Spec R) := inferInstanceAs (Smooth (T ↘ Spec R))
    refine characterRealValue_mvfderiv_injective A hT (ContinuousLinearMap.ext fun v ↦ ?_)
    have hh := congrFun h (e v)
    change mvfderiv IT (fun t ↦ (characterRealUnit χ t : ℝ)) (1 : points ℝ T ℝ) (e.symm (e v)) =
      mvfderiv IT (fun t ↦ (characterRealUnit ξ t : ℝ)) (1 : points ℝ T ℝ) (e.symm (e v)) at hh
    rwa [e.symm_apply_apply] at hh
  have hd₀ : d χ₀ = 0 := by
    funext h
    have heval : (fun t : points ℝ T ℝ ↦ (characterRealUnit χ₀ t : ℝ)) = fun _ ↦ 1 :=
      funext (characterRealUnit_trivial_val T)
    change mvfderiv IT (fun t ↦ (characterRealUnit χ₀ t : ℝ)) (1 : points ℝ T ℝ) (e.symm h) = 0
    rw [heval, mvfderiv_const, zero_apply]
  have hspan : ⨆ χ, (LieModule.weightSpace V (d χ)).toSubmodule = ⊤ :=
    iSup_weightSpace_torusDifferential_eq_top G T j hT
  have hsource : {χ : Ξ | d χ ≠ 0 ∧ LieModule.weightSpace V (d χ) ≠ ⊥} =
      {χ : Ξ | χ ≠ χ₀ ∧ ∃ X : V, X ≠ 0 ∧ ∀ t : points ℝ T ℝ,
        LieGroups.lieAdjoint (realPointsMap j t) X = (characterRealUnit χ t : ℝ) • X} := by
    ext χ
    apply and_congr (not_congr ⟨fun h ↦ hinj (h.trans hd₀.symm), fun h ↦ h.symm ▸ hd₀⟩)
    rw [ne_eq, LieSubmodule.eq_bot_iff]
    push Not
    refine exists_congr fun X ↦ ?_
    rw [mem_weightSpace_torusDifferential_iff G T j hT]
    exact and_comm
  have hb := bijOn_lieRoots_of_spanning_weights a d hinj hspan
  rw [hsource] at hb
  refine ⟨hb, fun ψ hψ ↦ ?_⟩
  let : FiniteDimensional ℝ V := by
    change FiniteDimensional ℝ (Fin (realPointsDimension G) → ℝ)
    infer_instance
  exact finrank_rootSpace_and_le_derivedSeries_of_hasCentralRadical a ψ hψ.1 hψ.2

set_option backward.isDefEq.respectTransparency false in
/-- Differentiation bijects the occurring nontrivial algebraic characters of the
original real adjoint action with the nonzero Lie roots. If the original tangent
algebra has central radical, the corresponding root spaces are one dimensional
and lie in its actual derived ideal. -/
theorem torusDifferential_bijOn_lieRoots_and_finrank
    (j : T ⟶ G) [j.IsOver (Spec R)] [IsMonHom (j.asOver (Spec R))] [IsClosedImmersion j]
    (hT : Langlands.Tori.IsSplitTorus ℝ (Grp.mk (T.asOver (Spec R))))
    (hcentralizer : ∀ g : points ℝ G ℝ,
      j.asOver (Spec R) ≫ conjugationByRealPoint G g = j.asOver (Spec R) →
        ∃ a : points ℝ T ℝ, realPointsMap j a = g)
    [LieAlgebra.HasCentralRadical ℝ (GroupLieAlgebra IG (points ℝ G ℝ))] :
    let V := GroupLieAlgebra IG (points ℝ G ℝ)
    let dj := LieGroups.homLieHom (realPointsMap j) (contMDiff_realPointsMap T j)
    let a := dj.range
    let e := torusDifferentialEquiv G T j
    let hC := torusDifferential_range_isCartanSubalgebra_and_isTriangularizable G T j hT hcentralizer
    let := hC.1
    let A := Grp.mk (T.asOver (Spec R))
    let Ξ := Langlands.Tori.CharacterGroup R A
    let d (χ : Ξ) (h : a) : ℝ :=
      mvfderiv IT (fun t ↦ (characterRealUnit χ t : ℝ)) (1 : points ℝ T ℝ) (e.symm h)
    let roots := {ψ : a → ℝ | ψ ≠ 0 ∧ LieAlgebra.rootSpace a ψ ≠ ⊥}
    Set.BijOn d {χ : Ξ | χ ≠ (0 : A ⟶ 𝔾ₘ R) ∧ ∃ X : V, X ≠ 0 ∧
      ∀ t : points ℝ T ℝ, LieGroups.lieAdjoint (realPointsMap j t) X = (characterRealUnit χ t : ℝ) • X} roots ∧
    ∀ ψ ∈ roots, Module.finrank ℝ (LieAlgebra.rootSpace a ψ) = 1 ∧
      (LieAlgebra.rootSpace a ψ).toSubmodule ≤ (LieAlgebra.derivedSeries ℝ V 1).toSubmodule :=
  torusDifferential_bijOn_lieRoots_and_finrank_of_zero_weight G T j hT
    (mem_range_torusDifferential_iff_lieBracket_zero G T j hT hcentralizer)

set_option backward.isDefEq.respectTransparency false in
/-- Given the zero weight equality, differentiation bijects the algebraic roots
with the nonzero Lie roots, with one-dimensional root spaces in the derived ideal. -/
theorem torusDifferential_bijOn_algebraicRoots_and_finrank_of_zero_weight
    (j : T ⟶ G) [j.IsOver (Spec R)] [IsMonHom (j.asOver (Spec R))] [IsClosedImmersion j]
    (hT : Langlands.Tori.IsSplitTorus ℝ (Grp.mk (T.asOver (Spec R))))
    (hzero :
      let dj := LieGroups.homLieHom (realPointsMap j) (contMDiff_realPointsMap T j)
      ∀ X : GroupLieAlgebra IG (points ℝ G ℝ), X ∈ dj.range ↔ ∀ v, ⁅dj v, X⁆ = 0)
    [LieAlgebra.HasCentralRadical ℝ (GroupLieAlgebra IG (points ℝ G ℝ))] :
    let V := GroupLieAlgebra IG (points ℝ G ℝ)
    let dj := LieGroups.homLieHom (realPointsMap j) (contMDiff_realPointsMap T j)
    let a := dj.range
    let e := torusDifferentialEquiv G T j
    let hC := torusDifferential_range_isCartanSubalgebra_and_isTriangularizable_of_zero_weight G T j hT hzero
    let := hC.1
    let A := Grp.mk (T.asOver (Spec R))
    let Ξ := Langlands.Tori.CharacterGroup R A
    let d (χ : Ξ) (h : a) : ℝ :=
      mvfderiv IT (fun t ↦ (characterRealUnit χ t : ℝ)) (1 : points ℝ T ℝ) (e.symm h)
    let roots := {ψ : a → ℝ | ψ ≠ 0 ∧ LieAlgebra.rootSpace a ψ ≠ ⊥}
    Set.BijOn d {χ : Ξ | χ ≠ (0 : A ⟶ 𝔾ₘ R) ∧ ∃ X : V, X ≠ 0 ∧
      IsAlgebraicAdjointWeight G T j χ X} roots ∧
    ∀ ψ ∈ roots, Module.finrank ℝ (LieAlgebra.rootSpace a ψ) = 1 ∧
      (LieAlgebra.rootSpace a ψ).toSubmodule ≤ (LieAlgebra.derivedSeries ℝ V 1).toSubmodule := by
  let A := Grp.mk (T.asOver (Spec R))
  let Ξ := Langlands.Tori.CharacterGroup R A
  let V := GroupLieAlgebra IG (points ℝ G ℝ)
  have hsource : {χ : Ξ | χ ≠ (0 : A ⟶ 𝔾ₘ R) ∧ ∃ X : V, X ≠ 0 ∧
      (∀ t : points ℝ T ℝ, LieGroups.lieAdjoint (realPointsMap j t) X = (characterRealUnit χ t : ℝ) • X)} =
      {χ : Ξ | χ ≠ (0 : A ⟶ 𝔾ₘ R) ∧ ∃ X : V, X ≠ 0 ∧
        IsAlgebraicAdjointWeight G T j χ X} := by
    ext χ
    exact and_congr Iff.rfl (exists_congr fun X ↦
      and_congr Iff.rfl (lieAdjoint_weight_iff_dualNumber_conjugation G T j hT χ X))
  have h := torusDifferential_bijOn_lieRoots_and_finrank_of_zero_weight G T j hT hzero
  dsimp only at h ⊢
  rw [hsource] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- Differentiation bijects the nontrivial characters of the algebraic adjoint
representation with nonzero eigenspaces and the nonzero roots of the real Lie
algebra. Each corresponding Lie root space is one dimensional in the derived ideal. -/
theorem torusDifferential_bijOn_algebraicRoots_and_finrank
    (j : T ⟶ G) [j.IsOver (Spec R)] [IsMonHom (j.asOver (Spec R))] [IsClosedImmersion j]
    (hT : Langlands.Tori.IsSplitTorus ℝ (Grp.mk (T.asOver (Spec R))))
    (hcentralizer : ∀ g : points ℝ G ℝ,
      j.asOver (Spec R) ≫ conjugationByRealPoint G g = j.asOver (Spec R) →
        ∃ a : points ℝ T ℝ, realPointsMap j a = g)
    [LieAlgebra.HasCentralRadical ℝ (GroupLieAlgebra IG (points ℝ G ℝ))] :
    let V := GroupLieAlgebra IG (points ℝ G ℝ)
    let dj := LieGroups.homLieHom (realPointsMap j) (contMDiff_realPointsMap T j)
    let a := dj.range
    let e := torusDifferentialEquiv G T j
    let hC := torusDifferential_range_isCartanSubalgebra_and_isTriangularizable G T j hT hcentralizer
    let := hC.1
    let A := Grp.mk (T.asOver (Spec R))
    let Ξ := Langlands.Tori.CharacterGroup R A
    let d (χ : Ξ) (h : a) : ℝ :=
      mvfderiv IT (fun t ↦ (characterRealUnit χ t : ℝ)) (1 : points ℝ T ℝ) (e.symm h)
    let roots := {ψ : a → ℝ | ψ ≠ 0 ∧ LieAlgebra.rootSpace a ψ ≠ ⊥}
    Set.BijOn d {χ : Ξ | χ ≠ (0 : A ⟶ 𝔾ₘ R) ∧ ∃ X : V, X ≠ 0 ∧
      IsAlgebraicAdjointWeight G T j χ X} roots ∧
    ∀ ψ ∈ roots, Module.finrank ℝ (LieAlgebra.rootSpace a ψ) = 1 ∧
      (LieAlgebra.rootSpace a ψ).toSubmodule ≤ (LieAlgebra.derivedSeries ℝ V 1).toSubmodule :=
  torusDifferential_bijOn_algebraicRoots_and_finrank_of_zero_weight G T j hT
    (mem_range_torusDifferential_iff_lieBracket_zero G T j hT hcentralizer)

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
/-- Complex normalizer conjugation carries the scalar extension of a nonzero
root vector to a nonzero complex multiple of any chosen nonzero real vector
of the transported root. The equality is on tangent points of the original
algebraic group.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem exists_complex_scalar_of_complex_conj_root_tangent
    (j : T ⟶ G) [j.IsOver (Spec R)] [IsMonHom (j.asOver (Spec R))] [IsClosedImmersion j]
    (hT : Langlands.Tori.IsSplitTorus ℝ (Grp.mk (T.asOver (Spec R))))
    (hzero :
      let dj := LieGroups.homLieHom (realPointsMap j) (contMDiff_realPointsMap T j)
      ∀ X : GroupLieAlgebra IG (points ℝ G ℝ), X ∈ dj.range ↔ ∀ v, ⁅dj v, X⁆ = 0)
    [LieAlgebra.HasCentralRadical ℝ (GroupLieAlgebra IG (points ℝ G ℝ))]
    (n : points ℝ G ℂ)
    (s : Grp.mk (T.asOver (Spec R)) ≅ Grp.mk (T.asOver (Spec R)))
    (hs : ∀ p : points ℝ T ℂ,
      p ≫ s.hom.hom.hom ≫ j.asOver (Spec R) = MulAut.conj n (p ≫ j.asOver (Spec R)))
    (χ : Langlands.Tori.CharacterGroup R (Grp.mk (T.asOver (Spec R))))
    (hχ : χ ≠ (0 : Grp.mk (T.asOver (Spec R)) ⟶ 𝔾ₘ R))
    (X Y : GroupLieAlgebra IG (points ℝ G ℝ)) (hX₀ : X ≠ 0) (hY₀ : Y ≠ 0)
    (hX : IsAlgebraicAdjointWeight G T j χ X) (hY : IsAlgebraicAdjointWeight G T j (s.inv ≫ χ) Y) :
    ∃ c : ℂ, c ≠ 0 ∧
      MulAut.conj (points.map ℝ G (TrivSqZeroExt.inlAlgHom ℝ ℂ ℂ) n)
        (points.map ℝ G (dualNumberBaseChange (Algebra.ofId ℝ ℂ) 1)
          (realPointTangent G (1 : points ℝ G ℝ) X).val) =
      points.map ℝ G (dualNumberBaseChange (Algebra.ofId ℝ ℂ) c)
        (realPointTangent G (1 : points ℝ G ℝ) Y).val := by
  let V := GroupLieAlgebra IG (points ℝ G ℝ)
  let a := (LieGroups.homLieHom (realPointsMap j) (contMDiff_realPointsMap T j)).range
  let χ' : Langlands.Tori.CharacterGroup R (Grp.mk (T.asOver (Spec R))) := s.inv ≫ χ
  let d (η' : Langlands.Tori.CharacterGroup R (Grp.mk (T.asOver (Spec R)))) (h : a) : ℝ :=
    mvfderiv IT (fun t ↦ (characterRealUnit η' t : ℝ)) (1 : points ℝ T ℝ)
      ((torusDifferentialEquiv G T j).symm h)
  let : a.IsCartanSubalgebra :=
    (torusDifferential_range_isCartanSubalgebra_and_isTriangularizable_of_zero_weight G T j hT hzero).1
  let W := LieAlgebra.rootSpace a (d χ')
  have hc := torusDifferential_bijOn_algebraicRoots_and_finrank_of_zero_weight G T j hT hzero
  dsimp only at hc
  have hbij := bijOn_algebraicAdjointRoots_of_complex_conj G T j hT n s hs
  dsimp only at hbij
  have horig : χ ≠ (0 : Grp.mk (T.asOver (Spec R)) ⟶ 𝔾ₘ R) ∧
      ∃ Z : V, Z ≠ 0 ∧ IsAlgebraicAdjointWeight G T j χ Z := ⟨hχ, X, hX₀, hX⟩
  have hχ' : χ' ≠ (0 : Grp.mk (T.asOver (Spec R)) ⟶ 𝔾ₘ R) := (hbij.1 horig).1
  have hsource : χ' ≠ (0 : Grp.mk (T.asOver (Spec R)) ⟶ 𝔾ₘ R) ∧
      ∃ Z : V, Z ≠ 0 ∧ IsAlgebraicAdjointWeight G T j χ' Z := ⟨hχ', Y, hY₀, hY⟩
  have hroot : d χ' ∈ {ψ : a → ℝ | ψ ≠ 0 ∧ LieAlgebra.rootSpace a ψ ≠ ⊥} := hc.1.1 hsource
  have hdim : Module.finrank ℝ W = 1 := (hc.2 _ hroot).1
  have hmem (Z : V) (hZ : IsAlgebraicAdjointWeight G T j χ' Z) : Z ∈ W :=
    (LieModule.weightSpace_le_genWeightSpace V (d χ')) <|
    (mem_weightSpace_torusDifferential_iff G T j hT χ' Z).mpr
      ((lieAdjoint_weight_iff_dualNumber_conjugation G T j hT χ' Z).mpr hZ)
  obtain ⟨v, w, hne, hv, hw, hQ⟩ :=
    exists_real_imaginary_tangent_of_complex_conj_weight G T j hT n s hs χ X hX₀ hX
  let y : W := ⟨Y, hmem Y hY⟩
  have hy : y ≠ 0 := fun h ↦ hY₀ (congrArg Subtype.val h)
  obtain ⟨r, hr⟩ := exists_smul_eq_of_finrank_eq_one hdim hy (⟨v, hmem v hv⟩ : W)
  obtain ⟨t, ht⟩ := exists_smul_eq_of_finrank_eq_one hdim hy (⟨w, hmem w hw⟩ : W)
  have hr' : r • Y = v := congrArg Subtype.val hr
  have ht' : t • Y = w := congrArg Subtype.val ht
  let c : ℂ := (r : ℂ) + (t : ℂ) * Complex.I
  refine ⟨c, ?_, ?_⟩
  · intro h
    have hr₀ : r = 0 := by simpa [c] using congrArg Complex.re h
    have ht₀ : t = 0 := by simpa [c] using congrArg Complex.im h
    exact hne.elim (fun h ↦ h (by rw [← hr', hr₀, zero_smul]))
      (fun h ↦ h (by rw [← ht', ht₀, zero_smul]))
  · let : Algebra ℝ Γ(G, ⊤) := AlgHomPointsPresheaf.gammaAlgebra R (G.asOver (Spec R))
    let q := (realPointTangent G (1 : points ℝ G ℝ) Y).val
    let Q := MulAut.conj (points.map ℝ G (TrivSqZeroExt.inlAlgHom ℝ ℂ ℂ) n)
      (points.map ℝ G (dualNumberBaseChange (Algebra.ofId ℝ ℂ) 1)
        (realPointTangent G (1 : points ℝ G ℝ) X).val)
    apply (pointAlgHomEquiv G).injective
    change pointAlgHom G Q = pointAlgHom G (points.map ℝ G (dualNumberBaseChange (Algebra.ofId ℝ ℂ) c) q)
    apply AlgHom.ext
    intro b
    have hsmul (m : ℝ) : realPointTangentLieEquiv G (m • Y) b =
        m * realPointTangentLieEquiv G Y b := by
      rw [realPointTangentLieEquiv_apply, realPointTangentLieEquiv_apply, map_smul, smul_eq_mul]
    have hQ' := hQ b
    change pointAlgHom G Q b = _ at hQ'
    rw [hQ', pointAlgHom_points_map, AlgHom.comp_apply, dualNumberBaseChange_apply]
    dsimp only [q]
    rw [pointAlgHom_realTangent_coordinates, ← realPointTangentLieEquiv_apply, ← hr', ← ht',
      hsmul, hsmul]
    apply TrivSqZeroExt.ext
    · rfl
    · change ((r * realPointTangentLieEquiv G Y b : ℝ) : ℂ) +
        ((t * realPointTangentLieEquiv G Y b : ℝ) : ℂ) * Complex.I =
        c * (realPointTangentLieEquiv G Y b : ℂ)
      push_cast
      dsimp only [c]
      ring

end AlgebraicWeight

end DifferentiateWeight

end Langlands.RealCoveringGroups
