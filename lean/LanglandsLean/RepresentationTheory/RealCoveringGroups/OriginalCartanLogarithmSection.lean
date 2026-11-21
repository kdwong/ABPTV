import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothVectorCharacterUniqueness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitTorusLogarithm

/-!
# The original logarithm on the full original Cartan

The same original torus section and projection are used in the original
factorization identity. The finite exponent-two Cartan character kills
every original torus exponential. Injectivity gives the original full
Cartan logarithm, and exponential naturality gives its actual differential.

`Multiplicative V` denotes the additive real vector group in multiplicative
notation. The maps still take values in the original coordinate space V.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance originalCartanLogSectionRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

section TorusSection

variable {ET HT T C G : Type*}
  [NormedAddCommGroup ET] [NormedSpace ℝ ET] [CompleteSpace ET]
  [TopologicalSpace HT] (IT : ModelWithCorners ℝ ET HT)
  [Group T] [TopologicalSpace T] [ChartedSpace HT T] [LieGroup IT ∞ T]
  [BoundarylessManifold IT T] [T2Space T]
  [Group C] [Group G]

set_option backward.isDefEq.respectTransparency false in
/-- The original exponent-two Cartan character is trivial on every
original torus exponential in the original Borel section.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exponent_two_character_torus_exp_eq_one
    (i : C →* G) (s : T →* C) (M : Subgroup G)
    (hsquare : ∀ z : M, z ^ 2 = 1) (m : i.range →* M)
    (X : GroupLieAlgebra IT T) :
    m (i.rangeRestrict (s (lieGroupExp (I := IT) X))) = 1 := by
  let x := i.rangeRestrict (s (lieGroupExp (I := IT) ((1 / 2 : ℝ) • X)))
  have hx : x ^ 2 = i.rangeRestrict (s (lieGroupExp (I := IT) X)) := by
    rw [← map_pow, ← map_pow, ← lieGroupExp_natCast_smul]
    congr 3
    rw [smul_smul]
    norm_num
  rw [← hx, map_pow]
  exact hsquare (m x)

set_option backward.isDefEq.respectTransparency false in
/-- The same original section, projection and finite-positive
factorization determine the literal original Cartan logarithm.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem original_torus_section_logarithm
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (i : C →* G) (j : T →* G) (s : T →* C) (p : C →* T)
    (hsp : ∀ t : T, p (s t) = t) (his : ∀ t : T, i (s t) = j t)
    (hj : Function.Injective j)
    (hexp : Function.Injective (lieGroupExp (I := IT) (G := T)))
    (c : GroupLieAlgebra IT T ≃ₗ[ℝ] V)
    (M : Subgroup G) (hsquare : ∀ z : M, z ^ 2 = 1)
    (m : i.range →* M) (logA : i.range →* Multiplicative V)
    (hfactor : ∀ x : C, (m (i.rangeRestrict x) : G) *
      j (lieGroupExp (I := IT) (c.symm (logA (i.rangeRestrict x)).toAdd)) = j (p x))
    (X : GroupLieAlgebra IT T) :
    (logA (i.rangeRestrict (s (lieGroupExp (I := IT) X)))).toAdd = c X := by
  have hm := exponent_two_character_torus_exp_eq_one IT i s M hsquare m X
  have heq := hfactor (s (lieGroupExp (I := IT) X))
  rw [hm, Subgroup.coe_one, one_mul, hsp] at heq
  have hvector := hexp (hj heq)
  have h := congrArg c hvector
  simpa only [c.apply_symm_apply] using h

set_option backward.isDefEq.respectTransparency false in
/-- The original finite-positive factorization recovers the Borel
logarithm as the pullback of the split-torus logarithm. In particular,
the original Borel logarithm is smooth when its torus projection is.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem original_borel_logarithm_eq_comp_torus_logarithm
    {B EB HB V : Type*} [Group B] [TopologicalSpace B] [TopologicalSpace HB]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] (IB : ModelWithCorners ℝ EB HB)
    [ChartedSpace HB B] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (j : T →* G) (hj : Function.Injective j) (p : B →* T)
    (hp : ContMDiff IB IT ∞ p) (c : GroupLieAlgebra IT T ≃ₗ[ℝ] V)
    (logT : T →* Multiplicative V)
    (hT : ContMDiff IT 𝓘(ℝ, V) ∞ (fun t ↦ (logT t).toAdd))
    (hTex : ∀ X, (logT (lieGroupExp (I := IT) X)).toAdd = c X)
    (M : Subgroup G) (hM : ∀ x : M, x ^ 2 = 1)
    (m : B →* M) (logA : B →* Multiplicative V)
    (hfactor : ∀ b : B, (m b : G) *
      j (lieGroupExp (I := IT) (c.symm (logA b).toAdd)) = j (p b)) :
    logA = logT.comp p ∧ ContMDiff IB 𝓘(ℝ, V) ∞ (fun b ↦ (logA b).toAdd) := by
  have heq : logA = logT.comp p := by
    apply MonoidHom.ext
    intro b
    let x := lieGroupExp (I := IT) (c.symm (logA b).toAdd)
    let t := p b * x⁻¹
    have ht : j t = (m b : G) := by
      change j (p b * x⁻¹) = _
      rw [map_mul, map_inv, ← hfactor b]
      change (m b : G) * j x * (j x)⁻¹ = _
      exact mul_inv_cancel_right _ _
    have hpow : t ^ 2 = 1 := hj (by
      rw [map_pow, ht, ← Subgroup.coe_pow, hM, Subgroup.coe_one, map_one])
    have hzero : (logT t).toAdd = 0 := by
      have h := congrArg (fun y ↦ (logT y).toAdd) hpow
      have h₂ : (2 : ℝ) • (logT t).toAdd = 0 := by
        simpa only [map_pow, map_one, toAdd_pow, toAdd_one, ← Nat.cast_smul_eq_nsmul ℝ,
          Nat.cast_ofNat] using h
      exact (smul_eq_zero.mp h₂).resolve_left (by norm_num)
    have htx : t * x = p b := inv_mul_cancel_right _ _
    have hlog : (logT (p b)).toAdd = (logA b).toAdd := by
      rw [← htx, map_mul, toAdd_mul, hzero, zero_add]
      change (logT (lieGroupExp (I := IT) (c.symm (logA b).toAdd))).toAdd = _
      rw [hTex, c.apply_symm_apply]
    exact congrArg Multiplicative.ofAdd hlog.symm
  exact ⟨heq, heq.symm ▸ hT.comp hp⟩

end TorusSection

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- The actual original logarithm differential is the original full
Cartan coordinate map on the inverse image of the original Cartan
under the actual original Borel inclusion differential.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem original_logarithm_mfderiv_on_full_cartan
    {ET HT T C EG HG G EB HB V : Type*}
    [NormedAddCommGroup ET] [NormedSpace ℝ ET] [CompleteSpace ET]
    [FiniteDimensional ℝ ET] [TopologicalSpace HT]
    (IT : ModelWithCorners ℝ ET HT)
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB]
    [FiniteDimensional ℝ EB] [TopologicalSpace HB]
    (IB : ModelWithCorners ℝ EB HB)
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Group T] [TopologicalSpace T] [ChartedSpace HT T] [LieGroup IT ∞ T]
    [BoundarylessManifold IT T] [T2Space T]
    [Group C] [Group G] [TopologicalSpace G] [ChartedSpace HG G]
    [LieGroup IG ∞ G] [BoundarylessManifold IG G] [T2Space G]
    (i : C →* G) (j : T →* G) (s : T →* C) (p : C →* T)
    [ChartedSpace HB i.range] [LieGroup IB ∞ i.range]
    [BoundarylessManifold IB i.range]
    (hsp : ∀ t : T, p (s t) = t) (his : ∀ t : T, i (s t) = j t)
    (hj : Function.Injective j) (hjs : ContMDiff IT IG ∞ j)
    (hBi : ContMDiff IB IG ∞ (i.range.subtype : i.range → G))
    (hexp : Function.Injective (lieGroupExp (I := IT) (G := T)))
    (c : GroupLieAlgebra IT T ≃ₗ[ℝ] V)
    (a : LieSubalgebra ℝ (GroupLieAlgebra IG G)) (c₀ : a ≃ₗ[ℝ] V)
    (ha : (LieGroups.homLieDifferential (I := IT) (J := IG) j).toLinearMap.range =
      a.toSubmodule)
    (hc : ∀ X : GroupLieAlgebra IT T,
      (c₀.symm (c X) : GroupLieAlgebra IG G) =
        LieGroups.homLieDifferential (I := IT) (J := IG) j X)
    (M : Subgroup G) (hsquare : ∀ z : M, z ^ 2 = 1)
    (m : i.range →* M) (logA : i.range →* Multiplicative V)
    (hlogs : ContMDiff IB 𝓘(ℝ, V) ∞ (fun b ↦ (logA b).toAdd))
    (hfactor : ∀ x : C, (m (i.rangeRestrict x) : G) *
      j (lieGroupExp (I := IT) (c.symm (logA (i.rangeRestrict x)).toAdd)) = j (p x)) :
    ∀ (Y : GroupLieAlgebra IB i.range)
      (hY : LieGroups.homLieDifferential (I := IB) (J := IG) i.range.subtype Y ∈ a),
      mfderiv IB 𝓘(ℝ, V) (fun b ↦ (logA b).toAdd) 1 Y =
        c₀ ⟨LieGroups.homLieDifferential (I := IB) (J := IG) i.range.subtype Y, hY⟩ := by
  intro Y hY
  let di := LieGroups.homLieDifferential (I := IB) (J := IG) i.range.subtype
  let dj := LieGroups.homLieDifferential (I := IT) (J := IG) j
  obtain ⟨X, hX⟩ : di Y ∈ dj.toLinearMap.range := ha.symm ▸ hY
  have hb : lieGroupExp (I := IB) Y =
      i.rangeRestrict (s (lieGroupExp (I := IT) X)) := by
    apply Subtype.ext
    change i.range.subtype (lieGroupExp (I := IB) (G := i.range) Y) =
      i (s (lieGroupExp (I := IT) X))
    rw [lieGroupExp_naturality (I := IB) (J := IG) i.range.subtype hBi, his,
      lieGroupExp_naturality (I := IT) (J := IG) j hjs]
    change lieGroupExp (I := IG) (di Y) = lieGroupExp (I := IG) (dj X)
    exact congrArg (lieGroupExp (I := IG) (G := G)) hX.symm
  have hlog := original_torus_section_logarithm IT i j s p hsp his hj hexp
    c M hsquare m logA hfactor X
  have hcoord : c X = c₀ ⟨di Y, hY⟩ := by
    apply c₀.symm.injective
    apply Subtype.ext
    rw [hc, c₀.symm_apply_apply]
    exact hX
  rw [← vectorCharacter_lieGroupExp_eq_mfderiv IB logA hlogs, hb, hlog]
  exact hcoord

end Langlands.RealCoveringGroups
