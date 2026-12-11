import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACofactorCartanInvolution
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRetractDoubleCover
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # The compact cover and the special linear polar retraction -/

noncomputable section

open Matrix RealCoveringGroup unitInterval
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace Langlands.RealCoveringGroups

variable {n : ℕ}

local notation "J" => Fin n
local notation "M" => Matrix J J ℝ
local notation "G" => Matrix.SpecialLinearGroup J ℝ
local notation "K" => specialLinearOrthogonalSubgroup J
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "T" => unitInterval

set_option backward.isDefEq.respectTransparency false in
/-- The polar retraction of the special linear group to its compact
subgroup is connected to the identity map by a homotopy fixing the
identity. The interpolating positive matrices are normalized to
have determinant one. -/
theorem exists_typeA_compact_polar_deformation (hn : 0 < n) :
    ∃ (r : C(G, K)) (H : C(T × G, G)),
      (∀ k : K, r k.val = k) ∧
      (∀ g, H (0, g) = (r g).val) ∧
      (∀ g, H (1, g) = g) ∧ ∀ t, H (t, 1) = 1 := by
  letI : IsTopologicalGroup G := Matrix.SpecialLinearGroup.topologicalGroup
  let R : G →* Mˣ := Matrix.SpecialLinearGroup.toGL
  have hθ (g : G) : (R (typeAInverseTranspose g)⁻¹ : M) = star (R g : M) := by
    change (((typeAInverseTranspose («J» := J) g)⁻¹).val : M) = g.valᵀ
    rw [← map_inv]
    change (((g⁻¹)⁻¹).val : M)ᵀ = g.valᵀ
    rw [inv_inv]
  obtain ⟨d, hd, hnonneg, _, hfixed, hfix⟩ := exists_squarePolarFactor_of_positive_roots R
    Topology.IsEmbedding.subtypeVal typeAInverseTranspose hθ (fun _ ↦ True) (fun x hx ↦
      ⟨⟨CFC.sqrt x.val, by simpa [R, x.property] using hx.posSemidef.det_sqrt⟩,
        trivial, rfl⟩)
  have hpos (g : G) : (d g).val.PosDef :=
    (hnonneg g).posSemidef.posDef_iff_isUnit.mpr (R (d g)).isUnit
  have hpolar (g : G) : g * (d g ^ 2)⁻¹ ∈ K :=
    ⟨⟨(g * (d g ^ 2)⁻¹).val, (typeAInverseTranspose_fixed_iff _).mp (hfixed g)⟩, rfl⟩
  have hK (g : G) (hg : g ∈ K) : d g = 1 := by
    obtain ⟨x, rfl⟩ := hg
    exact hfix _ ((typeAInverseTranspose_fixed_iff _).mpr x.property)
  let r : C(G, K) := ⟨fun g ↦ ⟨g * (d g ^ 2)⁻¹, hpolar g⟩,
    (continuous_id.mul ((hd.pow 2).inv)).subtype_mk _⟩
  have hr (k : K) : r k.val = k := by
    apply Subtype.ext
    change (k.val : G) * (d k.val ^ 2)⁻¹ = k.val
    rw [hK _ k.property, one_pow, inv_one, mul_one]
  let U (x : T × G) : M := (1 - (x.1 : ℝ)) • (1 : M) + (x.1 : ℝ) • (d x.2).val
  have hU : Continuous U :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp (hd.comp continuous_snd)))
  have hdet (x : T × G) : 0 < (U x).det := by
    by_cases h : (x.1 : ℝ) = 1
    · simpa [U, h, (d x.2).property]
    · have hp : 0 < 1 - (x.1 : ℝ) :=
        sub_pos.mpr (lt_of_le_of_ne x.1.property.2 h)
      have ha : ((1 - (x.1 : ℝ)) • (1 : M)).PosDef := Matrix.PosDef.one.smul hp
      have hb : ((x.1 : ℝ) • (d x.2).val).PosSemidef :=
        (hpos x.2).posSemidef.smul x.1.property.1
      exact (ha.add_posSemidef hb).det_pos
  let c : ℝ := -(n : ℝ)⁻¹
  let s (x : T × G) : ℝ := (U x).det ^ c
  have hs : Continuous s := hU.matrix_det.rpow_const (fun x ↦ Or.inl (hdet x).ne')
  have hcn : c * (n : ℝ) = -1 := by
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    dsimp [c]
    rw [neg_mul, inv_mul_cancel₀ hn']
  have hN (x : T × G) : (s x • U x).det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin]
    change ((U x).det ^ c) ^ n * (U x).det = 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hdet x).le, hcn, Real.rpow_neg_one,
      inv_mul_cancel₀ (hdet x).ne']
  let v (x : T × G) : G := ⟨s x • U x, hN x⟩
  have hv : Continuous v := (hs.smul hU).subtype_mk _
  have hv₀ (g : G) : v (0, g) = 1 := by
    have h : U (0, g) = 1 := by simp [U]
    apply Subtype.ext
    simp [v, s, h]
  have hv₁ (g : G) : v (1, g) = d g := by
    have h : U (1, g) = (d g).val := by simp [U]
    apply Subtype.ext
    simp [v, s, h, (d g).property]
  have hvI (t : T) : v (t, 1) = 1 := by
    have he : d 1 = 1 := hK 1 (K).one_mem
    have h : U (t, 1) = 1 := by
      change (1 - (t : ℝ)) • (1 : M) + (t : ℝ) • (d 1).val = 1
      rw [he]
      change (1 - (t : ℝ)) • (1 : M) + (t : ℝ) • (1 : M) = 1
      rw [← add_smul, sub_add_cancel, one_smul]
    apply Subtype.ext
    simp [v, s, h]
  let H : C(T × G, G) := ⟨fun x ↦ (r x.2).val * v x ^ 2,
    (continuous_subtype_val.comp (r.continuous.comp continuous_snd)).mul (hv.pow 2)⟩
  refine ⟨r, H, hr, ?_, ?_, ?_⟩
  · intro g
    change (r g).val * v (0, g) ^ 2 = (r g).val
    rw [hv₀, one_pow, mul_one]
  · intro g
    change (g * (d g ^ 2)⁻¹) * v (1, g) ^ 2 = g
    rw [hv₁, inv_mul_cancel_right]
  · intro t
    have hr₁ : r (1 : G) = 1 := hr (1 : K)
    change (r 1).val * v (t, 1) ^ 2 = 1
    rw [hr₁, hvI]
    simp

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Every connected definite orthogonal double cover occurs as the
compact inverse image in a connected special linear double cover.
The comparison preserves the scalar and the matrix projection. -/
theorem exists_typeA_doubleCover_of_orthogonalCover
    {L : Type u} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [PathConnectedSpace L] [T2Space L] (hn : 0 < n)
    (S : AlgebraicDoubleCover SO L) (hS : IsCoveringMap (S.proj : L → SO)) :
    ∃ (E : Type u) (gE : Group E) (tE : TopologicalSpace E),
      letI := gE
      letI := tE
      ∃ (_ : IsTopologicalGroup E) (_ : PathConnectedSpace E) (_ : T2Space E)
        (C : AlgebraicDoubleCover G E),
        IsCoveringMap (C.proj : E → G) ∧
        ∃ i : L ≃ₜ* C.preimage K,
          (∀ l, (typeACompactOrthogonalCover C).proj (i l) = S.proj l) ∧
          i S.z = (typeACompactOrthogonalCover C).z := by
  let e := specialOrthogonalEquivSpecialLinearOrthogonalSubgroup (ι := J)
  let eₕ : SO ≃ₜ K := specialOrthogonalHomeomorphSpecialLinearOrthogonalSubgroup
  let D := doubleCoverOfBaseEquiv S e
  have hD : IsCoveringMap (D.proj : L → K) := hS.homeomorph_comp eₕ
  obtain ⟨r, H, hr, h₀, h₁, hI⟩ := exists_typeA_compact_polar_deformation hn
  obtain ⟨E, gE, tE, hE, hPE, hT2, C, hC, i, hp, hz⟩ :=
    exists_doubleCover_of_compact_retract K D hD r hr H h₀ h₁ hI
  letI := gE
  letI := tE
  letI := hE
  letI := hPE
  letI := hT2
  refine ⟨E, gE, tE, hE, hPE, hT2, C, hC, i, ?_, Subtype.ext hz⟩
  intro l
  apply e.injective
  apply Subtype.ext
  change specialOrthogonalToSpecialLinear J ((typeACompactOrthogonalCover C).proj (i l)) =
    (D.proj l).val
  rw [typeACompactOrthogonalCover_project_in_ambient]
  exact hp l

end Langlands.RealCoveringGroups
