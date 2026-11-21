import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASpinLabels
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteCentralClasses
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteInducingCenter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteCompactCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanFiniteness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorOrbitWeyl

/-! # The inducing classes of the original covered matrix Cartan -/

noncomputable section

open CategoryTheory Matrix

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

variable {n : ℕ} {E : Type*}
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [ConnectedSpace E]

local notation "J" => Fin (n + 1)
local notation "P" => Fin ((n + 1) / 2)
local notation "G" => Matrix.SpecialLinearGroup J ℝ
local notation "Mat" => Matrix J J ℝ
local notation "K" => specialLinearOrthogonalSubgroup J
local notation "A" => specialLinearDiagonalCartan J
local notation "M" => A ⊓ K
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J

variable (C : RealCoveringGroup.AlgebraicDoubleCover (Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ) E)
  (hp : IsCoveringMap (C.proj : E → (Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ)))

local notation "Co" => typeACompactOrthogonalCover C
local notation "hpo" => typeACompactOrthogonalCover_isCoveringMap C hp
local notation "Kc" => C.preimage K
local notation "Mc" => C.preimage M
local notation "Cc" => preimageCover C M
local notation "Z" => Subgroup.center Mc
local notation "z" => (⟨(Cc).z, z_mem_center Cc⟩ : Z)
local notation "γ" => typeACoveredCompactPlaneRotation Co hpo

/-- The group of determinant-one diagonal orthogonal matrices is abelian. -/
@[instance_reducible] def typeACompactCartanCommGroup : CommGroup (↥M) where
  mul_comm x y := by
    apply Subtype.ext
    apply Subtype.ext
    change (x.val.val : Mat) * y.val.val = y.val.val * x.val.val
    have hx : (x.val.val : Mat).IsDiag := (typeA_mem_diagonalCartan_iff_isDiag _).mp x.property.1
    have hy : (y.val.val : Mat).IsDiag := (typeA_mem_diagonalCartan_iff_isDiag _).mp y.property.1
    rw [← hx.diagonal_diag, ← hy.diagonal_diag, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1
    exact funext fun i ↦ mul_comm _ _

/-- The character determines the half-spin sign through the central
product of the consecutive half rotations. The same product is used
in the calculation of the compact highest weight. -/
theorem exists_typeA_genuineCartanClassLabels
    (hfull : ∀ e : U, γ e (2 * Real.pi) = (Co).z)
    (e : P → U)
    (he₀ : ∀ i, e i (.inl 0) = typeAConsecutivePlaneEmbedding n (i, false))
    (he₁ : ∀ i, e i (.inl 1) = typeAConsecutivePlaneEmbedding n (i, true)) :
    ∃ (label : GenuineFiniteCartanClasses Cc ≃ TypeASpinLabel n)
      (c : Even (n + 1) → Z),
      (∀ h, (c h).val.val =
        ((Finset.univ : Finset P).toList.map (fun i ↦ (γ (e i) Real.pi : E))).prod) ∧
      ∀ (δ : FDRep ℂ Mc) (hi : Representation.IsIrreducible δ.ρ)
        (hg : (Cc).IsGenuine δ.ρ) (h : Even (n + 1)) (v : δ),
        δ.ρ (c h).val v =
          ((-Complex.I) ^ ((n + 1) / 2) *
            (if (label (Quotient.mk _ ⟨δ, hi, hg⟩)).val then -1 else 1)) • v := by
  classical
  letI := typeACompactCartanCommGroup (n := n)
  letI : ConnectedSpace Kc := connectedSpace_typeA_coveredCompact C hp
  letI : Finite (↥M) := finite_typeACompactCartanIntersection
  letI : Finite Mc := finite_preimage_of_finite C M
  letI : CommGroup Z := Group.commGroupOfCenterEqTop Subgroup.center_eq_top
  let F := genuineFiniteCartanClassCentralCharacter Cc
  let a := typeACoveredCartanOrthogonalEquiv C
  let d := Subgroup.centerCongr a
  let r := (n + 1) / 2
  have hz₂ : z ^ 2 = 1 := by
    apply Subtype.ext
    change (Cc).z ^ 2 = 1
    rw [pow_two, (Cc).z_mul_z]
  have hzne : z ≠ 1 := fun h ↦ (Cc).z_ne_one (congrArg Subtype.val h)
  let Cz := preimageCover Co (diagonalSignsToSpecialOrthogonal (ι := J)).range
  have hdz : d z = ⟨Cz.z, z_mem_center Cz⟩ := rfl
  by_cases hEven : Even (n + 1)
  · have hpair : 2 * ((n + 1) / 2) = n + 1 := by
      obtain ⟨m, hm⟩ := hEven
      omega
    obtain ⟨c', hcprod, hcproj, hcsq, hZ⟩ :=
      typeA_even_coveredCartan_center Co hpo hfull e he₀ he₁ hpair
    let c := d.symm c'
    have hcsq' : c ^ 2 = z ^ r := by
      apply d.injective
      rw [map_pow, map_pow, MulEquiv.apply_symm_apply, hdz]
      exact Subtype.ext hcsq
    have hc₁ : c ≠ 1 := by
      intro H
      have H' : c' = 1 := by simpa [c] using congrArg d H
      rw [H'] at hcproj
      have ht := congrArg (fun x : Mat ↦ x (Fin.last n) (Fin.last n)) hcproj
      norm_num at ht
    have hcz : c ≠ z := by
      intro H
      have H' : c' = d z := by simpa [c] using congrArg d H
      rw [H', hdz] at hcproj
      change ((Co).proj (Co).z).val = (-1 : Mat) at hcproj
      rw [(Co).proj_z] at hcproj
      have ht := congrArg (fun x : Mat ↦ x (Fin.last n) (Fin.last n)) hcproj
      norm_num at ht
    have hZ' (x : Z) : x = 1 ∨ x = z ∨ x = c ∨ x = z * c := by
      rcases hZ (d x) with H | H | H | H
      · exact Or.inl (d.injective (Subtype.ext H))
      · exact Or.inr (Or.inl (d.injective (Subtype.ext H)))
      · exact Or.inr (Or.inr (Or.inl (d.injective (Subtype.ext H))))
      · right; right; right
        apply d.injective
        exact Subtype.ext (by simpa [c, hdz, map_mul] using H)
    have hchar (b : Bool) := typeA_existsUnique_even_genuine_central_character
      z c r hz₂ hzne hc₁ hcz hcsq' hZ' b
    let η (b : Bool) : GenuineFiniteCartanCharacters Cc :=
      ⟨(hchar b).exists.choose, (hchar b).exists.choose_spec.1⟩
    have hη (b : Bool) : ((η b).val c : ℂ) =
        (-Complex.I) ^ r * (if b then -1 else 1) := (hchar b).exists.choose_spec.2
    have hηi : Function.Injective η := by
      intro b t H
      have hh := congrArg (fun χ : GenuineFiniteCartanCharacters Cc ↦ (χ.val c : ℂ)) H
      rw [hη, hη, mul_right_inj' (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero))] at hh
      cases b <;> cases t <;> first | rfl | norm_num at hh
    have hηs : Function.Surjective η := by
      intro χ
      obtain ⟨b, hb⟩ := typeA_genuine_central_character_even_value z c r hcsq' χ.val χ.property
      refine ⟨b, Subtype.ext ?_⟩
      exact (hchar b).unique ⟨(η b).property, hη b⟩ ⟨χ.property, hb⟩
    let p : Bool ≃ TypeASpinLabel n :=
      ⟨fun b ↦ ⟨b, fun _ ↦ hEven⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let B := Equiv.ofBijective η ⟨hηi, hηs⟩
    have hcprod' : c.val.val =
        ((Finset.univ : Finset P).toList.map (fun i ↦ (γ (e i) Real.pi : E))).prod := by
      calc
        c.val.val = (C.preimage K).subtype c'.val.val := rfl
        _ = _ := by
          rw [hcprod, map_list_prod, List.map_map]
          rfl
    refine ⟨F.trans (B.symm.trans p), fun _ ↦ c, fun _ ↦ hcprod', ?_⟩
    intro δ hi hg _ v
    let x : GenuineFiniteCartanClasses Cc := Quotient.mk _ ⟨δ, hi, hg⟩
    have heq : η (B.symm (F x)) = F x := B.apply_symm_apply _
    have hv := genuineFiniteCartanClassCentralCharacter_spec Cc δ hi hg c v
    change δ.ρ c.val v = ((-Complex.I) ^ r *
      (if B.symm (F x) then -1 else 1)) • v
    change δ.ρ c.val v = ((F x).val c : ℂ) • v at hv
    rw [← heq, hη] at hv
    exact hv
  · have hOdd : Odd (n + 1) := Nat.not_even_iff_odd.mp hEven
    have hZ (x : Z) : x = 1 ∨ x = z := by
      rcases typeA_odd_coveredCartan_center Co hpo hfull hOdd (d x) with H | H
      · exact Or.inl (d.injective (Subtype.ext H))
      · exact Or.inr (d.injective (Subtype.ext H))
    obtain ⟨χ, hχ, huniq⟩ := typeA_existsUnique_odd_genuine_central_character z hz₂ hzne hZ
    let p : GenuineFiniteCartanCharacters Cc ≃ TypeASpinLabel n :=
      { toFun := fun _ ↦ ⟨false, by simp⟩
        invFun := fun _ ↦ ⟨χ, hχ⟩
        left_inv := fun x ↦ Subtype.ext (huniq x.val x.property).symm
        right_inv := fun ⟨b, hb⟩ ↦ Subtype.ext (by cases b <;> simp_all) }
    exact ⟨F.trans p, fun h ↦ (hEven h).elim, fun h ↦ (hEven h).elim,
      fun _ _ _ h ↦ (hEven h).elim⟩

end Langlands.RealCoveringGroups
