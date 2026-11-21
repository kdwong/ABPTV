import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticDiagonalTorus
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricMaximalityFromCentralizer
import Mathlib.Tactic.Linarith

/-! # The geometric maximal torus of the real symplectic group -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix Scheme
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups
open Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj

namespace Langlands.RealCoveringGroups

local notation "S" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ

local instance symplecticMaximalTorusIsAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

local instance symplecticMaximalTorusOver (Q : Grp (Over S)) : Q.X.left.Over S := ⟨Q.X.hom⟩
local instance symplecticMaximalTorusGrp (Q : Grp (Over S)) :
    GrpObj (Q.X.left.asOver S) := Q.grp

variable (r : ℕ)

local notation "G" => symplecticGroupScheme ℝ r
local notation "D" => symplecticDiagonalTorus ℝ r
local notation "torusι" => symplecticDiagonalTorusInclusion ℝ r

set_option backward.isDefEq.respectTransparency false in
instance symplecticDiagonalTorusInclusion_mono : Mono torusι := by
  let : IsClosedImmersion (torusι).hom.hom.left := symplecticDiagonalTorusInclusion_isClosedImmersion ℝ r
  apply (Grp.forget (Over S)).mono_of_mono_map
  change Mono (torusι).hom.hom
  exact Over.mono_of_mono_left _

/-- The diagonal split torus as a subobject of the real symplectic scheme. -/
def symplecticDiagonalTorusSubgroup : Subobject G := Subobject.mk torusι

local notation "P" => symplecticDiagonalTorusSubgroup r

set_option backward.isDefEq.respectTransparency false in
private theorem symplecticDiagonalTorusSubgroup_closed : IsClosedSubgroupScheme G P := by
  let e := Subobject.underlyingIso torusι
  have h := congrArg (fun k ↦ k.hom.hom.left) (Subobject.underlyingIso_hom_comp_eq_mk torusι)
  simp only [Grp.comp_hom_hom, Over.comp_left] at h
  let : IsIso e.hom.hom.hom.left := inferInstanceAs
    (IsIso (((Grp.forget (Over S)) ⋙ Over.forget S).map e.hom))
  let : IsClosedImmersion (torusι).hom.hom.left := symplecticDiagonalTorusInclusion_isClosedImmersion ℝ r
  change IsClosedImmersion ((Subobject.mk torusι).arrow.hom.hom.left)
  rw [← h]
  infer_instance

private theorem symplecticDiagonalTorusSubgroup_split : IsSplitTorus ℝ (P : Grp (Over S)) :=
  IsSplitTorus.of_iso ℝ (Subobject.underlyingIso torusι) (symplecticDiagonalTorus_isSplit ℝ r)

private theorem exists_regular_symplecticDiagonal :
    ∃ d : Fin r → ℝˣ,
      Function.Injective (Sum.elim (fun i ↦ (d i : ℝ)) (fun i ↦ ((d i)⁻¹ : ℝˣ).val)) := by
  let a (i : Fin r) : ℝ := (i.val : ℝ) + 2
  have ha (i : Fin r) : 1 < a i := by
    have hn : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
    dsimp [a]
    linarith
  let d (i : Fin r) : ℝˣ := Units.mk0 (a i) (ne_of_gt (zero_lt_one.trans (ha i)))
  have hinj : Function.Injective a := by
    intro i j h
    apply Fin.ext
    have he : (i.val : ℝ) = (j.val : ℝ) := add_right_cancel h
    exact_mod_cast he
  have hinv (i : Fin r) : (a i)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (ha i)
  refine ⟨d, ?_⟩
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (hinj h)
  · change a i = (a j)⁻¹ at h
    exact (ne_of_gt ((hinv j).trans (ha i)) h).elim
  · change (a i)⁻¹ = a j at h
    exact (ne_of_lt ((hinv i).trans (ha j)) h).elim
  · change (a i)⁻¹ = (a j)⁻¹ at h
    exact congrArg Sum.inr (hinj (inv_injective h))

private theorem isDiag_of_commute_regularDiagonal {A : Type} [CommRing A] [Algebra ℝ A]
    (v : Fin r ⊕ Fin r → ℝ) (hv : Function.Injective v)
    (g : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) A)
    (hg : Commute g (Matrix.diagonal (fun i ↦ algebraMap ℝ A (v i)))) : g.IsDiag := by
  intro i j hij
  have h := congrArg (fun m : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) A ↦ m i j) hg.eq
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm (algebraMap ℝ A (v i))] at h
  have hz : g i j * algebraMap ℝ A (v j - v i) = 0 := by
    rw [map_sub, mul_sub, h, sub_self]
  obtain ⟨u, hu⟩ := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hv.ne (Ne.symm hij)))).map
    (algebraMap ℝ A)
  calc
    g i j = (g i j * (u : A)) * (↑u⁻¹ : A) := by rw [mul_assoc, u.mul_inv, mul_one]
    _ = 0 := by rw [hu, hz, zero_mul]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem symplecticDiagonalTorusSubgroup_eq_centralizer
    (s : pt ⟶ (D).X) (v : Fin r ⊕ Fin r → ℝ) (hv : Function.Injective v)
    (hs : (symplecticMatrixPointEquiv ℝ ℝ r (s ≫ (torusι).hom.hom)).val = Matrix.diagonal v) :
    algebraicRealPointCentralizer G (s ≫ (torusι).hom.hom) = P := by
  let sG := s ≫ (torusι).hom.hom
  let C := algebraicRealPointCentralizer G sG
  apply le_antisymm
  · let : IsAffine (G).X.left := inferInstance
    let : IsAffineHom (G).X.hom := isAffineHom_of_isAffine _
    let : IsClosedImmersion C.arrow.hom.hom.left :=
      isClosedSubgroupScheme_algebraicRealPointCentralizer G sG
    let Q := (C : Grp (Over S))
    let X := Q.X.left
    let : IsAffine X := isAffine_of_isAffineHom C.arrow.hom.hom.left
    let A := Γ(X, ⊤)
    let a := X.isoSpec.inv ≫ Q.X.hom
    let : Algebra ℝ A := (Spec.preimage a).hom.toAlgebra
    have ha : (specOver ℝ A).hom = a := Spec.map_preimage a
    let e : Q.X ≅ specOver ℝ A := Over.isoMk X.isoSpec (by
      rw [ha]
      exact X.isoSpec.hom_inv_id_assoc _)
    let p : specOver ℝ A ⟶ (G).X := e.inv ≫ C.arrow.hom.hom
    have hp : p ∈ subgroupSchemePoints G C (specOver ℝ A) :=
      (mem_subgroupSchemePoints_iff G C _ _).mpr ⟨e.inv, rfl⟩
    have heq : p ≫ conjugationByRealPoint (G).X.left sG = p := by
      change p ∈ subgroupSchemePoints G (algebraicRealPointCentralizer G sG) _ at hp
      rw [algebraicRealPointCentralizer, mem_subgroupSchemePoints_equalizer_iff] at hp
      change p ≫ conjugationByRealPoint (G).X.left sG = p ≫ 𝟙 (G).X at hp
      simpa only [Category.comp_id] using hp
    let b := realBaseStructureMap (specOver ℝ A) ≫ sG
    have hcomm : Commute p b := by
      have hc := comp_conjugationByRealPoint (G).X.left sG p
      change p ≫ conjugationByRealPoint (G).X.left sG = b * p * b⁻¹ at hc
      exact (mul_inv_eq_iff_eq_mul.mp (hc.symm.trans heq)).symm
    let m := symplecticMatrixPointEquiv ℝ A r
    have hb : (m b).val = Matrix.diagonal (fun i ↦ algebraMap ℝ A (v i)) := by
      let f : ℝ →ₐ[ℝ] A := Algebra.ofId ℝ A
      have hbase : realBaseStructureMap (specOver ℝ A) =
          (Spec.map (CommRingCat.ofHom f.toRingHom)).asOver S := by
        apply Over.OverMorphism.ext
        rfl
      change (symplecticMatrixPointEquiv ℝ A r
        (realBaseStructureMap (specOver ℝ A) ≫ sG)).val = _
      rw [hbase, symplecticMatrixPointEquiv_precomp, hs, Matrix.diagonal_map (f := f) (map_zero f)]
      rfl
    have hm : Commute (m p).val (Matrix.diagonal (fun i ↦ algebraMap ℝ A (v i))) := by
      have h := congrArg (fun q : specOver ℝ A ⟶ (G).X ↦ (m q).val) hcomm.eq
      simp only [map_mul] at h
      change (m p).val * (m b).val = (m b).val * (m p).val at h
      rw [hb] at h
      exact h
    have hdiag := isDiag_of_commute_regularDiagonal r v hv (m p).val hm
    obtain ⟨q, hq⟩ := (symplecticDiagonalTorusInclusion_range_iff ℝ r A (m p)).mpr hdiag
    have hq' : q ≫ (torusι).hom.hom = p := m.injective hq
    let l := e.hom ≫ q
    have hl : l ≫ (torusι).hom.hom = C.arrow.hom.hom := by
      dsimp only [l]
      rw [Category.assoc, hq']
      exact e.hom_inv_id_assoc _
    let : Mono (torusι).hom.hom := inferInstanceAs (Mono ((Grp.forget (Over S)).map torusι))
    let : IsMonHom l := {
      one_hom := by
        apply (cancel_mono (torusι).hom.hom).mp
        rw [Category.assoc, hl, IsMonHom.one_hom, IsMonHom.one_hom]
      mul_hom := by
        apply (cancel_mono (torusι).hom.hom).mp
        rw [Category.assoc, hl, IsMonHom.mul_hom, Category.assoc, IsMonHom.mul_hom,
          MonoidalCategory.tensorHom_comp_tensorHom_assoc, hl] }
    exact Subobject.le_mk_of_comm (Grp.homMk l) (Grp.hom_ext _ _ hl)
  · have h := mem_algebraicRealPointCentralizer_splitTorus torusι
      (symplecticDiagonalTorus_isSplit ℝ r) s
    rw [algebraicRealPointCentralizer, mem_subgroupSchemePoints_equalizer_iff] at h
    let c := (conjugationIsoByRealPoint (G).X.left sG).hom
    have h' : torusι ≫ c = torusι ≫ 𝟙 G := by
      apply Grp.hom_ext
      simpa only [Grp.comp_hom_hom] using h
    let hf := equalizerSubobject_factors c (𝟙 G) torusι h'
    exact Subobject.mk_le_of_comm (Subobject.factorThru _ _ hf) (Subobject.factorThru_arrow _ _ hf)

set_option backward.isDefEq.respectTransparency false in
/-- The diagonal torus of the real symplectic group is geometrically maximal.

Blueprint: unitary_shimura.symplectic_geometric_maximal_torus
-/
theorem symplecticDiagonalTorus_geometricMaximal :
    IsGeometricMaximalTorus ℝ ℂ G P := by
  obtain ⟨d, hd⟩ := exists_regular_symplecticDiagonal r
  let v := Sum.elim (fun i ↦ (d i : ℝ)) (fun i ↦ ((d i)⁻¹ : ℝˣ).val)
  let g : Matrix.symplecticGroup (Fin r) ℝ :=
    ⟨symplecticDiagonalMatrix d, symplecticDiagonalMatrix_mem d⟩
  obtain ⟨s₀, hs⟩ := (symplecticDiagonalTorusInclusion_range_iff ℝ r ℝ g).mpr
    (Matrix.isDiag_diagonal v)
  let s : pt ⟶ (D).X := s₀
  let e := Subobject.underlyingIso torusι
  let p : pt ⟶ (P : Grp (Over S)).X := s ≫ e.inv.hom.hom
  have hp : p ≫ (P).arrow.hom.hom = s ≫ (torusι).hom.hom := by
    have he : e.inv ≫ (P).arrow = torusι := Subobject.underlyingIso_arrow torusι
    calc
      _ = s ≫ (e.inv ≫ (P).arrow).hom.hom := by
        simp only [p, Grp.comp_hom_hom, Category.assoc]
      _ = _ := congrArg (fun k : D ⟶ G ↦ s ≫ k.hom.hom) he
  apply isGeometricMaximalTorus_of_eq_algebraicRealPointCentralizer G P
    (symplecticDiagonalTorusSubgroup_closed r) (symplecticDiagonalTorusSubgroup_split r) p
  rw [hp]
  exact symplecticDiagonalTorusSubgroup_eq_centralizer r s v hd (congrArg Subtype.val hs)

end Langlands.RealCoveringGroups
