import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupPointStructures
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicRealPointCentralizer

/-!
# Algebraic realization of the imaginary-parameter centralizer

The home entry is `unitary_shimura.algebraic_imaginary_centralizer`.
The exponential line of a split torus element has the same real centralizer
as its time-one point. The latter centralizer is an algebraic equalizer.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite TauCeti
open Langlands.AlgebraicGeometry Langlands.Tori
open Langlands.AlgebraicGeometry.AlgHomPointsPresheaf
open LieAlgebra LieModule
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ
local notation "Line" => specOver ℝ (Polynomial ℝ)
local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local notation "Tangent" Q:arg => GroupLieAlgebra (Chart Q) (pt ⟶ Grp.X Q)

attribute [local instance] algebraicCentralizerOver algebraicCentralizerGrpObj

private theorem off_block_zero_of_commute_diagonal {B : Type} [CommRing B] [Algebra ℝ B]
    {d : ℕ} (w : Fin d → ℝ) (M : Matrix (Fin d) (Fin d) B)
    (h : Commute (Matrix.diagonal (fun i ↦ algebraMap ℝ B (w i))) M)
    (i j : Fin d) (hw : w i ≠ w j) : M i j = 0 := by
  have hu : IsUnit (algebraMap ℝ B (w i - w j)) :=
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hw)).map (algebraMap ℝ B)
  have hij := congrArg (fun N : Matrix (Fin d) (Fin d) B ↦ N i j) h.eq
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
  exact hu.mul_left_cancel (by rw [map_sub, sub_mul, mul_zero, sub_eq_zero, hij, mul_comm])

private theorem commute_diagonal_of_equal_values {B : Type} [CommRing B] [Algebra ℝ B]
    {d : ℕ} (w : Fin d → ℝ) (M : Matrix (Fin d) (Fin d) B)
    (h : Commute (Matrix.diagonal (fun i ↦ algebraMap ℝ B (w i))) M)
    (v : Fin d → B) (hv : ∀ i j, w i = w j → v i = v j) :
    Commute (Matrix.diagonal v) M := by
  classical
  apply Matrix.ext
  intro i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hw : w i = w j
  · rw [hv i j hw, mul_comm]
  · simp [off_block_zero_of_commute_diagonal w M h i j hw]

private theorem commute_diagonal_of_equal_weights {B : Type} [CommRing B] [Algebra ℝ B]
    {d : ℕ} (w : Fin d → ℝ) (M : Matrix (Fin d) (Fin d) B)
    (s : ℝ) (hs : s ≠ 0)
    (h : Commute (Matrix.diagonal (fun i ↦ algebraMap ℝ B (Real.exp (s * w i)))) M)
    (v : Fin d → B) (hv : ∀ i j, w i = w j → v i = v j) :
    Commute (Matrix.diagonal v) M :=
  commute_diagonal_of_equal_values (fun i ↦ Real.exp (s * w i)) M h v
    (fun i j he ↦ hv i j (mul_left_cancel₀ hs (Real.exp_injective he)))

set_option backward.isDefEq.respectTransparency false in
private theorem mem_algebraicRealPointCentralizer_iff_commute (G : Grp (Over S))
    (T : Over S) (s : pt ⟶ G.X) (x : T ⟶ G.X) :
    x ∈ subgroupSchemePoints G (algebraicRealPointCentralizer G s) T ↔
      Commute (realBaseStructureMap T ≫ s) x := by
  rw [algebraicRealPointCentralizer, mem_subgroupSchemePoints_equalizer_iff]
  change x ≫ conjugationByRealPoint G.X.left s = x ≫ 𝟙 G.X ↔
    (realBaseStructureMap T ≫ s) * x = x * (realBaseStructureMap T ≫ s)
  rw [comp_conjugationByRealPoint, Category.comp_id, mul_inv_eq_iff_eq_mul]

set_option backward.isDefEq.respectTransparency false in
private theorem diagonal_realPoint_baseChange {G : Grp (Over S)} {d : ℕ}
    (f : G ⟶ GeneralLinear.groupScheme ℝ d) (p : pt ⟶ G.X) (w : Fin d → ℝ)
    (hw : (generalLinearRealPointHom G.X.left d f p : Matrix (Fin d) (Fin d) ℝ) =
      Matrix.diagonal w) (B : Type) [CommRing B] [Algebra ℝ B] :
    (generalLinearPointHom G.X.left d B f (realBaseStructureMap (specOver ℝ B) ≫ p) :
      Matrix (Fin d) (Fin d) B) = Matrix.diagonal (fun i ↦ algebraMap ℝ B (w i)) := by
  let b : specOver ℝ B ⟶ pt := specOverHom ℝ (Algebra.ofId ℝ B)
  have hb : realBaseStructureMap (specOver ℝ B) = b := Over.OverMorphism.ext rfl
  let y := p ≫ f.hom.hom
  have hy := congrArg Units.val
    (GeneralLinear.schemePointsMulEquiv_mapValue d ℝ (Algebra.ofId ℝ B) y)
  change (GeneralLinear.schemePointsMulEquiv d B (b ≫ y) : Matrix (Fin d) (Fin d) B) =
    (algebraMap ℝ B).mapMatrix
      (generalLinearRealPointHom G.X.left d f p : Matrix (Fin d) (Fin d) ℝ) at hy
  rw [hw, RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _)] at hy
  rw [hb]
  change (GeneralLinear.schemePointsMulEquiv d B ((b ≫ p) ≫ f.hom.hom) :
    Matrix (Fin d) (Fin d) B) = _
  rw [Category.assoc]
  exact hy

set_option backward.isDefEq.respectTransparency false in
/-- In a faithful diagonal realization the centralizer over every real
algebra consists of the matrices supported on the equal-value blocks.

Blueprint: unitary_shimura.algebraic_imaginary_centralizer
-/
theorem mem_algebraicRealPointCentralizer_iff_diagonal_blocks
    (G : Grp (Over S)) {d : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ d)
    [IsClosedImmersion f.hom.hom.left] (s : pt ⟶ G.X) (w : Fin d → ℝ)
    (hw : (generalLinearRealPointHom G.X.left d f s : Matrix (Fin d) (Fin d) ℝ) =
      Matrix.diagonal w)
    (B : Type) [CommRing B] [Algebra ℝ B] (x : specOver ℝ B ⟶ G.X) :
    x ∈ subgroupSchemePoints G (algebraicRealPointCentralizer G s) (specOver ℝ B) ↔
      ∀ i j, w i ≠ w j → (generalLinearPointHom G.X.left d B f x) i j = 0 := by
  rw [mem_algebraicRealPointCentralizer_iff_commute]
  let b := realBaseStructureMap (specOver ℝ B)
  let M := Matrix (Fin d) (Fin d) B
  let ρ : (specOver ℝ B ⟶ G.X) →* Mˣ := generalLinearPointHom G.X.left d B f
  have hsB : (ρ (b ≫ s) : M) = Matrix.diagonal (fun i ↦ algebraMap ℝ B (w i)) :=
    diagonal_realPoint_baseChange f s w hw B
  change Commute (b ≫ s) x ↔ _
  constructor
  · intro hx i j hij
    have h := congrArg (fun z ↦ (ρ z : M)) hx.eq
    simp only [map_mul, Units.val_mul, hsB] at h
    exact off_block_zero_of_commute_diagonal w (ρ x : M) h i j hij
  · intro hx
    change (b ≫ s) * x = x * (b ≫ s)
    apply injective_generalLinearPointHom G.X.left d B f
    change ρ ((b ≫ s) * x) = ρ (x * (b ≫ s))
    have he : Commute (Matrix.diagonal (fun i ↦ algebraMap ℝ B (w i)))
        (ρ x : Matrix (Fin d) (Fin d) B) := by
      apply Matrix.ext
      intro i j
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hij : w i = w j
      · rw [hij, mul_comm]
      · have hz : (ρ x : Matrix (Fin d) (Fin d) B) i j = 0 := hx i j hij
        rw [hz, mul_zero, zero_mul]
    exact Units.ext (by simpa only [map_mul, Units.val_mul, hsB] using he.eq)

set_option backward.isDefEq.respectTransparency false in
private theorem le_algebraicRealPointCentralizer_of_spec_points (G : Grp (Over S))
    (P : Subobject G) [IsAffine (P : Grp (Over S)).X.left] (s : pt ⟶ G.X)
    (h : ∀ (B : Type) [CommRing B] [Algebra ℝ B] (x : specOver ℝ B ⟶ G.X),
      x ∈ subgroupSchemePoints G P (specOver ℝ B) →
        x ∈ subgroupSchemePoints G (algebraicRealPointCentralizer G s) (specOver ℝ B)) :
    P ≤ algebraicRealPointCentralizer G s := by
  let U := (P : Grp (Over S)).X
  let B := Γ(U.left, ⊤)
  let : Algebra ℝ B := gammaAlgebra R U
  have hbase : U.left.isoSpec.inv ≫ U.hom = (specOver ℝ B).hom := by
    apply (cancel_epi U.left.isoSpec.hom).mp
    simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    change U.hom = U.left.toSpecΓ ≫ Spec.map ((ΓSpecIso R).inv ≫ U.hom.appTop)
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  let e : specOver ℝ B ⟶ U := Over.homMk U.left.isoSpec.inv hbase
  let : Epi e := (Over.forget S).epi_of_epi_map (show Epi U.left.isoSpec.inv by infer_instance)
  have hx := h B (e ≫ P.arrow.hom.hom)
    ((mem_subgroupSchemePoints_iff G P _ _).mpr ⟨e, rfl⟩)
  rw [algebraicRealPointCentralizer, mem_subgroupSchemePoints_equalizer_iff] at hx
  rw [algebraicRealPointCentralizer]
  apply Subobject.le_of_comm _ (Subobject.factorThru_arrow _ _ ?_)
  apply equalizerSubobject_factors
  apply Grp.hom_ext
  apply (cancel_epi e).mp
  simpa only [Grp.comp_hom_hom, Category.assoc] using hx

set_option backward.isDefEq.respectTransparency false in
private theorem algebraicRealPointCentralizer_le_of_equal_diagonal_values
    (G : Grp (Over S)) [IsAffine G.X.left] {d : ℕ}
    (f : G ⟶ GeneralLinear.groupScheme ℝ d) [IsClosedImmersion f.hom.hom.left]
    (s t : pt ⟶ G.X) (w v : Fin d → ℝ)
    (hs : (generalLinearRealPointHom G.X.left d f s : Matrix (Fin d) (Fin d) ℝ) =
      Matrix.diagonal w)
    (ht : (generalLinearRealPointHom G.X.left d f t : Matrix (Fin d) (Fin d) ℝ) =
      Matrix.diagonal v)
    (hv : ∀ i j, w i = w j → v i = v j) :
    algebraicRealPointCentralizer G s ≤ algebraicRealPointCentralizer G t := by
  let P := algebraicRealPointCentralizer G s
  let : IsSeparated G.X.hom := inferInstance
  let : IsClosedImmersion P.arrow.hom.hom.left := isClosedSubgroupScheme_algebraicRealPointCentralizer G s
  let : IsAffine (P : Grp (Over S)).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  change P ≤ algebraicRealPointCentralizer G t
  apply le_algebraicRealPointCentralizer_of_spec_points
  intro B _ _ x hx
  let M := Matrix (Fin d) (Fin d) B
  let ρ : (specOver ℝ B ⟶ G.X) →* Mˣ := generalLinearPointHom G.X.left d B f
  let b := realBaseStructureMap (specOver ℝ B)
  have hsB : (ρ (b ≫ s) : M) = Matrix.diagonal (fun i ↦ algebraMap ℝ B (w i)) :=
    diagonal_realPoint_baseChange f s w hs B
  have htB : (ρ (b ≫ t) : M) = Matrix.diagonal (fun i ↦ algebraMap ℝ B (v i)) :=
    diagonal_realPoint_baseChange f t v ht B
  have hxs : Commute (b ≫ s) x :=
    (mem_algebraicRealPointCentralizer_iff_commute G (specOver ℝ B) s x).mp hx
  have hcomm := congrArg (fun z ↦ (ρ z : M)) hxs.eq
  simp only [map_mul, Units.val_mul, hsB] at hcomm
  apply (mem_algebraicRealPointCentralizer_iff_commute G (specOver ℝ B) t x).mpr
  change (b ≫ t) * x = x * (b ≫ t)
  apply injective_generalLinearPointHom G.X.left d B f
  change ρ _ = ρ _
  apply Units.ext
  simp only [map_mul, Units.val_mul, htB]
  exact (commute_diagonal_of_equal_values w (ρ x : M) hcomm _
    (fun i j h ↦ congrArg (algebraMap ℝ B) (hv i j h))).eq

private def squareZeroAffineCombination {k A B : Type}
    [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (I : Ideal B) (hI : I ^ 2 = ⊥) (φ ψ : A →ₐ[k] B)
    (h : (Ideal.Quotient.mkₐ k I).comp ψ = (Ideal.Quotient.mkₐ k I).comp φ)
    (c : k) : A →ₐ[k] B := by
  have hdiff (x : A) : ψ x - φ x ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have he := DFunLike.congr_fun h x
    change Ideal.Quotient.mk I (ψ x) = Ideal.Quotient.mk I (φ x) at he
    rw [map_sub, he, sub_self]
  refine {
    toFun := fun x ↦ φ x + algebraMap k B c * (ψ x - φ x)
    map_one' := by simp
    map_zero' := by simp
    map_add' := fun x y ↦ by simp only [map_add]; ring
    commutes' := fun r ↦ by simp
    map_mul' := fun x y ↦ ?_ }
  have hm := Ideal.mul_mem_mul (hdiff x) (hdiff y)
  rw [← pow_two, hI, Ideal.mem_bot] at hm
  simp only [map_mul]
  linear_combination (algebraMap k B c - (algebraMap k B c) ^ 2) * hm

set_option maxHeartbeats 900000 in
/-- A lift of an algebra homomorphism over a square-zero quotient can be
chosen to vanish on finitely many eigenvectors with eigenvalues different
from one, provided the given homomorphism is fixed by the endomorphism.
-/
private theorem exists_squareZeroLift_vanishing_of_eigenvectors
    {k A B Index : Type} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Fintype Index] [Algebra.FormallySmooth k A]
    (I : Ideal B) (hI : I ^ 2 = ⊥) (σ : A →ₐ[k] A)
    (φ₀ : A →ₐ[k] B ⧸ I) (hσ : φ₀.comp σ = φ₀)
    (v : Index → A) (weight : Index → k)
    (hv : ∀ i, σ (v i) = weight i • v i) (hneWeight : ∀ i, weight i ≠ 1) :
    ∃ φ : A →ₐ[k] B, (Ideal.Quotient.mkₐ k I).comp φ = φ₀ ∧ ∀ i, φ (v i) = 0 := by
  classical
  let q := Ideal.Quotient.mkₐ k I
  have hLift (J : Finset Index) : ∃ φ : A →ₐ[k] B, q.comp φ = φ₀ ∧ ∀ i ∈ J, φ (v i) = 0 := by
    induction J using Finset.induction_on with
    | empty =>
      obtain ⟨φ, hφ⟩ := Algebra.FormallySmooth.iff_comp_surjective.mp
        (show Algebra.FormallySmooth k A from inferInstance) I hI φ₀
      exact ⟨φ, hφ, by simp⟩
    | @insert i J hi ih =>
      obtain ⟨φ, hφ, hJ⟩ := ih
      have hcomp : q.comp (φ.comp σ) = q.comp φ := by
        rw [← AlgHom.comp_assoc, hφ, hσ]
      let c := (1 - weight i)⁻¹
      let ψ := squareZeroAffineCombination I hI φ (φ.comp σ) hcomp c
      have hψ (x : A) : ψ x = φ x + algebraMap k B c * ((φ.comp σ) x - φ x) := rfl
      have hq (x : A) : q (φ x) = φ₀ x := DFunLike.congr_fun hφ x
      have hqσ (x : A) : q ((φ.comp σ) x) = q (φ x) := DFunLike.congr_fun hcomp x
      refine ⟨ψ, ?_, ?_⟩
      · apply AlgHom.ext
        intro x
        change q (ψ x) = φ₀ x
        rw [hψ, map_add, map_mul, map_sub, hqσ, sub_self, mul_zero, add_zero, hq]
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · have hcoef : (1 : k) + c * (weight j - 1) = 0 := by
            have hn : 1 - weight j ≠ 0 := sub_ne_zero.mpr (hneWeight j).symm
            dsimp only [c]
            rw [show weight j - 1 = -(1 - weight j) by ring, mul_neg,
              inv_mul_cancel₀ hn, add_neg_cancel]
          rw [hψ, AlgHom.comp_apply, hv, map_smul, Algebra.smul_def]
          have hB := congrArg (algebraMap k B) hcoef
          simp only [map_add, map_mul, map_sub, map_one, map_zero] at hB
          calc
            _ = (1 + algebraMap k B c * (algebraMap k B (weight j) - 1)) * φ (v j) := by ring
            _ = 0 := by rw [hB, zero_mul]
        · rw [hψ, AlgHom.comp_apply, hv, map_smul, hJ j hj, smul_zero, sub_self,
            mul_zero, add_zero]
  obtain ⟨φ, hφ, hvφ⟩ := hLift Finset.univ
  exact ⟨φ, hφ, fun i ↦ hvφ i (Finset.mem_univ i)⟩


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- A real point diagonal in a faithful representation has smooth
algebraic centralizer in a smooth affine real algebraic group.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem algebraicRealPointCentralizer_smooth_of_diagonal
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n) [IsClosedImmersion f.hom.hom.left]
    (s : pt ⟶ G.X) (w : Fin n → ℝ) (hw₀ : ∀ i, w i ≠ 0)
    (hw : (generalLinearRealPointHom G.X.left n f s : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal w) :
    Smooth (algebraicRealPointCentralizer G s : Grp (Over S)).X.hom := by
  classical
  let L := algebraicRealPointCentralizer G s
  let Q := (L : Grp (Over S))
  let : IsClosedImmersion L.arrow.hom.hom.left :=
    isClosedSubgroupScheme_algebraicRealPointCentralizer G s
  let : IsAffine Q.X.left := isAffine_of_isAffineHom L.arrow.hom.hom.left
  let : LocallyOfFiniteType Q.X.hom := by
    rw [← Over.w L.arrow.hom.hom]
    infer_instance
  let A := (Γ(G.X.left, ⊤) : Type)
  let C := (Γ(Q.X.left, ⊤) : Type)
  let : Algebra ℝ A := gammaAlgebra R G.X
  let : Algebra ℝ C := gammaAlgebra R Q.X
  let : Smooth (G.X.left ↘ S) := inferInstanceAs (Smooth G.X.hom)
  let : Algebra.Smooth ℝ A := smooth_coordinateAlgebra G.X.left
  let c : G.X ⟶ G.X := conjugationByRealPoint G.X.left s
  let σ : A →ₐ[ℝ] A := gammaAlgHom R c
  let Off := {p : Fin n × Fin n // w p.1 ≠ w p.2}
  let : Fintype Off := Fintype.ofFinite _
  have hentry (i : Off) : ∃ a : A, ∀ (B : Type) [CommRing B] [Algebra ℝ B]
      (y : specOver ℝ B ⟶ G.X),
      pointAlgHom G.X.left y a = generalLinearPointHom G.X.left n B f y i.1.1 i.1.2 :=
    exists_evaluation_generalLinearPointHom_entry G.X.left n f i.1.1 i.1.2
  choose a ha using hentry
  let weight (i : Off) : ℝ := w i.1.1 / w i.1.2
  have hweight (i : Off) : weight i ≠ 1 := by
    intro he
    exact i.2 ((div_eq_one_iff_eq (hw₀ i.1.2)).mp he)
  have hscale (B : Type) [CommRing B] [Algebra ℝ B] (y : specOver ℝ B ⟶ G.X) (i : Off) :
      generalLinearPointHom G.X.left n B f (y ≫ c) i.1.1 i.1.2 =
        algebraMap ℝ B (weight i) * generalLinearPointHom G.X.left n B f y i.1.1 i.1.2 := by
    let d := realBaseStructureMap (specOver ℝ B) ≫ s
    let ρ : (specOver ℝ B ⟶ G.X) →* (Matrix (Fin n) (Fin n) B)ˣ := generalLinearPointHom G.X.left n B f
    have hd : (ρ d : Matrix (Fin n) (Fin n) B) = Matrix.diagonal (fun j ↦ algebraMap ℝ B (w j)) :=
      diagonal_realPoint_baseChange f s w hw B
    have he : (y ≫ c) * d = d * y := by
      have hc : y ≫ c = d * y * d⁻¹ := comp_conjugationByRealPoint (G := G.X.left) s y
      rw [hc, inv_mul_cancel_right]
    have hM := congrArg (fun z ↦ (ρ z : Matrix (Fin n) (Fin n) B) i.1.1 i.1.2) he
    simp only [map_mul, Units.val_mul, hd, Matrix.mul_diagonal, Matrix.diagonal_mul] at hM
    change (ρ (y ≫ c) : Matrix (Fin n) (Fin n) B) i.1.1 i.1.2 = _
    calc
      _ = ((ρ (y ≫ c) : Matrix (Fin n) (Fin n) B) i.1.1 i.1.2 * algebraMap ℝ B (w i.1.2)) *
          algebraMap ℝ B ((w i.1.2)⁻¹) := by
        rw [mul_assoc, ← map_mul, mul_inv_cancel₀ (hw₀ i.1.2), map_one, mul_one]
      _ = _ := by
        rw [hM]
        change _ = algebraMap ℝ B (w i.1.1 / w i.1.2) * (ρ y : Matrix (Fin n) (Fin n) B) i.1.1 i.1.2
        rw [div_eq_mul_inv, map_mul]
        ring
  have hσa (i : Off) : σ (a i) = weight i • a i := by
    let E := pointAlgHomEquiv («R» := A) G.X.left
    let y := E.symm (AlgHom.id ℝ A)
    have hy : pointAlgHom G.X.left y = AlgHom.id ℝ A := E.apply_symm_apply _
    calc
      _ = pointAlgHom G.X.left (y ≫ c) (a i) := by
        rw [pointAlgHom_postcomp, hy]
        rfl
      _ = generalLinearPointHom G.X.left n A f (y ≫ c) i.1.1 i.1.2 := ha i A _
      _ = algebraMap ℝ A (weight i) * generalLinearPointHom G.X.left n A f y i.1.1 i.1.2 :=
        hscale A y i
      _ = _ := by
        rw [← ha i A y, hy]
        exact (Algebra.smul_def _ _).symm
  have hformal : Algebra.FormallySmooth ℝ C := by
    apply Algebra.FormallySmooth.iff_comp_surjective.mpr
    intro D _ _ I hI ψ₀
    let b := Ideal.Quotient.mkₐ ℝ I
    let E := pointAlgHomEquiv («R» := D ⧸ I) Q.X.left
    let xL := E.symm ψ₀
    let x := xL ≫ L.arrow.hom.hom
    let φ₀ := pointAlgHom G.X.left x
    have hxL : pointAlgHom Q.X.left xL = ψ₀ := E.apply_symm_apply _
    have hx : x ∈ subgroupSchemePoints G L (specOver ℝ (D ⧸ I)) :=
      (mem_subgroupSchemePoints_iff G L _ _).mpr ⟨xL, rfl⟩
    have hxc : x ≫ c = x := by
      change x ∈ subgroupSchemePoints G
        (equalizerSubobject ((conjugationIsoByRealPoint G.X.left s).hom : G ⟶ G) (𝟙 G))
        (specOver ℝ (D ⧸ I)) at hx
      rw [mem_subgroupSchemePoints_equalizer_iff] at hx
      change x ≫ c = x ≫ 𝟙 G.X at hx
      simpa only [Category.comp_id] using hx
    have hfix : φ₀.comp σ = φ₀ := by
      apply AlgHom.ext
      intro z
      change pointAlgHom G.X.left x (c.left.appTop z) = _
      exact (pointAlgHom_postcomp G.X.left x c z).symm.trans
        (congrArg (fun u : specOver ℝ (D ⧸ I) ⟶ G.X ↦ pointAlgHom G.X.left u z) hxc)
    obtain ⟨φ, hφ, hφa⟩ :=
      exists_squareZeroLift_vanishing_of_eigenvectors I hI σ φ₀ hfix a weight hσa hweight
    let F := pointAlgHomEquiv («R» := D) G.X.left
    let y := F.symm φ
    have hy : pointAlgHom G.X.left y = φ := F.apply_symm_apply _
    have hyL : y ∈ subgroupSchemePoints G L (specOver ℝ D) := by
      apply (mem_algebraicRealPointCentralizer_iff_diagonal_blocks G f s w hw D y).mpr
      intro i j hij
      let k : Off := ⟨(i, j), hij⟩
      change generalLinearPointHom G.X.left n D f y k.1.1 k.1.2 = 0
      rw [← ha k D y, hy]
      exact hφa k
    obtain ⟨yL, hyL'⟩ := (mem_subgroupSchemePoints_iff G L _ _).mp hyL
    have hred : specOverHom ℝ b ≫ y = x := by
      apply (pointAlgHomEquiv («R» := D ⧸ I) G.X.left).injective
      change pointAlgHom G.X.left (points.map ℝ G.X.left b y) = φ₀
      rw [pointAlgHom_points_map, hy]
      exact hφ
    let : Mono L.arrow.hom.hom := inferInstanceAs (Mono ((Grp.forget (Over S)).map L.arrow))
    have hredL : specOverHom ℝ b ≫ yL = xL := by
      apply (cancel_mono L.arrow.hom.hom).mp
      rw [Category.assoc, hyL']
      exact hred
    refine ⟨pointAlgHom Q.X.left yL, ?_⟩
    have he := pointAlgHom_points_map Q.X.left b yL
    exact he.symm.trans ((congrArg (pointAlgHom Q.X.left) hredL).trans hxL)
  let e := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
  have htop := (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp
    (show LocallyOfFiniteType Q.X.hom from inferInstance)
  have hft : Algebra.FiniteType ℝ C :=
    RingHom.finiteType_algebraMap.mp
      (htop.comp (RingHom.FiniteType.of_surjective e.symm.toRingHom e.symm.surjective))
  have hs : (algebraMap ℝ C).Smooth := RingHom.smooth_algebraMap.mpr
    ⟨hformal, Algebra.FinitePresentation.of_finiteType.mp hft⟩
  change (Q.X.hom.appTop.hom.comp e.symm.toRingHom).Smooth at hs
  change Smooth Q.X.hom
  apply (HasRingHomProperty.iff_of_isAffine (P := @Smooth)).mpr
  have hc := (RingHom.Smooth.of_bijective e.bijective).comp hs
  convert hc using 1
  ext b
  change Q.X.hom.appTop.hom b = Q.X.hom.appTop.hom (e.symm (e b))
  rw [e.symm_apply_apply]


section Exponential

attribute [local instance] LieRing.ofAssociativeRing

local instance algebraicCentralizerSmooth (Q : Grp (Over S)) [Smooth Q.X.hom] :
    Smooth (Q.X.left ↘ S) := inferInstanceAs (Smooth Q.X.hom)
abbrev algebraicCentralizerTopology := fun Q ↦ @RealGroupPoints.topology Q
abbrev algebraicCentralizerCharts := fun Q ↦ @RealGroupPoints.charts Q
abbrev algebraicCentralizerLieGroup := fun Q ↦ @RealGroupPoints.lieGroup Q
abbrev algebraicCentralizerT2 := fun Q ↦ @RealGroupPoints.hausdorff Q
attribute [local instance] algebraicCentralizerTopology algebraicCentralizerCharts
  algebraicCentralizerLieGroup algebraicCentralizerT2
local instance algebraicCentralizerMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨ENat.LEInfty.minSmoothness_le_infty⟩
local instance algebraicCentralizerFiniteDimensional (Q : Grp (Over S))
    [IsAffine Q.X.left] [Smooth Q.X.hom] : FiniteDimensional ℝ (Tangent Q) :=
  inferInstanceAs (FiniteDimensional ℝ (Model Q))

variable {G A : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
  [IsAffine A.X.left] [Smooth A.X.hom]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_lift_exp_line
    (j : A ⟶ G) (H : Tangent G)
    (hH : H ∈ (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
      (show (pt ⟶ A.X) →* (pt ⟶ G.X) from ((yonedaGrp.map j).app (op pt)).hom)).toLinearMap.range) :
    ∃ p : ℝ → (pt ⟶ A.X), ∀ t : ℝ,
      p t ≫ j.hom.hom = lieGroupExp (I := Chart G) (t • H) := by
  let jR : (pt ⟶ A.X) →* (pt ⟶ G.X) := ((yonedaGrp.map j).app (op pt)).hom
  let dj := LieGroups.homLieDifferential (I := Chart A) (J := Chart G) jR
  have hj : ContMDiff (Chart A) (Chart G) ∞ jR := by
    let k := j.hom.hom.left
    let : k.IsOver S := ⟨Over.w j.hom.hom⟩
    let : IsMonHom (k.asOver S) := inferInstanceAs (IsMonHom j.hom.hom)
    exact contMDiff_realPointsMap A.X.left k
  obtain ⟨H₀, hH₀⟩ : ∃ H₀ : Tangent A, dj H₀ = H := hH
  refine ⟨fun t ↦ lieGroupExp (I := Chart A) (t • H₀), fun t ↦ ?_⟩
  change jR (lieGroupExp (I := Chart A) (t • H₀)) = _
  rw [lieGroupExp_naturality jR hj]
  change lieGroupExp (I := Chart G) (dj (t • H₀)) = _
  rw [map_smul, hH₀]

set_option backward.isDefEq.respectTransparency false in
/-- The original split torus factors through the algebraic centralizer
of the exponential of any element of its tangent image.

Blueprint: unitary_shimura.algebraic_imaginary_centralizer
-/
theorem mem_algebraicCentralizer_exp_splitTorus
    (j : A ⟶ G) (hA : IsSplitTorus ℝ A) (H : Tangent G)
    (hH : H ∈ (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
      (show (pt ⟶ A.X) →* (pt ⟶ G.X) from ((yonedaGrp.map j).app (op pt)).hom)).toLinearMap.range) :
    j.hom.hom ∈ subgroupSchemePoints G
      (algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) H)) A.X := by
  obtain ⟨p, hp⟩ := exists_lift_exp_line j H hH
  have h := hp 1
  rw [one_smul] at h
  rw [← h]
  exact mem_algebraicRealPointCentralizer_splitTorus j hA (p 1)

set_option backward.isDefEq.respectTransparency false in
/-- A split torus centralizes the exponential of each element of its tangent image. -/
theorem splitTorus_le_algebraicCentralizer_exp
    (P : Subobject G)
    [IsAffine (P : Grp (Over S)).X.left] [Smooth (P : Grp (Over S)).X.hom]
    (hP : IsSplitTorus ℝ (P : Grp (Over S))) (H : Tangent G)
    (hH : H ∈ (LieGroups.homLieDifferential (I := Chart (P : Grp (Over S))) (J := Chart G)
      (show (pt ⟶ (P : Grp (Over S)).X) →* (pt ⟶ G.X) from ((yonedaGrp.map P.arrow).app (op pt)).hom)).toLinearMap.range) :
    P ≤ algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) H) := by
  have h := mem_algebraicCentralizer_exp_splitTorus P.arrow hP H hH
  rw [algebraicRealPointCentralizer, mem_subgroupSchemePoints_equalizer_iff] at h
  apply Subobject.le_of_factors
  apply equalizerSubobject_factors
  apply Grp.hom_ext
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem exists_diagonal_exp_line
    (j : A ⟶ G) (hA : IsSplitTorus ℝ A) (H : Tangent G)
    (hH : H ∈ (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
      (show (pt ⟶ A.X) →* (pt ⟶ G.X) from ((yonedaGrp.map j).app (op pt)).hom)).toLinearMap.range) :
    ∃ (d : ℕ) (f : G ⟶ GeneralLinear.groupScheme ℝ d) (w : Fin d → ℝ),
      IsClosedImmersion f.hom.hom.left ∧ ∀ t : ℝ,
        (generalLinearRealPointHom G.X.left d f
          (show pt ⟶ G.X from lieGroupExp (I := Chart G) (t • H)) :
          Matrix (Fin d) (Fin d) ℝ) = Matrix.diagonal (fun i ↦ Real.exp (t * w i)) := by
  let : IsAlgebraicGroup G.X.left S := inferInstance
  obtain ⟨d, f₀, hf₀⟩ := exists_closedImmersion_generalLinear (k := ℝ) G.X.left
  let f₁ : G ⟶ GeneralLinear.groupScheme ℝ d := f₀
  let : IsClosedImmersion f₁.hom.hom.left := hf₀
  obtain ⟨f, hf, hdiag⟩ := exists_closedImmersion_diagonal_on_splitTorus hA j f₁
  let : IsClosedImmersion f.hom.hom.left := hf
  obtain ⟨p, hp⟩ := exists_lift_exp_line j H hH
  let M := Matrix (Fin d) (Fin d) ℝ
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let ρ : (pt ⟶ G.X) →* Mˣ := generalLinearRealPointHom G.X.left d f
  have hρ : ContMDiff (Chart G) 𝓘(ℝ, M) ∞ ρ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ
      (continuous_generalLinearRealPointHom G.X.left d f)
  let D := (LieGroups.unitsLieAlgebraEquiv (A := M)).toLieHom.comp (LieGroups.homLieHom ρ hρ)
  have hexp (t : ℝ) : (ρ (lieGroupExp (I := Chart G) (t • H)) : M) =
      NormedSpace.exp (t • D H) := by
    rw [lieGroupExp_naturality ρ hρ, units_val_lieGroupExp, map_smul, map_smul]
    rfl
  let w (i : Fin d) := D H i i
  have hw : D H = Matrix.diagonal w := by
    apply matrix_eq_diagonal_of_exp_smul
    intro t
    obtain ⟨v, hv⟩ := hdiag ℝ (p t)
    change (ρ (p t ≫ j.hom.hom) : M) = Matrix.diagonal v at hv
    rw [hp, hexp] at hv
    exact ⟨v, hv⟩
  have hmat (t : ℝ) : (ρ (lieGroupExp (I := Chart G) (t • H)) : M) =
      Matrix.diagonal (fun i ↦ Real.exp (t * w i)) := by
    rw [hexp, hw, ← Matrix.diagonal_smul, Matrix.exp_diagonal, Pi.exp_def]
    simp only [Pi.smul_apply, smul_eq_mul, Real.exp_eq_exp_ℝ]
  exact ⟨d, f, w, hf, hmat⟩

set_option backward.isDefEq.respectTransparency false in
/-- The algebraic centralizer of the exponential of a tangent vector
from a split torus is smooth.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem algebraicRealPointCentralizer_exp_smooth_of_splitTorus
    (j : A ⟶ G) (hA : IsSplitTorus ℝ A) (H : Tangent G)
    (hH : H ∈ (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
      (show (pt ⟶ A.X) →* (pt ⟶ G.X) from ((yonedaGrp.map j).app (op pt)).hom)).toLinearMap.range) :
    Smooth (algebraicRealPointCentralizer G
      (lieGroupExp (I := Chart G) H) : Grp (Over S)).X.hom := by
  obtain ⟨d, f, w, hf, hmat⟩ := exists_diagonal_exp_line j hA H hH
  let : IsClosedImmersion f.hom.hom.left := hf
  apply algebraicRealPointCentralizer_smooth_of_diagonal G f _ (fun i ↦ Real.exp (w i))
    (fun i ↦ (Real.exp_pos (w i)).ne')
  simpa only [one_smul, one_mul] using hmat 1

set_option backward.isDefEq.respectTransparency false in
/-- The algebraic Levi centralizing the imaginary-parameter exponential
is smooth.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem algebraicCentralizer_imaginaryParameter_smooth
    (j : A ⟶ G) (hA : IsSplitTorus ℝ A) [IsKilling ℝ (Tangent G)]
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    (ha : (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
      (show (pt ⟶ A.X) →* (pt ⟶ G.X) from ((yonedaGrp.map j).app (op pt)).hom)).toLinearMap.range =
        a.toSubmodule)
    (ν : a →ₗ[ℝ] ℂ) :
    Smooth (algebraicRealPointCentralizer G
      (lieGroupExp (I := Chart G) (imaginaryParameterElement a ν : Tangent G)) :
      Grp (Over S)).X.hom := by
  apply algebraicRealPointCentralizer_exp_smooth_of_splitTorus j hA
  rw [ha]
  exact (imaginaryParameterElement a ν).property

set_option backward.isDefEq.respectTransparency false in
/-- For a generator in the split torus, the algebraic centralizer at any
nonzero time is contained in the algebraic centralizer at every time.

Blueprint: unitary_shimura.algebraic_imaginary_centralizer
-/
theorem algebraicRealPointCentralizer_exp_le_of_splitTorus
    (j : A ⟶ G) (hA : IsSplitTorus ℝ A) (H : Tangent G)
    (hH : H ∈ (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
      (show (pt ⟶ A.X) →* (pt ⟶ G.X) from ((yonedaGrp.map j).app (op pt)).hom)).toLinearMap.range)
    (s t : ℝ) (hs : s ≠ 0) :
    algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) (s • H)) ≤
      algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) (t • H)) := by
  let p (u : ℝ) := lieGroupExp (I := Chart G) (u • H)
  obtain ⟨d, f, w, hf, hmat⟩ := exists_diagonal_exp_line j hA H hH
  let : IsClosedImmersion f.hom.hom.left := hf
  exact algebraicRealPointCentralizer_le_of_equal_diagonal_values G f (p s) (p t)
    _ _ (hmat s) (hmat t)
    (fun i k he ↦ congrArg (fun x : ℝ ↦ Real.exp (t * x))
      (mul_left_cancel₀ hs (Real.exp_injective he)))

/-- All nonzero times give the same algebraic centralizer.

Blueprint: unitary_shimura.algebraic_imaginary_centralizer
-/
theorem algebraicRealPointCentralizer_exp_eq_of_splitTorus
    (j : A ⟶ G) (hA : IsSplitTorus ℝ A) (H : Tangent G)
    (hH : H ∈ (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
      (show (pt ⟶ A.X) →* (pt ⟶ G.X) from ((yonedaGrp.map j).app (op pt)).hom)).toLinearMap.range)
    (s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) :
    algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) (s • H)) =
      algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) (t • H)) :=
  le_antisymm (algebraicRealPointCentralizer_exp_le_of_splitTorus j hA H hH s t hs)
    (algebraicRealPointCentralizer_exp_le_of_splitTorus j hA H hH t s ht)

set_option backward.isDefEq.respectTransparency false in
/-- The cocharacter realizing the centralizer can be taken diagonal in a
faithful algebraic matrix representation of the original group.

Blueprint: unitary_shimura.algebraic_imaginary_centralizer
-/
theorem exists_ordered_diagonal_cocharacter_algebraicCentralizer_exp
    (j : A ⟶ G) [IsClosedImmersion j.hom.hom.left] (hA : IsSplitTorus ℝ A) (H : Tangent G)
    (hH : H ∈ (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
      (show (pt ⟶ A.X) →* (pt ⟶ G.X) from ((yonedaGrp.map j).app (op pt)).hom)).toLinearMap.range) :
    ∃ (n : ℕ) (f : G ⟶ GeneralLinear.groupScheme ℝ n) (w : Fin n → ℝ) (m : Fin n → ℤ)
      (c : 𝔾ₘ R ⟶ A),
      IsClosedImmersion f.hom.hom.left ∧
      (∀ i k, m i < m k ↔ w i < w k) ∧
      (∀ t : ℝ, (generalLinearRealPointHom G.X.left n f
        (show pt ⟶ G.X from lieGroupExp (I := Chart G) (t • H)) : Matrix (Fin n) (Fin n) ℝ) =
          Matrix.diagonal (fun i ↦ Real.exp (t * w i))) ∧
      (∀ u : ℝˣ, (generalLinearRealPointHom G.X.left n f (cocharacterRealMap (c ≫ j) u) :
        Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ m i : ℝˣ) : ℝ))) ∧
      ∀ u : ℝˣ, 1 < (u : ℝ) →
        algebraicRealPointCentralizer G (cocharacterRealMap (c ≫ j) u) =
          algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) H) := by
  obtain ⟨n, f, w, hf, hmat⟩ := exists_diagonal_exp_line j hA H hH
  let : IsClosedImmersion f.hom.hom.left := hf
  let : IsClosedImmersion (j ≫ f).hom.hom.left :=
    IsClosedImmersion.comp j.hom.hom.left f.hom.hom.left
  obtain ⟨p, hp⟩ := exists_lift_exp_line j H hH
  have hpMat (t : ℝ) :
      (GeneralLinear.schemePointsMulEquiv n ℝ (p t ≫ (j ≫ f).hom.hom) :
        Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ Real.exp (t * w i)) := by
    rw [Grp.comp_hom_hom, ← Category.assoc, hp]
    exact hmat t
  obtain ⟨c, m, hm, hcmat⟩ :=
    exists_orderedCocharacter_of_real_diagonalExponential A (j ≫ f) w p hpMat
  have hc (u : ℝˣ) :
      (generalLinearRealPointHom G.X.left n f (cocharacterRealMap (c ≫ j) u) :
        Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ m i : ℝˣ) : ℝ)) := by
    change (GeneralLinear.schemePointsMulEquiv n ℝ
      (cocharacterRealMap (c ≫ j) u ≫ f.hom.hom) : Matrix (Fin n) (Fin n) ℝ) = _
    simpa only [cocharacterRealMap_apply, Grp.comp_hom_hom, Category.assoc] using hcmat u
  have hmeq (i k : Fin n) : m i = m k ↔ w i = w k := by
    constructor
    · intro he
      by_contra hn
      rcases lt_or_gt_of_ne hn with h | h
      · exact ((hm i k).mpr h).ne he
      · exact ((hm k i).mpr h).ne he.symm
    · intro he
      by_contra hn
      rcases lt_or_gt_of_ne hn with h | h
      · exact ((hm i k).mp h).ne he
      · exact ((hm k i).mp h).ne he.symm
  refine ⟨n, f, w, m, c, hf, hm, hmat, hc, fun u hu ↦ ?_⟩
  let s := cocharacterRealMap (c ≫ j) u
  let t : pt ⟶ G.X := lieGroupExp (I := Chart G) H
  let x (i : Fin n) := (u : ℝ) ^ m i
  let y (i : Fin n) := Real.exp (w i)
  have hx : (generalLinearRealPointHom G.X.left n f s : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal x := by
    simpa only [s, Units.val_zpow_eq_zpow_val, x] using hc u
  have hy : (generalLinearRealPointHom G.X.left n f t : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal y := by
    simpa only [t, y, one_smul, one_mul] using hmat 1
  have hxEq (i k : Fin n) : x i = x k ↔ y i = y k :=
    ((zpow_right_strictMono₀ hu).injective.eq_iff).trans
      ((hmeq i k).trans Real.exp_injective.eq_iff.symm)
  exact le_antisymm
    (algebraicRealPointCentralizer_le_of_equal_diagonal_values G f s t x y hx hy
      (fun i k ↦ (hxEq i k).mp))
    (algebraicRealPointCentralizer_le_of_equal_diagonal_values G f t s y x hy hx
      (fun i k ↦ (hxEq i k).mpr))

/-- The diagonal cocharacter and its centralizer, with the real weight
comparison omitted from the conclusion.

Blueprint: unitary_shimura.algebraic_imaginary_centralizer
-/
theorem exists_diagonal_cocharacter_algebraicCentralizer_exp
    (j : A ⟶ G) [IsClosedImmersion j.hom.hom.left] (hA : IsSplitTorus ℝ A) (H : Tangent G)
    (hH : H ∈ (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
      (show (pt ⟶ A.X) →* (pt ⟶ G.X) from ((yonedaGrp.map j).app (op pt)).hom)).toLinearMap.range) :
    ∃ (n : ℕ) (f : G ⟶ GeneralLinear.groupScheme ℝ n) (m : Fin n → ℤ) (c : 𝔾ₘ R ⟶ A),
      IsClosedImmersion f.hom.hom.left ∧
      (∀ u : ℝˣ, (generalLinearRealPointHom G.X.left n f (cocharacterRealMap (c ≫ j) u) :
        Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ m i : ℝˣ) : ℝ))) ∧
      ∀ u : ℝˣ, 1 < (u : ℝ) →
        algebraicRealPointCentralizer G (cocharacterRealMap (c ≫ j) u) =
          algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) H) := by
  obtain ⟨n, f, _, m, c, hf, _, _, hc, hcentral⟩ :=
    exists_ordered_diagonal_cocharacter_algebraicCentralizer_exp j hA H hH
  exact ⟨n, f, m, c, hf, hc, hcentral⟩

/-- A cocharacter in the original split torus gives the centralizer of the
exponential as the centralizer of its value at any real unit greater than one.

Blueprint: unitary_shimura.algebraic_imaginary_centralizer
-/
theorem exists_cocharacter_algebraicCentralizer_exp
    (j : A ⟶ G) [IsClosedImmersion j.hom.hom.left] (hA : IsSplitTorus ℝ A) (H : Tangent G)
    (hH : H ∈ (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
      (show (pt ⟶ A.X) →* (pt ⟶ G.X) from ((yonedaGrp.map j).app (op pt)).hom)).toLinearMap.range) :
    ∃ c : 𝔾ₘ R ⟶ A, ∀ u : ℝˣ, 1 < (u : ℝ) →
      algebraicRealPointCentralizer G (cocharacterRealMap (c ≫ j) u) =
        algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) H) := by
  obtain ⟨_, _, _, c, _, _, h⟩ := exists_diagonal_cocharacter_algebraicCentralizer_exp j hA H hH
  exact ⟨c, h⟩

set_option backward.isDefEq.respectTransparency false in
/-- The time-one algebraic centralizer is the centralizer of a closed
split subtorus of the given torus, on points over every real algebra.

Blueprint: unitary_shimura.algebraic_imaginary_centralizer
-/
theorem exists_splitSubtorus_algebraicCentralizer_exp
    (j : A ⟶ G) [IsClosedImmersion j.hom.hom.left] (hA : IsSplitTorus ℝ A) (H : Tangent G)
    (hH : H ∈ (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
      (show (pt ⟶ A.X) →* (pt ⟶ G.X) from ((yonedaGrp.map j).app (op pt)).hom)).toLinearMap.range) :
    ∃ (D : Grp (Over S)) (k : D ⟶ A), IsSplitTorus ℝ D ∧ IsClosedImmersion k.hom.hom.left ∧
      ∀ (B : Type) [CommRing B] [Algebra ℝ B] (x : specOver ℝ B ⟶ G.X),
        x ∈ subgroupSchemePoints G
            (algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) H)) (specOver ℝ B) ↔
          ∀ q : specOver ℝ B ⟶ D.X, Commute (q ≫ (k ≫ j).hom.hom) x := by
  obtain ⟨n, f, w, hf, hmat⟩ := exists_diagonal_exp_line j hA H hH
  let : IsClosedImmersion f.hom.hom.left := hf
  let : IsClosedImmersion (j ≫ f).hom.hom.left :=
    IsClosedImmersion.comp j.hom.hom.left f.hom.hom.left
  obtain ⟨p, hp⟩ := exists_lift_exp_line j H hH
  have hpMat (t : ℝ) :
      (GeneralLinear.schemePointsMulEquiv n ℝ (p t ≫ (j ≫ f).hom.hom) :
        Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ Real.exp (t * w i)) := by
    rw [Grp.comp_hom_hom, ← Category.assoc, hp]
    exact hmat t
  obtain ⟨D, k, hD, hk, hlift, hdiag⟩ :=
    exists_closedSplitTorus_of_real_diagonalExponential A (j ≫ f) w p hpMat
  obtain ⟨a, ha⟩ := hlift 1
  let s : pt ⟶ G.X := lieGroupExp (I := Chart G) H
  have hsa : a ≫ (k ≫ j).hom.hom = s := by
    rw [Grp.comp_hom_hom, ← Category.assoc, ha, hp, one_smul]
  refine ⟨D, k, hD, hk, ?_⟩
  intro B _ _ x
  rw [mem_algebraicRealPointCentralizer_iff_commute]
  let M := Matrix (Fin n) (Fin n) B
  let ρ : (specOver ℝ B ⟶ G.X) →* Mˣ := generalLinearPointHom G.X.left n B f
  have hs : (generalLinearRealPointHom G.X.left n f s : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal (fun i ↦ Real.exp (1 * w i)) := by
    simpa only [one_smul] using hmat 1
  have hsB := diagonal_realPoint_baseChange f s _ hs B
  change (ρ (realBaseStructureMap (specOver ℝ B) ≫ s) : M) = _ at hsB
  constructor
  · intro hx q
    change Commute (realBaseStructureMap (specOver ℝ B) ≫ s) x at hx
    obtain ⟨v, hv, hvw⟩ := hdiag B q
    have hq : (ρ (q ≫ (k ≫ j).hom.hom) : M) = Matrix.diagonal v := by
      change (GeneralLinear.schemePointsMulEquiv n B ((q ≫ (k ≫ j).hom.hom) ≫ f.hom.hom) :
        M) = _
      simpa only [Grp.comp_hom_hom, Category.assoc] using hv
    have hcomm := congrArg (fun z ↦ (ρ z : M)) hx.eq
    simp only [map_mul, Units.val_mul, hsB] at hcomm
    change (q ≫ (k ≫ j).hom.hom) * x = x * (q ≫ (k ≫ j).hom.hom)
    apply injective_generalLinearPointHom G.X.left n B f
    change ρ _ = ρ _
    apply Units.ext
    simp only [map_mul, Units.val_mul, hq]
    exact (commute_diagonal_of_equal_weights w (ρ x : M) 1 one_ne_zero hcomm v hvw).eq
  · intro hx
    have haB := hx (realBaseStructureMap (specOver ℝ B) ≫ a)
    rwa [Category.assoc, hsa] at haB

/-- A real Lie algebra element in the differential image of a split torus
has the same exponential-line centralizer as the centralizer of its
time-one point. This is an equality inside the original real group.

Blueprint: unitary_shimura.algebraic_imaginary_centralizer
-/
theorem centralizer_exp_line_eq_singleton_of_splitTorus
    (j : A ⟶ G) (hA : IsSplitTorus ℝ A) (H : Tangent G)
    (hH : H ∈ (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
      (show (pt ⟶ A.X) →* (pt ⟶ G.X) from ((yonedaGrp.map j).app (op pt)).hom)).toLinearMap.range) :
    Subgroup.centralizer (Set.range fun t : ℝ ↦ lieGroupExp (I := Chart G) (t • H)) =
      Subgroup.centralizer ({lieGroupExp (I := Chart G) H} : Set (pt ⟶ G.X)) := by
  apply le_antisymm
  · apply Subgroup.centralizer_le
    intro g hg
    rw [Set.mem_singleton_iff.mp hg]
    exact ⟨1, by simp⟩
  · intro g hg
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨t, rfl⟩
    have ht := subgroupSchemePoints_mono G
      (algebraicRealPointCentralizer_exp_le_of_splitTorus j hA H hH 1 t one_ne_zero) pt
    rw [one_smul, subgroupSchemePoints_algebraicRealPointCentralizer,
      subgroupSchemePoints_algebraicRealPointCentralizer] at ht
    exact Subgroup.mem_centralizer_iff.mp (ht hg) _ (Set.mem_singleton _)

/-- For a tangent vector from the split torus, the real centralizer of the
exponential line is the real-point group of the closed algebraic centralizer
of its time-one point.

Blueprint: unitary_shimura.algebraic_imaginary_centralizer
-/
theorem subgroupSchemePoints_algebraicCentralizer_exp_of_splitTorus
    (j : A ⟶ G) (hA : IsSplitTorus ℝ A) (H : Tangent G)
    (hH : H ∈ (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
      (show (pt ⟶ A.X) →* (pt ⟶ G.X) from ((yonedaGrp.map j).app (op pt)).hom)).toLinearMap.range) :
    subgroupSchemePoints G (algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) H)) pt =
      Subgroup.centralizer (Set.range fun t : ℝ ↦ lieGroupExp (I := Chart G) (t • H)) := by
  rw [subgroupSchemePoints_algebraicRealPointCentralizer,
    centralizer_exp_line_eq_singleton_of_splitTorus j hA H hH]

/-- When the Cartan subalgebra is the differential image of the original
split torus, the imaginary-parameter group centralizer is the group of
real points of the algebraic centralizer of the time-one point.

Blueprint: unitary_shimura.algebraic_imaginary_centralizer
-/
theorem subgroupSchemePoints_algebraicCentralizer_imaginaryParameter
    (j : A ⟶ G) (hA : IsSplitTorus ℝ A) [IsKilling ℝ (Tangent G)]
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    (ha : (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
      (show (pt ⟶ A.X) →* (pt ⟶ G.X) from ((yonedaGrp.map j).app (op pt)).hom)).toLinearMap.range =
        a.toSubmodule)
    (ν : a →ₗ[ℝ] ℂ) :
    subgroupSchemePoints G
      (algebraicRealPointCentralizer G
        (lieGroupExp (I := Chart G) (imaginaryParameterElement a ν : Tangent G))) pt =
      imaginaryParameterGroupCentralizer a ν := by
  apply subgroupSchemePoints_algebraicCentralizer_exp_of_splitTorus j hA
  rw [ha]
  exact (imaginaryParameterElement a ν).property

set_option backward.isDefEq.respectTransparency false in
/-- An algebraic exponential curve factors through the algebraic
centralizer of a split torus exponential exactly when its tangent
generator commutes with the torus tangent vector.

Blueprint: unitary_shimura.algebraic_imaginary_centralizer
-/
theorem mem_algebraicCentralizer_affineLine_exp_iff
    (j : A ⟶ G) (hA : IsSplitTorus ℝ A) (H X : Tangent G)
    (hH : H ∈ (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
      (show (pt ⟶ A.X) →* (pt ⟶ G.X) from ((yonedaGrp.map j).app (op pt)).hom)).toLinearMap.range)
    (u : Line ⟶ G.X)
    (hu : ∀ t : ℝ, specOverHom ℝ (Polynomial.aeval t) ≫ u =
      lieGroupExp (I := Chart G) (t • X)) :
    u ∈ subgroupSchemePoints G (algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) H))
      Line ↔ ⁅H, X⁆ = 0 := by
  rw [mem_algebraicRealPointCentralizer_affineLine_iff,
    subgroupSchemePoints_algebraicCentralizer_exp_of_splitTorus j hA H hH]
  simp only [hu]
  let : IsAlgebraicGroup G.X.left S := inferInstance
  obtain ⟨d, f, hi, hc⟩ := exists_faithful_continuous_matrixRepresentation G.X.left
  let M := Matrix (Fin d) (Fin d) ℝ
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let ρ : (pt ⟶ G.X) →* Mˣ := f
  have hρ : ContMDiff (Chart G) 𝓘(ℝ, M) ∞ ρ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ hc
  constructor
  · intro h
    have ht : X ∈ LieGroups.subgroupTangentSet (I := Chart G)
        (Subgroup.centralizer (Set.range fun t : ℝ ↦ lieGroupExp (I := Chart G) (t • H))) :=
      ⟨fun t : ℝ ↦ lieGroupExp (I := Chart G) (t • X), by simp [lieGroupExp_zero], h,
        (contMDiff_lieGroupExp_smul X).mdifferentiableAt (by simp),
        mfderiv_lieGroupExp_smul_zero X⟩
    rwa [subgroupTangentSet_centralizer_exp_line ρ hρ hi H] at ht
  · intro h t
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨s, rfl⟩
    exact commute_lieGroupExp_of_lie_eq_zero_of_faithful ρ hρ hi _ _ (by
      rw [smul_lie, lie_smul, h, smul_zero, smul_zero])

set_option backward.isDefEq.respectTransparency false in
/-- The original algebraic root curve factors through the imaginary-parameter
centralizer exactly when the imaginary part vanishes on its coroot.

Blueprint: unitary_shimura.algebraic_imaginary_centralizer
-/
theorem mem_algebraicCentralizer_rootCurve_iff
    (j : A ⟶ G) (hA : IsSplitTorus ℝ A) [IsKilling ℝ (Tangent G)]
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)]
    (ha : (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
      (show (pt ⟶ A.X) →* (pt ⟶ G.X) from ((yonedaGrp.map j).app (op pt)).hom)).toLinearMap.range =
        a.toSubmodule)
    (ν : a →ₗ[ℝ] ℂ) (α : Weight ℝ a (Tangent G)) (hα : α.IsNonZero)
    (X : Tangent G) (hX : X ∈ rootSpace a α) (hX₀ : X ≠ 0)
    (u : Line ⟶ G.X)
    (hu : ∀ t : ℝ, specOverHom ℝ (Polynomial.aeval t) ≫ u =
      lieGroupExp (I := Chart G) (t • X)) :
    u ∈ subgroupSchemePoints G
      (algebraicRealPointCentralizer G
        (lieGroupExp (I := Chart G) (imaginaryParameterElement a ν : Tangent G))) Line ↔
      (ν (IsKilling.coroot α)).im = 0 := by
  have hH : (imaginaryParameterElement a ν : Tangent G) ∈
      (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
        (show (pt ⟶ A.X) →* (pt ⟶ G.X) from
          ((yonedaGrp.map j).app (op pt)).hom)).toLinearMap.range := by
    rw [ha]
    exact (imaginaryParameterElement a ν).property
  rw [mem_algebraicCentralizer_affineLine_exp_iff j hA _ X hH u hu]
  exact mem_imaginaryParameterCentralizer_iff a ν α hα hX hX₀

set_option backward.isDefEq.respectTransparency false in
/-- For each nonzero root vector, there is a unique algebraic exponential
curve, and its factorization through the centralizer is determined by the
corresponding coroot.

Blueprint: unitary_shimura.algebraic_imaginary_centralizer
-/
theorem existsUnique_algebraicCentralizer_rootCurve
    (j : A ⟶ G) (hA : IsSplitTorus ℝ A) [IsKilling ℝ (Tangent G)]
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)]
    (ha : (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
      (show (pt ⟶ A.X) →* (pt ⟶ G.X) from ((yonedaGrp.map j).app (op pt)).hom)).toLinearMap.range =
        a.toSubmodule)
    (ν : a →ₗ[ℝ] ℂ) (α : a.root) (X : Tangent G) (hX : X ∈ rootSpace a α.1)
    (hX₀ : X ≠ 0) :
    ∃! u : Line ⟶ G.X,
      (∀ t : ℝ, specOverHom ℝ (Polynomial.aeval t) ≫ u =
        lieGroupExp (I := Chart G) (t • X)) ∧
      (u ∈ subgroupSchemePoints G (algebraicRealPointCentralizer G
        (lieGroupExp (I := Chart G) (imaginaryParameterElement a ν : Tangent G))) Line ↔
        (ν (IsKilling.coroot α.1)).im = 0) := by
  let : IsAlgebraicGroup G.X.left S := inferInstance
  let : TopologicalSpace (points ℝ G.X.left ℝ) := realPointsTopology G.X.left
  let : ChartedSpace (Model G) (points ℝ G.X.left ℝ) := realPointsChartedSpace G.X.left
  let : LieGroup (Chart G) ∞ (points ℝ G.X.left ℝ) := realPoints_lieGroup G.X.left
  obtain ⟨n, f, hf⟩ := exists_closedImmersion_generalLinear (k := ℝ) G.X.left
  let ρ : G ⟶ GeneralLinear.groupScheme ℝ n := f
  let : IsClosedImmersion ρ.hom.hom.left := hf
  obtain ⟨Y, hY⟩ := Function.ne_iff.mp (a.isNonZero_coe_root α)
  obtain ⟨u, hu, _⟩ := exists_algebraic_curve_of_lie_eq_smul G.X.left (I := Chart G)
    n ρ (Y : Tangent G) X (α.1 Y) hY (IsKilling.lie_eq_smul_of_mem_rootSpace hX Y)
  refine ⟨u, ⟨hu, mem_algebraicCentralizer_rootCurve_iff j hA a ha ν α.1
    (a.isNonZero_coe_root α) X hX hX₀ u hu⟩, ?_⟩
  intro v hv
  exact affineLineHom_ext_of_realPoints (Z := G.X) (fun t ↦ (hv.1 t).trans (hu t).symm)

end Exponential

end Langlands.RealCoveringGroups
