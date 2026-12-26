import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalPairedLieCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalMatrixGraph
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactProductCover

/-! # The original type B compact identity component in paired coordinates -/

noncomputable section

open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

section

open _root_.AlgebraicGeometry CategoryTheory Scheme LieAlgebra LieAlgebra.Orthogonal LieModule Matrix
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups

open scoped RealGroupPoints
attribute [local instance] originalCompactComponentsAlgClosure isCartanSubalgebra_typeBDiagonalCartan isTriangularizable_typeBDiagonalCartan LieRing.ofAssociativeRing

local notation "R" => CommRingCat.of ℝ
local notation "Sℝ" => specOver ℝ ℝ
local notation "E" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "IG" G:arg => 𝓘(ℝ, E G)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom]

local notation "𝔤" => GroupLieAlgebra (IG G) (Sℝ ⟶ G.X)

attribute [local instance] finiteDimensionalGroupLieAlgebra

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The original split Cartan and its roots admit the same paired
coordinates in which the Cartan involution is negative transpose.

Blueprint: unitary_shimura.type_b_original_cartan
-/
theorem exists_typeBPairedLieEquiv_matching_originalCartan
    [IsKilling ℝ 𝔤] (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (Sℝ ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hs : ContMDiff (IG G) (IG G) ∞ θ) (hi : ContMDiff (IG G) (IG G) ∞ θ.symm)
    {r : ℕ} (e₀ : typeB (Fin r) ℝ ≃ₗ⁅ℝ⁆ 𝔤)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : 𝔤) = -(X : 𝔤)) :
    let J := Fin r
    let M := Matrix ((Unit ⊕ J) ⊕ J) ((Unit ⊕ J) ⊕ J) ℝ
    let a₀ : LieSubalgebra ℝ (typeB J ℝ) := typeBDiagonalCartan
    ∃ (d : 𝔤 ≃ₗ⁅ℝ⁆ so' (Unit ⊕ J) J ℝ) (x : a ≃ₗ[ℝ] (J → ℝ))
      (u : a.root ≃ a₀.root),
      (∀ X, (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ) ∧
      (∀ H : a, (d (H : 𝔤) : M) =
        Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal Function.Embedding.inr (x H))
          (orthogonalProductSplitDiagonal Function.Embedding.inr (x H))ᵀ 0) ∧
      ∀ (α : a.root) (H : a), α.1 H = (u α).1 (typeBDiagonalLinearEquiv (-(x H))) := by
  classical
  intro J M a₀
  obtain ⟨e, hθe, hmap⟩ :=
    exists_typeBLieEquiv_matching_originalCartan G ϑ hϑ θ hθ hc hs hi e₀ a ha
  let : IsKilling ℝ (typeB J ℝ) := isKilling_of_equiv e.symm
  let eₐ : a₀ ≃ₗ⁅ℝ⁆ a := e.ofSubalgebras a₀ a hmap
  let y : a ≃ₗ[ℝ] (J → ℝ) := eₐ.symm.toLinearEquiv.trans typeBDiagonalLinearEquiv.symm
  let x := y.trans (LinearEquiv.neg ℝ)
  let d := e.symm.trans (typeBEquivSo' J ℝ)
  obtain ⟨F, _, hroot, _⟩ := Langlands.RootData.exists_rootPairingEquiv_of_lieEquiv a₀ a e hmap
  refine ⟨d, x, F.indexEquiv.symm, ?_, ?_, ?_⟩
  · intro X
    have h : e.symm (mulAutDifferential θ hs hi X) = typeBMatrixInvolution (e.symm X) := by
      apply e.injective
      change e (e.symm (mulAutDifferential θ hs hi X)) = e (typeBMatrixInvolution (e.symm X))
      rw [e.apply_symm_apply, hθe, e.apply_symm_apply]
    change (typeBEquivSo' J ℝ (e.symm (mulAutDifferential θ hs hi X)) : M) =
      -(typeBEquivSo' J ℝ (e.symm X) : M)ᵀ
    rw [h, typeBEquivSo'_matrixInvolution]
  · intro H
    have h : (typeBDiagonalLinearEquiv (y H) : typeB J ℝ) = e.symm (H : 𝔤) :=
      congrArg Subtype.val (typeBDiagonalLinearEquiv.apply_symm_apply (eₐ.symm H))
    change (typeBEquivSo' J ℝ (e.symm (H : 𝔤)) : M) = _
    rw [← h, typeBEquivSo'_diagonalCartan]
    rfl
  · intro α H
    let β := F.indexEquiv.symm α
    have hy : typeBDiagonalLinearEquiv (-(x H)) = eₐ.symm H := by
      change typeBDiagonalLinearEquiv (-(- (y H))) = _
      rw [neg_neg]
      exact typeBDiagonalLinearEquiv.apply_symm_apply (eₐ.symm H)
    obtain ⟨v, hv, hvne⟩ := β.1.exists_ne_zero
    have he : e v ∈ rootSpace a (α.1 : a → ℝ) := by
      have hw := (hroot β v).mpr hv
      rwa [show F.indexEquiv β = α from F.indexEquiv.apply_symm_apply α] at hw
    have h₁ := IsKilling.lie_eq_smul_of_mem_rootSpace he H
    have h₂ := IsKilling.lie_eq_smul_of_mem_rootSpace hv (eₐ.symm H)
    have h₂' := congrArg e h₂
    change e ⁅e.symm (H : 𝔤), v⁆ = e (β.1 (eₐ.symm H) • v) at h₂'
    rw [e.map_lie, e.apply_symm_apply, map_smul] at h₂'
    change ⁅(H : 𝔤), e v⁆ = α.1 H • e v at h₁
    rw [hy]
    have hne : e v ≠ 0 := fun hz ↦ hvne (e.injective (hz.trans e.map_zero.symm))
    exact smul_left_injective ℝ hne (h₁.symm.trans h₂')

end

section

open _root_.AlgebraicGeometry CategoryTheory Scheme LieAlgebra LieAlgebra.Orthogonal LieModule Matrix
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups

open scoped RealGroupPoints
attribute [local instance] originalCompactComponentsAlgClosure isCartanSubalgebra_typeBDiagonalCartan isTriangularizable_typeBDiagonalCartan LieRing.ofAssociativeRing openSubgroupChartedSpace openSubgroupLieGroup

local notation "R" => CommRingCat.of ℝ
local notation "Sℝ" => specOver ℝ ℝ
local notation "E" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "IG" G:arg => 𝓘(ℝ, E G)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom]

local notation "𝔤" => GroupLieAlgebra (IG G) (Sℝ ⟶ G.X)
attribute [local instance] RealGroupPoints.topologicalGroup finiteDimensionalGroupLieAlgebra
local instance (priority := 2000) typeBOriginalMatrixTopology
    (J : Type) [Fintype J] : TopologicalSpace (Matrix J J ℝ) :=
  let n : NormedAddCommGroup (Matrix J J ℝ) := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The original connected real group of split odd orthogonal Lie type
admits a determinant-one matrix realization whose differential matches
its original Cartan, Cartan involution, and split root evaluations.

Blueprint: unitary_shimura.type_b_original_cartan
-/
theorem exists_typeBMatrixHom_on_originalIdentityComponent
    [IsKilling ℝ 𝔤] (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (Sℝ ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hs : ContMDiff (IG G) (IG G) ∞ θ) (hi : ContMDiff (IG G) (IG G) ∞ θ.symm)
    {r : ℕ} (hr : 0 < r) (e₀ : typeB (Fin r) ℝ ≃ₗ⁅ℝ⁆ 𝔤)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : 𝔤) = -(X : 𝔤)) :
    let J := Fin r
    let M := Matrix ((Unit ⊕ J) ⊕ J) ((Unit ⊕ J) ⊕ J) ℝ
    let B := indefiniteDiagonal (Unit ⊕ J) J ℝ
    let a₀ : LieSubalgebra ℝ (typeB J ℝ) := typeBDiagonalCartan
    let C := Subgroup.connectedComponentOfOne (Sℝ ⟶ G.X)
    let : LocallyConnectedSpace (Sℝ ⟶ G.X) := ChartedSpace.locallyConnectedSpace (E G) _
    let : Fact (IsOpen (C : Set (Sℝ ⟶ G.X))) := ⟨isOpen_connectedComponent⟩
    let di := LieGroups.homLieDifferential (I := IG G) (J := IG G) C.subtype
    ∃ (f : C →* Mˣ) (hf : ContMDiff (IG G) 𝓘(ℝ, M) ∞ f)
      (d : 𝔤 ≃ₗ⁅ℝ⁆ so' (Unit ⊕ J) J ℝ) (x : a ≃ₗ[ℝ] (J → ℝ))
      (u : a.root ≃ a₀.root),
      (∀ g : C, (f g : M)ᵀ * B * (f g : M) = B ∧ (f g : M).det = 1) ∧
      (∀ X, matrixGroupLieDifferential f hf X = (d (di X) : M)) ∧
      (∀ X, (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ) ∧
      (∀ H : a, (d (H : 𝔤) : M) =
        Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal Function.Embedding.inr (x H))
          (orthogonalProductSplitDiagonal Function.Embedding.inr (x H))ᵀ 0) ∧
      ∀ (α : a.root) (H : a), α.1 H = (u α).1 (typeBDiagonalLinearEquiv (-(x H))) := by
  classical
  intro J M B a₀ C _ _ di
  let : ConnectedSpace C := by
    change ConnectedSpace (connectedComponent (1 : Sℝ ⟶ G.X))
    exact isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let O : TopologicalSpace.Opens (Sℝ ⟶ G.X) := ⟨(C : Set _), isOpen_connectedComponent⟩
  have hC : IsLocalDiffeomorph (IG G) (IG G) ∞ (C.subtype : C → (Sℝ ⟶ G.X)) :=
    TauCeti.isLocalDiffeomorph_subtype_val (U := O)
  let p := LieGroups.homLieHom C.subtype hC.contMDiff
  have hp : Function.Bijective p := (hC.mfderivToContinuousLinearEquiv (by simp) 1).bijective
  let e := LieEquiv.ofBijective p hp
  obtain ⟨d, x, u, hθd, hd, hu⟩ :=
    exists_typeBPairedLieEquiv_matching_originalCartan G ϑ hϑ θ hθ hc hs hi e₀ a ha
  let s : (Unit ⊕ J) ⊕ J → ℝ := Sum.elim (fun _ ↦ 1) fun _ ↦ -1
  have hn : 2 < Fintype.card ((Unit ⊕ J) ⊕ J) := by
    simp only [Fintype.card_sum, Fintype.card_unit, J, Fintype.card_fin]
    omega
  have ho : Odd (Fintype.card ((Unit ⊕ J) ⊕ J)) := by
    refine ⟨r, ?_⟩
    simp only [Fintype.card_sum, Fintype.card_unit, J, Fintype.card_fin]
    omega
  have hsign (i : (Unit ⊕ J) ⊕ J) : s i ≠ 0 := by cases i <;> norm_num [s]
  obtain ⟨f, hf, hform, hfD⟩ :=
    exists_orthogonalMatrixHom_of_odd_diagonal_lieEquiv hn ho s hsign (e.trans d)
  exact ⟨f, hf, d, x, u, hform, hfD, hθd, hd, hu⟩

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- A matrix realization on the original real identity component which
intertwines the given Cartan involution infinitesimally intertwines it
by inverse transpose on the group and preserves the Euclidean form on
the fixed subgroup.

Blueprint: unitary_shimura.type_b_original_cartan
-/
theorem typeBMatrixHom_on_originalIdentityComponent_inverseTranspose
    (θ : MulAut (Sℝ ⟶ G.X))
    (hs : ContMDiff (IG G) (IG G) ∞ θ) (hi : ContMDiff (IG G) (IG G) ∞ θ.symm) (r : ℕ) :
    let J := Fin r
    let M := Matrix ((Unit ⊕ J) ⊕ J) ((Unit ⊕ J) ⊕ J) ℝ
    let C := Subgroup.connectedComponentOfOne (Sℝ ⟶ G.X)
    let : LocallyConnectedSpace (Sℝ ⟶ G.X) := ChartedSpace.locallyConnectedSpace (E G) _
    let : Fact (IsOpen (C : Set (Sℝ ⟶ G.X))) := ⟨isOpen_connectedComponent⟩
    let di := LieGroups.homLieDifferential (I := IG G) (J := IG G) C.subtype
    ∀ (f : C →* Mˣ) (hf : ContMDiff (IG G) 𝓘(ℝ, M) ∞ f)
      (d : 𝔤 ≃ₗ⁅ℝ⁆ so' (Unit ⊕ J) J ℝ),
      (∀ X, matrixGroupLieDifferential f hf X = (d (di X) : M)) →
      (∀ X, (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ) →
      (∀ g : C, ∃ hg : θ g.val ∈ C, (f ⟨θ g.val, hg⟩ : M) = (↑((f g)⁻¹) : M)ᵀ) ∧
      ∀ g : C, θ g.val = g.val → (f g : M)ᵀ * (f g : M) = 1 := by
  classical
  intro J M C _ _ di f hf d hd hneg
  let : ConnectedSpace C := by
    change ConnectedSpace (connectedComponent (1 : Sℝ ⟶ G.X))
    exact isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let O : TopologicalSpace.Opens (Sℝ ⟶ G.X) := ⟨(C : Set _), isOpen_connectedComponent⟩
  have hC : ContMDiff (IG G) (IG G) ∞ (C.subtype : C → (Sℝ ⟶ G.X)) :=
    (TauCeti.isLocalDiffeomorph_subtype_val (U := O)).contMDiff
  have hmem (g : C) : θ g.val ∈ C := by
    change θ g.val ∈ connectedComponent (1 : Sℝ ⟶ G.X)
    simpa only [map_one] using hs.continuous.mapsTo_connectedComponent
      (1 : Sℝ ⟶ G.X) g.property
  let θC : C →* C := (θ.toMonoidHom.comp C.subtype).codRestrict C hmem
  have hθC : ContMDiff (IG G) (IG G) ∞ θC :=
    (ContMDiff.subtypeVal_comp_iff O _).mp (hs.comp hC)
  have hcomm (X : GroupLieAlgebra (IG G) C) :
      di (LieGroups.homLieDifferential (I := IG G) (J := IG G) θC X) =
        mulAutDifferential θ hs hi (di X) := by
    calc
      _ = LieGroups.homLieDifferential (I := IG G) (J := IG G) (C.subtype.comp θC) X := by
        rw [LieGroups.homLieDifferential_comp θC C.subtype hθC hC]
        rfl
      _ = LieGroups.homLieDifferential (I := IG G) (J := IG G)
          (θ.toMonoidHom.comp C.subtype) X := rfl
      _ = _ := by
        rw [LieGroups.homLieDifferential_comp C.subtype θ.toMonoidHom hC hs]
        rfl
  have hD (X : GroupLieAlgebra (IG G) C) :
      matrixGroupLieDifferential f hf
        (LieGroups.homLieDifferential (I := IG G) (J := IG G) θC X) =
          -(matrixGroupLieDifferential f hf X)ᵀ := by
    rw [hd, hcomm, hneg, hd]
  have hglobal := matrixGroupHom_inverseTranspose_of_differential f hf θC hθC hD
  refine ⟨fun g ↦ ⟨hmem g, hglobal g⟩, ?_⟩
  intro g hg
  have he : θC g = g := Subtype.ext hg
  have hinv := congrArg Matrix.transpose (hglobal g)
  rw [he, Matrix.transpose_transpose] at hinv
  rw [hinv, Units.inv_mul]

end

open _root_.AlgebraicGeometry CategoryTheory Scheme LieAlgebra LieAlgebra.Orthogonal Matrix
open Langlands.AlgebraicGeometry

open scoped SpecialOrthogonalCayley

open scoped RealGroupPoints
attribute [local instance] originalCompactComponentsAlgClosure LieRing.ofAssociativeRing openSubgroupChartedSpace openSubgroupLieGroup

local notation "R" => CommRingCat.of ℝ
local notation "Sℝ" => specOver ℝ ℝ
local notation "E" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "IG" G:arg => 𝓘(ℝ, E G)
local notation "SO[" J "]" => (Matrix.specialOrthogonalGroup J ℝ : Type _)
set_option quotPrecheck false in
local notation "𝔬[" J "]" => (LieAlgebra.Orthogonal.so J ℝ).toSubmodule

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom]

local notation "𝔤" => GroupLieAlgebra (IG G) (Sℝ ⟶ G.X)

attribute [local instance] RealGroupPoints.topologicalGroup
local instance (priority := 2000) originalTypeBCompactMatrixTopology
    (J : Type) [Fintype J] : TopologicalSpace (Matrix J J ℝ) :=
  let n : NormedAddCommGroup (Matrix J J ℝ) := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5500000 in
/-- The original compact identity component projects onto the two standard
special orthogonal factors by a surjective local diffeomorphism with central
kernel. The block matrix is the restriction of the original matrix realization.

Blueprint: unitary_shimura.type_b_original_cartan
-/
theorem exists_typeBCompactProductCover_on_originalIdentityComponent
    (θ : MulAut (Sℝ ⟶ G.X)) (hs : ContMDiff (IG G) (IG G) ∞ θ)
    (hi : ContMDiff (IG G) (IG G) ∞ θ.symm)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (cartanFixedSubgroup θ)]
    [LieGroup 𝓘(ℝ, V) ∞ (cartanFixedSubgroup θ)]
    (hK : ContMDiff 𝓘(ℝ, V) (IG G) ∞ (cartanFixedSubgroup θ).subtype) (r : ℕ) :
    let J := Fin r
    let T := Unit ⊕ J
    let M := Matrix (T ⊕ J) (T ⊕ J) ℝ
    let B := indefiniteDiagonal T J ℝ
    let K := cartanFixedSubgroup θ
    let : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ, V) ∞
    let : LocallyConnectedSpace K := ChartedSpace.locallyConnectedSpace V K
    let C := Subgroup.connectedComponentOfOne (Sℝ ⟶ G.X)
    let : LocallyConnectedSpace (Sℝ ⟶ G.X) := ChartedSpace.locallyConnectedSpace (E G) _
    let : Fact (IsOpen (C : Set (Sℝ ⟶ G.X))) := ⟨isOpen_connectedComponent⟩
    let K₀ := Subgroup.connectedComponentOfOne K
    let : Fact (IsOpen (K₀ : Set K)) := ⟨isOpen_connectedComponent⟩
    let di := LieGroups.homLieDifferential (I := IG G) (J := IG G) C.subtype
    ∀ (f : C →* Mˣ) (hf : ContMDiff (IG G) 𝓘(ℝ, M) ∞ f)
      (d : 𝔤 ≃ₗ⁅ℝ⁆ so' T J ℝ),
      (∀ g : C, (f g : M)ᵀ * B * (f g : M) = B) →
      (∀ X, matrixGroupLieDifferential f hf X = (d (di X) : M)) →
      (∀ X, (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ) →
      ∃ (j : K₀ →* C) (c : K₀ →* (SO[T] × SO[J])),
        Function.Injective j ∧ ContMDiff 𝓘(ℝ, V) (IG G) ∞ j ∧
        (∀ k : K₀, (j k).val = k.val.val) ∧
        IsLocalDiffeomorph 𝓘(ℝ, V)
          (ModelWithCorners.prod 𝓘(ℝ, ↥𝔬[T]) 𝓘(ℝ, ↥𝔬[J])) ∞ c ∧
        Function.Surjective c ∧ c.ker ≤ Subgroup.center K₀ ∧
        ∀ k : K₀, (f (j k) : M) = orthogonalProductBlockMatrix (c k) := by
  classical
  intro J T M B K _ _ C _ _ K₀ _ di f hf d hform hd hneg
  let : ConnectedSpace K₀ := by
    change ConnectedSpace (connectedComponent (1 : K))
    exact isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let : CompleteSpace V := FiniteDimensional.complete ℝ _
  let O : TopologicalSpace.Opens (Sℝ ⟶ G.X) := ⟨(C : Set _), isOpen_connectedComponent⟩
  let U : TopologicalSpace.Opens K := ⟨(K₀ : Set K), isOpen_connectedComponent⟩
  have hC : ContMDiff (IG G) (IG G) ∞ (C.subtype : C → (Sℝ ⟶ G.X)) :=
    (TauCeti.isLocalDiffeomorph_subtype_val (U := O)).contMDiff
  have hK₀ : IsLocalDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (K₀.subtype : K₀ → K) :=
    TauCeti.isLocalDiffeomorph_subtype_val (U := U)
  let j₀ := K.subtype.comp K₀.subtype
  have hj₀ : ContMDiff 𝓘(ℝ, V) (IG G) ∞ j₀ := hK.comp hK₀.contMDiff
  have hmem (k : K₀) : j₀ k ∈ C := by
    change (k.val.val : Sℝ ⟶ G.X) ∈ connectedComponent (1 : Sℝ ⟶ G.X)
    simpa only [Subgroup.coe_one] using
      continuous_subtype_val.mapsTo_connectedComponent (1 : K) k.property
  let j := j₀.codRestrict C hmem
  have hj : ContMDiff 𝓘(ℝ, V) (IG G) ∞ j :=
    (ContMDiff.subtypeVal_comp_iff O _).mp hj₀
  have hji : Function.Injective j := by
    intro u v hh
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun y : C ↦ (y : Sℝ ⟶ G.X)) hh
  let F := f.comp j
  have hF : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, M) ∞ F := hf.comp hj
  let dj := LieGroups.homLieDifferential (I := 𝓘(ℝ, V)) (J := IG G) j₀
  have hdj : Function.Injective dj := by
    let : Finite j₀.ker := by
      rw [j₀.ker_eq_bot_iff.mpr (Subtype.val_injective.comp Subtype.val_injective)]
      infer_instance
    exact injective_mfderiv_of_finite_ker j₀ hj₀
  have hdiff (X : GroupLieAlgebra 𝓘(ℝ, V) K₀) :
      matrixGroupLieDifferential F hF X = (d (dj X) : M) := by
    change LieGroups.unitsLieAlgebraEquiv
      (LieGroups.homLieDifferential (I := 𝓘(ℝ, V)) (J := 𝓘(ℝ, M)) (f.comp j) X) = _
    rw [LieGroups.homLieDifferential_comp j f hj hf, ContinuousLinearMap.comp_apply]
    change matrixGroupLieDifferential f hf (LieGroups.homLieDifferential
      (I := 𝓘(ℝ, V)) (J := IG G) j X) = _
    rw [hd]
    change (d (di (LieGroups.homLieDifferential (I := 𝓘(ℝ, V)) (J := IG G) j X)) : M) = _
    rw [← ContinuousLinearMap.comp_apply, ← LieGroups.homLieDifferential_comp j C.subtype hj hC]
    rfl
  have hinj : Function.Injective (matrixGroupLieDifferential F hF) := by
    intro X Y h
    rw [hdiff, hdiff] at h
    exact hdj (d.injective (Subtype.ext h))
  have hKdiff : (LieGroups.homLieDifferential (I := 𝓘(ℝ, V)) (J := IG G)
      K.subtype).toLinearMap.range =
        (fixedLieSubalgebra (mulAutDifferential θ hs hi)).toSubmodule :=
    range_mfderiv_cartanFixedSubgroup θ hs hi hK
  have hK₀surj : Function.Surjective (LieGroups.homLieDifferential (I := 𝓘(ℝ, V))
      (J := 𝓘(ℝ, V)) K₀.subtype) :=
    (hK₀.mfderivToContinuousLinearEquiv (by simp) 1).surjective
  have hB : B = Matrix.fromBlocks (1 : Matrix T T ℝ) (0 : Matrix T J ℝ)
      0 (-1 : Matrix J J ℝ) := by
    ext (i | i) (j | j) <;> simp [B, indefiniteDiagonal, Matrix.one_apply, Matrix.diagonal_apply] <;> split <;> simp_all
  have hrange (x : ↥𝔬[T]) (y : ↥𝔬[J]) : ∃ Z : GroupLieAlgebra 𝓘(ℝ, V) K₀,
      matrixGroupLieDifferential F hF Z = Matrix.fromBlocks x.val 0 0 y.val := by
    let Y : M := Matrix.fromBlocks x.val 0 0 y.val
    have hx : x.valᵀ = -x.val := (LieAlgebra.Orthogonal.mem_so T ℝ x.val).mp x.property
    have hy : y.valᵀ = -y.val := (LieAlgebra.Orthogonal.mem_so J ℝ y.val).mp y.property
    have hYneg : Yᵀ = -Y := by
      simp only [Y, Matrix.fromBlocks_transpose, Matrix.transpose_zero, hx, hy]
      simpa only [neg_zero] using
        (Matrix.fromBlocks_neg x.val (0 : Matrix T J ℝ) (0 : Matrix J T ℝ) y.val).symm
    have hY : Y ∈ so' T J ℝ := by
      change Y ∈ skewAdjointMatricesLieSubalgebra B
      rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
      change Yᵀ * B = B * -Y
      rw [hYneg, hB, Matrix.neg_mul, Matrix.mul_neg, neg_inj]
      simp [Y, Matrix.fromBlocks_multiply, Matrix.mul_neg, Matrix.neg_mul]
    let Z := d.symm ⟨Y, hY⟩
    have hZ : (d Z : M) = Y :=
      congrArg Subtype.val (d.apply_symm_apply ⟨Y, hY⟩)
    have hZfixed : Z ∈ (fixedLieSubalgebra (mulAutDifferential θ hs hi)).toSubmodule := by
      change Z ∈ fixedLieSubalgebra (mulAutDifferential θ hs hi)
      rw [mem_fixedLieSubalgebra]
      apply d.injective
      apply Subtype.ext
      change (d (mulAutDifferential θ hs hi Z) : M) = (d Z : M)
      rw [hneg, hZ, hYneg, neg_neg]
    obtain ⟨W, hW⟩ := hKdiff.symm ▸ hZfixed
    change LieGroups.homLieDifferential (I := 𝓘(ℝ, V)) (J := IG G) K.subtype W = Z at hW
    obtain ⟨X, hX⟩ := hK₀surj W
    refine ⟨X, ?_⟩
    rw [hdiff]
    change (d (LieGroups.homLieDifferential (I := 𝓘(ℝ, V)) (J := IG G)
      (K.subtype.comp K₀.subtype) X) : M) = Y
    rw [LieGroups.homLieDifferential_comp K₀.subtype K.subtype hK₀.contMDiff hK,
      ContinuousLinearMap.comp_apply, hX, hW]
    exact hZ
  have hfixed (k : K₀) : θ (j k).val = (j k).val :=
    (mem_cartanFixedSubgroup θ k.val.val).mp k.val.property
  obtain ⟨c, hc, hcs, hck, hblock⟩ :=
    exists_orthogonalCompactProductCover F hF (fun k ↦ hform (j k))
      (fun k ↦ (typeBMatrixHom_on_originalIdentityComponent_inverseTranspose
        G θ hs hi r f hf d hd hneg).2 (j k) (hfixed k)) hinj hrange
  exact ⟨j, c, hji, hj, fun _ ↦ rfl, hc, hcs, hck, hblock⟩

end Langlands.RealCoveringGroups
