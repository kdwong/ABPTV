import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpinFamilyDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalSimpleMatrixCartan
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SpinPathConnected
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDOriginalPairedCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDOriginalProjectedRootRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitEvenSpinCoveredCompact
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalOrthogonalSplitCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCoverConnectedness

/-! # The split spin projection in the coordinates of the original Cartan -/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open Langlands.ClassicalAndExceptionalGroups LieAlgebra
open scoped ContDiff Manifold Matrix

attribute [local instance] LieRing.ofAssociativeRing


local notation "q[" n "]" =>
  QuadraticMap.weightedSumSquares ℝ (Sum.elim (fun _ : Fin n ↦ (1 : ℝ)) (fun _ : Fin n ↦ -1))

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
/-- In the split even Clifford realization, the real group is connected,
and its Lie algebra is the split orthogonal Lie algebra of type D with
nondegenerate Killing form. -/
theorem connectedSpace_and_nonempty_typeDLieEquiv_of_continuous_spin_iso
    {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [BoundarylessManifold I G] [T2Space G]
    (n : ℕ) (hn : 2 ≤ n)
    [TopologicalSpace (CliffordAlgebra q[n])] [IsModuleTopology ℝ (CliffordAlgebra q[n])]
    (e : G ≃ₜ* spinGroup q[n]) :
    ConnectedSpace G ∧
      Nonempty (GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.typeD (Fin n) ℝ) ∧
      IsKilling ℝ (GroupLieAlgebra I G) := by
  let s := Sum.elim (fun _ : Fin n ↦ (1 : ℝ)) (fun _ : Fin n ↦ (-1 : ℝ))
  let : Nontrivial (Fin n ⊕ Fin n) :=
    nontrivial_of_ne (.inl ⟨0, by omega⟩) (.inr ⟨0, by omega⟩) (by simp)
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  have hn' : 1 < n := by omega
  let : PathConnectedSpace (spinGroup q[n]) := pathConnectedSpace_split_spinGroup
    (by simpa only [Fintype.card_fin] using hn')
    (by simpa only [Fintype.card_fin] using hn')
  have hconn : ConnectedSpace G :=
    e.toHomeomorph.symm.surjective.connectedSpace e.toHomeomorph.symm.continuous
  obtain ⟨d, _⟩ := exists_orthogonalLieEquiv_of_continuous_spin_iso I s
    (fun i ↦ by cases i <;> simp [s]) e
  let d' : GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so' (Fin n) (Fin n) ℝ := d
  let eD := d'.trans (LieAlgebra.Orthogonal.typeDEquivSo' (Fin n) ℝ).symm
  let : Nontrivial (Fin n) :=
    nontrivial_of_ne ⟨0, by omega⟩ ⟨1, by omega⟩ (fun h ↦ by simpa using congrArg Fin.val h)
  let : IsKilling ℝ (LieAlgebra.Orthogonal.typeD (Fin n) ℝ) := isKilling_typeDMatrix
  exact ⟨hconn, ⟨eD⟩, isKilling_of_equiv eD.symm⟩

end

open _root_.AlgebraicGeometry CategoryTheory Scheme LieAlgebra LieAlgebra.Orthogonal LieModule Matrix
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups LieGroups
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

set_option quotPrecheck false
set_option Elab.async false

open scoped RealGroupPoints
attribute [local instance] originalCompactComponentsAlgClosure isCartanSubalgebra_typeDDiagonalCartan isTriangularizable_typeDDiagonalCartan LieRing.ofAssociativeRing

local notation "R" => CommRingCat.of ℝ
local notation "Sℝ" => specOver ℝ ℝ
local notation "E" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "IG" G:arg => 𝓘(ℝ, E G)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom] {n : ℕ}

local notation "Gℝ" => (Sℝ ⟶ G.X)
local notation "𝔤" => GroupLieAlgebra (IG G) Gℝ
local notation "J" => Fin (n + 1)
local notation "M" => Matrix (J ⊕ J) (J ⊕ J) ℝ
local notation "s" => Sum.elim (fun _ : J ↦ (1 : ℝ)) (fun _ : J ↦ (-1 : ℝ))
local notation "Q" => QuadraticMap.weightedSumSquares ℝ s
local notation "a₀" => (typeDDiagonalCartan : LieSubalgebra ℝ (typeD J ℝ))
local notation "B" => indefiniteDiagonal J J ℝ
local notation "κ" => (@splitEvenSpinBlockCompact (Fin (n + 1)) inferInstance inferInstance)

private local instance : IsTopologicalGroup Gℝ := topologicalGroup_of_lieGroup (IG G) ∞
attribute [local instance] finiteDimensionalGroupLieAlgebra
private local instance : CompleteSpace (E G) := FiniteDimensional.complete ℝ _
private local instance : CompleteSpace M := FiniteDimensional.complete ℝ _

variable
  [TopologicalSpace (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ
    (Sum.elim (fun _ : Fin (n + 1) ↦ (1 : ℝ)) (fun _ : Fin (n + 1) ↦ (-1 : ℝ)))))]
  [IsModuleTopology ℝ (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ
    (Sum.elim (fun _ : Fin (n + 1) ↦ (1 : ℝ)) (fun _ : Fin (n + 1) ↦ (-1 : ℝ)))))]

/-- The actual Clifford vector representation in the chosen spin coordinates. -/
def typeDOriginalSpinVectorHom (e : Gℝ ≃ₜ* spinGroup Q) : Gℝ →* Mˣ :=
  (Units.map LinearMap.toMatrixAlgEquiv'.toAlgHom.toMonoidHom).comp
    ((spinVectorAction Q).comp e.toMulEquiv.toMonoidHom)

private theorem continuous_typeDOriginalSpinVectorHom (e : Gℝ ≃ₜ* spinGroup Q) :
    Continuous (typeDOriginalSpinVectorHom G e) := by
  let : TopologicalSpace (Module.End ℝ (J ⊕ J → ℝ)) := moduleTopology ℝ _
  let : IsModuleTopology ℝ (Module.End ℝ (J ⊕ J → ℝ)) := ⟨rfl⟩
  let L : Module.End ℝ (J ⊕ J → ℝ) ≃ₐ[ℝ] M := LinearMap.toMatrixAlgEquiv'
  have hL : Continuous L := IsModuleTopology.continuous_of_linearMap L.toLinearMap
  exact (Units.continuous_map (f := L.toMonoidHom) hL).comp ((continuous_spinVectorAction Q).comp e.continuous)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 17000000 in
/-- The original Cartan and involution can be put in paired coordinates
by an inner change of the actual spin coordinates. The resulting matrix
homomorphism is the original Clifford vector action in those coordinates. -/
theorem exists_typeDOriginalSpinPairedCoordinates
    [IsKilling ℝ 𝔤] (hn : 2 ≤ n)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut Gℝ) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hs : ContMDiff (IG G) (IG G) ∞ θ) (hi : ContMDiff (IG G) (IG G) ∞ θ.symm)
    (e₀ : Gℝ ≃ₜ* spinGroup Q)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : 𝔤) = -(X : 𝔤)) :
    ∃ (e : Gℝ ≃ₜ* spinGroup Q) (d : 𝔤 ≃ₗ⁅ℝ⁆ so' J J ℝ)
      (x : a ≃ₗ[ℝ] (J → ℝ)) (u : a.root ≃ (a₀).root),
      let F := typeDOriginalSpinVectorHom G e
      ∃ hF : ContMDiff (IG G) 𝓘(ℝ, M) ∞ F,
      (∀ X, matrixGroupLieDifferential F hF X = (d X : M)) ∧
      (∀ X, (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ) ∧
      (∀ H : a, (d (H : 𝔤) : M) = Matrix.fromBlocks 0
        (orthogonalProductSplitDiagonal (Function.Embedding.refl J) (x H))
        (orthogonalProductSplitDiagonal (Function.Embedding.refl J) (x H))ᵀ 0) ∧
      (∀ (α : a.root) (H : a), α.1 H = (u α).1 (typeDDiagonalLinearEquiv (-(x H)))) ∧
      (∀ g, (F g : M)ᵀ * B * (F g : M) = B ∧ (F g : M).det = 1) ∧
      (∀ g : Gℝ, g ∈ cartanFixedSubgroup θ ↔ e g ∈ κ) := by
  classical
  obtain ⟨hconn, _, _⟩ := connectedSpace_and_nonempty_typeDLieEquiv_of_continuous_spin_iso
    (IG G) (n+1) (by omega) e₀
  letI := hconn
  letI : Nontrivial (J ⊕ J) :=
    nontrivial_of_ne (.inl (0 : J)) (.inr (0 : J)) (by simp)
  obtain ⟨D, hD⟩ := exists_orthogonalLieEquiv_of_continuous_spin_iso (IG G) s
    (fun i ↦ by cases i <;> norm_num) e₀
  let d₀ : 𝔤 ≃ₗ⁅ℝ⁆ so' J J ℝ := D
  let E₀ := (typeDEquivSo' J ℝ).trans d₀.symm
  let invD := typeDMatrixInvolution («ι» := J)
  have hInvθ : Function.Involutive θ := by
    intro g
    have h : ϑ.hom.hom ≫ ϑ.hom.hom = 𝟙 G.X :=
      congrArg (fun f : G ⟶ G ↦ f.hom.hom) hϑ
    rw [hθ, hθ, Category.assoc, h, Category.comp_id]
  letI : CompactSpace (cartanFixedSubgroup θ) :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hθ hc
  letI : IsAlgebraicGroup G.X.left (Spec R) := {
    toIsAffineGroupScheme := {toGrpObj := G.grp, toIsAffineHom := inferInstance}
    toLocallyOfFiniteType := inferInstance }
  let v : typeD J ℝ →ₗ⁅ℝ⁆ M := (typeD J ℝ).incl
  have hpos := posDef_derived_cartanForm_of_faithful_matrix invD v Subtype.val_injective
    typeDMatrixInvolution_matrix
  obtain ⟨_, _, _, P, hP, hPi, hPθ⟩ := exists_original_algebraic_cartan_realization G ϑ hϑ θ hθ hc
  obtain ⟨Y, u, E₁, _, _, hE, hθE, hA⟩ :=
    exists_original_localLieEquiv_matching_cartan θ hs hi hInvθ P hP hPi hPθ
      invD typeDMatrixInvolution_involutive hpos a₀ a typeDMatrixInvolution_apply_diagonal ha
      (lie_eq_zero_of_antifixed_subalgebra a₀ invD typeDMatrixInvolution_apply_diagonal)
      (lie_eq_zero_of_antifixed_subalgebra a (mulAutDifferential θ hs hi) ha) E₀
  let g := u.val * (lieGroupExp (I := IG G) (Y : 𝔤))⁻¹
  let c : Gℝ ≃ₜ* Gℝ := ⟨MulAut.conj g⁻¹,
    (LieGroups.contMDiff_conjugation (I := IG G) g⁻¹).continuous,
    by
      change Continuous (fun x : Gℝ ↦ (MulAut.conj g⁻¹).symm x)
      simpa only [MulAut.conj_symm_apply, MulAut.conj_apply, inv_inv] using
        (LieGroups.contMDiff_conjugation (I := IG G) g).continuous⟩
  let e := c.trans e₀
  let d := E₁.symm.trans (typeDEquivSo' J ℝ)
  let F := typeDOriginalSpinVectorHom G e
  have hF : ContMDiff (IG G) 𝓘(ℝ, M) ∞ F :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom F (continuous_typeDOriginalSpinVectorHom G e)
  have hE₁ (z : typeD J ℝ) : E₁ z = lieAdjoint (I := IG G) g (E₀ z) := by
    rw [hE z]
    simp only [g, lieAdjoint_mul, ContinuousLinearMap.comp_apply]
    rw [← LieGroups.lieAdjointEquiv_inv]
    rfl
  have hdd (X : 𝔤) : d X = d₀ (lieAdjoint (I := IG G) g⁻¹ X) := by
    obtain ⟨z, rfl⟩ := E₁.surjective X
    change d (E₁ z) = d₀ (lieAdjoint (I := IG G) g⁻¹ (E₁ z))
    calc
      d (E₁ z) = d₀ (E₀ z) := by
        simp only [d, E₀, LieEquiv.trans_apply, E₁.symm_apply_apply, d₀.apply_symm_apply]
      _ = d₀ (lieAdjoint (I := IG G) g⁻¹ (E₁ z)) := by
        rw [hE₁ z, ← ContinuousLinearMap.comp_apply, ← lieAdjoint_mul,
          inv_mul_cancel, lieAdjoint_one, ContinuousLinearMap.id_apply]
  have hexp (X : 𝔤) (t : ℝ) : (F (lieGroupExp (I := IG G) (t • X)) : M) =
      NormedSpace.exp (t • (d X : M)) := by
    change (typeDOriginalSpinVectorHom G e₀ ((MulAut.conj g⁻¹).toMonoidHom
      (lieGroupExp (I := IG G) (t • X))) : M) = _
    rw [lieGroupExp_naturality (MulAut.conj g⁻¹).toMonoidHom
      (LieGroups.contMDiff_conjugation (I := IG G) g⁻¹), map_smul, hdd]
    exact hD _ _
  have hdiff (X : 𝔤) : matrixGroupLieDifferential F hF X = (d X : M) := by
    exact matrixGroupLieDifferential_eq_of_exp F hF X (d X : M) (hexp X)
  have hθd (X : 𝔤) : (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ := by
    obtain ⟨Y, rfl⟩ := E₁.surjective X
    change (d (mulAutDifferential θ hs hi (E₁ Y)) : M) = -(d (E₁ Y) : M)ᵀ
    rw [← hθE Y]
    change (typeDEquivSo' J ℝ (E₁.symm (E₁ (invD Y))) : M) =
      -(typeDEquivSo' J ℝ (E₁.symm (E₁ Y)) : M)ᵀ
    rw [E₁.symm_apply_apply, E₁.symm_apply_apply, typeDEquivSo'_matrixInvolution]
  letI : IsKilling ℝ (typeD J ℝ) := isKilling_of_equiv E₁.symm
  let f := E₁.ofSubalgebras a₀ a hA
  let y := f.symm.toLinearEquiv.trans typeDDiagonalLinearEquiv.symm
  let x := y.trans (LinearEquiv.neg ℝ)
  obtain ⟨R₀, _, hroot, _⟩ := Langlands.RootData.exists_rootPairingEquiv_of_lieEquiv a₀ a E₁ hA
  have hx (H : a) : (d (H : 𝔤) : M) = Matrix.fromBlocks 0
      (orthogonalProductSplitDiagonal (Function.Embedding.refl J) (x H))
      (orthogonalProductSplitDiagonal (Function.Embedding.refl J) (x H))ᵀ 0 := by
    have h := congrArg Subtype.val (typeDDiagonalLinearEquiv.apply_symm_apply (f.symm H))
    change (typeDEquivSo' J ℝ (f.symm H : typeD J ℝ) : M) = _
    rw [← h, typeDEquivSo'_diagonalCartan]
    rfl
  have hu (α : a.root) (H : a) : α.1 H =
      (R₀.indexEquiv.symm α).1 (typeDDiagonalLinearEquiv (-(x H))) := by
    let β := R₀.indexEquiv.symm α
    have hy : typeDDiagonalLinearEquiv (-(x H)) = f.symm H := by
      change typeDDiagonalLinearEquiv (-(-y H)) = f.symm H
      rw [neg_neg]
      exact typeDDiagonalLinearEquiv.apply_symm_apply (f.symm H)
    obtain ⟨v, hv, hvne⟩ := β.1.exists_ne_zero
    have hv' : E₁ v ∈ rootSpace a (α.1 : a → ℝ) := by
      have h := (hroot β v).mpr hv
      simpa only [β, R₀.indexEquiv.apply_symm_apply] using h
    have h₁ := IsKilling.lie_eq_smul_of_mem_rootSpace hv' H
    have h₂ := congrArg E₁ (IsKilling.lie_eq_smul_of_mem_rootSpace hv (f.symm H))
    change E₁ ⁅E₁.symm H.val, v⁆ = E₁ (β.1 (f.symm H) • v) at h₂
    rw [E₁.map_lie, E₁.apply_symm_apply, map_smul] at h₂
    rw [hy]
    exact smul_left_injective ℝ (fun h ↦ hvne (E₁.injective (h.trans E₁.map_zero.symm)))
      (h₁.symm.trans h₂)
  have hform := matrixGroupHom_preserves_form_and_det_of_skewAdjoint F hF B
    (by simp [indefiniteDiagonal, Matrix.det_diagonal]) (fun X ↦ hdiff X ▸ (d X).property)
  have hK : (cartanFixedSubgroup θ).map F = (orthogonalProductBlockUnits (T := J) («J» := J)).range := by
    simpa only [Subgroup.comap_id] using orthogonalGraph_image_fixed_eq_compactProduct
      (by simp [Fintype.card_sum]; omega) (MonoidHom.id Gℝ) contMDiff_id
      (by rw [LieGroups.homLieDifferential_id]; exact Function.surjective_id) F hF
      (fun g ↦ (hform g).1) (fun g ↦ (hform g).2) d
      (fun X ↦ by simpa only [LieGroups.homLieDifferential_id,
        ContinuousLinearMap.id_apply] using hdiff X) θ hs hi hθd
      (fun X ↦ ⟨lieGroupExp (I := IG G) X, rfl, by simpa only [one_smul] using hexp X 1⟩)
  have hθF := matrixGroupHom_inverseTranspose_of_differential F hF θ.toMonoidHom hs
    (fun X ↦ by rw [hdiff, hdiff]; exact hθd X)
  have hKer (g : Gℝ) (hg : F g = 1) : θ g = g := by
    have hq : (Q).Nondegenerate := by
      simp only [QuadraticMap.nondegenerate_iff_radical_eq_bot, QuadraticForm.radical_weightedSumSquares]
      apply bot_unique
      intro v hv
      rw [Submodule.mem_bot]
      funext i
      exact Pi.mem_spanSubset_iff.mp hv i (by cases i <;> norm_num)
    have hs (g : Gℝ) (hg : F g = 1) : (e g : CliffordAlgebra Q) = 1 ∨ (e g : CliffordAlgebra Q) = -1 := by
      apply coe_eq_one_or_neg_one_of_spinVectorAction_eq_one Q hq
      apply Units.ext
      apply LinearMap.toMatrixAlgEquiv'.injective
      have hM := congrArg Units.val hg
      change LinearMap.toMatrixAlgEquiv'
        (spinVectorAction Q (e g) : Module.End ℝ (J ⊕ J → ℝ)) = (1 : M) at hM
      simpa only [Units.val_one, map_one] using hM
    have hg' : F (θ g) = 1 := Units.ext (by simpa [hg] using hθF g)
    rcases hs g hg with h | h
    · have : g = 1 := e.injective (by rw [map_one]; exact Subtype.ext h)
      simp [this]
    · rcases hs (θ g) hg' with hh | hh
      · have hθg : θ g = 1 := e.injective (by rw [map_one]; exact Subtype.ext hh)
        have hg₀ : g = 1 := θ.injective (hθg.trans (map_one θ).symm)
        have hn : (1 : CliffordAlgebra Q) = -1 := by simpa [hg₀] using h
        have hn' : (1 : ℝ) = -1 :=
          (algebraMap ℝ (CliffordAlgebra Q)).injective (by simpa using hn)
        norm_num at hn'
      · exact e.injective (Subtype.ext (hh.trans h.symm))
  refine ⟨e, d, x, R₀.indexEquiv.symm, hF, hdiff, hθd, hx, hu, hform, fun g ↦ ?_⟩
  change g ∈ cartanFixedSubgroup θ ↔ F g ∈ (orthogonalProductBlockUnits (T := J) («J» := J)).range
  rw [← hK]
  constructor
  · exact fun h ↦ ⟨g, h, rfl⟩
  · rintro ⟨k, hk, he⟩
    have h : F (g * k⁻¹) = 1 := by rw [map_mul, map_inv, he, mul_inv_cancel]
    have h' : g * k⁻¹ ∈ cartanFixedSubgroup θ := hKer _ h
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using (cartanFixedSubgroup θ).mul_mem h' hk

section Cover

open RealCoveringGroup

local notation "Q₊" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (1 : ℝ))
local notation "Q₋" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))
local notation "L" => spinGroup Q₊
local notation "R₋" => spinGroup Q₋
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ

variable
  [TopologicalSpace (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (1 : ℝ))))]
  [IsModuleTopology ℝ (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (1 : ℝ))))]
  [TopologicalSpace (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  [IsModuleTopology ℝ (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]

set_option backward.isDefEq.respectTransparency false in
/-- In the matched Clifford coordinates the original covered compact
subgroup is the product of the two definite spin groups. -/
theorem exists_typeDOriginalCoveredCompactProduct (hn : 2 ≤ n)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut Gℝ) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (e : Gℝ ≃ₜ* spinGroup Q) (he : ∀ g, g ∈ cartanFixedSubgroup θ ↔ e g ∈ κ)
    {U : Type*} [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [T2Space U] [ConnectedSpace U]
    (C : AlgebraicDoubleCover Gℝ U) (hp : IsCoveringMap (C.proj : U → Gℝ)) :
    let K := cartanFixedSubgroup θ
    let F := typeDOriginalSpinVectorHom G e
    ∃ (SPos : AlgebraicDoubleCover SO L) (SNeg : AlgebraicDoubleCover SO R₋)
      (v : (L × R₋) ≃ₜ* C.preimage K),
      IsCoveringMap (SPos.proj : L → SO) ∧ IsCoveringMap (SNeg.proj : R₋ → SO) ∧
      (SPos.z : CliffordAlgebra Q₊) = -1 ∧ (SNeg.z : CliffordAlgebra Q₋) = -1 ∧
      (∀ g, (SPos.proj g).val = LinearMap.toMatrixAlgEquiv'
        (spinVectorAction Q₊ g : Module.End ℝ (J → ℝ))) ∧
      (∀ g, (SNeg.proj g).val = LinearMap.toMatrixAlgEquiv'
        (spinVectorAction Q₋ g : Module.End ℝ (J → ℝ))) ∧
      v (SPos.z, SNeg.z) = (preimageCover C K).z ∧
      ∀ g, (F (C.proj (v g).val) : M) = orthogonalProductBlockMatrix
        ((SPos.proj.prodMap SNeg.proj) g) := by
  intro K F
  letI : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
  letI : GeometricallyConnected (G.X.left ↘ Spec R) := ‹GeometricallyConnected G.X.hom›
  letI : IsTopologicalGroup L := isTopologicalGroup_spinGroup Q₊
  letI : IsTopologicalGroup R₋ := isTopologicalGroup_spinGroup Q₋
  letI : IsTopologicalGroup (spinGroup Q) := isTopologicalGroup_spinGroup Q
  letI : T2Space (spinGroup Q) := e.toHomeomorph.t2Space
  have hd : 1 < Fintype.card J := by rw [Fintype.card_fin]; omega
  letI : PathConnectedSpace L := pathConnectedSpace_definite_spinGroup 1 (Or.inl rfl) hd
  letI : PathConnectedSpace R₋ := pathConnectedSpace_definite_spinGroup (-1) (Or.inr rfl) hd
  obtain ⟨SPos, hPos, hzPos, hpPos, hcompPos, hT₂Pos, hpathPos⟩ := exists_definiteSpin_actualCover 1 (Or.inl rfl) hd
  obtain ⟨SNeg, hNeg, hzNeg, hpNeg, hcompNeg, hT₂Neg, hpathNeg⟩ := exists_definiteSpin_actualCover (-1) (Or.inr rfl) hd
  letI := hcompPos
  letI := hcompNeg
  letI := hT₂Pos
  letI := hT₂Neg
  letI := hpathPos
  letI := hpathNeg
  let C' := doubleCoverOfBaseEquiv C e.toMulEquiv
  have hC' : IsTopologicalDoubleCover C' := hp.homeomorph_comp e.toHomeomorph
  have hpre : C'.preimage κ = C.preimage K := by
    ext y
    exact (he (C.proj y)).symm
  letI : ConnectedSpace (C.preimage K) :=
    connectedSpace_preimage_cartanFixedSubgroup_of_compact_realForm G ϑ hϑ θ hθ hc C hp
  letI : ConnectedSpace (C'.preimage κ) := hpre.symm ▸ inferInstance
  obtain ⟨v, hz, hSpin, hproj⟩ := exists_splitEvenSpin_coveredCompactProduct hn C' hC'
    SPos SNeg hPos hNeg (ContinuousMulEquiv.refl L) (ContinuousMulEquiv.refl R₋) hzPos hzNeg hpPos hpNeg
  let j : C'.preimage κ ≃ₜ* C.preimage K := by
    refine ⟨MulEquiv.subgroupCongr hpre, ?_, ?_⟩
    · exact continuous_induced_rng.mpr continuous_subtype_val
    · exact continuous_induced_rng.mpr continuous_subtype_val
  have hj (y : C'.preimage κ) : (j y).val = y.val := rfl
  refine ⟨SPos, SNeg, v.trans j, hPos, hNeg, hzPos, hzNeg, hpPos, hpNeg, ?_, fun g ↦ ?_⟩
  · apply Subtype.ext
    rw [ContinuousMulEquiv.trans_apply, hj, hz]
    rfl
  · change (F (C.proj (j (v g)).val) : M) = _
    rw [hj]
    obtain ⟨x,y⟩ := g
    have h := hSpin x y
    change e (C.proj (v (x,y)).val) = splitEvenSpinCompactProductHom (x,y) at h
    change LinearMap.toMatrixAlgEquiv'
      (spinVectorAction Q (e (C.proj (v (x,y)).val)) : Module.End ℝ (J ⊕ J → ℝ)) = _
    rw [h]
    have hblock : LinearMap.toMatrixAlgEquiv'
        (spinVectorAction Q (splitEvenSpinCompactProductHom (x,y)) :
          Module.End ℝ (J ⊕ J → ℝ)) = Matrix.fromBlocks
        (LinearMap.toMatrixAlgEquiv' (spinVectorAction Q₊ x : Module.End ℝ (J → ℝ))) 0 0
        (LinearMap.toMatrixAlgEquiv' (spinVectorAction Q₋ y : Module.End ℝ (J → ℝ))) :=
      splitEvenSpinMatrixAction_product x y
    rw [hblock]
    change Matrix.fromBlocks _ 0 0 _ = Matrix.fromBlocks (SPos.proj x).val 0 0 (SNeg.proj y).val
    exact congrArg₂ (fun A₁ A₂ : Matrix J J ℝ ↦ Matrix.fromBlocks A₁ 0 0 A₂)
      (hpPos x).symm (hpNeg y).symm

end Cover

end Langlands.RealCoveringGroups
