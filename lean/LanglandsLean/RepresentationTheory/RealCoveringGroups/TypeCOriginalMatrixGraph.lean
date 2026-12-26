import LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixGroupLieDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticCenter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalMatrixGraph
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactComparisonCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCOriginalCartan

/-! # The finite symplectic graph of the original real identity component -/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open Matrix LieGroups
open scoped ContDiff Manifold Matrix.Norms.Operator

attribute [local instance] LieRing.ofAssociativeRing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "M" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ
local notation "𝔰𝔭" => LieAlgebra.Symplectic.sp ι ℝ

/-- A symplectic matrix centralizing the symplectic Lie algebra is the
identity or its negative.

Blueprint: unitary_shimura.symplectic_matrix_cartan
-/
theorem eq_one_or_neg_one_of_commutes_symplecticLie (i₀ : ι)
    (g : symplecticGroup ι ℝ) (h : ∀ X : M, X ∈ 𝔰𝔭 → Commute g.val X) :
    g.val = 1 ∨ g.val = -1 := by
  apply eq_one_or_neg_one_of_commutes_symplectic_unipotent_blocks i₀ g
  · intro S hS
    have hm : fromBlocks 0 S 0 0 ∈ 𝔰𝔭 :=
      (fromBlocks_mem_symplecticLie_iff 0 S 0 0).mpr (by simp [hS])
    have hU : (fromBlocks 1 S 0 1 : M) = 1 + fromBlocks 0 S 0 0 := by
      rw [← fromBlocks_one, fromBlocks_add]
      simp
    rw [hU]
    exact (Commute.one_right _).add_right (h _ hm)
  · have hm : fromBlocks 0 0 (1 : Matrix ι ι ℝ) 0 ∈ 𝔰𝔭 :=
      (fromBlocks_mem_symplecticLie_iff 0 0 1 0).mpr (by simp)
    have hL : (fromBlocks 1 0 1 1 : M) = 1 + fromBlocks 0 0 1 0 := by
      rw [← fromBlocks_one, fromBlocks_add]
      simp
    rw [hL]
    exact (Commute.one_right _).add_right (h _ hm)

set_option backward.isDefEq.respectTransparency false in
/-- A symplectic matrix whose adjoint action commutes with transpose
on the symplectic Lie algebra preserves the Euclidean form.

Blueprint: unitary_shimura.symplectic_matrix_cartan
-/
theorem symplecticMatrix_transpose_mul_eq_one_of_conjugation_transpose
    (i₀ : ι) (U : Mˣ) (hU : (U : M) ∈ symplecticGroup ι ℝ)
    (h : ∀ X : M, X ∈ 𝔰𝔭 →
      ((U : M) * X * (↑(U⁻¹) : M))ᵀ = (U : M) * Xᵀ * (↑(U⁻¹) : M)) :
    (U : M)ᵀ * (U : M) = 1 := by
  let T : M := (U : M)ᵀ * (U : M)
  have ht : T ∈ symplecticGroup ι ℝ := mul_mem (SymplecticGroup.transpose_mem hU) hU
  have hts : Tᵀ = T := by simp [T, transpose_mul]
  have hcomm (X : M) (hX : X ∈ 𝔰𝔭) : Commute T X := by
    have hx := h X hX
    rw [transpose_mul, transpose_mul] at hx
    have hc : T * Xᵀ = Xᵀ * T := by
      calc
        T * Xᵀ = (U : M)ᵀ * ((U : M) * Xᵀ * (↑(U⁻¹) : M)) * (U : M) := by
          simp only [T, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
        _ = (U : M)ᵀ * ((↑(U⁻¹) : M)ᵀ * (Xᵀ * (U : M)ᵀ)) * (U : M) := by rw [← hx]
        _ = Xᵀ * T := by
          rw [← Matrix.mul_assoc (U : M)ᵀ (↑(U⁻¹) : M)ᵀ, ← Matrix.transpose_mul,
            Units.inv_mul, transpose_one, Matrix.one_mul, Matrix.mul_assoc]
    have hc' := congrArg Matrix.transpose hc
    change T * X = X * T
    simpa only [transpose_mul, transpose_transpose, hts] using hc'.symm
  rcases eq_one_or_neg_one_of_commutes_symplecticLie i₀ ⟨T, ht⟩ hcomm with h₁ | h₁
  · exact h₁
  · have hpos : 0 ≤ T (.inl i₀) (.inl i₀) := by
      simp only [T, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_nonneg fun x _ ↦ mul_self_nonneg ((U : M) x (.inl i₀))
    change T = -1 at h₁
    rw [h₁, Matrix.neg_apply, Matrix.one_apply_eq] at hpos
    norm_num at hpos

section Projection

variable {E H G E' H' G' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [Group G'] [TopologicalSpace G']
  [ChartedSpace H' G'] [LieGroup J ∞ G']

local notation "Iₘ" => 𝓘(ℝ, M)

local instance (priority := 2000) symplecticCompactImageMatrixTopology : TopologicalSpace M :=
  let n : NormedAddCommGroup M := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

local instance symplecticCompactImageMatrixComplete : CompleteSpace M := FiniteDimensional.complete ℝ M


set_option backward.isDefEq.respectTransparency false in
/-- Under the compatible Lie isomorphism, conjugation by the matrix
projection is the adjoint action of the original projection.

Blueprint: unitary_shimura.symplectic_matrix_cartan
-/
theorem symplecticMatrixHom_conjugation_eq_adjoint
    (p : G →* G') (hp : ContMDiff I J ∞ p)
    (hsurj : Function.Surjective (homLieDifferential (I := I) (J := J) p))
    (f : G →* Mˣ) (hf : ContMDiff I Iₘ ∞ f)
    (d : GroupLieAlgebra J G' ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (hD : ∀ X, matrixGroupLieDifferential f hf X = (d (homLieDifferential (I := I) (J := J) p X) : M))
    (g : G) (Y : GroupLieAlgebra J G') :
    (f g : M) * (d Y : M) * (↑((f g)⁻¹) : M) = (d (lieAdjoint (I := J) (p g) Y) : M) := by
  obtain ⟨Z, hZ⟩ := hsurj Y
  have h := hD (lieAdjoint (I := I) g Z)
  change unitsLieAlgebraEquiv (homLieDifferential (I := I) (J := Iₘ) f (lieAdjoint (I := I) g Z)) = _ at h
  rw [homLieDifferential_adjoint f hf, unitsLieAlgebraEquiv_lieAdjoint,
    homLieDifferential_adjoint p hp, hZ] at h
  change (f g : M) * matrixGroupLieDifferential f hf Z * (↑((f g)⁻¹) : M) = _ at h
  rwa [hD Z, hZ] at h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- A symplectic matrix projection with the indicated compatible
differential preserves the Euclidean form above the fixed subgroup
of the target involution.

Blueprint: unitary_shimura.symplectic_matrix_cartan
-/
theorem symplecticMatrixHom_orthogonal_of_fixed_projection (i₀ : ι)
    (p : G →* G') (hp : ContMDiff I J ∞ p)
    (hsurj : Function.Surjective (homLieDifferential (I := I) (J := J) p))
    (f : G →* Mˣ) (hf : ContMDiff I Iₘ ∞ f)
    (d : GroupLieAlgebra J G' ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (hD : ∀ X, matrixGroupLieDifferential f hf X = (d (homLieDifferential (I := I) (J := J) p X) : M))
    (θ : MulAut G') (hs : ContMDiff J J ∞ θ) (hi : ContMDiff J J ∞ θ.symm)
    (hθd : ∀ X, (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ)
    (g : G) (hform : (f g : M) ∈ symplecticGroup ι ℝ) (hfix : θ (p g) = p g) :
    (f g : M)ᵀ * (f g : M) = 1 := by
  have hadj := symplecticMatrixHom_conjugation_eq_adjoint p hp hsurj f hf d hD g
  have hcomm (Y : GroupLieAlgebra J G') :
      mulAutDifferential θ hs hi (lieAdjoint (I := J) (p g) Y) =
        lieAdjoint (I := J) (p g) (mulAutDifferential θ hs hi Y) := by
    change homLieDifferential (I := J) (J := J) θ.toMonoidHom (lieAdjoint (I := J) (p g) Y) = _
    rw [homLieDifferential_adjoint θ.toMonoidHom hs]
    change lieAdjoint (I := J) (θ (p g)) (mulAutDifferential θ hs hi Y) = _
    rw [hfix]
  apply symplecticMatrix_transpose_mul_eq_one_of_conjugation_transpose i₀ (f g) hform
  intro X hX
  let Y := d.symm ⟨X, hX⟩
  have hY : (d Y : M) = X := congrArg Subtype.val (d.apply_symm_apply ⟨X, hX⟩)
  have h := congrArg (fun Z : GroupLieAlgebra J G' ↦ (d Z : M)) (hcomm Y)
  change (d (mulAutDifferential θ hs hi (lieAdjoint (I := J) (p g) Y)) : M) =
    (d (lieAdjoint (I := J) (p g) (mulAutDifferential θ hs hi Y)) : M) at h
  rw [hθd, ← hadj Y, ← hadj (mulAutDifferential θ hs hi Y), hθd, hY] at h
  simpa only [Matrix.mul_neg, Matrix.neg_mul, neg_inj] using h

end Projection

end

section

open Matrix LieGroups LieAlgebra
open scoped ContDiff Manifold Matrix.Norms.Operator

attribute [local instance] LieRing.ofAssociativeRing

variable {E H G ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [T2Space G] [ConnectedSpace G] [Fintype ι] [DecidableEq ι]

local notation "M" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ
local notation "𝔰𝔭" => skewAdjointMatricesLieSubalgebra (Matrix.J ι ℝ)
local notation "Iₘ" => 𝓘(ℝ, M)

local instance (priority := 2000) symplecticGraphMatrixTopology : TopologicalSpace M :=
  let n : NormedAddCommGroup M := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

local instance symplecticGraphMatrixComplete : CompleteSpace M := FiniteDimensional.complete ℝ M

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- The symplectic matrix graph integrates the given Lie equivalence on a
finite central cover. Its matrix projection takes the source kernel into
the two scalar matrices and realizes the prescribed Lie differential and
exponential formula.

Blueprint: unitary_shimura.symplectic_matrix_cartan
-/
theorem exists_symplecticMatrixGraph_of_lieEquiv (i₀ : ι)
    (d : GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ 𝔰𝔭) :
    let φ := unitsLieAlgebraEquiv.symm.toLieHom.comp ((𝔰𝔭).incl.comp d.toLieHom)
    ∃ A : LieHomomorphismGraphIntegration φ,
      let Iₐ := 𝓘(ℝ, lieSubalgebraModelSubmodule (lieHomomorphismGraph φ))
      let p := A.sourceHom
      let f := A.targetHom
      let dp := homLieDifferential (I := Iₐ) (J := I) p
      IsCoveringMap p ∧ p.ker ≤ Subgroup.center A.Carrier ∧ Finite p.ker ∧
        (∀ k : p.ker, (f k.val : M) = 1 ∨ (f k.val : M) = -1) ∧
        ∃ F : A.Carrier →* Matrix.symplecticGroup ι ℝ,
          (∀ x, (F x : M) = (f x : M)) ∧
          (∀ X, matrixGroupLieDifferential f A.contMDiff_targetHom X = (d (dp X) : M)) ∧
          ∀ X, (F (lieGroupExp (I := Iₐ) X) : M) = NormedSpace.exp (d (dp X) : M) := by
  classical
  intro φ
  obtain ⟨A, hp, hform, hd⟩ := exists_orthogonalMatrixGraph_of_lieEquiv
    (Matrix.J ι ℝ) (Matrix.isUnit_det_J ι ℝ).ne_zero d
  let Iₐ := 𝓘(ℝ, lieSubalgebraModelSubmodule (lieHomomorphismGraph φ))
  let : IsTopologicalGroup A.Carrier := topologicalGroup_of_lieGroup Iₐ ∞
  let p := A.sourceHom
  let f := A.targetHom
  let dp := homLieDifferential (I := Iₐ) (J := I) p
  let F : A.Carrier →* Matrix.symplecticGroup ι ℝ :=
    { toFun := fun x ↦ ⟨f x, SymplecticGroup.mem_iff'.mpr (hform x).1⟩
      map_one' := Subtype.ext (by simp)
      map_mul' x y := Subtype.ext (by simp) }
  have hcomm (k : p.ker) (X : M) (hX : X ∈ 𝔰𝔭) : Commute (f k.val : M) X := by
    obtain ⟨Y, hY⟩ := A.sourceDifferential_bijective.surjective (d.symm ⟨X, hX⟩)
    have hk : p k.val = 1 := k.property
    have hAdj : lieAdjoint (I := Iₐ) k.val Y = Y := by
      apply A.sourceDifferential_bijective.injective
      change homLieDifferential (I := Iₐ) (J := I) p (lieAdjoint (I := Iₐ) k.val Y) =
        homLieDifferential (I := Iₐ) (J := I) p Y
      rw [homLieDifferential_adjoint p A.contMDiff_sourceHom, hk, lieAdjoint_one]
      rfl
    have hY' : matrixGroupLieDifferential f A.contMDiff_targetHom Y = X := by
      rw [hd, hY, d.apply_symm_apply]
    have he : matrixGroupLieDifferential f A.contMDiff_targetHom
        (lieAdjoint (I := Iₐ) k.val Y) = X := by rw [hAdj, hY']
    change unitsLieAlgebraEquiv
      (homLieDifferential (I := Iₐ) (J := Iₘ) f (lieAdjoint (I := Iₐ) k.val Y)) = X at he
    rw [homLieDifferential_adjoint f A.contMDiff_targetHom, unitsLieAlgebraEquiv_lieAdjoint] at he
    change (f k.val : M) * matrixGroupLieDifferential f A.contMDiff_targetHom Y *
      (↑((f k.val)⁻¹) : M) = X at he
    rw [hY'] at he
    have h := congrArg (fun T : M ↦ T * (f k.val : M)) he
    rw [Matrix.mul_assoc ((f k.val : M) * X), Units.inv_mul, Matrix.mul_one] at h
    exact h
  have hscalar (k : p.ker) : (f k.val : M) = 1 ∨ (f k.val : M) = -1 :=
    eq_one_or_neg_one_of_commutes_symplecticLie i₀ (F k.val) (hcomm k)
  let v : p.ker → {m : M // m ∈ ({1, -1} : Finset M)} :=
    fun k ↦ ⟨f k.val, by simpa only [Finset.mem_insert, Finset.mem_singleton] using hscalar k⟩
  have hvi : Function.Injective v := by
    intro x y h
    apply Subtype.ext
    apply A.presentation.injective
    exact Prod.ext (x.property.trans y.property.symm) (Units.ext (congrArg Subtype.val h))
  refine ⟨A, hp, ker_le_center_of_isCoveringMap p hp, Finite.of_injective v hvi,
    hscalar, F, fun _ ↦ rfl, hd, ?_⟩
  intro X
  change (f (lieGroupExp (I := Iₐ) X) : M) = _
  rw [lieGroupExp_naturality f A.contMDiff_targetHom, units_val_lieGroupExp]
  exact congrArg NormedSpace.exp (hd X)

end

open _root_.AlgebraicGeometry CategoryTheory Scheme LieAlgebra LieModule Matrix LieGroups
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

open scoped RealGroupPoints
attribute [local instance] originalCompactComponentsAlgClosure LieRing.ofAssociativeRing openSubgroupChartedSpace openSubgroupLieGroup

local notation "R" => CommRingCat.of ℝ
local notation "Sℝ" => specOver ℝ ℝ
local notation "E" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Iₐ" G:arg => 𝓘(ℝ, E G)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom]

local notation "𝔤" => GroupLieAlgebra (Iₐ G) (Sℝ ⟶ G.X)

attribute [local instance] RealGroupPoints.topologicalGroup

local instance (priority := 2000) typeCOriginalGraphMatrixTopology
    (J : Type) [Fintype J] : TopologicalSpace (Matrix J J ℝ) :=
  let n : NormedAddCommGroup (Matrix J J ℝ) := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4100000 in
/-- For the original split group of positive symplectic rank, the
simultaneous Cartan comparison is realized by a matrix homomorphism
on a finite central graph cover of its real identity component.
Each original one-parameter subgroup has the corresponding matrix
exponential on the graph.

Blueprint: unitary_shimura.symplectic_matrix_cartan
-/
theorem exists_typeCSymplecticGraph_on_originalIdentityComponent
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (Sℝ ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hs : ContMDiff (Iₐ G) (Iₐ G) ∞ θ) (hi : ContMDiff (Iₐ G) (Iₐ G) ∞ θ.symm)
    {r : ℕ} (hr : 0 < r) (e₀ : LieAlgebra.Symplectic.sp (Fin r) ℝ ≃ₗ⁅ℝ⁆ 𝔤)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : 𝔤) = -(X : 𝔤))
    (hab : ∀ X Y : a, ⁅(X : 𝔤), (Y : 𝔤)⁆ = 0) :
    let J := Fin r
    let M := Matrix (J ⊕ J) (J ⊕ J) ℝ
    let L := skewAdjointMatricesLieSubalgebra (Matrix.J J ℝ)
    let C := Subgroup.connectedComponentOfOne (Sℝ ⟶ G.X)
    let : LocallyConnectedSpace (Sℝ ⟶ G.X) := ChartedSpace.locallyConnectedSpace (E G) _
    let : Fact (IsOpen (C : Set (Sℝ ⟶ G.X))) := ⟨isOpen_connectedComponent⟩
    let di := homLieDifferential (I := Iₐ G) (J := Iₐ G) C.subtype
    ∃ (d : 𝔤 ≃ₗ⁅ℝ⁆ L) (e : GroupLieAlgebra (Iₐ G) C ≃ₗ⁅ℝ⁆ L),
      (∀ X, e X = d (di X)) ∧
      (∀ X, (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ) ∧
      (∀ X : 𝔤, X ∈ a ↔ (d X : M).IsDiag) ∧
      let φ := unitsLieAlgebraEquiv.symm.toLieHom.comp (L.incl.comp e.toLieHom)
      ∃ A : LieHomomorphismGraphIntegration φ,
        let Iₑ := 𝓘(ℝ, lieSubalgebraModelSubmodule (lieHomomorphismGraph φ))
        let p := A.sourceHom
        let f := A.targetHom
        let dp := homLieDifferential (I := Iₑ) (J := Iₐ G) p
        IsCoveringMap p ∧ p.ker ≤ Subgroup.center A.Carrier ∧ Finite p.ker ∧
        (∀ k : p.ker, (f k.val : M) = 1 ∨ (f k.val : M) = -1) ∧
        ∃ F : A.Carrier →* Matrix.symplecticGroup J ℝ,
          (∀ x, (F x : M) = (f x : M)) ∧
          (∀ X, matrixGroupLieDifferential f A.contMDiff_targetHom X = (d (di (dp X)) : M)) ∧
          ∀ X : 𝔤, ∃ Y : GroupLieAlgebra Iₑ A.Carrier,
            di (dp Y) = X ∧ ∀ t : ℝ,
              (p (lieGroupExp (I := Iₑ) (t • Y))).val = lieGroupExp (I := Iₐ G) (t • X) ∧
              (F (lieGroupExp (I := Iₑ) (t • Y)) : M) = NormedSpace.exp (t • (d X : M)) := by
  intro J M L C _ _ di
  let : ConnectedSpace C := by
    change ConnectedSpace (connectedComponent (1 : Sℝ ⟶ G.X))
    exact isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let O : TopologicalSpace.Opens (Sℝ ⟶ G.X) := ⟨(C : Set _), isOpen_connectedComponent⟩
  have hC : IsLocalDiffeomorph (Iₐ G) (Iₐ G) ∞ (C.subtype : C → (Sℝ ⟶ G.X)) :=
    TauCeti.isLocalDiffeomorph_subtype_val (U := O)
  let i := LieGroups.homLieHom C.subtype hC.contMDiff
  have hib : Function.Bijective i := (hC.mfderivToContinuousLinearEquiv (by simp) 1).bijective
  let eᵢ := LieEquiv.ofBijective i hib
  obtain ⟨d, hθd, hdiag⟩ := exists_typeCLieEquiv_matching_originalCartan G ϑ hϑ θ hθ hc hs hi e₀ a ha hab
  let e := eᵢ.trans d
  refine ⟨d, e, fun _ ↦ rfl, hθd, hdiag, ?_⟩
  obtain ⟨A, hp, hker, hfin, hsign, F, hF, hD, hExp⟩ :=
    exists_symplecticMatrixGraph_of_lieEquiv (⟨0, hr⟩ : J) e
  let φ := unitsLieAlgebraEquiv.symm.toLieHom.comp (L.incl.comp e.toLieHom)
  let Iₑ := 𝓘(ℝ, lieSubalgebraModelSubmodule (lieHomomorphismGraph φ))
  let dp := homLieDifferential (I := Iₑ) (J := Iₐ G) A.sourceHom
  refine ⟨A, hp, hker, hfin, hsign, F, hF, hD, ?_⟩
  intro X
  obtain ⟨Y, hY⟩ := A.sourceDifferential_bijective.surjective (eᵢ.symm X)
  have hdY : di (dp Y) = X := by
    change eᵢ (homLieDifferential (I := Iₑ) (J := Iₐ G) A.sourceHom Y) = X
    rw [hY, eᵢ.apply_symm_apply]
  refine ⟨Y, hdY, fun t ↦ ⟨?_, ?_⟩⟩
  · change C.subtype (A.sourceHom (lieGroupExp (I := Iₑ) (t • Y))) = _
    rw [lieGroupExp_naturality A.sourceHom A.contMDiff_sourceHom,
      lieGroupExp_naturality C.subtype hC.contMDiff, map_smul, map_smul]
    exact congrArg (fun V : 𝔤 ↦ lieGroupExp (I := Iₐ G) (t • V)) hdY
  · rw [hExp]
    change NormedSpace.exp ((d (di (dp (t • Y))) : L) : M) = _
    rw [map_smul, map_smul, hdY, map_smul]
    rfl

end Langlands.RealCoveringGroups
