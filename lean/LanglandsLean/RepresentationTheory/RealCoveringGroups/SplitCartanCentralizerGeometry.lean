import LanglandsLean.RepresentationTheory.RealCoveringGroups.OppositeSpecializationDominance
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DiagonalSpecializationLieAlgebra
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DiagonalCartanCentralizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanExponentialCentralizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringCentralizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExponentialSubgroupDifferentialImage

/-!
# Connected centralizers and regular elements of the original split Cartan

Opposite multiplication is dominant for the diagonal weights of the
original Cartan element. The resulting geometric connectedness of its
exponential centralizer and its actual differential identify the regular
centralizer with the original split torus. No Killing form is required.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite TauCeti
open LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj MonoidalCategory ContDiff Manifold Matrix.Norms.Operator
open CategoryTheory.CartesianMonoidalCategory

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] kernelOver kernelGrpObj kernelTopology kernelSmooth kernelCharts
  kernelLieGroup kernelT2 kernelMinSmoothness kernelFiniteDimensional

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local notation "Tangent" Q:arg => GroupLieAlgebra (Chart Q) (pt ⟶ Grp.X Q)

private abbrev cartanRealMap {A G : Grp (Over S)} (f : A ⟶ G) :
    (pt ⟶ A.X) →* (pt ⟶ G.X) := ((yonedaGrp.map f).app (op pt)).hom

set_option backward.isDefEq.respectTransparency false in
private theorem exists_diagonal_tangent_lieHom
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n) [IsClosedImmersion f.hom.hom.left]
    (H : Tangent G) (w : Fin n → ℝ)
    (hmat : ∀ t : ℝ, (generalLinearRealPointHom G.X.left n f
      (show pt ⟶ G.X from lieGroupExp (I := Chart G) (t • H)) :
        Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ Real.exp (t * w i))) :
    ∃ D : Tangent G →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℝ,
      Function.Injective D ∧ D H = Matrix.diagonal w := by
  let M := Matrix (Fin n) (Fin n) ℝ
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let ρ : (pt ⟶ G.X) →* Mˣ := generalLinearRealPointHom G.X.left n f
  have hρ : ContMDiff (Chart G) 𝓘(ℝ, M) ∞ ρ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ
      (continuous_generalLinearRealPointHom G.X.left n f)
  let D := (LieGroups.unitsLieAlgebraEquiv (A := M)).toLieHom.comp (LieGroups.homLieHom ρ hρ)
  have hexp (t : ℝ) : (ρ (lieGroupExp (I := Chart G) (t • H)) : M) =
      NormedSpace.exp (t • D H) := by
    rw [lieGroupExp_naturality ρ hρ, units_val_lieGroupExp, map_smul, map_smul]
    rfl
  have hdiag : D H = Matrix.diagonal (fun i ↦ D H i i) := by
    apply matrix_eq_diagonal_of_exp_smul
    intro t
    exact ⟨_, (hexp t).symm.trans (hmat t)⟩
  have hw (i : Fin n) : D H i i = w i := by
    apply Real.exp_injective
    have hd := (hexp 1).symm.trans (hmat 1)
    rw [one_smul, hdiag, Matrix.exp_diagonal, Pi.exp_def] at hd
    have hi := congrArg (fun A : M ↦ A i i) hd
    simpa only [Matrix.diagonal_apply_eq, one_mul, Real.exp_eq_exp_ℝ] using hi
  have hρi : Function.Injective ρ := injective_generalLinearRealPointHom G.X.left n f
  let : Finite ρ.ker := by
    rw [ρ.ker_eq_bot_iff.mpr hρi]
    infer_instance
  exact ⟨D, (LieGroups.unitsLieAlgebraEquiv (A := M)).injective.comp
    (injective_mfderiv_of_finite_ker ρ hρ), hdiag.trans (congrArg Matrix.diagonal (funext hw))⟩

private theorem sup_negative_ker_positive_eq_top_of_diagonal
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (H : a) {n : ℕ} (D : L →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℝ)
    (hD : Function.Injective D) (w : Fin n → ℝ) (hH : D (H : L) = Matrix.diagonal w) :
    (⨆ α : {α : a.root // 0 < α.1 (-H)},
      (rootSpace a (α.1.1 : a → ℝ)).toSubmodule) ⊔
      ((⨆ α : {α : a.root // 0 < α.1 H},
        (rootSpace a (α.1.1 : a → ℝ)).toSubmodule) ⊔
        (toEnd ℝ L L (H : L)).ker) = ⊤ := by
  apply top_unique
  rw [← LieSubmodule.top_toSubmodule (L := a), ← iSup_genWeightSpace_eq_top' ℝ a L,
    LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun χ x hx ↦ ?_
  change x ∈ rootSpace a χ at hx
  by_cases hzero : χ H = 0
  · have hk : x ∈ (toEnd ℝ L L (H : L)).ker := by
      change ⁅(H : L), x⁆ = 0
      rw [lie_eq_smul_of_mem_rootSpace_of_diagonal a H D hD w hH χ hx, hzero, zero_smul]
    exact Submodule.mem_sup.mpr ⟨0, zero_mem _, x,
      Submodule.mem_sup.mpr ⟨0, zero_mem _, x, hk, zero_add x⟩, zero_add x⟩
  · have hχ : χ.IsNonZero := fun hz ↦ hzero (congrFun hz H)
    let α : a.root := ⟨χ, by simpa [LieSubalgebra.root] using hχ⟩
    rcases lt_or_gt_of_ne hzero with hneg | hpos
    · have hp : 0 < α.1 (-H) := by
        change 0 < (α.1 : a →ₗ[ℝ] ℝ) (-H)
        rw [map_neg]
        exact neg_pos.mpr hneg
      exact le_sup_of_le_left (le_iSup
        (fun β : {β : a.root // 0 < β.1 (-H)} ↦
          (rootSpace a (β.1.1 : a → ℝ)).toSubmodule) ⟨α, hp⟩) hx
    · exact le_sup_of_le_right (le_sup_of_le_left (le_iSup
        (fun β : {β : a.root // 0 < β.1 H} ↦
          (rootSpace a (β.1.1 : a → ℝ)).toSubmodule) ⟨α, hpos⟩)) hx

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- Opposite specialization multiplication for the diagonal weights of
an original split Cartan element is dominant after every field extension.
The ambient Killing form may be degenerate.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem isDominant_scalarExtension_oppositeSpecializationProduct_of_diagonal
    (k : Type) [Field k] [Algebra ℝ k]
    {A G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom] [IsAffine A.X.left] [Smooth A.X.hom]
    (j : A ⟶ G) (hA : IsSplitTorus ℝ A)
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)]
    (ha : (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
      (cartanRealMap j)).toLinearMap.range = a.toSubmodule) (H : a)
    {n : ℕ} (ρ : G ⟶ GeneralLinear.groupScheme ℝ n) [IsClosedImmersion ρ.hom.hom.left]
    (m : Fin n → ℤ) (w : Fin n → ℝ) (hm : ∀ i k, m i < m k ↔ w i < w k)
    (hmat : ∀ t : ℝ, (generalLinearRealPointHom G.X.left n ρ
      (show pt ⟶ G.X from lieGroupExp (I := Chart G) (t • (H : Tangent G))) :
        Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ Real.exp (t * w i)))
    (P Q : Subobject G) (hP : IsClosedSubgroupScheme G P) (hQ : IsClosedSubgroupScheme G Q)
    (hPpts : ∀ (B : Type) [CommRing B] [Algebra ℝ B],
      subgroupSchemePoints G P (specOver ℝ B) = cocharacterFiltrationAlgebraPoints ρ m B)
    (hQpts : ∀ (B : Type) [CommRing B] [Algebra ℝ B],
      subgroupSchemePoints G Q (specOver ℝ B) = cocharacterFiltrationAlgebraPoints ρ (-m) B)
    (r : (P : Grp (Over S)) ⟶ (P : Grp (Over S)))
    (r' : (Q : Grp (Over S)) ⟶ (Q : Grp (Over S)))
    (hr : ∀ (B : Type) [CommRing B] [Algebra ℝ B]
      (x : specOver ℝ B ⟶ (P : Grp (Over S)).X) (i l : Fin n),
      (generalLinearPointHom G.X.left n B ρ (x ≫ (r ≫ P.arrow).hom.hom)) i l =
        if m i = m l then (generalLinearPointHom G.X.left n B ρ
          (x ≫ P.arrow.hom.hom)) i l else 0)
    (hr' : ∀ (B : Type) [CommRing B] [Algebra ℝ B]
      (x : specOver ℝ B ⟶ (Q : Grp (Over S)).X) (i l : Fin n),
      (generalLinearPointHom G.X.left n B ρ (x ≫ (r' ≫ Q.arrow).hom.hom)) i l =
        if (-m) i = (-m) l then (generalLinearPointHom G.X.left n B ρ
          (x ≫ Q.arrow.hom.hom)) i l else 0) :
    let L := algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) (H : Tangent G))
    ∀ (s : (L : Grp (Over S)) ⟶ (P : Grp (Over S)))
      (p : (P : Grp (Over S)) ⟶ (L : Grp (Over S))),
      s ≫ P.arrow = L.arrow → p ≫ s = r → s ≫ p = 𝟙 (L : Grp (Over S)) →
      let K := (P : Grp (Over S))
      let U := equalizerSubobject r' (0 : (Q : Grp (Over S)) ⟶ (Q : Grp (Over S)))
      let N := (U : Grp (Over S))
      let f : N.X ⊗ K.X ⟶ G.X :=
        (fst N.X K.X ≫ (U.arrow ≫ Q.arrow).hom.hom) * (snd N.X K.X ≫ P.arrow.hom.hom)
      IsDominant (((Over.pullback (Spec.map
        (CommRingCat.ofHom (algebraMap ℝ k)))).map f).left) := by
  intro L s p hsi hps hsp K U N f
  let V := equalizerSubobject r (0 : K ⟶ K)
  let W := (V : Grp (Over S))
  let M := (L : Grp (Over S))
  have hH : (H : Tangent G) ∈
      (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
        (cartanRealMap j)).toLinearMap.range := by
    rw [ha]
    exact H.property
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsClosedImmersion Q.arrow.hom.hom.left := hQ
  let : IsClosedImmersion L.arrow.hom.hom.left :=
    isClosedSubgroupScheme_algebraicRealPointCentralizer G _
  let : IsClosedImmersion V.arrow.hom.hom.left :=
    (cocharacterFiltrationScheme_specializationKernel ρ m P hP hPpts r hr).1
  let : IsClosedImmersion U.arrow.hom.hom.left :=
    (cocharacterFiltrationScheme_specializationKernel ρ (-m) Q hQ hQpts r' hr').1
  let : IsAffine K.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : IsAffine M.X.left := isAffine_of_isAffineHom L.arrow.hom.hom.left
  let : IsAffine W.X.left := isAffine_of_isAffineHom V.arrow.hom.hom.left
  let : IsAffine (Q : Grp (Over S)).X.left := isAffine_of_isAffineHom Q.arrow.hom.hom.left
  let : IsAffine N.X.left := isAffine_of_isAffineHom U.arrow.hom.hom.left
  let : Smooth M.X.hom := algebraicRealPointCentralizer_exp_smooth_of_splitTorus j hA _ hH
  let : Smooth K.X.hom :=
    cocharacterFiltration_smooth_of_exponentialCentralizerSplitting j hA _ hH
      ρ m P hP hPpts r hr s p hps hsp
  let : Smooth W.X.hom := specializationKernel_smooth ρ m P hP hPpts r hr
  let : Smooth N.X.hom := specializationKernel_smooth ρ (-m) Q hQ hQpts r' hr'
  have hV := specializationKernel_realDifferential_range_eq_positiveRootSpaces_of_diagonal
    a H ρ m w hm hmat P hP hPpts r hr V rfl
  have hL := algebraicCentralizer_exp_realDifferential_range_eq_ker_toEnd j hA
    (H : Tangent G) hH L rfl
  have hp := specialization_realDifferential_range_eq_sup P.arrow p s hsp V (by rw [hps])
  rw [hsi, hV, hL] at hp
  have hm' (i l : Fin n) : (-m) i < (-m) l ↔ (-w) i < (-w) l := by
    simpa only [Pi.neg_apply, neg_lt_neg_iff] using hm l i
  have hmat' (t : ℝ) : (generalLinearRealPointHom G.X.left n ρ
      (show pt ⟶ G.X from lieGroupExp (I := Chart G) (t • ((-H : a) : Tangent G))) :
        Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ Real.exp (t * (-w) i)) := by
    have hcoe : ((-H : a) : Tangent G) = -(H : Tangent G) := rfl
    rw [hcoe]
    simpa only [Pi.neg_apply, smul_neg, neg_smul, mul_neg, neg_mul] using hmat (-t)
  have hn := specializationKernel_realDifferential_range_eq_positiveRootSpaces_of_diagonal
    a (-H) ρ (-m) (-w) hm' hmat' Q hQ hQpts r' hr' U rfl
  obtain ⟨D, hD, hDH⟩ := exists_diagonal_tangent_lieHom ρ (H : Tangent G) w hmat
  change IsDominant (((Over.pullback (Spec.map
    (CommRingCat.ofHom (algebraMap ℝ k)))).map
      ((fst N.X K.X ≫ (U.arrow ≫ Q.arrow).hom.hom) *
        (snd N.X K.X ≫ P.arrow.hom.hom))).left)
  apply isDominant_scalarExtension_subgroupMultiplication_of_differential_sup_eq_top k
  rw [hn, hp]
  exact sup_negative_ker_positive_eq_top_of_diagonal a H D hD w hDH

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- The algebraic centralizer of the exponential of an original split
Cartan element is geometrically connected, without a nondegeneracy
hypothesis on the ambient Killing form.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem algebraicCentralizer_exp_geometricallyConnected_of_splitCartan
    {A G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom] [IsAffine A.X.left] [Smooth A.X.hom]
    (j : A ⟶ G) [IsClosedImmersion j.hom.hom.left] (hA : IsSplitTorus ℝ A)
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)]
    (ha : (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
      (cartanRealMap j)).toLinearMap.range = a.toSubmodule) (H : a) :
    GeometricallyConnected (algebraicRealPointCentralizer G
      (lieGroupExp (I := Chart G) (H : Tangent G)) : Grp (Over S)).X.hom := by
  have hH : (H : Tangent G) ∈
      (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
        (cartanRealMap j)).toLinearMap.range := by
    rw [ha]
    exact H.property
  obtain ⟨n, ρ, w, m, c, hρ, hm, hmat, hc, hcentral⟩ :=
    exists_ordered_diagonal_cocharacter_algebraicCentralizer_exp j hA (H : Tangent G) hH
  let : IsClosedImmersion ρ.hom.hom.left := hρ
  obtain ⟨P, hP, hPpts⟩ := exists_closedSubgroup_cocharacterFiltration ρ m
  obtain ⟨Q, hQ, hQpts⟩ := exists_closedSubgroup_cocharacterFiltration ρ (-m)
  obtain ⟨r, _, hr⟩ := exists_cocharacterFiltrationSchemeRetraction ρ m P hP hPpts (c ≫ j) hc
  let : GrpObj (multiplicativeGroup RR) := multiplicativeGroup.instGrpObj RR
  let : IsCommMonObj (multiplicativeGroup RR) :=
    (Langlands.Tori.isSplitTorus_splitTorus ℝ (FGModuleCat.of ℤ ℤ)).isCommMonObj
  let ci : 𝔾ₘ RR ⟶ 𝔾ₘ RR := Grp.ofHom ι[(multiplicativeGroup RR)]
  let c' := ci ≫ c ≫ j
  have hcinv (u : ℝˣ) : cocharacterRealMap c' u = cocharacterRealMap (c ≫ j) u⁻¹ := by
    rw [map_inv]
    simp only [cocharacterRealMap_apply, c', Grp.comp_hom_hom]
    change gmRealPoint u ≫ ι[(multiplicativeGroup RR)] ≫ (c ≫ j).hom.hom =
      (gmRealPoint u ≫ (c ≫ j).hom.hom)⁻¹
    have hi : gmRealPoint u ≫ ι[(multiplicativeGroup RR)] = (gmRealPoint u)⁻¹ :=
      (CategoryTheory.Hom.inv_def (gmRealPoint u)).symm
    calc
      _ = (gmRealPoint u ≫ ι[(multiplicativeGroup RR)]) ≫ (c ≫ j).hom.hom :=
        (Category.assoc _ _ _).symm
      _ = _ := (congrArg (fun v : pt ⟶ multiplicativeGroup RR ↦ v ≫ (c ≫ j).hom.hom)
        hi).trans (GrpObj.inv_comp (gmRealPoint u) (c ≫ j).hom.hom)
  have hc' (u : ℝˣ) : (generalLinearRealPointHom G.X.left n ρ
      (cocharacterRealMap c' u) : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal (fun i ↦ ((u ^ (-m) i : ℝˣ) : ℝ)) := by
    rw [hcinv, hc]
    simp only [Pi.neg_apply, inv_zpow, zpow_neg]
  obtain ⟨r', _, hr'⟩ := exists_cocharacterFiltrationSchemeRetraction ρ (-m) Q hQ hQpts c' hc'
  let z : ℝˣ := Units.mk0 2 (by norm_num)
  have hz : 1 < (z : ℝ) := by norm_num [z]
  let L := algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) (H : Tangent G))
  let M := (L : Grp (Over S))
  let K := (P : Grp (Over S))
  let U := equalizerSubobject r' (0 : (Q : Grp (Over S)) ⟶ (Q : Grp (Over S)))
  let N := (U : Grp (Over S))
  have hs := exists_cocharacterFiltrationCentralizerSplitting ρ m P hP hPpts
    (c ≫ j) z hz (hc z) r hr
  dsimp only at hs
  rw [hcentral z hz] at hs
  obtain ⟨s, p, hsi, hps, hsp, _⟩ := hs
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsClosedImmersion Q.arrow.hom.hom.left := hQ
  let : IsClosedImmersion U.arrow.hom.hom.left :=
    (cocharacterFiltrationScheme_specializationKernel ρ (-m) Q hQ hQpts r' hr').1
  let : IsAffine (Q : Grp (Over S)).X.left := isAffine_of_isAffineHom Q.arrow.hom.hom.left
  let : IsAffine K.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : IsAffine N.X.left := isAffine_of_isAffineHom U.arrow.hom.hom.left
  let : LocallyOfFiniteType K.X.hom := by rw [← P.arrow.hom.hom.w]; infer_instance
  let : LocallyOfFiniteType N.X.hom := by
    rw [← (U.arrow ≫ Q.arrow).hom.hom.w, Grp.comp_hom_hom, Over.comp_left]
    infer_instance
  have hI := universallyInjective_oppositeSpecializationKernel_mul_filtration
    ρ m P Q hPpts hQ hQpts r' hr'
  change GeometricallyConnected M.X.hom
  apply geometricallyConnected_of_connected_algClosed_scalarExtension
  intro k _ _ _
  let b := Spec.map (CommRingCat.ofHom (algebraMap ℝ k))
  let F := Over.pullback b
  have hd := isDominant_scalarExtension_oppositeSpecializationProduct_of_diagonal k
    j hA a ha H ρ m w hm hmat P Q hP hQ hPpts hQpts r r' hr hr' s p hsi hps hsp
  let : IrreducibleSpace (F.obj K.X).left :=
    irreducibleSpace_scalarExtension_of_dominant_universallyInjective_subgroupProduct k
      (U.arrow ≫ Q.arrow) P.arrow
      (irreducibleSpace_scalarExtension_of_geometricallyConnected k G) hd hI
  let q : (F.obj K.X).left ⟶ (F.obj M.X).left := (F.map p.hom.hom).left
  have hq : (F.map s.hom.hom).left ≫ q = 𝟙 (F.obj M.X).left := by
    have hsp' : s.hom.hom ≫ p.hom.hom = 𝟙 M.X :=
      congrArg (fun u : M ⟶ M ↦ u.hom.hom) hsp
    change (F.map s.hom.hom ≫ F.map p.hom.hom).left = _
    rw [← Functor.map_comp, hsp']
    exact congrArg (fun u : F.obj M.X ⟶ F.obj M.X ↦ u.left) (F.map_id M.X)
  let : Surjective ((F.map s.hom.hom).left ≫ q) := by
    rw [hq]
    infer_instance
  let : Surjective q := Surjective.of_comp (F.map s.hom.hom).left q
  change ConnectedSpace (F.obj M.X).left
  exact q.surjective.connectedSpace q.continuous

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- If every original nonzero root is nonzero on a split Cartan element,
the algebraic centralizer of its exponential is the original split torus.
The ambient Killing form need not be nondegenerate.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem algebraicRealPointCentralizer_exp_eq_splitTorus_of_regular_roots
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over S))) :
    let T := (P : Grp (Over S))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP
    let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T.X.hom := hT.smooth
    ∀ (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
      [IsTriangularizable ℝ a (Tangent G)],
      (LieGroups.homLieDifferential (I := Chart T) (J := Chart G)
        (cartanRealMap P.arrow)).toLinearMap.range = a.toSubmodule →
      ∀ H : a, (∀ α : a.root, α.1 H ≠ 0) →
        algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) (H : Tangent G)) = P := by
  dsimp only
  let T := (P : Grp (Over S))
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth T.X.hom := hT.smooth
  intro a _ _ ha H hreg
  have hH : (H : Tangent G) ∈
      (LieGroups.homLieDifferential (I := Chart T) (J := Chart G)
        (cartanRealMap P.arrow)).toLinearMap.range := by
    rw [ha]
    exact H.property
  let L := algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) (H : Tangent G))
  have hL : IsClosedSubgroupScheme G L := isClosedSubgroupScheme_algebraicRealPointCentralizer G _
  let : IsClosedImmersion L.arrow.hom.hom.left := hL
  let : IsAffine (L : Grp (Over S)).X.left := isAffine_of_isAffineHom L.arrow.hom.hom.left
  let : Smooth (L : Grp (Over S)).X.hom :=
    algebraicRealPointCentralizer_exp_smooth_of_splitTorus P.arrow hT (H : Tangent G) hH
  let : GeometricallyConnected (L : Grp (Over S)).X.hom :=
    algebraicCentralizer_exp_geometricallyConnected_of_splitCartan P.arrow hT a ha H
  obtain ⟨n, ρ, w, m, c, hρ, hm, hmat, hc, hcentral⟩ :=
    exists_ordered_diagonal_cocharacter_algebraicCentralizer_exp P.arrow hT (H : Tangent G) hH
  let : IsClosedImmersion ρ.hom.hom.left := hρ
  obtain ⟨D, hD, hDH⟩ := exists_diagonal_tangent_lieHom ρ (H : Tangent G) w hmat
  have hLie := algebraicCentralizer_exp_realDifferential_range_eq_ker_toEnd
    P.arrow hT (H : Tangent G) hH L rfl
  rw [ker_toEnd_eq_cartan_of_regular_of_diagonal a H D hD w hDH hreg] at hLie
  have hle : L ≤ P :=
    subgroupScheme_le_of_realDifferential_range_le L P hP (hLie.trans ha.symm).le
  have hge : P ≤ L := by
    have hc := mem_algebraicCentralizer_exp_splitTorus P.arrow hT (H : Tangent G) hH
    rw [algebraicRealPointCentralizer, mem_subgroupSchemePoints_equalizer_iff] at hc
    apply Subobject.le_of_factors
    apply equalizerSubobject_factors
    apply Grp.hom_ext
    exact hc
  exact le_antisymm hle hge

set_option backward.isDefEq.respectTransparency false in
/-- The centralizer of all exponentials of the original split Cartan
is the subgroup of real points of the original split torus.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem centralizer_splitCartan_exponentials_eq_splitTorus
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over S))) :
    let T := (P : Grp (Over S))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP
    let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T.X.hom := hT.smooth
    ∀ (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
      [IsTriangularizable ℝ a (Tangent G)],
      (LieGroups.homLieDifferential (I := Chart T) (J := Chart G)
        (cartanRealMap P.arrow)).toLinearMap.range = a.toSubmodule →
      Subgroup.centralizer ((lieGroupExp (I := Chart G)) '' (a : Set (Tangent G))) =
        subgroupSchemePoints G P pt := by
  dsimp only
  let T := (P : Grp (Over S))
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth T.X.hom := hT.smooth
  intro a _ _ ha
  have hroot (i : a.root) : ∃ x : a, (i.1 : a →ₗ[ℝ] ℝ) x ≠ 0 := by
    by_contra! hz
    exact a.isNonZero_coe_root i (funext hz)
  obtain ⟨H, hreg⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun i : a.root ↦ (i.1 : a →ₗ[ℝ] ℝ)) hroot
  let u := lieGroupExp (I := Chart G) (H : Tangent G)
  have hu := algebraicRealPointCentralizer_exp_eq_splitTorus_of_regular_roots P hP hT a ha H hreg
  change algebraicRealPointCentralizer G u = P at hu
  have hcen : Subgroup.centralizer ({u} : Set (pt ⟶ G.X)) = subgroupSchemePoints G P pt := by
    rw [← subgroupSchemePoints_algebraicRealPointCentralizer, hu]
  apply le_antisymm
  · intro x hx
    rw [← hcen, Subgroup.mem_centralizer_iff]
    intro y hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact Subgroup.mem_centralizer_iff.mp hx u ⟨H, H.property, rfl⟩
  · intro x hx
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨Y, hY, rfl⟩
    let j := cartanRealMap P.arrow
    let j₀ := P.arrow.hom.hom.left
    let : j₀.IsOver S := ⟨Over.w P.arrow.hom.hom⟩
    let : IsMonHom (j₀.asOver S) := inferInstanceAs (IsMonHom P.arrow.hom.hom)
    have hj : ContMDiff (Chart T) (Chart G) ∞ j := contMDiff_realPointsMap T.X.left j₀
    have hY' : Y ∈ (LieGroups.homLieDifferential (I := Chart T) (J := Chart G) j).toLinearMap.range :=
      ha.symm ▸ hY
    obtain ⟨Z, hZ⟩ := hY'
    obtain ⟨t, ht⟩ := hx
    change j t = x at ht
    have he := lieGroupExp_naturality (I := Chart T) (J := Chart G) j hj Z
    change j (lieGroupExp (I := Chart T) Z) =
      lieGroupExp (I := Chart G)
        ((LieGroups.homLieDifferential (I := Chart T) (J := Chart G) j).toLinearMap Z) at he
    rw [hZ] at he
    rw [← he, ← ht, ← map_mul, ← map_mul, realPoints_mul_comm T hT]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Under a finite-kernel homomorphism, the subgroup centralizing the
exponentials of the lifted split Cartan is the inverse image of the
original split torus. The source may be the original Levi, or its cover.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem centralizer_exponentialSubgroup_eq_comap_original_splitTorus
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over S)))
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Group H] [TopologicalSpace H] [T2Space H] [IsTopologicalGroup H]
    [ChartedSpace E H] [LieGroup 𝓘(ℝ, E) ∞ H]
    (p : H →* (pt ⟶ G.X)) [Finite p.ker]
    (hp : ContMDiff 𝓘(ℝ, E) (Chart G) ∞ p)
    (W : Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, E) H)) :
    let T := (P : Grp (Over S))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP
    let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T.X.hom := hT.smooth
    ∀ (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
      [IsTriangularizable ℝ a (Tangent G)],
      (LieGroups.homLieDifferential (I := Chart T) (J := Chart G)
        (cartanRealMap P.arrow)).toLinearMap.range = a.toSubmodule →
      W.map (LieGroups.homLieHom p hp).toLinearMap = a.toSubmodule →
      Subgroup.centralizer (exponentialSubgroup (M := 𝓘(ℝ, E)) W : Set H) =
        (subgroupSchemePoints G P pt).comap p := by
  intro T instClosed instAffine instSmooth a _ _ ha hW
  let A := exponentialSubgroup (M := 𝓘(ℝ, E)) W
  let : ConnectedSpace A := isConnected_iff_connectedSpace.mp
    (isPathConnected_exponentialSubgroup (M := 𝓘(ℝ, E)) W).isConnected
  have himage : A.map p = exponentialSubgroup (M := Chart G) a.toSubmodule := by
    rw [show A = exponentialSubgroup (M := 𝓘(ℝ, E)) W from rfl,
      map_exponentialSubgroup_eq_of_differential p hp W, hW]
  have hc : Subgroup.centralizer (p '' (A : Set H)) = subgroupSchemePoints G P pt := by
    change Subgroup.centralizer (↑(A.map p) : Set (pt ⟶ G.X)) = _
    rw [himage, exponentialSubgroup, Subgroup.centralizer_closure]
    exact centralizer_splitCartan_exponentials_eq_splitTorus P hP hT a ha
  rw [← hc, centralizer_comap_image_eq_of_finite_ker p A]

end Langlands.RealCoveringGroups
