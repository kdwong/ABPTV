import LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryLeviComponents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviFactorSubgroupImages
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviComponentFactorization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSplitCenterProductSubgroups
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveFactorTangent
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicTorusRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanFiniteness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviCartanRoots
import LanglandsLean.AlgebraicGroups.ReductiveGroups.SplitMaximalTorus

/-! # The compact Cartan condition for Levi factor multiplication -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme LieAlgebra LieGroups LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj
  originalCompactComponentsSmooth originalCompactComponentsTopology originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsRegularity originalCompactComponentsT2
  originalCompactComponentsFinite originalCompactComponentsAlgClosure

local notation "S" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The original inducing and compact inverse images meet in the compact
centralizer of the exponentials of the given lifted split Cartan.

Blueprint: unitary_shimura.imaginary_levi_components
-/
theorem borelCompactIntersection_comap_eq_exponentialCentralizer
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    (T : Subobject G) (hT : IsClosedSubgroupScheme G T) (hSplit : IsSplitTorus ℝ (T : Grp (Over S)))
    (θ : MulAut (pt ⟶ G.X)) (B : Subgroup (pt ⟶ G.X))
    (hB : borelThetaIntersection θ B = subgroupSchemePoints G T pt)
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Group H] [TopologicalSpace H] [T2Space H] [IsTopologicalGroup H]
    [ChartedSpace E H] [LieGroup 𝓘(ℝ, E) ∞ H]
    (p : H →* (pt ⟶ G.X)) [Finite p.ker]
    (hp : ContMDiff 𝓘(ℝ, E) (Chart G) ∞ p)
    (W : Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, E) H)) :
    let A := (T : Grp (Over S))
    let : IsClosedImmersion T.arrow.hom.hom.left := hT
    let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    let : Smooth A.X.hom := hSplit.smooth
    ∀ (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
      [IsTriangularizable ℝ a (Tangent G)],
      (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
        (realGroupHom T.arrow)).toLinearMap.range = a.toSubmodule →
      W.map (LieGroups.homLieHom p hp).toLinearMap = a.toSubmodule →
      B.comap p ⊓ (cartanFixedSubgroup θ).comap p =
        Subgroup.centralizer (exponentialSubgroup (M := 𝓘(ℝ, E)) W : Set H) ⊓
          (cartanFixedSubgroup θ).comap p := by
  intro A _ _ _ a _ _ ha hW
  have hc := centralizer_exponentialSubgroup_eq_comap_original_splitTorus
    T hT hSplit p hp W a ha hW
  have hBK : B ⊓ cartanFixedSubgroup θ = subgroupSchemePoints G T pt ⊓ cartanFixedSubgroup θ := by
    rw [← compactCartanIntersection_eq θ B, compactCartanIntersection, hB]
  rw [hc]
  simpa only [Subgroup.comap_inf] using congrArg (fun M : Subgroup (pt ⟶ G.X) ↦ M.comap p) hBK

set_option backward.isDefEq.respectTransparency false in
attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup in
/-- For the original connected factor, the compact Cartan is the
intersection of its compact subgroup with the centralizer of the
exponentials of its split Cartan.

Blueprint: unitary_shimura.imaginary_levi_components
-/
theorem originalConnectedFactor_compactCartan_eq_exponentialCentralizer
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    (T : Subobject G) (hT : IsClosedSubgroupScheme G T) (hSplit : IsSplitTorus ℝ (T : Grp (Over S)))
    (θ : MulAut (pt ⟶ G.X)) (B : Subgroup (pt ⟶ G.X))
    (hB : borelThetaIntersection θ B = subgroupSchemePoints G T pt)
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (Tangent G)] :
    let A := (T : Grp (Over S))
    let : IsClosedImmersion T.arrow.hom.hom.left := hT
    let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    let : Smooth A.X.hom := hSplit.smooth
    (homLieDifferential (I := Chart A) (J := Chart G) (realGroupHom T.arrow)).toLinearMap.range =
      a.toSubmodule →
    let : IsTopologicalGroup (pt ⟶ G.X) := realPoints_isTopologicalGroup (G := G.X.left)
    let G₀ := Subgroup.connectedComponentOfOne (pt ⟶ G.X)
    let : LocallyConnectedSpace (pt ⟶ G.X) := ChartedSpace.locallyConnectedSpace (Model G) (pt ⟶ G.X)
    let hOpen : Fact (IsOpen (G₀ : Set (pt ⟶ G.X))) := ⟨isOpen_connectedComponent⟩
    let O : TopologicalSpace.Opens (pt ⟶ G.X) := ⟨(G₀ : Set (pt ⟶ G.X)), hOpen.out⟩
    let hs : ContMDiff (Chart G) (Chart G) ∞ (G₀.subtype : G₀ → (pt ⟶ G.X)) :=
      contMDiff_subtype_val (U := O)
    let a₀ := a.comap (homLieHom G₀.subtype hs)
    B.comap G₀.subtype ⊓ (cartanFixedSubgroup θ).comap G₀.subtype =
      Subgroup.centralizer (exponentialSubgroup (M := Chart G) a₀.toSubmodule : Set G₀) ⊓
        (cartanFixedSubgroup θ).comap G₀.subtype := by
  intro A hTi hTa hTs ha hTG G₀ hLC hOpen O hs a₀
  let := hTi
  let := hTa
  let := hTs
  let := hTG
  let := hLC
  let := hOpen
  let : Finite G₀.subtype.ker := Finite.of_injective (fun _ : G₀.subtype.ker ↦ ()) (fun x y _ ↦
    Subtype.ext (Subtype.val_injective (x.property.trans y.property.symm)))
  obtain ⟨_, hmap, _, _⟩ := cartanSubalgebra_openSubgroup_and_exponential_image G₀ hs a
  exact borelCompactIntersection_comap_eq_exponentialCentralizer
    T hT hSplit θ B hB G₀.subtype hs a₀.toSubmodule a ha hmap

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5400000 in
attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup in
/-- Transport the prescribed algebraic product covering to the actual
linear Levi, preserving its coordinate homomorphisms. The simple ideal
decomposition transports the split Cartan sum, so the original compact
Cartan identities give the exact Borel and compact inverse images.

Blueprint: unitary_shimura.imaginary_levi_components
-/
theorem exists_originalLinearLevi_product_with_borel_compact_preimages
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    (M : Subobject G) (hM : IsClosedSubgroupScheme G M)
    (hS : Smooth (M : Grp (Over S)).X.hom)
    (A : Subobject G) (hA : IsClosedSubgroupScheme G A) (hSplit : IsSplitTorus ℝ (A : Grp (Over S)))
    (θ : MulAut (pt ⟶ G.X)) (B : Subgroup (pt ⟶ G.X))
    (hB : borelThetaIntersection θ B = subgroupSchemePoints G A pt)
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)]
    {E EZ R ι₀ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    {Z : Type} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [T2Space Z]
    [ConnectedSpace Z] [IsMulTorsionFree Z]
    [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [CompleteSpace EZ] [FiniteDimensional ℝ EZ]
    [ChartedSpace EZ Z] [LieGroup 𝓘(ℝ, EZ) ∞ Z]
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (r : (pt ⟶ G.X) →* Rˣ) (hr : ContMDiff (Chart G) 𝓘(ℝ, R) ∞ r)
    (hri : Function.Injective r)
    {H F : ι₀ → Type}
    [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] [∀ i, CompleteSpace (F i)]
    [∀ i, ChartedSpace (F i) (H i)] [∀ i, LieGroup 𝓘(ℝ, F i) ∞ (H i)]
    (B_H K_H : ∀ i, Subgroup (H i))
    (mH : ∀ i, B_H i →* ↥(B_H i ⊓ K_H i))
    [∀ i, SimplyConnectedSpace (mH i).ker] [∀ i, LocallyPathConnectedSpace (mH i).ker]
    (bH : ∀ i, H i → B_H i) (kH : ∀ i, H i → K_H i)
    (hBK : ∀ i (x : H i), (bH i x : H i) * (kH i x : H i) = x ∧ mH i (bH i x) = 1) :
    let A' := (A : Grp (Over S))
    let : IsClosedImmersion A.arrow.hom.hom.left := hA
    let : IsAffine A'.X.left := isAffine_of_isAffineHom A.arrow.hom.hom.left
    let : Smooth A'.X.hom := hSplit.smooth
    (homLieDifferential (I := Chart A') (J := Chart G)
      (realGroupHom A.arrow)).toLinearMap.range = a.toSubmodule →
    let J := (M : Grp (Over S))
    let : IsClosedImmersion M.arrow.hom.hom.left := hM
    let : IsAffine J.X.left := isAffine_of_isAffineHom M.arrow.hom.hom.left
    let : Smooth J.X.hom := hS
    let : IsTopologicalGroup (pt ⟶ G.X) := realPoints_isTopologicalGroup (G := G.X.left)
    let : IsTopologicalGroup (pt ⟶ J.X) := realPoints_isTopologicalGroup (G := J.X.left)
    let L := subgroupSchemePoints G M pt
    let B₀ := B.comap L.subtype
    let K₀ := (cartanFixedSubgroup θ).comap L.subtype
    ∀ [ChartedSpace E L] [LieGroup 𝓘(ℝ, E) ∞ L] [DiscreteTopology ↥(B₀ ⊓ K₀)]
      (hL : ContMDiff 𝓘(ℝ, E) (Chart G) ∞ L.subtype)
      (m : B₀ →* ↥(B₀ ⊓ K₀)), Continuous m →
    (∀ z : ↥(B₀ ⊓ K₀), m (Subgroup.inclusion inf_le_left z) = z) →
    ∀ [SimplyConnectedSpace m.ker] [LocallyPathConnectedSpace m.ker]
      [HasCentralRadical ℝ (Tangent J)],
    let J₀ := Subgroup.connectedComponentOfOne (pt ⟶ J.X)
    let L₀ := Subgroup.connectedComponentOfOne L
    let T i := Subgroup.connectedComponentOfOne (H i)
    let : ∀ i, LocallyConnectedSpace (H i) := fun i ↦ ChartedSpace.locallyConnectedSpace (F i) (H i)
    let : ∀ i, Fact (IsOpen (T i : Set (H i))) := fun _ ↦ ⟨isOpen_connectedComponent⟩
    let D i := (B_H i).comap (T i).subtype
    let C i := (K_H i).comap (T i).subtype
    let U i := ((mH i).ker.map (B_H i).subtype).comap (T i).subtype
    let J' := derivedSeries ℝ (Tangent J) 1
    ∀ (j : ι₀ ≃ {I : LieIdeal ℝ J' // IsAtom I})
      (gZ : Z →* (pt ⟶ J.X)) (gF : ∀ i, T i →* (pt ⟶ J.X))
      (hgZ : ContMDiff 𝓘(ℝ, EZ) (Chart J) ∞ gZ)
      (hgF : ∀ i, ContMDiff 𝓘(ℝ, F i) (Chart J) ∞ (gF i)),
    let dZ := homLieHom gZ hgZ
    let dF i := homLieHom (gF i) (hgF i)
    dZ.toLinearMap.range = (center ℝ (Tangent J)).toSubmodule →
    (∀ i, Function.Injective (dF i)) →
    (∀ i, (dF i).toLinearMap.range = (j i).val.toSubmodule.map J'.incl.toLinearMap) →
    ∀ (aJ : LieSubalgebra ℝ (Tangent J))
      (aF : ∀ i, LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, F i) (T i)))
      [∀ i, (aF i).IsCartanSubalgebra],
    (∀ X ∈ aJ, ∀ Y ∈ aJ, ⁅X, Y⁆ = 0) →
    (center ℝ (Tangent J)).toSubmodule ≤ aJ.toSubmodule →
    (∀ i X, X ∈ aF i → dF i X ∈ aJ) →
    aJ.toSubmodule.map (homLieHom (realGroupHom M.arrow) (realGroupHom_smooth M.arrow)).toLinearMap =
      a.toSubmodule →
    (∀ i, D i ⊓ C i =
      Subgroup.centralizer (exponentialSubgroup (M := 𝓘(ℝ, F i)) (aF i).toSubmodule : Set (T i)) ⊓ C i) →
    (∀ i, Subgroup.center (T i) ≤ C i) →
    (∀ z, realGroupHom M.arrow (gZ z) ∈ B) →
    (∀ i (x : U i), realGroupHom M.arrow (gF i (x : T i)) ∈ B) →
    (∀ i (x : C i), realGroupHom M.arrow (gF i (x : T i)) ∈ cartanFixedSubgroup θ) →
    ∀ (q : (Z × (∀ i, T i)) →* J₀), Function.Surjective q → IsCoveringMap (q : _ → J₀) →
      Finite q.ker → q.ker ≤ Subgroup.center (Z × (∀ i, T i)) →
      (∀ z : Z, (q (z, 1) : pt ⟶ J.X) = gZ z) →
      (∀ i (x : T i), (q (1, Pi.mulSingle i x) : pt ⟶ J.X) = gF i x) →
    ∃ p : (Z × (∀ i, T i)) →* L₀,
      Function.Surjective p ∧ IsCoveringMap (p : _ → L₀) ∧ p.ker = q.ker ∧
      (∀ x, ((p x : L) : pt ⟶ G.X) = realGroupHom M.arrow (q x : pt ⟶ J.X)) ∧
      (B₀.comap L₀.subtype).comap p = (⊤ : Subgroup Z).prod (Subgroup.pi Set.univ D) ∧
      (K₀.comap L₀.subtype).comap p = (⊥ : Subgroup Z).prod (Subgroup.pi Set.univ C) := by
  intro A' _ _ _ hAspan J hMi hJa hJs hGtop hJtop L B₀ K₀ _ _ _ hL m hm hret _ _ _
    J₀ L₀ T hLC hOpen D C U J' j gZ gF hgZ hgF dZ dF hdZ hdi hdF
    aJ aF _ hJab hJaZ hFaJ hJaG hCompact hCent hZ hPos hK q hq hqcover hqfin hqcent hqZ hqF
  let := hMi
  let := hJa
  let := hJs
  let := hGtop
  let := hJtop
  let := hLC
  let := hOpen
  let : FiniteDimensional ℝ (Tangent J) := inferInstanceAs (FiniteDimensional ℝ (Model J))
  obtain ⟨p, hp, hpcover, hker, hpoint, _⟩ :=
    exists_originalRealLevi_connectedCover_of_algebraicLevi G M hM q hq hqcover
  let e := originalRealSubgroup_realPointsEquiv G M hM
  have he : ContMDiff (Chart J) 𝓘(ℝ, E) ∞ e :=
    (originalRealSubgroup_realPointsEquiv_smooth G M hM hS).1
  let de := homLieHom e.toMonoidHom he
  let aL := aJ.toSubmodule.map de.toLinearMap
  have hLcomp : L.subtype.comp e.toMonoidHom = realGroupHom M.arrow :=
    MonoidHom.ext (originalRealSubgroup_realPointsEquiv_apply G M hM)
  have hdcomp : (homLieHom L.subtype hL).comp de =
      homLieHom (realGroupHom M.arrow) (realGroupHom_smooth M.arrow) := by
    rw [← homLieHom_comp e.toMonoidHom L.subtype he hL]
    ext X
    change mfderiv (Chart J) (Chart G) (L.subtype.comp e.toMonoidHom) 1 X =
      mfderiv (Chart J) (Chart G) (realGroupHom M.arrow) 1 X
    rw [hLcomp]
  have haLG : aL.map (homLieHom L.subtype hL).toLinearMap = a.toSubmodule := by
    change (aJ.toSubmodule.map de.toLinearMap).map (homLieHom L.subtype hL).toLinearMap = _
    rw [← Submodule.map_comp]
    exact (congrArg (fun d : Tangent J →ₗ⁅ℝ⁆ Tangent G ↦ aJ.toSubmodule.map d.toLinearMap)
      hdcomp).trans hJaG
  have hLab : ∀ X ∈ aL, ∀ Y ∈ aL, ⁅X, Y⁆ = 0 := by
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
    change ⁅de X, de Y⁆ = 0
    rw [← de.map_lie, hJab X hX Y hY, map_zero]
  let : Finite L.subtype.ker := Finite.of_injective (fun _ : L.subtype.ker ↦ ()) (fun x y _ ↦
    Subtype.ext (Subtype.val_injective (x.property.trans y.property.symm)))
  have hCartan := borelCompactIntersection_comap_eq_exponentialCentralizer
    A hA hSplit θ B hB L.subtype hL aL a hAspan haLG
  let pZ := (L₀.subtype.comp p).comp (MonoidHom.inl Z (∀ i, T i))
  let pF i := ((L₀.subtype.comp p).comp (MonoidHom.inr Z (∀ i, T i))).comp
    (MonoidHom.mulSingle (fun k ↦ ↥(T k)) i)
  have hZcomp : pZ = e.toMonoidHom.comp gZ := by
    apply MonoidHom.ext
    intro z
    apply Subtype.ext
    exact (hpoint (z, 1)).trans ((congrArg (realGroupHom M.arrow) (hqZ z)).trans
      (originalRealSubgroup_realPointsEquiv_apply G M hM (gZ z)).symm)
  have hFcomp (i : ι₀) : pF i = e.toMonoidHom.comp (gF i) := by
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    exact (hpoint (1, Pi.mulSingle i x)).trans ((congrArg (realGroupHom M.arrow) (hqF i x)).trans
      (originalRealSubgroup_realPointsEquiv_apply G M hM (gF i x)).symm)
  have hpZ : ContMDiff 𝓘(ℝ, EZ) 𝓘(ℝ, E) ∞ pZ := hZcomp.symm ▸ he.comp hgZ
  have hpF (i : ι₀) : ContMDiff 𝓘(ℝ, F i) 𝓘(ℝ, E) ∞ (pF i) :=
    (hFcomp i).symm ▸ he.comp (hgF i)
  have hdpZ : (homLieHom pZ hpZ).toLinearMap = de.toLinearMap.comp dZ.toLinearMap := by
    rw [← show (homLieHom (e.toMonoidHom.comp gZ) (he.comp hgZ)).toLinearMap =
        de.toLinearMap.comp dZ.toLinearMap from
      congrArg LieHom.toLinearMap (homLieHom_comp gZ e.toMonoidHom hgZ he)]
    ext X
    change mfderiv 𝓘(ℝ, EZ) 𝓘(ℝ, E) pZ 1 X =
      mfderiv 𝓘(ℝ, EZ) 𝓘(ℝ, E) (e.toMonoidHom.comp gZ) 1 X
    rw [hZcomp]
  have hdpF (i : ι₀) :
      (homLieHom (pF i) (hpF i)).toLinearMap = de.toLinearMap.comp (dF i).toLinearMap := by
    rw [← show (homLieHom (e.toMonoidHom.comp (gF i)) (he.comp (hgF i))).toLinearMap =
        de.toLinearMap.comp (dF i).toLinearMap from
      congrArg LieHom.toLinearMap (homLieHom_comp (gF i) e.toMonoidHom (hgF i) he)]
    ext X
    change mfderiv 𝓘(ℝ, F i) 𝓘(ℝ, E) (pF i) 1 X =
      mfderiv 𝓘(ℝ, F i) 𝓘(ℝ, E) (e.toMonoidHom.comp (gF i)) 1 X
    rw [hFcomp]
  have hAlgSpan := center_sup_iSup_map_factorCartans_eq_of_simpleIdeal_ranges
    j dF hdi aJ aF hJab hJaZ hFaJ hdF
  have hSpan : (homLieHom pZ hpZ).toLinearMap.range ⊔
      (⨆ i, (aF i).toSubmodule.map (homLieHom (pF i) (hpF i)).toLinearMap) = aL := by
    simp only [hdpZ, hdpF, LinearMap.range_comp, Submodule.map_comp, hdZ]
    rw [← Submodule.map_iSup, ← Submodule.map_sup, hAlgSpan]
  have hBz (z : Z) : (p (z, 1) : L) ∈ B₀ := by
    change ((p (z, 1) : L) : pt ⟶ G.X) ∈ B
    rw [hpoint, hqZ]
    exact hZ z
  have hBp (i : ι₀) (x : U i) : (p (1, Pi.mulSingle i (x : T i)) : L) ∈ B₀ := by
    change ((p (1, Pi.mulSingle i (x : T i)) : L) : pt ⟶ G.X) ∈ B
    rw [hpoint, hqF]
    exact hPos i x
  have hKp (i : ι₀) (x : C i) : (p (1, Pi.mulSingle i (x : T i)) : L) ∈ K₀ := by
    change ((p (1, Pi.mulSingle i (x : T i)) : L) : pt ⟶ G.X) ∈ cartanFixedSubgroup θ
    rw [hpoint, hqF]
    exact hK i x
  have hpre := originalLinearLevi_product_preimages_of_factor_cartans
    B₀ K₀ m hm hret B_H K_H mH bH kH hBK (r.comp L.subtype) (hr.comp hL)
    (hri.comp Subtype.val_injective) aL hLab hCartan (fun i ↦ (aF i).toSubmodule) hCompact hCent
    p hpcover hp (hker.symm ▸ hqfin) (hker.symm ▸ hqcent) hBz hBp hKp hpZ hpF hSpan
  exact ⟨p, hp, hpcover, hker, hpoint, hpre⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
/-- Exact Borel and compact inverse images for the original algebraic
factor. The inclusions of the positive and compact factors come from
the simple rank-one maps. The split torus factorization supplies the
inclusion of the entire compact Cartan in the original ambient Borel.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem originalLeviFactor_borel_compact_comaps
    (G H : Grp (Over S))
    [IsAffine G.X.left] [Smooth G.X.hom]
    [IsAffine H.X.left] [Smooth H.X.hom] [GeometricallyConnected H.X.hom]
    [IsTopologicalGroup (pt ⟶ G.X)] [IsTopologicalGroup (pt ⟶ H.X)] [T2Space (pt ⟶ H.X)]
    (T : Subobject G) (T_H : Subobject H)
    (hT : IsClosedSubgroupScheme G T) (hT_H : IsClosedSubgroupScheme H T_H)
    (hsplit : IsSplitTorus ℝ (T : Grp (Over S)))
    (hsplit_H : IsSplitTorus ℝ (T_H : Grp (Over S)))
    (θ : MulAut (pt ⟶ G.X)) (θ_H : MulAut (pt ⟶ H.X))
    (B : Subgroup (pt ⟶ G.X)) (B_H : Subgroup (pt ⟶ H.X))
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G T pt)
    (hA_H : borelThetaIntersection θ_H B_H = subgroupSchemePoints H T_H pt)
    (f : H ⟶ G) [Finite (realGroupHom f).ker]
    (b : LieSubalgebra ℝ (Tangent H)) [b.IsCartanSubalgebra] [IsTriangularizable ℝ b (Tangent H)] :
    let K := cartanFixedSubgroup θ
    let K_H := cartanFixedSubgroup θ_H
    let A := (T : Grp (Over S))
    let A_H := (T_H : Grp (Over S))
    let : IsClosedImmersion T.arrow.hom.hom.left := hT
    let : IsClosedImmersion T_H.arrow.hom.hom.left := hT_H
    let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    let : IsAffine A_H.X.left := isAffine_of_isAffineHom T_H.arrow.hom.hom.left
    let : Smooth A.X.hom := hsplit.smooth
    let : Smooth A_H.X.hom := hsplit_H.smooth
    (homLieDifferential (I := Chart A_H) (J := Chart H)
      (realGroupHom T_H.arrow)).toLinearMap.range = b.toSubmodule →
    (homLieDifferential (I := Chart A_H) (J := Chart G)
      (realGroupHom (T_H.arrow ≫ f))).toLinearMap.range ≤
    (homLieDifferential (I := Chart A) (J := Chart G) (realGroupHom T.arrow)).toLinearMap.range →
    ∀ [DiscreteTopology ↥(B ⊓ K)]
      (m : B →* ↥(B ⊓ K)) (m_H : B_H →* ↥(B_H ⊓ K_H))
      [SimplyConnectedSpace m_H.ker] [LocallyPathConnectedSpace m_H.ker],
      Continuous m → (∀ z, m (Subgroup.inclusion inf_le_left z) = z) →
      (∀ z, m_H (Subgroup.inclusion inf_le_left z) = z) →
      (∀ x : pt ⟶ H.X, ∃ u : m_H.ker, ∃ k : K_H,
        ((u : B_H) : pt ⟶ H.X) * (k : pt ⟶ H.X) = x) →
      ((m_H.ker.map B_H.subtype).map (realGroupHom f) ≤ B) →
      K_H ≤ K.comap (realGroupHom f) → (realGroupHom f).ker ≤ K_H →
      B.comap (realGroupHom f) = B_H ∧ K.comap (realGroupHom f) = K_H ∧
        B_H ⊓ K_H = Subgroup.centralizer
          (exponentialSubgroup (M := Chart H) b.toSubmodule : Set (pt ⟶ H.X)) ⊓ K_H := by
  intro K K_H A A_H iT iTH aT aTH sT sTH hb hTf _ m m_H _ _ hm hret hret_H
    hUK hU hK hker
  let := iT
  let := iTH
  let := aT
  let := aTH
  let := sT
  let := sTH
  let p := realGroupHom f
  let U := m_H.ker.map B_H.subtype
  let Q := exponentialSubgroup (M := Chart H) b.toSubmodule
  obtain ⟨hUconn, _, hUB⟩ := inducing_retraction_kernel_image_topology B_H m_H
  let : SimplyConnectedSpace U := hUconn
  let : ConnectedSpace Q := isConnected_iff_connectedSpace.mp
    (isPathConnected_exponentialSubgroup (M := Chart H) b.toSubmodule).isConnected
  let : Smooth (A.X.left ↘ S) := sT
  let : Smooth (A_H.X.left ↘ S) := sTH
  let : Smooth (G.X.left ↘ S) := ‹Smooth G.X.hom›
  obtain ⟨e, he⟩ := exists_splitTorus_factor_of_tangent_range (T := A) hsplit_H T.arrow
    (T_H.arrow ≫ f) (fun v ↦ by
      obtain ⟨w, hw⟩ := hTf ⟨v, rfl⟩
      exact ⟨w, hw.symm⟩)
  have hmapT : (subgroupSchemePoints H T_H pt).map p ≤ subgroupSchemePoints G T pt := by
    rintro _ ⟨x, ⟨y, rfl⟩, rfl⟩
    refine ⟨y ≫ e.hom.hom, ?_⟩
    change (y ≫ e.hom.hom) ≫ T.arrow.hom.hom = (y ≫ T_H.arrow.hom.hom) ≫ f.hom.hom
    rw [Category.assoc, ← Grp.comp_hom_hom, he, Grp.comp_hom_hom, Category.assoc]
  have hMB : B ⊓ K ≤ subgroupSchemePoints G T pt := by
    rw [← compactCartanIntersection_eq θ B, compactCartanIntersection, hA]
    exact inf_le_left
  have hMB_H : B_H ⊓ K_H ≤ subgroupSchemePoints H T_H pt := by
    rw [← compactCartanIntersection_eq θ_H B_H, compactCartanIntersection, hA_H]
    exact inf_le_left
  have hAB : subgroupSchemePoints G T pt ≤ B := by
    rw [← hA]
    exact inf_le_left
  have hQB : Q ≤ subgroupSchemePoints H T_H pt := by
    change Subgroup.closure ((lieGroupExp (I := Chart H)) '' (b.toSubmodule : Set (Tangent H))) ≤ _
    apply (Subgroup.closure_le (subgroupSchemePoints H T_H pt)).2
    rintro _ ⟨X, hX, rfl⟩
    have hX' : X ∈ b.toSubmodule := hX
    rw [← hb] at hX'
    obtain ⟨Y, hY⟩ := hX'
    let y : pt ⟶ A_H.X := lieGroupExp (I := Chart A_H) Y
    exact ⟨y,
      (lieGroupExp_naturality (G := pt ⟶ A_H.X) (D := pt ⟶ H.X)
        (I := Chart A_H) (J := Chart H) (realGroupHom T_H.arrow) (realGroupHom_smooth T_H.arrow) Y).trans
        (congrArg (lieGroupExp (I := Chart H)) hY)⟩
  have hcomm : B ⊓ K ≤ Subgroup.centralizer (p '' (Q : Set (pt ⟶ H.X))) := by
    intro x hx
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨t, rfl⟩ := hMB hx
    obtain ⟨u, hu⟩ := hmapT ⟨y, hQB hy, rfl⟩
    rw [← hu]
    exact ((show Commute u t from Langlands.Tori.realPoints_mul_comm A hsplit u t).map
      (realGroupHom T.arrow)).eq
  have hB : B_H ≤ B.comap p := by
    intro x hx
    let y : B_H := ⟨x, hx⟩
    let z := m_H y
    let u := (Subgroup.inclusion inf_le_left z : B_H)⁻¹ * y
    have hu : u ∈ m_H.ker := by
      change m_H ((Subgroup.inclusion inf_le_left z)⁻¹ * y) = 1
      rw [map_mul, map_inv, hret_H]
      exact inv_mul_cancel z
    have hpu : p (u : pt ⟶ H.X) ∈ B := hU ⟨(u : pt ⟶ H.X), ⟨u, hu, rfl⟩, rfl⟩
    have hpz : p (z : pt ⟶ H.X) ∈ B := hAB (hmapT ⟨z, hMB_H z.property, rfl⟩)
    have hzu : (z : pt ⟶ H.X) * (u : pt ⟶ H.X) = x := by
      change (z : pt ⟶ H.X) * ((z : pt ⟶ H.X)⁻¹ * x) = x
      rw [mul_inv_cancel_left]
    change p x ∈ B
    rw [← hzu, map_mul]
    exact B.mul_mem hpz hpu
  let j := MonoidHom.id (pt ⟶ H.X)
  have hj : ContMDiff (Chart H) (Chart H) ∞ j := contMDiff_id
  let : Finite j.ker := by
    rw [MonoidHom.ker_eq_bot _ Function.injective_id]
    infer_instance
  have hjd : (homLieHom j hj).toLinearMap = LinearMap.id :=
    congrArg (fun d : Tangent H →ₗ⁅ℝ⁆ Tangent H ↦ d.toLinearMap) (homLieHom_id (I := Chart H))
  have hM_H : B_H ⊓ K_H = Subgroup.centralizer (Q : Set (pt ⟶ H.X)) ⊓ K_H := by
    have heq := borelCompactIntersection_comap_eq_exponentialCentralizer
      T_H hT_H hsplit_H θ_H B_H hA_H j hj b.toSubmodule b hb
      (by rw [hjd, Submodule.map_id])
    simpa only [j, Subgroup.comap_id] using heq
  have heq := comap_inducing_and_compact_eq_on_factor p (realGroupHom_smooth f).continuous B K B_H K_H U Q
    m hm hret (fun x ↦ by
      obtain ⟨u, k, hk⟩ := hUK x
      exact ⟨⟨(u : B_H), ⟨u, u.property, rfl⟩⟩, k, hk⟩)
    hUB hB hK hker hcomm hM_H
  exact ⟨heq.1, heq.2, hM_H⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- On an original simple algebraic factor, the matched simple
rank-one maps identify the full Borel and compact subgroups with the
inverse images of the ambient subgroups. The compact Cartan has its
intrinsic centralizer description and consists of points of square one.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem originalLeviFactor_borel_compact_comaps_of_rankOne
    {E_B E_H : Type*}
    [NormedAddCommGroup E_B] [NormedSpace ℝ E_B] [CompleteSpace E_B] [FiniteDimensional ℝ E_B]
    [NormedAddCommGroup E_H] [NormedSpace ℝ E_H] [CompleteSpace E_H] [FiniteDimensional ℝ E_H]
    (G H : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    [IsAffine H.X.left] [Smooth H.X.hom] [GeometricallyConnected H.X.hom]
    [IsTopologicalGroup (pt ⟶ G.X)] [IsTopologicalGroup (pt ⟶ H.X)]
    [T2Space (pt ⟶ G.X)] [T2Space (pt ⟶ H.X)] [ConnectedSpace (pt ⟶ H.X)]
    [IsKilling ℝ (Tangent H)]
    (T : Subobject G) (T_H : Subobject H)
    (hT : IsClosedSubgroupScheme G T) (hT_H : IsClosedSubgroupScheme H T_H)
    (hSplit : IsSplitTorus ℝ (T : Grp (Over S)))
    (hSplit_H : IsSplitTorus ℝ (T_H : Grp (Over S)))
    (θ : MulAut (pt ⟶ G.X)) (θ_H : MulAut (pt ⟶ H.X))
    (hθ : ContMDiff (Chart G) (Chart G) ∞ θ) (hθi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
    (hs : ContMDiff (Chart H) (Chart H) ∞ θ_H) (hsi : ContMDiff (Chart H) (Chart H) ∞ θ_H.symm)
    (B : Subgroup (pt ⟶ G.X)) (B_H : Subgroup (pt ⟶ H.X))
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G T pt)
    (hA_H : borelThetaIntersection θ_H B_H = subgroupSchemePoints H T_H pt)
    [ChartedSpace E_B B] [LieGroup 𝓘(ℝ, E_B) ∞ B]
    [ChartedSpace E_H B_H] [LieGroup 𝓘(ℝ, E_H) ∞ B_H]
    (hB : ContMDiff 𝓘(ℝ, E_B) (Chart G) ∞ B.subtype)
    (hBH : ContMDiff 𝓘(ℝ, E_H) (Chart H) ∞ B_H.subtype)
    (f : H ⟶ G) [Finite (realGroupHom f).ker]
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    (b : LieSubalgebra ℝ (Tangent H)) [b.IsCartanSubalgebra] [IsTriangularizable ℝ b (Tangent H)]
    (Δ : (IsKilling.rootSystem b).Base) (j : Δ.support → a.root)
    (Y : b) (hY : ∀ α : Δ.support, 0 < α.val.val Y) (Z : a) (hZ : ∀ α, 0 < (j α).val Z)
    (ψ : Δ.support → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent H)
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent G)
    (hψ : ∀ α, ψ α ≠ 0)
    (hψE : ∀ α, ψ α sl2E ∈ rootSpace b (α.val.val : b → ℝ))
    (hψF : ∀ α, ψ α sl2F ∈ rootSpace b (-α.val.val : Weight ℝ b (Tangent H)))
    (hφH : ∀ α, φ α sl2H ∈ a)
    (hφE : ∀ α, φ α sl2E ∈ weightSpace (Tangent G) (α.val : a → ℝ))
    (hψτ : ∀ α X, ψ α (sl2NegativeTranspose X) = mulAutDifferential θ_H hs hsi (ψ α X))
    (hφτ : ∀ α X, φ α (sl2NegativeTranspose X) = mulAutDifferential θ hθ hθi (φ α X))
    (q : Δ.support → RealCoveringGroup.RealSL 2 →* (pt ⟶ H.X))
    (p : a.root → RealCoveringGroup.RealSL 2 →* (pt ⟶ G.X))
    (hq : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart H) ∞ (q α))
    (hdq : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      homLieDifferential (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (J := Chart H) (q α) X = ψ α (sl2TangentLieEquiv X))
    (hdp : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      homLieDifferential (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (J := Chart G) (p α) X = φ α (sl2TangentLieEquiv X))
    (hmaps : ∀ α, (realGroupHom f).comp (q α) = p (j α))
    (hBRange : (homLieHom B.subtype hB).toLinearMap.range =
      a.toSubmodule ⊔ ⨆ α : {α : a.root // 0 < α.val Z}, (rootSpace a α.val.val).toSubmodule)
    (hBHRange : (homLieHom B_H.subtype hBH).toLinearMap.range =
      b.toSubmodule ⊔ ⨆ α : {α : b.root // 0 < α.val Y}, (rootSpace b α.val.val).toSubmodule) :
    let K := cartanFixedSubgroup θ
    let K_H := cartanFixedSubgroup θ_H
    let A := (T : Grp (Over S))
    let A_H := (T_H : Grp (Over S))
    let : IsClosedImmersion T.arrow.hom.hom.left := hT
    let : IsClosedImmersion T_H.arrow.hom.hom.left := hT_H
    let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    let : IsAffine A_H.X.left := isAffine_of_isAffineHom T_H.arrow.hom.hom.left
    let : Smooth A.X.hom := hSplit.smooth
    let : Smooth A_H.X.hom := hSplit_H.smooth
    (homLieDifferential (I := Chart A) (J := Chart G) (realGroupHom T.arrow)).toLinearMap.range =
      a.toSubmodule →
    (homLieDifferential (I := Chart A_H) (J := Chart H) (realGroupHom T_H.arrow)).toLinearMap.range =
      b.toSubmodule →
    ∀ [DiscreteTopology ↥(B ⊓ K)] [DiscreteTopology ↥(B_H ⊓ K_H)] [CompactSpace K_H]
      (m : B →* ↥(B ⊓ K)) (m_H : B_H →* ↥(B_H ⊓ K_H))
      [SimplyConnectedSpace m_H.ker] [LocallyPathConnectedSpace m_H.ker],
      Continuous m → Continuous m_H → (∀ z, m (Subgroup.inclusion inf_le_left z) = z) →
      (∀ z, m_H (Subgroup.inclusion inf_le_left z) = z) →
      (∀ x : pt ⟶ H.X, ∃ u : m_H.ker, ∃ k : K_H,
        ((u : B_H) : pt ⟶ H.X) * (k : pt ⟶ H.X) = x) →
      (realGroupHom f).ker ≤ K_H →
      B.comap (realGroupHom f) = B_H ∧ K.comap (realGroupHom f) = K_H ∧
      B_H ⊓ K_H = Subgroup.centralizer
        (exponentialSubgroup (M := Chart H) b.toSubmodule : Set (pt ⟶ H.X)) ⊓ K_H ∧
      Finite ↥(B_H ⊓ K_H) ∧ ∀ x : ↥(B_H ⊓ K_H), x ^ 2 = 1 := by
  intro K K_H A A_H iT iTH aT aTH sT sTH ha hb _ _ _ m m_H _ _ hm hm_H hret hret_H hUK hker
  let := iT
  let := iTH
  let := aT
  let := aTH
  let := sT
  let := sTH
  let : ConnectedSpace m_H.ker := inferInstance
  obtain ⟨hCartan, hU, hθcomp⟩ := originalLeviFactor_subgroup_images_of_rankOne B_H m_H hm_H
    B hBH hB (realGroupHom f) (realGroupHom_smooth f) θ_H θ hs hsi hθ hθi b Δ Y hY a Z j hZ
    ψ φ hψ hψE hψF hφH hφE hψτ hφτ q p hq hdq hdp hmaps hBHRange.le hBRange.ge
  have hc : realGroupHom (T_H.arrow ≫ f) = (realGroupHom f).comp (realGroupHom T_H.arrow) := by
    apply MonoidHom.ext
    intro x
    change x ≫ (T_H.arrow ≫ f).hom.hom = (x ≫ T_H.arrow.hom.hom) ≫ f.hom.hom
    rw [Grp.comp_hom_hom, Category.assoc]
  have ht : (homLieDifferential (I := Chart A_H) (J := Chart G)
      (realGroupHom (T_H.arrow ≫ f))).toLinearMap.range ≤
      (homLieDifferential (I := Chart A) (J := Chart G) (realGroupHom T.arrow)).toLinearMap.range := by
    rw [ha, hc, homLieDifferential_comp _ _ (realGroupHom_smooth T_H.arrow) (realGroupHom_smooth f)]
    rintro _ ⟨x, rfl⟩
    apply hCartan
    apply hb.le
    exact ⟨x, rfl⟩
  have hK : K_H ≤ K.comap (realGroupHom f) := by
    intro x hx
    exact (DFunLike.congr_fun hθcomp x).symm.trans (congrArg (realGroupHom f) hx)
  obtain ⟨hBc, hKc, hMc⟩ := originalLeviFactor_borel_compact_comaps G H T T_H hT hT_H
    hSplit hSplit_H θ θ_H B B_H hA hA_H f b hb ht m m_H hm hret hret_H hUK hU hK hker
  have hfin := compactCartanIntersection_finite_and_sq_eq_one H T_H hT_H hSplit_H θ_H B_H hA_H
  rw [compactCartanIntersection_eq] at hfin
  exact ⟨hBc, hKc, hMc, hfin.1, hfin.2⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- Compact Cartan containment, the compact Cartan centralizer
description, and the Borel component decomposition on the original
imaginary-parameter Levi, with the given original Levi charts.

Blueprint: unitary_shimura.imaginary_levi_components
-/
theorem originalLevi_ambient_compactCartan_and_components
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    [IsKilling ℝ (Tangent G)]
    (T : Subobject G) (hT : IsGeometricMaximalTorus ℝ ℂ G T)
    (hSplit : IsSplitTorus ℝ (T : Grp (Over S)))
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hθ : ContMDiff (Chart G) (Chart G) ∞ θ)
    (hθi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
    (B : Subgroup (pt ⟶ G.X)) (hB : borelThetaIntersection θ B = subgroupSchemePoints G T pt)
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (Tangent G)]
    (ν : a →ₗ[ℝ] ℂ) (hneg : ∀ x : a, mulAutDifferential θ hθ hθi (x : Tangent G) = -(x : Tangent G)) :
    let A := (T : Grp (Over S))
    let : IsClosedImmersion T.arrow.hom.hom.left := hT.1
    let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    let : Smooth A.X.hom := hSplit.smooth
    (homLieDifferential (I := Chart A) (J := Chart G) (realGroupHom T.arrow)).toLinearMap.range =
      a.toSubmodule →
    let s := lieGroupExp (I := Chart G) (imaginaryParameterElement a ν : Tangent G)
    let L := subgroupSchemePoints G (algebraicRealPointCentralizer G s) pt
    let K := cartanFixedSubgroup θ
    ∀ [ChartedSpace E L] [LieGroup 𝓘(ℝ, E) ∞ L] [IsTopologicalGroup L] [T2Space L]
      (hL : ContMDiff 𝓘(ℝ, E) (Chart G) ∞ L.subtype),
    let d := homLieHom L.subtype hL
    Function.Injective d →
    d.toLinearMap.range = (imaginaryParameterCentralizer a ν).toSubmodule →
    B ⊓ K ≤ L ∧
    (∀ (x y : borelThetaIntersection θ B), Commute (x : pt ⟶ G.X) (y : pt ⟶ G.X)) ∧
    (B.comap L.subtype ⊓ K.comap L.subtype =
      Subgroup.centralizer
        (exponentialSubgroup (M := 𝓘(ℝ, E)) (a.comap d).toSubmodule : Set L) ⊓ K.comap L.subtype) ∧
    ∀ g : L, ∃ b : B.comap L.subtype, ∃ z : Subgroup.connectedComponentOfOne L,
      (b : L) * (z : L) = g := by
  intro A iT aT sT ha s L K _ _ _ _ hL d hdi hdr
  let := iT
  let := aT
  let := sT
  have hComm {x y : pt ⟶ G.X} (hx : x ∈ subgroupSchemePoints G T pt)
      (hy : y ∈ subgroupSchemePoints G T pt) : Commute x y := by
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact (show Commute x' y' from Langlands.Tori.realPoints_mul_comm A hSplit x' y').map
      (realGroupHom T.arrow)
  have hs : s ∈ subgroupSchemePoints G T pt := by
    let v := imaginaryParameterElement a ν
    have hv : (v : Tangent G) ∈ a.toSubmodule := v.property
    rw [← ha] at hv
    obtain ⟨Y, hY⟩ := hv
    let y : pt ⟶ A.X := lieGroupExp (I := Chart A) Y
    exact ⟨y,
      (lieGroupExp_naturality (G := pt ⟶ A.X) (D := pt ⟶ G.X)
        (I := Chart A) (J := Chart G) (realGroupHom T.arrow) (realGroupHom_smooth T.arrow) Y).trans
        (congrArg (lieGroupExp (I := Chart G)) hY)⟩
  have hM : B ⊓ K ≤ L := by
    intro x hx
    have hxT : x ∈ subgroupSchemePoints G T pt :=
      hB ▸ (show x ∈ compactCartanIntersection θ B from (compactCartanIntersection_eq θ B).symm ▸ hx).1
    change x ∈ subgroupSchemePoints G (algebraicRealPointCentralizer G s) pt
    rw [subgroupSchemePoints_algebraicRealPointCentralizer, Subgroup.mem_centralizer_iff]
    intro y hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact (hComm hs hxT).eq
  obtain ⟨_, e, he⟩ := exists_cartanEquiv_imaginaryParameterLevi a ν d hdi hdr
  have hmap : (a.comap d).toSubmodule.map d.toLinearMap = a.toSubmodule := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      let y := e.symm ⟨x, hx⟩
      exact ⟨y, y.property, (he y).trans (congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩))⟩
  let : Finite L.subtype.ker := by
    rw [MonoidHom.ker_eq_bot _ L.subtype_injective]
    infer_instance
  exact ⟨hM, fun x y ↦ hComm (hB ▸ x.property) (hB ▸ y.property),
    borelCompactIntersection_comap_eq_exponentialCentralizer T hT.1 hSplit θ B hB L.subtype hL
      (a.comap d).toSubmodule a ha hmap,
    exists_originalRealLevi_borel_mul_identityComponent G T hT hSplit ϑ hϑ θ hreal hc hθ hθi B hB
      a (imaginaryParameterElement a ν) (hneg _) ha⟩

end Langlands.RealCoveringGroups
