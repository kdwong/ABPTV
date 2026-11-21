import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviFactorIdentityComponent
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicAdjointGraph
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanInvolutionIdeals
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringExponentialFactors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSplitCentralFactor
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OpenSubgroupInductionRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealPointsSmoothMatrixRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveFactorTangent

/-! # Isogenies to the connected algebraic factors of a Levi -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups LieGroups LieAlgebra
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "RP" G:arg => (S ⟶ (Grp.X G))
local notation "Chart" G:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (RP G)

local instance leviIsogenyOver (G : Grp (Over (Spec R))) : G.X.left.Over (Spec R) :=
  ⟨G.X.hom⟩

local instance leviIsogenyGrp (G : Grp (Over (Spec R))) : GrpObj (G.X.left.asOver (Spec R)) :=
  G.grp

local instance leviIsogenyTopology (G : Grp (Over (Spec R))) : TopologicalSpace (RP G) :=
  realPointsTopology G.X.left

local instance leviIsogenySmooth (G : Grp (Over (Spec R))) [h : Smooth G.X.hom] :
    Smooth (G.X.left ↘ Spec R) := h

local instance leviIsogenyConnected (G : Grp (Over (Spec R)))
    [h : GeometricallyConnected G.X.hom] : GeometricallyConnected (G.X.left ↘ Spec R) := h

local instance leviIsogenyCharts (G : Grp (Over (Spec R))) [IsAffine G.X.left]
    [Smooth G.X.hom] : ChartedSpace (Fin (realPointsDimension G.X.left) → ℝ) (RP G) :=
  realPointsChartedSpace G.X.left

local instance leviIsogenyLieGroup (G : Grp (Over (Spec R))) [IsAffine G.X.left]
    [Smooth G.X.hom] : LieGroup (Chart G) ∞ (RP G) :=
  realPoints_lieGroup G.X.left

local instance leviIsogenyT2 (G : Grp (Over (Spec R))) [IsAffine G.X.left] :
    T2Space (RP G) := realPoints_t2Space G.X.left

local instance leviIsogenyRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance leviIsogenyTopologicalGroup (Q : Grp (Over (Spec R)))
    [IsAffine Q.X.left] : IsTopologicalGroup (RP Q) :=
  realPoints_isTopologicalGroup (G := Q.X.left)

set_option backward.isDefEq.respectTransparency false in
/-- The real-point map from a simple factor to a Levi, obtained by
postcomposing a central isogeny with a closed immersion, has central
kernel.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem realGroupHom_ker_le_center_of_centralIsogeny_comp
    {H Q M : Grp (Over (Spec R))} (f : H ⟶ Q) (i : Q ⟶ M)
    (hi : IsClosedImmersion i.hom.hom.left) :
    letI : f.hom.hom.left.IsOver (Spec R) := ⟨Over.w f.hom.hom⟩
    letI : IsMonHom (f.hom.hom.left.asOver (Spec R)) :=
      inferInstanceAs (IsMonHom f.hom.hom)
    IsCentralIsogeny («S» := Spec R) f.hom.hom.left →
      (realGroupHom (f ≫ i)).ker ≤ Subgroup.center (RP H) := by
  dsimp only
  intro hf
  let _ := hi
  let : Mono i.hom.hom := Over.mono_of_mono_left i.hom.hom
  have hii : Function.Injective (realGroupHom i) := fun _ _ h ↦ (cancel_mono i.hom.hom).mp h
  have hcomp : (realGroupHom i).comp (realGroupHom f) = realGroupHom (f ≫ i) := by
    apply MonoidHom.ext
    intro x
    change (x ≫ f.hom.hom) ≫ i.hom.hom = x ≫ (f ≫ i).hom.hom
    rw [Category.assoc, Grp.comp_hom_hom]
  rw [← hcomp, MonoidHom.ker_comp_of_injective _ _ hii]
  exact hf.2.2.2 S

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1900000 in
attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup in
/-- The original factor isogeny, restricted to its real identity
component, has finite central kernel, prescribed tangent image,
and image the connected immersed subgroup of that ideal.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem originalLevi_connectedFactor_of_centralIsogeny
    (H Q M : Grp (Over (Spec R)))
    [IsAffine H.X.left] [Smooth H.X.hom] [IsAffine M.X.left] [Smooth M.X.hom]
    (f : H ⟶ Q) (i : Q ⟶ M) (hi : IsClosedImmersion i.hom.hom.left)
    (I : LieIdeal ℝ (derivedSeries ℝ (Tangent M) 1))
    (hdi : Function.Injective
      (homLieDifferential (I := Chart H) (J := Chart M) (realGroupHom (f ≫ i))))
    (hd : (homLieDifferential (I := Chart H) (J := Chart M) (realGroupHom (f ≫ i))).toLinearMap.range =
      (I.toLieSubalgebra.map (derivedSeries ℝ (Tangent M) 1).incl).toSubmodule) :
    letI : f.hom.hom.left.IsOver (Spec R) := ⟨Over.w f.hom.hom⟩
    letI : IsMonHom (f.hom.hom.left.asOver (Spec R)) := inferInstanceAs (IsMonHom f.hom.hom)
    IsCentralIsogeny («S» := Spec R) f.hom.hom.left →
    let H₀ := Subgroup.connectedComponentOfOne (RP H)
    let : LocallyConnectedSpace (RP H) :=
      ChartedSpace.locallyConnectedSpace (Fin (realPointsDimension H.X.left) → ℝ) (RP H)
    let : Fact (IsOpen (H₀ : Set (RP H))) := ⟨isOpen_connectedComponent⟩
    Finite (Subgroup.center H₀) →
    let g₀ := (realGroupHom (f ≫ i)).comp H₀.subtype
    ∃ hs : ContMDiff (Chart H) (Chart M) ∞ g₀,
      Function.Injective (homLieHom g₀ hs) ∧
      (homLieHom g₀ hs).toLinearMap.range =
        (I.toLieSubalgebra.map (derivedSeries ℝ (Tangent M) 1).incl).toSubmodule ∧
      Finite g₀.ker ∧ g₀.ker ≤ Subgroup.center H₀ ∧
      g₀.range = lieSubalgebraSubgroup (I.toLieSubalgebra.map (derivedSeries ℝ (Tangent M) 1).incl) := by
  intro hf H₀ hLC hOpen hfin g₀
  let := hLC
  let := hOpen
  let O : TopologicalSpace.Opens (RP H) := ⟨(H₀ : Set (RP H)), hOpen.out⟩
  have hsub : ContMDiff (Chart H) (Chart H) ∞ (H₀.subtype : H₀ → RP H) :=
    contMDiff_subtype_val (U := O)
  let g := realGroupHom (f ≫ i)
  have hg : ContMDiff (Chart H) (Chart M) ∞ g := realGroupHom_smooth (f ≫ i)
  have hs : ContMDiff (Chart H) (Chart M) ∞ g₀ := hg.comp hsub
  let d := homLieDifferential (I := Chart H) (J := Chart M) g
  let e := homLieDifferential (I := Chart H) (J := Chart H) H₀.subtype
  have he : Function.Bijective e := bijective_homLieDifferential_openSubgroup (Chart H) H₀
  have hcomp : homLieDifferential (I := Chart H) (J := Chart M) g₀ = d.comp e :=
    homLieDifferential_comp H₀.subtype g hsub hg
  have hker := realGroupHom_ker_le_center_of_centralIsogeny_comp f i hi hf
  have hcenter : g₀.ker ≤ Subgroup.center H₀ := by
    intro x hx
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply Subtype.ext
    exact (Subgroup.mem_center_iff.mp (hker (show (x : RP H) ∈ g.ker from hx))) (y : RP H)
  let : Finite (Subgroup.center H₀) := hfin
  have hfinite : Finite g₀.ker :=
    Finite.of_injective (Subgroup.inclusion hcenter) (Subgroup.inclusion_injective hcenter)
  refine ⟨hs, ?_, ?_, hfinite, hcenter, ?_⟩
  · change Function.Injective (homLieDifferential (I := Chart H) (J := Chart M) g₀)
    rw [hcomp]
    exact hdi.comp he.injective
  · change (homLieDifferential (I := Chart H) (J := Chart M) g₀).toLinearMap.range = _
    rw [hcomp, ← hd]
    ext Y
    constructor
    · rintro ⟨X, hX⟩
      exact ⟨e X, hX⟩
    · rintro ⟨X, hX⟩
      obtain ⟨Z, rfl⟩ := he.surjective X
      exact ⟨Z, hX⟩
  · have hgroup : g₀.range = H₀.map g := by
      ext x
      exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, y.property, hy⟩, fun ⟨y, hy, hx⟩ ↦ ⟨⟨y, hy⟩, hx⟩⟩
    exact hgroup.trans (map_realPoints_connectedComponentOfOne_eq_derivedIdealSubgroup M H (f ≫ i) I hd)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- An isomorphism from the Lie algebra of an algebraically simply connected
group to a derived Levi ideal induces a central isogeny onto the smooth
geometrically connected algebraic subgroup of the ideal. Its composite
with the Levi inclusion has the prescribed differential and maps the real
identity component onto the connected immersed subgroup of the ideal.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_leviFactorCentralIsogeny_of_lieEquiv
    (M Q H : Grp (Over (Spec R))) [IsAffine M.X.left] [Smooth M.X.hom]
    [IsAffine Q.X.left] [Smooth Q.X.hom] [GeometricallyConnected Q.X.hom]
    [IsAffine H.X.left] [Smooth H.X.hom] [GeometricallyConnected H.X.hom]
    [HasCentralRadical ℝ (Tangent M)]
    (hH : IsAlgebraicallySimplyConnected ℝ H.X.left)
    (i : Q ⟶ M) (hi : IsClosedImmersion i.hom.hom.left)
    (I : LieIdeal ℝ (derivedSeries ℝ (Tangent M) 1))
    (hRange : (homLieDifferential (I := Chart Q) (J := Chart M) (realGroupHom i)).toLinearMap.range =
      (I.toLieSubalgebra.map (derivedSeries ℝ (Tangent M) 1).incl).toSubmodule)
    (e : Tangent H ≃ₗ⁅ℝ⁆ I) :
    ∃ f : H ⟶ Q,
      letI : f.hom.hom.left.IsOver (Spec R) := ⟨Over.w f.hom.hom⟩
      letI : IsMonHom (f.hom.hom.left.asOver (Spec R)) :=
        inferInstanceAs (IsMonHom f.hom.hom)
      Etale f.hom.hom.left ∧ IsCentralIsogeny («S» := Spec R) f.hom.hom.left ∧
      (∀ x : Tangent H, homLieDifferential (I := Chart H) (J := Chart M) (realGroupHom (f ≫ i)) x =
        (((e x : I) : derivedSeries ℝ (Tangent M) 1) : Tangent M)) ∧
      (Subgroup.connectedComponentOfOne (RP H)).map (realGroupHom (f ≫ i)) =
        lieSubalgebraSubgroup (I.toLieSubalgebra.map (derivedSeries ℝ (Tangent M) 1).incl) := by
  obtain ⟨u, hu⟩ := exists_lieEquiv_derivedIdeal_of_closedImmersion_differential_range M Q i hi I hRange
  let : FiniteDimensional ℝ (Tangent M) :=
    inferInstanceAs (FiniteDimensional ℝ (Fin (realPointsDimension M.X.left) → ℝ))
  let : IsKilling ℝ (derivedSeries ℝ (Tangent M) 1) := isKilling_derivedSeries
  let : IsKilling ℝ I := isKilling_ideal I
  let : IsKilling ℝ (Tangent Q) := LieAlgebra.isKilling_of_equiv u.symm
  let : FiniteDimensional ℝ (Tangent Q) :=
    inferInstanceAs (FiniteDimensional ℝ (Fin (realPointsDimension Q.X.left) → ℝ))
  obtain ⟨f, hf, hc, hd⟩ :=
    exists_etale_centralIsogeny_with_tangentLieEquiv H Q hH (e.trans u.symm) (center_eq_bot ℝ _)
  have hcomp : (realGroupHom i).comp (realGroupHom f) = realGroupHom (f ≫ i) := by
    apply MonoidHom.ext
    intro x
    change (x ≫ f.hom.hom) ≫ i.hom.hom = x ≫ (f ≫ i).hom.hom
    rw [Category.assoc, Grp.comp_hom_hom]
  have he (x : Tangent H) : homLieDifferential (I := Chart H) (J := Chart M)
      (realGroupHom (f ≫ i)) x = (((e x : I) : derivedSeries ℝ (Tangent M) 1) : Tangent M) := by
    rw [← hcomp, homLieDifferential_comp (realGroupHom f) (realGroupHom i)
      (realGroupHom_smooth f) (realGroupHom_smooth i), ContinuousLinearMap.comp_apply, hd]
    simpa only [LieEquiv.trans_apply, u.apply_symm_apply] using (hu ((e.trans u.symm) x)).symm
  refine ⟨f, hf, hc, he, ?_⟩
  have hrange : (homLieDifferential (I := Chart H) (J := Chart M)
      (realGroupHom (f ≫ i))).toLinearMap.range =
      (I.toLieSubalgebra.map (derivedSeries ℝ (Tangent M) 1).incl).toSubmodule := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      change homLieDifferential (I := Chart H) (J := Chart M) (realGroupHom (f ≫ i)) x ∈ _
      rw [he]
      exact ⟨(e x).val, (e x).property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy⟩ := e.surjective ⟨x, hx⟩
      exact ⟨y, (he y).trans (congrArg (fun z : I ↦ ((z.val : derivedSeries ℝ (Tangent M) 1) :
        Tangent M)) hy)⟩
  exact map_realPoints_connectedComponentOfOne_eq_derivedIdealSubgroup M H (f ≫ i) I hrange

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup in
attribute [local instance] realVectorGroupChartedSpace realVectorGroupLieGroup in
/-- The multiplication of the positive center and the connected simple
factor maps is a finite central covering of the identity component of
the real Levi.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_linearLevi_connected_product_of_simpleIdeals
    {J L E_L Z A : Type} [Fintype J] [DecidableEq J]
    [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L]
    [NormedAddCommGroup E_L] [NormedSpace ℝ E_L] [FiniteDimensional ℝ E_L] [CompleteSpace E_L]
    [ChartedSpace E_L L] [LieGroup 𝓘(ℝ, E_L) ∞ L]
    [HasCentralRadical ℝ (GroupLieAlgebra 𝓘(ℝ, E_L) L)]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [CompleteSpace Z]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (r : L →* Aˣ) (hrs : ContMDiff 𝓘(ℝ, E_L) 𝓘(ℝ, A) ∞ r) (hri : Function.Injective r)
    (p : Multiplicative Z →* L) (hp : ContMDiff 𝓘(ℝ, Z) 𝓘(ℝ, E_L) ∞ p)
    (hpi : Function.Injective p) (hpd : Function.Injective (homLieHom p hp))
    {H E_H : J → Type}
    [∀ j, Group (H j)] [∀ j, TopologicalSpace (H j)] [∀ j, IsTopologicalGroup (H j)]
    [∀ j, T2Space (H j)]
    [∀ j, NormedAddCommGroup (E_H j)] [∀ j, NormedSpace ℝ (E_H j)]
    [∀ j, FiniteDimensional ℝ (E_H j)] [∀ j, CompleteSpace (E_H j)]
    [∀ j, ChartedSpace (E_H j) (H j)] [∀ j, LieGroup 𝓘(ℝ, E_H j) ∞ (H j)] :
    let 𝔩 := GroupLieAlgebra 𝓘(ℝ, E_L) L
    let D := derivedSeries ℝ 𝔩 1
    let T j := Subgroup.connectedComponentOfOne (H j)
    let S₀ := Subgroup.connectedComponentOfOne L
    let : ∀ j, LocallyConnectedSpace (H j) :=
      fun j ↦ ChartedSpace.locallyConnectedSpace (E_H j) (H j)
    let : ∀ j, Fact (IsOpen (T j : Set (H j))) := fun _ ↦ ⟨isOpen_connectedComponent⟩
    ∀ (index : J ≃ {I : LieIdeal ℝ D // IsAtom I}) (g₀ : ∀ j, T j →* L)
      (hgs : ∀ j, ContMDiff 𝓘(ℝ, E_H j) 𝓘(ℝ, E_L) ∞ (g₀ j)),
    (homLieHom p hp).toLinearMap.range = (center ℝ 𝔩).toSubmodule →
    (∀ j, Function.Injective (homLieHom (g₀ j) (hgs j))) →
    (∀ j, (homLieHom (g₀ j) (hgs j)).toLinearMap.range =
      (index j).val.toSubmodule.map D.incl.toLinearMap) →
    (∀ j, Finite (g₀ j).ker) → (∀ j, Finite (Subgroup.center (T j))) →
    ∃ q : (Multiplicative Z × (∀ j, T j)) →* S₀,
      Function.Surjective q ∧ IsCoveringMap (q : _ → S₀) ∧ Finite q.ker ∧
      q.ker ≤ Subgroup.center (Multiplicative Z × (∀ j, T j)) ∧
      (∀ z, (q (z, 1) : L) = p z) ∧
      ∀ j (x : T j), (q (1, Pi.mulSingle j x) : L) = g₀ j x := by
  classical
  intro 𝔩 D T S₀ hLC hOpen index g₀ hgs hpR hgi hgR hgker hfin
  let := hLC
  let := hOpen
  let : FiniteDimensional ℝ 𝔩 := inferInstanceAs (FiniteDimensional ℝ E_L)
  let ideal (k : Option J) := k.elim (center ℝ 𝔩).toSubmodule
    (fun j ↦ (index j).val.toSubmodule.map D.incl.toLinearMap)
  have hsum : iSupIndep ideal ∧ (⨆ k, ideal k) = ⊤ ∧
      Pairwise (fun i j ↦ ∀ X ∈ ideal i, ∀ Y ∈ ideal j, ⁅X, Y⁆ = 0) := by
    have h := factorIdeal_comap_direct_sum (LieEquiv.refl : 𝔩 ≃ₗ⁅ℝ⁆ 𝔩) index
    change iSupIndep (fun k ↦ (ideal k).comap LinearMap.id) ∧
      (⨆ k, (ideal k).comap LinearMap.id) = ⊤ ∧
      Pairwise (fun i j ↦ ∀ X ∈ (ideal i).comap LinearMap.id,
        ∀ Y ∈ (ideal j).comap LinearMap.id, ⁅X, Y⁆ = 0) at h
    simpa only [Submodule.comap_id] using h
  let C := Multiplicative Z
  let : IsTopologicalGroup C := topologicalGroup_of_lieGroup 𝓘(ℝ, Z) ∞
  let : ConnectedSpace C := inferInstanceAs (ConnectedSpace Z)
  let (j : J) : ConnectedSpace (T j) := isConnected_iff_connectedSpace.mp
    (isConnected_connectedComponent (x := (1 : H j)))
  let E (k : Option J) := k.elim Z E_H
  let F (k : Option J) := k.elim C (fun j ↦ ↥(T j))
  let (k : Option J) : NormedAddCommGroup (E k) := by cases k <;> dsimp [E] <;> infer_instance
  let (k : Option J) : NormedSpace ℝ (E k) := by cases k <;> dsimp [E] <;> infer_instance
  let (k : Option J) : CompleteSpace (E k) := by cases k <;> dsimp [E] <;> infer_instance
  let (k : Option J) : FiniteDimensional ℝ (E k) := by cases k <;> dsimp [E] <;> infer_instance
  let (k : Option J) : Group (F k) := by cases k <;> dsimp [F, C] <;> infer_instance
  let (k : Option J) : TopologicalSpace (F k) := by cases k <;> dsimp [F, C] <;> infer_instance
  let (k : Option J) : IsTopologicalGroup (F k) := by cases k <;> dsimp [F, C] <;> infer_instance
  let (k : Option J) : ChartedSpace (E k) (F k) := by cases k <;> dsimp [E, F, C] <;> infer_instance
  let (k : Option J) : LieGroup 𝓘(ℝ, E k) ∞ (F k) := by cases k <;> dsimp [E, F, C] <;> infer_instance
  let (k : Option J) : T2Space (F k) := by cases k <;> dsimp [F, C] <;> infer_instance
  let (k : Option J) : ConnectedSpace (F k) := by cases k <;> dsimp [F, C] <;> infer_instance
  let g (k : Option J) : F k →* L := Option.casesOn k p g₀
  have hg (k : Option J) : ContMDiff 𝓘(ℝ, E k) 𝓘(ℝ, E_L) ∞ (g k) := by
    cases k with
    | none => exact hp
    | some j => exact hgs j
  have hk (k : Option J) : Finite (g k).ker := by
    cases k with
    | none =>
      have hk₀ (x : (g none).ker) : (x : F none) = 1 := hpi (x.property.trans p.map_one.symm)
      exact Finite.of_injective (fun _ : (g none).ker ↦ ()) (fun x y _ ↦
        Subtype.ext ((hk₀ x).trans (hk₀ y).symm))
    | some j => exact hgker j
  have hcent (k : Option J) (hne : k ≠ none) : Finite (Subgroup.center (F k)) := by
    cases k with
    | none => exact (hne rfl).elim
    | some j => exact hfin j
  let d (k : Option J) := homLieHom (g k) (hg k)
  have hInjective (k : Option J) : Function.Injective (d k) := by
    cases k with
    | none => exact hpd
    | some j => exact hgi j
  have hrange : (fun k ↦ (d k).toLinearMap.range) = ideal := by
    funext k
    cases k with
    | none => exact hpR
    | some j => exact hgR j
  let π := MonoidHom.id L
  have hπ : IsCoveringMap (π : L → L) :=
    isCoveringMap_hom_of_isLocalHomeomorph π (Homeomorph.refl _).isLocalHomeomorph Function.surjective_id
  obtain ⟨hpair, q₀, hq₀, hqSurj, hqCover, hqFin, hqCent⟩ :=
    exists_finiteCentralCover_connectedComponent_of_factor_product π hπ contMDiff_id r hrs hri
      g hg hk none hpi hcent hInjective (hrange.symm ▸ hsum.1) (hrange.symm ▸ hsum.2.1) (hrange.symm ▸ hsum.2.2)
  let e : (C × (∀ j, T j)) ≃* (∀ k, F k) :=
    { Equiv.piOptionEquivProd.symm with
      map_mul' := fun x y ↦ funext fun k ↦ by cases k <;> rfl }
  let eTop : (C × (∀ j, T j)) ≃ₜ (∀ k, F k) :=
    { e.toEquiv with
      continuous_toFun := continuous_pi (fun k ↦ by
        cases k with
        | none => exact continuous_fst
        | some j => exact (continuous_apply j).comp continuous_snd)
      continuous_invFun := (continuous_apply none).prodMk
        (continuous_pi fun j ↦ continuous_apply (some j)) }
  let q := q₀.comp e.toMonoidHom
  have hcover : IsCoveringMap (q : _ → S₀) := hqCover.comp_homeomorph eTop
  let : Finite q₀.ker := hqFin
  let jKer : q.ker → q₀.ker := fun x ↦ ⟨e (x : C × (∀ j, T j)), x.property⟩
  have hcenter : q.ker ≤ Subgroup.center (C × (∀ j, T j)) := by
    intro x hx
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply e.injective
    rw [map_mul, map_mul]
    exact (Subgroup.mem_center_iff.mp (hqCent (show e x ∈ q₀.ker from hx))) (e y)
  refine ⟨q, hqSurj.comp e.surjective, hcover,
    Finite.of_injective jKer (fun x y h ↦ Subtype.ext (e.injective (congrArg Subtype.val h))),
    hcenter, ?_, ?_⟩
  · intro z
    have hz : e (z, 1) = Pi.mulSingle (M := F) none z := by
      funext k
      cases k with
      | none => exact (Pi.mulSingle_eq_same (M := F) none z).symm
      | some j => exact (Pi.mulSingle_eq_of_ne (M := F) (show some j ≠ none by simp) z).symm
    change (q₀ (e (z, 1)) : L) = p z
    rw [hz]
    exact (DFunLike.congr_fun hq₀ (Pi.mulSingle none z)).trans
      (MonoidHom.noncommPiCoprod_mulSingle g (hcomm := hpair) none z)
  · intro j x
    have hsingle : e (1, Pi.mulSingle j x) = Pi.mulSingle (M := F) (some j) x := by
      funext k
      cases k with
      | none => exact (Pi.mulSingle_eq_of_ne (M := F) (show none ≠ some j by simp) x).symm
      | some l =>
        change Pi.mulSingle (M := fun k ↦ ↥(T k)) j x l = Pi.mulSingle (M := F) (some j) x (some l)
        by_cases he : j = l
        · subst l
          exact (Pi.mulSingle_eq_same (M := fun k ↦ ↥(T k)) j x).trans
            (Pi.mulSingle_eq_same (M := F) (some j) x).symm
        · rw [Pi.mulSingle_eq_of_ne (M := fun k ↦ ↥(T k)) (Ne.symm he),
            Pi.mulSingle_eq_of_ne (M := F) (show some l ≠ some j from fun h ↦ he (Option.some.inj h.symm))]
    change (q₀ (e (1, Pi.mulSingle j x)) : L) = g₀ j x
    rw [hsingle]
    exact (DFunLike.congr_fun hq₀ (Pi.mulSingle (some j) x)).trans
      (MonoidHom.noncommPiCoprod_mulSingle g (hcomm := hpair) (some j) x)


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4400000 in
open scoped Matrix.Norms.Operator in
attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup in
attribute [local instance] realVectorGroupChartedSpace realVectorGroupLieGroup in
/-- The prescribed central and simple factor maps multiply to a finite
central covering of the original real Levi identity component.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_originalLevi_real_connected_product_of_component_isogenies
    (M : Grp (Over (Spec R))) [IsAffine M.X.left] [Smooth M.X.hom]
    [HasCentralRadical ℝ (Tangent M)]
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [CompleteSpace Z]
    (p : Multiplicative Z →* RP M) (hp : ContMDiff 𝓘(ℝ, Z) (Chart M) ∞ p)
    (hpi : Function.Injective p) (hpd : Function.Injective (homLieHom p hp))
    (hpR : (homLieHom p hp).toLinearMap.range = (center ℝ (Tangent M)).toSubmodule) :
    let D := derivedSeries ℝ (Tangent M) 1
    let J := {I : LieIdeal ℝ D // IsAtom I}
    ∀ (H Q : J → Grp (Over (Spec R))) [∀ j, IsAffine (H j).X.left] [∀ j, Smooth (H j).X.hom]
      (f : ∀ j, H j ⟶ Q j) (i : ∀ j, Q j ⟶ M)
      (_ : ∀ j, IsClosedImmersion (i j).hom.hom.left)
      (_ : ∀ j,
        letI : (f j).hom.hom.left.IsOver (Spec R) := ⟨Over.w (f j).hom.hom⟩
        letI : IsMonHom ((f j).hom.hom.left.asOver (Spec R)) :=
          inferInstanceAs (IsMonHom (f j).hom.hom)
        IsCentralIsogeny («S» := Spec R) (f j).hom.hom.left)
      (_ : ∀ j, Function.Injective
        (homLieDifferential (I := Chart (H j)) (J := Chart M) (realGroupHom (f j ≫ i j))))
      (_ : ∀ j, (homLieDifferential (I := Chart (H j)) (J := Chart M)
        (realGroupHom (f j ≫ i j))).toLinearMap.range =
        (j.val.toLieSubalgebra.map D.incl).toSubmodule)
      (_ : ∀ j, Finite (Subgroup.center (Subgroup.connectedComponentOfOne (RP (H j))))),
    let H₀ (j : J) := Subgroup.connectedComponentOfOne (RP (H j))
    let L₀ := Subgroup.connectedComponentOfOne (RP M)
    let : DecidableEq J := Classical.decEq J
    ∃ q : (Multiplicative Z × (∀ j, H₀ j)) →* L₀,
      Function.Surjective q ∧ IsCoveringMap (q : _ → L₀) ∧ Finite q.ker ∧
      q.ker ≤ Subgroup.center (Multiplicative Z × (∀ j, H₀ j)) ∧
      (∀ z, (q (z, 1) : RP M) = p z) ∧
      ∀ j (x : H₀ j), (q (1, Pi.mulSingle j x) : RP M) = realGroupHom (f j ≫ i j) (x : RP (H j)) := by
  classical
  intro D J H Q _ _ f i hi hf hdi hd hfin H₀ L₀ _
  let : FiniteDimensional ℝ (Tangent M) :=
    inferInstanceAs (FiniteDimensional ℝ (Fin (realPointsDimension M.X.left) → ℝ))
  obtain ⟨hJ, _, _, _⟩ :=
    center_and_derived_simpleIdeals_direct_sum (L := Tangent M)
  let : Finite J := hJ
  let : Fintype J := Fintype.ofFinite J
  let model (j : J) := Fin (realPointsDimension (H j).X.left) → ℝ
  let (j : J) : LocallyConnectedSpace (RP (H j)) :=
    ChartedSpace.locallyConnectedSpace (model j) (RP (H j))
  let (j : J) : Fact (IsOpen (H₀ j : Set (RP (H j)))) := ⟨isOpen_connectedComponent⟩
  let g₀ (j : J) := (realGroupHom (f j ≫ i j)).comp (H₀ j).subtype
  have hfactor (j : J) := originalLevi_connectedFactor_of_centralIsogeny
    (H j) (Q j) M (f j) (i j) (hi j) j.val (hdi j) (hd j) (hf j) (hfin j)
  choose hgs hgi hgR hgker _ _ using hfactor
  obtain ⟨n, r, hri, hrs⟩ := exists_faithful_smooth_realMatrixRepresentation M
  exact exists_linearLevi_connected_product_of_simpleIdeals r hrs hri p hp hpi hpd
    (H := fun j ↦ RP (H j)) (E_H := model) (Equiv.refl J) g₀ hgs hpR hgi hgR hgker hfin

end Langlands.RealCoveringGroups
