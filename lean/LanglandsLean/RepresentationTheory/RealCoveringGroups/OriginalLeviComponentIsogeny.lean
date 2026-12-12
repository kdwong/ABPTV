import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviComponentRootHoms
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviCompactCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviIdealClosure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviFactorConjugation
import TauCeti.Algebra.Lie.Solvable.Basic

/-! # Isogeny of a prescribed split group onto a factor of the original Levi -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori LieGroups LieAlgebra LieModule
open scoped CategoryTheory.MonObj MonoidalCategory ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "RP" G:arg => (S ⟶ (Grp.X G))
local notation "Chart" G:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (RP G)

attribute [local instance] RealGroupPoints.over RealGroupPoints.groupObject RealGroupPoints.topology
  RealGroupPoints.smooth

local instance originalComponentIsogenyConnected (G : Grp (Over (Spec R)))
    [h : GeometricallyConnected G.X.hom] : GeometricallyConnected (G.X.left ↘ Spec R) := h

local instance originalComponentIsogenyAlgebraicGroup (G : Grp (Over (Spec R)))
    [IsAffine G.X.left] [Smooth G.X.hom] : IsAlgebraicGroup G.X.left (Spec R) := by
  let : IsAffineHom (G.X.left ↘ Spec R) := isAffineHom_of_isAffine _
  infer_instance

attribute [local instance] RealGroupPoints.charts RealGroupPoints.lieGroup RealGroupPoints.hausdorff

local instance originalComponentIsogenyRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨ENat.LEInfty.minSmoothness_le_infty⟩

attribute [local instance] RealGroupPoints.topologicalGroup

local notation "SL" => RealCoveringGroup.RealSL 2
local notation "IS" => 𝓘(ℝ, ℝ × ℝ × ℝ)
local notation "sl" => SpecialLinear.sl (Fin 2) ℝ

private theorem exists_derivedSimpleIdealIndex_of_equiv
    {ι₀ J L : Type*} [LieRing J] [LieAlgebra ℝ J] [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ J] [HasCentralRadical ℝ J] [FiniteDimensional ℝ L]
    (r : J ≃ₗ⁅ℝ⁆ L) (index : ι₀ ≃ {I : LieIdeal ℝ (derivedSeries ℝ J 1) // IsAtom I}) :
    let D_J := derivedSeries ℝ J 1
    let D_L := derivedSeries ℝ L 1
    HasCentralRadical ℝ L ∧ ∃ indexL : ι₀ ≃ {I : LieIdeal ℝ D_L // IsAtom I},
      ∀ i, ((index i).val.toSubmodule.map D_J.incl.toLinearMap).map r.toLinearEquiv.toLinearMap =
        (indexL i).val.toSubmodule.map D_L.incl.toLinearMap := by
  intro D_J D_L
  obtain ⟨rD, hrD⟩ := exists_derivedSeries_lieEquiv_of_lieEquiv r 1
  let : IsKilling ℝ D_J := isKilling_derivedSeries
  let : HasTrivialRadical ℝ D_L := LieAlgebra.hasTrivialRadical_of_equiv rD
  let ord : LieIdeal ℝ D_J ≃o LieIdeal ℝ D_L := OrderIso.ofHomInv
    ⟨LieIdeal.comap rD.symm.toLieHom, LieIdeal.comap_mono (f := rD.symm.toLieHom)⟩
    ⟨LieIdeal.comap rD.toLieHom, LieIdeal.comap_mono (f := rD.toLieHom)⟩
    (by
      apply DFunLike.ext
      intro I
      ext X
      change rD (rD.symm X) ∈ I ↔ X ∈ I
      rw [rD.apply_symm_apply])
    (by
      apply DFunLike.ext
      intro I
      ext X
      change rD.symm (rD X) ∈ I ↔ X ∈ I
      rw [rD.symm_apply_apply])
  let indexL := index.trans (ord.toEquiv.subtypeEquiv (fun I ↦ (ord.isAtom_iff I).symm))
  have hcomp : r.toLinearEquiv.toLinearMap.comp D_J.incl.toLinearMap =
      D_L.incl.toLinearMap.comp rD.toLinearEquiv.toLinearMap :=
    LinearMap.ext fun X ↦ (hrD X).symm
  refine ⟨hasCentralRadical_of_hasTrivialRadical_derivedSeries, indexL, fun i ↦ ?_⟩
  change _ = ((index i).val.toSubmodule.comap rD.symm.toLinearEquiv.toLinearMap).map D_L.incl.toLinearMap
  rw [← Submodule.map_comp, hcomp, Submodule.map_comp, Submodule.map_equiv_eq_comap_symm] <;> rfl

set_option backward.isDefEq.respectTransparency false in
private theorem originalLeviClosedSubgroup_differential_injective
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
    (L : Subobject G) [IsAffine (L : Grp (Over (Spec R))).X.left]
    [Smooth (L : Grp (Over (Spec R))).X.hom] (hL : IsClosedSubgroupScheme G L) :
    Function.Injective (homLieHom (realGroupHom L.arrow) (realGroupHom_smooth L.arrow)) := by
  let i := L.arrow.hom.hom.left
  let : i.IsOver (Spec R) := ⟨L.arrow.hom.hom.w⟩
  let : IsMonHom (i.asOver (Spec R)) := inferInstanceAs (IsMonHom L.arrow.hom.hom)
  let : IsClosedImmersion i := hL
  exact injective_mfderiv_realPointsMap_one (L : Grp (Over (Spec R))).X.left i

private theorem realGroupHom_comp_levi {A B C : Grp (Over (Spec R))}
    (f : A ⟶ B) (g : B ⟶ C) :
    (realGroupHom g).comp (realGroupHom f) = realGroupHom (f ≫ g) := by
  apply MonoidHom.ext
  intro x
  change (x ≫ f.hom.hom) ≫ g.hom.hom = x ≫ (f ≫ g).hom.hom
  rw [Category.assoc, Grp.comp_hom_hom]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 22000000 in
/-- The prescribed algebraic component maps give the exact original
simple Borel and compact subgroups, and lift the action of the ambient
compact Cartan. All these assertions use the same component maps and
the same simple-root identifications.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_originalLevi_componentMaps_with_cartan_data
    {E_L E_B : Type} [NormedAddCommGroup E_L] [NormedSpace ℝ E_L] [FiniteDimensional ℝ E_L]
    [NormedAddCommGroup E_B] [NormedSpace ℝ E_B] [CompleteSpace E_B] [FiniteDimensional ℝ E_B]
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
    [FiniteDimensional ℝ (Tangent G)] [IsKilling ℝ (Tangent G)]
    (A : Subobject G) (hA : IsClosedSubgroupScheme G A)
    (hSplit : IsSplitTorus ℝ (A : Grp (Over (Spec R))))
    (B : Subgroup (RP G)) [ChartedSpace E_B B] [LieGroup 𝓘(ℝ, E_B) ∞ B]
    (hB : ContMDiff 𝓘(ℝ, E_B) (Chart G) ∞ B.subtype)
    (θ : MulAut (RP G)) (hθ : ContMDiff (Chart G) (Chart G) ∞ θ)
    (hθi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
    (hθC : IsCartanInvolution (mulAutDifferential θ hθ hθi))
    (hA_B : borelThetaIntersection θ B = subgroupSchemePoints G A S)
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (Tangent G)]
    (hneg : ∀ x : a, mulAutDifferential θ hθ hθi (x : Tangent G) = -(x : Tangent G))
    (ν : a →ₗ[ℝ] ℂ)
    (L : Subobject G) [IsAffine (L : Grp (Over (Spec R))).X.left]
    [Smooth (L : Grp (Over (Spec R))).X.hom]
    (hL : L = algebraicRealPointCentralizer G
      (lieGroupExp (I := Chart G) (imaginaryParameterElement a ν : Tangent G)))
    (φ : a.root → sl →ₗ⁅ℝ⁆ Tangent G) (hφ : ∀ α, φ α ≠ 0)
    (hφE : ∀ α, φ α sl2E ∈ weightSpace (Tangent G) (α.val : a → ℝ))
    (hφτ : ∀ α X, φ α (sl2NegativeTranspose X) = mulAutDifferential θ hθ hθi (φ α X))
    (p : a.root → SL →* RP G) (hp : ∀ α, ContMDiff IS (Chart G) ∞ (p α))
    (hdp : ∀ α (X : GroupLieAlgebra IS SL),
      homLieDifferential (I := IS) (J := Chart G) (p α) X = φ α (sl2TangentLieEquiv X))
    (Δ : (IsKilling.rootSystem a).Base) (hdom : ∀ α ∈ Δ.support, 0 ≤ (ν (IsKilling.coroot α.val)).im)
    (Y : a) (hY : ∀ α : Δ.support, 0 < α.val.val Y)
    (hBRange : (homLieHom B.subtype hB).toLinearMap.range =
      a.toSubmodule ⊔ ⨆ α : {α : a.root // 0 < α.val Y}, (rootSpace a α.val.val).toSubmodule) :
    let K := cartanFixedSubgroup θ
    let T : Set a.root := {α ∈ Δ.support | (ν (IsKilling.coroot α.val)).im = 0}
    let rel := fun x y : T ↦ x ≠ y ∧ (IsKilling.rootSystem a).pairing x y ≠ 0
    let s := Relation.EqvGen.setoid rel
    let J := Quotient s
    let E (i : J) : Set T := {x | Quotient.mk s x = i}
    let L_R := subgroupSchemePoints G L S
    let : IsClosedImmersion A.arrow.hom.hom.left := hA
    let : IsAffine (A : Grp (Over (Spec R))).X.left := isAffine_of_isAffineHom A.arrow.hom.hom.left
    let : Smooth (A : Grp (Over (Spec R))).X.hom := hSplit.smooth
    (homLieDifferential (I := Chart (A : Grp (Over (Spec R)))) (J := Chart G)
      (realGroupHom A.arrow)).toLinearMap.range = a.toSubmodule →
    ∀ [ChartedSpace E_L L_R] [LieGroup 𝓘(ℝ, E_L) ∞ L_R]
      (hLR : ContMDiff 𝓘(ℝ, E_L) (Chart G) ∞ L_R.subtype)
      (H : J → Grp (Over (Spec R)))
      [∀ i, IsAffine (H i).X.left] [∀ i, Smooth (H i).X.hom] [∀ i, GeometricallyConnected (H i).X.hom]
      [∀ i, ConnectedSpace (RP (H i))] [∀ i, FiniteDimensional ℝ (Tangent (H i))]
      [∀ i, IsKilling ℝ (Tangent (H i))] [∀ i, IsSimple ℝ (Tangent (H i))]
      (A_H : ∀ i, Subobject (H i)) (hA_H : ∀ i, IsClosedSubgroupScheme (H i) (A_H i))
      (hSplit_H : ∀ i, IsSplitTorus ℝ (A_H i : Grp (Over (Spec R))))
      (θ_H : ∀ i, MulAut (RP (H i)))
      (hθ_H : ∀ i, ContMDiff (Chart (H i)) (Chart (H i)) ∞ (θ_H i))
      (hθi_H : ∀ i, ContMDiff (Chart (H i)) (Chart (H i)) ∞ (θ_H i).symm)
      (B_H : ∀ i, Subgroup (RP (H i))) (hAB_H : ∀ i,
        borelThetaIntersection (θ_H i) (B_H i) = subgroupSchemePoints (H i) (A_H i) S)
      (aH : ∀ i, LieSubalgebra ℝ (Tangent (H i))) [∀ i, (aH i).IsCartanSubalgebra]
      [∀ i, IsTriangularizable ℝ (aH i) (Tangent (H i))]
      (ΔH : ∀ i, (IsKilling.rootSystem (aH i)).Base) (b : ∀ i, E i ≃ (ΔH i).support)
      (YH : ∀ i, aH i) (hYH : ∀ i (α : (ΔH i).support), 0 < α.val.val (YH i))
      (ψ : ∀ i, (ΔH i).support → sl →ₗ⁅ℝ⁆ Tangent (H i))
      (q : ∀ i, (ΔH i).support → SL →* RP (H i)),
    (∀ i, IsAlgebraicallySimplyConnected ℝ (H i).X.left) →
    (∀ i, Finite (Subgroup.center (RP (H i)))) →
    (∀ i (k l : E i), (IsKilling.rootSystem (aH i)).pairing (b i k) (b i l) =
      (IsKilling.rootSystem a).pairing k.val.val l.val.val) →
    (∀ i k, ψ i k ≠ 0) →
    (∀ i k, ψ i k sl2E ∈ rootSpace (aH i) (k.val.val : aH i → ℝ)) →
    (∀ i k, ψ i k sl2F ∈ rootSpace (aH i) (-k.val.val : Weight ℝ (aH i) (Tangent (H i)))) →
    (∀ i k X, ψ i k (sl2NegativeTranspose X) = mulAutDifferential (θ_H i) (hθ_H i) (hθi_H i) (ψ i k X)) →
    (∀ i k, ContMDiff IS (Chart (H i)) ∞ (q i k)) →
    (∀ i k (X : GroupLieAlgebra IS SL),
      homLieDifferential (I := IS) (J := Chart (H i)) (q i k) X = ψ i k (sl2TangentLieEquiv X)) →
    (∀ i,
      let : IsClosedImmersion (A_H i).arrow.hom.hom.left := hA_H i
      let : IsAffine (A_H i : Grp (Over (Spec R))).X.left :=
        isAffine_of_isAffineHom (A_H i).arrow.hom.hom.left
      let : Smooth (A_H i : Grp (Over (Spec R))).X.hom := (hSplit_H i).smooth
      (homLieDifferential (I := Chart (A_H i : Grp (Over (Spec R)))) (J := Chart (H i))
        (realGroupHom (A_H i).arrow)).toLinearMap.range = (aH i).toSubmodule) →
    let K_H i := cartanFixedSubgroup (θ_H i)
    ∀ {E_H : J → Type}
      [∀ i, NormedAddCommGroup (E_H i)] [∀ i, NormedSpace ℝ (E_H i)]
      [∀ i, CompleteSpace (E_H i)] [∀ i, FiniteDimensional ℝ (E_H i)]
      [∀ i, ChartedSpace (E_H i) (B_H i)] [∀ i, LieGroup 𝓘(ℝ, E_H i) ∞ (B_H i)]
      (hBH : ∀ i, ContMDiff 𝓘(ℝ, E_H i) (Chart (H i)) ∞ (B_H i).subtype),
    (∀ i, (homLieHom (B_H i).subtype (hBH i)).toLinearMap.range = (aH i).toSubmodule ⊔
      ⨆ α : {α : (aH i).root // 0 < α.val (YH i)}, (rootSpace (aH i) α.val.val).toSubmodule) →
    ∀ [DiscreteTopology ↥(B ⊓ K)] [∀ i, DiscreteTopology ↥(B_H i ⊓ K_H i)] [∀ i, CompactSpace (K_H i)]
      (m : B →* ↥(B ⊓ K)) (m_H : ∀ i, B_H i →* ↥(B_H i ⊓ K_H i))
      [∀ i, ConnectedSpace (m_H i).ker],
    Continuous m → (∀ i, Continuous (m_H i)) → (∀ z, m (Subgroup.inclusion inf_le_left z) = z) →
    (∀ i (x : RP (H i)), ∃ u : (m_H i).ker, ∃ k : K_H i, ((u : B_H i) : RP (H i)) * (k : RP (H i)) = x) →
    (∀ i, Subgroup.center (RP (H i)) ≤ K_H i) →
    let J_R := GroupLieAlgebra 𝓘(ℝ, E_L) L_R
    let D_R := derivedSeries ℝ J_R 1
    let d_R := homLieHom L_R.subtype hLR
    Finite J ∧ HasCentralRadical ℝ J_R ∧
    Function.Injective d_R ∧ d_R.toLinearMap.range = (imaginaryParameterCentralizer a ν).toSubmodule ∧
    ∃ (j : J ≃ {I : LieIdeal ℝ D_R // IsAtom I}) (u : ∀ i, RP (H i) →* L_R)
      (F : ∀ i, H i ⟶ (L : Grp (Over (Spec R)))) (hu : ∀ i, ContMDiff (Chart (H i)) 𝓘(ℝ, E_L) ∞ (u i)),
      let f i := L_R.subtype.comp (u i)
      let df i := homLieHom (f i) (hLR.comp (hu i))
      (∀ i, f i = realGroupHom (F i ≫ L.arrow)) ∧ (∀ i, Finite (u i).ker) ∧
      (∀ i, Function.Injective (homLieHom (u i) (hu i))) ∧
      (∀ i, (homLieHom (u i) (hu i)).toLinearMap.range = (j i).val.toSubmodule.map D_R.incl.toLinearMap) ∧
      ∃ e : (Σ i : J, (ΔH i).support) ≃ {α : Δ.support // (ν (IsKilling.coroot α.val.val)).im = 0},
        (∀ i α, (e ⟨i, α⟩).val.val = ((b i).symm α).val.val) ∧
        (∀ i α, (f i).comp (q i α) = p (e ⟨i, α⟩).val.val) ∧
        ∀ i,
          (B.comap (f i) = B_H i ∧ K.comap (f i) = K_H i ∧
            B_H i ⊓ K_H i = Subgroup.centralizer
              (exponentialSubgroup (M := Chart (H i)) (aH i).toSubmodule : Set (RP (H i))) ⊓ K_H i ∧
            Finite ↥(B_H i ⊓ K_H i) ∧ ∀ z : ↥(B_H i ⊓ K_H i), z ^ (2 : ℕ) = 1) ∧
          (aH i ≤ a.comap (df i) ∧
            ∀ α : (ΔH i).support, df i ((IsKilling.rootSystem (aH i)).coroot α : Tangent (H i)) =
              (IsKilling.coroot (e ⟨i, α⟩).val.val.val : Tangent G)) ∧
          ∀ x : ↥(B ⊓ K), ∃ v : RP (H i) ≃ₜ* RP (H i), ∀ y,
            f i (v y) = (x : RP G) * f i y * (x : RP G)⁻¹ := by
  classical
  intro K T rel s J E L_R iA aA sA ha _ _ hLR H _ _ _ _ _ _ _ A_H hA_H hSplit_H θ_H hθ_H hθi_H B_H hAB_H
    aH _ _ ΔH b YH hYH ψ q hH hcenter hpair hψ hψE hψF hψτ hq hdq hTor K_H E_H _ _ _ _ _ _ hBH
    hBHRange _ _ _ m m_H _ hm hm_H hret hUK hcentK J_R D_R d_R
  let := iA
  let := aA
  let := sA
  let M := (L : Grp (Over (Spec R)))
  let : FiniteDimensional ℝ (Tangent M) :=
    inferInstanceAs (FiniteDimensional ℝ (Fin (realPointsDimension M.X.left) → ℝ))
  let d := homLieHom (realGroupHom L.arrow) (realGroupHom_smooth L.arrow)
  have hpts : subgroupSchemePoints G L (specOver ℝ ℝ) = imaginaryParameterGroupCentralizer a ν := by
    rw [hL]
    exact subgroupSchemePoints_algebraicCentralizer_imaginaryParameter A.arrow hSplit a ha ν
  have hd : d.toLinearMap.range = (imaginaryParameterCentralizer a ν).toSubmodule :=
    algebraicCentralizer_realDifferential_range_eq_imaginaryParameterCentralizer a ν L hL hpts
  have hClosed : IsClosedSubgroupScheme G L :=
    hL ▸ isClosedSubgroupScheme_algebraicRealPointCentralizer G _
  have hdi : Function.Injective d := originalLeviClosedSubgroup_differential_injective G L hClosed
  let D_M := derivedSeries ℝ (Tangent M) 1
  let θG := mulAutDifferential θ hθ hθi
  have hInv := @exists_cartanInvolution_data_imaginaryParameterLevi (Tangent G) (Tangent M)
    inferInstance inferInstance ‹FiniteDimensional ℝ (Tangent G)› ‹IsKilling ℝ (Tangent G)›
    inferInstance inferInstance ‹FiniteDimensional ℝ (Tangent M)› a ‹a.IsCartanSubalgebra›
    ν d hdi hd θG hθC hneg
  obtain ⟨θM, hθM, _, _, hradM⟩ := hInv
  let : HasCentralRadical ℝ (Tangent M) := hradM
  let aM := a.comap d
  have hCartan := @exists_cartanEquiv_imaginaryParameterLevi (Tangent G) (Tangent M)
    inferInstance inferInstance ‹FiniteDimensional ℝ (Tangent G)› ‹IsKilling ℝ (Tangent G)›
    inferInstance inferInstance a ‹a.IsCartanSubalgebra› ν d hdi hd
  obtain ⟨haM, eM, heM⟩ := hCartan
  let : aM.IsCartanSubalgebra := haM
  let : IsTriangularizable ℝ aM (Tangent M) :=
    isTriangularizable_of_imaginaryLevi_differential a d hdi aM eM heM
  let A₀ := (A : Grp (Over (Spec R)))
  let : IsClosedImmersion L.arrow.hom.hom.left := hClosed
  let : Smooth (M.X.left ↘ Spec R) := ‹Smooth M.X.hom›
  have hAL : A ≤ L := by
    rw [hL]
    exact splitTorus_le_algebraicCentralizer_exp A hSplit _
      (ha.symm ▸ (imaginaryParameterElement a ν).property)
  let jT := Subobject.ofLE A L hAL
  have hjT : jT ≫ L.arrow = A.arrow := Subobject.ofLE_arrow hAL
  let dT := homLieDifferential (I := Chart A₀) (J := Chart M) (realGroupHom jT)
  have hdT (x : Tangent A₀) :
      d (dT x) = homLieDifferential (I := Chart A₀) (J := Chart G) (realGroupHom A.arrow) x := by
    have h := homLieDifferential_comp (realGroupHom jT) (realGroupHom L.arrow)
      (realGroupHom_smooth jT) (realGroupHom_smooth L.arrow)
    rw [realGroupHom_comp_levi, hjT] at h
    exact (DFunLike.congr_fun h x).symm
  have hcenterT : (center ℝ (Tangent M)).toSubmodule ≤ dT.toLinearMap.range := by
    intro z hz
    have hzA : d z ∈ a.toSubmodule := Langlands.RootData.center_le_of_isCartanSubalgebra aM hz
    obtain ⟨x, hx⟩ := ha.symm ▸ hzA
    exact ⟨x, hdi ((hdT x).trans hx)⟩
  let aD := aM.comap D_M.incl
  let : IsKilling ℝ D_M := isKilling_derivedSeries
  let : aD.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries aM
  let : IsTriangularizable ℝ aD D_M := Langlands.RootData.isTriangularizable_comap_ideal aM D_M
  have hRoot := @exists_derivedLevi_basedRootComparison (Tangent G) (Tangent M)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance hradM
    a inferInstance inferInstance ν d hdi hd aM haM inferInstance eM heM
    θG hneg θM hθM φ hφ hφE hφτ Δ hdom
  obtain ⟨r, ΔJ, hsimple, hpairing, hvalue⟩ := hRoot
  let R₀ : Set a.root := {α | (ν (IsKilling.coroot α.val)).im = 0}
  let r₀ : T ≃ {α : R₀ // α.val ∈ Δ.support} :=
    { toFun := fun α ↦ ⟨⟨α.val, α.property.2⟩, α.property.1⟩
      invFun := fun α ↦ ⟨α.val.val, α.property, α.val.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let rJ : T ≃ ΔJ.support := r₀.trans (r.subtypeEquiv fun α ↦ (hsimple α).symm)
  have hpairJ (x y : T) := hpairing (r₀ x).val (r₀ y).val
  have hevalJ (x : T) := hvalue (r₀ x).val
  have hComponents := @Langlands.RootData.exists_equiv_dynkinComponents_simpleIdeals_of_pairing
    ℝ D_M a.root (Module.Dual ℝ a) a inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance aD inferInstance inferInstance ΔJ
    inferInstance inferInstance inferInstance inferInstance (IsKilling.rootSystem a) T rJ hpairJ
  let J_I := Classical.choose hComponents
  have hJ := Classical.choose_spec hComponents
  have hJ_I (i : J) (α : T) : ((rJ α : ΔJ.support) : aD.root) ∈ (J_I i).val.rootSet ↔
      α ∈ E i := Quotient.inductionOn i fun β ↦
    (hJ β α).trans ⟨fun h ↦ (Quotient.sound h).symm, fun h ↦ Quotient.exact h.symm⟩
  let : Finite T := Finite.of_injective (fun x : T ↦ (x : a.root)) Subtype.val_injective
  have hfin : Finite J := Finite.of_surjective (Quotient.mk s) Quotient.mk_surjective
  have hφF (α : a.root) : φ α sl2F ∈ rootSpace a (-α.val : Weight ℝ a (Tangent G)) :=
    cartan_root_hom_F_mem_rootSpace a (mulAutDifferential θ hθ hθi) hneg α (φ α) (hφE α) (hφτ α)
  let es : T ≃ {α : Δ.support // (ν (IsKilling.coroot α.val.val)).im = 0} :=
    { toFun := fun x ↦ ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      invFun := fun x ↦ ⟨x.val.val, x.val.property, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e : (Σ i : J, (ΔH i).support) ≃ {α : Δ.support // (ν (IsKilling.coroot α.val.val)).im = 0} :=
    (Equiv.sigmaCongrRight fun i ↦ (b i).symm).trans ((Equiv.sigmaFiberEquiv (Quotient.mk s)).trans es)
  have he (i : J) (α : (ΔH i).support) : (e ⟨i, α⟩).val.val = ((b i).symm α).val.val := by
    simp only [e, Equiv.trans_apply, Equiv.sigmaCongrRight_apply, Equiv.sigmaFiberEquiv,
      es, Equiv.coe_fn_mk]
  let : ConnectedSpace SL :=
    sl2IwasawaHomeomorph.symm.surjective.connectedSpace sl2IwasawaHomeomorph.symm.continuous
  have hfactor (i : J) : ∃ g : H i ⟶ M,
      (realGroupHom g).ker ≤ Subgroup.center (RP (H i)) ∧
      Function.Injective (homLieHom (realGroupHom g) (realGroupHom_smooth g)) ∧
      (homLieHom (realGroupHom g) (realGroupHom_smooth g)).toLinearMap.range =
        (J_I i).val.toSubmodule.map D_M.incl.toLinearMap ∧
      ∀ (α : (ΔH i).support) (X : sl),
        homLieHom (realGroupHom (g ≫ L.arrow)) (realGroupHom_smooth (g ≫ L.arrow)) (ψ i α X) =
          φ (e ⟨i, α⟩).val.val X := by
    let I := (J_I i).val
    have hIdeal := @exists_derivedLevi_simpleIdeal_lieEquiv (Tangent G) (Tangent M)
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance hradM
      a inferInstance inferInstance ν d hdi hd aM haM inferInstance eM heM
      (Tangent (H i)) inferInstance inferInstance inferInstance inferInstance inferInstance
      (aH i) inferInstance inferInstance (ΔH i) (ψ i) (hψ i) (hψE i) (hψF i)
      φ hφ hφE hφF T (fun k ↦ k.property.2) ΔJ rJ hpairJ hevalJ I (J_I i).property (E i) (hJ_I i) (b i) (hpair i)
    obtain ⟨v, hv⟩ := hIdeal
    have hClosure := @exists_derivedIdealClosure_of_splitTorus M A₀
      inferInstance inferInstance ‹FiniteDimensional ℝ (Tangent M)› hradM
      inferInstance inferInstance hSplit jT hcenterT I
    obtain ⟨Q, inc, hQa, hQs, hinc, hQc, vQ, hQ, _⟩ := hClosure
    let := hQa
    let := hQs
    let := hQc
    let : IsKilling ℝ I := isKilling_ideal I
    let : IsKilling ℝ (Tangent Q) := LieAlgebra.isKilling_of_equiv vQ.symm
    let : FiniteDimensional ℝ (Tangent Q) :=
      inferInstanceAs (FiniteDimensional ℝ (Fin (realPointsDimension Q.X.left) → ℝ))
    have hIsog := @exists_etale_centralIsogeny_with_tangentLieEquiv (H i) Q
      inferInstance hQa inferInstance hQs inferInstance hQc
      (hH i) (v.trans vQ.symm) (center_eq_bot ℝ (Tangent Q))
    obtain ⟨f, _, hf, hdf⟩ := hIsog
    let g := f ≫ inc
    let dg := homLieHom (realGroupHom g) (realGroupHom_smooth g)
    have hdiff : dg = (D_M.incl.comp I.incl).comp v.toLieHom := by
      apply LieHom.ext
      intro X
      change homLieDifferential (I := Chart (H i)) (J := Chart M) (realGroupHom (f ≫ inc)) X = _
      rw [← realGroupHom_comp_levi f inc, homLieDifferential_comp (realGroupHom f) (realGroupHom inc)
        (realGroupHom_smooth f) (realGroupHom_smooth inc), ContinuousLinearMap.comp_apply, hdf]
      simpa only [LieEquiv.trans_apply, vQ.apply_symm_apply, LieHom.comp_apply,
        LieEquiv.coe_coe, D_M] using (hQ ((v.trans vQ.symm) X)).symm
    have hgi : Function.Injective dg := by
      rw [hdiff]
      exact Subtype.coe_injective.comp (Subtype.coe_injective.comp v.injective)
    let : IsClosedImmersion inc.hom.hom.left := hinc
    let : Mono inc.hom.hom := Over.mono_of_mono_left inc.hom.hom
    have hinci : Function.Injective (realGroupHom inc) := fun _ _ h ↦ (cancel_mono inc.hom.hom).mp h
    have hker : (realGroupHom (f ≫ inc)).ker ≤ Subgroup.center (RP (H i)) := by
      rw [← realGroupHom_comp_levi, MonoidHom.ker_comp_of_injective _ _ hinci]
      exact hf.2.2.2 S
    refine ⟨g, hker, hgi, ?_, ?_⟩
    · change dg.toLinearMap.range = _
      rw [hdiff]
      change (D_M.incl.toLinearMap.comp (I.incl.toLinearMap.comp v.toLinearMap)).range = _
      rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _
        (LinearMap.range_eq_top.mpr v.surjective),
        show I.incl.toLinearMap.range = I.toSubmodule from I.toSubmodule.range_subtype]
    · intro α X
      change homLieDifferential (I := Chart (H i)) (J := Chart G)
        (realGroupHom (g ≫ L.arrow)) (ψ i α X) = _
      rw [← realGroupHom_comp_levi g L.arrow,
        homLieDifferential_comp _ _ (realGroupHom_smooth g) (realGroupHom_smooth L.arrow)]
      change d (dg (ψ i α X)) = _
      rw [hdiff, he i α]
      change d (((v (ψ i α X) : I) : D_M) : Tangent M) =
        φ ((b i).symm α).val.val X
      simpa only [Equiv.apply_symm_apply] using hv ((b i).symm α) X
  let g (i : J) : H i ⟶ M := (hfactor i).choose
  have hg (i : J) := (hfactor i).choose_spec
  let eL : RP M ≃ₜ* L_R := originalRealSubgroup_realPointsEquiv G L hClosed
  have hs := @originalRealSubgroup_realPointsEquiv_smooth G inferInstance L hClosed ‹Smooth M.X.hom›
    E_L inferInstance inferInstance inferInstance ‹ChartedSpace E_L L_R› ‹LieGroup 𝓘(ℝ, E_L) ∞ L_R›
  let r : Tangent M ≃ₗ⁅ℝ⁆ J_R := equivLieEquiv eL.toMulEquiv hs.1 hs.2
  let : FiniteDimensional ℝ J_R := inferInstanceAs (FiniteDimensional ℝ E_L)
  have hIdeals := @exists_derivedSimpleIdealIndex_of_equiv J (Tangent M) J_R
    inferInstance inferInstance inferInstance inferInstance inferInstance hradM inferInstance r J_I
  let J_L := hIdeals.2.choose
  have hJ_L := hIdeals.2.choose_spec
  let u (i : J) : RP (H i) →* L_R := eL.toMonoidHom.comp (realGroupHom (g i))
  have hu (i : J) : ContMDiff (Chart (H i)) 𝓘(ℝ, E_L) ∞ (u i) :=
    (hs.1).comp (realGroupHom_smooth (g i))
  have hcomp : L_R.subtype.comp eL.toMonoidHom = realGroupHom L.arrow :=
    MonoidHom.ext (originalRealSubgroup_realPointsEquiv_apply G L hClosed)
  have hgPoint (i : J) : L_R.subtype.comp (u i) = realGroupHom (g i ≫ L.arrow) :=
    (congrArg (fun f ↦ f.comp (realGroupHom (g i))) hcomp).trans (realGroupHom_comp_levi (g i) L.arrow)
  have huKer (i : J) : (u i).ker ≤ Subgroup.center (RP (H i)) := by
    change (eL.toMonoidHom.comp (realGroupHom (g i))).ker ≤ _
    rw [MonoidHom.ker_comp_of_injective _ _ eL.injective]
    exact (hg i).1
  have huFin (i : J) : Finite (u i).ker := by
    let : Finite (Subgroup.center (RP (H i))) := hcenter i
    exact Finite.of_injective (Subgroup.inclusion (huKer i)) (Subgroup.inclusion_injective (huKer i))
  have hdu (i : J) : homLieHom (u i) (hu i) =
      r.toLieHom.comp (homLieHom (realGroupHom (g i)) (realGroupHom_smooth (g i))) :=
    homLieHom_comp (realGroupHom (g i)) eL.toMonoidHom (realGroupHom_smooth (g i)) hs.1
  have huInj (i : J) : Function.Injective (homLieHom (u i) (hu i)) := by
    rw [hdu i]
    exact r.injective.comp (hg i).2.1
  have huRange (i : J) : (homLieHom (u i) (hu i)).toLinearMap.range =
      (J_L i).val.toSubmodule.map D_R.incl.toLinearMap := by
    rw [hdu i]
    change (r.toLinearEquiv.toLinearMap.comp
      (homLieHom (realGroupHom (g i)) (realGroupHom_smooth (g i))).toLinearMap).range = _
    rw [LinearMap.range_comp, (hg i).2.2.1]
    exact hJ_L i
  have hr : r.toLieHom = homLieHom eL.toMonoidHom hs.1 :=
    LieHom.ext (equivLieEquiv_apply eL.toMulEquiv hs.1 hs.2)
  have hdr : d_R.comp r.toLieHom = d := by
    rw [hr]
    simpa only [hcomp] using (homLieHom_comp eL.toMonoidHom L_R.subtype hs.1 hLR).symm
  have hdRi : Function.Injective d_R :=
    Function.Injective.of_comp_right (show Function.Injective (d_R.comp r.toLieHom) from hdr.symm ▸ hdi)
      r.surjective
  have hdR : d_R.toLinearMap.range = (imaginaryParameterCentralizer a ν).toSubmodule :=
    (originalRealSubgroup_realDifferential_range G L hClosed hLR).symm.trans hd
  let f (i : J) : RP (H i) →* RP G := L_R.subtype.comp (u i)
  let F_G (i : J) : H i ⟶ G := g i ≫ L.arrow
  have hfG (i : J) : realGroupHom (F_G i) = f i := (hgPoint i).symm
  have hFker (i : J) : (realGroupHom (F_G i)).ker = (u i).ker :=
    (congrArg MonoidHom.ker (hfG i)).trans
      (MonoidHom.ker_comp_of_injective _ _ L_R.subtype_injective)
  have hFmaps (i : J) (α : (ΔH i).support) :
      (realGroupHom (F_G i)).comp (q i α) = p (e ⟨i, α⟩).val.val := by
    have hsm : ContMDiff IS (Chart G) ∞ ((realGroupHom (F_G i)).comp (q i α)) :=
      (realGroupHom_smooth (F_G i)).comp (hq i α)
    refine hom_eq_of_homLieDifferential_eq _ _ hsm (hp _) ?_
    rw [homLieDifferential_comp (q i α) (realGroupHom (F_G i)) (hq i α)
      (realGroupHom_smooth (F_G i))]
    ext X
    rw [ContinuousLinearMap.comp_apply, hdq, hdp]
    exact (hg i).2.2.2 α _
  have hmaps (i : J) (α : (ΔH i).support) :
      (f i).comp (q i α) = p (e ⟨i, α⟩).val.val :=
    (congrArg (fun v : RP (H i) →* RP G ↦ v.comp (q i α)) (hfG i).symm).trans (hFmaps i α)
  have hFdi (i : J) : Function.Injective (homLieHom (realGroupHom (F_G i)) (realGroupHom_smooth (F_G i))) := by
    have h := (congrArg (homLieDifferential (I := Chart (H i)) (J := Chart G)) (hfG i)).trans
      (homLieDifferential_comp (u i) L_R.subtype (hu i) hLR)
    change Function.Injective (homLieDifferential (I := Chart (H i)) (J := Chart G) (realGroupHom (F_G i)))
    rw [h]
    exact hdRi.comp (huInj i)
  have hφH (α : a.root) : φ α sl2H = (IsKilling.coroot α.val : Tangent G) :=
    cartan_root_hom_H_eq_coroot a (mulAutDifferential θ hθ hθi) hneg α (φ α)
      (hφ α) (hφE α) (hφτ α)
  refine ⟨hfin, hIdeals.1, hdRi, hdR, J_L, u, g, hu, hgPoint, huFin, huInj, huRange, e, he, hmaps, ?_⟩
  · intro i
    let : Finite (realGroupHom (F_G i)).ker := by rw [hFker i]; exact huFin i
    have hkerK : (realGroupHom (F_G i)).ker ≤ K_H i := by rw [hFker i]; exact (huKer i).trans (hcentK i)
    let H₀ := H i
    let T₀ := A_H i
    let A₀ := (T₀ : Grp (Over (Spec R)))
    let A_real := (A : Grp (Over (Spec R)))
    let B₀ := B_H i
    let K₀ := K_H i
    let m₀ := m_H i
    let b₀ := aH i
    let f₀ := F_G i
    let qf := realGroupHom f₀
    let : IsClosedImmersion T₀.arrow.hom.hom.left := hA_H i
    let : IsAffine A₀.X.left := isAffine_of_isAffineHom T₀.arrow.hom.hom.left
    let : Smooth A₀.X.hom := (hSplit_H i).smooth
    let : Smooth (A_real.X.left ↘ Spec R) := sA
    let : Smooth (A₀.X.left ↘ Spec R) := (hSplit_H i).smooth
    let : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
    have hb : (homLieHom (I := Chart A₀) (J := Chart H₀) (realGroupHom T₀.arrow)
        (realGroupHom_smooth T₀.arrow)).toLinearMap.range = b₀.toSubmodule := hTor i
    let : ConnectedSpace m₀.ker := inferInstance
    obtain ⟨hCartan, hU, hθcomp, hcoroot, hrootHom⟩ := originalLeviFactor_subgroup_images_and_coroots_of_rankOne B₀ m₀ (hm_H i)
      B (hBH i) hB qf (realGroupHom_smooth f₀) (θ_H i) θ (hθ_H i) (hθi_H i) hθ hθi
      b₀ (ΔH i) (YH i) (hYH i) a Y (fun α ↦ (e ⟨i, α⟩).val.val) (fun α ↦ hY (e ⟨i, α⟩).val)
      (ψ i) φ (hψ i) (hψE i) (hψF i) hφH hφE (hψτ i) hφτ
      ((hg i).2.2.2) (hBHRange i).le hBRange.ge
    have ht : (homLieDifferential (I := Chart A₀) (J := Chart G)
        (realGroupHom (T₀.arrow ≫ f₀))).toLinearMap.range ≤
        (homLieDifferential (I := Chart A_real) (J := Chart G) (realGroupHom A.arrow)).toLinearMap.range := by
      rw [ha, ← realGroupHom_comp_levi T₀.arrow f₀, homLieDifferential_comp _ _ (realGroupHom_smooth T₀.arrow) (realGroupHom_smooth f₀)]
      rintro _ ⟨x, rfl⟩
      apply hCartan
      apply hb.le
      exact ⟨x, rfl⟩
    have hK : K₀ ≤ K.comap (realGroupHom f₀) := by
      intro x hx
      exact (DFunLike.congr_fun hθcomp x).symm.trans (congrArg (realGroupHom f₀) hx)
    let U := m₀.ker.map B₀.subtype
    let Q := exponentialSubgroup (M := Chart H₀) b₀.toSubmodule
    let : ConnectedSpace U := inducing_retraction_kernel_image_connected B₀ m₀
    let : ConnectedSpace Q := isConnected_iff_connectedSpace.mp
      (isPathConnected_exponentialSubgroup (M := Chart H₀) b₀.toSubmodule).isConnected
    obtain ⟨torusMap, hTorusMap⟩ := exists_splitTorus_factor_of_tangent_range (T := A_real) (hSplit_H i) A.arrow
      (T₀.arrow ≫ f₀) (fun v ↦ by
        obtain ⟨w, hw⟩ := ht ⟨v, rfl⟩
        exact ⟨w, hw.symm⟩)
    have hmapT : (subgroupSchemePoints H₀ T₀ S).map qf ≤ subgroupSchemePoints G A S := by
      change ((realGroupHom T₀.arrow).range).map qf ≤ (realGroupHom A.arrow).range
      rw [MonoidHom.map_range, realGroupHom_comp_levi, ← hTorusMap, ← realGroupHom_comp_levi]
      rintro _ ⟨t, rfl⟩
      exact ⟨realGroupHom torusMap t, rfl⟩
    have hMB : B ⊓ K ≤ subgroupSchemePoints G A S := by
      rw [← compactCartanIntersection_eq θ B, compactCartanIntersection, hA_B]
      exact inf_le_left
    have hMB_H : B₀ ⊓ K₀ ≤ subgroupSchemePoints H₀ T₀ S := by
      rw [← compactCartanIntersection_eq (θ_H i) B₀, compactCartanIntersection, (hAB_H i)]
      exact inf_le_left
    have hAB : subgroupSchemePoints G A S ≤ B := hA_B ▸ inf_le_left
    have hQB : Q ≤ subgroupSchemePoints H₀ T₀ S := by
      change exponentialSubgroup (M := Chart H₀) b₀.toSubmodule ≤ (realGroupHom T₀.arrow).range
      rw [← hb, ← Submodule.map_top, ← map_exponentialSubgroup_eq_of_differential
        (realGroupHom T₀.arrow) (realGroupHom_smooth T₀.arrow)]
      rintro _ ⟨t, _, rfl⟩
      exact ⟨t, rfl⟩
    have hcommT {x y : RP G} (hx : x ∈ subgroupSchemePoints G A S)
        (hy : y ∈ subgroupSchemePoints G A S) : Commute x y := by
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      exact (show Commute x y from realPoints_mul_comm A_real hSplit x y).map (realGroupHom A.arrow)
    have hcomm : B ⊓ K ≤ Subgroup.centralizer (qf '' (Q : Set (S ⟶ H₀.X))) := by
      intro x hx
      apply Subgroup.mem_centralizer_iff.mpr
      rintro _ ⟨y, hy, rfl⟩
      exact (hcommT (hmapT ⟨y, hQB hy, rfl⟩) (hMB hx)).eq
    have hBimage : B₀ ≤ B.comap qf := by
      intro x hx
      obtain ⟨u, k, rfl⟩ := hUK i x
      have hu : ((u : B₀) : S ⟶ H₀.X) ∈ U := ⟨u, u.property, rfl⟩
      have hk : (k : S ⟶ H₀.X) ∈ B₀ ⊓ K₀ :=
        ⟨(B₀.mul_mem_cancel_left (u : B₀).property).mp hx, k.property⟩
      simpa only [Subgroup.mem_comap, map_mul] using
        B.mul_mem (hU ⟨_, hu, rfl⟩) (hAB (hmapT ⟨k, hMB_H hk, rfl⟩))
    have hM_H : B₀ ⊓ K₀ = Subgroup.centralizer (Q : Set (S ⟶ H₀.X)) ⊓ K₀ := by
      have hQ : Subgroup.centralizer (Q : Set (S ⟶ H₀.X)) = subgroupSchemePoints H₀ T₀ S := by
        rw [show Q = Subgroup.closure ((lieGroupExp (I := Chart H₀)) '' (b₀ : Set (Tangent H₀))) from rfl,
          Subgroup.centralizer_closure]
        exact centralizer_splitCartan_exponentials_eq_splitTorus (G := H₀) T₀ (hA_H i) (hSplit_H i) b₀ hb
      change B₀ ⊓ cartanFixedSubgroup (θ_H i) = _ ⊓ cartanFixedSubgroup (θ_H i)
      rw [hQ, ← compactCartanIntersection_eq (θ_H i) B₀, compactCartanIntersection, hAB_H i]
    have heq := comap_inducing_and_compact_eq_on_factor qf (realGroupHom_smooth f₀).continuous B K B₀ K₀ U Q
      m hm hret (fun x ↦ by
        obtain ⟨u, k, hk⟩ := (hUK i) x
        exact ⟨⟨(u : B₀), ⟨u, u.property, rfl⟩⟩, k, hk⟩)
      (Subgroup.map_subtype_le m₀.ker) hBimage hK hkerK hcomm hM_H
    have hfin := compactCartanIntersection_finite_and_sq_eq_one H₀ T₀ (hA_H i)
      (hSplit_H i) (θ_H i) B₀ (hAB_H i)
    rw [compactCartanIntersection_eq] at hfin
    let df := homLieHom (f i) (hLR.comp (hu i))
    let dq := homLieHom qf (realGroupHom_smooth f₀)
    have hdiff (X : Tangent H₀) : df X = dq X :=
      congrArg (fun p ↦ homLieDifferential (I := Chart H₀) (J := Chart G) p X) (hfG i).symm
    refine ⟨⟨(congrArg B.comap (hfG i).symm).trans heq.1,
      (congrArg K.comap (hfG i).symm).trans heq.2, hM_H, hfin.1, hfin.2⟩, ⟨?_, ?_⟩, ?_⟩
    · intro X hX
      change df X ∈ a
      rw [hdiff]
      exact hCartan hX
    · intro α
      exact (hdiff _).trans (hcoroot α)
    intro x
    have hxcomm (t : RP A_real) : Commute (x : RP G) (realGroupHom A.arrow t) :=
      hcommT (hMB x.property) ⟨t, rfl⟩
    obtain ⟨v, hv⟩ := exists_originalLeviFactor_conjugation_of_simpleRoots H₀ G A_real
      (hH i) f₀ (x : RP G) A.arrow hxcomm a ha b₀ (ΔH i) (ψ i) (hψ i) (hψE i) (hψF i)
      (fun α ↦ (e ⟨i, α⟩).val.val) (hFdi i)
      (fun α ↦ by rw [hrootHom]; exact weightSpace_le_genWeightSpace _ _ (hφE _))
      (fun α ↦ by rw [hrootHom]; exact hφF _)
    exact ⟨v, fun y ↦ (congrArg (fun m : RP H₀ →* RP G ↦
      m (v y) = (x : RP G) * m y * (x : RP G)⁻¹) (hfG i)).mp (hv y)⟩

end Langlands.RealCoveringGroups

