import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalG2Bracket
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedQuarterReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DerivedCartanInvolution
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalAlgebraicFiniteCommonCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPseudosphericalRootFamily
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteClassStatement
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactMultiplicityWeylAction
import Mathlib.Algebra.Lie.Weights.IsSimple
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPetiteWeyl
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteNormalizerExtension
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringNormalizerQuarterGeneration

/-! # Petite extensions on the original compact covering group -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups


local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Model" Y:arg => (Fin (realPointsDimension (Over.left (Grp.X Y))) → ℝ)
local notation "Chart" Y:arg => 𝓘(ℝ, Model Y)

local instance originalPetiteOver (Y : Grp (Over (Spec R))) : Y.X.left.Over (Spec R) := ⟨Y.X.hom⟩
local instance originalPetiteGrpObj (Y : Grp (Over (Spec R))) :
    GrpObj (Y.X.left.asOver (Spec R)) := Y.grp
local instance originalPetiteTopology (Y : Grp (Over (Spec R))) : TopologicalSpace (S ⟶ Y.X) :=
  realPointsTopology Y.X.left
local instance originalPetiteSmooth (Y : Grp (Over (Spec R))) [h : Smooth Y.X.hom] :
    Smooth (Y.X.left ↘ Spec R) := h
local instance originalPetiteCharts (Y : Grp (Over (Spec R))) [IsAffine Y.X.left] [Smooth Y.X.hom] :
    ChartedSpace (Model Y) (S ⟶ Y.X) := realPointsChartedSpace Y.X.left
local instance originalPetiteLieGroup (Y : Grp (Over (Spec R))) [IsAffine Y.X.left] [Smooth Y.X.hom] :
    LieGroup (Chart Y) ∞ (S ⟶ Y.X) := realPoints_lieGroup Y.X.left
local instance originalPetiteT2 (Y : Grp (Over (Spec R))) [IsAffine Y.X.left] : T2Space (S ⟶ Y.X) :=
  realPoints_t2Space Y.X.left
local instance originalPetiteRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance originalPetiteAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
variable (P : Subobject G)
local notation "T[" p "]" => (p : Grp (Over (Spec R)))
local notation "𝔤[" g "]" => GroupLieAlgebra (Chart g) (S ⟶ Grp.X g)
local instance originalPetiteFinite : FiniteDimensional ℝ 𝔤[G] :=
  inferInstanceAs (FiniteDimensional ℝ (Model G))

variable [GeometricallyConnected (G.X.left ↘ Spec R)]
  (hP : IsGeometricMaximalTorus ℝ ℂ G P) (hT : IsSplitTorus ℝ T[P])
  (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
  (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom) (B : Subgroup (S ⟶ G.X))
  (hA : borelThetaIntersection θ B = subgroupSchemePoints G P S)
  (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
    {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [ConnectedSpace E]
  (C : RealCoveringGroup.AlgebraicDoubleCover (S ⟶ G.X) E)
  (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))

open RootPairing
open scoped Matrix Matrix.Norms.Operator TensorProduct MonoidAlgebra
set_option quotPrecheck false

local notation "K" => cartanFixedSubgroup θ
local notation "A" => borelThetaIntersection θ B
local notation "M" => compactCartanIntersection θ B
local notation "Kc" => C.preimage K
local notation "Ac" => C.preimage A
local notation "Mc" => C.preimage M
local notation "N" => (Kc ⊓ Subgroup.normalizer (Ac : Set E))
local notation "D" => Subgroup.subgroupOf Ac N

local instance originalPetiteRealModule {H : Type*} [Group H] (V : FDRep ℂ H) : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V
local instance originalPetiteScalarTower {H : Type*} [Group H] (V : FDRep ℂ H) : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

section SplitCartan

variable [IsKilling ℝ 𝔤[G]] [LieAlgebra.IsSimple ℝ 𝔤[G]]

include hP hT ϑ hϑ hθ hA hc hp in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 21000000 in
set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 70000 in
/-- The parametrization of genuine petite compact types for the algebraic
split Cartan, with the Weyl action on the contravariant multiplicity space.

Blueprint: unitary_shimura.genuine_petite_compact_parametrization
-/
theorem exists_petite_parametrization_on_splitCartan_with_cartan_data
    (hSL : ∀ (a : LieSubalgebra ℝ 𝔤[G]) [a.IsCartanSubalgebra]
      [IsTriangularizable ℝ a 𝔤[G]]
      (hs : ContMDiff (Chart G) (Chart G) ∞ θ) (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
      (∀ x : a, mulAutDifferential θ hs hsi (x : 𝔤[G]) = -(x : 𝔤[G])) → ∀ i j : a.root,
        ((IsKilling.rootSystem a).posRootForm ℤ).rootLength i =
          ((IsKilling.rootSystem a).posRootForm ℤ).rootLength j) :
    let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth (T[P]).X.hom := hT.smooth
    ∃ (nA nK : ℕ) (cA : ChartedSpace (Fin nA → ℝ) A) (cK : ChartedSpace (Fin nK → ℝ) Kc),
      let := cA
      let := cK
      let IA := 𝓘(ℝ, Fin nA → ℝ)
      let IK := 𝓘(ℝ, Fin nK → ℝ)
      ∃ (hLA : LieGroup IA ∞ A) (hLK : LieGroup IK ∞ Kc) (hcomp : CompactSpace Kc),
        let := hLA
        let := hLK
        let := hcomp
        ∃ (a : LieSubalgebra ℝ 𝔤[G]) (ha : a.IsCartanSubalgebra)
          (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
          (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
          let := ha
          ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤[G]) (rot : a.root → ℝ → Kc)
            (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA) C B K M θ hs hsi a φ rot),
            let : IsTriangularizable ℝ a 𝔤[G] := hR.2.2.2.2.1
            let Q := IsKilling.rootSystem a
            ∃ (w : (↥N ⧸ D) ≃* Q.weylGroup) (q : a.root → ↥N),
              (∀ α, (q α : E) = (rot α (Real.pi / 2) : E)) ∧
              (∀ α, w (QuotientGroup.mk (q α)) = weylGroup.ofIdx Q α) ∧
              (∀ v : a, mulAutDifferential θ hs hsi (v : 𝔤[G]) = -(v : 𝔤[G])) ∧
              (LieGroups.homLieDifferential (I := Chart T[P]) (J := Chart G)
                (show (S ⟶ (T[P]).X) →* (S ⟶ G.X) from
                  ((yonedaGrp.map P.arrow).app (op S)).hom)).toLinearMap.range = a.toSubmodule ∧
              ∀ b : Q.Base,
                GenuinePetiteCompactParametrization hR b w := by
  intro _ _ _
  classical
  let : GeometricallyConnected G.X.hom := ‹GeometricallyConnected (G.X.left ↘ Spec R)›
  let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
  let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (T[P]).X.hom := hT.smooth
  let : Scheme.Hom.IsOver P.arrow.hom.hom.left (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
  let : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
  let : IsAlgebraicGroup G.X.left (Spec R) := {
    toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
    toLocallyOfFiniteType := inferInstance }
  have hfaithful :
      ∃ (d : ℕ) (r : (S ⟶ G.X) →* (Matrix (Fin d) (Fin d) ℝ)ˣ),
        let : CompleteSpace (Matrix (Fin d) (Fin d) ℝ) := FiniteDimensional.complete ℝ _
        ContMDiff (Chart G) 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) ∞ r ∧
          Function.Injective r :=
    (exists_original_algebraic_cartan_realization G ϑ hϑ θ hθ hc).2.2.imp
      (fun _ h ↦ h.imp (fun _ hr ↦ ⟨hr.1, hr.2.1⟩))
  obtain ⟨d, ρ, hρ, hρi⟩ := hfaithful
  let : CompleteSpace (Matrix (Fin d) (Fin d) ℝ) := FiniteDimensional.complete ℝ _
  let : ChartedSpace (Model G) E := localHomeomorphPullbackChartedSpace hp.isLocalHomeomorph
  let : LieGroup (Chart G) ∞ E := localHomeomorphPullback_lieGroup C.proj hp.isLocalHomeomorph
  have hC : IsLieGroupDoubleCover (IG := Chart G) (IE := Chart G) C :=
    ⟨hp, (localHomeomorphPullback_isLocalDiffeomorph hp.isLocalHomeomorph).contMDiff⟩
  have hData := exists_original_pseudospherical_root_data G P hP hT ϑ hϑ θ hθ B hA hc (W := Model G) C hC
  change ∃ nA : ℕ, _ at hData
  rcases hData with ⟨nA, nK, cA, cK, hData⟩
  let := cA
  let := cK
  rcases hData with ⟨hLA, hLK, hcomp, hData⟩
  let := hLA
  let := hLK
  let := hcomp
  let : ConnectedSpace Kc :=
    connectedSpace_preimage_cartanFixedSubgroup_of_compact_realForm G ϑ hϑ θ hθ hc C hp
  rcases hData with ⟨a, hCartan, hs, hsi, eA, hi, hrad, hpos, hneg, heA, hData⟩
  let := hCartan
  let := hrad
  rcases hData with ⟨φ, rot, χ, c, f, F, hR, hχ, hχall, hχd, _, hd, hf, hdf, hF, hproj⟩
  let := hR.2.2.2.2.1
  let IA := 𝓘(ℝ, Fin nA → ℝ)
  let IK := 𝓘(ℝ, Fin nK → ℝ)
  have hInvolution : Function.Involutive
      (mulAutDifferential θ hs hsi : 𝔤[G] → 𝔤[G]) := by
    change Function.Involutive (mfderiv (Chart G) (Chart G) θ (1 : S ⟶ G.X))
    exact mfderiv_one_involutive (I := Chart G) θ hs hR.2.2.1
  have hcartan : IsCartanInvolution (mulAutDifferential θ hs hsi) :=
    isCartanInvolution_of_posDef_derived (L := 𝔤[G]) (mulAutDifferential θ hs hsi) hInvolution hpos
  let Q := IsKilling.rootSystem a
  let form : Q.RootPositiveForm ℤ := Q.posRootForm ℤ
  have hlen (i j : a.root) : form.rootLength i = form.rootLength j := hSL a hs hsi hneg i j
  have hlen' (i j : a.root) : form.form (Q.root i) (Q.root i) = form.form (Q.root j) (Q.root j) := by
    rw [← form.algebraMap_rootLength, ← form.algebraMap_rootLength, hlen]
  let hNotG2 : Q.IsNotG2 := Q.isNotG2_iff.mpr fun i j ↦ by
    have h := Q.pairingIn_pairingIn_mem_set_of_length_eq (B := form.toInvariantForm)
      (i := i) (j := j) (hlen' i j)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h ⊢
    omega
  let := hNotG2
  have hAcomm (u v : A) : Commute (u : S ⟶ G.X) v := by
    let j : (S ⟶ (T[P]).X) →* (S ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op S)).hom
    have hr : A = j.range := hA
    obtain ⟨x, hx⟩ := (show (u : S ⟶ G.X) ∈ j.range by rw [← hr]; exact u.property)
    obtain ⟨y, hy⟩ := (show (v : S ⟶ G.X) ∈ j.range by rw [← hr]; exact v.property)
    rw [← hx, ← hy]
    exact (show Commute x y from Langlands.Tori.realPoints_mul_comm (T[P]) hT x y).map j
  let : Smooth ((T[P]).X.left ↘ Spec R) := hT.smooth
  let : TopologicalSpace (points ℝ (T[P]).X.left ℝ) := realPointsTopology (T[P]).X.left
  let : ChartedSpace (Model T[P]) (points ℝ (T[P]).X.left ℝ) :=
    realPointsChartedSpace (T[P]).X.left
  let : LieGroup (Chart T[P]) ∞ (points ℝ (T[P]).X.left ℝ) :=
    realPoints_lieGroup (T[P]).X.left
  let : IsMonHom (P.arrow.hom.hom.left.asOver (Spec R)) := inferInstanceAs (IsMonHom P.arrow.hom.hom)
  let : CompactSpace K := cartanFixedSubgroup_compactSpace_of_compact_realForm
    G.X.left ϑ.hom.hom θ hθ hc
  let J : (S ⟶ (T[P]).X) →* (S ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op S)).hom
  have hJ : ContMDiff (Chart T[P]) (Chart G) ∞ J :=
    contMDiff_realPointsMap (T[P]).X.left P.arrow.hom.hom.left
  have hcd (α : a.root) :
      eA (mfderiv 𝓘(ℝ, ℝ) (Chart T[P]) (cocharacterRealMap (c α))
        (1 : ℝˣ) (1 : ℝ)) = IsKilling.coroot α.1 := by
    apply Subtype.ext
    rw [heA]
    have hc' : ContMDiff 𝓘(ℝ, ℝ) (Chart T[P]) ∞ (cocharacterRealMap (c α)) :=
      contMDiff_cocharacterRealMap (T[P]).X.left (c α)
    have hchain := mfderiv_comp_apply_of_eq (1 : ℝˣ) (hJ.mdifferentiableAt (by simp))
      (hc'.mdifferentiableAt (by simp)) (map_one (cocharacterRealMap (c α))) (1 : ℝ)
    change @Eq (Model G) (mfderiv 𝓘(ℝ, ℝ) (Chart G) (cocharacterRealMap (c α ≫ P.arrow))
      (1 : ℝˣ) (1 : ℝ)) _ at hchain
    exact (hchain.symm.trans (hd α)).trans
      (normalizedRootHom_H_eq_coroot a (C.proj.comp (Kc).subtype) θ hs hsi hneg
        (hR.2.2.2.2.2 α).1)
  have hM : Subgroup.closure (Set.range (prescribedRootElements hR)) = ⊤ :=
    prescribedRootElements_generate_of_algebraic_cartan
      (IK := IK) (IA := IA) («a» := a) («φ» := φ) («rotK» := rot) (hθ := hs) (hθi := hsi)
        G P hP.1 hT hA eA heA hR hp hi hcartan hneg χ (fun i ↦ (hχ i).2) hχd c hcd f hf hdf
  have hsq : Q.IsNotG2 → ∀ α : a.root,
      (rot α Real.pi : E) ^ 2 = C.z ↔ ∀ β, form.rootLength β ≤ form.rootLength α :=
    (prescribedRootElements_sq_criterion_of_algebraic_cartan
    («θ» := θ) (hθ := hs) (hθi := hsi) (IK := IK) (IA := IA) («a» := a) («φ» := φ) («rotK» := rot)
    G P hP.1 hT ϑ hϑ hθ hc hA eA heA hp hR hi hcartan hneg χ (fun i ↦ (hχ i).2) hχd c hcd f hf hdf).2.1
  have hZ (α : a.root) : rot α (2 * Real.pi) = (preimageCover C K).z := by
    apply Subtype.ext
    have hm : (rot α Real.pi : E) ^ 2 = C.z :=
      (hsq hNotG2 α).mpr (fun β ↦ (hlen β α).le)
    have h := (hR.2.2.2.2.2 α).2.1.2.2.1 Real.pi Real.pi
    rw [← two_mul] at h
    change (rot α (2 * Real.pi) : E) = C.z
    have h' : (rot α (2 * Real.pi) : E) =
        (rot α Real.pi : E) * (rot α Real.pi : E) := congrArg Subtype.val h
    exact h'.trans (by simpa only [pow_two] using hm)
  let g (i : a.root) := C.proj (rot i (Real.pi / 2) : E)
  have hgK (i : a.root) : g i ∈ K := (rot i (Real.pi / 2)).property
  have hφ (i : a.root) := (hR.2.2.2.2.2 i).1
  have hr (i : a.root) := (hR.2.2.2.2.2 i).2.1
  have hreflect (i : a.root) (x : a) : LieGroups.lieAdjoint (I := Chart G) (g i) x =
      (x : 𝔤[G]) - i.1 x • φ i sl2H :=
    normalizedQuarterRotation_lieAdjoint_cartan_of_faithful
      (IG := Chart G) (IK := IK) («i» := C.proj.comp (Kc).subtype) («θ» := θ)
      (hθ := hs) (hθi := hsi) («α» := i) («φ» := φ i) («γ» := rot i)
      ρ hρ hρi hneg (hφ i) (hr i) (f i) (hf i) (hdf i) x
  have hg (i : a.root) (x : a) : LieGroups.lieAdjoint (I := Chart G) (g i) x =
      (x : 𝔤[G]) - i.1 x • (IsKilling.coroot i.1 : 𝔤[G]) := by
    rw [hreflect, normalizedRootHom_H_eq_coroot a _ θ hs hsi hneg (hφ i)]
  have hgd :
      let D₁ := derivedSeries ℝ 𝔤[G] 1
      let a₁ := a.comap D₁.incl
      let : a₁.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries a
      let : IsTriangularizable ℝ a₁ D₁ := Langlands.RootData.isTriangularizable_comap_ideal a D₁
      let : IsKilling ℝ D₁ := isKilling_derivedSeries
      ∀ (i : a.root) (k : a₁.root), (∀ x : a₁, k.1 x = i.1 ⟨x.1.1, x.2⟩) →
        ∀ x : a, LieGroups.lieAdjoint (I := Chart G) (g i) x =
          (x : 𝔤[G]) - i.1 x • ((IsKilling.coroot k.1 : a₁) : D₁) := by
    intro D₁ a₁ _ _ _ i k hk x
    rw [hreflect, ambientRootHom_H_eq_derived_coroot a (mulAutDifferential θ hs hsi)
      hneg i k hk (φ i) (hφ i).2.1 (hφ i).2.2.2.1 (hφ i).2.2.2.2.2]
  let reflectionRepresentatives (A' : Subgroup (S ⟶ G.X)) : Prop :=
    ∃ r : a.root → ↥(K ⊓ Subgroup.normalizer A'),
      (∀ i, (r i : S ⟶ G.X) = g i) ∧
      ∃ v : (↥(K ⊓ Subgroup.normalizer A') ⧸ A'.subgroupOf
        (K ⊓ Subgroup.normalizer A')) ≃* Q.weylGroup,
        ∀ i, v (QuotientGroup.mk (r i)) = weylGroup.ofIdx Q i
  have hqR₀ : reflectionRepresentatives (subgroupSchemePoints G P S) :=
    exists_compactNormalizerQuotient_equiv_rootWeylGroup G P hP hT a eA heA (fun i ↦ φ i sl2E)
      (fun i ↦ (sl2Hom_imageTriple (φ i) (hφ i).2.1).e_ne_zero) (fun i ↦ (hφ i).2.2.2.1)
      χ hχ hχall hχd K g hgK hg hgd
  have hqR : reflectionRepresentatives A := hA.symm ▸ hqR₀
  obtain ⟨r, hr', v, hv⟩ := hqR
  have hgenW : Subgroup.closure (Set.range (weylGroup.ofIdx Q)) = ⊤ := by
    apply top_unique
    rintro ⟨x, hx⟩ hxTop
    clear hxTop
    induction hx using RootPairing.weylGroup.induction with
    | mem i => exact Subgroup.subset_closure ⟨i, rfl⟩
    | one => exact one_mem _
    | mul x y hx hy hx' hy' => exact mul_mem hx' hy'
  let eₘ : Mc ≃* ↥(Kc ⊓ Ac) := MulEquiv.subgroupCongr (inf_comm Ac Kc)
  let m := eₘ ∘ prescribedRootElements hR
  have hm (i : a.root) : (m i : E) = (rot i (Real.pi / 2) : E) ^ 2 := by
    change (rot i Real.pi : E) = _
    have h := (hr i).2.2.1 (Real.pi / 2) (Real.pi / 2)
    rw [show Real.pi / 2 + Real.pi / 2 = Real.pi by ring] at h
    rw [pow_two]
    exact congrArg Subtype.val h
  have hmgen : Subgroup.closure (Set.range m) = ⊤ := by
    rw [show Subgroup.closure (Set.range m) =
        (Subgroup.closure (Set.range (prescribedRootElements hR))).map eₘ.toMonoidHom by
      rw [MonoidHom.map_closure, ← Set.range_comp]
      rfl, hM, Subgroup.map_top_of_surjective _ eₘ.surjective]
  have hwgen : Subgroup.closure (Set.range (fun i ↦ v (QuotientGroup.mk (r i)))) = ⊤ := by
    have heq : (fun i ↦ v (QuotientGroup.mk (r i))) = weylGroup.ofIdx Q := funext hv
    rw [heq]
    exact hgenW
  have hcover := exists_coveringNormalizer_quarter_generators
    (E := E) (G := S ⟶ G.X) (W := Q.weylGroup) (J := a.root)
    C.proj C.surjective A K r v (fun i ↦ (rot i (Real.pi / 2) : E)) (fun i ↦ (hr' i).symm)
    m hm hmgen hwgen
  change ∃ (q : a.root → ↥N) (w : (↥N ⧸ D) ≃* Q.weylGroup),
    (∀ i, (q i : E) = (rot i (Real.pi / 2) : E)) ∧
    (∀ i, w (QuotientGroup.mk (q i)) = v (QuotientGroup.mk (r i))) ∧
    Subgroup.closure (Set.range q) = ⊤ at hcover
  obtain ⟨q, w, hq, hw, hqgen⟩ := hcover
  have hw' (i : a.root) : w (QuotientGroup.mk (q i)) = weylGroup.ofIdx Q i :=
    (hw i).trans (hv i)
  let : Finite M := (compactCartanIntersection_finite_and_sq_eq_one G P hP.1 hT θ B hA).1
  let : Finite Mc := finite_preimage_of_finite C M
  let j := Subgroup.inclusion (show N ≤ Kc from inf_le_left)
  have hq' (i : a.root) : j (q i) = rot i (Real.pi / 2) := Subtype.ext (hq i)
  refine ⟨nA, nK, cA, cK, hLA, hLK, hcomp, a, hCartan, hs, hsi, φ, rot, hR, w, q,
    hq, hw', hneg, ?_, ?_⟩
  · ext v
    constructor
    · rintro ⟨u, rfl⟩
      exact (heA u) ▸ (eA u).property
    · intro hv
      obtain ⟨u, hu⟩ := eA.surjective ⟨v, hv⟩
      exact ⟨u, (heA u).symm.trans (congrArg Subtype.val hu)⟩
  · intro b
    have hHalf (δ : FDRep ℂ Mc) (hδ : IsPseudosphericalMType hR δ.ρ) :
        ∃ (mu₀ : Representation ℂ Kc δ)
          (hs₀ : IsSmoothFiniteRepresentation (I := IK) inferInstance mu₀),
          mu₀.comp (coveredCartanInclusion hR) = δ.ρ ∧
            HasRepresentationLevelAtMost _ mu₀ hs₀ (compactRootVectors hR) (1 / 2) := by
      obtain ⟨mu₀, ⟨hs₀, hres, _, hlev₀⟩, _⟩ :=
        existsUnique_pseudospherical_compact_extension_of_irreducible_cartan hR hp hi hneg ρ hρ
          hρi b f hf hdf hAcomm δ.ρ hδ hcartan (inferInstance : Module.Finite ℂ δ)
          (Module.finBasis ℂ δ).equivFun hM
      exact ⟨mu₀, hs₀, hres, hlev₀⟩
    exact genuinePetiteCompactParametrization_of_normalizedRootFamily (IG := Chart G) (IA := IA) (IK := IK) hR hp hi hcartan hneg ρ hρ hρi
      f hf hdf form hlen b hZ q hq' hqgen w hw' hHalf

end SplitCartan

end Langlands.RealCoveringGroups
