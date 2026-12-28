import LanglandsLean.RepresentationTheory.RealCoveringGroups.BorelTraceNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactTangentGeometry
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.ImaginaryLeviCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactIntersection
import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.ParabolicCompactAction
import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.ExternalPiTensorDecomposition
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductBorelLogarithms
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteLeviBorelNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSelectedProductUnitarity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCartanPiFactorOccurrence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviProductGeometry
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryLeviComponents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviGenuineSeriesTransport
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.MultiplicityFreeEmbedding
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviRankOneRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviRootLengthRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactRootConjugation
import Mathlib.LinearAlgebra.DirectSum.Basis

/-! # The covering-side Levi equivalence with prescribed simple factors -/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open LieAlgebra LieGroups LieModule
open scoped Classical ContDiff Manifold

local notation "Chart" E:arg => 𝓘(ℝ, E)

local instance tangentFiniteDimensional {E Q : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group Q] [TopologicalSpace Q] [ChartedSpace E Q] :
    FiniteDimensional ℝ (GroupLieAlgebra (Chart E) Q) :=
  inferInstanceAs (FiniteDimensional ℝ E)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- The differential of the restricted logarithm on the linear Levi Borel
is surjective. The sum of the retained positive roots evaluated on it is
the trace of the Borel adjoint action.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem originalLinearLeviBorel_logarithmic_surjective_and_trace
    {EG EB EL EI ED G A : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG] [CompleteSpace EG]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB] [CompleteSpace EB]
    [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [CompleteSpace EL]
    [NormedAddCommGroup EI] [NormedSpace ℝ EI] [FiniteDimensional ℝ EI] [CompleteSpace EI]
    [NormedAddCommGroup ED] [NormedSpace ℝ ED] [FiniteDimensional ℝ ED] [CompleteSpace ED]
    [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace EG G] [LieGroup (Chart EG) ∞ G]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [IsKilling ℝ (GroupLieAlgebra (Chart EG) G)]
    (B L : Subgroup G) [IsTopologicalGroup L]
    [ChartedSpace EB B] [LieGroup (Chart EB) ∞ B]
    [ChartedSpace EL L] [LieGroup (Chart EL) ∞ L]
    [ChartedSpace EI ↥(B ⊓ L)] [LieGroup (Chart EI) ∞ ↥(B ⊓ L)]
    [ChartedSpace ED (B.comap L.subtype)] [LieGroup (Chart ED) ∞ (B.comap L.subtype)]
    (hB : ContMDiff (Chart EB) (Chart EG) ∞ B.subtype)
    (hL : ContMDiff (Chart EL) (Chart EG) ∞ L.subtype)
    (hI : ContMDiff (Chart EI) (Chart EG) ∞ (B ⊓ L).subtype)
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart EG) G))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra (Chart EG) G)]
    (H : a) (hH : ∀ α : a.root, α.1 H ≠ 0) (ν : a →ₗ[ℝ] ℂ)
    (c : a ≃ₗ[ℝ] A) (logA : B →* Multiplicative A)
    (hlog : ContMDiff (Chart EB) (Chart A) ∞ (fun b : B ↦ (logA b).toAdd))
    (hBimage : (homLieHom B.subtype hB).toLinearMap.range =
      a.toSubmodule ⊔ ⨆ α : {α : a.root // 0 < α.1 H}, (rootSpace a α.1.1).toSubmodule)
    (hLimage : (homLieHom L.subtype hL).toLinearMap.range =
      (imaginaryParameterCentralizer a ν).toSubmodule)
    (hCartan : ∀ (Y : GroupLieAlgebra (Chart EB) B) (hY : homLieHom B.subtype hB Y ∈ a),
      mfderiv (Chart EB) (Chart A) (fun b : B ↦ (logA b).toAdd) 1 Y =
        c ⟨homLieHom B.subtype hB Y, hY⟩) :
    let D := B.comap L.subtype
    let q := L.subtype.subgroupComap B
    let 𝔡 := GroupLieAlgebra (Chart ED) D
    let d := mfderiv (Chart ED) (Chart A) (fun x : D ↦ (logA (q x)).toAdd) 1
    let roots := (Finset.univ.filter (fun α : a.root ↦
      0 < α.1 H ∧ (ν (IsKilling.coroot α.1)).im = 0)).image
      (fun α ↦ (α.1 : a →ₗ[ℝ] ℝ).comp c.symm.toLinearMap)
    Function.Surjective d ∧
      ∀ X : 𝔡, (∑ α ∈ roots, α) (d X) = LinearMap.trace ℝ 𝔡 (LieAlgebra.ad ℝ 𝔡 X) := by
  intro D q 𝔡 d roots
  have hq : ContMDiff (Chart ED) (Chart EB) ∞ q :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom q
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  let j := L.subtype.comp D.subtype
  have hj : ContMDiff (Chart ED) (Chart EG) ∞ j := hB.comp hq
  let dj := homLieHom j hj
  have hji : Function.Injective dj := by
    let : Finite j.ker := by
      rw [MonoidHom.ker_eq_bot j (L.subtype_injective.comp D.subtype_injective)]
      infer_instance
    exact injective_mfderiv_of_finite_ker j hj
  let e := subgroupComapSubtypeInfEquiv B L
  have hEs : ContMDiff (Chart ED) (Chart EI) ∞ e :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom e.toMulEquiv.toMonoidHom e.continuous
  have hEi : ContMDiff (Chart EI) (Chart ED) ∞ e.symm :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom e.symm.toMulEquiv.toMonoidHom e.symm.continuous
  let E := equivLieEquiv e.toMulEquiv hEs hEi
  have heJ : (B ⊓ L).subtype.comp e.toMulEquiv.toMonoidHom = j := MonoidHom.ext fun _ ↦ rfl
  have hde := homLieDifferential_comp e.toMulEquiv.toMonoidHom (B ⊓ L).subtype hEs hI
  rw [heJ] at hde
  let S := Finset.univ.filter (fun α : a.root ↦
    0 < α.1 H ∧ (ν (IsKilling.coroot α.1)).im = 0)
  have hrange : dj.toLinearMap.range =
      (homLieHom B.subtype hB).toLinearMap.range ⊓ (homLieHom L.subtype hL).toLinearMap.range := by
    change (homLieDifferential (I := Chart ED) (J := Chart EG) j).toLinearMap.range = _
    rw [hde, ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp]
    change Submodule.map _ E.toLinearEquiv.toLinearMap.range = _
    rw [E.toLinearEquiv.range, Submodule.map_top]
    exact range_homLieDifferential_inf_eq B L hB hL hI
  have hImage : dj.toLinearMap.range = a.toSubmodule ⊔
      ⨆ α : {α : a.root // α ∈ S}, (rootSpace a α.1.1).toSubmodule := by
    let b := (homLieHom B.subtype hB).range
    rw [hrange, hLimage]
    change (b ⊓ imaginaryParameterCentralizer a ν).toSubmodule = _
    rw [borel_inf_imaginaryParameterCentralizer_toSubmodule a ν H hH b hBimage]
    congr 1
    apply le_antisymm
    · exact iSup_le fun α ↦ le_iSup (fun β : {α : a.root // α ∈ S} ↦
        (rootSpace a β.1.1).toSubmodule)
          ⟨α.1, by simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using α.2⟩
    · exact iSup_le fun α ↦ le_iSup (fun β : {α : a.root //
          0 < α.1 H ∧ (ν (IsKilling.coroot α.1)).im = 0} ↦ (rootSpace a β.1.1).toSubmodule)
          ⟨α.1, by simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using α.2⟩
  have hCartanD (X : 𝔡) (hX : dj X ∈ a) : d X = c ⟨dj X, hX⟩ := by
    let Y := homLieDifferential (I := Chart ED) (J := Chart EB) q X
    have heq : dj X = homLieHom B.subtype hB Y :=
      DFunLike.congr_fun (homLieDifferential_comp q B.subtype hq hB) X
    have hY : homLieHom B.subtype hB Y ∈ a := heq ▸ hX
    exact (mfderiv_comp_apply_of_eq (1 : D) (hlog.mdifferentiableAt (by simp))
      (hq.mdifferentiableAt (by simp)) q.map_one X).trans
        ((hCartan Y hY).trans (congrArg c (Subtype.ext heq.symm)))
  have hCartanRange : a.toSubmodule ≤ dj.toLinearMap.range := hImage.symm ▸ le_sup_left
  refine ⟨fun x ↦ ?_, fun X ↦ ?_⟩
  · obtain ⟨Y, hY⟩ := hCartanRange (c.symm x).property
    exact ⟨Y, (hCartanD Y (hY.symm ▸ (c.symm x).property)).trans
      ((congrArg c (Subtype.ext hY)).trans (c.apply_symm_apply x))⟩
  · exact borel_logarithmic_root_sum_eq_trace_ad (Chart ED) (Chart EG)
      j hj hji a S c (logA.comp q) (hlog.comp hq) hImage hCartanD X

end

section

open scoped ContDiff Manifold TensorProduct PiTensorProduct

attribute [local instance] complexModuleReal complexModuleScalarTower

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- The external tensor of finitely many smooth finite-dimensional
compact types is smooth for the actual product with smooth projections.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem isSmoothFiniteRepresentation_externalPiTensorProduct
    {ι E H : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    {E' H' K V : ι → Type*}
    [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)]
    [∀ i, TopologicalSpace (H' i)] (I' : ∀ i, ModelWithCorners ℝ (E' i) (H' i))
    [∀ i, Group (K i)] [∀ i, TopologicalSpace (K i)] [∀ i, ChartedSpace (H' i) (K i)]
    [ChartedSpace H (∀ i, K i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, Module.Finite ℂ (V i)]
    (hproj : ∀ i, ContMDiff I (I' i) ∞ (fun k : (∀ j, K j) ↦ k i))
    (ρ : ∀ i, Representation ℂ (K i) (V i))
    (hρ : ∀ i, IsSmoothFiniteRepresentation (I := I' i) inferInstance (ρ i)) :
    IsSmoothFiniteRepresentation (I := I) inferInstance (externalPiTensorProduct ρ) := by
  classical
  let b (i : ι) := Module.finBasis ℂ (V i)
  let B := Basis.piTensorProduct b
  let J := (i : ι) → Fin (Module.finrank ℂ (V i))
  let : Fintype J := Fintype.ofFinite ((i : ι) → Fin (Module.finrank ℂ (V i)))
  let e : (⨂[ℂ] i, V i) ≃ₗ[ℂ] (J → ℂ) := B.equivFun
  let : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := ⟨by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contDiff_mul.contMDiff⟩
  refine (isSmoothFiniteRepresentation_iff_contMDiff (F := J → ℂ) inferInstance
    (externalPiTensorProduct ρ) e).mpr ?_
  intro y
  induction y using PiTensorProduct.induction_on with
  | add y z hy hz =>
    have h : (fun k ↦ e (externalPiTensorProduct ρ k (y + z))) =
        (fun k ↦ e (externalPiTensorProduct ρ k y)) + (fun k ↦ e (externalPiTensorProduct ρ k z)) := by
      funext k
      simp only [map_add, Pi.add_apply]
    rw [h]
    exact hy.add hz
  | smul_tprod c v =>
    apply contMDiff_pi_space.mpr
    intro a
    let F (i : ι) (k : ∀ j, K j) := (b i).coord (a i) (ρ i (k i) (v i))
    have hF (i : ι) : ContMDiff I 𝓘(ℝ, ℂ) ∞ (F i) :=
      (contMDiff_linearMap_finite_orbit inferInstance (ρ i) (hρ i) ((b i).coord (a i))
        (v i)).comp (hproj i)
    have hf : (fun k ↦ e (externalPiTensorProduct ρ k
        (c • PiTensorProduct.tprod ℂ v)) a) = fun k ↦ c * ∏ i, F i k := by
      funext k
      change (B.repr (externalPiTensorProduct ρ k (c • PiTensorProduct.tprod ℂ v))) a = _
      rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
      change c * (B.repr (PiTensorProduct.map (fun i ↦ ρ i (k i)) (PiTensorProduct.tprod ℂ v))) a = _
      rw [PiTensorProduct.map_tprod, Basis.piTensorProduct_repr_tprod_apply]
      rfl
    rw [hf]
    exact contMDiff_const.mul (contMDiff_finsetProd (t := Finset.univ) (fun i _ ↦ hF i))

end

open LieAlgebra LieAlgebra.IsKilling LieGroups LieModule Langlands.RootData
open RealCoveringGroup Representation
open scoped Classical ContDiff DirectSum Manifold MonoidAlgebra

local notation "Chart" E:arg => 𝓘(ℝ, E)
local notation "Tangent" E:arg G:arg => GroupLieAlgebra (Chart E) G
local notation "SL" => RealSL 2
local notation "IS" => 𝓘(ℝ, ℝ × ℝ × ℝ)
local notation "sl" => SpecialLinear.sl (Fin 2) ℝ

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] tangentFiniteDimensional


/-- The full compact coefficient of a nonsplit factor retains its
normalized rotations, genuine central sign, and Cartan endpoint
condition.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
abbrev OriginalLeviFullCompactData
    {H Q EK I V : Type*} [Group H] [Group Q] [TopologicalSpace Q]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (D : AlgebraicDoubleCover H Q) (B K : Subgroup H) (r : I → ℝ → H)
    (σ : Representation ℂ (D.preimage (B ⊓ K)) V)
    (η : Representation ℂ (D.preimage K) V) : Prop :=
  σ (preimageCover D (B ⊓ K)).z = -1 ∧
  ∃ cl : ChartedSpace EK (D.preimage K), letI := cl
  ∃ lg : LieGroup 𝓘(ℝ, EK) ∞ (D.preimage K), letI := lg
  ∃ (rot : I → ℝ → D.preimage K) (h₀ : ∀ i, rot i 0 = 1)
    (hη : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, EK)) inferInstance η),
    (∀ i, Continuous (rot i)) ∧
    (∀ i t, D.proj (rot i t) = r i t) ∧
    (∀ i, ∃ x : D.preimage (B ⊓ K),
      Subgroup.inclusion (Subgroup.comap_mono inf_le_right) x = rot i Real.pi ∧
      ¬ Module.End.HasEigenvalue (σ x) (-1)) ∧
    HasRepresentationLevelAtMost inferInstance η hη
      (fun i ↦ rootCompactGenerator (I := 𝓘(ℝ, EK)) (rot i) (h₀ i)) (1 / 2)

/-- The prescribed simple-factor pullback splits when the component
has no metaplectic simple root. In the other case it is identified
over the simple group with its prescribed connected double cover.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
abbrev OriginalLeviFactorCoverCases
    {G H X W : Type*} [Group G] [Group H] [Group X] [Group W]
    [TopologicalSpace H] [TopologicalSpace X] [TopologicalSpace W]
    (C : AlgebraicDoubleCover G X) (D : AlgebraicDoubleCover H W)
    (f : H →* G) (metaplectic : Prop) : Prop :=
  let E := doubleCoverPullbackSubgroup C f
  let q := (doubleCoverPullback C f).proj
  (¬ metaplectic → ∃ s : H →* E, Continuous s ∧ q.comp s = MonoidHom.id H) ∧
  (metaplectic → ∃ e : E ≃ₜ* W,
    (∀ x, D.proj (e x) = q x) ∧ e (doubleCoverPullback C f).z = D.z)

section

variable {ι G X : Type} [Fintype ι] [decIndex : DecidableEq ι]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]
  (C : AlgebraicDoubleCover G X) (B L : Subgroup G) (θ : MulAut G)
  {H : ι → Type} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
  (u : ∀ i, H i →* L)

set_option quotPrecheck false in
local notation "K" => cartanFixedSubgroup θ
set_option quotPrecheck false in
local notation "L̃" => C.preimage L
set_option quotPrecheck false in
local notation "BL" => B.subgroupOf L
set_option quotPrecheck false in
local notation "KL" => (K).subgroupOf L
set_option quotPrecheck false in
local notation "B̃L" => (preimageCover C L).preimage BL
set_option quotPrecheck false in
local notation "K̃L" => (preimageCover C L).preimage KL
set_option quotPrecheck false in
local notation "f" => (fun i ↦ L.subtype.comp (u i))
local notation "D[" i "]" => doubleCoverPullback C (f i)
local notation "Q[" i "]" => doubleCoverPullbackSubgroup C (f i)
local notation "B[" i "]" => B.comap (f i)
set_option quotPrecheck false in
local notation "K[" i "]" => (K).comap (f i)
set_option quotPrecheck false in
local notation "B̃[" i "]" => (D[i]).preimage (B[i])
set_option quotPrecheck false in
local notation "K̃[" i "]" => (D[i]).preimage (K[i])
local notation "M̃[" i "]" => ((B̃[i]) ⊓ (K̃[i]) : Subgroup (Q[i]))

/-- Equation (8.2)(b) for the exact normalized inducing actions.
The Levi retraction and the simple-factor retractions project to the
original linear retractions. The comparison holds for every choice
of irreducible constituents of the restricted finite Cartan types.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
abbrev OriginalLeviEquation82b
    {E_L V U : Type} {F A EK I : ι → Type}
    [NormedAddCommGroup E_L] [NormedSpace ℝ E_L] [FiniteDimensional ℝ E_L] [CompleteSpace E_L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedSpace ℝ U]
    [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] [∀ i, CompleteSpace (F i)]
    [∀ i, NormedAddCommGroup (EK i)] [∀ i, NormedSpace ℝ (EK i)]
    [∀ i, NormedAddCommGroup (A i)] [∀ i, NormedSpace ℝ (A i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, ChartedSpace (F i) (H i)] [∀ i, LieGroup (Chart (F i)) ∞ (H i)]
    [ChartedSpace E_L L] [LieGroup (Chart E_L) ∞ L]
    (hC : IsTopologicalDoubleCover C) (hf : ∀ i, Continuous (f i))
    (m_L : BL →* ↥(BL ⊓ KL)) (m : ∀ i, B[i] →* ↥(B[i] ⊓ K[i]))
    (ℓ : B →* Multiplicative V) (ℓH : ∀ i, B[i] →* Multiplicative (A i))
    (r₀ : Finset (V →ₗ[ℝ] ℝ)) (r : ∀ i, Finset (A i →ₗ[ℝ] ℝ))
    (νV : V →ₗ[ℝ] ℂ) (Z : Submodule ℝ V) (d : ∀ i, A i →L[ℝ] V)
    (κ : Representation ℂ (C.preimage K) U)
    (rotProj : ∀ i, I i → ℝ → H i) : Prop :=
    let p_L := C.proj.subgroupComap L
    let hcov := preimage_proj_isCoveringMap C L hC
    letI : ChartedSpace E_L L̃ := localHomeomorphPullbackChartedSpace hcov.isLocalHomeomorph
    letI : LieGroup (Chart E_L) ∞ L̃ := localHomeomorphPullback_lieGroup p_L hcov.isLocalHomeomorph
    let κ₀ := κ.comp (L̃.subtype.subgroupComap (C.preimage K))
    let δ₀ := κ₀.comp (Subgroup.inclusion (show B̃L ⊓ K̃L ≤ K̃L from inf_le_right))
    let ℓ₀ := ℓ.comp ((C.proj.comp L̃.subtype).subgroupComap B)
    let jM (i : ι) : ↥(M̃[i]) →* C.preimage (B ⊓ K) :=
      doubleCoverPullbackPreimageToAmbient C (f i) (B ⊓ K)
    let δ := κ.comp (Subgroup.inclusion (show C.preimage (B ⊓ K) ≤ C.preimage K from
      Subgroup.comap_mono inf_le_right))
    (∀ i x, (νV (d i x)).im = 0) ∧
    ∃ m₀ : B̃L →* ↥(B̃L ⊓ K̃L),
      Continuous m₀ ∧ (∀ z, m₀ (Subgroup.inclusion inf_le_left z) = z) ∧
      (p_L.subgroupComap (BL ⊓ KL)).comp m₀ = m_L.comp (p_L.subgroupComap BL) ∧
      (∃ T : ∀ i, Subrepresentation (δ.comp (jM i)), ∀ i, IsIrreducible (T i).toRepresentation) ∧
      ∀ (T : ∀ i, Subrepresentation (δ.comp (jM i))),
      (∀ i, IsIrreducible (T i).toRepresentation) →
      ∃ (mF : ∀ i, B̃[i] →* ↥(M̃[i])) (η : ∀ i, Representation ℂ (K̃[i]) (T i).toSubmodule),
        (∀ i, Continuous (mF i)) ∧
        (∀ i, ConnectedSpace (mF i).ker) ∧
        (∀ i, (mF i).comp (Subgroup.inclusion inf_le_left) = MonoidHom.id (M̃[i])) ∧
        (∀ i, ((D[i]).proj.subgroupComap (B[i] ⊓ K[i])).comp (mF i) =
          (m i).comp ((D[i]).proj.subgroupComap (B[i]))) ∧
        (∀ i, (η i).comp (Subgroup.inclusion (show M̃[i] ≤ K̃[i] from inf_le_right)) = (T i).toRepresentation) ∧
        let factorTest (i : ι) : Prop :=
          let hP := (isTopologicalDoubleCover_doubleCoverPullback C (f i) hC
            (hf i)).isLocalHomeomorph
          letI : ChartedSpace (F i) (Q[i]) := localHomeomorphPullbackChartedSpace hP
          letI : LieGroup (Chart (F i)) ∞ (Q[i]) := localHomeomorphPullback_lieGroup (D[i]).proj hP
          let ℓF := (ℓH i).comp ((D[i]).proj.subgroupComap (B[i]))
          let νF := νV.comp (d i).toLinearMap
          let PF := normalizedPrincipalSeries (Chart (F i)) (B̃[i]) (K̃[i]) (mF i) ℓF
            (T i).toRepresentation (r i) νF
          let : AddCommGroup PF.toSubmodule := Submodule.addCommGroup (R := ℂ) PF.toSubmodule
          IsUnitarizableDistinguishedConstituent (L := Tangent (F i) (Q[i])) PF.toRepresentation
            (normalizedPrincipalSeriesLieAction (Chart (F i)) (B̃[i]) (K̃[i])
              (mF i) ℓF (T i).toRepresentation (r i) νF) (η i)
        (∀ i, ConnectedSpace (Q[i]) →
          OriginalLeviFullCompactData (EK := EK i) (D[i]) (B[i]) (K[i])
            (rotProj i) (T i).toRepresentation (η i)) ∧
        (∀ i, (∃ s : H i →* Q[i], Continuous s ∧ (D[i]).proj.comp s = MonoidHom.id (H i)) →
          (factorTest i ↔ SphericalPrincipalSeriesUnitarizable (F := F i) (B[i]) (K[i])
            (m i) (ℓH i) (r i) (νV.comp (d i).toLinearMap))) ∧
        (let P₀ := normalizedPrincipalSeries (Chart E_L) B̃L K̃L m₀ ℓ₀ δ₀ r₀ νV
        let : AddCommGroup P₀.toSubmodule := Submodule.addCommGroup (R := ℂ) P₀.toSubmodule
        IsUnitarizableDistinguishedConstituent (L := Tangent E_L L̃) P₀.toRepresentation
          (normalizedPrincipalSeriesLieAction (Chart E_L) B̃L K̃L m₀ ℓ₀ δ₀ r₀ νV) κ₀ ↔
        (∀ x : Z, (νV (x : V)).re = 0) ∧ ∀ i, factorTest i)

end

end Langlands.RealCoveringGroups
