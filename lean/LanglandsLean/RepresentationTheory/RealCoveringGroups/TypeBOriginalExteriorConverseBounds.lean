import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalGenuinePetiteExhaustion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalNormalizerMultiplicityData
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBSpinOddExteriorMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBSpinTableSixStatement
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalExteriorOneColumn
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExternalTensorGroupIrreducibility
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductCompactSpectrum

/-!
# Converse for the original genuine petite compact types

Unverified draft; see original-genuine-petite-converse-proof.md.
The bounds concern every original normalized root, and inducing occurrences
are maps on the literal original covering Cartan.
-/

noncomputable section

open Matrix Module Set Representation RealCoveringGroup LieAlgebra LieModule
open LieAlgebra.Orthogonal Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold TensorProduct Matrix.Norms.Operator BigOperators

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option Elab.async true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxErrors 25

attribute [local instance] tensorAddCommGroup directSumTensorAddCommGroup
  LieRing.ofAssociativeRing
  isCartanSubalgebra_typeBDiagonalCartan isTriangularizable_typeBDiagonalCartan
open scoped SpecialOrthogonalCayley

local instance originalGenuineConverseRealModule (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V
local instance originalGenuineConverseScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V
local instance originalGenuineConverseTensorGroup (V W : Type*) [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] : AddCommGroup (V ⊗[ℂ] W) := TensorProduct.addCommGroup

section ExteriorSmoothness

variable {J Γ E H : Type*} [Fintype J] [LinearOrder J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [Group Γ] [TopologicalSpace Γ] [ChartedSpace H Γ]

set_option backward.isDefEq.respectTransparency false in
/-- A single exterior action with smooth matrix entries is smooth. The
degree-zero tensor comparison uses the public exterior-tensor theorem. -/
theorem typeBOriginal_matrixExterior_smooth
    (r : Γ →* Matrix J J ℂ)
    (hr : ∀ i j, ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g ↦ r g i j)) (k : ℕ) :
    IsSmoothFiniteRepresentation (I := I) inferInstance (matrixExteriorPowerRepresentation r k) := by
  let h := isSmoothFiniteRepresentation_tprod_matrixExteriorPowers r r k 0 inferInstance hr hr
  exact isSmoothFiniteRepresentation_of_representationEquiv h
    (matrixExteriorTensor_rightDegreeZeroEquiv r k)

/-- The actual orthogonal exterior pullback is smooth whenever its actual
coordinate matrix entries are smooth. -/
theorem typeBOriginal_compactExterior_smooth
    (q : Γ →* Matrix.specialOrthogonalGroup J ℝ)
    (hq : ∀ i j, ContMDiff I 𝓘(ℝ, ℂ) ∞
      (fun g ↦ ((q g).val i j : ℂ))) (k : ℕ) :
    IsSmoothFiniteRepresentation (I := I) inferInstance
      ((compactExteriorPowerRepresentation («ι» := J) k).comp q) := by
  let r : Γ →* Matrix J J ℂ :=
    (algebraMap ℝ ℂ).mapMatrix.toMonoidHom.comp
      ((Matrix.specialOrthogonalGroup J ℝ).subtype.comp q)
  exact typeBOriginal_matrixExterior_smooth r hq k

variable {B : Type*} [Fintype B] [DecidableEq B]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- Every single exterior power has bound one on a smooth curve whose
actual orthogonal projection is a normalized coordinate-plane rotation. -/
theorem typeBOriginal_exterior_plane_bound
    (q : Γ →* Matrix.specialOrthogonalGroup J ℝ) (k : ℕ)
    (hs : IsSmoothFiniteRepresentation (I := I) inferInstance
      ((compactExteriorPowerRepresentation («ι» := J) k).comp q))
    (γ : ℝ → Γ) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hγ₀ : γ 0 = 1)
    (e : Fin 2 ⊕ B ≃ J) (he : ∀ t, q (γ t) = typeACompactPlaneRotation e t) :
    ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance
      ((compactExteriorPowerRepresentation («ι» := J) k).comp q) hs
      (rootCompactGenerator (I := I) γ hγ₀)).HasEigenvalue z → ‖z‖ ≤ 1 := by
  obtain ⟨b, hb⟩ := typeACompactPlaneRotation_coordinate_weights e
  let m₀ (i : J) : ℤ :=
    (if i = e (.inl 0) then 1 else 0) - (if i = e (.inl 1) then 1 else 0)
  let m (S : powersetCard J k) : ℤ := ∑ i, m₀ (powersetCard.ofFinEmbEquiv.symm S i)
  apply rotationSpectralNormBound_of_exponential_basis inferInstance _ hs γ hγ hγ₀
    (b.exteriorPower k) m ?_ 1 ?_
  · intro t S
    change exteriorPower.map k (((algebraMap ℝ ℂ).mapMatrix (q (γ t)).val).toLin')
      (b.exteriorPower k S) = _
    rw [he]
    exact exteriorPower_eigenbasis_of_diagonal_curve k b _ m₀ t (hb t) S
  · intro S
    have hbnd : (-1 : ℤ) ≤ m S ∧ m S ≤ 1 :=
      subset_planeWeight_bounds (e (.inl 0)) (e (.inl 1)) S
    rw [Complex.norm_intCast, abs_le]
    exact ⟨by exact_mod_cast hbnd.1, by exact_mod_cast hbnd.2⟩

end ExteriorSmoothness

section LeftExteriorBounds

variable {n : ℕ} {L V : Type*}
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

local notation "J₀" => Unit ⊕ Fin (n + 1)
local notation "Jₗ" => Fin (n + 2)
local notation "Uₗ" => (Fin 2 ⊕ Fin (Fintype.card Jₗ - 2)) ≃ Jₗ
local notation "Sₗ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so Jₗ ℝ)
local notation "Iₗ" => 𝓘(ℝ, ↥Sₗ)

local instance originalConversePositiveOrder : LinearOrder J₀ :=
  inferInstanceAs (LinearOrder (Unit ⊕ₗ Fin (n + 1)))

variable (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ Fin (n + 1)) ℝ) L)
  (hpL : IsCoveringMap (CL.proj : L → _))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- The native positive exterior pullback is smooth and has plane level one
in the actual covering atlas used by the original factor comparison. -/
theorem typeBOriginalLeftExterior_plane_properties (k : ℕ) :
    let CL' := typeBPositiveCoordinateCover CL
    let hpL' := typeBPositiveCoordinateCover_isCoveringMap CL hpL
    letI := typeACoveredCompactChartedSpace CL' hpL'
    letI := typeACoveredCompactLieGroup CL' hpL'
    let ρ := (compactExteriorPowerRepresentation («ι» := J₀) k).comp CL.proj
    ρ CL.z = 1 ∧ ∃ hs : IsSmoothFiniteRepresentation (I := Iₗ) inferInstance ρ,
      HasRepresentationLevelAtMost (I := Iₗ) inferInstance ρ hs
        (fun e : Uₗ ↦ rootCompactGenerator (I := Iₗ)
          (typeACoveredCompactPlaneRotation CL' hpL' e)
          (typeACoveredCompactPlaneRotation_zero CL' hpL' e)) 1 := by
  intro CL' hpL'
  letI := typeACoveredCompactChartedSpace CL' hpL'
  letI := typeACoveredCompactLieGroup CL' hpL'
  intro ρ
  let F := specialOrthogonalReindex (typeBPositiveCoordinateEquiv n)
  let p := typeBPositiveCoordinateEquiv n
  have hproj (g : L) : F (CL.proj g) = CL'.proj g := rfl
  have hsproj : ContMDiff Iₗ 𝓘(ℝ, ↥Sₗ) ∞ CL'.proj :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom _ hpL'.continuous
  have hentry (i j : J₀) : ContMDiff Iₗ 𝓘(ℝ, ℂ) ∞
      (fun g : L ↦ ((CL.proj g).val i j : ℂ)) := by
    have h := Complex.ofRealCLM.contDiff.contMDiff.comp
      ((contMDiff_specialOrthogonalCayley_entry (p i) (p j)).comp hsproj)
    convert h using 1
    funext g
    change ((CL.proj g).val i j : ℂ) = ((CL'.proj g).val (p i) (p j) : ℂ)
    rw [← hproj g, specialOrthogonalCoordinateReindex_val]
    simp [Matrix.reindex, Matrix.submatrix, p]
  let hs := typeBOriginal_compactExterior_smooth CL.proj hentry k
  refine ⟨by change (compactExteriorPowerRepresentation («ι» := J₀) k) (CL.proj CL.z) = 1
             rw [CL.proj_z, map_one], hs, by norm_num, ?_⟩
  intro e z hz
  let e₀ := e.trans p.symm
  have he₀ (t : ℝ) : CL.proj (typeACoveredCompactPlaneRotation CL' hpL' e t) =
      typeACompactPlaneRotation e₀ t := by
    apply F.injective
    rw [hproj, typeACoveredCompactPlaneRotation_proj,
      specialOrthogonalCoordinateReindex_plane]
    congr 1
    ext i
    change (e i).val = (p (p.symm (e i))).val
    exact congrArg Fin.val (p.apply_symm_apply (e i)).symm
  exact typeBOriginal_exterior_plane_bound CL.proj k hs
    (typeACoveredCompactPlaneRotation CL' hpL' e)
    (contMDiff_typeACoveredCompactPlaneRotation CL' hpL' e)
    (typeACoveredCompactPlaneRotation_zero CL' hpL' e) e₀ he₀ z hz

local instance originalConverseHodgeGroup
    (k : ℕ) (hk : 2 * k = Fintype.card J₀) (u : ℂ) :
    AddCommGroup ↥(compactMiddleExteriorEigenspace («J» := J₀) k hk u).toSubmodule :=
  Submodule.addCommGroup _

set_option backward.isDefEq.respectTransparency false in
/-- The actual native middle-Hodge pullback inherits smoothness and the
unit plane bound through its invariant inclusion in the exterior power. -/
theorem typeBOriginalLeftMiddle_plane_properties
    (k : ℕ) (hk : 2 * k = Fintype.card J₀) (u : ℂ) :
    let CL' := typeBPositiveCoordinateCover CL
    let hpL' := typeBPositiveCoordinateCover_isCoveringMap CL hpL
    letI := typeACoveredCompactChartedSpace CL' hpL'
    letI := typeACoveredCompactLieGroup CL' hpL'
    let ρ := (compactMiddleExteriorEigenspace («J» := J₀) k hk u).toRepresentation.comp CL.proj
    ρ CL.z = 1 ∧ ∃ hs : IsSmoothFiniteRepresentation (I := Iₗ) inferInstance ρ,
      HasRepresentationLevelAtMost (I := Iₗ) inferInstance ρ hs
        (fun e : Uₗ ↦ rootCompactGenerator (I := Iₗ)
          (typeACoveredCompactPlaneRotation CL' hpL' e)
          (typeACoveredCompactPlaneRotation_zero CL' hpL' e)) 1 := by
  intro CL' hpL'
  letI := typeACoveredCompactChartedSpace CL' hpL'
  letI := typeACoveredCompactLieGroup CL' hpL'
  intro ρ
  let E := (compactExteriorPowerRepresentation («ι» := J₀) k).comp CL.proj
  obtain ⟨hz, hsE, hlevel⟩ := typeBOriginalLeftExterior_plane_properties CL hpL k
  let F : IntertwiningMap ρ E :=
    ⟨(compactMiddleExteriorEigenspace («J» := J₀) k hk u).toSubmodule.subtype,
      fun g ↦ LinearMap.ext (fun v ↦ rfl)⟩
  have hiF : Function.Injective F := Subtype.val_injective
  let hs := isSmoothFiniteRepresentation_of_injective_intertwining
    inferInstance inferInstance E ρ hsE F.toLinearMap hiF (fun _ _ ↦ rfl)
  refine ⟨?_, hs, hlevel.of_injective_intertwining F hiF⟩
  change (compactMiddleExteriorEigenspace («J» := J₀) k hk u).toRepresentation (CL.proj CL.z) = 1
  rw [CL.proj_z, map_one]

set_option backward.isDefEq.respectTransparency false in
/-- Every native positive-degree exterior or Hodge row is irreducible,
smooth, trivial on the left covering element, and of plane level one. -/
theorem typeBOriginalLeftRow_converse_properties
    (ρ : Representation ℂ L V) (hrow : HasTypeBOriginalNontrivialLeftExteriorRow CL ρ) :
    let CL' := typeBPositiveCoordinateCover CL
    let hpL' := typeBPositiveCoordinateCover_isCoveringMap CL hpL
    letI := typeACoveredCompactChartedSpace CL' hpL'
    letI := typeACoveredCompactLieGroup CL' hpL'
    IsIrreducible ρ ∧ ρ CL.z = 1 ∧
      ∃ hs : IsSmoothFiniteRepresentation (I := Iₗ) inferInstance ρ,
        HasRepresentationLevelAtMost (I := Iₗ) inferInstance ρ hs
          (fun e : Uₗ ↦ rootCompactGenerator (I := Iₗ)
            (typeACoveredCompactPlaneRotation CL' hpL' e)
            (typeACoveredCompactPlaneRotation_zero CL' hpL' e)) 1 := by
  intro CL' hpL'
  letI := typeACoveredCompactChartedSpace CL' hpL'
  letI := typeACoveredCompactLieGroup CL' hpL'
  have transfer {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (σ : Representation ℂ L W) [IsIrreducible σ]
      (A : Representation.Equiv ρ σ) (hz : σ CL.z = 1)
      (hs : IsSmoothFiniteRepresentation (I := Iₗ) inferInstance σ)
      (hb : HasRepresentationLevelAtMost (I := Iₗ) inferInstance σ hs
        (fun e : Uₗ ↦ rootCompactGenerator (I := Iₗ)
          (typeACoveredCompactPlaneRotation CL' hpL' e)
          (typeACoveredCompactPlaneRotation_zero CL' hpL' e)) 1) :
      IsIrreducible ρ ∧ ρ CL.z = 1 ∧
        ∃ hρ : IsSmoothFiniteRepresentation (I := Iₗ) inferInstance ρ,
          HasRepresentationLevelAtMost (I := Iₗ) inferInstance ρ hρ
            (fun e : Uₗ ↦ rootCompactGenerator (I := Iₗ)
              (typeACoveredCompactPlaneRotation CL' hpL' e)
              (typeACoveredCompactPlaneRotation_zero CL' hpL' e)) 1 := by
    let hρ := isSmoothFiniteRepresentation_of_representationEquiv hs A.symm
    have hzρ : ρ CL.z = 1 := by
      ext v
      apply A.injective
      change A (ρ CL.z v) = A v
      have H := LinearMap.congr_fun (A.toIntertwiningMap.isIntertwining' CL.z) v
      change A (ρ CL.z v) = σ CL.z (A v) at H
      rw [hz] at H
      simpa only [Module.End.one_apply] using H
    exact ⟨irreducible_of_representationEquiv A, hzρ, hρ,
      (hasRepresentationLevelAtMost_iff_of_equiv _ _ _ _ hρ hs A _ 1).mpr hb⟩
  obtain ⟨k, hk, hrow⟩ := hrow
  rcases hrow with ⟨hsmall, ⟨A⟩⟩ | ⟨hmiddle, u, hu, ⟨A⟩⟩
  · letI := irreducible_orthogonalExteriorPower_below_middle k hsmall
    letI : IsIrreducible ((compactExteriorPowerRepresentation («ι» := J₀) k).comp CL.proj) :=
      (irreducible_comp_surjective_iff CL.proj CL.surjective _).mpr inferInstance
    obtain ⟨hz, hs, hb⟩ := typeBOriginalLeftExterior_plane_properties CL hpL k
    exact transfer _ A hz hs hb
  · letI := irreducible_orthogonalMiddleExterior_eigenspace k hmiddle u hu
    letI : IsIrreducible
        ((compactMiddleExteriorEigenspace («J» := J₀) k hmiddle u).toRepresentation.comp CL.proj) :=
      (irreducible_comp_surjective_iff CL.proj CL.surjective _).mpr inferInstance
    obtain ⟨hz, hs, hb⟩ := typeBOriginalLeftMiddle_plane_properties CL hpL k hmiddle u
    exact transfer _ A hz hs hb

end LeftExteriorBounds


end Langlands.RealCoveringGroups
