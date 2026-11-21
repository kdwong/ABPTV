import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedCompactness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactSymplecticLogarithm
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixReferenceCompact
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticCompactLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixKilling

/-! # The symplectic reference group and its compact subgroup -/

noncomputable section

open LieGroups Matrix Topology
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ
local notation "Form" => Matrix.J ι ℝ
set_option quotPrecheck false in
local notation "Kₘ" => ↥(symplecticOrthogonalSubgroup ι)

attribute [local instance] LieRing.ofAssociativeRing
local instance (priority := 2000) symplecticReferenceMatrixTopology : TopologicalSpace Mat :=
  let n : NormedAddCommGroup Mat := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
local instance symplecticReferenceMatrixComplete : CompleteSpace Mat :=
  FiniteDimensional.complete ℝ _
private instance symplecticReferenceRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

private def symplecticCompactUnits : Kₘ →* Matˣ where
  toFun g := ⟨g.val.val, g.val.val.transpose,
    (Matrix.mem_orthogonalGroup_iff (A := g.val.val)).mp g.property,
    (Matrix.mem_orthogonalGroup_iff' (A := g.val.val)).mp g.property⟩
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext rfl

private theorem compactSpace_symplecticReferenceMatrix : CompactSpace Kₘ := by
  let f : Kₘ → Mat := fun x ↦ x.val.val
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  apply isCompact_univ_iff.mp
  apply hf.isCompact_iff.mpr
  have hRange : Set.range f =
      (Matrix.orthogonalGroup (ι ⊕ ι) ℝ : Set Mat) ∩ {A | Aᵀ * Form * A = Form} := by
    ext A
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.property, SymplecticGroup.mem_iff'.mp x.val.property⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨⟨⟨A, SymplecticGroup.mem_iff'.mpr h₂⟩, h₁⟩, rfl⟩
  rw [Set.image_univ, hRange]
  exact (isCompact_orthogonalGroup_matrix (ι ⊕ ι)).inter_right
    (isClosed_eq ((continuous_id.matrix_transpose.mul continuous_const).mul continuous_id)
      continuous_const)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5500000 in
/-- The connected symplectic reference group has its prescribed
Cartan involution and the actual standard compact matrix subgroup.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_symplecticReferenceIntegration (r : ℕ) :
    let ι := Fin r
    let M := Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ
    let 𝔰 := LieAlgebra.Symplectic.sp ι ℝ
    let s := 𝔰.comap (unitsLieAlgebraEquiv (A := M)).toLieHom
    ∃ C : LieSubalgebraIntegration s,
      let I := 𝓘(ℝ, lieSubalgebraModelSubmodule s)
      let R := C.presentation.toMonoidHom
      ∃ (d : GroupLieAlgebra I C.Carrier ≃ₗ⁅ℝ⁆ 𝔰) (θ : MulAut C.Carrier)
        (hs : ContMDiff I I ∞ θ) (hi : ContMDiff I I ∞ θ.symm),
        (∀ X, (d X : M) = matrixGroupLieDifferential R C.presentation.contMDiff X) ∧
        (∀ X, (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ) ∧
        Function.Involutive θ ∧
        (∀ x, (R (θ x) : M) = (↑((R x)⁻¹) : M)ᵀ) ∧
        (∀ x, (R x : M) ∈ Matrix.symplecticGroup ι ℝ) ∧
        let L := cartanFixedSubgroup θ
        CompactSpace L ∧ ConnectedSpace L ∧
          ∃ (n : ℕ) (c₀ : ChartedSpace (Fin n → ℝ) (symplecticOrthogonalSubgroup ι)),
            letI := c₀
            ∃ k₀ : LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ (symplecticOrthogonalSubgroup ι),
              letI := k₀
              ∃ (c : ChartedSpace (Fin n → ℝ) L) (e : ↥(symplecticOrthogonalSubgroup ι) ≃* L),
                letI := c
                LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ L ∧
                ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ e ∧
                ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ e.symm ∧
                ContMDiff 𝓘(ℝ, Fin n → ℝ) I ∞ L.subtype ∧
                ∀ x, (R (e x).val : M) = x.val.val := by
  intro ι M 𝔰 s
  obtain ⟨C, d, θ, hd, hs, hinv, hθ, hθd⟩ :=
    exists_matrixReferenceIntegration 𝔰 symplecticNegativeTranspose (fun _ ↦ rfl)
  let I := 𝓘(ℝ, lieSubalgebraModelSubmodule s)
  let R := C.presentation.toMonoidHom
  let B := Matrix.J ι ℝ
  let L := cartanFixedSubgroup θ
  let : CompleteSpace (lieSubalgebraModelSubmodule s) := FiniteDimensional.complete ℝ _
  have hR : ContMDiff I 𝓘(ℝ, M) ∞ R := C.presentation.contMDiff
  have hRi := C.presentation.injective
  have he : θ.symm = θ := by
    ext x
    exact θ.injective ((θ.apply_symm_apply x).trans (hinv x).symm)
  have hi : ContMDiff I I ∞ θ.symm := he.symm ▸ hs
  have hD (X : GroupLieAlgebra I C.Carrier) :
      (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ :=
    congrArg Subtype.val (hθd X)
  have hform (x : C.Carrier) : (R x : M) ∈ Matrix.symplecticGroup ι ℝ := by
    apply SymplecticGroup.mem_iff'.mpr
    exact (matrixGroupHom_preserves_form_and_det_of_skewAdjoint R hR B
      (Matrix.isUnit_det_J ι ℝ).ne_zero (fun X ↦ (hd X) ▸ (d X).property) x).1
  obtain ⟨n, c₀, k₀⟩ := exists_symplecticOrthogonalSubgroup_lieStructure r
  let K := ↥(symplecticOrthogonalSubgroup ι)
  let J := 𝓘(ℝ, Fin n → ℝ)
  letI : ChartedSpace (Fin n → ℝ) K := c₀
  letI : LieGroup J ∞ K := k₀
  letI : PathConnectedSpace K := pathConnectedSpace_symplecticOrthogonalSubgroup
  letI : CompactSpace K := compactSpace_symplecticReferenceMatrix
  let Q : K →* Mˣ := symplecticCompactUnits
  have hQi : Function.Injective Q := fun x y h ↦
    Subtype.ext (Subtype.ext (congrArg Units.val h))
  have hQ : ContMDiff J 𝓘(ℝ, M) ∞ Q := by
    apply TauCeti.Lie.contMDiff_of_continuous_monoidHom
    have hval : Continuous (fun g : K ↦ (g.val.val : M)) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact Units.continuous_iff.mpr ⟨hval, hval.matrix_transpose⟩
  have hLie (v : GroupLieAlgebra J K) : matrixGroupLieDifferential Q hQ v ∈ 𝔰 :=
    matrixGroupLieDifferential_mem_skewAdjoint Q hQ B
      (fun x ↦ SymplecticGroup.mem_iff'.mp x.val.property) v
  obtain ⟨q, _, hq, _⟩ := exists_referenceMatrixHom 𝔰 R hR hRi d hd Q hQ hLie
  have hqR (x : K) : R (q x) = Q x := DFunLike.congr_fun hq x
  have hN : L.map R = Q.range := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      have hθx : θ x = x := hx
      have hx' := hθ x
      rw [hθx] at hx'
      have horth : (R x : M) ∈ Matrix.orthogonalGroup (ι ⊕ ι) ℝ := by
        apply (Matrix.mem_orthogonalGroup_iff' (ι ⊕ ι) ℝ).mpr
        have ht := congrArg Matrix.transpose hx'
        rw [transpose_transpose] at ht
        rw [ht, Units.inv_mul]
      exact ⟨⟨⟨(R x : M), hform x⟩, horth⟩, Units.ext rfl⟩
    · rintro _ ⟨x, rfl⟩
      refine ⟨q x, ?_, hqR x⟩
      change θ (q x) = q x
      apply hRi
      apply Units.ext
      rw [hθ, hqR]
      exact Matrix.transpose_transpose _
  obtain ⟨hc, hconn, c, e, hLg, hS, hSi, hInc, heq⟩ :=
    exists_referenceCompact_lieStructure 𝔰 R hR hRi d hd L Q hQ hQi hN hLie
  exact ⟨C, d, θ, hs, hi, hd, hD, hinv, hθ, hform, hc, hconn,
    n, c₀, k₀, c, e, hLg, hS, hSi, hInc, fun x ↦ congrArg Units.val (heq x)⟩

end Langlands.RealCoveringGroups
