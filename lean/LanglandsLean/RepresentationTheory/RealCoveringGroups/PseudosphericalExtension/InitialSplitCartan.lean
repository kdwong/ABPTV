import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalExtension.SplitTorusExponential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalExtension.MatrixJordanExponential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalExtension.SplitTorusTrace
import LanglandsLean.RepresentationTheory.RealCoveringGroups.BorelStableSplitTorus
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicAdjointComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexMatrixExponentialMembership

/-!
# The split Cartan subalgebra of a maximal split torus

## Knowledge base

The geometric prerequisites of Proposition 5.2.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite TauCeti
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open LieAlgebra LieModule
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicitySmooth originalRealLieSimplicityTopology originalRealLieSimplicityCharts
  originalRealLieSimplicityLieGroup originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityFinite

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance initialSplitMaximalTorusAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

private abbrev initialTorusMatrixHom {G : Grp (Over S)} {n : ℕ}
    (f : G ⟶ GeneralLinear.groupScheme ℝ n) :
    (pt ⟶ G.X) →* (Matrix (Fin n) (Fin n) ℝ)ˣ := generalLinearRealPointHom G.X.left n f

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4800000 in
/-- The differential of an arbitrary geometrically maximal split torus
in the original group is a split Cartan subalgebra. -/
theorem splitMaximalTorus_realDifferential_isSplitCartan
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom]
    (T : Subobject G) (hT : IsGeometricMaximalTorus ℝ ℂ G T)
    (hSplit : IsSplitTorus ℝ (T : Grp (Over S)))
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (pt ⟶ G.X))
    (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z}) :
    let A := (T : Grp (Over S))
    letI : IsClosedImmersion T.arrow.hom.hom.left := hT.1
    letI : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    letI : Smooth A.X.hom := hSplit.smooth
    let j := T.arrow.hom.hom.left
    letI : j.IsOver S := ⟨Over.w T.arrow.hom.hom⟩
    letI : IsMonHom (j.asOver S) := inferInstanceAs (IsMonHom T.arrow.hom.hom)
    let dT := LieGroups.homLieHom (I := Chart A) (J := Chart G)
      (show (pt ⟶ A.X) →* (pt ⟶ G.X) from realPointsMap j)
      (contMDiff_realPointsMap A.X.left j)
    dT.range.IsCartanSubalgebra ∧ IsTriangularizable ℝ dT.range (Tangent G) := by
  let A := (T : Grp (Over S))
  let : IsClosedImmersion T.arrow.hom.hom.left := hT.1
  let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : Smooth A.X.hom := hSplit.smooth
  let : IsAlgebraicGroup G.X.left S :=
    { toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
      toLocallyOfFiniteType := inferInstance }
  let j := T.arrow.hom.hom.left
  let : j.IsOver S := ⟨Over.w T.arrow.hom.hom⟩
  let : IsMonHom (j.asOver S) := inferInstanceAs (IsMonHom T.arrow.hom.hom)
  let J : (pt ⟶ A.X) →* (pt ⟶ G.X) := realPointsMap j
  let hJ : ContMDiff (Chart A) (Chart G) ∞ J := contMDiff_realPointsMap A.X.left j
  let dT := LieGroups.homLieHom J hJ
  let a := dT.range
  have hSplit' : IsSplitTorus ℝ (Grp.mk (A.X.left.asOver S)) := hSplit
  refine torusDifferential_range_isCartanSubalgebra_and_isTriangularizable_of_zero_weight
    G.X.left A.X.left j hSplit' ?_
  change ∀ X : Tangent G, X ∈ a ↔ ∀ v : Tangent A, ⁅dT v, X⁆ = 0
  obtain ⟨n, f, hf, hfθ⟩ :=
    exists_algebraic_cartanMatrix_closedImmersion G ϑ hϑ θ hreal hc
  let : IsClosedImmersion f.hom.hom.left := hf
  let M := Matrix (Fin n) (Fin n) ℝ
  let V := Matrix (Fin n) (Fin n) ℂ
  let r := initialTorusMatrixHom f
  have hr : ContMDiff (Chart G) 𝓘(ℝ, M) ∞ r :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom r
      (continuous_generalLinearRealPointHom G.X.left n f)
  have hrinj : Function.Injective r := injective_generalLinearRealPointHom G.X.left n f
  let : Finite r.ker := by
    rw [r.ker_eq_bot_iff.mpr hrinj]
    infer_instance
  let eM := LieGroups.unitsLieAlgebraEquiv (A := M)
  let ρ := eM.toLieHom.comp (LieGroups.homLieHom r hr)
  have hρi : Function.Injective ρ := eM.injective.comp (injective_mfderiv_of_finite_ker r hr)
  let i := ϑ.hom.hom.left
  let : i.IsOver S := ⟨Over.w ϑ.hom.hom⟩
  let : IsMonHom (i.asOver S) := inferInstanceAs (IsMonHom ϑ.hom.hom)
  have hθs : ContMDiff (Chart G) (Chart G) ∞ θ := by
    rw [show (θ : (pt ⟶ G.X) → (pt ⟶ G.X)) = realPointsMap i from funext hreal]
    exact contMDiff_realPointsMap G.X.left i
  have hinv : Function.Involutive θ := by
    intro x
    rw [hreal, hreal, Category.assoc, ← Grp.comp_hom_hom, hϑ, Grp.id_hom_hom, Category.comp_id]
  have hθi : ContMDiff (Chart G) (Chart G) ∞ θ.symm := by
    rw [show (θ.symm : (pt ⟶ G.X) → (pt ⟶ G.X)) = θ from funext (fun x ↦
      θ.injective ((θ.apply_symm_apply x).trans (hinv x).symm))]
    exact hθs
  let τ := mulAutDifferential θ hθs hθi
  have hρτ (X : Tangent G) : ρ (τ X) = -(ρ X)ᵀ :=
    matrixLieDifferential_neg_transpose θ hθs r hr hfθ X
  have hpair := matrixTracePairing_nondegenerate_of_negativeTranspose ρ hρi τ hρτ
  let rA := initialTorusMatrixHom (T.arrow ≫ f)
  have hcomp : rA = r.comp J := MonoidHom.ext fun _ ↦ rfl
  have hrA : ContMDiff (Chart A) 𝓘(ℝ, M) ∞ rA := by
    rw [hcomp]
    exact hr.comp hJ
  let dA := eM.toLieHom.comp (LieGroups.homLieHom rA hrA)
  have hdA (v : Tangent A) : dA v = ρ (dT v) := by
    have h := LieGroups.homLieDifferential_comp J r hJ hr
    rw [← hcomp] at h
    exact congrArg (fun d : Tangent A →L[ℝ] GroupLieAlgebra 𝓘(ℝ, M) Mˣ ↦ eM (d v)) h
  have hab (v w : Tangent A) : ⁅dT v, dT w⁆ = 0 := by
    have hfixed (p : pt ⟶ A.X) : LieGroups.lieAdjoint (I := Chart G) (J p) (dT w) = dT w := by
      have hconj : (MulAut.conj p).toMonoidHom = MonoidHom.id (pt ⟶ A.X) := by
        apply MonoidHom.ext
        intro q
        change p * q * p⁻¹ = q
        rw [Langlands.Tori.realPoints_mul_comm A hSplit p q, mul_inv_cancel_right]
      have hAd : LieGroups.lieAdjoint (I := Chart A) p w = w := by
        simp only [LieGroups.lieAdjoint, hconj, LieGroups.homLieDifferential_id,
          ContinuousLinearMap.id_apply]
      have h := LieGroups.homLieDifferential_adjoint (I := Chart A) (J := Chart G) J hJ p w
      rw [hAd] at h
      exact h.symm
    exact (lieAdjoint_fixed_iff_lieBracket_zero G.X.left A.X.left j hSplit' (dT w)).mp hfixed v
  let : IsLieAbelian a := by
    constructor
    rintro ⟨x, v, rfl⟩ ⟨y, w, rfl⟩
    apply Subtype.ext
    exact hab v w
  let Ξ := Langlands.Tori.CharacterGroup RR (Grp.mk (A.X.left.asOver S))
  obtain ⟨χ, hspan⟩ : ∃ χ : Ξ → a → ℝ,
      ⨆ s, (weightSpace (Tangent G) (χ s)).toSubmodule = ⊤ :=
    ⟨_, iSup_weightSpace_torusDifferential_eq_top G.X.left A.X.left j hSplit'⟩
  have hE (v : Tangent A) : ∃ (B : Module.Basis (Fin n) ℝ (Fin n → ℝ)) (w : Fin n → ℝ),
      ∀ i, dA v *ᵥ B i = w i • B i :=
    exists_real_eigenbasis_of_splitTorus_matrix_differential A hSplit (T.arrow ≫ f) hrA v
  have hpos (x : a) (hx : (x : Tangent G) ≠ 0) : 0 < matrixTracePairing ρ x x := by
    obtain ⟨v, hv⟩ := x.property
    change dT v = (x : Tangent G) at hv
    have hdx : dA v = ρ x := (hdA v).trans (congrArg ρ hv)
    obtain ⟨B, w, hw⟩ := hE v
    obtain ⟨P, hP⟩ := exists_conj_eq_diagonal_of_matrix_eigenbasis (dA v) B w hw
    have hn : dA v ≠ 0 := by
      rw [hdx]
      exact fun h ↦ hx (hρi (h.trans ρ.map_zero.symm))
    change 0 < (ρ x * ρ x).trace
    rw [← hdx]
    exact matrix_trace_square_pos_of_conj_diagonal (dA v) hn P w hP
  have hzero :=
    zeroWeight_eq_of_semisimplePart_mem ρ hpair a hpos χ hspan (by
      intro X hX N Y hNY hN hY hNadj hYadj
      have hcomm (v : Tangent A) : Commute (dA v) (ρ X) := by
        have h := (mem_weightSpace _ _).mp hX (⟨dT v, v, rfl⟩ : a)
        change ⁅dT v, X⁆ = (0 : a → ℝ) ⟨dT v, v, rfl⟩ • X at h
        rw [Pi.zero_apply, zero_smul] at h
        rw [hdA]
        have hz : ⁅ρ (dT v), ρ X⁆ = 0 := by
          rw [← ρ.map_lie, h, map_zero]
        exact sub_eq_zero.mp hz
      have hcommA (v w : Tangent A) : Commute (dA v) (dA w) := by
        rw [hdA, hdA]
        have hz : ⁅ρ (dT v), ρ (dT w)⁆ = 0 := by
          rw [← ρ.map_lie, hab, map_zero]
        exact sub_eq_zero.mp hz
      have hcommY (v : Tangent A) : Commute (dA v) Y :=
        Algebra.commute_of_mem_adjoin_singleton_of_commute hYadj (hcomm v)
      obtain ⟨P, ν, w, hYdiag, hAdiag⟩ :=
        exists_jointDiagonal_of_real_family_and_semisimple dA.toLinearMap Y hY hE hcommA hcommY
      let c : M →ₐ[ℝ] V := (Algebra.ofId ℝ ℂ).mapMatrix
      have hline (t : ℝ) : ∃ g : pt ⟶ G.X,
          (GeneralLinear.schemePointsMulEquiv n ℝ (g ≫ f.hom.hom) : M) =
            NormedSpace.exp (t • ρ X) := by
        refine ⟨lieGroupExp (I := Chart G) (t • X), ?_⟩
        change (r (lieGroupExp (I := Chart G) (t • X)) : M) = _
        rw [lieGroupExp_naturality r hr, units_val_lieGroupExp]
        change NormedSpace.exp (ρ (t • X)) = _
        rw [map_smul]
      have hlineC := exists_complexPoint_of_real_matrixExponential G f (ρ X) hline
      have hNY' : Commute Y N :=
        Algebra.commute_of_mem_adjoin_singleton_of_commute hNadj
          (Algebra.commute_of_mem_adjoin_self hYadj).symm
      have hsum : c (ρ X) = c Y + c N := by rw [hNY, map_add, add_comm]
      have hYline := exists_complexPoint_of_semisimpleMatrixExponential G f (c Y) (c N)
        (hN.map c.toRingHom) (hNY'.map c) P ν hYdiag
        (fun z ↦ by rw [← hsum]; exact hlineC z)
      obtain ⟨v, hv⟩ := mem_matrixDifferential_range_of_jointDiagonal_complexExp G T hT hSplit f Y
        (fun t ↦ hYline t) hrA P ν w hYdiag hAdiag
      exact ⟨dT v, ⟨v, rfl⟩, (hdA v).symm.trans hv⟩)
  intro X
  change X ∈ a.toSubmodule ↔ _
  rw [← hzero]
  change X ∈ weightSpace (Tangent G) (0 : a → ℝ) ↔ _
  rw [mem_weightSpace]
  constructor
  · intro h v
    have he := h ⟨dT v, v, rfl⟩
    change ⁅dT v, X⁆ = (0 : a → ℝ) ⟨dT v, v, rfl⟩ • X at he
    rwa [Pi.zero_apply, zero_smul] at he
  · intro h y
    obtain ⟨v, hv⟩ := y.property
    change ⁅(y : Tangent G), X⁆ = (0 : a → ℝ) y • X
    rw [← hv, Pi.zero_apply, zero_smul]
    exact h v

end Langlands.RealCoveringGroups
