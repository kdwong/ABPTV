import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCoveredPetiteConstituentStatement
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalTypeCWeylRecovery
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPetiteConstituents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteEqualSubgroups
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ScalarInducingType
import LanglandsLean.RepresentationTheory.RealCoveringGroups.WeylClassBaseIndependence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalRestrictionClasses

/-! # Proposition 12.11 for the original group of type C -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule Matrix
  RealCoveringGroup RootPairing Representation
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option Elab.async false

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityAlgClosure LieRing.ofAssociativeRing

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected (G.X.left ↘ Spec R)]
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [T2Space E] [ConnectedSpace E] (C : AlgebraicDoubleCover (S ⟶ G.X) E)

local notation "ChartG" => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Tang" => GroupLieAlgebra ChartG (S ⟶ G.X)

private local instance : FiniteDimensional ℝ Tang :=
  inferInstanceAs (FiniteDimensional ℝ (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ))

private local instance (F : Type*) [AddCommGroup F] [Module ℂ F] : Module ℝ F :=
  Module.restrictScalars ℝ ℂ F
private local instance (F : Type*) [AddCommGroup F] [Module ℂ F] : IsScalarTower ℝ ℂ F :=
  IsScalarTower.restrictScalars ℝ ℂ F

local notation "N[" A "," K "]" => (K ⊓ Subgroup.normalizer (A : Set _))
local notation "W[" A "," K "]" => ↥(N[A,K]) ⧸ Subgroup.subgroupOf A (N[A,K])

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 9500000 in
set_option synthInstance.maxHeartbeats 250000 in
/-- Proposition 12.11 for the connected double cover of the split real
symplectic group with its prescribed Borel, compact group, and split Cartan. -/
theorem exists_original_typeC_petiteWeylConstituents
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (S ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (B₀ : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    (n : ℕ) (eSp : (S ⟶ G.X) ≃ₜ* Matrix.symplecticGroup (Fin (n + 1)) ℝ) :
    OriginalCoveredPetiteConstituentEquality G θ C B₀ := by
  classical
  let B := subgroupSchemePoints G B₀ S
  let A₀ := borelThetaIntersection θ B
  let K₀ := cartanFixedSubgroup θ
  let M₀ := compactCartanIntersection θ B
  let Ac := C.preimage A₀
  let Kc := C.preimage K₀
  let Mc := C.preimage M₀
  unfold OriginalCoveredPetiteConstituentEquality
  letI : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
  let J := Fin (n + 1)
  let A := symplecticDiagonalMatrixSubgroup J
  let K := symplecticOrthogonalSubgroup J
  obtain ⟨eG, hA, hK, nA, nK, cA, cK, hCharts⟩ :=
    exists_original_typeC_metaplecticPetiteTable_and_basedWeyl_recovered
      G C hp hG ϑ hϑ θ hθ hc B₀ hB n eSp
  let D := symplecticCoverOfEquiv C eG.toMulEquiv
  let Ad := D.preimage A
  let Kd := D.preimage K
  letI : ChartedSpace (Fin nA → ℝ) A₀ := cA
  letI : ChartedSpace (Fin nK → ℝ) Kc := cK
  let IA := 𝓘(ℝ, Fin nA → ℝ)
  let IK := 𝓘(ℝ, Fin nK → ℝ)
  obtain ⟨hLA, hLK, hcomp, hCartanData⟩ := hCharts
  letI : LieGroup IA ∞ A₀ := hLA
  letI : LieGroup IK ∞ Kc := hLK
  letI : CompactSpace Kc := hcomp
  obtain ⟨a, ha, hs, hi, hRootData⟩ := hCartanData
  letI := ha
  obtain ⟨φ, rot, hR, mK, cD, hMatrixStructure⟩ := hRootData
  letI : ChartedSpace (Fin mK → ℝ) Kd := cD
  let IC := 𝓘(ℝ, Fin mK → ℝ)
  obtain ⟨hLD, hMatrix⟩ := hMatrixStructure
  letI : LieGroup IC ∞ Kd := hLD
  obtain ⟨ek, eℂ, χ, hek, hsm, hsm', hχ, _, hneg, hper, hfin,
    hχlev, ⟨j, hj, _, hcartan⟩, hT, hSimple, b, s, q, v, hG₂, hcart, hq, hv, hw⟩ := hMatrix
  letI := hSimple
  letI : IsKilling ℝ Tang := inferInstance
  letI : HasCentralRadical ℝ Tang :=
    hasCentralRadical_of_radical_le ℝ _ (by rw [radical_eq_bot]; exact bot_le)
  letI : IsTriangularizable ℝ a Tang := hR.2.2.2.2.1
  let Q := IsKilling.rootSystem a
  have hAe : Ac = Ad := Subgroup.ext fun u ↦ hA (C.proj u)
  have hKe : Kc = Kd := Subgroup.ext fun u ↦ hK (C.proj u)
  let hCompactMatrix : CompactSpace Kd := hKe ▸ hcomp
  letI : CompactSpace Kd := hCompactMatrix
  letI : CompactSpace ↥(Subgroup.comap D.proj (symplecticOrthogonalSubgroup (Fin (n + 1)))) :=
    hCompactMatrix
  let hFiniteMatrix : Finite ↥(Ad ⊓ Kd) := (congrArg₂ (· ⊓ ·) hAe hKe) ▸ hfin
  letI : Finite ↥(Ad ⊓ Kd) := hFiniteMatrix
  letI : Finite ↥(Subgroup.comap D.proj (symplecticDiagonalMatrixSubgroup (Fin (n + 1))) ⊓
      Subgroup.comap D.proj (symplecticOrthogonalSubgroup (Fin (n + 1)))) := hFiniteMatrix
  letI : ConnectedSpace Kc :=
    connectedSpace_preimage_cartanFixedSubgroup_of_compact_realForm G ϑ hϑ θ hθ hc C hp
  have hek' : ek = MulEquiv.subgroupCongr hKe :=
    MulEquiv.ext fun u ↦ Subtype.ext (hek u)
  let pW := normalizerQuotientComapEquiv D.proj D.surjective A K
  let u := pW.trans (typeCCompactWeylEquiv («ι» := J))
  let w := (compactWeylEquivOfSubgroupEq hAe hKe).trans (u.trans q)
  let ιD : N[Ad,Kd] = (N[A,K]).comap D.proj := by
    change K.comap D.proj ⊓ Subgroup.normalizer (A.comap D.proj : Set E) = _
    rw [← Subgroup.comap_normalizer_eq_of_surjective A D.surjective, Subgroup.comap_inf]
  have hProjTurn (α : a.root) : D.proj (rot α (Real.pi / 2) : E) =
      (v α : Matrix.symplecticGroup J ℝ) :=
    (congrArg D.proj (hek (rot α (Real.pi / 2)))).symm.trans (hv α).symm
  let vD (α : a.root) : ↥(N[Ad,Kd]) :=
    ⟨(rot α (Real.pi / 2) : E), by
      rw [ιD, Subgroup.mem_comap, hProjTurn α]
      exact (v α).property⟩
  let vC (α : a.root) : ↥(N[Ac,Kc]) :=
    ⟨vD α, by rw [hAe, hKe]; exact (vD α).property⟩
  have hquarter (α : a.root) : w (QuotientGroup.mk (vC α)) = weylGroup.ofIdx Q α := by
    change q (typeCCompactWeylEquiv
      (pW (compactWeylEquivOfSubgroupEq hAe hKe (QuotientGroup.mk (vC α))))) = _
    have hSource := compactWeylEquivOfSubgroupEq_mk hAe hKe (vC α) (vD α) rfl
    have hProjection : pW (QuotientGroup.mk (vD α)) = QuotientGroup.mk (v α) :=
      congrArg QuotientGroup.mk (Subtype.ext (hProjTurn α))
    exact (congrArg (fun x ↦ q (typeCCompactWeylEquiv (pW x))) hSource).trans
      ((congrArg (fun x ↦ q (typeCCompactWeylEquiv x)) hProjection).trans (hw α))
  refine ⟨nA, nK, cA, cK, hLA, hLK, hcomp, hSimple, a, ha, hs, hi, φ, rot, hR,
    w, vC, fun _ ↦ rfl, hquarter, ?_⟩
  intro b' δ hgen hps
  refine ⟨(existsUnique_petite_inducing_extension_for_family G ϑ hϑ θ hθ hc C B₀ hp hG hB hR δ hps).exists, ?_⟩
  intro μ₀ hs₀ hδ hlevel
  let rot' (α : a.root) (t : ℝ) : Kd := ek (rot α t)
  have h₀ (α : a.root) : rot α 0 = 1 := (hR.2.2.2.2.2 α).2.1.2.1
  have h₀' (α : a.root) : rot' α 0 = 1 :=
    (congrArg ek (h₀ α)).trans (map_one ek)
  have hrot (α : a.root) : ContMDiff 𝓘(ℝ, ℝ) IK ∞ (rot α) :=
    (hR.2.2.2.2.2 α).2.1.1
  have hrot' (α : a.root) : ContMDiff 𝓘(ℝ, ℝ) IC ∞ (rot' α) := hsm.comp (hrot α)
  obtain ⟨hδi, ε, hscalar⟩ := (hcartan δ).mp ⟨hgen, hps⟩
  letI := hδi
  let τ := scalarCharacterTwist (χ ε) (Representation.trivial ℂ Kd ℂ)
  let τc := τ.comp ek.toMonoidHom
  obtain ⟨ht, htl⟩ := hχlev ε
  have htlc := hasRepresentationLevelAtMost_comp_of_restricted_rotations inferInstance τ ht
    ek.toMonoidHom hsm id rot' rot hrot' hrot h₀' h₀ (fun _ _ ↦ rfl) (1 / 2) htl
  have hj' : ek.toMonoidHom.comp (coveredCartanInclusion hR) = j := by
    apply MonoidHom.ext
    intro m
    apply Subtype.ext
    exact (hek (coveredCartanInclusion hR m)).trans (hj m).symm
  obtain ⟨eM⟩ := nonempty_equiv_scalar_character_of_irreducible δ.ρ ((χ ε).comp j) hscalar
  have hτc : τc.comp (coveredCartanInclusion hR) =
      scalarCharacterTwist ((χ ε).comp j) (Representation.trivial ℂ Mc ℂ) := by
    change τ.comp (ek.toMonoidHom.comp (coveredCartanInclusion hR)) = _
    rw [hj']
    rfl
  have hrest : Nonempty (Representation.Equiv
      (μ₀.comp (coveredCartanInclusion hR)) (τc.comp (coveredCartanInclusion hR))) := by
    rw [hδ, hτc]
    exact ⟨eM.symm⟩
  have hproj : ContMDiff IK ChartG ∞ (C.proj.comp Kc.subtype) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom _ (hp.continuous.comp continuous_subtype_val)
  obtain ⟨e₀⟩ := (nonempty_pseudospherical_compact_equiv_iff hR hp hproj hneg hper
    inferInstance inferInstance μ₀ τc hs₀ (ht.comp ek.toMonoidHom hsm) hlevel htlc).mpr hrest
  let Zd := fun α ↦ rootCompactGenerator (I := IC) (rot' α) (h₀' α)
  have htype := typeC_petiteWeylConstituents_eq_of_metaplecticTable
    (n := n) (I := IC) D Zd χ ε Q b s hcart q hq hG₂
    (isIrreducible_representation_on_complex _) (fun ε ↦ (hχ ε).2) eℂ hT
  have hSmooth : ContMDiff IK IC ∞ (MulEquiv.subgroupCongr hKe) := hek' ▸ hsm
  have hSmoothInv : ContMDiff IC IK ∞ (MulEquiv.subgroupCongr hKe).symm := hek' ▸ hsm'
  have he : Representation.Equiv μ₀ (τ.comp (MulEquiv.subgroupCongr hKe).toMonoidHom) := by
    rw [← hek']
    exact e₀
  have hz := petiteWeylConstituents_eq_of_equal_subgroups hAe hKe rot rot' h₀ h₀' hrot hrot'
    hSmooth hSmoothInv (fun α t ↦ by rw [← hek']; rfl) hδ τ he Q b (u.trans q) htype
  exact hz.trans (petiteIrreducibleWeylTypes_base_eq Ac Kc Q b b' w)

end Langlands.RealCoveringGroups
