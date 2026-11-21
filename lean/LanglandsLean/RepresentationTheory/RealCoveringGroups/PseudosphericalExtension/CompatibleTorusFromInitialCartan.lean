import LanglandsLean.RepresentationTheory.RealCoveringGroups.DerivedCartanInvolution
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalExtension.CompactBorelExponential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalExtension.BorelSchemeConjugacy
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalExtension.CompatibleBorelTorus
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalExtension.StandardSplitBorel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalExtension.MatrixJordanExponential

/-!
# The torus of the prescribed Borel from an initial split Cartan

## Knowledge base

The geometric prerequisites of Proposition 5.2.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule TauCeti
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local notation "S" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicitySmooth originalRealLieSimplicityTopology originalRealLieSimplicityCharts
  originalRealLieSimplicityLieGroup originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityFinite originalRealLieSimplicityAlgClosure

private abbrev realHom {G H : Grp (Over S)} (f : H ⟶ G) :
    (pt ⟶ H.X) →* (pt ⟶ G.X) := ((yonedaGrp.map f).app (op pt)).hom

set_option backward.isDefEq.respectTransparency false in
private theorem contMDiff_realHom {G H : Grp (Over S)}
    [IsAffine H.X.left] [Smooth H.X.hom] [IsAffine G.X.left] [Smooth G.X.hom]
    (f : H ⟶ G) : ContMDiff (Chart H) (Chart G) ∞ (realHom f) := by
  let k := f.hom.hom.left
  let : k.IsOver S := ⟨Over.w f.hom.hom⟩
  let : IsMonHom (k.asOver S) := inferInstanceAs (IsMonHom f.hom.hom)
  exact contMDiff_realPointsMap H.X.left k

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3400000 in
/-- A split Cartan differential supplies a stable split maximal torus
in every prescribed geometric Borel when the Killing form is nondegenerate. -/
theorem exists_stable_splitMaximalTorus_of_initial_splitCartan_of_isKilling
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    [IsKilling ℝ (Tangent G)]
    (B : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (T : Subobject G) (hT : IsClosedSubgroupScheme G T)
    (hSplit : IsSplitTorus ℝ (T : Grp (Over S))) :
    letI : IsClosedImmersion T.arrow.hom.hom.left := hT
    letI : IsAffine (T : Grp (Over S)).X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    letI : Smooth (T : Grp (Over S)).X.hom := hSplit.smooth
    ∀ (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (Tangent G)],
      (LieGroups.homLieDifferential (I := Chart (T : Grp (Over S))) (J := Chart G)
        (realHom T.arrow)).toLinearMap.range = a.toSubmodule →
      ∃ P : Subobject G, IsGeometricMaximalTorus ℝ ℂ G P ∧
        IsSplitTorus ℝ (P : Grp (Over S)) ∧ P ≤ B ∧
        ∀ x ∈ subgroupSchemePoints G P pt, θ x ∈ subgroupSchemePoints G P pt := by
  classical
  let : IsClosedImmersion T.arrow.hom.hom.left := hT
  let : IsAffine (T : Grp (Over S)).X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : Smooth (T : Grp (Over S)).X.hom := hSplit.smooth
  intro a _ _ ha
  let : GeometricallyConnected (G.X.left ↘ S) := ‹GeometricallyConnected G.X.hom›
  let : Smooth (G.X.left ↘ S) := ‹Smooth G.X.hom›
  let : IsAffineHom G.X.hom := isAffineHom_of_isAffine G.X.hom
  let : IsAlgebraicGroup G.X.left S :=
    { toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
      toLocallyOfFiniteType := inferInstance }
  have hf (i : a.root) : ∃ x : a, (i.1 : a →ₗ[ℝ] ℝ) x ≠ 0 := by
    by_contra! hz
    exact a.isNonZero_coe_root i (funext hz)
  obtain ⟨H, hreg⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun i : a.root ↦ (i.1 : a →ₗ[ℝ] ℝ)) hf
  obtain ⟨P, hP, hsm, hconn, hsolv, hdiff⟩ :=
    exists_solvableSubgroup_with_splitBorel_differential T hT hSplit a ha H hreg
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsAffine (P : Grp (Over S)).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (P : Grp (Over S)).X.hom := hsm
  let : GeometricallyConnected (P : Grp (Over S)).X.hom := hconn
  let : IsClosedImmersion B.arrow.hom.hom.left := isClosedSubgroupScheme_of_geometricBorel G B hB
  let : IsAffine (B : Grp (Over S)).X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
  let : Smooth (B : Grp (Over S)).X.hom := (smooth_geometricallyConnected_of_geometricBorel G B hB).1
  let hi := contMDiff_realHom B.arrow
  let hj := contMDiff_realHom P.arrow
  let b := (LieGroups.homLieHom (realHom B.arrow) hi).range
  let b₀ := (LieGroups.homLieHom (realHom P.arrow) hj).range
  let : IsSolvable (Tangent (B : Grp (Over S))) := isSolvable_realLie_of_geometricBorel G B hB
  let : IsSolvable b := (LieGroups.homLieHom (realHom B.arrow) hi).isSolvable_range
  obtain ⟨τ, hτd, hinv, hpos, hrad⟩ :=
    exists_derived_cartanForm_posDef_of_compact_realForm G ϑ hϑ θ hθ hc
  let := hrad
  let f := ϑ.hom.hom.left
  let : f.IsOver S := ⟨Over.w ϑ.hom.hom⟩
  let : IsMonHom (f.asOver S) := inferInstanceAs (IsMonHom ϑ.hom.hom)
  have hs : ContMDiff (Chart G) (Chart G) ∞ θ := by
    rw [show (θ : (pt ⟶ G.X) → (pt ⟶ G.X)) = realPointsMap f from funext hθ]
    exact contMDiff_realPointsMap G.X.left f
  have hτinv : Function.Involutive τ := by
    intro x
    rw [hτd, hτd]
    apply mfderiv_one_involutive θ hs
    intro y
    rw [hθ, hθ, Category.assoc, ← Grp.comp_hom_hom, hϑ, Grp.id_hom_hom, Category.comp_id]
  have hτ := isCartanInvolution_of_posDef_derived τ hτinv hpos
  let : IsSemisimple ℝ (Tangent G) := LieAlgebra.IsKilling.instSemisimple ℝ (Tangent G)
  obtain ⟨horth, hn⟩ := complexified_splitBorel_orthogonal_le_and_normalizer_eq a H hreg b₀ hdiff
  obtain ⟨n, r, hr, hrs, z, e, _, he, hmat⟩ :=
    exists_original_compactPoint_borelLie_inclusion G.X.left ϑ hϑ θ hθ hs hc τ hτ hτd b b₀ horth hn
  let : IsClosedImmersion r.hom.hom.left := hr
  let E : (ℂ ⊗[ℝ] Tangent G) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] Tangent G) := e
  have hcomp := complexified_geometricBorel_eq_of_matrixLie_inclusion G B P hB hP hsolv
    r hrs z E hi hj hmat he
  exact exists_stable_splitMaximalTorus_of_splitBorelComparison_of_isKilling G B hB ϑ hϑ θ hθ hc
    a H hreg b₀ hdiff E.symm hcomp

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3400000 in
/-- Given a geometrically split almost-simple group, a split torus
whose real differential is a split Cartan supplies a compatible split
maximal torus in every prescribed geometric Borel. -/
theorem exists_stable_splitMaximalTorus_of_initial_splitCartan
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    (hG : IsGeometricallyAlmostSimple ℝ ℂ G)
    (B : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (T : Subobject G) (hT : IsClosedSubgroupScheme G T)
    (hSplit : IsSplitTorus ℝ (T : Grp (Over S))) :
    letI : IsClosedImmersion T.arrow.hom.hom.left := hT
    letI : IsAffine (T : Grp (Over S)).X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    letI : Smooth (T : Grp (Over S)).X.hom := hSplit.smooth
    ∀ (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (Tangent G)],
      (LieGroups.homLieDifferential (I := Chart (T : Grp (Over S))) (J := Chart G)
        (realHom T.arrow)).toLinearMap.range = a.toSubmodule →
      ∃ P : Subobject G, IsGeometricMaximalTorus ℝ ℂ G P ∧
        IsSplitTorus ℝ (P : Grp (Over S)) ∧ P ≤ B ∧
        ∀ x ∈ subgroupSchemePoints G P pt, θ x ∈ subgroupSchemePoints G P pt := by
  let : GeometricallyConnected (G.X.left ↘ S) := ‹GeometricallyConnected G.X.hom›
  let : Smooth (G.X.left ↘ S) := ‹Smooth G.X.hom›
  let : IsSimple ℝ (Tangent G) :=
    isSimple_realLie_of_geometricallyAlmostSimple_of_compactRealForm G hG ϑ hϑ θ hθ hc
  exact exists_stable_splitMaximalTorus_of_initial_splitCartan_of_isKilling
    G B hB ϑ hϑ θ hθ hc T hT hSplit


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
/-- An initial split Cartan with spanning ordinary adjoint weights gives
a stable split maximal torus in every prescribed geometric Borel. -/
theorem exists_stable_splitMaximalTorus_of_initial_splitCartan_of_weights
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    (B : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (T : Subobject G) (hT : IsClosedSubgroupScheme G T)
    (hSplit : IsSplitTorus ℝ (T : Grp (Over S))) :
    letI : IsClosedImmersion T.arrow.hom.hom.left := hT
    letI : IsAffine (T : Grp (Over S)).X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    letI : Smooth (T : Grp (Over S)).X.hom := hSplit.smooth
    ∀ (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (Tangent G)],
      (LieGroups.homLieDifferential (I := Chart (T : Grp (Over S))) (J := Chart G)
        (realHom T.arrow)).toLinearMap.range = a.toSubmodule →
      (∃ (Λ : Type) (χ : Λ → a → ℝ),
        ⨆ i, (weightSpace (Tangent G) (χ i)).toSubmodule = ⊤) →
      ∃ P : Subobject G, IsGeometricMaximalTorus ℝ ℂ G P ∧
        IsSplitTorus ℝ (P : Grp (Over S)) ∧ P ≤ B ∧
        ∀ x ∈ subgroupSchemePoints G P pt, θ x ∈ subgroupSchemePoints G P pt := by
  classical
  let : IsClosedImmersion T.arrow.hom.hom.left := hT
  let : IsAffine (T : Grp (Over S)).X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : Smooth (T : Grp (Over S)).X.hom := hSplit.smooth
  intro a _ _ ha hweights
  let : GeometricallyConnected (G.X.left ↘ S) := ‹GeometricallyConnected G.X.hom›
  let : Smooth (G.X.left ↘ S) := ‹Smooth G.X.hom›
  let : IsAffineHom G.X.hom := isAffineHom_of_isAffine G.X.hom
  let : IsAlgebraicGroup G.X.left S :=
    { toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
      toLocallyOfFiniteType := inferInstance }
  have hf (i : a.root) : ∃ x : a, (i.1 : a →ₗ[ℝ] ℝ) x ≠ 0 := by
    by_contra! hz
    exact a.isNonZero_coe_root i (funext hz)
  obtain ⟨H, hreg⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun i : a.root ↦ (i.1 : a →ₗ[ℝ] ℝ)) hf
  obtain ⟨P, hP, hsm, hconn, hsolv, hdiff⟩ :=
    exists_solvableSubgroup_with_splitBorel_differential T hT hSplit a ha H hreg
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsAffine (P : Grp (Over S)).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (P : Grp (Over S)).X.hom := hsm
  let : GeometricallyConnected (P : Grp (Over S)).X.hom := hconn
  let : IsClosedImmersion B.arrow.hom.hom.left := isClosedSubgroupScheme_of_geometricBorel G B hB
  let : IsAffine (B : Grp (Over S)).X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
  let : Smooth (B : Grp (Over S)).X.hom := (smooth_geometricallyConnected_of_geometricBorel G B hB).1
  let hi := contMDiff_realHom B.arrow
  let hj := contMDiff_realHom P.arrow
  let b := (LieGroups.homLieHom (realHom B.arrow) hi).range
  let b₀ := (LieGroups.homLieHom (realHom P.arrow) hj).range
  let : IsSolvable (Tangent (B : Grp (Over S))) := isSolvable_realLie_of_geometricBorel G B hB
  let : IsSolvable b := (LieGroups.homLieHom (realHom B.arrow) hi).isSolvable_range
  obtain ⟨hs, hsinv, hab⟩ :=
    exists_cartanDifferential_solvable_intersection_isLieAbelian G ϑ hϑ θ hθ hc
  let τ := mulAutDifferential θ hs hsinv
  let : IsLieAbelian ↥(b ⊓ b.comap τ.toLieHom) := hab b
  have hτinv : Function.Involutive τ := by
    apply mfderiv_one_involutive θ hs
    intro x
    rw [hθ, hθ, Category.assoc, ← Grp.comp_hom_hom, hϑ, Grp.id_hom_hom, Category.comp_id]
  obtain ⟨n, r, hr, Q, hQ, hform⟩ := exists_faithful_cartanGram_of_compact_realForm_of_separates
    G.X.left ϑ hc (compactRealForm_separates_of_complexification_isDomain G.X.left ϑ hϑ
      (isDomain_complexification_of_geometricallyConnected G.X.left))
  let : IsClosedImmersion r.hom.hom.left := hr
  let M := Matrix (Fin n) (Fin n) ℝ
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let R : (pt ⟶ G.X) →* Mˣ := generalLinearRealPointHom G.X.left n r
  have hrs : ContMDiff (Chart G) 𝓘(ℝ, M) ∞ R :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom R
      (continuous_generalLinearRealPointHom G.X.left n r)
  let D : Tangent G →ₗ⁅ℝ⁆ M := realPointMatrixDifferential G.X.left r hrs
  let E := LieGroups.unitsLieAlgebraEquiv (A := M)
  have : Finite R.ker := by rw [R.ker_eq_bot_iff.mpr
    (injective_generalLinearRealPointHom G.X.left n r)]; infer_instance
  have hD : Function.Injective D := E.injective.comp (injective_mfderiv_of_finite_ker R hrs)
  obtain ⟨S₀, hS₀⟩ := exists_unit_transpose_mul_self_of_posDef hQ
  have hgram (x : Tangent G) : (D (τ x))ᵀ * ((S₀ : M)ᵀ * (S₀ : M)) +
      ((S₀ : M)ᵀ * (S₀ : M)) * D x = 0 := by
    rw [hS₀]
    exact realPointMatrixDifferential_gram G.X.left ϑ θ hθ hs τ (fun _ ↦ rfl) r Q hform hrs x
  let F := matrixTracePairing D
  let F₀ := F.baseChange ℂ
  have hpos := matrixTracePairing_neg_apply_pos_of_gram D hD τ S₀ hgram
  have hsym := matrixTracePairing_baseChange_isSymm D
  let aC := complexifiedLieSubalgebra a
  let : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  obtain ⟨Λ, χ, hχ⟩ := hweights
  have hw := rootSpace_eq_weightSpace_of_iSup_eq_top a χ hχ
  have hwC := rootSpace_eq_weightSpace_of_iSup_eq_top aC (complexifiedRootFunctional a ∘ χ)
    (iSup_complexified_weightSpace_eq_top a χ hχ)
  let HC := complexifiedCartanVector a H
  have hregC := complexifiedCartanVector_regular_re_of_rootSpace_eq_weightSpace a H hreg hw
  obtain ⟨hbC, hortho, hn⟩ := complexified_splitBorel_traceOrthogonal_eq_and_normalizer_eq
    D τ hpos a hw hwC H hreg b₀ hdiff
  have hcois : F₀.orthogonal (complexifiedLieSubalgebra b₀).toSubmodule ≤
      (complexifiedLieSubalgebra b₀).toSubmodule := by
    rw [hortho, hbC]
    exact le_sup_right
  obtain ⟨hspan, _, _⟩ :=
    complexified_borel_sup_and_inf_sup_orthogonal_of_bilinForm τ hτinv b₀ F hsym hpos hcois
  obtain ⟨z, e₀, _, he, hmat⟩ := exists_original_compactPoint_borelLie_inclusion_of_gram
    G.X.left ϑ hϑ θ hθ hs hc τ hτinv (fun _ ↦ rfl) r Q hQ.isUnit hform hrs b b₀
    (sup_map_eq_top_of_complexified_sup_map_eq_top b₀ τ hspan) hn
  let e : (ℂ ⊗[ℝ] Tangent G) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] Tangent G) := e₀
  have hcomp := complexified_geometricBorel_eq_of_matrixLie_inclusion G B P hB hP hsolv
    r hrs z e hi hj hmat he
  have hIso (x y : ℂ ⊗[ℝ] Tangent G) : F₀ (e x) (e y) = F₀ x y := by
    apply matrixTracePairing_baseChange_conj D e (generalLinearPointHom G.X.left n ℂ r z)
    intro X
    simpa only [map_inv] using hmat X
  have hBcomp : (complexifiedLieSubalgebra b).toSubmodule =
      (aC.toSubmodule ⊔ (positiveRootSubalgebra aC HC).toSubmodule).map e.symm.toLinearMap := by
    rw [← hbC]
    exact hcomp
  have horthB : F₀.orthogonal (complexifiedLieSubalgebra b).toSubmodule =
      (positiveRootSubalgebra aC HC).toSubmodule.map e.symm.toLinearMap := by
    rw [← hortho, hcomp]
    apply le_antisymm
    · intro x hx
      refine ⟨e x, ?_, e.symm_apply_apply x⟩
      intro y hy
      have h := hx (e.symm y) (Submodule.mem_map_of_mem hy)
      rw [← hIso (e.symm y) x, e.apply_symm_apply] at h
      exact h
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      change F₀ (e.symm y) (e.symm x) = 0
      rw [← hIso (e.symm y) (e.symm x), e.apply_symm_apply, e.apply_symm_apply]
      exact hx y hy
  have hnneg (x : a) : 0 ≤ F x x := by
    by_cases hx : (x : Tangent G) = 0
    · change 0 ≤ F (x : Tangent G) (x : Tangent G)
      simp [hx]
    let j := realHom T.arrow
    let hjs := contMDiff_realHom T.arrow
    obtain ⟨v, hv⟩ : (x : Tangent G) ∈ (LieGroups.homLieHom j hjs).range := by
      change (x : Tangent G) ∈ (LieGroups.homLieDifferential (I := Chart (T : Grp (Over S)))
        (J := Chart G) j).toLinearMap.range
      rw [ha]
      exact x.property
    let R₀ : (pt ⟶ (T : Grp (Over S)).X) →* Mˣ :=
      generalLinearRealPointHom (T : Grp (Over S)).X.left n (T.arrow ≫ r)
    have hR₀ : R.comp j = R₀ := MonoidHom.ext fun _ ↦ rfl
    have hR₀s : ContMDiff (Chart (T : Grp (Over S))) 𝓘(ℝ, M) ∞ R₀ :=
      TauCeti.Lie.contMDiff_of_continuous_monoidHom R₀
        (continuous_generalLinearRealPointHom _ n (T.arrow ≫ r))
    obtain ⟨c, w, hcw⟩ :=
      exists_real_eigenbasis_of_splitTorus_matrix_differential (T : Grp (Over S)) hSplit
        (T.arrow ≫ r) hR₀s v
    have hd := LieGroups.homLieDifferential_comp (I := Chart (T : Grp (Over S))) (J := Chart G)
      (L := 𝓘(ℝ, M)) j R hjs hrs
    rw [hR₀] at hd
    have hDx : D x = E (LieGroups.homLieHom R₀ hR₀s v) := by
      rw [← hv]
      exact (congrArg (fun q : (Fin (realPointsDimension (T : Grp (Over S)).X.left) → ℝ)
        →L[ℝ] M ↦ E (q v)) hd).symm
    have hcw' (i : Fin n) : D x *ᵥ c i = w i • c i := by rw [hDx]; exact hcw i
    obtain ⟨U, hU⟩ := exists_conj_eq_diagonal_of_matrix_eigenbasis (D x) c w hcw'
    exact (matrix_trace_square_pos_of_conj_diagonal (D x)
      (fun h ↦ hx (hD (h.trans D.map_zero.symm))) U w hU).le
  have hdimB : Module.finrank ℝ b = Module.finrank ℝ b₀ := by
    rw [← finrank_complexifiedLieSubalgebra b, ← finrank_complexifiedLieSubalgebra b₀]
    change Module.finrank ℂ (complexifiedLieSubalgebra b).toSubmodule =
      Module.finrank ℂ (complexifiedLieSubalgebra b₀).toSubmodule
    rw [hcomp]
    exact LinearEquiv.finrank_map_eq e.symm.toLinearEquiv (complexifiedLieSubalgebra b₀).toSubmodule
  have hdim := finrank_fixed_add_finrank_cartan_sup_positive_le_of_bilinForm
    a H τ F (matrixTracePairing_isSymm D) hpos hnneg
    (fun hx hy hfg ↦ matrixTracePairing_apply_eq_zero_of_mem_weightSpace D a
      (hw _ ▸ hx) (hw _ ▸ hy) hfg)
  dsimp only at hdim
  have hdiff' : b₀.toSubmodule = a.toSubmodule ⊔
      ⨆ α : {α : a.root // 0 < α.1.1 H}, (rootSpace a (α.1.1 : a → ℝ)).toSubmodule :=
    hdiff
  rw [← hdiff'] at hdim
  change Module.finrank ℝ (LinearMap.ker (τ.toLinearMap - LinearMap.id)) +
    Module.finrank ℝ b₀ ≤ Module.finrank ℝ (Tangent G) at hdim
  rw [← hdimB] at hdim
  have ht := finrank_cartan_eq_natTrailingDegree_ad_of_regular_re aC HC hregC
  obtain ⟨hneg, hcent⟩ := negation_and_selfCentralization_of_complexBorelComparison_of_bilinForm
    τ hτinv b aC HC ht e.symm hBcomp F hsym hpos horthB hdim
  apply exists_stable_splitMaximalTorus_of_borelIntersection G B hB ϑ hϑ θ hθ hc hs hsinv
  · intro x
    exact hneg x x.property
  · intro x
    refine ⟨?_, hcent x⟩
    intro hx y
    exact congrArg Subtype.val (trivial_lie_zero _ _ y ⟨x, hx⟩)

end Langlands.RealCoveringGroups
