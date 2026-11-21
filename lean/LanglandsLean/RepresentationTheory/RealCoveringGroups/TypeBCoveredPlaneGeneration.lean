import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteLiftedPlanes
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteEndpointGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalRestrictionClasses

/-! Generation by the actual covered coordinate-plane rotations and uniqueness of small extensions. -/

noncomputable section

open Matrix Module Representation RealCoveringGroup
open scoped ContDiff Manifold LieGroup Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing

private local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option quotPrecheck false
set_option Elab.async false

private def coordinateSkew {J : Type*} [Fintype J] [DecidableEq J] (i j : J) :
    LieAlgebra.Orthogonal.so J ℝ :=
  ⟨Matrix.single i j (1 : ℝ) - Matrix.single j i 1, by
    apply (LieAlgebra.Orthogonal.mem_so J ℝ _).mpr
    simp only [Matrix.transpose_sub, Matrix.transpose_single]
    abel⟩

private theorem skewSubmodule_eq_top_of_coordinateSkew
    {J : Type*} [Fintype J] [DecidableEq J]
    (T : Submodule ℝ (LieAlgebra.Orthogonal.so J ℝ))
    (hT : ∀ i j, i ≠ j → coordinateSkew i j ∈ T) : T = ⊤ := by
  classical
  apply top_unique
  intro X _
  have htrans := (LieAlgebra.Orthogonal.mem_so J ℝ _).mp X.property
  have hentry (u v : J) : X.val v u = -X.val u v := by
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using
      congrArg (fun A : Matrix J J ℝ ↦ A u v) htrans
  have hmatrix : (∑ i : J, ∑ j : J,
      X.val i j • (Matrix.single i j (1 : ℝ) - Matrix.single j i 1)) = (2 : ℝ) • X.val := by
    ext u v
    have hsum : ((∑ i : J, ∑ j : J,
        X.val i j • (Matrix.single i j (1 : ℝ) - Matrix.single j i 1)) : Matrix J J ℝ) u v =
        X.val u v - X.val v u := by
      simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply,
        mul_sub, Finset.sum_sub_distrib, ite_and]
    change _ = 2 * X.val u v
    rw [hsum, hentry]
    ring
  have hsum : (∑ i : J, ∑ j : J, X.val i j • coordinateSkew i j) = (2 : ℝ) • X := by
    apply Subtype.ext
    let incl := (LieAlgebra.Orthogonal.so J ℝ).toSubmodule.subtype
    change incl (∑ i : J, ∑ j : J, X.val i j • coordinateSkew i j) = incl ((2 : ℝ) • X)
    simp only [map_sum, map_smul]
    exact hmatrix
  have hmem : (∑ i : J, ∑ j : J, X.val i j • coordinateSkew i j) ∈ T := by
    apply T.sum_mem
    intro i _
    apply T.sum_mem
    intro j _
    by_cases hij : i = j
    · subst j
      have hzero : coordinateSkew i i = 0 := Subtype.ext (sub_self _)
      simp only [hzero, smul_zero, Submodule.zero_mem]
    · exact T.smul_mem _ (hT i j hij)
  rw [hsum] at hmem
  have hback := T.smul_mem (1 / 2 : ℝ) hmem
  simpa only [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] using hback

variable {n : ℕ} {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]

local notation "J" => Fin (n + 1)
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₒ" => 𝓘(ℝ, ↥S)
local notation "D" => (diagonalSignsToSpecialOrthogonal (ι := J)).range

variable (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) L)
  (hp : IsCoveringMap (C.proj : L → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- The actual covered coordinate-plane generators span the real compact tangent Lie algebra. -/
theorem span_typeBCoveredCompactPlaneGenerators_eq_top :
    letI := typeACoveredCompactChartedSpace C hp
    letI := typeACoveredCompactLieGroup C hp
    Submodule.span ℝ (Set.range fun e : U ↦ rootCompactGenerator (I := Iₒ)
      (typeACoveredCompactPlaneRotation C hp e)
      (typeACoveredCompactPlaneRotation_zero C hp e)) = ⊤ := by
  classical
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  letI : CompleteSpace ↥S := FiniteDimensional.complete ℝ ↥S
  let γ := typeACoveredCompactPlaneRotation C hp
  let Z (e : U) := rootCompactGenerator (I := Iₒ) (γ e)
    (typeACoveredCompactPlaneRotation_zero C hp e)
  have hloc : IsLocalDiffeomorph Iₒ Iₒ ∞ (C.proj : L → SO) :=
    localHomeomorphPullback_isLocalDiffeomorph hp.isLocalHomeomorph
  obtain ⟨d, _, hd, _, _⟩ :=
    exists_real_complex_lieEquiv_of_localDiffeomorph Iₒ Iₒ C.proj hloc
  obtain ⟨B, hB⟩ := exists_specialOrthogonalCayleyLieEquiv_so («J» := J)
  let F := d.trans B
  have hZ (e : U) : F (Z e) = coordinateSkew (e (.inl 0)) (e (.inl 1)) := by
    have hroot : d (Z e) = rootCompactGenerator (I := Iₒ)
        (typeACompactPlaneRotation e) (typeACompactPlaneRotation_zero e) := by
      rw [hd, ← rootCompactGenerator_comp_monoidHom C.proj hloc.contMDiff (γ e)
        (contMDiff_typeACoveredCompactPlaneRotation C hp e)
        (typeACoveredCompactPlaneRotation_zero C hp e)]
      have heq : (C.proj : L → SO) ∘ γ e = typeACompactPlaneRotation e :=
        funext (typeACoveredCompactPlaneRotation_proj C hp e)
      simp only [rootCompactGenerator_eq_mfderiv, heq]
    apply Subtype.ext
    change (B (d (Z e)) : Matrix J J ℝ) = _
    rw [hroot, specialOrthogonalCayleyLieEquiv_so_plane B hB e]
    rfl
  let T := Submodule.span ℝ (Set.range Z)
  have hmapped : T.map F.toLinearMap = ⊤ := by
    apply skewSubmodule_eq_top_of_coordinateSkew
    intro i j hij
    obtain ⟨e, he₀, he₁⟩ := exists_typeA_planeIndexEquiv i j hij
    refine ⟨Z e, Submodule.subset_span ⟨e, rfl⟩, ?_⟩
    change F (Z e) = coordinateSkew i j
    rw [hZ, he₀, he₁]
  apply top_unique
  intro X _
  have hFX : F X ∈ T.map F.toLinearMap := by rw [hmapped]; exact Submodule.mem_top
  obtain ⟨Y, hY, hYX⟩ := Submodule.mem_map.mp hFX
  exact F.injective hYX ▸ hY

/-- In a connected compact cover, the actual covered coordinate-plane rotations generate the group. -/
theorem closure_typeBCoveredCompactPlaneRotations_eq_top [ConnectedSpace L] :
    Subgroup.closure (Set.range fun p : U × ℝ ↦
      typeACoveredCompactPlaneRotation C hp p.1 p.2) = ⊤ := by
  classical
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  rw [closure_curves_eq_connectedComponentOfOne
    (fun e : U ↦ typeACoveredCompactPlaneRotation C hp e)
    (fun e ↦ contMDiff_typeACoveredCompactPlaneRotation C hp e)
    (typeACoveredCompactPlaneRotation_zero C hp)
    (span_typeBCoveredCompactPlaneGenerators_eq_top C hp)]
  apply SetLike.coe_injective
  exact PreconnectedSpace.connectedComponent_eq_univ _

/-- Every half-turn of a covered coordinate-plane rotation belongs to the actual right Cartan. -/
theorem typeBCoveredCompactPlaneRotation_pi_mem_cartan (e : U) :
    typeACoveredCompactPlaneRotation C hp e Real.pi ∈ C.preimage D := by
  change C.proj (typeACoveredCompactPlaneRotation C hp e Real.pi) ∈ D
  rw [typeACoveredCompactPlaneRotation_proj, typeA_halfRotation_eq_pairDiagonalSigns]
  exact ⟨_, rfl⟩

section Intertwining

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V]
  [IsScalarTower ℝ ℂ V] [AddCommGroup W] [Module ℂ W] [Module ℝ W]
  [IsScalarTower ℝ ℂ W] [ConnectedSpace L]

/-- For two smooth compact representations with all plane levels at most one half,
every intertwiner on the actual right Cartan is an intertwiner for the whole compact group. -/
theorem intertwines_typeBCompact_of_half_level_cartan
    (hV : Module.Finite ℂ V) (hW : Module.Finite ℂ W)
    (ρ : Representation ℂ L V) (σ : Representation ℂ L W) :
    letI := typeACoveredCompactChartedSpace C hp
    letI := typeACoveredCompactLieGroup C hp
    ∀ (hρ : IsSmoothFiniteRepresentation (I := Iₒ) hV ρ)
      (hσ : IsSmoothFiniteRepresentation (I := Iₒ) hW σ),
      HasRepresentationLevelAtMost (I := Iₒ) hV ρ hρ
        (fun e : U ↦ rootCompactGenerator (I := Iₒ)
          (typeACoveredCompactPlaneRotation C hp e)
          (typeACoveredCompactPlaneRotation_zero C hp e)) (1 / 2) →
      HasRepresentationLevelAtMost (I := Iₒ) hW σ hσ
        (fun e : U ↦ rootCompactGenerator (I := Iₒ)
          (typeACoveredCompactPlaneRotation C hp e)
          (typeACoveredCompactPlaneRotation_zero C hp e)) (1 / 2) →
      ∀ (F : V →ₗ[ℂ] W),
        (∀ (m : C.preimage D) v, F (ρ m.val v) = σ m.val (F v)) →
        ∀ g v, F (ρ g v) = σ g (F v) := by
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  intro hρ hσ hρlevel hσlevel F hF
  apply intertwines_of_pseudospherical_rotation_endpoints hV hW ρ σ hρ hσ
    (fun e : U ↦ typeACoveredCompactPlaneRotation C hp e)
    (fun e ↦ contMDiff_typeACoveredCompactPlaneRotation C hp e)
    (typeACoveredCompactPlaneRotation_zero C hp)
    (typeACoveredCompactPlaneRotation_add C hp)
    (typeACoveredCompactPlaneRotation_four_pi C hp)
    hρlevel.2 hσlevel.2 (closure_typeBCoveredCompactPlaneRotations_eq_top C hp) F
  intro e v
  exact hF ⟨_, typeBCoveredCompactPlaneRotation_pi_mem_cartan C hp e⟩ v

/-- Smooth compact extensions of level at most one half with the same actual Cartan
restriction coincide on their given carrier. -/
theorem eq_typeBCompact_of_half_level_cartan
    (hV : Module.Finite ℂ V) (ρ σ : Representation ℂ L V) :
    letI := typeACoveredCompactChartedSpace C hp
    letI := typeACoveredCompactLieGroup C hp
    ∀ (hρ : IsSmoothFiniteRepresentation (I := Iₒ) hV ρ)
      (hσ : IsSmoothFiniteRepresentation (I := Iₒ) hV σ),
      HasRepresentationLevelAtMost (I := Iₒ) hV ρ hρ
        (fun e : U ↦ rootCompactGenerator (I := Iₒ)
          (typeACoveredCompactPlaneRotation C hp e)
          (typeACoveredCompactPlaneRotation_zero C hp e)) (1 / 2) →
      HasRepresentationLevelAtMost (I := Iₒ) hV σ hσ
        (fun e : U ↦ rootCompactGenerator (I := Iₒ)
          (typeACoveredCompactPlaneRotation C hp e)
          (typeACoveredCompactPlaneRotation_zero C hp e)) (1 / 2) →
      ρ.comp (C.preimage D).subtype = σ.comp (C.preimage D).subtype → ρ = σ := by
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  intro hρ hσ hρlevel hσlevel hres
  have hF (m : C.preimage D) (v : V) :
      (LinearMap.id : V →ₗ[ℂ] V) (ρ m.val v) =
        σ m.val ((LinearMap.id : V →ₗ[ℂ] V) v) :=
    LinearMap.congr_fun (DFunLike.congr_fun hres m) v
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro v
  exact intertwines_typeBCompact_of_half_level_cartan C hp hV hV ρ σ
    hρ hσ hρlevel hσlevel LinearMap.id hF g v

/-- Every irreducible smooth compact representation with all plane levels at most
one half remains irreducible on the actual right Cartan. -/
theorem isIrreducible_typeBCartan_of_half_level
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ L V) [IsIrreducible ρ] :
    letI := typeACoveredCompactChartedSpace C hp
    letI := typeACoveredCompactLieGroup C hp
    ∀ (hρ : IsSmoothFiniteRepresentation (I := Iₒ) hV ρ),
      HasRepresentationLevelAtMost (I := Iₒ) hV ρ hρ
        (fun e : U ↦ rootCompactGenerator (I := Iₒ)
          (typeACoveredCompactPlaneRotation C hp e)
          (typeACoveredCompactPlaneRotation_zero C hp e)) (1 / 2) →
      IsIrreducible (ρ.comp (C.preimage D).subtype) := by
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  intro hρ hlevel
  exact isIrreducible_comp_subtype_of_pseudospherical_rotations hV ρ hρ
    (fun e : U ↦ typeACoveredCompactPlaneRotation C hp e)
    (fun e ↦ contMDiff_typeACoveredCompactPlaneRotation C hp e)
    (typeACoveredCompactPlaneRotation_zero C hp)
    (typeACoveredCompactPlaneRotation_add C hp)
    (typeACoveredCompactPlaneRotation_four_pi C hp) hlevel.2
    (closure_typeBCoveredCompactPlaneRotations_eq_top C hp)
    (C.preimage D) (typeBCoveredCompactPlaneRotation_pi_mem_cartan C hp)

end Intertwining

end Langlands.RealCoveringGroups
