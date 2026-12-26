import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteLiftedPlanes
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalCentralQuotient
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCayleyReferencePlane

/-! Exterior-power realizations of the left factor in Lemma 12.10. -/

noncomputable section

namespace Langlands.RealCoveringGroups

section
open Matrix Representation RealCoveringGroup
open scoped ContDiff Manifold Matrix.Norms.Operator MonoidAlgebra
open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing
set_option quotPrecheck false
variable {n : ℕ} {L V : Type*}
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
local notation "J" => Fin (n + 1)
local notation "P" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₒ" => 𝓘(ℝ, ↥S)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- An irreducible left factor on which its scalar acts trivially
descends to the special orthogonal group. Its levels agree on all
corresponding lifted and projected coordinate rotations. -/
theorem exists_typeBLeftFactor_descend
    (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) L)
    (hp : IsCoveringMap (C.proj : L → SO))
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ L V) [IsIrreducible ρ]
    (hz : ρ C.z = 1) :
    letI : ChartedSpace ↥S L := typeACoveredCompactChartedSpace C hp
    letI : LieGroup Iₒ ∞ L := typeACoveredCompactLieGroup C hp
    ∀ (hρ : IsSmoothFiniteRepresentation (I := Iₒ) hV ρ),
      ∃ (σ : Representation ℂ SO V) (hs : IsSmoothFiniteRepresentation (I := Iₒ) hV σ),
        IsIrreducible σ ∧ σ.comp C.proj = ρ ∧
        ∀ {ι : Type} (a : ι → P) (c : ℝ),
          HasRepresentationLevelAtMost hV ρ hρ
            (fun i ↦ rootCompactGenerator (I := Iₒ) (typeACoveredCompactPlaneRotation C hp (a i))
              (typeACoveredCompactPlaneRotation_zero C hp (a i))) c ↔
          HasRepresentationLevelAtMost hV σ hs
            (fun i ↦ rootCompactGenerator (I := Iₒ) (typeACompactPlaneRotation (a i))
              (typeACompactPlaneRotation_zero (a i))) c := by
  letI : ChartedSpace ↥S L := typeACoveredCompactChartedSpace C hp
  letI : LieGroup Iₒ ∞ L := typeACoveredCompactLieGroup C hp
  intro hρ
  letI : Nontrivial (Representation.asModule ρ) := IsSimpleModule.nontrivial ℂ[L] _
  letI : Nontrivial V := (Representation.asModuleEquiv ρ).symm.toEquiv.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hc : C.proj.ker ≤ Subgroup.center L := by
    intro g hg
    rcases (C.kernel_iff g).mp hg with rfl | rfl
    · exact (Subgroup.center L).one_mem
    · exact Subgroup.mem_center_iff.mpr fun x ↦ (C.z_central x).symm
  have hf (g : C.proj.ker) : ρ g.val v = v := by
    rcases (C.kernel_iff g.val).mp g.property with h | h
    · rw [h, map_one, Module.End.one_apply]
    · rw [h, hz, Module.End.one_apply]
  obtain ⟨σ, hi, he⟩ := exists_irreducible_descend_of_central_ker_fixed
    C.proj C.surjective hc ρ v hv hf
  subst ρ
  let γ := typeACoveredCompactPlaneRotation C hp
  let Z (e : P) := rootCompactGenerator (I := Iₒ) (γ e)
    (typeACoveredCompactPlaneRotation_zero C hp e)
  let Y (e : P) := rootCompactGenerator (I := Iₒ) (typeACompactPlaneRotation e)
    (typeACompactPlaneRotation_zero e)
  have hd : IsLocalDiffeomorph Iₒ Iₒ ∞ (C.proj : L → SO) :=
    localHomeomorphPullback_isLocalDiffeomorph hp.isLocalHomeomorph
  obtain ⟨hs, hzero⟩ :=
    exists_smooth_descend_level_iff_of_localDiffeomorph C.proj C.surjective hd hV σ hρ Z 0
  refine ⟨σ, hs, hi, rfl, ?_⟩
  intro ι a c
  obtain ⟨hs', hlev⟩ :=
    exists_smooth_descend_level_iff_of_localDiffeomorph C.proj C.surjective hd hV σ hρ (Z ∘ a) c
  have hZ (e : P) : LieGroups.homLieDifferential (I := Iₒ) («J» := Iₒ) C.proj (Z e) = Y e := by
    have hcomp : (C.proj : L → SO) ∘ γ e = typeACompactPlaneRotation e :=
      funext (typeACoveredCompactPlaneRotation_proj C hp e)
    have h := rootCompactGenerator_comp_monoidHom C.proj hd.contMDiff (γ e)
      (contMDiff_typeACoveredCompactPlaneRotation C hp e)
      (typeACoveredCompactPlaneRotation_zero C hp e)
    rw [rootCompactGenerator_eq_mfderiv, hcomp] at h
    rw [show Y e = _ from rootCompactGenerator_eq_mfderiv _ _]
    exact h.symm
  have hcomp :
      (fun i : ι ↦ LieGroups.homLieDifferential (I := Iₒ) («J» := Iₒ) C.proj ((Z ∘ a) i)) =
        (fun i : ι ↦ Y (a i)) := funext fun i ↦ hZ (a i)
  rw [hcomp] at hlev
  exact hlev
end
open Matrix RealCoveringGroup Representation
open scoped ContDiff Manifold Matrix.Norms.Operator
open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing
variable {n : ℕ} {L V : Type*}
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
local notation "J" => Fin (n + 1)
local notation "P" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₒ" => 𝓘(ℝ, ↥S)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2700000 in
/-- Triviality of the left scalar and a unit bound on the reference plane
give an embedding in an ordinary exterior power. With bound zero the
left representation itself is trivial. -/
theorem exists_typeBLeftFactor_exteriorEmbedding
    (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) L)
    (hp : IsCoveringMap (C.proj : L → SO))
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ L V) [IsIrreducible ρ]
    (hz : ρ C.z = 1) (e : P) (b : ℤ) (hb : b ≤ 1) :
    letI : ChartedSpace ↥S L := typeACoveredCompactChartedSpace C hp
    letI : LieGroup Iₒ ∞ L := typeACoveredCompactLieGroup C hp
    ∀ (hρ : IsSmoothFiniteRepresentation (I := Iₒ) hV ρ),
      HasRepresentationLevelAtMost hV ρ hρ
        (fun _ : Unit ↦ rootCompactGenerator (I := Iₒ) (typeACoveredCompactPlaneRotation C hp e)
          (typeACoveredCompactPlaneRotation_zero C hp e)) (b : ℝ) →
      ∃ (σ : Representation ℂ SO V), IsIrreducible σ ∧ σ.comp C.proj = ρ ∧
        ∃ k ≤ (n + 1) / 2,
          ∃ F : σ.IntertwiningMap (compactExteriorPowerRepresentation (ι := J) k),
            Function.Injective F ∧ (b = 0 → k = 0 ∧ ρ = 1) := by
  letI : ChartedSpace ↥S L := typeACoveredCompactChartedSpace C hp
  letI : LieGroup Iₒ ∞ L := typeACoveredCompactLieGroup C hp
  intro hρ hbound
  obtain ⟨σ, hσ, hσi, he, hlevel⟩ := exists_typeBLeftFactor_descend C hp hV ρ hz hρ
  letI := hσi
  have hbound' := (hlevel (fun _ : Unit ↦ e) (b : ℝ)).mp hbound
  obtain ⟨k, hk, f, hf, hzero⟩ :=
    exists_specialOrthogonalCayleyIntertwiner_to_exteriorPower_of_reference_bound
      e hV σ hσ b hb (hbound'.2 ())
  refine ⟨σ, hσi, he, k, by simpa only [Fintype.card_fin] using hk, f, hf, fun h ↦ ?_⟩
  obtain ⟨hk₀, htriv⟩ := hzero h
  exact ⟨hk₀, by rw [← he, htriv]; rfl⟩

end Langlands.RealCoveringGroups
