import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBLeftExteriorEmbedding
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBLeftExteriorConstituents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBPositiveCoordinateReindex
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACayleySphericalMultiplicity

/-!
# The exterior representations in the positive compact factor

The exterior embedding obtained with finite ordinal coordinates descends
to the special orthogonal group in the original compact product. The
middle Hodge eigenspace is selected in the original ordered coordinates.
-/

noncomputable section

open Matrix RealCoveringGroup Representation
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing

section CoordinateReindex

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

set_option backward.isDefEq.respectTransparency false in
/-- The exterior power of a coordinate change intertwines the
special orthogonal exterior representations. -/
def compactExteriorPower_coordinateReindexEquiv (e : I ≃ J) (k : ℕ) :
    (compactExteriorPowerRepresentation (ι := I) k).Equiv
      ((compactExteriorPowerRepresentation (ι := J) k).comp
        (specialOrthogonalReindex e).toMulEquiv.toMonoidHom) := by
  let f := LinearEquiv.funCongrLeft ℂ ℂ e.symm
  let E := LinearEquiv.ofBijective (exteriorPower.map k f.toLinearMap)
    ⟨exteriorPower.map_injective_field f.injective, exteriorPower.map_surjective f.surjective⟩
  refine Representation.Equiv.mk E (fun g ↦ ?_)
  let a : (I → ℂ) →ₗ[ℂ] (I → ℂ) := ((algebraMap ℝ ℂ).mapMatrix g.val).toLin'
  let b : (J → ℂ) →ₗ[ℂ] (J → ℂ) :=
    ((algebraMap ℝ ℂ).mapMatrix (specialOrthogonalReindex e g).val).toLin'
  have hb : b = f.toLinearMap.comp (a.comp f.symm.toLinearMap) := by
    change (Matrix.reindex e e ((algebraMap ℝ ℂ).mapMatrix g.val)).toLin' = _
    simpa only [LinearEquiv.funCongrLeft_symm, Equiv.symm_symm, f, a] using
      (Matrix.toLin'_reindex e e ((algebraMap ℝ ℂ).mapMatrix g.val))
  have h : f.toLinearMap.comp a = b.comp f.toLinearMap := by
    rw [hb]
    ext x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  change (exteriorPower.map k f.toLinearMap).comp (exteriorPower.map k a) =
    (exteriorPower.map k b).comp (exteriorPower.map k f.toLinearMap)
  exact (exteriorPower.map_comp a f.toLinearMap).symm.trans
    ((congrArg (exteriorPower.map k) h).trans (exteriorPower.map_comp f.toLinearMap b))

end CoordinateReindex

variable {n : ℕ} {L V : Type}
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

local notation "P" => Unit ⊕ₗ Fin (n + 1)
local notation "J" => Fin (n + 2)
local notation "SO[" I "]" => Matrix.specialOrthogonalGroup I ℝ
local notation "plane" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₒ" => 𝓘(ℝ, ↥S)

set_option backward.isDefEq.respectTransparency false in
/-- The left factor of a genuine petite exterior row is the ordinary
exterior power or a middle Hodge eigenspace on the original positive
coordinates, under the left factor bound of Lemma 12.10. -/
theorem exists_typeBOriginalLeftFactor_row
    (CL : AlgebraicDoubleCover SO[P] L) (hp : IsCoveringMap (CL.proj : L → SO[P]))
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ L V) [IsIrreducible ρ]
    (hz : ρ CL.z = 1) (e : plane) (b : ℤ) (hb : b ≤ 1) :
    let CL' := typeBPositiveCoordinateCover CL
    let hp' := typeBPositiveCoordinateCover_isCoveringMap CL hp
    letI : ChartedSpace ↥S L := typeACoveredCompactChartedSpace CL' hp'
    letI : LieGroup Iₒ ∞ L := typeACoveredCompactLieGroup CL' hp'
    ∀ (hρ : IsSmoothFiniteRepresentation (I := Iₒ) hV ρ),
      HasRepresentationLevelAtMost hV ρ hρ
        (fun _ : Unit ↦ rootCompactGenerator (I := Iₒ) (typeACoveredCompactPlaneRotation CL' hp' e)
          (typeACoveredCompactPlaneRotation_zero CL' hp' e)) (b : ℝ) →
      ∃ k : ℕ, (b = 0 → k = 0) ∧ (k = 0 → ρ = 1) ∧
        ((2 * k < Fintype.card P ∧
          Nonempty (ρ.Equiv ((compactExteriorPowerRepresentation (ι := P) k).comp CL.proj))) ∨
        ∃ (hk : 2 * k = Fintype.card P) (a : ℂ), a * a = (-1 : ℂ) ^ k ∧
          Nonempty (ρ.Equiv ((compactMiddleExteriorEigenspace («J» := P) k hk a).toRepresentation.comp
            CL.proj))) := by
  intro CL' hp'
  letI : ChartedSpace ↥S L := typeACoveredCompactChartedSpace CL' hp'
  letI : LieGroup Iₒ ∞ L := typeACoveredCompactLieGroup CL' hp'
  intro hρ hlevel
  obtain ⟨σ, hσ, hres, k, hk, f, hf, hzero⟩ :=
    exists_typeBLeftFactor_exteriorEmbedding CL' hp' hV ρ hz e b hb hρ hlevel
  let u : P ≃ J := typeBPositiveCoordinateEquiv n
  let c := (specialOrthogonalReindex u).toMulEquiv
  let σ₀ : Representation ℂ SO[P] V := σ.comp c.toMonoidHom
  have hres₀ : σ₀.comp CL.proj = ρ := hres
  letI : IsIrreducible σ₀ := (irreducible_comp_surjective_iff c.toMonoidHom c.surjective σ).mpr hσ
  let f₀ : IntertwiningMap σ₀ ((compactExteriorPowerRepresentation (ι := J) k).comp c.toMonoidHom) :=
    ⟨f.toLinearMap, fun g ↦ f.isIntertwining' (c g)⟩
  let e₀ := (compactExteriorPower_coordinateReindexEquiv u k).symm
  let f₁ := e₀.toIntertwiningMap.comp f₀
  have hf₁ : Function.Injective f₁ := e₀.injective.comp hf
  have hk₀ : 2 * k ≤ Fintype.card P := by
    rw [Fintype.card_congr u, Fintype.card_fin]
    omega
  have pullback {Y : Type} [AddCommMonoid Y] [Module ℂ Y] {τ : Representation ℂ SO[P] Y}
      (d : σ₀.Equiv τ) : ρ.Equiv (τ.comp CL.proj) := by
    rw [← hres₀]
    exact Representation.Equiv.mk d.toLinearEquiv (fun g ↦ d.isIntertwining' (CL.proj g))
  refine ⟨k, fun h ↦ (hzero h).1, ?_⟩
  rcases orthogonalExteriorEmbedding_eq_row k hk₀ σ₀ f₁ hf₁ with
    ⟨h, ⟨d⟩⟩ | ⟨h, a, ha, ⟨d⟩⟩
  · refine ⟨?_, Or.inl ⟨h, ⟨pullback d⟩⟩⟩
    intro hk
    subst k
    let Q := (algebraMap ℝ ℂ).mapMatrix.toMonoidHom.comp (SO[P]).subtype
    have he : compactExteriorPowerRepresentation (ι := P) 0 = 1 :=
      matrixExteriorPowerRepresentation_degreeZero_eq_one Q
    exact representation_eq_one_of_equiv (pullback d) (by rw [he] <;> rfl)
  · refine ⟨?_, Or.inr ⟨h, a, ha, ⟨pullback d⟩⟩⟩
    intro hk
    have hcard : 0 < Fintype.card P := Fintype.card_pos
    omega

end Langlands.RealCoveringGroups
