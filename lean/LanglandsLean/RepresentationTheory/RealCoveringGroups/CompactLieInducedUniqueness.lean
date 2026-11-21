import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactLieInducedSmooth
import LanglandsLean.RepresentationTheory.RealCoveringGroups.JointCentralGenerationUniqueness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraCenter

/-! # Uniqueness of an irreducible joint module containing the compact type -/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V]

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "Z" => Subalgebra.center ℂ U

set_option backward.isDefEq.respectTransparency false in
private theorem exists_surjective_joint_lift_of_lie_covariance
    (k : LieSubalgebra ℂ g) (d : k →ₗ⁅ℂ⁆ Module.End ℂ V)
    (μ : Representation ℂ K V) (r : Representation ℂ K g)
    (σ : K →* (U ≃ₐ[ℂ] U)) (hσ : ∀ t X, σ t (ι X) = ι (r t X))
    (ρ : Representation ℂ K (compactLieInducedModule k d))
    (hρgen : ∀ t v, ρ t (compactLieInducedGenerator k d v) = compactLieInducedGenerator k d (μ t v))
    (hρ : ∀ t (u : U) w, ρ t (u • w) = σ t u • ρ t w)
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ K W) (l : g →ₗ⁅ℂ⁆ Module.End ℂ W)
    [IsSimpleModule (jointActionAlgebra π l) W]
    (hcov : ∀ t X w, π t (l X w) = l (r t X) (π t w))
    (f : μ.IntertwiningMap π) (hf : f ≠ 0)
    (hfLie : ∀ (X : k) v, f (d X v) = l (X : g) (f v)) :
    ∃ F : compactLieInducedModule k d →ₗ[ℂ] W, Function.Surjective F ∧
      (∀ v, F (compactLieInducedGenerator k d v) = f v) ∧
      (∀ t w, F (ρ t w) = π t (F w)) ∧
      ∀ (u : U) w, F (u • w) = (UniversalEnvelopingAlgebra.lift ℂ l) u (F w) := by
  let L := UniversalEnvelopingAlgebra.lift ℂ l
  let : Module U W := Module.compHom W L.toRingHom
  let : IsScalarTower ℂ U W := ⟨fun c u w ↦ by
    change L (c • u) w = c • L u w
    rw [map_smul, LinearMap.smul_apply]⟩
  have hL (X : g) (w : W) : l X w = ι X • w :=
    (envelopingAction_ι_apply l X w).symm
  have hcovU (t : K) (u : U) : ∀ w : W, π t (u • w) = (σ t u : U) • π t w := by
    induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
    | «ι» X =>
      intro w
      rw [hσ, ← hL, ← hL]
      exact hcov t X w
    | algebraMap c =>
      intro w
      rw [AlgEquiv.commutes, IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul, map_smul]
    | add x y hx hy =>
      intro w
      rw [add_smul, map_add, hx, hy, map_add, add_smul]
    | mul x y hx hy =>
      intro w
      rw [mul_smul, hx, hy, map_mul, mul_smul]
  obtain ⟨F, ⟨hF, hFK⟩, _⟩ := existsUnique_compactLieInduced_joint_lift
    k d μ σ ρ hρgen hρ π hcovU f (fun X v ↦ (hfLie X v).trans (hL (X : g) (f v)))
  have hFne : F ≠ 0 := by
    intro he
    apply hf
    ext v
    change f v = (0 : W)
    rw [← hF, he]
    rfl
  have hFsurj := compactLieInduced_joint_lift_surjective_of_simple k d ρ π l hL F hFne hFK
  exact ⟨F.restrictScalars ℂ, hFsurj, hF, hFK, F.map_smul⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- If the compact multiplicity space in the induced module is generated
by the center, irreducible joint modules containing that type and having
the same infinitesimal character are jointly equivalent.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_jointEquiv_of_compactLieInduced_central_generation
    {E H W T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace K] [ChartedSpace H K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
    [Module ℝ V] [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup T] [Module ℂ T]
    (k : LieSubalgebra ℂ g) (d : k →ₗ⁅ℂ⁆ Module.End ℂ V)
    (μ : Representation ℂ K V) (hμ : IsSmoothFiniteRepresentation (I := I) inferInstance μ)
    (r : Representation ℂ K g) (σ : K →* (U ≃ₐ[ℂ] U)) (hσ : ∀ t X, σ t (ι X) = ι (r t X))
    (ρ : Representation ℂ K (compactLieInducedModule k d))
    (hρgen : ∀ t v, ρ t (compactLieInducedGenerator k d v) = compactLieInducedGenerator k d (μ t v))
    (hρ : ∀ t (u : U) w, ρ t (u • w) = σ t u • ρ t w)
    (hρs : IsSmoothLocallyFinite (I := I) ρ)
    (hgen : ∀ f : μ.IntertwiningMap ρ, ∃ z : Z, ∀ v, f v = (z : U) • compactLieInducedGenerator k d v)
    (π : Representation ℂ K W) (l : g →ₗ⁅ℂ⁆ Module.End ℂ W)
    (τ : Representation ℂ K T) (m : g →ₗ⁅ℂ⁆ Module.End ℂ T)
    [IsSimpleModule (jointActionAlgebra π l) W] [IsSimpleModule (jointActionAlgebra τ m) T]
    (hπ : ∀ t X w, π t (l X w) = l (r t X) (π t w))
    (hτ : ∀ t X v, τ t (m X v) = m (r t X) (τ t v))
    (f : μ.IntertwiningMap π) (hf : f ≠ 0) (j : μ.IntertwiningMap τ) (hj : j ≠ 0)
    (hfL : ∀ (X : k) v, f (d X v) = l (X : g) (f v))
    (hjL : ∀ (X : k) v, j (d X v) = m (X : g) (j v))
    (χ : Z →ₐ[ℂ] ℂ) (hχW : HasInfinitesimalCharacter l χ) (hχT : HasInfinitesimalCharacter m χ) :
    ∃ e : W ≃ₗ[ℂ] T, (∀ t w, e (π t w) = τ t (e w)) ∧ ∀ X w, e (l X w) = m X (e w) := by
  let M := compactLieInducedModule k d
  let A : U →ₐ[ℂ] Module.End ℂ M := Algebra.lsmul ℂ ℂ M
  let D : g →ₗ⁅ℂ⁆ Module.End ℂ M := A.toLieHom.comp ι
  have hD : UniversalEnvelopingAlgebra.lift ℂ D = A := by
    symm
    apply (UniversalEnvelopingAlgebra.lift_unique ℂ D A).mp
    rfl
  let c (z : Z) := jointActionEnvelopingHom ρ D (z : U)
  have hc (z : Z) (w : M) : c z • w = (z : U) • w := by
    change ((jointActionAlgebra ρ D).val.comp (jointActionEnvelopingHom ρ D)) (z : U) w = _
    rw [jointActionEnvelopingHom_val, hD]
    rfl
  let i : μ.IntertwiningMap ρ := ⟨compactLieInducedGenerator k d,
    fun t ↦ LinearMap.ext fun v ↦ (hρgen t v).symm⟩
  obtain ⟨P, hPsurj, hPi, hPK, hPU⟩ :=
    exists_surjective_joint_lift_of_lie_covariance k d μ r σ hσ ρ hρgen hρ π l hπ f hf hfL
  obtain ⟨Q, hQsurj, hQi, hQK, hQU⟩ :=
    exists_surjective_joint_lift_of_lie_covariance k d μ r σ hσ ρ hρgen hρ τ m hτ j hj hjL
  have hPμ : ∃ v, P (i v) ≠ 0 := by
    by_contra! h
    exact hf (by ext v; exact (hPi v).symm.trans (h v))
  have hQμ : ∃ v, Q (i v) ≠ 0 := by
    by_contra! h
    exact hj (by ext v; exact (hQi v).symm.trans (h v))
  refine exists_jointEquiv_of_central_generation I ρ D μ hμ hρs i c χ
    ?_ π l τ m P Q hPsurj hQsurj hPK hQK ?_ ?_ hPμ hQμ ?_ ?_
  · intro a
    obtain ⟨z, hz⟩ := hgen a
    exact ⟨z, fun v ↦ (hz v).trans (hc z (i v)).symm⟩
  · intro X w
    exact (hPU (ι X) w).trans (envelopingAction_ι_apply l X (P w))
  · intro X w
    exact (hQU (ι X) w).trans (envelopingAction_ι_apply m X (Q w))
  · intro z w
    rw [hc, hPU]
    exact hχW z (P w)
  · intro z w
    rw [hc, hQU]
    exact hχT z (Q w)

end Langlands.RealCoveringGroups
