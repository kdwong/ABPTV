import LanglandsLean.RepresentationTheory.RealCoveringGroups.InfinitesimalCharacterCovariance
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OneSidedHarishChandraProjection

/-! # Covariance of the Harish–Chandra projection under Cartan-preserving automorphisms -/

noncomputable section

open UniversalEnvelopingAlgebra

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "Z" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g)
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ
local notation "LeftSpan(" n ")" =>
  Submodule.span ℂ (Set.ofPred fun u : U ↦ ∃ (X : n) (v : U), u = ι ℂ (X : g) * v)

private theorem envelopingMapEquiv_mem_leftSpan
    (f : g ≃ₗ⁅ℂ⁆ g) {n m : LieSubalgebra ℂ g}
    (hf : ∀ X : n, f (X : g) ∈ m) {u : U} (hu : u ∈ LeftSpan(n)) :
    Umap f u ∈ LeftSpan(m) := by
  refine Submodule.span_induction (p := fun x _ ↦ Umap f x ∈ LeftSpan(m))
    ?_ ?_ ?_ ?_ hu
  · rintro x ⟨X, v, rfl⟩
    rw [map_mul, TauCeti.UniversalEnvelopingAlgebra.mapEquiv_ι]
    exact Submodule.subset_span ⟨⟨f (X : g), hf X⟩, Umap f v, rfl⟩
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ _ hx

set_option backward.isDefEq.respectTransparency false in
/-- Cartan-preserving Lie automorphisms intertwine the projections
for positive root subalgebras carried into one another.

Blueprint: unitary_shimura.enveloping_hermitian_adjoint
-/
theorem harishChandraProjection_comp_envelopingCenterMap
    [FiniteDimensional ℂ g] [LieAlgebra.IsKilling ℂ g]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
    (H H' : h) (hreg : ∀ α : h.root, (α.1 H').re ≠ 0)
    (f : g ≃ₗ⁅ℂ⁆ g) (e : h ≃ₗ⁅ℂ⁆ h)
    (hcartan : ∀ X : h, f (X : g) = (e X : g))
    (hpos : ∀ X : positiveRootSubalgebra h H,
      f (X : g) ∈ positiveRootSubalgebra h H')
    (p q : Z →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ h)
    (hp : ∀ z : Z, (z : U) -
      TauCeti.UniversalEnvelopingAlgebra.map ℂ h.incl (p z) ∈
        LeftSpan(positiveRootSubalgebra h H))
    (hq : ∀ z : Z, (z : U) -
      TauCeti.UniversalEnvelopingAlgebra.map ℂ h.incl (q z) ∈
        LeftSpan(positiveRootSubalgebra h H')) :
    q.comp (envelopingCenterMapOfLieEquiv f) = (Umap e).toAlgHom.comp p := by
  let i := TauCeti.UniversalEnvelopingAlgebra.map ℂ h.incl
  have hsquare : (Umap f).toAlgHom.comp i = i.comp (Umap e).toAlgHom := by
    dsimp only [i]
    rw [TauCeti.UniversalEnvelopingAlgebra.mapEquiv_toAlgHom,
      TauCeti.UniversalEnvelopingAlgebra.mapEquiv_toAlgHom,
      ← TauCeti.UniversalEnvelopingAlgebra.map_comp,
      ← TauCeti.UniversalEnvelopingAlgebra.map_comp]
    congr 1
    exact LieHom.ext hcartan
  let q' := (Umap e).toAlgHom.comp (p.comp (envelopingCenterMapOfLieEquiv f.symm))
  have hq' (z : Z) : (z : U) - i (q' z) ∈ LeftSpan(positiveRootSubalgebra h H') := by
    let z' := envelopingCenterMapOfLieEquiv f.symm z
    have hz := envelopingMapEquiv_mem_leftSpan f hpos (hp z')
    have hcentral : Umap f (z' : U) = (z : U) :=
      congrArg Subtype.val (envelopingCenterMapOfLieEquiv_symm_apply f z)
    have hmap : Umap f (i (p z')) = i (q' z) :=
      DFunLike.congr_fun hsquare (p z')
    rw [map_sub, hcentral, hmap] at hz
    exact hz
  obtain ⟨r, _, huniq⟩ := existsUnique_opposite_harishChandra_projection_positive h H' hreg
  have heq : q = q' := (huniq q hq).trans (huniq q' hq').symm
  rw [heq]
  apply AlgHom.ext
  intro z
  change Umap e (p (envelopingCenterMapOfLieEquiv f.symm
    (envelopingCenterMapOfLieEquiv f z))) = Umap e (p z)
  have hz : envelopingCenterMapOfLieEquiv f.symm (envelopingCenterMapOfLieEquiv f z) = z := by
    simpa only [LieEquiv.symm_symm] using envelopingCenterMapOfLieEquiv_symm_apply f.symm z
  rw [hz]

/-- Enveloping evaluation commutes with transport of the evaluating
Lie character along a Lie equivalence. -/
theorem lift_comp_envelopingMapEquiv
    {h : Type*} [LieRing h] [LieAlgebra ℂ h]
    (e : g ≃ₗ⁅ℂ⁆ h) (ψ : h →ₗ⁅ℂ⁆ ℂ) :
    (UniversalEnvelopingAlgebra.lift ℂ ψ).comp (Umap e).toAlgHom =
      UniversalEnvelopingAlgebra.lift ℂ (ψ.comp e.toLieHom) := by
  apply (UniversalEnvelopingAlgebra.lift_unique ℂ _ _).mp
  funext X
  change UniversalEnvelopingAlgebra.lift ℂ ψ (Umap e (ι ℂ X)) = ψ (e X)
  rw [TauCeti.UniversalEnvelopingAlgebra.mapEquiv_ι, UniversalEnvelopingAlgebra.lift_ι_apply]

end Langlands.RealCoveringGroups
