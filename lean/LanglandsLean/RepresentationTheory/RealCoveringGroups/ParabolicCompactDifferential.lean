import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCoinductionExactness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFiniteDifferential
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The differential of compactly realized induction at the identity

Evaluation intertwines the compact intersection action and its
differential. When the parabolic and compact tangent images span the
ambient Lie algebra, the first-order induction formula at the identity
is determined by the inducing action and the compact orbit differential.
Their agreement on the intersection gives independence of the decomposition.

Home entry: `unitary_shimura.parabolic_compact_differential`.
-/

noncomputable section

open Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

private theorem existsUnique_linearMap_of_coprod
    {P Q L M : Type*}
    [AddCommGroup P] [Module ℝ P] [AddCommGroup Q] [Module ℝ Q]
    [AddCommGroup L] [Module ℝ L] [AddCommGroup M] [Module ℝ M]
    (a : P →ₗ[ℝ] L) (b : Q →ₗ[ℝ] L) (f : P →ₗ[ℝ] M) (g : Q →ₗ[ℝ] M)
    (hs : Function.Surjective (a.coprod b))
    (hc : ∀ x y, a x = b y → f x = g y) :
    ∃! u : L →ₗ[ℝ] M, u.comp a = f ∧ u.comp b = g := by
  let t := a.coprod b
  let v := f.coprod g
  have hk : LinearMap.ker t ≤ LinearMap.ker v := by
    rintro ⟨x, y⟩ h
    rw [LinearMap.mem_ker] at h ⊢
    change a x + b y = 0 at h
    change f x + g y = 0
    have he : a x = b (-y) := by
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_left h
    rw [hc x (-y) he, map_neg, neg_add_cancel]
  let e := t.quotKerEquivOfSurjective hs
  let u := ((LinearMap.ker t).liftQ v hk).comp e.symm.toLinearMap
  have hu (z : P × Q) : u (t z) = v z := by
    change (LinearMap.ker t).liftQ v hk (e.symm (t z)) = v z
    have he : e (Submodule.Quotient.mk z) = t z := rfl
    rw [← he, e.symm_apply_apply, Submodule.liftQ_apply]
  refine ⟨u, ⟨?_, ?_⟩, ?_⟩
  · ext x
    simpa [t, v, LinearMap.coprod_apply] using hu (x, 0)
  · ext y
    simpa [t, v, LinearMap.coprod_apply] using hu (0, y)
  · rintro w ⟨hwP, hwQ⟩
    ext z
    obtain ⟨⟨x, y⟩, rfl⟩ := hs z
    change w (a x + b y) = u (t (x, y))
    rw [hu, map_add]
    exact congrArg₂ (· + ·) (DFunLike.congr_fun hwP x) (DFunLike.congr_fun hwQ y)

local instance parabolicDifferentialModuleReal (X : Type*) [AddCommGroup X] [Module ℂ X] :
    Module ℝ X := Module.restrictScalars ℝ ℂ X

local instance parabolicDifferentialScalarTower (X : Type*) [AddCommGroup X] [Module ℂ X] :
    IsScalarTower ℝ ℂ X := IsScalarTower.restrictScalars ℝ ℂ X

variable {EC HC EK HK C K V : Type*}
  [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
  {IC : ModelWithCorners ℝ EC HC}
  [Group C] [TopologicalSpace C] [ChartedSpace HC C] [LieGroup IC ∞ C]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK}
  [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K]
  [AddCommGroup V] [Module ℂ V]
  (i : C →* K) (ρ : Representation ℂ C V)

private abbrev compactCoinducedPart :=
  smoothLocallyFinitePart IK (coind i ρ)

/-- Evaluation at the identity of compactly realized induced functions
intertwines the action of the compact intersection.

Blueprint: unitary_shimura.parabolic_compact_differential
-/
def compactCoinducedEvaluation :
    IntertwiningMap ((compactCoinducedPart (IK := IK) i ρ).toRepresentation.comp i) ρ :=
  ⟨(LinearMap.proj (1 : K)).comp ((coindV i ρ).subtype.comp
    (compactCoinducedPart (IK := IK) i ρ).toSubmodule.subtype), fun c ↦ by
      ext f
      change f.val.val (1 * i c) = ρ c (f.val.val 1)
      simpa only [one_mul, mul_one] using f.val.property c 1⟩

omit [TopologicalSpace C] [LieGroup IK ∞ K] in
@[simp]
theorem compactCoinducedEvaluation_apply
    (f : (compactCoinducedPart (IK := IK) i ρ).toSubmodule) :
    compactCoinducedEvaluation (IK := IK) i ρ f = f.val.val 1 := rfl

/-- The compact intersection differential commutes with evaluation at
the identity.

Blueprint: unitary_shimura.parabolic_compact_differential
-/
theorem compactCoinducedEvaluation_differential
    (hi : ContMDiff IC IK ∞ i) (hρ : IsSmoothLocallyFinite (I := IC) ρ)
    (X : GroupLieAlgebra IC C) (f : (compactCoinducedPart (IK := IK) i ρ).toSubmodule) :
    compactCoinducedEvaluation (IK := IK) i ρ
      (smoothLocallyFiniteDifferential (isSmoothLocallyFinite_smoothLocallyFinitePart (I := IK)
        (coind i ρ)) (LieGroups.homLieDifferential (I := IC) (J := IK) i X) f) =
      smoothLocallyFiniteDifferential hρ X (compactCoinducedEvaluation (IK := IK) i ρ f) := by
  let h := isSmoothLocallyFinite_smoothLocallyFinitePart (I := IK) (coind i ρ)
  rw [← smoothLocallyFiniteDifferential_comp_hom h i hi X]
  exact smoothLocallyFiniteDifferential_natural (h.comp i hi) hρ
    (compactCoinducedEvaluation (IK := IK) i ρ) X f

/-- The parabolic and compact tangent contributions define a unique
linear evaluation of the induced differential at the identity when their
images span the ambient tangent space and the intersection acts
compatibly. The parabolic infinitesimal action is the normalized
inducing action.

Blueprint: unitary_shimura.parabolic_compact_differential
-/
theorem existsUnique_parabolicCompactDifferentialAtIdentity
    {P L : Type*} [AddCommGroup P] [Module ℝ P] [AddCommGroup L] [Module ℝ L]
    (hi : ContMDiff IC IK ∞ i) (hρ : IsSmoothLocallyFinite (I := IC) ρ)
    (a : P →ₗ[ℝ] L) (b : GroupLieAlgebra IK K →ₗ[ℝ] L)
    (j : GroupLieAlgebra IC C →ₗ[ℝ] P) (d : P →ₗ[ℝ] Module.End ℂ V)
    (hSpan : Function.Surjective (a.coprod b))
    (hIntersect : ∀ p k, a p = b k → ∃ X : GroupLieAlgebra IC C,
      j X = p ∧ LieGroups.homLieDifferential (I := IC) (J := IK) i X = k)
    (hInducing : ∀ X, d (j X) = smoothLocallyFiniteDifferential hρ X) :
    let W := (compactCoinducedPart (IK := IK) i ρ).toSubmodule
    let ev := (compactCoinducedEvaluation (IK := IK) i ρ).toLinearMap
    let dK := smoothLocallyFiniteDifferential
      (isSmoothLocallyFinite_smoothLocallyFinitePart (I := IK) (coind i ρ))
    ∃! D : L →ₗ[ℝ] W →ₗ[ℂ] V,
      (∀ p, D (a p) = (d p).comp ev) ∧
      (∀ k, D (b k) = ev.comp (dK k)) := by
  intro W ev dK
  let : Module ℝ W := Module.restrictScalars ℝ ℂ W
  let : IsScalarTower ℝ ℂ W := IsScalarTower.restrictScalars ℝ ℂ W
  let f : P →ₗ[ℝ] W →ₗ[ℂ] V :=
    { toFun := fun p ↦ (d p).comp ev
      map_add' x y := by ext w; simp
      map_smul' r x := by ext w; simp }
  let g : GroupLieAlgebra IK K →ₗ[ℝ] W →ₗ[ℂ] V :=
    { toFun := fun k ↦ ev.comp (dK k)
      map_add' x y := by ext w; simp
      map_smul' r x := by
        ext w
        change ev (dK (r • x) w) = r • ev (dK x w)
        rw [map_smul, LinearMap.smul_apply]
        exact LinearMap.map_smul_of_tower ev r (dK x w) }
  have hc (p : P) (k : GroupLieAlgebra IK K) (h : a p = b k) : f p = g k := by
    obtain ⟨X, rfl, rfl⟩ := hIntersect p k h
    ext w
    change d (j X) (ev w) = ev (dK (LieGroups.homLieDifferential (I := IC) (J := IK) i X) w)
    rw [hInducing]
    exact (compactCoinducedEvaluation_differential i ρ hi hρ X w).symm
  obtain ⟨D, hD, hUnique⟩ := existsUnique_linearMap_of_coprod a b f g hSpan hc
  refine ⟨D, ⟨DFunLike.congr_fun hD.1, DFunLike.congr_fun hD.2⟩, ?_⟩
  rintro D' ⟨ha, hb⟩
  exact hUnique D' ⟨DFunLike.ext _ _ ha, DFunLike.ext _ _ hb⟩

end Langlands.RealCoveringGroups
