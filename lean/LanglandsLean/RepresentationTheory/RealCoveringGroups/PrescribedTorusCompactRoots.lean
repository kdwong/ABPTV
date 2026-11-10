import LanglandsLean.RepresentationTheory.RealCoveringGroups.MaximalTorusLieCentralizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveCompactRootGeometry

/-!
# The prescribed torus and the original reductive compact Cartan

Home node: unitary_shimura.prescribed_torus_compact_roots.
The centralizer condition is deduced from the maximality of the given
torus. The fundamental Cartan and its original inverse image are retained.
Draft: verification is deferred until all remaining proof sources are ready.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule Module Langlands.RootData
open scoped Manifold ContDiff TensorProduct

namespace Langlands.RealCoveringGroups

local instance prescribedTorusCompactRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {E H K ET HT R L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [LieGroup I ∞ K] [T2Space K]
  [NormedAddCommGroup ET] [NormedSpace ℝ ET] [FiniteDimensional ℝ ET]
  [TopologicalSpace HT] {IT : ModelWithCorners ℝ ET HT} [IT.Boundaryless]
  [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [HasCentralRadical ℝ L]

local instance prescribedTorusCompactTangentFinite :
    FiniteDimensional ℝ (GroupLieAlgebra I K) := by
  change FiniteDimensional ℝ E
  infer_instance

variable (f : K →* Rˣ) (hf : ContMDiff I 𝓘(ℝ, R) ∞ f) [Finite f.ker]
  (T : Subgroup K) [ChartedSpace HT T] [LieGroup IT ∞ T]
  (hi : ContMDiff IT I ∞ T.subtype)
  (hconn : IsConnected (T : Set K))
  (hab : ∀ x ∈ T, ∀ y ∈ T, Commute x y)
  (hmax : ∀ S : Subgroup K, T ≤ S → IsClosed (S : Set K) →
    IsConnected (S : Set K) → (∀ x ∈ S, ∀ y ∈ S, Commute x y) → S = T)
  (θ : L ≃ₗ⁅ℝ⁆ L) (hZ : ∀ Z ∈ center ℝ L, θ Z = -Z)
  (d : GroupLieAlgebra I K →ₗ⁅ℝ⁆ L) (hd : Function.Injective d)
  (hr : LinearMap.range d.toLinearMap = (fixedLieSubalgebra θ).toSubmodule)
  (b : LieSubalgebra ℝ L) [b.IsCartanSubalgebra]
  (hT : b.comap d = (LieGroups.homLieHom T.subtype hi).range)

include f hf T hi hconn hab hmax hZ hd hr hT

/-- Maximality of the prescribed torus implies the original fundamental
Cartan centralizer condition, also for the reductive ambient algebra.

Blueprint: unitary_shimura.prescribed_torus_compact_roots
-/
theorem fixedPart_centralizes_iff_mem_of_prescribed_maximal_torus :
    ∀ x : fixedLieSubalgebra θ,
      (∀ y ∈ b ⊓ fixedLieSubalgebra θ, ⁅(x : L), y⁆ = 0) ↔ (x : L) ∈ b := by
  let : IsTopologicalGroup K := topologicalGroup_of_lieGroup I ∞
  let dT := LieGroups.homLieHom T.subtype hi
  have hfixed (X : GroupLieAlgebra I K) : d X ∈ fixedLieSubalgebra θ := by
    change d X ∈ (fixedLieSubalgebra θ).toSubmodule
    rw [← hr]
    exact ⟨X, rfl⟩
  intro x
  constructor
  · intro hx
    have hxr : (x : L) ∈ LinearMap.range d.toLinearMap := by
      rw [hr]
      exact x.property
    obtain ⟨X, hX⟩ := hxr
    change d X = (x : L) at hX
    have hc : ∀ Y : GroupLieAlgebra IT T, ⁅X, dT Y⁆ = 0 := by
      intro Y
      have hY : dT Y ∈ b.comap d := hT.symm ▸
        (show dT Y ∈ (LieGroups.homLieHom T.subtype hi).range from ⟨Y, rfl⟩)
      apply hd
      rw [d.map_lie, hX, map_zero]
      exact hx (d (dT Y)) ⟨hY, hfixed _⟩
    have hm := mem_range_torusDifferential_of_lie_eq_zero f hf T hi hconn hab hmax X hc
    have hb : X ∈ b.comap d := hT.symm ▸ hm
    change d X ∈ b at hb
    rwa [hX] at hb
  · intro hx y hy
    let D := derivedSeries ℝ L 1
    let : IsKilling ℝ D := isKilling_derivedSeries
    let b' := b.comap D.incl
    let : b'.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries b
    let xd : D := ⟨(x : L),
      fixedLieSubalgebra_le_derivedSeries_of_neg_on_center θ hZ x.property⟩
    let yd : D := ⟨y,
      fixedLieSubalgebra_le_derivedSeries_of_neg_on_center θ hZ hy.2⟩
    exact congrArg (fun z : b' ↦ ((z : D) : L))
      (trivial_lie_zero b' b' (⟨xd, hx⟩ : b') (⟨yd, hy.1⟩ : b'))

/-- The inverse image of the prescribed fundamental Cartan is the
Cartan of the actual compact algebra determined by the given maximal torus.

Blueprint: unitary_shimura.prescribed_torus_compact_roots
-/
theorem isCartanSubalgebra_comap_of_prescribed_maximal_torus
    (hθ : IsCartanInvolution (derivedLieEquiv θ)) :
    (b.comap d).IsCartanSubalgebra := by
  have hc := fixedPart_centralizes_iff_mem_of_prescribed_maximal_torus
    f hf T hi hconn hab hmax θ hZ d hd hr b hT
  exact isCartanSubalgebra_comap_of_reductive_fixed_range θ hZ hθ d hd hr b hc

/-- The given maximal torus yields the original compact root system and
a compatible element for every prescribed usual positive base.

Blueprint: unitary_shimura.prescribed_torus_compact_roots
-/
theorem exists_compact_rootSystem_of_prescribed_maximal_torus
    (hθ : IsCartanInvolution (derivedLieEquiv θ)) :
    let A := complexifiedLieSubalgebra (b.comap d)
    let : A.IsCartanSubalgebra :=
      let : (b.comap d).IsCartanSubalgebra :=
        isCartanSubalgebra_comap_of_prescribed_maximal_torus
          f hf T hi hconn hab hmax θ hZ d hd hr b hT hθ
      isCartanSubalgebra_complexifiedLieSubalgebra (b.comap d)
    let D := derivedSeries ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I K) 1
    let A' := A.comap D.incl
    let S := Set.range fun i : A.root ↦ (i.1 : Dual ℂ A)
    ∃ P : RootPairing A.root ℂ (Submodule.span ℂ S) A',
      P.IsRootSystem ∧ P.IsCrystallographic ∧ P.IsReduced ∧
      (∀ i : A.root, (P.root i : Dual ℂ A) = (i.1 : Dual ℂ A)) ∧
      ∀ Δ : P.Base, ∃ H₀ : A,
        (∀ i : A.root, i.1 H₀ = (Δ.height i : ℂ)) ∧
        (∀ i : A.root, (i.1 H₀).im = 0 ∧ i.1 H₀ ≠ 0) ∧
        ∀ i : A.root, Δ.IsPos i ↔ 0 < (i.1 H₀).re := by
  have hc := fixedPart_centralizes_iff_mem_of_prescribed_maximal_torus
    f hf T hi hconn hab hmax θ hZ d hd hr b hT
  exact exists_reductive_compact_rootSystem_with_base_element θ hZ hθ d hd hr b hc

end Langlands.RealCoveringGroups
