import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.CompactWeylRepresentatives
import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.ComplexifiedGroupAdjoint
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.ComplexifiedRootEquiv
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedQuarterReflection

/-! # The compact Weyl representatives on the complexified Cartan -/

noncomputable section

open LieAlgebra LieModule
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

variable {E H G K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [Group G] [TopologicalSpace G]
  [ChartedSpace H G] [LieGroup I ∞ G] [Group K]

local instance compactWeylTangentFinite : Module.Finite ℝ (GroupLieAlgebra I G) := by
  change Module.Finite ℝ E
  infer_instance

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- Real compact representatives of the coroot reflections also realize the
Weyl group of the complexified split Cartan.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_compact_representative_of_complexified_weylGroup
    [IsKilling ℝ (GroupLieAlgebra I G)]
    (j : K →* G) (a : LieSubalgebra ℝ (GroupLieAlgebra I G))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra I G)]
    (hR : ∀ i : a.root, ∃ t : K, ∀ X : a,
      LieGroups.lieAdjoint (I := I) (j t) (X : GroupLieAlgebra I G) =
        (X : GroupLieAlgebra I G) - i.1 X • (IsKilling.coroot i.1 : GroupLieAlgebra I G)) :
    let h := complexifiedLieSubalgebra a
    let : h.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
    let : IsKilling ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) := isKilling_complexification
    ∀ w : (IsKilling.rootSystem h).weylGroup, ∃ t : K, ∀ Y : h,
      (RootPairing.Equiv.coweightEquiv (IsKilling.rootSystem h) (IsKilling.rootSystem h) w.1 Y :
        ℂ ⊗[ℝ] GroupLieAlgebra I G) = complexifiedGroupAdjoint (I := I) j t (Y : ℂ ⊗[ℝ] GroupLieAlgebra I G) := by
  classical
  intro h hCartan hKilling
  let L := GroupLieAlgebra I G
  let g := ℂ ⊗[ℝ] L
  let R := complexifiedGroupAdjoint (I := I) j
  let A := complexifiedGroupAdjointLieEquiv (I := I) j
  have hA (t : K) (x : g) : A t x = R t x := rfl
  have h1 : ∀ x, A 1 x = x := fun x ↦ by rw [hA, map_one]; rfl
  have hm : ∀ t s x, A (t * s) x = A t (A s x) := fun t s x ↦ by
    rw [hA, hA, hA, map_mul]
    rfl
  obtain ⟨e, he, hc⟩ := exists_rootEquiv_complexifiedSplitCartan a
  have hreflection (i : h.root) : ∃ t : K, ∀ Y : h,
      A t (Y : g) = (Y : g) - i.1 Y • (IsKilling.coroot i.1 : g) := by
    obtain ⟨α, rfl⟩ := e.surjective i
    obtain ⟨t, ht⟩ := hR α
    refine ⟨t, ?_⟩
    let f : h →ₗ[ℂ] g := (R t).comp h.toSubmodule.subtype - h.toSubmodule.subtype +
      ((e α).1 : h →ₗ[ℂ] ℂ).smulRight (IsKilling.coroot (e α).1 : g)
    have hf : f = 0 := by
      apply complexifiedLieSubalgebra_linearMap_eq_zero_of_one_tmul a
      intro X hX
      let Z : h := ⟨1 ⊗ₜ[ℝ] (X : L), hX⟩
      change R t (1 ⊗ₜ[ℝ] (X : L)) - (1 : ℂ) ⊗ₜ[ℝ] (X : L) +
        (e α).1 Z • (IsKilling.coroot (e α).1 : g) = 0
      rw [he α X Z rfl, hc α, complexifiedGroupAdjoint_tmul, ht X, TensorProduct.tmul_sub]
      rw [TensorProduct.tmul_smul]
      have hs : ((α.1 X : ℝ) : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] (IsKilling.coroot α.1 : L)) =
          (α.1 X : ℝ) • ((1 : ℂ) ⊗ₜ[ℝ] (IsKilling.coroot α.1 : L)) :=
        IsScalarTower.algebraMap_smul ℂ (α.1 X) _
      rw [hs]
      abel
    intro Y
    have hfY := LinearMap.congr_fun hf Y
    change R t (Y : g) - (Y : g) + (e α).1 Y • (IsKilling.coroot (e α).1 : g) = 0 at hfY
    rw [hA]
    apply sub_eq_zero.mp
    convert hfY using 1
    abel
  intro w
  exact exists_compact_representative_of_weylGroup h A h1 hm hreflection w

end Langlands.RealCoveringGroups
