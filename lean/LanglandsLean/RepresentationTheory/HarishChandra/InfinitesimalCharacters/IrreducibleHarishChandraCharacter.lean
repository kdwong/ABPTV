import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.FiniteRepresentationIrreducibility
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactRealForm
import LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.HarishChandraCenter

/-! # The infinitesimal character for a connected compact form -/

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {EG HG EK HK G K V : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [FiniteDimensional ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} [IK.Boundaryless]
  [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K]
  [T2Space K] [CompactSpace K] [ConnectedSpace K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

set_option backward.isDefEq.respectTransparency false in
/-- For a connected compact form, an endomorphism of a rational module
commuting with the infinitesimal action of the compact form is equivariant.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem commute_compact_of_commute_differential
    {i : K →* G} (D : ComplexifiedPair (IG := IG) (IC := IK) i)
    {π : Representation ℂ D.K V}
    {d : (ℂ ⊗[ℝ] GroupLieAlgebra IG G) →ₗ⁅ℂ⁆ Module.End ℂ V}
    (h : IsGKModule D.pair π d) (T : Module.End ℂ V)
    (hT : ∀ Y : GroupLieAlgebra IK K, ∀ v,
      T (d (1 ⊗ₜ[ℝ] (mfderiv IK IG i 1 Y)) v) = d (1 ⊗ₜ[ℝ] (mfderiv IK IG i 1 Y)) (T v)) :
    ∀ k v, T (π k v) = π k (T v) := by
  classical
  intro k v
  refine D.compact.dense.ext_vector
    (f := fun x ↦ T (π x v)) (g := fun x ↦ π x (T v))
    (fun l ↦ h.1.2 v (l.comp T)) (h.1.2 _) (fun c ↦ ?_) k
  have hr := D.compact.smooth_restriction h.1
  obtain ⟨S, hs, hS, hsm⟩ := hr.exists_finite_subrepresentation_containing_finset {v, T v}
  let W := S.toSubmodule
  let τ := S.toRepresentation
  let ρ := τ.prod τ
  obtain ⟨hP, hp⟩ := isSmoothFiniteRepresentation_prod_of_smooth τ τ hS hS
    (smoothFiniteRepresentation_change_realScalars hS τ hsm)
    (smoothFiniteRepresentation_change_realScalars hS τ hsm)
  have hρ : IsSmoothFiniteRepresentation (I := IK) hP ρ :=
    smoothFiniteRepresentation_change_realScalars hP ρ hp
  let p : ρ.IntertwiningMap (π.comp D.r) :=
    ⟨S.toSubmodule.subtype.comp (LinearMap.fst ℂ W W), fun _ ↦ rfl⟩
  let q : ρ.IntertwiningMap (π.comp D.r) :=
    ⟨S.toSubmodule.subtype.comp (LinearMap.snd ℂ W W), fun _ ↦ rfl⟩
  let L := T.comp p.toLinearMap - q.toLinearMap
  have hD (Y : GroupLieAlgebra IK K) (w : W × W) (hw : w ∈ L.ker) :
      finiteRepresentationDifferential hP ρ hρ Y w ∈ L.ker := by
    have he : T (p w) = q w := sub_eq_zero.mp (LinearMap.mem_ker.mp hw)
    apply LinearMap.mem_ker.mpr
    change T (p (finiteOrbitDerivative (I := IK) hP ρ w Y)) -
      q (finiteOrbitDerivative (I := IK) hP ρ w Y) = 0
    rw [D.finite_derivative h hP hρ p, D.finite_derivative h hP hρ q, hT, he, sub_self]
  let w : W × W := (⟨v, hs v (by simp)⟩, ⟨T v, hs (T v) (by simp)⟩)
  have hw : w ∈ L.ker := LinearMap.mem_ker.mpr (sub_self _)
  have hc := submodule_invariant_of_finiteRepresentationDifferential hP ρ hρ L.ker hD c w hw
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp hc)

set_option backward.isDefEq.respectTransparency false in
/-- Every irreducible Harish-Chandra module for the given connected
compact group has an infinitesimal character.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_infinitesimalCharacter_of_simple_harishChandra
    {i : K →* G} (D : ComplexifiedPair (IG := IG) (IC := IK) i)
    (π : Representation ℂ D.K V)
    (d : (ℂ ⊗[ℝ] GroupLieAlgebra IG G) →ₗ⁅ℂ⁆ Module.End ℂ V)
    [hs : IsSimpleModule (jointActionAlgebra π d) V]
    (h : IsHarishChandraModule D.pair π d) :
    ∃ χ : Subalgebra.center ℂ
        (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra IG G)) →ₐ[ℂ] ℂ,
      HasInfinitesimalCharacter d χ := by
  apply h.exists_infinitesimalCharacter
  intro z k v
  let F := UniversalEnvelopingAlgebra.lift ℂ d
  let T := F z.val
  refine commute_compact_of_commute_differential D h.1 T ?_ k v
  intro Y w
  have hc := congrArg F ((Subalgebra.mem_center_iff.mp z.property)
    (UniversalEnvelopingAlgebra.ι ℂ (1 ⊗ₜ[ℝ] (mfderiv IK IG i 1 Y)))).symm
  simpa only [F, T, map_mul, UniversalEnvelopingAlgebra.lift_ι_apply, Module.End.mul_apply]
    using DFunLike.congr_fun hc w

end Langlands.RealCoveringGroups
