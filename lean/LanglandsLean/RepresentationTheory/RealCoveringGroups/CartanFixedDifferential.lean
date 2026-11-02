import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanDecomposition
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Notation
import Mathlib.Topology.Homotopy.Lifting

/-!
# The actual differential of a fixed subgroup and its covering preimage

## Knowledge base

The home node is `unitary_shimura.cartan_fixed_differential`, in
`RepresentationTheory.RealCoveringGroups`. This is the fixed-subgroup Lie
algebra assertion used in ABPTV Definition 4.1 and the normalization after
(4.3), pp. 709-710; it is not a separately numbered theorem in that paper.

The base fixed subgroup is the original `cartanFixedSubgroup`, and its
covering preimage is Ma's original `AlgebraicDoubleCover.preimage`.
Their topologies are inherited from the original groups. A compatible
finite-dimensional boundaryless Lie structure and smoothness of the actual
map into the base group are explicit; equality of differential ranges is
proved, not assumed.

Smooth one-parameter uniqueness first proves fixedness of the ambient
curve. For a cover the existing simply-connected lifting theorem constructs
a continuous curve in the original total space. Smooth cancellation for the
finite-kernel restricted projection makes its subtype curve smooth at zero.
The actual chain rule supplies the desired tangent vector. In particular,
no Lie structure on the ambient covering group is used by the covering
preimage theorem. Compactness and existence of the subgroup Lie structures
remain separate assertions.
-/

noncomputable section
open scoped Manifold ContDiff
namespace Langlands.RealCoveringGroups

section FixedCurve
variable {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]

/-- A smooth one-parameter subgroup with tangent generator fixed by the actual automorphism differential lies in the original fixed subgroup.

Blueprint: unitary_shimura.cartan_fixed_differential
-/
theorem smooth_oneParameter_fixed_of_mfderiv_fixed (θ : MulAut G)
    (hθ : ContMDiff IG IG ∞ θ) {γ : ℝ → G}
    (hγs : ContMDiff 𝓘(ℝ, ℝ) IG ∞ γ) (hγ0 : γ 0 = 1)
    (hγm : ∀ s t : ℝ, γ (s + t) = γ s * γ t)
    (hfix : mfderiv IG IG θ (1 : G) (mfderiv 𝓘(ℝ, ℝ) IG γ 0 (1 : ℝ)) =
      mfderiv 𝓘(ℝ, ℝ) IG γ 0 (1 : ℝ)) :
    ∀ t : ℝ, θ (γ t) = γ t := by
  have heq : (θ : G → G) ∘ γ = γ := by
    apply smooth_oneParameter_eq_of_mfderiv_eq (hθ.comp hγs) hγs
      (by simp [Function.comp_apply, hγ0]) hγ0
      (by intro s t; simp only [Function.comp_apply, hγm, map_mul]) hγm
    have hc := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := IG) (I'' := IG) (0 : ℝ)
      (hθ.mdifferentiableAt (x := γ 0) (by simp))
      (hγs.mdifferentiableAt (x := 0) (by simp))
    have heval := congrArg (fun A ↦ A (1 : ℝ)) hc
    change @Eq EG _ _ at heval ⊢
    change mfderiv 𝓘(ℝ, ℝ) IG ((θ : G → G) ∘ γ) 0 (1 : ℝ) =
      mfderiv IG IG θ (γ 0) (mfderiv 𝓘(ℝ, ℝ) IG γ 0 (1 : ℝ)) at heval
    rw [hγ0] at heval
    exact heval.trans hfix
  exact fun t ↦ congrFun heq t

end FixedCurve


section Range
variable {EG HG G E EK HK : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [Group E] [TopologicalSpace E] [T2Space E]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}

local instance cartanFixedDifferentialTargetLieGroup : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

private theorem range_mfderiv_fixed_preimage
    (θ : MulAut G) (p : E →* G) (K : Subgroup E)
    (hK : K = (cartanFixedSubgroup θ).comap p)
    [ChartedSpace HK K]
    [LieGroup IK ∞ K]
    [BoundarylessManifold IK K]
    [Finite (p.comp K.subtype).ker]
    (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hp : IsCoveringMap (p : E → G))
    (hi : ContMDiff IK IG ∞ (p.comp K.subtype)) :
    LinearMap.range (mfderiv IK IG
      (p.comp K.subtype)
      (1 : K)).toLinearMap =
      (fixedLieSubalgebra (mulAutDifferential θ hθ hθi)).toSubmodule := by
  let i : K →* G := p.comp K.subtype
  have hθi_eq : (θ : G → G) ∘ i = i := by
    funext x
    exact hK.le x.property
  have hiinj := injective_mfderiv_of_finite_ker i hi
  ext X
  constructor
  · rintro ⟨Y, rfl⟩
    apply (mem_fixedLieSubalgebra (L := GroupLieAlgebra IG G) _ _).mpr
    change mfderiv IG IG θ (1 : G) (mfderiv IK IG i (1 : K) Y) =
      mfderiv IK IG i (1 : K) Y
    have hc := mfderiv_comp (I := IK) (I' := IG) (I'' := IG) (1 : K)
      (hθ.mdifferentiableAt (x := i 1) (by simp)) (hi.mdifferentiableAt (by simp))
    rw [hθi_eq, map_one] at hc
    exact (congrArg (fun A ↦ A Y) hc).symm
  · intro hX
    have hXfix : mfderiv IG IG θ (1 : G) X = X :=
      (mem_fixedLieSubalgebra (L := GroupLieAlgebra IG G) _ _).mp hX
    obtain ⟨γ, ⟨hγs, hγ0, hγm, hγd⟩, _⟩ :=
      exists_unique_smooth_oneParameter (I := IG) (G := G) X
    have hγfix := smooth_oneParameter_fixed_of_mfderiv_fixed θ hθ hγs hγ0 hγm
      (by rw [hγd]; exact hXfix)
    obtain ⟨η, ⟨hη0, hηp⟩, _⟩ := hp.existsUnique_continuousMap_lifts
      ⟨γ, hγs.continuous⟩ (0 : ℝ) (1 : E) (by change p (1 : E) = γ 0; rw [map_one, hγ0])
    have hηp' (t : ℝ) : p (η t) = γ t := congrFun hηp t
    let κ : ℝ → K := fun t ↦ ⟨η t, by
      rw [hK]
      change θ (p (η t)) = p (η t)
      rw [hηp']
      exact hγfix t⟩
    have hκ0 : κ 0 = 1 := Subtype.ext hη0
    have hκcont : Continuous κ := η.continuous.subtype_mk _
    have hcomp : (i : K → G) ∘ κ = γ := hηp
    have hκsmooth : ContMDiffAt 𝓘(ℝ, ℝ) IK ∞ κ 0 := by
      apply contMDiffAt_of_comp_of_injective_mfderiv (I := IK) (J := IG)
        (K := 𝓘(ℝ, ℝ)) (f := i)
      · rw [hκ0]
        exact hi.contMDiffAt
      · rw [hκ0]
        exact hiinj
      · exact hκcont.continuousAt
      · rw [hcomp]
        exact hγs.contMDiffAt
    refine ⟨mfderiv 𝓘(ℝ, ℝ) IK κ 0 (1 : ℝ), ?_⟩
    have hc := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := IK) (I'' := IG) (0 : ℝ)
      (hi.mdifferentiableAt (x := κ 0) (by simp)) (hκsmooth.mdifferentiableAt (by simp))
    have heval := congrArg (fun A ↦ A (1 : ℝ)) hc
    change mfderiv 𝓘(ℝ, ℝ) IG ((i : K → G) ∘ κ) 0 (1 : ℝ) =
      mfderiv IK IG i (κ 0) (mfderiv 𝓘(ℝ, ℝ) IK κ 0 (1 : ℝ)) at heval
    rw [hcomp, hκ0, hγd] at heval
    exact heval.symm

/-- The original projection from the actual inverse image of the fixed subgroup has differential range equal to the actual fixed Lie subalgebra. The inherited topology and supplied Lie structure on that inverse-image subgroup are retained. Only the actual topological covering property and smoothness of the original composite projection are required; the ambient covering group needs no manifold structure.

Blueprint: unitary_shimura.cartan_fixed_differential
-/
theorem range_mfderiv_preimage_cartanFixedSubgroup
    (θ : MulAut G) (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    [ChartedSpace HK (C.preimage (cartanFixedSubgroup θ))]
    [LieGroup IK ∞ (C.preimage (cartanFixedSubgroup θ))]
    [BoundarylessManifold IK (C.preimage (cartanFixedSubgroup θ))]
    (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hC : IsCoveringMap (C.proj : E → G))
    (hi : ContMDiff IK IG ∞ (C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype)) :
    LinearMap.range (mfderiv IK IG
      (C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype)
      (1 : C.preimage (cartanFixedSubgroup θ))).toLinearMap =
      (fixedLieSubalgebra (mulAutDifferential θ hθ hθi)).toSubmodule := by
  let : Finite (C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype).ker :=
    preimage_proj_comp_ker_finite C (cartanFixedSubgroup θ)
  exact range_mfderiv_fixed_preimage θ C.proj (C.preimage (cartanFixedSubgroup θ)) rfl hθ hθi hC hi

/-- The original inclusion of the actual fixed subgroup has differential range equal to the fixed Lie subalgebra, for the inherited topology and supplied smooth Lie structure on that subgroup.

Blueprint: unitary_shimura.cartan_fixed_differential
-/
theorem range_mfderiv_cartanFixedSubgroup
    (θ : MulAut G)
    [ChartedSpace HK (cartanFixedSubgroup θ)]
    [LieGroup IK ∞ (cartanFixedSubgroup θ)]
    [BoundarylessManifold IK (cartanFixedSubgroup θ)]
    (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hj : ContMDiff IK IG ∞ (cartanFixedSubgroup θ).subtype) :
    LinearMap.range (mfderiv IK IG (cartanFixedSubgroup θ).subtype
      (1 : cartanFixedSubgroup θ)).toLinearMap =
      (fixedLieSubalgebra (mulAutDifferential θ hθ hθi)).toSubmodule := by
  have hc : IsCoveringMap (MonoidHom.id G : G → G) := by
    intro x
    apply IsClosedMap.isEvenlyCovered_of_openPartialHomeomorph (f := id) IsClosedMap.id
    · exact Set.finite_singleton x
    · intro e _
      exact ⟨(Homeomorph.refl G).toOpenPartialHomeomorph, Set.mem_univ e, rfl⟩
  have : Finite ((MonoidHom.id G).comp (cartanFixedSubgroup θ).subtype).ker := by
    change Finite (cartanFixedSubgroup θ).subtype.ker
    rw [Subgroup.ker_subtype]
    infer_instance
  exact range_mfderiv_fixed_preimage (IK := IK) θ (MonoidHom.id G) (cartanFixedSubgroup θ)
    (by simp) hθ hθi hc hj

end Range
end Langlands.RealCoveringGroups
