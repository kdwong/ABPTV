import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticRootFamilyEndpoints

/-!
Home node: unitary_shimura.metaplectic_determinant_twists.

# Full turns of the lifted compact coordinate rotations
-/

noncomputable section

open Matrix LieAlgebra LieModule
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

variable {«ι» : Type*} [Fintype «ι»] [DecidableEq «ι»]
local notation "SMat" => Matrix («ι» ⊕ «ι») («ι» ⊕ «ι») ℝ
local notation "𝔰𝔭" => LieAlgebra.Symplectic.sp «ι» ℝ

section Normalized

variable {EG HG G E : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [CompleteSpace EG] [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (C : RealCoveringGroup.AlgebraicDoubleCover G E) (K : Subgroup G)
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK}
  [ChartedSpace HK (C.preimage K)] [LieGroup IK ∞ (C.preimage K)]
  [CompactSpace (C.preimage K)]

local notation "𝔤" => GroupLieAlgebra IG G

attribute [local instance] finiteDimensionalGroupLieAlgebra

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] symplecticEndpointMatrixComplete

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3600000 in
/-- A prescribed rank-one endpoint with nontrivial square forces the
full turn of each lifted coordinate phase to be the covering involution.
The argument uses the standard endpoint formula and equality of the
squares of the lifted coordinate half turns. -/
theorem symplectic_prescribed_endpoints_and_fullTurns
    (hp : IsCoveringMap (C.proj : E → G))
    (e : G ≃ₜ* symplecticGroup «ι» ℝ) (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (hde : ∀ (X : 𝔤) (t : ℝ), (e (lieGroupExp (I := IG) (t • X)) : SMat) =
      NormedSpace.exp (t • (d X : SMat)))
    (L : Multiplicative («ι» → ℝ) →* E)
    (hL : Continuous (fun t : «ι» → ℝ ↦ L (Multiplicative.ofAdd t)))
    (hLp : (symplecticCoverOfEquiv C e.toMulEquiv).proj.comp L = symplecticCoordinateRotations)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsKilling ℝ 𝔤]
    [IsTriangularizable ℝ a 𝔤]
    (hd : ∀ H : 𝔤, H ∈ a ↔ (d H : SMat).IsDiag)
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := IG) (IC := IK)
      a (C.proj.comp (C.preimage K).subtype) θ hθ hθi α (φ α))
    (γ : a.root → ℝ → C.preimage K)
    (hr : ∀ α, IsNormalizedRootRotation (IG := IG) (IK := IK)
      (C.proj.comp (C.preimage K).subtype) (φ α) (γ α))
    (hπ : ∀ α, (e (C.proj (γ α Real.pi : E)) : SMat).IsDiag)
    (hne : ∃ α, (γ α Real.pi : E) ^ 2 ≠ 1) :
    let v (i : «ι») := L (Multiplicative.ofAdd (Pi.single i Real.pi))
    (∀ α, (∃ i, (γ α Real.pi : E) = v i ∨ (γ α Real.pi : E) = (v i)⁻¹) ∨
      ∃ i j, (γ α Real.pi : E) = v i * (v j)⁻¹) ∧
    (∀ i j, i ≠ j → ∃ α, (γ α Real.pi : E) = v i * (v j)⁻¹) ∧
    ∀ i, L (Multiplicative.ofAdd (Pi.single i (2 * Real.pi))) = C.z := by
  let q := L.comp symplecticHalfTurnAngles
  let u (i : «ι») := q (Multiplicative.ofAdd (Pi.single i 1))
  let D := symplecticCoverOfEquiv C e.toMulEquiv
  obtain ⟨hu, _, hshape, hdiff, hlong⟩ :=
    symplectic_prescribed_endpoint_shapes C K hp e d hde L hL hLp a hd θ hθ hθi hneg φ hφ γ hr hπ hne
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hu] using hshape
  · simpa only [hu] using hdiff
  intro i
  have heq : L (Multiplicative.ofAdd (Pi.single i (2 * Real.pi))) = (u i) ^ 2 := by
    have eq : u i = L (Multiplicative.ofAdd (Pi.single i Real.pi)) := hu i
    rw [eq, ← map_pow, pow_two, two_mul, Pi.single_add]
    rfl
  rw [heq]
  have hpr : (D.proj.comp q) = symplecticCorootSigns := by
    change (D.proj.comp L).comp symplecticHalfTurnAngles = _
    rw [hLp, symplecticCoordinateRotations_comp_halfTurnAngles]
  have hker : D.proj ((u i) ^ 2) = 1 := by
    rw [← map_pow]
    change (D.proj.comp q) ((Multiplicative.ofAdd (Pi.single i 1)) ^ 2) = 1
    rw [hpr]
    apply (symplecticCorootSigns_eq_one_iff _).mpr
    intro j
    change Even (((2 : ℕ) • (Pi.single i 1 : «ι» → ℤ)) j)
    rw [two_nsmul]
    exact ⟨(Pi.single i 1 : «ι» → ℤ) j, rfl⟩
  exact ((D.kernel_iff _).mp hker).resolve_left (hlong i)

end Normalized

end Langlands.RealCoveringGroups
