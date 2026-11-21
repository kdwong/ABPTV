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

local instance symplecticFullTurnAmbientRegularity : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local notation "𝔤" => GroupLieAlgebra IG G

local instance symplecticFullTurnTangentFinite : FiniteDimensional ℝ 𝔤 := by
  change FiniteDimensional ℝ EG
  infer_instance

attribute [local instance] LieRing.ofAssociativeRing
local instance symplecticFullTurnMatrixComplete : CompleteSpace SMat := FiniteDimensional.complete ℝ _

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
  let m (α : a.root) : E := γ α Real.pi
  let D := symplecticCoverOfEquiv C e.toMulEquiv
  have hpD : IsCoveringMap (D.proj : E → symplecticGroup «ι» ℝ) :=
    hp.homeomorph_comp e.toHomeomorph
  have hu (i : «ι») : u i = L (Multiplicative.ofAdd (Pi.single i Real.pi)) := by
    change L (symplecticHalfTurnAngles (Multiplicative.ofAdd (Pi.single i (1 : ℤ)))) = _
    apply congrArg L
    apply Multiplicative.toAdd.injective
    funext j
    change ((Pi.single i 1 : «ι» → ℤ) j : ℝ) * Real.pi = (Pi.single i Real.pi : «ι» → ℝ) j
    by_cases h : j = i <;> simp [h]
  have hsq (i j : «ι») : (u i) ^ 2 = (u j) ^ 2 :=
    symplecticLiftedHalfTurn_sq_eq D hpD L hL hLp i j
  have hshort (i j : «ι») : (u i * (u j)⁻¹) ^ 2 = 1 := by
    have hc : Commute (u i) (u j) :=
      (Commute.all (Multiplicative.ofAdd (Pi.single i 1))
        (Multiplicative.ofAdd (Pi.single j 1))).map q
    rw [hc.inv_right.mul_pow, inv_pow, hsq i j, mul_inv_cancel]
  have hpos (α : a.root) (p q : «ι» ⊕ «ι») (hpq : p ≠ q)
      (hα : ∀ H : a, α.1 H =
        symplecticDiagonalCoordinate (fun i ↦ (d H : SMat) (.inl i) (.inl i)) p -
        symplecticDiagonalCoordinate (fun i ↦ (d H : SMat) (.inl i) (.inl i)) q) :
      let i := p.elim id id
      let j := q.elim id id
      if i = j then m α = u i ∨ m α = (u i)⁻¹
      else m α = u i * (u j)⁻¹ := by
    simpa only [m, hu] using symplectic_prescribed_root_endpoint_at_positions C K hp e d hde L
      hL hLp a (fun H hH ↦ (hd H).mp hH) θ hθ hθi hneg α (φ α) (hφ α) (γ α) (hr α)
      (hπ α) p q hpq hα
  have hshape (α : a.root) :
      (∃ i, m α = u i ∨ m α = (u i)⁻¹) ∨ (∃ i j, m α = u i * (u j)⁻¹) := by
    obtain ⟨p, q, hpq, hα, _⟩ := exists_smul_symplecticMatrixRootVector_of_mem_rootSpace a d
      (fun H hH ↦ (hd H).mp hH) α (hφ α).2.2.2.1
      (sl2Hom_imageTriple (φ α) (hφ α).2.1).e_ne_zero
    let i := p.elim id id
    let j := q.elim id id
    have hh := hpos α p q hpq hα
    change (if i = j then m α = u i ∨ m α = (u i)⁻¹ else m α = u i * (u j)⁻¹) at hh
    by_cases hij : i = j
    · exact Or.inl ⟨i, by simpa only [if_pos hij] using hh⟩
    · exact Or.inr ⟨i, j, by simpa only [if_neg hij] using hh⟩
  have hlong (i : «ι») : (u i) ^ 2 ≠ 1 := by
    obtain ⟨α, hα⟩ := hne
    intro hi
    apply hα
    change (m α) ^ 2 = 1
    rcases hshape α with ⟨j, hj | hj⟩ | ⟨j, k, hjk⟩
    · rw [hj, hsq j i, hi]
    · rw [hj, inv_pow, hsq j i, hi, inv_one]
    · rw [hjk, hshort]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [m, hu] using hshape
  · intro i j hij
    obtain ⟨α, hα⟩ := exists_symplectic_root_of_difference a d hd i j hij
    refine ⟨α, ?_⟩
    have h := hpos α (.inl i) (.inl j) (fun h ↦ hij (Sum.inl.inj h)) hα
    simpa only [Sum.elim_inl, id_eq, if_neg hij, m, hu] using h
  intro i
  have heq : L (Multiplicative.ofAdd (Pi.single i (2 * Real.pi))) = (u i) ^ 2 := by
    rw [hu, ← map_pow, pow_two, two_mul, Pi.single_add]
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
