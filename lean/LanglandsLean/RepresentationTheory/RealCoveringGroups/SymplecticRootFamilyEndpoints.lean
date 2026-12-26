import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixRootEndpoints
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticFamilyDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSimpleRootNilradical

/-!
# The prescribed normalized rotations in symplectic coordinates

The original compact rotation is projected through the actual symplectic
family isomorphism. Its generator is compared at the chosen matrix positions
representing the original root functional.
-/

noncomputable section

open Matrix LieAlgebra LieModule
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

variable {«ι» : Type*} [Fintype «ι»] [DecidableEq «ι»]
local notation "SMat" => Matrix («ι» ⊕ «ι») («ι» ⊕ «ι») ℝ
local notation "𝔰𝔭" => LieAlgebra.Symplectic.sp «ι» ℝ

/-- Transport the covering projection through a symplectic group isomorphism.
The total group and its distinguished kernel element are the original ones.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
def symplecticCoverOfEquiv {G E : Type*} [Group G] [Group E]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (e : G ≃* symplecticGroup «ι» ℝ) :
    RealCoveringGroup.AlgebraicDoubleCover (symplecticGroup «ι» ℝ) E where
  proj := e.toMonoidHom.comp C.proj
  z := C.z
  z_ne_one := C.z_ne_one
  z_mul_z := C.z_mul_z
  z_central := C.z_central
  surjective := e.surjective.comp C.surjective
  kernel_iff := by
    intro t
    change e (C.proj t) = 1 ↔ t = 1 ∨ t = C.z
    rw [← e.map_one, e.injective.eq_iff, C.kernel_iff]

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
local instance symplecticEndpointMatrixComplete : CompleteSpace SMat := FiniteDimensional.complete ℝ _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- At positions representing its root functional, the prescribed normalized
rotation has the standard lifted half-turn formula in the actual covering
group.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
theorem symplectic_prescribed_root_endpoint_at_positions
    (hp : IsCoveringMap (C.proj : E → G))
    (e : G ≃ₜ* symplecticGroup «ι» ℝ) (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (hde : ∀ (X : 𝔤) (t : ℝ), (e (lieGroupExp (I := IG) (t • X)) : SMat) =
      NormedSpace.exp (t • (d X : SMat)))
    (L : Multiplicative («ι» → ℝ) →* E)
    (hL : Continuous (fun t : «ι» → ℝ ↦ L (Multiplicative.ofAdd t)))
    (hLp : (symplecticCoverOfEquiv C e.toMulEquiv).proj.comp L = symplecticCoordinateRotations)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsKilling ℝ 𝔤]
    [IsTriangularizable ℝ a 𝔤]
    (hd : ∀ H ∈ a, (d H : SMat).IsDiag)
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (α : a.root) (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : IsNormalizedRootHom (IG := IG) (IC := IK)
      a (C.proj.comp (C.preimage K).subtype) θ hθ hθi α φ)
    (γ : ℝ → C.preimage K)
    (hr : IsNormalizedRootRotation (IG := IG) (IK := IK)
      (C.proj.comp (C.preimage K).subtype) φ γ)
    (hπ : (e (C.proj (γ Real.pi : E)) : SMat).IsDiag)
    (p q : «ι» ⊕ «ι») (hpq : p ≠ q)
    (hα : ∀ H : a, α.1 H =
      signedDiagonalCoordinate (fun i ↦ (d H : SMat) (.inl i) (.inl i)) p -
      signedDiagonalCoordinate (fun i ↦ (d H : SMat) (.inl i) (.inl i)) q) :
    let u (i : «ι») := L (Multiplicative.ofAdd (Pi.single i Real.pi))
    let i := p.elim id id
    let j := q.elim id id
    if i = j then (γ Real.pi : E) = u i ∨ (γ Real.pi : E) = (u i)⁻¹
    else (γ Real.pi : E) = u i * (u j)⁻¹ := by
  let X := φ sl2E
  let Y := φ sl2F
  let H := φ sl2H
  have ht : IsSl2Triple H X Y := sl2Hom_imageTriple φ hφ.2.1
  have hX : X ∈ weightSpace 𝔤 (α.1 : a → ℝ) := hφ.2.2.2.1
  have hY : Y ∈ weightSpace 𝔤 (-(α.1 : a → ℝ)) :=
    original_normalizedRootHom_lower_weight a (mulAutDifferential θ hθ hθi)
      hneg (α.1 : a → ℝ) φ hX hφ.2.2.2.2.2
  have hXY : ⁅⁅X, Y⁆, X⁆ = (2 : ℝ) • X := by
    rw [ht.lie_e_f]
    exact ht.lie_h_e_smul ℝ
  obtain ⟨c, hc, he, hf⟩ := exists_symplecticMatrixRootVector_coefficients_at_positions
    a d hd α hX ht.e_ne_zero hY ht.f_ne_zero hXY p q hpq hα
  let Hm := d H
  have hHm : (Hm : SMat).IsDiag := hd H hφ.2.2.1
  have hXm : ⁅(Hm : SMat), symplecticMatrixRootVector p q⁆ =
      (2 : ℝ) • symplecticMatrixRootVector p q := by
    have h := congrArg (fun Z : 𝔤 ↦ (d Z : SMat)) (ht.lie_h_e_smul ℝ)
    simp only [d.map_lie, map_smul] at h
    change ⁅(Hm : SMat), (d X : SMat)⁆ = (2 : ℝ) • (d X : SMat) at h
    rw [← he, lie_smul] at h
    exact smul_right_injective SMat hc (h.trans (smul_comm (2 : ℝ) c _))
  have hYm : ⁅(Hm : SMat), symplecticMatrixRootVector q p⁆ =
      (-2 : ℝ) • symplecticMatrixRootVector q p := by
    have h := congrArg (fun Z : 𝔤 ↦ (d Z : SMat)) (ht.lie_lie_smul_f ℝ)
    simp only [d.map_lie, map_neg, map_smul] at h
    change ⁅(Hm : SMat), (d Y : SMat)⁆ = -((2 : ℝ) • (d Y : SMat)) at h
    rw [← neg_smul, ← hf, lie_smul] at h
    exact smul_right_injective SMat (inv_ne_zero hc) (h.trans (smul_comm (-2 : ℝ) c⁻¹ _))
  let b : C.preimage K →* G := C.proj.comp (C.preimage K).subtype
  have hbase (t : ℝ) : b (γ t) = lieGroupExp (I := IG) (t • normalizedRootGenerator φ) := by
    have h := oneParameter_eq_lieGroupExp (I := IG) (γ := fun u ↦ b (γ u))
      (hφ.1.comp hr.1) (by rw [hr.2.1, map_one])
      (fun s u ↦ (congrArg b (hr.2.2.1 s u)).trans (map_mul b _ _)) t
    exact h.trans (congrArg (fun Z : 𝔤 ↦ lieGroupExp (I := IG) (t • Z)) hr.2.2.2)
  let D := symplecticCoverOfEquiv C e.toMulEquiv
  have hpD : IsCoveringMap (D.proj : E → symplecticGroup «ι» ℝ) :=
    hp.homeomorph_comp e.toHomeomorph
  have hγp (t : ℝ) : (D.proj (γ t : E) : SMat) =
      NormedSpace.exp (t • (c • symplecticMatrixRootVector p q -
        c⁻¹ • symplecticMatrixRootVector q p)) := by
    change (e (b (γ t)) : SMat) = _
    rw [hbase t, hde, normalizedRootGenerator_eq, map_sub]
    change NormedSpace.exp (t • ((d X : SMat) - (d Y : SMat))) = _
    rw [← he, ← hf]
  exact symplectic_root_lift_endpoint_of_rescaled_generators D hpD L hL hLp p q hpq Hm hHm
    hXm hYm c hc (fun t ↦ (γ t : E)) (continuous_subtype_val.comp hr.1.continuous)
    (by simp [hr.2.1]) hγp hπ

variable (hp : IsCoveringMap (C.proj : E → G))
  (e : G ≃ₜ* symplecticGroup «ι» ℝ)
  (d : (GroupLieAlgebra IG G) ≃ₗ⁅ℝ⁆ (LieAlgebra.Symplectic.sp «ι» ℝ))
  (hde : ∀ (X : GroupLieAlgebra IG G) (t : ℝ),
    (e (lieGroupExp (I := IG) (t • X)) : Matrix («ι» ⊕ «ι») («ι» ⊕ «ι») ℝ) =
    NormedSpace.exp (t • (d X : Matrix («ι» ⊕ «ι») («ι» ⊕ «ι») ℝ)))
  (L : Multiplicative («ι» → ℝ) →* E)
  (hL : Continuous (fun t : «ι» → ℝ ↦ L (Multiplicative.ofAdd t)))
  (hLp : (symplecticCoverOfEquiv C e.toMulEquiv).proj.comp L = symplecticCoordinateRotations)
  (a : LieSubalgebra ℝ (GroupLieAlgebra IG G))
  [a.IsCartanSubalgebra] [IsKilling ℝ (GroupLieAlgebra IG G)]
  [IsTriangularizable ℝ a (GroupLieAlgebra IG G)]
  (hd : ∀ H : (GroupLieAlgebra IG G), H ∈ a ↔ (d H : Matrix («ι» ⊕ «ι») («ι» ⊕ «ι») ℝ).IsDiag)
  (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
  (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : GroupLieAlgebra IG G) = -(H : GroupLieAlgebra IG G))
  (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ (GroupLieAlgebra IG G))
  (hφ : ∀ α, IsNormalizedRootHom (IG := IG) (IC := IK)
    a (C.proj.comp (C.preimage K).subtype) θ hθ hθi α (φ α))
  (γ : a.root → ℝ → C.preimage K)
  (hr : ∀ α, IsNormalizedRootRotation (IG := IG) (IK := IK)
    (C.proj.comp (C.preimage K).subtype) (φ α) (γ α))
  (hπ : ∀ α, (e (C.proj (γ α Real.pi : E)) : Matrix («ι» ⊕ «ι») («ι» ⊕ «ι») ℝ).IsDiag)
  (hne : ∃ α, (γ α Real.pi : E) ^ 2 ≠ 1)

include hp hde hL hLp hd hneg hφ hr hπ hne

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3600000 in
/-- In the presence of a noninvolutive endpoint, the coordinate half turns
are noninvolutive. Their pairwise quotients are involutions, and every
quotient of distinct coordinate half turns occurs as a root endpoint.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
theorem symplectic_prescribed_endpoint_shapes :
    let q := L.comp symplecticHalfTurnAngles
    let u (i : «ι») := q (Multiplicative.ofAdd (Pi.single i 1))
    let m (α : a.root) : E := γ α Real.pi
    (∀ i, u i = L (Multiplicative.ofAdd (Pi.single i Real.pi))) ∧
    (∀ i j, (u i * (u j)⁻¹) ^ 2 = 1) ∧
    (∀ α, (∃ i, m α = u i ∨ m α = (u i)⁻¹) ∨ ∃ i j, m α = u i * (u j)⁻¹) ∧
    (∀ i j, i ≠ j → ∃ α, m α = u i * (u j)⁻¹) ∧ ∀ i, (u i) ^ 2 ≠ 1 := by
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
        signedDiagonalCoordinate (fun i ↦ (d H : SMat) (.inl i) (.inl i)) p -
        signedDiagonalCoordinate (fun i ↦ (d H : SMat) (.inl i) (.inl i)) q) :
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
  refine ⟨hu, hshort, hshape, ?_, hlong⟩
  intro i j hij
  obtain ⟨α, hα⟩ := exists_symplectic_root_of_difference a d hd i j hij
  refine ⟨α, ?_⟩
  have h := hpos α (.inl i) (.inl j) (fun h ↦ hij (Sum.inl.inj h)) hα
  simpa only [Sum.elim_inl, id_eq, if_neg hij] using h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3800000 in
/-- The involutive endpoints of the prescribed symplectic root family
generate precisely the subgroup of lifted coordinate differences. The
presence of one endpoint with nontrivial square excludes all one-pair
endpoints from these generators.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
theorem symplectic_prescribed_involutive_endpoint_subgroup :
    let q := L.comp symplecticHalfTurnAngles
    Subgroup.closure (Set.range fun α : {α : a.root // (γ α Real.pi : E) ^ 2 = 1} ↦
      (γ α.val Real.pi : E)) =
    Subgroup.closure (Set.range fun ij : «ι» × «ι» ↦
      q (Multiplicative.ofAdd (Pi.single ij.1 1 - Pi.single ij.2 1))) := by
  let q := L.comp symplecticHalfTurnAngles
  let u (i : «ι») := q (Multiplicative.ofAdd (Pi.single i 1))
  let m (α : a.root) : E := γ α Real.pi
  obtain ⟨_, hshort, hshape, hdiff, hlong⟩ :=
    symplectic_prescribed_endpoint_shapes C K hp e d hde L hL hLp a hd θ hθ hθi hneg φ hφ γ hr hπ hne
  have hquot (i j : «ι») :
      q (Multiplicative.ofAdd (Pi.single i 1 - Pi.single j 1)) = u i * (u j)⁻¹ := by
    exact (map_div q (Multiplicative.ofAdd (Pi.single i 1))
      (Multiplicative.ofAdd (Pi.single j 1))).trans (div_eq_mul_inv _ _)
  change Subgroup.closure (Set.range fun α : {α : a.root // (m α) ^ 2 = 1} ↦ m α.val) =
    Subgroup.closure (Set.range fun ij : «ι» × «ι» ↦
      q (Multiplicative.ofAdd (Pi.single ij.1 1 - Pi.single ij.2 1)))
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨α, rfl⟩
    rcases hshape α.val with ⟨i, hi | hi⟩ | ⟨i, j, hij⟩
    · exact False.elim (hlong i ((congrArg (fun x : E ↦ x ^ 2) hi).symm.trans α.property))
    · have hh : (u i)⁻¹ ^ 2 = 1 :=
        (congrArg (fun x : E ↦ x ^ 2) hi).symm.trans α.property
      rw [inv_pow, inv_eq_one] at hh
      exact False.elim (hlong i hh)
    · exact Subgroup.subset_closure ⟨(i, j), (hquot i j).trans hij.symm⟩
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨⟨i, j⟩, rfl⟩
    by_cases hij : i = j
    · subst j
      change q (Multiplicative.ofAdd (Pi.single i 1 - Pi.single i 1)) ∈
        Subgroup.closure (Set.range fun α : {α : a.root // (m α) ^ 2 = 1} ↦ m α.val)
      rw [sub_self, show Multiplicative.ofAdd (0 : «ι» → ℤ) = 1 from rfl, map_one]
      exact Subgroup.one_mem _
    · obtain ⟨α, hh'⟩ := hdiff i j hij
      have hαsq : (m α) ^ 2 = 1 :=
        (congrArg (fun x : E ↦ x ^ 2) hh').trans (hshort i j)
      exact Subgroup.subset_closure ⟨⟨α, hαsq⟩, hh'.trans (hquot i j).symm⟩

end Normalized

end Langlands.RealCoveringGroups
