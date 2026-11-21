import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalExteriorBlockOccurrence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCoinductionExactness

/-! # Exterior pairings for orthogonal coordinate blocks -/

noncomputable section

open Matrix Module Representation
open scoped TensorProduct ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

set_option quotPrecheck false

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "Iₒ" => 𝓘(ℝ, ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)))
local notation "W[" k "]" => (⋀[ℂ]^k (J → ℂ))
local notation "V[" k "]" => (W[k] ⊗[ℂ] W[k])
local notation "E[" k "]" => typeAOrthogonalExteriorTensorRepresentation (J := J) k

private def blockProjection (A : Finset J) : Matrix J J ℂ :=
  diagonal fun i ↦ if i ∈ A then 1 else 0

private def blockBilin (A : Finset J) : (J → ℂ) →ₗ[ℂ] Dual ℂ (J → ℂ) :=
  (dotProductBilin ℂ ℂ).comp (blockProjection A).toLin'

private theorem blockBilin_invariant (A : Finset J) (g : K)
    (hg : g ∈ typeAOrthogonalBlockSubgroup A) (u v : J → ℂ) :
    let Q := g.val.val.map (algebraMap ℝ ℂ)
    blockBilin A (Q.toLin' u) (Q.toLin' v) = blockBilin A u v := by
  intro Q
  let P := blockProjection A
  have hQP : Q * P = P * Q := by
    ext i j
    change (Q * blockProjection A) i j = (blockProjection A * Q) i j
    rw [blockProjection, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
    · simp [hi, hj]
    · have h := (mem_typeAOrthogonalBlockSubgroup_iff A g).mp hg i j
        (fun he ↦ hj (he.mp hi))
      simp [hi, hj, Q, h]
    · have h := (mem_typeAOrthogonalBlockSubgroup_iff A g).mp hg i j
        (fun he ↦ hi (he.mpr hj))
      simp [hi, hj, Q, h]
    · simp [hi, hj]
  have hQ : Qᵀ * Q = 1 := by
    apply mul_eq_one_comm.mp
    let C : Matrix J J ℝ →+* Matrix J J ℂ := (algebraMap ℝ ℂ).mapMatrix
    have hm := (mem_typeAGeneralLinearOrthogonalSubgroup g.val).mp g.property
    have he := (Matrix.mem_orthogonalGroup_iff J ℝ).mp hm
    change C g.val.val * C (g.val.val)ᵀ = 1
    rw [← map_mul, he, map_one]
  change ((P *ᵥ (Q *ᵥ u)) ⬝ᵥ (Q *ᵥ v)) = (P *ᵥ u) ⬝ᵥ v
  rw [mulVec_mulVec, ← hQP, ← mulVec_mulVec, ← dotProduct_transpose_mulVec,
    mulVec_mulVec, hQ, one_mulVec]
  exact dotProduct_comm _ _

private def blockExteriorBilin (A : Finset J) (k : ℕ) : W[k] →ₗ[ℂ] Dual ℂ W[k] :=
  (exteriorPower.pairingDual ℂ (J → ℂ) k).comp (exteriorPower.map k (blockBilin A))

private theorem blockExteriorBilin_apply (A : Finset J) (k : ℕ) (u v : Fin k → J → ℂ) :
    blockExteriorBilin A k (exteriorPower.ιMulti ℂ k u) (exteriorPower.ιMulti ℂ k v) =
      (Matrix.of fun i j ↦ blockBilin A (u j) (v i)).det := by
  simp only [blockExteriorBilin, LinearMap.comp_apply, exteriorPower.map_apply_ιMulti,
    exteriorPower.pairingDual_ιMulti_ιMulti, Function.comp_apply]

/-- The determinant pairing on the exterior tensor square induced by the
bilinear form obtained by projection onto the coordinate block.

Blueprint: unitary_shimura.type_a_orthogonal_block_exterior_pairing
-/
def typeAExteriorBlockPairing (A : Finset J) (k : ℕ) : V[k] →ₗ[ℂ] ℂ :=
  TensorProduct.lift (blockExteriorBilin A k)

set_option backward.isDefEq.respectTransparency false in
/-- The exterior pairing is invariant under the actual orthogonal block subgroup.

Blueprint: unitary_shimura.type_a_orthogonal_block_exterior_pairing
-/
theorem typeAExteriorBlockPairing_invariant (A : Finset J) (k : ℕ)
    (g : K) (hg : g ∈ typeAOrthogonalBlockSubgroup A) (x : V[k]) :
    typeAExteriorBlockPairing A k (E[k] g x) = typeAExteriorBlockPairing A k x := by
  let Q := g.val.val.map (algebraMap ℝ ℂ)
  let T := exteriorPower.map k Q.toLin'
  let B := blockExteriorBilin A k
  have hB : (B.compl₂ T).comp T = B := by
    apply LinearMap.ext_on (exteriorPower.ιMulti_span ℂ k (J → ℂ))
    rintro _ ⟨u, rfl⟩
    apply LinearMap.ext_on (exteriorPower.ιMulti_span ℂ k (J → ℂ))
    rintro _ ⟨v, rfl⟩
    change B (T (exteriorPower.ιMulti ℂ k u)) (T (exteriorPower.ιMulti ℂ k v)) =
      B (exteriorPower.ιMulti ℂ k u) (exteriorPower.ιMulti ℂ k v)
    simp only [B, T, exteriorPower.map_apply_ιMulti, blockExteriorBilin_apply]
    congr 1
    ext i j
    exact blockBilin_invariant A g hg (u j) (v i)
  change typeAExteriorBlockPairing A k (TensorProduct.map T T x) =
    typeAExteriorBlockPairing A k x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul u v =>
    rw [TensorProduct.map_tmul]
    exact LinearMap.congr_fun (LinearMap.congr_fun hB u) v

/-- The pairing is one on the square of the paired exterior generator
when the first entries belong to the block and the second entries do not.

Blueprint: unitary_shimura.type_a_orthogonal_block_exterior_pairing
-/
theorem typeAExteriorBlockPairing_coordinatePairWedge {k : ℕ} (A : Finset J)
    (p : Fin k × Bool ↪ J) (c : Fin k → ℂ)
    (h₀ : ∀ i, p (i, false) ∈ A) (h₁ : ∀ i, p (i, true) ∉ A) :
    typeAExteriorBlockPairing A k
      (coordinatePairWedge p c ⊗ₜ[ℂ] coordinatePairWedge p c) = 1 := by
  let b := Pi.basisFun ℂ J
  let w (i : Fin k) := b (p (i, false)) + c i • b (p (i, true))
  change blockExteriorBilin A k (exteriorPower.ιMulti ℂ k w)
    (exteriorPower.ιMulti ℂ k w) = 1
  rw [blockExteriorBilin_apply, ← Matrix.det_one (n := Fin k)]
  congr 1
  have hp (i : Fin k) : (blockProjection A).toLin' (w i) = b (p (i, false)) := by
    ext t
    simp only [blockProjection, Matrix.toLin'_apply, Matrix.mulVec_diagonal, w, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, b, Pi.basisFun_apply, Pi.single_apply]
    by_cases hf : t = p (i, false)
    · subst t
      have hn : p (i, false) ≠ p (i, true) := fun h ↦ by simpa using p.injective h
      simp [h₀, hn]
    · by_cases ht : t = p (i, true)
      · subst t
        simp [hf, h₁]
      · simp [hf, ht]
  ext i j
  change ((blockProjection A).toLin' (w j)) ⬝ᵥ w i = (1 : Matrix (Fin k) (Fin k) ℂ) i j
  rw [hp]
  simp only [b, Pi.basisFun_apply, single_one_dotProduct, w, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Pi.single_apply, Matrix.one_apply]
  have hn : p (j, false) ≠ p (i, true) := fun h ↦ by simpa using p.injective h
  simp [hn, p.injective.eq_iff, eq_comm]

/-- The projected pairing is nonzero if the second entries of the
isotropic pairs belong to the block and the first entries do not.

Blueprint: unitary_shimura.type_a_orthogonal_block_exterior_pairing
-/
theorem typeAExteriorBlockPairing_coordinatePairWedge_ne_zero_of_second {k : ℕ} (A : Finset J)
    (p : Fin k × Bool ↪ J) (c : Fin k → ℂ) (hc : ∀ i, c i * c i = -1)
    (h₀ : ∀ i, p (i, false) ∉ A) (h₁ : ∀ i, p (i, true) ∈ A) :
    typeAExteriorBlockPairing A k
      (coordinatePairWedge p c ⊗ₜ[ℂ] coordinatePairWedge p c) ≠ 0 := by
  let p' : Fin k × Bool ↪ J :=
    ⟨fun z ↦ p (z.1, !z.2), by
      intro x y h
      obtain ⟨hxy, hb⟩ := Prod.mk.inj (p.injective h)
      exact Prod.ext hxy (by simpa using congrArg Bool.not hb)⟩
  let c' (i : Fin k) := -c i
  let a := ∏ i, c i
  have hw : coordinatePairWedge p c = a • coordinatePairWedge p' c' := by
    let b := Pi.basisFun ℂ J
    have he (i : Fin k) : b (p (i, false)) + c i • b (p (i, true)) =
        c i • (b (p' (i, false)) + c' i • b (p' (i, true))) := by
      change _ = c i • (b (p (i, true)) + (-c i) • b (p (i, false)))
      rw [smul_add, smul_smul, mul_neg, hc, neg_neg, one_smul, add_comm]
    change exteriorPower.ιMulti ℂ k (fun i ↦ b (p (i, false)) + c i • b (p (i, true))) =
      a • exteriorPower.ιMulti ℂ k (fun i ↦ b (p' (i, false)) + c' i • b (p' (i, true)))
    simp_rw [he]
    exact AlternatingMap.map_smul_univ _ _ _
  have ha : a ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ h ↦ by
    have he := hc i
    rw [h, zero_mul] at he
    exact (neg_ne_zero.mpr one_ne_zero) he.symm)
  rw [hw, TensorProduct.smul_tmul_smul, map_smul,
    typeAExteriorBlockPairing_coordinatePairWedge A p' c' h₁ h₀, smul_eq_mul, mul_one]
  exact mul_ne_zero ha ha

set_option backward.isDefEq.respectTransparency false in
/-- A nonzero block pairing on the exterior generator gives a nonzero
smooth compact-finite intertwiner from its orthogonal orbit span.

Blueprint: unitary_shimura.type_a_orthogonal_block_exterior_pairing
-/
theorem exists_typeAOrthogonalExteriorOrbit_smooth_intertwiner_of_pairing_ne_zero
    (j : J) (A : Finset J) (k : ℕ) (p : Fin k × Bool ↪ J) (c : Fin k → ℂ)
    (hpair : typeAExteriorBlockPairing A k
      (coordinatePairWedge p c ⊗ₜ[ℂ] coordinatePairWedge p c) ≠ 0) :
    let := typeAOrthogonalChartedSpace j
    let H := typeAOrthogonalBlockSubgroup A
    let w := coordinatePairWedge p c
    let P := typeAOrthogonalExteriorOrbit k (w ⊗ₜ[ℂ] w)
    let ρ := coind H.subtype (Representation.trivial ℂ H ℂ)
    ∃ f : P.toRepresentation.IntertwiningMap ρ, f ≠ 0 ∧
      ∀ y : P.toSubmodule,
        ContMDiff Iₒ 𝓘(ℝ, ℂ) ∞ (f y).val ∧ f y ∈ kFiniteVectors ρ := by
  intro atlas H w P ρ
  let := atlas
  let : AddCommGroup V[k] := Module.addCommMonoidToAddCommGroup ℂ
  let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) (M := V[k]) _
  let χ := Representation.trivial ℂ H ℂ
  let δ := typeAExteriorBlockPairing A k
  let a : IntertwiningMap (P.toRepresentation.comp H.subtype) χ :=
    ⟨δ.comp P.toSubmodule.subtype, fun h ↦ by
      apply LinearMap.ext
      intro y
      change δ (E[k] (h : K) y.val) = δ y.val
      exact typeAExteriorBlockPairing_invariant A k h h.property _⟩
  let e := coinducedIntertwiningEquiv (U := P.toSubmodule) H.subtype P.toRepresentation χ
  let f := e.symm a
  have hy : w ⊗ₜ[ℂ] w ∈ P.toSubmodule := Submodule.subset_span ⟨1, by simp⟩
  let y : P.toSubmodule := ⟨w ⊗ₜ[ℂ] w, hy⟩
  have ha : a ≠ 0 := by
    intro h
    have hz : a y = 0 := DFunLike.congr_fun h y
    exact hpair hz
  let : IsNoetherian ℂ V[k] := isNoetherian_of_isNoetherianRing_of_finite ℂ V[k]
  let : Module.Finite ℂ P.toSubmodule :=
    Module.Finite.of_injective P.toSubmodule.subtype Subtype.val_injective
  refine ⟨f, fun h ↦ ha (e.symm.injective (h.trans e.symm.map_zero.symm)), fun z ↦ ⟨?_, ?_⟩⟩
  · change ContMDiff Iₒ 𝓘(ℝ, ℂ) ∞ (fun g : K ↦ δ (E[k] g z.val))
    exact contMDiff_typeAOrthogonalExteriorTensor_linearMap j k δ z.val
  · exact ⟨f.range, ⟨z, rfl⟩, Module.Finite.range f.toLinearMap⟩

set_option backward.isDefEq.respectTransparency false in
/-- Splitting the pairs across the blocks gives a nonzero intertwiner
from the exterior orbit span to the smooth compact-finite Grassmannian functions.

Blueprint: unitary_shimura.type_a_orthogonal_block_exterior_pairing
-/
theorem exists_typeAOrthogonalExteriorOrbit_smooth_intertwiner_of_splitPairs
    (j : J) (A : Finset J) (k : ℕ) (p : Fin k × Bool ↪ J) (c : Fin k → ℂ)
    (h₀ : ∀ i, p (i, false) ∈ A) (h₁ : ∀ i, p (i, true) ∉ A) :
    let := typeAOrthogonalChartedSpace j
    let H := typeAOrthogonalBlockSubgroup A
    let w := coordinatePairWedge p c
    let P := typeAOrthogonalExteriorOrbit k (w ⊗ₜ[ℂ] w)
    let ρ := coind H.subtype (Representation.trivial ℂ H ℂ)
    ∃ f : P.toRepresentation.IntertwiningMap ρ, f ≠ 0 ∧
      ∀ y : P.toSubmodule,
        ContMDiff Iₒ 𝓘(ℝ, ℂ) ∞ (f y).val ∧ f y ∈ kFiniteVectors ρ := by
  exact exists_typeAOrthogonalExteriorOrbit_smooth_intertwiner_of_pairing_ne_zero j A k p c
    (fun h ↦ one_ne_zero ((typeAExteriorBlockPairing_coordinatePairWedge A p c h₀ h₁).symm.trans h))

end Langlands.RealCoveringGroups
