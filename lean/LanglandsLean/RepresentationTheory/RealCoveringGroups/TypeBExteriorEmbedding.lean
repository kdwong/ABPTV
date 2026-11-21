import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBExteriorTensorFixedSupport
import Mathlib.Order.Fin.Tuple

/-! # Exterior embeddings in the odd orthogonal product

Home node: unitary_shimura.type_b_exterior_tensor_multiplicity.
-/

noncomputable section

open Matrix Module Set

namespace Langlands.RealCoveringGroups

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "I" => (Unit ⊕ₗ J)
local notation "z" => (toLex (Sum.inl () : Unit ⊕ J) : I)
local notation "W[" X "," k "]" => (⋀[ℂ]^k (X → ℂ))
local notation "e[" X "," k "]" => Basis.exteriorPower k (Pi.basisFun ℂ X)

private def sharedOrderEmbedding : J ↪o I :=
  OrderEmbedding.ofStrictMono (toLex ∘ Sum.inr) Sum.Lex.inr_strictMono

omit [Fintype J] in
private theorem sharedOrderEmbedding_apply (j : J) :
    sharedOrderEmbedding j = toLex (Sum.inr j : Unit ⊕ J) := rfl

private def exteriorIndexEnumeration {k : ℕ} (additional : Bool) (S : powersetCard J k) :
    Fin (k + additional.toNat) ↪o I := by
  let f : Fin k ↪o I := (powersetCard.ofFinEmbEquiv.symm S).trans sharedOrderEmbedding
  cases additional
  · exact f
  · exact OrderEmbedding.ofStrictMono (Fin.cons z f) (Fin.strictMono_cons.mpr
      ⟨fun j ↦ Sum.Lex.inl_lt_inr _ _, f.strictMono⟩)

/-- The left exterior subset obtained from the shared coordinates, with the
additional coordinate inserted when `additional` is true.

Blueprint: unitary_shimura.type_b_exterior_tensor_multiplicity
-/
def typeBExteriorIndex {k : ℕ} (additional : Bool) (S : powersetCard J k) :
    powersetCard I (k + additional.toNat) :=
  powersetCard.ofFinEmbEquiv (exteriorIndexEnumeration additional S)

omit [Fintype J] in
private theorem mem_sharedEnumeration_range {k : ℕ} (S : powersetCard J k) (j : J) :
    toLex (Sum.inr j : Unit ⊕ J) ∈
      Set.range ((powersetCard.ofFinEmbEquiv.symm S).trans sharedOrderEmbedding) ↔ j ∈ S := by
  rw [← powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S j]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, sharedOrderEmbedding.injective hi⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, rfl⟩

omit [Fintype J] in
private theorem additional_not_mem_sharedEnumeration_range {k : ℕ} (S : powersetCard J k) :
    z ∉ Set.range ((powersetCard.ofFinEmbEquiv.symm S).trans sharedOrderEmbedding) := by
  rintro ⟨i, hi⟩
  have he : toLex (Sum.inr (powersetCard.ofFinEmbEquiv.symm S i) : Unit ⊕ J) = z := hi
  exact Sum.inr_ne_inl (toLex.injective he)

omit [Fintype J] in
/-- The membership of each shared coordinate is preserved by the left exterior index.

Blueprint: unitary_shimura.type_b_exterior_tensor_multiplicity
-/
theorem mem_typeBExteriorIndex_shared {k : ℕ} (additional : Bool)
    (S : powersetCard J k) (j : J) :
    toLex (Sum.inr j : Unit ⊕ J) ∈ typeBExteriorIndex additional S ↔ j ∈ S := by
  rw [typeBExteriorIndex, powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
  cases additional with
  | false => exact mem_sharedEnumeration_range S j
  | true =>
    change _ ∈ Set.range (Fin.cons z
      ((powersetCard.ofFinEmbEquiv.symm S).trans sharedOrderEmbedding)) ↔ _
    rw [Fin.range_cons, Set.mem_insert_iff,
      mem_sharedEnumeration_range S j]
    have hne : toLex (Sum.inr j : Unit ⊕ J) ≠ z := fun he ↦ Sum.inr_ne_inl (toLex.injective he)
    simp only [hne, false_or]

omit [Fintype J] in
/-- The additional coordinate belongs to the exterior index exactly when it is inserted.

Blueprint: unitary_shimura.type_b_exterior_tensor_multiplicity
-/
theorem mem_typeBExteriorIndex_additional {k : ℕ} (additional : Bool)
    (S : powersetCard J k) :
    z ∈ typeBExteriorIndex additional S ↔ additional = true := by
  rw [typeBExteriorIndex, powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
  cases additional with
  | false => simp only [Bool.false_eq_true, iff_false]; exact
      additional_not_mem_sharedEnumeration_range S
  | true =>
    change z ∈ Set.range (Fin.cons z
      ((powersetCard.ofFinEmbEquiv.symm S).trans sharedOrderEmbedding)) ↔ _
    rw [Fin.range_cons]
    simp

/-- The inclusion of the shared coordinate space, by extension by zero.

Blueprint: unitary_shimura.type_b_exterior_tensor_multiplicity
-/
def typeBSharedCoordinateInclusion : (J → ℂ) →ₗ[ℂ] (I → ℂ) :=
  LinearMap.pi (fun i ↦ (ofLex i : Unit ⊕ J).elim (fun _ ↦ 0) LinearMap.proj)

theorem typeBSharedCoordinateInclusion_basis (j : J) :
    typeBSharedCoordinateInclusion (Pi.basisFun ℂ J j) =
      Pi.basisFun ℂ I (toLex (Sum.inr j : Unit ⊕ J)) := by
  funext i
  refine Lex.rec (fun x ↦ ?_) i
  cases x with
  | inl u => simp [typeBSharedCoordinateInclusion, Pi.basisFun_apply]
  | inr j' => simp [typeBSharedCoordinateInclusion, Pi.basisFun_apply, Pi.single_apply]

/-- The embedding of the exterior power of the shared space into the left
exterior power, with or without the additional exterior factor.

Blueprint: unitary_shimura.type_b_exterior_tensor_multiplicity
-/
def typeBExteriorEmbedding (k : ℕ) (additional : Bool) :
    W[J,k] →ₗ[ℂ] W[I,k + additional.toNat] :=
  (e[J,k]).constr ℂ (fun S ↦ e[I,k + additional.toNat] (typeBExteriorIndex additional S))

theorem typeBExteriorEmbedding_basis (k : ℕ) (additional : Bool) (S : powersetCard J k) :
    typeBExteriorEmbedding k additional (e[J,k] S) =
      e[I,k + additional.toNat] (typeBExteriorIndex additional S) :=
  Basis.constr_basis _ _ _ S

private theorem exteriorPower_map_coe {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module ℂ U] [Module ℂ V] (k : ℕ) (A : U →ₗ[ℂ] V) (x : ⋀[ℂ]^k U) :
    ((exteriorPower.map k A x : ⋀[ℂ]^k V) : ExteriorAlgebra ℂ V) =
      ExteriorAlgebra.map A (x : ExteriorAlgebra ℂ U) := by
  have he : (⋀[ℂ]^k V).subtype.comp (exteriorPower.map k A) =
      (ExteriorAlgebra.map A).toLinearMap.comp (⋀[ℂ]^k U).subtype := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change (↑(exteriorPower.map k A (exteriorPower.ιMulti ℂ k v)) : ExteriorAlgebra ℂ V) =
      ExteriorAlgebra.map A (ExteriorAlgebra.ιMulti ℂ k v)
    rw [exteriorPower.map_apply_ιMulti, exteriorPower.ιMulti_apply_coe,
      ExteriorAlgebra.map_apply_ιMulti]
  exact LinearMap.congr_fun he x

private theorem typeBExteriorEmbedding_coe (k : ℕ) (additional : Bool) (x : W[J,k]) :
    ((typeBExteriorEmbedding k additional x : W[I,k + additional.toNat]) :
      ExteriorAlgebra ℂ (I → ℂ)) =
      (if additional then ExteriorAlgebra.ι ℂ (Pi.basisFun ℂ I z) else 1) *
        ExteriorAlgebra.map typeBSharedCoordinateInclusion (x : ExteriorAlgebra ℂ (J → ℂ)) := by
  let L := (LinearMap.mulLeft ℂ
      (if additional then ExteriorAlgebra.ι ℂ (Pi.basisFun ℂ I z) else 1)).comp
    ((ExteriorAlgebra.map typeBSharedCoordinateInclusion).toLinearMap.comp (W[J,k]).subtype)
  have he : (W[I,k + additional.toNat]).subtype.comp (typeBExteriorEmbedding k additional) = L := by
    apply (e[J,k]).ext
    intro S
    change (↑(typeBExteriorEmbedding k additional (e[J,k] S)) :
      ExteriorAlgebra ℂ (I → ℂ)) =
      (if additional then ExteriorAlgebra.ι ℂ (Pi.basisFun ℂ I z) else 1) *
        ExteriorAlgebra.map typeBSharedCoordinateInclusion (e[J,k] S : ExteriorAlgebra ℂ (J → ℂ))
    rw [typeBExteriorEmbedding_basis, exteriorPower.basis_apply, exteriorPower.basis_apply,
      exteriorPower.ιMulti_family, exteriorPower.ιMulti_family, exteriorPower.ιMulti_apply_coe,
      exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.map_apply_ιMulti]
    unfold typeBExteriorIndex
    rw [Equiv.symm_apply_apply]
    have hf : typeBSharedCoordinateInclusion ∘
        ((Pi.basisFun ℂ J) ∘ (powersetCard.ofFinEmbEquiv.symm S)) =
        (Pi.basisFun ℂ I) ∘ (sharedOrderEmbedding ∘ (powersetCard.ofFinEmbEquiv.symm S)) := by
      funext j
      exact typeBSharedCoordinateInclusion_basis _
    rw [hf]
    cases additional with
    | false => simp only [Bool.false_eq_true, if_false, one_mul]; rfl
    | true =>
      simp only [if_true]
      change ExteriorAlgebra.ιMulti ℂ (Nat.succ k)
        (Pi.basisFun ℂ I ∘ (exteriorIndexEnumeration true S)) = _
      rw [ExteriorAlgebra.ιMulti_succ_apply]
      rfl
  exact LinearMap.congr_fun he x

/-- If a linear endomorphism preserves both coordinate spaces, it acts on the
embedded exterior power through the shared block and, when present, the scalar on
the additional coordinate.

Blueprint: unitary_shimura.type_b_exterior_tensor_multiplicity
-/
theorem typeBExteriorEmbedding_intertwines (k : ℕ) (additional : Bool)
    (P : Module.End ℂ (I → ℂ)) (Q : Module.End ℂ (J → ℂ)) (a : ℂ)
    (hP : ∀ j, P (Pi.basisFun ℂ I (toLex (Sum.inr j : Unit ⊕ J))) =
      typeBSharedCoordinateInclusion (Q (Pi.basisFun ℂ J j)))
    (ha : P (Pi.basisFun ℂ I z) = a • Pi.basisFun ℂ I z) (x : W[J,k]) :
    exteriorPower.map (k + additional.toNat) P (typeBExteriorEmbedding k additional x) =
      (if additional then a else 1) • typeBExteriorEmbedding k additional (exteriorPower.map k Q x) := by
  have hPQ : P.comp typeBSharedCoordinateInclusion = typeBSharedCoordinateInclusion.comp Q := by
    apply (Pi.basisFun ℂ J).ext
    intro j
    change P (typeBSharedCoordinateInclusion (Pi.basisFun ℂ J j)) =
      typeBSharedCoordinateInclusion (Q (Pi.basisFun ℂ J j))
    rw [typeBSharedCoordinateInclusion_basis, hP]
  have hE : (ExteriorAlgebra.map P).comp (ExteriorAlgebra.map typeBSharedCoordinateInclusion) =
      (ExteriorAlgebra.map typeBSharedCoordinateInclusion).comp (ExteriorAlgebra.map Q) := by
    rw [ExteriorAlgebra.map_comp_map, ExteriorAlgebra.map_comp_map, hPQ]
  apply Subtype.ext
  change (↑(exteriorPower.map (k + additional.toNat) P (typeBExteriorEmbedding k additional x)) :
      ExteriorAlgebra ℂ (I → ℂ)) =
    (if additional then a else 1) •
      (typeBExteriorEmbedding k additional (exteriorPower.map k Q x) : ExteriorAlgebra ℂ (I → ℂ))
  rw [exteriorPower_map_coe, typeBExteriorEmbedding_coe, typeBExteriorEmbedding_coe,
    exteriorPower_map_coe, map_mul]
  have he := DFunLike.congr_fun hE (x : ExteriorAlgebra ℂ (J → ℂ))
  rw [show ExteriorAlgebra.map P (ExteriorAlgebra.map typeBSharedCoordinateInclusion ↑x) =
    ExteriorAlgebra.map typeBSharedCoordinateInclusion (ExteriorAlgebra.map Q ↑x) from he]
  cases additional with
  | false => simp
  | true =>
    simp only [if_true, ExteriorAlgebra.map_apply_ι, ha, map_smul, smul_mul_assoc]

end Langlands.RealCoveringGroups
