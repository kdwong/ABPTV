import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompactIrreducibleRange
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactCayleyAtlas
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBPetiteExteriorRows
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBSphericalExteriorReduction

/-! # Spherical multiplicities of exterior factor types in the odd orthogonal product -/

noncomputable section

open Matrix Module Representation
open scoped TensorProduct ContDiff Manifold

set_option quotPrecheck false

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley Matrix.Norms.Operator

attribute [local instance] LieRing.ofAssociativeRing

variable {J : Type} {X Y : Type*} [Fintype J] [LinearOrder J]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

local notation "I" => (Unit ⊕ₗ J)
local notation "IL" => (Unit ⊕ₗ J)
local notation "O[" L "]" => (Matrix.specialOrthogonalGroup L ℝ : Type _)
local notation "W[" L "," r "]" => (⋀[ℂ]^r (L → ℂ))
local notation "π[" L "," r "]" => compactExteriorPowerRepresentation (ι := L) r
set_option quotPrecheck false in
local notation "embedding" => (⟨Sum.inr, Sum.inr_injective⟩ : J ↪ I)
local notation "N" => orthogonalProductSplitNormalizer embedding
set_option quotPrecheck false in
local notation "M" => (orthogonalProductSplitWeylAction embedding).ker
local notation "firstProjection" => MonoidHom.comp (MonoidHom.fst O[I] O[J]) (Subgroup.subtype N)
local notation "secondProjection" => MonoidHom.comp (MonoidHom.snd O[I] O[J]) (Subgroup.subtype N)
local notation "source[" ρ "," σ "]" =>
  tprod (MonoidHom.comp ρ firstProjection) (MonoidHom.comp σ secondProjection)
local notation "triv" => Representation.trivial ℂ N ℂ

local notation "K" => (O[I] × O[J])
local notation "Iₖ" => ModelWithCorners.prod
  𝓘(ℝ, ↥(LieAlgebra.Orthogonal.so IL ℝ).toSubmodule)
  𝓘(ℝ, ↥(LieAlgebra.Orthogonal.so J ℝ).toSubmodule)
local notation "full[" ρ "," σ "]" =>
  Representation.tprod (MonoidHom.comp ρ (MonoidHom.fst O[I] O[J]))
    (MonoidHom.comp σ (MonoidHom.snd O[I] O[J]))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 400000 in
private theorem exists_typeBCompact_middleEigenIntertwiner
    (ρ : Representation ℂ O[I] X) (σ : Representation ℂ O[J] Y)
    [Representation.IsIrreducible ρ] [Representation.IsIrreducible σ]
    (k : ℕ) (b : Bool) (h : Fintype.card J = 2 * k + b.toNat)
    (i : IntertwiningMap ρ π[I,k + b.toNat]) (j : IntertwiningMap σ π[J,k])
    (hi : Function.Injective i) (hj : Function.Injective j) :
    ∃ (a : ℂ), a * a = (-1 : ℂ) ^ (k + b.toNat) ∧
      ∃ f : IntertwiningMap full[ρ,σ]
          (typeBCompactMiddleExterior (J := J) k b h a).toRepresentation,
        Function.Injective f := by
  suffices H : ∃ (a : ℂ), a * a = (-1 : ℂ) ^ (k + b.toNat) ∧
      ∃ (i' : IntertwiningMap ρ π[I,k + b.toNat]) (j' : IntertwiningMap σ π[J,k]),
        Function.Injective i' ∧ Function.Injective j' ∧
        ∀ x y, typeBExteriorHodge (J := J) k b (i' x ⊗ₜ[ℂ] j' y) = a • (i' x ⊗ₜ[ℂ] j' y) by
    obtain ⟨a, ha, i', j', hi', hj', hH⟩ := H
    let S := typeBCompactMiddleExterior (J := J) k b h a
    let E : IntertwiningMap full[ρ,σ] (orthogonalProductExteriorRepresentation (P := IL) (Q := J) (k + b.toNat) k) :=
      tensorIntertwiningMapComp (MonoidHom.fst O[I] O[J]) (MonoidHom.snd O[I] O[J]) i' j'
    have hE : Function.Injective E :=
      tensorIntertwiningMapComp_injective (MonoidHom.fst O[I] O[J]) (MonoidHom.snd O[I] O[J]) i' j' hi' hj'
    have hcomp : (typeBExteriorHodge (J := J) k b).comp E.toLinearMap = a • E.toLinearMap := by
      apply TensorProduct.ext'
      intro x y
      change typeBExteriorHodge (J := J) k b (E (x ⊗ₜ[ℂ] y)) = a • E (x ⊗ₜ[ℂ] y)
      have hxy : E (x ⊗ₜ[ℂ] y) = i' x ⊗ₜ[ℂ] j' y :=
        tensorIntertwiningMapComp_tmul (MonoidHom.fst O[I] O[J]) (MonoidHom.snd O[I] O[J]) i' j' x y
      rw [hxy]
      exact hH x y
    have hmem (v : X ⊗[ℂ] Y) : E v ∈ S.toSubmodule :=
      Module.End.mem_eigenspace_iff.mpr (LinearMap.congr_fun hcomp v)
    let f : IntertwiningMap full[ρ,σ] S.toRepresentation :=
      ⟨E.toLinearMap.codRestrict S.toSubmodule hmem, fun g ↦
        LinearMap.ext (fun v ↦ Subtype.ext (E.isIntertwining _ _ g v))⟩
    exact ⟨a, ha, f, fun _ _ he ↦ hE (congrArg Subtype.val he)⟩
  cases b with
  | false =>
    have hd : k + k = Fintype.card J := by simpa [two_mul] using h.symm
    obtain ⟨a, _, ha, j', hj', hR⟩ := exists_orthogonalHodgeEigenIntertwiningMap hd σ j hj
    refine ⟨a, ha, i, j', hi, hj', fun x y ↦ ?_⟩
    simp only [typeBExteriorHodge, TensorProduct.map_tmul, LinearMap.id_apply,
      hR, TensorProduct.tmul_smul]
  | true =>
    have hd : k + 1 + (k + 1) = Fintype.card IL := by
      change _ = Fintype.card (Unit ⊕ J)
      simp only [Fintype.card_sum, Fintype.card_unit]
      simp only [Bool.toNat_true] at h
      omega
    obtain ⟨a, _, ha, i', hi', hL⟩ := exists_orthogonalHodgeEigenIntertwiningMap (ι := IL) hd ρ i hi
    refine ⟨a, ha, i', j, hi', hj, fun x y ↦ ?_⟩
    simp only [typeBExteriorHodge, TensorProduct.map_tmul, LinearMap.id_apply,
      TensorProduct.smul_tmul']
    exact congrArg (fun z : W[IL,k + 1] ↦ z ⊗ₜ[ℂ] j y) (hL x)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 400000 in
/-- The spherical exterior alternatives are the actual compact exterior
rows in Lemma 12.9, including the middle Hodge eigenspaces.

Blueprint: unitary_shimura.spherical_petite_compact_exhaustion
-/
theorem typeB_compactEquiv_table_of_exteriorEmbeddings [Nonempty J]
    (ρ : Representation ℂ O[I] X) (σ : Representation ℂ O[J] Y)
    [Representation.IsIrreducible ρ] [Representation.IsIrreducible σ]
    (r k : ℕ) (hr : 2 * r ≤ Fintype.card J + 1) (hk : 2 * k ≤ Fintype.card J)
    (i : IntertwiningMap ρ π[I,r]) (j : IntertwiningMap σ π[J,k])
    (hi : Function.Injective i) (hj : Function.Injective j)
    [hSpherical : Nontrivial (NormalizerMultiplicity M source[ρ,σ] triv)] :
    ∃ b : Bool, r = k + b.toNat ∧
      ((¬(k + b.toNat = (Fintype.card J + 1) / 2 ∧ k = Fintype.card J / 2) ∧
        Nonempty (Representation.Equiv full[ρ,σ]
          (orthogonalProductExteriorRepresentation (P := IL) (Q := J) (k + b.toNat) k))) ∨
       ∃ (h : Fintype.card J = 2 * k + b.toNat) (a : ℂ),
         a * a = (-1 : ℂ)^(k + b.toNat) ∧
         Nonempty (Representation.Equiv full[ρ,σ]
           (typeBCompactMiddleExterior (J := J) k b h a).toRepresentation)) := by
  classical
  have hmult := @typeB_sphericalMultiplicity_classEquiv_of_exteriorEmbeddings
    J X Y _ _ _ _ _ _ _ ρ σ _ _ r k hr hk i j hi hj hSpherical
  obtain ⟨b, hb⟩ : ∃ b : Bool, r = k + b.toNat := by
    rcases hmult.2 with ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  refine ⟨b, hb, ?_⟩
  subst r
  let : Nontrivial X := IsSimpleModule.nontrivial (MonoidAlgebra ℂ O[I]) ρ.asModule
  let : Nontrivial Y := IsSimpleModule.nontrivial (MonoidAlgebra ℂ O[J]) σ.asModule
  let Z : Empty → GroupLieAlgebra Iₖ K := Empty.elim
  have hZ : IsStandardOrthogonalGeneratorFamily (U := PEmpty) (V := PEmpty) Z :=
    fun a ↦ nomatch a
  let l := if b then Fintype.card J - k else k
  have hl : if b then k + l = Fintype.card J else l = k := by
    cases b <;> simp [l] <;> omega
  by_cases hm : k + b.toNat = (Fintype.card J + 1) / 2 ∧ k = Fintype.card J / 2
  · have h : Fintype.card J = 2 * k + b.toNat := by omega
    obtain ⟨a, ha, f, hf⟩ := exists_typeBCompact_middleEigenIntertwiner ρ σ k b h i j hi hj
    obtain ⟨hS, hI, _, _, _⟩ := typeB_middle_exterior_petite (J := J) (U := PEmpty) (V := PEmpty) k l b h a ha hl Z hZ
    let : IsSimpleOrder (Subrepresentation
        (typeBCompactMiddleExterior (J := J) k b h a).toRepresentation) := hI
    have hfs : Function.Surjective f := compactIntertwining_surjective_of_injective
      full[ρ,σ] (typeBCompactMiddleExterior (J := J) k b h a).toRepresentation f hf
    exact Or.inr ⟨h, a, ha, ⟨f.ofBijective ⟨hf, hfs⟩⟩⟩
  · let T := orthogonalProductExteriorRepresentation (P := IL) (Q := J) (k + b.toNat) k
    let E : IntertwiningMap full[ρ,σ] T :=
      tensorIntertwiningMapComp (MonoidHom.fst O[I] O[J]) (MonoidHom.snd O[I] O[J]) i j
    have hEi : Function.Injective E :=
      tensorIntertwiningMapComp_injective (MonoidHom.fst O[I] O[J])
        (MonoidHom.snd O[I] O[J]) i j hi hj
    let : IsSimpleOrder (Subrepresentation T) :=
      (typeB_exterior_petite (J := J) (U := PEmpty) (V := PEmpty) k l b hr hk hm hl Z hZ).1
    have hEs : Function.Surjective E :=
      compactIntertwining_surjective_of_injective full[ρ,σ] T E hEi
    exact Or.inl ⟨hm, ⟨E.ofBijective ⟨hEi, hEs⟩⟩⟩

end Langlands.RealCoveringGroups
