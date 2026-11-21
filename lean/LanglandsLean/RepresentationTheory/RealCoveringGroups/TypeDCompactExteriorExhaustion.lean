import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactIrreducibleRange
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalExteriorTensorLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactCayleyAtlas
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDTableFour
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDMiddleExteriorSpherical
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorIntertwining

/-!
# Compact equivalences for the exterior rows of Table 4

Home entry: `unitary_shimura.spherical_petite_compact_exhaustion`.
-/

noncomputable section

open Matrix Representation Module
open scoped TensorProduct ContDiff Manifold

set_option quotPrecheck false

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley Matrix.Norms.Operator

attribute [local instance] LieRing.ofAssociativeRing

variable {J : Type} {X Y : Type*} [Fintype J] [LinearOrder J]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

local notation "O" => (Matrix.specialOrthogonalGroup J ℝ : Type _)
local notation "N" => orthogonalProductSplitNormalizer (Function.Embedding.refl J)
set_option quotPrecheck false in
local notation "M" => (typeD_splitWeylAction (J := J)).ker
local notation "D" => (evenSignedPermutation (ι := J))
local notation "W[" r "]" => (⋀[ℂ]^r (J → ℂ))
local notation "π[" k "]" => compactExteriorPowerRepresentation (ι := J) k
local notation "firstProjection" => MonoidHom.comp (MonoidHom.fst O O) (Subgroup.subtype N)
local notation "secondProjection" => MonoidHom.comp (MonoidHom.snd O O) (Subgroup.subtype N)
local notation "source[" ρ "," σ "]" =>
  tprod (MonoidHom.comp ρ firstProjection) (MonoidHom.comp σ secondProjection)
local notation "triv" => Representation.trivial ℂ N ℂ
local notation "weyl" => MulEquiv.toMonoidHom (typeD_splitWeylEquiv (J := J))
local notation "subsetType[" k "]" =>
  MonoidHom.comp (signedSubsetRepresentation (ι := J) k) (MonoidHom.comp (Subgroup.subtype D) weyl)
local notation "middleType[" k "," h "," a "]" =>
  MonoidHom.comp (Subrepresentation.toRepresentation (evenSignedSubsetEigenspace (ι := J) k h a)) weyl

local notation "K" => (O × O)
local notation "Iₖ" => ModelWithCorners.prod
  𝓘(ℝ, ↥(LieAlgebra.Orthogonal.so J ℝ).toSubmodule)
  𝓘(ℝ, ↥(LieAlgebra.Orthogonal.so J ℝ).toSubmodule)
local notation "full[" ρ "," σ "]" =>
  Representation.tprod (MonoidHom.comp ρ (MonoidHom.fst O O)) (MonoidHom.comp σ (MonoidHom.snd O O))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 400000 in
/-- The equal-degree exterior alternatives are the actual compact types
in the exterior row of Table 4, including both middle Hodge choices.

Blueprint: unitary_shimura.spherical_petite_compact_exhaustion
-/
theorem typeD_compactEquiv_table_of_exteriorEmbeddings [Nonempty J]
    (ρ : Representation ℂ O X) (σ : Representation ℂ O Y)
    [Representation.IsIrreducible ρ] [Representation.IsIrreducible σ]
    (r s : ℕ) (hr : 2 * r ≤ Fintype.card J) (hs : 2 * s ≤ Fintype.card J)
    (i : IntertwiningMap ρ π[r]) (j : IntertwiningMap σ π[s])
    (hi : Function.Injective i) (hj : Function.Injective j)
    [Nontrivial (NormalizerMultiplicity M source[ρ,σ] triv)] :
    r = s ∧
      ((2 * r < Fintype.card J ∧
        Nonempty (Representation.Equiv full[ρ,σ]
          (orthogonalProductExteriorRepresentation (P := J) (Q := J) r r))) ∨
      ∃ (h : 2 * r = Fintype.card J) (a b : ℂ),
        a * a = (-1 : ℂ)^r ∧ b * b = (-1 : ℂ)^r ∧
        Nonempty (Representation.Equiv full[ρ,σ]
          (typeDCompactMiddleExterior (J := J) r h a b).toRepresentation)) := by
  classical
  let τN := source[ρ,σ]
  let : Finite ↥M := typeD_splitWeylKernel_finite
  let : Fintype ↥M := Fintype.ofFinite _
  let : Invertible (Fintype.card ↥M : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let e := normalizerSphericalMultiplicityEquivDualInvariants M τN
  obtain ⟨l, hl⟩ := exists_ne (0 : NormalizerMultiplicity M τN triv)
  have he : e l ≠ 0 := fun h ↦ hl (e.injective (h.trans (map_zero e).symm))
  obtain ⟨x, hx⟩ : ∃ x, e l x ≠ 0 := by
    by_contra! hz
    exact he (LinearMap.ext hz)
  have hx₀ : x.val ≠ 0 := by
    intro hz
    exact hx ((congrArg (e l) (Subtype.ext (by exact hz) : x = 0)).trans (map_zero (e l)))
  let E : IntertwiningMap τN (typeDExteriorTensorRepresentationOfDegrees r s) :=
    tensorIntertwiningMapComp firstProjection secondProjection i j
  have hEi : Function.Injective E :=
    tensorIntertwiningMapComp_injective firstProjection secondProjection i j hi hj
  have hE₀ : E x.val ≠ 0 := fun hz ↦ hx₀ (hEi (hz.trans (map_zero E).symm))
  have hfix : E x.val ∈ Representation.invariants
      ((typeDExteriorTensorRepresentationOfDegrees (J := J) r s).comp (M).subtype) := by
    rw [Representation.mem_invariants]
    intro g
    change typeDExteriorTensorRepresentationOfDegrees r s g.val (E x.val) = E x.val
    exact (E.isIntertwining _ _ g.val x.val).symm.trans (congrArg E (x.property g))
  have hrs := typeD_exteriorTensor_degrees_eq_of_nonzero_invariant r s hr hs (E x.val) hE₀ hfix
  refine ⟨hrs, ?_⟩
  clear hfix hE₀ hEi E hx₀ hx x he hl l e
  subst s
  let τ := full[ρ,σ]
  let : Nontrivial X := IsSimpleModule.nontrivial (MonoidAlgebra ℂ O) ρ.asModule
  let : Nontrivial Y := IsSimpleModule.nontrivial (MonoidAlgebra ℂ O) σ.asModule
  let Z : Empty → GroupLieAlgebra Iₖ K := Empty.elim
  have hZ : IsStandardOrthogonalGeneratorFamily (U := PEmpty) (V := PEmpty) Z :=
    fun a ↦ nomatch a
  by_cases h : 2 * r = Fintype.card J
  · have h' : r + r = Fintype.card J := by omega
    obtain ⟨a, _, ha, i', hi', hleft⟩ := exists_orthogonalHodgeEigenIntertwiningMap h' ρ i hi
    obtain ⟨b, _, hb, j', hj', hright⟩ := exists_orthogonalHodgeEigenIntertwiningMap h' σ j hj
    let E' : IntertwiningMap τ (orthogonalProductExteriorRepresentation (P := J) (Q := J) r r) :=
      tensorIntertwiningMapComp (MonoidHom.fst O O) (MonoidHom.snd O O) i' j'
    have hE' : Function.Injective E' :=
      tensorIntertwiningMapComp_injective (MonoidHom.fst O O) (MonoidHom.snd O O) i' j' hi' hj'
    let S := typeDCompactMiddleExterior (J := J) r h a b
    let : AddCommGroup ↥S.toSubmodule := Module.addCommMonoidToAddCommGroup ℂ
    have hL : (typeDExteriorTensorHodgeLeft (J := J) r).comp E'.toLinearMap = a • E'.toLinearMap := by
      apply TensorProduct.ext'
      intro x y
      change typeDExteriorTensorHodgeLeft r (E' (x ⊗ₜ[ℂ] y)) = a • E' (x ⊗ₜ[ℂ] y)
      have hxy : E' (x ⊗ₜ[ℂ] y) = i' x ⊗ₜ[ℂ] j' y :=
        tensorIntertwiningMapComp_tmul (MonoidHom.fst O O) (MonoidHom.snd O O) i' j' x y
      rw [hxy]
      simp only [typeDExteriorTensorHodgeLeft,
        TensorProduct.map_tmul, hleft, LinearMap.id_apply, TensorProduct.smul_tmul']
    have hR : (typeDExteriorTensorHodgeRight (J := J) r).comp E'.toLinearMap = b • E'.toLinearMap := by
      apply TensorProduct.ext'
      intro x y
      change typeDExteriorTensorHodgeRight r (E' (x ⊗ₜ[ℂ] y)) = b • E' (x ⊗ₜ[ℂ] y)
      have hxy : E' (x ⊗ₜ[ℂ] y) = i' x ⊗ₜ[ℂ] j' y :=
        tensorIntertwiningMapComp_tmul (MonoidHom.fst O O) (MonoidHom.snd O O) i' j' x y
      rw [hxy]
      simp only [typeDExteriorTensorHodgeRight,
        TensorProduct.map_tmul, hright, LinearMap.id_apply, TensorProduct.tmul_smul]
    have hmem (z : X ⊗[ℂ] Y) : E' z ∈ S.toSubmodule := by
      change E' z ∈ (typeDExteriorTensorHodgeLeft (J := J) r).eigenspace a ⊓
        (typeDExteriorTensorHodgeRight (J := J) r).eigenspace b
      exact ⟨Module.End.mem_eigenspace_iff.mpr (LinearMap.congr_fun hL z),
        Module.End.mem_eigenspace_iff.mpr (LinearMap.congr_fun hR z)⟩
    let z : IntertwiningMap τ S.toRepresentation :=
      ⟨E'.toLinearMap.codRestrict S.toSubmodule hmem, fun g ↦
        LinearMap.ext (fun v ↦ Subtype.ext (E'.isIntertwining _ _ g v))⟩
    have hz : Function.Injective z := fun _ _ he ↦ hE' (congrArg Subtype.val he)
    obtain ⟨hS, hI, _, _, _⟩ := typeD_middle_exterior_petite (J := J) (U := PEmpty)
      r h a b ha hb Z hZ
    let : Representation.IsIrreducible S.toRepresentation := hI
    have hz0 : z ≠ 0 := fun he ↦
      (LinearMap.ne_zero_of_injective hz) (by rw [he]; rfl)
    have hzs : Function.Surjective z := (Representation.IsIrreducible.surjective_or_eq_zero
      (ρ := S.toRepresentation) (σ := τ) z).resolve_right hz0
    exact Or.inr ⟨h, a, b, ha, hb, ⟨z.ofBijective ⟨hz, hzs⟩⟩⟩
  · have hlt : 2 * r < Fintype.card J := lt_of_le_of_ne hr h
    let T := orthogonalProductExteriorRepresentation (P := J) (Q := J) r r
    let E : IntertwiningMap τ T :=
      tensorIntertwiningMapComp (MonoidHom.fst O O) (MonoidHom.snd O O) i j
    have hEi : Function.Injective E :=
      tensorIntertwiningMapComp_injective (MonoidHom.fst O O) (MonoidHom.snd O O) i j hi hj
    have hTI : IsSimpleOrder (Subrepresentation
        (orthogonalProductExteriorRepresentation (P := J) (Q := J) r r)) :=
      (typeD_exterior_petite (J := J) (U := PEmpty) r hlt Z hZ).1
    let := hTI
    have hEs : Function.Surjective E :=
      compactIntertwining_surjective_of_injective τ T E hEi
    exact Or.inl ⟨hlt, ⟨E.ofBijective ⟨hEi, hEs⟩⟩⟩

end Langlands.RealCoveringGroups
