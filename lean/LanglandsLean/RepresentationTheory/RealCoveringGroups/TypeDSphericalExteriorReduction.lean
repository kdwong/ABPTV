import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDMiddleExteriorSpherical
import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.ExteriorTensorIntertwining

/-! # Spherical multiplicities of exterior factor types in the equal orthogonal product -/

noncomputable section

open Matrix Representation Module
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

variable {J X Y : Type*} [Fintype J] [LinearOrder J]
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

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
/-- An irreducible exterior type in each compact factor of the equal
orthogonal product has an irreducible spherical multiplicity whenever
it has a nonzero multiplicity. The two exterior degrees agree.
In nonmiddle degree the multiplicity is the signed subset class.
In middle degree it is a complement eigenspace of that representation.

Blueprint: unitary_shimura.type_d_middle_exterior_tensor
-/
theorem typeD_sphericalMultiplicity_classEquiv_of_exteriorEmbeddings [Nonempty J]
    (ρ : Representation ℂ O X) (σ : Representation ℂ O Y)
    [Representation.IsIrreducible ρ] [Representation.IsIrreducible σ]
    (r s : ℕ) (hr : 2 * r ≤ Fintype.card J) (hs : 2 * s ≤ Fintype.card J)
    (i : IntertwiningMap ρ π[r]) (j : IntertwiningMap σ π[s])
    (hi : Function.Injective i) (hj : Function.Injective j)
    [Nontrivial (NormalizerMultiplicity M source[ρ,σ] triv)] :
    let m := normalizerMultiplicityRepresentation M source[ρ,σ] triv
    r = s ∧ Representation.IsIrreducible m ∧
      ((2 * r ≠ Fintype.card J ∧ Nonempty (Representation.Equiv m subsetType[r])) ∨
      ∃ (h : 2 * r = Fintype.card J) (a b : ℂ),
        a * a = (-1 : ℂ)^r ∧ b * b = (-1 : ℂ)^r ∧
        Nonempty (Representation.Equiv m middleType[r,h,a*b])) := by
  classical
  intro m
  let τ := source[ρ,σ]
  let : Finite ↥M := typeD_splitWeylKernel_finite
  let : Fintype ↥M := Fintype.ofFinite _
  let : Invertible (Fintype.card ↥M : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let e := normalizerSphericalMultiplicityEquivDualInvariants M τ
  obtain ⟨l, hl⟩ := exists_ne (0 : NormalizerMultiplicity M τ triv)
  have he : e l ≠ 0 := fun h ↦ hl (e.injective (h.trans (map_zero e).symm))
  obtain ⟨x, hx⟩ : ∃ x, e l x ≠ 0 := by
    by_contra! hz
    exact he (LinearMap.ext hz)
  have hx₀ : x.val ≠ 0 := by
    intro hz
    exact hx ((congrArg (e l) (Subtype.ext (by exact hz) : x = 0)).trans (map_zero (e l)))
  let E : IntertwiningMap τ (typeDExteriorTensorRepresentationOfDegrees r s) :=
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
  by_cases h : 2 * r = Fintype.card J
  · have h' : r + r = Fintype.card J := by omega
    obtain ⟨a, _, ha, i', hi', hleft⟩ := exists_orthogonalHodgeEigenIntertwiningMap h' ρ i hi
    obtain ⟨b, _, hb, j', hj', hright⟩ := exists_orthogonalHodgeEigenIntertwiningMap h' σ j hj
    let E' : IntertwiningMap τ (typeDExteriorTensorRepresentation r) :=
      tensorIntertwiningMapComp firstProjection secondProjection i' j'
    have hE' : Function.Injective E' :=
      tensorIntertwiningMapComp_injective firstProjection secondProjection i' j' hi' hj'
    let S := typeDMiddleHodgeSubrepresentation (J := J) r h a b
    let : AddCommGroup ↥S.toSubmodule := Module.addCommMonoidToAddCommGroup ℂ
    have hL : (typeDExteriorTensorHodgeLeft (J := J) r).comp E'.toLinearMap = a • E'.toLinearMap := by
      apply TensorProduct.ext'
      intro x y
      change typeDExteriorTensorHodgeLeft r (E' (x ⊗ₜ[ℂ] y)) = a • E' (x ⊗ₜ[ℂ] y)
      have hxy : E' (x ⊗ₜ[ℂ] y) = i' x ⊗ₜ[ℂ] j' y :=
        tensorIntertwiningMapComp_tmul firstProjection secondProjection i' j' x y
      rw [hxy]
      simp only [typeDExteriorTensorHodgeLeft,
        TensorProduct.map_tmul, hleft, LinearMap.id_apply, TensorProduct.smul_tmul']
    have hR : (typeDExteriorTensorHodgeRight (J := J) r).comp E'.toLinearMap = b • E'.toLinearMap := by
      apply TensorProduct.ext'
      intro x y
      change typeDExteriorTensorHodgeRight r (E' (x ⊗ₜ[ℂ] y)) = b • E' (x ⊗ₜ[ℂ] y)
      have hxy : E' (x ⊗ₜ[ℂ] y) = i' x ⊗ₜ[ℂ] j' y :=
        tensorIntertwiningMapComp_tmul firstProjection secondProjection i' j' x y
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
    have hs' := (irreducible_iff_isSimpleModule_asModule _).mp
      (typeDMiddleHodgeSpherical_irreducible (J := J) r h a b ha hb)
    obtain ⟨hm, ⟨F⟩⟩ := exists_normalizerSphericalMultiplicity_equiv_of_injective_intertwiner
      M τ S.toRepresentation hs' z hz
    exact ⟨(irreducible_iff_isSimpleModule_asModule m).mpr hm,
      Or.inr ⟨h, a, b, ha, hb, ⟨F.symm.trans (typeDMiddleHodgeSphericalEquiv r h a b ha hb)⟩⟩⟩
  · let E : IntertwiningMap τ (typeDExteriorTensorRepresentation r) :=
      tensorIntertwiningMapComp firstProjection secondProjection i j
    let : AddCommGroup (W[r] ⊗[ℂ] W[r]) := Module.addCommMonoidToAddCommGroup ℂ
    have hEi : Function.Injective E :=
      tensorIntertwiningMapComp_injective firstProjection secondProjection i j hi hj
    have hs' := (irreducible_iff_isSimpleModule_asModule _).mp
      (typeDExteriorTensorSpherical_irreducible (J := J) r (by omega) h)
    obtain ⟨hm, ⟨F⟩⟩ := exists_normalizerSphericalMultiplicity_equiv_of_injective_intertwiner
      M τ (typeDExteriorTensorRepresentation r) hs' E hEi
    exact ⟨(irreducible_iff_isSimpleModule_asModule m).mpr hm,
      Or.inl ⟨h, ⟨F.symm.trans (typeDExteriorTensorSphericalEquiv r h)⟩⟩⟩

end Langlands.RealCoveringGroups
