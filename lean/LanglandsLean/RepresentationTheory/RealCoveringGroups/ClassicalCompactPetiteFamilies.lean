import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactIrreducibleRange
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalExteriorTensorLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACayleyCompactExhaustion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBPetiteExteriorRows
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDTableFour
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductExteriorReduction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalTypeANormalizerProjection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExternalTensorTrivialFactor

/-!
# The complete spherical petite compact families in types A, B, and D

Home entry: `unitary_shimura.spherical_petite_compact_exhaustion`.
The families are specified by compact representations, including the
trivial representation and every middle Hodge constituent.
-/

noncomputable section

open Matrix Representation Module
open scoped TensorProduct ContDiff Manifold Matrix.Norms.Operator

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley

attribute [local instance] LieRing.ofAssociativeRing

local instance classicalPetiteRealModule (X : Type*) [AddCommGroup X] [Module ℂ X] :
    Module ℝ X := Module.restrictScalars ℝ ℂ X
local instance classicalPetiteScalarTower (X : Type*) [AddCommGroup X] [Module ℂ X] :
    IsScalarTower ℝ ℂ X := IsScalarTower.restrictScalars ℝ ℂ X
local instance classicalPetiteTensorAddGroup (X Y : Type*)
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] :
    AddCommGroup (X ⊗[ℂ] Y) := Module.addCommMonoidToAddCommGroup ℂ

variable {J : Type} [Fintype J] [LinearOrder J]

local notation "O[" T "]" => (Matrix.specialOrthogonalGroup T ℝ : Type _)

/-- The positive-degree compact types of Lemma 12.1, as orbit spans of
squares of isotropic exterior highest-weight vectors. -/
def IsTypeAExteriorSquareType {X : Type*} [AddCommGroup X] [Module ℂ X]
    (ρ : Representation ℂ O[J] X) : Prop :=
  ∃ (k : ℕ), 2 * (k + 1) ≤ Fintype.card J ∧
    ∃ (p : Fin (k + 1) × Bool ↪ J) (c : Fin (k + 1) → ℂ),
      (∀ i, c i * c i = -1) ∧
      Nonempty (Representation.Equiv ρ
        (compactExteriorTensorOrbitSpan (k + 1)
          (coordinatePairWedge p c ⊗ₜ[ℂ] coordinatePairWedge p c)).toRepresentation)

/-- Pulling back a compact equivalence preserves its intertwining relation. -/
def compactEquiv_comp {G H X Y : Type*} [Group G] [Group H]
    [AddCommMonoid X] [Module ℂ X] [AddCommMonoid Y] [Module ℂ Y]
    {ρ : Representation ℂ H X} {σ : Representation ℂ H Y}
    (e : Representation.Equiv ρ σ) (p : G →* H) :
    Representation.Equiv (ρ.comp p) (σ.comp p) :=
  Representation.Equiv.mk e.toLinearEquiv (fun g ↦ e.isIntertwining' (p g))

/-- An irreducible representation with trivial action is the trivial
one-dimensional representation. -/
theorem nonempty_compactEquiv_trivial_of_eq_one {G X : Type*} [Group G]
    [AddCommGroup X] [Module ℂ X] (ρ : Representation ℂ G X)
    [Representation.IsIrreducible ρ] (hρ : ρ = 1) :
    Nonempty (Representation.Equiv ρ (Representation.trivial ℂ G ℂ)) := by
  let : Nontrivial ρ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  obtain ⟨a, ha⟩ := exists_ne (0 : ρ.asModule)
  let x := ρ.asModuleEquiv a
  have hx : x ≠ 0 := fun h ↦ ha
    (ρ.asModuleEquiv.injective (h.trans (map_zero ρ.asModuleEquiv).symm))
  have hfix (g : G) (v : X) : ρ g v = v := by rw [hρ]; rfl
  let F : IntertwiningMap (Representation.trivial ℂ G ℂ) ρ :=
    ⟨(LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight x, fun g ↦
      LinearMap.ext (fun a ↦ (hfix g (a • x)).symm)⟩
  have hF : F ≠ 0 := by
    intro h
    have h₁ := congrArg (fun f : IntertwiningMap (Representation.trivial ℂ G ℂ) ρ ↦ f 1) h
    change (1 : ℂ) • x = 0 at h₁
    exact hx (by simpa only [one_smul] using h₁)
  have hFi : Function.Injective F := smul_left_injective ℂ hx
  have hFs : Function.Surjective F := compactIntertwining_surjective_of_injective
    (Representation.trivial ℂ G ℂ) ρ F hFi
  exact ⟨(F.ofBijective ⟨hFi, hFs⟩).symm⟩

/-- The zeroth exterior power is the trivial compact representation. -/
def compactExteriorPowerZeroEquiv :
    Representation.Equiv (compactExteriorPowerRepresentation (ι := J) 0)
      (Representation.trivial ℂ O[J] ℂ) := by
  refine Representation.Equiv.mk (exteriorPower.zeroEquiv ℂ (J → ℂ)) (fun g ↦ ?_)
  apply LinearMap.ext
  intro v
  change exteriorPower.zeroEquiv ℂ (J → ℂ)
      (exteriorPower.map 0 (((algebraMap ℝ ℂ).mapMatrix g.val).toLin') v) =
    exteriorPower.zeroEquiv ℂ (J → ℂ) v
  exact LinearMap.congr_fun
    (exteriorPower.zeroEquiv_naturality (((algebraMap ℝ ℂ).mapMatrix g.val).toLin')) v

section Families

variable {X : Type*} [AddCommGroup X] [Module ℂ X]

/-- The full family in Lemma 12.7 together with the trivial type. -/
def IsTypeDCompactTableType (ρ : Representation ℂ (O[J] × O[J]) X) : Prop :=
  Nonempty (Representation.Equiv ρ (Representation.trivial ℂ (O[J] × O[J]) ℂ)) ∨
    (∃ (k : ℕ), 2 * k < Fintype.card J ∧
      Nonempty (Representation.Equiv ρ
        (orthogonalProductExteriorRepresentation (P := J) (Q := J) k k))) ∨
    (∃ (k : ℕ) (h : 2 * k = Fintype.card J) (a b : ℂ),
      a * a = (-1 : ℂ)^k ∧ b * b = (-1 : ℂ)^k ∧
      Nonempty (Representation.Equiv ρ
        (typeDCompactMiddleExterior (J := J) k h a b).toRepresentation)) ∨
    ∃ (k : ℕ), 2 * (k + 1) ≤ Fintype.card J ∧
      ∃ (p : Fin (k + 1) × Bool ↪ J) (c : Fin (k + 1) → ℂ),
        (∀ i, c i * c i = -1) ∧
        (Nonempty (Representation.Equiv ρ
          ((compactExteriorTensorOrbitSpan (k + 1)
            (coordinatePairWedge p c ⊗ₜ[ℂ] coordinatePairWedge p c)).toRepresentation.comp
              (MonoidHom.fst O[J] O[J]))) ∨
         Nonempty (Representation.Equiv ρ
          ((compactExteriorTensorOrbitSpan (k + 1)
            (coordinatePairWedge p c ⊗ₜ[ℂ] coordinatePairWedge p c)).toRepresentation.comp
              (MonoidHom.snd O[J] O[J]))))

local notation "IL" => Unit ⊕ₗ J

/-- The full family in Lemma 12.9 together with the trivial type. -/
def IsTypeBCompactTableType (ρ : Representation ℂ (O[IL] × O[J]) X) : Prop :=
  Nonempty (Representation.Equiv ρ (Representation.trivial ℂ (O[IL] × O[J]) ℂ)) ∨
    (∃ (k : ℕ) (b : Bool), 2 * (k + b.toNat) ≤ Fintype.card J + 1 ∧
      2 * k ≤ Fintype.card J ∧
      ¬(k + b.toNat = (Fintype.card J + 1) / 2 ∧ k = Fintype.card J / 2) ∧
      Nonempty (Representation.Equiv ρ
        (orthogonalProductExteriorRepresentation (P := IL) (Q := J) (k + b.toNat) k))) ∨
    (∃ (k : ℕ) (b : Bool) (h : Fintype.card J = 2 * k + b.toNat) (a : ℂ),
      a * a = (-1 : ℂ)^(k + b.toNat) ∧
      Nonempty (Representation.Equiv ρ
        (typeBCompactMiddleExterior (J := J) k b h a).toRepresentation)) ∨
    ∃ (k : ℕ), 2 * (k + 1) ≤ Fintype.card J ∧
      ∃ (p : Fin (k + 1) × Bool ↪ J) (c : Fin (k + 1) → ℂ),
        (∀ i, c i * c i = -1) ∧
        Nonempty (Representation.Equiv ρ
          ((compactExteriorTensorOrbitSpan (k + 1)
            (coordinatePairWedge p c ⊗ₜ[ℂ] coordinatePairWedge p c)).toRepresentation.comp
              (MonoidHom.snd O[IL] O[J])))

end Families


section OneFactor

variable {T U β X : Type*} [Nonempty J]
  [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U]
  [Fintype β] [DecidableEq β]
  [AddCommGroup X] [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]

local notation "SO[" V "]" => (Matrix.specialOrthogonalGroup V ℝ : Type _)
local notation "S₂" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "I₂" => 𝓘(ℝ, ↥S₂)
set_option quotPrecheck false in
local notation "shared[" s "]" =>
  (⟨fun j ↦ s (.inl j), fun _ _ h ↦ Sum.inl.inj (Equiv.injective s h)⟩ : J ↪ T)
local notation "A" => specialLinearDiagonalCartan J
local notation "K" => specialLinearOrthogonalSubgroup J
local notation "Nₐ" => (K ⊓ Subgroup.normalizer (A : Set (Matrix.SpecialLinearGroup J ℝ)))
set_option quotPrecheck false in
local notation "Mₐ" => (A).subgroupOf Nₐ
set_option quotPrecheck false in
local notation "Wₐ" => ↥Nₐ ⧸ Mₐ
set_option quotPrecheck false in
local notation "permutation" => (typeACompactWeylEquiv (ι := J)).toMonoidHom
set_option quotPrecheck false in
local notation "deleteType[" k "]" => (twoRowDeletionKernel (ι := J) k).toRepresentation


set_option maxHeartbeats 1800000 in
theorem typeACompact_exhaustion_of_trivial_positive
    {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    (s : J ⊕ U ≃ T) (hX : Module.Finite ℂ X)
    (ρ : Representation ℂ SO[J] X) [Representation.IsIrreducible ρ]
    (σ : Representation ℂ SO[T] Y) [Representation.IsIrreducible σ] (hσ : σ = 1)
    (hs : IsSmoothFiniteRepresentation (I := I₂) hX ρ)
    (f : Fin 2 ⊕ β ≃ J)
    (hl : ∀ z, (imaginaryFiniteRepresentationDifferential hX ρ hs
      (rootCompactGenerator (I := I₂) (typeACompactPlaneRotation f)
        (typeACompactPlaneRotation_zero f))).HasEigenvalue z → ‖z‖ ≤ 2) :
    let N := orthogonalProductSplitNormalizer (shared[s])
    let M := (orthogonalProductSplitWeylAction (shared[s])).ker
    let r := Representation.tprod (σ.comp ((MonoidHom.fst SO[T] SO[J]).comp N.subtype))
      (ρ.comp ((MonoidHom.snd SO[T] SO[J]).comp N.subtype))
    let m := normalizerMultiplicityRepresentation M r (Representation.trivial ℂ N ℂ)
    Nontrivial (NormalizerMultiplicity M r (Representation.trivial ℂ N ℂ)) →
    Nonempty (Representation.Equiv ρ (Representation.trivial ℂ SO[J] ℂ)) ∨
      IsTypeAExteriorSquareType ρ := by
  intro N M r m hn
  let := hn
  let rₐ := ρ.comp (typeACompactNormalizerToOrthogonal (ι := J))
  let R := normalizerMultiplicityRepresentation Mₐ rₐ (Representation.trivial ℂ ↥Nₐ ℂ)
  let q := orthogonalProductTypeAQuotientProjection s
  obtain ⟨F⟩ := exists_orthogonalProductSphericalMultiplicityEquiv_typeA_of_trivial_positive s σ hσ ρ
  let E : Representation.Equiv (R.comp q) m := F
  let : Nontrivial (NormalizerMultiplicity Mₐ rₐ (Representation.trivial ℂ ↥Nₐ ℂ)) :=
    E.toLinearEquiv.toEquiv.nontrivial
  exact typeAOrthogonalCompact_exhaustion_of_reference_bound f hX ρ hs hl

set_option maxHeartbeats 1800000 in
theorem typeACompact_exhaustion_of_trivial_negative
    {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    (hX : Module.Finite ℂ X)
    (ρ : Representation ℂ SO[J] X) [Representation.IsIrreducible ρ]
    (σ : Representation ℂ SO[J] Y) [Representation.IsIrreducible σ] (hσ : σ = 1)
    (hs : IsSmoothFiniteRepresentation (I := I₂) hX ρ)
    (a : Fin 2 ⊕ β ≃ J)
    (hl : ∀ z, (imaginaryFiniteRepresentationDifferential hX ρ hs
      (rootCompactGenerator (I := I₂) (typeACompactPlaneRotation a)
        (typeACompactPlaneRotation_zero a))).HasEigenvalue z → ‖z‖ ≤ 2) :
    let e := Function.Embedding.refl J
    let N := orthogonalProductSplitNormalizer e
    let M := (orthogonalProductSplitWeylAction e).ker
    let r := Representation.tprod (ρ.comp ((MonoidHom.fst SO[J] SO[J]).comp N.subtype))
      (σ.comp ((MonoidHom.snd SO[J] SO[J]).comp N.subtype))
    let m := normalizerMultiplicityRepresentation M r (Representation.trivial ℂ N ℂ)
    Nontrivial (NormalizerMultiplicity M r (Representation.trivial ℂ N ℂ)) →
    Nonempty (Representation.Equiv ρ (Representation.trivial ℂ SO[J] ℂ)) ∨
      IsTypeAExteriorSquareType ρ := by
  intro e N M r m hn
  let := hn
  let rₐ := ρ.comp (typeACompactNormalizerToOrthogonal (ι := J))
  let R := normalizerMultiplicityRepresentation Mₐ rₐ (Representation.trivial ℂ ↥Nₐ ℂ)
  let s := Equiv.sumEmpty J (PEmpty : Type)
  let q := orthogonalProductTypeAQuotientProjection s
  obtain ⟨F⟩ := exists_typeD_sphericalMultiplicityEquiv_typeA_of_trivial_negative.{_, _, _, 0} ρ σ hσ
  let E : Representation.Equiv (R.comp q) m := F
  let : Nontrivial (NormalizerMultiplicity Mₐ rₐ (Representation.trivial ℂ ↥Nₐ ℂ)) :=
    E.toLinearEquiv.toEquiv.nontrivial
  exact typeAOrthogonalCompact_exhaustion_of_reference_bound a hX ρ hs hl

end OneFactor

end Langlands.RealCoveringGroups
