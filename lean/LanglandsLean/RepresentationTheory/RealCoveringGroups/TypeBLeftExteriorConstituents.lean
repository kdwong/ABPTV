import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDTableFour
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerTensorIrreducibility
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerCorrespondence

/-! Identification of the irreducible ordinary exterior constituents
in the left compact factor of type B. -/

noncomputable section

open Matrix Module Representation
open scoped ContDiff Manifold Matrix.Norms.Operator MonoidAlgebra TensorProduct

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing

variable {J : Type} [Fintype J] [LinearOrder J] [Nonempty J]

local notation "O" => (Matrix.specialOrthogonalGroup J ℝ : Type)
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₒ" => 𝓘(ℝ, ↥S)
local notation "Iₚ" => ModelWithCorners.prod Iₒ Iₒ
local notation "E[" k "]" => (⋀[ℂ]^k (J → ℂ))
local notation "P[" k "]" => compactExteriorPowerRepresentation (ι := J) k
local notation "H[" k "," hk "," a "]" => compactMiddleExteriorEigenspace (J := J) k hk a
local notation "p" => MonoidHom.fst O O
local notation "q" => MonoidHom.snd O O

local instance typeBLeftHodgeAddCommGroup (k : ℕ) (hk : 2 * k = Fintype.card J) (a : ℂ) :
    AddCommGroup ↥(H[k,hk,a]).toSubmodule :=
  Submodule.addCommGroup _

local instance typeBLeftTensorAddCommGroup (k : ℕ) :
    AddCommGroup (E[k] ⊗[ℂ] E[k]) :=
  Module.addCommMonoidToAddCommGroup ℂ

set_option backward.isDefEq.respectTransparency false in
/-- The exterior power of the defining special orthogonal representation
is irreducible in degree strictly below the middle. -/
theorem irreducible_orthogonalExteriorPower_below_middle (k : ℕ)
    (hk : 2 * k < Fintype.card J) : IsIrreducible P[k] := by
  let Z : Empty → GroupLieAlgebra Iₚ (O × O) := Empty.elim
  let hZ : IsStandardOrthogonalGeneratorFamily (U := Empty) (V := Empty) Z :=
    fun i ↦ Empty.elim i
  let hτ : IsIrreducible (orthogonalProductExteriorRepresentation (P := J) (Q := J) k k) :=
    (typeD_exterior_petite k hk Z hZ).1
  letI : IsIrreducible (Representation.tprod (P[k].comp p) (P[k].comp q)) := hτ
  exact (irreducible_comp_surjective_iff p (fun g ↦ ⟨(g, 1), rfl⟩) P[k]).mp
    (irreducible_left_of_tensor (P[k].comp p) (P[k].comp q))

set_option backward.isDefEq.respectTransparency false in
/-- Each middle-degree Hodge eigenspace is an irreducible special
orthogonal representation. -/
theorem irreducible_orthogonalMiddleExterior_eigenspace (k : ℕ)
    (hk : 2 * k = Fintype.card J) (a : ℂ) (ha : a * a = (-1 : ℂ)^k) :
    IsIrreducible (H[k,hk,a]).toRepresentation := by
  let Z : Empty → GroupLieAlgebra Iₚ (O × O) := Empty.elim
  let hZ : IsStandardOrthogonalGeneratorFamily (U := Empty) (V := Empty) Z :=
    fun i ↦ Empty.elim i
  obtain ⟨_, hτ, _, _, _⟩ := typeD_middle_exterior_petite k hk a a ha ha Z hZ
  letI := hτ
  let ρ := (H[k,hk,a]).toRepresentation
  letI : AddCommGroup (↥(H[k,hk,a]).toSubmodule ⊗[ℂ] ↥(H[k,hk,a]).toSubmodule) :=
    Module.addCommMonoidToAddCommGroup ℂ
  letI : IsIrreducible (Representation.tprod (ρ.comp p) (ρ.comp q)) :=
    irreducible_of_representationEquiv (typeDCompactMiddleExteriorEquiv k hk a a ha ha)
  exact (irreducible_comp_surjective_iff p (fun g ↦ ⟨(g, 1), rfl⟩) ρ).mp
    (irreducible_left_of_tensor (ρ.comp p) (ρ.comp q))

variable {X : Type*} [AddCommGroup X] [Module ℂ X]

set_option backward.isDefEq.respectTransparency false in
/-- An irreducible representation lying in an exterior power is
equivalent to that power in nonmiddle degree, or to one of the two
Hodge eigenspaces in middle degree. -/
theorem orthogonalExteriorEmbedding_eq_row (k : ℕ) (hk : 2 * k ≤ Fintype.card J)
    (ρ : Representation ℂ O X) [IsIrreducible ρ]
    (f : ρ.IntertwiningMap P[k]) (hf : Function.Injective f) :
    (2 * k < Fintype.card J ∧ Nonempty (ρ.Equiv P[k])) ∨
      ∃ (h : 2 * k = Fintype.card J) (a : ℂ), a * a = (-1 : ℂ)^k ∧
        Nonempty (ρ.Equiv (H[k,h,a]).toRepresentation) := by
  letI : Nontrivial ρ.asModule := IsSimpleModule.nontrivial ℂ[O] _
  letI : Nontrivial X := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  rcases lt_or_eq_of_le hk with h | h
  · letI := irreducible_orthogonalExteriorPower_below_middle k h
    have hf₀ : f ≠ 0 := by
      intro he
      apply hx
      apply hf
      rw [he]
      rfl
    exact Or.inl ⟨h, ⟨f.ofBijective ⟨hf, (IsIrreducible.surjective_or_eq_zero f).resolve_right hf₀⟩⟩⟩
  · have hh : k + k = Fintype.card J := by omega
    obtain ⟨a, _, ha, F, hF, hFa⟩ := exists_orthogonalHodgeEigenIntertwiningMap hh ρ f hf
    letI := irreducible_orthogonalMiddleExterior_eigenspace k h a ha
    let R := H[k,h,a]
    let g : ρ.IntertwiningMap R.toRepresentation :=
      ⟨F.toLinearMap.codRestrict R.toSubmodule
        (fun x ↦ Module.End.mem_eigenspace_iff.mpr (hFa x)),
        fun r ↦ LinearMap.ext fun x ↦ Subtype.ext (F.isIntertwining _ _ r x)⟩
    have hgi : Function.Injective g := fun x y hxy ↦ hF (congrArg Subtype.val hxy)
    have hg₀ : g ≠ 0 := by
      intro he
      apply hx
      apply hgi
      rw [he]
      rfl
    exact Or.inr ⟨h, a, ha,
      ⟨g.ofBijective ⟨hgi, (IsIrreducible.surjective_or_eq_zero g).resolve_right hg₀⟩⟩⟩

end Langlands.RealCoveringGroups

