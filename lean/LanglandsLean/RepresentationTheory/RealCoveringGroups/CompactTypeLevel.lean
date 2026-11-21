import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactTypes
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteSubrepresentationDifferential
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Spectral levels on existing compact types

The home node is `unitary_shimura.compact_type_level`, in
`RepresentationTheory.RealCoveringGroups`.

The family consists of actual tangent vectors of the specified Lie group.
Every operator is the actual complexified orbit differential. The eigenvalue
predicate is Mathlib's existing `Module.End.HasEigenvalue`, and the absolute
value of a complex eigenvalue is its existing norm.

## Conversion glossary

`HasCompactTypeLevelAtMost` descends the representative condition through the
existing `CompactType` quotient. The comparison uses existing representation
equivalences and the actual differential naturality theorem. No representation,
intertwiner, or isomorphism-class carrier is replaced. This file applies to any
specified tangent family; ABPTV's normalized root rotations are specified in
the separate pseudospherical-type definition.
-/

noncomputable section

open CategoryTheory
open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

variable {E H K V W ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]

omit [Module ℝ V] [IsScalarTower ℝ ℂ V] [Module ℝ W] [IsScalarTower ℝ ℂ W] in
private theorem hasEigenvalue_iff_of_intertwining_equiv (e : V ≃ₗ[ℂ] W)
    (f : Module.End ℂ V) (g : Module.End ℂ W)
    (h : ∀ v, e (f v) = g (e v)) (γ : ℂ) : f.HasEigenvalue γ ↔ g.HasEigenvalue γ := by
  constructor
  · intro hf
    obtain ⟨v, hv⟩ := hf.exists_hasEigenvector
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := e v)
    constructor
    · rw [Module.End.mem_eigenspace_iff, ← h, hv.apply_eq_smul, map_smul]
    · intro hz
      apply hv.2
      apply e.injective
      simpa using hz
  · intro hg
    obtain ⟨w, hw⟩ := hg.exists_hasEigenvector
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := e.symm w)
    constructor
    · rw [Module.End.mem_eigenspace_iff]
      apply e.injective
      rw [h, map_smul, LinearEquiv.apply_symm_apply, hw.apply_eq_smul]
    · intro hz
      apply hw.2
      apply e.symm.injective
      simpa using hz

/-- A smooth finite-dimensional representation has level at most the given
nonnegative real number relative to the specified actual tangent family when
all eigenvalues of its actual imaginary differentials satisfy that bound.

Blueprint: unitary_shimura.compact_type_level
-/
def HasRepresentationLevelAtMost (hV : Module.Finite ℂ V)
    (ρ : Representation ℂ K V) (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (Z : ι → GroupLieAlgebra I K) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ α γ,
    (imaginaryFiniteRepresentationDifferential hV ρ hρ (Z α)).HasEigenvalue γ → ‖γ‖ ≤ c

/-- Increasing the nonnegative bound preserves the spectral-level condition.

Blueprint: unitary_shimura.compact_type_level
-/
theorem HasRepresentationLevelAtMost.mono {hV : Module.Finite ℂ V}
    {ρ : Representation ℂ K V} {hρ : IsSmoothFiniteRepresentation (I := I) hV ρ}
    {Z : ι → GroupLieAlgebra I K} {c d : ℝ}
    (h : HasRepresentationLevelAtMost hV ρ hρ Z c) (hcd : c ≤ d) :
    HasRepresentationLevelAtMost hV ρ hρ Z d :=
  ⟨h.1.trans hcd, fun α γ hγ ↦ (h.2 α γ hγ).trans hcd⟩

set_option backward.isDefEq.respectTransparency false in
/-- An injective intertwiner carries every differential eigenvalue of the
source to a differential eigenvalue of the target.

Blueprint: unitary_shimura.compact_type_level
-/
theorem HasRepresentationLevelAtMost.of_injective_intertwining
    {hV : Module.Finite ℂ V} {hW : Module.Finite ℂ W}
    {ρ : Representation ℂ K V} {τ : Representation ℂ K W}
    {hρ : IsSmoothFiniteRepresentation (I := I) hV ρ}
    {hτ : IsSmoothFiniteRepresentation (I := I) hW τ}
    {Z : ι → GroupLieAlgebra I K} {c : ℝ}
    (h : HasRepresentationLevelAtMost hV ρ hρ Z c)
    (j : Representation.IntertwiningMap τ ρ) (hj : Function.Injective j) :
    HasRepresentationLevelAtMost hW τ hτ Z c := by
  refine ⟨h.1, fun i b hb ↦ ?_⟩
  obtain ⟨v, hv, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Module.End.hasEigenvalue_iff.mp hb)
  have hdiff : j (imaginaryFiniteRepresentationDifferential hW τ hτ (Z i) v) =
      imaginaryFiniteRepresentationDifferential hV ρ hρ (Z i) (j v) := by
    simp only [imaginaryFiniteRepresentationDifferential_apply, map_smul]
    congr 1
    exact finiteRepresentationDifferential_natural_of_intertwining hV hW ρ τ hρ hτ
      j.toLinearMap (j.isIntertwining τ ρ) (Z i) v
  rw [Module.End.mem_eigenspace_iff.mp hv, map_smul] at hdiff
  have hn : j v ≠ 0 := fun he ↦ hv₀ (hj (he.trans (map_zero j).symm))
  exact h.2 i b (Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr hdiff.symm, hn⟩)

/-- Existing equivalent smooth representations have exactly the same spectral
level relative to the same actual tangent family.

Blueprint: unitary_shimura.compact_type_level
-/
theorem hasRepresentationLevelAtMost_iff_of_equiv
    (hV : Module.Finite ℂ V) (hW : Module.Finite ℂ W)
    (ρ : Representation ℂ K V) (σ : Representation ℂ K W)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hσ : IsSmoothFiniteRepresentation (I := I) hW σ)
    (e : Representation.Equiv ρ σ) (Z : ι → GroupLieAlgebra I K) (c : ℝ) :
    HasRepresentationLevelAtMost hV ρ hρ Z c ↔
      HasRepresentationLevelAtMost hW σ hσ Z c := by
  have he (α : ι) (γ : ℂ) := hasEigenvalue_iff_of_intertwining_equiv e.toLinearEquiv
    (imaginaryFiniteRepresentationDifferential hV ρ hρ (Z α))
    (imaginaryFiniteRepresentationDifferential hW σ hσ (Z α))
    (imaginaryFiniteRepresentationDifferential_intertwines hV hW ρ σ hρ hσ e (Z α)) γ
  constructor
  · intro h
    exact ⟨h.1, fun α γ hγ ↦ h.2 α γ ((he α γ).mpr hγ)⟩
  · intro h
    exact ⟨h.1, fun α γ hγ ↦ h.2 α γ ((he α γ).mp hγ)⟩

/-- Independently changing the signs of the tangent vectors does not change
the spectral-level condition.

Blueprint: unitary_shimura.compact_type_level
-/
theorem hasRepresentationLevelAtMost_iff_of_sign
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (Z Z' : ι → GroupLieAlgebra I K) (c : ℝ)
    (hZ : ∀ α, Z' α = Z α ∨ Z' α = -Z α) :
    HasRepresentationLevelAtMost hV ρ hρ Z c ↔
      HasRepresentationLevelAtMost hV ρ hρ Z' c := by
  have forward (Z Z' : ι → GroupLieAlgebra I K)
      (hZ : ∀ α, Z' α = Z α ∨ Z' α = -Z α)
      (h : HasRepresentationLevelAtMost hV ρ hρ Z c) :
      HasRepresentationLevelAtMost hV ρ hρ Z' c := by
    refine ⟨h.1, fun α γ hγ ↦ ?_⟩
    rcases hZ α with he | he
    · rw [he] at hγ
      exact h.2 α γ hγ
    · rw [he, imaginaryFiniteRepresentationDifferential_neg] at hγ
      have hb := h.2 α (-γ) (Module.End.hasEigenvalue_neg_iff.mp hγ)
      simpa only [norm_neg] using hb
  constructor
  · exact forward Z Z' hZ
  · apply forward Z' Z
    intro α
    rcases hZ α with h | h
    · exact Or.inl h.symm
    · right
      rw [h, neg_neg]

local instance (τ : FDRep ℂ K) : Module ℝ τ := Module.restrictScalars ℝ ℂ τ
local instance (τ : FDRep ℂ K) : IsScalarTower ℝ ℂ τ :=
  IsScalarTower.restrictScalars ℝ ℂ τ

private def fdRepEquiv {τ υ : FDRep ℂ K} (e : τ ≅ υ) :
    Representation.Equiv τ.ρ υ.ρ := by
  refine Representation.Equiv.mk (FDRep.isoToLinearEquiv e) ?_
  intro k
  ext v
  rw [FDRep.Iso.conj_ρ e k]
  simp

variable [LieGroup I ∞ K] [CompactSpace K]

/-- The representative spectral condition descends to the existing compact
type, since it is invariant under the existing representation isomorphisms.

Blueprint: unitary_shimura.compact_type_level
-/
def HasCompactTypeLevelAtMost (Z : ι → GroupLieAlgebra I K) (c : ℝ) :
    CompactType (I := I) (K := K) → Prop := by
  unfold CompactType
  refine Quotient.lift (fun τ ↦
    HasRepresentationLevelAtMost (inferInstance : Module.Finite ℂ τ.obj)
      τ.obj.ρ τ.property.1 Z c) ?_
  intro τ υ h
  obtain ⟨e⟩ := h
  apply propext
  let eFD : τ.obj ≅ υ.obj :=
    { hom := e.hom.hom
      inv := e.inv.hom
      hom_inv_id := congrArg (fun f ↦ f.hom) e.hom_inv_id
      inv_hom_id := congrArg (fun f ↦ f.hom) e.inv_hom_id }
  exact hasRepresentationLevelAtMost_iff_of_equiv _ _ _ _ τ.property.1 υ.property.1
    (fdRepEquiv eFD) Z c

/-- The descended level condition on a represented compact type is precisely
the level condition on that same smooth irreducible representation.

Blueprint: unitary_shimura.compact_type_level
-/
@[simp] theorem hasCompactTypeLevelAtMost_mk (Z : ι → GroupLieAlgebra I K) (c : ℝ)
    (τ : FDRep ℂ K)
    (hs : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ τ) τ.ρ)
    (hi : Representation.IsIrreducible τ.ρ) :
    HasCompactTypeLevelAtMost Z c (compactTypeMk τ hs hi) ↔
      HasRepresentationLevelAtMost (inferInstance : Module.Finite ℂ τ) τ.ρ hs Z c := Iff.rfl

/-- The spectral level of compact types is monotone in its bound.

Blueprint: unitary_shimura.compact_type_level
-/
theorem HasCompactTypeLevelAtMost.mono {Z : ι → GroupLieAlgebra I K} {c d : ℝ}
    {τ : CompactType (I := I) (K := K)}
    (h : HasCompactTypeLevelAtMost Z c τ) (hcd : c ≤ d) :
    HasCompactTypeLevelAtMost Z d τ := by
  induction τ using Quotient.inductionOn with
  | h τ => exact HasRepresentationLevelAtMost.mono h hcd

/-- The level predicate on existing compact types is independent of every
individual sign choice in the actual tangent family.

Blueprint: unitary_shimura.compact_type_level
-/
theorem hasCompactTypeLevelAtMost_iff_of_sign
    (Z Z' : ι → GroupLieAlgebra I K) (c : ℝ)
    (hZ : ∀ α, Z' α = Z α ∨ Z' α = -Z α)
    (τ : CompactType (I := I) (K := K)) :
    HasCompactTypeLevelAtMost Z c τ ↔ HasCompactTypeLevelAtMost Z' c τ := by
  induction τ using Quotient.inductionOn with
  | h τ =>
    exact hasRepresentationLevelAtMost_iff_of_sign _ _ τ.property.1 Z Z' c hZ

/-- The bound one half implies the bound one for the same tangent family.

Blueprint: unitary_shimura.compact_type_level
-/
theorem HasCompactTypeLevelAtMost.one_of_half {Z : ι → GroupLieAlgebra I K}
    {τ : CompactType (I := I) (K := K)}
    (h : HasCompactTypeLevelAtMost Z (1 / 2) τ) : HasCompactTypeLevelAtMost Z 1 τ :=
  h.mono (by norm_num)

/-- The bound one implies the bound two for the same tangent family.

Blueprint: unitary_shimura.compact_type_level
-/
theorem HasCompactTypeLevelAtMost.two_of_one {Z : ι → GroupLieAlgebra I K}
    {τ : CompactType (I := I) (K := K)}
    (h : HasCompactTypeLevelAtMost Z 1 τ) : HasCompactTypeLevelAtMost Z 2 τ :=
  h.mono (by norm_num)

end Langlands.RealCoveringGroups
