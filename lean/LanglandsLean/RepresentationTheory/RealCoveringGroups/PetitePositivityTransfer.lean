import LanglandsLean.RepresentationTheory.RealCoveringGroups.WeylOperatorPositivity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteIntertwinerProducts
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactUnitarityDetection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactNormalizerTypes

/-!
# Proposition 13.21: transfer of positivity on petite compact types

Home entry: `unitary_shimura.petite_positivity_transfer`.
The parameter comparison is Lemma 13.7. The ordinary standard operators are
identified with Weyl products by Corollary 13.19. Theorem 13.10, including the
identification of the normalized forms on the distinguished constituents,
is an explicitly accepted hypothesis. The conclusion uses the original
`IsNonnegativeOnCompactFamily` condition on the original representations.

Positive definite forms on multiplicity spaces are specified by the existing
`InnerProductSpace.Core`. Its associated norm is used only in the spectral proof.
The representations and their compact multiplicity spaces are unchanged.
-/

noncomputable section

open Representation CategoryTheory Set
open Filter
open scoped InnerProductSpace Manifold ContDiff Topology

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

variable {Γ ι X Y U V : Type*} [Group Γ] [Finite Γ]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]

omit [Finite Γ] in
/-- The meromorphic identities of Corollary 13.19 imply naturality at every
common ordinary value, including removable values of the ordered products.
Continuity is required only after linear evaluations along the parameter line.

Blueprint: unitary_shimura.petite_positivity_transfer
-/
theorem ordinary_intertwiner_intertwining
    {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] [Module.Finite ℂ F]
    (ρ : Representation ℂ Γ E) (σ : Representation ℂ Γ F)
    (f : IntertwiningMap ρ σ)
    (P : RootPairing ι ℚ X Y) (s : ι → Γ) (τ : ι → ℚ)
    (word : List ι) (ν : Y →ₗ[ℚ] ℂ)
    (T : (Y →ₗ[ℚ] ℂ) → Module.End ℂ E)
    (T' : (Y →ₗ[ℚ] ℂ) → Module.End ℂ F)
    (h19 : ∀ η, WeylWordRegular P τ word η →
      T η = weylWordOperator P ρ s τ word η)
    (h19' : ∀ η, WeylWordRegular P τ word η →
      T' η = weylWordOperator P σ s τ word η)
    (hc : ∀ x (l : E →ₗ[ℂ] ℂ), ContinuousAt (fun t : ℂ ↦ l (T (t • ν) x)) 1)
    (hc' : ∀ x (l : F →ₗ[ℂ] ℂ),
      ContinuousAt (fun t : ℂ ↦ l (T' (t • ν) x)) 1) (x : E) :
    f (T ν x) = T' ν (f x) := by
  apply (Module.evalEquiv ℂ F).injective
  ext l
  change l (f (T ν x)) = l (T' ν (f x))
  have hleft := hc x (l.comp f.toLinearMap)
  have hright := hc' (f x) l
  have he : (fun t : ℂ ↦ l (f (T (t • ν) x))) =ᶠ[𝓝[≠] (1 : ℂ)]
      (fun t ↦ l (T' (t • ν) (f x))) := by
    filter_upwards [weylWordRegular_smul_eventually P τ word ν 1] with t ht
    rw [h19 _ ht, h19' _ ht]
    exact congrArg l (weylWordOperator_intertwining P f s τ word (t • ν) x)
  simpa only [one_smul, LinearMap.comp_apply, IntertwiningMap.toLinearMap_apply] using
    tendsto_nhds_unique_of_eventuallyEq
      (hleft.tendsto.mono_left nhdsWithin_le_nhds)
      (hright.tendsto.mono_left nhdsWithin_le_nhds) he

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- A natural family of symmetric ordinary operators has the same positivity
condition on any two finite-dimensional families with equal irreducible supports.

Blueprint: unitary_shimura.petite_positivity_transfer
-/
theorem ordinary_nonnegative_iff_of_constituents
    {J K : Type*} (E : J → Type) (F : K → Type)
    [∀ j, AddCommGroup (E j)] [∀ j, Module ℂ (E j)] [∀ j, Module.Finite ℂ (E j)]
    [∀ k, AddCommGroup (F k)] [∀ k, Module ℂ (F k)] [∀ k, Module.Finite ℂ (F k)]
    (ρ : ∀ j, Representation ℂ Γ (E j)) (σ : ∀ k, Representation ℂ Γ (F k))
    (c : ∀ j, InnerProductSpace.Core ℂ (E j))
    (d : ∀ k, InnerProductSpace.Core ℂ (F k))
    (T : ∀ j, Module.End ℂ (E j)) (T' : ∀ k, Module.End ℂ (F k))
    (hρ : ∀ j x y, (c j).inner (T j x) y = (c j).inner x (T j y))
    (hσ : ∀ k x y, (d k).inner (T' k x) y = (d k).inner x (T' k y))
    (hρρ : ∀ j (f : IntertwiningMap (ρ j) (ρ j)) x, f (T j x) = T j (f x))
    (hσσ : ∀ k (f : IntertwiningMap (σ k) (σ k)) x, f (T' k x) = T' k (f x))
    (hρσ : ∀ j k (f : IntertwiningMap (ρ j) (σ k)) x, f (T j x) = T' k (f x))
    (hσρ : ∀ k j (f : IntertwiningMap (σ k) (ρ j)) x, f (T' k x) = T j (f x))
    (hconst : ∀ (π : FDRep ℂ Γ) (_ : IsIrreducible π.ρ),
      (∃ j, ∃ f : IntertwiningMap π.ρ (ρ j), Function.Injective f) ↔
      (∃ k, ∃ f : IntertwiningMap π.ρ (σ k), Function.Injective f)) :
    (∀ j x, 0 ≤ ((c j).inner x (T j x)).re) ↔
      ∀ k x, 0 ≤ ((d k).inner x (T' k x)).re := by
  let (j : J) : NormedAddCommGroup (E j) := (c j).toNormedAddCommGroup
  let (j : J) : InnerProductSpace ℂ (E j) := InnerProductSpace.ofCore (c j).toCore
  let (k : K) : NormedAddCommGroup (F k) := (d k).toNormedAddCommGroup
  let (k : K) : InnerProductSpace ℂ (F k) := InnerProductSpace.ofCore (d k).toCore
  constructor
  · intro hp k
    apply nonnegative_of_irreducible_embeddings (σ k) E ρ (T' k) T (hσ k)
      (hσσ k) (fun j ↦ hσρ k j)
    · intro S hS
      let π := FDRep.of S.toRepresentation
      let inc : IntertwiningMap π.ρ (σ k) :=
        ⟨S.toSubmodule.subtype, fun _ ↦ by ext; rfl⟩
      exact (hconst π hS).mpr ⟨k, inc, Subtype.val_injective⟩
    · exact hp
  · intro hp j
    apply nonnegative_of_irreducible_embeddings (ρ j) F σ (T j) T' (hρ j)
      (hρρ j) (fun k ↦ hρσ j k)
    · intro S hS
      let π := FDRep.of S.toRepresentation
      let inc : IntertwiningMap π.ρ (ρ j) :=
        ⟨S.toSubmodule.subtype, fun _ ↦ by ext; rfl⟩
      exact (hconst π hS).mp ⟨j, inc, Subtype.val_injective⟩
    · exact hp

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Equality of irreducible constituent sets transfers nonnegativity for the
corresponding symmetric Weyl operators. No equality of multiplicities is required.

Blueprint: unitary_shimura.petite_positivity_transfer
-/
theorem weylWordOperator_nonnegative_iff_of_constituents
    {J K : Type*} (E : J → Type) (F : K → Type)
    [∀ j, AddCommGroup (E j)] [∀ j, Module ℂ (E j)] [∀ j, Module.Finite ℂ (E j)]
    [∀ k, AddCommGroup (F k)] [∀ k, Module ℂ (F k)] [∀ k, Module.Finite ℂ (F k)]
    (ρ : ∀ j, Representation ℂ Γ (E j)) (σ : ∀ k, Representation ℂ Γ (F k))
    (c : ∀ j, InnerProductSpace.Core ℂ (E j))
    (d : ∀ k, InnerProductSpace.Core ℂ (F k))
    (P : RootPairing ι ℚ X Y) (Q : RootPairing ι ℚ U V)
    (s : ι → Γ) (τ : ι → ℚ) (D : V →ₗ[ℚ] Y)
    (hcoroot : ∀ i, D (Q.coroot i) = τ i • P.coroot i)
    (hreflection : ∀ i y, D (Q.coreflection i y) = P.coreflection i (D y))
    (word : List ι) (ν : Y →ₗ[ℚ] ℂ)
    (hρ : ∀ j x y, (c j).inner (weylWordOperator P (ρ j) s τ word ν x) y =
      (c j).inner x (weylWordOperator P (ρ j) s τ word ν y))
    (hσ : ∀ k x y,
      (d k).inner (weylWordOperator Q (σ k) s (fun _ ↦ 1) word (ν.comp D) x) y =
        (d k).inner x (weylWordOperator Q (σ k) s (fun _ ↦ 1) word (ν.comp D) y))
    (hconst : ∀ (π : FDRep ℂ Γ) (_ : IsIrreducible π.ρ),
      (∃ j, ∃ f : IntertwiningMap π.ρ (ρ j), Function.Injective f) ↔
      (∃ k, ∃ f : IntertwiningMap π.ρ (σ k), Function.Injective f)) :
    (∀ j x, 0 ≤ ((c j).inner x (weylWordOperator P (ρ j) s τ word ν x)).re) ↔
      ∀ k x, 0 ≤ ((d k).inner x
        (weylWordOperator Q (σ k) s (fun _ ↦ 1) word (ν.comp D) x)).re := by
  let (j : J) : NormedAddCommGroup (E j) := (c j).toNormedAddCommGroup
  let (j : J) : InnerProductSpace ℂ (E j) := InnerProductSpace.ofCore (c j).toCore
  let (k : K) : NormedAddCommGroup (F k) := (d k).toNormedAddCommGroup
  let (k : K) : InnerProductSpace ℂ (F k) := InnerProductSpace.ofCore (d k).toCore
  have he (k : K) := weylWordOperator_comp P Q (σ k) s τ D hcoroot hreflection word ν
  have hσ' (k : K) : (weylWordOperator P (σ k) s τ word ν).IsSymmetric := by
    rw [he k]
    exact hσ k
  constructor
  · intro hp k
    rw [← he k]
    apply weylWordOperator_nonnegative_of_irreducible_embeddings
      (σ k) E ρ P s τ word ν (hσ' k)
    · intro S hS
      let π := FDRep.of S.toRepresentation
      let inc : IntertwiningMap π.ρ (σ k) :=
        ⟨S.toSubmodule.subtype, fun _ ↦ by ext; rfl⟩
      exact (hconst π hS).mpr ⟨k, inc, Subtype.val_injective⟩
    · exact hp
  · intro hp j
    have hp' (k : K) : ∀ x,
        0 ≤ (inner ℂ x (weylWordOperator P (σ k) s τ word ν x)).re := by
      rw [he k]
      exact hp k
    apply weylWordOperator_nonnegative_of_irreducible_embeddings
      (ρ j) F σ P s τ word ν (hρ j)
    · intro S hS
      let π := FDRep.of S.toRepresentation
      let inc : IntertwiningMap π.ρ (ρ j) :=
        ⟨S.toSubmodule.subtype, fun _ ↦ by ext; rfl⟩
      exact (hconst π hS).mp ⟨j, inc, Subtype.val_injective⟩
    · exact hp'

section CompactFamilies

variable {G F₀ E₀ H₀ : Type*} [Group G] [AddCommGroup F₀] [Module ℂ F₀]
  (A K : Subgroup G) [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [TopologicalSpace H₀] [TopologicalSpace K] {I : ModelWithCorners ℝ E₀ H₀}
  [ChartedSpace H₀ K] [LieGroup I ∞ K] [CompactSpace K]

local notation "W" =>
  ↥(K ⊓ Subgroup.normalizer A) ⧸ A.subgroupOf (K ⊓ Subgroup.normalizer A)
local notation "iM" => Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)

local instance (μ : FDRep ℂ K) : Module ℝ μ := Module.restrictScalars ℝ ℂ μ
local instance (μ : FDRep ℂ K) : IsScalarTower ℝ ℂ μ :=
  IsScalarTower.restrictScalars ℝ ℂ μ

/-- On any irreducible representative, membership in the existing set of petite
Weyl constituents is precisely occurrence in the corresponding compact family.
This is a statement about the original contravariant multiplicities.

Blueprint: unitary_shimura.petite_positivity_transfer
-/
theorem petiteWeylConstituents_occurrence_iff
    (Z : ι → GroupLieAlgebra I K) (δ : Representation ℂ ↥(A ⊓ K) F₀)
    {μ₀ : Representation ℂ K F₀} (hδ : μ₀.comp iM = δ)
    (C : Set (FDRep ℂ K))
    (hC : ∀ μ, μ ∈ C ↔ ∃ hs hi,
      compactTypeMk μ hs hi ∈ petiteCompactTypes A K Z δ)
    (π : FDRep ℂ W) (hπ : IsIrreducible π.ρ) :
    weylTypeMk A K π hπ ∈ petiteWeylConstituents A K Z δ hδ ↔
      ∃ μ ∈ C, ∃ f : IntertwiningMap π.ρ
        (compactMultiplicityRepresentation (μ := μ.ρ) hδ), Function.Injective f := by
  rw [weylTypeMk_mem_petiteWeylConstituents_iff]
  constructor
  · rintro ⟨μ, hs, hi, hμ, f, hf⟩
    exact ⟨μ, (hC μ).mpr ⟨hs, hi, hμ⟩, f, hf⟩
  · rintro ⟨μ, hμ, f, hf⟩
    obtain ⟨hs, hi, hμ⟩ := (hC μ).mp hμ
    exact ⟨μ, hs, hi, hμ, f, hf⟩

end CompactFamilies

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Proposition 13.21, with Theorem 13.10 retained as an explicit hypothesis.
The identities `h19` and `h19'` are supplied by Corollary 13.19, using its
accepted hypothesis (13.12). The constituent condition is equality of sets of
irreducible constituents, expanded using `petiteWeylConstituents_occurrence_iff`.
The original compact families, distinguished representations, and forms occur
in the conclusion. Zero eigenvalues are allowed.

Blueprint: unitary_shimura.petite_positivity_transfer
-/
theorem petite_positivity_transfer
    {K K' J J' : Type*} [Group K] [Group K']
    [AddCommGroup J] [Module ℂ J] [AddCommGroup J'] [Module ℂ J']
    [Module ℝ J] [IsScalarTower ℝ ℂ J]
    [Module ℝ J'] [IsScalarTower ℝ ℂ J']
    (C : Set (FDRep ℂ K)) (C' : Set (FDRep ℂ K'))
    (π : Representation ℂ K J) (π' : Representation ℂ K' J')
    (b : J →ₗ⋆[ℂ] J →ₗ[ℂ] ℂ) (b' : J' →ₗ⋆[ℂ] J' →ₗ[ℂ] ℂ)
    (E : C → Type) (E' : C' → Type)
    [∀ μ, AddCommGroup (E μ)] [∀ μ, Module ℂ (E μ)] [∀ μ, Module.Finite ℂ (E μ)]
    [∀ μ, AddCommGroup (E' μ)] [∀ μ, Module ℂ (E' μ)] [∀ μ, Module.Finite ℂ (E' μ)]
    (ρ : ∀ μ, Representation ℂ Γ (E μ)) (ρ' : ∀ μ, Representation ℂ Γ (E' μ))
    (c : ∀ μ, InnerProductSpace.Core ℂ (E μ))
    (c' : ∀ μ, InnerProductSpace.Core ℂ (E' μ))
    (T : ∀ μ, (Y →ₗ[ℚ] ℂ) → Module.End ℂ (E μ))
    (T' : ∀ μ, (V →ₗ[ℚ] ℂ) → Module.End ℂ (E' μ))
    (P : RootPairing ι ℚ X Y) (Q : RootPairing ι ℚ U V)
    (s : ι → Γ) (τ : ι → ℚ) (D : V →ₗ[ℚ] Y)
    (hcoroot : ∀ i, D (Q.coroot i) = τ i • P.coroot i)
    (hreflection : ∀ i y, D (Q.coreflection i y) = P.coreflection i (D y))
    (word : List ι) (ν : Y →ₗ[ℚ] ℂ)
    (h19 : ∀ μ η, WeylWordRegular P τ word η →
      T μ η = weylWordOperator P (ρ μ) s τ word η)
    (h19' : ∀ μ η, WeylWordRegular Q (fun _ ↦ 1) word η →
      T' μ η = weylWordOperator Q (ρ' μ) s (fun _ ↦ 1) word η)
    (hc : ∀ μ x (l : E μ →ₗ[ℂ] ℂ),
      ContinuousAt (fun t : ℂ ↦ l (T μ (t • ν) x)) 1)
    (hc' : ∀ μ x (l : E' μ →ₗ[ℂ] ℂ),
      ContinuousAt (fun t : ℂ ↦ l (T' μ (t • (ν.comp D)) x)) 1)
    (h10 : (∀ μ x y, (c μ).inner (T μ ν x) y = (c μ).inner x (T μ ν y)) ∧
      (IsNonnegativeOnCompactFamily C π b ↔
        ∀ μ x, 0 ≤ ((c μ).inner x (T μ ν x)).re))
    (h10' : (∀ μ x y, (c' μ).inner (T' μ (ν.comp D) x) y =
        (c' μ).inner x (T' μ (ν.comp D) y)) ∧
      (IsNonnegativeOnCompactFamily C' π' b' ↔
        ∀ μ x, 0 ≤ ((c' μ).inner x (T' μ (ν.comp D) x)).re))
    (hconst : ∀ (σ : FDRep ℂ Γ) (_ : IsIrreducible σ.ρ),
      (∃ μ, ∃ f : IntertwiningMap σ.ρ (ρ μ), Function.Injective f) ↔
      (∃ μ, ∃ f : IntertwiningMap σ.ρ (ρ' μ), Function.Injective f)) :
    IsNonnegativeOnCompactFamily C π b ↔ IsNonnegativeOnCompactFamily C' π' b' := by
  let B (μ : C') (η : Y →ₗ[ℚ] ℂ) := T' μ (η.comp D)
  have hB (μ : C') (η : Y →ₗ[ℚ] ℂ) (hη : WeylWordRegular P τ word η) :
      B μ η = weylWordOperator P (ρ' μ) s τ word η := by
    change T' μ (η.comp D) = _
    rw [h19' μ _ ((weylWordRegular_comp_iff P Q τ D hcoroot hreflection word η).mp hη)]
    exact (weylWordOperator_comp P Q (ρ' μ) s τ D hcoroot hreflection word η).symm
  have hcB (μ : C') (x : E' μ) (l : E' μ →ₗ[ℂ] ℂ) :
      ContinuousAt (fun t : ℂ ↦ l (B μ (t • ν) x)) 1 := hc' μ x l
  rw [h10.2, h10'.2]
  exact ordinary_nonnegative_iff_of_constituents E E' ρ ρ' c c'
    (fun μ ↦ T μ ν) (fun μ ↦ B μ ν) h10.1 h10'.1
    (fun μ f x ↦ ordinary_intertwiner_intertwining (ρ μ) (ρ μ) f P s τ word ν
      (T μ) (T μ) (h19 μ) (h19 μ) (hc μ) (hc μ) x)
    (fun μ f x ↦ ordinary_intertwiner_intertwining (ρ' μ) (ρ' μ) f P s τ word ν
      (B μ) (B μ) (hB μ) (hB μ) (hcB μ) (hcB μ) x)
    (fun μ μ' f x ↦ ordinary_intertwiner_intertwining (ρ μ) (ρ' μ') f P s τ word ν
      (T μ) (B μ') (h19 μ) (hB μ') (hc μ) (hcB μ') x)
    (fun μ' μ f x ↦ ordinary_intertwiner_intertwining (ρ' μ') (ρ μ) f P s τ word ν
      (B μ') (T μ) (hB μ') (h19 μ) (hcB μ') (hc μ) x) hconst

end Langlands.RealCoveringGroups
