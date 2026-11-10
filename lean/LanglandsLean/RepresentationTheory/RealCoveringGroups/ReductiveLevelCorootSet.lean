import LanglandsLean.RepresentationTheory.RealCoveringGroups.HighestWeightTestedRootNegation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HighestWeightTestedRootTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanIdealDecomposition
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactDifferentialDerivedIdeal
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# The original reductive componentwise tested coroot set

Home node: unitary_shimura.reductive_level_coroot_set.
Textbook definition: take the union of the tested canonical coroot sets
of the original simple ideals of the original derived ideal, included
through their original complexified inclusions.
Lengths are compared only within each original ideal. Auxiliary bases
serve only to read that ideal's Cartan type, and do not affect its test set.
Draft: verification is deferred until all remaining proofs are written.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule Langlands.RootData
open scoped Classical TensorProduct

namespace Langlands.RealCoveringGroups

private theorem finite_atomic_ideals
    {F D : Type*} [Field F] [LieRing D] [LieAlgebra F D]
    [FiniteDimensional F D] [LieAlgebra.IsSemisimple F D] :
    Finite {I : LieIdeal F D // IsAtom I} := by
  classical
  let J := {I : LieIdeal F D // IsAtom I}
  have hind : iSupIndep (fun I : J ↦ I.1) :=
    (sSupIndep_iff {I : LieIdeal F D | IsAtom I}).mp
      (LieAlgebra.IsSemisimple.sSupIndep_isAtom (R := F) (L := D))
  have hsub : iSupIndep (fun I : J ↦ I.1.toSubmodule) :=
    LieSubmodule.iSupIndep_toSubmodule.mpr hind
  have hex (I : J) : ∃ X : D, X ∈ I.1 ∧ X ≠ 0 := by
    by_contra! hz
    apply I.2.ne_bot
    apply bot_unique
    intro X hX
    exact hz X hX
  choose x hx hxne using hex
  exact (iSupIndep.linearIndependent (fun I : J ↦ I.1.toSubmodule) hsub hx hxne).finite

private def componentLevelCorootSet
    {D : Type*} [LieRing D] [LieAlgebra ℝ D] [FiniteDimensional ℝ D]
    [LieAlgebra.IsSemisimple ℝ D] [IsKilling ℝ D]
    (θ : D ≃ₗ⁅ℝ⁆ D) (hθ : IsCartanInvolution θ)
    (b : LieSubalgebra ℝ D) [b.IsCartanSubalgebra]
    (I : LieIdeal ℝ D) : Set (ℂ ⊗[ℝ] D) := by
  classical
  let : IsKilling ℝ I := isKilling_ideal I
  let θI := (exists_cartanInvolution_ideal θ hθ I).choose
  let bI := b.comap I.incl
  have hcomp : IsCompl I.toSubmodule Iᶜ.toSubmodule :=
    LieSubmodule.isCompl_toSubmodule.mpr (isCompl_compl (x := I))
  let : bI.IsCartanSubalgebra :=
    isCartanSubalgebra_comap_of_complementary_ideal b I Iᶜ hcomp
  let bIC := complexifiedLieSubalgebra bI
  let : bIC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra bI
  let : IsKilling ℂ (ℂ ⊗[ℝ] I) := isKilling_complexification
  let Δ := Classical.choice (RootPairing.nonempty_base (IsKilling.rootSystem bIC))
  exact (I.incl.toLinearMap.baseChange ℂ) ''
    levelCorootSet bIC (complexificationLieEquiv θI) Δ

private theorem finite_componentLevelCorootSet
    {D : Type*} [LieRing D] [LieAlgebra ℝ D] [FiniteDimensional ℝ D]
    [LieAlgebra.IsSemisimple ℝ D] [IsKilling ℝ D]
    (θ : D ≃ₗ⁅ℝ⁆ D) (hθ : IsCartanInvolution θ)
    (b : LieSubalgebra ℝ D) [b.IsCartanSubalgebra]
    (I : LieIdeal ℝ D) : (componentLevelCorootSet θ hθ b I).Finite := by
  classical
  let : IsKilling ℝ I := isKilling_ideal I
  let : (b.comap I.incl).IsCartanSubalgebra :=
    isCartanSubalgebra_comap_of_complementary_ideal b I Iᶜ
      (LieSubmodule.isCompl_toSubmodule.mpr (isCompl_compl (x := I)))
  let : (complexifiedLieSubalgebra (b.comap I.incl)).IsCartanSubalgebra :=
    isCartanSubalgebra_complexifiedLieSubalgebra (b.comap I.incl)
  let : IsKilling ℂ (ℂ ⊗[ℝ] I) := isKilling_complexification
  dsimp only [componentLevelCorootSet]
  exact (finite_levelCorootSet _ _ _).image _

/-- A component contribution uses the same actual ideal involution and
any auxiliary base of its original root system.

Blueprint: unitary_shimura.reductive_level_coroot_set
-/
theorem componentLevelCorootSet_eq_image
    {D : Type*} [LieRing D] [LieAlgebra ℝ D] [FiniteDimensional ℝ D]
    [LieAlgebra.IsSemisimple ℝ D] [IsKilling ℝ D]
    (θ : D ≃ₗ⁅ℝ⁆ D) (hθ : IsCartanInvolution θ)
    (b : LieSubalgebra ℝ D) [b.IsCartanSubalgebra]
    (I : LieIdeal ℝ D) [IsKilling ℝ I] [(b.comap I.incl).IsCartanSubalgebra]
    (θI : I ≃ₗ⁅ℝ⁆ I) (hθI : ∀ X : I, (θI X : D) = θ (X : D)) :
    let bIC := complexifiedLieSubalgebra (b.comap I.incl)
    let : bIC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra (b.comap I.incl)
    let : IsKilling ℂ (ℂ ⊗[ℝ] I) := isKilling_complexification
    ∀ Δ : (IsKilling.rootSystem bIC).Base,
      componentLevelCorootSet θ hθ b I =
        (I.incl.toLinearMap.baseChange ℂ) '' levelCorootSet bIC (complexificationLieEquiv θI) Δ := by
  classical
  intro bIC _ _ Δ
  have hchosen := (exists_cartanInvolution_ideal θ hθ I).choose_spec.1
  have heq : (exists_cartanInvolution_ideal θ hθ I).choose = θI := by
    ext X
    exact (hchosen X).trans (hθI X).symm
  dsimp only [componentLevelCorootSet]
  rw [heq]
  congr 1
  exact levelCorootSet_eq_of_base _ _ _ Δ

private theorem neg_mem_componentLevelCorootSet
    {D : Type*} [LieRing D] [LieAlgebra ℝ D] [FiniteDimensional ℝ D]
    [LieAlgebra.IsSemisimple ℝ D] [IsKilling ℝ D]
    (θ : D ≃ₗ⁅ℝ⁆ D) (hθ : IsCartanInvolution θ)
    (b : LieSubalgebra ℝ D) [b.IsCartanSubalgebra]
    (hbstable : ∀ X ∈ b, θ X ∈ b)
    (I : LieIdeal ℝ D) (X : ℂ ⊗[ℝ] D)
    (hX : X ∈ componentLevelCorootSet θ hθ b I) :
    -X ∈ componentLevelCorootSet θ hθ b I := by
  classical
  let : IsKilling ℝ I := isKilling_ideal I
  let θI := (exists_cartanInvolution_ideal θ hθ I).choose
  have hθI := (exists_cartanInvolution_ideal θ hθ I).choose_spec.1
  have hCartanI := (exists_cartanInvolution_ideal θ hθ I).choose_spec.2
  let bI := b.comap I.incl
  have hcomp : IsCompl I.toSubmodule Iᶜ.toSubmodule :=
    LieSubmodule.isCompl_toSubmodule.mpr (isCompl_compl (x := I))
  let : bI.IsCartanSubalgebra :=
    isCartanSubalgebra_comap_of_complementary_ideal b I Iᶜ hcomp
  have hbI : bI.map θI.toLieHom = bI := by
    apply le_antisymm
    · rintro _ ⟨Y, hY, rfl⟩
      change (θI Y : D) ∈ b
      rw [hθI]
      exact hbstable Y hY
    · intro Y hY
      have hθY : θI Y ∈ bI := by
        change (θI Y : D) ∈ b
        rw [hθI]
        exact hbstable Y hY
      exact ⟨θI Y, hθY, hCartanI.1 Y⟩
  let bIC := complexifiedLieSubalgebra bI
  let : bIC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra bI
  let : IsKilling ℂ (ℂ ⊗[ℝ] I) := isKilling_complexification
  let Δ := Classical.choice (RootPairing.nonempty_base (IsKilling.rootSystem bIC))
  have hmap : bIC.map (complexificationLieEquiv θI).toLieHom = bIC := by
    rw [← complexifiedLieSubalgebra_map_lieEquiv bI θI, hbI]
  rw [componentLevelCorootSet_eq_image θ hθ b I θI hθI Δ] at hX ⊢
  obtain ⟨Y, hY, rfl⟩ := hX
  exact ⟨-Y, neg_mem_levelCorootSet bIC (complexificationLieEquiv θI) hmap Δ Y hY,
    (I.incl.toLinearMap.baseChange ℂ).map_neg Y⟩

/-- The original reductive tested coroot set is the union of the original
simple-ideal tested coroot sets, through the actual original inclusions.

Blueprint: unitary_shimura.reductive_level_coroot_set
-/
def reductiveLevelCorootSet
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [HasCentralRadical ℝ L]
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution (derivedLieEquiv θ))
    (b : LieSubalgebra ℝ L) [b.IsCartanSubalgebra] : Set (ℂ ⊗[ℝ] L) := by
  let D := derivedSeries ℝ L 1
  let : IsKilling ℝ D := isKilling_derivedSeries
  let : LieAlgebra.IsSemisimple ℝ D := inferInstance
  let bD := b.comap D.incl
  let : bD.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries b
  exact (D.incl.toLinearMap.baseChange ℂ) ''
    ⋃ I : {I : LieIdeal ℝ D // IsAtom I}, componentLevelCorootSet (derivedLieEquiv θ) hθ bD I.1

/-- The literal original componentwise coroot union is finite.

Blueprint: unitary_shimura.reductive_level_coroot_set
-/
theorem finite_reductiveLevelCorootSet
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [HasCentralRadical ℝ L]
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution (derivedLieEquiv θ))
    (b : LieSubalgebra ℝ L) [b.IsCartanSubalgebra] :
    (reductiveLevelCorootSet θ hθ b).Finite := by
  classical
  let D := derivedSeries ℝ L 1
  let : IsKilling ℝ D := isKilling_derivedSeries
  let : LieAlgebra.IsSemisimple ℝ D := inferInstance
  let : Finite {I : LieIdeal ℝ D // IsAtom I} := finite_atomic_ideals
  let bD := b.comap D.incl
  let : bD.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries b
  have hfin : (⋃ I : {I : LieIdeal ℝ D // IsAtom I},
      componentLevelCorootSet (derivedLieEquiv θ) hθ bD I.1).Finite :=
    Set.finite_iUnion fun I ↦ finite_componentLevelCorootSet (derivedLieEquiv θ) hθ bD I.1
  exact hfin.image (D.incl.toLinearMap.baseChange ℂ)

/-- The original reductive componentwise coroot union includes both signs
when the original prescribed fundamental Cartan is involution stable.

Blueprint: unitary_shimura.reductive_level_coroot_set
-/
theorem neg_mem_reductiveLevelCorootSet
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [HasCentralRadical ℝ L]
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution (derivedLieEquiv θ))
    (b : LieSubalgebra ℝ L) [b.IsCartanSubalgebra]
    (hbstable : ∀ X ∈ b, θ X ∈ b) (X : ℂ ⊗[ℝ] L)
    (hX : X ∈ reductiveLevelCorootSet θ hθ b) :
    -X ∈ reductiveLevelCorootSet θ hθ b := by
  classical
  let D := derivedSeries ℝ L 1
  let : IsKilling ℝ D := isKilling_derivedSeries
  let : LieAlgebra.IsSemisimple ℝ D := inferInstance
  let bD := b.comap D.incl
  let : bD.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries b
  have hstableD (Y : D) (hY : Y ∈ bD) : derivedLieEquiv θ Y ∈ bD :=
    hbstable Y hY
  obtain ⟨Y, hY, rfl⟩ := hX
  obtain ⟨I, hI⟩ := Set.mem_iUnion.mp hY
  refine ⟨-Y, Set.mem_iUnion.mpr ⟨I, ?_⟩, (D.incl.toLinearMap.baseChange ℂ).map_neg Y⟩
  exact neg_mem_componentLevelCorootSet (derivedLieEquiv θ) hθ bD hstableD I.1 Y hI

/-- Every literal original component contribution belongs to the original
global coroot union, through the unchanged original inclusions.

Blueprint: unitary_shimura.reductive_level_coroot_set
-/
theorem mem_reductiveLevelCorootSet_of_component_mem
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [HasCentralRadical ℝ L]
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution (derivedLieEquiv θ))
    (b : LieSubalgebra ℝ L) [b.IsCartanSubalgebra]
    (I : LieIdeal ℝ (derivedSeries ℝ L 1)) (hI : IsAtom I)
    [IsKilling ℝ I] [((b.comap (derivedSeries ℝ L 1).incl).comap I.incl).IsCartanSubalgebra]
    (θI : I ≃ₗ⁅ℝ⁆ I)
    (hθI : ∀ X : I, (θI X : derivedSeries ℝ L 1) = derivedLieEquiv θ (X : _)) :
    let bI := (b.comap (derivedSeries ℝ L 1).incl).comap I.incl
    let bIC := complexifiedLieSubalgebra bI
    let : bIC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra bI
    let : IsKilling ℂ (ℂ ⊗[ℝ] I) := isKilling_complexification
    ∀ (Δ : (IsKilling.rootSystem bIC).Base) (T : ℂ ⊗[ℝ] I),
      T ∈ levelCorootSet bIC (complexificationLieEquiv θI) Δ →
      (derivedSeries ℝ L 1).incl.toLinearMap.baseChange ℂ
          (I.incl.toLinearMap.baseChange ℂ T) ∈ reductiveLevelCorootSet θ hθ b := by
  classical
  intro bI bIC _ _ Δ T hT
  let D := derivedSeries ℝ L 1
  let : IsKilling ℝ D := isKilling_derivedSeries
  let : LieAlgebra.IsSemisimple ℝ D := inferInstance
  let bD := b.comap D.incl
  let : bD.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries b
  refine ⟨I.incl.toLinearMap.baseChange ℂ T, Set.mem_iUnion.mpr ⟨⟨I, hI⟩, ?_⟩, rfl⟩
  rw [componentLevelCorootSet_eq_image (derivedLieEquiv θ) hθ bD I θI hθI Δ]
  exact ⟨T, hT, rfl⟩

/-- Membership in the literal global set supplies an actual original simple
ideal, its original restricted involution, and an intrinsic tested coroot.

Blueprint: unitary_shimura.reductive_level_coroot_set
-/
theorem exists_component_levelCorootSet_of_mem
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [HasCentralRadical ℝ L]
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution (derivedLieEquiv θ))
    (b : LieSubalgebra ℝ L) [b.IsCartanSubalgebra] (T : ℂ ⊗[ℝ] L)
    (hT : T ∈ reductiveLevelCorootSet θ hθ b) :
    ∃ I : {I : LieIdeal ℝ (derivedSeries ℝ L 1) // IsAtom I},
      let D := derivedSeries ℝ L 1
      let : IsKilling ℝ D := isKilling_derivedSeries
      let : LieAlgebra.IsSemisimple ℝ D := inferInstance
      let : IsKilling ℝ I.1 := isKilling_ideal I.1
      let θI := (exists_cartanInvolution_ideal (derivedLieEquiv θ) hθ I.1).choose
      let bD := b.comap D.incl
      let : bD.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries b
      let bI := bD.comap I.1.incl
      let : bI.IsCartanSubalgebra := isCartanSubalgebra_comap_of_complementary_ideal bD I.1 I.1ᶜ
        (LieSubmodule.isCompl_toSubmodule.mpr (isCompl_compl (x := I.1)))
      let bIC := complexifiedLieSubalgebra bI
      let : bIC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra bI
      let : IsKilling ℂ (ℂ ⊗[ℝ] I.1) := isKilling_complexification
      ∃ (Δ : (IsKilling.rootSystem bIC).Base) (U : ℂ ⊗[ℝ] I.1),
        U ∈ levelCorootSet bIC (complexificationLieEquiv θI) Δ ∧
        D.incl.toLinearMap.baseChange ℂ (I.1.incl.toLinearMap.baseChange ℂ U) = T := by
  classical
  let D := derivedSeries ℝ L 1
  let : IsKilling ℝ D := isKilling_derivedSeries
  let : LieAlgebra.IsSemisimple ℝ D := inferInstance
  let bD := b.comap D.incl
  let : bD.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries b
  obtain ⟨V, hV, hVT⟩ := hT
  obtain ⟨I, hI⟩ := Set.mem_iUnion.mp hV
  refine ⟨I, ?_⟩
  dsimp only
  let : IsKilling ℝ I.1 := isKilling_ideal I.1
  let θI := (exists_cartanInvolution_ideal (derivedLieEquiv θ) hθ I.1).choose
  have hθI := (exists_cartanInvolution_ideal (derivedLieEquiv θ) hθ I.1).choose_spec.1
  let bI := bD.comap I.1.incl
  let : bI.IsCartanSubalgebra := isCartanSubalgebra_comap_of_complementary_ideal bD I.1 I.1ᶜ
    (LieSubmodule.isCompl_toSubmodule.mpr (isCompl_compl (x := I.1)))
  let bIC := complexifiedLieSubalgebra bI
  let : bIC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra bI
  let : IsKilling ℂ (ℂ ⊗[ℝ] I.1) := isKilling_complexification
  let Δ := Classical.choice (RootPairing.nonempty_base (IsKilling.rootSystem bIC))
  rw [componentLevelCorootSet_eq_image (derivedLieEquiv θ) hθ bD I.1 θI hθI Δ] at hI
  obtain ⟨U, hU, hUV⟩ := hI
  exact ⟨Δ, U, hU, (congrArg (D.incl.toLinearMap.baseChange ℂ) hUV).trans hVT⟩

/-- Every original global tested coroot lies in the original prescribed
complexified Cartan through its actual original component inclusions.

Blueprint: unitary_shimura.reductive_level_coroot_set
-/
theorem reductiveLevelCorootSet_subset_complexifiedCartan
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [HasCentralRadical ℝ L]
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution (derivedLieEquiv θ))
    (b : LieSubalgebra ℝ L) [b.IsCartanSubalgebra] :
    reductiveLevelCorootSet θ hθ b ⊆ complexifiedLieSubalgebra b := by
  classical
  intro T hT
  obtain ⟨I, Δ, U, hU, rfl⟩ := exists_component_levelCorootSet_of_mem θ hθ b T hT
  let D := derivedSeries ℝ L 1
  let : IsKilling ℝ D := isKilling_derivedSeries
  let : LieAlgebra.IsSemisimple ℝ D := inferInstance
  let : IsKilling ℝ I.1 := isKilling_ideal I.1
  let bD := b.comap D.incl
  let : bD.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries b
  let bI := bD.comap I.1.incl
  let : bI.IsCartanSubalgebra := isCartanSubalgebra_comap_of_complementary_ideal bD I.1 I.1ᶜ
    (LieSubmodule.isCompl_toSubmodule.mpr (isCompl_compl (x := I.1)))
  let bIC := complexifiedLieSubalgebra bI
  let : bIC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra bI
  let : IsKilling ℂ (ℂ ⊗[ℝ] I.1) := isKilling_complexification
  have hmem : U ∈ bIC := by
    obtain ⟨β, _, hβU⟩ := hU
    rw [← hβU]
    exact (IsKilling.coroot β.1).property
  obtain ⟨hr, hi⟩ := (mem_complexifiedLieSubalgebra_iff bI U).mp hmem
  apply (mem_complexifiedLieSubalgebra_iff b _).mpr
  simp only [complexificationPart_baseChange]
  exact ⟨hr, hi⟩

end Langlands.RealCoveringGroups
