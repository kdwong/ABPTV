import LanglandsLean.AlgebraicGroups.RootData.DynkinComponentIdeal
import LanglandsLean.AlgebraicGroups.RootData.IdealCartanRoots
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.VanishingCorootBase

/-! # Intrinsic Cartan bases of the simple ideals of a Levi -/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RootData

set_option backward.isDefEq.respectTransparency false in
/-- The coroots of a Lie ideal lie in the span of the simple coroots
of that ideal, in the prescribed ambient Cartan.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem coroot_mem_span_simpleCoroots_of_mem_rootSet
    {D : Type*} [LieRing D] [LieAlgebra ℝ D] [FiniteDimensional ℝ D] [IsKilling ℝ D]
    (a : LieSubalgebra ℝ D) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a D]
    (b : (IsKilling.rootSystem a).Base) (I : LieIdeal ℝ D)
    (α : a.root) (hα : α ∈ I.rootSet) :
    (IsKilling.rootSystem a).coroot α ∈ Submodule.span ℝ
      ((IsKilling.rootSystem a).coroot '' {i ∈ b.support | i ∈ I.rootSet}) := by
  let P := IsKilling.rootSystem a
  let V := Submodule.span ℝ (P.coroot '' {i ∈ b.support | i ∈ I.rootSet})
  suffices h : ∀ α : a.root, α ∈ I.rootSet → P.coroot α ∈ V from h α hα
  intro β
  refine b.induction_reflect β (p := fun j ↦ j ∈ I.rootSet → P.coroot j ∈ V) ?_ ?_ ?_
  · intro i hi hir
    rw [P.coroot_reflectionPerm, P.coreflection_apply_self]
    exact V.neg_mem (hi ((I.reflectionPerm_mem_rootSet_iff i i).mp hir))
  · intro i hi hiI
    exact Submodule.subset_span ⟨i, ⟨hi, hiI⟩, rfl⟩
  · intro i j hi hj hir
    have hiI : i ∈ I.rootSet := (I.reflectionPerm_mem_rootSet_iff i j).mp hir
    rw [P.coroot_reflectionPerm, P.coreflection_apply_coroot]
    apply V.sub_mem (hi hiI)
    by_cases hjI : j ∈ I.rootSet
    · exact V.smul_mem _ (Submodule.subset_span ⟨j, ⟨hj, hjI⟩, rfl⟩)
    · have hz : P.pairing j i = 0 :=
        P.pairing_eq_zero_iff.mpr (I.rootSet_apply_coroot_eq_zero_of_notMem_rootSet hiI hjI)
      rw [hz, zero_smul]
      exact V.zero_mem

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The intrinsic roots of a complementary ideal admit a base given by
the ambient simple roots whose root spaces lie in the ideal. Under this
identification the root-coroot pairings are the ambient pairings.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_complementaryIdeal_base
    {D : Type*} [LieRing D] [LieAlgebra ℝ D] [FiniteDimensional ℝ D] [IsKilling ℝ D]
    (a : LieSubalgebra ℝ D) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a D]
    (b : (IsKilling.rootSystem a).Base) (I J : LieIdeal ℝ D)
    (hIJ : IsCompl I.toSubmodule J.toSubmodule) [IsKilling ℝ I] :
    let aI := a.comap I.incl
    let : aI.IsCartanSubalgebra :=
      Langlands.RealCoveringGroups.isCartanSubalgebra_comap_of_complementary_ideal a I J hIJ
    let : IsTriangularizable ℝ aI I := isTriangularizable_comap_ideal a I
    ∃ (r : aI.root ↪ a.root) (bI : (IsKilling.rootSystem aI).Base),
      Set.range r = I.rootSet ∧
      (∀ α, α ∈ bI.support ↔ r α ∈ b.support) ∧
      (∀ α, (rootSpace a ((r α).1 : a → ℝ) : Set D) =
        ((↑) : I → D) '' (rootSpace aI (α.1 : aI → ℝ) : Set I)) ∧
      (∀ α, ((IsKilling.coroot (r α).1 : a) : D) =
        (((IsKilling.coroot α.1 : aI) : I) : D)) ∧
      (∀ α β, (IsKilling.rootSystem aI).pairing α β = (IsKilling.rootSystem a).pairing (r α) (r β)) ∧
      ∀ (α : aI.root) (x : aI), (r α).1 ⟨x.1.1, x.2⟩ = α.1 x := by
  classical
  intro aI _ _
  obtain ⟨π, r, hπ, hr, hspace, hcor⟩ := exists_rootEmbedding_of_complementary_ideal a I J hIJ
  have hrange : Set.range r = I.rootSet := by
    ext α
    constructor
    · rintro ⟨β, rfl⟩ X hX
      obtain ⟨Y, _, rfl⟩ := (Set.ext_iff.mp (hspace β) X).mp hX
      exact Y.property
    · intro hα
      obtain ⟨X, hX, hXne⟩ := α.1.exists_ne_zero
      let XI : I := ⟨X, hα hX⟩
      let χ : aI → ℝ := fun H ↦ α.1 ⟨H.1, H.2⟩
      have hXI : XI ∈ weightSpace I χ := by
        apply (mem_weightSpace _ _).mpr
        intro H
        apply Subtype.ext
        exact IsKilling.lie_eq_smul_of_mem_rootSpace hX ⟨H.1, H.2⟩
      have hc : ((IsKilling.coroot α.1 : a) : D) ∈ I :=
        I.corootSubmodule_le hα (IsKilling.coe_coroot_mem_corootSubmodule α.1)
      let C : aI := ⟨⟨IsKilling.coroot α.1, hc⟩, (IsKilling.coroot α.1).property⟩
      have hχ : χ ≠ 0 := by
        intro hz
        have h := congrFun hz C
        change α.1 (IsKilling.coroot α.1) = 0 at h
        exact two_ne_zero ((IsKilling.root_apply_coroot (a.isNonZero_coe_root α)).symm.trans h)
      have hw : genWeightSpace I χ ≠ ⊥ := by
        intro hz
        have h := weightSpace_le_genWeightSpace I χ hXI
        rw [hz] at h
        exact hXne (congrArg Subtype.val h)
      let β : aI.root := ⟨⟨χ, hw⟩, by exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩⟩
      have hXr : X ∈ rootSpace a ((r β).1 : a → ℝ) :=
        (Set.ext_iff.mp (hspace β) X).mpr ⟨XI, weightSpace_le_genWeightSpace I χ hXI, rfl⟩
      refine ⟨β, Subtype.ext (Weight.ext (fun H ↦ ?_))⟩
      exact smul_left_injective ℝ hXne
        ((IsKilling.lie_eq_smul_of_mem_rootSpace hXr H).symm.trans
          (IsKilling.lie_eq_smul_of_mem_rootSpace hX H))
  let k : aI →ₗ[ℝ] a :=
    { toFun := fun H ↦ ⟨H.1, H.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hki : Function.Injective k := fun X Y h ↦
    Subtype.ext (Subtype.ext (congrArg (fun H : a ↦ (H : D)) h))
  have hπk (X : aI) : π (k X) = X := hπ X
  have hli : Function.Injective π.dualMap := by
    intro x y hxy
    ext X
    have h := DFunLike.congr_fun hxy (k X)
    change x (π (k X)) = y (π (k X)) at h
    simpa only [hπk] using h
  have hr' (α : aI.root) : π.dualMap ((IsKilling.rootSystem aI).root α) =
      (IsKilling.rootSystem a).root (r α) :=
    LinearMap.ext fun X ↦ (hr α X).symm
  have hc' (α : aI.root) : k ((IsKilling.rootSystem aI).coroot α) =
      (IsKilling.rootSystem a).coroot (r α) :=
    Subtype.ext (hcor α).symm
  obtain ⟨bI, hbI⟩ := exists_base_of_coroots_in_span b r π.dualMap k hli hki hr' hc' (by
    intro α
    rw [hrange]
    exact coroot_mem_span_simpleCoroots_of_mem_rootSet a b I _ (hrange ▸ Set.mem_range_self α))
  refine ⟨r, bI, hrange, hbI, hspace, hcor, ?_, fun α x ↦ (hr α (k x)).trans
    (congrArg (fun y ↦ α.1 y) (hπk x))⟩
  intro α β
  rw [IsKilling.rootSystem_pairing_apply, IsKilling.rootSystem_pairing_apply, hr]
  change α.1 ((IsKilling.rootSystem aI).coroot β) =
    α.1 (π ((IsKilling.rootSystem a).coroot (r β)))
  rw [← hc' β, hπk]

end Langlands.RootData
