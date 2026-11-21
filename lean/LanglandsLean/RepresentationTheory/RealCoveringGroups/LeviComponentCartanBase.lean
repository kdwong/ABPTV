import LanglandsLean.AlgebraicGroups.RootData.DynkinComponentIdeal
import LanglandsLean.AlgebraicGroups.RootData.IdealCartanRoots
import LanglandsLean.RepresentationTheory.RealCoveringGroups.VanishingCorootBase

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
/-- The roots supported by a Lie ideal are exactly the roots whose
coroots vanish under a functional dominant for the prescribed base.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_dominant_imaginary_corootFunctional_of_ideal
    {D : Type*} [LieRing D] [LieAlgebra ℝ D] [FiniteDimensional ℝ D] [IsKilling ℝ D]
    (a : LieSubalgebra ℝ D) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a D]
    (b : (IsKilling.rootSystem a).Base) (I : LieIdeal ℝ D) :
    ∃ ν : a →ₗ[ℝ] ℂ,
      (∀ i ∈ b.support, 0 ≤ (ν ((IsKilling.rootSystem a).coroot i)).im) ∧
      ∀ i, (ν ((IsKilling.rootSystem a).coroot i)).im = 0 ↔ i ∈ I.rootSet := by
  classical
  let P := IsKilling.rootSystem a
  let ν : a →ₗ[ℝ] ℂ := b.toCoweightBasis.constr ℝ
    (fun i ↦ if (i : a.root) ∈ I.rootSet then 0 else Complex.I)
  have hv (i : a.root) (hi : i ∈ b.support) :
      (ν (P.coroot i)).im = if i ∈ I.rootSet then 0 else 1 := by
    rw [show P.coroot i = b.toCoweightBasis ⟨i, hi⟩ from
      (b.toCoweightBasis_apply ⟨i, hi⟩).symm]
    unfold ν
    rw [Module.Basis.constr_basis]
    by_cases h : i ∈ I.rootSet <;> simp [h]
  have hdom (i : a.root) (hi : i ∈ b.support) : 0 ≤ (ν (P.coroot i)).im := by
    rw [hv i hi]
    split <;> norm_num
  refine ⟨ν, hdom, fun i ↦ ?_⟩
  rw [← Langlands.RealCoveringGroups.coroot_mem_span_vanishing_simple_iff b ν hdom]
  have he : {j : a.root | j ∈ b.support ∧ (ν (P.coroot j)).im = 0} =
      {j : a.root | j ∈ b.support ∧ j ∈ I.rootSet} := by
    ext j
    simp only [Set.mem_ofPred_eq]
    by_cases hj : j ∈ b.support
    · simp [hj, hv j hj]
    · simp [hj]
  change P.coroot i ∈ Submodule.span ℝ
    (P.coroot '' {j : a.root | j ∈ b.support ∧ (ν (P.coroot j)).im = 0}) ↔ i ∈ I.rootSet
  rw [he]
  refine ⟨fun hi ↦ ?_, coroot_mem_span_simpleCoroots_of_mem_rootSet a b I i⟩
  have hle : Submodule.span ℝ (P.coroot '' {j ∈ b.support | j ∈ I.rootSet}) ≤
      I.toSubmodule.comap a.incl.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    exact I.corootSubmodule_le hj.2 (IsKilling.coe_coroot_mem_corootSubmodule j.1)
  by_contra hnot
  have h := I.root_apply_eq_zero_of_notMem_rootSet (hle hi) hnot
  exact two_ne_zero ((IsKilling.root_apply_coroot (a.isNonZero_coe_root i)).symm.trans h)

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
  obtain ⟨ν, hdom, hν⟩ := exists_dominant_imaginary_corootFunctional_of_ideal a b I
  have him : Set.range r = {i | (ν ((IsKilling.rootSystem a).coroot i)).im = 0} :=
    hrange.trans (Set.ext fun i ↦ (hν i).symm)
  obtain ⟨bI, hbI⟩ := exists_base_of_vanishing_coroots b ν hdom r him
    π.dualMap k hli hki hr' hc'
  refine ⟨r, bI, hrange, hbI, hspace, hcor, ?_, fun α x ↦ (hr α (k x)).trans
    (congrArg (fun y ↦ α.1 y) (hπk x))⟩
  intro α β
  rw [IsKilling.rootSystem_pairing_apply, IsKilling.rootSystem_pairing_apply, hr]
  change α.1 ((IsKilling.rootSystem aI).coroot β) =
    α.1 (π ((IsKilling.rootSystem a).coroot (r β)))
  rw [← hc' β, hπk]

set_option backward.isDefEq.respectTransparency false in
/-- The simple Lie ideal indexed by a Dynkin component has a base
whose Cartan matrix is the submatrix on that component.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_componentIdeal_base
    {D : Type*} [LieRing D] [LieAlgebra ℝ D] [FiniteDimensional ℝ D] [IsKilling ℝ D]
    (a : LieSubalgebra ℝ D) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a D]
    (b : (IsKilling.rootSystem a).Base) (i : b.support) :
    let P := IsKilling.rootSystem a
    let C : Set b.support := {j | Relation.EqvGen
      (fun (x y : b.support) ↦ x ≠ y ∧ P.pairing x y ≠ 0) i j}
    ∃ (I : LieIdeal ℝ D), IsAtom I ∧
      (∀ j : b.support, (j : a.root) ∈ I.rootSet ↔ j ∈ C) ∧
      let : IsKilling ℝ I := Langlands.RealCoveringGroups.isKilling_ideal I
      let aI := a.comap I.incl
      let : aI.IsCartanSubalgebra :=
        Langlands.RealCoveringGroups.isCartanSubalgebra_comap_of_complementary_ideal a I Iᶜ
          (LieSubmodule.isCompl_toSubmodule.mpr (isCompl_compl (x := I)))
      let : IsTriangularizable ℝ aI I := isTriangularizable_comap_ideal a I
      ∃ (r : aI.root ↪ a.root) (bI : (IsKilling.rootSystem aI).Base) (s : C ≃ bI.support),
        (∀ j : C, r (s j : aI.root) = (j.1 : a.root)) ∧
        ∀ j k : C, bI.cartanMatrix (s j) (s k) = b.cartanMatrix j.1 k.1 := by
  classical
  intro P C
  obtain ⟨I, hI, hC⟩ := exists_atom_rootSet_eq_dynkinComponent a b i
  let : IsKilling ℝ I := Langlands.RealCoveringGroups.isKilling_ideal I
  let aI := a.comap I.incl
  let hIJ : IsCompl I.toSubmodule Iᶜ.toSubmodule :=
    LieSubmodule.isCompl_toSubmodule.mpr (isCompl_compl (x := I))
  let : aI.IsCartanSubalgebra :=
    Langlands.RealCoveringGroups.isCartanSubalgebra_comap_of_complementary_ideal a I Iᶜ hIJ
  let : IsTriangularizable ℝ aI I := isTriangularizable_comap_ideal a I
  obtain ⟨r, bI, hr, hbI, _, _, hp, _⟩ := exists_complementaryIdeal_base a b I Iᶜ hIJ
  let t : bI.support → C := fun x ↦
    ⟨⟨r x.1, (hbI x.1).mp x.2⟩, (hC ⟨r x.1, (hbI x.1).mp x.2⟩).mp
      (hr ▸ Set.mem_range_self x.1)⟩
  have hti : Function.Injective t := fun x y h ↦ Subtype.ext (r.injective
    (congrArg (fun z : C ↦ (z.1 : a.root)) h))
  have hts : Function.Surjective t := by
    intro j
    obtain ⟨x, hx⟩ : (j.1 : a.root) ∈ Set.range r := hr.symm ▸ (hC j.1).mpr j.2
    exact ⟨⟨x, (hbI x).mpr (hx.symm ▸ j.1.2)⟩, Subtype.ext (Subtype.ext hx)⟩
  let s := (Equiv.ofBijective t ⟨hti, hts⟩).symm
  have hs (j : C) : r (s j : aI.root) = (j.1 : a.root) :=
    congrArg (fun z : C ↦ (z.1 : a.root)) (s.symm_apply_apply j)
  refine ⟨I, hI, hC, r, bI, s, hs, fun j k ↦ ?_⟩
  apply Int.cast_injective (α := ℝ)
  rw [show ((bI.cartanMatrix (s j) (s k) : ℤ) : ℝ) = (IsKilling.rootSystem aI).pairing (s j) (s k)
      from RootPairing.Base.algebraMap_cartanMatrixIn_apply ℤ bI (s j) (s k),
    show ((b.cartanMatrix j.1 k.1 : ℤ) : ℝ) = P.pairing j.1 k.1
      from RootPairing.Base.algebraMap_cartanMatrixIn_apply ℤ b j.1 k.1,
    hp, hs, hs]

end Langlands.RootData
