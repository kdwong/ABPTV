import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.ImaginaryParameterCentralizer

/-! # The split Cartan and the centre of the imaginary-parameter Levi -/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
  (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
  (ν : a →ₗ[ℝ] ℂ)

set_option quotPrecheck false in
local notation "Selected" => {α : a.root // (ν (IsKilling.coroot α.val)).im = 0}

/-- The common kernel of the roots of the imaginary-parameter Levi.

Blueprint: harish_chandra.cartan_and_roots, unitary_shimura.imaginary_levi_cartan
-/
def imaginaryLeviCenterCartan : Submodule ℝ a :=
  ⨅ α : Selected, LinearMap.ker (α.val.val : a →ₗ[ℝ] ℝ)

omit [IsTriangularizable ℝ a L] in
private theorem cartan_lie_eq_zero (x y : a) : ⁅(x : L), (y : L)⁆ = 0 :=
  congrArg Subtype.val (trivial_lie_zero a a x y)

omit [IsTriangularizable ℝ a L] in
private theorem cartan_le_imaginaryParameterCentralizer :
    a.toSubmodule ≤ (imaginaryParameterCentralizer a ν).toSubmodule := by
  intro x hx
  exact cartan_lie_eq_zero a (imaginaryParameterElement a ν) ⟨x, hx⟩

private def imaginaryCentralizerWeightModule : LieSubmodule ℝ a L where
  toSubmodule := (imaginaryParameterCentralizer a ν).toSubmodule
  lie_mem := by
    intro x y hy
    change ⁅(imaginaryParameterElement a ν : L), ⁅(x : L), y⁆⁆ = 0
    change ⁅(imaginaryParameterElement a ν : L), y⁆ = 0 at hy
    rw [leibniz_lie, cartan_lie_eq_zero a (imaginaryParameterElement a ν) x, hy,
      zero_lie, lie_zero, add_zero]

/-- The Lie centralizer is the sum of the original Cartan and the root
spaces for the roots whose coroots are annihilated by the imaginary part.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem imaginaryParameterCentralizer_toSubmodule :
    (imaginaryParameterCentralizer a ν).toSubmodule =
      a.toSubmodule ⊔ ⨆ α : Selected, (rootSpace a α.val.val).toSubmodule := by
  classical
  refine le_antisymm ?_ (sup_le (cartan_le_imaginaryParameterCentralizer a ν) ?_)
  · change (imaginaryCentralizerWeightModule a ν).toSubmodule ≤ _
    have hd := congrArg LieSubmodule.toSubmodule
      (eq_iSup_inf_genWeightSpace (N := imaginaryCentralizerWeightModule a ν))
    rw [hd, LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun χ x hx ↦ ?_
    change x ∈ (imaginaryParameterCentralizer a ν).toSubmodule ∧ x ∈ rootSpace a χ at hx
    by_cases hχ : χ.IsZero
    · have hz : (χ : a → ℝ) = 0 := (Weight.coe_eq_zero_iff χ).mpr hχ
      have hx' := hx.2
      rw [hz, rootSpace_zero_eq] at hx'
      exact Submodule.mem_sup_left hx'
    · by_cases hx₀ : x = 0
      · rw [hx₀]
        exact Submodule.zero_mem _
      · have hreal := (mem_imaginaryParameterCentralizer_iff a ν χ hχ hx.2 hx₀).mp hx.1
        let α : Selected := ⟨⟨χ, by simpa [LieSubalgebra.root] using hχ⟩, hreal⟩
        exact Submodule.mem_sup_right
          ((le_iSup (fun β : Selected ↦ (rootSpace a β.val.val).toSubmodule) α) hx.2)
  · exact iSup_le fun α ↦ (rootSpace_le_imaginaryParameterCentralizer_iff
      a ν α.val.val (LieSubalgebra.isNonZero_coe_root α.val)).mpr α.property

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- Intersecting the split Borel with the imaginary-parameter centralizer
retains the Cartan and exactly the positive root spaces in the centralizer.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem borel_inf_imaginaryParameterCentralizer_toSubmodule
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (ν : a →ₗ[ℝ] ℂ) (H : a) (hH : ∀ α : a.root, α.1 H ≠ 0)
    (b : LieSubalgebra ℝ L)
    (hb : b.toSubmodule = a.toSubmodule ⊔
      ⨆ α : {α : a.root // 0 < α.1 H}, (rootSpace a α.1.1).toSubmodule) :
    (b ⊓ imaginaryParameterCentralizer a ν).toSubmodule = a.toSubmodule ⊔
      ⨆ α : {α : a.root // 0 < α.1 H ∧ (ν (IsKilling.coroot α.1)).im = 0},
        (rootSpace a α.1.1).toSubmodule := by
  classical
  let q := b ⊓ imaginaryParameterCentralizer a ν
  let S := a.toSubmodule ⊔
    ⨆ α : {α : a.root // 0 < α.1 H ∧ (ν (IsKilling.coroot α.1)).im = 0},
      (rootSpace a α.1.1).toSubmodule
  have hab : a ≤ b := by
    intro X hX
    change X ∈ b.toSubmodule
    rw [hb]
    exact Submodule.mem_sup_left hX
  have haq : a ≤ q := fun X hX ↦ ⟨hab hX, cartan_le_imaginaryParameterCentralizer a ν hX⟩
  let Q : LieSubmodule ℝ a L :=
    { toSubmodule := q.toSubmodule
      lie_mem := fun {X Y} hY ↦ q.lie_mem (haq X.property) hY }
  change Q.toSubmodule = S
  refine le_antisymm ?_ (sup_le haq ?_)
  · have hdecomp := congrArg LieSubmodule.toSubmodule (eq_iSup_inf_genWeightSpace (N := Q))
    rw [hdecomp, LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun χ X hX ↦ ?_
    change X ∈ q ∧ X ∈ rootSpace a χ at hX
    by_cases hz : χ.IsZero
    · have hX0 := hX.2
      rw [(Weight.coe_eq_zero_iff χ).mpr hz, rootSpace_zero_eq] at hX0
      exact Submodule.mem_sup_left hX0
    · by_cases hX0 : X = 0
      · rw [hX0]
        exact S.zero_mem
      let α : a.root := ⟨χ, by simpa [LieSubalgebra.root] using hz⟩
      have hreal := (mem_imaginaryParameterCentralizer_iff a ν χ hz hX.2 hX0).mp hX.1.2
      have hp : 0 < α.1 H := by
        by_contra hn
        have hneg : α.1 H < 0 := lt_of_le_of_ne (le_of_not_gt hn) (hH α)
        let U (η : a → ℝ) := (rootSpace a η).toSubmodule
        let P : Set (a → ℝ) := {η | 0 ≤ η H}
        let M : Set (a → ℝ) := {η | η H < 0}
        have hd : Disjoint (⨆ η ∈ P, U η) (⨆ η ∈ M, U η) :=
          (LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace ℝ a L)).disjoint_biSup_biSup
            (Set.disjoint_left.mpr fun η hp hm ↦ (not_lt_of_ge (show 0 ≤ η H from hp)) (show η H < 0 from hm))
        have hbP : b.toSubmodule ≤ ⨆ η ∈ P, U η := by
          rw [hb]
          refine sup_le ?_ (iSup_le fun β ↦ ?_)
          · have ha0 : a.toSubmodule = U 0 := by
              change a.toSubmodule = (rootSpace a 0).toSubmodule
              rw [rootSpace_zero_eq]
              rfl
            rw [ha0]
            exact le_iSup₂ (f := fun η (_ : η ∈ P) ↦ U η) 0 (by change (0 : ℝ) ≤ 0; exact le_rfl)
          · exact le_iSup₂ (f := fun η (_ : η ∈ P) ↦ U η) β.1.1 (le_of_lt β.2)
        have hXM := (le_iSup₂ (f := fun η (_ : η ∈ M) ↦ U η) (χ : a → ℝ) hneg) hX.2
        exact hX0 (Submodule.disjoint_def.mp hd X (hbP hX.1.1) hXM)
      exact Submodule.mem_sup_right
        ((le_iSup (fun β : {α : a.root // 0 < α.1 H ∧ (ν (IsKilling.coroot α.1)).im = 0} ↦
          (rootSpace a β.1.1).toSubmodule) ⟨α, hp, hreal⟩) hX.2)
  · refine iSup_le fun α X hX ↦ ⟨?_, ?_⟩
    · change X ∈ b.toSubmodule
      rw [hb]
      exact Submodule.mem_sup_right
        ((le_iSup (fun β : {α : a.root // 0 < α.1 H} ↦
          (rootSpace a β.1.1).toSubmodule) ⟨α.1, α.2.1⟩) hX)
    · exact (rootSpace_le_imaginaryParameterCentralizer_iff a ν α.1.1
        (a.isNonZero_coe_root α.1)).mpr α.2.2 hX

/-- The common root kernel is exactly the intersection of the center of the
Lie centralizer with the original Cartan.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem mem_imaginaryLeviCenterCartan_iff (x : a) :
    x ∈ imaginaryLeviCenterCartan a ν ↔
      ∀ y ∈ imaginaryParameterCentralizer a ν, ⁅(x : L), y⁆ = 0 := by
  classical
  simp only [imaginaryLeviCenterCartan, Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · intro hx
    have hs : (imaginaryParameterCentralizer a ν).toSubmodule ≤
        LinearMap.ker (LieModule.toEnd ℝ a L x) := by
      rw [imaginaryParameterCentralizer_toSubmodule]
      refine sup_le (fun y hy ↦ ?_) (iSup_le fun α y hy ↦ ?_)
      · exact cartan_lie_eq_zero a x ⟨y, hy⟩
      · change ⁅x, y⁆ = 0
        rw [IsKilling.lie_eq_smul_of_mem_rootSpace hy x]
        have he : α.val.val x = 0 := hx α
        rw [he, zero_smul]
    exact fun y hy ↦ hs hy
  · intro hx α
    let χ := α.val.val
    have hne : rootSpace a χ ≠ ⊥ := χ.genWeightSpace_ne_bot
    by_contra hχ
    apply hne
    rw [LieSubmodule.eq_bot_iff]
    intro y hy
    have hy' := (rootSpace_le_imaginaryParameterCentralizer_iff a ν χ
      (LieSubalgebra.isNonZero_coe_root α.val)).mpr α.property hy
    have he := hx y hy'
    change ⁅x, y⁆ = 0 at he
    rw [IsKilling.lie_eq_smul_of_mem_rootSpace hy x, smul_eq_zero] at he
    exact he.resolve_left hχ

set_option backward.isDefEq.respectTransparency false in
/-- A split-Cartan equivalence with matching nonzero root and coroot scaling
identifies the central Cartans of the imaginary-parameter Levis and preserves
the purely imaginary central parameter condition.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem imaginaryLeviCenterCartan_map_and_purelyImaginary_iff
    {L' : Type*} [LieRing L'] [LieAlgebra ℝ L'] [FiniteDimensional ℝ L'] [IsKilling ℝ L']
    (b : LieSubalgebra ℝ L') [b.IsCartanSubalgebra] [IsTriangularizable ℝ b L']
    (D : b ≃ₗ[ℝ] a) (e : b.root ≃ a.root)
    (c d : b.root → ℝ) (hc : ∀ β, 0 < c β) (hd : ∀ β, d β ≠ 0)
    (hcoroot : ∀ β : b.root, D (IsKilling.coroot β.val) = c β • IsKilling.coroot (e β).val)
    (hroot : ∀ β : b.root, ∀ x : b, (e β).val (D x) = d β * β.val x) :
    let Z := imaginaryLeviCenterCartan a ν
    let Z' := imaginaryLeviCenterCartan b (ν.comp D.toLinearMap)
    Z'.map D.toLinearMap = Z ∧
      ((∀ x ∈ Z', ((ν.comp D.toLinearMap) x).re = 0) ↔ ∀ y ∈ Z, (ν y).re = 0) := by
  intro Z Z'
  have hs (β : b.root) : ((ν.comp D.toLinearMap) (IsKilling.coroot β.val)).im = 0 ↔
      (ν (IsKilling.coroot (e β).val)).im = 0 :=
    im_transpose_coroot_eq_zero_iff ν D.toLinearMap _ _ _ (hc β) (hcoroot β)
  have hmem (x : b) : x ∈ Z' ↔ D x ∈ Z := by
    simp only [Z', Z, imaginaryLeviCenterCartan, Submodule.mem_iInf, LinearMap.mem_ker]
    constructor
    · intro hx α
      obtain ⟨β, hβ⟩ := e.surjective α.val
      have hv := hx ⟨β, (hs β).mpr (hβ.symm ▸ α.property)⟩
      change β.val x = 0 at hv
      change α.val.val (D x) = 0
      rw [← hβ]
      rw [hroot, hv, mul_zero]
    · intro hx β
      have hv := hx ⟨e β.val, (hs β.val).mp β.property⟩
      change (e β.val).val (D x) = 0 at hv
      rw [hroot] at hv
      exact (mul_eq_zero.mp hv).resolve_left (hd β.val)
  have hmap : Z'.map D.toLinearMap = Z := by
    ext y
    obtain ⟨x, rfl⟩ := D.surjective y
    rw [← hmem, Submodule.mem_map]
    constructor
    · rintro ⟨z, hz, he⟩
      exact D.injective he ▸ hz
    · exact fun hx ↦ ⟨x, hx, rfl⟩
  refine ⟨hmap, ?_⟩
  constructor
  · intro hz y hy
    obtain ⟨x, rfl⟩ := D.surjective y
    exact hz x ((hmem x).mpr hy)
  · exact fun hz x hx ↦ hz (D x) ((hmem x).mp hx)

/-- The full center of the imaginary-parameter Lie centralizer is the
image of the common root kernel in the original Cartan.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem imaginaryParameterCentralizer_center_iff (x : L) :
    (∀ y ∈ imaginaryParameterCentralizer a ν, ⁅x, y⁆ = 0) ↔
      ∃ z : a, z ∈ imaginaryLeviCenterCartan a ν ∧ (z : L) = x := by
  constructor
  · intro hx
    have ha : x ∈ a := by
      have hn : x ∈ a.normalizer := (a.mem_normalizer_iff x).mpr fun y hy ↦ by
        rw [hx y (cartan_le_imaginaryParameterCentralizer a ν hy)]
        exact a.zero_mem
      simpa only [LieSubalgebra.IsCartanSubalgebra.self_normalizing] using hn
    exact ⟨⟨x, ha⟩, (mem_imaginaryLeviCenterCartan_iff a ν ⟨x, ha⟩).mpr hx, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact (mem_imaginaryLeviCenterCartan_iff a ν z).mp hz

/-- The original Cartan included in the imaginary-parameter centralizer.

Blueprint: harish_chandra.cartan_and_roots, unitary_shimura.imaginary_levi_cartan
-/
def cartanInImaginaryCentralizer :
    a →ₗ[ℝ] imaginaryParameterCentralizer a ν :=
  a.toSubmodule.subtype.codRestrict (imaginaryParameterCentralizer a ν).toSubmodule
    (fun x ↦ cartan_le_imaginaryParameterCentralizer a ν x.property)

end Langlands.RealCoveringGroups
