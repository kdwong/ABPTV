import LanglandsLean.RepresentationTheory.RealCoveringGroups.CommutatorPairing
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitTorusCartanFactors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ActualCocharacterSignMap

/-!
# Centre images in the compact and positive Cartan factors

The home entry is `unitary_shimura.associated_root_datum_and_cartan_image`.
Squares in an abelian base lie in the centre image of every central double cover.
Consequently the positive component of an actual real split torus lies in that
image. Factoring the torus into its square-one and positive factors reduces its
centre image to the centre image of the cover of its square-one subgroup.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj Topology commutatorElement

namespace Langlands.RealCoveringGroups

section Algebraic

variable {G E : Type*} [CommGroup G] [Group E]
  (C : RealCoveringGroup.AlgebraicDoubleCover G E)

private theorem kernel_mul_self (x : C.proj.ker) : x * x = 1 := by
  apply Subtype.ext
  rcases (C.kernel_iff x).mp x.property with hx | hx
  · simp [hx]
  · exact (congrArg (fun y : E ↦ y * y) hx).trans C.z_mul_z

private theorem pairing_square_left (x y : G) : commutatorPairing C (x ^ 2) y = 1 := by
  rw [pow_two, commutatorPairing_mul_left]
  exact kernel_mul_self C _

private theorem pairing_square_right (x y : G) : commutatorPairing C x (y ^ 2) = 1 := by
  rw [pow_two, commutatorPairing_mul_right]
  exact kernel_mul_self C _

/-- Every square in the abelian base of a double cover is the image of a central element.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem square_mem_doubleCover_center_image (x : G) :
    x ^ 2 ∈ (Subgroup.center E).map C.proj := by
  rw [map_center_eq_commutatorRadical]
  exact pairing_square_left C x

/-- For a cocharacter evaluated on a real unit, the commutator pairing depends
only on the sign of that unit. At a negative unit it equals its value at `-1`.
At a positive unit it is trivial. -/
theorem commutatorPairing_realUnit (c : ℝˣ →* G) (a : G) (x : ℝˣ) :
    commutatorPairing C a (c x) =
      if (x : ℝ) < 0 then commutatorPairing C a (c (-1)) else 1 := by
  have hs (u : ℝˣ) (hu : 0 < (u : ℝ)) : commutatorPairing C a (c u) = 1 := by
    let v : ℝˣ := Units.mk0 (Real.sqrt (u : ℝ)) (ne_of_gt (Real.sqrt_pos.mpr hu))
    have hv : v ^ 2 = u := by
      apply Units.ext
      simpa only [Units.val_pow_eq_pow_val, v, Units.val_mk0] using Real.sq_sqrt hu.le
    rw [← hv, map_pow]
    exact pairing_square_right C _ _
  split_ifs with hx
  · have hneg : 0 < ((-x : ℝˣ) : ℝ) := neg_pos.mpr hx
    have hx' : (-1 : ℝˣ) * -x = x := by
      apply Units.ext
      change (-1 : ℝ) * -(x : ℝ) = (x : ℝ)
      simp
    rw [← hx', map_mul, commutatorPairing_mul_right, hs _ hneg, mul_one]
  · exact hs x (lt_of_le_of_ne (le_of_not_gt hx) (Units.ne_zero x).symm)

/-- Suppose that the centre of the compact covering Cartan equals the global
centre. If the other Cartan factor has a central lift, the centre of the full
covering Cartan is the product of the global centre and that lifted factor. -/
theorem map_center_preimage_eq_sup_of_cartan_factors
    {G₀ F S : Type*} [Group G₀] [Group F] [Group S]
    (D : RealCoveringGroup.AlgebraicDoubleCover G₀ F)
    (M A : Subgroup G₀) (hMA : M ≤ A) (s : S →* F)
    (hM : (Subgroup.center (D.preimage M)).map (D.preimage M).subtype = Subgroup.center F)
    (hs : s.range ≤ (Subgroup.center (D.preimage A)).map (D.preimage A).subtype)
    (hfactor : ∀ a ∈ A, ∃ m ∈ M, ∃ x : S, m * D.proj (s x) = a) :
    (Subgroup.center (D.preimage A)).map (D.preimage A).subtype =
      Subgroup.center F ⊔ s.range := by
  have hZ : Subgroup.center F ≤ (Subgroup.center (D.preimage A)).map (D.preimage A).subtype := by
    intro z hz
    have hzM : z ∈ (Subgroup.center (D.preimage M)).map (D.preimage M).subtype := hM.symm ▸ hz
    obtain ⟨m, _, rfl⟩ := hzM
    have hmM : D.proj (m : F) ∈ M := m.property
    have hmA : D.proj (m : F) ∈ A := hMA hmM
    let mA : D.preimage A := ⟨(m : F), hmA⟩
    refine ⟨mA, ?_, rfl⟩
    apply Subgroup.mem_center_iff.mpr
    intro y
    exact Subtype.ext ((Subgroup.mem_center_iff.mp hz) (y : F))
  apply le_antisymm _ (sup_le hZ hs)
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨m, hm, x, hmx⟩ := hfactor _ a.property
  obtain ⟨b, hb, hbval⟩ := hs (show s x ∈ s.range from ⟨x, rfl⟩)
  let k := a * b⁻¹
  have hkZ : k ∈ Subgroup.center (D.preimage A) :=
    (Subgroup.center (D.preimage A)).mul_mem ha ((Subgroup.center (D.preimage A)).inv_mem hb)
  have hkM : (k : F) ∈ D.preimage M := by
    change D.proj ((a : F) * (b : F)⁻¹) ∈ M
    rw [map_mul, map_inv, show (b : F) = s x from hbval, ← hmx, mul_inv_cancel_right]
    exact hm
  let km : D.preimage M := ⟨(k : F), hkM⟩
  have hkm : km ∈ Subgroup.center (D.preimage M) := by
    rw [Subgroup.mem_center_iff]
    intro y
    have hyM : D.proj (y : F) ∈ M := y.property
    have hyA : D.proj (y : F) ∈ A := hMA hyM
    let yA : D.preimage A := ⟨(y : F), hyA⟩
    apply Subtype.ext
    exact congrArg (fun z : D.preimage A ↦ (z : F)) ((Subgroup.mem_center_iff.mp hkZ) yA)
  have hk : (k : F) ∈ Subgroup.center F := hM ▸
    (show (k : F) ∈ (Subgroup.center (D.preimage M)).map (D.preimage M).subtype from
      ⟨km, hkm, rfl⟩)
  have he : (k : F) * s x = (a : F) := by
    rw [← hbval]
    change (a : F) * (b : F)⁻¹ * (b : F) = (a : F)
    simp
  rw [show (D.preimage A).subtype a = (a : F) from rfl, ← he]
  have hleft : Subgroup.center F ≤ Subgroup.center F ⊔ s.range := le_sup_left
  have hright : s.range ≤ Subgroup.center F ⊔ s.range := le_sup_right
  exact (Subgroup.center F ⊔ s.range).mul_mem (hleft hk) (hright ⟨x, rfl⟩)

private theorem pairing_preimage (M : Subgroup G) (m n : M) :
    ((commutatorPairing (preimageCover C M) m n : C.preimage M) : E) =
      (commutatorPairing C (m : G) (n : G) : E) := by
  obtain ⟨a, rfl⟩ := (preimageCover C M).surjective m
  obtain ⟨b, rfl⟩ := (preimageCover C M).surjective n
  rw [commutatorPairing_apply_proj]
  change (⁅a, b⁆ : C.preimage M).val =
    (commutatorPairing C (C.proj a) (C.proj b) : E)
  rw [commutatorPairing_apply_proj]
  rfl

private theorem mem_radical_preimage_iff (M P : Subgroup G)
    (hsq : ∀ p : P, ∃ t : G, t ^ 2 = p)
    (hfactor : ∀ x : G, ∃ m : M, ∃ p : P, (m : G) * p = x) (m : M) :
    m ∈ commutatorRadical (preimageCover C M) ↔ (m : G) ∈ commutatorRadical C := by
  have he (n : M) : commutatorPairing (preimageCover C M) m n = 1 ↔
      commutatorPairing C (m : G) (n : G) = 1 := by
    constructor
    · intro h
      apply Subtype.ext
      rw [← pairing_preimage C M m n, h]
      rfl
    · intro h
      apply Subtype.ext
      apply Subtype.ext
      rw [pairing_preimage C M m n, h]
      rfl
  constructor
  · intro hm x
    obtain ⟨n, p, rfl⟩ := hfactor x
    obtain ⟨t, ht⟩ := hsq p
    rw [commutatorPairing_mul_right, (he n).mp (hm n), one_mul, ← ht]
    exact pairing_square_right C m t
  · intro hm n
    exact (he n).mpr (hm n)

/-- When an abelian group is the product of a subgroup and a square-divisible
factor, the centre image of its double cover factors into the restricted centre
image and that square-divisible factor. No centrality assumption is required.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem mem_doubleCover_center_image_iff_factors (M P : Subgroup G)
    (hsq : ∀ p : P, ∃ t : G, t ^ 2 = p)
    (hfactor : ∀ x : G, ∃ m : M, ∃ p : P, (m : G) * p = x) (x : G) :
    x ∈ (Subgroup.center E).map C.proj ↔
      ∃ m : M, m ∈ (Subgroup.center (C.preimage M)).map (C.proj.subgroupComap M) ∧
        ∃ p : P, (m : G) * p = x := by
  have hp (p : P) : (p : G) ∈ commutatorRadical C := by
    obtain ⟨t, ht⟩ := hsq p
    rw [← ht]
    exact pairing_square_left C t
  rw [map_center_eq_commutatorRadical]
  constructor
  · intro hx
    obtain ⟨m, p, hmp⟩ := hfactor x
    have hm : (m : G) ∈ commutatorRadical C := by
      have h := (commutatorRadical C).mul_mem hx ((commutatorRadical C).inv_mem (hp p))
      rw [← hmp, mul_inv_cancel_right] at h
      exact h
    refine ⟨m, ?_, p, hmp⟩
    change m ∈ (Subgroup.center (C.preimage M)).map (preimageCover C M).proj
    rw [map_center_eq_commutatorRadical]
    exact (mem_radical_preimage_iff C M P hsq hfactor m).mpr hm
  · rintro ⟨m, hm, p, rfl⟩
    change m ∈ (Subgroup.center (C.preimage M)).map (preimageCover C M).proj at hm
    rw [map_center_eq_commutatorRadical] at hm
    exact (commutatorRadical C).mul_mem
      ((mem_radical_preimage_iff C M P hsq hfactor m).mp hm) (hp p)

end Algebraic

section RealTorus

local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsTopology
  RealGroupPoints.topologicalGroup

variable (T : Grp (Over S)) (hT : IsSplitTorus ℝ T) [IsAffine T.X.left]
  {E : Type*} [Group E] (C : RealCoveringGroup.AlgebraicDoubleCover (pt ⟶ T.X) E)

include hT

set_option backward.isDefEq.respectTransparency false in
/-- The actual positive component of a real split torus is in the centre image
of every central double cover, since each positive point is a square.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem splitTorus_identityComponent_le_doubleCover_center_image :
    Subgroup.connectedComponentOfOne (pt ⟶ T.X) ≤ (Subgroup.center E).map C.proj := by
  let : CommGroup (pt ⟶ T.X) :=
    { (inferInstance : Group (pt ⟶ T.X)) with mul_comm := realPoints_mul_comm T hT }
  intro x hx
  obtain ⟨y, rfl⟩ := (mem_connectedComponent_one_iff_exists_square T hT x).mp hx
  exact square_mem_doubleCover_center_image C y

set_option backward.isDefEq.respectTransparency false in
/-- The centre image of the covering split Cartan is the product of the centre
image of its covering square-one subgroup and the actual positive component.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem mem_splitTorus_doubleCover_center_image_iff_factors [Smooth (T.X.left ↘ S)]
    (M : Subgroup (pt ⟶ T.X)) (hM : ∀ x, x ∈ M ↔ x ^ 2 = 1) (x : pt ⟶ T.X) :
    x ∈ (Subgroup.center E).map C.proj ↔
      ∃ m : M, m ∈ (Subgroup.center (C.preimage M)).map (C.proj.subgroupComap M) ∧
        ∃ p : Subgroup.connectedComponentOfOne (pt ⟶ T.X),
          (m : pt ⟶ T.X) * p = x := by
  let : CommGroup (pt ⟶ T.X) :=
    { (inferInstance : Group (pt ⟶ T.X)) with mul_comm := realPoints_mul_comm T hT }
  obtain ⟨m, a, _, _, hprod, _, _⟩ := exists_continuous_splitTorus_cartan_factors T hT M hM
  apply mem_doubleCover_center_image_iff_factors C M
  · intro p
    exact (mem_connectedComponent_one_iff_exists_square T hT p).mp p.property
  · intro y
    exact ⟨m y, a y, hprod y⟩

end RealTorus

end Langlands.RealCoveringGroups
