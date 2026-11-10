import LanglandsLean.AlgebraicGroups.RootData.IdealCartanRoots
import Mathlib.Algebra.Lie.Weights.IsSimple

/-!
# The unique original simple ideal supporting a root

Home node: root_data.root_simple_ideal.
The root spaces and ideals are those of the prescribed original algebra.
Draft: verification is deferred until all remaining proofs are written.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open LieAlgebra LieModule
open scoped Classical

namespace Langlands.RootData

variable {F D : Type*} [Field F] [CharZero F] [LieRing D] [LieAlgebra F D]
  [FiniteDimensional F D] [LieAlgebra.IsSemisimple F D] [IsKilling F D]
  (a : LieSubalgebra F D) [a.IsCartanSubalgebra] [IsTriangularizable F a D]

private theorem bracket_eq_zero_of_complementary_ideals
    (I J : LieIdeal F D) (hIJ : IsCompl I.toSubmodule J.toSubmodule)
    (X : I) (Y : J) : ⁅(X : D), (Y : D)⁆ = 0 := by
  apply hIJ.disjoint.le_bot
  exact ⟨lie_mem_left F D I X Y X.property, lie_mem_right F D J X Y Y.property⟩

private theorem exists_nonzero_atomic_projection (X : D) (hX : X ∉ center F D) :
    ∃ I : LieIdeal F D, IsAtom I ∧ X ∉ Iᶜ := by
  by_contra! h
  have hcentral (Y : D) : ⁅Y, X⁆ = 0 := by
    let N := (LieAlgebra.ad F D X).ker
    have hle (I : LieIdeal F D) (hI : IsAtom I) : I.toSubmodule ≤ N := by
      intro Y hY
      change ⁅X, Y⁆ = 0
      have hcomp : IsCompl I.toSubmodule Iᶜ.toSubmodule :=
        LieSubmodule.isCompl_toSubmodule.mpr (isCompl_compl (x := I))
      have hz : ⁅Y, X⁆ = 0 :=
        bracket_eq_zero_of_complementary_ideals I Iᶜ hcomp ⟨Y, hY⟩ ⟨X, h I hI⟩
      rw [← lie_skew X Y, hz, neg_zero]
    have htop : (⊤ : LieIdeal F D).toSubmodule ≤ N := by
      rw [← LieAlgebra.IsSemisimple.sSup_atoms_eq_top (R := F) (L := D),
        LieSubmodule.sSup_toSubmodule_eq_iSup]
      exact iSup_le fun I ↦ iSup_le fun hI ↦ hle I hI
    have hY : ⁅X, Y⁆ = 0 := htop Submodule.mem_top
    rw [← lie_skew Y X, hY, neg_zero]
  exact hX ((mem_maxTrivSubmodule F D D X).mpr hcentral)

/-- A root space lies in exactly one original minimal nonzero ideal.

Blueprint: root_data.root_simple_ideal
-/
theorem exists_unique_atomic_ideal_rootSpace_le (α : a.root) :
    ∃! I : LieIdeal F D,
      IsAtom I ∧ (rootSpace a (α.1 : a → F)).toSubmodule ≤ I.toSubmodule := by
  classical
  obtain ⟨X, hX, hXne⟩ := α.1.exists_ne_zero
  have hnotcentral : X ∉ center F D := by
    intro hcentral
    obtain ⟨H, hH⟩ : ∃ H : a, α.1 H ≠ 0 := by
      by_contra! hz
      exact a.isNonZero_coe_root α (funext hz)
    have hzero : ⁅(H : D), X⁆ = 0 :=
      (mem_maxTrivSubmodule F D D X).mp hcentral H
    have hv := IsKilling.lie_eq_smul_of_mem_rootSpace hX H
    change ⁅(H : D), X⁆ = α.1 H • X at hv
    rw [hzero] at hv
    exact hH ((smul_eq_zero.mp hv.symm).resolve_right hXne)
  obtain ⟨I, hI, hnot⟩ := exists_nonzero_atomic_projection X hnotcentral
  have hcomp : IsCompl I.toSubmodule Iᶜ.toSubmodule :=
    LieSubmodule.isCompl_toSubmodule.mpr (isCompl_compl (x := I))
  obtain ⟨e, _, he⟩ :=
    Langlands.RealCoveringGroups.exists_lieEquiv_prod_of_isCompl_ideals I Iᶜ hcomp
  let p := (LieHom.fst F I (↥(Iᶜ))).comp e.symm.toLieHom
  let q := (LieHom.snd F I (↥(Iᶜ))).comp e.symm.toLieHom
  have hsum (Y : D) : (p Y : D) + (q Y : D) = Y := by
    rw [← he]
    exact e.apply_symm_apply Y
  have hp (Y : I) : p (Y : D) = Y := by
    have heY : e (Y, 0) = (Y : D) := by rw [he]; simp
    change (e.symm (Y : D)).1 = Y
    rw [← heY, e.symm_apply_apply]
  have hpX : p X ≠ 0 := by
    intro hz
    have hXq : X = (q X : D) := by simpa only [hz, Submodule.coe_zero, zero_add] using
      (hsum X).symm
    exact hnot (hXq.symm ▸ (q X).property)
  have hpbr (H Y : D) : (p ⁅H, Y⁆ : D) = ⁅H, (p Y : D)⁆ := by
    calc
      (p ⁅H, Y⁆ : D) = ((⁅p H, p Y⁆ : I) : D) := congrArg Subtype.val (p.map_lie H Y)
      _ = ⁅(p H : D) + (q H : D), (p Y : D)⁆ := by
        rw [add_lie, ← lie_skew (q H : D) (p Y : D),
          bracket_eq_zero_of_complementary_ideals I Iᶜ hcomp, neg_zero, add_zero]
        rfl
      _ = ⁅H, (p Y : D)⁆ := by rw [hsum H]
  have hpXroot : (p X : D) ∈ rootSpace a (α.1 : a → F) := by
    apply (mem_lieRootSpace_iff a (α.1 : a → F) (p X : D)).mpr
    intro H
    have hv := IsKilling.lie_eq_smul_of_mem_rootSpace hX H
    change ⁅(H : D), X⁆ = α.1 H • X at hv
    rw [← hpbr, hv]
    exact congrArg (fun Z : I ↦ (Z : D)) (p.map_smul (α.1 H) X)
  have hpXne : (p X : D) ≠ 0 := fun h ↦ hpX (Subtype.ext h)
  have hspace : (rootSpace a (α.1 : a → F)).toSubmodule ≤ I.toSubmodule := by
    intro Y hY
    obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' ⟨(p X : D), hpXroot⟩
      (fun hz ↦ hpXne (congrArg
        (fun Z : rootSpace a (α.1 : a → F) ↦ (Z : D)) hz))).mp
        (IsKilling.finrank_rootSpace_eq_one α.1 (a.isNonZero_coe_root α)) ⟨Y, hY⟩
    have heq : r • (p X : D) = Y := congrArg Subtype.val hr
    exact heq ▸ I.smul_mem r (p X).property
  refine ⟨I, ⟨hI, hspace⟩, ?_⟩
  intro J hJ
  by_contra hJI
  have hd : Disjoint J I := hJ.1.disjoint_of_ne hI hJI
  exact hXne (hd.le_bot ⟨hJ.2 hX, hspace hX⟩)

end Langlands.RootData
