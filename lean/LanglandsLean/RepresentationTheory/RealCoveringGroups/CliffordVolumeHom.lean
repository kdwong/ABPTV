import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum

/-! # The volume eigenspaces and the Hom spaces between half-spin modules

With respect to an involution, a linear map between two of its
eigenspaces extends by first projecting onto its source eigenspace.
The extended operator is characterized by its eigenvalues for right
and left multiplication by the involution. This characterization
transports through the Clifford algebra realization on exterior space.
-/

noncomputable section

open Module LinearMap

namespace Langlands.RealCoveringGroups

variable {A B V : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
  [AddCommGroup V] [Module ℂ V]

/-- The subspace on which right multiplication by the volume acts by
the source sign, and left multiplication acts by the target sign. -/
def volumeHomSubmodule (ω : A) (ε γ : ℂ) : Submodule ℂ A :=
  Module.End.eigenspace (LinearMap.mulRight ℂ ω) ε ⊓
    Module.End.eigenspace (LinearMap.mulLeft ℂ ω) γ

theorem mem_volumeHomSubmodule (ω : A) (ε γ : ℂ) (x : A) :
    x ∈ volumeHomSubmodule ω ε γ ↔ x * ω = ε • x ∧ ω * x = γ • x := by
  rw [volumeHomSubmodule, Submodule.mem_inf, Module.End.mem_eigenspace_iff,
    Module.End.mem_eigenspace_iff]
  rfl

private def volumeHomSubmoduleEquiv (F : A ≃ₐ[ℂ] B) (ω : A) (ε γ : ℂ) :
    ↥(volumeHomSubmodule ω ε γ) ≃ₗ[ℂ] ↥(volumeHomSubmodule (F ω) ε γ) :=
  let h (x : A) : F x ∈ volumeHomSubmodule (F ω) ε γ ↔ x ∈ volumeHomSubmodule ω ε γ := by
    rw [mem_volumeHomSubmodule, mem_volumeHomSubmodule]
    simp only [← map_mul, ← map_smul, F.injective.eq_iff]
  { toFun := fun x ↦ ⟨F x.val, (h x.val).mpr x.property⟩
    invFun := fun y ↦ ⟨F.symm y.val, (h (F.symm y.val)).mp
      (by simpa only [F.apply_symm_apply] using y.property)⟩
    left_inv := fun x ↦ Subtype.ext (F.symm_apply_apply x.val)
    right_inv := fun x ↦ Subtype.ext (F.apply_symm_apply x.val)
    map_add' := fun x y ↦ Subtype.ext (map_add F x.val y.val)
    map_smul' := fun c x ↦ Subtype.ext (map_smul F c x.val) }

variable (P : Module.End ℂ V) (hP : P * P = 1)

include hP in
private theorem involution_apply_apply (x : V) : P (P x) = x :=
  DFunLike.congr_fun hP x

private def eigenspaceProjection (ε : ℂ) (hε : ε * ε = 1) : V →ₗ[ℂ] ↥(P.eigenspace ε) :=
  ((1 / 2 : ℂ) • (1 + ε • P)).codRestrict _ (fun x ↦ by
    apply Module.End.mem_eigenspace_iff.mpr
    change P ((1 / 2 : ℂ) • (x + ε • P x)) = ε • ((1 / 2 : ℂ) • (x + ε • P x))
    have h : ε • (x + ε • P x) = P x + ε • x := by
      rw [smul_add, smul_smul, hε, one_smul, add_comm]
    simp only [map_smul, map_add, involution_apply_apply P hP]
    rw [smul_comm ε (1 / 2 : ℂ), h])

private theorem eigenspaceProjection_apply_coe (ε : ℂ) (hε : ε * ε = 1)
    (x : ↥(P.eigenspace ε)) :
    eigenspaceProjection P hP ε hε x.val = x := by
  apply Subtype.ext
  change (1 / 2 : ℂ) • (x.val + ε • P x.val) = x.val
  rw [Module.End.mem_eigenspace_iff.mp x.property, smul_smul, hε, one_smul, ← two_smul ℂ x.val,
    smul_smul]
  norm_num

private theorem eigenspaceProjection_comp_involution (ε : ℂ) (hε : ε * ε = 1) (x : V) :
    eigenspaceProjection P hP ε hε (P x) = ε • eigenspaceProjection P hP ε hε x := by
  apply Subtype.ext
  change (1 / 2 : ℂ) • (P x + ε • P (P x)) = ε • ((1 / 2 : ℂ) • (x + ε • P x))
  have h : ε • (x + ε • P x) = P x + ε • x := by
    rw [smul_add, smul_smul, hε, one_smul, add_comm]
  rw [involution_apply_apply P hP, smul_comm ε (1 / 2 : ℂ), h]

private theorem map_eigenspaceProjection_eq (ε : ℂ) (hε : ε * ε = 1) (T : Module.End ℂ V)
    (hT : T * P = ε • T) (x : V) :
    T (eigenspaceProjection P hP ε hε x).val = T x := by
  have hh : T (P x) = ε • T x := DFunLike.congr_fun hT x
  change T ((1 / 2 : ℂ) • (x + ε • P x)) = T x
  rw [map_smul, map_add, map_smul, hh, smul_smul, hε, one_smul, ← two_smul ℂ (T x),
    smul_smul]
  norm_num

/-- The joint eigenspace for multiplication by an involution is
canonically the space of linear maps from the source eigenspace to
the target eigenspace. -/
def volumeEndHomEquiv (ε γ : ℂ) (hε : ε * ε = 1) :
    ↥(volumeHomSubmodule P ε γ) ≃ₗ[ℂ] (↥(P.eigenspace ε) →ₗ[ℂ] ↥(P.eigenspace γ)) := by
  let pre := eigenspaceProjection P hP ε hε
  refine
    { toFun := fun T ↦ (T.val.comp (P.eigenspace ε).subtype).codRestrict _ (fun x ↦ by
        apply Module.End.mem_eigenspace_iff.mpr
        exact DFunLike.congr_fun ((mem_volumeHomSubmodule P ε γ T.val).mp T.property).2 x.val)
      invFun := fun f ↦ ⟨(P.eigenspace γ).subtype.comp (f.comp pre), ?_⟩
      left_inv := ?_
      right_inv := ?_
      map_add' := fun _ _ ↦ LinearMap.ext (fun _ ↦ Subtype.ext rfl)
      map_smul' := fun _ _ ↦ LinearMap.ext (fun _ ↦ Subtype.ext rfl) }
  · apply (mem_volumeHomSubmodule P ε γ _).mpr
    constructor
    · apply LinearMap.ext
      intro x
      change (f (pre (P x))).val = ε • (f (pre x)).val
      rw [eigenspaceProjection_comp_involution P hP, map_smul]
      rfl
    · apply LinearMap.ext
      intro x
      exact Module.End.mem_eigenspace_iff.mp (f (pre x)).property
  · intro T
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change T.val (pre x).val = T.val x
    exact map_eigenspaceProjection_eq P hP ε hε T.val
      ((mem_volumeHomSubmodule P ε γ T.val).mp T.property).1 x
  · intro f
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (f (pre x.val)).val = (f x).val
    rw [eigenspaceProjection_apply_coe P hP]

/-- In a full Clifford endomorphism realization, the left and right
volume eigenvalue conditions give the Hom space between the corresponding
half-spin eigenspaces. -/
def cliffordVolumeHomEquiv (F : A ≃ₐ[ℂ] Module.End ℂ V) (ω : A) (hω : ω * ω = 1)
    (ε γ : ℂ) (hε : ε * ε = 1) :
    ↥(volumeHomSubmodule ω ε γ) ≃ₗ[ℂ]
      (↥((F ω).eigenspace ε) →ₗ[ℂ] ↥((F ω).eigenspace γ)) :=
  (volumeHomSubmoduleEquiv F ω ε γ).trans
    (volumeEndHomEquiv (F ω) (by rw [← map_mul, hω, map_one]) ε γ hε)

theorem cliffordVolumeHomEquiv_apply (F : A ≃ₐ[ℂ] Module.End ℂ V) (ω : A)
    (hω : ω * ω = 1) (ε γ : ℂ) (hε : ε * ε = 1)
    (x : ↥(volumeHomSubmodule ω ε γ)) (v : ↥((F ω).eigenspace ε)) :
    ((cliffordVolumeHomEquiv F ω hω ε γ hε x) v).val = F x.val v.val := rfl

/-- Conjugation by a unit which commutes with the volume preserves both
the source and the target eigenvalue. -/
theorem conjugate_mem_volumeHomSubmodule (ω : A) (ε γ : ℂ) (u : Aˣ)
    (hu : Commute ω (u : A)) (x : A) (hx : x ∈ volumeHomSubmodule ω ε γ) :
    (u : A) * x * (↑u⁻¹ : A) ∈ volumeHomSubmodule ω ε γ := by
  obtain ⟨hr, hl⟩ := (mem_volumeHomSubmodule ω ε γ x).mp hx
  apply (mem_volumeHomSubmodule ω ε γ _).mpr
  constructor
  · have hinv := hu.units_inv_right
    calc
      ((u : A) * x * (↑u⁻¹ : A)) * ω = (u : A) * (x * ω) * (↑u⁻¹ : A) := by
        simp only [mul_assoc, ← hinv.eq]
      _ = ε • ((u : A) * x * (↑u⁻¹ : A)) := by
        rw [hr, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  · calc
      ω * ((u : A) * x * (↑u⁻¹ : A)) = (u : A) * (ω * x) * (↑u⁻¹ : A) := by
        rw [← mul_assoc, ← mul_assoc, hu.eq, mul_assoc (u : A) ω x]
      _ = γ • ((u : A) * x * (↑u⁻¹ : A)) := by
        rw [hl, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

/-- The Clifford identification of the half-spin Hom space carries
conjugation to postcomposition on the target and inverse
precomposition on the source. -/
theorem cliffordVolumeHomEquiv_conjugate_apply (F : A ≃ₐ[ℂ] Module.End ℂ V) (ω : A)
    (hω : ω * ω = 1) (ε γ : ℂ) (hε : ε * ε = 1)
    (u : Aˣ) (hu : Commute ω (u : A)) (x : ↥(volumeHomSubmodule ω ε γ))
    (v : ↥((F ω).eigenspace ε)) :
    ((cliffordVolumeHomEquiv F ω hω ε γ hε
      ⟨(u : A) * x.val * (↑u⁻¹ : A),
        conjugate_mem_volumeHomSubmodule ω ε γ u hu x.val x.property⟩) v).val =
      F (u : A) (F x.val (F (↑u⁻¹ : A) v.val)) := by
  rw [cliffordVolumeHomEquiv_apply, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]

end Langlands.RealCoveringGroups
