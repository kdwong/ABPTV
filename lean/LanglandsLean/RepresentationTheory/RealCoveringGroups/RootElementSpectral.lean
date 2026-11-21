import RealCoveringGroup.Representations.Genuine
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Eigenvalues of prescribed root elements

These are general operator consequences on existing complex representations.
They impose no finite-dimensional, irreducibility, or centrality hypothesis.
The genuine assertions use Ma's existing cover and its original distinguished
kernel element. In an application to a subgroup preimage, that cover is the
existing restricted cover, rather than a new cover type.

The actual rank-one elements and their square identities must first be
constructed or supplied with their proved geometric hypotheses. These lemmas
do not define metaplecticity by an order condition and do not identify an
arbitrary lift with the normalized rank-one lift.

## Knowledge base

The home node is `unitary_shimura.root_element_spectral_lemmas`, in
`RepresentationTheory.RealCoveringGroups`.
-/

namespace Langlands.RealCoveringGroups

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- For a complex involution, exclusion of the eigenvalue minus one is
equivalent to being the identity, without a dimension hypothesis.

Blueprint: unitary_shimura.root_element_spectral_lemmas
-/
theorem not_hasEigenvalue_neg_one_iff_eq_one (T : Module.End ℂ V)
    (hT : T ^ 2 = 1) : ¬ T.HasEigenvalue (-1) ↔ T = 1 := by
  constructor
  · intro h
    ext v
    change T v = v
    have hsq : T (T v) = v := by
      have ht := congrArg (fun S : Module.End ℂ V ↦ S v) hT
      exact ht
    have hw : T (T v - v) = -(T v - v) := by
      rw [map_sub, hsq]
      abel
    have hz : T v - v = 0 := by
      by_contra hn
      apply h
      apply Module.End.hasEigenvalue_of_hasEigenvector
      exact ⟨(Module.End.mem_eigenspace_iff).mpr (by simpa using hw), hn⟩
    exact sub_eq_zero.mp hz
  · rintro rfl h
    obtain ⟨v, hv, hv0⟩ := h.exists_hasEigenvector
    have heq : v = -v := by
      simpa using (Module.End.mem_eigenspace_iff).mp hv
    have htwo : (2 : ℂ) • v = 0 := by
      simpa only [two_smul] using (add_eq_zero_iff_eq_neg.mpr heq)
    exact hv0 ((smul_eq_zero.mp htwo).resolve_left (by norm_num))

/-- An operator whose square is minus the identity has no eigenvalue minus one.

Blueprint: unitary_shimura.root_element_spectral_lemmas
-/
theorem not_hasEigenvalue_neg_one_of_sq_eq_neg_one (T : Module.End ℂ V)
    (hT : T ^ 2 = -1) : ¬ T.HasEigenvalue (-1) := by
  intro h
  obtain ⟨v, hv, hv0⟩ := h.exists_hasEigenvector
  have heq : T v = -v := by
    simpa using (Module.End.mem_eigenspace_iff).mp hv
  have hsq : T (T v) = -v := congrArg (fun S : Module.End ℂ V ↦ S v) hT
  rw [heq, map_neg, heq, neg_neg] at hsq
  have htwo : (2 : ℂ) • v = 0 := by
    simpa only [two_smul] using (add_eq_zero_iff_eq_neg.mpr hsq)
  exact hv0 ((smul_eq_zero.mp htwo).resolve_left (by norm_num))

/-- Every complex eigenvalue of an operator whose square is minus the identity
is one of the two square roots of minus one.

Blueprint: unitary_shimura.root_element_spectral_lemmas
-/
theorem eigenvalue_eq_I_or_neg_I_of_sq_eq_neg_one (T : Module.End ℂ V)
    (hT : T ^ 2 = -1) {γ : ℂ} (hγ : T.HasEigenvalue γ) :
    γ = Complex.I ∨ γ = -Complex.I := by
  obtain ⟨v, hv, hv0⟩ := hγ.exists_hasEigenvector
  have heq : T v = γ • v := (Module.End.mem_eigenspace_iff).mp hv
  have hsq : T (T v) = -v := congrArg (fun S : Module.End ℂ V ↦ S v) hT
  rw [heq, map_smul, heq, smul_smul] at hsq
  have hs : γ ^ 2 = (-1 : ℂ) := (smul_left_injective ℂ hv0) (by simpa [pow_two] using hsq)
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  simpa using hs

variable {G E : Type*} [Group G] [Group E]

/-- The eigenvector equation with eigenvalue minus one is unchanged by
inverting the group element.

Blueprint: unitary_shimura.root_element_spectral_lemmas
-/
theorem representation_inverse_neg_eigenvector (ρ : Representation ℂ E V) (m : E)
    (v : V) (hv : ρ m v = -v) : ρ m⁻¹ v = -v := by
  have hc : ρ m⁻¹ (ρ m v) = v := by
    change ((ρ m⁻¹) * (ρ m)) v = v
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  have h := congrArg (fun w : V ↦ ρ m⁻¹ w) hv
  rw [hc, map_neg] at h
  simpa only [neg_neg] using (congrArg Neg.neg h).symm

/-- Exclusion of the eigenvalue minus one is independent of the sign change
that replaces a prescribed rank-one element by its inverse.

Blueprint: unitary_shimura.root_element_spectral_lemmas
-/
theorem hasEigenvalue_inv_neg_one_iff (ρ : Representation ℂ E V) (m : E) :
    Module.End.HasEigenvalue (ρ m⁻¹) (-1) ↔ Module.End.HasEigenvalue (ρ m) (-1) := by
  have heq : Module.End.eigenspace (ρ m⁻¹) (-1) = Module.End.eigenspace (ρ m) (-1) := by
    ext v
    simp only [Module.End.mem_eigenspace_iff, neg_one_smul]
    constructor
    · intro hv
      simpa using representation_inverse_neg_eigenvector ρ m⁻¹ v hv
    · exact representation_inverse_neg_eigenvector ρ m v
  simp only [Module.End.hasEigenvalue_iff, heq]

/-- For a group element whose square is the identity, exclusion of minus one
is exactly the identity-operator condition on its given representation.

Blueprint: unitary_shimura.root_element_spectral_lemmas
-/
theorem representation_not_hasEigenvalue_neg_one_iff_eq_one
    (ρ : Representation ℂ E V) (m : E) (hm : m ^ 2 = 1) :
    ¬ Module.End.HasEigenvalue (ρ m) (-1) ↔ ρ m = 1 := by
  apply not_hasEigenvalue_neg_one_iff_eq_one
  rw [← map_pow, hm, map_one]

/-- A representation is trivial on a group generated by involutions
at which the eigenvalue minus one is excluded.

Blueprint: unitary_shimura.root_element_spectral_lemmas
-/
theorem representation_eq_one_of_generated_by_involutions
    {I : Type*} (ρ : Representation ℂ E V) (m : I → E)
    (hgen : Subgroup.closure (Set.range m) = ⊤) (hsq : ∀ i, m i ^ 2 = 1)
    (hps : ∀ i, ¬ Module.End.HasEigenvalue (ρ (m i)) (-1 : ℂ)) :
    ∀ x, ρ x = 1 := by
  have hker : Subgroup.closure (Set.range m) ≤ ρ.ker := by
    apply (Subgroup.closure_le ρ.ker).mpr
    rintro _ ⟨i, rfl⟩
    exact (representation_not_hasEigenvalue_neg_one_iff_eq_one ρ (m i) (hsq i)).mp (hps i)
  intro x
  exact hker (hgen ▸ Subgroup.mem_top x)

private theorem genuine_sq_eq_neg_one (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (ρ : Representation ℂ E V) (hρ : C.IsGenuine ρ) (m : E) (hm : m ^ 2 = C.z) :
    (ρ m) ^ 2 = -1 := by
  rw [← map_pow, hm]
  ext v
  exact hρ v

/-- Genuineness and the prescribed square in the original covering kernel
exclude the eigenvalue minus one.

Blueprint: unitary_shimura.root_element_spectral_lemmas
-/
theorem genuine_not_hasEigenvalue_neg_one (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (ρ : Representation ℂ E V) (hρ : C.IsGenuine ρ) (m : E) (hm : m ^ 2 = C.z) :
    ¬ Module.End.HasEigenvalue (ρ m) (-1) := by
  exact not_hasEigenvalue_neg_one_of_sq_eq_neg_one (ρ m)
    (genuine_sq_eq_neg_one C ρ hρ m hm)

/-- For a genuine representation, every eigenvalue at an element whose square
is the original distinguished kernel element is plus or minus the imaginary unit.

Blueprint: unitary_shimura.root_element_spectral_lemmas
-/
theorem genuine_eigenvalue_eq_I_or_neg_I
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) (ρ : Representation ℂ E V)
    (hρ : C.IsGenuine ρ) (m : E) (hm : m ^ 2 = C.z) {γ : ℂ}
    (hγ : Module.End.HasEigenvalue (ρ m) γ) : γ = Complex.I ∨ γ = -Complex.I :=
  eigenvalue_eq_I_or_neg_I_of_sq_eq_neg_one (ρ m) (genuine_sq_eq_neg_one C ρ hρ m hm) hγ

end Langlands.RealCoveringGroups
