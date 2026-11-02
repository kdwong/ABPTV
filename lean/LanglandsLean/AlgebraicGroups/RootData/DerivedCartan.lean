import Mathlib.Algebra.Lie.CartanSubalgebra
import Mathlib.Algebra.Lie.Weights.Cartan

/-!
# The Cartan subalgebra in an ideal complementary to the center

The home node is `root_data.derived_cartan`, in `AlgebraicGroups.RootData`.
The Cartan in an ideal is the existing comap of the original Cartan by
that ideal's existing inclusion. No independently chosen Cartan or Lie
algebra is introduced. The assumption that the center and ideal span is
explicit; applying the theorem to the actual derived ideal uses the
already proved reductive decomposition.

The restriction lemma uses Mathlib's existing generalized eigenspaces and
the actual ideal inclusion as a homomorphism of Lie modules. It does not
identify Lie roots with characters of the original algebraic torus.

The application is the reductive normalization following ABPTV (4.3),
p. 710; this general structural lemma is not separately numbered there.
-/

open LieAlgebra LieModule

namespace Langlands.RootData

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  (a : LieSubalgebra K L) [a.IsCartanSubalgebra]

/-- The center of a Lie algebra is contained in every Cartan subalgebra.

Blueprint: root_data.derived_cartan
-/
theorem center_le_of_isCartanSubalgebra : (center K L).toSubmodule ≤ a.toSubmodule := by
  intro x hx
  have hn : x ∈ a.normalizer := by
    apply (a.mem_normalizer_iff x).mpr
    intro y hy
    have hc := (mem_maxTrivSubmodule K L L x).mp hx y
    rw [← lie_skew, hc, neg_zero]
    exact a.zero_mem
  rwa [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at hn

/-- If an ideal and the center span the Lie algebra, every element of the original Cartan is a sum
of a central element and an element of its intersection with that ideal.

Blueprint: root_data.derived_cartan
-/
theorem exists_mem_center_add_mem_cartan_comap (I : LieIdeal K L)
    (hI : (center K L).toSubmodule ⊔ I.toSubmodule = ⊤) (x : a) :
    ∃ z : L, z ∈ center K L ∧ ∃ y : I, (y : L) ∈ a ∧ (x : L) = z + y := by
  have hx : (x : L) ∈ (center K L).toSubmodule ⊔ I.toSubmodule := by
    rw [hI]
    exact Submodule.mem_top
  obtain ⟨z, hz, y, hy, hzy⟩ := Submodule.mem_sup.mp hx
  refine ⟨z, hz, ⟨y, hy⟩, ?_, hzy.symm⟩
  have hyx : y = (x : L) - z := by rw [← hzy]; abel
  change y ∈ a
  rw [hyx]
  exact a.sub_mem x.property (center_le_of_isCartanSubalgebra a hz)

/-- Intersecting the original Cartan with an ideal which spans the Lie algebra together with its
center gives a Cartan subalgebra of that original ideal.

Blueprint: root_data.derived_cartan
-/
theorem isCartanSubalgebra_comap_ideal (I : LieIdeal K L)
    (hI : (center K L).toSubmodule ⊔ I.toSubmodule = ⊤) :
    (a.comap I.incl).IsCartanSubalgebra := by
  let b := a.comap I.incl
  let f : b →ₗ⁅K⁆ a := {
    toFun x := ⟨x.1.1, x.2⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    map_lie' {_ _} := rfl }
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun t : a ↦ (t : L)) h
  refine ⟨hf.lieAlgebra_isNilpotent, le_antisymm ?_ b.le_normalizer⟩
  intro x hx
  change (x : L) ∈ a
  have hn : (x : L) ∈ a.normalizer := by
    apply (a.mem_normalizer_iff (x : L)).mpr
    intro y hy
    obtain ⟨z, hz, d, hd, hyd⟩ := exists_mem_center_add_mem_cartan_comap a I hI ⟨y, hy⟩
    change y = z + (d : L) at hyd
    have hc : ⁅(x : L), z⁆ = 0 := (mem_maxTrivSubmodule K L L z).mp hz x
    have hb := (b.mem_normalizer_iff x).mp hx d hd
    change ⁅(x : L), (d : L)⁆ ∈ a at hb
    rw [hyd, lie_add, hc, zero_add]
    exact hb
  rwa [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at hn

omit [a.IsCartanSubalgebra] in
/-- Triangularizability of the original Cartan action is preserved on an ideal under the action of
its actual intersection with that Cartan.

Blueprint: root_data.derived_cartan
-/
theorem isTriangularizable_comap_ideal [FiniteDimensional K L]
    [IsTriangularizable K a L] (I : LieIdeal K L) :
    IsTriangularizable K (a.comap I.incl) I := by
  constructor
  intro x
  let h : a := ⟨x.1.1, x.2⟩
  have hpres : ∀ y ∈ I.toSubmodule, (toEnd K a L h) y ∈ I.toSubmodule := by
    intro y hy
    exact I.lie_mem hy
  exact Module.End.genEigenspace_restrict_eq_top hpres
    (IsTriangularizable.maxGenEigenspace_eq_top h)

/-- A vector in the ideal and in a generalized root space of the original Cartan belongs to the
generalized root space for the restriction of the same root to the intersected Cartan.

Blueprint: root_data.derived_cartan
-/
theorem mem_rootSpace_comap_ideal_of_mem (I : LieIdeal K L)
    (hI : (center K L).toSubmodule ⊔ I.toSubmodule = ⊤)
    (χ : a → K) (x : I) :
    letI := isCartanSubalgebra_comap_ideal a I hI
    (x : L) ∈ rootSpace a χ →
      x ∈ rootSpace (a.comap I.incl) (fun y ↦ χ ⟨y.1.1, y.2⟩) := by
  letI := isCartanSubalgebra_comap_ideal a I hI
  let b := a.comap I.incl
  let f : I →ₗ⁅K,b⁆ L := {
    toLinearMap := I.incl.toLinearMap
    map_lie' := by intro y z; rfl }
  have hf : Function.Injective f := fun _ _ h ↦ Subtype.ext h
  intro hx
  change x ∈ genWeightSpace I (fun y : b ↦ χ ⟨y.1.1, y.2⟩)
  rw [← comap_genWeightSpace_eq_of_injective (χ := fun y : b ↦ χ ⟨y.1.1, y.2⟩) hf]
  apply (mem_genWeightSpace L _ _).mpr
  intro y
  obtain ⟨n, hn⟩ := (mem_genWeightSpace L χ (x : L)).mp hx ⟨y.1.1, y.2⟩
  exact ⟨n, hn⟩

/-- Restriction to the intersected Cartan preserves the actual eigenspace equations for a linear
functional vanishing on the center.

Blueprint: root_data.derived_cartan
-/
theorem mem_weightSpace_comap_ideal_iff (I : LieIdeal K L)
    (hI : (center K L).toSubmodule ⊔ I.toSubmodule = ⊤)
    (χ : a →ₗ[K] K) (hχ : ∀ z : a, (z : L) ∈ center K L → χ z = 0) (x : I) :
    x ∈ weightSpace I (fun y : a.comap I.incl ↦ χ ⟨y.1.1, y.2⟩) ↔
      (x : L) ∈ weightSpace L (χ : a → K) := by
  constructor
  · intro hx
    apply (mem_weightSpace (M := L) _ _).mpr
    intro h
    obtain ⟨z, hz, y, hy, heq⟩ := exists_mem_center_add_mem_cartan_comap a I hI h
    have hsum : h = (⟨z, center_le_of_isCartanSubalgebra a hz⟩ : a) + ⟨(y : L), hy⟩ :=
      Subtype.ext heq
    have hc : ⁅z, (x : L)⁆ = 0 := by
      rw [← lie_skew, (mem_maxTrivSubmodule K L L z).mp hz x, neg_zero]
    have hval : χ h = χ ⟨(y : L), hy⟩ := by
      rw [hsum, map_add, hχ _ hz, zero_add]
    have hd := (mem_weightSpace (M := I) _ _).mp hx (⟨y, hy⟩ : a.comap I.incl)
    change ⁅(h : L), (x : L)⁆ = χ h • (x : L)
    rw [heq, add_lie, hc, zero_add, hval]
    exact congrArg Subtype.val hd
  · intro hx
    apply (mem_weightSpace (M := I) _ _).mpr
    intro h
    apply Subtype.ext
    exact (mem_weightSpace (M := L) _ _).mp hx ⟨h.1.1, h.2⟩

end Langlands.RootData
