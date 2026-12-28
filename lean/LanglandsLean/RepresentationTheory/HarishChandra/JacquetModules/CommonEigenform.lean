import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPower
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Joint weights on ordinary coinvariants -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

variable {V J : Type*} [AddCommGroup V] [Module ℂ V]

/-- A commuting family has a common eigenvector in a nonzero
finite-dimensional invariant subspace.

Blueprint: harish_chandra.common_eigenform
-/
theorem common_vector (A : J → End ℂ V)
    (hc : ∀ i j v, A i (A j v) = A j (A i v))
    (U : Submodule ℂ V) [Module.Finite ℂ U] (hn : ∃ v ∈ U, v ≠ 0)
    (hs : ∀ i, ∀ v ∈ U, A i v ∈ U) :
    ∃ v ∈ U, v ≠ 0 ∧ ∀ i, ∃ c : ℂ, A i v = c • v := by
  classical
  let S : Set (Submodule ℂ V) := {W | W ≤ U ∧ (∃ v ∈ W, v ≠ 0) ∧ ∀ i, ∀ v ∈ W, A i v ∈ W}
  obtain ⟨W,⟨hw,⟨v,hv,h₀⟩,hp⟩,hm⟩ :=
    (measure (fun W : Submodule ℂ V ↦ finrank ℂ W)).wf.has_min S ⟨U,le_rfl,hn,hs⟩
  have : Module.Finite ℂ W := Submodule.finiteDimensional_of_le hw
  have : Nontrivial W := ⟨⟨⟨v,hv⟩,0,fun he ↦ h₀ (congrArg Subtype.val he)⟩⟩
  refine ⟨v,hw hv,h₀,fun i ↦ ?_⟩
  obtain ⟨c,hc'⟩ := End.exists_eigenvalue ((A i).restrict (hp i))
  obtain ⟨z,hz⟩ := hc'.exists_hasEigenvector
  let L := W ⊓ (A i).eigenspace c
  have hL : L ∈ S := by
    refine ⟨inf_le_left.trans hw,⟨z,⟨z.property,End.mem_eigenspace_iff.mpr ?_⟩,?_⟩,
      fun j y hy ↦ ⟨hp j y hy.1,End.mem_eigenspace_iff.mpr ?_⟩⟩
    · exact congrArg Subtype.val hz.apply_eq_smul
    · exact fun e ↦ hz.2 (Subtype.ext e)
    · rw [hc,End.mem_eigenspace_iff.mp hy.2,map_smul]
  have : Module.Finite ℂ L := Submodule.finiteDimensional_of_le (show L ≤ W from inf_le_left)
  have he : L = W := Submodule.eq_of_le_of_finrank_le inf_le_left (le_of_not_gt (hm L hL))
  exact ⟨c,End.mem_eigenspace_iff.mp (show v ∈ L from he.symm ▸ hv).2⟩

/-- Every eigenvalue of a single element on the dual quotient
occurs on a common eigenform.

Blueprint: harish_chandra.common_eigenform
-/
theorem common_eigenform (A : J → End ℂ V)
    (hc : ∀ i j v, A i (A j v) = A j (A i v))
    (U : Submodule ℂ V) [Module.Finite ℂ (V ⧸ U)] (hs : ∀ i, ∀ v ∈ U, A i v ∈ U)
    (x : J) {μ : ℂ} {f : Dual ℂ V} (hf : f ≠ 0) (hu : ∀ v ∈ U, f v = 0)
    (he : ∀ v, f (A x v) = μ • f v) :
    ∃ (η : J → ℂ) (g : Dual ℂ V), g ≠ 0 ∧ (∀ v ∈ U, g v = 0) ∧
      (∀ y v, g (A y v) = η y • g v) ∧ η x = μ := by
  let W := U.dualAnnihilator ⊓ End.eigenspace (A x).dualMap μ
  have : Module.Finite ℂ U.dualAnnihilator := Submodule.finite_dualAnnihilator_iff.mpr inferInstance
  have : Module.Finite ℂ W := Submodule.finiteDimensional_of_le
    (show W ≤ U.dualAnnihilator from inf_le_left)
  have hn : f ∈ W := ⟨(U.mem_dualAnnihilator _).mpr hu,
    End.mem_eigenspace_iff.mpr (LinearMap.ext he)⟩
  have hW (i) (g : Dual ℂ V) (hg : g ∈ W) : (A i).dualMap g ∈ W := by
    refine ⟨(U.mem_dualAnnihilator _).mpr fun v hv ↦
      ((U.mem_dualAnnihilator _).mp hg.1) _ (hs i _ hv),
      End.mem_eigenspace_iff.mpr (LinearMap.ext fun v ↦ ?_)⟩
    change g (A i (A x v)) = μ • g (A i v)
    rw [hc]
    exact LinearMap.congr_fun (End.mem_eigenspace_iff.mp hg.2) _
  obtain ⟨g,hg,h₀,hη⟩ := common_vector (fun i ↦ (A i).dualMap)
    (fun i j f ↦ LinearMap.ext fun v ↦ congrArg f (hc j i v)) W ⟨f,hn,hf⟩ hW
  choose η hη' using hη
  exact ⟨η,g,h₀,(U.mem_dualAnnihilator _).mp hg.1,
    fun i v ↦ LinearMap.congr_fun (hη' i) v,
    smul_left_injective ℂ h₀ ((hη' x).symm.trans (End.mem_eigenspace_iff.mp hg.2))⟩

end Langlands.HarishChandra.Jacquet
