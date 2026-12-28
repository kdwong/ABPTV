import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.FiniteMultiplicity
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularVectors

/-! # Scalar sequences of compact intertwiners -/

noncomputable section

open Langlands.RealCoveringGroups Module Representation

namespace Langlands.HarishChandra.Formal

variable {K V W : Type*} [Group K] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ K V} {τ : Representation ℂ K W} {G : ComplexAffineGroup K}
  (hr : G.IsReductive) (hv : G.IsRational ρ) (ha : G.FiniteMultiplicities τ)
  (F : ℕ → IntertwiningMap ρ τ)

include hr hv ha

/-- For a fixed vector, finitely many scalar sequences suffice.

Blueprint: harish_chandra.sequence_coefficients
-/
theorem finite_coefficients (v : V) :
    ∃ s : Set (ℕ → ℂ), s.Finite ∧
      ∀ f : Dual ℂ W, (fun n ↦ f (F n v)) ∈ Submodule.span ℂ s := by
  obtain ⟨U,hU,hu⟩ := finite_images hr ha hv v
  obtain ⟨m,w,l,he,_⟩ := finite_expansion (fun n ↦ F n v)
    ⟨U,hU,fun n ↦ hu (F n)⟩ 0
  let c := fun (i : Fin m) (n : ℕ) ↦ l i (F n v)
  refine ⟨Set.range c,Set.finite_range _,fun f ↦ ?_⟩
  have hf : (fun n ↦ f (F n v)) = ∑ i, f (w i) • c i := by
    funext n
    rw [he n]
    simp only [map_sum,map_smul,smul_eq_mul,Finset.sum_apply,Pi.smul_apply,c,mul_comm]
  rw [hf]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i))

/-- Countably many scalar sequences suffice simultaneously.

Blueprint: harish_chandra.sequence_coefficients
-/
theorem coefficient_span {s : Set V} (hs : s.Countable) (ht : Submodule.span ℂ s = ⊤) :
    ∃ t : Set (ℕ → ℂ), t.Countable ∧
      ∀ v (f : Dual ℂ W), (fun n ↦ f (F n v)) ∈ Submodule.span ℂ t := by
  choose t hf he using finite_coefficients hr hv ha F
  let u := ⋃ v ∈ s, t v
  refine ⟨u,hs.biUnion fun v _ ↦ (hf v).countable,fun v f ↦ ?_⟩
  have h : v ∈ Submodule.span ℂ s := ht.symm ▸ Submodule.mem_top
  induction h using Submodule.span_induction with
  | mem v h =>
    exact Submodule.span_mono (Set.subset_biUnion_of_mem h) (he v f)
  | zero => simpa only [map_zero] using! (Submodule.span ℂ u).zero_mem
  | add v w _ _ hv hw =>
    simp only [map_add]
    exact (Submodule.span ℂ u).add_mem hv hw
  | smul c v _ hv =>
    simp only [map_smul]
    exact (Submodule.span ℂ u).smul_mem c hv

/-- Applying any scalar functional degree by degree to the matrix
coefficients produces an actual vector of the target.

Blueprint: harish_chandra.sequence_coefficients
-/
theorem evaluate_sequence (φ : Dual ℂ (ℕ → ℂ)) (v : V) :
    ∃ w : W, ∀ f : Dual ℂ W, f w = φ (fun n ↦ f (F n v)) := by
  obtain ⟨U,hU,hu⟩ := finite_images hr ha hv v
  let c := fun n ↦ (⟨F n v,hu (F n)⟩ : U)
  let D : Dual ℂ U →ₗ[ℂ] (ℕ → ℂ) :=
    { toFun := fun l n ↦ l (c n)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  obtain ⟨w,hw⟩ := (Module.evalEquiv ℂ U).surjective (φ.comp D)
  exact ⟨w.val,fun f ↦ LinearMap.congr_fun hw (f.comp U.subtype)⟩

end Langlands.HarishChandra.Formal
