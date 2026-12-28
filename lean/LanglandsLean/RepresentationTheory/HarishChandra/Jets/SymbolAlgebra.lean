import LanglandsLean.RepresentationTheory.HarishChandra.Jets.SymbolLift

/-! # Lifts of scalar symbols vanishing to second order -/

noncomputable section

open Module

namespace Langlands.HarishChandra.IsSymbolLift

variable {K V M E ι : Type*} [Group K] [Monoid M]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  {π : ℂ → Representation ℂ M V} {ρ : Representation ℂ K V} {q : V →ₗ[ℂ] E}
  {F : ι → K → ℂ} {L D : ι → End ℂ V}
  (h : ∀ X, IsSymbolLift π ρ q (F X) (L X) (fun _ ↦ D X))

include h in
/-- Lifts exist throughout the algebra of scalar symbols.

Blueprint: harish_chandra.symbol_algebra
-/
theorem adjoin {f : K → ℂ} (hf : f ∈ Algebra.adjoin ℂ (Set.range F)) :
    ∃ A B, IsSymbolLift π ρ q f A B := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨X,rfl⟩ := hf
    exact ⟨_,_,h X⟩
  | algebraMap c => exact ⟨_,_,constant π ρ q c⟩
  | add f g _ _ hf hg =>
    obtain ⟨_,_,h₁⟩ := hf
    obtain ⟨_,_,h₂⟩ := hg
    exact ⟨_,_,h₁.add h₂⟩
  | mul f g _ _ hf hg =>
    obtain ⟨_,_,h₁⟩ := hf
    obtain ⟨_,_,h₂⟩ := hg
    exact ⟨_,_,h₁.mul h₂⟩

/-- Evaluation on the constant term of a lift.

Blueprint: harish_chandra.symbol_algebra
-/
theorem at_one {f : K → ℂ} {A : End ℂ V} {B : ℂ → End ℂ V}
    (ha : IsSymbolLift π ρ q f A B) (v : V) : q (A v) = f 1 • q v := by
  simpa only [map_one,End.one_apply] using ha.value 1 v

include h

set_option maxHeartbeats 600000 in
/-- A lift with scalar first correction on the square of the augmentation ideal.

Blueprint: harish_chandra.symbol_algebra
-/
theorem second_order (h₀ : ∀ X, F X 1 = 0)
    (hd : ∀ X Y, ∃ c : ℂ, ∀ v, q (D X (L Y v)) = c • q v)
    {f : K → ℂ} (hf : f ∈ Submodule.span ℂ
      {g | ∃ X Y, ∃ a ∈ Algebra.adjoin ℂ (Set.range F), g = F X * (F Y * a)}) :
    ∃ A B, IsSymbolLift π ρ q f A B ∧ ∃ c : ℂ, ∀ v, q (B 0 v) = c • q v := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨X,Y,a,ha,rfl⟩ := hf
    obtain ⟨A,B,hA⟩ := adjoin h ha
    obtain ⟨c,hc⟩ := hd X Y
    refine ⟨_,_,(h X).mul ((h Y).mul hA),c * a 1,fun v ↦ ?_⟩
    simp only [LinearMap.add_apply,End.mul_apply,zero_smul,add_zero,map_add,
      (h X).at_one,h₀,zero_add,hc,hA.at_one,smul_smul]
  | zero =>
    refine ⟨0,0,?_,(0 : ℂ),fun v ↦ by simp⟩
    simpa only [map_zero,zero_smul] using constant π ρ q 0
  | add f g _ _ hf hg =>
    obtain ⟨A,B,hA,c,hc⟩ := hf
    obtain ⟨C,D,hC,d,hd'⟩ := hg
    refine ⟨_,_,hA.add hC,c+d,fun v ↦ ?_⟩
    rw [Pi.add_apply,LinearMap.add_apply,map_add,hc,hd',add_smul]
  | smul a f _ hf =>
    obtain ⟨A,B,hA,c,hc⟩ := hf
    refine ⟨_,_,hA.smul a,a*c,fun v ↦ ?_⟩
    rw [Pi.smul_apply,LinearMap.smul_apply,map_smul,hc,smul_smul]

end Langlands.HarishChandra.IsSymbolLift
