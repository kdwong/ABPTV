import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.RestrictedIwasawa

/-! # The two minimal radicals and the split centralizer -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Jacquet

variable {ι U W K J g : Type*}
  [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
  {R : RootPairing ι ℝ U W} {Δ : R.Base}
  [Group K] [LieRing g] [LieAlgebra ℂ g] [Fintype J]
  {P : HarishChandraPair K g} {Z : J → P.group.Lie}

variable {S : SplitCartan P Δ Z} {N M : Set g}

set_option maxHeartbeats 900000 in
/-- The opposite minimal radicals and the centralizer of the split Cartan
span the ambient algebra.

Blueprint: unitary_shimura.split_radicals
-/
theorem split_radicals_of_expansion (S : SplitCartan P Δ Z) (N M : Set g)
    (X : J → g) (γ : J → U)
    (weights : ∀ x j, ⁅S.A x,X j⁆ = -(x (γ j) : ℂ) • X j)
    (opposite : M = Set.range fun j : {j // γ j ≠ 0} ↦ X j.val)
    (r : J → Dual ℂ g) (dual : ∀ i j, r j (X i) = if i = j then 1 else 0)
    (expansion : ∀ Y, ∃ V ∈ Submodule.span ℂ N, Y =
      V + (∑ i : Δ.support, (-killingForm ℂ g (S.A (S.d i)) Y) • (-S.A (R.coroot' i))) -
      ∑ j, r j Y • P.embedding (Z j)) :
    Submodule.span ℂ N ⊔ Submodule.span ℂ M ⊔
      (⨅ y, LinearMap.ker (ad ℂ g (S.A y))) = ⊤ := by
  let T := Submodule.span ℂ N ⊔ Submodule.span ℂ M ⊔
    (⨅ y, LinearMap.ker (ad ℂ g (S.A y)))
  have ha (x) : S.A x ∈ T := by
    refine Submodule.mem_sup_right ((Submodule.mem_iInf _).mpr fun y ↦ ?_)
    exact S.abelian _ (S.split y) _ (S.split x)
  have hx (i) : X i ∈ T := by
    by_cases hi : γ i = 0
    · refine Submodule.mem_sup_right ((Submodule.mem_iInf _).mpr fun y ↦ ?_)
      change ⁅S.A y,X i⁆ = 0
      rw [weights,hi,map_zero,Complex.ofReal_zero,neg_zero,zero_smul]
    apply Submodule.mem_sup_left
    apply Submodule.mem_sup_right
    apply Submodule.subset_span
    exact (congrArg (fun U : Set g ↦ X i ∈ U) opposite).mpr ⟨⟨i,hi⟩,rfl⟩
  have he (Y) : Y + ∑ j, r j Y • P.embedding (Z j) ∈ T := by
    obtain ⟨V,hV,h⟩ := expansion Y
    rw [eq_sub_iff_add_eq.mp h]
    exact T.add_mem (Submodule.mem_sup_left (Submodule.mem_sup_left hV))
      (T.sum_mem fun i _ ↦ T.smul_mem _ (T.neg_mem (ha _)))
  have hz (i) : P.embedding (Z i) ∈ T := by
    have h := he (X i)
    simp only [dual,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,if_true] at h
    exact (T.add_mem_iff_right (hx i)).mp h
  exact top_unique fun Y _ ↦ (T.add_mem_iff_left
    (T.sum_mem fun j _ ↦ T.smul_mem _ (hz j))).mp (he Y)

/-- The spanning identity for a full set of restricted Iwasawa coordinates.

Blueprint: unitary_shimura.split_radicals
-/
theorem RestrictedIwasawa.split_radicals (B : RestrictedIwasawa S N M) :
    Submodule.span ℂ N ⊔ Submodule.span ℂ M ⊔
      (⨅ y, LinearMap.ker (ad ℂ g (S.A y))) = ⊤ :=
  split_radicals_of_expansion S N M B.X B.γ B.weights B.opposite B.r B.dual B.expansion

end Langlands.RealCoveringGroups.StandardIntegral
