import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.PowerSumIdeal

/-! # Vanishing of sufficiently long products of commuting operators -/

noncomputable section

open Module
open scoped IsMulCommutative

namespace Langlands.HarishChandra.Osborne

set_option maxHeartbeats 1200000 in
/-- Power sums or individual nilpotence indices suffice to obtain common
nilpotence there for every operator in the span.

Blueprint: harish_chandra.commuting_powers
-/
theorem commuting_products {g Q ι : Type*} [AddCommGroup g] [Module ℂ g]
    [AddCommGroup Q] [Module ℂ Q] [Fintype ι] (s : g →ₗ[ℂ] End ℂ Q)
    (a : ι → g) (S : Set Q) (hc : ∀ X Y, s X * s Y = s Y * s X)
    (hs : ∀ X, s X ∈ Submodule.span ℂ (Set.range fun i ↦ s (a i)))
    (hp : (∀ d : ℕ, 0 < d → ∀ v ∈ S, (∑ i, (s (a i))^d) v = 0) ∨
      ∀ i, ∃ d : ℕ, ∀ v ∈ S, (s (a i) ^ d) v = 0) :
    ∃ n : ℕ, ∀ l : List g, l.length = n → ∀ v ∈ S, (l.map s).prod v = 0 := by
  let R := Algebra.adjoin ℂ (Set.range s)
  have : IsMulCommutative ↥(Algebra.adjoin ℂ (Set.range s)) := Algebra.isMulCommutative_adjoin ℂ (by
    rintro _ ⟨X,rfl⟩ _ ⟨Y,rfl⟩
    exact hc X Y)
  let : CommRing R := inferInstanceAs (CommRing ↥(Algebra.adjoin ℂ (Set.range s)))
  let t : g → R := fun X ↦ ⟨s X, Algebra.subset_adjoin (Set.mem_range_self X)⟩
  let I : Ideal R :=
    { carrier := {T | ∀ v ∈ S, T.val v = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun {T U} ht hu v hv ↦ by
        change T.val v + U.val v = 0
        rw [ht v hv,hu v hv,add_zero]
      smul_mem' := fun T U hu v hv ↦ by
        change T.val (U.val v) = 0
        rw [hu v hv,map_zero] }
  let J := Ideal.span (Set.range fun i ↦ t (a i))
  have hin (X) : t X ∈ J := by
    have he : s X ∈ (J.restrictScalars ℂ).map R.val.toLinearMap := by
      refine (Submodule.span_le.mpr ?_ : Submodule.span ℂ (Set.range fun i ↦ s (a i)) ≤
        (J.restrictScalars ℂ).map R.val.toLinearMap) (hs X)
      rintro _ ⟨j,rfl⟩
      exact ⟨t (a j),show t (a j) ∈ J from Ideal.subset_span ⟨j,rfl⟩,rfl⟩
    obtain ⟨y,hy,h⟩ := he
    exact (show y = t X from Subtype.ext h) ▸ (show y ∈ J from hy)
  have hex : ∃ n : ℕ, J ^ n ≤ I := by
    rcases hp with hp | hp
    · apply power_sum_ideal (fun i ↦ t (a i)) I
      intro d hd v hv
      change R.val (∑ i, (t (a i))^d) v = 0
      simp_rw [map_sum,map_pow]
      exact hp d hd v hv
    · apply Ideal.exists_pow_le_of_le_radical_of_fg _
        (Submodule.fg_span (Set.finite_range fun i ↦ t (a i)))
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i,rfl⟩
      obtain ⟨d,hd⟩ := hp i
      refine ⟨d,fun v hv ↦ ?_⟩
      change R.val (t (a i) ^ d) v = 0
      rw [map_pow]
      exact hd v hv
  obtain ⟨n,hn⟩ := hex
  refine ⟨n,fun l hl v hv ↦ ?_⟩
  have hm (l : List g) : (l.map t).prod ∈ J^l.length := by
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.map_cons,List.prod_cons,List.length_cons,pow_succ']
      exact Ideal.mul_mem_mul (hin x) ih
  have h := hm l
  rw [hl] at h
  have he : R.val (l.map t).prod v = 0 := (show (l.map t).prod ∈ I from hn h) v hv
  rw [map_list_prod,List.map_map] at he
  exact he

/-- Power sums on a set of vectors suffice to obtain common
nilpotence there for every operator in the span.

Blueprint: harish_chandra.commuting_powers
-/
theorem commuting_powers {g Q ι : Type*} [AddCommGroup g] [Module ℂ g]
    [AddCommGroup Q] [Module ℂ Q] [Fintype ι] (s : g →ₗ[ℂ] End ℂ Q)
    (a : ι → g) (S : Set Q) (hc : ∀ X Y, s X * s Y = s Y * s X)
    (hs : ∀ X, s X ∈ Submodule.span ℂ (Set.range fun i ↦ s (a i)))
    (hp : ∀ d : ℕ, 0 < d → ∀ v ∈ S, (∑ i, (s (a i))^d) v = 0) :
    ∃ n : ℕ, ∀ l : List g, l.length = n → ∀ v ∈ S, (l.map s).prod v = 0 := by
  exact commuting_products s a S hc hs (Or.inl hp)

end Langlands.HarishChandra.Osborne
