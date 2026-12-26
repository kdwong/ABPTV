import LanglandsLean.RepresentationTheory.RealCoveringGroups.DoubleCoverPullbackMonodromy
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootElementSpectral
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteCartanConstituents

/-! # Transport of the normalized rotations of a Levi factor -/

namespace Langlands.RealCoveringGroups

private theorem rotation_conj_signed_quarter
    {J E : Type*} [Group E] (r : J → ℝ → E) (w : J → J → J)
    (hw : ∀ k, Function.Involutive (w k))
    (hneg : ∀ i t, r i (-t) = (r i t)⁻¹)
    (hconj : ∀ i k, ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ t : ℝ,
      r k (Real.pi / 2) * r i t * (r k (Real.pi / 2))⁻¹ = r (w k i) (e * t))
    (i k : J) (d : ℝ) (hd : d = 1 ∨ d = -1) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ t : ℝ,
      r k (d * (Real.pi / 2)) * r i t * (r k (d * (Real.pi / 2)))⁻¹ = r (w k i) (e * t) := by
  rcases hd with rfl | rfl
  · simpa only [one_mul] using hconj i k
  · obtain ⟨e, he, h⟩ := hconj (w k i) k
    have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
    refine ⟨e, he, fun t ↦ ?_⟩
    have ht := h (e * t)
    rw [hw k i, ← mul_assoc e e t, hee, one_mul] at ht
    simp only [neg_one_mul, hneg, inv_inv]
    rw [← ht]
    group

set_option maxHeartbeats 900000 in
/-- Signed rotation matching stays in a set of target roots closed
under the reflections of its own roots, provided all the matched
simple roots lie in that set.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_map_rotation_eq_or_reverse_of_simple_in
    {I J U E X Y X' Y' : Type*} [Finite I] [Group U] [Group E]
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup X'] [Module ℝ X'] [AddCommGroup Y'] [Module ℝ Y']
    (P : RootPairing I ℝ X Y) (Q : RootPairing J ℝ X' Y')
    [P.IsCrystallographic] [P.IsReduced] (Δ : P.Base)
    (F : U →* E) (r : I → ℝ → U) (s : J → ℝ → E) (j : Δ.support → J)
    (S : Set J) (hj : ∀ i, j i ∈ S)
    (hS : ∀ a ∈ S, ∀ b ∈ S, Q.reflectionPerm b a ∈ S)
    (hsimple : ∀ i : Δ.support, ∀ t : ℝ, F (r i t) = s (j i) t)
    (hneg : ∀ i t, s i (-t) = (s i t)⁻¹)
    (hr : ∀ i k, ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ t : ℝ,
      r k (Real.pi / 2) * r i t * (r k (Real.pi / 2))⁻¹ =
        r (P.reflectionPerm k i) (e * t))
    (hs : ∀ i k, ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ t : ℝ,
      s k (Real.pi / 2) * s i t * (s k (Real.pi / 2))⁻¹ =
        s (Q.reflectionPerm k i) (e * t)) :
    ∀ i, ∃ k ∈ S, ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ t : ℝ, F (r i t) = s k (e * t) := by
  let Matches (i : I) : Prop :=
    ∃ k ∈ S, ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ t : ℝ, F (r i t) = s k (e * t)
  have reflect (i k : I) (hi : Matches i) (hk : Matches k) :
      Matches (P.reflectionPerm k i) := by
    obtain ⟨a, hSa, e, he, ha⟩ := hi
    obtain ⟨b, hSb, d, hd, hb⟩ := hk
    obtain ⟨u, hu, hrot⟩ := hr i k
    obtain ⟨v, hv, hambient⟩ := rotation_conj_signed_quarter s
      (fun k i ↦ Q.reflectionPerm k i) Q.reflectionPerm_involutive hneg hs a b d hd
    have huu : u * u = 1 := by rcases hu with rfl | rfl <;> norm_num
    refine ⟨Q.reflectionPerm b a, hS a hSa b hSb, v * (e * u), ?_, fun t ↦ ?_⟩
    · rcases he with rfl | rfl <;> rcases hu with rfl | rfl <;>
        rcases hv with rfl | rfl <;> norm_num
    · have h := congrArg F (hrot (u * t))
      rw [← mul_assoc u u t, huu, one_mul] at h
      rw [map_mul, map_mul, map_inv, hb, ha] at h
      rw [← h, hambient, mul_assoc v (e * u) t, mul_assoc e u t]
  intro i
  refine Δ.induction_reflect (p := Matches) i (fun k hk ↦ reflect k k hk hk) ?_ ?_
  · intro k hk
    exact ⟨j ⟨k, hk⟩, hj ⟨k, hk⟩, 1, Or.inl rfl, fun t ↦ by simpa only [one_mul] using hsimple ⟨k, hk⟩ t⟩
  · intro i k hi hk
    exact reflect i k hi ⟨j ⟨k, hk⟩, hj ⟨k, hk⟩, 1, Or.inl rfl, fun t ↦ by
      simpa only [one_mul] using hsimple ⟨k, hk⟩ t⟩

set_option maxHeartbeats 900000 in
/-- Suppose the simple source rotations map to prescribed target rotations.
If the quarter-turns in both families realize the corresponding root
reflections up to reversal, every source rotation maps to a prescribed
target rotation up to reversal.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_map_rotation_eq_or_reverse_of_simple
    {I J U E X Y X' Y' : Type*} [Finite I] [Group U] [Group E]
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup X'] [Module ℝ X'] [AddCommGroup Y'] [Module ℝ Y']
    (P : RootPairing I ℝ X Y) (Q : RootPairing J ℝ X' Y')
    [P.IsCrystallographic] [P.IsReduced] (Δ : P.Base)
    (F : U →* E) (r : I → ℝ → U) (s : J → ℝ → E) (j : Δ.support → J)
    (hsimple : ∀ i : Δ.support, ∀ t : ℝ, F (r i t) = s (j i) t)
    (hneg : ∀ i t, s i (-t) = (s i t)⁻¹)
    (hr : ∀ i k, ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ t : ℝ,
      r k (Real.pi / 2) * r i t * (r k (Real.pi / 2))⁻¹ =
        r (P.reflectionPerm k i) (e * t))
    (hs : ∀ i k, ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ t : ℝ,
      s k (Real.pi / 2) * s i t * (s k (Real.pi / 2))⁻¹ =
        s (Q.reflectionPerm k i) (e * t)) :
    ∀ i, ∃ k : J, ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ t : ℝ, F (r i t) = s k (e * t) := by
  intro i
  obtain ⟨k, _, e, he, h⟩ :=
    exists_map_rotation_eq_or_reverse_of_simple_in P Q Δ F r s j Set.univ
      (fun _ ↦ Set.mem_univ _) (fun _ _ _ _ ↦ Set.mem_univ _) hsimple hneg hr hs i
  exact ⟨k, e, he, h⟩

set_option backward.isDefEq.respectTransparency false in
/-- Each irreducible Cartan subrepresentation of the trivial split
pullback is the scalar trivial type.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem nonempty_trivialCartanEquiv_of_splitLeviCartan_embedding
    {M N V W : Type*} [Group M] [Group N]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (L : M →* N) (δ : Representation ℂ N V) (hδ : ∀ m, (δ.comp L) m = 1)
    (τ : Representation ℂ M W) [Representation.IsIrreducible τ]
    (l : Representation.IntertwiningMap τ (δ.comp L)) (hl : Function.Injective l) :
    Nonempty (Representation.Equiv (Representation.trivial ℂ M ℂ) τ) := by
  have hτ (m : M) : τ m = 1 := by
    apply LinearMap.ext
    intro w
    apply hl
    change l (τ m w) = l w
    exact (l.isIntertwining _ _ m w).trans
      (congrArg (fun e : Module.End ℂ V ↦ e (l w)) (hδ m))
  let : Nontrivial τ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ M) τ.asModule
  let : Nontrivial W := τ.asModuleEquiv.symm.toEquiv.nontrivial
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  let A : ℂ →ₗ[ℂ] W := LinearMap.id.smulRight w
  let a : Representation.IntertwiningMap (Representation.trivial ℂ M ℂ) τ :=
    ⟨A, fun m ↦ by
      change A.comp 1 = (τ m).comp A
      simp only [hτ, Module.End.one_eq_id, LinearMap.comp_id, LinearMap.id_comp]⟩
  have ha : a ≠ 0 := by
    intro h
    have h₁ : (1 : ℂ) • w = 0 := DFunLike.congr_fun h 1
    exact hw ((one_smul ℂ w).symm.trans h₁)
  exact ⟨a.ofBijective ⟨smul_left_injective ℂ hw,
    (Representation.IsIrreducible.surjective_or_eq_zero a).resolve_right ha⟩⟩

section RotationLifts

open RealCoveringGroup

variable {H G E I J X Y X' Y' : Type*} [Group H] [Group G] [Group E]
  [TopologicalSpace G] [TopologicalSpace E] [IsTopologicalGroup G] [IsTopologicalGroup E]
  [Finite I] [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup X'] [Module ℝ X'] [AddCommGroup Y'] [Module ℝ Y']
  (P : RootPairing I ℝ X Y) (Q : RootPairing J ℝ X' Y')
  [P.IsCrystallographic] [P.IsReduced] (Δ : P.Base)
  (C : AlgebraicDoubleCover G E)
  (f : H →* G) (p : I → RealSL 2 →* H) (q : J → RealSL 2 →* G) (j : Δ.support → J)

/-- Equality of the simple rank-one homomorphisms determines the lifted
rotations at all roots, up to reversal, for any continuous homomorphism
over the factor map.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_map_liftedRotation_eq_or_reverse_of_simple
    {W : Type*} [Group W] [TopologicalSpace W]
    (D' : AlgebraicDoubleCover H W) (hC : IsTopologicalDoubleCover C)
    (F : W →* E) (hF : Continuous F) (hFproj : C.proj.comp F = f.comp D'.proj)
    (hmap : ∀ i : Δ.support, f.comp (p i) = q (j i))
    (r : I → ℝ → W) (s : J → ℝ → E)
    (hrc : ∀ i, Continuous (r i)) (hsc : ∀ i, Continuous (s i))
    (hr0 : ∀ i, r i 0 = 1) (hs0 : ∀ i, s i 0 = 1)
    (hrp : ∀ i t, D'.proj (r i t) = p i (sl2Rotation t))
    (hsp : ∀ i t, C.proj (s i t) = q i (sl2Rotation t))
    (hsneg : ∀ i t, s i (-t) = (s i t)⁻¹)
    (hr : ∀ i k, ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ t : ℝ,
      r k (Real.pi / 2) * r i t * (r k (Real.pi / 2))⁻¹ =
        r (P.reflectionPerm k i) (e * t))
    (hs : ∀ i k, ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ t : ℝ,
      s k (Real.pi / 2) * s i t * (s k (Real.pi / 2))⁻¹ =
        s (Q.reflectionPerm k i) (e * t)) :
    ∀ i, ∃ k : J, ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ t : ℝ, F (r i t) = s k (e * t) := by
  apply exists_map_rotation_eq_or_reverse_of_simple P Q Δ F r s j ?_ hsneg hr hs
  intro i
  exact map_rankOneRotationLift_eq_of_coverHom C D' hC f F hF hFproj
    (p i) (q (j i)) (hmap i) (r i) (s (j i)) (hrc i) (hsc (j i))
    (hr0 i) (hs0 (j i)) (hrp i) (hsp (j i))

end RotationLifts

end Langlands.RealCoveringGroups
