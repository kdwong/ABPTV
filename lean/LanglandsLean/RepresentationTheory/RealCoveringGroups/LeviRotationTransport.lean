import LanglandsLean.RepresentationTheory.RealCoveringGroups.DoubleCoverPullbackMonodromy
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootElementSpectral
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteCartanConstituents
import Mathlib.LinearAlgebra.RootSystem.Base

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

/-- A lift mapping the prescribed source half-turns to the ambient
half-turns or their inverses maps the generated Cartan subgroup into
the ambient Cartan. The pullback of the ambient action excludes the
eigenvalue minus one at every prescribed source half-turn.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_leviCartan_inducing_pullback
    {U E I J V : Type*} [Group U] [Group E] [AddCommGroup V] [Module ℂ V]
    (M : Subgroup U) (N : Subgroup E) (F : U →* E)
    (m : I → M) (n : J → N) (hgen : Subgroup.closure (Set.range m) = ⊤)
    (hm : ∀ i, ∃ j, F (m i : U) = (n j : E) ∨ F (m i : U) = (n j : E)⁻¹)
    (δ : Representation ℂ N V) (hδ : ∀ j, ¬ Module.End.HasEigenvalue (δ (n j)) (-1)) :
    ∃ L : M →* N, N.subtype.comp L = F.comp M.subtype ∧
      ∀ i, ¬ Module.End.HasEigenvalue ((δ.comp L) (m i)) (-1) := by
  let f := F.comp M.subtype
  have hM : ∀ x : M, f x ∈ N := by
    have hle : Subgroup.closure (Set.range m) ≤ N.comap f := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i, rfl⟩
      change F (m i : U) ∈ N
      obtain ⟨j, h | h⟩ := hm i
      · rw [h]
        exact (n j).property
      · rw [h]
        exact N.inv_mem (n j).property
    rw [hgen] at hle
    exact fun x ↦ hle (Subgroup.mem_top x)
  let L := f.codRestrict N hM
  refine ⟨L, rfl, fun i ↦ ?_⟩
  change ¬ Module.End.HasEigenvalue (δ (L (m i))) (-1)
  obtain ⟨j, h | h⟩ := hm i
  · rw [show L (m i) = n j from Subtype.ext h]
    exact hδ j
  · rw [show L (m i) = (n j)⁻¹ from Subtype.ext h, hasEigenvalue_inv_neg_one_iff]
    exact hδ j

/-- In the split case the base Cartan is generated by involutive
half-turns. Hence the pullback of the ambient inducing action to
that Cartan is trivial.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_splitLeviCartan_trivial_inducing_pullback
    {H E I J V : Type*} [Group H] [Group E] [AddCommGroup V] [Module ℂ V]
    (M : Subgroup H) (N : Subgroup E) (F : H →* E)
    (m : I → M) (n : J → N) (hgen : Subgroup.closure (Set.range m) = ⊤)
    (hsq : ∀ i, m i ^ 2 = 1)
    (hm : ∀ i, ∃ j, F (m i : H) = (n j : E) ∨ F (m i : H) = (n j : E)⁻¹)
    (δ : Representation ℂ N V) (hδ : ∀ j, ¬ Module.End.HasEigenvalue (δ (n j)) (-1)) :
    ∃ L : M →* N, N.subtype.comp L = F.comp M.subtype ∧ ∀ x : M, (δ.comp L) x = 1 := by
  obtain ⟨L, hL, hps⟩ := exists_leviCartan_inducing_pullback M N F m n hgen hm δ hδ
  exact ⟨L, hL, representation_eq_one_of_generated_by_involutions (δ.comp L) m hgen hsq hps⟩

/-- Genuineness and the half-turn condition pass to any selected
Cartan subrepresentation of the pullback along a lift preserving the
distinguished involution.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem leviCartan_genuine_and_endpoints_of_embedding
    {H G U E I V W : Type*} [Group H] [Group G] [Group U] [Group E]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (D : RealCoveringGroup.AlgebraicDoubleCover H U)
    (M : Subgroup H) (N : Subgroup G) (F : U →* E)
    (hFz : F D.z = C.z) (L : D.preimage M →* C.preimage N)
    (hL : (C.preimage N).subtype.comp L = F.comp (D.preimage M).subtype)
    (m : I → D.preimage M)
    (δ : Representation ℂ (C.preimage N) V) (hδ : (preimageCover C N).IsGenuine δ)
    (hneg : ∀ i, ¬ Module.End.HasEigenvalue ((δ.comp L) (m i)) (-1))
    (τ : Representation ℂ (D.preimage M) W)
    (l : Representation.IntertwiningMap τ (δ.comp L)) (hli : Function.Injective l) :
    (preimageCover D M).IsGenuine τ ∧
      ∀ i, ¬ Module.End.HasEigenvalue (τ (m i)) (-1) := by
  have hz : L (preimageCover D M).z = (preimageCover C N).z := by
    apply Subtype.ext
    change (L (preimageCover D M).z : E) = C.z
    exact (DFunLike.congr_fun hL (preimageCover D M).z).trans hFz
  constructor
  · intro v
    apply hli
    rw [l.isIntertwining, map_neg]
    change δ (L (preimageCover D M).z) (l v) = -(l v)
    rw [hz]
    exact hδ (l v)
  · intro i hi
    apply hneg i
    obtain ⟨v, hv⟩ := hi.exists_hasEigenvector
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := l v)
    refine ⟨?_, fun he ↦ hv.2 (hli (he.trans l.map_zero.symm))⟩
    rw [Module.End.mem_eigenspace_iff, ← l.isIntertwining, hv.apply_eq_smul, map_smul]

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

/-- In the connected case the distinguished involution is preserved.
Every irreducible subrepresentation of the pulled-back inducing action
is genuine and excludes the eigenvalue minus one at every half-turn.
If the original action is finite dimensional and nonzero and the
source Cartan is finite, such a subrepresentation exists.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_connectedLeviCartan_genuine_inducing_constituent
    {H G U E I J : Type*} {V : Type} [Group H] [Group G] [Group U] [Group E]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (D : RealCoveringGroup.AlgebraicDoubleCover H U)
    (M : Subgroup H) (N : Subgroup G) [Finite (D.preimage M)] (F : U →* E)
    (hFz : F D.z = C.z)
    (m : I → D.preimage M) (n : J → C.preimage N)
    (hgen : Subgroup.closure (Set.range m) = ⊤)
    (hm : ∀ i, ∃ j, F (m i : U) = (n j : E) ∨ F (m i : U) = (n j : E)⁻¹)
    (δ : Representation ℂ (C.preimage N) V) (hδ : (preimageCover C N).IsGenuine δ)
    (hps : ∀ j, ¬ Module.End.HasEigenvalue (δ (n j)) (-1)) :
    ∃ (L : D.preimage M →* C.preimage N) (τ : FDRep ℂ (D.preimage M))
      (l : Representation.IntertwiningMap τ.ρ (δ.comp L)),
      (C.preimage N).subtype.comp L = F.comp (D.preimage M).subtype ∧
      Function.Injective l ∧ Representation.IsIrreducible τ.ρ ∧
      (preimageCover D M).IsGenuine τ.ρ ∧
      ∀ i, ¬ Module.End.HasEigenvalue (τ.ρ (m i)) (-1) := by
  obtain ⟨L, hL, hneg⟩ :=
    exists_leviCartan_inducing_pullback (D.preimage M) (C.preimage N) F m n hgen hm δ hps
  obtain ⟨τ, l, hirr, hli⟩ := exists_irreducible_fdRep_intertwiner_of_finite (δ.comp L)
  exact ⟨L, τ, l, hL, hli, hirr,
    leviCartan_genuine_and_endpoints_of_embedding C D M N F hFz L hL m δ hδ hneg τ.ρ l hli⟩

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

variable [TopologicalSpace H]
  {U : Type*} [Group U] [TopologicalSpace U]
  (D : AlgebraicDoubleCover H U) (M : Subgroup H) (N : Subgroup G)
  (m : I → D.preimage M) (n : J → C.preimage N)
  (r : I → ℝ → U) (s : J → ℝ → E)
  (hrm : ∀ i, (m i : U) = r i Real.pi) (hsn : ∀ i, (n i : E) = s i Real.pi)
  (hrc : ∀ i, Continuous (r i)) (hsc : ∀ i, Continuous (s i))
  (hr0 : ∀ i, r i 0 = 1) (hs0 : ∀ i, s i 0 = 1)
  (hrp : ∀ i t, D.proj (r i t) = p i (sl2Rotation t))
  (hsp : ∀ i t, C.proj (s i t) = q i (sl2Rotation t))
  (hsneg : ∀ i t, s i (-t) = (s i t)⁻¹)
  (hr : ∀ i k, ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ t : ℝ,
    r k (Real.pi / 2) * r i t * (r k (Real.pi / 2))⁻¹ =
      r (P.reflectionPerm k i) (e * t))
  (hs : ∀ i k, ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ t : ℝ,
    s k (Real.pi / 2) * s i t * (s k (Real.pi / 2))⁻¹ =
      s (Q.reflectionPerm k i) (e * t))
  (hmap : ∀ i : Δ.support, f.comp (p i) = q (j i))
  (hgen : Subgroup.closure (Set.range m) = ⊤)

omit [TopologicalSpace H] in
include hrm hsn hrc hsc hr0 hs0 hrp hsp hsneg hr hs hmap in
private theorem matchedLeviHalfTurns_of_coverLift
    (hC : IsTopologicalDoubleCover C)
    (F : U →* E) (hF : Continuous F) (hFproj : C.proj.comp F = f.comp D.proj) :
    ∀ i, ∃ j, F (m i : U) = (n j : E) ∨ F (m i : U) = (n j : E)⁻¹ := by
  have hrot := exists_map_liftedRotation_eq_or_reverse_of_simple P Q Δ C f p q j D hC F hF hFproj
    hmap r s hrc hsc hr0 hs0 hrp hsp hsneg hr hs
  intro i
  obtain ⟨k, e, he, h⟩ := hrot i
  refine ⟨k, ?_⟩
  rw [hrm, hsn]
  rcases he with rfl | rfl
  · exact Or.inl (by simpa only [one_mul] using h Real.pi)
  · exact Or.inr (by simpa only [neg_one_mul, hsneg] using h Real.pi)

omit [TopologicalSpace H] in
include hrm hsn hrc hsc hr0 hs0 hrp hsp hsneg hr hs hmap hgen in
/-- A fixed cover lift restricts to the compact Cartan and transports
the half-turn exclusion to the resulting Cartan pullback.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_leviCartan_inducing_pullback_of_coverLift
    {V : Type*} [AddCommGroup V] [Module ℂ V] (hC : IsTopologicalDoubleCover C)
    (F : U →* E) (hF : Continuous F) (hFproj : C.proj.comp F = f.comp D.proj)
    (δ : Representation ℂ (C.preimage N) V)
    (hδ : ∀ i, ¬ Module.End.HasEigenvalue (δ (n i)) (-1)) :
    ∃ L : D.preimage M →* C.preimage N,
      (C.preimage N).subtype.comp L = F.comp (D.preimage M).subtype ∧
      ∀ i, ¬ Module.End.HasEigenvalue ((δ.comp L) (m i)) (-1) :=
  exists_leviCartan_inducing_pullback (D.preimage M) (C.preimage N) F m n hgen
    (matchedLeviHalfTurns_of_coverLift P Q Δ C f p q j D M N m n r s
      hrm hsn hrc hsc hr0 hs0 hrp hsp hsneg hr hs hmap hC F hF hFproj) δ hδ

include hrm hsn hrc hsc hr0 hs0 hrp hsp hsneg hr hs hmap hgen in
/-- A fixed lift from the split base has trivial inducing action on
the base compact Cartan.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_splitLeviCartan_trivial_inducing_of_coverLift
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hC : IsTopologicalDoubleCover C) (hD : IsCoveringMap (D.proj : U → H))
    (F : H →* E) (hF : Continuous F) (hFproj : C.proj.comp F = f)
    (δ : Representation ℂ (C.preimage N) V)
    (hδ : ∀ i, ¬ Module.End.HasEigenvalue (δ (n i)) (-1)) :
    ∃ L : M →* C.preimage N,
      (C.preimage N).subtype.comp L = F.comp M.subtype ∧ ∀ x, (δ.comp L) x = 1 := by
  let m' : I → M := (preimageCover D M).proj ∘ m
  have hgen' : Subgroup.closure (Set.range m') = ⊤ := by
    dsimp only [m']
    rw [Set.range_comp, ← MonoidHom.map_closure, hgen]
    exact Subgroup.map_top_of_surjective _ (preimageCover D M).surjective
  have hsq (i : I) : m' i ^ 2 = 1 := by
    apply Subtype.ext
    change D.proj (m i : U) ^ 2 = 1
    rw [hrm, hrp, pow_two, ← map_mul, ← sl2Rotation_add, ← two_mul, sl2Rotation_two_pi,
      map_one]
  have hproj : C.proj.comp (F.comp D.proj) = f.comp D.proj := by
    apply MonoidHom.ext
    intro x
    exact DFunLike.congr_fun hFproj (D.proj x)
  exact exists_splitLeviCartan_trivial_inducing_pullback M (C.preimage N) F m' n hgen' hsq
    (matchedLeviHalfTurns_of_coverLift P Q Δ C f p q j D M N m n r s
      hrm hsn hrc hsc hr0 hs0 hrp hsp hsneg hr hs hmap hC
      (F.comp D.proj) (hF.comp hD.continuous) hproj) δ hδ

include hrm hsn hrc hsc hr0 hs0 hrp hsp hsneg hr hs hmap hgen in
/-- If the pullback splits, the section restricts the ambient inducing
action to the trivial action on the base compact Cartan. The projected
half-turns generate that Cartan and have square one.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_splitLeviCartan_trivial_inducing_of_section
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hC : IsTopologicalDoubleCover C) (hD : IsCoveringMap (D.proj : U → H))
    (sectionHom : H →* doubleCoverPullbackSubgroup C f) (hsection : Continuous sectionHom)
    (hsectionProj : (doubleCoverPullback C f).proj.comp sectionHom = MonoidHom.id H)
    (δ : Representation ℂ (C.preimage N) V)
    (hδ : ∀ i, ¬ Module.End.HasEigenvalue (δ (n i)) (-1)) :
    ∃ (F : H →* E) (L : M →* C.preimage N),
      Continuous F ∧ C.proj.comp F = f ∧
      (C.preimage N).subtype.comp L = F.comp M.subtype ∧ ∀ x, (δ.comp L) x = 1 := by
  obtain ⟨F, hF, hFproj⟩ :=
    exists_coverLift_of_doubleCoverPullback_section C f sectionHom hsection hsectionProj
  obtain ⟨L, hL, htriv⟩ := exists_splitLeviCartan_trivial_inducing_of_coverLift
    P Q Δ C f p q j D M N m n r s hrm hsn hrc hsc hr0 hs0 hrp hsp hsneg hr hs hmap hgen
    hC hD F hF hFproj δ hδ
  exact ⟨F, L, hF, hFproj, hL, htriv⟩

include hrm hsn hrc hsc hr0 hs0 hrp hsp hsneg hr hs hmap hgen in
/-- If the pullback is equivalent to the prescribed connected cover, the
inducing action pulled back to its compact Cartan contains an irreducible
genuine constituent satisfying the pseudospherical endpoint condition.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_connectedLeviCartan_genuine_inducing_of_equiv
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    [Finite M] (hC : IsTopologicalDoubleCover C)
    (e : doubleCoverPullbackSubgroup C f ≃ₜ* U)
    (he : ∀ x, D.proj (e x) = (doubleCoverPullback C f).proj x)
    (hz : e (doubleCoverPullback C f).z = D.z)
    (δ : Representation ℂ (C.preimage N) V) (hδ : (preimageCover C N).IsGenuine δ)
    (hps : ∀ i, ¬ Module.End.HasEigenvalue (δ (n i)) (-1)) :
    ∃ (F : U →* E) (L : D.preimage M →* C.preimage N) (τ : FDRep ℂ (D.preimage M))
      (l : Representation.IntertwiningMap τ.ρ (δ.comp L)),
      Continuous F ∧ C.proj.comp F = f.comp D.proj ∧ F D.z = C.z ∧
      (C.preimage N).subtype.comp L = F.comp (D.preimage M).subtype ∧
      Function.Injective l ∧ Representation.IsIrreducible τ.ρ ∧
      (preimageCover D M).IsGenuine τ.ρ ∧
      ∀ i, ¬ Module.End.HasEigenvalue (τ.ρ (m i)) (-1) := by
  obtain ⟨F, hF, hFproj, hFz⟩ := exists_coverLift_of_doubleCoverPullback_equiv C f D e he hz
  let d := preimageCover D M
  let : Finite (D.preimage M) := d.proj.finite_iff_finite_ker_range.mpr
    ⟨proj_ker_finite d, inferInstance⟩
  obtain ⟨L, hL, hneg⟩ := exists_leviCartan_inducing_pullback_of_coverLift
    P Q Δ C f p q j D M N m n r s hrm hsn hrc hsc hr0 hs0 hrp hsp hsneg hr hs hmap hgen
    hC F hF hFproj δ hps
  obtain ⟨τ, l, hirr, hli⟩ := exists_irreducible_fdRep_intertwiner_of_finite (δ.comp L)
  have ⟨hτ, hτps⟩ := leviCartan_genuine_and_endpoints_of_embedding C D M N F hFz L hL m δ hδ
    hneg τ.ρ l hli
  exact ⟨F, L, τ, l, hF, hFproj, hFz, hL, hli, hirr, hτ, hτps⟩

end RotationLifts

end Langlands.RealCoveringGroups
