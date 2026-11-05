import Mathlib.RepresentationTheory.Intertwining
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerQuotients

/-!
# Generation of the action on representation classes

The home entry is `unitary_shimura.pseudospherical_weyl_invariance`.
Invariance under the specified reflection automorphisms and inner
automorphisms implies invariance under the subgroup that they generate.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

variable {R M V : Type*} [CommSemiring R] [Group M] [AddCommGroup V] [Module R V]

/-- Inner automorphisms preserve the isomorphism class of a representation.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem nonempty_equiv_comp_conj (ρ : Representation R M V) (x : M) :
    Nonempty (Representation.Equiv ρ (ρ.comp (MulAut.conj x).toMonoidHom)) := by
  refine ⟨Representation.Equiv.mk
    (LinearMap.GeneralLinearGroup.toLinearEquiv (ρ.toHomUnits x)) (fun g ↦ ?_)⟩
  change ρ x * ρ g = ρ (x * g * x⁻¹) * ρ x
  rw [← map_mul, ← map_mul]
  simp [mul_assoc]

/-- If twisting by each of the generating automorphisms preserves the
representation up to equivalence, then twisting by every element of the
subgroup they generate preserves it up to equivalence.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem nonempty_equiv_comp_of_mem_closure
    (ρ : Representation R M V) (S : Set (MulAut M))
    (hS : ∀ w ∈ S, Nonempty (Representation.Equiv ρ (ρ.comp w.toMonoidHom)))
    (w : MulAut M) (hw : w ∈ Subgroup.closure S) :
    Nonempty (Representation.Equiv ρ (ρ.comp w.toMonoidHom)) := by
  induction hw using Subgroup.closure_induction with
  | mem u hu => exact hS u hu
  | one => exact ⟨Representation.Equiv.refl ρ⟩
  | mul u v _ _ hu hv =>
    obtain ⟨e⟩ := hu
    obtain ⟨f⟩ := hv
    have ef : Representation.Equiv (ρ.comp v.toMonoidHom)
        (ρ.comp (u * v).toMonoidHom) :=
      Representation.Equiv.mk e.toLinearEquiv (fun m ↦ e.1.2 (v m))
    exact ⟨f.trans ef⟩
  | inv u _ hu =>
    obtain ⟨e⟩ := hu
    refine ⟨Representation.Equiv.mk e.symm.toLinearEquiv fun m ↦ ?_⟩
    have he := e.symm.1.2 (u⁻¹ m)
    change e.symm.toLinearMap ∘ₗ ρ (u (u⁻¹ m)) =
      ρ (u⁻¹ m) ∘ₗ e.symm.toLinearMap at he
    change e.symm.toLinearMap ∘ₗ ρ m = ρ (u⁻¹ m) ∘ₗ e.symm.toLinearMap
    simpa only [MulAut.inv_apply, MulEquiv.apply_symm_apply] using he

/-- For a quotient of a group of automorphisms, invariance under chosen
lifts of the generators implies invariance under all representatives if
the kernel acts by inner automorphisms.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem nonempty_equiv_comp_of_quotient_generators
    {N Q ι : Type*} [Group N] [Group Q]
    (ρ : Representation R M V) (act : N →* MulAut M)
    (p : N →* Q) (s : ι → N)
    (hgen : Subgroup.closure (Set.range fun i ↦ p (s i)) = ⊤)
    (hinner : ∀ n ∈ p.ker, ∃ m, act n = MulAut.conj m)
    (hs : ∀ i, Nonempty (Representation.Equiv ρ (ρ.comp (act (s i)).toMonoidHom)))
    (n : N) : Nonempty (Representation.Equiv ρ (ρ.comp (act n).toMonoidHom)) := by
  let S := Set.range s ∪ (p.ker : Set N)
  let B := Subgroup.closure S
  have hmap : B.map p = ⊤ := by
    apply eq_top_iff.mpr
    rw [← hgen]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨s i, Subgroup.subset_closure (Or.inl ⟨i, rfl⟩), rfl⟩
  have hn : n ∈ B := by
    have hpn : p n ∈ B.map p := by rw [hmap]; exact Subgroup.mem_top _
    obtain ⟨b, hb, he⟩ := hpn
    have hk : n * b⁻¹ ∈ p.ker := by simp [he]
    have hnb : n * b⁻¹ ∈ B := Subgroup.subset_closure (Or.inr hk)
    simpa using B.mul_mem hnb hb
  refine nonempty_equiv_comp_of_mem_closure ρ (act '' S) ?_ (act n) ?_
  · intro w hw
    obtain ⟨u, hu, rfl⟩ := hw
    change u ∈ Set.range s ∪ (p.ker : Set N) at hu
    rcases hu with h | hker
    · obtain ⟨i, rfl⟩ := h
      exact hs i
    · obtain ⟨m, hm⟩ := hinner u hker
      rw [hm]
      exact nonempty_equiv_comp_conj ρ m
  · have hle : B ≤ (Subgroup.closure (act '' S)).comap act :=
      (Subgroup.closure_le _).mpr (fun u hu ↦ Subgroup.subset_closure ⟨u, hu, rfl⟩)
    exact hle hn

/-- Conjugation by the normalizer of `A` in `K` preserves the intersection
of `K` with `A`.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
def compactNormalizerConj {G : Type*} [Group G] (A K : Subgroup G) :
    ↥(K ⊓ Subgroup.normalizer A) →* MulAut ↥(K ⊓ A : Subgroup G) :=
  (K ⊓ A).normalizerMonoidHom.comp (Subgroup.inclusion
    ((inf_le_inf K.le_normalizer le_rfl).trans Subgroup.inf_normalizer_le_normalizer_inf))

/-- The action on representations of the compact Cartan intersection is
fixed by the full normalizer quotient as soon as the representatives of
generators fix the class. The kernel acts by the corresponding inner
automorphisms of the actual intersection.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem nonempty_equiv_comp_of_compactNormalizer_generators
    {G ι : Type*} [Group G] (A K : Subgroup G) (ρ : Representation R ↥(K ⊓ A : Subgroup G) V)
    (s : ι → ↥(K ⊓ Subgroup.normalizer A))
    (hgen : Subgroup.closure (Set.range fun i ↦
      QuotientGroup.mk' (A.subgroupOf (K ⊓ Subgroup.normalizer A)) (s i)) = ⊤)
    (hs : ∀ i, Nonempty (Representation.Equiv ρ
      (ρ.comp (compactNormalizerConj A K (s i)).toMonoidHom)))
    (n : ↥(K ⊓ Subgroup.normalizer A)) :
    Nonempty (Representation.Equiv ρ (ρ.comp (compactNormalizerConj A K n).toMonoidHom)) := by
  refine nonempty_equiv_comp_of_quotient_generators ρ (compactNormalizerConj A K)
    (QuotientGroup.mk' (A.subgroupOf (K ⊓ Subgroup.normalizer A))) s hgen ?_ hs n
  intro u hu
  have hA : (u : G) ∈ A :=
    (QuotientGroup.eq_one_iff (N := A.subgroupOf (K ⊓ Subgroup.normalizer A)) u).mp hu
  refine ⟨⟨u, u.property.1, hA⟩, ?_⟩
  ext v
  rfl

/-- For a surjective projection, lifted representatives that preserve a
representation up to equivalence suffice for invariance under the entire
covering normalizer if their images generate the base normalizer quotient.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem nonempty_equiv_comp_of_coveringNormalizer_generators
    {E G J : Type*} [Group E] [Group G] (p : E →* G) (hp : Function.Surjective p)
    (A K : Subgroup G)
    (ρ : Representation R ↥(K.comap p ⊓ A.comap p) V)
    (s : J → ↥(K.comap p ⊓ Subgroup.normalizer (A.comap p)))
    (r : J → ↥(K ⊓ Subgroup.normalizer A)) (hproj : ∀ i, p (s i) = (r i : G))
    (hgen : Subgroup.closure (Set.range fun i ↦
      QuotientGroup.mk' (A.subgroupOf (K ⊓ Subgroup.normalizer A)) (r i)) = ⊤)
    (hs : ∀ i, Nonempty (Representation.Equiv ρ
      (ρ.comp (compactNormalizerConj (A.comap p) (K.comap p) (s i)).toMonoidHom)))
    (n : ↥(K.comap p ⊓ Subgroup.normalizer (A.comap p))) :
    Nonempty (Representation.Equiv ρ
      (ρ.comp (compactNormalizerConj (A.comap p) (K.comap p) n).toMonoidHom)) := by
  let B := A.comap p
  let L := K.comap p
  let F := normalizerQuotientComapEquiv p hp A K
  let q := QuotientGroup.mk' (B.subgroupOf (L ⊓ Subgroup.normalizer B))
  have hF (i : J) : F (q (s i)) = QuotientGroup.mk (r i) := by
    change QuotientGroup.mk (⟨p (s i), _⟩ : ↥(K ⊓ Subgroup.normalizer A)) =
      QuotientGroup.mk (r i)
    exact congrArg QuotientGroup.mk (Subtype.ext (hproj i))
  have hgenE : Subgroup.closure (Set.range fun i ↦ q (s i)) = ⊤ := by
    apply Subgroup.map_injective (f := F.toMonoidHom) F.injective
    rw [Subgroup.map_top_of_surjective F.toMonoidHom F.surjective, MonoidHom.map_closure,
      ← Set.range_comp]
    change Subgroup.closure (Set.range fun i ↦ F (q (s i))) = ⊤
    simp only [hF]
    exact hgen
  exact nonempty_equiv_comp_of_compactNormalizer_generators B L ρ s hgenE hs n

end Langlands.RealCoveringGroups
