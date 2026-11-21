import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExternalTensorCommonEigenvector
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteWeylSign
import Mathlib.RepresentationTheory.Basic

/-! # Root-pair sign containment in an external tensor product -/

noncomputable section

open RootPairing
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

section Left

variable {ι κ X Y X' Y' H U V : Type*} [Group H]
  [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup X'] [Module ℝ X'] [FiniteDimensional ℝ X'] [AddCommGroup Y'] [Module ℝ Y']
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [Nontrivial V]
  (P : RootPairing ι ℝ X Y) (Q : RootPairing κ ℝ X' Y')
  (ρ : Representation ℂ Q.weylGroup U) (σ : Representation ℂ H V)
  (p : P.weylGroup →* Q.weylGroup × H)

set_option quotPrecheck false in
local notation "τ" =>
  (Representation.tprod (ρ.comp (MonoidHom.fst Q.weylGroup H))
    (σ.comp (MonoidHom.snd Q.weylGroup H))).comp p

/-- If two root reflections act in the first factor, the corresponding
root-pair subgroup contains sign exactly when its first-factor image
does, provided the second representation space is nonzero.

Blueprint: unitary_shimura.petite_rank_two_relations
-/
theorem containsRootPairSign_externalTensor_left_iff {i j : ι} {s t : κ}
    (hi : p (weylGroup.ofIdx P i) = (weylGroup.ofIdx Q s, 1))
    (hj : p (weylGroup.ofIdx P j) = (weylGroup.ofIdx Q t, 1)) :
    ContainsRootPairSign P τ i j ↔ ContainsRootPairSign Q ρ s t := by
  rw [containsRootPairSign_iff_exists_negative_eigenvector,
    containsRootPairSign_iff_exists_negative_eigenvector]
  have hop (a : ι) (b : κ) (h : p (weylGroup.ofIdx P a) = (weylGroup.ofIdx Q b, 1)) :
      τ (weylGroup.ofIdx P a) =
        TensorProduct.map (ρ (weylGroup.ofIdx Q b)) (LinearMap.id : V →ₗ[ℂ] V) := by
    simp only [MonoidHom.comp_apply, Representation.tprod_apply, h]
    change TensorProduct.map (ρ (weylGroup.ofIdx Q b)) (σ 1) = _
    exact congrArg (TensorProduct.map (ρ (weylGroup.ofIdx Q b))) (map_one σ)
  rw [hop i s hi, hop j t hj]
  simpa only [Bool.forall_bool, cond_false, cond_true, neg_one_smul] using
    (exists_commonEigenvector_tensor_id_iff (V := V)
      (fun b : Bool ↦ bif b then ρ (weylGroup.ofIdx Q t) else ρ (weylGroup.ofIdx Q s))
      (fun _ ↦ (-1 : ℂ)))

end Left

section Right

variable {ι κ X Y X' Y' H U V : Type*} [Group H]
  [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup X'] [Module ℝ X'] [FiniteDimensional ℝ X'] [AddCommGroup Y'] [Module ℝ Y']
  [AddCommGroup U] [Module ℂ U] [Nontrivial U] [AddCommGroup V] [Module ℂ V]
  (P : RootPairing ι ℝ X Y) (Q : RootPairing κ ℝ X' Y')
  (ρ : Representation ℂ H U) (σ : Representation ℂ Q.weylGroup V)
  (p : P.weylGroup →* H × Q.weylGroup)

/-- A root pair acting in the second factor contains sign precisely
when its second-factor action contains sign.

Blueprint: unitary_shimura.product_spherical_petite_classification
-/
theorem containsRootPairSign_externalTensor_right_iff {i j : ι} {s t : κ}
    (hi : p (weylGroup.ofIdx P i) = (1, weylGroup.ofIdx Q s))
    (hj : p (weylGroup.ofIdx P j) = (1, weylGroup.ofIdx Q t)) :
    ContainsRootPairSign P
      ((Representation.tprod (ρ.comp (MonoidHom.fst H Q.weylGroup))
        (σ.comp (MonoidHom.snd H Q.weylGroup))).comp p) i j ↔
      ContainsRootPairSign Q σ s t := by
  let swap : H × Q.weylGroup ≃* Q.weylGroup × H := MulEquiv.prodComm
  let p' := swap.toMonoidHom.comp p
  let τ := (Representation.tprod (ρ.comp (MonoidHom.fst H Q.weylGroup))
    (σ.comp (MonoidHom.snd H Q.weylGroup))).comp p
  let τ' := (Representation.tprod (σ.comp (MonoidHom.fst Q.weylGroup H))
    (ρ.comp (MonoidHom.snd Q.weylGroup H))).comp p'
  let e := TensorProduct.comm ℂ U V
  have he (g : P.weylGroup) (x : U ⊗[ℂ] V) : τ' g (e x) = e (τ g x) :=
    TensorProduct.map_comm (σ (p g).2) (ρ (p g).1) x
  have h : ContainsRootPairSign P τ i j ↔ ContainsRootPairSign P τ' i j := by
    rw [containsRootPairSign_iff_exists_negative_eigenvector,
      containsRootPairSign_iff_exists_negative_eigenvector]
    constructor
    · rintro ⟨x, hx, hxi, hxj⟩
      exact ⟨e x, fun h₀ ↦ hx (e.injective (h₀.trans e.map_zero.symm)),
        by rw [he, hxi, map_neg], by rw [he, hxj, map_neg]⟩
    · rintro ⟨y, hy, hyi, hyj⟩
      obtain ⟨x, rfl⟩ := e.surjective y
      exact ⟨x, fun h₀ ↦ hy (h₀ ▸ e.map_zero),
        e.injective (by rw [← he, hyi, map_neg]),
        e.injective (by rw [← he, hyj, map_neg])⟩
  exact h.trans (containsRootPairSign_externalTensor_left_iff P Q σ ρ p'
    (by simp [p', swap, hi]) (by simp [p', swap, hj]))

end Right

section BaseComparison

variable {ι ι₁ ι₂ M N M₁ N₁ M₂ N₂ U V : Type*}
  [Fintype ι] [Fintype ι₁] [Fintype ι₂]
  [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M] [AddCommGroup N] [Module ℝ N]
  [AddCommGroup M₁] [Module ℝ M₁] [FiniteDimensional ℝ M₁] [AddCommGroup N₁] [Module ℝ N₁]
  [AddCommGroup M₂] [Module ℝ M₂] [FiniteDimensional ℝ M₂] [AddCommGroup N₂] [Module ℝ N₂]
  (P : RootPairing ι ℝ M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
  (P₁ : RootPairing ι₁ ℝ M₁ N₁) [P₁.IsRootSystem] [P₁.IsCrystallographic] [P₁.IsReduced]
  (P₂ : RootPairing ι₂ ℝ M₂ N₂) [P₂.IsRootSystem] [P₂.IsCrystallographic] [P₂.IsReduced]
  [IsEmpty P.EmbeddedG2] [IsEmpty P₁.EmbeddedG2] [IsEmpty P₂.EmbeddedG2]
  (b : P.Base) (b₁ : P₁.Base) (b₂ : P₂.Base)
  [AddCommGroup U] [Module ℂ U] [Nontrivial U]
  [AddCommGroup V] [Module ℂ V] [Nontrivial V]

set_option backward.isDefEq.respectTransparency false in
/-- For disjoint based root systems with no embedded G₂, petiteness of
the pullback of a nonzero external tensor product is equivalent to
petiteness of each factor.

Blueprint: unitary_shimura.product_spherical_petite_classification
-/
theorem isPetiteWeylRepresentation_externalTensor_iff
    (p : P.weylGroup →* P₁.weylGroup × P₂.weylGroup)
    (f : ι₁ ⊕ ι₂ ≃ ι)
    (hb₁ : ∀ i, f (.inl i) ∈ b.support ↔ i ∈ b₁.support)
    (hb₂ : ∀ i, f (.inr i) ∈ b.support ↔ i ∈ b₂.support)
    (ha₁ : ∀ i j, AreAdjacentRoots P (f (.inl i)) (f (.inl j)) ↔ AreAdjacentRoots P₁ i j)
    (ha₂ : ∀ i j, AreAdjacentRoots P (f (.inr i)) (f (.inr j)) ↔ AreAdjacentRoots P₂ i j)
    (hcross₁ : ∀ i j, ¬ AreAdjacentRoots P (f (.inl i)) (f (.inr j)))
    (hcross₂ : ∀ i j, ¬ AreAdjacentRoots P (f (.inr j)) (f (.inl i)))
    (hr₁ : ∀ i, p (weylGroup.ofIdx P (f (.inl i))) = (weylGroup.ofIdx P₁ i, 1))
    (hr₂ : ∀ i, p (weylGroup.ofIdx P (f (.inr i))) = (1, weylGroup.ofIdx P₂ i))
    (ρ : Representation ℂ P₁.weylGroup U) (σ : Representation ℂ P₂.weylGroup V) :
    IsPetiteWeylRepresentation P b
      ((Representation.tprod (ρ.comp (MonoidHom.fst P₁.weylGroup P₂.weylGroup))
        (σ.comp (MonoidHom.snd P₁.weylGroup P₂.weylGroup))).comp p) ↔
      IsPetiteWeylRepresentation P₁ b₁ ρ ∧ IsPetiteWeylRepresentation P₂ b₂ σ := by
  have h₁ (i j : ι₁) :=
    containsRootPairSign_externalTensor_left_iff P P₁ ρ σ p (hr₁ i) (hr₁ j)
  have h₂ (i j : ι₂) :=
    containsRootPairSign_externalTensor_right_iff P P₂ ρ σ p (hr₂ i) (hr₂ j)
  constructor
  · intro h
    refine ⟨⟨?_, fun S ↦ isEmptyElim S⟩, ⟨?_, fun S ↦ isEmptyElim S⟩⟩
    · intro i hi j hj ha hs
      exact h.simple_pair P ((hb₁ i).mpr hi) ((hb₁ j).mpr hj) ((ha₁ i j).mpr ha)
        ((h₁ i j).mpr hs)
    · intro i hi j hj ha hs
      exact h.simple_pair P ((hb₂ i).mpr hi) ((hb₂ j).mpr hj) ((ha₂ i j).mpr ha)
        ((h₂ i j).mpr hs)
  · rintro ⟨hL, hR⟩
    refine ⟨?_, fun S ↦ isEmptyElim S⟩
    intro i hi j hj ha hs
    obtain ⟨x, rfl⟩ := f.surjective i
    obtain ⟨y, rfl⟩ := f.surjective j
    rcases x with i | i <;> rcases y with j | j
    · exact hL.simple_pair P₁ ((hb₁ i).mp hi) ((hb₁ j).mp hj) ((ha₁ i j).mp ha)
        ((h₁ i j).mp hs)
    · exact hcross₁ i j ha
    · exact hcross₂ j i ha
    · exact hR.simple_pair P₂ ((hb₂ i).mp hi) ((hb₂ j).mp hj) ((ha₂ i j).mp ha)
        ((h₂ i j).mp hs)

end BaseComparison

end Langlands.RealCoveringGroups
