import LanglandsLean.RepresentationTheory.RealCoveringGroups.PiTensorProductJointSubquotient
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCartanPiProductConstituents
import Mathlib.RepresentationTheory.FDRep

/-! # Factor occurrences from a finite Cartan tensor summand -/

noncomputable section

open scoped TensorProduct PiTensorProduct MonoidAlgebra
open Representation

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- An inclusion of a finite Cartan tensor gives an occurrence of
each selected factor in the corresponding original restriction.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_cartanFactorEmbedding_of_piTensor_summand
    {ι : Type*} [Finite ι] [DecidableEq ι] {G : ι → Type*} [∀ j, Group (G j)]
    {M V : Type*} [Group M] [AddCommGroup V] [Module ℂ V]
    (δ : ∀ j, FDRep ℂ (G j)) (hδ : ∀ j, Representation.IsIrreducible (δ j).ρ)
    (q : (∀ j, G j) →* M) (ρ : Representation ℂ M V)
    (u : (externalPiTensorProduct (fun j ↦ (δ j).ρ)).IntertwiningMap (ρ.comp q))
    (hu : Function.Injective u) (i : ι) :
    ∃ f : Representation.IntertwiningMap (δ i).ρ (ρ.comp (q.comp (MonoidHom.mulSingle G i))),
      Function.Injective f := by
  let : Fintype ι := Fintype.ofFinite ι
  have hn (j : ι) : ∃ z : δ j, z ≠ 0 := by
    let σ : Representation ℂ (G j) (δ j) := (δ j).ρ
    let : Representation.IsIrreducible σ := hδ j
    let : Nontrivial σ.asModule := IsSimpleModule.nontrivial ℂ[G j] σ.asModule
    let : Nontrivial (δ j) := σ.asModuleEquiv.symm.toEquiv.nontrivial
    exact exists_ne 0
  choose v hv using hn
  let L := (PiTensorProduct.tprod ℂ).toLinearMap v i
  let σ := externalPiTensorProduct (fun j ↦ (δ j).ρ)
  let e := MonoidHom.mulSingle G i
  have hL : Function.Injective L := by
    intro x y h
    apply sub_eq_zero.mp
    by_contra hxy
    have hz : L (x - y) = 0 := by rw [map_sub, h, sub_self]
    change PiTensorProduct.tprod ℂ (Function.update v i (x - y)) = 0 at hz
    apply piTensor_tprod_ne_zero _ ?_ hz
    intro j
    by_cases hji : j = i
    · subst j
      simpa only [Function.update_self] using hxy
    · simpa only [Function.update_of_ne hji] using hv j
  let b : Representation.IntertwiningMap (δ i).ρ (σ.comp e) := ⟨L, fun k ↦ by
    apply LinearMap.ext
    intro x
    change PiTensorProduct.tprod ℂ (Function.update v i ((δ i).ρ k x)) =
      PiTensorProduct.map (fun j ↦ (δ j).ρ (Pi.mulSingle i k j))
        (PiTensorProduct.tprod ℂ (Function.update v i x))
    rw [PiTensorProduct.map_tprod]
    apply congrArg (PiTensorProduct.tprod ℂ)
    funext j
    by_cases hj : j = i
    · subst j
      simp only [Pi.mulSingle_eq_same, Function.update_self]
    · simp only [Pi.mulSingle_eq_of_ne hj, Function.update_of_ne hj, map_one, Module.End.one_apply]⟩
  let c : Representation.IntertwiningMap (σ.comp e) (ρ.comp (q.comp e)) :=
    ⟨u.toLinearMap, fun k ↦ u.isIntertwining' (e k)⟩
  exact ⟨c.comp b, hu.comp hL⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Every nonzero finite-dimensional original Cartan type has a
split irreducible external tensor summand after pullback to the
finite Cartan product.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_split_externalPiTensorProduct_of_nonzero_cartan_pullback
    {ι : Type*} [Finite ι] {G : ι → Type*} [∀ i, Group (G i)] [∀ i, Finite (G i)]
    {M V : Type*} [Group M] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (q : (∀ i, G i) →* M) (ρ : Representation ℂ M V) :
    ∃ δ : ∀ i, FDRep ℂ (G i), (∀ i, IsIrreducible (δ i).ρ) ∧
      let π := externalPiTensorProduct (fun i ↦ (δ i).ρ)
      IsIrreducible π ∧
      ∃ (u : IntertwiningMap π (ρ.comp q)) (r : IntertwiningMap (ρ.comp q) π),
        Function.LeftInverse r u := by
  let T := ∀ i, G i
  let τ : Representation ℂ T V := ρ.comp q
  let W := Fin (Module.finrank ℂ V) → ℂ
  let a : V ≃ₗ[ℂ] W := (Module.finBasis ℂ V).equivFun
  let β : Representation ℂ T W := (a.conjAlgEquiv ℂ).toMonoidHom.comp τ
  let b : Representation.Equiv β τ := Representation.Equiv.mk a.symm (fun g ↦ by
    apply LinearMap.ext
    intro x
    change a.symm (a (τ g (a.symm x))) = _
    exact a.symm_apply_apply _)
  let : Nontrivial W := a.symm.toEquiv.nontrivial
  obtain ⟨η, f, hη, hf⟩ := exists_irreducible_fdRep_intertwiner_of_finite β
  let σ : Representation ℂ T η := η.ρ
  let : IsIrreducible σ := hη
  let j : IntertwiningMap σ τ := b.toIntertwiningMap.comp f
  have hj : Function.Injective j := b.injective.comp hf
  let j₀ := IntertwiningMap.equivLinearMapAsModule σ τ j
  have hj₀ : Function.Injective j₀ := hj
  obtain ⟨r₀, hr₀⟩ := MonoidAlgebra.exists_leftInverse_of_injective j₀
    (LinearMap.ker_eq_bot.mpr hj₀)
  let r := (IntertwiningMap.equivLinearMapAsModule τ σ).symm r₀
  have hr (x : η) : r (j x) = x := DFunLike.congr_fun hr₀ x
  obtain ⟨δ, hδ, ⟨e⟩⟩ := exists_externalPiTensorProduct_equiv_of_irreducible σ
  refine ⟨δ, hδ, irreducible_of_representationEquiv e, j.comp e.toIntertwiningMap,
    e.symm.toIntertwiningMap.comp r, ?_⟩
  intro x
  change e.symm (r (j (e x))) = x
  rw [hr, e.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
/-- For commuting factor Cartan maps, a split summand of the pullback
along their multiplication comes with the factor embeddings along the
individual maps.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_splitPiCartanTensor_with_factor_embeddings
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M' : ι → Type*}
    [∀ i, Group (M' i)] [∀ i, Finite (M' i)]
    {M V : Type*} [Group M] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (q : ∀ i, M' i →* M) (hq : Pairwise fun i j ↦ ∀ x y, Commute (q i x) (q j y))
    (ρ : Representation ℂ M V) :
    let Q := MonoidHom.noncommPiCoprod q hq
    ∃ δ : ∀ i, FDRep ℂ (M' i), (∀ i, IsIrreducible (δ i).ρ) ∧
      (∀ i, ∃ f : IntertwiningMap (δ i).ρ (ρ.comp (q i)), Function.Injective f) ∧
      let π := externalPiTensorProduct (fun i ↦ (δ i).ρ)
      IsIrreducible π ∧
      ∃ (u : IntertwiningMap π (ρ.comp Q)) (r : IntertwiningMap (ρ.comp Q) π),
        Function.LeftInverse r u := by
  intro Q
  obtain ⟨δ, hδ, hπ, u, r, hru⟩ :=
    exists_split_externalPiTensorProduct_of_nonzero_cartan_pullback Q ρ
  refine ⟨δ, hδ, ?_, hπ, u, r, hru⟩
  intro i
  have hQi : Q.comp (MonoidHom.mulSingle M' i) = q i := by
    apply MonoidHom.ext
    intro x
    exact MonoidHom.noncommPiCoprod_mulSingle q (hcomm := hq) i x
  rw [← hQi]
  exact exists_cartanFactorEmbedding_of_piTensor_summand δ hδ Q ρ u hru.injective i

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- Factorwise Cartan equivalences identify the restriction of the compact
tensor with the selected split Cartan summand.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_splitPiCompactCartan_of_factor_equivs
    {ι M V : Type*} [Group M] [AddCommGroup V] [Module ℂ V]
    {M' K' W' U' : ι → Type*} [∀ i, Group (M' i)] [∀ i, Group (K' i)]
    [∀ i, AddCommGroup (W' i)] [∀ i, Module ℂ (W' i)]
    [∀ i, AddCommGroup (U' i)] [∀ i, Module ℂ (U' i)]
    (j : ∀ i, M' i →* K' i) (q : (∀ i, M' i) →* M)
    (ρ : Representation ℂ M V) (δ : ∀ i, Representation ℂ (M' i) (U' i))
    (μ : ∀ i, Representation ℂ (K' i) (W' i))
    (e : ∀ i, Representation.Equiv ((μ i).comp (j i)) (δ i))
    (hδ : IsIrreducible (externalPiTensorProduct δ))
    (u : IntertwiningMap (externalPiTensorProduct δ) (ρ.comp q))
    (r : IntertwiningMap (ρ.comp q) (externalPiTensorProduct δ))
    (hru : Function.LeftInverse r u) :
    let π := (externalPiTensorProduct μ).comp (MonoidHom.piMap j)
    IsIrreducible π ∧
      ∃ (a : IntertwiningMap π (ρ.comp q)) (c : IntertwiningMap (ρ.comp q) π),
        Function.LeftInverse c a ∧
        ∀ v, a v = u (externalPiTensorProductCongr e v) := by
  intro π
  change IsIrreducible (externalPiTensorProduct (fun i ↦ (μ i).comp (j i))) ∧ _
  let E := externalPiTensorProductCongr e
  let : IsIrreducible (externalPiTensorProduct δ) := hδ
  refine ⟨irreducible_of_representationEquiv E, u.comp E.toIntertwiningMap,
    E.symm.toIntertwiningMap.comp r, ?_, fun _ ↦ rfl⟩
  intro x
  change E.symm (r (u (E x))) = x
  rw [hru, E.symm_apply_apply]

end Langlands.RealCoveringGroups
