import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExternalTensorGroupDecomposition
import Mathlib.RepresentationTheory.FDRep

/-! # Irreducible constituents on products of finite Cartan groups -/

noncomputable section

open Representation
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- A finite-dimensional irreducible representation of a product with a
finite first factor is an external tensor product. Any specified
irreducible constituent on the first factor may be used.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_externalTensorProduct_equiv_of_irreducible
    {G H U V : Type*} [Group G] [Finite G] [Group H]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (δ : Representation ℂ G U) [IsIrreducible δ]
    (τ : Representation ℂ (G × H) V) [IsIrreducible τ]
    (f : IntertwiningMap δ (τ.comp (MonoidHom.inl G H))) (hf : Function.Injective f) :
    ∃ (η : FDRep ℂ H),
      IsIrreducible η.ρ ∧
      Nonempty (Representation.Equiv
        (Representation.tprod (δ.comp (MonoidHom.fst G H)) (η.ρ.comp (MonoidHom.snd G H))) τ) :=
  exists_externalTensorProduct_equiv_of_finiteDimensional_irreducible δ τ f hf

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- A prescribed constituent on the first factor of a finite product
occurs in a product constituent, with an equivariant retraction on the
original representation.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_split_externalTensorProduct_of_left_constituent
    {G H U V : Type*} [Group G] [Finite G] [Group H] [Finite H]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (δ : Representation ℂ G U) [IsIrreducible δ]
    (τ : Representation ℂ (G × H) V)
    (f : IntertwiningMap δ (τ.comp (MonoidHom.inl G H))) (hf : f ≠ 0) :
    ∃ (η : FDRep ℂ H), IsIrreducible η.ρ ∧
      let σ := Representation.tprod (δ.comp (MonoidHom.fst G H)) (η.ρ.comp (MonoidHom.snd G H))
      IsIrreducible σ ∧
      ∃ (i : IntertwiningMap σ τ) (p : IntertwiningMap τ σ), Function.LeftInverse p i := by
  classical
  let R := MonoidAlgebra ℂ (G × H)
  let : Module.Finite R τ.asModule := Module.Finite.of_restrictScalars_finite ℂ R τ.asModule
  obtain ⟨n, P, e, hP⟩ :=
    IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp R τ.asModule
  let proj (j : Fin n) : τ.asModule →ₗ[R] P j := (DFinsupp.lapply j).comp e.toLinearMap
  let incl (j : Fin n) : P j →ₗ[R] τ.asModule :=
    e.symm.toLinearMap.comp (DFinsupp.lsingle (R := R) (M := fun t : Fin n ↦ ↥(P t)) j)
  obtain ⟨u, hu⟩ : ∃ u, f u ≠ 0 := by
    by_contra! h
    exact hf (DFunLike.ext _ _ h)
  let v := τ.asModuleEquiv.symm (f u)
  obtain ⟨j, hj⟩ : ∃ j, proj j v ≠ 0 := by
    by_contra! h
    apply hu
    apply τ.asModuleEquiv.symm.injective
    apply e.injective
    change e v = e 0
    rw [e.map_zero]
    apply DFinsupp.ext
    intro j
    rw [DFinsupp.zero_apply]
    exact h j
  let π := Representation.ofModule' (k := ℂ) (G := G × H) (P j)
  let a : π.asModule ≃ₗ[R] P j :=
    { π.asModuleEquiv.toAddEquiv with
      map_smul' := fun r x ↦ by
        change π.asAlgebraHom r (π.asModuleEquiv x) = r • π.asModuleEquiv x
        rw [show π.asAlgebraHom = Algebra.lsmul ℂ ℂ (P j) from
          (MonoidAlgebra.lift ℂ (P j →ₗ[ℂ] P j) (G × H)).apply_symm_apply _]
        rfl }
  let : IsSimpleModule R (P j) := hP j
  let : IsIrreducible π := (irreducible_iff_isSimpleModule_asModule π).mpr (IsSimpleModule.congr a)
  let p := (IntertwiningMap.equivLinearMapAsModule τ π).symm (a.symm.toLinearMap.comp (proj j))
  let i := (IntertwiningMap.equivLinearMapAsModule π τ).symm ((incl j).comp a.toLinearMap)
  have hpi : Function.LeftInverse p i := by
    intro x
    apply π.asModuleEquiv.symm.injective
    change a.symm (proj j (incl j (a (π.asModuleEquiv.symm x)))) = _
    change a.symm ((e (e.symm (DFinsupp.single j (a (π.asModuleEquiv.symm x))))) j) = _
    rw [e.apply_symm_apply, DFinsupp.single_eq_same, a.symm_apply_apply]
  let p₀ : IntertwiningMap (τ.comp (MonoidHom.inl G H)) (π.comp (MonoidHom.inl G H)) :=
    ⟨p.toLinearMap, fun x ↦ p.isIntertwining' (x, 1)⟩
  have hp₀ : p₀.comp f ≠ 0 := by
    intro h
    apply hj
    have he := DFunLike.congr_fun h u
    change p (f u) = 0 at he
    have he' := congrArg (fun x ↦ a (π.asModuleEquiv.symm x)) he
    change a (a.symm (proj j v)) = a (π.asModuleEquiv.symm 0) at he'
    simpa only [map_zero, a.apply_symm_apply] using he'
  let finj : Function.Injective (p₀.comp f) :=
    (IsIrreducible.injective_or_eq_zero _).resolve_right hp₀
  let : FiniteDimensional ℂ (P j) :=
    FiniteDimensional.of_injective i.toLinearMap hpi.injective
  obtain ⟨η, hη, ⟨b⟩⟩ := exists_externalTensorProduct_equiv_of_irreducible δ π (p₀.comp f) finj
  refine ⟨η, hη, irreducible_of_representationEquiv b,
    i.comp b.toIntertwiningMap, b.symm.toIntertwiningMap.comp p, ?_⟩
  intro x
  exact (congrArg b.symm (hpi (b x))).trans (b.symm_apply_apply x)

set_option backward.isDefEq.respectTransparency false in
/-- A chosen left Cartan constituent extends to a split tensor summand
of the original finite Cartan action pulled back to the product. The
right factor occurs in the corresponding original restriction.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_split_externalTensorProduct_of_cartan_pullback
    {G H M U V : Type*} [Group G] [Finite G] [Group H] [Finite H] [Group M]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (q : G × H →* M) (δ : Representation ℂ G U) [IsIrreducible δ]
    (ρ : Representation ℂ M V)
    (f : IntertwiningMap δ (ρ.comp (q.comp (MonoidHom.inl G H)))) (hf : f ≠ 0) :
    ∃ (η : FDRep ℂ H), IsIrreducible η.ρ ∧
      (∃ k : IntertwiningMap η.ρ (ρ.comp (q.comp (MonoidHom.inr G H))), Function.Injective k) ∧
      let σ := Representation.tprod (δ.comp (MonoidHom.fst G H)) (η.ρ.comp (MonoidHom.snd G H))
      IsIrreducible σ ∧
      ∃ (i : IntertwiningMap σ (ρ.comp q)) (p : IntertwiningMap (ρ.comp q) σ),
        Function.LeftInverse p i := by
  obtain ⟨η, hη, hσ, i, p, hpi⟩ :=
    exists_split_externalTensorProduct_of_left_constituent δ (ρ.comp q) f hf
  obtain ⟨u, hu⟩ : ∃ u, f u ≠ 0 := by
    by_contra! h
    exact hf (DFunLike.ext _ _ h)
  have hu₀ : u ≠ 0 := fun h ↦ hu (h ▸ map_zero f)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ hu₀
  let k : IntertwiningMap η.ρ (ρ.comp (q.comp (MonoidHom.inr G H))) :=
    ⟨i.toLinearMap.comp (TensorProduct.mk ℂ U η u), fun h ↦ by
      ext v
      change i (u ⊗ₜ[ℂ] η.ρ h v) = ρ (q (1, h)) (i (u ⊗ₜ[ℂ] v))
      have he := i.isIntertwining _ _ (1, h) (u ⊗ₜ[ℂ] v)
      rw [Representation.tprod_apply, TensorProduct.map_tmul] at he
      change i (δ 1 u ⊗ₜ[ℂ] η.ρ h v) = ρ (q (1, h)) (i (u ⊗ₜ[ℂ] v)) at he
      simpa only [map_one, Module.End.one_apply] using he⟩
  have hk : Function.Injective k := by
    intro v w he
    have ht : u ⊗ₜ[ℂ] v = u ⊗ₜ[ℂ] w := hpi.injective he
    have h := congrArg (fun z : U ⊗[ℂ] η ↦
      TensorProduct.lid ℂ η (TensorProduct.map l LinearMap.id z)) ht
    simpa [hl] using h
  exact ⟨η, hη, ⟨k, hk⟩, hσ, i, p, hpi⟩

end Langlands.RealCoveringGroups
