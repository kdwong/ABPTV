import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactComponentCoinduction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalMultiplicityPullback
import Mathlib.RepresentationTheory.Semisimple

/-!
# Spherical Weyl multiplicities of irreducible compact summands

Home node: `unitary_shimura.compact_multiplicity_summands`.

A semisimple compact representation with irreducible spherical Weyl
multiplicity has an irreducible summand with the same multiplicity.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

open Representation
open scoped MonoidAlgebra

variable {G V U F : Type*} [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup F] [Module ℂ F] (A K : Subgroup G)

local notation "M[" L "]" => (A ⊓ L)
local notation "iM" => Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)
local notation "N" => K ⊓ Subgroup.normalizer (A : Set G)
local notation "iN" => Subgroup.inclusion (inf_le_left : N ≤ K)
set_option quotPrecheck false in
local notation "W[" L "]" =>
  ↥(L ⊓ Subgroup.normalizer (A : Set G)) ⧸ A.subgroupOf (L ⊓ Subgroup.normalizer (A : Set G))

variable {μ : Representation ℂ K V} {τ : Representation ℂ K U}
  {δ : Representation ℂ ↥(A ⊓ K) F} {μ₀ : Representation ℂ K F}

/-- Precomposition with a compact intertwiner intertwines the
contravariant compact multiplicity representations.

Blueprint: unitary_shimura.compact_multiplicity_summands
-/
def compactMultiplicityPrecomp
    (hδ : μ₀.comp iM = δ) (i : IntertwiningMap τ μ) :
    IntertwiningMap (compactMultiplicityRepresentation (μ := μ) hδ)
      (compactMultiplicityRepresentation (μ := τ) hδ) where
  toLinearMap :=
    { toFun := fun f ↦ f.comp
        { toLinearMap := i.toLinearMap
          isIntertwining' := fun m ↦ i.isIntertwining' (iM m) }
      map_add' := fun f g ↦ by ext u; rfl
      map_smul' := fun c f ↦ by ext u; rfl }
  isIntertwining' := by
    intro w
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
    ext f u
    change (compactMultiplicityRepresentation hδ (QuotientGroup.mk n) f) (i u) =
      (compactMultiplicityRepresentation hδ (QuotientGroup.mk n) _) u
    rw [compactMultiplicityRepresentation_apply, compactMultiplicityRepresentation_apply]
    exact congrArg (fun v ↦ μ₀ (iN n) (f v)) (i.isIntertwining τ μ (iN n⁻¹) u).symm

local notation "C[" L "," r "]" => CompactMultiplicity A L (Representation.trivial ℂ ↥(M[L]) ℂ) r
local notation "sph[" L "," r "]" =>
  compactMultiplicityRepresentation (μ := r) (trivial_comp_cartan_inclusion A L)

set_option backward.isDefEq.respectTransparency false in
/-- A compact summand with nonzero spherical multiplicity inherits the
whole irreducible spherical multiplicity of the ambient representation.

Blueprint: unitary_shimura.compact_multiplicity_summands
-/
theorem exists_sphericalMultiplicity_equiv_of_split_intertwiner
    [IsIrreducible sph[K, μ]] [Nontrivial C[K, τ]]
    (i : IntertwiningMap τ μ) (p : IntertwiningMap μ τ) (hp : ∀ x, p (i x) = x) :
    Nonempty (Representation.Equiv sph[K, μ] sph[K, τ]) := by
  let r := compactMultiplicityPrecomp A K (trivial_comp_cartan_inclusion A K) i
  have hs : Function.Surjective r := by
    intro l
    refine ⟨compactMultiplicityPrecomp A K (trivial_comp_cartan_inclusion A K) p l, ?_⟩
    ext u
    change l (p (i u)) = l u
    rw [hp]
  have hne : r ≠ 0 := by
    obtain ⟨l, hl⟩ := exists_ne (0 : C[K, τ])
    obtain ⟨f, hf⟩ := hs l
    intro h
    exact hl (hf.symm.trans (show r f = 0 by rw [h]; rfl))
  exact ⟨r.ofBijective ⟨(IsIrreducible.injective_or_eq_zero r).resolve_right hne, hs⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- In a semisimple compact representation, an injectively embedded
subrepresentation with nonzero spherical multiplicity has the same
multiplicity whenever the ambient multiplicity is irreducible.

Blueprint: unitary_shimura.compact_multiplicity_summands
-/
theorem exists_sphericalMultiplicity_equiv_of_injective_intertwiner
    [IsSemisimpleRepresentation μ] [IsIrreducible sph[K, μ]] [Nontrivial C[K, τ]]
    (i : IntertwiningMap τ μ) (hi : Function.Injective i) :
    Nonempty (Representation.Equiv sph[K, μ] sph[K, τ]) := by
  let : IsSemisimpleModule ℂ[K] μ.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule μ).mp inferInstance
  let f := IntertwiningMap.equivLinearMapAsModule τ μ i
  have hf : Function.Injective f := hi
  obtain ⟨T, hT⟩ := exists_isCompl (LinearMap.range f)
  let p := (IntertwiningMap.equivLinearMapAsModule μ τ).symm
    (f.linearProjOfIsCompl T hf hT)
  exact exists_sphericalMultiplicity_equiv_of_split_intertwiner A K i p
    (fun x ↦ LinearMap.linearProjOfIsCompl_apply_left T f hf hT x)

set_option backward.isDefEq.respectTransparency false in
private def ofModuleGroupAlgebraEquiv (H : Type*) [Group H] {Y : Type*}
    [AddCommGroup Y] [Module ℂ[H] Y] :
    (Representation.ofModule (k := ℂ) (G := H) Y).asModule ≃ₗ[ℂ[H]] Y :=
  { ((Representation.ofModule (k := ℂ) (G := H) Y).asModuleEquiv.toAddEquiv.trans
      (RestrictScalars.addEquiv ℂ ℂ[H] Y)) with
    map_smul' := Representation.smul_ofModule_asModule Y }

set_option backward.isDefEq.respectTransparency false in
private theorem exists_simple_submodule_detected_by_linearFunctional
    {H X : Type*} [Group H] [AddCommGroup X] [Module ℂ X]
    (r : Representation ℂ H X) [IsSemisimpleRepresentation r] (f : X →ₗ[ℂ] ℂ) (hf : f ≠ 0) :
    ∃ S : Submodule ℂ[H] r.asModule, IsSimpleModule ℂ[H] S ∧
      ∃ x : S, f (r.asModuleEquiv x) ≠ 0 := by
  let T : Subrepresentation r :=
    { toSubmodule := ⨅ k : H, LinearMap.ker (f.comp (r k))
      apply_mem_toSubmodule := fun k v hv ↦ by
        simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply] at hv ⊢
        intro g
        rw [← Module.End.mul_apply, ← map_mul]
        exact hv (g * k) }
  have hT : T.asSubmodule ≠ ⊤ := by
    intro he
    apply hf
    ext v
    change f v = 0
    have hv : r.asModuleEquiv.symm v ∈ T.asSubmodule := he.symm ▸ Submodule.mem_top
    change v ∈ T.toSubmodule at hv
    simp only [T, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply] at hv
    simpa only [map_one, Module.End.one_apply] using hv (1 : H)
  let : IsSemisimpleModule ℂ[H] r.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule r).mp inferInstance
  by_contra! hn
  apply hT
  apply top_unique
  rw [← IsSemisimpleModule.sSup_simples_eq_top ℂ[H] r.asModule]
  apply sSup_le
  intro S hS v hv
  have hS' : IsSimpleModule ℂ[H] S := hS
  change v ∈ T.toSubmodule
  simp only [T, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply]
  intro g
  have h := hn S hS' ⟨MonoidAlgebra.of ℂ H g • v, S.smul_mem _ hv⟩
  change f (r.asModuleEquiv (MonoidAlgebra.of ℂ H g • v)) = 0 at h
  rw [asModuleEquiv_map_smul, asAlgebraHom_of] at h
  exact h

private theorem exists_simple_submodule_detected
    [IsSemisimpleRepresentation μ] (f : C[K, μ]) (hf : f ≠ 0) :
    ∃ S : Submodule ℂ[K] μ.asModule, IsSimpleModule ℂ[K] S ∧
      ∃ x : S, f (μ.asModuleEquiv x) ≠ 0 :=
  exists_simple_submodule_detected_by_linearFunctional μ f.toLinearMap
    (fun h ↦ hf (IntertwiningMap.toLinearMap_injective _ _ h))

set_option backward.isDefEq.respectTransparency false in
/-- A nonzero spherical functional detects an irreducible summand
of a semisimple restriction to a compact subgroup. Its image under
the map of spherical multiplicities is nonzero.

Blueprint: unitary_shimura.compact_multiplicity_summands
-/
theorem exists_spherical_irreducible_restriction_summand
    (H : Subgroup G) (hHK : H ≤ K) (ρ : Representation ℂ K V)
    [IsSemisimpleRepresentation (ρ.comp (Subgroup.inclusion hHK))]
    (f : CompactMultiplicity A K (Representation.trivial ℂ ↥(A ⊓ K) ℂ) ρ)
    (hf : f ≠ 0) :
    let r : Representation ℂ H V := ρ.comp (Subgroup.inclusion hHK)
    ∃ S : Submodule ℂ[H] r.asModule,
      let τ := Representation.ofModule (k := ℂ) (G := H) S
      IsIrreducible τ ∧ ∃ i : IntertwiningMap τ r,
        Function.Injective i ∧ sphericalCompactMultiplicityRestriction A K H hHK i f ≠ 0 := by
  intro r
  have hf₀ : f.toLinearMap ≠ 0 :=
    fun h ↦ hf (IntertwiningMap.toLinearMap_injective _ _ h)
  obtain ⟨S, hS, x, hx⟩ := exists_simple_submodule_detected_by_linearFunctional r f.toLinearMap hf₀
  let τ := Representation.ofModule (k := ℂ) (G := H) S
  let e : τ.asModule ≃ₗ[ℂ[H]] S := ofModuleGroupAlgebraEquiv H
  let i : IntertwiningMap τ r :=
    (IntertwiningMap.equivLinearMapAsModule τ r).symm (S.subtype.comp e.toLinearMap)
  have hi (u : RestrictScalars ℂ ℂ[H] S) : i u = r.asModuleEquiv (e u : r.asModule) := rfl
  have hI : Function.Injective i :=
    r.asModuleEquiv.injective.comp (Subtype.val_injective.comp e.injective)
  refine ⟨S, (isSimpleModule_iff_irreducible_ofModule S).mp hS, i, hI, fun hz ↦ hx ?_⟩
  have he := congrArg (fun g : CompactMultiplicity A H
    (Representation.trivial ℂ ↥(A ⊓ H) ℂ) τ ↦ g (e.symm x)) hz
  change f (i (e.symm x)) = 0 at he
  rwa [hi, e.apply_symm_apply] at he

set_option backward.isDefEq.respectTransparency false in
/-- An irreducible spherical Weyl multiplicity of a semisimple compact
representation is the spherical multiplicity of one of its irreducible
direct summands, with the original compact embedding and retraction.

Blueprint: unitary_shimura.compact_multiplicity_summands
-/
theorem exists_sphericalMultiplicity_equiv_irreducible_summand
    [IsSemisimpleRepresentation μ] [IsIrreducible sph[K, μ]] :
    ∃ S : Submodule ℂ[K] μ.asModule,
      let τ := Representation.ofModule (k := ℂ) (G := K) S
      IsIrreducible τ ∧
      ∃ (i : IntertwiningMap τ μ) (p : IntertwiningMap μ τ),
        (∀ x, p (i x) = x) ∧ Nonempty (Representation.Equiv sph[K, μ] sph[K, τ]) := by
  let : Nontrivial C[K, μ] :=
    IsSimpleModule.nontrivial ℂ[W[K]] (Representation.asModule sph[K, μ])
  obtain ⟨f, hf⟩ := exists_ne (0 : C[K, μ])
  obtain ⟨S, hS, x, hx⟩ := exists_simple_submodule_detected A K f hf
  let : IsSemisimpleModule ℂ[K] μ.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule μ).mp inferInstance
  obtain ⟨T, hT⟩ := exists_isCompl S
  let τ := Representation.ofModule (k := ℂ) (G := K) S
  let e : τ.asModule ≃ₗ[ℂ[K]] S := ofModuleGroupAlgebraEquiv K
  let i : IntertwiningMap τ μ :=
    (IntertwiningMap.equivLinearMapAsModule τ μ).symm (S.subtype.comp e.toLinearMap)
  let p : IntertwiningMap μ τ :=
    (IntertwiningMap.equivLinearMapAsModule μ τ).symm (e.symm.toLinearMap.comp (S.projectionOnto T hT))
  have hp (u : RestrictScalars ℂ ℂ[K] S) : p (i u) = u := by
    change e.symm (S.projectionOnto T hT (e u : μ.asModule)) = u
    rw [Submodule.projectionOnto_apply_left, e.symm_apply_apply]
  have hi (u : RestrictScalars ℂ ℂ[K] S) : i u = μ.asModuleEquiv (e u : μ.asModule) := rfl
  let r := compactMultiplicityPrecomp A K (trivial_comp_cartan_inclusion A K) i
  have hr₀ : r ≠ 0 := by
    intro h
    apply hx
    have hz := congrArg (fun a : IntertwiningMap sph[K, μ] sph[K, τ] ↦ a f (e.symm x)) h
    change f (i (e.symm x)) = 0 at hz
    rwa [hi, e.apply_symm_apply] at hz
  have hr := (IsIrreducible.injective_or_eq_zero r).resolve_right hr₀
  have hs : Function.Surjective r := by
    intro l
    refine ⟨compactMultiplicityPrecomp A K (trivial_comp_cartan_inclusion A K) p l, ?_⟩
    ext u
    change l (p (i u)) = l u
    rw [hp]
  exact ⟨S, (isSimpleModule_iff_irreducible_ofModule S).mp hS, i, p, hp,
    ⟨IntertwiningMap.ofBijective r ⟨hr, hs⟩⟩⟩


set_option backward.isDefEq.respectTransparency false in
/-- An irreducible multiplicity identified after a surjective pullback is
realized by a single irreducible summand of the semisimple compact module.

Blueprint: unitary_shimura.compact_multiplicity_summands
-/
theorem exists_sphericalMultiplicity_equiv_irreducible_summand_of_pullback
    {Q X : Type*} [Group Q] [AddCommGroup X] [Module ℂ X]
    (q : Q →* W[K]) (hq : Function.Surjective q) (t : Representation ℂ Q X)
    (e : Representation.Equiv ((sph[K, μ]).comp q) t)
    [IsSemisimpleRepresentation μ] [IsIrreducible t] :
    ∃ S : Submodule ℂ[K] μ.asModule,
      let τ := Representation.ofModule (k := ℂ) (G := K) S
      IsIrreducible τ ∧
      ∃ (i : IntertwiningMap τ μ) (p : IntertwiningMap μ τ),
        (∀ x, p (i x) = x) ∧ Nonempty (Representation.Equiv ((sph[K, τ]).comp q) t) := by
  let r := (sph[K, μ]).comp q
  let D := LinearEquiv.ofBijective
    (IntertwiningMap.equivLinearMapAsModule r t e.toIntertwiningMap) e.bijective
  let : IsSimpleModule ℂ[Q] (Representation.asModule t) :=
    (irreducible_iff_isSimpleModule_asModule t).mp inferInstance
  have hr : IsIrreducible r :=
    (irreducible_iff_isSimpleModule_asModule r).mpr (IsSimpleModule.congr D)
  let : IsIrreducible sph[K, μ] := (irreducible_comp_surjective_iff q hq _).mp hr
  obtain ⟨S, hS, i, p, hp, ⟨E⟩⟩ :=
    exists_sphericalMultiplicity_equiv_irreducible_summand A K (μ := μ)
  refine ⟨S, hS, i, p, hp, ⟨?_⟩⟩
  let E' : Representation.Equiv r ((sph[K, Representation.ofModule S]).comp q) :=
    Representation.Equiv.mk E.toLinearEquiv (fun w ↦ E.isIntertwining' (q w))
  exact E'.symm.trans e


set_option backward.isDefEq.respectTransparency false in
/-- An irreducible Weyl representation embedded in the spherical multiplicity
of a semisimple compact representation embeds in the multiplicity of one
irreducible compact summand.

Blueprint: unitary_shimura.compact_multiplicity_summands
-/
theorem exists_irreducible_compact_summand_of_spherical_embedding
    [IsSemisimpleRepresentation μ] (t : Representation ℂ W[K] F) [IsIrreducible t]
    (j : IntertwiningMap t sph[K, μ]) (hj : Function.Injective j) :
    ∃ S : Submodule ℂ[K] μ.asModule,
      let τ := Representation.ofModule (k := ℂ) (G := K) S
      IsIrreducible τ ∧
      ∃ (i : IntertwiningMap τ μ), Function.Injective i ∧
        ∃ k : IntertwiningMap t sph[K, τ], Function.Injective k := by
  let : Nontrivial F := IsSimpleModule.nontrivial ℂ[W[K]] t.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  have hnv : j v ≠ 0 := fun h ↦ hv (hj (h.trans j.map_zero.symm))
  obtain ⟨S, hS, x, hx⟩ := exists_simple_submodule_detected A K (j v) hnv
  let τ := Representation.ofModule (k := ℂ) (G := K) S
  let e : τ.asModule ≃ₗ[ℂ[K]] S := ofModuleGroupAlgebraEquiv K
  let i : IntertwiningMap τ μ :=
    (IntertwiningMap.equivLinearMapAsModule τ μ).symm (S.subtype.comp e.toLinearMap)
  have hi (u : RestrictScalars ℂ ℂ[K] S) : i u = μ.asModuleEquiv (e u : μ.asModule) := rfl
  have hii : Function.Injective i := μ.asModuleEquiv.injective.comp (Subtype.val_injective.comp e.injective)
  let r := (compactMultiplicityPrecomp A K (trivial_comp_cartan_inclusion A K) i).comp j
  have hr₀ : r ≠ 0 := by
    intro h
    apply hx
    have hz := congrArg (fun a : IntertwiningMap t sph[K, τ] ↦ a v (e.symm x)) h
    change j v (i (e.symm x)) = 0 at hz
    rwa [hi, e.apply_symm_apply] at hz
  exact ⟨S, (isSimpleModule_iff_irreducible_ofModule S).mp hS, i, hii, r,
    (IsIrreducible.injective_or_eq_zero r).resolve_right hr₀⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- An irreducible quotient representation embedded in a spherical
multiplicity occurs in the multiplicity of an irreducible compact summand.

Blueprint: unitary_shimura.compact_multiplicity_summands
-/
theorem exists_irreducible_summand_of_normalizerSphericalEmbedding
    {H X Y : Type*} [Group H] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y]
    (L : Subgroup H) (M : Subgroup L) [M.Normal]
    (ρ : Representation ℂ H X) [IsSemisimpleRepresentation ρ]
    (t : Representation ℂ (L ⧸ M) Y) [IsIrreducible t]
    (j : IntertwiningMap t
      (normalizerMultiplicityRepresentation M (ρ.comp L.subtype) (Representation.trivial ℂ L ℂ)))
    (hj : Function.Injective j) :
    ∃ S : Submodule ℂ[H] ρ.asModule,
      let τ := Representation.ofModule (k := ℂ) (G := H) S
      IsIrreducible τ ∧
      ∃ i : IntertwiningMap τ ρ, Function.Injective i ∧
        ∃ k : IntertwiningMap t (normalizerMultiplicityRepresentation M
          (τ.comp L.subtype) (Representation.trivial ℂ L ℂ)), Function.Injective k := by
  let : Nontrivial Y := IsSimpleModule.nontrivial ℂ[L ⧸ M] t.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : Y)
  have hn : j v ≠ 0 := fun h ↦ hv (hj (h.trans j.map_zero.symm))
  obtain ⟨S, hS, x, hx⟩ := exists_simple_submodule_detected_by_linearFunctional ρ (j v).val
    (fun h ↦ hn (Subtype.ext h))
  let τ := Representation.ofModule (k := ℂ) (G := H) S
  let e : τ.asModule ≃ₗ[ℂ[H]] S := ofModuleGroupAlgebraEquiv H
  let i : IntertwiningMap τ ρ :=
    (IntertwiningMap.equivLinearMapAsModule τ ρ).symm (S.subtype.comp e.toLinearMap)
  have hi (u : RestrictScalars ℂ ℂ[H] S) : i u = ρ.asModuleEquiv (e u : ρ.asModule) := rfl
  have hinj : Function.Injective i :=
    ρ.asModuleEquiv.injective.comp (Subtype.val_injective.comp e.injective)
  let iL : IntertwiningMap (τ.comp L.subtype) (ρ.comp L.subtype) :=
    ⟨i.toLinearMap, fun g ↦ i.isIntertwining' g.val⟩
  let k := (normalizerSphericalPrecomp M iL).comp j
  have hk : k ≠ 0 := by
    intro h
    apply hx
    have he := congrArg (fun a : IntertwiningMap t _ ↦ (a v).val (e.symm x)) h
    change (j v).val (i (e.symm x)) = 0 at he
    rwa [hi, e.apply_symm_apply] at he
  exact ⟨S, (isSimpleModule_iff_irreducible_ofModule S).mp hS, i, hinj, k,
    (IsIrreducible.injective_or_eq_zero k).resolve_right hk⟩

end Langlands.RealCoveringGroups
