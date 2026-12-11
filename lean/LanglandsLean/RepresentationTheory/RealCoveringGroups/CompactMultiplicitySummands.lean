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
/-- A quotient with nonzero spherical multiplicity inherits the entire irreducible
spherical multiplicity by pullback along a surjective intertwiner. -/
theorem exists_sphericalMultiplicity_equiv_of_surjective_intertwiner
    [IsIrreducible sph[K, μ]] [Nontrivial C[K, τ]]
    (p : IntertwiningMap μ τ) (hp : Function.Surjective p) :
    Nonempty (Representation.Equiv sph[K, μ] sph[K, τ]) := by
  let r := compactMultiplicityPrecomp A K (trivial_comp_cartan_inclusion A K) p
  have hi : Function.Injective r := by
    intro a b h
    ext v
    obtain ⟨w, rfl⟩ := hp v
    exact DFunLike.congr_fun h w
  have hs : Function.Surjective r :=
    (IsIrreducible.surjective_or_eq_zero r).resolve_right fun h ↦
      (LinearMap.ne_zero_of_injective hi) (congrArg IntertwiningMap.toLinearMap h)
  exact ⟨(r.ofBijective ⟨hi, hs⟩).symm⟩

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
  obtain ⟨p₀, hp⟩ := IsSemisimpleModule.extension_property f hf LinearMap.id
  let p := (IntertwiningMap.equivLinearMapAsModule μ τ).symm p₀
  exact exists_sphericalMultiplicity_equiv_of_surjective_intertwiner A K p
    (fun x ↦ ⟨i x, LinearMap.congr_fun hp x⟩)

set_option backward.isDefEq.respectTransparency false in
private def ofModuleGroupAlgebraEquiv (H : Type*) [Group H] {Y : Type*}
    [AddCommGroup Y] [Module ℂ[H] Y] :
    (Representation.ofModule (k := ℂ) (G := H) Y).asModule ≃ₗ[ℂ[H]] Y :=
  { ((Representation.ofModule (k := ℂ) (G := H) Y).asModuleEquiv.toAddEquiv.trans
      (RestrictScalars.addEquiv ℂ ℂ[H] Y)) with
    map_smul' := Representation.smul_ofModule_asModule Y }

set_option backward.isDefEq.respectTransparency false in
/-- Every nonzero vector in a semisimple representation has a nonzero
projection to a split irreducible summand.

Blueprint: unitary_shimura.semisimple_split_summands
-/
theorem exists_irreducible_split_intertwiner_of_ne_zero
    {H X : Type*} [Group H] [AddCommGroup X] [Module ℂ X]
    (ρ : Representation ℂ H X) [IsSemisimpleRepresentation ρ] (v : X) (hv : v ≠ 0) :
    ∃ S : Submodule ℂ[H] ρ.asModule,
      let τ := Representation.ofModule (k := ℂ) (G := H) S
      Representation.IsIrreducible τ ∧ ∃ (i : IntertwiningMap τ ρ) (p : IntertwiningMap ρ τ),
        (∀ x, p (i x) = x) ∧ p v ≠ 0 := by
  classical
  letI : IsSemisimpleModule ℂ[H] ρ.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp inferInstance
  obtain ⟨S, E, _, hS⟩ := IsSemisimpleModule.exists_linearEquiv_dfinsupp ℂ[H] ρ.asModule
  have hev : E (ρ.asModuleEquiv.symm v) ≠ 0 := by simpa using hv
  obtain ⟨s, hs⟩ := DFinsupp.ne_iff.mp hev
  let τ := Representation.ofModule (k := ℂ) (G := H) s.val
  let d : τ.asModule ≃ₗ[ℂ[H]] s.val := ofModuleGroupAlgebraEquiv H
  let i := (IntertwiningMap.equivLinearMapAsModule τ ρ).symm
    (E.symm.toLinearMap.comp ((DFinsupp.lsingle s).comp d.toLinearMap))
  let p := (IntertwiningMap.equivLinearMapAsModule ρ τ).symm
    (d.symm.toLinearMap.comp ((DFinsupp.lapply s).comp E.toLinearMap))
  refine ⟨s.val, (isSimpleModule_iff_irreducible_ofModule s.val).mp (hS s), i, p, ?_, ?_⟩
  · intro x
    change d.symm ((E (E.symm (DFinsupp.single s (d x)))) s) = x
    rw [E.apply_symm_apply, DFinsupp.single_eq_same]
    exact d.symm_apply_apply x
  · change d.symm ((E (ρ.asModuleEquiv.symm v)) s) ≠ 0
    exact d.symm.map_ne_zero_iff.mpr hs

set_option backward.isDefEq.respectTransparency false in
private theorem exists_simple_submodule_detected_by_linearFunctional
    {H X : Type*} [Group H] [AddCommGroup X] [Module ℂ X]
    (r : Representation ℂ H X) [IsSemisimpleRepresentation r] (f : X →ₗ[ℂ] ℂ) (hf : f ≠ 0) :
    ∃ S : Submodule ℂ[H] r.asModule, IsSimpleModule ℂ[H] S ∧
      ∃ x : S, f (r.asModuleEquiv x) ≠ 0 := by
  letI : IsSemisimpleModule ℂ[H] r.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule r).mp inferInstance
  let g := f.comp r.asModuleEquiv.toLinearMap
  have hg : g ≠ 0 := fun h ↦ hf (LinearMap.ext fun x ↦ by
    simpa [g] using LinearMap.congr_fun h (r.asModuleEquiv.symm x))
  have hspan : sSup (Submodule.restrictScalars ℂ ''
      {S : Submodule ℂ[H] r.asModule | IsSimpleModule ℂ[H] S}) = ⊤ := by
    rw [← Submodule.restrictScalars_sSup, IsSemisimpleModule.sSup_simples_eq_top]
    rfl
  obtain ⟨_, ⟨S, hS, rfl⟩, hne⟩ := LinearMap.exists_ne_zero_of_sSup_eq_top hg _ hspan
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hne
  exact ⟨S, hS, x, by simpa [g] using hx⟩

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
  have hrf : r f ≠ 0 := by
    intro h
    apply hx
    have hz := congrArg (fun a : C[K, τ] ↦ a (e.symm x)) h
    change f (i (e.symm x)) = 0 at hz
    rwa [hi, e.apply_symm_apply] at hz
  letI : Nontrivial C[K, τ] := ⟨r f, 0, hrf⟩
  exact ⟨S, (isSimpleModule_iff_irreducible_ofModule S).mp hS, i, p, hp,
    exists_sphericalMultiplicity_equiv_of_surjective_intertwiner A K p
      (fun x ↦ ⟨i x, hp x⟩)⟩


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
