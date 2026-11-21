import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactMultiplicityWeylAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.QuotientRepresentationIrreducibility

/-!
# Spherical multiplicity and the compact subgroup

Home node: `unitary_shimura.compact_component_multiplicity`.

If the compact group is the product of its Cartan intersection and a
subgroup, that subgroup gives the same normalizer quotient. Restricting
an invariant functional along a nonzero intertwiner from the subgroup
is injective for an irreducible representation of the whole group.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

open Representation

variable {G : Type*} [Group G] (A K H : Subgroup G)

set_option quotPrecheck false in
local notation "N[" L "]" => (L ⊓ Subgroup.normalizer (A : Set G))
local notation "D[" L "]" => A.subgroupOf (N[L])
local notation "W[" L "]" => ↥(N[L]) ⧸ D[L]
local notation "M[" L "]" => (A ⊓ L)

/-- The component hypotheses of the split compact group give its product
with the image of its identity component.

Blueprint: unitary_shimura.compact_component_multiplicity
-/
theorem compactCartan_mul_identityComponent_of_meets_components
    [TopologicalSpace G] [IsTopologicalGroup G]
    (hmeet : ∀ x : G, ∃ m : ↥(M[K]), (m : G) ∈ connectedComponent x)
    (hcomponent : ∀ k : K, (k : G) ∈ connectedComponent (1 : G) ↔
      k ∈ connectedComponent (1 : K)) :
    ∀ k : K, ∃ m : ↥(M[K]),
      ∃ h : (Subgroup.connectedComponentOfOne K).map K.subtype, (m : G) * (h : G) = (k : G) := by
  intro k
  obtain ⟨m, hm⟩ := hmeet (k : G)
  have hk : (k : G) ∈ connectedComponent (m : G) := by
    rw [← connectedComponent_eq hm]
    exact mem_connectedComponent
  have hc : Continuous (fun x : G ↦ (m : G)⁻¹ * x) := continuous_const.mul continuous_id
  have hs : (m : G)⁻¹ * (k : G) ∈ connectedComponent (1 : G) := by
    simpa only [inv_mul_cancel] using hc.mapsTo_connectedComponent (m : G) hk
  let y : K := ⟨(m : G)⁻¹ * (k : G), K.mul_mem (K.inv_mem m.property.2) k.property⟩
  exact ⟨m, ⟨y, ⟨y, (hcomponent y).mp hs, rfl⟩⟩, mul_inv_cancel_left _ _⟩

/-- Inclusion of the compact subgroups induces a map on the normalizer quotients.

Blueprint: unitary_shimura.compact_component_multiplicity
-/
def compactComponentNormalizerQuotientMap (hHK : H ≤ K) : W[H] →* W[K] :=
  normalizerQuotientMap (MonoidHom.id G) A H A K (inf_le_inf_right _ hHK) le_rfl

/-- The compact subgroup gives the same normalizer quotient if its product
with the Cartan intersection is the whole compact group.

Blueprint: unitary_shimura.compact_component_multiplicity
-/
def compactComponentNormalizerQuotientEquiv (hHK : H ≤ K)
    (hprod : ∀ k : K, ∃ m : ↥(M[K]), ∃ h : H, (m : G) * (h : G) = (k : G)) :
    W[H] ≃* W[K] := by
  let q := compactComponentNormalizerQuotientMap A K H hHK
  refine MulEquiv.ofBijective q
    ⟨normalizerQuotientMap_injective (MonoidHom.id G) A H A K _ _ le_rfl, ?_⟩
  intro w
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  obtain ⟨m, h, hmh⟩ := hprod ⟨n, n.property.1⟩
  have hm : (m : G) ∈ Subgroup.normalizer (A : Set G) := A.le_normalizer m.property.1
  have hh : (h : G) ∈ Subgroup.normalizer (A : Set G) := by
    have he : (h : G) = (m : G)⁻¹ * (n : G) := by rw [← hmh, inv_mul_cancel_left]
    rw [he]
    exact (Subgroup.normalizer (A : Set G)).mul_mem ((Subgroup.normalizer (A : Set G)).inv_mem hm) n.property.2
  let d : ↥(N[K]) := ⟨m, m.property.2, hm⟩
  let x : ↥(N[H]) := ⟨h, h.property, hh⟩
  let y : ↥(N[K]) := ⟨h, hHK h.property, hh⟩
  refine ⟨QuotientGroup.mk x, ?_⟩
  change QuotientGroup.mk y = QuotientGroup.mk n
  have he : d * y = n := Subtype.ext hmh
  have hd : QuotientGroup.mk d = (1 : W[K]) :=
    (QuotientGroup.eq_one_iff d).mpr m.property.1
  rw [← he, QuotientGroup.mk_mul, hd, one_mul]

variable {V U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

local notation "tr[" L "]" => Representation.trivial ℂ ↥L ℂ
local notation "C[" L "," μ "]" => CompactMultiplicity A L tr[M[L]] μ

/-- Restriction of the trivial compact character to the Cartan intersection.

Blueprint: unitary_shimura.compact_component_multiplicity
-/
theorem trivial_comp_cartan_inclusion (L : Subgroup G) :
    (tr[L]).comp (Subgroup.inclusion (inf_le_right : A ⊓ L ≤ L)) = tr[M[L]] := by
  apply MonoidHom.ext
  intro m
  rfl

local notation "sph[" L "," r "]" =>
  compactMultiplicityRepresentation (μ := r) (trivial_comp_cartan_inclusion A L)

variable (hHK : H ≤ K) {μ : Representation ℂ K V} {σ : Representation ℂ H U}

set_option backward.isDefEq.respectTransparency false in
/-- Precomposition with a subgroup intertwiner is equivariant for the
normalizer quotient of that subgroup.

Blueprint: unitary_shimura.compact_component_multiplicity
-/
def sphericalCompactMultiplicityRestriction
    (i : IntertwiningMap σ (μ.comp (Subgroup.inclusion hHK))) :
    IntertwiningMap
      ((sph[K, μ]).comp (compactComponentNormalizerQuotientMap A K H hHK)) sph[H, σ] where
  toLinearMap :=
    { toFun := fun f ↦
        { toLinearMap := f.toLinearMap.comp i.toLinearMap
          isIntertwining' := fun m ↦ by
            apply LinearMap.ext
            intro u
            let h : H := ⟨m, m.property.2⟩
            let m' : ↥(M[K]) := ⟨m, m.property.1, hHK m.property.2⟩
            change f (i (σ h u)) = f (i u)
            rw [i.isIntertwining _ _ h]
            exact f.isIntertwining _ _ m' (i u) }
      map_add' := fun _ _ ↦ by ext u; rfl
      map_smul' := fun _ _ ↦ by ext u; rfl }
  isIntertwining' := by
    intro w
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
    apply LinearMap.ext
    intro f
    ext u
    let n' : ↥(N[K]) := ⟨n, hHK n.property.1, n.property.2⟩
    let h : H := ⟨(n : G)⁻¹, H.inv_mem n.property.1⟩
    change (sph[K, μ] (QuotientGroup.mk n') f) (i u) =
      (sph[H, σ] (QuotientGroup.mk n) _) u
    rw [compactMultiplicityRepresentation_apply, compactMultiplicityRepresentation_apply]
    change f (μ (Subgroup.inclusion hHK h) (i u)) = f (i (σ h u))
    exact congrArg f (i.isIntertwining _ _ h u).symm

/-- When the compact group is the product of the Cartan intersection and
the compact subgroup, the restriction of a spherical functional along
a nonzero subgroup intertwiner is injective for an irreducible compact type.

Blueprint: unitary_shimura.compact_component_multiplicity
-/
theorem sphericalCompactMultiplicityRestriction_injective [IsIrreducible μ]
    (hprod : ∀ k : K, ∃ m : ↥(M[K]), ∃ h : H, (m : G) * (h : G) = (k : G))
    (i : IntertwiningMap σ (μ.comp (Subgroup.inclusion hHK))) (hi : i ≠ 0) :
    Function.Injective (sphericalCompactMultiplicityRestriction A K H hHK i) := by
  apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective
    (sphericalCompactMultiplicityRestriction A K H hHK i).toLinearMap)
  apply bot_unique
  intro f hf
  have hz (u : U) : f (i u) = 0 := congrArg (fun g : C[H, σ] ↦ g u) hf
  let T : Subrepresentation μ :=
    { toSubmodule := ⨅ k : K, LinearMap.ker (f.toLinearMap.comp (μ k))
      apply_mem_toSubmodule := fun k v hv ↦ by
        simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply] at hv ⊢
        intro g
        rw [← Module.End.mul_apply, ← map_mul]
        exact hv (g * k) }
  have hT (u : U) : i u ∈ T.toSubmodule := by
    simp only [T, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply]
    intro k
    obtain ⟨m, h, hmh⟩ := hprod k
    let m' : K := ⟨m, m.property.2⟩
    have he : m' * Subgroup.inclusion hHK h = k := Subtype.ext hmh
    rw [← he, map_mul, Module.End.mul_apply]
    have hmi (v : V) : f (μ m' v) = f v := f.isIntertwining _ _ m v
    change f (μ m' (μ (Subgroup.inclusion hHK h) (i u))) = 0
    have hi' : i (σ h u) = μ (Subgroup.inclusion hHK h) (i u) :=
      i.isIntertwining _ _ h u
    rw [hmi, ← hi']
    exact hz (σ h u)
  have hn : T ≠ ⊥ := by
    intro he
    apply hi
    ext u
    have hu := hT u
    rw [he] at hu
    exact hu
  have ht : T = ⊤ := (eq_bot_or_eq_top T).resolve_left hn
  change f = 0
  ext v
  change f.toLinearMap v = 0
  have hv : v ∈ T.toSubmodule := by rw [ht]; trivial
  simp only [T, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply] at hv
  simpa only [map_one, Module.End.one_apply] using hv (1 : K)

/-- If the spherical multiplicity space of an irreducible compact type is
nonzero, and the spherical multiplicity of the subgroup representation is
irreducible, restriction gives an equivalence over the subgroup's Weyl group.

Blueprint: unitary_shimura.compact_component_multiplicity
-/
def sphericalCompactMultiplicityRestrictionEquiv [IsIrreducible μ]
    (hprod : ∀ k : K, ∃ m : ↥(M[K]), ∃ h : H, (m : G) * (h : G) = (k : G))
    (i : IntertwiningMap σ (μ.comp (Subgroup.inclusion hHK))) (hi : i ≠ 0)
    [Nontrivial C[K, μ]] [IsIrreducible sph[H, σ]] :
    Representation.Equiv
      ((sph[K, μ]).comp (compactComponentNormalizerQuotientEquiv A K H hHK hprod).toMonoidHom)
      sph[H, σ] := by
  let r := sphericalCompactMultiplicityRestriction A K H hHK i
  have hr : Function.Injective r :=
    sphericalCompactMultiplicityRestriction_injective A K H hHK hprod i hi
  have hs : Function.Surjective r :=
    (IsIrreducible.surjective_or_eq_zero r).resolve_right fun hz ↦ by
      obtain ⟨x, y, hxy⟩ := exists_pair_ne C[K, μ]
      apply hxy
      apply hr
      rw [hz]
      rfl
  have he : (compactComponentNormalizerQuotientEquiv A K H hHK hprod).toMonoidHom =
      compactComponentNormalizerQuotientMap A K H hHK := by
    apply MonoidHom.ext
    intro x
    rfl
  rw [he]
  exact IntertwiningMap.ofBijective r ⟨hr, hs⟩

/-- Irreducibility of the subgroup's spherical multiplicity representation
implies irreducibility on the whole compact normalizer quotient when the
original spherical multiplicity is nonzero.

Blueprint: unitary_shimura.compact_component_multiplicity
-/
theorem sphericalCompactMultiplicity_irreducible_of_subgroup [IsIrreducible μ]
    (hprod : ∀ k : K, ∃ m : ↥(M[K]), ∃ h : H, (m : G) * (h : G) = (k : G))
    (i : IntertwiningMap σ (μ.comp (Subgroup.inclusion hHK))) (hi : i ≠ 0)
    [Nontrivial C[K, μ]] [IsIrreducible sph[H, σ]] :
    IsIrreducible sph[K, μ] := by
  let q := compactComponentNormalizerQuotientEquiv A K H hHK hprod
  let r := (sph[K, μ]).comp q.toMonoidHom
  let t := sph[H, σ]
  let e : Representation.Equiv r t := sphericalCompactMultiplicityRestrictionEquiv A K H hHK hprod i hi
  let E := LinearEquiv.ofBijective
    (IntertwiningMap.equivLinearMapAsModule r t e.toIntertwiningMap) e.bijective
  have ht : IsSimpleModule (MonoidAlgebra ℂ W[H]) (Representation.asModule t) :=
    (irreducible_iff_isSimpleModule_asModule t).mp inferInstance
  have hr : IsIrreducible r :=
    (irreducible_iff_isSimpleModule_asModule r).mpr (IsSimpleModule.congr E)
  exact (irreducible_comp_surjective_iff q.toMonoidHom q.surjective _).mp hr

end Langlands.RealCoveringGroups
