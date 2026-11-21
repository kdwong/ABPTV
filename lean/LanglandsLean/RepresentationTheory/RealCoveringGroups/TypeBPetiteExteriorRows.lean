import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactExteriorCyclicInvariant
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBMiddleExteriorSpherical

/-! # The exterior rows of the spherical petite table in odd orthogonal signature -/

noncomputable section

open Matrix Module Representation Set
open scoped TensorProduct ContDiff Manifold MonoidAlgebra

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley Matrix.Norms.Operator

variable {J : Type} [Fintype J] [LinearOrder J] [Nonempty J]
variable {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

set_option quotPrecheck false

local notation "Iᵦ" => (Unit ⊕ J)
local notation "IL" => (Unit ⊕ₗ J)
local notation "SO[" L "]" => (Matrix.specialOrthogonalGroup L ℝ : Type _)
local notation "K" => (SO[IL] × SO[J])
local notation "Irred[" X "," τ "]" =>
  Representation.IsIrreducible (k := ℂ) (G := K) (V := X) τ
local notation "𝔬[" L "]" => ↥(LieAlgebra.Orthogonal.so L ℝ).toSubmodule
local notation "Iₖ" => ModelWithCorners.prod 𝓘(ℝ, 𝔬[IL]) 𝓘(ℝ, 𝔬[J])
local notation "V[" r "," s "]" => ((⋀[ℂ]^r (Iᵦ → ℂ)) ⊗[ℂ] (⋀[ℂ]^s (J → ℂ)))
local notation "ρ[" r "," s "]" => orthogonalProductExteriorRepresentation (P := IL) (Q := J) r s
local notation "B[" r "," s "]" => Basis.tensorProduct
  ((Pi.basisFun ℂ IL).exteriorPower r) ((Pi.basisFun ℂ J).exteriorPower s)
local notation "N" => orthogonalProductSplitNormalizer (Function.Embedding.inr : J ↪ Iᵦ)
set_option quotPrecheck false in
local notation "M" => (orthogonalProductSplitWeylAction (Function.Embedding.inr : J ↪ Iᵦ)).ker
local notation "W" => (↥N ⧸ M)
local notation "Inv[" X "," τ "]" => Representation.invariants (k := ℂ) (V := X)
  (((τ).comp (N).subtype).comp (M).subtype)
local notation "Fix[" X "," τ "]" => Representation.quotientToInvariants (k := ℂ) (V := X)
  ((τ).comp (N).subtype) M
local notation "IrredW[" ρ "]" => Representation.IsIrreducible (k := ℂ) (G := W) ρ
local notation "Sph[" X "," τ "]" => normalizerMultiplicityRepresentation (k := ℂ) (F := X) M
  ((τ).comp (N).subtype) (Representation.trivial ℂ N ℂ)
local notation "Subset[" l "]" => (signedSubsetRepresentation (ι := J) l).comp
  (typeB_splitWeylEquiv (J := J)).toMonoidHom

local instance typeBPetiteExteriorAddCommGroup (r s : ℕ) : AddCommGroup V[r,s] := Module.addCommMonoidToAddCommGroup ℂ
local instance (priority := 25) typeBPetiteExteriorRealModule {X : Type*} [AddCommGroup X] [Module ℂ X] : Module ℝ X :=
  Module.restrictScalars ℝ ℂ X
local instance (priority := 25) typeBPetiteExteriorScalarTower {X : Type*} [AddCommGroup X] [Module ℂ X] : IsScalarTower ℝ ℂ X :=
  IsScalarTower.restrictScalars ℝ ℂ X
local instance typeBPetiteExteriorTopologicalGroup : IsTopologicalGroup K := topologicalGroup_of_lieGroup Iₖ ∞

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

omit [Nonempty J] in
private theorem typeB_exterior_restrict (r s : ℕ) :
    ρ[r,s].comp (N).subtype = typeBExteriorTensorRepresentation (J := J) r s := by
  ext g x
  rfl

private theorem span_typeB_exterior_basis_orbit (r s : ℕ)
    (S : powersetCard IL r) (T : powersetCard J s) :
    Submodule.span ℂ (Set.range fun g : K ↦ ρ[r,s] g (B[r,s] (S,T))) = ⊤ := by
  apply top_unique
  rw [← (B[r,s]).span_eq]
  apply Submodule.span_le.mpr
  rintro x ⟨⟨S', T'⟩, rfl⟩
  obtain ⟨g, a, ha, hg⟩ := exists_exterior_basis_translate r S S'
  obtain ⟨h, b, hb, hh⟩ := exists_exterior_basis_translate s T T'
  have he : ρ[r,s] (g,h) (B[r,s] (S,T)) = (a * b) • B[r,s] (S',T') := by
    simp only [Basis.tensorProduct_apply']
    change TensorProduct.map (compactExteriorPowerRepresentation r g)
      (compactExteriorPowerRepresentation s h) (_ ⊗ₜ[ℂ] _) = _
    simp only [TensorProduct.map_tmul, hg, hh, TensorProduct.smul_tmul_smul]
  have hm : ρ[r,s] (g,h) (B[r,s] (S,T)) ∈
      Submodule.span ℂ (Set.range fun g : K ↦ ρ[r,s] g (B[r,s] (S,T))) :=
    Submodule.subset_span ⟨(g,h), rfl⟩
  rw [he] at hm
  rw [← inv_smul_smul₀ (mul_ne_zero ha hb) (B[r,s] (S',T'))]
  exact Submodule.smul_mem _ _ hm

omit [Nonempty J] in
private theorem typeB_exterior_diagonal_fixed (k : ℕ) (b : Bool) (S : powersetCard J k) :
    B[k+b.toNat,k] (typeBExteriorIndex b S,S) ∈
      Representation.invariants ((ρ[k+b.toNat,k].comp (N).subtype).comp (M).subtype) := by
  rw [typeB_exterior_restrict, ← typeBExteriorDiagonalLift_basis]
  exact typeBExteriorDiagonalLift_mem_invariants k b _

omit [LinearOrder J] [Nonempty J] in
private theorem typeB_exterior_diagonal_exists (k : ℕ) (hk : k ≤ Fintype.card J) :
    Nonempty (powersetCard J k) := by
  obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset J))
    (by simpa using hk)
  exact ⟨⟨S,hS⟩⟩

set_option maxHeartbeats 1000000 in
/-- In the nonmiddle degrees the exterior tensor is an irreducible petite
compact type with the entire indicated signed subset multiplicity.

Blueprint: unitary_shimura.type_b_petite_table
-/
theorem typeB_exterior_petite (k l : ℕ) (b : Bool)
    (hr : 2 * (k + b.toNat) ≤ Fintype.card J + 1) (hk : 2 * k ≤ Fintype.card J)
    (hn : ¬(k + b.toNat = (Fintype.card J + 1) / 2 ∧ k = Fintype.card J / 2))
    (hl : if b then k + l = Fintype.card J else l = k)
    {η : Type*} (Z : η → GroupLieAlgebra Iₖ K)
    (hZ : IsStandardOrthogonalGeneratorFamily (U := U) (V := V) Z) :
    let τ := ρ[k+b.toNat,k]
    let hV : Module.Finite ℂ V[k+b.toNat,k] := inferInstance
    let hs : IsSmoothFiniteRepresentation (I := Iₖ) hV τ :=
      isSmoothFiniteRepresentation_orthogonalProductExterior (P := IL) (Q := J) (k+b.toNat) k
    Irred[V[k+b.toNat,k],τ] ∧
    HasRepresentationLevelAtMost (I := Iₖ) («K» := K) (V := V[k+b.toNat,k]) hV τ hs Z 2 ∧
    IrredW[Sph[V[k+b.toNat,k],τ]] ∧
    Nonempty (Representation.Equiv Sph[V[k+b.toNat,k],τ] Subset[l]) := by
  intro τ hV hs
  let X := V[k+b.toNat,k]
  let A := typeBExteriorTensorRepresentation (J := J) (k+b.toNat) k
  have hrestriction : τ.comp (N).subtype = A := typeB_exterior_restrict (k+b.toNat) k
  have hle : l ≤ Fintype.card J := by cases b <;> simp at hl <;> omega
  let w := typeB_splitWeylEquiv (J := J)
  let : IrredW[Subset[l]] :=
    (irreducible_comp_surjective_iff w.toMonoidHom w.surjective
      (signedSubsetRepresentation (ι := J) l)).mpr (signedSubsetRepresentation_irreducible l hle)
  have hfixed : IrredW[Representation.quotientToInvariants (k := ℂ) (V := X) A M] :=
    irreducible_of_representationEquiv (typeBExteriorTensorFixedEquiv (J := J) k l b hr hk hn hl)
  have hi : IrredW[Fix[X,τ]] := hrestriction.symm ▸ hfixed
  let : IsSemisimpleRepresentation (k := ℂ) (G := K) (V := X) τ :=
    isSemisimpleRepresentation_of_smoothFinite (I := Iₖ) hV τ hs
  obtain ⟨S⟩ := typeB_exterior_diagonal_exists (J := J) k (by omega)
  let v := B[k+b.toNat,k] (typeBExteriorIndex b S,S)
  have hτ : Irred[X,τ] :=
    irreducible_of_cyclic_invariant (G := K) («N» := N) (V := X)
      τ (N).subtype M v ((B[_,_]).ne_zero _)
      (typeB_exterior_diagonal_fixed k b S) (span_typeB_exterior_basis_orbit _ _ _ _) hi
  let m := normalizerMultiplicityRepresentation (k := ℂ) (F := X) M A (Representation.trivial ℂ N ℂ)
  have hirr : IrredW[m] := typeBExteriorTensorSpherical_irreducible (J := J) k l b hr hk hn hl
  have he : Nonempty (Representation.Equiv m Subset[l]) :=
    ⟨typeBExteriorTensorSphericalEquiv (J := J) k l b hr hk hn hl⟩
  exact ⟨hτ, hasRepresentationLevelAtMost_orthogonalProductExterior (P := IL) (Q := J)
      (k+b.toNat) k Z hZ, hrestriction.symm ▸ hirr, hrestriction.symm ▸ he⟩

/-- In the joint maximal degrees the prescribed compact representation is
the eigenspace of the Hodge star in the even-dimensional factor. -/
def typeBCompactMiddleExterior (k : ℕ) (b : Bool)
    (h : Fintype.card J = 2*k + b.toNat) (a : ℂ) : Subrepresentation ρ[k+b.toNat,k] where
  toSubmodule := (typeBExteriorHodge (J := J) k b).eigenspace a
  apply_mem_toSubmodule g x hx := Module.End.mem_eigenspace_iff.mpr <|
    (typeBExteriorHodge_commutes_compact k b h g x).trans (by
      rw [Module.End.mem_eigenspace_iff.mp hx, map_smul])

local instance typeBCompactMiddleExteriorAddCommGroup (k : ℕ) (b : Bool)
    (h : Fintype.card J = 2*k + b.toNat) (a : ℂ) :
    AddCommGroup ↥(typeBCompactMiddleExterior k b h a).toSubmodule :=
  Module.addCommMonoidToAddCommGroup ℂ

private def typeBCompactHodgeProjection (k : ℕ) (b : Bool)
    (h : Fintype.card J = 2*k + b.toNat) (a : ℂ)
    (ha : a*a = (-1 : ℂ)^(k+b.toNat)) :
    Representation.IntertwiningMap ρ[k+b.toNat,k]
      (typeBCompactMiddleExterior k b h a).toRepresentation := by
  let H := typeBExteriorHodge (J := J) k b
  let p := (2 : ℂ)⁻¹ • (LinearMap.id + a⁻¹ • H)
  have ha₀ : a ≠ 0 := by
    intro hzero
    exact (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (ha.symm.trans (by simp [hzero]))
  have hp (x : V[k+b.toNat,k]) : H (p x) = a • p x := by
    change H ((2 : ℂ)⁻¹ • (x + a⁻¹ • H x)) = a • ((2 : ℂ)⁻¹ • (x + a⁻¹ • H x))
    rw [map_smul, map_add, map_smul, typeBExteriorHodge_sq k b h, ← ha]
    simp only [smul_add, smul_smul]
    have hl : (2 : ℂ)⁻¹ * (a⁻¹ * (a*a)) = a * 2⁻¹ := by field_simp
    have hr : a * ((2 : ℂ)⁻¹ * a⁻¹) = 2⁻¹ := by field_simp
    rw [hl, hr]
    exact add_comm _ _
  refine ⟨p.codRestrict _ (fun x ↦ Module.End.mem_eigenspace_iff.mpr (hp x)), ?_⟩
  intro g
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (2:ℂ)⁻¹ • (ρ[_,_] g x + a⁻¹ • H (ρ[_,_] g x)) =
    ρ[_,_] g ((2:ℂ)⁻¹ • (x + a⁻¹ • H x))
  rw [map_smul, map_add, map_smul, typeBExteriorHodge_commutes_compact k b h]

omit [Nonempty J] in
private theorem typeBCompactHodgeProjection_surjective (k : ℕ) (b : Bool)
    (h : Fintype.card J = 2*k + b.toNat) (a : ℂ)
    (ha : a*a = (-1 : ℂ)^(k+b.toNat)) :
    Function.Surjective (typeBCompactHodgeProjection k b h a ha) := by
  intro x
  have ha₀ : a ≠ 0 := by
    intro hzero
    exact (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (ha.symm.trans (by simp [hzero]))
  refine ⟨x.val, Subtype.ext ?_⟩
  change (2:ℂ)⁻¹ • (x.val + a⁻¹ • typeBExteriorHodge k b x.val) = x.val
  rw [Module.End.mem_eigenspace_iff.mp x.property, inv_smul_smul₀ ha₀, ← two_smul ℂ,
    inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

set_option maxHeartbeats 2400000 in
/-- Each middle Hodge constituent is irreducible and petite and has the
full signed subset multiplicity of the corresponding exterior row.

Blueprint: unitary_shimura.type_b_petite_table
-/
theorem typeB_middle_exterior_petite (k l : ℕ) (b : Bool)
    (h : Fintype.card J = 2*k + b.toNat) (a : ℂ)
    (ha : a*a = (-1 : ℂ)^(k+b.toNat))
    (hl : if b then k+l = Fintype.card J else l=k)
    {η : Type*} (Z : η → GroupLieAlgebra Iₖ K)
    (hZ : IsStandardOrthogonalGeneratorFamily (U := U) (V := V) Z) :
    let L := typeBCompactMiddleExterior k b h a
    let τ := L.toRepresentation
    let hL : Module.Finite ℂ ↥L.toSubmodule := by
      let : IsNoetherian ℂ V[k+b.toNat,k] := isNoetherian_of_isNoetherianRing_of_finite ℂ _
      exact Module.Finite.of_injective L.toSubmodule.subtype Subtype.val_injective
    ∃ hs : IsSmoothFiniteRepresentation (I := Iₖ) hL τ,
      Irred[↥L.toSubmodule,τ] ∧
      HasRepresentationLevelAtMost (I := Iₖ) («K» := K) (V := ↥L.toSubmodule) hL τ hs Z 2 ∧
      IrredW[Sph[↥L.toSubmodule,τ]] ∧ Nonempty (Representation.Equiv Sph[↥L.toSubmodule,τ] Subset[l]) := by
  intro L τ hL
  let j : Representation.IntertwiningMap τ ρ[k+b.toNat,k] :=
    ⟨L.toSubmodule.subtype, fun _ ↦ rfl⟩
  let hV : Module.Finite ℂ V[k+b.toNat,k] := inferInstance
  let hsρ : IsSmoothFiniteRepresentation (I := Iₖ) hV ρ[k+b.toNat,k] :=
    isSmoothFiniteRepresentation_orthogonalProductExterior (P := IL) (Q := J) (k+b.toNat) k
  let hs : IsSmoothFiniteRepresentation (I := Iₖ) hL τ :=
    isSmoothFiniteRepresentation_of_injective_intertwining
      (I := Iₖ) (V := V[k+b.toNat,k]) («W» := ↥L.toSubmodule)
      hV hL ρ[k+b.toNat,k] τ hsρ
      L.toSubmodule.subtype Subtype.val_injective (fun _ _ ↦ rfl)
  let : IsSemisimpleRepresentation (k := ℂ) (G := K) (V := ↥L.toSubmodule) τ :=
    isSemisimpleRepresentation_of_smoothFinite (I := Iₖ) hL τ hs
  let F := typeBCompactHodgeProjection k b h a ha
  obtain ⟨S⟩ := typeB_exterior_diagonal_exists (J := J) k (by omega)
  let u := B[k+b.toNat,k] (typeBExteriorIndex b S,S)
  let v := F u
  have hspan : Submodule.span ℂ (Set.range fun g : K ↦ τ g v) = ⊤ := by
    have he : Set.range (fun g : K ↦ τ g v) =
        F.toLinearMap '' Set.range (fun g : K ↦ ρ[k+b.toNat,k] g u) := by
      ext x
      constructor
      · rintro ⟨g,rfl⟩
        exact ⟨_, ⟨g,rfl⟩, F.isIntertwining _ _ g u⟩
      · rintro ⟨_, ⟨g,rfl⟩, rfl⟩
        exact ⟨g, (F.isIntertwining _ _ g u).symm⟩
    rw [he, ← Submodule.map_span F.toLinearMap, span_typeB_exterior_basis_orbit, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (typeBCompactHodgeProjection_surjective k b h a ha)
  have hfix : v ∈ Inv[↥L.toSubmodule,τ] :=
    fun g ↦ (F.isIntertwining _ _ g.val.val u).symm.trans
      (congrArg F (typeB_exterior_diagonal_fixed k b S g))
  have hle : l ≤ Fintype.card J := by cases b <;> simp at hl <;> omega
  let w := typeB_splitWeylEquiv (J := J)
  let : IrredW[Subset[l]] :=
    (irreducible_comp_surjective_iff w.toMonoidHom w.surjective
      (signedSubsetRepresentation (ι := J) l)).mpr (signedSubsetRepresentation_irreducible l hle)
  let E := typeBMiddleHodgeFixedEquiv (J := J) k l b h a ha hl
  have hi : IrredW[Fix[↥L.toSubmodule,τ]] :=
    irreducible_of_representationEquiv E
  let : IrredW[Fix[↥L.toSubmodule,τ]] := hi
  have hv : v ≠ 0 := by
    intro hz
    have hzero : Submodule.span ℂ (Set.range fun g : K ↦ τ g v) = ⊥ := by simp [hz]
    have htop := hspan.symm.trans hzero
    let R := Fix[↥L.toSubmodule,τ]
    let : Nontrivial (Inv[↥L.toSubmodule,τ]) :=
      IsSimpleModule.nontrivial ℂ[↥N ⧸ M] R.asModule
    obtain ⟨x,hx⟩ := exists_ne (0 : Inv[↥L.toSubmodule,τ])
    apply hx
    apply Subtype.ext
    have hh : x.val ∈ (⊤ : Submodule ℂ ↥L.toSubmodule) := Submodule.mem_top
    rwa [htop, Submodule.mem_bot] at hh
  exact ⟨hs, irreducible_of_cyclic_invariant τ (N).subtype M v hv hfix hspan hi,
    (hasRepresentationLevelAtMost_orthogonalProductExterior _ _ Z hZ).of_injective_intertwining
      j Subtype.val_injective,
    typeBMiddleHodgeSpherical_irreducible k l b h a ha hl,
    ⟨typeBMiddleHodgeSphericalEquiv k l b h a ha hl⟩⟩

end Langlands.RealCoveringGroups
