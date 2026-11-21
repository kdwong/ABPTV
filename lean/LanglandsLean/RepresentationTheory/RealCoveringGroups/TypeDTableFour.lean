import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactExteriorCyclicInvariant
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDMiddleExteriorSpherical
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalExteriorTensorLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalNegativeFactorLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCompactIntertwinerLifting
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorIntertwining

/-! # The spherical compact types of ABPTV Table 4

The two-factor row uses exterior powers and the single-factor rows use the
irreducible orbit spans of squares of highest exterior vectors.
-/

noncomputable section

open Matrix Module Representation Set
open scoped BigOperators ContDiff Manifold Matrix.Norms.Operator MonoidAlgebra TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

local instance (priority := 25) typeDExteriorModuleReal {X : Type*} [AddCommGroup X] [Module ℂ X] : Module ℝ X :=
  Module.restrictScalars ℝ ℂ X
local instance (priority := 25) typeDExteriorScalarTower {X : Type*} [AddCommGroup X] [Module ℂ X] : IsScalarTower ℝ ℂ X :=
  IsScalarTower.restrictScalars ℝ ℂ X

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 3000000



section Orthogonal

variable {J U : Type} [Fintype J] [LinearOrder J] [Nonempty J]
  [Fintype U] [DecidableEq U]

local notation "O" => (Matrix.specialOrthogonalGroup J ℝ : Type _)
local notation "K" => (O × O)
local notation "S" => (LieAlgebra.Orthogonal.so J ℝ).toSubmodule
local notation "Iₛ" => 𝓘(ℝ, ↥S)
local notation "Iₖ" => (ModelWithCorners.prod Iₛ Iₛ)
local notation "N" => orthogonalProductSplitNormalizer (Function.Embedding.refl J)
set_option quotPrecheck false in
local notation "M" => (typeD_splitWeylAction (J := J)).ker
set_option quotPrecheck false in
local notation "W" => (↥N ⧸ M)
local notation "D" => (evenSignedPermutation (ι := J))
set_option quotPrecheck false in
local notation "qD" => (typeD_splitWeylEquiv (J := J)).toMonoidHom
local notation "E[" k "]" => (⋀[ℂ]^k (J → ℂ))
local notation "V[" k "]" => (E[k] ⊗[ℂ] E[k])
local notation "ρ[" k "]" => orthogonalProductExteriorRepresentation (P := J) (Q := J) k k
local notation "b[" k "]" => (Pi.basisFun ℂ J).exteriorPower k
local notation "B[" k "]" => Basis.tensorProduct (b[k]) (b[k])
local notation "H[" k "]" => orthogonalHodgeOperator (ι := J) k
local notation "P[" k "]" => compactExteriorPowerRepresentation (ι := J) k
local notation "sph[" τ "]" => normalizerMultiplicityRepresentation M
  ((τ).comp (N).subtype) (Representation.trivial ℂ (N : Type) ℂ)
local notation "fixed[" τ "]" => Representation.quotientToInvariants ((τ).comp (N).subtype) M

local instance typeDExteriorTensorAddGroup (k : ℕ) : AddCommGroup V[k] :=
  Module.addCommMonoidToAddCommGroup ℂ
local instance typeDExteriorTopologicalGroup : IsTopologicalGroup K :=
  topologicalGroup_of_lieGroup Iₖ ∞
local instance typeDExteriorSignFintype : Fintype ↥M :=
  @Fintype.ofFinite _ typeD_splitWeylKernel_finite

private theorem typeD_exterior_restrict (k : ℕ) :
    ρ[k].comp (N).subtype = typeDExteriorTensorRepresentation (J := J) k := by
  apply MonoidHom.ext
  intro g
  rfl

private theorem span_exterior_diagonal_orbit (k : ℕ) (A : powersetCard J k) :
    Submodule.span ℂ (Set.range fun g : K ↦ ρ[k] g (B[k] (A, A))) = ⊤ := by
  apply top_unique
  rw [← (B[k]).span_eq]
  apply Submodule.span_le.mpr
  rintro x ⟨⟨A₁, A₂⟩, rfl⟩
  obtain ⟨g, u, hu, hg⟩ := exists_exterior_basis_translate k A A₁
  obtain ⟨h, v, hv, hh⟩ := exists_exterior_basis_translate k A A₂
  have he : ρ[k] (g, h) (B[k] (A, A)) = (u * v) • B[k] (A₁, A₂) := by
    simp only [Basis.tensorProduct_apply']
    change TensorProduct.map (P[k] g) (P[k] h) (b[k] A ⊗ₜ[ℂ] b[k] A) = _
    simp only [TensorProduct.map_tmul, hg, hh, TensorProduct.smul_tmul_smul]
  have hmem : ρ[k] (g,h) (B[k] (A,A)) ∈
      Submodule.span ℂ (Set.range fun g : K ↦ ρ[k] g (B[k] (A,A))) :=
    Submodule.subset_span ⟨(g,h), rfl⟩
  rw [he] at hmem
  change B[k] (A₁, A₂) ∈ Submodule.span ℂ (Set.range fun g : K ↦ ρ[k] g (B[k] (A,A)))
  rw [← inv_smul_smul₀ (mul_ne_zero hu hv) (B[k] (A₁,A₂))]
  exact (Submodule.span ℂ (Set.range fun g : K ↦ ρ[k] g (B[k] (A,A)))).smul_mem (u*v)⁻¹ hmem

private theorem exterior_diagonal_fixed (k : ℕ) (A : powersetCard J k) :
    B[k] (A, A) ∈ Representation.invariants ((ρ[k].comp (N).subtype).comp (M).subtype) := by
  rw [typeD_exterior_restrict]
  apply (mem_typeDExteriorTensor_invariants_iff_support k _).mpr
  intro ST hST
  have h : (A,A) = ST := by
    by_contra hn
    exact hST (by rw [Basis.repr_self, Finsupp.single_apply, if_neg hn])
  subst ST
  exact Or.inl rfl

private def exteriorHodgeProjection (k : ℕ) (a : ℂ) : Module.End ℂ E[k] :=
  (2 : ℂ)⁻¹ • (LinearMap.id + a⁻¹ • H[k])

private theorem exteriorHodgeProjection_mem (k : ℕ) (hk : k+k = Fintype.card J)
    (a : ℂ) (ha : a * a = (-1 : ℂ)^k) (x : E[k]) :
    H[k] (exteriorHodgeProjection k a x) = a • exteriorHodgeProjection k a x := by
  have ha₀ : a ≠ 0 := fun hz ↦ (pow_ne_zero k (show (-1 : ℂ) ≠ 0 by norm_num))
    (by simpa [hz] using ha.symm)
  have hinv : a⁻¹ * (a*a) = a := by rw [← mul_assoc, inv_mul_cancel₀ ha₀, one_mul]
  simp only [exteriorHodgeProjection, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply, map_smul, map_add, orthogonalHodgeOperator_sq hk, smul_add, smul_smul]
  rw [← ha, mul_assoc (2 : ℂ)⁻¹ a⁻¹ (a*a), hinv]
  have hone : a * ((2 : ℂ)⁻¹ * a⁻¹) = (2 : ℂ)⁻¹ := by
    rw [mul_left_comm, mul_inv_cancel₀ ha₀, mul_one]
  rw [hone, mul_comm a ((2 : ℂ)⁻¹)]
  exact add_comm _ _

/-- The joint Hodge eigenspace in the exterior tensor representation of the compact product. -/
def typeDCompactMiddleExterior (k : ℕ) (hk : 2 * k = Fintype.card J)
    (a b : ℂ) : Subrepresentation (ρ[k]) where
  toSubmodule := (typeDExteriorTensorHodgeLeft (J := J) k).eigenspace a ⊓
    (typeDExteriorTensorHodgeRight (J := J) k).eigenspace b
  apply_mem_toSubmodule g x hx := by
    have h : k + k = Fintype.card J := by omega
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, Module.End.mem_eigenspace_iff.mpr ?_⟩
    · have he : (typeDExteriorTensorHodgeLeft (J := J) k).comp (ρ[k] g) =
          (ρ[k] g).comp (typeDExteriorTensorHodgeLeft k) := by
        apply TensorProduct.ext'
        intro x y
        change H[k] (P[k] g.1 x) ⊗ₜ[ℂ] P[k] g.2 y = P[k] g.1 (H[k] x) ⊗ₜ[ℂ] P[k] g.2 y
        rw [orthogonalHodgeOperator_intertwines h]
      rw [← LinearMap.comp_apply, he, LinearMap.comp_apply, Module.End.mem_eigenspace_iff.mp hx.1,
        map_smul]
    · have he : (typeDExteriorTensorHodgeRight (J := J) k).comp (ρ[k] g) =
          (ρ[k] g).comp (typeDExteriorTensorHodgeRight k) := by
        apply TensorProduct.ext'
        intro x y
        change P[k] g.1 x ⊗ₜ[ℂ] H[k] (P[k] g.2 y) = P[k] g.1 x ⊗ₜ[ℂ] P[k] g.2 (H[k] y)
        rw [orthogonalHodgeOperator_intertwines h]
      rw [← LinearMap.comp_apply, he, LinearMap.comp_apply, Module.End.mem_eigenspace_iff.mp hx.2,
        map_smul]

local notation "L[" k "," h "," a "," b "]" => typeDCompactMiddleExterior (J := J) k h a b
local notation "τ[" k "," h "," a "," b "]" => Subrepresentation.toRepresentation (L[k,h,a,b])
local instance typeDExteriorJointHodgeAddGroup (k : ℕ) (h : 2*k = Fintype.card J) (a b : ℂ) :
    AddCommGroup ↥(L[k,h,a,b]).toSubmodule := Submodule.addCommGroup _

private theorem hodgeProjection_compact_intertwines (k : ℕ) (hk : k+k = Fintype.card J)
    (a : ℂ) (g : O) (x : E[k]) :
    exteriorHodgeProjection k a (P[k] g x) = P[k] g (exteriorHodgeProjection k a x) := by
  simp only [exteriorHodgeProjection, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
    orthogonalHodgeOperator_intertwines hk, map_add, map_smul]

private def middleExteriorProjection (k : ℕ) (h : 2*k = Fintype.card J) (a b : ℂ)
    (ha : a*a = (-1 : ℂ)^k) (hb : b*b = (-1 : ℂ)^k) :
    IntertwiningMap ρ[k] τ[k,h,a,b] := by
  let F := TensorProduct.map (exteriorHodgeProjection (J := J) k a)
    (exteriorHodgeProjection (J := J) k b)
  have h' : k+k = Fintype.card J := by omega
  have hm (x : V[k]) : F x ∈ (L[k,h,a,b]).toSubmodule := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => exact map_add F x y ▸ (L[k,h,a,b]).toSubmodule.add_mem hx hy
    | tmul x y =>
      refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, Module.End.mem_eigenspace_iff.mpr ?_⟩
      · simp [F, typeDExteriorTensorHodgeLeft, exteriorHodgeProjection_mem k h' a ha,
          TensorProduct.smul_tmul']
      · simp [F, typeDExteriorTensorHodgeRight, exteriorHodgeProjection_mem k h' b hb,
          TensorProduct.tmul_smul]
  refine ⟨F.codRestrict _ hm, fun g ↦ ?_⟩
  apply TensorProduct.ext'
  intro x y
  apply Subtype.ext
  change F (TensorProduct.map (P[k] g.1) (P[k] g.2) (x ⊗ₜ[ℂ] y)) =
    TensorProduct.map (P[k] g.1) (P[k] g.2) (F (x ⊗ₜ[ℂ] y))
  simp only [F, TensorProduct.map_tmul, hodgeProjection_compact_intertwines k h']

private theorem middleExteriorProjection_surjective (k : ℕ) (h : 2*k = Fintype.card J)
    (a b : ℂ) (ha : a*a = (-1 : ℂ)^k) (hb : b*b = (-1 : ℂ)^k) :
    Function.Surjective (middleExteriorProjection k h a b ha hb) := by
  intro x
  refine ⟨x.val, Subtype.ext ?_⟩
  have ha₀ : a ≠ 0 := fun hz ↦ (pow_ne_zero k (show (-1 : ℂ) ≠ 0 by norm_num)) (by simpa [hz] using ha.symm)
  have hb₀ : b ≠ 0 := fun hz ↦ (pow_ne_zero k (show (-1 : ℂ) ≠ 0 by norm_num)) (by simpa [hz] using hb.symm)
  let U := typeDExteriorTensorHodgeLeft (J := J) k
  let V := typeDExteriorTensorHodgeRight (J := J) k
  have h₁ : U x.val = a • x.val := Module.End.mem_eigenspace_iff.mp x.property.1
  have h₂ : V x.val = b • x.val := Module.End.mem_eigenspace_iff.mp x.property.2
  let P := exteriorHodgeProjection (J := J) k a
  let Q := exteriorHodgeProjection (J := J) k b
  let p : Module.End ℂ V[k] := TensorProduct.map P LinearMap.id
  let q : Module.End ℂ V[k] := TensorProduct.map LinearMap.id Q
  have hp : p = (2 : ℂ)⁻¹ • (LinearMap.id + a⁻¹ • U) := by
    apply TensorProduct.ext'
    intro u v
    simp only [p, P, U, exteriorHodgeProjection, typeDExteriorTensorHodgeLeft,
      TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.add_apply,
      ← TensorProduct.smul_tmul', TensorProduct.add_tmul]
  have hq : q = (2 : ℂ)⁻¹ • (LinearMap.id + b⁻¹ • V) := by
    apply TensorProduct.ext'
    intro u v
    simp only [q, Q, V, exteriorHodgeProjection, typeDExteriorTensorHodgeRight,
      TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.add_apply,
      TensorProduct.tmul_smul, TensorProduct.tmul_add]
  have hp' : p x.val = x.val := by
    simp only [hp, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
      h₁, smul_smul, inv_mul_cancel₀ ha₀, one_smul, ← two_smul ℂ]
    rw [inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have hq' : q x.val = x.val := by
    simp only [hq, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
      h₂, smul_smul, inv_mul_cancel₀ hb₀, one_smul, ← two_smul ℂ]
    rw [inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have hF : TensorProduct.map P Q = p.comp q := by
    apply TensorProduct.ext'
    intro u v
    simp only [p, q, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
  change TensorProduct.map P Q x.val = x.val
  rw [hF, LinearMap.comp_apply, hq', hp']

/-- Away from middle degree the exterior tensor row of Table 4 is irreducible,
has level at most two, and has the prescribed signed subset multiplicity. -/
theorem typeD_exterior_petite (k : ℕ) (hk : 2*k < Fintype.card J)
    {η : Type*} (Z : η → GroupLieAlgebra Iₖ K)
    (hZ : IsStandardOrthogonalGeneratorFamily (U := U) (V := U) Z) :
    Representation.IsIrreducible ρ[k] ∧
      HasRepresentationLevelAtMost inferInstance ρ[k]
        (isSmoothFiniteRepresentation_orthogonalProductExterior k k) Z 2 ∧
      IsIrreducible sph[ρ[k]] ∧
      Nonempty (Representation.Equiv sph[ρ[k]]
        ((signedSubsetRepresentation (ι := J) k).comp ((D).subtype.comp qD))) := by
  have hmid : 2*k ≠ Fintype.card J := hk.ne
  obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset J))
    (by simp; omega : k ≤ Finset.univ.card)
  let A' : powersetCard J k := ⟨A, hA⟩
  let : IsSemisimpleRepresentation ρ[k] :=
    isSemisimpleRepresentation_of_smoothFinite inferInstance _
      (isSmoothFiniteRepresentation_orthogonalProductExterior k k)
  let w := typeD_splitWeylEquiv (J := J)
  let T := (signedSubsetRepresentation (ι := J) k).comp (D).subtype
  let : Representation.IsIrreducible (T.comp w.toMonoidHom) :=
    (irreducible_comp_surjective_iff w.toMonoidHom w.surjective T).mpr
      (signedSubsetRepresentation_even_irreducible k (by omega) hmid)
  have hi : Representation.IsIrreducible fixed[ρ[k]] := by
    rw [typeD_exterior_restrict]
    exact irreducible_of_representationEquiv (typeDExteriorTensorFixedEquiv k hmid)
  have hEquiv : Nonempty (Representation.Equiv sph[ρ[k]] (T.comp w.toMonoidHom)) := by
    rw [typeD_exterior_restrict]
    exact ⟨typeDExteriorTensorSphericalEquiv k hmid⟩
  exact ⟨irreducible_of_cyclic_invariant ρ[k] (N).subtype M (B[k] (A', A'))
      ((B[k]).ne_zero _) (exterior_diagonal_fixed k A') (span_exterior_diagonal_orbit k A') hi,
    hasRepresentationLevelAtMost_orthogonalProductExterior k k Z hZ,
    typeDExteriorTensorSpherical_irreducible k (by omega) hmid,
    hEquiv⟩

/-- In middle degree each pair of compact Hodge eigenspaces gives a petite
type. The spherical multiplicity is the complement eigenspace with eigenvalue
the product of the two Hodge eigenvalues. -/
theorem typeD_middle_exterior_petite (k : ℕ) (hk : 2*k = Fintype.card J)
    (a b : ℂ) (ha : a*a = (-1 : ℂ)^k) (hb : b*b = (-1 : ℂ)^k)
    {η : Type*} (Z : η → GroupLieAlgebra Iₖ K)
    (hZ : IsStandardOrthogonalGeneratorFamily (U := U) (V := U) Z) :
    let τ := τ[k,hk,a,b]
    ∃ hτ : IsSmoothFiniteRepresentation (I := Iₖ) inferInstance τ,
      Representation.IsIrreducible τ ∧
      HasRepresentationLevelAtMost inferInstance τ hτ Z 2 ∧
      IsIrreducible sph[τ] ∧
      Nonempty (Representation.Equiv sph[τ]
        ((evenSignedSubsetEigenspace (ι := J) k hk (a*b)).toRepresentation.comp qD)) := by
  intro τ
  have hV : Module.Finite ℂ V[k] := inferInstance
  let L := L[k,hk,a,b]
  let i : IntertwiningMap τ ρ[k] := ⟨L.toSubmodule.subtype, fun _ ↦ rfl⟩
  let hρ := isSmoothFiniteRepresentation_orthogonalProductExterior (P := J) (Q := J) k k
  have hτ := isSmoothFiniteRepresentation_of_injective_intertwining hV inferInstance
    ρ[k] τ hρ i.toLinearMap Subtype.val_injective (i.isIntertwining _ _)
  let : IsSemisimpleRepresentation τ := isSemisimpleRepresentation_of_smoothFinite _ _ hτ
  let F := middleExteriorProjection k hk a b ha hb
  have hFs := middleExteriorProjection_surjective k hk a b ha hb
  obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset J))
    (by simp; omega : k ≤ Finset.univ.card)
  let A' : powersetCard J k := ⟨A, hA⟩
  let u := B[k] (A', A')
  let v := F u
  have hspan : Submodule.span ℂ (Set.range fun g : K ↦ τ g v) = ⊤ := by
    have he : Set.range (fun g : K ↦ τ g v) =
        F.toLinearMap '' Set.range (fun g : K ↦ ρ[k] g u) := by
      ext x
      constructor
      · rintro ⟨g, rfl⟩
        exact ⟨_, ⟨g, rfl⟩, F.isIntertwining _ _ g u⟩
      · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
        exact ⟨g, (F.isIntertwining _ _ g u).symm⟩
    rw [he, ← Submodule.map_span F.toLinearMap, span_exterior_diagonal_orbit,
      Submodule.map_top, LinearMap.range_eq_top.mpr hFs]
  have hfix : v ∈ Representation.invariants ((τ.comp (N).subtype).comp (M).subtype) := by
    intro g
    exact (F.isIntertwining _ _ g.val.val u).symm.trans
      (congrArg F (exterior_diagonal_fixed k A' g))
  have hi : Representation.IsIrreducible fixed[τ] := typeDMiddleHodgeFixed_irreducible k hk a b ha hb
  have hv : v ≠ 0 := by
    intro hz
    have hzero : Submodule.span ℂ (Set.range fun g : K ↦ τ g v) = ⊥ := by simp [hz]
    have htop : (⊤ : Submodule ℂ ↥L.toSubmodule) = ⊥ := hspan.symm.trans hzero
    let : IsIrreducible fixed[τ] := hi
    let : Nontrivial (Representation.invariants ((τ.comp (N).subtype).comp (M).subtype)) :=
      IsSimpleModule.nontrivial ℂ[W] (fixed[τ]).asModule
    obtain ⟨x, hx⟩ := exists_ne (0 : Representation.invariants ((τ.comp (N).subtype).comp (M).subtype))
    apply hx
    apply Subtype.ext
    have hm : x.val ∈ (⊤ : Submodule ℂ ↥L.toSubmodule) := Submodule.mem_top
    rwa [htop, Submodule.mem_bot] at hm
  exact ⟨hτ, irreducible_of_cyclic_invariant τ (N).subtype M v hv hfix hspan hi,
    (hasRepresentationLevelAtMost_orthogonalProductExterior k k Z hZ).of_injective_intertwining
      i Subtype.val_injective,
    typeDMiddleHodgeSpherical_irreducible k hk a b ha hb,
    ⟨typeDMiddleHodgeSphericalEquiv k hk a b ha hb⟩⟩

/-- The signs in the two compact factors multiply. The common Hodge phase
is fixed by the orientation convention for the positive highest-weight line. -/
theorem typeD_middle_exterior_petite_signs (k : ℕ) (hk : 2*k = Fintype.card J)
    (a : ℂ) (ha : a*a = (-1 : ℂ)^k) (ε₁ ε₂ : ℂ)
    (h₁ : ε₁ = 1 ∨ ε₁ = -1) (h₂ : ε₂ = 1 ∨ ε₂ = -1)
    {η : Type*} (Z : η → GroupLieAlgebra Iₖ K)
    (hZ : IsStandardOrthogonalGeneratorFamily (U := U) (V := U) Z) :
    let τ := τ[k,hk,ε₁*a,ε₂*a]
    ∃ hτ : IsSmoothFiniteRepresentation (I := Iₖ) inferInstance τ,
      Representation.IsIrreducible τ ∧
      HasRepresentationLevelAtMost inferInstance τ hτ Z 2 ∧
      IsIrreducible sph[τ] ∧
      Nonempty (Representation.Equiv sph[τ]
        ((evenSignedSubsetEigenspace (ι := J) k hk ((-1 : ℂ)^k * (ε₁*ε₂))).toRepresentation.comp qD)) := by
  have hs (ε : ℂ) (hε : ε = 1 ∨ ε = -1) : (ε*a)*(ε*a) = (-1 : ℂ)^k := by
    rcases hε with rfl | rfl <;> simpa using ha
  have h : (ε₁*a)*(ε₂*a) = (-1 : ℂ)^k * (ε₁*ε₂) := by
    rw [mul_mul_mul_comm, ha, mul_comm]
  intro τ
  obtain ⟨hτ, hi, hl, hm, he⟩ := typeD_middle_exterior_petite k hk (ε₁*a) (ε₂*a)
    (hs ε₁ h₁) (hs ε₂ h₂) Z hZ
  refine ⟨hτ, hi, hl, hm, ?_⟩
  rw [← h]
  exact he


/-- The Hodge eigenspace in the middle exterior power of one compact factor. -/
def compactMiddleExteriorEigenspace (k : ℕ) (hk : 2*k = Fintype.card J) (a : ℂ) :
    Subrepresentation P[k] where
  toSubmodule := Module.End.eigenspace H[k] a
  apply_mem_toSubmodule g x hx := by
    apply Module.End.mem_eigenspace_iff.mpr
    rw [orthogonalHodgeOperator_intertwines (by omega : k+k = Fintype.card J),
      Module.End.mem_eigenspace_iff.mp hx, map_smul]

local notation "C[" k "," h "," a "]" => compactMiddleExteriorEigenspace (J := J) k h a
local notation "X[" k "," h "," a "]" => ↥(C[k,h,a]).toSubmodule

set_option backward.isDefEq.respectTransparency false in
/-- The projection onto one middle Hodge eigenspace intertwines the
compact orthogonal action. -/
def compactMiddleExteriorProjection (k : ℕ) (h : 2 * k = Fintype.card J)
    (a : ℂ) (ha : a * a = (-1 : ℂ)^k) :
    IntertwiningMap P[k] (C[k,h,a]).toRepresentation := by
  have hk : k + k = Fintype.card J := by omega
  let subspace := C[k,h,a]
  let projector := exteriorHodgeProjection (J := J) k a
  refine ⟨projector.codRestrict subspace.toSubmodule (fun x ↦
    Module.End.mem_eigenspace_iff.mpr (exteriorHodgeProjection_mem k hk a ha x)), ?_⟩
  intro g
  apply LinearMap.ext
  intro x
  exact Subtype.ext (hodgeProjection_compact_intertwines k hk a g x)

set_option backward.isDefEq.respectTransparency false in
/-- The projection restricts to the identity on the middle Hodge
eigenspace and hence is surjective. -/
theorem compactMiddleExteriorProjection_surjective (k : ℕ) (h : 2 * k = Fintype.card J)
    (a : ℂ) (ha : a * a = (-1 : ℂ)^k) :
    Function.Surjective (compactMiddleExteriorProjection k h a ha) := by
  have ha₀ : a ≠ 0 := fun hz ↦ (pow_ne_zero k (show (-1 : ℂ) ≠ 0 by norm_num))
    (by simpa [hz] using ha.symm)
  intro x
  refine ⟨x.val, Subtype.ext ?_⟩
  change exteriorHodgeProjection k a x.val = x.val
  have hx := Module.End.mem_eigenspace_iff.mp x.property
  simp only [exteriorHodgeProjection, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply]
  rw [hx, smul_smul, inv_mul_cancel₀ ha₀, one_smul, ← two_smul ℂ,
    smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]

local instance typeDExteriorHodgeAddGroup (k : ℕ) (h : 2*k = Fintype.card J) (a : ℂ) :
    AddCommGroup X[k,h,a] := Submodule.addCommGroup _
local instance typeDExteriorHodgeTensorAddGroup (k : ℕ) (h : 2*k = Fintype.card J) (a b : ℂ) :
    AddCommGroup (X[k,h,a] ⊗[ℂ] X[k,h,b]) := Module.addCommMonoidToAddCommGroup ℂ

/-- The tensor product of the two compact middle exterior constituents is
the corresponding joint Hodge eigenspace in the exterior tensor product. -/
def typeDCompactMiddleExteriorEquiv (k : ℕ) (h : 2*k = Fintype.card J)
    (a b : ℂ) (ha : a*a = (-1 : ℂ)^k) (hb : b*b = (-1 : ℂ)^k) :
    Representation.Equiv
      (Representation.tprod ((C[k,h,a]).toRepresentation.comp (MonoidHom.fst O O))
        ((C[k,h,b]).toRepresentation.comp (MonoidHom.snd O O))) τ[k,h,a,b] := by
  let A := C[k,h,a]
  let B := C[k,h,b]
  let i : IntertwiningMap A.toRepresentation P[k] := ⟨A.toSubmodule.subtype, fun _ ↦ rfl⟩
  let j : IntertwiningMap B.toRepresentation P[k] := ⟨B.toSubmodule.subtype, fun _ ↦ rfl⟩
  let p := MonoidHom.fst O O
  let q := MonoidHom.snd O O
  let T := Representation.tprod (A.toRepresentation.comp p) (B.toRepresentation.comp q)
  let E : IntertwiningMap T ρ[k] := tensorIntertwiningMapComp p q i j
  let L := L[k,h,a,b]
  have hmem (x : X[k,h,a] ⊗[ℂ] X[k,h,b]) : E x ∈ L.toSubmodule := by
    induction x using TensorProduct.induction_on with
    | zero => simpa only [map_zero] using L.toSubmodule.zero_mem
    | add x y hx hy => exact map_add E x y ▸ L.toSubmodule.add_mem hx hy
    | tmul x y =>
      have hx : H[k] x.val = a • x.val := Module.End.mem_eigenspace_iff.mp x.property
      have hy : H[k] y.val = b • y.val := Module.End.mem_eigenspace_iff.mp y.property
      have he : E (x ⊗ₜ[ℂ] y) = x.val ⊗ₜ[ℂ] y.val :=
        tensorIntertwiningMapComp_tmul p q i j x y
      rw [he]
      refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, Module.End.mem_eigenspace_iff.mpr ?_⟩
      · change H[k] x.val ⊗ₜ[ℂ] y.val = a • (x.val ⊗ₜ[ℂ] y.val)
        rw [hx, ← TensorProduct.smul_tmul']
      · change x.val ⊗ₜ[ℂ] H[k] y.val = b • (x.val ⊗ₜ[ℂ] y.val)
        rw [hy, TensorProduct.tmul_smul]
  let e : IntertwiningMap T L.toRepresentation :=
    ⟨E.toLinearMap.codRestrict L.toSubmodule hmem, fun g ↦
      LinearMap.ext (fun x ↦ Subtype.ext (E.isIntertwining _ _ g x))⟩
  have hei : Function.Injective E :=
    tensorIntertwiningMapComp_injective p q i j Subtype.val_injective Subtype.val_injective
  refine e.ofBijective ⟨fun x y hxy ↦ hei (congrArg Subtype.val hxy), ?_⟩
  intro x
  obtain ⟨z, hz⟩ := middleExteriorProjection_surjective k h a b ha hb x
  have hk : k+k = Fintype.card J := by omega
  let P := exteriorHodgeProjection (J := J) k a
  let Q := exteriorHodgeProjection (J := J) k b
  let pa := P.codRestrict A.toSubmodule (fun v ↦
    Module.End.mem_eigenspace_iff.mpr (exteriorHodgeProjection_mem k hk a ha v))
  let pb := Q.codRestrict B.toSubmodule (fun v ↦
    Module.End.mem_eigenspace_iff.mpr (exteriorHodgeProjection_mem k hk b hb v))
  refine ⟨TensorProduct.map pa pb z, Subtype.ext ?_⟩
  have hcomp : E.toLinearMap.comp (TensorProduct.map pa pb) = TensorProduct.map P Q := by
    apply TensorProduct.ext'
    intro u v
    rw [LinearMap.comp_apply, TensorProduct.map_tmul]
    exact tensorIntertwiningMapComp_tmul p q i j (pa u) (pb v)
  change (E.toLinearMap.comp (TensorProduct.map pa pb)) z = x.val
  rw [hcomp]
  exact congrArg Subtype.val hz


end Orthogonal

end Langlands.RealCoveringGroups
