import LanglandsLean.AlgebraicGeometry.Comodule
import LanglandsLean.AlgebraicGroups.ReductiveGroups.GeometricSubgroups
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.Order.Bounds.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Unipotent algebraic groups and the unipotent radical

Following Milne, Sections 6.45--6.46 and Chapter 14(b), an affine algebraic
group is unipotent when every nonzero finite-dimensional rational
representation has a nonzero fixed vector. In the equivalent comodule
description written explicitly in Chapter 14(b), fixedness is the equation
`ρ(v) = v ⊗ 1`.

The comodules below use the actual global sections of the given group
scheme. The local affine instance follows from the existing affine
structure morphism. The Hopf structure, together with its inherited
algebra and coalgebra, is Mathlib's canonical construction in
`AlgebraicGeometry/Group/Affine.lean`. This construction
transports the given group object along `G.isoSpec.asOver`, pulls it back
through the fully faithful `algSpec`, and applies the categorical
Hopf-algebra equivalence. No coordinate algebra or coalgebra is supplied
as an independent argument.

The subgroup predicate retains actual closedness, smoothness, geometric
connectedness, and the original subgroup group law. The radical condition
is greatestness among those unipotent subgroup schemes that are normal
on every test scheme. It asserts no existence or base-change theorem.

## Knowledge base

The home node is `reductive_groups.unipotent_radical_definition`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme
open Langlands.AlgebraicGeometry
open Opposite
open scoped TensorProduct

universe u

namespace Langlands.ReductiveGroups

section Contraction

open TensorProduct LinearMap Langlands.AlgebraicGeometry.Comodule

variable {k : Type u} {A : Type*} [Field k] [Semiring A] [Bialgebra k A]
  {V : Type u} [AddCommGroup V] [Module k V]

private theorem contraction_quotientFixedLine (ρ : Comodule k A V) (l : A →ₗ[k] k)
    (v : V) (hv : ρ.coaction v = v ⊗ₜ[k] (1 : A)) :
    (quotientFixedLine ρ v hv).contraction l ∘ₗ (k ∙ v).mkQ =
      (k ∙ v).mkQ ∘ₗ ρ.contraction l := by
  let W := k ∙ v
  let Q := V ⧸ W
  let q := W.mkQ
  have hmap : (TensorProduct.rid k Q).toLinearMap ∘ₗ
      LinearMap.lTensor Q l ∘ₗ LinearMap.rTensor A q =
      q ∘ₗ (TensorProduct.rid k V).toLinearMap ∘ₗ LinearMap.lTensor V l := by
    ext x a
    simp
  apply LinearMap.ext
  intro x
  have h := LinearMap.congr_fun (quotientFixedLine_coaction_mkQ ρ v hv) x
  change (quotientFixedLine ρ v hv).coaction (q x) =
    LinearMap.rTensor A q (ρ.coaction x) at h
  change TensorProduct.rid k Q
    (LinearMap.lTensor Q l ((quotientFixedLine ρ v hv).coaction (q x))) =
      q (TensorProduct.rid k V (LinearMap.lTensor V l (ρ.coaction x)))
  rw [h]
  exact LinearMap.congr_fun hmap (ρ.coaction x)

private theorem isNilpotent_contraction_of_fixedVectors
    (hfixed : ∀ (W : FGModuleCat.{u} k) (ρ : Comodule k A W),
      Nontrivial W → ∃ w : W, w ≠ 0 ∧ ρ.coaction w = w ⊗ₜ[k] (1 : A))
    (l : A →ₗ[k] k) (hl : l 1 = 0) [FiniteDimensional k V]
    (ρ : Comodule k A V) : IsNilpotent (ρ.contraction l) := by
  suffices ∀ n (M : Type u) [AddCommGroup M] [Module k M] [FiniteDimensional k M],
      Module.finrank k M = n → ∀ τ : Comodule k A M, IsNilpotent (τ.contraction l) by
    exact this (Module.finrank k V) V rfl ρ
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M _ _ _ hm τ
    by_cases hM : Nontrivial M
    · obtain ⟨v, hv, hτ⟩ := hfixed (FGModuleCat.of k M) τ hM
      let W := k ∙ v
      let Q := M ⧸ W
      let q := W.mkQ
      let σ := quotientFixedLine τ v hτ
      let T := τ.contraction l
      let T' := σ.contraction l
      have hdim : Module.finrank k Q < n := by
        have hd := W.finrank_quotient_add_finrank
        rw [hm, show Module.finrank k W = 1 from finrank_span_singleton hv] at hd
        change Module.finrank k Q + 1 = n at hd
        omega
      obtain ⟨d, hd⟩ := ih (Module.finrank k Q) hdim Q rfl σ
      have hq : T' ∘ₗ q = q ∘ₗ T := contraction_quotientFixedLine τ l v hτ
      have hpow (j : ℕ) (x : M) : q ((T ^ j) x) = (T' ^ j) (q x) := by
        induction j with
        | zero => simp
        | succ j ih =>
          simp only [pow_succ', Module.End.mul_apply]
          rw [← ih]
          exact (LinearMap.congr_fun hq ((T ^ j) x)).symm
      have hz : W ≤ LinearMap.ker T := by
        rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
        change TensorProduct.rid k M (LinearMap.lTensor M l (τ.coaction v)) = 0
        rw [hτ]
        simp [hl]
      refine ⟨d + 1, LinearMap.ext fun x ↦ ?_⟩
      change (T ^ (d + 1)) x = 0
      rw [pow_succ', Module.End.mul_apply]
      apply hz
      have hx := hpow d x
      change q ((T ^ d) x) = (σ.contraction l ^ d) (q x) at hx
      rw [hd, LinearMap.zero_apply] at hx
      exact (Submodule.Quotient.mk_eq_zero W).mp hx
    · let : Subsingleton M := not_nontrivial_iff_subsingleton.mp hM
      exact ⟨1, LinearMap.ext fun x ↦ Subsingleton.elim _ _⟩

end Contraction

variable (k : Type u) [Field k]

/-- An affine algebraic group is unipotent when every nonzero
finite-dimensional comodule over its actual coordinate Hopf algebra
contains a nonzero fixed vector.

Blueprint: reductive_groups.unipotent_radical_definition
-/
def IsUnipotentAlgebraicGroup (G : Scheme.{u}) [G.Over (Spec (CommRingCat.of k))]
    [IsAlgebraicGroup G (Spec (CommRingCat.of k))] : Prop := by
  let : IsAffine G := isAffine_of_isAffineHom (G ↘ Spec (.of k))
  letI : HopfAlgebra k Γ(G, ⊤) :=
    AlgebraicGeometry.instHopfAlgebraCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopOfGrpObjOverSchemeSpecAsOverOfIsAffine
      (R := CommRingCat.of k) (G := G)
  exact ∀ (V : FGModuleCat.{u} k) (ρ : Comodule k Γ(G, ⊤) V),
    Nontrivial V → ∃ v : V, v ≠ 0 ∧ ρ.coaction v = v ⊗ₜ[k] (1 : Γ(G, ⊤))

/-- A functional vanishing at one in the coordinate Hopf algebra of a
unipotent group acts nilpotently by contraction on each finite-dimensional
comodule.

Blueprint: reductive_groups.unipotent_radical_definition
-/
theorem IsUnipotentAlgebraicGroup.isNilpotent_contraction
    {G : Scheme.{u}} [G.Over (Spec (CommRingCat.of k))]
    [IsAlgebraicGroup G (Spec (CommRingCat.of k))]
    (h : IsUnipotentAlgebraicGroup k G) :
    let : IsAffine G := isAffine_of_isAffineHom (G ↘ Spec (.of k))
    letI : HopfAlgebra k Γ(G, ⊤) :=
      AlgebraicGeometry.instHopfAlgebraCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopOfGrpObjOverSchemeSpecAsOverOfIsAffine
        (R := CommRingCat.of k) (G := G)
    ∀ (V : FGModuleCat.{u} k) (ρ : Comodule k Γ(G, ⊤) V)
      (l : Γ(G, ⊤) →ₗ[k] k), l 1 = 0 → IsNilpotent (ρ.contraction l) := by
  let : IsAffine G := isAffine_of_isAffineHom (G ↘ Spec (.of k))
  let : HopfAlgebra k Γ(G, ⊤) :=
    AlgebraicGeometry.instHopfAlgebraCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopOfGrpObjOverSchemeSpecAsOverOfIsAffine
      (R := CommRingCat.of k) (G := G)
  dsimp only
  intro V ρ l hl
  exact isNilpotent_contraction_of_fixedVectors h l hl ρ

set_option backward.isDefEq.respectTransparency false in
attribute [local simp] MonObj.ofIso_one MonObj.ofIso_mul in
private def isoOfFullyFaithfulTransport {C D : Type*} [Category C] [Category D]
    [CartesianMonoidalCategory C] [CartesianMonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] (FF : F.FullyFaithful) (X : C) (H : Grp D) (e : F.obj X ≅ H.X) :
    letI : GrpObj (F.obj X) := .ofIso e.symm
    letI : GrpObj X := FF.grpObj X
    F.mapGrp.obj (Grp.mk X) ≅ H := by
  let : GrpObj (F.obj X) := .ofIso e.symm
  let : GrpObj X := FF.grpObj X
  exact Grp.mkIso e (by simp) (by simp)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- The spectrum of the canonical coordinate Hopf algebra of an affine group
scheme is isomorphic to the original group scheme.

Blueprint: reductive_groups.unipotent_radical_definition
-/
def canonicalCoordinateHopfSpecIso (R : CommRingCat.{u}) (G : Scheme.{u})
    [G.Over (Spec R)] [GrpObj (G.asOver (Spec R))]
    [IsAffine G] :
    let H := op (CommHopfAlgCat.of R Γ(G, ⊤))
    (_root_.AlgebraicGeometry.hopfSpec R).obj H ≅ Grp.mk (G.asOver (Spec R)) := by
  let F := _root_.AlgebraicGeometry.algSpec R
  let : F.Monoidal := inferInstanceAs ((_root_.AlgebraicGeometry.algSpec R).Monoidal)
  let FF : F.FullyFaithful := _root_.AlgebraicGeometry.algSpec.fullyFaithful
  let C : (CommAlgCat R)ᵒᵖ := op (CommAlgCat.of R Γ(G, ⊤))
  let e : F.obj C ≅ G.asOver (Spec R) := (G.isoSpec.asOver (Spec R)).symm
  let : GrpObj (F.obj C) := .ofIso e.symm
  let : GrpObj C := FF.grpObj C
  change F.mapGrp.obj (Grp.mk C) ≅ Grp.mk (G.asOver (Spec R))
  exact isoOfFullyFaithfulTransport F FF C (Grp.mk (G.asOver (Spec R))) e

set_option backward.isDefEq.respectTransparency false in
/-- A fixed-vector theorem for every Hopf algebra realizing a given affine
algebraic group applies to the canonical Hopf algebra of its global sections.

Blueprint: reductive_groups.unipotent_radical_definition
-/
theorem isUnipotentAlgebraicGroup_of_hopfSpec_fixedVectors (G : Scheme.{u})
    [G.Over (Spec (CommRingCat.of k))] [IsAlgebraicGroup G (Spec (CommRingCat.of k))]
    (h : ∀ (H : (CommHopfAlgCat.{u} k)ᵒᵖ)
      (_ : (_root_.AlgebraicGeometry.hopfSpec (CommRingCat.of k)).obj H ≅
        Grp.mk (G.asOver (Spec (CommRingCat.of k))))
      (V : FGModuleCat.{u} k) (ρ : Comodule k H.unop V),
      Nontrivial V → ∃ v : V, v ≠ 0 ∧ ρ.coaction v = v ⊗ₜ[k] (1 : H.unop)) :
    IsUnipotentAlgebraicGroup k G := by
  let : IsAffine G := isAffine_of_isAffineHom (G ↘ Spec (.of k))
  let : HopfAlgebra k Γ(G, ⊤) :=
    _root_.AlgebraicGeometry.instHopfAlgebraCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopOfGrpObjOverSchemeSpecAsOverOfIsAffine
      (R := CommRingCat.of k) (G := G)
  let H := op (CommHopfAlgCat.of k Γ(G, ⊤))
  exact h H (canonicalCoordinateHopfSpecIso (CommRingCat.of k) G)

/-- A smooth geometrically connected closed algebraic subgroup is
unipotent if its actual coordinate-Hopf comodules satisfy the
fixed-vector condition. The algebraic-group instance is constructed
from the given subobject's original group law.

Blueprint: reductive_groups.unipotent_radical_definition
-/
def IsSmoothConnectedUnipotentSubgroup
    (A : Grp (Over (Spec (CommRingCat.of.{u} k) : Scheme.{u})))
    (P : Subobject A) : Prop :=
  ∃ hP : IsSmoothConnectedAlgebraicSubgroup A P,
    letI := hP.2.toIsAlgebraicGroup
    IsUnipotentAlgebraicGroup k (P : Grp (Over (Spec (.of k)))).X.left

/-- The unipotent-radical condition says that the given subobject is the
greatest smooth geometrically connected closed normal unipotent subgroup.
Normality concerns every test-scheme point group of the given ambient
group, not an ambient group containing it.

Blueprint: reductive_groups.unipotent_radical_definition
-/
def IsUnipotentRadical (A : Grp (Over (Spec (CommRingCat.of.{u} k))))
    (U : Subobject A) : Prop :=
  IsGreatest {P : Subobject A |
    IsSmoothConnectedUnipotentSubgroup k A P ∧ IsNormalSubgroupScheme A P} U

/-- A subgroup satisfying the radical condition has the stated
smoothness, geometric connectedness, closedness, and unipotence.

Blueprint: reductive_groups.unipotent_radical_definition
-/
theorem IsUnipotentRadical.isSmoothConnectedUnipotentSubgroup
    {A : Grp (Over (Spec (CommRingCat.of.{u} k)))} {U : Subobject A}
    (hU : IsUnipotentRadical k A U) : IsSmoothConnectedUnipotentSubgroup k A U :=
  hU.1.1

/-- A subgroup satisfying the radical condition is normal on every
test-scheme point group of the specified ambient group.

Blueprint: reductive_groups.unipotent_radical_definition
-/
theorem IsUnipotentRadical.isNormal
    {A : Grp (Over (Spec (CommRingCat.of.{u} k)))} {U : Subobject A}
    (hU : IsUnipotentRadical k A U) : IsNormalSubgroupScheme A U :=
  hU.1.2

/-- Every smooth geometrically connected closed normal unipotent
subgroup is contained in a subgroup satisfying the radical condition.

Blueprint: reductive_groups.unipotent_radical_definition
-/
theorem IsUnipotentRadical.le_of_candidate
    {A : Grp (Over (Spec (CommRingCat.of.{u} k)))} {U P : Subobject A}
    (hU : IsUnipotentRadical k A U)
    (hP : IsSmoothConnectedUnipotentSubgroup k A P)
    (hPnormal : IsNormalSubgroupScheme A P) : P ≤ U :=
  hU.2 ⟨hP, hPnormal⟩

/-- The subgroup satisfying the unipotent-radical condition is unique.

Blueprint: reductive_groups.unipotent_radical_definition
-/
theorem IsUnipotentRadical.unique
    {A : Grp (Over (Spec (CommRingCat.of.{u} k)))} {U V : Subobject A}
    (hU : IsUnipotentRadical k A U) (hV : IsUnipotentRadical k A V) : U = V :=
  le_antisymm (hV.2 hU.1) (hU.2 hV.1)

end Langlands.ReductiveGroups
