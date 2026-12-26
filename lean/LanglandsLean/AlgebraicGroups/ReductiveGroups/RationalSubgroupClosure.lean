import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SchemePoints
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Separation.Basic
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Group.Smooth

/-! # The Zariski closure of a subgroup of rational points -/

noncomputable section

open TensorProduct WithConv

namespace Langlands.ReductiveGroups

section Tensor

variable {k A B : Type*} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-- Evaluation of the left tensor factor at a rational point. -/
def evalLeft (f : A →ₐ[k] k) : A ⊗[k] B →ₐ[k] B :=
  (Algebra.TensorProduct.lid k B).toAlgHom.comp
    (Algebra.TensorProduct.map f (AlgHom.id k B))

/-- A separating family of rational points remains separating after extension of scalars. -/
theorem tensor_eq_zero_of_separating_evaluations
    {ι : Type*} (f : ι → A →ₐ[k] k)
    (hf : ∀ a, (∀ i, f i a = 0) → a = 0) (x : A ⊗[k] B)
    (hx : ∀ i, evalLeft (f i) x = 0) : x = 0 := by
  classical
  let b := Module.Free.chooseBasis k B
  let e := TensorProduct.equivFinsuppOfBasisRight (M := A) b
  apply e.injective
  ext j
  simp only [map_zero, Finsupp.zero_apply]
  apply hf
  intro i
  have h (y : A ⊗[k] B) : f i (e y j) = b.repr (evalLeft (f i) y) j := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a c => simp [e, evalLeft, mul_comm]
    | add y z hy hz => simpa using congrArg₂ (· + ·) hy hz
  rw [h, hx, map_zero, Finsupp.zero_apply]

end Tensor

variable {k A : Type*} [Field k] [CommRing A] [HopfAlgebra k A]

/-- The ideal of functions vanishing on the given subgroup of rational points. -/
def rationalSubgroupVanishingIdeal (S : Subgroup (WithConv (A →ₐ[k] k))) : Ideal A :=
  ⨅ p : S, RingHom.ker p.1.ofConv.toRingHom

@[simp] theorem mem_rationalSubgroupVanishingIdeal (S : Subgroup (WithConv (A →ₐ[k] k))) (a : A) :
    a ∈ rationalSubgroupVanishingIdeal S ↔ ∀ p : S, p.1.ofConv a = 0 := by
  simp [rationalSubgroupVanishingIdeal, RingHom.mem_ker]

/-- Rational points of the given subgroup induce evaluations on the quotient
by its vanishing Hopf ideal.

Blueprint: reductive_groups.rational_subgroup_closure
-/
def rationalSubgroupClosureEvaluation (S : Subgroup (WithConv (A →ₐ[k] k))) (p : S) :
    A ⧸ rationalSubgroupVanishingIdeal S →ₐ[k] k :=
  Ideal.Quotient.liftₐ _ p.1.ofConv (fun a ha ↦ (mem_rationalSubgroupVanishingIdeal S a).mp ha p)

@[simp] theorem rationalSubgroupClosureEvaluation_comp (S : Subgroup (WithConv (A →ₐ[k] k))) (p : S) :
    (rationalSubgroupClosureEvaluation S p).comp (Ideal.Quotient.mkₐ k (rationalSubgroupVanishingIdeal S)) = p.1.ofConv :=
  Ideal.Quotient.liftₐ_comp ..

private theorem rationalSubgroupClosureEvaluation_separates (S : Subgroup (WithConv (A →ₐ[k] k)))
    (x : A ⧸ rationalSubgroupVanishingIdeal S) (hx : ∀ p : S, rationalSubgroupClosureEvaluation S p x = 0) : x = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (rationalSubgroupVanishingIdeal S) x
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  apply (mem_rationalSubgroupVanishingIdeal S a).mpr
  intro p
  exact (congrArg (fun f : A →ₐ[k] k ↦ f a) (rationalSubgroupClosureEvaluation_comp S p)).symm.trans (hx p)

/-- The functions vanishing on a subgroup of rational points form a Hopf ideal.

Blueprint: reductive_groups.rational_subgroup_closure
-/
def rationalSubgroupVanishingHopfIdeal (S : Subgroup (WithConv (A →ₐ[k] k))) :
    TauCeti.HopfIdeal k A := by
  let I := rationalSubgroupVanishingIdeal S
  let q := Ideal.Quotient.mkₐ k I
  refine TauCeti.HopfIdeal.ofIdeal I (fun {a} ha ↦ ?_) (fun {a} ha ↦ ?_)
    (fun {a} ha ↦ ?_)
  · have hq : RingHom.ker q = I := by
      ext x
      simp [q, Ideal.Quotient.eq_zero_iff_mem]
    have hsurj : Function.Surjective q := Ideal.Quotient.mkₐ_surjective k I
    have hker := AlgHom.ker_tensorProduct_map_eq_leftTensorIdeal_sup_rightTensorIdeal
      q q hsurj hsurj
    rw [hq] at hker
    rw [← hker]
    change Algebra.TensorProduct.map q q (Coalgebra.comul (R := k) a) = 0
    apply tensor_eq_zero_of_separating_evaluations (rationalSubgroupClosureEvaluation S)
      (rationalSubgroupClosureEvaluation_separates S)
    intro p
    apply rationalSubgroupClosureEvaluation_separates S
    intro s
    have hev (t : S) (x : A) : rationalSubgroupClosureEvaluation S t (q x) = t.1.ofConv x :=
      congrArg (fun f : A →ₐ[k] k ↦ f x) (rationalSubgroupClosureEvaluation_comp S t)
    have hmap :
        (rationalSubgroupClosureEvaluation S s).comp ((evalLeft (rationalSubgroupClosureEvaluation S p)).comp
          (Algebra.TensorProduct.map q q)) =
        Algebra.TensorProduct.lift p.1.ofConv s.1.ofConv (fun _ _ ↦ Commute.all ..) := by
      apply Algebra.TensorProduct.ext'
      intro x y
      simp [evalLeft, hev]
    change ((rationalSubgroupClosureEvaluation S s).comp ((evalLeft (rationalSubgroupClosureEvaluation S p)).comp
      (Algebra.TensorProduct.map q q))) (Coalgebra.comul (R := k) a) = 0
    rw [hmap, ← AlgHom.convMul_apply]
    exact (mem_rationalSubgroupVanishingIdeal S a).mp ha (p * s)
  · have hc := (mem_rationalSubgroupVanishingIdeal S a).mp ha (1 : S)
    change (1 : WithConv (A →ₐ[k] k)) a = 0 at hc
    simpa only [AlgHom.convOne_apply, Algebra.algebraMap_self_apply] using hc
  · apply (mem_rationalSubgroupVanishingIdeal S _).mpr
    intro p
    rw [← WithConv.algHom_inv_apply]
    exact (mem_rationalSubgroupVanishingIdeal S a).mp ha p⁻¹

/-- After extension of scalars, the original rational points still separate
elements of the coordinate algebra of the closure.

Blueprint: reductive_groups.rational_subgroup_closure
-/
theorem rationalSubgroupClosure_tensor_eq_zero
    {B : Type*} [CommRing B] [Algebra k B]
    (S : Subgroup (WithConv (A →ₐ[k] k)))
    (x : (A ⧸ (rationalSubgroupVanishingHopfIdeal S).toIdeal) ⊗[k] B)
    (hx : ∀ p : S,
      (Algebra.TensorProduct.lid k B).toAlgHom
        (Algebra.TensorProduct.map (rationalSubgroupClosureEvaluation S p) (AlgHom.id k B) x) =
        0) : x = 0 :=
  tensor_eq_zero_of_separating_evaluations (rationalSubgroupClosureEvaluation S)
    (rationalSubgroupClosureEvaluation_separates S) x hx

/-- The coordinate algebra of the closure is reduced after every field
extension.

Blueprint: reductive_groups.rational_subgroup_closure
-/
theorem isReduced_tensor_rationalSubgroupClosure
    {K : Type*} [Field K] [Algebra k K] (S : Subgroup (WithConv (A →ₐ[k] k))) :
    IsReduced ((A ⧸ (rationalSubgroupVanishingHopfIdeal S).toIdeal) ⊗[k] K) := by
  constructor
  intro x hx
  apply rationalSubgroupClosure_tensor_eq_zero S
  intro p
  exact (hx.map (evalLeft (rationalSubgroupClosureEvaluation S p))).eq_zero

/-- The spectrum of the coordinate algebra of the closure is connected
after every field extension when the original subgroup is connected
and its evaluations are continuous.

Blueprint: reductive_groups.rational_subgroup_closure
-/
theorem connectedSpace_spectrum_tensor_rationalSubgroupClosure
    {K : Type*} [Field K] [Algebra k K] [TopologicalSpace k] [T1Space k]
    (S : Subgroup (WithConv (A →ₐ[k] k))) [TopologicalSpace S] [PreconnectedSpace S]
    (hcont : ∀ a : A, Continuous fun p : S ↦ p.1.ofConv a) :
    ConnectedSpace (PrimeSpectrum
      ((A ⧸ (rationalSubgroupVanishingHopfIdeal S).toIdeal) ⊗[k] K)) := by
  let Q := A ⧸ rationalSubgroupVanishingIdeal S
  let ev (p : S) : Q ⊗[k] K →ₐ[k] K := evalLeft (rationalSubgroupClosureEvaluation S p)
  let : Nontrivial (Q ⊗[k] K) := (ev 1).domain_nontrivial
  change ConnectedSpace (PrimeSpectrum (Q ⊗[k] K))
  suffices h : PreconnectedSpace (PrimeSpectrum (Q ⊗[k] K)) by
    let _ := h
    exact ⟨inferInstance⟩
  apply preconnectedSpace_iff_clopen.mpr
  intro V hV
  obtain ⟨x, hx, rfl⟩ := PrimeSpectrum.isClopen_iff.mp hV
  have hx' (p : S) : ev p x = 0 ∨ ev p x = 1 :=
    IsIdempotentElem.iff_eq_zero_or_one.mp (hx.map (ev p))
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero : (1 : K) ≠ 0)
  let π : Q ⊗[k] K →ₗ[k] Q := (TensorProduct.rid k Q).toLinearMap.comp (ℓ.lTensor Q)
  let g (p : S) : k := rationalSubgroupClosureEvaluation S p (π x)
  have hg (p : S) (y : Q ⊗[k] K) :
      rationalSubgroupClosureEvaluation S p (π y) = ℓ (ev p y) := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [π, ev, evalLeft, mul_comm]
    | add y z hy hz => simpa using congrArg₂ (· + ·) hy hz
  have hg' (p : S) : g p = 0 ∨ g p = 1 := by
    change rationalSubgroupClosureEvaluation S p (π x) = 0 ∨
      rationalSubgroupClosureEvaluation S p (π x) = 1
    rw [hg]
    rcases hx' p with h | h <;> simp [h, hℓ]
  have hgc : Continuous g := by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mkₐ_surjective k
      (rationalSubgroupVanishingHopfIdeal S).toIdeal (π x)
    have heq (p : S) : g p = p.1.ofConv a := by
      change rationalSubgroupClosureEvaluation S p (π x) = p.1.ofConv a
      rw [← ha]
      exact congrArg (fun f : A →ₐ[k] k ↦ f a) (rationalSubgroupClosureEvaluation_comp S p)
    rw [show g = fun p : S ↦ p.1.ofConv a from funext heq]
    exact hcont a
  have hconst : (∀ p, g p = 0) ∨ (∀ p, g p = 1) := by
    by_cases h0 : ∀ p, g p = 0
    · exact Or.inl h0
    · right
      intro p
      rcases hg' p with hp | hp
      · obtain ⟨q, hq⟩ := not_forall.mp h0
        have hq' := (hg' q).resolve_left hq
        have hpre := isPreconnected_closed_iff.mp (isPreconnected_range hgc)
          ({0} : Set k) ({1} : Set k) isClosed_singleton isClosed_singleton
          (by rintro _ ⟨r, rfl⟩; exact hg' r)
          ⟨0, ⟨p, hp⟩, rfl⟩ ⟨1, ⟨q, hq'⟩, rfl⟩
        obtain ⟨u, _, hu, hu'⟩ := hpre
        exact (zero_ne_one (hu.symm.trans hu')).elim
      · exact hp
  rcases hconst with h0 | h1
  · have he : x = 0 := by
      apply rationalSubgroupClosure_tensor_eq_zero S
      intro p
      change ev p x = 0
      rcases hx' p with hp | hp
      · exact hp
      · have hp' : g p = 1 := (hg p x).trans (by rw [hp, hℓ])
        exact (zero_ne_one ((h0 p).symm.trans hp')).elim
    left
    simp [he]
  · have he : x - 1 = 0 := by
      apply rationalSubgroupClosure_tensor_eq_zero S
      intro p
      change ev p (x - 1) = 0
      rw [map_sub, map_one, sub_eq_zero]
      rcases hx' p with hp | hp
      · have hp' : g p = 0 := (hg p x).trans (by rw [hp, map_zero])
        exact (one_ne_zero ((h1 p).symm.trans hp')).elim
      · exact hp
    right
    simp [sub_eq_zero.mp he]

section Scheme

open AlgebraicGeometry CategoryTheory

universe u

variable {F : Type u} [Field F] {H : CommHopfAlgCat.{u} F}

/-- The closed subgroup scheme defined by the functions vanishing on the
given subgroup of rational points.

Blueprint: reductive_groups.rational_subgroup_closure
-/
abbrev rationalSubgroupClosure (S : Subgroup (WithConv (H →ₐ[F] F))) :
    Grp (Over (Spec (CommRingCat.of F))) :=
  TauCeti.CommHopfAlgCat.quotientSpec H (rationalSubgroupVanishingHopfIdeal S)

/-- Each point of the original subgroup factors through the closed immersion
of its Zariski closure into the ambient group scheme.

Blueprint: reductive_groups.rational_subgroup_closure
-/
theorem rationalSubgroupClosure_factors_point
    (S : Subgroup (WithConv (H →ₐ[F] F))) (p : S) :
    ∃ q : (Spec (CommRingCat.of F)).asOver (Spec (CommRingCat.of F)) ⟶
        (rationalSubgroupClosure S).X,
      q ≫ (TauCeti.CommHopfAlgCat.quotientSpecι H
        (rationalSubgroupVanishingHopfIdeal S)).hom.hom = Spec.mapMulEquiv p.1 := by
  let I := rationalSubgroupVanishingHopfIdeal S
  let f := (CommHopfAlgCat.mkQuotient H I).hom
  let a := toConv (rationalSubgroupClosureEvaluation S p)
  have hf : BialgHom.mapDomain f a = p.1 := by
    apply WithConv.ofConv_injective
    change (rationalSubgroupClosureEvaluation S p).comp f.toAlgHom = p.1.ofConv
    have hfq : f.toAlgHom = Ideal.Quotient.mkₐ F I.toIdeal := by
      ext x
      exact CommHopfAlgCat.mkQuotient_apply H I x
    rw [hfq]
    exact rationalSubgroupClosureEvaluation_comp S p
  refine ⟨Spec.mapMulEquiv a, ?_⟩
  rw [← hf, TauCeti.CommHopfAlgCat.mapMulEquiv_mapDomain (CommAlgCat.of F F) f a]
  rfl

/-- A global regular function restricts to zero on the closure precisely
when it vanishes at every point of the given subgroup.

Blueprint: reductive_groups.rational_subgroup_closure
-/
theorem rationalSubgroupClosure_pullback_eq_zero_iff
    (S : Subgroup (WithConv (H →ₐ[F] F))) (b : Γ(Spec (CommRingCat.of H), ⊤)) :
    (TauCeti.CommHopfAlgCat.quotientSpecι H
      (rationalSubgroupVanishingHopfIdeal S)).hom.hom.left.appTop b = 0 ↔
    ∀ p : S, (Scheme.ΓSpecIso (CommRingCat.of F)).hom
      ((Spec.mapMulEquiv p.1).left.appTop b) = 0 := by
  let I := rationalSubgroupVanishingHopfIdeal S
  let Q := H ⧸ I.toIdeal
  let q := Ideal.Quotient.mkₐ F I.toIdeal
  let a := (Scheme.ΓSpecIso (CommRingCat.of H)).hom b
  have hi : (TauCeti.CommHopfAlgCat.quotientSpecι H I).hom.hom.left =
      Spec.map (CommRingCat.ofHom q.toRingHom) := by
    have hq : (CommHopfAlgCat.mkQuotient H I).hom.toAlgHom = q := by
      ext x
      exact CommHopfAlgCat.mkQuotient_apply H I x
    change Spec.map (CommRingCat.ofHom
      (CommHopfAlgCat.mkQuotient H I).hom.toAlgHom.toRingHom) = _
    rw [hq]
  have hn {D : Type u} [CommRing D] (f : H →+* D) :
      (Scheme.ΓSpecIso (CommRingCat.of D)).hom
        ((Spec.map (CommRingCat.ofHom f)).appTop b) = f a := by
    change (((Spec.map (CommRingCat.ofHom f)).appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of D)).hom) b) = f a
    rw [Scheme.ΓSpecIso_naturality]
    rfl
  rw [hi]
  have hp (p : S) : (Scheme.ΓSpecIso (CommRingCat.of F)).hom
      ((Spec.mapMulEquiv p.1).left.appTop b) = p.1.ofConv a := by
    rw [TauCeti.CommHopfAlgCat.mapMulEquiv_left, ← AlgHom.toRingHom_eq_coe]
    exact hn p.1.ofConv.toRingHom
  simp only [hp]
  rw [← mem_rationalSubgroupVanishingIdeal S a]
  constructor
  · intro hb
    have hzero := congrArg (fun x : Γ(Spec (CommRingCat.of Q), ⊤) ↦
      (Scheme.ΓSpecIso (CommRingCat.of Q)).hom x) hb
    have ha : q.toRingHom a = 0 := (hn q.toRingHom).symm.trans
      (hzero.trans (map_zero (Scheme.ΓSpecIso (CommRingCat.of Q)).hom.hom))
    exact (Ideal.Quotient.eq_zero_iff_mem).mp ha
  · intro ha
    apply (Scheme.ΓSpecIso (CommRingCat.of Q)).commRingCatIsoToRingEquiv.injective
    change (Scheme.ΓSpecIso (CommRingCat.of Q)).hom
      ((Spec.map (CommRingCat.ofHom q.toRingHom)).appTop b) =
        (Scheme.ΓSpecIso (CommRingCat.of Q)).hom 0
    rw [hn, map_zero]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr ha

/-- The Zariski closure of a subgroup of rational points is geometrically
reduced.

Blueprint: reductive_groups.rational_subgroup_closure
-/
theorem geometricallyReduced_rationalSubgroupClosure
    (S : Subgroup (WithConv (H →ₐ[F] F))) :
    GeometricallyReduced (rationalSubgroupClosure S).X.hom := by
  let I := rationalSubgroupVanishingHopfIdeal S
  let Q := H ⧸ I.toIdeal
  change GeometricallyReduced (Spec.map (CommRingCat.ofHom (algebraMap F Q)))
  constructor
  apply (geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms
    (P := fun X : Scheme ↦ AlgebraicGeometry.IsReduced X)
    (f := Spec.map (CommRingCat.ofHom (algebraMap F Q)))).mpr
  intro K _ _
  let e := pullbackSpecIso F Q K
  have hs : AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (Q ⊗[F] K))) :=
    (affine_isReduced_iff _).mpr (isReduced_tensor_rationalSubgroupClosure S)
  let _ := hs
  exact isReduced_of_isOpenImmersion e.hom

/-- The Zariski closure is geometrically connected if the subgroup of
rational points is connected and its evaluations are continuous.

Blueprint: reductive_groups.rational_subgroup_closure
-/
theorem geometricallyConnected_rationalSubgroupClosure
    [TopologicalSpace F] [T1Space F] (S : Subgroup (WithConv (H →ₐ[F] F)))
    [TopologicalSpace S] [PreconnectedSpace S]
    (hcont : ∀ a : H, Continuous fun p : S ↦ p.1.ofConv a) :
    GeometricallyConnected (rationalSubgroupClosure S).X.hom := by
  let I := rationalSubgroupVanishingHopfIdeal S
  let Q := H ⧸ I.toIdeal
  change GeometricallyConnected (Spec.map (CommRingCat.ofHom (algebraMap F Q)))
  constructor
  apply (geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms
    (P := fun X : Scheme ↦ ConnectedSpace X)
    (f := Spec.map (CommRingCat.ofHom (algebraMap F Q)))).mpr
  intro K _ _
  let : ConnectedSpace (PrimeSpectrum (Q ⊗[F] K)) :=
    connectedSpace_spectrum_tensor_rationalSubgroupClosure S hcont
  exact (Scheme.homeoOfIso (pullbackSpecIso F Q K)).connectedSpace_iff.mpr
    (inferInstanceAs (ConnectedSpace (PrimeSpectrum (Q ⊗[F] K))))

/-- The Zariski closure of a subgroup of rational points of an affine
algebraic group is smooth.

Blueprint: reductive_groups.rational_subgroup_closure
-/
theorem smooth_rationalSubgroupClosure [Algebra.FiniteType F H]
    (S : Subgroup (WithConv (H →ₐ[F] F))) :
    Smooth (rationalSubgroupClosure S).X.hom := by
  let G := rationalSubgroupClosure S
  let : GeometricallyReduced G.X.hom := geometricallyReduced_rationalSubgroupClosure S
  let : LocallyOfFiniteType G.X.hom := inferInstanceAs
    (LocallyOfFiniteType (TauCeti.CommHopfAlgCat.quotientSpec H
      (rationalSubgroupVanishingHopfIdeal S)).X.hom)
  let : GrpObj (Over.mk G.X.hom) := G.grp
  exact AlgebraicGeometry.smooth_of_grpObj _

end Scheme

end Langlands.ReductiveGroups
