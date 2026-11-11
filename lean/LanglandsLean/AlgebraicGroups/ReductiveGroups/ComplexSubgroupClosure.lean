import LanglandsLean.AlgebraicGroups.ReductiveGroups.GeometricSubgroups
import Mathlib.AlgebraicGeometry.Group.Smooth
import LanglandsLean.AlgebraicGeometry.AlgebraicSubgroup
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.GroupWithZero.Idempotent
import Mathlib.Topology.Connected.Clopen
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! # Zariski closures of subgroups of complex points -/

noncomputable section

namespace Langlands.AlgebraicGeometry.InducedGroup

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.MonObj

universe u v

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
variable {Q G : C} [GrpObj G]

/-- A monomorphism into a group object induces a group structure if the unit,
multiplication, and inverse factor through it. -/
@[instance_reducible] def inducedGroup (i : Q ⟶ G) [Mono i]
    (e : 𝟙_ C ⟶ Q) (m : Q ⊗ Q ⟶ Q) (v : Q ⟶ Q)
    (he : e ≫ i = η) (hm : m ≫ i = (i ⊗ₘ i) ≫ μ) (hv : v ≫ i = i ≫ ι[G]) :
    GrpObj Q where
  one := e
  mul := m
  inv := v
  one_mul := by
    apply (cancel_mono i).mp
    rw [Category.assoc, hm, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      he, Category.id_comp]
    rw [show η ⊗ₘ i = (𝟙 (𝟙_ C) ⊗ₘ i) ≫ (η ⊗ₘ 𝟙 G) by rw [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id],
      Category.assoc, tensorHom_id, MonObj.one_mul, id_tensorHom, leftUnitor_naturality]
  mul_one := by
    apply (cancel_mono i).mp
    rw [Category.assoc, hm, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      he, Category.id_comp]
    rw [show i ⊗ₘ η = (i ⊗ₘ 𝟙 (𝟙_ C)) ≫ (𝟙 G ⊗ₘ η) by rw [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id],
      Category.assoc, id_tensorHom, MonObj.mul_one, tensorHom_id, rightUnitor_naturality]
  mul_assoc := by
    apply (cancel_mono i).mp
    simp only [Category.assoc, hm, ← tensorHom_id, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.id_comp]
    rw [show (((i ⊗ₘ i) ≫ μ) ⊗ₘ i) =
          ((i ⊗ₘ i) ⊗ₘ i) ≫ (μ ⊗ₘ 𝟙 G) by rw [tensorHom_comp_tensorHom, Category.comp_id],
      show (i ⊗ₘ ((i ⊗ₘ i) ≫ μ)) =
          (i ⊗ₘ (i ⊗ₘ i)) ≫ (𝟙 G ⊗ₘ μ) by rw [tensorHom_comp_tensorHom, Category.comp_id]]
    simp only [Category.assoc, tensorHom_id, id_tensorHom, MonObj.mul_assoc,
      associator_naturality_assoc]
  left_inv := by
    apply (cancel_mono i).mp
    simp only [Category.assoc, hm, he]
    have hh : lift v (𝟙 Q) ≫ (i ⊗ₘ i) = i ≫ lift ι (𝟙 G) := by
      ext <;> simp [hv]
    rw [← Category.assoc, hh, Category.assoc, GrpObj.left_inv, comp_toUnit_assoc]
  right_inv := by
    apply (cancel_mono i).mp
    simp only [Category.assoc, hm, he]
    have hh : lift (𝟙 Q) v ≫ (i ⊗ₘ i) = i ≫ lift (𝟙 G) ι := by
      ext <;> simp [hv]
    rw [← Category.assoc, hh, Category.assoc, GrpObj.right_inv, comp_toUnit_assoc]

theorem inducedGroup_isMonHom (i : Q ⟶ G) [Mono i]
    (e : 𝟙_ C ⟶ Q) (m : Q ⊗ Q ⟶ Q) (v : Q ⟶ Q)
    (he : e ≫ i = η) (hm : m ≫ i = (i ⊗ₘ i) ≫ μ) (hv : v ≫ i = i ≫ ι[G]) :
    letI := inducedGroup i e m v he hm hv
    IsMonHom i := by
  letI := inducedGroup i e m v he hm hv
  exact ⟨he, hm⟩

end Langlands.AlgebraicGeometry.InducedGroup

open scoped TensorProduct

namespace Langlands.AlgebraicGeometry.ReducedTensor

theorem eq_zero_of_forall_algHom
    {K A : Type*} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [IsReduced A]
    (a : A) (ha : ∀ f : A →ₐ[K] K, f a = 0) : a = 0 := by
  let : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := K) (B := A)
  have hmem : a ∈ (⊥ : Ideal A).radical := by
    rw [Ideal.radical_eq_jacobson, Ideal.jacobson]
    apply Ideal.mem_sInf.mpr
    rintro J ⟨_, hJ⟩
    let : J.IsMaximal := hJ
    let : Field (A ⧸ J) := Ideal.Quotient.field J
    have : Module.Finite K (A ⧸ J) := finite_of_finite_type_of_isJacobsonRing K (A ⧸ J)
    let f : (A ⧸ J) →ₐ[K] K := IsAlgClosed.lift
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    apply f.injective
    simpa using ha (f.comp (Ideal.Quotient.mkₐ K J))
  simpa only [Ideal.radical_bot_of_isReduced, Ideal.mem_bot] using hmem

theorem tensorProduct_isReduced
    {K A B : Type*} [Field K] [IsAlgClosed K]
    [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    [Algebra.FiniteType K A] [IsReduced A] [IsReduced B] :
    IsReduced (A ⊗[K] B) := by
  classical
  let b := Module.Free.chooseBasis K B
  let e := TensorProduct.equivFinsuppOfBasisRight (M := A) b
  constructor
  intro x hx
  apply e.injective
  ext i
  simp only [map_zero, Finsupp.zero_apply]
  apply eq_zero_of_forall_algHom (K := K)
  intro f
  let g : A ⊗[K] B →ₐ[K] B := (Algebra.TensorProduct.lid K B).toAlgHom.comp
    (Algebra.TensorProduct.map f (AlgHom.id K B))
  have hg : g x = 0 := (hx.map g).eq_zero
  have hc (y : A ⊗[K] B) : f (e y i) = b.repr (g y) i := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a c =>
      simp [e, g, mul_comm]
    | add y z hy hz => simpa using congrArg₂ (· + ·) hy hz
  rw [hc, hg, map_zero, Finsupp.zero_apply]

end Langlands.AlgebraicGeometry.ReducedTensor

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem isReduced_pullback_of_isAlgClosed
    {K : Type*} [Field K] [IsAlgClosed K]
    (X Y : Over (Spec (.of K))) [IsAffine X.left] [IsAffine Y.left]
    [LocallyOfFiniteType X.hom] [AlgebraicGeometry.IsReduced X.left]
    [AlgebraicGeometry.IsReduced Y.left] :
    AlgebraicGeometry.IsReduced (pullback X.hom Y.hom) := by
  let A := Γ(X.left, ⊤)
  let B := Γ(Y.left, ⊤)
  let f : CommRingCat.of K ⟶ A := Spec.homEquiv (X.left.isoSpec.inv ≫ X.hom)
  let g : CommRingCat.of K ⟶ B := Spec.homEquiv (Y.left.isoSpec.inv ≫ Y.hom)
  have hf : Spec.map f = X.left.isoSpec.inv ≫ X.hom := Spec.homEquiv.symm_apply_apply _
  have hg : Spec.map g = Y.left.isoSpec.inv ≫ Y.hom := Spec.homEquiv.symm_apply_apply _
  letI : Algebra K A := f.hom.toAlgebra
  letI : Algebra K B := g.hom.toAlgebra
  haveI : LocallyOfFiniteType (Spec.map f) := by rw [hf]; infer_instance
  have hft : f.hom.FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp inferInstance
  letI : Algebra.FiniteType K A := hft
  letI : _root_.IsReduced (A ⊗[K] B) := Langlands.AlgebraicGeometry.ReducedTensor.tensorProduct_isReduced
  let e := pullbackSpecIso K A B
  let p := pullback.map (Spec.map f) (Spec.map g) X.hom Y.hom
    X.left.isoSpec.inv Y.left.isoSpec.inv (𝟙 _) (by simpa using hf) (by simpa using hg)
  haveI : IsIso p := by dsimp [p]; infer_instance
  haveI : AlgebraicGeometry.IsReduced (pullback (Spec.map f) (Spec.map g)) :=
    AlgebraicGeometry.isReduced_of_isOpenImmersion e.hom
  exact AlgebraicGeometry.isReduced_of_isOpenImmersion (asIso p).inv


noncomputable section
open scoped TensorProduct



namespace Langlands.AlgebraicGeometry.TensorIdempotentDescent

def eval {K A B : Type*} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] K) : A ⊗[K] B →ₐ[K] B :=
  (Algebra.TensorProduct.lid K B).toAlgHom.comp
    (Algebra.TensorProduct.map f (AlgHom.id K B))

theorem tensor_eq_zero_of_forall_eval
    {K A B : Type*} [Field K] [IsAlgClosed K]
    [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    [Algebra.FiniteType K A] [IsReduced A]
    (x : A ⊗[K] B) (hx : ∀ f : A →ₐ[K] K, eval f x = 0) : x = 0 := by
  classical
  let b := Module.Free.chooseBasis K B
  let e := TensorProduct.equivFinsuppOfBasisRight (M := A) b
  apply e.injective
  ext i
  simp only [map_zero, Finsupp.zero_apply]
  apply Langlands.AlgebraicGeometry.ReducedTensor.eq_zero_of_forall_algHom (K := K)
  intro f
  have hc (y : A ⊗[K] B) : f (e y i) = b.repr (eval f y) i := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a c => simp [e, eval, mul_comm]
    | add y z hy hz => simpa using congrArg₂ (· + ·) hy hz
  rw [hc, hx, map_zero, Finsupp.zero_apply]

theorem exists_eq_tmul_one_of_isIdempotentElem
    {K A B : Type*} [Field K] [IsAlgClosed K]
    [CommRing A] [Field B] [Algebra K A] [Algebra K B]
    [Algebra.FiniteType K A] [IsReduced A]
    (x : A ⊗[K] B) (hx : IsIdempotentElem x) :
    ∃ a : A, IsIdempotentElem a ∧ x = a ⊗ₜ[K] (1 : B) := by
  classical
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : B) ≠ 0)
  let p : A ⊗[K] B →ₗ[K] A := (TensorProduct.rid K A).toLinearMap.comp (l.lTensor A)
  have hp (f : A →ₐ[K] K) (y : A ⊗[K] B) : f (p y) = l (eval f y) := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [p, eval, mul_comm]
    | add y z hy hz => simpa using congrArg₂ (· + ·) hy hz
  have heq : x = p x ⊗ₜ[K] (1 : B) := by
    apply sub_eq_zero.mp
    apply tensor_eq_zero_of_forall_eval (K := K)
    intro f
    rw [map_sub]
    have hv : eval f x = 0 ∨ eval f x = 1 :=
      IsIdempotentElem.iff_eq_zero_or_one.mp (hx.map (eval f))
    have ht : eval f (p x ⊗ₜ[K] (1 : B)) = algebraMap K B (f (p x)) := by
      simp [eval, Algebra.smul_def]
    rw [ht, hp]
    rcases hv with h | h <;> simp [h, hl]
  refine ⟨p x, ?_, heq⟩
  change p x * p x = p x
  apply sub_eq_zero.mp
  apply Langlands.AlgebraicGeometry.ReducedTensor.eq_zero_of_forall_algHom (K := K)
  intro f
  simp only [map_sub, map_mul, hp]
  have hv : eval f x = 0 ∨ eval f x = 1 :=
    IsIdempotentElem.iff_eq_zero_or_one.mp (hx.map (eval f))
  rcases hv with h | h <;> simp [h, hl]

end Langlands.AlgebraicGeometry.TensorIdempotentDescent

namespace Langlands.AlgebraicGeometry.TensorIdempotentDescent

theorem isIdempotentElem_eq_zero_or_one_of_preconnected
    {A : Type*} [CommRing A] [PreconnectedSpace (PrimeSpectrum A)]
    (a : A) (ha : IsIdempotentElem a) : a = 0 ∨ a = 1 := by
  have h : IsClopen (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) :=
    PrimeSpectrum.isClopen_iff.mpr ⟨a, ha, rfl⟩
  rcases _root_.isClopen_iff.mp h with h | h
  · left
    apply PrimeSpectrum.basicOpen_injOn_isIdempotentElem ha .zero
    apply SetLike.coe_injective
    simpa using h
  · right
    apply PrimeSpectrum.basicOpen_injOn_isIdempotentElem ha .one
    apply SetLike.coe_injective
    simpa using h

theorem tensorProduct_spectrum_preconnected
    {K A B : Type*} [Field K] [IsAlgClosed K]
    [CommRing A] [Field B] [Algebra K A] [Algebra K B]
    [Algebra.FiniteType K A] [IsReduced A]
    [PreconnectedSpace (PrimeSpectrum A)] :
    PreconnectedSpace (PrimeSpectrum (A ⊗[K] B)) := by
  apply preconnectedSpace_iff_clopen.mpr
  intro s hs
  obtain ⟨x, hx, rfl⟩ := PrimeSpectrum.isClopen_iff.mp hs
  obtain ⟨a, ha, rfl⟩ := exists_eq_tmul_one_of_isIdempotentElem x hx
  rcases isIdempotentElem_eq_zero_or_one_of_preconnected a ha with h | h
  · left
    simp [h]
  · right
    simp [h, ← Algebra.TensorProduct.one_def]

theorem tensorProduct_spectrum_connected
    {K A B : Type*} [Field K] [IsAlgClosed K]
    [CommRing A] [Field B] [Algebra K A] [Algebra K B]
    [Algebra.FiniteType K A] [IsReduced A]
    [ConnectedSpace (PrimeSpectrum A)] :
    ConnectedSpace (PrimeSpectrum (A ⊗[K] B)) := by
  let : Nontrivial A := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  let : PreconnectedSpace (PrimeSpectrum (A ⊗[K] B)) := tensorProduct_spectrum_preconnected
  exact ⟨inferInstance⟩

end Langlands.AlgebraicGeometry.TensorIdempotentDescent

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem geometricallyConnected_of_isAlgClosed_affine
    {K : Type*} [Field K] [IsAlgClosed K]
    (X : Over (Spec (.of K))) [IsAffine X.left]
    [LocallyOfFiniteType X.hom] [AlgebraicGeometry.IsReduced X.left]
    [ConnectedSpace X.left] : GeometricallyConnected X.hom := by
  let A := Γ(X.left, ⊤)
  let f : CommRingCat.of K ⟶ A := Spec.homEquiv (X.left.isoSpec.inv ≫ X.hom)
  have hf : Spec.map f = X.left.isoSpec.inv ≫ X.hom := Spec.homEquiv.symm_apply_apply _
  letI : Algebra K A := f.hom.toAlgebra
  have : LocallyOfFiniteType (Spec.map f) := by rw [hf]; infer_instance
  have hft : f.hom.FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp inferInstance
  have : Algebra.FiniteType K A := hft
  have : ConnectedSpace (PrimeSpectrum A) :=
    (Scheme.homeoOfIso X.left.isoSpec).connectedSpace_iff.mp inferInstance
  constructor
  apply (geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms
    (P := fun Y : Scheme => ConnectedSpace Y) (f := X.hom)).mpr
  intro B _ _
  have : ConnectedSpace (PrimeSpectrum (A ⊗[K] B)) :=
    Langlands.AlgebraicGeometry.TensorIdempotentDescent.tensorProduct_spectrum_connected
  have : ConnectedSpace (Spec (.of (A ⊗[K] B))) :=
    inferInstanceAs (ConnectedSpace (PrimeSpectrum (A ⊗[K] B)))
  let e := pullbackSpecIso K A B
  let g := Spec.map (CommRingCat.ofHom (algebraMap K B))
  let p := pullback.map (Spec.map f) g X.hom g
    X.left.isoSpec.inv (𝟙 _) (𝟙 _) (by simpa using hf) (by simp)
  have : IsIso p := by dsimp [p]; infer_instance
  have : ConnectedSpace ↥(pullback (Spec.map f) g) :=
    (Scheme.homeoOfIso e).connectedSpace_iff.mpr inferInstance
  exact (Scheme.homeoOfIso (asIso p)).connectedSpace_iff.mp inferInstance





/-! Factorization through the reduced closed subscheme of a closed set. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Scheme
open Scheme.IdealSheafData

namespace Langlands.AlgebraicGeometry.ReducedClosedSubscheme

universe u

variable {X Y : Scheme.{u}}

theorem vanishingIdeal_le_ker_of_range_subset [IsReduced X]
    (f : X ⟶ Y) (Z : TopologicalSpace.Closeds Y)
    (h : Set.range f ⊆ Z) : vanishingIdeal Z ≤ f.ker := by
  have hclosure : TopologicalSpace.Closeds.closure (f '' (⊤ : TopologicalSpace.Closeds X)) ≤ Z := by
    apply TopologicalSpace.Closeds.closure_le.mpr
    simpa only [TopologicalSpace.Closeds.coe_top, Set.image_univ] using h
  have hmap : (vanishingIdeal (⊤ : TopologicalSpace.Closeds X)).map f = f.ker := by
    rw [vanishingIdeal_top, Scheme.nilradical_eq_bot, map_bot]
  rw [← hmap, map_vanishingIdeal]
  exact vanishingIdeal_antimono hclosure

theorem existsUnique_factor_vanishingIdeal [IsReduced X]
    (f : X ⟶ Y) (Z : TopologicalSpace.Closeds Y)
    (h : Set.range f ⊆ Z) :
    ∃! g : X ⟶ (vanishingIdeal Z).subscheme,
      g ≫ (vanishingIdeal Z).subschemeι = f := by
  have hker : (vanishingIdeal Z).subschemeι.ker ≤ f.ker := by
    rw [ker_subschemeι]
    exact vanishingIdeal_le_ker_of_range_subset f Z h
  refine ⟨IsClosedImmersion.lift (vanishingIdeal Z).subschemeι f hker,
    IsClosedImmersion.lift_fac _ _ _, ?_⟩
  intro g hg
  apply (cancel_mono (vanishingIdeal Z).subschemeι).mp
  rw [hg, IsClosedImmersion.lift_fac]

theorem isReduced_vanishingIdeal_subscheme (Z : TopologicalSpace.Closeds X) :
    IsReduced (vanishingIdeal Z).subscheme := by
  let I := vanishingIdeal Z
  have hradical (U : X.affineOpens) : (I.ideal U).IsRadical := by
    change (PrimeSpectrum.vanishingIdeal _).IsRadical
    exact PrimeSpectrum.isRadical_vanishingIdeal _
  have hcover (U : X.affineOpens) : IsReduced (I.subschemeCover.openCover.X U) := by
    have : _root_.IsReduced (Γ(X, U) ⧸ I.ideal U) :=
      (Ideal.isRadical_iff_quotient_reduced _).mp (hradical U)
    change IsReduced (Spec (.of (Γ(X, U) ⧸ I.ideal U)))
    infer_instance
  exact @IsReduced.of_openCover I.subscheme I.subschemeCover.openCover hcover

end Langlands.AlgebraicGeometry.ReducedClosedSubscheme

namespace Langlands.ReductiveGroups.ComplexSubgroupClosure

set_option backward.isDefEq.respectTransparency false


open CategoryTheory.CartesianMonoidalCategory MonObj
open scoped MonoidalCategory

universe u

local notation "B" => Spec (CommRingCat.of ℂ)
local notation "pt" => (𝟙_ (Over (Spec (CommRingCat.of ℂ))))

variable (G : Grp (Over B))

def pointValue (p : pt ⟶ G.X) : G.X.left := p.left (IsLocalRing.closedPoint ℂ)

def subgroupPointClosure (H : Subgroup (pt ⟶ G.X)) : TopologicalSpace.Closeds G.X.left :=
  .closure (pointValue G '' (H : Set (pt ⟶ G.X)))

theorem pointValue_mem_subgroupPointClosure (H : Subgroup (pt ⟶ G.X))
    {p : pt ⟶ G.X} (hp : p ∈ H) : pointValue G p ∈ subgroupPointClosure G H :=
  subset_closure ⟨p, hp, rfl⟩

theorem endomorphism_preserves_subgroupPointClosure
    (H : Subgroup (pt ⟶ G.X)) (f : G.X ⟶ G.X)
    (hf : ∀ (p : pt ⟶ G.X), p ∈ H → p ≫ f ∈ H) :
    Set.MapsTo f.left (subgroupPointClosure G H) (subgroupPointClosure G H) := by
  apply Set.MapsTo.closure _ f.left.continuous
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p ≫ f, hf p hp, rfl⟩

theorem inverse_preserves_subgroupPointClosure (H : Subgroup (pt ⟶ G.X)) :
    Set.MapsTo (GrpObj.inv (X := G.X)).left
      (subgroupPointClosure G H) (subgroupPointClosure G H) := by
  apply endomorphism_preserves_subgroupPointClosure G
  intro p hp
  exact H.inv_mem hp

private def translateRight (p : pt ⟶ G.X) : G.X ⟶ G.X :=
  (𝟙 G.X) * (toUnit G.X ≫ p)

private def translateLeft (p : pt ⟶ G.X) : G.X ⟶ G.X :=
  (toUnit G.X ≫ p) * (𝟙 G.X)

private theorem comp_translateRight (x p : pt ⟶ G.X) :
    x ≫ translateRight G p = x * p := by
  simp [translateRight, MonObj.comp_mul]

private theorem comp_translateLeft (x p : pt ⟶ G.X) :
    x ≫ translateLeft G p = p * x := by
  simp [translateLeft, MonObj.comp_mul]

theorem mul_pointValue_mem_subgroupPointClosure (H : Subgroup (pt ⟶ G.X))
    {p q : pt ⟶ G.X}
    (hp : pointValue G p ∈ subgroupPointClosure G H)
    (hq : pointValue G q ∈ subgroupPointClosure G H) :
    pointValue G (p * q) ∈ subgroupPointClosure G H := by
  have hright (s : pt ⟶ G.X) (hs : s ∈ H) :
      Set.MapsTo (translateRight G s).left
        (subgroupPointClosure G H) (subgroupPointClosure G H) := by
    apply endomorphism_preserves_subgroupPointClosure G
    intro x hx
    rw [comp_translateRight]
    exact H.mul_mem hx hs
  have hleft : Set.MapsTo (translateLeft G p).left
      (pointValue G '' (H : Set (pt ⟶ G.X))) (subgroupPointClosure G H) := by
    rintro _ ⟨s, hs, rfl⟩
    have h := hright s hs hp
    change pointValue G (p ≫ translateRight G s) ∈ _ at h
    change pointValue G (s ≫ translateLeft G p) ∈ _
    simpa only [comp_translateRight, comp_translateLeft] using h
  have h := hleft.closure_left (translateLeft G p).left.continuous
    (subgroupPointClosure G H).isClosed hq
  change pointValue G (q ≫ translateLeft G p) ∈ _ at h
  change pointValue G (p * q) ∈ (subgroupPointClosure G H : Set G.X.left)
  simpa only [comp_translateLeft] using h

def closureSubscheme (H : Subgroup (pt ⟶ G.X)) : Over B :=
  Over.mk ((vanishingIdeal (subgroupPointClosure G H)).subschemeι ≫ G.X.hom)

def closureInclusion (H : Subgroup (pt ⟶ G.X)) : closureSubscheme G H ⟶ G.X :=
  Over.homMk (vanishingIdeal (subgroupPointClosure G H)).subschemeι

theorem inclusion_mem_closure (H : Subgroup (pt ⟶ G.X))
    (x : (closureSubscheme G H).left) :
    (closureInclusion G H).left x ∈ subgroupPointClosure G H := by
  have hx := Set.mem_range_self (f := (vanishingIdeal (subgroupPointClosure G H)).subschemeι) x
  change (vanishingIdeal (subgroupPointClosure G H)).subschemeι x ∈
    (subgroupPointClosure G H : Set G.X.left)
  simpa only [range_subschemeι, coe_support_vanishingIdeal] using hx

theorem range_subset_closed_of_points {X : Over B} [LocallyOfFiniteType X.hom]
    (f : X ⟶ G.X) (Z : TopologicalSpace.Closeds G.X.left)
    (h : ∀ p : pt ⟶ X, pointValue G (p ≫ f) ∈ Z) :
    Set.range f.left ⊆ Z := by
  letI : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  have hclosed : closedPoints X.left ⊆ f.left ⁻¹' Z := by
    intro x hx
    let p : pt ⟶ X := Over.homMk (pointOfClosedPoint X.hom x hx)
    have hp := h p
    change f.left ((pointOfClosedPoint X.hom x hx) (IsLocalRing.closedPoint ℂ)) ∈
      (Z : Set G.X.left) at hp
    change f.left x ∈ (Z : Set G.X.left)
    rw [pointOfClosedPoint_apply] at hp
    exact hp
  have hall := (Z.isClosed.preimage f.left.continuous).closure_subset_iff.mpr hclosed
  rw [closure_closedPoints] at hall
  rintro _ ⟨x, rfl⟩
  exact hall (Set.mem_univ x)

theorem exists_factor_closure {X : Over B} [IsReduced X.left]
    (H : Subgroup (pt ⟶ G.X)) (f : X ⟶ G.X)
    (h : Set.range f.left ⊆ subgroupPointClosure G H) :
    ∃ g : X ⟶ closureSubscheme G H, g ≫ closureInclusion G H = f := by
  obtain ⟨g, hg, _⟩ :=
    Langlands.AlgebraicGeometry.ReducedClosedSubscheme.existsUnique_factor_vanishingIdeal
      f.left (subgroupPointClosure G H) h
  have hw : g ≫ (closureSubscheme G H).hom = X.hom := by
    change g ≫ ((vanishingIdeal (subgroupPointClosure G H)).subschemeι ≫ G.X.hom) = _
    rw [← Category.assoc, hg, f.w]
  refine ⟨Over.homMk g hw, ?_⟩
  exact Over.OverMorphism.ext hg

theorem exists_closure_unit (H : Subgroup (pt ⟶ G.X)) :
    ∃ e : pt ⟶ closureSubscheme G H,
      e ≫ closureInclusion G H = (1 : pt ⟶ G.X) := by
  letI : IsReduced (pt).left := by
    change IsReduced (Spec (CommRingCat.of ℂ))
    infer_instance
  apply exists_factor_closure
  rintro _ ⟨x, rfl⟩
  have hx : x = IsLocalRing.closedPoint ℂ :=
    @Subsingleton.elim (PrimeSpectrum ℂ) inferInstance x _
  subst x
  exact pointValue_mem_subgroupPointClosure G H H.one_mem

theorem exists_closure_inverse (H : Subgroup (pt ⟶ G.X)) :
    ∃ v : closureSubscheme G H ⟶ closureSubscheme G H,
      v ≫ closureInclusion G H = closureInclusion G H ≫ GrpObj.inv := by
  letI : IsReduced (closureSubscheme G H).left :=
    Langlands.AlgebraicGeometry.ReducedClosedSubscheme.isReduced_vanishingIdeal_subscheme _
  apply exists_factor_closure
  rintro _ ⟨x, rfl⟩
  exact inverse_preserves_subgroupPointClosure G H (inclusion_mem_closure G H x)

set_option maxHeartbeats 800000 in
theorem exists_closure_multiplication (H : Subgroup (pt ⟶ G.X))
    [LocallyOfFiniteType G.X.hom]
    [IsReduced ((closureSubscheme G H) ⊗ (closureSubscheme G H)).left] :
    ∃ m : closureSubscheme G H ⊗ closureSubscheme G H ⟶ closureSubscheme G H,
      m ≫ closureInclusion G H =
        (closureInclusion G H ⊗ₘ closureInclusion G H) ≫ MonObj.mul := by
  let Q := closureSubscheme G H
  let i := closureInclusion G H
  letI : LocallyOfFiniteType Q.hom := by
    change LocallyOfFiniteType ((vanishingIdeal (subgroupPointClosure G H)).subschemeι ≫ G.X.hom)
    infer_instance
  letI : LocallyOfFiniteType (Q ⊗ Q).hom := by
    change LocallyOfFiniteType (Limits.pullback.fst Q.hom Q.hom ≫ Q.hom)
    infer_instance
  apply exists_factor_closure
  apply range_subset_closed_of_points
  intro p
  have hp : p ≫ ((i ⊗ₘ i) ≫ MonObj.mul) =
      (p ≫ fst Q Q ≫ i) * (p ≫ snd Q Q ≫ i) := by
    rw [MonObj.mul_eq_mul, MonObj.comp_mul, MonObj.comp_mul,
      tensorHom_fst, tensorHom_snd]
  change pointValue G (p ≫ ((i ⊗ₘ i) ≫ MonObj.mul)) ∈ _
  rw [hp]
  apply mul_pointValue_mem_subgroupPointClosure
  · exact inclusion_mem_closure G H ((p ≫ fst Q Q).left (IsLocalRing.closedPoint ℂ))
  · exact inclusion_mem_closure G H ((p ≫ snd Q Q).left (IsLocalRing.closedPoint ℂ))

private def conjugateByPoint (g : pt ⟶ G.X) : G.X ⟶ G.X :=
  (toUnit G.X ≫ g) * (𝟙 G.X) * (toUnit G.X ≫ g⁻¹)

private def conjugatePoint (z : pt ⟶ G.X) : G.X ⟶ G.X :=
  (𝟙 G.X) * (toUnit G.X ≫ z) * GrpObj.inv (X := G.X)

private theorem comp_conjugateByPoint (p g : pt ⟶ G.X) :
    p ≫ conjugateByPoint G g = g * p * g⁻¹ := by
  simp [conjugateByPoint, MonObj.comp_mul]

private theorem comp_conjugatePoint (p z : pt ⟶ G.X) :
    p ≫ conjugatePoint G z = p * z * p⁻¹ := by
  simp [conjugatePoint, MonObj.comp_mul] <;> rfl

/-- A Zariski-dense normalizer of a subgroup preserves its Zariski closure
under conjugation by every complex point of the ambient group. -/
theorem conjugate_point_mem_closure_of_dense_normalizer
    (H : Subgroup (pt ⟶ G.X))
    (hd : Dense (pointValue G '' (Subgroup.normalizer (H : Set (pt ⟶ G.X)) :
      Set (pt ⟶ G.X))))
    (g z : pt ⟶ G.X) (hz : pointValue G z ∈ subgroupPointClosure G H) :
    pointValue G (g * z * g⁻¹) ∈ subgroupPointClosure G H := by
  have hmaps : Set.MapsTo (conjugatePoint G z).left
      (pointValue G '' (Subgroup.normalizer (H : Set (pt ⟶ G.X)) :
        Set (pt ⟶ G.X))) (subgroupPointClosure G H) := by
    rintro _ ⟨n, hn, rfl⟩
    have hconj := endomorphism_preserves_subgroupPointClosure G H (conjugateByPoint G n)
      (fun p hp ↦ (comp_conjugateByPoint G p n).symm ▸
        (Subgroup.mem_normalizer_iff.mp hn p).mp hp)
    have h := hconj hz
    change pointValue G (z ≫ conjugateByPoint G n) ∈ _ at h
    change pointValue G (n ≫ conjugatePoint G z) ∈ _
    simpa only [comp_conjugateByPoint, comp_conjugatePoint] using h
  have h := hmaps.closure_left (conjugatePoint G z).left.continuous
    (subgroupPointClosure G H).isClosed (hd (pointValue G g))
  change pointValue G (g ≫ conjugatePoint G z) ∈ _ at h
  change pointValue G (g * z * g⁻¹) ∈ (subgroupPointClosure G H : Set G.X.left)
  simpa only [comp_conjugatePoint] using h

/-- The conjugation morphism factors through the reduced closure when the
normalizer is Zariski dense. -/
theorem exists_closure_conjugation
    (H : Subgroup (pt ⟶ G.X))
    (hd : Dense (pointValue G '' (Subgroup.normalizer (H : Set (pt ⟶ G.X)) :
      Set (pt ⟶ G.X)))) [LocallyOfFiniteType G.X.hom]
    [IsReduced (G.X ⊗ closureSubscheme G H).left] :
    ∃ c : G.X ⊗ closureSubscheme G H ⟶ closureSubscheme G H,
      c ≫ closureInclusion G H =
        (fst G.X (closureSubscheme G H) *
          (snd G.X (closureSubscheme G H) ≫ closureInclusion G H)) *
          (fst G.X (closureSubscheme G H))⁻¹ := by
  let Q := closureSubscheme G H
  let i := closureInclusion G H
  letI : LocallyOfFiniteType Q.hom := by
    change LocallyOfFiniteType ((vanishingIdeal (subgroupPointClosure G H)).subschemeι ≫ G.X.hom)
    infer_instance
  letI : LocallyOfFiniteType (G.X ⊗ Q).hom := by
    change LocallyOfFiniteType (Limits.pullback.fst G.X.hom Q.hom ≫ G.X.hom)
    infer_instance
  apply exists_factor_closure
  apply range_subset_closed_of_points
  intro p
  let x := p ≫ fst G.X Q
  let y := p ≫ snd G.X Q ≫ i
  have hy : pointValue G y ∈ subgroupPointClosure G H :=
    inclusion_mem_closure G H ((p ≫ snd G.X Q).left (IsLocalRing.closedPoint ℂ))
  have hp : p ≫ ((fst G.X Q * (snd G.X Q ≫ i)) * (fst G.X Q)⁻¹) =
      x * y * x⁻¹ := by
    simp [x, y, MonObj.comp_mul, Hom.inv_def]
  change pointValue G (p ≫ ((fst G.X Q * (snd G.X Q ≫ i)) * (fst G.X Q)⁻¹)) ∈ _
  rw [hp]
  exact conjugate_point_mem_closure_of_dense_normalizer G H hd x y hy

open Langlands.AlgebraicGeometry

/-- The reduced closure of a subgroup with dense normalizer is a closed
normal subgroup, provided the fibre products used for the operations are reduced. -/
theorem exists_closedNormalSubgroup_of_dense_normalizer
    (H : Subgroup (pt ⟶ G.X))
    (hd : Dense (pointValue G '' (Subgroup.normalizer (H : Set (pt ⟶ G.X)) :
      Set (pt ⟶ G.X)))) [LocallyOfFiniteType G.X.hom]
    [IsReduced ((closureSubscheme G H) ⊗ (closureSubscheme G H)).left]
    [IsReduced (G.X ⊗ closureSubscheme G H).left] :
    ∃ P : Subobject G, IsClosedSubgroupScheme G P ∧ IsNormalSubgroupScheme G P ∧
      Set.range P.arrow.hom.hom.left = (subgroupPointClosure G H : Set G.X.left) ∧
      Nonempty ((P : Grp (Over B)).X ≅ closureSubscheme G H) := by
  let Q := closureSubscheme G H
  let i := closureInclusion G H
  letI : IsClosedImmersion i.left := by
    change IsClosedImmersion (vanishingIdeal (subgroupPointClosure G H)).subschemeι
    infer_instance
  letI : Mono i := Over.mono_of_mono_left i
  obtain ⟨e, he⟩ := exists_closure_unit G H
  obtain ⟨m, hm⟩ := exists_closure_multiplication G H
  obtain ⟨v, hv⟩ := exists_closure_inverse G H
  obtain ⟨c, hc⟩ := exists_closure_conjugation G H hd
  letI : GrpObj Q := Langlands.AlgebraicGeometry.InducedGroup.inducedGroup i e m v he hm hv
  letI : IsMonHom i :=
    Langlands.AlgebraicGeometry.InducedGroup.inducedGroup_isMonHom i e m v he hm hv
  let j : Grp.mk Q ⟶ G := Grp.homMk i
  letI : Mono j := (Grp.forget _).mono_of_mono_map (show Mono i from inferInstance)
  let P := Subobject.mk j
  let E := Subobject.underlyingIso j
  have hE : E.hom ≫ j = P.arrow := Subobject.underlyingIso_hom_comp_eq_mk j
  have hE' : E.inv ≫ P.arrow = j := Subobject.underlyingIso_arrow j
  have hcompose : P.arrow.hom.hom.left = E.hom.hom.hom.left ≫ i.left := by
    rw [← hE, Grp.comp_hom_hom, Over.comp_left]
    rfl
  letI : IsIso E.hom.hom.hom.left := inferInstanceAs
    (IsIso (((Grp.forget (Over B)) ⋙ (Over.forget B)).map E.hom))
  refine ⟨P, ?_, ?_, ?_, ⟨(Grp.forget _).mapIso E⟩⟩
  · change IsClosedImmersion P.arrow.hom.hom.left
    rw [hcompose]
    infer_instance
  · intro T
    refine ⟨fun x hx g ↦ ?_⟩
    obtain ⟨q, hq⟩ := (mem_subgroupSchemePoints_iff G P T x).mp hx
    let a : T ⟶ Q := q ≫ E.hom.hom.hom
    have ha : a ≫ i = x := by
      change (q ≫ E.hom.hom.hom) ≫ j.hom.hom = x
      rw [Category.assoc, ← Grp.comp_hom_hom, hE, hq]
    refine (mem_subgroupSchemePoints_iff G P T _).mpr
      ⟨(lift g a ≫ c) ≫ E.inv.hom.hom, ?_⟩
    rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, hE']
    change (lift g a ≫ c) ≫ i = g * x * g⁻¹
    rw [Category.assoc, hc, MonObj.comp_mul, MonObj.comp_mul]
    have hfst : lift g a ≫ fst G.X (closureSubscheme G H) = g := lift_fst g a
    have hsnd : lift g a ≫ snd G.X (closureSubscheme G H) ≫ closureInclusion G H = x := by
      rw [← Category.assoc, lift_snd]
      exact ha
    simp only [Hom.inv_def, ← Category.assoc (lift g a) (fst G.X (closureSubscheme G H)), hfst, hsnd]
  · rw [hcompose]
    change Set.range (i.left ∘ E.hom.hom.hom.left) = _
    rw [(Scheme.Hom.surjective E.hom.hom.hom.left).range_comp]
    change Set.range (vanishingIdeal (subgroupPointClosure G H)).subschemeι = _
    rw [range_subschemeι, coe_support_vanishingIdeal]

open Langlands.ReductiveGroups

/-- Over an algebraically closed field, a reduced affine scheme of finite type
is geometrically reduced. -/
theorem geometricallyReduced_of_isAlgClosed_affine
    (X : Over B) [IsAffine X.left] [LocallyOfFiniteType X.hom] [IsReduced X.left] :
    GeometricallyReduced X.hom := by
  constructor
  apply (geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms
    (P := fun Y : Scheme ↦ IsReduced Y) (f := X.hom)).mpr
  intro L _ _
  let Y := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ L)))
  let : IsAffine Y.left := inferInstanceAs (IsAffine (Spec (.of L)))
  let : IsReduced Y.left := inferInstanceAs (IsReduced (Spec (.of L)))
  exact isReduced_pullback_of_isAlgClosed X Y

/-- A connected reduced closure of a subgroup with dense normalizer is a
smooth geometrically connected closed normal subgroup. -/
theorem exists_smoothConnectedNormalSubgroup_of_dense_normalizer
    (H : Subgroup (pt ⟶ G.X))
    (hd : Dense (pointValue G '' (Subgroup.normalizer (H : Set (pt ⟶ G.X)) :
      Set (pt ⟶ G.X)))) [IsAffine G.X.left] [IsReduced G.X.left]
    [LocallyOfFiniteType G.X.hom] [ConnectedSpace (closureSubscheme G H).left] :
    ∃ P : Subobject G, IsSmoothConnectedAlgebraicSubgroup G P ∧ IsNormalSubgroupScheme G P ∧
      Set.range P.arrow.hom.hom.left = (subgroupPointClosure G H : Set G.X.left) := by
  let Q := closureSubscheme G H
  let i := closureInclusion G H
  letI : IsClosedImmersion i.left := by
    change IsClosedImmersion (vanishingIdeal (subgroupPointClosure G H)).subschemeι
    infer_instance
  letI : IsAffine Q.left := isAffine_of_isAffineHom i.left
  letI : IsReduced Q.left :=
    Langlands.AlgebraicGeometry.ReducedClosedSubscheme.isReduced_vanishingIdeal_subscheme _
  letI : LocallyOfFiniteType Q.hom := by
    change LocallyOfFiniteType (i.left ≫ G.X.hom)
    infer_instance
  letI : IsReduced (Q ⊗ Q).left :=
    isReduced_pullback_of_isAlgClosed Q Q
  letI : IsReduced (G.X ⊗ Q).left :=
    isReduced_pullback_of_isAlgClosed G.X Q
  obtain ⟨P, hP, hn, hr, ⟨e⟩⟩ := exists_closedNormalSubgroup_of_dense_normalizer G H hd
  let Y := (P : Grp (Over B)).X
  let p := P.arrow.hom.hom
  letI : IsClosedImmersion p.left := hP
  letI : IsAffine Y.left := isAffine_of_isAffineHom p.left
  letI : IsReduced Y.left := by
    letI : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget B).map e.hom))
    exact isReduced_of_isOpenImmersion e.hom.left
  letI : LocallyOfFiniteType Y.hom := by
    rw [← Over.w p]
    infer_instance
  letI : ConnectedSpace Y.left := by
    let iso := (Over.forget B).mapIso e
    exact (Scheme.homeoOfIso iso).connectedSpace_iff.mpr
      (show ConnectedSpace Q.left from inferInstance)
  letI : GeometricallyReduced Y.hom := geometricallyReduced_of_isAlgClosed_affine Y
  letI : GrpObj (Over.mk Y.hom) := by
    letI : GrpObj Y := (P : Grp (Over B)).grp
    exact GrpObj.ofIso (Over.isoMk (Iso.refl Y.left) (by simp) : Y ≅ Over.mk Y.hom)
  have hs : Smooth Y.hom := AlgebraicGeometry.smooth_of_grpObj _
  have hconn : GeometricallyConnected Y.hom :=
    geometricallyConnected_of_isAlgClosed_affine Y
  exact ⟨P, ⟨hP, hs, isAffineHom_of_isAffine _, inferInstance, hconn⟩, hn, hr⟩

theorem pointValue_injective [LocallyOfFiniteType G.X.hom] :
    Function.Injective (pointValue G) := by
  intro x y h
  apply Over.OverMorphism.ext
  exact ext_of_apply_closedPoint_eq G.X.hom (Over.w x) (Over.w y) h

theorem pointValue_isClosed [LocallyOfFiniteType G.X.hom] (p : pt ⟶ G.X) :
    IsClosed {pointValue G p} :=
  ((pointEquivClosedPoint G.X.hom) ⟨p.left, Over.w p⟩).property

/-- The closure of a subgroup centralizing one of two noncommuting points is
proper. This follows from the closed fibre of the commutator morphism. -/
theorem subgroupPointClosure_ne_univ_of_commuting
    [LocallyOfFiniteType G.X.hom] (H : Subgroup (pt ⟶ G.X))
    (s t : pt ⟶ G.X) (hst : ¬ Commute s t) (hH : ∀ x ∈ H, Commute x s) :
    (subgroupPointClosure G H : Set G.X.left) ≠ Set.univ := by
  let f : G.X ⟶ G.X := conjugateByPoint G s * GrpObj.inv
  have hf (x : pt ⟶ G.X) : x ≫ f = s * x * s⁻¹ * x⁻¹ := by
    rw [show f = conjugateByPoint G s * GrpObj.inv from rfl,
      MonObj.comp_mul, comp_conjugateByPoint]
    rfl
  let Z : Set G.X.left := f.left ⁻¹' {pointValue G (1 : pt ⟶ G.X)}
  have hZ : IsClosed Z :=
    (pointValue_isClosed G (1 : pt ⟶ G.X)).preimage f.left.continuous
  have hsub : pointValue G '' (H : Set (pt ⟶ G.X)) ⊆ Z := by
    rintro _ ⟨x, hx, rfl⟩
    change pointValue G (x ≫ f) = pointValue G 1
    rw [hf, ← (hH x hx).eq, mul_inv_cancel_right, mul_inv_cancel]
  intro htop
  have hcl := hZ.closure_subset_iff.mpr hsub
  change (subgroupPointClosure G H : Set G.X.left) ⊆ Z at hcl
  rw [htop] at hcl
  have ht : pointValue G (t ≫ f) = pointValue G 1 :=
    hcl (Set.mem_univ (pointValue G t))
  have hcomm := pointValue_injective G ht
  rw [hf] at hcomm
  apply hst
  change s * t = t * s
  exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp hcomm)

theorem connectedSpace_closureSubscheme
    (H : Subgroup (pt ⟶ G.X))
    (h : _root_.IsConnected (subgroupPointClosure G H : Set G.X.left)) :
    ConnectedSpace (closureSubscheme G H).left := by
  change ConnectedSpace ↥((vanishingIdeal (subgroupPointClosure G H)).support : Set G.X.left)
  rw [coe_support_vanishingIdeal]
  exact isConnected_iff_connectedSpace.mp h

/-- In an almost-simple complex algebraic group, a nontrivial subgroup with
connected proper Zariski closure cannot have Zariski-dense normalizer. -/
theorem false_of_almostSimple_of_proper_connected_closure
    [IsAffine G.X.left] [IsReduced G.X.left] [LocallyOfFiniteType G.X.hom]
    (hG : IsAlmostSimpleAlgebraicGroup G) (H : Subgroup (pt ⟶ G.X))
    (hd : Dense (pointValue G '' (Subgroup.normalizer (H : Set (pt ⟶ G.X)) :
      Set (pt ⟶ G.X))))
    (hconn : _root_.IsConnected (subgroupPointClosure G H : Set G.X.left))
    (hne : ∃ x ∈ H, x ≠ 1)
    (hproper : (subgroupPointClosure G H : Set G.X.left) ≠ Set.univ) : False := by
  let : ConnectedSpace (closureSubscheme G H).left := connectedSpace_closureSubscheme G H hconn
  obtain ⟨P, hP, hn, hr⟩ := exists_smoothConnectedNormalSubgroup_of_dense_normalizer G H hd
  rcases hG.2.2 P hP hn with hbot | htop
  · obtain ⟨x, hx, hxne⟩ := hne
    have hm : pointValue G x ∈ (subgroupPointClosure G H : Set G.X.left) :=
      pointValue_mem_subgroupPointClosure G H hx
    rw [← hr] at hm
    obtain ⟨y, hy⟩ := hm
    have he : P.arrow.hom.hom =
        toUnit ((P : Grp (Over B)).X) ≫ (1 : pt ⟶ G.X) := by
      subst P
      rw [Subobject.bot_arrow]
      rfl
    have hy' : pointValue G (1 : pt ⟶ G.X) = pointValue G x := by
      rw [he] at hy
      change (1 : pt ⟶ G.X).left ((toUnit ((P : Grp (Over B)).X)).left y) = _ at hy
      rw [show (toUnit ((P : Grp (Over B)).X)).left y = IsLocalRing.closedPoint ℂ from
        @Subsingleton.elim (PrimeSpectrum ℂ) inferInstance _ _] at hy
      exact hy
    exact hxne (pointValue_injective G hy'.symm)
  · let : IsIso P.arrow := (Subobject.isIso_arrow_iff_eq_top P).mpr htop
    let : IsIso P.arrow.hom.hom.left := inferInstanceAs
      (IsIso (((Grp.forget (Over B)) ⋙ (Over.forget B)).map P.arrow))
    apply hproper
    rw [← hr]
    exact Set.range_eq_univ.mpr P.arrow.hom.hom.left.surjective

end Langlands.ReductiveGroups.ComplexSubgroupClosure

open AlgebraicGeometry Scheme CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory MonObj
open Langlands.ReductiveGroups.ComplexSubgroupClosure
open scoped CategoryTheory.MonObj

namespace Langlands.ReductiveGroups.ComplexSubgroupClosure

set_option quotPrecheck false

local notation "B" => Spec (CommRingCat.of ℂ)
local notation "pt" => (𝟙_ (Over B))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
/-- A reduced affine algebraic group over the complex numbers is commutative
if its complex points commute. -/
theorem isCommMonObj_of_commuting_complexPoints
    (G : Grp (Over B)) [IsAffine G.X.left] [IsReduced G.X.left]
    [LocallyOfFiniteType G.X.hom]
    (h : ∀ p q : pt ⟶ G.X, Commute p q) : IsCommMonObj G.X := by
  let X := G.X ⊗ G.X
  let f : X ⟶ G.X := (β_ G.X G.X).hom ≫ μ[G.X]
  let g : X ⟶ G.X := μ[G.X]
  let : IsAffineHom G.X.hom := isAffineHom_of_isAffine G.X.hom
  let : LocallyOfFiniteType X.hom := by
    change LocallyOfFiniteType (pullback.fst G.X.hom G.X.hom ≫ G.X.hom)
    infer_instance
  let : IsReduced X.left := isReduced_pullback_of_isAlgClosed G.X G.X
  have he (p : pt ⟶ X) : p ≫ f = p ≫ g := by
    have hf : p ≫ f = (p ≫ snd G.X G.X) * (p ≫ fst G.X G.X) := by
      change p ≫ (β_ G.X G.X).hom ≫ μ[G.X] = _
      rw [MonObj.mul_eq_mul, MonObj.comp_mul, MonObj.comp_mul,
        braiding_hom_fst, braiding_hom_snd]
    have hg : p ≫ g = (p ≫ fst G.X G.X) * (p ≫ snd G.X G.X) := by
      change p ≫ μ[G.X] = _
      rw [MonObj.mul_eq_mul, MonObj.comp_mul]
    exact hf.trans ((h _ _).eq.trans hg.symm)
  constructor
  change f = g
  apply Over.OverMorphism.ext
  let : LocallyOfFiniteType (f.left ≫ G.X.hom) := by rw [Over.w f]; infer_instance
  apply ext_of_apply_eq G.X.hom Set.univ isOpen_univ.isLocallyClosed dense_univ
  · intro x _ hx
    let p : pt ⟶ X := Over.homMk (pointOfClosedPoint X.hom x hx)
      (pointOfClosedPoint_comp X.hom x hx)
    have hp := congrArg (fun q : pt ⟶ G.X ↦ q.left (IsLocalRing.closedPoint ℂ)) (he p)
    change f.left ((pointOfClosedPoint X.hom x hx) (IsLocalRing.closedPoint ℂ)) =
      g.left ((pointOfClosedPoint X.hom x hx) (IsLocalRing.closedPoint ℂ)) at hp
    simpa only [pointOfClosedPoint_apply] using hp
  · rw [Over.w f, Over.w g]

/-- A dense abelian subgroup of the complex points implies commutativity of
the algebraic group. -/
theorem isCommMonObj_of_dense_abelian_complexPoints
    (G : Grp (Over B)) [IsAffine G.X.left] [IsReduced G.X.left]
    [LocallyOfFiniteType G.X.hom] (H : Subgroup (pt ⟶ G.X))
    (hd : Dense (pointValue G '' (H : Set (pt ⟶ G.X))))
    (h : ∀ p ∈ H, ∀ q ∈ H, Commute p q) : IsCommMonObj G.X := by
  have hh (s : pt ⟶ G.X) (hs : s ∈ H) (t : pt ⟶ G.X) : Commute s t := by
    by_contra ht
    exact subgroupPointClosure_ne_univ_of_commuting G H s t ht
      (fun x hx ↦ h x hx s hs) hd.closure_eq
  apply isCommMonObj_of_commuting_complexPoints G
  intro s t
  by_contra ht
  exact subgroupPointClosure_ne_univ_of_commuting G H s t ht
    (fun x hx ↦ hh x hx s) hd.closure_eq

end Langlands.ReductiveGroups.ComplexSubgroupClosure
