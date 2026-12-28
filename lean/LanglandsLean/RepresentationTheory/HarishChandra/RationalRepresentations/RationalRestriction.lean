import LanglandsLean.RepresentationTheory.HarishChandra.Modules.HarishChandraModules
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Restriction of rational representations to a Zariski dense subgroup -/

noncomputable section

open scoped TensorProduct
open Representation Langlands.AlgebraicGeometry

namespace Langlands.RealCoveringGroups.ComplexAffineGroup

variable {K C V W : Type*} [Group K] [Group C] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {G : ComplexAffineGroup K} {r : C →* K}

/-- The image is Zariski dense when restriction is injective on regular functions. -/
def Dense (G : ComplexAffineGroup K) (r : C →* K) : Prop :=
  ∀ ⦃a b : G.Coord⦄, (∀ c, G.point (r c) a = G.point (r c) b) → a = b

theorem Dense.ext (hr : G.Dense r) {f g : K → ℂ} (hf : G.Regular f) (hg : G.Regular g)
    (h : ∀ c, f (r c) = g (r c)) (k : K) : f k = g k := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  have he : a = b := hr fun c ↦ (ha _).trans ((h c).trans (hb _).symm)
  rw [← ha, ← hb, he]

theorem Dense.ext_vector (hr : G.Dense r) {f g : K → V}
    (hf : ∀ l : V →ₗ[ℂ] ℂ, G.Regular fun k ↦ l (f k))
    (hg : ∀ l : V →ₗ[ℂ] ℂ, G.Regular fun k ↦ l (g k))
    (h : ∀ c, f (r c) = g (r c)) (k : K) : f k = g k := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  exact (map_sub l _ _).trans (sub_eq_zero.mpr (hr.ext (hf l) (hg l) (fun c ↦ congrArg l (h c)) k))

theorem regular_const (G : ComplexAffineGroup K) (z : ℂ) : G.Regular (fun _ ↦ z) :=
  ⟨algebraMap ℂ G.Coord z, fun k ↦ (G.point k).commutes z⟩

variable {π : Representation ℂ K V} {τ : Representation ℂ K W}

theorem Dense.mem_of_restriction (hr : G.Dense r) {S : Submodule ℂ V} {f : K → V}
    (hf : ∀ l : V →ₗ[ℂ] ℂ, G.Regular fun k ↦ l (f k))
    (h : ∀ c, f (r c) ∈ S) (k : K) : f k ∈ S := by
  apply (Submodule.Quotient.mk_eq_zero S).mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  refine hr.ext (hf (l.comp S.mkQ)) (G.regular_const 0) (fun c ↦ ?_) k
  change l (Submodule.Quotient.mk (f (r c))) = 0
  rw [(Submodule.Quotient.mk_eq_zero S).mpr (h c), map_zero]

/-- A subspace stable under the dense subgroup is stable under the rational action.
No finite-dimensionality of the ambient space is required.

Blueprint: unitary_shimura.harish_chandra_modules
-/
theorem Dense.stable (hr : G.Dense r) (hπ : G.IsRational π) (S : Submodule ℂ V)
    (hS : ∀ c v, v ∈ S → π (r c) v ∈ S) (k : K) (v : V) (hv : v ∈ S) :
    π k v ∈ S := by
  exact hr.mem_of_restriction (f := fun y ↦ π y v) (hπ.2 v) (fun c ↦ hS c v hv) k

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- A subspace invariant under both actions is detected on the compact form.
In particular joint simplicity is unchanged by restriction.

Blueprint: unitary_shimura.harish_chandra_modules
-/
theorem Dense.simple_iff (hr : G.Dense r) (hπ : G.IsRational π)
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V) :
    IsSimpleModule (jointActionAlgebra (π.comp r) σ) V ↔
      IsSimpleModule (jointActionAlgebra π σ) V := by
  constructor
  · intro h
    let := IsSimpleModule.nontrivial (jointActionAlgebra (π.comp r) σ) V
    apply (isSimpleModule_jointActionModule_iff (W := V) π σ).mpr
    intro S hK hL
    rw [algebraActionRepresentation_jointActionCompactHom] at hK
    apply (isSimpleModule_jointActionModule_iff (W := V) (π.comp r) σ).mp h S _ hL
    rw [algebraActionRepresentation_jointActionCompactHom]
    exact fun c ↦ hK (r c)
  · intro h
    let := IsSimpleModule.nontrivial (jointActionAlgebra π σ) V
    apply (isSimpleModule_jointActionModule_iff (W := V) (π.comp r) σ).mpr
    intro S hK hL
    rw [algebraActionRepresentation_jointActionCompactHom] at hK
    apply (isSimpleModule_jointActionModule_iff (W := V) π σ).mp h S _ hL
    rw [algebraActionRepresentation_jointActionCompactHom]
    exact hr.stable hπ S hK

/-- Restriction identifies the lattices of subrepresentations. -/
def Dense.subrepresentationEquiv (hr : G.Dense r) (hπ : G.IsRational π) :
    Subrepresentation (π.comp r) ≃o Subrepresentation π :=
    { toFun := fun S ↦ ⟨S.toSubmodule, fun k v hv ↦ hr.stable hπ S.toSubmodule
        (fun c _ hc ↦ S.apply_mem_toSubmodule c hc) k v hv⟩
      invFun := fun S ↦ ⟨S.toSubmodule, fun c ↦ S.apply_mem_toSubmodule (r c)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }

/-- Restriction preserves and reflects irreducibility. -/
theorem Dense.irreducible_iff (hr : G.Dense r) (hπ : G.IsRational π) :
    IsIrreducible (π.comp r) ↔ IsIrreducible π := by
  exact (hr.subrepresentationEquiv hπ).isSimpleOrder_iff

/-- Restriction induces an isomorphism on each multiplicity space.

Blueprint: unitary_shimura.harish_chandra_modules
-/
def Dense.intertwiningEquiv (hr : G.Dense r) (hπ : G.IsRational π) (hτ : G.IsRational τ) :
    IntertwiningMap (τ.comp r) (π.comp r) ≃ₗ[ℂ] τ.IntertwiningMap π where
  toFun f := { f.toLinearMap with
    isIntertwining' := fun k ↦ LinearMap.ext fun v ↦
      hr.ext_vector (f := fun x ↦ f (τ x v)) (g := fun x ↦ π x (f v))
        (fun l ↦ hτ.2 v (l.comp f.toLinearMap)) (hπ.2 (f v))
        (fun c ↦ DFunLike.congr_fun (f.isIntertwining' c) v) k }
  invFun f := { f.toLinearMap with isIntertwining' := fun c ↦ f.isIntertwining' (r c) }
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def evaluateTensor (G : ComplexAffineGroup K) (k : K) : V ⊗[ℂ] G.Coord →ₗ[ℂ] V :=
  (TensorProduct.rid ℂ V).toLinearMap ∘ₗ (G.point k).toLinearMap.lTensor V

private theorem Dense.tensor_ext (hr : G.Dense r) {u v : V ⊗[ℂ] G.Coord}
    (h : ∀ c, G.evaluateTensor (r c) u = G.evaluateTensor (r c) v) : u = v := by
  let b := Module.Free.chooseBasis ℂ V
  apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
  ext i
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply, TensorProduct.equivFinsuppOfBasisLeft_apply]
  apply hr
  intro c
  exact (G.contraction_coefficient u (b.coord i) (G.point (r c)).toLinearMap).trans
    ((congrArg (b.coord i) (h c)).trans
      (G.contraction_coefficient v (b.coord i) (G.point (r c)).toLinearMap).symm)

private theorem Dense.coassoc_iff (hr : G.Dense r) (T : V →ₗ[ℂ] V ⊗[ℂ] G.Coord) :
    (T.rTensor G.Coord ∘ₗ T =
      (TensorProduct.assoc ℂ V G.Coord G.Coord).symm.toLinearMap ∘ₗ
        LinearMap.lTensor V CoalgebraStruct.comul ∘ₗ T) ↔
    ∀ x y : C, ∀ v, G.evaluateTensor (r x) (T (G.evaluateTensor (r y) (T v))) =
      G.evaluateTensor (r x * r y) (T v) := by
  have nat (k : K) (t : V ⊗[ℂ] G.Coord) :
      G.evaluateTensor k (T.rTensor G.Coord t) = T (G.evaluateTensor k t) := by
    induction t using TensorProduct.induction_on <;> simp_all [evaluateTensor]
  have prod (k l : K) (t : V ⊗[ℂ] G.Coord) :
      G.evaluateTensor k (G.evaluateTensor l ((TensorProduct.assoc ℂ V G.Coord G.Coord).symm
        ((Coalgebra.comul (R := ℂ)).lTensor V t))) = G.evaluateTensor (k*l) t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul v a =>
      rw [LinearMap.lTensor_tmul]
      simp only [evaluateTensor, LinearMap.comp_apply, LinearMap.lTensor_tmul,
        LinearEquiv.coe_coe, TensorProduct.rid_tmul, AlgHom.toLinearMap_apply, G.point_mul]
      induction (Coalgebra.comul (R := ℂ) a) using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, add_smul, hs, ht]
      | tmul b c => simp [smul_smul, mul_comm]
  constructor
  · intro h x y v
    rw [← nat, ← prod]
    exact congrArg (fun u ↦ G.evaluateTensor (r x) (G.evaluateTensor (r y) u))
      (DFunLike.congr_fun h v)
  · intro h
    apply LinearMap.ext
    intro v
    apply hr.tensor_ext
    intro y
    apply hr.tensor_ext
    intro x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, nat, prod, h]

private theorem Dense.coaction (hr : G.Dense r) (ρ : Representation ℂ C V)
    (hρ : ∀ v : V, ∃ S : Subrepresentation ρ, v ∈ S ∧ Module.Finite ℂ S.toSubmodule ∧
      ∀ (w : S.toSubmodule) (l : S.toSubmodule →ₗ[ℂ] ℂ), ∃ a : G.Coord,
        ∀ c, G.point (r c) a = l (S.toRepresentation c w)) :
    ∃ δ : Comodule ℂ G.Coord V, ∀ c, δ.contraction (G.point (r c)).toLinearMap = ρ c := by
  classical
  have orbit (v : V) : ∃ t : V ⊗[ℂ] G.Coord, ∀ c, G.evaluateTensor (r c) t = ρ c v := by
    obtain ⟨S, hv, hS, hs⟩ := hρ v
    let b := Module.finBasis ℂ S.toSubmodule
    choose a ha using fun i ↦ hs ⟨v, hv⟩ (b.coord i)
    refine ⟨∑ i, (b i : V) ⊗ₜ[ℂ] a i, fun c ↦ ?_⟩
    rw [map_sum]
    simp only [evaluateTensor, LinearMap.comp_apply, LinearMap.lTensor_tmul,
      LinearEquiv.coe_coe, TensorProduct.rid_tmul, AlgHom.toLinearMap_apply, ha]
    have h := congrArg S.toSubmodule.subtype (b.sum_repr (S.toRepresentation c ⟨v, hv⟩))
    rw [map_sum] at h
    simp only [map_smul] at h
    exact h
  choose f hf using orbit
  let T : V →ₗ[ℂ] V ⊗[ℂ] G.Coord :=
    { toFun := f
      map_add' := fun v w ↦ hr.tensor_ext fun c ↦ by simp only [hf, map_add]
      map_smul' := fun z v ↦ hr.tensor_ext fun c ↦ by simp only [hf, map_smul, RingHom.id_apply] }
  have ev (c v) : G.evaluateTensor (r c) (T v) = ρ c v := hf v c
  refine ⟨⟨T, (hr.coassoc_iff T).mpr ?_, ?_⟩, fun c ↦ LinearMap.ext (ev c)⟩
  · intro x y v
    rw [ev, ev, ← map_mul, ev, map_mul, Module.End.mul_apply]
  · apply LinearMap.ext
    intro v
    have h := ev 1 v
    rw [map_one, map_one, Module.End.one_apply] at h
    unfold evaluateTensor at h
    rw [G.point_one] at h
    exact h

/-- Rationality is equivalent to existence and uniqueness of a coaction,
without a dimension assumption on the representation space.

Blueprint: unitary_shimura.harish_chandra_modules
-/
theorem isRational_iff_existsUnique_coaction :
    G.IsRational π ↔ ∃! δ : Comodule ℂ G.Coord V, ∀ k,
      δ.contraction (G.point k).toLinearMap = π k := by
  have hK : G.Dense (MonoidHom.id K) := fun _ _ h ↦ G.separates h
  constructor
  · intro h
    obtain ⟨δ, hδ⟩ := hK.coaction π (fun v ↦ by
      obtain ⟨S, hv, hS⟩ := h.1 v
      refine ⟨S, hv, hS, fun w l ↦ ?_⟩
      obtain ⟨L, hL⟩ := l.exists_extend
      obtain ⟨a, ha⟩ := h.2 (w : V) L
      exact ⟨a, fun k ↦ (ha k).trans (DFunLike.congr_fun hL (S.toRepresentation k w))⟩)
    refine ⟨δ, hδ, fun τ hτ ↦ ?_⟩
    have e : τ.coaction = δ.coaction :=
      LinearMap.ext fun v ↦ hK.tensor_ext fun k ↦
        DFunLike.congr_fun ((hτ k).trans (hδ k).symm) v
    cases τ
    cases δ
    congr
  · rintro ⟨δ, hδ, _⟩
    exact G.isRational_of_coaction δ hδ

/-- Every rational representation has a unique algebraic derivative in each
tangent direction.

Blueprint: unitary_shimura.harish_chandra_modules
-/
theorem IsRational.existsUnique_differential (hπ : G.IsRational π) (Y : G.Lie) :
    ∃! T, G.HasDifferential π Y T := by
  obtain ⟨δ, hδ, _⟩ := isRational_iff_existsUnique_coaction.mp hπ
  have hd := G.hasDifferential_of_coaction δ hδ Y
  exact ⟨_, hd, fun _ h ↦ G.differential_unique h hd⟩

theorem tangent_mul (Y : G.Lie) (a b : G.Coord) :
    G.tangent Y (a*b) = G.tangent Y a * G.point 1 b + G.point 1 a * G.tangent Y b := by
  rw [G.point_one]
  change Coalgebra.counit (R := ℂ) (Y.val (a*b)) = _
  rw [Y.val.leibniz, smul_eq_mul, smul_eq_mul, map_add, Bialgebra.counit_mul,
    Bialgebra.counit_mul, add_comm, mul_comm (Coalgebra.counit (R := ℂ) b)]
  rfl

/-- Differentiate a bilinear coefficient using the coaction on the first factor.
No finite-dimensionality of either ambient space is required. -/
theorem bilinear_differential {ρ : Representation ℂ K V}
    {Y : G.Lie} {D : Module.End ℂ V} {E : Module.End ℂ W}
    (hr : G.IsRational ρ) (hD : G.HasDifferential ρ Y D) (hE : G.HasDifferential τ Y E)
    (B : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (v : V) (w : W) :
    ∃ a : G.Coord, (∀ k, G.point k a = B (ρ k v) (τ k w)) ∧
      G.tangent Y a = B (D v) w + B v (E w) := by
  obtain ⟨c, hc, _⟩ := ComplexAffineGroup.isRational_iff_existsUnique_coaction.mp hr
  let L (p : G.Coord →ₗ[ℂ] ℂ) := (TensorProduct.rid ℂ V).toLinearMap.comp (p.lTensor V)
  have step (t : V ⊗[ℂ] G.Coord) :
      ∃ a : G.Coord, (∀ k, G.point k a = B (L (G.point k).toLinearMap t) (τ k w)) ∧
        G.tangent Y a = B (L (G.tangent Y) t) w + B (L (G.point 1).toLinearMap t) (E w) := by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp, by simp⟩
    | tmul x b =>
      obtain ⟨a, ha, hd⟩ := hE w (B x)
      refine ⟨b*a, fun k ↦ ?_, ?_⟩
      · simp [map_mul, ha, L]
      · rw [tangent_mul, ha, hd]
        simp [L]
    | add x y hx hy =>
      obtain ⟨a, ha, ea⟩ := hx
      obtain ⟨b, hb, eb⟩ := hy
      refine ⟨a+b, fun k ↦ ?_, ?_⟩
      · simp only [map_add, ha, hb, LinearMap.add_apply]
      · simp only [map_add, ea, eb, LinearMap.add_apply]; abel
  obtain ⟨a, ha, hd⟩ := step (c.coaction v)
  have e (k : K) : L (G.point k).toLinearMap (c.coaction v) = ρ k v := LinearMap.congr_fun (hc k) v
  have e' : L (G.tangent Y) (c.coaction v) = D v := LinearMap.congr_fun
    (G.differential_unique (G.hasDifferential_of_coaction c hc Y) hD) v
  exact ⟨a, fun k ↦ by rw [ha, e], by rw [hd, e, e', map_one, Module.End.one_apply]⟩

/-- Equivariance of a bilinear operation extends from a dense subgroup
for rational representations of arbitrary dimension.

Blueprint: unitary_shimura.harish_chandra_modules
-/
theorem Dense.covariant (hr : G.Dense r) (hπ : G.IsRational π) (hτ : G.IsRational τ)
    (d : W →ₗ[ℂ] Module.End ℂ V)
    (hc : ∀ c X v, π (r c) (d X v) = d (τ (r c) X) (π (r c) v))
    (k : K) (X : W) (v : V) : π k (d X v) = d (τ k X) (π k v) := by
  refine hr.ext_vector (f := fun y ↦ π y (d X v)) (g := fun y ↦ d (τ y X) (π y v))
    (hπ.2 _) (fun l ↦ ?_) (fun c ↦ hc c X v) k
  obtain ⟨D, hD, _⟩ := hτ.existsUnique_differential 0
  obtain ⟨E, hE, _⟩ := hπ.existsUnique_differential 0
  obtain ⟨a, ha, _⟩ := bilinear_differential hτ hD hE (d.compr₂ l) X v
  exact ⟨a, ha⟩

/-- Evaluation of a right coaction at complex points.

Blueprint: unitary_shimura.harish_chandra_modules
-/
def rationalAction (G : ComplexAffineGroup K) (δ : Comodule ℂ G.Coord V) :
    {π : Representation ℂ K V // G.IsRational π} := by
  have full : G.Dense (MonoidHom.id K) := fun _ _ h ↦ G.separates h
  let π : Representation ℂ K V :=
    { toFun := fun k ↦ δ.contraction (G.point k).toLinearMap
      map_one' := by rw [G.point_one]; exact δ.counit
      map_mul' := fun k l ↦ LinearMap.ext fun v ↦
        ((full.coassoc_iff δ.coaction).mp δ.coassoc k l v).symm }
  exact ⟨π, G.isRational_of_coaction δ fun _ ↦ rfl⟩

/-- Rational actions and right coactions on the same vector space correspond
bijectively, without a dimension restriction.

Blueprint: unitary_shimura.harish_chandra_modules
-/
def comoduleEquivRational (G : ComplexAffineGroup K) (V : Type*)
    [AddCommGroup V] [Module ℂ V] :
    Comodule ℂ G.Coord V ≃ {π : Representation ℂ K V // G.IsRational π} where
  toFun := G.rationalAction
  invFun π := (isRational_iff_existsUnique_coaction.mp π.property).choose
  left_inv δ := by
    have h := isRational_iff_existsUnique_coaction.mp (G.rationalAction δ).property
    exact h.unique h.choose_spec.1 (fun _ ↦ rfl)
  right_inv π := Subtype.ext (MonoidHom.ext
    (isRational_iff_existsUnique_coaction.mp π.property).choose_spec.1)

/-- A linear map commutes with the coactions precisely when it intertwines
the corresponding actions of the complex points.

Blueprint: unitary_shimura.harish_chandra_modules
-/
theorem coaction_commute_iff (G : ComplexAffineGroup K)
    (δ : Comodule ℂ G.Coord V) (ε : Comodule ℂ G.Coord W) (f : V →ₗ[ℂ] W) :
    ε.coaction ∘ₗ f = f.rTensor G.Coord ∘ₗ δ.coaction ↔
    ∀ k, f ∘ₗ (G.rationalAction δ).val k = (G.rationalAction ε).val k ∘ₗ f := by
  have nat (k : K) (t : V ⊗[ℂ] G.Coord) :
      G.evaluateTensor k (f.rTensor G.Coord t) = f (G.evaluateTensor k t) := by
    induction t using TensorProduct.induction_on <;> simp_all [evaluateTensor]
  constructor
  · intro h k
    apply LinearMap.ext
    intro v
    exact (nat k (δ.coaction v)).symm.trans
      (congrArg (G.evaluateTensor k) (DFunLike.congr_fun h v).symm)
  · intro h
    have full : G.Dense (MonoidHom.id K) := fun _ _ he ↦ G.separates he
    exact LinearMap.ext fun v ↦ full.tensor_ext fun k ↦
      (DFunLike.congr_fun (h k) v).symm.trans (nat k (δ.coaction v)).symm

/-- The equivalence acts on morphisms by retaining the underlying linear map.

Blueprint: unitary_shimura.harish_chandra_modules
-/
def comoduleHomEquiv (G : ComplexAffineGroup K)
    (δ : Comodule ℂ G.Coord V) (ε : Comodule ℂ G.Coord W) :
    Comodule.Hom δ ε ≃ IntertwiningMap (G.rationalAction δ).val (G.rationalAction ε).val where
  toFun f := ⟨f.toLinearMap, (G.coaction_commute_iff δ ε _).mp f.commute⟩
  invFun f := ⟨f.toLinearMap, (G.coaction_commute_iff δ ε _).mpr f.isIntertwining'⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A representation of a dense subgroup extends uniquely when each vector
belongs to a finite-dimensional invariant subspace with regular coefficients.

Blueprint: unitary_shimura.harish_chandra_modules
-/
theorem Dense.existsUnique_extension (hr : G.Dense r) (ρ : Representation ℂ C V)
    (hρ : ∀ v : V, ∃ S : Subrepresentation ρ, v ∈ S ∧ Module.Finite ℂ S.toSubmodule ∧
      ∀ (w : S.toSubmodule) (l : S.toSubmodule →ₗ[ℂ] ℂ), ∃ a : G.Coord,
        ∀ c, G.point (r c) a = l (S.toRepresentation c w)) :
    ∃! π : Representation ℂ K V, G.IsRational π ∧ π.comp r = ρ := by
  obtain ⟨δ, hδ⟩ := hr.coaction ρ hρ
  let π := (G.rationalAction δ).val
  have he : π.comp r = ρ := MonoidHom.ext hδ
  have hp : G.IsRational π := (G.rationalAction δ).property
  refine ⟨π, ⟨hp, he⟩, ?_⟩
  rintro τ ⟨hτ, ht⟩
  apply MonoidHom.ext
  intro k
  apply LinearMap.ext
  intro v
  exact hr.ext_vector (f := fun x ↦ τ x v) (g := fun x ↦ π x v) (hτ.2 v) (hp.2 v)
    (fun c ↦ DFunLike.congr_fun (DFunLike.congr_fun (ht.trans he.symm) c) v) k

end Langlands.RealCoveringGroups.ComplexAffineGroup

namespace Langlands.RealCoveringGroups.JointRepresentation

variable {C K g : Type*} [Group C] [Group K] [LieRing g] [LieAlgebra ℂ g]

/-- Restriction of the group action, with the Lie action on the same space.

Blueprint: unitary_shimura.harish_chandra_modules
-/
def restrictGroup (π : JointRepresentation K g) (r : C →* K) : JointRepresentation C g :=
  ⟨π.V, π.compactAction.comp r, π.lieAction⟩

/-- Two rational joint actions are isomorphic if their restrictions to a
Zariski dense subgroup are isomorphic.

Blueprint: unitary_shimura.harish_chandra_modules
-/
theorem isIsomorphic_restrictGroup_iff {G : ComplexAffineGroup K} {r : C →* K}
    (hr : G.Dense r) {π τ : JointRepresentation K g}
    (hπ : G.IsRational π.compactAction) (hτ : G.IsRational τ.compactAction) :
    (π.restrictGroup r).IsIsomorphic (τ.restrictGroup r) ↔ π.IsIsomorphic τ := by
  constructor
  · rintro ⟨e, he, hl⟩
    refine ⟨e, fun k v ↦ ?_, hl⟩
    exact hr.ext_vector (f := fun x ↦ e (π.compactAction x v))
      (g := fun x ↦ τ.compactAction x (e v))
      (fun l ↦ hπ.2 v (l.comp e.toLinearMap)) (hτ.2 (e v))
      (fun c ↦ he c v) k
  · rintro ⟨e, he, hl⟩
    exact ⟨e, fun c ↦ he (r c), hl⟩

end Langlands.RealCoveringGroups.JointRepresentation
