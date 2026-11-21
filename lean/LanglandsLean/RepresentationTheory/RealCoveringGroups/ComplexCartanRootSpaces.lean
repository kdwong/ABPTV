import LanglandsLean.RepresentationTheory.RealCoveringGroups.DerivedCartanRootComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CayleyCartanRoot
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Analysis.Complex.Basic

/-!
# Root spaces under complexification of a real Cartan Lie algebra

The home entry is `unitary_shimura.highest_weight_spectral_comparison`.
Scalar extension, real descent, root transport, and the real and imaginary
parts of conjugate root vectors are established here. The resulting normalized
triples and root-length comparison are in `ComplexSplitCartan`.
-/

noncomputable section

open scoped TensorProduct
open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

set_option backward.isDefEq.respectTransparency false in
/-- A nondegenerate real Killing form remains nondegenerate on the
complexified Lie algebra.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem isKilling_complexification [FiniteDimensional ℝ L] [IsKilling ℝ L] :
    IsKilling ℂ (ℂ ⊗[ℝ] L) := by
  let b := Module.finBasis ℝ L
  let B := killingForm ℝ L
  let Bc := killingForm ℂ (ℂ ⊗[ℝ] L)
  have hB : B.Nondegenerate := IsKilling.killingForm_nondegenerate ℝ L
  have hM : LinearMap.BilinForm.toMatrix (b.baseChange ℂ) Bc =
      (LinearMap.BilinForm.toMatrix b B).map (algebraMap ℝ ℂ) := by
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply, Module.Basis.baseChange_apply, Matrix.map_apply]
    change traceForm ℂ (ℂ ⊗[ℝ] L) (ℂ ⊗[ℝ] L) (1 ⊗ₜ[ℝ] b i) (1 ⊗ₜ[ℝ] b j) =
      algebraMap ℝ ℂ (B (b i) (b j))
    rw [traceForm_baseChange, LinearMap.BilinForm.baseChange_tmul, one_mul,
      ← Algebra.algebraMap_eq_smul_one]
  have hdet : (LinearMap.BilinForm.toMatrix b B).det ≠ 0 :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hB
  have hBc : Bc.Nondegenerate := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (b.baseChange ℂ)).mpr (by
    rw [hM]
    change ((algebraMap ℝ ℂ).mapMatrix (LinearMap.BilinForm.toMatrix b B)).det ≠ 0
    rw [← RingHom.map_det, ← map_zero (algebraMap ℝ ℂ)]
    exact (FaithfulSMul.algebraMap_injective ℝ ℂ).ne hdet)
  refine ⟨?_⟩
  apply le_antisymm ?_ bot_le
  intro x hx
  have hm : x ∈ (LieIdeal.toLieSubalgebra ℂ (ℂ ⊗[ℝ] L) (LieIdeal.killingCompl ℂ (ℂ ⊗[ℝ] L) ⊤)).toSubmodule := hx
  rw [LieIdeal.coe_killingCompl_top] at hm
  change x ∈ LinearMap.ker Bc at hm
  rw [LinearMap.separatingLeft_iff_ker_eq_bot.mp hBc.1] at hm
  exact hm

/-- The real-linear scalar-part map on a complexification.
This definition is deliberately unmarked: it is an auxiliary map shared by
the complexified root-space and normalized root-triple arguments.
-/
def complexificationPart {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p : ℂ →ₗ[ℝ] ℝ) : (ℂ ⊗[ℝ] V) →ₗ[ℝ] V :=
  (TensorProduct.lid ℝ V).toLinearMap.comp (TensorProduct.map p LinearMap.id)

theorem complexificationPart_tmul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p : ℂ →ₗ[ℝ] ℝ) (c : ℂ) (v : V) :
    complexificationPart p (c ⊗ₜ[ℝ] v) = p c • v := by
  simp [complexificationPart]

theorem complexificationPart_baseChange
    {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    (p : ℂ →ₗ[ℝ] ℝ) (f : U →ₗ[ℝ] V) (z : ℂ ⊗[ℝ] U) :
    complexificationPart p (f.baseChange ℂ z) = f (complexificationPart p z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c v => simp only [LinearMap.baseChange_tmul, complexificationPart_tmul, map_smul]
  | add z w hz hw => simp only [map_add, hz, hw]

theorem complexification_eq_parts {V : Type*} [AddCommGroup V] [Module ℝ V] (z : ℂ ⊗[ℝ] V) :
    z = (1 : ℂ) ⊗ₜ[ℝ] complexificationPart Complex.reLm z +
      Complex.I ⊗ₜ[ℝ] complexificationPart Complex.imLm z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c v =>
      rw [complexificationPart_tmul, complexificationPart_tmul,
        TensorProduct.tmul_smul, TensorProduct.tmul_smul]
      change c ⊗ₜ[ℝ] v =
        ((c.re : ℂ) * 1) ⊗ₜ[ℝ] v + ((c.im : ℂ) * Complex.I) ⊗ₜ[ℝ] v
      rw [← TensorProduct.add_tmul, mul_one, Complex.re_add_im]
  | add z w hz hw =>
      simp only [map_add, TensorProduct.tmul_add]
      rw [← add_add_add_comm, ← hz, ← hw]

/-- Scalar extension of a real Lie algebra homomorphism. -/
def complexificationLieHom {U V : Type*}
    [LieRing U] [LieAlgebra ℝ U] [LieRing V] [LieAlgebra ℝ V] (f : U →ₗ⁅ℝ⁆ V) :
    (ℂ ⊗[ℝ] U) →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] V) where
  toLinearMap := f.toLinearMap.baseChange ℂ
  map_lie' {x y} := by
    change f.toLinearMap.baseChange ℂ ⁅x, y⁆ =
      ⁅f.toLinearMap.baseChange ℂ x, f.toLinearMap.baseChange ℂ y⁆
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a x =>
        induction y using TensorProduct.induction_on with
        | zero =>
            rw [lie_zero (a ⊗ₜ[ℝ] x), map_zero, lie_zero]
        | tmul b y => simp [LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.baseChange_tmul]
        | add z w hz hw =>
            rw [lie_add (a ⊗ₜ[ℝ] x) z w, map_add, map_add, lie_add, hz, hw]
    | add z w hz hw => simp only [add_lie, map_add, hz, hw]

/-- The complexification of a real Lie subalgebra is its image under
scalar extension of its inclusion.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
def complexifiedLieSubalgebra (a : LieSubalgebra ℝ L) : LieSubalgebra ℂ (ℂ ⊗[ℝ] L) :=
  (complexificationLieHom a.incl).range

theorem mem_complexifiedLieSubalgebra_iff (a : LieSubalgebra ℝ L) (z : ℂ ⊗[ℝ] L) :
    z ∈ complexifiedLieSubalgebra a ↔
      complexificationPart Complex.reLm z ∈ a ∧ complexificationPart Complex.imLm z ∈ a := by
  constructor
  · rintro ⟨w, rfl⟩
    constructor
    · change complexificationPart Complex.reLm (a.incl.toLinearMap.baseChange ℂ w) ∈ a
      rw [complexificationPart_baseChange]
      exact (complexificationPart Complex.reLm w).property
    · change complexificationPart Complex.imLm (a.incl.toLinearMap.baseChange ℂ w) ∈ a
      rw [complexificationPart_baseChange]
      exact (complexificationPart Complex.imLm w).property
  · rintro ⟨hr, hi⟩
    refine ⟨(1 : ℂ) ⊗ₜ[ℝ] (⟨_, hr⟩ : a) + Complex.I ⊗ₜ[ℝ] (⟨_, hi⟩ : a), ?_⟩
    change a.incl.toLinearMap.baseChange ℂ _ = z
    rw [map_add, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
    exact (complexification_eq_parts z).symm

theorem complexificationPart_lie_one_tmul (p : ℂ →ₗ[ℝ] ℝ) (z : ℂ ⊗[ℝ] L) (y : L) :
    complexificationPart p ⁅z, (1 : ℂ) ⊗ₜ[ℝ] y⁆ = ⁅complexificationPart p z, y⁆ := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c x => simp [LieAlgebra.ExtendScalars.bracket_tmul, complexificationPart_tmul, smul_lie]
  | add z w hz hw => simp only [add_lie, map_add, hz, hw]

set_option backward.isDefEq.respectTransparency false in
/-- Complexification carries a real Cartan subalgebra to a Cartan
subalgebra of the complexified Lie algebra.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem isCartanSubalgebra_complexifiedLieSubalgebra (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] :
    (complexifiedLieSubalgebra a).IsCartanSubalgebra := by
  let b := complexifiedLieSubalgebra a
  let f := (complexificationLieHom a.incl).rangeRestrict
  have hf := (complexificationLieHom a.incl).surjective_rangeRestrict
  have hnil : LieRing.IsNilpotent b :=
    hf.lieModuleIsNilpotent (f := f) (g := f.toLinearMap) (fun x y ↦ (f.map_lie x y).symm) hf
  refine ⟨hnil, le_antisymm ?_ b.le_normalizer⟩
  intro z hz
  have hn (p : ℂ →ₗ[ℝ] ℝ) (hp : p = Complex.reLm ∨ p = Complex.imLm) : complexificationPart p z ∈ a := by
    have h : complexificationPart p z ∈ a.normalizer := by
      apply (a.mem_normalizer_iff _).mpr
      intro y hy
      have hyc : (1 : ℂ) ⊗ₜ[ℝ] y ∈ b := ⟨(1 : ℂ) ⊗ₜ[ℝ] (⟨y, hy⟩ : a), rfl⟩
      have hzy := (b.mem_normalizer_iff z).mp hz _ hyc
      obtain ⟨hr, hi⟩ := (mem_complexifiedLieSubalgebra_iff a _).mp hzy
      rw [← complexificationPart_lie_one_tmul]
      rcases hp with rfl | rfl
      · exact hr
      · exact hi
    rwa [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at h
  exact (mem_complexifiedLieSubalgebra_iff a z).mpr ⟨hn _ (Or.inl rfl), hn _ (Or.inr rfl)⟩

private theorem one_tmul_injective :
    Function.Injective (fun x : L ↦ (1 : ℂ) ⊗ₜ[ℝ] x) := by
  intro x y h
  simpa [complexificationPart_tmul] using congrArg (complexificationPart Complex.reLm) h

set_option backward.isDefEq.respectTransparency false in
/-- If a complex Cartan subalgebra is the scalar extension of a real
subspace, that real subspace is a Cartan subalgebra.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_realCartan_of_complexifiedSubmodule
    (b : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)) [b.IsCartanSubalgebra]
    (W : Submodule ℝ L) (hW : b.toSubmodule = W.baseChange ℂ) :
    ∃ a : LieSubalgebra ℝ L, a.toSubmodule = W ∧
      complexifiedLieSubalgebra a = b ∧ a.IsCartanSubalgebra := by
  have hone (x : L) : (1 : ℂ) ⊗ₜ[ℝ] x ∈ b ↔ x ∈ W := by
    change (1 : ℂ) ⊗ₜ[ℝ] x ∈ b.toSubmodule ↔ x ∈ W
    rw [hW]
    constructor
    · rintro ⟨v, hv⟩
      have hr := congrArg (complexificationPart Complex.reLm) hv
      rw [complexificationPart_baseChange, complexificationPart_tmul] at hr
      have hx : W.subtype (complexificationPart Complex.reLm v) = x := by simpa using hr
      exact hx ▸ (complexificationPart Complex.reLm v).property
    · exact Submodule.tmul_mem_baseChange_of_mem 1
  let a : LieSubalgebra ℝ L := {
    toSubmodule := W
    lie_mem' := by
      intro x y hx hy
      apply (hone _).mp
      have hz := b.lie_mem ((hone x).mpr hx) ((hone y).mpr hy)
      simpa only [LieAlgebra.ExtendScalars.bracket_tmul, one_mul] using hz }
  have hab : complexifiedLieSubalgebra a = b := by
    ext z
    change z ∈ W.baseChange ℂ ↔ z ∈ b.toSubmodule
    rw [hW]
  let hReal : LieAlgebra ℝ b := LieAlgebra.RestrictScalars.lieAlgebra ℝ ℂ b
  let f : a →ₗ⁅ℝ⁆ b := {
    toLinearMap := LinearMap.codRestrict (b.toSubmodule.restrictScalars ℝ)
      ((TensorProduct.mk ℝ ℂ L 1).comp a.incl.toLinearMap) (fun x ↦ (hone x).mpr x.property)
    map_lie' := by
      intro x y
      apply Subtype.ext
      change (1 : ℂ) ⊗ₜ[ℝ] ⁅(x : L), (y : L)⁆ =
        ⁅(1 : ℂ) ⊗ₜ[ℝ] (x : L), (1 : ℂ) ⊗ₜ[ℝ] (y : L)⁆
      rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul] }
  have hf : Function.Injective f := fun _ _ h ↦
    Subtype.ext (one_tmul_injective (congrArg Subtype.val h))
  have hnil : LieRing.IsNilpotent a :=
    hf.lieModuleIsNilpotent (g := f.toLinearMap) (fun x y ↦ (f.map_lie x y).symm)
  refine ⟨a, rfl, hab, ⟨hnil, le_antisymm ?_ a.le_normalizer⟩⟩
  intro x hx
  have hx' := (a.mem_normalizer_iff x).mp hx
  have hxC : (1 : ℂ) ⊗ₜ[ℝ] x ∈ b.normalizer := by
    apply (b.mem_normalizer_iff _).mpr
    intro z hz
    obtain ⟨hu, hv⟩ := (mem_complexifiedLieSubalgebra_iff a z).mp (hab.symm ▸ hz)
    rw [complexification_eq_parts z, lie_add (1 ⊗ₜ[ℝ] x),
      LieAlgebra.ExtendScalars.bracket_tmul, LieAlgebra.ExtendScalars.bracket_tmul, one_mul, one_mul]
    apply b.add_mem <;> change _ ∈ b.toSubmodule <;> rw [hW]
    · exact Submodule.tmul_mem_baseChange_of_mem 1 (hx' _ hu)
    · exact Submodule.tmul_mem_baseChange_of_mem Complex.I (hx' _ hv)
  rw [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at hxC
  exact (hone x).mp hxC

/-- Scalar extension of an isomorphism of real Lie algebras.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
def complexificationLieEquiv {U V : Type*}
    [LieRing U] [LieAlgebra ℝ U] [LieRing V] [LieAlgebra ℝ V] (e : U ≃ₗ⁅ℝ⁆ V) :
    (ℂ ⊗[ℝ] U) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] V) :=
  { e.toLinearEquiv.baseChange ℝ ℂ U V with
    map_lie' := (complexificationLieHom e.toLieHom).map_lie' }

@[simp]
theorem complexificationLieEquiv_tmul {U V : Type*}
    [LieRing U] [LieAlgebra ℝ U] [LieRing V] [LieAlgebra ℝ V]
    (e : U ≃ₗ⁅ℝ⁆ V) (c : ℂ) (x : U) :
    complexificationLieEquiv e (c ⊗ₜ[ℝ] x) = c ⊗ₜ[ℝ] e x := rfl

/-- A Lie automorphism preserving a real subalgebra also preserves its
complexification.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem complexificationLieEquiv_mem_complexifiedLieSubalgebra
    (a : LieSubalgebra ℝ L) (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : ∀ x ∈ a, θ x ∈ a)
    {z : ℂ ⊗[ℝ] L} (hz : z ∈ complexifiedLieSubalgebra a) :
    complexificationLieEquiv θ z ∈ complexifiedLieSubalgebra a := by
  obtain ⟨hr, hi⟩ := (mem_complexifiedLieSubalgebra_iff a z).mp hz
  apply (mem_complexifiedLieSubalgebra_iff a _).mpr
  constructor
  · change complexificationPart Complex.reLm (θ.toLinearEquiv.toLinearMap.baseChange ℂ z) ∈ a
    rw [complexificationPart_baseChange]
    exact hθ _ hr
  · change complexificationPart Complex.imLm (θ.toLinearEquiv.toLinearMap.baseChange ℂ z) ∈ a
    rw [complexificationPart_baseChange]
    exact hθ _ hi

/-- A complex linear map from a complexified Lie subalgebra is zero
if it is zero on the real subalgebra.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem complexifiedLieSubalgebra_linearMap_eq_zero_of_one_tmul
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (a : LieSubalgebra ℝ L) (f : complexifiedLieSubalgebra a →ₗ[ℂ] V)
    (hf : ∀ v : a, ∀ hv : (1 : ℂ) ⊗ₜ[ℝ] (v : L) ∈ complexifiedLieSubalgebra a,
      f ⟨_, hv⟩ = 0) : f = 0 := by
  ext z
  change f z = 0
  obtain ⟨hr, hi⟩ := (mem_complexifiedLieSubalgebra_iff a z).mp z.property
  let u : a := ⟨complexificationPart Complex.reLm z, hr⟩
  let v : a := ⟨complexificationPart Complex.imLm z, hi⟩
  let uC : complexifiedLieSubalgebra a := ⟨(1 : ℂ) ⊗ₜ[ℝ] (u : L), (1 : ℂ) ⊗ₜ[ℝ] u, rfl⟩
  let vC : complexifiedLieSubalgebra a := ⟨(1 : ℂ) ⊗ₜ[ℝ] (v : L), (1 : ℂ) ⊗ₜ[ℝ] v, rfl⟩
  have hz : z = uC + Complex.I • vC := by
    apply Subtype.ext
    change (z : ℂ ⊗[ℝ] L) = (1 : ℂ) ⊗ₜ[ℝ] (u : L) + Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] (v : L))
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    exact complexification_eq_parts (z : ℂ ⊗[ℝ] L)
  have hu : f uC = 0 := hf u uC.property
  have hv : f vC = 0 := hf v vC.property
  rw [hz, map_add, map_smul, hu, hv, smul_zero, add_zero]

def complexifiedRootFunctional (a : LieSubalgebra ℝ L) (r : a → ℝ)
    (z : complexifiedLieSubalgebra a) : ℂ :=
  let h := (mem_complexifiedLieSubalgebra_iff a z).mp z.property
  (r ⟨_, h.1⟩ : ℂ) + (r ⟨_, h.2⟩ : ℂ) * Complex.I

theorem complexifiedRootFunctional_one_tmul (a : LieSubalgebra ℝ L)
    (r : a →ₗ[ℝ] ℝ) (v : a) (hv : (1 : ℂ) ⊗ₜ[ℝ] (v : L) ∈ complexifiedLieSubalgebra a) :
    complexifiedRootFunctional a r ⟨_, hv⟩ = (r v : ℂ) := by
  have hr : complexificationPart Complex.reLm ((1 : ℂ) ⊗ₜ[ℝ] (v : L)) = v := by
    simp [complexificationPart_tmul]
  have hi : complexificationPart Complex.imLm ((1 : ℂ) ⊗ₜ[ℝ] (v : L)) = 0 := by
    simp [complexificationPart_tmul]
  unfold complexifiedRootFunctional
  rw [show (⟨_, _⟩ : a) = v from Subtype.ext hr, show (⟨_, _⟩ : a) = 0 from Subtype.ext hi]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- An ordinary real adjoint weight extends to an ordinary complex adjoint weight. -/
theorem one_tmul_mem_complexified_weightSpace
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra]
    (r : a → ℝ) {X : L} (hX : X ∈ weightSpace L r) :
    let b := complexifiedLieSubalgebra a
    letI : b.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
    (1 : ℂ) ⊗ₜ[ℝ] X ∈ weightSpace (ℂ ⊗[ℝ] L) (complexifiedRootFunctional a r) := by
  intro b
  let hb : b.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  apply (mem_weightSpace _ _).mpr
  intro z
  obtain ⟨hr, hi⟩ := (mem_complexifiedLieSubalgebra_iff a z).mp z.property
  let u : a := ⟨complexificationPart Complex.reLm z, hr⟩
  let v : a := ⟨complexificationPart Complex.imLm z, hi⟩
  have hz : (z : ℂ ⊗[ℝ] L) = (1 : ℂ) ⊗ₜ[ℝ] (u : L) + Complex.I ⊗ₜ[ℝ] (v : L) :=
    complexification_eq_parts (z : ℂ ⊗[ℝ] L)
  have hu : ⁅(u : L), X⁆ = r u • X := (mem_weightSpace _ _).mp hX u
  have hv : ⁅(v : L), X⁆ = r v • X := (mem_weightSpace _ _).mp hX v
  change ⁅(z : ℂ ⊗[ℝ] L), (1 : ℂ) ⊗ₜ[ℝ] X⁆ =
    ((r u : ℂ) + (r v : ℂ) * Complex.I) • ((1 : ℂ) ⊗ₜ[ℝ] X)
  rw [hz, add_lie, LieAlgebra.ExtendScalars.bracket_tmul, LieAlgebra.ExtendScalars.bracket_tmul,
    one_mul, mul_one, hu, hv, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
    add_smul]
  change ((r u : ℂ) * 1) ⊗ₜ[ℝ] X + ((r v : ℂ) * Complex.I) ⊗ₜ[ℝ] X =
    ((r u : ℂ) * 1) ⊗ₜ[ℝ] X + (((r v : ℂ) * Complex.I) * 1) ⊗ₜ[ℝ] X
  rw [mul_one ((r v : ℂ) * Complex.I)]

set_option backward.isDefEq.respectTransparency false in
theorem one_tmul_mem_complexified_rootSpace
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    [FiniteDimensional ℝ L] [IsKilling ℝ L]
    (r : a → ℝ) {X : L} (hX : X ∈ rootSpace a r) :
    let b := complexifiedLieSubalgebra a
    letI : b.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
    (1 : ℂ) ⊗ₜ[ℝ] X ∈ rootSpace b (complexifiedRootFunctional a r) := by
  intro b
  let : b.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  apply weightSpace_le_genWeightSpace
  apply one_tmul_mem_complexified_weightSpace a r
  exact (mem_weightSpace _ _).mpr (IsKilling.lie_eq_smul_of_mem_rootSpace hX)

set_option backward.isDefEq.respectTransparency false in
/-- If ordinary adjoint weights span over the reals, their scalar extensions
span over the complex numbers. -/
theorem iSup_complexified_weightSpace_eq_top
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra]
    {ι : Type*} (χ : ι → a → ℝ)
    (hspan : ⨆ i, (weightSpace L (χ i)).toSubmodule = ⊤) :
    ⨆ i, (weightSpace (ℂ ⊗[ℝ] L) (complexifiedRootFunctional a (χ i))).toSubmodule = ⊤ := by
  let W : Submodule ℂ (ℂ ⊗[ℝ] L) :=
    ⨆ i, (weightSpace (ℂ ⊗[ℝ] L) (complexifiedRootFunctional a (χ i))).toSubmodule
  let J := TensorProduct.mk ℝ ℂ L 1
  have hJ : (⊤ : Submodule ℝ L) ≤ (W.restrictScalars ℝ).comap J := by
    rw [← hspan]
    apply iSup_le
    intro i x hx
    exact Submodule.mem_iSup_of_mem i (one_tmul_mem_complexified_weightSpace a (χ i) hx)
  suffices h : ∀ x, x ∈ W from top_unique fun x _ ↦ h x
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact W.zero_mem
  | tmul s x =>
    rw [TensorProduct.tmul_eq_smul_one_tmul]
    exact W.smul_mem s (hJ (Submodule.mem_top : x ∈ (⊤ : Submodule ℝ L)))
  | add x y hx hy => exact W.add_mem hx hy

set_option backward.isDefEq.respectTransparency false in
/-- Every complex root is the extension of a real root if the real adjoint
root spaces are ordinary weight spaces. -/
theorem exists_real_root_of_complexified_root_of_rootSpace_eq_weightSpace
    [FiniteDimensional ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (hweight : ∀ r, rootSpace a r = weightSpace L r) :
    let b := complexifiedLieSubalgebra a
    letI : b.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
    ∀ β : b.root, ∃ α : a.root, (β.1 : b → ℂ) = complexifiedRootFunctional a (α.1 : a → ℝ) := by
  classical
  intro b β
  let hb : b.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  let q (r : Weight ℝ a L) := complexifiedRootFunctional a (r : a → ℝ)
  let T : LieSubmodule ℂ b (ℂ ⊗[ℝ] L) := ⨆ r : Weight ℝ a L, rootSpace b (q r)
  let J := TensorProduct.mk ℝ ℂ L 1
  have hSpan : ⨆ r : Weight ℝ a L, (rootSpace a (r : a → ℝ)).toSubmodule = ⊤ := by
    rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top']
    rfl
  have hPre : (⊤ : Submodule ℝ L) ≤ (T.toSubmodule.restrictScalars ℝ).comap J := by
    rw [← hSpan]
    apply iSup_le
    intro r x hx
    change J x ∈ T
    exact (le_iSup (fun s : Weight ℝ a L ↦ rootSpace b (q s)) r)
      (weightSpace_le_genWeightSpace _ _
        (one_tmul_mem_complexified_weightSpace a _ (hweight _ ▸ hx)))
  have hTop : T = ⊤ := by
    suffices h : ∀ z, z ∈ T from top_unique fun z _ ↦ h z
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact T.zero_mem
    | tmul s x =>
      rw [TensorProduct.tmul_eq_smul_one_tmul]
      exact T.smul_mem s (hPre (Submodule.mem_top : x ∈ (⊤ : Submodule ℝ L)))
    | add u v hu hv => exact T.add_mem hu hv
  obtain ⟨r, hr⟩ : ∃ r : Weight ℝ a L, q r = (β.1 : b → ℂ) := by
    by_contra! h
    have hle : T ≤ ⨆ (s : b → ℂ) (_ : s ≠ (β.1 : b → ℂ)), rootSpace b s :=
      iSup_le fun r ↦ le_iSup_of_le (q r) (le_iSup_of_le (h r) le_rfl)
    have hd := (iSupIndep_genWeightSpace ℂ b (ℂ ⊗[ℝ] L) (β.1 : b → ℂ)).mono_right hle
    rw [hTop] at hd
    exact β.1.genWeightSpace_ne_bot' (disjoint_self.mp (hd.mono_right le_top))
  have hr₀ : r.IsNonZero := by
    intro hz
    apply b.isNonZero_coe_root β
    change (β.1 : b → ℂ) = 0
    rw [← hr]
    funext z
    simp [q, complexifiedRootFunctional, show (r : a → ℝ) = 0 from hz]
  exact ⟨⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀⟩⟩, hr.symm⟩

set_option backward.isDefEq.respectTransparency false in
theorem exists_real_root_of_complexified_root
    [FiniteDimensional ℝ L] [IsKilling ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L] :
    let b := complexifiedLieSubalgebra a
    letI : b.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
    ∀ β : b.root, ∃ α : a.root, (β.1 : b → ℂ) = complexifiedRootFunctional a (α.1 : a → ℝ) := by
  apply exists_real_root_of_complexified_root_of_rootSpace_eq_weightSpace a
  intro r
  exact le_antisymm
    (fun x hx ↦ (mem_weightSpace _ _).mpr (IsKilling.lie_eq_smul_of_mem_rootSpace hx))
    (weightSpace_le_genWeightSpace L r)

set_option backward.isDefEq.respectTransparency false in
/-- Every root of an automorphic image of a complexified split Cartan,
when pulled back to that Cartan, is the complex extension of a real root.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_real_root_of_cayleyCartan_root
    [FiniteDimensional ℝ L] [IsKilling ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (c : (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L)) :
    let aC := complexifiedLieSubalgebra a
    letI : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
    let bC := aC.map c.toLieHom
    letI : bC.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
    ∀ β : bC.root, ∃ α : a.root, ∀ v : a, ∀ hv : (1 : ℂ) ⊗ₜ[ℝ] (v : L) ∈ aC,
      β.1 (aC.equivMapOfInjective (f := c.toLieHom) c.injective ⟨_, hv⟩) = (α.1 v : ℂ) := by
  intro aC bC β
  let haC : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  let hbC : bC.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
  let hK : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
  let e := aC.equivMapOfInjective (f := c.toLieHom) c.injective
  let q : aC → ℂ := fun z ↦ β.1 (e z)
  obtain ⟨x, hx, hx₀⟩ := β.1.exists_ne_zero
  have hy : c.symm x ∈ rootSpace aC q := by
    apply weightSpace_le_genWeightSpace
    apply (mem_weightSpace q _).mpr
    intro z
    change ⁅(z : ℂ ⊗[ℝ] L), c.symm x⁆ = q z • c.symm x
    apply c.injective
    change c ⁅(z : ℂ ⊗[ℝ] L), c.symm x⁆ = c (q z • c.symm x)
    rw [c.map_lie, map_smul, c.apply_symm_apply]
    exact IsKilling.lie_eq_smul_of_mem_rootSpace hx (e z)
  have hne : c.symm x ≠ 0 := fun hz ↦ hx₀ (c.symm.injective (hz.trans c.symm.map_zero.symm))
  let r : Weight ℂ aC (ℂ ⊗[ℝ] L) :=
    ⟨q, fun h ↦ hne (by simpa only [h, LieSubmodule.mem_bot] using hy)⟩
  have hr : r.IsNonZero := by
    intro hz
    apply bC.isNonZero_coe_root β
    funext z
    obtain ⟨v, rfl⟩ := e.surjective z
    exact congrFun hz v
  let αC : aC.root := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
  obtain ⟨α, hα⟩ := exists_real_root_of_complexified_root a αC
  exact ⟨α, fun v hv ↦ (congrFun hα ⟨_, hv⟩).trans
    (complexifiedRootFunctional_one_tmul a (α.1 : a →ₗ[ℝ] ℝ) v hv)⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- A normalized real split-root triple remains a root triple in the
complexified Cartan. Its diagonal member is the canonical complex coroot.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_complexified_root_of_sl2Triple
    [FiniteDimensional ℝ L] [IsKilling ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (α : a.root) (X Y : L)
    (hX : X ∈ rootSpace a (α.1 : a → ℝ))
    (hY : Y ∈ rootSpace a (-(α.1 : a → ℝ)))
    (ht : IsSl2Triple ((IsKilling.coroot α.1 : a) : L) X Y) :
    let b := complexifiedLieSubalgebra a
    letI : b.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
    letI : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
    ∃ β : b.root,
      (∀ v : a, ∀ hv : (1 : ℂ) ⊗ₜ[ℝ] (v : L) ∈ b, β.1 ⟨_, hv⟩ = (α.1 v : ℂ)) ∧
      (1 : ℂ) ⊗ₜ[ℝ] X ∈ rootSpace b (β.1 : b → ℂ) ∧
      (1 : ℂ) ⊗ₜ[ℝ] Y ∈ rootSpace b (-(β.1 : b → ℂ)) ∧
      ((IsKilling.coroot β.1 : b) : ℂ ⊗[ℝ] L) =
        (1 : ℂ) ⊗ₜ[ℝ] ((IsKilling.coroot α.1 : a) : L) ∧
      IsSl2Triple ((IsKilling.coroot β.1 : b) : ℂ ⊗[ℝ] L)
        ((1 : ℂ) ⊗ₜ[ℝ] X) ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
  intro b
  let hb : b.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  let hK : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
  let H : a := IsKilling.coroot α.1
  let q := complexifiedRootFunctional a (α.1 : a → ℝ)
  have hq (v : a) (hv : (1 : ℂ) ⊗ₜ[ℝ] (v : L) ∈ b) :
      q ⟨_, hv⟩ = (α.1 v : ℂ) :=
    complexifiedRootFunctional_one_tmul a (α.1 : a →ₗ[ℝ] ℝ) v hv
  have hx : (1 : ℂ) ⊗ₜ[ℝ] X ∈ rootSpace b q :=
    one_tmul_mem_complexified_rootSpace a _ hX
  have hy : (1 : ℂ) ⊗ₜ[ℝ] Y ∈ rootSpace b (-q) := by
    convert one_tmul_mem_complexified_rootSpace a _ hY using 2
    funext z
    simp [q, complexifiedRootFunctional, Pi.neg_apply, neg_mul, add_comm]
  let β₀ : Weight ℂ b (ℂ ⊗[ℝ] L) := ⟨q, fun h ↦ ht.e_ne_zero
    (one_tmul_injective (by simpa only [h, LieSubmodule.mem_bot, TensorProduct.tmul_zero] using hx))⟩
  have hβ₀ : β₀.IsNonZero := by
    intro hz
    have hH : (1 : ℂ) ⊗ₜ[ℝ] (H : L) ∈ b := ⟨(1 : ℂ) ⊗ₜ[ℝ] H, rfl⟩
    have hzH : q ⟨_, hH⟩ = 0 := congrFun hz ⟨_, hH⟩
    rw [hq, IsKilling.root_apply_coroot (a.isNonZero_coe_root α)] at hzH
    norm_num at hzH
  let β : b.root := ⟨β₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ₀⟩⟩
  let j := TensorProduct.mk ℝ ℂ L 1
  have ht' : IsSl2Triple (j H) (j X) (j Y) := by
    refine ⟨fun hz ↦ ht.h_ne_zero (one_tmul_injective
      (show j H = j 0 by rw [hz, map_zero])), ?_, ?_, ?_⟩
    · change ⁅(1 : ℂ) ⊗ₜ[ℝ] X, (1 : ℂ) ⊗ₜ[ℝ] Y⁆ = j H
      rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, ht.lie_e_f]
      rfl
    · change ⁅(1 : ℂ) ⊗ₜ[ℝ] (H : L), (1 : ℂ) ⊗ₜ[ℝ] X⁆ = 2 • j X
      rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, ht.lie_h_e_nsmul]
      exact map_nsmul j 2 X
    · change ⁅(1 : ℂ) ⊗ₜ[ℝ] (H : L), (1 : ℂ) ⊗ₜ[ℝ] Y⁆ = -(2 • j Y)
      rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, ht.lie_h_f_nsmul]
      exact (j.map_neg (2 • Y)).trans (congrArg Neg.neg (map_nsmul j 2 Y))
  have hc : j H = ((IsKilling.coroot β.1 : b) : ℂ ⊗[ℝ] L) :=
    ht'.h_eq_coroot hβ₀ hx hy
  exact ⟨β, hq, hx, hy, hc.symm, hc ▸ ht'⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- After the Cayley transform at a normalized real split root, the
canonical coroot of the transported root is the imaginary multiple of
the original compact generator. The root is imaginary and noncompact
for the complex-linear extension of the Cartan involution.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_noncompact_imaginaryCoroot_of_real_cayley
    [FiniteDimensional ℝ L] [IsKilling ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (α : a.root) (X Y : L)
    (hX : X ∈ rootSpace a (α.1 : a → ℝ))
    (hY : Y ∈ rootSpace a (-(α.1 : a → ℝ)))
    (ht : IsSl2Triple ((IsKilling.coroot α.1 : a) : L) X Y)
    (θ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ v : a, θ (v : L) = -(v : L))
    (hθX : θ X = -Y) (hθY : θ Y = -X) :
    letI : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
    ∃ c : (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L),
      let b := (complexifiedLieSubalgebra a).map c.toLieHom
      ∃ hb : b.IsCartanSubalgebra, letI := hb
        ∃ β : b.root,
          (∀ v : a, ∀ hv : (1 : ℂ) ⊗ₜ[ℝ] (v : L) ∈ complexifiedLieSubalgebra a,
            β.1 ((complexifiedLieSubalgebra a).equivMapOfInjective
              (f := c.toLieHom) c.injective ⟨_, hv⟩) = (α.1 v : ℂ)) ∧
          ((IsKilling.coroot β.1 : b) : ℂ ⊗[ℝ] L) = Complex.I ⊗ₜ[ℝ] (X - Y) ∧
          (∀ z : b, ∃ z' : b, complexificationLieEquiv θ (z : ℂ ⊗[ℝ] L) =
            (z' : ℂ ⊗[ℝ] L) ∧ β.1 z' = β.1 z) ∧
          (∀ z ∈ rootSpace b (β.1 : b → ℂ), complexificationLieEquiv θ z = -z) := by
  let aC := complexifiedLieSubalgebra a
  let haC : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  let hK : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
  let hQ : LieAlgebra ℚ (ℂ ⊗[ℝ] L) :=
    LieAlgebra.RestrictScalars.lieAlgebra ℚ ℂ (ℂ ⊗[ℝ] L)
  let θC := complexificationLieEquiv θ
  have hθC (z : aC) : θC (z : ℂ ⊗[ℝ] L) = -(z : ℂ ⊗[ℝ] L) := by
    obtain ⟨hr, hi⟩ := (mem_complexifiedLieSubalgebra_iff a z).mp z.property
    have hu := ha ⟨_, hr⟩
    have hv := ha ⟨_, hi⟩
    rw [complexification_eq_parts (z : ℂ ⊗[ℝ] L)]
    simp only [θC, map_add, complexificationLieEquiv_tmul, hu, hv, TensorProduct.tmul_neg,
      neg_add_rev, add_comm]
  obtain ⟨αC, hαC, hx, hy, _, htriple⟩ := exists_complexified_root_of_sl2Triple a α X Y hX hY ht
  obtain ⟨c, hb, β, hβ, hcoroot, hImag, hNC⟩ := exists_noncompact_imaginaryCoroot_of_cayley
    aC αC _ _ hx hy htriple θC hθC
    (by simp only [θC, complexificationLieEquiv_tmul, hθX, TensorProduct.tmul_neg])
    (by simp only [θC, complexificationLieEquiv_tmul, hθY, TensorProduct.tmul_neg])
  refine ⟨c, hb, β, fun v hv ↦ (hβ ⟨_, hv⟩).trans (hαC v hv), hcoroot.trans ?_, hImag, hNC⟩
  rw [← TensorProduct.tmul_sub, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

set_option backward.isDefEq.respectTransparency false in
/-- A complex rank-one triple with conjugate upper and lower vectors in the
minus-one eigenspace of the involution gives a real split rank-one triple.
The difference of its real root vectors is the original compact direction.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_real_sl2Triple_of_conjugate_complex_sl2Triple
    (θ : L ≃ₗ⁅ℝ⁆ L) (u v Z : L) (hu : θ u = -u) (hv : θ v = -v)
    (ht : IsSl2Triple (Complex.I ⊗ₜ[ℝ] Z)
      ((1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v)
      ((1 : ℂ) ⊗ₜ[ℝ] u - Complex.I ⊗ₜ[ℝ] v)) :
    ∃ X Y : L, IsSl2Triple ((2 : ℝ) • u) X Y ∧ θ X = -Y ∧ X - Y = Z := by
  have hb := ht.lie_e_f
  simp only [lie_sub, add_lie, LieAlgebra.ExtendScalars.bracket_tmul, mul_one, one_mul,
    lie_self, zero_add, add_zero] at hb
  have hb' : ⁅v, u⁆ - ⁅u, v⁆ = Z := by
    simpa [complexificationPart_tmul] using congrArg (complexificationPart Complex.imLm) hb
  have hUV : ⁅u, v⁆ = (-1 / 2 : ℝ) • Z := by
    rw [← lie_skew v u] at hb'
    rw [← hb']
    module
  have hZu := ht.lie_h_e_smul ℂ
  simp only [lie_add, LieAlgebra.ExtendScalars.bracket_tmul, mul_one, Complex.I_mul_I,
    smul_add, TensorProduct.smul_tmul', smul_eq_mul, mul_one] at hZu
  have hZu' := congrArg (complexificationPart Complex.imLm) hZu
  have hZv' := congrArg (complexificationPart Complex.reLm) hZu
  have hZuv : ⁅Z, u⁆ = (2 : ℝ) • v := by
    simpa [complexificationPart_tmul, Complex.mul_im] using hZu'
  have hZvu : ⁅Z, v⁆ = (-2 : ℝ) • u := by
    have hs : -⁅Z, v⁆ = (2 : ℝ) • u := by
      simpa [complexificationPart_tmul, Complex.mul_re] using hZv'
    simpa using congrArg Neg.neg hs
  have hθZ : θ Z = Z := by
    rw [← hb', map_sub, θ.map_lie, θ.map_lie, hu, hv, neg_lie, lie_neg, neg_neg,
      neg_lie, lie_neg, neg_neg]
  let X := -v + (1 / 2 : ℝ) • Z
  let Y := -v - (1 / 2 : ℝ) • Z
  have hu0 : u ≠ 0 := by
    intro h0
    have hv0 : v = 0 := by
      rw [h0, lie_zero, eq_comm, smul_eq_zero] at hZuv
      exact hZuv.resolve_left (by norm_num)
    apply ht.e_ne_zero
    simp [h0, hv0]
  refine ⟨X, Y, ⟨smul_ne_zero (by norm_num) hu0, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have huv : ⁅v, Z⁆ = (2 : ℝ) • u := by
      rw [← lie_skew, hZvu, neg_smul, neg_neg]
    dsimp only [X, Y]
    simp only [lie_sub, add_lie, neg_lie, lie_neg, lie_self, neg_zero, zero_add,
      smul_lie, lie_smul, hZvu, huv]
    module
  · have huz : ⁅u, Z⁆ = (-2 : ℝ) • v := by rw [← lie_skew, hZuv, neg_smul]
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    change ⁅(2 : ℝ) • u, X⁆ = (2 : ℝ) • X
    dsimp only [X]
    simp only [smul_lie, lie_add, lie_neg, lie_smul, hUV, huz]
    module
  · have huz : ⁅u, Z⁆ = (-2 : ℝ) • v := by rw [← lie_skew, hZuv, neg_smul]
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← neg_smul]
    change ⁅(2 : ℝ) • u, Y⁆ = (-2 : ℝ) • Y
    dsimp only [Y]
    simp only [smul_lie, lie_sub, lie_neg, lie_smul, hUV, huz]
    module
  · dsimp only [X, Y]
    rw [map_add, map_neg, hv, neg_neg, map_smul, hθZ]
    abel
  · dsimp only [X, Y]
    module

set_option backward.isDefEq.respectTransparency false in
/-- If a real diagonal is conjugate over the complexification to an element
whose upper adjoint eigenspace is one-dimensional, then its real upper
eigenvectors are proportional over the reals.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_real_smul_of_complex_ad_eigenspace
    (H X Y : L) (hX : X ≠ 0) (hx : ⁅H, X⁆ = (2 : ℝ) • X)
    (hy : ⁅H, Y⁆ = (2 : ℝ) • Y)
    (T : ℂ ⊗[ℝ] L) (c : (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L))
    (hc : c T = (1 : ℂ) ⊗ₜ[ℝ] H)
    (hline : Module.finrank ℂ ((LieAlgebra.ad ℂ (ℂ ⊗[ℝ] L) T).eigenspace 2) = 1) :
    ∃ r : ℝ, r • X = Y := by
  let N := (LieAlgebra.ad ℂ (ℂ ⊗[ℝ] L) T).eigenspace 2
  have hmem (W : L) (hw : ⁅H, W⁆ = (2 : ℝ) • W) :
      c.symm ((1 : ℂ) ⊗ₜ[ℝ] W) ∈ N := by
    apply Module.End.mem_eigenspace_iff.mpr
    apply c.injective
    change c ⁅T, c.symm ((1 : ℂ) ⊗ₜ[ℝ] W)⁆ =
      c ((2 : ℂ) • c.symm ((1 : ℂ) ⊗ₜ[ℝ] W))
    rw [c.map_lie, c.apply_symm_apply, map_smul, c.apply_symm_apply, hc,
      LieAlgebra.ExtendScalars.bracket_tmul, mul_one, hw, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul']
    norm_num [TensorProduct.smul_tmul']
  let e : N := ⟨_, hmem X hx⟩
  have he : e ≠ 0 := by
    intro hz
    apply hX
    apply one_tmul_injective
    have hz' : c.symm ((1 : ℂ) ⊗ₜ[ℝ] X) = 0 := congrArg Subtype.val hz
    simpa using congrArg c hz'
  obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' e he).mp hline (⟨_, hmem Y hy⟩ : N)
  have hr' : r • c.symm ((1 : ℂ) ⊗ₜ[ℝ] X) = c.symm ((1 : ℂ) ⊗ₜ[ℝ] Y) :=
    congrArg Subtype.val hr
  have hr'' : r ⊗ₜ[ℝ] X = (1 : ℂ) ⊗ₜ[ℝ] Y := by
    simpa [TensorProduct.smul_tmul'] using congrArg c hr'
  have hreal : r.re • X = Y := by
    simpa [complexificationPart_tmul] using congrArg (complexificationPart Complex.reLm) hr''
  exact ⟨r.re, hreal⟩

set_option backward.isDefEq.respectTransparency false in
/-- If a root takes purely imaginary values on the real Cartan, conjugation
over the real Lie algebra carries its root vectors to the opposite root
space. The vectors are expressed by their real and imaginary parts.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem conjugate_parts_mem_opposite_rootSpace
    [FiniteDimensional ℝ L] [IsKilling ℂ (ℂ ⊗[ℝ] L)]
    (b : LieSubalgebra ℝ L) [(complexifiedLieSubalgebra b).IsCartanSubalgebra]
    (β : (complexifiedLieSubalgebra b).root)
    (himag : ∀ (t : b) (ht : (1 : ℂ) ⊗ₜ[ℝ] (t : L) ∈ complexifiedLieSubalgebra b),
      (β.1 ⟨_, ht⟩).re = 0)
    (u v : L)
    (hE : (1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v ∈
      rootSpace (complexifiedLieSubalgebra b) (β.1 : _ → ℂ)) :
    (1 : ℂ) ⊗ₜ[ℝ] u - Complex.I ⊗ₜ[ℝ] v ∈
      rootSpace (complexifiedLieSubalgebra b) (-(β.1 : _ → ℂ)) := by
  let B := complexifiedLieSubalgebra b
  let F := (1 : ℂ) ⊗ₜ[ℝ] u - Complex.I ⊗ₜ[ℝ] v
  let f : B →ₗ[ℂ] (ℂ ⊗[ℝ] L) :=
    -((LieAlgebra.ad ℂ (ℂ ⊗[ℝ] L) F).comp B.incl.toLinearMap) +
      (β.1 : B →ₗ[ℂ] ℂ).smulRight F
  have hf (z : B) : f z = ⁅(z : ℂ ⊗[ℝ] L), F⁆ + β.1 z • F := by
    change -⁅F, (z : ℂ ⊗[ℝ] L)⁆ + β.1 z • F = _
    rw [lie_skew]
  have hf0 : f = 0 := by
    apply complexifiedLieSubalgebra_linearMap_eq_zero_of_one_tmul b
    intro t ht
    let z : B := ⟨_, ht⟩
    let q := β.1 z
    have hre : q.re = 0 := himag t ht
    have h := IsKilling.lie_eq_smul_of_mem_rootSpace hE z
    change ⁅(1 : ℂ) ⊗ₜ[ℝ] (t : L), (1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v⁆ =
      q • ((1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v) at h
    have hpart (p : ℂ →ₗ[ℝ] ℝ) (w : ℂ ⊗[ℝ] L) :
        complexificationPart p ⁅(1 : ℂ) ⊗ₜ[ℝ] (t : L), w⁆ =
          ⁅(t : L), complexificationPart p w⁆ := by
      rw [← lie_skew, map_neg, complexificationPart_lie_one_tmul, lie_skew]
    have hu : ⁅(t : L), u⁆ = -q.im • v := by
      simpa [hpart, complexificationPart_tmul, smul_add, TensorProduct.smul_tmul',
        Complex.mul_re, hre] using congrArg (complexificationPart Complex.reLm) h
    have hv : ⁅(t : L), v⁆ = q.im • u := by
      simpa [hpart, complexificationPart_tmul, smul_add, TensorProduct.smul_tmul',
        Complex.mul_im, hre] using congrArg (complexificationPart Complex.imLm) h
    change f z = 0
    rw [hf]
    let w := ⁅(z : ℂ ⊗[ℝ] L), F⁆ + β.1 z • F
    change w = 0
    have hwre : complexificationPart Complex.reLm w = 0 := by
      change complexificationPart Complex.reLm
        (⁅(1 : ℂ) ⊗ₜ[ℝ] (t : L), F⁆ + q • F) = 0
      rw [map_add, hpart]
      simp [F, smul_sub, TensorProduct.smul_tmul', complexificationPart_tmul, Complex.mul_re,
        hre, hu]
    have hwim : complexificationPart Complex.imLm w = 0 := by
      change complexificationPart Complex.imLm
        (⁅(1 : ℂ) ⊗ₜ[ℝ] (t : L), F⁆ + q • F) = 0
      rw [map_add, hpart]
      simp [F, smul_sub, TensorProduct.smul_tmul', complexificationPart_tmul, Complex.mul_im,
        hre, hv]
    rw [complexification_eq_parts w, hwre, hwim]
    simp
  apply weightSpace_le_genWeightSpace (ℂ ⊗[ℝ] L) _
  apply (mem_weightSpace _ _).mpr
  intro z
  have hz : f z = 0 := by rw [hf0, LinearMap.zero_apply]
  rw [hf] at hz
  change ⁅(z : ℂ ⊗[ℝ] L), F⁆ = (-β.1 z) • F
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left hz

set_option backward.isDefEq.respectTransparency false in
/-- Every root of the actual complexified split Cartan restricts to a real
root on the original real tensor generators. -/
theorem exists_real_root_on_complexified_cartan
    [FiniteDimensional ℝ L] [IsKilling ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L] :
    let b := complexifiedLieSubalgebra a
    letI : b.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
    ∀ β : b.root, ∃ α : a.root, ∀ X : a,
      ∀ hX : (1 : ℂ) ⊗ₜ[ℝ] (X : L) ∈ b, β.1 ⟨_, hX⟩ = (α.1 X : ℂ) := by
  intro b β
  let hb : b.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  obtain ⟨α, hα⟩ := exists_real_root_of_complexified_root a β
  exact ⟨α, fun X hX ↦ (congrFun hα ⟨_, hX⟩).trans
    (complexifiedRootFunctional_one_tmul a (α.1 : a →ₗ[ℝ] ℝ) X hX)⟩

end Langlands.RealCoveringGroups
