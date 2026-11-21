import LanglandsLean.RepresentationTheory.RealCoveringGroups.OneSidedHarishChandraProjection
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Projection

/-!
# Simple-reflection comparison of Cartan evaluations

Relative PBW multiplication gives a linear projection with prescribed
character on the left Borel factor. Applying it to the successive powers
of a negative simple root vector gives equality of two Cartan evaluations
at the integral parameters of the corresponding reflection. Polynomial
interpolation gives the equality at every complex value of the coroot.

Home node: `unitary_shimura.infinitesimal_character`.
-/

noncomputable section

open scoped TensorProduct
open LieAlgebra LieModule TauCeti.UniversalEnvelopingAlgebra

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "i" b => TauCeti.UniversalEnvelopingAlgebra.map ℂ (LieSubalgebra.incl b)
local notation "ev" d => UniversalEnvelopingAlgebra.lift ℂ d

/-- In a relative PBW decomposition, evaluation by a character on the left
factor is equivariant for multiplication by that factor and fixes the
right enveloping factor. -/
private theorem exists_enveloping_projection_of_left_character
    (b n : LieSubalgebra ℂ g) (hc : IsCompl b.toSubmodule n.toSubmodule)
    (χ : U b →ₐ[ℂ] ℂ) :
    ∃ L : U g →ₗ[ℂ] U n,
      (∀ c a, L ((i b) c * a) = χ c • L a) ∧
      (∀ a, L ((i n) a) = a) := by
  let e := LieSubalgebra.mulEquiv b n hc
  let L : U g →ₗ[ℂ] U n :=
    ((TensorProduct.lid ℂ (U n)).toLinearMap.comp
      (TensorProduct.map χ.toLinearMap (LinearMap.id : U n →ₗ[ℂ] U n))).comp e.symm.toLinearMap
  have hp (c : U b) (a : U n) : L ((i b) c * (i n) a) = χ c • a := by
    change TensorProduct.lid ℂ (U n)
      (TensorProduct.map χ.toLinearMap (LinearMap.id : U n →ₗ[ℂ] U n)
        (e.symm ((i b) c * (i n) a))) = _
    rw [LieSubalgebra.mulEquiv_symm_mul]
    simp
  refine ⟨L, ?_, ?_⟩
  · intro c a
    obtain ⟨t, rfl⟩ := e.surjective a
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul d v =>
        change L ((i b) c * ((i b) d * (i n) v)) = χ c • L ((i b) d * (i n) v)
        rw [← mul_assoc, ← map_mul, hp, hp, map_mul, mul_smul]
    | add x y hx hy => simp [mul_add, hx, hy, smul_add]
  · intro a
    simpa only [map_one, one_mul, one_smul] using hp 1 a

private theorem enveloping_power_ne_zero {l : Type*} [LieRing l] [LieAlgebra ℂ l]
    (x : l) (hx : x ≠ 0) (m : ℕ) : (ι x) ^ m ≠ 0 := by
  classical
  have hli : LinearIndepOn ℂ id ({x} : Set l) :=
    (linearIndepOn_singleton_iff ℂ).mpr hx
  let j : hli.extend (Set.subset_univ _) := ⟨x, hli.subset_extend _ (by simp)⟩
  let b := Module.Basis.extend hli
  let : LinearOrder (hli.extend (Set.subset_univ _)) := IsWellOrder.linearOrder WellOrderingRel
  have he : b j = x := Module.Basis.extend_apply_self hli j
  rw [← he, ← b.pbwBasis_single]
  exact b.pbwBasis.ne_zero _

private theorem cartan_evaluation_mul_of_positive_congruence
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (h p : LieSubalgebra ℂ g) (χh : h →ₗ⁅ℂ⁆ ℂ) (L : U g →ₗ[ℂ] V)
    (hLh : ∀ (T : h) a, L (ι (T : g) * a) = χh T • L a)
    (hLp : ∀ (X : p) a, L (ι (X : g) * a) = 0)
    (z : U g) (u : U h)
    (hz : z - (i h) u ∈ Submodule.span ℂ {a : U g | ∃ (X : p) (v : U g), a = ι (X : g) * v})
    (a : U g) : L (z * a) = (ev χh) u • L a := by
  let A : U g →ₐ[ℂ] Module.End ℂ (U g) := Algebra.lsmul ℂ ℂ (U g)
  let d : g →ₗ⁅ℂ⁆ Module.End ℂ (U g) := A.toLieHom.comp ι
  have he : (ev d) = A := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    exact UniversalEnvelopingAlgebra.lift_ι_apply ℂ d X
  have hval := enveloping_evaluation_of_positive_congruence h p d L χh
    (fun X a ↦ hLp X a) (fun T a ↦ hLh T a) z u hz a
  rw [he] at hval
  exact hval

/-- For one simple reflection, the two Cartan evaluations agree at the
integral parameters where the negative simple-root power is singular. The
subspace S is the sum of the other positive root spaces, and its bracket
with the negative simple root vector stays in S. -/
private theorem cartan_evaluations_eq_of_rankOne_integral
    (h p b n : LieSubalgebra ℂ g) (hb : h ≤ b) (hp : p ≤ b)
    (hc : IsCompl b.toSubmodule n.toSubmodule)
    (H : h) (E : p) (F : n) (hF : F ≠ 0)
    (α : h →ₗ[ℂ] ℂ) (hα : α H = 2)
    (hFE : ⁅(F : g), (E : g)⁆ = -(H : g))
    (hFT : ∀ T : h, ⁅(F : g), (T : g)⁆ = α T • (F : g))
    (S : Submodule ℂ g) (hS : S ≤ p.toSubmodule)
    (hspan : p.toSubmodule ≤ ℂ ∙ (E : g) ⊔ S)
    (hFS : ∀ X ∈ S, ⁅(F : g), X⁆ ∈ S)
    (χh χh' : h →ₗ⁅ℂ⁆ ℂ) (κ : b →ₗ⁅ℂ⁆ ℂ)
    (hκh : ∀ T : h, κ ⟨T, hb T.property⟩ = χh T)
    (hκp : ∀ X : p, κ ⟨X, hp X.property⟩ = 0)
    (m : ℕ) (hχh : χh H = -(m : ℂ))
    (hχh' : ∀ T : h, χh' T = χh T + ((m + 1 : ℕ) : ℂ) * α T)
    (z : Subalgebra.center ℂ (U g)) (u : U h)
    (hz : (z : U g) - (i h) u ∈
      Submodule.span ℂ {a : U g | ∃ (X : p) (v : U g), a = ι (X : g) * v}) :
    (ev χh) u = (ev χh') u := by
  obtain ⟨L, hL, hLn⟩ := exists_enveloping_projection_of_left_character b n hc (ev κ)
  have hLh (T : h) (a : U g) : L (ι (T : g) * a) = χh T • L a := by
    simpa only [TauCeti.UniversalEnvelopingAlgebra.map_ι, LieSubalgebra.coe_incl,
      UniversalEnvelopingAlgebra.lift_ι_apply, hκh] using hL (ι (⟨T, hb T.property⟩ : b)) a
  have hLp (X : p) (a : U g) : L (ι (X : g) * a) = 0 := by
    simpa only [TauCeti.UniversalEnvelopingAlgebra.map_ι, LieSubalgebra.coe_incl,
      UniversalEnvelopingAlgebra.lift_ι_apply, hκp, zero_smul] using
        hL (ι (⟨X, hp X.property⟩ : b)) a
  let f : U g := ι (F : g)
  let Lk (k : ℕ) : U g →ₗ[ℂ] U n := L.comp (LinearMap.mulLeft ℂ (f ^ k))
  have hzero (a : U g) : Lk 0 a = L a := by simp [Lk]
  have hstep (k : ℕ) (a : U g) : Lk (k + 1) a = Lk k (f * a) := by
    simp [Lk, pow_succ]
  have hcomm (X : g) : f * ι X = ι X * f + ι ⁅(F : g), X⁆ := by
    have he := mul_sub_mul_eq_map_ι_lie (AlgHom.id ℂ (U g)) (F : g) X
    exact sub_eq_iff_eq_add'.mp (by simpa only [AlgHom.id_apply, f] using he)
  have hcartan (k : ℕ) (T : h) (a : U g) :
      Lk k (ι (T : g) * a) = (χh T + (k : ℂ) * α T) • Lk k a := by
    induction k generalizing a with
    | zero => simpa only [hzero, Nat.cast_zero, zero_mul, add_zero] using hLh T a
    | succ k ih =>
        calc
          Lk (k + 1) (ι (T : g) * a) =
              Lk k (ι (T : g) * (f * a)) + α T • Lk k (f * a) := by
                rw [hstep, ← mul_assoc, hcomm, hFT, map_smul, add_mul, smul_mul_assoc,
                  map_add, map_smul, mul_assoc]
          _ = (χh T + ((k + 1 : ℕ) : ℂ) * α T) • Lk (k + 1) a := by
                rw [ih, ← add_smul, ← hstep]
                congr 1
                push_cast
                ring
  have hkillS (k : ℕ) (X : g) (hX : X ∈ S) (a : U g) :
      Lk k (ι X * a) = 0 := by
    induction k generalizing X a with
    | zero => simpa only [hzero] using hLp ⟨X, hS hX⟩ a
    | succ k ih =>
        rw [hstep, ← mul_assoc, hcomm, add_mul, map_add, mul_assoc,
          ih X hX, ih _ (hFS X hX), add_zero]
  have hrec (k : ℕ) (a : U g) :
      Lk (k + 1) (ι (E : g) * a) =
        (-((k + 1 : ℕ) : ℂ) * (χh H + (k : ℂ))) • Lk k a := by
    have hEF (j : ℕ) (v : U g) :
        Lk (j + 1) (ι (E : g) * v) =
          Lk j (ι (E : g) * (f * v)) - Lk j (ι (H : g) * v) := by
      rw [hstep, ← mul_assoc, hcomm, hFE, map_neg, add_mul, neg_mul, map_add, map_neg,
        mul_assoc, sub_eq_add_neg]
    induction k generalizing a with
    | zero =>
        rw [hEF, hzero, hLp E, zero_sub, hcartan, Nat.cast_zero, zero_mul, add_zero]
        simp
    | succ k ih =>
        rw [hEF, ih, hcartan, hα, ← hstep, ← sub_smul]
        congr 1
        push_cast
        ring
  have hkillE (a : U g) : Lk (m + 1) (ι (E : g) * a) = 0 := by
    rw [hrec, hχh, neg_add_cancel, mul_zero, zero_smul]
  have hkill (X : p) (a : U g) : Lk (m + 1) (ι (X : g) * a) = 0 := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp (hspan X.property)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [← hxy, map_add, map_smul, add_mul, smul_mul_assoc, map_add, map_smul,
      hkillE, hkillS _ _ hy, smul_zero, add_zero]
  have hnonzero : L (f ^ (m + 1)) ≠ 0 := by
    have hpower : (i n) ((ι F) ^ (m + 1)) = f ^ (m + 1) := by
      rw [map_pow, TauCeti.UniversalEnvelopingAlgebra.map_ι]
      rfl
    rw [← hpower, hLn]
    exact enveloping_power_ne_zero F hF _
  have ha := cartan_evaluation_mul_of_positive_congruence h p χh L hLh hLp
    (z : U g) u hz (f ^ (m + 1))
  have hb' := cartan_evaluation_mul_of_positive_congruence h p χh' (Lk (m + 1))
    (fun T a ↦ by rw [hcartan, hχh']) hkill (z : U g) u hz 1
  have hcentral := Subalgebra.mem_center_iff.mp z.property (f ^ (m + 1))
  have hscalar : (ev χh) u • L (f ^ (m + 1)) = (ev χh') u • L (f ^ (m + 1)) := by
    rw [← ha, ← hcentral]
    simpa only [Lk, LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_one] using hb'
  exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, hscalar, sub_self] :
    ((ev χh) u - (ev χh') u) • L (f ^ (m + 1)) = 0)).resolve_right hnonzero)


/-- Equality of Cartan evaluations at the nonpositive integral values of
one coroot implies equality under the corresponding affine reflection
at every complex value of that coroot. -/
private theorem cartan_evaluations_eq_of_integral_reflections
    {h : Type*} [LieRing h] [LieAlgebra ℂ h] [IsLieAbelian h]
    (H : h) (α : h →ₗ[ℂ] ℂ) (hα : α H = 2)
    (u : UniversalEnvelopingAlgebra ℂ h)
    (hint : ∀ (m : ℕ) (χ ψ : h →ₗ⁅ℂ⁆ ℂ),
      χ H = -(m : ℂ) →
      (∀ T : h, ψ T = χ T + ((m + 1 : ℕ) : ℂ) * α T) →
      UniversalEnvelopingAlgebra.lift ℂ χ u = UniversalEnvelopingAlgebra.lift ℂ ψ u)
    (χ ψ : h →ₗ⁅ℂ⁆ ℂ)
    (hψ : ∀ T : h, ψ T = χ T + (1 - χ H) * α T) :
    UniversalEnvelopingAlgebra.lift ℂ χ u = UniversalEnvelopingAlgebra.lift ℂ ψ u := by
  let χ₀ : h →ₗ[ℂ] ℂ := χ.toLinearMap - (χ H / 2) • α
  let C : ℂ →ₐ[ℂ] Polynomial ℂ := Algebra.ofId ℂ (Polynomial ℂ)
  let half : ℂ := 1 / 2
  let line (P : Polynomial ℂ) : h →ₗ⁅ℂ⁆ Polynomial ℂ :=
    { toLinearMap := C.toLinearMap.comp χ₀ + α.smulRight P
      map_lie' := by
        intro S T
        simp [trivial_lie_zero, LieRing.of_associative_ring_bracket, mul_comm] }
  let P := line (half • Polynomial.X)
  let Q := line (1 - half • Polynomial.X)
  let specialize (t : ℂ) (f : h →ₗ⁅ℂ⁆ Polynomial ℂ) : h →ₗ⁅ℂ⁆ ℂ :=
    (Polynomial.aeval t).toLieHom.comp f
  have hbase (T : h) : χ₀ T = χ T - (χ H / 2) * α T := rfl
  have hP (t : ℂ) (T : h) : specialize t P T = χ₀ T + α T * (t / 2) := by
    change Polynomial.aeval t (algebraMap ℂ (Polynomial ℂ) (χ₀ T) + α T • (half • Polynomial.X)) = _
    simp only [map_add, map_smul, AlgHom.commutes,
      Polynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, half]
    ring
  have hQ (t : ℂ) (T : h) : specialize t Q T = χ₀ T + α T * (1 - t / 2) := by
    change Polynomial.aeval t
      (algebraMap ℂ (Polynomial ℂ) (χ₀ T) + α T • (1 - half • Polynomial.X)) = _
    simp only [map_add, map_sub, map_smul, map_one, AlgHom.commutes,
      Polynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, half]
    ring
  have hPH (t : ℂ) : specialize t P H = t := by
    rw [hP, hbase, hα]
    ring
  have hQP (t : ℂ) (T : h) :
      specialize t Q T = specialize t P T + (1 - t) * α T := by
    rw [hQ, hP]
    ring
  have hLift (t : ℂ) (f : h →ₗ⁅ℂ⁆ Polynomial ℂ) :
      (Polynomial.aeval t).comp (UniversalEnvelopingAlgebra.lift ℂ f) =
        UniversalEnvelopingAlgebra.lift ℂ (specialize t f) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro T
    change Polynomial.aeval t (UniversalEnvelopingAlgebra.lift ℂ f
      (UniversalEnvelopingAlgebra.ι ℂ T)) =
        UniversalEnvelopingAlgebra.lift ℂ (specialize t f) (UniversalEnvelopingAlgebra.ι ℂ T)
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  have heval (t : ℂ) (f : h →ₗ⁅ℂ⁆ Polynomial ℂ) :
      Polynomial.eval t (UniversalEnvelopingAlgebra.lift ℂ f u) =
        UniversalEnvelopingAlgebra.lift ℂ (specialize t f) u :=
    AlgHom.congr_fun (hLift t f) u
  have hinj : Function.Injective (fun m : ℕ ↦ -(m : ℂ)) :=
    neg_injective.comp Nat.cast_injective
  have hpq : UniversalEnvelopingAlgebra.lift ℂ P u = UniversalEnvelopingAlgebra.lift ℂ Q u := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro t ⟨m, rfl⟩
    change Polynomial.eval (-(m : ℂ)) (UniversalEnvelopingAlgebra.lift ℂ P u) =
      Polynomial.eval (-(m : ℂ)) (UniversalEnvelopingAlgebra.lift ℂ Q u)
    rw [heval, heval]
    apply hint m _ _ (hPH _)
    intro T
    rw [hQP]
    push_cast
    ring
  have hc : specialize (χ H) P = χ := by
    apply LieHom.ext
    intro T
    rw [hP, hbase]
    ring
  have hd : specialize (χ H) Q = ψ := by
    apply LieHom.ext
    intro T
    rw [hQP, hc, hψ]
  have hr := congrArg (Polynomial.eval (χ H)) hpq
  rwa [heval, heval, hc, hd] at hr


/-- A character of an abelian Cartan factor extends to the sum of that
factor and a normalized positive subalgebra, with zero restriction to the
positive factor.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem exists_lieCharacter_of_cartan_sup_positive
    {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    (h p b : LieSubalgebra ℂ g) [IsLieAbelian h]
    (hhb : h ≤ b) (hpb : p ≤ b) (hsum : b.toSubmodule = h.toSubmodule ⊔ p.toSubmodule)
    (hdisj : Disjoint h.toSubmodule p.toSubmodule)
    (hnormal : ∀ (T : h) (X : p), ⁅(T : g), (X : g)⁆ ∈ p)
    (χ : h →ₗ⁅ℂ⁆ ℂ) :
    ∃ κ : b →ₗ⁅ℂ⁆ ℂ, (∀ T : h, κ (h.inclusion hhb T) = χ T) ∧
      ∀ X : p, κ (p.inclusion hpb X) = 0 := by
  let j := (h.inclusion hhb).toLinearMap
  let P := p.toSubmodule.comap b.incl.toLinearMap
  have hmem (x : b) : (x : g) ∈ h.toSubmodule ⊔ p.toSubmodule :=
    hsum ▸ x.property
  have hj : Function.Injective j := LieSubalgebra.inclusion_injective hhb
  have hc : IsCompl j.range P := by
    constructor
    · apply Submodule.disjoint_def.mpr
      rintro _ ⟨T, rfl⟩ hT
      apply Subtype.ext
      exact Submodule.disjoint_def.mp hdisj (T : g) T.property hT
    · apply codisjoint_iff.mpr
      apply top_unique
      intro x _
      obtain ⟨T, hT, X, hX, he⟩ := Submodule.mem_sup.mp (hmem x)
      let t : h := ⟨T, hT⟩
      let v : b := ⟨X, hpb hX⟩
      refine Submodule.mem_sup.mpr ⟨j t, ⟨t, rfl⟩, v, hX, ?_⟩
      exact Subtype.ext he
  let q := LinearMap.linearProjOfIsCompl P j hj hc
  have hq (X : b) (hX : (X : g) ∈ p) : q X = 0 :=
    LinearMap.linearProjOfIsCompl_apply_right' P j hj hc X hX
  have hbr (X Y : b) : (⁅X, Y⁆ : b).val ∈ p := by
    obtain ⟨A, hA, B, hB, he⟩ := Submodule.mem_sup.mp (hmem X)
    obtain ⟨C, hC, D, hD, hf⟩ := Submodule.mem_sup.mp (hmem Y)
    have hzero : ⁅A, C⁆ = 0 := by
      have ht := trivial_lie_zero h h (⟨A, hA⟩ : h) ⟨C, hC⟩
      exact congrArg Subtype.val ht
    have hAD : ⁅A, D⁆ ∈ p := hnormal ⟨A, hA⟩ ⟨D, hD⟩
    have hBC : ⁅B, C⁆ ∈ p := by
      rw [← lie_skew]
      exact p.neg_mem (hnormal ⟨C, hC⟩ ⟨B, hB⟩)
    change ⁅(X : g), (Y : g)⁆ ∈ p
    rw [← he, ← hf, add_lie, lie_add, lie_add, hzero, zero_add]
    exact p.add_mem hAD (p.add_mem hBC (p.lie_mem hB hD))
  let κ : b →ₗ⁅ℂ⁆ ℂ :=
    { toLinearMap := χ.toLinearMap.comp q
      map_lie' := by
        intro X Y
        change χ (q ⁅X, Y⁆) = ⁅χ (q X), χ (q Y)⁆
        rw [hq _ (hbr X Y), map_zero, LieRing.of_associative_ring_bracket, mul_comm, sub_self] }
  refine ⟨κ, ?_, ?_⟩
  · intro T
    change χ (q (j T)) = χ T
    rw [LinearMap.linearProjOfIsCompl_apply_left]
  · intro X
    change χ (q (p.inclusion hpb X)) = 0
    rw [hq _ X.property, map_zero]


/-- A positive root which is not a sum of positive roots has a normalized
rank-one triple. Its negative root vector preserves the sum of all the
other positive root spaces under the bracket.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem exists_rankOne_data_of_positive_simple_root
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H₀ : h)
    (hreg : ∀ β : h.root, (β.1 H₀).re ≠ 0)
    (α : h.root) (hpos : 0 < (α.1 H₀).re)
    (hsimple : ∀ β γ : h.root, 0 < (β.1 H₀).re → 0 < (γ.1 H₀).re →
      (α.1 : Module.Dual ℂ h) ≠ (β.1 : Module.Dual ℂ h) + (γ.1 : Module.Dual ℂ h)) :
    let p := positiveRootSubalgebra h H₀
    let n := positiveRootSubalgebra h (-H₀)
    let H := IsKilling.coroot α.1
    ∃ (E : p) (F : n) (S : Submodule ℂ g), F ≠ 0 ∧
      ⁅(F : g), (E : g)⁆ = -(H : g) ∧
      (∀ T : h, ⁅(F : g), (T : g)⁆ = α.1 T • (F : g)) ∧
      S ≤ p.toSubmodule ∧ p.toSubmodule ≤ ℂ ∙ (E : g) ⊔ S ∧
      ∀ X ∈ S, ⁅(F : g), X⁆ ∈ S := by
  classical
  intro p n H
  let a : Module.Dual ℂ h := α.1
  have ha := h.isNonZero_coe_root α
  obtain ⟨Y, e, f, ht, he, hf⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero ha
  have hY : Y = (H : g) := ht.h_eq_coroot ha he hf
  have hp_mem (β : Module.Dual ℂ h) (hβ : 0 < (β H₀).re)
      {X : g} (hX : X ∈ rootSpace h (β : h → ℂ)) : X ∈ p := by
    change X ∈ ⨆ a : Module.Dual ℂ h, ⨆ (_ : 0 < (a H₀).re), rootSpace h (a : h → ℂ)
    exact LieSubmodule.mem_iSup_of_mem β (LieSubmodule.mem_iSup_of_mem hβ hX)
  have hap : 0 < (a H₀).re := hpos
  let E : p := ⟨e, hp_mem a hpos he⟩
  let F : n := ⟨f, by
    change f ∈ ⨆ a : Module.Dual ℂ h, ⨆ (_ : 0 < (a (-H₀)).re), rootSpace h (a : h → ℂ)
    exact LieSubmodule.mem_iSup_of_mem (-a) (LieSubmodule.mem_iSup_of_mem
      (show 0 < ((-a) (-H₀)).re by simpa only [LinearMap.neg_apply, map_neg, neg_neg] using hap)
      (by
        change f ∈ rootSpace h (- (a : h → ℂ))
        exact hf))⟩
  let S : Submodule ℂ g := ⨆ β : Module.Dual ℂ h,
    ⨆ (_ : 0 < (β H₀).re ∧ β ≠ a), (rootSpace h (β : h → ℂ)).toSubmodule
  have hroot (β : Module.Dual ℂ h) (hβ : β ≠ 0)
      (hnz : rootSpace h (β : h → ℂ) ≠ ⊥) : ∃ r : h.root, (r.1 : Module.Dual ℂ h) = β := by
    let w : Weight ℂ h g := ⟨β, hnz⟩
    have hw : w.IsNonZero := fun hz ↦ hβ (DFunLike.coe_injective hz)
    exact ⟨⟨w, by simpa [LieSubalgebra.root] using hw⟩, rfl⟩
  have hspan : (rootSpace h (a : h → ℂ)).toSubmodule = ℂ ∙ e := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem e _).mpr he)
    rw [finrank_span_singleton ht.e_ne_zero]
    exact (IsKilling.finrank_rootSpace_eq_one α.1 ha).symm
  refine ⟨E, F, S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun hz ↦ ht.f_ne_zero (congrArg Subtype.val hz)
  · change ⁅f, e⁆ = -(H : g)
    rw [← lie_skew, ht.lie_e_f, hY]
  · intro T
    change ⁅f, (T : g)⁆ = α.1 T • f
    have hl := IsKilling.lie_eq_smul_of_mem_rootSpace hf T
    change ⁅(T : g), f⁆ = -(α.1 T) • f at hl
    rw [← lie_skew, hl, neg_smul, neg_neg]
  · exact iSup_le fun β ↦ iSup_le fun hβ X hX ↦ hp_mem β hβ.1 hX
  · change (⨆ β : Module.Dual ℂ h, ⨆ (_ : 0 < (β H₀).re),
      rootSpace h (β : h → ℂ)).toSubmodule ≤ ℂ ∙ e ⊔ S
    simp only [LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun β ↦ iSup_le fun hβ ↦ ?_
    by_cases hEq : β = a
    · subst β
      exact hspan.le.trans le_sup_left
    · exact le_sup_of_le_right (le_iSup_of_le β (le_iSup_of_le ⟨hβ, hEq⟩ le_rfl))
  · have hstable : S ≤ S.comap (LieAlgebra.ad ℂ g f) := by
      apply iSup_le
      intro β
      apply iSup_le
      intro hβ X hX
      change ⁅f, X⁆ ∈ S
      by_cases hz : ⁅f, X⁆ = 0
      · rw [hz]
        exact S.zero_mem
      let γ := β - a
      have hγ : ⁅f, X⁆ ∈ rootSpace h (γ : h → ℂ) := by
        have hXX : X ∈ rootSpace h (β : h → ℂ) := hX
        have ht := LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace hf hXX
        have hfun : -(α.1 : h → ℂ) + (β : h → ℂ) = (γ : h → ℂ) := by
          ext T
          simp [γ, a, sub_eq_add_neg, add_comm]
        rwa [hfun] at ht
      have hγnz : rootSpace h (γ : h → ℂ) ≠ ⊥ := by
        intro heq
        rw [heq] at hγ
        exact hz (by simpa using hγ)
      have hβnz : rootSpace h (β : h → ℂ) ≠ ⊥ := by
        intro heq
        change X ∈ rootSpace h (β : h → ℂ) at hX
        rw [heq] at hX
        have hx0 : X = 0 := by simpa using hX
        exact hz (by simp [hx0])
      have hγne : γ ≠ 0 := by
        intro heq
        exact hβ.2 (sub_eq_zero.mp heq)
      have hγneα : γ ≠ a := by
        intro heq
        have hβa : β = (2 : ℂ) • a := by
          have := (sub_eq_iff_eq_add.mp heq)
          simpa only [two_smul] using this
        rw [hβa] at hβnz
        apply hβnz
        have heq : (((2 : ℂ) • a : Module.Dual ℂ h) : h → ℂ) =
            (2 : ℕ) • (α.1 : h → ℂ) := by
          funext T
          simp only [two_smul, LinearMap.add_apply, Pi.add_apply, a, Weight.toLinear_apply]
        rw [heq]
        exact IsKilling.rootSpace_two_smul α.1 ha
      obtain ⟨r, hr⟩ := hroot γ hγne hγnz
      obtain ⟨s, hs⟩ := hroot β (by intro heq; simp [heq] at hβ) hβnz
      have hrpos : 0 < (r.1 H₀).re := by
        by_contra! hnonpos
        have hneg : (r.1 H₀).re < 0 := lt_of_le_of_ne hnonpos (hreg r)
        have hrneg : (-r.1 : Weight ℂ h g).IsNonZero := (h.isNonZero_coe_root r).neg
        let t : h.root := ⟨-r.1, by simpa [LieSubalgebra.root] using hrneg⟩
        have htpos : 0 < (t.1 H₀).re := by
          simpa only [t, Weight.coe_neg, Pi.neg_apply, Complex.neg_re, neg_pos] using hneg
        have hspos : 0 < (s.1 H₀).re := by
          change 0 < ((s.1 : Module.Dual ℂ h) H₀).re
          simpa only [hs] using hβ.1
        apply hsimple s t hspos htpos
        change a = (s.1 : Module.Dual ℂ h) + (-r.1 : Weight ℂ h g).toLinear
        rw [hs, Weight.toLinear_neg, hr]
        simp [γ]
      have hγpos : 0 < (γ H₀).re := by
        change 0 < ((r.1 : Module.Dual ℂ h) H₀).re at hrpos
        rwa [hr] at hrpos
      exact (le_iSup_of_le γ (le_iSup_of_le ⟨hγpos, hγneα⟩ le_rfl) :
        (rootSpace h (γ : h → ℂ)).toSubmodule ≤ S) hγ
    intro X hX
    exact hstable hX


/-- The opposite Harish–Chandra projection has equal evaluations at two
Cartan characters related by the affine reflection in a positive simple
root. The affine coordinate is centered at the coroot value one. -/
theorem opposite_harishChandra_evaluation_eq_of_simple_reflection
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H₀ : h)
    (hreg : ∀ β : h.root, (β.1 H₀).re ≠ 0)
    (α : h.root) (hpos : 0 < (α.1 H₀).re)
    (hsimple : ∀ β γ : h.root, 0 < (β.1 H₀).re → 0 < (γ.1 H₀).re →
      (α.1 : Module.Dual ℂ h) ≠ (β.1 : Module.Dual ℂ h) + (γ.1 : Module.Dual ℂ h))
    (pHC : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g) →ₐ[ℂ]
      UniversalEnvelopingAlgebra ℂ h)
    (hpHC : ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g),
      (z : UniversalEnvelopingAlgebra ℂ g) -
        TauCeti.UniversalEnvelopingAlgebra.map ℂ h.incl (pHC z) ∈
          Submodule.span ℂ {a : UniversalEnvelopingAlgebra ℂ g |
            ∃ (X : positiveRootSubalgebra h H₀) (v : UniversalEnvelopingAlgebra ℂ g),
              a = UniversalEnvelopingAlgebra.ι ℂ (X : g) * v})
    (χ ψ : h →ₗ⁅ℂ⁆ ℂ)
    (hψ : ∀ T : h, ψ T = χ T + (1 - χ (IsKilling.coroot α.1)) * α.1 T) :
    (UniversalEnvelopingAlgebra.lift ℂ χ).comp pHC =
      (UniversalEnvelopingAlgebra.lift ℂ ψ).comp pHC := by
  let p := positiveRootSubalgebra h H₀
  let n := positiveRootSubalgebra h (-H₀)
  let b := nonnegativeRootSubalgebra h H₀
  let H := IsKilling.coroot α.1
  have hreg' (a : Module.Dual ℂ h) (ha : rootSpace h (a : h → ℂ) ≠ ⊥)
      (he : (a H₀).re = 0) : a = 0 := by
    by_contra hane
    let w : Weight ℂ h g := ⟨a, ha⟩
    have hw : w.IsNonZero := fun hz ↦ hane (DFunLike.coe_injective hz)
    let β : h.root := ⟨w, by simpa [LieSubalgebra.root] using hw⟩
    exact hreg β he
  have hsum : b.toSubmodule = h.toSubmodule ⊔ p.toSubmodule :=
    nonnegative_rootSubalgebra_eq_cartan_sup_positive h H₀ hreg'
  have hb : h ≤ b := show h.toSubmodule ≤ b.toSubmodule by rw [hsum]; exact le_sup_left
  have hp : p ≤ b := show p.toSubmodule ≤ b.toSubmodule by rw [hsum]; exact le_sup_right
  have hc : IsCompl b.toSubmodule n.toSubmodule := by
    simpa only [neg_neg] using (isCompl_positive_nonpositive_rootSubalgebra h (-H₀)).symm
  have hnormal (T : h) (X : p) : ⁅(T : g), (X : g)⁆ ∈ p := by
    let S := ⨆ a : Module.Dual ℂ h, ⨆ (_ : 0 < (a H₀).re), rootSpace h (a : h → ℂ)
    change ⁅T, (X : g)⁆ ∈ S
    exact S.lie_mem X.property
  obtain ⟨E, F, S, hF, hFE, hFT, hS, hspan, hFS⟩ :=
    exists_rankOne_data_of_positive_simple_root h H₀ hreg α hpos hsimple
  have hα : (α.1 : Module.Dual ℂ h) H = 2 :=
    IsKilling.root_apply_coroot (h.isNonZero_coe_root α)
  apply AlgHom.ext
  intro z
  change UniversalEnvelopingAlgebra.lift ℂ χ (pHC z) =
    UniversalEnvelopingAlgebra.lift ℂ ψ (pHC z)
  apply cartan_evaluations_eq_of_integral_reflections H (α.1 : Module.Dual ℂ h) hα
    (pHC z) ?_ χ ψ hψ
  intro m χ₁ ψ₁ hχ₁ hψ₁
  obtain ⟨κ, hκh, hκp⟩ := exists_lieCharacter_of_cartan_sup_positive h p b hb hp hsum
    (disjoint_cartan_positive_rootSubalgebra h H₀) hnormal χ₁
  exact cartan_evaluations_eq_of_rankOne_integral h p b n hb hp hc H E F hF
    (α.1 : Module.Dual ℂ h) hα hFE hFT S hS hspan hFS χ₁ ψ₁ κ hκh hκp
    m hχ₁ hψ₁ z (pHC z) (hpHC z)

end Langlands.RealCoveringGroups
