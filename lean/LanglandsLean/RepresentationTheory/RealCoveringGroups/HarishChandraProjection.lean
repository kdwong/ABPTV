import LanglandsLean.RepresentationTheory.RealCoveringGroups.InfinitesimalCharacters
import LanglandsLean.RepresentationTheory.RealCoveringGroups.EnvelopingTriangularProjection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootTriangularDecomposition
import Mathlib.Algebra.Lie.Weights.IsSimple
import TauCeti.Algebra.Lie.UniversalEnveloping.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.NoncommRing
import Mathlib.LinearAlgebra.TensorAlgebra.Basic
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Lie.Weights.Killing
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.TensorAlgebra.Basis
import Mathlib.Algebra.Lie.Abelian
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dual.Basis

/-!
# The opposite Harish-Chandra projection

The standard map is the restriction to the center of the PBW projection
in positive/Cartan/negative order. Its target is the ordinary Cartan
universal enveloping algebra. The original normalized parameter is then
evaluated at ν+ρ, so no arbitrary parameter character is supplied.

Home node: `unitary_shimura.infinitesimal_character`.
-/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing



/-- Every linear endomorphism extends uniquely to a linear endomorphism of
the original tensor algebra which vanishes at one, extends the given map on
the canonical generators, and satisfies the noncommutative Leibniz identity. -/
private theorem existsUnique_tensorAlgebra_derivation
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (f : Module.End R M) :
    ∃! D : Module.End R (TensorAlgebra R M),
      D 1 = 0 ∧
        (∀ m : M, D (TensorAlgebra.ι R m) = TensorAlgebra.ι R (f m)) ∧
        ∀ u v, D (u * v) = u * D v + D u * v := by
  let T := TensorAlgebra R M
  let j : M →ₗ[R] TrivSqZeroExt T T :=
    { toFun := fun m ↦ (TensorAlgebra.ι R m, TensorAlgebra.ι R (f m))
      map_add' := by
        intro x y
        apply TrivSqZeroExt.ext
        · change TensorAlgebra.ι R (x + y) = TensorAlgebra.ι R x + TensorAlgebra.ι R y
          exact map_add (TensorAlgebra.ι R) x y
        · change TensorAlgebra.ι R (f (x + y)) =
            TensorAlgebra.ι R (f x) + TensorAlgebra.ι R (f y)
          rw [map_add, map_add]
      map_smul' := by
        intro r x
        apply TrivSqZeroExt.ext
        · change TensorAlgebra.ι R (r • x) = r • TensorAlgebra.ι R x
          exact map_smul (TensorAlgebra.ι R) r x
        · change TensorAlgebra.ι R (f (r • x)) = r • TensorAlgebra.ι R (f x)
          rw [map_smul, map_smul] }
  let F : T →ₐ[R] TrivSqZeroExt T T := TensorAlgebra.lift R j
  have hfst (u : T) : (F u).fst = u := by
    have he : (TrivSqZeroExt.fstHom R T T).comp F = AlgHom.id R T := by
      apply TensorAlgebra.hom_ext
      ext m
      change (TensorAlgebra.lift R j (TensorAlgebra.ι R m)).fst = TensorAlgebra.ι R m
      rw [TensorAlgebra.lift_ι_apply]
      rfl
    exact AlgHom.congr_fun he u
  let D : Module.End R T :=
    ((TrivSqZeroExt.sndHom T T).restrictScalars R).comp F.toLinearMap
  have hgen (m : M) : D (TensorAlgebra.ι R m) = TensorAlgebra.ι R (f m) := by
    change (TensorAlgebra.lift R j (TensorAlgebra.ι R m)).snd = TensorAlgebra.ι R (f m)
    rw [TensorAlgebra.lift_ι_apply]
    rfl
  have hone : D 1 = 0 := by simp [D]
  have hmul (u v : T) : D (u * v) = u * D v + D u * v := by
    change (F (u * v)).snd = u * (F v).snd + (F u).snd * v
    rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst]
    rfl
  refine ⟨D, ⟨hone, hgen, hmul⟩, ?_⟩
  intro E hE
  apply LinearMap.ext
  intro u
  induction u using TensorAlgebra.induction with
  | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, hE.1, hone]
  | ι m => exact (hE.2.1 m).trans (hgen m).symm
  | mul u v hu hv => rw [hE.2.2, hmul, hu, hv]
  | add u v hu hv => rw [map_add, map_add, hu, hv]


/-- The unique derivation extensions form the canonical Lie homomorphism
from the original linear endomorphisms to endomorphisms of the tensor algebra. -/
private theorem existsUnique_tensorAlgebra_end_lieHom
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] :
    ∃! δ : Module.End R M →ₗ⁅R⁆ Module.End R (TensorAlgebra R M),
      (∀ f, δ f 1 = 0) ∧
        (∀ f m, δ f (TensorAlgebra.ι R m) = TensorAlgebra.ι R (f m)) ∧
        ∀ f u v, δ f (u * v) = u * δ f v + δ f u * v := by
  let T := TensorAlgebra R M
  choose d hd using fun f : Module.End R M ↦
    (existsUnique_tensorAlgebra_derivation f).exists
  have hu (f : Module.End R M) (E : Module.End R T)
      (hE : E 1 = 0 ∧
        (∀ m, E (TensorAlgebra.ι R m) = TensorAlgebra.ι R (f m)) ∧
        ∀ u v, E (u * v) = u * E v + E u * v) : E = d f := by
    obtain ⟨D, hD, huniq⟩ := existsUnique_tensorAlgebra_derivation f
    exact (huniq E hE).trans (huniq (d f) (hd f)).symm
  let δ : Module.End R M →ₗ⁅R⁆ Module.End R T :=
    { toLinearMap :=
        { toFun := d
          map_add' := by
            intro f g
            apply Eq.symm
            apply hu
            refine ⟨?_, ?_, ?_⟩
            · simp only [LinearMap.add_apply, (hd f).1, (hd g).1, add_zero]
            · intro m
              change d f (TensorAlgebra.ι R m) + d g (TensorAlgebra.ι R m) =
                TensorAlgebra.ι R ((f + g) m)
              simp only [(hd f).2.1, (hd g).2.1, LinearMap.add_apply, map_add]
            · intro u v
              change d f (u * v) + d g (u * v) =
                u * (d f v + d g v) + (d f u + d g u) * v
              rw [(hd f).2.2, (hd g).2.2]
              noncomm_ring
          map_smul' := by
            intro r f
            apply Eq.symm
            apply hu
            refine ⟨?_, ?_, ?_⟩
            · simp only [LinearMap.smul_apply, (hd f).1, smul_zero]
            · intro m
              change r • d f (TensorAlgebra.ι R m) = TensorAlgebra.ι R ((r • f) m)
              simp only [(hd f).2.1, LinearMap.smul_apply, map_smul]
            · intro u v
              change r • d f (u * v) = u * (r • d f v) + (r • d f u) * v
              rw [(hd f).2.2, smul_add, smul_mul_assoc, mul_smul_comm] }
      map_lie' := by
        intro f g
        apply Eq.symm
        apply hu
        refine ⟨?_, ?_, ?_⟩
        · change d f (d g 1) - d g (d f 1) = 0
          rw [(hd f).1, (hd g).1, map_zero, map_zero, sub_self]
        · intro m
          change d f (d g (TensorAlgebra.ι R m)) - d g (d f (TensorAlgebra.ι R m)) =
            TensorAlgebra.ι R (f (g m) - g (f m))
          simp only [(hd f).2.1, (hd g).2.1, map_sub]
        · intro u v
          change d f (d g (u * v)) - d g (d f (u * v)) =
            u * (d f (d g v) - d g (d f v)) +
              (d f (d g u) - d g (d f u)) * v
          simp only [(hd f).2.2, (hd g).2.2, map_add, mul_sub, sub_mul]
          abel }
  refine ⟨δ, ⟨fun f ↦ (hd f).1, fun f m ↦ (hd f).2.1 m,
    fun f u v ↦ (hd f).2.2 u v⟩, ?_⟩
  intro γ hγ
  apply LieHom.ext
  intro f
  change γ f = d f
  exact hu f (γ f) ⟨hγ.1 f, hγ.2.1 f, hγ.2.2 f⟩



/-- The actual adjoint action extends to the original tensor algebra. Products
of nonzero original root vectors give nonzero vectors of the summed Cartan weight. -/
private theorem exists_tensorAlgebra_adjoint_root_weight_products
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] :
    ∃ ρ : g →ₗ⁅ℂ⁆ Module.End ℂ (TensorAlgebra ℂ g),
      (∀ X Y, ρ X (TensorAlgebra.ι ℂ Y) = TensorAlgebra.ι ℂ ⁅X, Y⁆) ∧
        (∀ X u v, ρ X (u * v) = u * ρ X v + ρ X u * v) ∧
        ∀ (I : Type*) (e : I → g) (α : I → Module.Dual ℂ h),
          (∀ i, e i ∈ rootSpace h (α i : h → ℂ)) → (∀ i, e i ≠ 0) →
          ∀ xs : List I,
            (xs.map (fun i ↦ TensorAlgebra.ι ℂ (e i))).prod ≠ 0 ∧
              ∀ H : h, ρ (H : g) ((xs.map (fun i ↦ TensorAlgebra.ι ℂ (e i))).prod) =
                (xs.map (fun i ↦ α i H)).sum •
                  (xs.map (fun i ↦ TensorAlgebra.ι ℂ (e i))).prod := by
  obtain ⟨δ, hδ, _⟩ := existsUnique_tensorAlgebra_end_lieHom (R := ℂ) (M := g)
  let ρ : g →ₗ⁅ℂ⁆ Module.End ℂ (TensorAlgebra ℂ g) := δ.comp (LieAlgebra.ad ℂ g)
  have hgen (X Y : g) : ρ X (TensorAlgebra.ι ℂ Y) = TensorAlgebra.ι ℂ ⁅X, Y⁆ :=
    hδ.2.1 (LieAlgebra.ad ℂ g X) Y
  have hmul (X : g) (u v : TensorAlgebra ℂ g) :
      ρ X (u * v) = u * ρ X v + ρ X u * v :=
    hδ.2.2 (LieAlgebra.ad ℂ g X) u v
  refine ⟨ρ, hgen, hmul, ?_⟩
  intro I e α he hne xs
  have hweight (H : h) (i : I) :
      ρ (H : g) (TensorAlgebra.ι ℂ (e i)) = α i H • TensorAlgebra.ι ℂ (e i) := by
    rw [hgen]
    have heq := LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace (he i) H
    rw [LieSubalgebra.coe_bracket_of_module] at heq
    rw [heq, map_smul]
  have hneT (i : I) : TensorAlgebra.ι ℂ (e i) ≠ 0 := by
    exact fun hz ↦ hne i ((TensorAlgebra.ι_eq_zero_iff ℂ (e i)).mp hz)
  induction xs with
  | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      refine ⟨one_ne_zero, ?_⟩
      intro H
      rw [zero_smul]
      exact hδ.1 (LieAlgebra.ad ℂ g (H : g))
  | cons i xs ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      refine ⟨mul_ne_zero (hneT i) ih.1, ?_⟩
      intro H
      rw [hmul, hweight, ih.2 H, mul_smul_comm, smul_mul_assoc, add_smul]
      exact add_comm _ _



/-- The ordinary enveloping algebra of an abelian Lie algebra is the polynomial
algebra on any given basis. The isomorphism preserves the canonical generators. -/
private theorem exists_enveloping_equiv_mvPolynomial_of_isLieAbelian
    {R h I : Type*} [CommRing R] [LieRing h] [LieAlgebra R h] [IsLieAbelian h]
    (b : Module.Basis I R h) :
    ∃ F : UniversalEnvelopingAlgebra R h ≃ₐ[R] MvPolynomial I R,
      ∀ i, F (UniversalEnvelopingAlgebra.ι R (b i)) = MvPolynomial.X i := by
  let U := UniversalEnvelopingAlgebra R h
  have hgen (x y : h) :
      Commute (UniversalEnvelopingAlgebra.ι R x) (UniversalEnvelopingAlgebra.ι R y) := by
    have hz : ⁅x, y⁆ = 0 := LieModule.IsTrivial.trivial x y
    have he := (UniversalEnvelopingAlgebra.ι R).map_lie x y
    rw [hz, map_zero] at he
    exact sub_eq_zero.mp he.symm
  have hcomm (u v : U) : Commute u v := by
    apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute
      (s := Set.range (UniversalEnvelopingAlgebra.ι R : h → U))
      (by rw [TauCeti.UniversalEnvelopingAlgebra.adjoin_range_ι]; trivial)
    rintro _ ⟨y, rfl⟩
    apply Commute.symm
    apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute
      (s := Set.range (UniversalEnvelopingAlgebra.ι R : h → U))
      (by rw [TauCeti.UniversalEnvelopingAlgebra.adjoin_range_ι]; trivial)
    rintro _ ⟨x, rfl⟩
    exact hgen y x
  let : CommRing U := { (inferInstance : Ring U) with mul_comm := fun u v ↦ (hcomm u v).eq }
  let j : h →ₗ⁅R⁆ SymmetricAlgebra R h :=
    { (SymmetricAlgebra.ι R h) with
      map_lie' := by
        intro x y
        change SymmetricAlgebra.ι R h ⁅x, y⁆ =
          ⁅SymmetricAlgebra.ι R h x, SymmetricAlgebra.ι R h y⁆
        rw [LieModule.IsTrivial.trivial, map_zero]
        change 0 = SymmetricAlgebra.ι R h x * SymmetricAlgebra.ι R h y -
          SymmetricAlgebra.ι R h y * SymmetricAlgebra.ι R h x
        exact (sub_eq_zero.mpr (mul_comm _ _)).symm }
  let F : U →ₐ[R] SymmetricAlgebra R h := UniversalEnvelopingAlgebra.lift R j
  let P : SymmetricAlgebra R h →ₐ[R] U :=
    SymmetricAlgebra.lift (UniversalEnvelopingAlgebra.ι R).toLinearMap
  have hPF : P.comp F = AlgHom.id R U := by
    apply UniversalEnvelopingAlgebra.hom_ext
    ext x
    change P (F (UniversalEnvelopingAlgebra.ι R x)) = UniversalEnvelopingAlgebra.ι R x
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    change P (SymmetricAlgebra.ι R h x) = UniversalEnvelopingAlgebra.ι R x
    exact SymmetricAlgebra.lift_ι_apply _ x
  have hFP : F.comp P = AlgHom.id R (SymmetricAlgebra R h) := by
    apply SymmetricAlgebra.algHom_ext
    ext x
    change F (P (SymmetricAlgebra.ι R h x)) = SymmetricAlgebra.ι R h x
    rw [SymmetricAlgebra.lift_ι_apply]
    exact UniversalEnvelopingAlgebra.lift_ι_apply R j x
  let e : U ≃ₐ[R] SymmetricAlgebra R h := AlgEquiv.ofAlgHom F P hFP hPF
  refine ⟨e.trans (SymmetricAlgebra.equivMvPolynomial b), ?_⟩
  intro i
  change SymmetricAlgebra.equivMvPolynomial b
    (F (UniversalEnvelopingAlgebra.ι R (b i))) = MvPolynomial.X i
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  exact SymmetricAlgebra.equivMvPolynomial_ι_apply b i

/-- Natural-number evaluations separate multivariate polynomials over a
field of characteristic zero. -/
private theorem mvPolynomial_eq_zero_of_forall_nat_eval
    {K I : Type*} [Field K] [CharZero K] (p : MvPolynomial I K)
    (hp : ∀ n : I → ℕ, MvPolynomial.eval (fun i ↦ (n i : K)) p = 0) : p = 0 := by
  classical
  apply MvPolynomial.funext_set (fun _ ↦ Set.range (Nat.cast : ℕ → K))
    (fun _ ↦ Set.infinite_range_of_injective Nat.cast_injective)
  intro x hx
  choose n hn using fun i ↦ hx i (Set.mem_univ i)
  have he : (fun i ↦ (n i : K)) = x := funext hn
  rw [← he]
  simpa only [map_zero] using hp n

/-- A common Lie eigenvector remains an eigenvector for the original
enveloping action, with eigenvalue given by the ordinary character lift. -/
private theorem enveloping_apply_eq_character_smul_of_lie_eigenvector
    {R h V : Type*} [CommRing R] [LieRing h] [LieAlgebra R h]
    [AddCommGroup V] [Module R V] (ρ : h →ₗ⁅R⁆ Module.End R V)
    (χ : h →ₗ⁅R⁆ R) (v : V) (hv : ∀ H, ρ H v = χ H • v)
    (u : UniversalEnvelopingAlgebra R h) :
    UniversalEnvelopingAlgebra.lift R ρ u v =
      UniversalEnvelopingAlgebra.lift R χ u • v := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | ι H =>
      rw [UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
      exact hv H
  | algebraMap r =>
      rw [AlgHom.commutes, AlgHom.commutes]
      rfl
  | add a b ha hb =>
      simp only [map_add, LinearMap.add_apply, ha, hb, add_smul]
  | mul a b ha hb =>
      rw [map_mul, map_mul]
      change UniversalEnvelopingAlgebra.lift R ρ a
        (UniversalEnvelopingAlgebra.lift R ρ b v) =
          (UniversalEnvelopingAlgebra.lift R χ a *
            UniversalEnvelopingAlgebra.lift R χ b) • v
      rw [hb, map_smul, ha, smul_smul]
      rw [mul_comm]

/-- Nonzero eigenvectors for all natural-number basis weights make the
ordinary enveloping action of an abelian Lie algebra faithful. -/
private theorem enveloping_lift_injective_of_nat_weight_vectors
    {K h I V : Type*} [Field K] [CharZero K] [LieRing h] [LieAlgebra K h]
    [IsLieAbelian h] [AddCommGroup V] [Module K V] (b : Module.Basis I K h)
    (ρ : h →ₗ⁅K⁆ Module.End K V)
    (hweights : ∀ n : I → ℕ, ∃ (χ : h →ₗ⁅K⁆ K) (v : V),
      v ≠ 0 ∧ (∀ i, χ (b i) = (n i : K)) ∧ ∀ H, ρ H v = χ H • v) :
    Function.Injective (UniversalEnvelopingAlgebra.lift K ρ) := by
  obtain ⟨F, hF⟩ := exists_enveloping_equiv_mvPolynomial_of_isLieAbelian b
  have hkernel (u : UniversalEnvelopingAlgebra K h)
      (hu : UniversalEnvelopingAlgebra.lift K ρ u = 0) : u = 0 := by
    have hpoly : F u = 0 := by
      apply mvPolynomial_eq_zero_of_forall_nat_eval
      intro n
      obtain ⟨χ, v, hv, hχ, heigen⟩ := hweights n
      let E : UniversalEnvelopingAlgebra K h →ₐ[K] K :=
        (MvPolynomial.aeval (fun i ↦ (n i : K))).comp F.toAlgHom
      have hE : E = UniversalEnvelopingAlgebra.lift K χ := by
        have he : ((E.toLieHom).comp (UniversalEnvelopingAlgebra.ι K)).toLinearMap =
            χ.toLinearMap := by
          apply b.ext
          intro i
          change MvPolynomial.aeval (fun i ↦ (n i : K))
            (F (UniversalEnvelopingAlgebra.ι K (b i))) = χ (b i)
          rw [hF, hχ, MvPolynomial.aeval_X]
        apply (UniversalEnvelopingAlgebra.lift_unique K χ E).mp
        funext H
        exact LinearMap.congr_fun he H
      have hs : UniversalEnvelopingAlgebra.lift K χ u • v = 0 := by
        rw [← enveloping_apply_eq_character_smul_of_lie_eigenvector ρ χ v heigen u, hu]
        rfl
      have hc : UniversalEnvelopingAlgebra.lift K χ u = 0 :=
        (smul_eq_zero.mp hs).resolve_right hv
      change E u = 0
      rw [hE, hc]
    exact F.injective (by rw [hpoly, map_zero])
  intro u w he
  apply sub_eq_zero.mp
  apply hkernel
  rw [map_sub, he, sub_self]


/-- The canonical map from a Cartan enveloping algebra into the original
complex semisimple enveloping algebra is injective. -/
private theorem cartan_enveloping_inclusion_injective
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] :
    Function.Injective (UniversalEnvelopingAlgebra.lift ℂ
      ((UniversalEnvelopingAlgebra.ι ℂ).comp h.incl)) := by
  classical
  let s : Set (Module.Dual ℂ h) := Set.range (Weight.toLinear ℂ h g)
  have hs : ⊤ ≤ Submodule.span ℂ s := by
    rw [LieAlgebra.IsKilling.span_weight_eq_top]
  let I := ↥((linearIndepOn_empty ℂ (id : Module.Dual ℂ h → Module.Dual ℂ h)).extend
    (Set.empty_subset s))
  let β : Module.Basis I ℂ (Module.Dual ℂ h) := Module.Basis.ofSpan hs
  let : Fintype I := FiniteDimensional.fintypeBasisIndex β
  let b : Module.Basis I ℂ h := β.dualBasis.map (Module.evalEquiv ℂ h).symm
  have hdual (i j : I) : β i (b j) = if i = j then 1 else 0 := by
    change (Module.evalEquiv ℂ h ((Module.evalEquiv ℂ h).symm (β.dualBasis j)))
      (β i) = _
    rw [LinearEquiv.apply_symm_apply, Module.Basis.dualBasis_apply_self]
  have hroot : ∀ i : I, ∃ X ∈ rootSpace h (β i : h → ℂ), X ≠ 0 := by
    intro i
    obtain ⟨α, hα⟩ := Module.Basis.ofSpan_subset hs (Set.mem_range_self i)
    rw [← hα]
    exact α.exists_ne_zero
  choose e he hne using hroot
  obtain ⟨ρ, hρgen, hρmul, hρweights⟩ :=
    exists_tensorAlgebra_adjoint_root_weight_products h
  have hfaithful : Function.Injective
      (UniversalEnvelopingAlgebra.lift ℂ (ρ.comp h.incl)) := by
    apply enveloping_lift_injective_of_nat_weight_vectors b
    intro n
    have hlist (t : Finset I) : ∃ xs : List I, ∀ H : h,
        (xs.map (fun i ↦ β i H)).sum = ∑ i ∈ t, (n i : ℂ) * β i H := by
      induction t using Finset.induction_on with
      | empty => exact ⟨[], by simp⟩
      | @insert i t hi ih =>
          obtain ⟨ys, hys⟩ := ih
          refine ⟨List.replicate (n i) i ++ ys, ?_⟩
          intro H
          simp only [List.map_append, List.sum_append, List.map_replicate,
            List.sum_replicate, nsmul_eq_mul, hys H, Finset.sum_insert hi]
    obtain ⟨xs, hxs⟩ := hlist Finset.univ
    let χ₀ : Module.Dual ℂ h := ∑ i, (n i : ℂ) • β i
    let χ : h →ₗ⁅ℂ⁆ ℂ :=
      { χ₀ with
        map_lie' := by
          intro X Y
          change χ₀ ⁅X, Y⁆ = ⁅χ₀ X, χ₀ Y⁆
          rw [LieModule.IsTrivial.trivial, map_zero]
          change 0 = χ₀ X * χ₀ Y - χ₀ Y * χ₀ X
          exact (sub_eq_zero.mpr (mul_comm _ _)).symm }
    have hχ (H : h) : χ H = (xs.map (fun i ↦ β i H)).sum := by
      rw [hxs]
      change (∑ i, (n i : ℂ) • β i) H = _
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    obtain ⟨hv, heigen⟩ := hρweights I e β he hne xs
    refine ⟨χ, (xs.map (fun i ↦ TensorAlgebra.ι ℂ (e i))).prod, hv, ?_, ?_⟩
    · intro j
      change (∑ i, (n i : ℂ) • β i) (b j) = (n j : ℂ)
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hdual,
        mul_ite, mul_one, mul_zero]
      exact (Finset.sum_ite_eq' Finset.univ j (fun i ↦ (n i : ℂ))).trans
        (if_pos (Finset.mem_univ j))
    · intro H
      change ρ (H : g) _ = χ H • _
      rw [hχ]
      exact heigen H
  let i : UniversalEnvelopingAlgebra ℂ h →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ g :=
    UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp h.incl)
  have hcomp : (UniversalEnvelopingAlgebra.lift ℂ ρ).comp i =
      UniversalEnvelopingAlgebra.lift ℂ (ρ.comp h.incl) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro H
    change UniversalEnvelopingAlgebra.lift ℂ ρ (i (UniversalEnvelopingAlgebra.ι ℂ H)) =
      UniversalEnvelopingAlgebra.lift ℂ (ρ.comp h.incl) (UniversalEnvelopingAlgebra.ι ℂ H)
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    change UniversalEnvelopingAlgebra.lift ℂ ρ (UniversalEnvelopingAlgebra.ι ℂ (H : g)) =
      UniversalEnvelopingAlgebra.lift ℂ (ρ.comp h.incl) (UniversalEnvelopingAlgebra.ι ℂ H)
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  intro u v huv
  apply hfaithful
  rw [← hcomp]
  change UniversalEnvelopingAlgebra.lift ℂ ρ (i u) =
    UniversalEnvelopingAlgebra.lift ℂ ρ (i v)
  rw [huv]



/-- A complementary Cartan subalgebra gives an algebra homomorphism on the
center when the complement is stable under multiplication by central
elements and left multiplication by Cartan elements. -/
private theorem existsUnique_center_projection_of_isCompl
    {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    (i : B →ₐ[R] A) (hi : Function.Injective i) (J : Submodule R A)
    (hJ : IsCompl i.toLinearMap.range J)
    (hcentral : ∀ (z : Subalgebra.center R A) (x : A), x ∈ J → x * (z : A) ∈ J)
    (hcartan : ∀ (b : B) (x : A), x ∈ J → i b * x ∈ J) :
    ∃! p : Subalgebra.center R A →ₐ[R] B,
      ∀ z : Subalgebra.center R A, (z : A) - i (p z) ∈ J := by
  let p := LinearMap.linearProjOfIsCompl J i.toLinearMap hi hJ
  have hpi (b : B) : p (i b) = b :=
    LinearMap.linearProjOfIsCompl_apply_left J i.toLinearMap hi hJ b
  have hzero (x : A) (hx : x ∈ J) : p x = 0 :=
    LinearMap.linearProjOfIsCompl_apply_right' J i.toLinearMap hi hJ x hx
  have hrem (x : A) : x - i (p x) ∈ J := by
    rw [← LinearMap.ker_linearProjOfIsCompl J i.toLinearMap hi hJ]
    change p (x - i (p x)) = 0
    rw [map_sub, hpi, sub_self]
  have hrepr (x : A) (b : B) (hb : x - i b ∈ J) : p x = b := by
    have h := hzero _ hb
    rw [map_sub, hpi, sub_eq_zero] at h
    exact h
  let q : Subalgebra.center R A →ₐ[R] B :=
    { toFun := fun z ↦ p (z : A)
      map_zero' := p.map_zero
      map_add' := fun x y ↦ p.map_add (x : A) (y : A)
      map_one' := by
        change p (1 : A) = 1
        simpa only [map_one] using hpi 1
      map_mul' := by
        intro z w
        change p ((z : A) * (w : A)) = p (z : A) * p (w : A)
        apply hrepr
        have he : (z : A) * (w : A) - i (p (z : A) * p (w : A)) =
            ((z : A) - i (p (z : A))) * (w : A) +
              i (p (z : A)) * ((w : A) - i (p (w : A))) := by
          rw [map_mul]
          noncomm_ring
        rw [he]
        exact J.add_mem (hcentral w _ (hrem z)) (hcartan _ _ (hrem w))
      commutes' := by
        intro r
        change p (algebraMap R A r) = algebraMap R B r
        rw [← i.commutes r, hpi] }
  refine ⟨q, fun z ↦ hrem z, ?_⟩
  intro q' hq'
  apply AlgHom.ext
  intro z
  exact (hrepr z (q' z) (hq' z)).symm

/-- The positive-left and negative-right subspace is preserved by central
right multiplication and by left multiplication from the Cartan enveloping
algebra whenever the Cartan normalizes the positive subalgebra. -/
private theorem enveloping_triangular_span_invariance
    {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (h nplus nminus : LieSubalgebra R L)
    (hnormal : ∀ (Y : h) (X : nplus), ⁅(Y : L), (X : L)⁆ ∈ nplus) :
    let U := UniversalEnvelopingAlgebra R L
    let i : UniversalEnvelopingAlgebra R h →ₐ[R] U :=
      UniversalEnvelopingAlgebra.lift R ((UniversalEnvelopingAlgebra.ι R).comp h.incl)
    let positiveLeft := Submodule.span R {u : U | ∃ (X : nplus) (v : U),
      u = UniversalEnvelopingAlgebra.ι R (X : L) * v}
    let negativeRight := Submodule.span R {u : U | ∃ (X : nminus) (v : U),
      u = v * UniversalEnvelopingAlgebra.ι R (X : L)}
    let J := positiveLeft ⊔ negativeRight
    (∀ (z : Subalgebra.center R U) (x : U), x ∈ J → x * (z : U) ∈ J) ∧
      (∀ (b : UniversalEnvelopingAlgebra R h) (x : U), x ∈ J → i b * x ∈ J) := by
  dsimp only
  let U := UniversalEnvelopingAlgebra R L
  let i : UniversalEnvelopingAlgebra R h →ₐ[R] U :=
    UniversalEnvelopingAlgebra.lift R ((UniversalEnvelopingAlgebra.ι R).comp h.incl)
  let P := Submodule.span R {u : U | ∃ (X : nplus) (v : U),
    u = UniversalEnvelopingAlgebra.ι R (X : L) * v}
  let N := Submodule.span R {u : U | ∃ (X : nminus) (v : U),
    u = v * UniversalEnvelopingAlgebra.ι R (X : L)}
  let J := P ⊔ N
  change (∀ (z : Subalgebra.center R U) (x : U), x ∈ J → x * (z : U) ∈ J) ∧
    (∀ (b : UniversalEnvelopingAlgebra R h) (x : U), x ∈ J → i b * x ∈ J)
  have hPR (a x : U) (hx : x ∈ P) : x * a ∈ P := by
    have hp : P ≤ P.comap (LinearMap.mulRight R a) := by
      apply Submodule.span_le.mpr
      rintro u ⟨X, v, rfl⟩
      change (UniversalEnvelopingAlgebra.ι R (X : L) * v) * a ∈ P
      rw [mul_assoc]
      exact Submodule.subset_span ⟨X, v * a, rfl⟩
    exact hp hx
  have hNL (a x : U) (hx : x ∈ N) : a * x ∈ N := by
    have hn : N ≤ N.comap (LinearMap.mulLeft R a) := by
      apply Submodule.span_le.mpr
      rintro u ⟨X, v, rfl⟩
      change a * (v * UniversalEnvelopingAlgebra.ι R (X : L)) ∈ N
      rw [← mul_assoc]
      exact Submodule.subset_span ⟨X, a * v, rfl⟩
    exact hn hx
  constructor
  · intro z x hx
    rcases Submodule.mem_sup.mp hx with ⟨p, hp, n, hn, rfl⟩
    rw [add_mul]
    apply J.add_mem
    · exact Submodule.mem_sup_left (hPR z p hp)
    · rw [(Subalgebra.mem_center_iff.mp z.property) n]
      exact Submodule.mem_sup_right (hNL z n hn)
  · have hgen (Y : h) (x : U) (hx : x ∈ J) :
        i (UniversalEnvelopingAlgebra.ι R Y) * x ∈ J := by
      have hYP (x : U) (hx : x ∈ P) :
          UniversalEnvelopingAlgebra.ι R (Y : L) * x ∈ J := by
        have hp : P ≤ J.comap (LinearMap.mulLeft R
            (UniversalEnvelopingAlgebra.ι R (Y : L))) := by
          apply Submodule.span_le.mpr
          rintro u ⟨X, v, rfl⟩
          change UniversalEnvelopingAlgebra.ι R (Y : L) *
            (UniversalEnvelopingAlgebra.ι R (X : L) * v) ∈ J
          have hb := (UniversalEnvelopingAlgebra.ι R (L := L)).map_lie (Y : L) (X : L)
          change UniversalEnvelopingAlgebra.ι R ⁅(Y : L), (X : L)⁆ =
            UniversalEnvelopingAlgebra.ι R (Y : L) * UniversalEnvelopingAlgebra.ι R (X : L) -
              UniversalEnvelopingAlgebra.ι R (X : L) *
                UniversalEnvelopingAlgebra.ι R (Y : L) at hb
          rw [← mul_assoc, sub_eq_iff_eq_add.mp hb.symm, add_mul, mul_assoc]
          apply J.add_mem
          · exact Submodule.mem_sup_left (Submodule.subset_span
              ⟨⟨⁅(Y : L), (X : L)⁆, hnormal Y X⟩, v, rfl⟩)
          · exact Submodule.mem_sup_left (Submodule.subset_span
              ⟨X, UniversalEnvelopingAlgebra.ι R (Y : L) * v, rfl⟩)
        exact hp hx
      have hiY : i (UniversalEnvelopingAlgebra.ι R Y) =
          UniversalEnvelopingAlgebra.ι R (Y : L) :=
        UniversalEnvelopingAlgebra.lift_ι_apply R _ Y
      rw [hiY]
      rcases Submodule.mem_sup.mp hx with ⟨p, hp, n, hn, rfl⟩
      rw [mul_add]
      exact J.add_mem (hYP p hp)
        (Submodule.mem_sup_right (hNL (UniversalEnvelopingAlgebra.ι R (Y : L)) n hn))
    intro b
    induction b using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
    | ι Y => exact hgen Y
    | algebraMap r =>
        intro x hx
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        exact J.smul_mem r hx
    | add a b ha hb =>
        intro x hx
        rw [map_add, add_mul]
        exact J.add_mem (ha x hx) (hb x hx)
    | mul a b ha hb =>
        intro x hx
        rw [map_mul, mul_assoc]
        exact ha _ (hb x hx)

/-- Commuting a canonical Lie generator through a product yields terms
with fewer factors, also after an arbitrary preceding product. -/
private theorem enveloping_word_commutator_mem_of_shorter_words
    {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (S : Submodule R (UniversalEnvelopingAlgebra R L)) (N : ℕ)
    (hS : ∀ xs : List L, xs.length < N →
      (xs.map (UniversalEnvelopingAlgebra.ι R)).prod ∈ S)
    (X : L) (front suffix : List L) (hlen : front.length + suffix.length < N) :
    (front.map (UniversalEnvelopingAlgebra.ι R)).prod *
      (UniversalEnvelopingAlgebra.ι R X *
          (suffix.map (UniversalEnvelopingAlgebra.ι R)).prod -
        (suffix.map (UniversalEnvelopingAlgebra.ι R)).prod *
          UniversalEnvelopingAlgebra.ι R X) ∈ S := by
  induction suffix generalizing front with
  | nil => simp
  | cons Y ys ih =>
      have hbr : UniversalEnvelopingAlgebra.ι R ⁅X, Y⁆ =
          UniversalEnvelopingAlgebra.ι R X * UniversalEnvelopingAlgebra.ι R Y -
            UniversalEnvelopingAlgebra.ι R Y * UniversalEnvelopingAlgebra.ι R X :=
        (UniversalEnvelopingAlgebra.ι R).map_lie X Y
      have hfirst := hS (front ++ ⁅X, Y⁆ :: ys) (by
        simpa only [List.length_append, List.length_cons] using hlen)
      have hsecond := ih (front ++ [Y]) (by
        simpa only [List.length_append, List.length_singleton, List.length_cons,
          List.length_nil, Nat.zero_add, Nat.add_assoc, Nat.add_comm 1] using hlen)
      simp only [List.map_cons, List.prod_cons]
      have he :
          (front.map (UniversalEnvelopingAlgebra.ι R)).prod *
            (UniversalEnvelopingAlgebra.ι R X *
                (UniversalEnvelopingAlgebra.ι R Y *
                  (ys.map (UniversalEnvelopingAlgebra.ι R)).prod) -
              (UniversalEnvelopingAlgebra.ι R Y *
                (ys.map (UniversalEnvelopingAlgebra.ι R)).prod) *
                  UniversalEnvelopingAlgebra.ι R X) =
          (front.map (UniversalEnvelopingAlgebra.ι R)).prod *
              (UniversalEnvelopingAlgebra.ι R ⁅X, Y⁆ *
                (ys.map (UniversalEnvelopingAlgebra.ι R)).prod) +
            ((front.map (UniversalEnvelopingAlgebra.ι R)).prod *
              UniversalEnvelopingAlgebra.ι R Y) *
                (UniversalEnvelopingAlgebra.ι R X *
                    (ys.map (UniversalEnvelopingAlgebra.ι R)).prod -
                  (ys.map (UniversalEnvelopingAlgebra.ι R)).prod *
                    UniversalEnvelopingAlgebra.ι R X) := by
        rw [hbr]
        noncomm_ring
      rw [he]
      apply S.add_mem
      · simpa only [List.map_append, List.map_cons, List.prod_append,
          List.prod_cons] using hfirst
      · simpa only [List.map_append, List.map_cons, List.map_nil, List.prod_append,
          List.prod_cons, List.prod_nil, mul_one] using hsecond


/-- The enveloping image of the middle subalgebra and the positive-left
and negative-right terms span the enveloping algebra whenever the original
Lie subalgebras span and the middle subalgebra normalizes the positive one. -/
private theorem enveloping_triangular_span_eq_top
    {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (h nplus nminus : LieSubalgebra R L)
    (hnormal : ∀ (Y : h) (X : nplus), ⁅(Y : L), (X : L)⁆ ∈ nplus)
    (hspan : nplus.toSubmodule ⊔ (h.toSubmodule ⊔ nminus.toSubmodule) = ⊤) :
    let U := UniversalEnvelopingAlgebra R L
    let i : UniversalEnvelopingAlgebra R h →ₐ[R] U :=
      UniversalEnvelopingAlgebra.lift R ((UniversalEnvelopingAlgebra.ι R).comp h.incl)
    let positiveLeft := Submodule.span R {u : U | ∃ (X : nplus) (v : U),
      u = UniversalEnvelopingAlgebra.ι R (X : L) * v}
    let negativeRight := Submodule.span R {u : U | ∃ (X : nminus) (v : U),
      u = v * UniversalEnvelopingAlgebra.ι R (X : L)}
    i.toLinearMap.range ⊔ (positiveLeft ⊔ negativeRight) = ⊤ := by
  dsimp only
  let U := UniversalEnvelopingAlgebra R L
  let Uh := UniversalEnvelopingAlgebra R h
  let i : Uh →ₐ[R] U :=
    UniversalEnvelopingAlgebra.lift R ((UniversalEnvelopingAlgebra.ι R).comp h.incl)
  let P := Submodule.span R {u : U | ∃ (X : nplus) (v : U),
    u = UniversalEnvelopingAlgebra.ι R (X : L) * v}
  let N := Submodule.span R {u : U | ∃ (X : nminus) (v : U),
    u = v * UniversalEnvelopingAlgebra.ι R (X : L)}
  let J := P ⊔ N
  let S := i.toLinearMap.range ⊔ J
  change S = ⊤
  obtain ⟨_, hcartan⟩ := enveloping_triangular_span_invariance h nplus nminus hnormal
  have hCartanS (b : Uh) (x : U) (hx : x ∈ S) : i b * x ∈ S := by
    rcases Submodule.mem_sup.mp hx with ⟨y, hy, z, hz, rfl⟩
    rcases hy with ⟨a, rfl⟩
    change i b * (i a + z) ∈ S
    rw [mul_add, ← map_mul]
    exact S.add_mem (Submodule.mem_sup_left ⟨b * a, rfl⟩)
      (Submodule.mem_sup_right (hcartan b z hz))
  have hwords (k : ℕ) : ∀ xs : List L, xs.length = k →
      (xs.map (UniversalEnvelopingAlgebra.ι R)).prod ∈ S := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro xs hlen
        have hshort (ys : List L) (hy : ys.length < k) :
            (ys.map (UniversalEnvelopingAlgebra.ι R)).prod ∈ S :=
          ih ys.length hy ys rfl
        cases xs with
        | nil =>
            simp only [List.map_nil, List.prod_nil]
            exact Submodule.mem_sup_left ⟨1, by simp⟩
        | cons X xs =>
            have hxs : xs.length < k := by
              rw [← hlen, List.length_cons]
              exact Nat.lt_succ_self _
            have hx : X ∈ nplus.toSubmodule ⊔ (h.toSubmodule ⊔ nminus.toSubmodule) := by
              rw [hspan]
              trivial
            rcases Submodule.mem_sup.mp hx with ⟨u, hu, z, hz, huz⟩
            rcases Submodule.mem_sup.mp hz with ⟨v, hv, w, hw, hvw⟩
            have hX : X = u + (v + w) :=
              huz.symm.trans (congrArg (fun t : L ↦ u + t) hvw.symm)
            simp only [List.map_cons, List.prod_cons]
            rw [hX, map_add, map_add, add_mul, add_mul]
            apply S.add_mem
            · exact Submodule.mem_sup_right (Submodule.mem_sup_left
                (Submodule.subset_span ⟨⟨u, hu⟩,
                  (xs.map (UniversalEnvelopingAlgebra.ι R)).prod, rfl⟩))
            · apply S.add_mem
              · have hiv : i (UniversalEnvelopingAlgebra.ι R (⟨v, hv⟩ : h)) =
                    UniversalEnvelopingAlgebra.ι R v :=
                  UniversalEnvelopingAlgebra.lift_ι_apply R _ _
                rw [← hiv]
                exact hCartanS _ _ (hshort xs hxs)
              · have hc := enveloping_word_commutator_mem_of_shorter_words
                  S k hshort w [] xs (by simpa using hxs)
                simp only [List.map_nil, List.prod_nil, one_mul] at hc
                have hn : (xs.map (UniversalEnvelopingAlgebra.ι R)).prod *
                    UniversalEnvelopingAlgebra.ι R w ∈ S :=
                  Submodule.mem_sup_right (Submodule.mem_sup_right
                    (Submodule.subset_span ⟨⟨w, hw⟩,
                      (xs.map (UniversalEnvelopingAlgebra.ι R)).prod, rfl⟩))
                simpa only [sub_add_cancel] using S.add_mem hc hn
  have hclosure (u : U)
      (hu : u ∈ Submonoid.closure (Set.range (UniversalEnvelopingAlgebra.ι R))) : u ∈ S := by
    have hrep : ∃ xs : List L, (xs.map (UniversalEnvelopingAlgebra.ι R)).prod = u := by
      induction hu using Submonoid.closure_induction with
      | mem u hu =>
          obtain ⟨X, rfl⟩ := hu
          exact ⟨[X], by simp⟩
      | one => exact ⟨[], rfl⟩
      | mul u v _ _ hu hv =>
          obtain ⟨xs, hxs⟩ := hu
          obtain ⟨ys, hys⟩ := hv
          exact ⟨xs ++ ys, by simp only [List.map_append, List.prod_append, hxs, hys]⟩
    obtain ⟨xs, rfl⟩ := hrep
    exact hwords xs.length xs rfl
  have hle : (Algebra.adjoin R (Set.range (UniversalEnvelopingAlgebra.ι R))).toSubmodule ≤ S :=
    (Algebra.adjoin_toSubmodule_le R).mpr hclosure
  rw [TauCeti.UniversalEnvelopingAlgebra.adjoin_range_ι R L] at hle
  exact le_antisymm le_top hle


/-- A Lie character has a unique character of its ordinary universal
enveloping algebra with the specified values on the canonical generators.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem existsUnique_enveloping_character
    {h : Type*} [LieRing h] [LieAlgebra ℂ h] («λ» : h →ₗ⁅ℂ⁆ ℂ) :
    ∃! ev : UniversalEnvelopingAlgebra ℂ h →ₐ[ℂ] ℂ,
      ∀ H : h, ev (UniversalEnvelopingAlgebra.ι ℂ H) = «λ» H := by
  refine ⟨UniversalEnvelopingAlgebra.lift ℂ «λ», ?_, ?_⟩
  · intro H
    exact UniversalEnvelopingAlgebra.lift_ι_apply ℂ «λ» H
  · intro ev hev
    apply (UniversalEnvelopingAlgebra.lift_unique ℂ «λ» ev).mp
    funext H
    exact hev H

/-- The opposite Harish-Chandra projection is the unique algebra map on
the actual enveloping center whose included value differs from the
original central element by positive-left and negative-right PBW terms.
This is an explicit standard-construction obligation, not an assumed
parameter character or an invented axiom.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem existsUnique_opposite_harishChandra_projection
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
    (H : h) (hreg : ∀ α : h.root, (α.1 H).re ≠ 0) :
    let U := UniversalEnvelopingAlgebra ℂ g
    let Uh := UniversalEnvelopingAlgebra ℂ h
    let i : Uh →ₐ[ℂ] U := UniversalEnvelopingAlgebra.lift ℂ
      ((UniversalEnvelopingAlgebra.ι ℂ).comp h.incl)
    let nplus := positiveRootSubalgebra h H
    let nminus := positiveRootSubalgebra h (-H)
    let positiveLeft := Submodule.span ℂ {u : U | ∃ (X : nplus) (v : U),
      u = UniversalEnvelopingAlgebra.ι ℂ (X : g) * v}
    let negativeRight := Submodule.span ℂ {u : U | ∃ (X : nminus) (v : U),
      u = v * UniversalEnvelopingAlgebra.ι ℂ (X : g)}
    ∃! p : Subalgebra.center ℂ U →ₐ[ℂ] Uh,
      ∀ z : Subalgebra.center ℂ U,
        (z : U) - i (p z) ∈ positiveLeft ⊔ negativeRight := by
  dsimp only
  let U := UniversalEnvelopingAlgebra ℂ g
  let Uh := UniversalEnvelopingAlgebra ℂ h
  let i : Uh →ₐ[ℂ] U := UniversalEnvelopingAlgebra.lift ℂ
    ((UniversalEnvelopingAlgebra.ι ℂ).comp h.incl)
  let nplus := positiveRootSubalgebra h H
  let nminus := positiveRootSubalgebra h (-H)
  let positiveLeft := Submodule.span ℂ {u : U | ∃ (X : nplus) (v : U),
    u = UniversalEnvelopingAlgebra.ι ℂ (X : g) * v}
  let negativeRight := Submodule.span ℂ {u : U | ∃ (X : nminus) (v : U),
    u = v * UniversalEnvelopingAlgebra.ι ℂ (X : g)}
  let J := positiveLeft ⊔ negativeRight
  change ∃! p : Subalgebra.center ℂ U →ₐ[ℂ] Uh,
    ∀ z : Subalgebra.center ℂ U, (z : U) - i (p z) ∈ J
  have hnormal : ∀ (Y : h) (X : nplus), ⁅(Y : g), (X : g)⁆ ∈ nplus := by
    intro Y X
    let S := ⨆ a : Module.Dual ℂ h, ⨆ (_ : 0 < (a H).re), rootSpace h (a : h → ℂ)
    change ⁅Y, (X : g)⁆ ∈ S
    exact S.lie_mem X.property
  obtain ⟨hcentral, hcartan⟩ :=
    enveloping_triangular_span_invariance h nplus nminus hnormal
  have htri : IsCompl nplus.toSubmodule (h.toSubmodule ⊔ nminus.toSubmodule) := by
    apply isCompl_positive_cartan_sup_negative_rootSubalgebra h H
    intro a ha he
    by_contra hanz
    let α : Weight ℂ h g := ⟨a, ha⟩
    have hα : α.IsNonZero := fun hz ↦ hanz (DFunLike.coe_injective hz)
    let β : h.root := ⟨α, by simpa [LieSubalgebra.root] using hα⟩
    exact (hreg β) he
  have hCartanNegative : Disjoint h.toSubmodule nminus.toSubmodule :=
    disjoint_cartan_positive_rootSubalgebra h (-H)
  have hspanU : i.toLinearMap.range ⊔ J = ⊤ :=
    enveloping_triangular_span_eq_top h nplus nminus hnormal
      (codisjoint_iff.mp htri.codisjoint)
  have hi : Function.Injective i := cartan_enveloping_inclusion_injective h
  have hnormalNegative : ∀ (Y : h) (X : nminus), ⁅(Y : g), (X : g)⁆ ∈ nminus := by
    intro Y X
    let S := ⨆ a : Module.Dual ℂ h, ⨆ (_ : 0 < (a (-H)).re), rootSpace h (a : h → ℂ)
    change ⁅Y, (X : g)⁆ ∈ S
    exact S.lie_mem X.property
  have hPBW : Disjoint i.toLinearMap.range J :=
    disjoint_enveloping_cartan_nilpotent_terms nplus h nminus htri hCartanNegative
      hnormalNegative
  exact existsUnique_center_projection_of_isCompl i hi J
    ⟨hPBW, codisjoint_iff.mpr hspanU⟩ hcentral hcartan

/-- Opposite PBW projection and ordinary Cartan evaluation construct the
parameter character. The input is a Cartan Lie character, not a supplied
character of the center. The original application below identifies that
Lie character with the actual normalized value ν+ρ.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem exists_opposite_harishChandra_parameter_character
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
    (H : h) (hreg : ∀ α : h.root, (α.1 H).re ≠ 0)
    («λ» : h →ₗ⁅ℂ⁆ ℂ) :
    let U := UniversalEnvelopingAlgebra ℂ g
    let Uh := UniversalEnvelopingAlgebra ℂ h
    let i : Uh →ₐ[ℂ] U := UniversalEnvelopingAlgebra.lift ℂ
      ((UniversalEnvelopingAlgebra.ι ℂ).comp h.incl)
    let positiveLeft := Submodule.span ℂ {u : U | ∃ (X : positiveRootSubalgebra h H) (v : U),
      u = UniversalEnvelopingAlgebra.ι ℂ (X : g) * v}
    let negativeRight := Submodule.span ℂ {u : U | ∃ (X : positiveRootSubalgebra h (-H)) (v : U),
      u = v * UniversalEnvelopingAlgebra.ι ℂ (X : g)}
    ∃ p : Subalgebra.center ℂ U →ₐ[ℂ] Uh,
      (∀ z : Subalgebra.center ℂ U, (z : U) - i (p z) ∈ positiveLeft ⊔ negativeRight) ∧
      ∃ χ : Subalgebra.center ℂ U →ₐ[ℂ] ℂ,
        χ = (UniversalEnvelopingAlgebra.lift ℂ «λ»).comp p ∧
        ∀ z, χ z = (UniversalEnvelopingAlgebra.lift ℂ «λ») (p z) := by
  dsimp only
  obtain ⟨p, hp, _⟩ := existsUnique_opposite_harishChandra_projection h H hreg
  exact ⟨p, hp, (UniversalEnvelopingAlgebra.lift ℂ «λ»).comp p, rfl, fun _ ↦ rfl⟩

/-
ORIGINAL PARAMETER NORMALIZATION:
OriginalPseudosphericalPrincipalSeries now returns the actual complexified covering
Cartan, its coordinate equivalence, the original regular positive element, the above
PBW congruence, and the Lie character specified on every real Cartan generator by
ν+ρ. Its χν is literally ordinary enveloping evaluation composed with that projection.
The identity for actual induced functions and the Harish-Chandra subquotient theorem
are separate explicit proof obligations in that principal declaration. No global
chosen projection is defined from an unfinished existence proof, and no arbitrary
supplied χν is used. The opposite projection and ordinary parameter-character
construction are proved.
The identity on actual induced functions and fixed-character uniqueness remain separate
proof obligations in the original principal-series declaration.
-/

end Langlands.RealCoveringGroups
