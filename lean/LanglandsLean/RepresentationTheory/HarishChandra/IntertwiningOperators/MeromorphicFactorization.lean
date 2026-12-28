import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.FiniteMultiplicity
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Hom
import LanglandsLean.RepresentationTheory.HarishChandra.Integrals.ParabolicIntegrals
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Meromorphic factorization along a spectral line in the compact realization -/

noncomputable section

open MeasureTheory Filter Representation
open scoped Topology

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {D : Set ℂ} {x y : ℂ}

/-- Equality of meromorphic germs propagates on a connected domain.

Blueprint: unitary_shimura.meromorphic_factorization
-/
theorem meromorphic_identity (hD : IsPreconnected D) (hx : x ∈ D) (hy : y ∈ D)
    {f g : ℂ → ℂ} (hf : MeromorphicOn f D) (hg : MeromorphicOn g D)
    (he : f =ᶠ[𝓝 x] g) : f =ᶠ[𝓝[≠] y] g := by
  have hx' : meromorphicOrderAt (f - g) x = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr ((he.filter_mono nhdsWithin_le_nhds).mono
      fun _ h ↦ sub_eq_zero.mpr h)
  have hy' : meromorphicOrderAt (f - g) y = ⊤ := by
    by_contra h
    exact (hf.sub hg).meromorphicOrderAt_ne_top_of_isPreconnected hD hy hx h hx'
  exact (meromorphicOrderAt_eq_top_iff.mp hy').mono fun _ h ↦ sub_eq_zero.mp h

variable {V W Z : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Z] [Module ℂ Z]

private theorem expansion (A : ℂ → V →ₗ[ℂ] W) (B : ℂ → W →ₗ[ℂ] Z)
    (v : V) (f : Module.Dual ℂ Z)
    (h : ∃ S : Submodule ℂ W, Module.Finite ℂ S ∧ ∀ z, A z v ∈ S) :
    ∃ (n : ℕ) (w : Fin n → W) (l : Fin n → Module.Dual ℂ W),
      (fun z ↦ f (B z (A z v))) = fun z ↦ ∑ i, l i (A z v) * f (B z (w i)) := by
  obtain ⟨S, hs, hv⟩ := h
  let b := Module.finBasis ℂ S
  obtain ⟨p, hp⟩ := S.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr S.subtype_injective)
  refine ⟨_, fun i ↦ (b i).val, fun i ↦ (b.coord i).comp p, funext fun z ↦ ?_⟩
  have ha : A z v = ∑ i, b.coord i (p (A z v)) • (b i).val := by
    have he : S.subtype (p (A z v)) = A z v :=
      congrArg Subtype.val (LinearMap.congr_fun hp (⟨_, hv z⟩ : S))
    have hi := congrArg S.subtype (b.sum_repr (p (A z v)))
    rw [map_sum, he] at hi
    simp only [map_smul] at hi
    exact hi.symm
  calc
    _ = f (B z (∑ i, b.coord i (p (A z v)) • (b i).val)) :=
      congrArg (fun a ↦ f (B z a)) ha
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, LinearMap.comp_apply]

/-- Finite-dimensional intermediate spans suffice for the meromorphic
composition rule even for infinite-dimensional induced modules.

Blueprint: unitary_shimura.meromorphic_factorization
-/
theorem meromorphic_comp (A : ℂ → V →ₗ[ℂ] W) (B : ℂ → W →ₗ[ℂ] Z)
    (hA : ∀ v (l : Module.Dual ℂ W), MeromorphicOn (fun z ↦ l (A z v)) D)
    (hB : ∀ w (f : Module.Dual ℂ Z), MeromorphicOn (fun z ↦ f (B z w)) D)
    (h : ∀ v, ∃ S : Submodule ℂ W, Module.Finite ℂ S ∧ ∀ z, A z v ∈ S)
    (v : V) (f : Module.Dual ℂ Z) :
    MeromorphicOn (fun z ↦ f (B z (A z v))) D := by
  obtain ⟨n, w, l, he⟩ := expansion A B v f (h v)
  rw [he]
  exact MeromorphicOn.fun_sum (f := fun i z ↦ l i (A z v) * f (B z (w i))) fun i ↦
    (hA _ _).mul (hB _ _)

private theorem continuous_comp (A : ℂ → V →ₗ[ℂ] W) (B : ℂ → W →ₗ[ℂ] Z)
    (hA : ∀ v (l : Module.Dual ℂ W), ContinuousAt (fun z ↦ l (A z v)) y)
    (hB : ∀ w (f : Module.Dual ℂ Z), ContinuousAt (fun z ↦ f (B z w)) y)
    (h : ∀ v, ∃ S : Submodule ℂ W, Module.Finite ℂ S ∧ ∀ z, A z v ∈ S)
    (v : V) (f : Module.Dual ℂ Z) :
    ContinuousAt (fun z ↦ f (B z (A z v))) y := by
  obtain ⟨n, w, l, he⟩ := expansion A B v f (h v)
  rw [he]
  exact tendsto_finsetSum _ fun i _ ↦ (hA v (l i)).mul (hB (w i) f)

variable {M G Λ : Type*} [Monoid M] [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
  {π : ℂ → Representation ℂ M V} {τ : ℂ → Representation ℂ M W}
  {σ : ℂ → Representation ℂ M Z}

set_option maxHeartbeats 800000 in
/-- Factorization at any regular point of a meromorphic family, proved
from convergent integrals near one parameter of the same domain.

Blueprint: unitary_shimura.meromorphic_factorization
-/
theorem continued_comp (hD : IsPreconnected D) (hx : x ∈ D) (hy : y ∈ D)
    (A : ∀ z, (π z).IntertwiningMap (τ z)) (B : ∀ z, (τ z).IntertwiningMap (σ z))
    (C : ∀ z, (π z).IntertwiningMap (σ z))
    (hA : ∀ v (l : Module.Dual ℂ W), MeromorphicOn (fun z ↦ l (A z v)) D)
    (hB : ∀ w (f : Module.Dual ℂ Z), MeromorphicOn (fun z ↦ f (B z w)) D)
    (hC : ∀ v (f : Module.Dual ℂ Z), MeromorphicOn (fun z ↦ f (C z v)) D)
    (h : ∀ v, ∃ S : Submodule ℂ W, Module.Finite ℂ S ∧ ∀ z, A z v ∈ S)
    (ha : ∀ v (l : Module.Dual ℂ W), ContinuousAt (fun z ↦ l (A z v)) y)
    (hb : ∀ w (f : Module.Dual ℂ Z), ContinuousAt (fun z ↦ f (B z w)) y)
    (hc : ∀ v (f : Module.Dual ℂ Z), ContinuousAt (fun z ↦ f (C z v)) y)
    (F : ℂ → V → G → Λ → ℂ) (H : ℂ → W → G → Λ → ℂ) (J : ℂ → Z → G → Λ → ℂ)
    (μ ν ξ : Measure G) [SFinite μ] [SFinite ν]
    (hm : (ν.prod μ).map (fun p : G × G ↦ p.2 * p.1) = ξ)
    (hi : ∀ᶠ z in 𝓝 x, StandardIntegral (F z) (H z) μ (A z) ∧
      StandardIntegral (H z) (J z) ν (B z) ∧ StandardIntegral (F z) (J z) ξ (C z) ∧
        Function.Injective (J z)) :
    C y = (B y).comp (A y) := by
  refine DFunLike.ext _ _ fun v ↦ sub_eq_zero.mp ?_
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun f ↦ ?_
  rw [map_sub, sub_eq_zero]
  let a := fun z ↦ (A z).toLinearMap
  let b := fun z ↦ (B z).toLinearMap
  have he := meromorphic_identity hD hx hy (hC v f) (meromorphic_comp a b hA hB h v f)
    (by filter_upwards [hi] with z hz
        rw [comp hz.1 hz.2.1 hz.2.2.1 hz.2.2.2 hm]
        rfl)
  exact tendsto_nhds_unique ((hc v f).continuousWithinAt.congr' he)
    (continuous_comp a b ha hb h v f).continuousWithinAt

open Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

set_option maxHeartbeats 800000 in
/-- Meromorphic continuation for algebraic pair modules on fixed compact
spaces. The finite span required for composition follows from admissibility.

Blueprint: unitary_shimura.meromorphic_factorization
-/
theorem continued_pair (hD : IsPreconnected D) (hx : x ∈ D) (hy : y ∈ D)
    {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] {L : ComplexAffineGroup K}
    {ρ : Representation ℂ K V} {η : Representation ℂ K W} {κ : Representation ℂ K Z}
    {d : ℂ → g →ₗ⁅ℂ⁆ Module.End ℂ V} {e : ℂ → g →ₗ⁅ℂ⁆ Module.End ℂ W}
    {p : ℂ → g →ₗ⁅ℂ⁆ Module.End ℂ Z}
    (hL : L.IsReductive) (hr : L.IsRational ρ) (hadm : L.FiniteMultiplicities η)
    (A : ∀ z, Hom ρ (d z) η (e z)) (B : ∀ z, Hom η (e z) κ (p z))
    (C : ∀ z, Hom ρ (d z) κ (p z))
    (hA : ∀ v (l : Module.Dual ℂ W), MeromorphicOn (fun z ↦ l (A z v)) D)
    (hB : ∀ w (f : Module.Dual ℂ Z), MeromorphicOn (fun z ↦ f (B z w)) D)
    (hC : ∀ v (f : Module.Dual ℂ Z), MeromorphicOn (fun z ↦ f (C z v)) D)
    (ha : ∀ v (l : Module.Dual ℂ W), ContinuousAt (fun z ↦ l (A z v)) y)
    (hb : ∀ w (f : Module.Dual ℂ Z), ContinuousAt (fun z ↦ f (B z w)) y)
    (hc : ∀ v (f : Module.Dual ℂ Z), ContinuousAt (fun z ↦ f (C z v)) y)
    (F : ℂ → V → G → Λ → ℂ) (H : ℂ → W → G → Λ → ℂ) (J : ℂ → Z → G → Λ → ℂ)
    (μ ν ξ : Measure G) [SFinite μ] [SFinite ν]
    (hm : (ν.prod μ).map (fun p : G × G ↦ p.2 * p.1) = ξ)
    (hi : ∀ᶠ z in 𝓝 x, StandardIntegral (F z) (H z) μ (A z) ∧
      StandardIntegral (H z) (J z) ν (B z) ∧ StandardIntegral (F z) (J z) ξ (C z) ∧
        Function.Injective (J z)) :
    C y = (B y).comp (A y) := by
  refine continued_comp (π := fun z ↦ joint ρ (d z)) (τ := fun z ↦ joint η (e z))
    (σ := fun z ↦ joint κ (p z)) hD hx hy A B C hA hB hC ?_ ha hb hc F H J μ ν ξ hm hi
  intro v
  obtain ⟨S, hf, hs⟩ := finite_images hL hadm hr v
  exact ⟨S, hf, fun z ↦ hs (Hom.group (A z))⟩

end Langlands.RealCoveringGroups.StandardIntegral
