import LanglandsLean.RepresentationTheory.HarishChandra.Modules.HarishChandraModules
import LanglandsLean.RepresentationTheory.HarishChandra.EnvelopingAlgebras.Enveloping

/-! # Joint intertwiners and the action of the enveloping algebra -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V}
  {τ : Representation ℂ K W} {δ : g →ₗ⁅ℂ⁆ Module.End ℂ W}

/-- A word acts by the ordered product of its group and Lie operators. -/
def joint (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V) :
    Representation ℂ (FreeMonoid (K ⊕ g)) V :=
  FreeMonoid.lift (Sum.elim ρ σ)

/-- The complex vector space of maps intertwining both actions.

Blueprint: harish_chandra.pair_category
-/
abbrev Hom (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (τ : Representation ℂ K W) (δ : g →ₗ⁅ℂ⁆ Module.End ℂ W) :=
  (joint ρ σ).IntertwiningMap (joint τ δ)

/-- A linear map commuting with the two actions commutes with every word. -/
def mkHom (f : V →ₗ[ℂ] W) (hK : ∀ k x, f (ρ k x) = τ k (f x))
    (hL : ∀ X x, f (σ X x) = δ X (f x)) : Hom ρ σ τ δ := by
  refine ⟨f, fun w ↦ LinearMap.ext fun x ↦ ?_⟩
  simp only [LinearMap.comp_apply]
  induction w using FreeMonoid.inductionOn generalizing x with
  | one => simp
  | of a => cases a with
    | inl k => exact hK k x
    | inr X => exact hL X x
  | mul a b ha hb => rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ha, hb]

/-- Forgetting the Lie algebra retains the same linear map. -/
def Hom.group (f : Hom ρ σ τ δ) : ρ.IntertwiningMap τ :=
  ⟨f.toLinearMap, fun k ↦ f.isIntertwining' (FreeMonoid.of (.inl k))⟩

theorem Hom.lie (f : Hom ρ σ τ δ) (X : g) (x : V) : f (σ X x) = δ X (f x) :=
  f.isIntertwining _ _ (FreeMonoid.of (.inr X)) x

/-- Bilinear composition of joint homomorphisms.

Blueprint: harish_chandra.pair_category
-/
abbrev composition {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    (π : Representation ℂ K Z) (d : g →ₗ⁅ℂ⁆ Module.End ℂ Z) :
    Hom τ δ π d →ₗ[ℂ] Hom ρ σ τ δ →ₗ[ℂ] Hom ρ σ π d :=
  Representation.IntertwiningMap.llcomp _ _ _

open UniversalEnvelopingAlgebra

/-- The linear map on the corresponding modules over the enveloping algebra. -/
def Hom.enveloping (f : Hom ρ σ τ δ) :
    letI := Module.compHom V (lift ℂ σ).toRingHom
    letI := Module.compHom W (lift ℂ δ).toRingHom
    V →ₗ[UniversalEnvelopingAlgebra ℂ g] W := by
  letI := Module.compHom V (lift ℂ σ).toRingHom
  letI := Module.compHom W (lift ℂ δ).toRingHom
  exact { f.toLinearMap.toAddMonoidHom with
    map_smul' := intertwines_of_generators (lift ℂ σ) (lift ℂ δ) f.toLinearMap
      (fun X x ↦ by rw [lift_ι_apply, lift_ι_apply]; exact Hom.lie f X x) }

/-- The adjoint action extended from the Lie algebra to its enveloping algebra. -/
def adjointU (P : HarishChandraPair K g) (k : K) :
    UniversalEnvelopingAlgebra ℂ g →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ g :=
  lift ℂ ((ι ℂ).comp ⟨P.adjoint k, P.map_lie k _ _⟩)

/-- Covariance on the Lie algebra implies covariance on the enveloping algebra.

Blueprint: harish_chandra.pair_category
-/
theorem enveloping_covariance {P : HarishChandraPair K g} (h : IsGKModule P ρ σ)
    (k : K) (u : UniversalEnvelopingAlgebra ℂ g) (v : V) :
    ρ k (lift ℂ σ u v) = lift ℂ σ (adjointU P k u) (ρ k v) := by
  refine intertwines_of_generators (lift ℂ σ) ((lift ℂ σ).comp (adjointU P k)) (ρ k) ?_ u v
  intro X x
  rw [AlgHom.comp_apply, lift_ι_apply, adjointU, lift_ι_apply, LieHom.comp_apply, lift_ι_apply]
  exact h.2.1 k X x

end Langlands.HarishChandra
