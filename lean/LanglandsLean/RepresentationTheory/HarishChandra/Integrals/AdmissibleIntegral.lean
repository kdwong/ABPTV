import LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.OpenCellFormula
import LanglandsLean.RepresentationTheory.HarishChandra.Asymptotics.LeadingForm

/-! # Algebraic representability of the weak integral for an admissible Levi -/

noncomputable section

open MeasureTheory Filter Representation
open scoped Topology

namespace Langlands.RealCoveringGroups.OpenCellFormula

open HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V F N : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup F] [Module ℂ F]
  [MeasurableSpace N] [TopologicalSpace N] [One N]
  {s : ℝ → ℂ} {μ : Measure N} {c : ℝ → N → N}

private theorem linear_limit (m : V →ₗ[ℂ] ℝ → ℂ) (l : V → ℂ)
    (hl : ∀ v, Tendsto (fun t ↦ s t * m v t) atTop (𝓝 (l v))) :
    (∀ x y, l (x + y) = l x + l y) ∧ ∀ (z : ℂ) x, l (z • x) = z • l x := by
  constructor
  · intro x y
    apply tendsto_nhds_unique (hl (x + y))
    simpa only [map_add, Pi.add_apply, mul_add] using (hl x).add (hl y)
  · intro z x
    rw [smul_eq_mul]
    apply tendsto_nhds_unique (hl (z • x))
    refine ((hl x).const_mul z).congr' (Eventually.of_forall fun t ↦ ?_)
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    ring

/-- The scalar integrals are bilinear, by passage to the limit.

Blueprint: unitary_shimura.admissible_integral
-/
def pairing {m : V →ₗ[ℂ] F →ₗ[ℂ] ℝ → ℂ} {B : V → F → N → N → ℂ}
    (ho : OpenCellFormula m s μ c B) : V →ₗ[ℂ] Module.Dual ℂ F :=
  LinearMap.mk₂ ℂ (fun v f ↦ ∫ n, B v f n 1 ∂μ)
    (fun x y f ↦ (linear_limit (m.flip f) _ (fun v ↦ ho.leading v f)).1 x y)
    (fun z x f ↦ (linear_limit (m.flip f) _ (fun v ↦ ho.leading v f)).2 z x)
    (fun x ↦ (linear_limit (m x) _ (ho.leading x)).1)
    (fun z x ↦ (linear_limit (m x) _ (ho.leading x)).2 z)

variable {H K E : Type*} [Group H] [Group K] [AddCommGroup E] [Module ℂ E]

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {P : HarishChandraPair K g}
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V}
  {G : ComplexAffineGroup H} {τ : Representation ℂ H E}

set_option quotPrecheck false
local notation "U" => (finitePart ρ.dual).toSubmodule

/-- Equivariance of the leading pairing for compact Levi elements.

Blueprint: unitary_shimura.admissible_integral
-/
theorem pairing_group (h : IsGKModule P ρ σ) (i : H →* K)
    (a : g) (ha : ∀ k, P.adjoint (i k) a = a)
    {m : V →ₗ[ℂ] U →ₗ[ℂ] ℝ → ℂ} {B : V → U → N → N → ℂ}
    (hm : IsAnalyticCoefficient (σ a) (U).subtype.flip m)
    (ho : OpenCellFormula m s μ c B) (k : H) (v : V) (f : U) :
    ho.pairing (ρ (i k) v) f = ho.pairing v (dual ρ (i k)⁻¹ f) := by
  apply hm.limit_commute (L := fun x f ↦ ho.pairing x f) ho.leading (ρ (i k)) _
    f (dual ρ (i k)⁻¹ f) _ v
  · intro x
    rw [h.2.1, ha]
  · intro x
    change f.val (ρ (i k) x) = f.val (ρ ((i k)⁻¹)⁻¹ x)
    rw [inv_inv]

set_option maxHeartbeats 800000 in
/-- The scalar integral at the identity is represented in the algebraic
inducing module itself. Admissibility controls the finite-dimensional
intertwining space used for the simultaneous tests.

Blueprint: unitary_shimura.admissible_integral
-/
theorem represented (h : IsGKModule P ρ σ) (i : H →* K)
    (hi : ∀ f, P.group.Regular f → G.Regular (f ∘ i))
    (hG : G.IsReductive) (hτ : G.IsRational τ) (ha : G.FiniteMultiplicities τ)
    (a : g) (ha' : ∀ k, P.adjoint (i k) a = a)
    (e : U →ₗ[ℂ] Module.Dual ℂ E)
    (hk : ∀ k f x, e (dual ρ (i k)⁻¹ f) x = e f (τ k x))
    {m : V →ₗ[ℂ] U →ₗ[ℂ] ℝ → ℂ} {B : V → U → N → N → ℂ}
    (hm : IsAnalyticCoefficient (σ a) (U).subtype.flip m)
    (ho : OpenCellFormula m s μ c B)
    (hz : ∀ f, e f = 0 → ∀ v, ∀ᵐ n ∂μ, B v f n 1 = 0) :
    ∀ v, ∃ x, ∀ f, e f x = ∫ n, B v f n 1 ∂μ := by
  refine Parabolic.leading_represented h i τ hi hG hτ ha e hk ho.pairing
    (ho.pairing_group h i a ha' hm) ?_
  intro f he v
  change (∫ n, B v f n 1 ∂μ) = 0
  rw [integral_congr_ae (show (fun n ↦ B v f n 1) =ᵐ[μ] fun _ ↦ 0 from hz f he v)]
  simp

end Langlands.RealCoveringGroups.OpenCellFormula
