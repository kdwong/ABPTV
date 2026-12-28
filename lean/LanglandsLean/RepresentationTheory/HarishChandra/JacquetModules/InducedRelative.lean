import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.InducedWeights
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.StrictOrdinary
import LanglandsLean.RepresentationTheory.HarishChandra.Families.SplitEvaluation

/-! # Relative exponents from affine lines on the whole induction -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p l g E V : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {τ : Representation ℂ H E}
  (P : HarishChandraPair K g)
  (σ : ℂ → g →ₗ⁅ℂ⁆ Module.End ℂ V)

variable {P σ} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {A : Splitting e p} {ν : ℂ → LieCharacter ℂ l} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  {q : IntertwiningMap (ρ.comp e.i) τ}
  (h : IsCompactFamily P A.j A.r ν (fun _ ↦ d) σ q)


open Jacquet

variable {J : Set l} (hJ : ∀ Y ∈ J, ∃ (Z : l) (c : ℂ), c ≠ 0 ∧ ⁅Z,Y⁆ = c • Y)
  {a : l} {u : Type*} [LieRing u] [LieAlgebra ℂ u] {i : u →ₗ⁅ℂ⁆ g}
  (hi : Submodule.span ℂ (Set.range i) =
    Submodule.span ℂ (A.positiveDirections a ∪ e.b '' J))

variable {s I : Type*} [LieRing s] [LieAlgebra ℂ s] [FiniteDimensional ℂ s] [IsKilling ℂ s]
  {j : s →ₗ⁅ℂ⁆ g} {t : LieSubalgebra ℂ s} [t.IsCartanSubalgebra]
  {Δ : t} {Z : I → t}
  (hr : IsCartanRefinement j t Δ i Z)
  (ht : ∀ X : t, ∃ Y, A.j Y = j X)
  (hn : ∀ X : positiveRootSubalgebra t Δ, ∃ Y, A.j Y = j X)
  {p' : Type*} [LieRing p'] [LieAlgebra ℂ p'] {B : Splitting e p'}
  [HasCentralRadical ℂ g] (L : IsGradingLine e a ν) (ho : Opposite A B a)
  (hτ : IsGKModule Q τ d) [(joint τ d).IsIrreducible] (ha : Q.group.FiniteMultiplicities τ)
  (hM : power (d '' J) 1 ≠ ⊤)
  (hg : ∀ z, IsFinitelyGeneratedLieAction ((σ z).comp i))
  (hj : ∀ X : g, ∃ Y : s, ∀ Z, ⁅X - j Y,j Z⁆ = 0)
  (hK : ∀ k, ∃ a : s →ₗ⁅ℂ⁆ s, (∀ X, P.adjoint k (j X) = j (a X)) ∧
      ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ s),
        UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp a) z.val = z.val)

set_option quotPrecheck false
local notation "R₀" => IsKilling.rootSystem t
local notation "ζ₀" => ((killingForm ℂ g (e.b a)).comp (j.comp t.incl).toLinearMap)

include h hJ hi hr ht hn L ho hτ ha hM hg hj hK

set_option maxHeartbeats 3300000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The ordinary bound may allow equality at the evaluation slope.
On the kernel of evaluation the resulting bound is strict.

Blueprint: harish_chandra.induced_relative
-/
theorem IsCompactFamily.induced_relative [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
    {ω : ℂ} (hω : ∀ v, d a v = ω • v) (x : I) (he : j (Z x) = e.b a)
    (hb : ∀ X : g, ∃ y Y W, X = j (Z y) + i Y + P.embedding W)
    {R : Type*} [Countable R] (T : R → g) (α : R → I → ℂ)
    (hT : Submodule.span ℂ (Set.range i) = Submodule.span ℂ (Set.range T))
    (hα : ∀ k y, ⁅j (Z y),T k⁆ = α k y • T k)
    (hx : ∀ k, ∃ t : ℝ, 0 ≤ t ∧ α k x = t)
    (hbnd : ∀ (w : (R₀).weylGroup) (c : I → ℂ),
      let b := RootPairing.Equiv.weightEquiv R₀ R₀ w.1 ζ₀
      (∀ (X : t) (Y : P.group.Lie), j X = P.embedding Y → b X = 0) →
      (¬{z : ℂ | IsOrdinaryWeight (σ z) i (fun y ↦ j (Z y))
        (fun y ↦ c y + z * b (Z y))}.Countable) →
      (ν 0 a + halfTrace A.r (A.t a) + ω).re < (c x).re ∨
        c x = ν 0 a + halfTrace A.r (A.t a) + ω ∧
        ∀ y, b (Z y) = killingForm ℂ g (e.b a) (j (Z y))) :
    ∃ S : Set (ℂ × ℂ), S.Countable ∧
      (∀ k ∈ S, (ν 0 a + halfTrace A.r (A.t a) + ω).re < k.1.re) ∧
      ∃ D : Set ℂ, ¬D.Countable ∧ ∀ z ∈ D, ∀ (μ : ℂ) (f : Module.Dual ℂ V),
      (∃ v, q v = 0 ∧ f v ≠ 0) → (∀ X v, q v = 0 → f (σ z (i X) v) = 0) →
      (∀ v, q v = 0 → f (σ z (e.b a) v) = μ • f v) → ∃ k ∈ S, μ = k.1 + z * k.2 := by
  obtain ⟨r,D,hD,h₀,hw⟩ := h.induced_weights hJ hi hr ht hn L ho hτ ha hM hg hj hK
  let U := LinearMap.ker q.toLinearMap
  let η := killingForm ℂ g (e.b a)
  let χ := ν 0 a + halfTrace A.r (A.t a) + ω
  let b := fun w : (R₀).weylGroup ↦ RootPairing.Equiv.weightEquiv R₀ R₀ w.1 ζ₀
  have hU (z y) : U ≤ U.comap (σ z (j (Z y))) := by
    obtain ⟨W,hW⟩ := ht (Z y)
    intro v hv
    change q v = 0 at hv
    change q (σ z (j (Z y)) v) = 0
    rw [← hW,h.parabolic,hv,map_zero]
  have h₁ (z) (hz : z ∈ D) (μ) (hμ : IsOrdinaryWeight (σ z) i (fun y ↦ j (Z y)) μ) :
      ∃ w, (∀ y, μ y = r w y + z * b w (Z y)) ∧
        (χ.re < (r w x).re ∨ r w x = χ ∧ (fun y ↦ b w (Z y)) = fun y ↦ η (j (Z y))) := by
    obtain ⟨w,h1,h2,h3⟩ := hw z hz μ hμ
    refine ⟨w,h1,?_⟩
    exact (hbnd w (r w) h2 h3).imp_right fun h ↦ ⟨h.1,funext h.2⟩
  have hP := ho.parameter (lie_self _) L.slope
  have hc (X) : ⁅e.b a,e.b X⁆ = 0 := by rw [← e.b.map_lie,ho.central,map_zero]
  have := P.finite
  have h₂ := h.relative_evaluation L.affine hP L.compact hJ hi ho hτ ha
    (L.coordinates ho) (fun Y ↦ killing_quadratic P (e.b a) ho.semisimple _ (hc Y))
    (fun y ↦ j (Z y)) (fun y ↦ ht (Z y)) (fun y ↦ hr.stable (Z y)) hb
    (fun z _ ↦ hg z) h₀ hω x he
  have := RootPairing.finite_weylGroup R₀
  obtain ⟨S,hS,hs,E,he',hE⟩ := hr.strict_ordinary (σ := σ) U x χ
    (fun y ↦ η (j (Z y))) hD (fun z _ ↦ hg z) (fun z _ ↦ h.minimal_kernel hi z)
    (fun z _ ↦ hU z) T α hT hα hx r (fun w y ↦ b w (Z y)) h₁ h₂
  rw [he] at hE
  exact ⟨S,hS,hs,E,he',hE⟩

end Langlands.HarishChandra.Parabolic
