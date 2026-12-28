import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.MinimalCentralizer
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.SeparatingGrading
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.MinimalWallGrading
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.SimpleRealWall

/-! # Minimal walls from a regular split family and simple representatives -/

noncomputable section

open Module LieAlgebra

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

universe w

variable {g : Type w} {V K I T u S : Type*} [Group K] [AddCommGroup V] [Module ℝ V]
  [LieRing g] [LieAlgebra ℂ g] [Fintype T] {P : HarishChandraPair K g} {Z : T → P.group.Lie}
  {D : V →ₗ[ℝ] g} {γ : I → Dual ℝ V} [Finite I] [HasCentralRadical ℂ g]
  [LieRing u] [LieAlgebra ℂ u] {i : u →ₗ⁅ℂ⁆ g}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 8200000 in
/-- One initial minimal parabolic and half trace for all the simple walls.

Blueprint: unitary_shimura.minimal_wall_family
-/
theorem minimal_wall_family (h : HasRelativeWeights D γ)
    (o : V) (ho : ∀ i, 0 < γ i o) (ha : ∀ v w, ⁅D v,D w⁆ = 0)
    (hd : ∀ v, D v ∈ derivedSeries ℂ g 1)
    (hr : ∀ x, (∀ i, 0 < γ i x) → LinearMap.range i.toLinearMap = positivePart (D x))
    (m₀ : CompactRealForm P.group Z)
    (hz : ∀ U, P.embedding U ∈ Submodule.span ℂ (Set.range fun j ↦ P.embedding (Z j)))
    (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hθ : ∀ X, θ X = X ↔ ∃ U, P.embedding U = X)
    (ht : ∀ v, θ (D v) = -D v)
    (hs : ∀ X, (∀ v, ⁅D v,X⁆ = 0) → θ X = -X → X ∈ Submodule.span ℂ (Set.range D))
    {σ : g →ₗ⋆[ℂ] g} (hσ : Function.Involutive σ) (hb : ∀ X Y, σ ⁅X,Y⁆ = ⁅σ X,σ Y⁆)
    (had : ∀ v k, σ (P.adjoint (m₀.a k)⁻¹ (D v)) = P.adjoint (m₀.a k)⁻¹ (D v))
    (hz' : ∀ j, σ (P.embedding (Z j)) = P.embedding (Z j))
    (r : S → I) (s : S → V → V)
    (hn : ∀ j, ∃ X : g, X ≠ 0 ∧ ∃ c : ℝ, c ≠ 0 ∧
      ∀ v, ⁅D v,X⁆ = ((c * γ (r j) v : ℝ) : ℂ) • X)
    (hfix : ∀ j v, γ (r j) v = 0 → s j v = v)
    (hp : ∀ j x, (∀ i, 0 < γ i x) → γ (r j) (s j x) = -γ (r j) x ∧
      ∀ i, i ≠ r j → 0 < γ i (s j x))
    (hk : ∀ j, ∃ k, ∀ v, P.adjoint k (D v) = D (s j v)) :
    ∃ ρ : V × V → ℂ, ∀ j, Nonempty (MinimalWallLevi.{w} P i
      (fun z : V × V ↦ D z.1 + Complex.I • D z.2) ρ (fun z ↦ (s j z.1,s j z.2))) := by
  obtain ⟨x,hx,hsep⟩ := h.separating_grading P hd o ho
  obtain ⟨C,grp,M,e,J,hred,hcomp,hj,hcap,hstab,hreg,hsplit⟩ :=
    h.minimal_centralizer x (fun i ↦ (hx i).ne') ha m₀ hz θ hi hθ ht hs hb had hz'
  have hD : (e.b.toLinearMap.restrictScalars ℝ).comp J = D := LinearMap.ext hj
  have hw : HasRelativeWeights ((e.b.toLinearMap.restrictScalars ℝ).comp J) γ := by
    rw [hD];exact h
  have hcomm (v) (X : lieCentralizer (D '' Set.univ)) : ⁅J v,X⁆ = 0 := by simpa using hsplit.central (v,0) X
  have hinv (v k) : M.adjoint k (J v) = J v := by simpa using hsplit.fixed k (v,0)
  have h₀ (v) (hv : ∀ i, γ i v ≠ 0) (X) :
      ⁅e.b (J v),X⁆ = 0 ↔ ∃ Y, e.b Y = X := by rw [hj];exact hreg v hv X
  have h₁ (v) : θ (e.b (J v)) = -e.b (J v) := by rw [hj,ht]
  have h₂ (v k) : σ (P.adjoint (m₀.a k)⁻¹ (e.b (J v))) = P.adjoint (m₀.a k)⁻¹ (e.b (J v)) :=
    by rw [hj,had]
  have h₃ (k) (hk' : P.adjoint k (e.b (J x)) = e.b (J x)) : ∃ l, k = e.i l := by
    rw [hj] at hk'
    exact (hstab k (hsep k hk')).imp fun _ he ↦ he.symm
  have hsp (X) (_ : X ∈ center ℂ (lieCentralizer (D '' Set.univ)))
      (hX : θ (e.b X) = -e.b X) : ∃ v w, X = J v + Complex.I • J w := by
    have hl (v) : ⁅D v,e.b X⁆ = 0 := by rw [← hj,← e.b.map_lie,hcomm,map_zero]
    obtain ⟨v,w,he⟩ := complex_span_parts (hs _ hl hX)
    exact ⟨v,w,e.faithful (by rw [map_add,map_smul,hj,hj,he])⟩
  have hx' (i) := (hx i).ne'
  obtain ⟨_,_,A,B,hA,_,hop⟩ := exists_graded_opposite e (hinv x) (hcomm x)
    (fun X ↦ (h₀ x hx' X).mp) (hw.real_spectrum x) hcap θ hi hθ (h₁ x)
  refine ⟨fun v ↦ halfTrace A.r (A.t (J v.1 + Complex.I • J v.2)),fun j ↦ ?_⟩
  obtain ⟨hy,hy'⟩ := hp j x hx
  have hy₀ (i) : γ i (s j x) ≠ 0 := by
    by_cases hh : i = r j
    · rw [hh,hy]
      exact neg_ne_zero.mpr (hx _).ne'
    exact (hy' i hh).ne'
  obtain ⟨_,B',hB⟩ := exists_graded e (hinv (s j x)) (hcomm (s j x))
    (fun X ↦ (h₀ _ hy₀ X).mp) (hw.real_spectrum _) hcap θ hi hθ (h₁ _)
  obtain ⟨k,hk'⟩ := hk j
  have hn' : ∃ X : g, X ≠ 0 ∧ ∃ c : ℝ, c ≠ 0 ∧
      ∀ v, ⁅e.b (J v),X⁆ = ((c * γ (r j) v : ℝ) : ℂ) • X := by
    simp only [hj]
    exact hn j
  obtain ⟨L,hm⟩ := simple_real_wall hw hcomm hinv m₀ hz θ hi hθ h₁ hσ hb h₂ hz' hsp
    hcap (fun v hv X ↦ (h₀ v hv X).mp) h₃ hn' hx hy hy' hA hB k
    (fun v hv ↦ by rw [hj,hk',hfix j v hv])
  refine minimal_wall_grading hsplit ?_ hop hB (h₀ _ hy₀) ?_ θ
    (fun U ↦ (hθ _).mpr ⟨U,rfl⟩) ?_ ?_ ?_ L hm
  · intro v
    rw [map_add,map_smul,hj,hj]
  · rw [hj,hr x hx]
  · intro v
    rw [map_add,map_smul,ht,ht,smul_neg,neg_add]
  · intro v
    dsimp only
    rw [map_add,map_smul,hk',hk']
  rw [hj,hj,hk']

end Langlands.RealCoveringGroups.StandardIntegral
