import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ReductiveCentralizerPair
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.StabilizerVanishing
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.SplitLeviInvolution
import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.ComplexSpanParts
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RelativeCentralizers

/-! # The minimal Levi pair centralizing the split directions -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

open Jacquet

universe w

variable {g : Type w} {V K I T : Type*} [Group K] [AddCommGroup V] [Module ℝ V]
  [LieRing g] [LieAlgebra ℂ g] [Fintype T] {P : HarishChandraPair K g} {Z : T → P.group.Lie}
  {D : V →ₗ[ℝ] g} {γ : I → Dual ℝ V} [HasCentralRadical ℂ g]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 4200000 in
/-- The full compact stabilizer, the common zero weight space and the split sum.

Blueprint: harish_chandra.minimal_centralizer
-/
theorem HasRelativeWeights.minimal_centralizer (h : HasRelativeWeights D γ)
    (o : V) (ho : ∀ i, γ i o ≠ 0) (ha : ∀ v w, ⁅D v,D w⁆ = 0)
    (m₀ : CompactRealForm P.group Z)
    (hz : ∀ U, P.embedding U ∈ Submodule.span ℂ (Set.range fun j ↦ P.embedding (Z j)))
    (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hθ : ∀ X, θ X = X ↔ ∃ U, P.embedding U = X)
    (ht : ∀ v, θ (D v) = -D v)
    (hs : ∀ X, (∀ v, ⁅D v,X⁆ = 0) → θ X = -X → X ∈ Submodule.span ℂ (Set.range D))
    {σ : g →ₗ⋆[ℂ] g} (hb : ∀ X Y, σ ⁅X,Y⁆ = ⁅σ X,σ Y⁆)
    (had : ∀ v k, σ (P.adjoint (m₀.a k)⁻¹ (D v)) = P.adjoint (m₀.a k)⁻¹ (D v))
    (hz' : ∀ j, σ (P.embedding (Z j)) = P.embedding (Z j)) :
    let S := D '' Set.univ
    ∃ (C : Type w) (_ : Group C) (M : HarishChandraPair C (lieCentralizer S))
      (e : PairEmbedding M P) (J : V →ₗ[ℝ] (lieCentralizer S)),
      HasCentralRadical ℂ (lieCentralizer S) ∧ HasCentralRadical ℂ M.group.Lie ∧
      (∀ v, e.b (J v) = D v) ∧ (∀ X U, e.b X = P.embedding U → ∃ Z, e.di Z = U) ∧
      (∀ k, (∀ v, P.adjoint k (D v) = D v) → k ∈ Set.range e.i) ∧
      (∀ x, (∀ i, γ i x ≠ 0) → ∀ X, ⁅D x,X⁆ = 0 ↔ ∃ Y, e.b Y = X) ∧
      IsSplitLevi M (fun y : V × V ↦ J y.1 + Complex.I • J y.2) := by
  intro S
  obtain ⟨C,grp,M,e,hred,hcomp,he,hcap,hfix,hker⟩ :=
    h.reductive_centralizer_pair Set.univ m₀ hz θ hi hθ ht hb
      (fun v ↦ by simpa using had v 1) hz'
  let J : V →ₗ[ℝ] (lieCentralizer S) :=
    { toFun := fun v ↦ ⟨D v,by
        rw [mem_lieCentralizer]
        rintro _ ⟨w,_,rfl⟩
        exact ha w v⟩
      map_add' := fun v w ↦ Subtype.ext (map_add D v w)
      map_smul' := fun t v ↦ Subtype.ext (map_smul D t v) }
  have hj (v) : e.b (J v) = D v := by rw [he];rfl
  have h₀ (X) (v) : ⁅D v,e.b X⁆ = 0 := by
    rw [he]
    exact (mem_lieCentralizer _ _).mp X.property _ ⟨v,Set.mem_univ _,rfl⟩
  have hreg (x) (hx : ∀ i, γ i x ≠ 0) (X) : ⁅D x,X⁆ = 0 ↔ ∃ Y, e.b Y = X := by
    constructor
    · intro hX
      refine ⟨⟨X,?_⟩,by rw [he];rfl⟩
      rw [mem_lieCentralizer]
      rintro _ ⟨v,_,rfl⟩
      exact h.centralizes (fun i hi ↦ False.elim (hx i hi)) hX
    rintro ⟨Y,rfl⟩
    exact h₀ Y x
  refine ⟨C,grp,M,e,J,hred,hcomp,hj,hcap,?_,hreg,?_⟩
  · intro k hk
    refine (e.toGroup.mem_range k).mpr fun a ha ↦
      m₀.stabilizer_vanishing P.rational S (σ := σ) ?_ a ((hker a).mp ha) k ?_
    · rintro _ ⟨v,_,rfl⟩
      exact had v
    rintro _ ⟨v,_,rfl⟩
    exact hk v
  obtain ⟨φ,hφ,hb',hK⟩ := restrict_cartan (hreg o ho) hcap θ hi hθ (ht o)
  have hf (k v) : M.adjoint k (J v) = J v := by
    apply e.faithful
    rw [← e.equivariant,hj]
    exact hfix k _ ⟨v,Set.mem_univ _,rfl⟩
  refine split_levi_involution φ hφ hK ?_ ?_ ?_ ?_
  · intro y X
    apply e.faithful
    rw [e.b.map_lie,map_add,map_smul,hj,hj,add_lie,smul_lie,h₀,h₀,smul_zero,add_zero,map_zero]
  · intro k y
    rw [map_add,map_smul,hf,hf]
  · intro y
    apply e.faithful
    rw [hb',map_neg,map_add,map_smul,hj,hj,map_add,map_smul,ht,ht,smul_neg,neg_add]
  intro X hx
  obtain ⟨v,w,hw⟩ := complex_span_parts (hs (e.b X) (h₀ X) (by rw [← hb',hx,map_neg]))
  exact ⟨(v,w),e.faithful (by dsimp only;rw [map_add,map_smul,hj,hj,hw])⟩

end Langlands.HarishChandra.Parabolic
