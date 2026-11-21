import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralGenerationSimpleQuotients
import LanglandsLean.RepresentationTheory.RealCoveringGroups.JointActionAlgebraSurjection

/-!
# Central generation and uniqueness of irreducible joint quotients

The actions on each quotient descend from the common source. Compact
exactness compares two irreducible quotients whose central scalars agree.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- Two irreducible quotients of a common smooth locally finite joint
module are equivalent if the compact multiplicity space is generated
by a family of operators acting by the same scalars on both quotients.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_jointEquiv_of_central_generation
    {E H K g V U S T Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    [Group K] [TopologicalSpace K] [ChartedSpace H K] [IsTopologicalGroup K]
    [T2Space K] [CompactSpace K]
    [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [AddCommGroup S] [Module ℂ S] [AddCommGroup T] [Module ℂ T]
    (ρ : Representation ℂ K V) (d : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (μ : Representation ℂ K U)
    (hμ : IsSmoothFiniteRepresentation (I := I) inferInstance μ)
    (hV : IsSmoothLocallyFinite (I := I) ρ) (i : μ.IntertwiningMap ρ)
    (c : Z → jointActionAlgebra ρ d) (χ : Z → ℂ)
    (hgen : ∀ f : μ.IntertwiningMap ρ, ∃ z : Z, ∀ u, f u = c z • i u)
    (π : Representation ℂ K S) (l : g →ₗ⁅ℂ⁆ Module.End ℂ S)
    (τ : Representation ℂ K T) (r : g →ₗ⁅ℂ⁆ Module.End ℂ T)
    [IsSimpleModule (jointActionAlgebra π l) S] [IsSimpleModule (jointActionAlgebra τ r) T]
    (p : V →ₗ[ℂ] S) (q : V →ₗ[ℂ] T) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hpK : ∀ k v, p (ρ k v) = π k (p v)) (hqK : ∀ k v, q (ρ k v) = τ k (q v))
    (hpL : ∀ X v, p (d X v) = l X (p v)) (hqL : ∀ X v, q (d X v) = r X (q v))
    (hpμ : ∃ u, p (i u) ≠ 0) (hqμ : ∃ u, q (i u) ≠ 0)
    (hpχ : ∀ z v, p (c z • v) = χ z • p v) (hqχ : ∀ z v, q (c z • v) = χ z • q v) :
    ∃ e : S ≃ₗ[ℂ] T, (∀ k s, e (π k s) = τ k (e s)) ∧ ∀ X s, e (l X s) = r X (e s) := by
  let A := jointActionAlgebra ρ d
  let κ := jointActionCompactHom ρ d
  obtain ⟨mS, sS, hS, hπ, hl, P, hP⟩ := exists_jointAction_simpleQuotient ρ d π l p hp hpK hpL
  obtain ⟨mT, sT, hT, hτ, hr, Q, hQ⟩ := exists_jointAction_simpleQuotient ρ d τ r q hq hqK hqL
  let := mS
  let := mT
  let := sS
  let := sT
  let := hS
  let := hT
  have hρ : algebraActionRepresentation κ V = ρ := algebraActionRepresentation_jointActionCompactHom ρ d
  have hV' : IsSmoothLocallyFinite (I := I) (algebraActionRepresentation κ V) := hρ.symm ▸ hV
  let j : μ.IntertwiningMap (algebraActionRepresentation κ V) :=
    ⟨i.toLinearMap, fun k ↦ by rw [hρ]; exact i.isIntertwining' k⟩
  have hj (u : U) : j u = i u := rfl
  have hg (f : μ.IntertwiningMap (algebraActionRepresentation κ V)) :
      ∃ z : Z, ∀ u, f u = c z • j u := by
    let f' : μ.IntertwiningMap ρ :=
      ⟨f.toLinearMap, fun k ↦ LinearMap.ext fun u ↦
        (f.isIntertwining _ _ k u).trans (congrArg (fun r ↦ r k (f u)) hρ)⟩
    exact hgen f'
  have hPS : Function.Surjective P := fun s ↦ by
    obtain ⟨v, hv⟩ := hp s
    exact ⟨v, (hP v).trans hv⟩
  have hQT : Function.Surjective Q := fun t ↦ by
    obtain ⟨v, hv⟩ := hq t
    exact ⟨v, (hQ v).trans hv⟩
  have hPμ : ∃ u, P (j u) ≠ 0 := by simpa only [hj, hP] using hpμ
  have hQμ : ∃ u, Q (j u) ≠ 0 := by simpa only [hj, hQ] using hqμ
  have hPχ (z : Z) (s : S) : c z • s = χ z • s := by
    obtain ⟨v, rfl⟩ := hPS s
    rw [← P.map_smul, hP, hP]
    exact hpχ z v
  have hQχ (z : Z) (t : T) : c z • t = χ z • t := by
    obtain ⟨v, rfl⟩ := hQT t
    rw [← Q.map_smul, hQ, hQ]
    exact hqχ z v
  obtain ⟨e⟩ := nonempty_equiv_simpleQuotients_of_central_generation I κ μ hμ hV'
    j c χ hg P Q hPS hQT hPμ hQμ hPχ hQχ
  refine ⟨e.restrictScalars ℂ, ?_, ?_⟩
  · intro k s
    rw [← hπ, ← hτ]
    exact e.map_smul (κ k) s
  · intro X s
    rw [← hl, ← hr]
    exact e.map_smul (⟨d X, Algebra.subset_adjoin (Or.inr ⟨X, rfl⟩)⟩ : A) s

end Langlands.RealCoveringGroups
