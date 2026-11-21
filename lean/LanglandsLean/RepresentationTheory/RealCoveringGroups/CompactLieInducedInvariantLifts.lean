import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactLieInducedCentralGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactLieInducedProjection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactLieInducedSymbols

/-!
# Central generation from invariant symbols

If compact-type maps into the graded induced module have scalar symbols
and invariant symbols lift to adjoint invariants, then the enveloping
algebra center generates the compact multiplicity space.
-/

noncomputable section

open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V K E H : Type*} [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [IsTopologicalGroup K] [T2Space K] [CompactSpace K]

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- Compact exactness, invariant lifting and degree descent give central
generation of the compact-type intertwiners when the symmetrized lifts are fixed.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_eq_center_smul_of_fixed_invariant_symbol_lifts
    (k : LieSubalgebra ℂ g) (d : k →ₗ⁅ℂ⁆ Module.End ℂ V)
    (p : Submodule ℂ g) (h : IsCompl p k.toSubmodule)
    (π : g →ₗ[ℂ] p) (hπ : ∀ X : g, X - (π X : g) ∈ k)
    {ιp ιk : Type*} [LinearOrder ιp] [LinearOrder ιk]
    (bp : Module.Basis ιp ℂ p) (bk : Module.Basis ιk ℂ k)
    (ρ : Representation ℂ K (compactLieInducedModule k d))
    (μ : Representation ℂ K V) (σ : K →* (U ≃ₐ[ℂ] U)) (r : Representation ℂ K g)
    (rP : Representation ℂ K p) (hrP : ∀ (t : K) (x : p), (rP t x : g) = r t (x : g))
    (hσ : ∀ t X, σ t (ι X) = ι (r t X))
    (hρgen : ∀ t v, ρ t (compactLieInducedGenerator k d v) = compactLieInducedGenerator k d (μ t v))
    (hρ : ∀ t (u : U) w, ρ t (u • w) = σ t u • ρ t w)
    (hfixed : ∀ (n : ℕ) (b : Sym[ℂ]^n g) (S : Sym[ℂ]^n g →ₗ[ℂ] U),
      (∀ x : Fin n → g, S (SymmetricPower.tprod ℂ x) =
        (n.factorial : ℂ)⁻¹ • ∑ e : Equiv.Perm (Fin n), ((List.ofFn (x ∘ e)).map ⇑ι).prod) →
      (∀ X : g, ∃ D : Sym[ℂ]^n g →ₗ[ℂ] Sym[ℂ]^n g,
        (∀ x : Fin n → g, D (SymmetricPower.tprod ℂ x) =
          ∑ i : Fin n, SymmetricPower.tprod ℂ (Function.update x i ⁅X, x i⁆)) ∧ D b = 0) →
      ∀ t, σ t (S b) = S b)
    (hμ : IsSmoothFiniteRepresentation (I := I) inferInstance μ)
    (hP : Module.Finite ℂ p) (hrPs : IsSmoothFiniteRepresentation (I := I) hP rP)
    (hscalar : ∀ (n : ℕ) (R : Representation ℂ K (Sym[ℂ]^n p)),
      (∀ t (x : Fin n → p), R t (SymmetricPower.tprod ℂ x) = SymmetricPower.tprod ℂ (rP t ∘ x)) →
      ∀ a : μ.IntertwiningMap (R.tprod μ),
        ∃ s : Sym[ℂ]^n p, (∀ t, R t s = s) ∧ ∀ v, a v = s ⊗ₜ[ℂ] v)
    (hlift : ∀ (n : ℕ) (R : Representation ℂ K (Sym[ℂ]^n p)),
      (∀ t (x : Fin n → p), R t (SymmetricPower.tprod ℂ x) = SymmetricPower.tprod ℂ (rP t ∘ x)) →
      ∀ (s : Sym[ℂ]^n p), (∀ t, R t s = s) →
      ∀ (A : Sym[ℂ]^n g →ₗ[ℂ] Sym[ℂ]^n p),
        (∀ x : Fin n → g, A (SymmetricPower.tprod ℂ x) = SymmetricPower.tprod ℂ (π ∘ x)) →
        ∃ b : Sym[ℂ]^n g, A b = s ∧ ∀ X : g, ∃ D : Sym[ℂ]^n g →ₗ[ℂ] Sym[ℂ]^n g,
          (∀ x : Fin n → g, D (SymmetricPower.tprod ℂ x) =
            ∑ i : Fin n, SymmetricPower.tprod ℂ (Function.update x i ⁅X, x i⁆)) ∧ D b = 0)
    (f : μ.IntertwiningMap ρ) :
    ∃ z : Subalgebra.center ℂ U, ∀ v, f v = (z : U) • compactLieInducedGenerator k d v := by
  apply exists_eq_center_smul_of_equivariant_homogeneous_lifts k d μ ρ _ f
  intro n a ha
  obtain ⟨R, hR⟩ := exists_symmetricPower_representation rP n
  obtain ⟨Q, T, hT, hQ, hword⟩ :=
    exists_compactLieInduced_symbol_intertwiner k d p h bp bk n ρ μ σ r rP hrP R hR hσ hρgen hρ
  obtain ⟨c, hc⟩ := exists_intertwining_lift_of_compactLieInduced_symbol k d p n μ ρ rP R hR
    hμ hP hrPs Q T hT hQ a ha
  obtain ⟨s, hs, hsc⟩ := hscalar n R hR c
  obtain ⟨A, hA, _⟩ := existsUnique_symmetricPower_map π n
  obtain ⟨b, hb, hbinv⟩ := hlift n R hR s hs A hA
  obtain ⟨S, hS, hdeg, hlead⟩ := exists_enveloping_symmetrization (g := g) n
  let z : Subalgebra.center ℂ U := ⟨S b, enveloping_symmetrization_mem_center n b S hS hbinv⟩
  refine ⟨z, ?_, symmetrization_lifts_induced_symbol k d p π hπ n A hA b S hdeg hlead
    T.toLinearMap hword a ha ?_⟩
  · intro t v
    change ρ t (S b • compactLieInducedGenerator k d v) =
      S b • compactLieInducedGenerator k d (μ t v)
    rw [hρ, hfixed n b S hS hbinv t, hρgen]
  · intro v
    rw [hb, ← hsc v]
    exact hc v

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- Compact exactness, invariant lifting and degree descent give central
generation of the compact-type intertwiners.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_eq_center_smul_of_invariant_symbol_lifts
    (k : LieSubalgebra ℂ g) (d : k →ₗ⁅ℂ⁆ Module.End ℂ V)
    (p : Submodule ℂ g) (h : IsCompl p k.toSubmodule)
    (π : g →ₗ[ℂ] p) (hπ : ∀ X : g, X - (π X : g) ∈ k)
    {ιp ιk : Type*} [LinearOrder ιp] [LinearOrder ιk]
    (bp : Module.Basis ιp ℂ p) (bk : Module.Basis ιk ℂ k)
    (ρ : Representation ℂ K (compactLieInducedModule k d))
    (μ : Representation ℂ K V) (σ : K →* (U ≃ₐ[ℂ] U)) (r : Representation ℂ K g)
    (rP : Representation ℂ K p) (hrP : ∀ (t : K) (x : p), (rP t x : g) = r t (x : g))
    (hσ : ∀ t X, σ t (ι X) = ι (r t X))
    (hρgen : ∀ t v, ρ t (compactLieInducedGenerator k d v) = compactLieInducedGenerator k d (μ t v))
    (hρ : ∀ t (u : U) w, ρ t (u • w) = σ t u • ρ t w)
    (hcenter : ∀ (t : K) (z : Subalgebra.center ℂ U), σ t (z : U) = (z : U))
    (hμ : IsSmoothFiniteRepresentation (I := I) inferInstance μ)
    (hP : Module.Finite ℂ p) (hrPs : IsSmoothFiniteRepresentation (I := I) hP rP)
    (hscalar : ∀ (n : ℕ) (R : Representation ℂ K (Sym[ℂ]^n p)),
      (∀ t (x : Fin n → p), R t (SymmetricPower.tprod ℂ x) = SymmetricPower.tprod ℂ (rP t ∘ x)) →
      ∀ a : μ.IntertwiningMap (R.tprod μ),
        ∃ s : Sym[ℂ]^n p, (∀ t, R t s = s) ∧ ∀ v, a v = s ⊗ₜ[ℂ] v)
    (hlift : ∀ (n : ℕ) (R : Representation ℂ K (Sym[ℂ]^n p)),
      (∀ t (x : Fin n → p), R t (SymmetricPower.tprod ℂ x) = SymmetricPower.tprod ℂ (rP t ∘ x)) →
      ∀ (s : Sym[ℂ]^n p), (∀ t, R t s = s) →
      ∀ (A : Sym[ℂ]^n g →ₗ[ℂ] Sym[ℂ]^n p),
        (∀ x : Fin n → g, A (SymmetricPower.tprod ℂ x) = SymmetricPower.tprod ℂ (π ∘ x)) →
        ∃ b : Sym[ℂ]^n g, A b = s ∧ ∀ X : g, ∃ D : Sym[ℂ]^n g →ₗ[ℂ] Sym[ℂ]^n g,
          (∀ x : Fin n → g, D (SymmetricPower.tprod ℂ x) =
            ∑ i : Fin n, SymmetricPower.tprod ℂ (Function.update x i ⁅X, x i⁆)) ∧ D b = 0)
    (f : μ.IntertwiningMap ρ) :
    ∃ z : Subalgebra.center ℂ U, ∀ v, f v = (z : U) • compactLieInducedGenerator k d v := by
  refine exists_eq_center_smul_of_fixed_invariant_symbol_lifts k d p h π hπ bp bk ρ μ σ r rP hrP
    hσ hρgen hρ ?_ hμ hP hrPs hscalar hlift f
  intro n b S hS hbinv t
  exact hcenter t ⟨S b, enveloping_symmetrization_mem_center n b S hS hbinv⟩

end Langlands.RealCoveringGroups
