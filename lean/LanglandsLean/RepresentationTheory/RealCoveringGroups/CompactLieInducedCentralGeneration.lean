import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactLieInducedPBW
import Mathlib.RepresentationTheory.Intertwining

/-!
# Central generation from homogeneous lifts

Central lifts in each homogeneous degree imply generation of the compact multiplicity space by the enveloping algebra center.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V K : Type*} [LieRing g] [LieAlgebra ℂ g] [Group K]
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

local notation "U" => UniversalEnvelopingAlgebra ℂ g

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- If each compact intertwiner of bounded filtration degree agrees with
an equivariant central operator on the canonical inducing space modulo lower degree,
then each compact intertwiner is the action of a single central element.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_eq_center_smul_of_equivariant_homogeneous_lifts
    (k : LieSubalgebra ℂ g) (d : k →ₗ⁅ℂ⁆ Module.End ℂ V)
    (μ : Representation ℂ K V) (ρ : Representation ℂ K (compactLieInducedModule k d))
    (hLift : ∀ (n : ℕ) (f : μ.IntertwiningMap ρ),
      (∀ v, f v ∈ compactLieInducedFiltration k d n) →
      ∃ z : Subalgebra.center ℂ U,
        (∀ t v, ρ t ((z : U) • compactLieInducedGenerator k d v) =
          (z : U) • compactLieInducedGenerator k d (μ t v)) ∧
        ∀ v, f v - (z : U) • compactLieInducedGenerator k d v ∈ compactLieInducedFiltrationPrevious k d n)
    (f : μ.IntertwiningMap ρ) :
    ∃ z : Subalgebra.center ℂ U, ∀ v, f v = (z : U) • compactLieInducedGenerator k d v := by
  classical
  let E := compactLieInducedModule k d
  let F := compactLieInducedFiltration k d
  let j := compactLieInducedGenerator k d
  let b := Module.finBasis ℂ V
  have hbound (i : Fin (Module.finrank ℂ V)) : ∃ n, f (b i) ∈ F n := by
    have hsup : f (b i) ∈ ⨆ n, F n := by
      rw [iSup_compactLieInducedFiltration]
      exact Submodule.mem_top
    exact (Submodule.mem_iSup_of_directed F (compactLieInducedFiltration_mono k d).directed_le).mp hsup
  choose n hn using hbound
  let m := Finset.univ.sup n
  have hm (v : V) : f v ∈ F m := by
    rw [← b.sum_repr v]
    simp only [map_sum, map_smul]
    exact (F m).sum_mem (fun i hi ↦ (F m).smul_mem _
      (compactLieInducedFiltration_mono k d (Finset.le_sup hi) (hn i)))
  have hbounded (n : ℕ) (f : μ.IntertwiningMap ρ) (hf : ∀ v, f v ∈ F n) :
      ∃ z : Subalgebra.center ℂ U, ∀ v, f v = (z : U) • j v := by
    induction n generalizing f with
    | zero =>
      obtain ⟨z, _, hz⟩ := hLift 0 f hf
      refine ⟨z, fun v ↦ sub_eq_zero.mp ?_⟩
      exact hz v
    | succ n ih =>
      obtain ⟨z, hcz, hz⟩ := hLift (n + 1) f hf
      let c : μ.IntertwiningMap ρ :=
        ⟨(Algebra.lsmul ℂ ℂ E (z : U)).comp j, fun t ↦ LinearMap.ext fun v ↦ (hcz t v).symm⟩
      let f₀ := f - c
      have hf₀ (v : V) : f₀ v ∈ F n := hz v
      obtain ⟨w, hw⟩ := ih f₀ hf₀
      refine ⟨w + z, fun v ↦ ?_⟩
      have he : f v - (z : U) • j v = (w : U) • j v := hw v
      change f v = ((w : U) + (z : U)) • j v
      exact (sub_eq_iff_eq_add.mp he).trans (add_smul _ _ _).symm
  exact hbounded m f hm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- If each compact intertwiner of bounded filtration degree agrees with
a central operator on the canonical inducing space modulo lower degree,
then each compact intertwiner is the action of a single central element.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_eq_center_smul_of_homogeneous_lifts
    (k : LieSubalgebra ℂ g) (d : k →ₗ⁅ℂ⁆ Module.End ℂ V)
    (μ : Representation ℂ K V) (ρ : Representation ℂ K (compactLieInducedModule k d))
    (hcenter : ∀ (t : K) (z : Subalgebra.center ℂ U) (v : V),
      ρ t ((z : U) • compactLieInducedGenerator k d v) =
        (z : U) • compactLieInducedGenerator k d (μ t v))
    (hLift : ∀ (n : ℕ) (f : μ.IntertwiningMap ρ),
      (∀ v, f v ∈ compactLieInducedFiltration k d n) →
      ∃ z : Subalgebra.center ℂ U, ∀ v,
        f v - (z : U) • compactLieInducedGenerator k d v ∈ compactLieInducedFiltrationPrevious k d n)
    (f : μ.IntertwiningMap ρ) :
    ∃ z : Subalgebra.center ℂ U, ∀ v, f v = (z : U) • compactLieInducedGenerator k d v := by
  apply exists_eq_center_smul_of_equivariant_homogeneous_lifts k d μ ρ _ f
  intro n a ha
  obtain ⟨z, hz⟩ := hLift n a ha
  exact ⟨z, fun t v ↦ hcenter t z v, hz⟩

end Langlands.RealCoveringGroups
