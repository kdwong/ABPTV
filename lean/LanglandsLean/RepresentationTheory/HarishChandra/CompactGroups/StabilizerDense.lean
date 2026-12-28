import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.StabilizerEquation
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.SeparatingTranslate
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.InvariantMoments
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.InvariantMajorant
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactFixing

/-! # All algebraic components of a real compact stabilizer -/

noncomputable section

open MeasureTheory Set Module Langlands.RealCoveringGroups
open scoped ComplexConjugate

namespace Langlands.HarishChandra.Jacquet.CompactRealForm

variable {K J : Type*} [Group K] [Fintype J] {G : ComplexAffineGroup K}
  {Z : J → G.Lie} (M : CompactRealForm G Z)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {V H : Type*} [Group H] [AddCommGroup V] [Module ℂ V]
  {A : ComplexAffineGroup H} {ρ : Representation ℂ K V}

set_option maxHeartbeats 2300000 in
/-- The compact stabilizer is Zariski dense in the full algebraic stabilizer
when the compact orbits of the given vectors are real.

Blueprint: harish_chandra.stabilizer_dense
-/
theorem stabilizer_dense (h : G.IsRational ρ) (S : Set V) {σ : V →ₗ⋆[ℂ] V}
    (hs : ∀ v ∈ S, ∀ u, σ (ρ (M.a u)⁻¹ v) = ρ (M.a u)⁻¹ v)
    (j : GroupEmbedding A G) (hc : ∀ u, (∀ v ∈ S, ρ (M.a u) v = v) → M.a u ∈ Set.range j.i)
    (z : K) (hz : ∀ v ∈ S, ρ z v = v) : z ∈ Set.range j.i := by
  by_contra hn
  obtain ⟨C,hC,ht⟩ := M.compact_fixing h S
  let T : Set M.L := C
  have hT : IsCompact T := isCompact_iff_compactSpace.mpr hC
  obtain ⟨f,hf⟩ := M.separating_translate j z T hT (fun k hk ↦ hc k ((ht k).mp hk)) hn
  obtain ⟨g,hg,_⟩ := Orbit.invariant_value G 0 f z
  let F := fun k ↦ (G.point (z * M.a k) f - G.point (M.a k) f).re
  have h₁ : Continuous F :=
    Complex.continuous_re.comp
      (((M.continuous g).congr (fun k ↦ hg (M.a k))).sub (M.continuous f))
  refine (M.invariant_majorant z T F h₁ hf ?_).elim fun p hp ↦
    M.no_positive_difference z p f hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  intro k hk
  have hne : ¬ ∀ v ∈ S, ρ (M.a k) v = v := fun h' ↦ hk ((ht k).mpr h')
  push Not at hne
  obtain ⟨v,hv,hv'⟩ := hne
  exact M.stabilizer_equation h v (hs v hv) z (hz v hv) k hv'

end Langlands.HarishChandra.Jacquet.CompactRealForm
