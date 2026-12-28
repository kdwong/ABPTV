import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.FiniteOpenOrbit
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.FlatDenominator
import LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.InvariantCoefficient

/-! # The compact orbits on the Lie algebra centre -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups

namespace Langlands.HarishChandra

variable {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  {G : ComplexAffineGroup K} {ρ : Representation ℂ K V}

/-- The orbit of a vector killed by the Lie action of the compact group
is finite, with no connectedness assumption.

Blueprint: harish_chandra.finite_central_orbit
-/
theorem Orbit.finite_orbit_of_differential [Module.Finite ℂ G.Lie] [Module.Finite ℂ V]
    (h : G.IsRational ρ) (v : V)
    (hd : ∀ Y : G.Lie, ∃ T : End ℂ V, G.HasDifferential ρ Y T ∧ T v = 0) :
    (Set.range fun k ↦ ρ k v).Finite := by
  classical
  let b := Module.finBasis ℂ V
  choose a ha using fun i ↦ h.2 v (b.coord i)
  change ∀ i k, G.point k (a i) = (b.coord i) (ρ k v) at ha
  have ht (i) : ∃ t : G.Coord, G.point 1 t = 1 ∧
      t * (a i - algebraMap ℂ G.Coord (b.coord i v)) = 0 := by
    refine identity_denominator G _ ?_ (fun Y ↦ ?_)
    · rw [map_sub,ha,map_one ρ,End.one_apply,AlgHom.commutes,Algebra.algebraMap_self_apply,sub_self]
    obtain ⟨T,hT,h₀⟩ := hd Y
    rw [map_sub,invariant_coefficient hT v h₀ _ (a i) (ha i),Derivation.map_algebraMap,sub_self]
  choose t h₁ h₀ using ht
  refine finite_orbit_of_locus G ρ v (∏ i, t i) (by simp [map_prod,h₁]) ?_
  intro k hk
  rw [map_prod] at hk
  refine b.ext_elem fun i ↦ ?_
  have hh := congrArg (G.point k) (h₀ i)
  rw [map_mul,map_sub,ha,AlgHom.commutes,Algebra.algebraMap_self_apply,map_zero] at hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left
    (fun he ↦ hk (Finset.prod_eq_zero (Finset.mem_univ i) he)))

/-- Each central orbit is finite for the adjoint action of a Harish-Chandra pair.

Blueprint: harish_chandra.finite_central_orbit
-/
theorem Osborne.finite_central_orbit {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    (P : HarishChandraPair K g) (Z : g) (hz : Z ∈ center ℂ g) :
    (Set.range fun k ↦ P.adjoint k Z).Finite := by
  have := P.finite
  have : Module.Finite ℂ P.group.Lie := Module.Finite.of_injective P.embedding.toLinearMap P.injective
  exact Orbit.finite_orbit_of_differential P.rational Z (fun Y ↦
    ⟨_,P.differential Y,hz (P.embedding Y)⟩)

end Langlands.HarishChandra
