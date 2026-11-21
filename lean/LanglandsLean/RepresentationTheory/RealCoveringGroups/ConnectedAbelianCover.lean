import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralDoubleCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ConnectedCoverCenter
import Mathlib.GroupTheory.Commutator.Basic

/-!
# Central double covers of connected abelian groups

The home node is `unitary_shimura.connected_abelian_cover`, in
`RepresentationTheory.RealCoveringGroups`. A central double cover of a
preconnected abelian group is abelian. The covering group itself need not
be connected: the commutator descends through the central kernel to a
continuous map from the connected base into the finite kernel.
-/

open scoped commutatorElement IsMulCommutative

namespace Langlands.RealCoveringGroups

/-- A central double cover of a preconnected abelian group is abelian,
without a connectedness hypothesis on the covering group.

Blueprint: unitary_shimura.connected_abelian_cover
-/
theorem commute_of_preconnected_base
    {G E : Type*} [Group G] [TopologicalSpace G] [PreconnectedSpace G]
    [IsMulCommutative G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [T2Space E] (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (hp : IsCoveringMap (C.proj : E → G)) (x y : E) : Commute x y := by
  classical
  let : Finite C.proj.ker := proj_ker_finite C
  choose s hs using C.surjective
  have hker (t : E) : ⁅t, y⁆ ∈ C.proj.ker := by
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact (Commute.all _ _).commutator_eq
  let f : G → C.proj.ker := fun g ↦ ⟨⁅s g, y⁆, hker (s g)⟩
  have hval (t : E) : (f (C.proj t) : E) = ⁅t, y⁆ := by
    change ⁅s (C.proj t), y⁆ = ⁅t, y⁆
    rcases (C.same_fibre_iff (s (C.proj t)) t).mp (hs (C.proj t)) with h | h
    · rw [h]
    · rw [h, commutatorElement_mul_left_eq_conj_mul,
        (show Commute C.z y from C.z_central y).commutator_eq,
        C.z_central ⁅t, y⁆]
      simp only [mul_assoc, mul_inv_cancel, mul_one]
  have hf : Continuous f := by
    apply (hp.isQuotientMap C.surjective).continuous_iff.mpr
    have he : f ∘ C.proj = fun t ↦ (⟨⁅t, y⁆, hker t⟩ : C.proj.ker) := by
      funext t
      exact Subtype.ext (hval t)
    rw [he]
    refine Continuous.subtype_mk ?_ _
    simp only [commutatorElement_def]
    fun_prop
  have he := congrArg (fun v : C.proj.ker ↦ (v : E))
    (TotallyDisconnectedSpace.eq_of_continuous f hf (C.proj x) (C.proj 1))
  rw [hval, hval, commutatorElement_one_left] at he
  exact commutatorElement_eq_one_iff_commute.mp he

/-- The inverse image of a preconnected abelian subgroup under a central
double cover is abelian even when this inverse image is disconnected.

Blueprint: unitary_shimura.connected_abelian_cover
-/
theorem commute_preimage_of_preconnected
    {G E : Type*} [Group G] [TopologicalSpace G]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (hp : IsCoveringMap (C.proj : E → G)) (H : Subgroup G)
    [PreconnectedSpace H] [IsMulCommutative H] (x y : C.preimage H) : Commute x y := by
  let htop : IsTopologicalGroup (C.preimage H) :=
    inferInstanceAs (IsTopologicalGroup (H.comap C.proj))
  exact @commute_of_preconnected_base H (C.preimage H)
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance htop inferInstance
    (preimageCover C H) (preimage_proj_isCoveringMap C H hp) x y

end Langlands.RealCoveringGroups


