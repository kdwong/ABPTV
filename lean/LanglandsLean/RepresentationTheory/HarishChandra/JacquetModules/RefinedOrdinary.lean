import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.CartanRefinement
import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.CartanForms
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.FiniteCoinvariants

/-! # Refinement with prescribed simultaneous ordinary weights -/

noncomputable section

open Langlands.RealCoveringGroups Module LieAlgebra LieModule

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {s g u I : Type*} [LieRing s] [LieAlgebra ℂ s] [FiniteDimensional ℂ s] [IsKilling ℂ s]
  [LieRing g] [LieAlgebra ℂ g] [LieRing u] [LieAlgebra ℂ u]
  {j : s →ₗ⁅ℂ⁆ g} {t : LieSubalgebra ℂ s} [t.IsCartanSubalgebra]
  {H : t} {i : u →ₗ⁅ℂ⁆ g} {B : I → t}

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (hr : IsCartanRefinement j t H i B)

include hr in
set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Passage to a Cartan weight preserves any prescribed family of split weights.

Blueprint: harish_chandra.refined_ordinary
-/
theorem IsCartanRefinement.refine_ordinary {J : Type*} (y : J → I) (μ : J → ℂ)
    (σ : g →ₗ⁅ℂ⁆ End ℂ V) (hg : IsFinitelyGeneratedLieAction (σ.comp i))
    (L : Submodule ℂ V)
    (ht : ∀ X : t, L ≤ L.comap (σ (j X)))
    (hp : ∀ X : positiveRootSubalgebra t H, L ≤ L.comap (σ (j X)))
    (f : Dual ℂ V) (hf : f ≠ 0) (hL : ∀ v ∈ L, f v = 0)
    (hu : ∀ Y v, f (σ (i Y) v) = 0)
    (he : ∀ x v, f (σ (j (B (y x))) v) = μ x • f v) :
    ∃ (a : Dual ℂ V) (χ : t →ₗ⁅ℂ⁆ ℂ), a ≠ 0 ∧ (∀ v ∈ L, a v = 0) ∧
      (∀ X : positiveRootSubalgebra t H, ∀ v, a (σ (j X) v) = 0) ∧
      (∀ X : t, ∀ v, a (σ (j X) v) = χ X • a v) ∧ ∀ x, χ (B (y x)) = μ x := by
  let U := power (Set.range (σ.comp i)) 1
  let W := U.dualAnnihilator ⊓ L.dualAnnihilator ⊓
    ⨅ x, End.eigenspace (σ (j (B (y x)))).dualMap (μ x)
  have hfin : Module.Finite ℂ U.dualAnnihilator :=
    Submodule.finite_dualAnnihilator_iff.mpr (finite_coinvariants _ hg)
  have : Module.Finite ℂ W := Submodule.finiteDimensional_of_le
    (show W ≤ U.dualAnnihilator from inf_le_left.trans inf_le_left)
  have mem (a : Dual ℂ V) : a ∈ W ↔
      (∀ Y v, a (σ (i Y) v) = 0) ∧ (∀ v ∈ L, a v = 0) ∧
        ∀ x v, a (σ (j (B (y x))) v) = μ x • a v := by
    constructor
    · intro ha
      exact ⟨fun Y v ↦ (U.mem_dualAnnihilator _).mp ha.1.1 _ (apply_mem
        (Set.mem_range_self (f := σ.comp i) Y) (show v ∈ power (Set.range (σ.comp i)) 0
          from Submodule.mem_top)),(L.mem_dualAnnihilator _).mp ha.1.2,
        fun x v ↦ LinearMap.congr_fun (End.mem_eigenspace_iff.mp
          ((Submodule.mem_iInf _).mp ha.2 x)) v⟩
    rintro ⟨ha,hL',hη⟩
    have hh : U ≤ LinearMap.ker a := by
      refine power_le ?_
      rintro _ ⟨Y,rfl⟩ v _
      exact ha Y v
    exact ⟨⟨(U.mem_dualAnnihilator _).mpr fun _ hv ↦ hh hv,
      (L.mem_dualAnnihilator _).mpr hL'⟩,(Submodule.mem_iInf _).mpr fun x ↦
        End.mem_eigenspace_iff.mpr (LinearMap.ext (hη x))⟩
  have st (X : g) (hX : L ≤ L.comap (σ X)) (hn : ∀ Y, ∃ Z, ⁅X,i Y⁆ = i Z)
      (hs : ∀ x, ∃ Z, ⁅j (B (y x)),X⁆ = i Z) : ∀ a ∈ W, (σ X).dualMap a ∈ W := by
    intro a ha
    obtain ⟨ha',hL',hη⟩ := (mem a).mp ha
    have h (Y Z : g) (v : V) : σ Y (σ Z v) - σ Z (σ Y v) = σ ⁅Y,Z⁆ v := by
      rw [σ.map_lie]
      rfl
    refine (mem _).mpr ⟨fun Y v ↦ ?_,fun v hv ↦ hL' _ (hX hv),fun x v ↦ ?_⟩
    · obtain ⟨Z,hZ⟩ := hn Y
      change a (σ X (σ (i Y) v)) = 0
      rw [sub_eq_iff_eq_add.mp (h X (i Y) v),hZ,map_add,ha',ha',add_zero]
    obtain ⟨Z,hZ⟩ := hs x
    have hh := congrArg a (h (j (B (y x))) X v)
    rw [map_sub,hη,hZ,ha',sub_eq_zero] at hh
    exact hh.symm
  obtain ⟨a,χ,ha,ha',hn,hχ⟩ := cartan_form t H (σ.comp j) W
    ⟨f,(mem f).mpr ⟨hu,hL,he⟩,hf⟩
    (fun X ↦ st _ (ht X) (hr.stable X) (fun x ↦ ⟨0,by
      have hz : ⁅(B (y x) : s),(X : s)⁆ = 0 :=
        congrArg Subtype.val (trivial_lie_zero t t (B (y x)) X)
      change ⁅j (B (y x)),j X⁆ = i 0
      rw [← j.map_lie,hz,map_zero,map_zero]⟩))
    (fun X ↦ st _ (hp X) (hr.normalizes X) (fun x ↦ hr.split (y x) X))
  obtain ⟨_,hL',hη⟩ := (mem a).mp ha
  refine ⟨a,χ,ha',hL',hn,hχ,fun x ↦ smul_left_injective ℂ ha' ?_⟩
  exact LinearMap.ext fun v ↦ (hχ (B (y x)) v).symm.trans (hη x v)

end Langlands.HarishChandra.Jacquet
