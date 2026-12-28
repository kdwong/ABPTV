import LanglandsLean.RepresentationTheory.HarishChandra.Modules.SimpleImage

/-! # Vanishing on proper submodules and the image -/

noncomputable section

open Representation

namespace Langlands.HarishChandra

variable {k D V W : Type*} [Field k] [Monoid D]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {π : Representation k D V} {τ : Representation k D W}

/-- If proper submodules cannot map nontrivially to the target then
every nonzero map onto its image is the unique simple quotient.

Blueprint: harish_chandra.proper_maps
-/
theorem kernel_of_proper_vanishing
    (hh : ∀ C : Subrepresentation π, C ≠ ⊤ → ∀ U : C.toRepresentation.IntertwiningMap τ, U = 0)
    (T : π.IntertwiningMap τ) (ht : T ≠ 0) :
    IsGreatest {C : Subrepresentation π | C ≠ ⊤} (T.ker _ _) ∧
    (T.range _ _).toRepresentation.IsIrreducible ∧
    ∀ C : Subrepresentation π, C ≠ ⊤ →
      ∀ U : C.toRepresentation.IntertwiningMap (T.range _ _).toRepresentation, U = 0 := by
  have hk : IsGreatest {C : Subrepresentation π | C ≠ ⊤} (T.ker _ _) := by
    constructor
    · intro h
      apply ht
      exact DFunLike.ext _ _ fun v ↦
        (show v ∈ T.ker _ _ from h.symm ▸ Submodule.mem_top)
    · intro C hc v hv
      let i : C.toRepresentation.IntertwiningMap π :=
        ⟨C.toSubmodule.subtype,fun _ ↦ rfl⟩
      exact DFunLike.congr_fun (hh C hc (T.comp i)) ⟨v,hv⟩
  refine ⟨hk,irreducible_range T hk,fun C hc U ↦ ?_⟩
  let j : (T.range _ _).toRepresentation.IntertwiningMap τ :=
    ⟨(T.range _ _).toSubmodule.subtype,fun _ ↦ rfl⟩
  exact DFunLike.ext _ _ fun v ↦ Subtype.ext (DFunLike.congr_fun (hh C hc (j.comp U)) v)

end Langlands.HarishChandra
