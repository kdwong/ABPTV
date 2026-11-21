import LanglandsLean.RepresentationTheory.RealCoveringGroups.JointActionAlgebra

/-! # Recognition of simple subquotients from joint intertwiners -/

noncomputable section

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V S Q : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup S] [Module ℂ S] [AddCommGroup Q] [Module ℂ Q]
  (ρ : Representation ℂ K V) (d : g →ₗ⁅ℂ⁆ Module.End ℂ V)

local notation "A" => jointActionAlgebra ρ d
local notation "κ" => jointActionCompactHom ρ d

local instance jointSubquotientRecognitionAddCommGroup (P : Submodule A V) :
    AddCommGroup P :=
  Submodule.addCommGroup (R := A) (M := V) P

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- An injective and a surjective joint intertwiner identify an irreducible
target with a simple subquotient for the original joint action algebra.

Blueprint: unitary_shimura.distinguished_type_subquotient
-/
theorem exists_jointAction_simpleSubquotient_of_intertwiners
    (η : Representation ℂ K S) (dS : g →ₗ⁅ℂ⁆ Module.End ℂ S)
    (π : Representation ℂ K Q) (dQ : g →ₗ⁅ℂ⁆ Module.End ℂ Q)
    (hQ : IsSimpleModule (jointActionAlgebra π dQ) Q)
    (j : η.IntertwiningMap ρ) (hj : Function.Injective j)
    (hjLie : ∀ X v, j (dS X v) = d X (j v))
    (q : η.IntertwiningMap π) (hq : Function.Surjective q)
    (hqLie : ∀ X v, q (dS X v) = dQ X (q v)) :
    ∃ (P : Submodule A V) (N : Submodule A P)
      (e : Representation.Equiv (algebraActionRepresentation κ (P ⧸ N)) π),
      IsSimpleModule A (P ⧸ N) ∧
      ∀ X v, e (jointActionModuleLieHom ρ d (P ⧸ N) X v) = dQ X (e v) := by
  have hPK (k : K) (v : V) (hv : v ∈ j.toLinearMap.range) :
      ρ k v ∈ j.toLinearMap.range := by
    obtain ⟨s, rfl⟩ := hv
    exact ⟨η k s, j.isIntertwining _ _ k s⟩
  have hPL (X : g) (v : V) (hv : v ∈ j.toLinearMap.range) :
      d X v ∈ j.toLinearMap.range := by
    obtain ⟨s, rfl⟩ := hv
    exact ⟨dS X s, hjLie X s⟩
  obtain ⟨P, hP⟩ := (exists_jointActionSubmodule_iff ρ d j.toLinearMap.range).mpr ⟨hPK, hPL⟩
  let jP : S →ₗ[ℂ] P := j.toLinearMap.codRestrict (P.restrictScalars ℂ)
    (fun v ↦ hP.symm ▸ LinearMap.mem_range_self j.toLinearMap v)
  have hjP : Function.Bijective jP := by
    constructor
    · intro u v h
      exact hj (congrArg Subtype.val h)
    · intro v
      have hv : (v : V) ∈ j.toLinearMap.range := hP ▸ v.property
      obtain ⟨s, hs⟩ := hv
      exact ⟨s, Subtype.ext hs⟩
  let eP := LinearEquiv.ofBijective jP hjP
  have hPK' (k : K) (v : S) : eP (η k v) = algebraActionRepresentation κ P k (eP v) :=
    Subtype.ext (j.isIntertwining _ _ k v)
  have hPL' (X : g) (v : S) : eP (dS X v) = jointActionModuleLieHom ρ d P X (eP v) :=
    Subtype.ext (hjLie X v)
  let r : P →ₗ[ℂ] Q := q.toLinearMap.comp eP.symm.toLinearMap
  have hr : Function.Surjective r := hq.comp eP.symm.surjective
  have hrK (k : K) (v : P) : r (algebraActionRepresentation κ P k v) = π k (r v) := by
    obtain ⟨w, rfl⟩ := eP.surjective v
    change q (eP.symm (algebraActionRepresentation κ P k (eP w))) = π k (q (eP.symm (eP w)))
    rw [← hPK', eP.symm_apply_apply, eP.symm_apply_apply]
    exact q.isIntertwining _ _ k w
  have hrL (X : g) (v : P) : r (jointActionModuleLieHom ρ d P X v) = dQ X (r v) := by
    obtain ⟨w, rfl⟩ := eP.surjective v
    change q (eP.symm (jointActionModuleLieHom ρ d P X (eP w))) = dQ X (q (eP.symm (eP w)))
    rw [← hPL', eP.symm_apply_apply, eP.symm_apply_apply]
    exact hqLie X w
  obtain ⟨N, hN⟩ := (exists_jointActionModuleSubmodule_iff ρ d r.ker).mpr
    ⟨fun k v hv ↦ LinearMap.mem_ker.mpr (by rw [hrK, LinearMap.mem_ker.mp hv, map_zero]),
      fun X v hv ↦ LinearMap.mem_ker.mpr (by rw [hrL, LinearMap.mem_ker.mp hv, map_zero])⟩
  let rQ : (P ⧸ N) →ₗ[ℂ] Q := (N.restrictScalars ℂ).liftQ r hN.le
  have hrQ (v : P) : rQ (N.mkQ v) = r v := rfl
  have hi : Function.Injective rQ := by
    apply (LinearMap.ker_eq_bot).mp
    refine le_antisymm ?_ bot_le
    intro v hv
    obtain ⟨w, rfl⟩ := N.mkQ_surjective v
    rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change w ∈ N.restrictScalars ℂ
    rw [hN]
    exact LinearMap.mem_ker.mpr ((hrQ w).symm.trans (LinearMap.mem_ker.mp hv))
  have hs : Function.Surjective rQ := by
    intro v
    obtain ⟨w, rfl⟩ := hr v
    exact ⟨N.mkQ w, hrQ w⟩
  let e := LinearEquiv.ofBijective rQ ⟨hi, hs⟩
  have heK (k : K) (v : P ⧸ N) :
      e (algebraActionRepresentation κ (P ⧸ N) k v) = π k (e v) := by
    obtain ⟨w, rfl⟩ := N.mkQ_surjective v
    change rQ (κ k • N.mkQ w) = π k (rQ (N.mkQ w))
    rw [← map_smul, hrQ, hrQ]
    exact hrK k w
  have heL (X : g) (v : P ⧸ N) :
      e (jointActionModuleLieHom ρ d (P ⧸ N) X v) = dQ X (e v) := by
    obtain ⟨w, rfl⟩ := N.mkQ_surjective v
    let x : A := ⟨d X, Algebra.subset_adjoin (Or.inr ⟨X, rfl⟩)⟩
    change rQ (x • N.mkQ w) = dQ X (rQ (N.mkQ w))
    rw [← map_smul, hrQ, hrQ]
    exact hrL X w
  refine ⟨P, N, Representation.Equiv.mk e (fun k ↦ LinearMap.ext (heK k)), ?_, heL⟩
  let : Nontrivial Q := IsSimpleModule.nontrivial (jointActionAlgebra π dQ) Q
  let : Nontrivial (P ⧸ N) := e.symm.injective.nontrivial
  apply (isSimpleModule_jointActionModule_iff ρ d).mpr
  intro T hTK hTL
  have hTK' (k : K) (v : Q) (hv : v ∈ T.map e.toLinearMap) :
      algebraActionRepresentation (jointActionCompactHom π dQ) Q k v ∈ T.map e.toLinearMap := by
    obtain ⟨w, hw, rfl⟩ := hv
    exact ⟨_, hTK k w hw, heK k w⟩
  have hTL' (X : g) (v : Q) (hv : v ∈ T.map e.toLinearMap) :
      jointActionModuleLieHom π dQ Q X v ∈ T.map e.toLinearMap := by
    obtain ⟨w, hw, rfl⟩ := hv
    exact ⟨_, hTL X w hw, heL X w⟩
  rcases (isSimpleModule_jointActionModule_iff π dQ).mp hQ _ hTK' hTL' with he | he
  · exact Or.inl (Submodule.map_eq_bot_iff.mp he)
  · exact Or.inr (Submodule.map_eq_top_iff.mp he)

end Langlands.RealCoveringGroups
