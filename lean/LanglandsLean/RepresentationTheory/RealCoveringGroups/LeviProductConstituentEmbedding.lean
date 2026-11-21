import LanglandsLean.RepresentationTheory.RealCoveringGroups.TensorProductDistinguishedSubquotient

/-!
# Simple subquotients selected by a common compact occurrence

Home entry: `unitary_shimura.tensor_product_irreducibility`.
-/

noncomputable section

open Representation

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- If a compact occurrence in a jointly stable subspace is contained
in a specified joint direct summand and survives in a simple image of
the subspace, that simple image is a subquotient of the chosen summand.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem IsSimpleJointTypeSubquotient.of_common_compact_occurrence
    {K g A B S Q U : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup S] [Module ℂ S] [AddCommGroup Q] [Module ℂ Q]
    [AddCommGroup U] [Module ℂ U]
    {ρ : Representation ℂ K A} {d : g →ₗ⁅ℂ⁆ Module.End ℂ A}
    {π : Representation ℂ K B} {t : g →ₗ⁅ℂ⁆ Module.End ℂ B}
    {η : Representation ℂ K S} {l : g →ₗ⁅ℂ⁆ Module.End ℂ S}
    {τ : Representation ℂ K Q} {s : g →ₗ⁅ℂ⁆ Module.End ℂ Q}
    (hs : IsSimpleModule (jointActionAlgebra τ s) Q)
    (i : ρ.IntertwiningMap π) (r : π.IntertwiningMap ρ) (hr : Function.LeftInverse r i)
    (hiL : ∀ X a, i (d X a) = t X (i a)) (hrL : ∀ X b, r (t X b) = d X (r b))
    (j : η.IntertwiningMap π) (hj : Function.Injective j)
    (hjL : ∀ X w, j (l X w) = t X (j w))
    (q : η.IntertwiningMap τ) (hqL : ∀ X w, q (l X w) = s X (q w))
    {μ : Representation ℂ K U} (a : μ.IntertwiningMap η)
    (ha : q.comp a ≠ 0) (hmem : ∀ u, j (a u) ∈ i.toLinearMap.range) :
    IsSimpleJointTypeSubquotient ρ d μ τ s := by
  let F := (i.comp (r.comp j)).toLinearMap - j.toLinearMap
  have hker (w : S) : w ∈ F.ker ↔ i (r (j w)) = j w := by
    rw [LinearMap.mem_ker]
    exact sub_eq_zero
  have hK (k : K) (w : S) (hw : w ∈ F.ker) : η k w ∈ F.ker := by
    apply (hker _).mpr
    rw [j.isIntertwining, r.isIntertwining, i.isIntertwining, (hker _).mp hw]
  have hL (X : g) (w : S) (hw : w ∈ F.ker) : l X w ∈ F.ker := by
    apply (hker _).mpr
    rw [hjL, hrL, hiL, (hker _).mp hw]
  obtain ⟨P, hP⟩ := (exists_jointActionSubmodule_iff η l F.ker).mpr ⟨hK, hL⟩
  let R := jointActionAlgebra η l
  let : AddCommGroup P := Submodule.addCommGroup (R := R) (M := S) P
  let ηP := algebraActionRepresentation (jointActionCompactHom η l) P
  let lP := jointActionModuleLieHom η l P
  let v : ηP.IntertwiningMap η := ⟨P.subtype.restrictScalars ℂ, fun _ ↦ rfl⟩
  let iP := r.comp (j.comp v)
  let qP := q.comp v
  have hiP : Function.Injective iP := by
    intro w w' h
    have hw := (hker (w : S)).mp (hP ▸ w.property)
    have hw' := (hker (w' : S)).mp (hP ▸ w'.property)
    apply Subtype.ext
    apply hj
    exact hw.symm.trans ((congrArg i h).trans hw')
  have hiPL (X : g) (w : P) : iP (lP X w) = d X (iP w) := by
    change r (j (l X (w : S))) = d X (r (j w))
    rw [hjL, hrL]
  have hqPL (X : g) (w : P) : qP (lP X w) = s X (qP w) :=
    hqL X (w : S)
  let aP : μ.IntertwiningMap ηP :=
    ⟨a.toLinearMap.codRestrict (P.restrictScalars ℂ) (fun u ↦ by
      rw [hP]
      obtain ⟨b, hb⟩ := hmem u
      apply (hker _).mpr
      change i b = j (a u) at hb
      change i (r (j (a u))) = j (a u)
      rw [← hb, hr b]), fun k ↦ by
        ext u
        exact a.isIntertwining _ _ k u⟩
  have haP : qP.comp aP ≠ 0 := ha
  have hqP : Function.Surjective qP := by
    let : Nontrivial Q := IsSimpleModule.nontrivial (jointActionAlgebra τ s) Q
    have hrangeK (k : K) (x : Q) (hx : x ∈ qP.toLinearMap.range) :
        τ k x ∈ qP.toLinearMap.range := by
      obtain ⟨w, rfl⟩ := hx
      exact ⟨ηP k w, qP.isIntertwining _ _ k w⟩
    have hrangeL (X : g) (x : Q) (hx : x ∈ qP.toLinearMap.range) :
        s X x ∈ qP.toLinearMap.range := by
      obtain ⟨w, rfl⟩ := hx
      exact ⟨lP X w, hqPL X w⟩
    have hq₀ : qP.toLinearMap.range ≠ ⊥ := by
      intro he
      apply haP
      apply DFunLike.ext
      intro u
      have hm := LinearMap.mem_range_self qP.toLinearMap (aP u)
      rw [he, Submodule.mem_bot] at hm
      exact hm
    have he := (isSimpleModule_jointActionModule_iff τ s).mp hs
      qP.toLinearMap.range hrangeK hrangeL
    exact LinearMap.range_eq_top.mp (he.resolve_left hq₀)
  obtain ⟨T, N, e, hTN, he⟩ := exists_jointAction_simpleSubquotient_of_intertwiners ρ d
    ηP lP τ s hs iP hiP hiPL qP hqP hqPL
  let f := e.symm.toIntertwiningMap.comp (qP.comp aP)
  refine ⟨T, N, e, hTN, he, f, ?_⟩
  intro hf
  apply haP
  apply DFunLike.ext
  intro u
  exact e.symm.injective ((DFunLike.congr_fun hf u).trans (map_zero e.symm).symm)

end Langlands.RealCoveringGroups
