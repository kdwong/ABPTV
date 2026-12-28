import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.TensorProductDistinguishedSubquotient
import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.UnitarySubquotients
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.JointActionReparametrization
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.FiniteIndexSemisimplicity

/-! # A distinguished subquotient occurring in a finite-index restriction -/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open Representation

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

end

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem isSimpleModule_jointAction_comp_surjective
    {K K' g g' V : Type*} [Group K] [Group K'] [LieRing g] [LieAlgebra ℂ g]
    [LieRing g'] [LieAlgebra ℂ g'] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ K V) (d : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (p : K' →* K) (hp : Function.Surjective p)
    (t : g' →ₗ⁅ℂ⁆ g) (ht : Function.Surjective t)
    (hs : IsSimpleModule (jointActionAlgebra ρ d) V) :
    IsSimpleModule (jointActionAlgebra (ρ.comp p) (d.comp t)) V := by
  rw [jointActionAlgebra_comp_eq_of_surjective ρ d p hp t ht]
  exact hs

set_option backward.isDefEq.respectTransparency false in
private theorem exists_simple_restricted_summand
    {K g Q : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup Q] [Module ℂ Q] [Nontrivial Q]
    (ρ : Representation ℂ K Q) (d : g →ₗ⁅ℂ⁆ Module.End ℂ Q)
    (H : Subgroup K) [H.FiniteIndex]
    (adj : K → g → g) (hcov : ∀ k X v, ρ k (d X v) = d (adj k X) (ρ k v))
    (hirr : IsSimpleModule (jointActionAlgebra ρ d) Q)
    (v : Q) (hv : v ≠ 0) :
    let B := jointActionAlgebra (ρ.comp H.subtype) d
    ∃ (P : Submodule B Q) (p : Q →ₗ[B] P) (i : P →ₗ[B] Q),
      IsSimpleModule B P ∧ Function.LeftInverse p i ∧ p v ≠ 0 := by
  intro B
  obtain ⟨n, P, hs, ⟨e⟩⟩ := exists_finite_simple_decomposition_of_finiteIndex ρ d H adj hcov
    ((isSimpleModule_jointActionModule_iff ρ d).mp hirr)
  obtain ⟨j, hj⟩ : ∃ j, e v j ≠ 0 := by
    by_contra! h
    apply hv
    apply e.injective
    apply DFinsupp.ext
    intro j
    rw [map_zero, DFinsupp.zero_apply]
    exact h j
  let p : Q →ₗ[B] P j := (DFinsupp.lapply j).comp e.toLinearMap
  let i : P j →ₗ[B] Q :=
    e.symm.toLinearMap.comp (DFinsupp.lsingle (R := B) (M := fun j : Fin n ↦ ↥(P j)) j)
  refine ⟨P j, p, i, hs j, ?_, hj⟩
  intro w
  change (e (e.symm (DFinsupp.single j w))) j = w
  rw [e.apply_symm_apply, DFinsupp.single_eq_same]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_equiv_of_simpleJointTypeSubquotients
    {K g V U W W' : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    {ρ : Representation ℂ K V} {d : g →ₗ⁅ℂ⁆ Module.End ℂ V}
    {μ : Representation ℂ K U} {π : Representation ℂ K W}
    {π' : Representation ℂ K W'}
    {s : g →ₗ⁅ℂ⁆ Module.End ℂ W} {s' : g →ₗ⁅ℂ⁆ Module.End ℂ W'}
    (hD : HasDistinguishedJointTypeSubquotient μ ρ d)
    (hW : IsSimpleJointTypeSubquotient ρ d μ π s)
    (hW' : IsSimpleJointTypeSubquotient ρ d μ π' s') :
    ∃ e : Representation.Equiv π π', ∀ X w, e (s X w) = s' X (e w) := by
  obtain ⟨P, N, e, hP, he, f, hf⟩ := hW
  obtain ⟨P', N', e', hP', he', f', hf'⟩ := hW'
  let : AddCommGroup P := Submodule.addCommGroup (R := jointActionAlgebra ρ d) (M := V) P
  let : AddCommGroup P' := Submodule.addCommGroup (R := jointActionAlgebra ρ d) (M := V) P'
  obtain ⟨_, _, _, _, huniq⟩ := hD
  obtain ⟨F⟩ := huniq P N hP f hf
  obtain ⟨F'⟩ := huniq P' N' hP' f' hf'
  let c := F.symm.trans F'
  let κ := jointActionCompactHom ρ d
  let cK : Representation.Equiv (algebraActionRepresentation κ (P ⧸ N))
      (algebraActionRepresentation κ (P' ⧸ N')) :=
    Representation.Equiv.mk (c.restrictScalars ℂ)
      (fun k ↦ LinearMap.ext fun v ↦ c.map_smul (κ k) v)
  refine ⟨e.symm.trans (cK.trans e'), ?_⟩
  intro X w
  obtain ⟨v, rfl⟩ := e.surjective w
  change e' (c (e.symm (s X (e v)))) = s' X (e' (c (e.symm (e v))))
  rw [← he, e.symm_apply_apply, e.symm_apply_apply]
  have hc : c (jointActionModuleLieHom ρ d (P ⧸ N) X v) =
      jointActionModuleLieHom ρ d (P' ⧸ N') X (c v) := c.map_smul _ v
  rw [hc, he']

variable {K g V U W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ K V) (d : g →ₗ⁅ℂ⁆ Module.End ℂ V)

local notation "𝒜" => jointActionAlgebra ρ d
local notation "κ" => jointActionCompactHom ρ d

attribute [local instance] jointActionSubmoduleAddCommGroup

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 10500000 in
/-- The simple constituent of a chosen joint summand identifies with a
summand of the finite-index restriction after surjective pullback if the
specified compact copy comes from the numerator and survives in the
original quotient. The inclusion and retraction are joint intertwiners.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_selected_constituent_equiv_finiteIndex_summand
    {K' g' V' : Type*} [Group K'] [LieRing g'] [LieAlgebra ℂ g']
    [AddCommGroup V'] [Module ℂ V']
    (H : Subgroup K) [H.FiniteIndex]
    (adj : K → g → g) (hcov : ∀ k X v, ρ k (d X v) = d (adj k X) (ρ k v))
    (S : Submodule 𝒜 V) (N : Submodule 𝒜 S) (hs : IsSimpleModule 𝒜 (S ⧸ N))
    (p : K' →* H) (hp : Function.Surjective p)
    (t : g' →ₗ⁅ℂ⁆ g) (ht : Function.Surjective t)
    (ρ' : Representation ℂ K' V') (d' : g' →ₗ⁅ℂ⁆ Module.End ℂ V')
    (i : ρ'.IntertwiningMap (ρ.comp (H.subtype.comp p)))
    (r : Representation.IntertwiningMap (ρ.comp (H.subtype.comp p)) ρ')
    (hri : Function.LeftInverse r i)
    (hiL : ∀ X v, i (d' X v) = d (t X) (i v))
    (hrL : ∀ X v, r (d (t X) v) = d' X (r v))
    (μ : Representation ℂ K' U)
    (a : μ.IntertwiningMap ((algebraActionRepresentation κ S).comp (H.subtype.comp p)))
    (ha : ∃ u, N.mkQ (a u) ≠ 0)
    (hmem : ∀ u, (a u : V) ∈ i.toLinearMap.range)
    (hD : HasDistinguishedJointTypeSubquotient μ ρ' d')
    (π : Representation ℂ K' W) (s : g' →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hW : IsSimpleJointTypeSubquotient ρ' d' μ π s) :
    let Q := S ⧸ N
    let ρQ := algebraActionRepresentation κ Q
    let dQ := jointActionModuleLieHom ρ d Q
    let B := jointActionAlgebra (ρQ.comp H.subtype) dQ
    ∃ (P : Submodule B Q) (proj : Q →ₗ[B] P) (incl : P →ₗ[B] Q)
      (e : Representation.Equiv π
        ((algebraActionRepresentation (jointActionCompactHom (ρQ.comp H.subtype) dQ) P).comp p)),
      Function.LeftInverse proj incl ∧
        ∀ X w, e (s X w) = jointActionModuleLieHom (ρQ.comp H.subtype) dQ P (t X) (e w) := by
  intro Q ρQ dQ B
  let κB := jointActionCompactHom (ρQ.comp H.subtype) dQ
  let dB := jointActionLieHom (ρQ.comp H.subtype) dQ
  let : Nontrivial Q := IsSimpleModule.nontrivial 𝒜 Q
  obtain ⟨u, hu⟩ := ha
  have hQ : IsSimpleModule (jointActionAlgebra ρQ dQ) Q :=
    isSimpleModule_induced_jointActionAlgebra (F := Q) ρ d hs
  have hSummand := exists_simple_restricted_summand (Q := Q) ρQ dQ H adj
    (jointActionModuleLieHom_covariant (W := Q) ρ d adj hcov) hQ (N.mkQ (a u)) hu
  obtain ⟨P, proj, incl, hP, hpi, hproj⟩ := hSummand
  let : AddCommGroup P := Submodule.addCommGroup (R := B) (M := Q) P
  let τ : Representation ℂ H P := algebraActionRepresentation (A := ↥B) κB P
  let l : g →ₗ⁅ℂ⁆ Module.End ℂ P :=
    jointActionModuleLieHom (ρQ.comp H.subtype) dQ P
  let η : Representation ℂ K' S := (algebraActionRepresentation κ S).comp (H.subtype.comp p)
  let dS := jointActionModuleLieHom ρ d S
  let jS : η.IntertwiningMap (ρ.comp (H.subtype.comp p)) :=
    ⟨S.subtype.restrictScalars ℂ, fun _ ↦ rfl⟩
  let qS : η.IntertwiningMap (ρQ.comp (H.subtype.comp p)) :=
    ⟨N.mkQ.restrictScalars ℂ, fun k ↦ LinearMap.ext fun w ↦ N.mkQ.map_smul
      (κ (H.subtype (p k))) w⟩
  let qP : Representation.IntertwiningMap (ρQ.comp (H.subtype.comp p)) (τ.comp p) :=
    ⟨proj.restrictScalars ℂ, fun k ↦ LinearMap.ext fun w ↦ proj.map_smul (κB (p k)) w⟩
  let jP : Representation.IntertwiningMap (τ.comp p) (ρQ.comp (H.subtype.comp p)) :=
    ⟨incl.restrictScalars ℂ, fun k ↦ LinearMap.ext fun w ↦ incl.map_smul (κB (p k)) w⟩
  have hsP : IsSimpleModule (jointActionAlgebra τ l) P :=
    isSimpleModule_induced_jointActionAlgebra (F := ↥P) (ρQ.comp H.subtype) dQ hP
  have hP' : IsSimpleModule (jointActionAlgebra (τ.comp p) (l.comp t)) P :=
    isSimpleModule_jointAction_comp_surjective τ l p hp t ht hsP
  have hqSL (X : g) (v : S) : qS (dS X v) = dQ X (qS v) :=
    N.mkQ.map_smul (jointActionLieHom ρ d X) v
  have hqPL (X : g) (v : Q) : qP (dQ X v) = l X (qP v) := proj.map_smul (dB X) v
  have hqL (X : g') (v : S) :
      (qP.comp qS) (dS (t X) v) = (l.comp t) X ((qP.comp qS) v) :=
    (congrArg qP (hqSL (t X) v)).trans (hqPL (t X) (qS v))
  have ha' : (qP.comp qS).comp a ≠ 0 := by
    intro h
    exact hproj (DFunLike.congr_fun h u)
  have hsub : IsSimpleJointTypeSubquotient ρ' d' μ (τ.comp p) (l.comp t) :=
    IsSimpleJointTypeSubquotient.of_common_compact_occurrence
      (t := d.comp t) (l := dS.comp t) hP' i r hri hiL hrL
      jS Subtype.val_injective (fun _ _ ↦ rfl) (qP.comp qS) hqL a ha' hmem
  have heq := exists_equiv_of_simpleJointTypeSubquotients (π' := τ.comp p) (s' := l.comp t) hD hW hsub
  exact ⟨P, proj, incl, heq.choose, hpi, heq.choose_spec⟩

end Langlands.RealCoveringGroups
