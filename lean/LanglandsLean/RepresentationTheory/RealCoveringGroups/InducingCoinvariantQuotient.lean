import LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraCenter
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Irreducible inducing quotients of nilpotent coinvariants

A nonzero finite-dimensional space with commuting Cartan and group
actions has a quotient on which the group acts irreducibly and the
Cartan acts by a linear character. The quotient construction applies
to the nilpotent coinvariants with their induced actions.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
/-- A nonzero finite-dimensional representation with commuting Cartan
operators has a common quotient on which the group acts irreducibly
and every Cartan operator is scalar.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_irreducible_quotient_of_commuting_cartan
    {M a : Type*} {Q : Type u} [Group M] [LieRing a] [LieAlgebra ℂ a]
    [AddCommGroup Q] [Module ℂ Q] [Module.Finite ℂ Q] [Nontrivial Q]
    (ρ : Representation ℂ M Q) (d : a →ₗ⁅ℂ⁆ Module.End ℂ Q)
    (hMM : ∀ (X : a) (m : M), Commute (d X) (ρ m))
    (haa : ∀ X Y : a, Commute (d X) (d Y)) :
    ∃ (E : Type u) (hE : AddCommGroup E), letI := hE
      ∃ mE : Module ℂ E, letI := mE
        Module.Finite ℂ E ∧
        ∃ (δ : Representation ℂ M E) (η : a →ₗ[ℂ] ℂ) (q : Q →ₗ[ℂ] E),
          Representation.IsIrreducible δ ∧ Function.Surjective q ∧
          (∀ m v, q (ρ m v) = δ m (q v)) ∧
          ∀ X v, q (d X v) = η X • q v := by
  classical
  let A := jointActionAlgebra ρ d
  let : IsNoetherian A Q := isNoetherian_of_tower ℂ (inferInstance : IsNoetherian ℂ Q)
  obtain ⟨N, hN, _⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule A Q)).resolve_left bot_ne_top
  let E := Q ⧸ N
  let : IsSimpleModule A E := isSimpleModule_iff_isCoatom.mpr hN
  let : Nontrivial E := IsSimpleModule.nontrivial A E
  let δ := algebraActionRepresentation (jointActionCompactHom ρ d) E
  let q : Q →ₗ[ℂ] E := N.mkQ.restrictScalars ℂ
  have hq : Function.Surjective q := N.mkQ_surjective
  have hfin : Module.Finite ℂ E := Module.Finite.of_surjective q hq
  let dA : a →ₗ[ℂ] A := d.toLinearMap.codRestrict A.toSubmodule
    (fun X ↦ Algebra.subset_adjoin (Or.inr ⟨X, rfl⟩))
  have hdA (X : a) : dA X ∈ Subalgebra.center ℂ A := by
    have hcomm : A ≤ Subalgebra.centralizer ℂ ({d X} : Set (Module.End ℂ Q)) := by
      apply Algebra.adjoin_le
      intro t ht
      apply (Subalgebra.mem_centralizer_iff ℂ).mpr
      intro y hy
      obtain rfl := Set.mem_singleton_iff.mp hy
      rcases ht with ⟨m, rfl⟩ | ⟨Y, rfl⟩
      · exact (hMM X m).eq
      · exact (haa X Y).eq
    apply Subalgebra.mem_center_iff.mpr
    intro t
    apply Subtype.ext
    exact (((Subalgebra.mem_centralizer_iff ℂ).mp (hcomm t.property)) (d X)
      (Set.mem_singleton _)).symm
  let Z := Subalgebra.center ℂ A
  let z : a →ₗ[ℂ] Z := dA.codRestrict Z.toSubmodule hdA
  let : Module.Finite ℂ A := inferInstance
  let : Module.Finite ℂ Z := inferInstance
  obtain ⟨χ, hχ, _⟩ :=
    existsUnique_character_of_finite_central_action (A := A) (Z := Z) (W := E) (AlgHom.id ℂ Z)
  let η := χ.toLinearMap.comp z
  have hscalar (X : a) (e : E) : dA X • e = η X • e := hχ (z X) e
  have hscalar' (X : a) (e : E) :
      jointActionModuleLieHom ρ d E X e = η X • e := hscalar X e
  have hδ : Representation.IsIrreducible δ := by
    let : Nontrivial (Subrepresentation δ) :=
      ⟨⟨⊤, ⊥, fun h ↦ top_ne_bot (congrArg Subrepresentation.toSubmodule h)⟩⟩
    refine ⟨fun T ↦ ?_⟩
    have hT := (isSimpleModule_jointActionModule_iff ρ d).mp
      (inferInstance : IsSimpleModule A E) T.toSubmodule
      (fun m e he ↦ T.apply_mem_toSubmodule m he)
      (fun X e he ↦ by rw [hscalar']; exact T.toSubmodule.smul_mem (η X) he)
    rcases hT with hT | hT
    · left
      exact Subrepresentation.toSubmodule_injective
        (show T.toSubmodule = (⊥ : Subrepresentation δ).toSubmodule from hT)
    · right
      exact Subrepresentation.toSubmodule_injective
        (show T.toSubmodule = (⊤ : Subrepresentation δ).toSubmodule from hT)
  refine ⟨E, inferInstance, inferInstance, hfin, δ, η, q, hδ, hq, ?_, ?_⟩
  · intro m v
    exact N.mkQ.map_smul (jointActionCompactHom ρ d m) v
  · intro X v
    exact (N.mkQ.map_smul (dA X) v).trans (hscalar X (q v))

section Coinvariants

variable {g M : Type*} {V : Type u} [LieRing g] [LieAlgebra ℂ g] [Group M]
  [AddCommGroup V] [Module ℂ V]
  (d : g →ₗ⁅ℂ⁆ Module.End ℂ V) (n : LieSubalgebra ℂ g)

/-- The span of the images of the elements of the nilpotent Lie
subalgebra. Its quotient is the space of nilpotent coinvariants.

Blueprint: unitary_shimura.distinguished_factor
-/
def nilpotentCoinvariantSubspace : Submodule ℂ V :=
  Submodule.span ℂ {v | ∃ (X : n) (w : V), d X.val w = v}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- Nonzero finite-dimensional nilpotent coinvariants admit an
irreducible quotient for the compact Cartan group on which the
commuting split Cartan acts by a linear character.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_irreducible_inducingQuotient_of_finite_coinvariants
    (a : LieSubalgebra ℂ g) (ρ : Representation ℂ M V)
    (han : ∀ (X : a) (Y : n), ⁅X.val, Y.val⁆ ∈ n)
    (hMn : ∀ (m : M) (Y : n), ∃ Y' : n, ρ m * d Y.val = d Y'.val * ρ m)
    (hMa : ∀ (X : a) (m : M), Commute (d X.val) (ρ m))
    (haa : ∀ X Y : a, Commute (d X.val) (d Y.val))
    [Module.Finite ℂ (V ⧸ nilpotentCoinvariantSubspace d n)]
    [Nontrivial (V ⧸ nilpotentCoinvariantSubspace d n)] :
    ∃ (E : Type u) (hE : AddCommGroup E), letI := hE
      ∃ mE : Module ℂ E, letI := mE
        Module.Finite ℂ E ∧
        ∃ (δ : Representation ℂ M E) (η : a →ₗ[ℂ] ℂ) (ℓ : V →ₗ[ℂ] E),
          Representation.IsIrreducible δ ∧ Function.Surjective ℓ ∧
          (∀ m v, ℓ (ρ m v) = δ m (ℓ v)) ∧
          (∀ (X : a) v, ℓ (d X.val v) = η X • ℓ v) ∧
          nilpotentCoinvariantSubspace d n ≤ LinearMap.ker ℓ := by
  let N := nilpotentCoinvariantSubspace d n
  have hmem (Y : n) (v : V) : d Y.val v ∈ N := Submodule.subset_span ⟨Y, v, rfl⟩
  have hM (m : M) : N ≤ N.comap (ρ m) := by
    intro v hv
    change ρ m v ∈ N
    refine Submodule.span_induction (p := fun w _ ↦ ρ m w ∈ N) ?_
      (by simp) (fun x y _ _ hx hy ↦ by rw [map_add]; exact N.add_mem hx hy)
      (fun c x _ hx ↦ by rw [map_smul]; exact N.smul_mem c hx) hv
    rintro _ ⟨Y, w, rfl⟩
    obtain ⟨Y', hY'⟩ := hMn m Y
    change (ρ m * d Y.val) w ∈ N
    rw [hY']
    exact hmem Y' (ρ m w)
  have hA (X : a) : N ≤ N.comap (d X.val) := by
    intro v hv
    change d X.val v ∈ N
    refine Submodule.span_induction (p := fun w _ ↦ d X.val w ∈ N) ?_
      (by simp) (fun x y _ _ hx hy ↦ by rw [map_add]; exact N.add_mem hx hy)
      (fun c x _ hx ↦ by rw [map_smul]; exact N.smul_mem c hx) hv
    rintro _ ⟨Y, w, rfl⟩
    have h := DFunLike.congr_fun (d.map_lie X.val Y.val) w
    change d ⁅X.val, Y.val⁆ w = d X.val (d Y.val w) - d Y.val (d X.val w) at h
    rw [← sub_add_cancel (d X.val (d Y.val w)) (d Y.val (d X.val w)), ← h]
    exact N.add_mem (hmem ⟨⁅X.val, Y.val⁆, han X Y⟩ w) (hmem Y (d X.val w))
  let Q := V ⧸ N
  let ρQ := ρ.quotient N hM
  let d₀ : a →ₗ[ℂ] Module.End ℂ V := d.toLinearMap.comp a.incl.toLinearMap
  let L : a →ₗ[ℂ] Module.End ℂ Q :=
    (Submodule.mapQLinear N N).comp (d₀.codRestrict (Submodule.compatibleMaps N N) hA)
  have hL (X : a) (v : V) : L X (N.mkQ v) = N.mkQ (d X.val v) := rfl
  have hLie (X Y : a) : L ⁅X, Y⁆ = ⁅L X, L Y⁆ := by
    apply LinearMap.ext
    intro q
    obtain ⟨v, rfl⟩ := N.mkQ_surjective q
    change L ⁅X, Y⁆ (N.mkQ v) = L X (L Y (N.mkQ v)) - L Y (L X (N.mkQ v))
    simp only [hL, ← map_sub]
    exact congrArg N.mkQ (DFunLike.congr_fun (d.map_lie X.val Y.val) v)
  let dQ : a →ₗ⁅ℂ⁆ Module.End ℂ Q := ⟨L, fun {X} {Y} ↦ hLie X Y⟩
  have hM' (X : a) (m : M) : Commute (dQ X) (ρQ m) := by
    change dQ X * ρQ m = ρQ m * dQ X
    apply LinearMap.ext
    intro q
    obtain ⟨v, rfl⟩ := N.mkQ_surjective q
    change N.mkQ (d X.val (ρ m v)) = N.mkQ (ρ m (d X.val v))
    exact congrArg N.mkQ (DFunLike.congr_fun (hMa X m).eq v)
  have hA' (X Y : a) : Commute (dQ X) (dQ Y) := by
    change dQ X * dQ Y = dQ Y * dQ X
    apply LinearMap.ext
    intro q
    obtain ⟨v, rfl⟩ := N.mkQ_surjective q
    change N.mkQ (d X.val (d Y.val v)) = N.mkQ (d Y.val (d X.val v))
    exact congrArg N.mkQ (DFunLike.congr_fun (haa X Y).eq v)
  obtain ⟨E, hE, mE, hfin, δ, η, q, hirr, hq, hqM, hqA⟩ :=
    exists_irreducible_quotient_of_commuting_cartan ρQ dQ hM' hA'
  letI := hE
  letI := mE
  refine ⟨E, hE, mE, hfin, δ, η, q.comp N.mkQ, hirr,
    hq.comp N.mkQ_surjective, fun m v ↦ hqM m (N.mkQ v), fun X v ↦ hqA X (N.mkQ v), ?_⟩
  intro v hv
  have h0 : N.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero (p := N)).mpr hv
  change q (N.mkQ v) = 0
  rw [h0, map_zero]

end Coinvariants

end Langlands.RealCoveringGroups
