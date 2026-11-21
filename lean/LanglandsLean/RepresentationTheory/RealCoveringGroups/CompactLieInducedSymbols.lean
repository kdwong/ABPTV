import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactLieInducedPBW
import LanglandsLean.RepresentationTheory.RealCoveringGroups.EnvelopingSymmetrization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothSymmetricPower
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCompactIntertwinerLifting

/-!
# Symmetric tensors and the induced PBW quotient

Multiplication defines a surjection onto the homogeneous quotient. The surjection is equivariant for the adjoint action on the complement and the diagonal compact action.
-/

noncomputable section

open TauCeti.UniversalEnvelopingAlgebra
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2100000 in
/-- Multiplication of a symmetric tensor in the complement, followed by
the action on the inducing space, surjects onto the homogeneous quotient.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_compactLieInduced_symbol_surjection
    (k : LieSubalgebra ℂ g) (d : k →ₗ⁅ℂ⁆ Module.End ℂ V)
    (p : Submodule ℂ g) (h : IsCompl p k.toSubmodule)
    {I J : Type*} [LinearOrder I] [LinearOrder J]
    (bp : Module.Basis I ℂ p) (bk : Module.Basis J ℂ k) (n : ℕ) :
    let F := compactLieInducedFiltration k d n
    let P := (compactLieInducedFiltrationPrevious k d n).comap F.subtype
    let word (x : Fin n → p) := ((List.ofFn (p.subtype ∘ x)).map ⇑ι).prod
    ∃ T : Sym[ℂ]^n p ⊗[ℂ] V →ₗ[ℂ] (F ⧸ P), Function.Surjective T ∧
      ∀ x v, ∃ hx : word x • compactLieInducedGenerator k d v ∈ F,
        T (SymmetricPower.tprod ℂ x ⊗ₜ[ℂ] v) =
          P.mkQ ⟨word x • compactLieInducedGenerator k d v, hx⟩ := by
  classical
  intro F P word
  let E := compactLieInducedModule k d
  let j := compactLieInducedGenerator k d
  obtain ⟨S, _, hS, hSprev⟩ := exists_enveloping_symmetrization (g := g) n
  obtain ⟨A, hA, _⟩ := existsUnique_symmetricPower_map p.subtype n
  let b : Sym[ℂ]^n p →ₗ[ℂ] V →ₗ[ℂ] E :=
    (LinearMap.lcomp ℂ E j).comp ((Algebra.lsmul ℂ ℂ E).toLinearMap.comp (S.comp A))
  let Q : Sym[ℂ]^n p ⊗[ℂ] V →ₗ[ℂ] E := TensorProduct.lift b
  have hQ (a : Sym[ℂ]^n p) (v : V) : Q (a ⊗ₜ[ℂ] v) = S (A a) • j v := rfl
  have hQF (w : Sym[ℂ]^n p ⊗[ℂ] V) : Q w ∈ F := by
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact F.zero_mem
    | add a b ha hb => rw [map_add]; exact F.add_mem ha hb
    | tmul a v =>
      rw [hQ]
      exact Submodule.subset_span ⟨S (A a), hS (A a), v, rfl⟩
  let T : Sym[ℂ]^n p ⊗[ℂ] V →ₗ[ℂ] (F ⧸ P) := P.mkQ.comp (Q.codRestrict F hQF)
  have hpure (x : Fin n → p) (v : V) : ∃ hx : word x • j v ∈ F,
      T (SymmetricPower.tprod ℂ x ⊗ₜ[ℂ] v) = P.mkQ ⟨word x • j v, hx⟩ := by
    have hw : word x ∈ pbwFiltration ℂ g n := prod_map_ι_mem_pbwFiltration ℂ g (by simp)
    have hx : word x • j v ∈ F := Submodule.subset_span ⟨word x, hw, v, rfl⟩
    refine ⟨hx, ?_⟩
    apply sub_eq_zero.mp
    change P.mkQ ⟨Q (SymmetricPower.tprod ℂ x ⊗ₜ[ℂ] v), _⟩ - P.mkQ ⟨word x • j v, hx⟩ = 0
    rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change Q (SymmetricPower.tprod ℂ x ⊗ₜ[ℂ] v) - word x • j v ∈
      compactLieInducedFiltrationPrevious k d n
    rw [hQ, hA, ← sub_smul]
    have hprev : S (SymmetricPower.tprod ℂ (p.subtype ∘ x)) - word x ∈
        pbwFiltrationPrevious ℂ g n := hSprev (p.subtype ∘ x)
    cases n with
    | zero =>
      rw [pbwFiltrationPrevious_zero, Submodule.mem_bot] at hprev
      change (S (SymmetricPower.tprod ℂ (p.subtype ∘ x)) - word x) • j v = 0
      rw [hprev, zero_smul]
    | succ m => exact Submodule.subset_span ⟨_, hprev, v, rfl⟩
  refine ⟨T, ?_, hpure⟩
  obtain ⟨L, hL, hF⟩ := exists_compactLieInduced_PBW_equiv k d p h bp bk
  obtain ⟨e, he⟩ := exists_compactLieInduced_homogeneous_quotient k d L hF n
  let M (α : I →₀ ℕ) := pbwMonomial ℂ g (fun i ↦ (bp i : g)) (α.toMultiset.sort (· ≤ ·))
  have hsingle (α : {α : I →₀ ℕ | α.degree = n}) (v : V) :
      Finsupp.single α v ∈ (e.toLinearMap.comp T).range := by
    let l := α.val.toMultiset.sort (· ≤ ·)
    have hα : α.val.degree = n := α.property
    have hl : l.length = n := by
      simpa only [l, Multiset.length_sort, Finsupp.card_toMultiset_eq_degree] using hα
    let x : Fin n → p := bp ∘ l.get ∘ Fin.cast hl.symm
    have hword : word x = M α.val := by
      change ((List.ofFn (p.subtype ∘ x)).map ⇑ι).prod = M α.val
      have hlist : List.ofFn (p.subtype ∘ x) = l.map (fun i ↦ (bp i : g)) := by
        rw [← List.ofFn_get l, List.map_ofFn]
        exact List.ofFn_congr hl.symm (fun i : Fin n ↦ (bp (l.get (Fin.cast hl.symm i)) : g))
      rw [hlist]
      change ((l.map (fun i ↦ (bp i : g))).map ⇑ι).prod =
        pbwMonomial ℂ g (fun i ↦ (bp i : g)) l
      rw [pbwMonomial_def, List.map_map]
    obtain ⟨hx, ht⟩ := hpure x v
    refine ⟨SymmetricPower.tprod ℂ x ⊗ₜ[ℂ] v, ?_⟩
    change e (T (SymmetricPower.tprod ℂ x ⊗ₜ[ℂ] v)) = Finsupp.single α v
    rw [ht]
    ext β
    rw [he]
    change L (word x • j v) β.val = (Finsupp.single α v) β
    rw [hword, hL]
    by_cases hab : α = β
    · subst β; simp
    · have hab' : α.val ≠ β.val := fun he ↦ hab (Subtype.ext he)
      rw [Finsupp.single_eq_of_ne' hab', Finsupp.single_eq_of_ne' hab]
  have hs : Function.Surjective (e.toLinearMap.comp T) := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    intro f hf
    clear hf
    induction f using Finsupp.induction_linear with
    | zero => exact Submodule.zero_mem _
    | single α v => exact hsingle α v
    | add a b ha hb => exact Submodule.add_mem _ ha hb
  intro y
  obtain ⟨x, hx⟩ := hs (e y)
  exact ⟨x, e.injective hx⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
/-- For an invariant complement and compatible actions, the symbol
surjection is equivariant for the compact group.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_compactLieInduced_symbol_intertwiner
    {K : Type*} [Group K] (k : LieSubalgebra ℂ g) (d : k →ₗ⁅ℂ⁆ Module.End ℂ V)
    (p : Submodule ℂ g) (h : IsCompl p k.toSubmodule)
    {I J : Type*} [LinearOrder I] [LinearOrder J]
    (bp : Module.Basis I ℂ p) (bk : Module.Basis J ℂ k) (n : ℕ)
    (ρ : Representation ℂ K (compactLieInducedModule k d))
    (μ : Representation ℂ K V) (σ : K →* (U ≃ₐ[ℂ] U)) (r : Representation ℂ K g)
    (rP : Representation ℂ K p) (hrP : ∀ (t : K) (x : p), (rP t x : g) = r t (x : g))
    (R : Representation ℂ K (Sym[ℂ]^n p))
    (hR : ∀ t (x : Fin n → p), R t (SymmetricPower.tprod ℂ x) = SymmetricPower.tprod ℂ (rP t ∘ x))
    (hσ : ∀ t X, σ t (ι X) = ι (r t X))
    (hρgen : ∀ t v, ρ t (compactLieInducedGenerator k d v) = compactLieInducedGenerator k d (μ t v))
    (hρ : ∀ t (u : U) w, ρ t (u • w) = σ t u • ρ t w) :
    let F := compactLieInducedFiltration k d n
    let P := (compactLieInducedFiltrationPrevious k d n).comap F.subtype
    let word (x : Fin n → p) := ((List.ofFn (p.subtype ∘ x)).map ⇑ι).prod
    ∃ (Q : Representation ℂ K (F ⧸ P)) (T : (R.tprod μ).IntertwiningMap Q),
      Function.Surjective T ∧
      (∀ (t : K) (w : F), ∃ hw : ρ t w.val ∈ F, Q t (P.mkQ w) = P.mkQ ⟨ρ t w.val, hw⟩) ∧
      ∀ x v, ∃ hx : word x • compactLieInducedGenerator k d v ∈ F,
        T (SymmetricPower.tprod ℂ x ⊗ₜ[ℂ] v) = P.mkQ ⟨word x • compactLieInducedGenerator k d v, hx⟩ := by
  classical
  intro F P word
  let E := compactLieInducedModule k d
  let j := compactLieInducedGenerator k d
  let D : Subrepresentation ρ :=
    { toSubmodule := F
      apply_mem_toSubmodule := fun t _ hw ↦ compactLieInducedFiltration_stable k d ρ μ σ r hσ hρgen hρ n t hw }
  let ρF : Representation ℂ K F := D.toRepresentation
  have hprev (m : ℕ) (t : K) : compactLieInducedFiltrationPrevious k d m ≤
      (compactLieInducedFiltrationPrevious k d m).comap (ρ t) := by
    cases m with
    | zero => exact bot_le
    | succ m => exact compactLieInducedFiltration_stable k d ρ μ σ r hσ hρgen hρ m t
  let Q₀ (t : K) : F ⧸ P →ₗ[ℂ] F ⧸ P :=
    P.mapQ P (ρF t) (fun w hw ↦ hprev n t hw)
  have hQ₀ (t : K) (w : F) : Q₀ t (P.mkQ w) = P.mkQ (ρF t w) := rfl
  let Q : Representation ℂ K (F ⧸ P) :=
    { toFun := Q₀
      map_one' := by
        apply LinearMap.ext
        intro w
        obtain ⟨v, rfl⟩ := P.mkQ_surjective w
        rw [hQ₀, map_one, Module.End.one_apply, Module.End.one_apply]
      map_mul' := fun t s ↦ by
        apply LinearMap.ext
        intro w
        obtain ⟨v, rfl⟩ := P.mkQ_surjective w
        simp only [Module.End.mul_apply, hQ₀, map_mul] }
  obtain ⟨T, hT, hpure⟩ := exists_compactLieInduced_symbol_surjection k d p h bp bk n
  let T₀ : Sym[ℂ]^n p ⊗[ℂ] V →ₗ[ℂ] F ⧸ P := T
  have hword (t : K) (x : Fin n → p) : σ t (word x) = word (rP t ∘ x) := by
    change σ t ((List.ofFn (p.subtype ∘ x)).map ⇑ι).prod =
      ((List.ofFn (p.subtype ∘ rP t ∘ x)).map ⇑ι).prod
    rw [map_list_prod, List.map_map, List.map_ofFn, List.map_ofFn]
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext i
    exact (hσ t (x i : g)).trans (congrArg ι (hrP t (x i)).symm)
  have hintertwine (t : K) : T₀.comp ((R.tprod μ) t) = (Q t).comp T₀ := by
    apply TensorProduct.ext'
    intro a v
    change T₀ (R t a ⊗ₜ[ℂ] μ t v) = Q t (T₀ (a ⊗ₜ[ℂ] v))
    let tp : MultilinearMap ℂ (fun _ : Fin n ↦ p) (Sym[ℂ]^n p) := SymmetricPower.tprod ℂ
    have ha : a ∈ Submodule.span ℂ (Set.range tp) := by
      exact (SymmetricPower.span_tprod_eq_top ℂ (Fin n) p).symm ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun b _ ↦ T₀ (R t b ⊗ₜ[ℂ] μ t v) =
      Q t (T₀ (b ⊗ₜ[ℂ] v))) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨x, rfl⟩
      obtain ⟨hx, htx⟩ := hpure x v
      obtain ⟨hy, hty⟩ := hpure (rP t ∘ x) (μ t v)
      change T (R t (SymmetricPower.tprod ℂ x) ⊗ₜ[ℂ] μ t v) =
        Q₀ t (T (SymmetricPower.tprod ℂ x ⊗ₜ[ℂ] v))
      rw [hR, htx, hty, hQ₀]
      congr 1
      apply Subtype.ext
      change word (rP t ∘ x) • j (μ t v) = ρ t (word x • j v)
      rw [hρ, hρgen, hword]
    · simp only [map_zero, TensorProduct.zero_tmul]
    · intro a b _ _ ha hb
      simp only [map_add, TensorProduct.add_tmul, ha, hb]
    · intro c a _ ha
      simp only [map_smul, ← TensorProduct.smul_tmul', ha]
  let T₁ : (R.tprod μ).IntertwiningMap Q := ⟨T₀, hintertwine⟩
  refine ⟨Q, T₁, hT, ?_, hpure⟩
  intro t w
  exact ⟨(ρF t w).property, hQ₀ t w⟩

section CompactLift

local instance symbolLiftReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V
local instance symbolLiftRealTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

variable {E H K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  [Module.Finite ℂ V]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Compact exactness lifts a compact-type map on the homogeneous quotient
to a compact-type map into the symmetric-power tensor product.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_intertwining_lift_of_compactLieInduced_symbol
    (k : LieSubalgebra ℂ g) (d : k →ₗ⁅ℂ⁆ Module.End ℂ V)
    (p : Submodule ℂ g) (n : ℕ)
    (μ : Representation ℂ K V) (ρ : Representation ℂ K (compactLieInducedModule k d))
    (rP : Representation ℂ K p) (R : Representation ℂ K (Sym[ℂ]^n p))
    (hR : ∀ t (x : Fin n → p), R t (SymmetricPower.tprod ℂ x) = SymmetricPower.tprod ℂ (rP t ∘ x))
    (hμ : IsSmoothFiniteRepresentation (I := I) inferInstance μ)
    (hP : Module.Finite ℂ p) (hrP : IsSmoothFiniteRepresentation (I := I) hP rP) :
    let F := compactLieInducedFiltration k d n
    let P := (compactLieInducedFiltrationPrevious k d n).comap F.subtype
    ∀ (Q : Representation ℂ K (F ⧸ P)) (T : (R.tprod μ).IntertwiningMap Q),
      Function.Surjective T →
      (∀ (t : K) (w : F), ∃ hw : ρ t w.val ∈ F, Q t (P.mkQ w) = P.mkQ ⟨ρ t w.val, hw⟩) →
      ∀ (f : μ.IntertwiningMap ρ) (hf : ∀ v, f v ∈ F),
        ∃ a : μ.IntertwiningMap (R.tprod μ), ∀ v, T (a v) = P.mkQ ⟨f v, hf v⟩ := by
  intro F P Q T hT hQ f hf
  let B : μ.IntertwiningMap Q :=
    ⟨P.mkQ.comp (f.toLinearMap.codRestrict F hf), by
      intro t
      apply LinearMap.ext
      intro v
      change P.mkQ ⟨f (μ t v), hf _⟩ = Q t (P.mkQ ⟨f v, hf v⟩)
      obtain ⟨hw, hQw⟩ := hQ t ⟨f v, hf v⟩
      rw [hQw]
      exact congrArg P.mkQ (Subtype.ext (f.isIntertwining μ ρ t v))⟩
  obtain ⟨hS, hRS⟩ := isSmoothFiniteRepresentation_symmetricPower rP n hP hrP R hR
  obtain ⟨hX, hRX⟩ := isSmoothFiniteRepresentation_tprod R μ hS inferInstance hRS hμ
  let := hX
  let : Module.Finite ℂ (F ⧸ P) := Module.Finite.of_surjective T.toLinearMap hT
  obtain ⟨s, hs⟩ := T.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hT)
  let b := s.comp B.toLinearMap
  have hb (v : V) : T (b v) = B v := DFunLike.congr_fun hs (B v)
  exact exists_intertwining_lift_of_smoothFinite hμ hRX T B b hb

end CompactLift

end Langlands.RealCoveringGroups
