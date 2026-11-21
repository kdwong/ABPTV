import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactLieInducedPBW
import LanglandsLean.RepresentationTheory.RealCoveringGroups.EnvelopingSymmetrization
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.LeadingTerm

/-!
# Central lifts of relative PBW symbols

In the associated graded of a module induced from a Lie subalgebra,
an enveloping-algebra word acts on the inducing space through the
projection of each factor to the chosen complement. Symmetrization
therefore lifts a projected invariant symbol to a central operator.
-/

noncomputable section

open TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

private theorem smul_mem_compactLieInducedFiltration
    (k : LieSubalgebra ℂ g) (d : k →ₗ⁅ℂ⁆ Module.End ℂ V) {i j : ℕ}
    (u : U) (hu : u ∈ pbwFiltration ℂ g i) (w : compactLieInducedModule k d)
    (hw : w ∈ compactLieInducedFiltration k d j) :
    u • w ∈ compactLieInducedFiltration k d (i + j) := by
  change w ∈ Submodule.span ℂ _ at hw
  let F := compactLieInducedFiltration k d (i + j)
  refine Submodule.span_induction (p := fun x _ ↦ u • x ∈ F) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨v, hv, x, rfl⟩
    rw [← mul_smul]
    exact Submodule.subset_span ⟨u * v, mul_mem_pbwFiltration ℂ g hu hv, x, rfl⟩
  · rw [smul_zero]; exact F.zero_mem
  · intro a b _ _ ha hb
    rw [smul_add]; exact F.add_mem ha hb
  · intro c a _ ha
    rw [smul_comm u c a]
    exact F.smul_mem c ha

private theorem compactLieInducedGenerator_smul_mem_previous
    (k : LieSubalgebra ℂ g) (d : k →ₗ⁅ℂ⁆ Module.End ℂ V) {n : ℕ}
    (u : U) (hu : u ∈ pbwFiltrationPrevious ℂ g n) (v : V) :
    u • compactLieInducedGenerator k d v ∈ compactLieInducedFiltrationPrevious k d n := by
  cases n with
  | zero =>
    rw [pbwFiltrationPrevious_zero, Submodule.mem_bot] at hu
    rw [hu, zero_smul]
    exact Submodule.zero_mem _
  | succ n => exact Submodule.subset_span ⟨u, hu, v, rfl⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Replacing each factor by its projection along the inducing Lie
subalgebra changes the action on the inducing space only in lower degree.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem compactLieInduced_word_projection_sub_mem_previous
    (k : LieSubalgebra ℂ g) (d : k →ₗ⁅ℂ⁆ Module.End ℂ V) (π : g →ₗ[ℂ] g)
    (hπ : ∀ x, x - π x ∈ k) (xs : List g) (v : V) :
    ((xs.map ⇑ι).prod • compactLieInducedGenerator k d v) -
      (((xs.map π).map ⇑ι).prod • compactLieInducedGenerator k d v) ∈
        compactLieInducedFiltrationPrevious k d xs.length := by
  let F := compactLieInducedFiltration k d
  let P := compactLieInducedFiltrationPrevious k d
  let j := compactLieInducedGenerator k d
  let word (l : List g) : U := (l.map ⇑ι).prod
  have hK (Y : k) (l : List g) : ι (Y : g) • (word l • j v) ∈ F l.length := by
    have hperm : ((Y : g) :: l).Perm (l ++ [(Y : g)]) :=
      List.perm_append_comm (l₁ := [(Y : g)]) (l₂ := l)
    have he := prod_map_ι_sub_prod_map_ι_mem_pbwFiltrationPrevious_of_perm ℂ g hperm
    change word ((Y : g) :: l) - word (l ++ [(Y : g)]) ∈
      pbwFiltrationPrevious ℂ g (l.length + 1) at he
    have h₁ := compactLieInducedGenerator_smul_mem_previous k d _ he v
    have h₂ : word (l ++ [(Y : g)]) • j v ∈ F l.length := by
      have heq : word (l ++ [(Y : g)]) = word l * ι (Y : g) := by
        simp only [word, List.map_append, List.prod_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one]
      rw [heq, mul_smul, compactLieInducedGenerator_intertwines]
      exact Submodule.subset_span ⟨word l, prod_map_ι_mem_pbwFiltration ℂ g le_rfl, d Y v, rfl⟩
    have hm : word ((Y : g) :: l) • j v ∈ F l.length := by
      change (word ((Y : g) :: l) - word (l ++ [(Y : g)])) • j v ∈ F l.length at h₁
      rw [sub_smul] at h₁
      have hsum := (F l.length).add_mem h₁ h₂
      rwa [sub_add_cancel] at hsum
    change (ι (Y : g) * word l) • j v ∈ F l.length at hm
    simpa only [mul_smul] using hm
  have hstep (X : g) (n : ℕ) (w : compactLieInducedModule k d) (hw : w ∈ P n) :
      ι X • w ∈ F n := by
    cases n with
    | zero =>
      change w = 0 at hw
      rw [hw, smul_zero]
      exact Submodule.zero_mem _
    | succ n =>
      simpa only [Nat.add_comm, Nat.succ_eq_add_one] using
        smul_mem_compactLieInducedFiltration k d (ι X) (ι_mem_pbwFiltration_one ℂ g X) w hw
  change word xs • j v - word (xs.map π) • j v ∈ P xs.length
  induction xs with
  | nil => rw [List.map_nil, sub_self]; exact Submodule.zero_mem _
  | cons X xs ih =>
    let Y : k := ⟨X - π X, hπ X⟩
    have he : ι X - ι (π X) = ι (Y : g) := (map_sub (ι : g →ₗ⁅ℂ⁆ U) X (π X)).symm
    have h₁ := hstep X xs.length (word xs • j v - word (xs.map π) • j v) ih
    have h₂ : ι (Y : g) • (word (xs.map π) • j v) ∈ F xs.length := by
      simpa only [List.length_map] using hK Y (xs.map π)
    change (ι X * word xs) • j v - (ι (π X) * word (xs.map π)) • j v ∈ F xs.length
    have heq : (ι X * word xs) • j v - (ι (π X) * word (xs.map π)) • j v =
        ι X • (word xs • j v - word (xs.map π) • j v) +
          ι (Y : g) • (word (xs.map π) • j v) := by
      rw [← he]
      simp only [mul_smul, smul_sub, sub_smul]
      abel
    rw [heq]
    exact (F xs.length).add_mem h₁ h₂

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The symbol of a symmetrized element acting on the inducing space
is the image of the symmetric tensor under the complement projection.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem compactLieInduced_symbol_symmetrization_projection
    (k : LieSubalgebra ℂ g) (d : k →ₗ⁅ℂ⁆ Module.End ℂ V)
    (p : Submodule ℂ g) (π : g →ₗ[ℂ] p) (hπ : ∀ X : g, X - (π X : g) ∈ k)
    (n : ℕ) (S : Sym[ℂ]^n g →ₗ[ℂ] U) (hS : ∀ x, S x ∈ pbwFiltration ℂ g n)
    (hSlead : ∀ x : Fin n → g, S (SymmetricPower.tprod ℂ x) - ((List.ofFn x).map ⇑ι).prod ∈
      pbwFiltrationPrevious ℂ g n)
    (A : Sym[ℂ]^n g →ₗ[ℂ] Sym[ℂ]^n p)
    (hA : ∀ x : Fin n → g, A (SymmetricPower.tprod ℂ x) = SymmetricPower.tprod ℂ (π ∘ x)) :
    let F := compactLieInducedFiltration k d n
    let P := (compactLieInducedFiltrationPrevious k d n).comap F.subtype
    let j := compactLieInducedGenerator k d
    let word (x : Fin n → p) := ((List.ofFn (p.subtype ∘ x)).map ⇑ι).prod
    ∀ (T : Sym[ℂ]^n p ⊗[ℂ] V →ₗ[ℂ] F ⧸ P),
      (∀ x v, ∃ hx : word x • j v ∈ F,
        T (SymmetricPower.tprod ℂ x ⊗ₜ[ℂ] v) = P.mkQ ⟨word x • j v, hx⟩) →
      ∀ s v, ∃ hs : S s • j v ∈ F, T (A s ⊗ₜ[ℂ] v) = P.mkQ ⟨S s • j v, hs⟩ := by
  intro F P j word T hT s v
  let E := compactLieInducedModule k d
  let Uv : Sym[ℂ]^n g →ₗ[ℂ] E :=
    (LinearMap.applyₗ (j v)).comp ((Algebra.lsmul ℂ ℂ E).toLinearMap.comp S)
  have hUv (a : Sym[ℂ]^n g) : Uv a ∈ F :=
    Submodule.subset_span ⟨S a, hS a, v, rfl⟩
  let G : Sym[ℂ]^n g →ₗ[ℂ] F ⧸ P := P.mkQ.comp (Uv.codRestrict F hUv)
  let C : Sym[ℂ]^n g →ₗ[ℂ] F ⧸ P :=
    (T.comp ((TensorProduct.mk ℂ (Sym[ℂ]^n p) V).flip v)).comp A
  have he : C = G := by
    apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin n) g)
    intro x
    change T (A (SymmetricPower.tprod ℂ x) ⊗ₜ[ℂ] v) =
      P.mkQ ⟨S (SymmetricPower.tprod ℂ x) • j v, hUv _⟩
    rw [hA]
    obtain ⟨hx, ht⟩ := hT (π ∘ x) v
    rw [ht]
    apply sub_eq_zero.mp
    rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change word (π ∘ x) • j v - S (SymmetricPower.tprod ℂ x) • j v ∈
      compactLieInducedFiltrationPrevious k d n
    have h₁ := compactLieInducedGenerator_smul_mem_previous k d _ (hSlead x) v
    rw [sub_smul] at h₁
    have h₂ := compactLieInduced_word_projection_sub_mem_previous k d
      (p.subtype.comp π) hπ (List.ofFn x) v
    have h₂' : ((List.ofFn x).map ⇑ι).prod • j v - word (π ∘ x) • j v ∈
        compactLieInducedFiltrationPrevious k d n := by
      simpa only [word, List.map_ofFn, List.length_ofFn, Function.comp_def, LinearMap.comp_apply] using h₂
    have hh := (compactLieInducedFiltrationPrevious k d n).add_mem h₁ h₂'
    rw [sub_add_sub_cancel] at hh
    rw [← neg_sub]
    exact (compactLieInducedFiltrationPrevious k d n).neg_mem hh
  exact ⟨hUv s, DFunLike.congr_fun he s⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- A symmetrized tensor with the prescribed leading term lifts the projected symbol.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem symmetrization_lifts_induced_symbol
    (k : LieSubalgebra ℂ g) (d : k →ₗ⁅ℂ⁆ Module.End ℂ V)
    (p : Submodule ℂ g) (π : g →ₗ[ℂ] p) (hπ : ∀ X : g, X - (π X : g) ∈ k)
    (n : ℕ) (A : Sym[ℂ]^n g →ₗ[ℂ] Sym[ℂ]^n p)
    (hA : ∀ x : Fin n → g, A (SymmetricPower.tprod ℂ x) = SymmetricPower.tprod ℂ (π ∘ x))
    (b : Sym[ℂ]^n g) (S : Sym[ℂ]^n g →ₗ[ℂ] U)
    (hdeg : ∀ x, S x ∈ pbwFiltration ℂ g n)
    (hlead : ∀ x : Fin n → g, S (SymmetricPower.tprod ℂ x) - ((List.ofFn x).map ⇑ι).prod ∈
      pbwFiltrationPrevious ℂ g n) :
    let E := compactLieInducedModule k d
    let F := compactLieInducedFiltration k d n
    let P := (compactLieInducedFiltrationPrevious k d n).comap F.subtype
    let j := compactLieInducedGenerator k d
    let word (x : Fin n → p) := ((List.ofFn (p.subtype ∘ x)).map ⇑ι).prod
    ∀ (T : Sym[ℂ]^n p ⊗[ℂ] V →ₗ[ℂ] F ⧸ P),
      (∀ x v, ∃ hx : word x • j v ∈ F,
        T (SymmetricPower.tprod ℂ x ⊗ₜ[ℂ] v) = P.mkQ ⟨word x • j v, hx⟩) →
      ∀ (f : V → E) (hf : ∀ v, f v ∈ F),
        (∀ v, T (A b ⊗ₜ[ℂ] v) = P.mkQ ⟨f v, hf v⟩) →
        ∀ v, f v - S b • j v ∈ compactLieInducedFiltrationPrevious k d n := by
  intro E F P j word T hT f hf hfb v
  obtain ⟨hv, hz⟩ := compactLieInduced_symbol_symmetrization_projection k d p π hπ n S hdeg hlead A hA T hT b v
  have he : P.mkQ ⟨f v, hf v⟩ = P.mkQ ⟨S b • j v, hv⟩ := (hfb v).symm.trans hz
  have he' : P.mkQ (⟨f v, hf v⟩ - ⟨S b • j v, hv⟩) = 0 := by rw [map_sub, he, sub_self]
  exact (Submodule.Quotient.mk_eq_zero P).mp he'

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- A leading term coming from an adjoint-invariant symmetric tensor
is the leading term of a central operator on the inducing space.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_central_lift_of_invariant_induced_symbol
    (k : LieSubalgebra ℂ g) (d : k →ₗ⁅ℂ⁆ Module.End ℂ V)
    (p : Submodule ℂ g) (π : g →ₗ[ℂ] p) (hπ : ∀ X : g, X - (π X : g) ∈ k)
    (n : ℕ) (A : Sym[ℂ]^n g →ₗ[ℂ] Sym[ℂ]^n p)
    (hA : ∀ x : Fin n → g, A (SymmetricPower.tprod ℂ x) = SymmetricPower.tprod ℂ (π ∘ x))
    (b : Sym[ℂ]^n g)
    (hb : ∀ X : g, ∃ D : Sym[ℂ]^n g →ₗ[ℂ] Sym[ℂ]^n g,
      (∀ x : Fin n → g, D (SymmetricPower.tprod ℂ x) =
        ∑ i : Fin n, SymmetricPower.tprod ℂ (Function.update x i ⁅X, x i⁆)) ∧ D b = 0) :
    let E := compactLieInducedModule k d
    let F := compactLieInducedFiltration k d n
    let P := (compactLieInducedFiltrationPrevious k d n).comap F.subtype
    let j := compactLieInducedGenerator k d
    let word (x : Fin n → p) := ((List.ofFn (p.subtype ∘ x)).map ⇑ι).prod
    ∀ (T : Sym[ℂ]^n p ⊗[ℂ] V →ₗ[ℂ] F ⧸ P),
      (∀ x v, ∃ hx : word x • j v ∈ F,
        T (SymmetricPower.tprod ℂ x ⊗ₜ[ℂ] v) = P.mkQ ⟨word x • j v, hx⟩) →
      ∀ (f : V → E) (hf : ∀ v, f v ∈ F),
        (∀ v, T (A b ⊗ₜ[ℂ] v) = P.mkQ ⟨f v, hf v⟩) →
        ∃ z : Subalgebra.center ℂ U, ∀ v,
          f v - (z : U) • j v ∈ compactLieInducedFiltrationPrevious k d n := by
  intro E F P j word T hT f hf hfb
  obtain ⟨S, hS, hdeg, hlead⟩ := exists_enveloping_symmetrization (g := g) n
  let z : Subalgebra.center ℂ U := ⟨S b, enveloping_symmetrization_mem_center n b S hS hb⟩
  exact ⟨z, symmetrization_lifts_induced_symbol k d p π hπ n A hA b S hdeg hlead T hT f hf hfb⟩

end Langlands.RealCoveringGroups
