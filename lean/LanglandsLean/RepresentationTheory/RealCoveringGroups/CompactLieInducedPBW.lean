import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactLieInducedModule
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Decomposition
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# The PBW filtration of a Lie-induced module

In a basis adapted to a complement of the inducing Lie subalgebra,
ordered complement monomials give the coordinates of the induced module.
The PBW filtration corresponds to their total degree.
-/

noncomputable section

open TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]

local notation "U" => UniversalEnvelopingAlgebra ℂ g

local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
private theorem exists_relativePBW_right_module_equiv
    (k : LieSubalgebra ℂ g) (p : Submodule ℂ g) (h : IsCompl p k.toSubmodule)
    {I J : Type*} [LinearOrder I] [LinearOrder J]
    (bp : Module.Basis I ℂ p) (bk : Module.Basis J ℂ k) :
    let Uk := UniversalEnvelopingAlgebra ℂ k
    let φ := TauCeti.UniversalEnvelopingAlgebra.map ℂ k.incl
    let M := fun α : I →₀ ℕ ↦ pbwMonomial ℂ g (fun i ↦ (bp i : g)) (α.toMultiset.sort (· ≤ ·))
    ∃ e : ((I →₀ ℕ) →₀ Uk) ≃ₗ[ℂ] U,
      (∀ α u, e (Finsupp.single α u) = M α * φ u) ∧
      ∀ f u, e (f.mapRange (fun x ↦ x * u) (zero_mul u)) = e f * φ u := by
  classical
  intro Uk φ M
  let b := LieSubalgebra.relativePBWBasis k h bp bk
  let b₀ := Finsupp.basis (fun _ : I →₀ ℕ ↦ bk.pbwBasis)
  let idx := Equiv.sigmaEquivProd (I →₀ ℕ) (J →₀ ℕ)
  let e := b₀.equiv b idx
  have he (α : I →₀ ℕ) (u : Uk) : e (Finsupp.single α u) = M α * φ u := by
    let L : Uk →ₗ[ℂ] U := e.toLinearMap.comp (Finsupp.lsingle α)
    let R : Uk →ₗ[ℂ] U := (LinearMap.mul ℂ U (M α)).comp φ.toLinearMap
    have hLR : L = R := by
      apply bk.pbwBasis.ext
      intro β
      change e (Finsupp.single α (bk.pbwBasis β)) = M α * φ (bk.pbwBasis β)
      have hs : b₀ ⟨α, β⟩ = Finsupp.single α (bk.pbwBasis β) :=
        congrFun (Finsupp.coe_basis (fun _ : I →₀ ℕ ↦ bk.pbwBasis)) ⟨α, β⟩
      calc
        e (Finsupp.single α (bk.pbwBasis β)) = e (b₀ ⟨α, β⟩) := congrArg e hs.symm
        _ = b (α, β) := Module.Basis.equiv_apply b₀ ⟨α, β⟩ b idx
        _ = M α * φ (bk.pbwBasis β) := LieSubalgebra.relativePBWBasis_apply k h bp bk α β
    exact DFunLike.congr_fun hLR u
  refine ⟨e, he, ?_⟩
  intro f u
  induction f using Finsupp.induction_linear with
  | zero => simp
  | single α v => rw [Finsupp.mapRange_single, he, he, map_mul, mul_assoc]
  | add f₁ f₂ h₁ h₂ =>
    let R : ((I →₀ ℕ) →₀ Uk) →ₗ[ℂ] ((I →₀ ℕ) →₀ Uk) :=
      Finsupp.mapRange.linearMap ((LinearMap.mul ℂ Uk).flip u)
    have hR : (f₁ + f₂).mapRange (fun x ↦ x * u) (zero_mul u) =
        f₁.mapRange (fun x ↦ x * u) (zero_mul u) + f₂.mapRange (fun x ↦ x * u) (zero_mul u) :=
      R.map_add f₁ f₂
    rw [hR]
    rw [map_add, h₁, h₂, map_add, add_mul]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
private theorem exists_compactLieInduced_equiv_finsupp
    (k : LieSubalgebra ℂ g) (d : k →ₗ⁅ℂ⁆ Module.End ℂ V) (M : I → U)
    (e : (I →₀ UniversalEnvelopingAlgebra ℂ k) ≃ₗ[ℂ] U)
    (he : ∀ i u, e (Finsupp.single i u) = M i * TauCeti.UniversalEnvelopingAlgebra.map ℂ k.incl u)
    (hemul : ∀ f u, e (f.mapRange (fun x ↦ x * u) (zero_mul u)) =
      e f * TauCeti.UniversalEnvelopingAlgebra.map ℂ k.incl u) :
    ∃ L : compactLieInducedModule k d ≃ₗ[ℂ] (I →₀ V),
      ∀ i v, L (M i • compactLieInducedGenerator k d v) = Finsupp.single i v := by
  let Uk := UniversalEnvelopingAlgebra ℂ k
  let φ := TauCeti.UniversalEnvelopingAlgebra.map ℂ k.incl
  let η := UniversalEnvelopingAlgebra.lift ℂ d
  let E := compactLieInducedModule k d
  let N := compactLieInductionRelations k d
  let q : U ⊗[ℂ] V →ₗ[ℂ] E := N.mkQ.restrictScalars ℂ
  let j := compactLieInducedGenerator k d
  have hq (u : U) (v : V) : q (u ⊗ₜ[ℂ] v) = u • j v := by
    change N.mkQ (u ⊗ₜ[ℂ] v) = u • N.mkQ ((1 : U) ⊗ₜ[ℂ] v)
    rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  let b₀ (i : I) : Uk →ₗ[ℂ] V →ₗ[ℂ] (I →₀ V) :=
    { toFun := fun u ↦ (Finsupp.lsingle i).comp (η u)
      map_add' := fun u v ↦ LinearMap.ext fun x ↦ by simp only [map_add, LinearMap.comp_apply, LinearMap.add_apply]
      map_smul' := fun z u ↦ LinearMap.ext fun x ↦ by
        simp only [map_smul, LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply] }
  let b : (I →₀ Uk) →ₗ[ℂ] V →ₗ[ℂ] (I →₀ V) := Finsupp.lsum ℂ b₀
  have hsingle (i : I) (u : Uk) (v : V) : b (Finsupp.single i u) v = Finsupp.single i (η u v) := by
    change Finsupp.lsum ℂ b₀ (Finsupp.single i u) v = _
    rw [Finsupp.lsum_single]
    rfl
  have hmul (f : I →₀ Uk) (u : Uk) (v : V) :
      b (f.mapRange (fun x ↦ x * u) (zero_mul u)) v = b f (η u v) := by
    let R : (I →₀ Uk) →ₗ[ℂ] I →₀ Uk := Finsupp.mapRange.linearMap ((LinearMap.mul ℂ Uk).flip u)
    change b (R f) v = b f (η u v)
    induction f using Finsupp.induction_linear with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | single i w =>
      change b ((Finsupp.single i w).mapRange (fun x ↦ x * u) (zero_mul u)) v = _
      rw [Finsupp.mapRange_single, hsingle, hsingle, map_mul, Module.End.mul_apply]
    | add f₁ f₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  let B : U ⊗[ℂ] V →ₗ[ℂ] (I →₀ V) := TensorProduct.lift (b.comp e.symm.toLinearMap)
  have hB (u : U) (v : V) : B (u ⊗ₜ[ℂ] v) = b (e.symm u) v := rfl
  have hBmul (u : U) (x : Uk) (v : V) : B ((u * φ x) ⊗ₜ[ℂ] v) = B (u ⊗ₜ[ℂ] η x v) := by
    rw [hB, hB]
    obtain ⟨f, rfl⟩ := e.surjective u
    rw [← hemul, e.symm_apply_apply, e.symm_apply_apply, hmul]
  have hker : N.restrictScalars ℂ ≤ LinearMap.ker B := by
    intro w hw
    change w ∈ N at hw
    have hk : ∀ u : U, B (u • w) = 0 := by
      change w ∈ Submodule.span U _ at hw
      refine Submodule.span_induction (p := fun w _ ↦ ∀ u : U, B (u • w) = 0) ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨X, v, rfl⟩ u
        rw [smul_sub, map_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul,
          smul_eq_mul, mul_one]
        have hι : φ (ι X) = ι (X : g) := TauCeti.UniversalEnvelopingAlgebra.map_ι ℂ k.incl X
        rw [← hι, hBmul, UniversalEnvelopingAlgebra.lift_ι_apply, sub_self]
      · intro u; simp only [smul_zero, map_zero]
      · intro x y _ _ hx hy u; simp only [smul_add, map_add, hx u, hy u, add_zero]
      · intro x w _ hw u; rw [← mul_smul, hw]
    exact LinearMap.mem_ker.mpr (by simpa only [one_smul] using hk 1)
  let L : E →ₗ[ℂ] (I →₀ V) := ((N.restrictScalars ℂ).liftQ B hker).comp
    (Submodule.Quotient.restrictScalarsEquiv ℂ N).symm.toLinearMap
  have hL (w : U ⊗[ℂ] V) : L (q w) = B w := rfl
  let J : (I →₀ V) →ₗ[ℂ] E := Finsupp.lsum ℂ
    (fun i ↦ (Algebra.lsmul ℂ ℂ E (M i)).comp j)
  have hJ (i : I) (v : V) : J (Finsupp.single i v) = M i • j v := by
    rw [Finsupp.lsum_single]
    rfl
  have hLJ (i : I) (v : V) : L (M i • j v) = Finsupp.single i v := by
    rw [← hq, hL, hB, ← show e (Finsupp.single i 1) = M i by rw [he, map_one, mul_one],
      e.symm_apply_apply, hsingle, map_one, Module.End.one_apply]
  have hleft (w : E) : J (L w) = w := by
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective N w
    change J (L (q w)) = q w
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul u v =>
      obtain ⟨f, rfl⟩ := e.surjective u
      rw [hL, hB, e.symm_apply_apply, hq]
      induction f using Finsupp.induction_linear with
      | zero => simp only [map_zero, LinearMap.zero_apply, zero_smul]
      | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, add_smul]
      | single i x =>
        rw [hsingle, hJ, he, mul_smul, compactLieInducedGenerator_balanced]
  have hright (f : I →₀ V) : L (J f) = f := by
    induction f using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | single i v => rw [hJ, hLJ]
  exact ⟨{ L with invFun := J, left_inv := hleft, right_inv := hright }, hLJ⟩

/-- The complex span of the images of enveloping elements of degree at most
`n` acting on the inducing space.

Blueprint: unitary_shimura.distinguished_factor
-/
def compactLieInducedFiltration
    (k : LieSubalgebra ℂ g) (d : k →ₗ⁅ℂ⁆ Module.End ℂ V) (n : ℕ) :
    Submodule ℂ (compactLieInducedModule k d) :=
  Submodule.span ℂ {w | ∃ u ∈ pbwFiltration ℂ g n, ∃ v : V,
    w = u • compactLieInducedGenerator k d v}

/-- The induced filtration is increasing.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem compactLieInducedFiltration_mono
    (k : LieSubalgebra ℂ g) (d : k →ₗ⁅ℂ⁆ Module.End ℂ V) :
    Monotone (compactLieInducedFiltration k d) := by
  intro n m hnm
  apply Submodule.span_mono
  rintro _ ⟨u, hu, v, rfl⟩
  exact ⟨u, pbwFiltration_mono ℂ g hnm hu, v, rfl⟩

/-- The induced filtration exhausts the induced module.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem iSup_compactLieInducedFiltration
    (k : LieSubalgebra ℂ g) (d : k →ₗ⁅ℂ⁆ Module.End ℂ V) :
    ⨆ n, compactLieInducedFiltration k d n = ⊤ := by
  let F := compactLieInducedFiltration k d
  have hgen : ∀ (u : U) (v : V), u • compactLieInducedGenerator k d v ∈ ⨆ n, F n := by
    intro u v
    obtain ⟨n, hn⟩ := exists_mem_pbwFiltration ℂ g u
    exact (le_iSup F n) (Submodule.subset_span ⟨u, hn, v, rfl⟩)
  let N := compactLieInductionRelations k d
  apply top_unique
  intro w hw
  clear hw
  obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective N w
  change N.mkQ t ∈ ⨆ n, F n
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | tmul u v =>
    have he : N.mkQ (u ⊗ₜ[ℂ] v) = u • compactLieInducedGenerator k d v := by
      change N.mkQ (u ⊗ₜ[ℂ] v) = u • N.mkQ ((1 : U) ⊗ₜ[ℂ] v)
      rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [he]
    exact hgen u v

set_option backward.isDefEq.respectTransparency false in
/-- The compact action preserves the induced filtration under adjoint covariance.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem compactLieInducedFiltration_stable
    {K : Type*} [Group K] (k : LieSubalgebra ℂ g) (d : k →ₗ⁅ℂ⁆ Module.End ℂ V)
    (ρ : Representation ℂ K (compactLieInducedModule k d))
    (μ : Representation ℂ K V) (σ : K →* (U ≃ₐ[ℂ] U)) (r : Representation ℂ K g)
    (hσ : ∀ t X, σ t (UniversalEnvelopingAlgebra.ι ℂ X) = UniversalEnvelopingAlgebra.ι ℂ (r t X))
    (hρgen : ∀ t v, ρ t (compactLieInducedGenerator k d v) = compactLieInducedGenerator k d (μ t v))
    (hρ : ∀ t (u : U) w, ρ t (u • w) = σ t u • ρ t w)
    (n : ℕ) (t : K) : compactLieInducedFiltration k d n ≤
      (compactLieInducedFiltration k d n).comap (ρ t) := by
  let ιg : g →ₗ⁅ℂ⁆ U := UniversalEnvelopingAlgebra.ι ℂ
  have hs : pbwFiltration ℂ g n ≤ (pbwFiltration ℂ g n).comap (σ t).toLinearEquiv.toLinearMap := by
    apply (pbwFiltration_le_iff ℂ g).mpr
    intro xs hxs
    change σ t ((xs.map ⇑ιg).prod) ∈ pbwFiltration ℂ g n
    rw [map_list_prod, List.map_map]
    have he : (xs.map ((σ t) ∘ ιg)) = (xs.map (r t)).map ⇑ιg := by
      rw [List.map_map]
      apply List.map_congr_left
      intro X _
      exact hσ t X
    rw [he]
    exact prod_map_ι_mem_pbwFiltration ℂ g (by simpa only [List.length_map] using hxs)
  apply Submodule.span_le.mpr
  rintro _ ⟨u, hu, v, rfl⟩
  change ρ t (u • compactLieInducedGenerator k d v) ∈ compactLieInducedFiltration k d n
  rw [hρ, hρgen]
  exact Submodule.subset_span ⟨σ t u, hs hu, μ t v, rfl⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
private theorem mem_compactLieInducedFiltration_iff
    (k : LieSubalgebra ℂ g) (d : k →ₗ⁅ℂ⁆ Module.End ℂ V)
    (p : Submodule ℂ g) (h : IsCompl p k.toSubmodule)
    {I J : Type*} [LinearOrder I] [LinearOrder J]
    (bp : Module.Basis I ℂ p) (bk : Module.Basis J ℂ k)
    (L : compactLieInducedModule k d ≃ₗ[ℂ] ((I →₀ ℕ) →₀ V))
    (hL : ∀ (α : I →₀ ℕ) v,
      L (pbwMonomial ℂ g (fun i ↦ (bp i : g)) (α.toMultiset.sort (· ≤ ·)) •
        compactLieInducedGenerator k d v) = Finsupp.single α v)
    (n : ℕ) (w : compactLieInducedModule k d) :
    w ∈ compactLieInducedFiltration k d n ↔ ∀ α ∈ (L w).support, α.degree ≤ n := by
  classical
  let j := compactLieInducedGenerator k d
  let E := compactLieInducedModule k d
  let F := compactLieInducedFiltration k d n
  let M (α : I →₀ ℕ) : U := pbwMonomial ℂ g (fun i ↦ (bp i : g)) (α.toMultiset.sort (· ≤ ·))
  have hM (α : I →₀ ℕ) (v : V) : L (M α • j v) = Finsupp.single α v := hL α v
  let b := LieSubalgebra.relativePBWBasis k h bp bk
  let P : Submodule ℂ ((I →₀ ℕ) →₀ V) :=
    { carrier := {f | ∀ α, n < α.degree → f α = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun hf hg α hα ↦ by rw [Finsupp.add_apply, hf α hα, hg α hα, add_zero]
      smul_mem' := fun c _ hf α hα ↦ by rw [Finsupp.smul_apply, hf α hα, smul_zero] }
  have hsupp (f : (I →₀ ℕ) →₀ V) : f ∈ P ↔ ∀ α ∈ f.support, α.degree ≤ n := by
    constructor
    · intro hf α hα
      exact le_of_not_gt (fun hn ↦ Finsupp.mem_support_iff.mp hα (hf α hn))
    · intro hf α hα
      by_contra hne
      exact (not_le_of_gt hα) (hf α (Finsupp.mem_support_iff.mpr hne))
  rw [← hsupp]
  constructor
  · intro hw
    have hFP : F ≤ P.comap L.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨u, hu, v, rfl⟩
      change L (u • j v) ∈ P
      have hrepr := (LieSubalgebra.mem_pbwFiltration_iff_relativePBWBasis_repr k h bp bk).mp hu
      have hsum : (∑ a ∈ (b.repr u).support, (b.repr u a) • b a) = u :=
        b.linearCombination_repr u
      rw [← hsum, Finset.sum_smul, map_sum]
      apply P.sum_mem
      intro a ha
      have hdeg : a.1.degree ≤ n := (Nat.le_add_right _ _).trans (hrepr a ha)
      have hb : b a = M a.1 * TauCeti.UniversalEnvelopingAlgebra.map ℂ k.incl (bk.pbwBasis a.2) :=
        LieSubalgebra.relativePBWBasis_apply k h bp bk a.1 a.2
      rw [smul_assoc, map_smul, hb, mul_smul, compactLieInducedGenerator_balanced, hM]
      apply P.smul_mem
      intro α hα
      exact Finsupp.single_eq_of_ne (fun he ↦ (not_le_of_gt hα) (he ▸ hdeg))
    exact hFP hw
  · intro hw
    have hS := (hsupp (L w)).mp hw
    have hsum : (∑ α ∈ (L w).support, Finsupp.single α (L w α)) = L w := Finsupp.sum_single (L w)
    have hx : (∑ α ∈ (L w).support, M α • j (L w α)) = w := by
      apply L.injective
      rw [map_sum]
      simpa only [hM] using hsum
    rw [← hx]
    apply F.sum_mem
    intro α hα
    apply Submodule.subset_span
    refine ⟨M α, ?_, L w α, rfl⟩
    have hm := pbwMonomial_mem_pbwFiltration ℂ g (fun i ↦ (bp i : g)) (α.toMultiset.sort (· ≤ ·))
    rw [Multiset.length_sort, Finsupp.card_toMultiset_eq_degree] at hm
    exact pbwFiltration_mono ℂ g (hS α hα) hm

/-- The preceding term of the induced filtration, including degree zero.

Blueprint: unitary_shimura.distinguished_factor
-/
def compactLieInducedFiltrationPrevious
    (k : LieSubalgebra ℂ g) (d : k →ₗ⁅ℂ⁆ Module.End ℂ V) :
    ℕ → Submodule ℂ (compactLieInducedModule k d)
  | 0 => ⊥
  | n + 1 => compactLieInducedFiltration k d n

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- In relative PBW coordinates, the graded quotient is the sum of the
coefficient spaces of monomials of exactly the specified degree.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_compactLieInduced_homogeneous_quotient
    (k : LieSubalgebra ℂ g) (d : k →ₗ⁅ℂ⁆ Module.End ℂ V)
    {I : Type*} (L : compactLieInducedModule k d ≃ₗ[ℂ] ((I →₀ ℕ) →₀ V))
    (hL : ∀ n w, w ∈ compactLieInducedFiltration k d n ↔ ∀ α ∈ (L w).support, α.degree ≤ n)
    (n : ℕ) :
    let F := compactLieInducedFiltration k d n
    let P := (compactLieInducedFiltrationPrevious k d n).comap F.subtype
    let D := {α : I →₀ ℕ | α.degree = n}
    ∃ e : (F ⧸ P) ≃ₗ[ℂ] (D →₀ V), ∀ (w : F) (α : D), e (P.mkQ w) α = L w.val α.val := by
  classical
  intro F P D
  let q : F →ₗ[ℂ] D →₀ V := (Finsupp.lsubtypeDomain D).comp (L.toLinearMap.comp F.subtype)
  have hq (w : F) (α : D) : q w α = L w.val α.val := rfl
  have hker : LinearMap.ker q = P := by
    apply Submodule.ext
    intro w
    have hbound := (hL n w.val).mp w.property
    have hvanish : q w = 0 ↔ ∀ α ∈ (L w.val).support, α.degree < n := by
      constructor
      · intro hw α hα
        apply lt_of_le_of_ne (hbound α hα)
        intro he
        exact (Finsupp.mem_support_iff.mp hα) (by rw [← hq w ⟨α, he⟩, hw]; rfl)
      · intro hw
        ext α
        rw [hq]
        by_contra hne
        exact (Nat.lt_irrefl n) (α.property ▸ hw α (Finsupp.mem_support_iff.mpr hne))
    change q w = 0 ↔ w.val ∈ compactLieInducedFiltrationPrevious k d n
    rw [hvanish]
    cases n with
    | zero =>
      change (∀ α ∈ (L w.val).support, α.degree < 0) ↔ w.val = 0
      constructor
      · intro hw
        apply L.injective
        rw [map_zero]
        ext α
        by_contra hne
        exact Nat.not_lt_zero _ (hw α (Finsupp.mem_support_iff.mpr hne))
      · intro hw α hα
        simp only [hw, map_zero, Finsupp.support_zero, Finset.notMem_empty] at hα
    | succ m =>
      change (∀ α ∈ (L w.val).support, α.degree < m + 1) ↔ w.val ∈ compactLieInducedFiltration k d m
      rw [hL]
      exact forall_congr' (fun _ ↦ forall_congr' (fun _ ↦ Nat.lt_succ_iff))
  have hs : Function.Surjective q := by
    intro f
    let b : D ↪ (I →₀ ℕ) := ⟨Subtype.val, Subtype.val_injective⟩
    let w := L.symm (f.embDomain b)
    have hwL : L w = f.embDomain b := L.apply_symm_apply _
    have hw : w ∈ F := (hL n w).mpr (by
      rw [hwL, Finsupp.support_embDomain]
      intro α hα
      obtain ⟨β, _, rfl⟩ := Finset.mem_map.mp hα
      exact β.property.le)
    refine ⟨⟨w, hw⟩, ?_⟩
    ext α
    rw [hq, hwL]
    exact Finsupp.embDomain_apply_self b f α
  subst P
  rw [← hker]
  refine ⟨q.quotKerEquivOfSurjective hs, ?_⟩
  intro w α
  exact hq w α

/-- Ordered monomials in a linear complement of the inducing Lie subalgebra
give a direct sum decomposition of the induced module, adapted to its PBW
filtration.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_compactLieInduced_PBW_equiv
    (k : LieSubalgebra ℂ g) (d : k →ₗ⁅ℂ⁆ Module.End ℂ V)
    (p : Submodule ℂ g) (h : IsCompl p k.toSubmodule)
    {I J : Type*} [LinearOrder I] [LinearOrder J]
    (bp : Module.Basis I ℂ p) (bk : Module.Basis J ℂ k) :
    let M (α : I →₀ ℕ) := pbwMonomial ℂ g (fun i ↦ (bp i : g)) (α.toMultiset.sort (· ≤ ·))
    ∃ L : compactLieInducedModule k d ≃ₗ[ℂ] ((I →₀ ℕ) →₀ V),
      (∀ α v, L (M α • compactLieInducedGenerator k d v) = Finsupp.single α v) ∧
      ∀ n w, w ∈ compactLieInducedFiltration k d n ↔ ∀ α ∈ (L w).support, α.degree ≤ n := by
  intro M
  obtain ⟨e, he, hmul⟩ := exists_relativePBW_right_module_equiv k p h bp bk
  obtain ⟨L, hL⟩ := exists_compactLieInduced_equiv_finsupp k d M e he hmul
  exact ⟨L, hL, fun n w ↦ mem_compactLieInducedFiltration_iff k d p h bp bk L hL n w⟩

end Langlands.RealCoveringGroups
