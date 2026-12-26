import LanglandsLean.RepresentationTheory.RealCoveringGroups.CliffordVolumeDegrees
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Complex.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CliffordVolumeHom
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorCliffordGrading
import Mathlib.Algebra.DirectSum.Module

/-! # Clifford exterior degrees in complementary pairs

Right multiplication by normalized volume interchanges the two degrees
in a complementary pair. In even rank the joint volume eigenspace of
a pair has the prescribed parity, and is the graph of right volume
multiplication over the smaller degree. In odd rank, its even part is
the even degree, identified with the smaller degree through volume
multiplication when necessary.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

/-! ## Eigenspaces of an involution exchanging two disjoint subspaces

The eigenspace in the sum of two disjoint subspaces exchanged by
an involution is the graph of the restriction of the involution,
scaled by the prescribed eigenvalue. The construction commutes
with maps preserving the two subspaces and the involution.
-/

section
open Module LinearMap
variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  (F : Module.End ℂ W) (U V : Submodule ℂ W)

/-- An involution exchanges two subspaces isomorphically if it
carries each subspace into the other. -/
def involutiveSubmoduleEquiv (hF : Function.Involutive F)
    (hU : ∀ x ∈ U, F x ∈ V) (hV : ∀ x ∈ V, F x ∈ U) :
    ↥U ≃ₗ[ℂ] ↥V where
  toFun := fun x ↦ ⟨F x.val, hU x.val x.property⟩
  invFun := fun y ↦ ⟨F y.val, hV y.val y.property⟩
  left_inv := fun x ↦ Subtype.ext (hF x.val)
  right_inv := fun y ↦ Subtype.ext (hF y.val)
  map_add' := fun x y ↦ Subtype.ext (map_add F x.val y.val)
  map_smul' := fun c x ↦ Subtype.ext (map_smul F c x.val)

/-- The graph map into the prescribed eigenspace in a sum of
two subspaces exchanged by the involution. -/
def involutiveGraphMap (hF : Function.Involutive F) (hU : ∀ x ∈ U, F x ∈ V)
    (ε : ℂ) (hε : ε * ε = 1) :
    ↥U →ₗ[ℂ] ↥((U ⊔ V) ⊓ F.eigenspace ε) :=
  (U.subtype + ε • (F.comp U.subtype)).codRestrict _ (fun x ↦ by
    rw [Submodule.mem_inf, Module.End.mem_eigenspace_iff]
    change (x.val + ε • F x.val ∈ U ⊔ V) ∧
      F (x.val + ε • F x.val) = ε • (x.val + ε • F x.val)
    constructor
    · exact Submodule.add_mem _
        ((le_sup_left : U ≤ U ⊔ V) x.property)
        ((le_sup_right : V ≤ U ⊔ V) (V.smul_mem ε (hU x.val x.property)))
    · rw [map_add, map_smul, hF x.val, smul_add, smul_smul, hε, one_smul]
      exact add_comm (F x.val) (ε • x.val))

private theorem involutiveGraphMap_injective (hF : Function.Involutive F)
    (hU : ∀ x ∈ U, F x ∈ V) (hd : Disjoint U V) (ε : ℂ) (hε : ε * ε = 1) :
    Function.Injective (involutiveGraphMap F U V hF hU ε hε) := by
  intro x y h
  have he : x.val + ε • F x.val = y.val + ε • F y.val := congrArg Subtype.val h
  have hh : x.val - y.val = ε • F y.val - ε • F x.val := by
    apply (sub_eq_sub_iff_add_eq_add).mpr
    simpa only [add_comm] using he
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply (Submodule.disjoint_def.mp hd) (x.val - y.val)
  · exact U.sub_mem x.property y.property
  · rw [hh]
    exact V.sub_mem (V.smul_mem ε (hU y.val y.property)) (V.smul_mem ε (hU x.val x.property))

private theorem involutiveGraphMap_surjective (hF : Function.Involutive F)
    (hU : ∀ x ∈ U, F x ∈ V) (hV : ∀ x ∈ V, F x ∈ U)
    (hd : Disjoint U V) (ε : ℂ) (hε : ε * ε = 1) :
    Function.Surjective (involutiveGraphMap F U V hF hU ε hε) := by
  intro y
  have hy := y.property
  rw [Submodule.mem_inf, Module.End.mem_eigenspace_iff] at hy
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hy.1
  have h : F u + F v = ε • u + ε • v := by
    simpa only [← huv, map_add, smul_add] using hy.2
  have he : F u - ε • v = ε • u - F v := (sub_eq_sub_iff_add_eq_add).mpr h
  have hz : F u - ε • v = 0 := by
    apply (Submodule.disjoint_def.mp hd.symm) (F u - ε • v)
    · exact V.sub_mem (hU u hu) (V.smul_mem ε hv)
    · rw [he]
      exact U.sub_mem (U.smul_mem ε hu) (hV v hv)
  refine ⟨⟨u, hu⟩, Subtype.ext ?_⟩
  change u + ε • F u = y.val
  rw [sub_eq_zero.mp hz, smul_smul, hε, one_smul, huv]

/-- On the sum of two disjoint complementary-degree subspaces exchanged
by an involution, projection onto either degree identifies its prescribed
eigenspace with that degree. -/
def involutiveGraphEquiv (hF : Function.Involutive F)
    (hU : ∀ x ∈ U, F x ∈ V) (hV : ∀ x ∈ V, F x ∈ U)
    (hd : Disjoint U V) (ε : ℂ) (hε : ε * ε = 1) :
    ↥U ≃ₗ[ℂ] ↥((U ⊔ V) ⊓ F.eigenspace ε) :=
  LinearEquiv.ofBijective (involutiveGraphMap F U V hF hU ε hε)
    ⟨involutiveGraphMap_injective F U V hF hU hd ε hε,
      involutiveGraphMap_surjective F U V hF hU hV hd ε hε⟩

theorem involutiveGraphEquiv_apply (hF : Function.Involutive F)
    (hU : ∀ x ∈ U, F x ∈ V) (hV : ∀ x ∈ V, F x ∈ U)
    (hd : Disjoint U V) (ε : ℂ) (hε : ε * ε = 1) (u : U) :
    (involutiveGraphEquiv F U V hF hU hV hd ε hε u).val = u.val + ε • F u.val :=
  rfl
end

/-! ## Eigenconditions in a finite internal sum

A linear endomorphism preserving each member of a finite independent
family acts componentwise on their sum. An eigencondition can therefore
be imposed on each component. The same holds for two commuting operators.
-/

section
open Module LinearMap
open scoped DirectSum
variable {J X : Type*} [Fintype J] [AddCommGroup X] [Module ℂ X]
  (A : J → Submodule ℂ X)

/-- An endomorphism preserving the subspaces of an independent family
has its eigenspace on their sum equal to the sum of their eigenspaces. -/
theorem iSup_inf_eigenspace_of_independent (hA : iSupIndep A)
    (F : Module.End ℂ X) (a : ℂ) (hF : ∀ i x, x ∈ A i → F x ∈ A i) :
    (⨆ i, A i ⊓ F.eigenspace a) = (⨆ i, A i) ⊓ F.eigenspace a := by
  classical
  apply le_antisymm
  · exact iSup_le (fun i ↦ inf_le_inf_right _ (le_iSup A i))
  · intro x hx
    obtain ⟨hxA, hxF⟩ := Submodule.mem_inf.mp hx
    have hUniv : x ∈ ⨆ i ∈ (Finset.univ : Finset J), A i := by simpa using hxA
    obtain ⟨v, hv⟩ := (Submodule.mem_iSup_finset_iff_exists_sum A x).mp hUniv
    have he : ∑ i : J, F (v i).val = ∑ i : J, a • (v i).val := by
      rw [← map_sum, ← Finset.smul_sum, hv]
      exact Module.End.mem_eigenspace_iff.mp hxF
    have hvF (i : J) : F (v i).val = a • (v i).val :=
      (iSupIndep_iff_finsetSum_eq_imp_eq _).mp hA Finset.univ
        (fun i ↦ F (v i).val) (fun i ↦ a • (v i).val)
        (fun j _ ↦ ⟨hF j _ (v j).property, (A j).smul_mem a (v j).property⟩)
        he i (Finset.mem_univ i)
    rw [← hv]
    apply Submodule.sum_mem
    intro i _
    exact (le_iSup (fun j ↦ A j ⊓ F.eigenspace a) i)
      (Submodule.mem_inf.mpr ⟨(v i).property, Module.End.mem_eigenspace_iff.mpr (hvF i)⟩)

/-- Two commuting endomorphisms which preserve an independent family
impose their joint eigencondition on each summand separately. -/
theorem iSup_inf_jointEigenspace_of_independent (hA : iSupIndep A)
    (F G : Module.End ℂ X) (hFG : Commute F G) (a c : ℂ)
    (hF : ∀ i x, x ∈ A i → F x ∈ A i) (hG : ∀ i x, x ∈ A i → G x ∈ A i) :
    (⨆ i, A i ⊓ (F.eigenspace a ⊓ G.eigenspace c)) =
      (⨆ i, A i) ⊓ (F.eigenspace a ⊓ G.eigenspace c) := by
  let U (i : J) := A i ⊓ F.eigenspace a
  have hU : iSupIndep U := hA.mono (fun _ ↦ inf_le_left)
  have hUG (i : J) (x : X) (hx : x ∈ U i) : G x ∈ U i := by
    obtain ⟨hxA, hxF⟩ := Submodule.mem_inf.mp hx
    refine Submodule.mem_inf.mpr ⟨hG i x hxA, Module.End.mem_eigenspace_iff.mpr ?_⟩
    change F (G x) = a • G x
    have h := DFunLike.congr_fun hFG.eq x
    change F (G x) = G (F x) at h
    rw [h, Module.End.mem_eigenspace_iff.mp hxF, map_smul]
  simp_rw [← inf_assoc]
  rw [iSup_inf_eigenspace_of_independent U hU G c hUG,
    iSup_inf_eigenspace_of_independent A hA F a hF]

/-- The canonical summation map is an isomorphism from an independent
family with a specified sum to that sum. -/
def independentSubmoduleSumEquiv {B : Submodule ℂ X}
    (hA : iSupIndep A) (hB : ⨆ i, A i = B) : (⨁ i, A i) ≃ₗ[ℂ] B := by
  classical
  let T : (⨁ i, A i) →ₗ[ℂ] X := DFinsupp.lsum ℕ (fun i ↦ (A i).subtype)
  have hT : LinearMap.range T = B := (Submodule.iSup_eq_range_dfinsupp_lsum A).symm.trans hB
  let f := T.codRestrict B (fun x ↦ hT ▸ LinearMap.mem_range_self T x)
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    exact hA.dfinsupp_lsum_injective (congrArg Subtype.val h)
  · intro y
    have hy : y.val ∈ LinearMap.range T := hT.symm ▸ y.property
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩


/-- The canonical summation isomorphism is the inclusion on each
summand. -/
theorem independentSubmoduleSumEquiv_apply_lof {B : Submodule ℂ X}
    (hA : iSupIndep A) (hB : ⨆ i, A i = B) [DecidableEq J] (i : J) (x : A i) :
    (independentSubmoduleSumEquiv A hA hB (DirectSum.lof ℂ J (fun j ↦ A j) i x)).val = x.val := by
  change DFinsupp.lsum ℕ (fun i ↦ (A i).subtype) (DFinsupp.single i x) = x.val
  exact DFinsupp.lsum_single _ _ _ _
end
open CliffordAlgebra Module Set LinearMap
open scoped DirectSum

private local instance : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)

variable {I V : Type*} [Fintype I] [LinearOrder I] [AddCommGroup V] [Module ℂ V]
  (Q : QuadraticForm ℂ V) (b : Basis I ℂ V)

local notation "Cl" => CliffordAlgebra Q

/-- The Clifford image of an exterior degree under the ordered
antisymmetrization map. -/
def cliffordExteriorDegree (m : ℕ) : Submodule ℂ Cl :=
  LinearMap.range (exteriorPowerToClifford Q m)

local notation "D[" m "]" => cliffordExteriorDegree Q m
local notation "n" => Fintype.card I
local notation "ω" => normalizedCoordinateCliffordVolume Q b

/-- The canonical map from the exterior power is an isomorphism
onto its Clifford image. -/
def exteriorPowerEquivCliffordDegree (m : ℕ) :
    (⋀[ℂ]^m V) ≃ₗ[ℂ] ↥(D[m]) :=
  LinearEquiv.ofInjective (exteriorPowerToClifford Q m) (by
    unfold exteriorPowerToClifford
    exact (CliffordAlgebra.changeFormEquiv (by simpa using QuadraticMap.toQuadraticMap_associated ℂ Q)).injective.comp Subtype.val_injective)

theorem exteriorPowerEquivCliffordDegree_apply (m : ℕ) (x : ⋀[ℂ]^m V) :
    (exteriorPowerEquivCliffordDegree Q m x).val = exteriorPowerToClifford Q m x := rfl

private theorem cliffordExteriorDegree_eq_span (m : ℕ) :
    D[m] = Submodule.span ℂ (complexCliffordOrderedBasis Q b '' {s | s.card = m}) := by
  let f := exteriorPowerToClifford Q m
  change LinearMap.range f = _
  rw [← Submodule.map_top, ← (b.exteriorPower m).span_eq, Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    rw [exteriorPowerToClifford_coordinateBasis]
    exact ⟨s.val, s.property, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    let a : powersetCard I m := powersetCard.ofCard hs
    exact ⟨b.exteriorPower m a, ⟨a, rfl⟩, exteriorPowerToClifford_coordinateBasis Q b m a⟩

include b in
/-- Distinct exterior degrees give disjoint subspaces in the Clifford
algebra. -/
theorem cliffordExteriorDegree_disjoint {m l : ℕ} (h : m ≠ l) :
    Disjoint (D[m]) (D[l]) := by
  rw [cliffordExteriorDegree_eq_span Q b, cliffordExteriorDegree_eq_span Q b]
  apply (complexCliffordOrderedBasis Q b).linearIndependent.disjoint_span_image
  exact Set.disjoint_left.mpr (fun _ hs ht ↦ h (hs.symm.trans ht))

/-- The degree images are invariant under every quadratic isometry. -/
theorem cliffordMap_mem_exteriorDegree
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) (f : Q →qᵢ Q) (m : ℕ)
    {x : Cl} (hx : x ∈ D[m]) : CliffordAlgebra.map f x ∈ D[m] := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨exteriorPower.map m f.toLinearMap y, ?_⟩
  exact LinearMap.congr_fun (exteriorPowerToClifford_intertwines Q b horth m f) y

local notation "Wvol" => (LinearMap.mulRight ℂ ω : Module.End ℂ Cl)

private theorem rightVolume_involutive
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) (hnorm : ∀ i, Q (b i) = -1) :
    Function.Involutive Wvol := fun x ↦ by
  change x * ω * ω = x
  rw [mul_assoc, normalizedCoordinateCliffordVolume_sq Q b horth hnorm, mul_one]

/-- Right multiplication by the normalized volume maps every exterior
degree into the complementary degree. -/
theorem cliffordExteriorDegree_mul_volume
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) (hnorm : ∀ i, Q (b i) = -1)
    (m : ℕ) {x : Cl} (hx : x ∈ D[m]) : Wvol x ∈ D[n - m] := by
  rw [cliffordExteriorDegree_eq_span Q b] at hx ⊢
  refine Submodule.span_induction (p := fun z _ ↦ Wvol z ∈ _) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨s, hs, rfl⟩
    change complexCliffordOrderedBasis Q b s * ω ∈ _
    rw [cliffordBasis_mul_normalizedVolume Q b horth hnorm]
    apply Submodule.smul_mem
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨sᶜ, by rw [Set.mem_setOf_eq, Finset.card_compl, hs], rfl⟩
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro y z _ _ hy hz
    rw [map_add]
    exact Submodule.add_mem _ hy hz
  · intro c y _ hy
    rw [map_smul]
    exact Submodule.smul_mem _ _ hy

/-- If the rank is even, the volume commutation sign is constant on
each exterior degree. -/
theorem volume_mul_cliffordExteriorDegree_evenRank
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) (heven : Even n)
    (m : ℕ) {x : Cl} (hx : x ∈ D[m]) :
    ω * x = (-1 : ℂ) ^ m • (x * ω) := by
  rw [cliffordExteriorDegree_eq_span Q b] at hx
  refine Submodule.span_induction (p := fun z _ ↦ ω * z = (-1 : ℂ) ^ m • (z * ω))
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨s, hs, rfl⟩
    exact (normalizedVolume_mul_cliffordBasis_evenRank Q b horth heven s).trans
      (by rw [show s.card = m from hs])
  · rw [mul_zero, zero_mul, smul_zero]
  · intro y z _ _ hy hz
    rw [mul_add, add_mul, hy, hz, smul_add]
  · intro c y _ hy
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hy, smul_comm]

private theorem signs_degrees_evenRank {m : ℕ} (hm : m ≤ n) (heven : Even n) :
    (-1 : ℂ) ^ (n - m) = (-1 : ℂ) ^ m := by
  have ha : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by rw [← mul_pow]; norm_num
  have hb : (-1 : ℂ) ^ m * (-1 : ℂ) ^ (n - m) = 1 := by
    rw [← pow_add, Nat.add_sub_of_le hm, heven.neg_one_pow]
  exact (mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (hb.trans ha.symm))

private theorem volume_mul_pair_evenRank
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) (heven : Even n)
    (m : ℕ) (hm : m ≤ n) {x : Cl} (hx : x ∈ D[m] ⊔ D[n - m]) :
    ω * x = (-1 : ℂ) ^ m • (x * ω) := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  rw [mul_add, add_mul, volume_mul_cliffordExteriorDegree_evenRank Q b horth heven m hy,
    volume_mul_cliffordExteriorDegree_evenRank Q b horth heven (n - m) hz,
    signs_degrees_evenRank hm heven, smul_add]

/-- In a complementary pair in even rank, the joint volume condition
reduces to the right condition when the prescribed two signs have
the parity of the degree. -/
theorem volumeHomExteriorPair_eq_rightEigenspace
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) (heven : Even n)
    (m : ℕ) (hm : m ≤ n) (ε γ : ℂ) (hpar : (-1 : ℂ) ^ m * ε = γ) :
    ((D[m] ⊔ D[n - m]) ⊓ volumeHomSubmodule ω ε γ) =
      ((D[m] ⊔ D[n - m]) ⊓ Module.End.eigenspace Wvol ε) := by
  ext x
  rw [Submodule.mem_inf, Submodule.mem_inf, mem_volumeHomSubmodule, Module.End.mem_eigenspace_iff]
  change (_ ∧ x * ω = ε • x ∧ ω * x = γ • x) ↔ (_ ∧ x * ω = ε • x)
  refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, ?_⟩⟩
  rw [volume_mul_pair_evenRank Q b horth heven m hm h.1, h.2, smul_smul, hpar]

/-- A complementary pair in even rank contributes zero to the joint
volume eigenspace if it has the other parity. -/
theorem volumeHomExteriorPair_eq_bot_of_wrongParity
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) (heven : Even n)
    (m : ℕ) (hm : m ≤ n) (ε γ : ℂ) (hpar : (-1 : ℂ) ^ m * ε ≠ γ) :
    ((D[m] ⊔ D[n - m]) ⊓ volumeHomSubmodule ω ε γ) = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨hp, hright, hleft⟩ := by
    simpa only [Submodule.mem_inf, mem_volumeHomSubmodule] using hx
  have h : ((-1 : ℂ) ^ m * ε) • x = γ • x := by
    rw [← hleft, volume_mul_pair_evenRank Q b horth heven m hm hp, hright, smul_smul]
  have hz : (((-1 : ℂ) ^ m * ε) - γ) • x = 0 := by rw [sub_smul, h, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hpar)

/-- In the admissible parity and below the middle degree, the joint
volume eigenspace on a complementary pair is isomorphic to the
smaller exterior power by the graph map. -/
def volumeHomExteriorPairEquiv
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) (hnorm : ∀ i, Q (b i) = -1)
    (heven : Even n) (m : ℕ) (hm : m < n - m)
    (ε γ : ℂ) (hε : ε * ε = 1) (hpar : (-1 : ℂ) ^ m * ε = γ) :
    (⋀[ℂ]^m V) ≃ₗ[ℂ] ↥((D[m] ⊔ D[n - m]) ⊓ volumeHomSubmodule ω ε γ) := by
  have hle : m ≤ n := by omega
  have hback : ∀ x ∈ D[n - m], Wvol x ∈ D[m] := by
    intro x hx
    have h := cliffordExteriorDegree_mul_volume Q b horth hnorm (n - m) hx
    rwa [show n - (n - m) = m by omega] at h
  let e := involutiveGraphEquiv Wvol (D[m]) (D[n - m])
    (rightVolume_involutive Q b horth hnorm)
    (fun _ h ↦ cliffordExteriorDegree_mul_volume Q b horth hnorm m h) hback
    (cliffordExteriorDegree_disjoint Q b hm.ne) ε hε
  exact (exteriorPowerEquivCliffordDegree Q m).trans (e.trans (LinearEquiv.ofEq _ _
    (volumeHomExteriorPair_eq_rightEigenspace Q b horth heven m hle ε γ hpar).symm))

/-- The eigenspace identification is the exterior image plus its
multiple by the volume on the right. -/
theorem volumeHomExteriorPairEquiv_apply
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) (hnorm : ∀ i, Q (b i) = -1)
    (heven : Even n) (m : ℕ) (hm : m < n - m)
    (ε γ : ℂ) (hε : ε * ε = 1) (hpar : (-1 : ℂ) ^ m * ε = γ) (x : ⋀[ℂ]^m V) :
    (volumeHomExteriorPairEquiv Q b horth hnorm heven m hm ε γ hε hpar x).val =
      exteriorPowerToClifford Q m x + ε • (exteriorPowerToClifford Q m x * ω) := by
  simp only [volumeHomExteriorPairEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    involutiveGraphEquiv_apply, exteriorPowerEquivCliffordDegree_apply]
  rfl

/-- In every rank, the involution defining even Clifford degree acts
on the image of an exterior power by its degree parity. -/
theorem cliffordExteriorDegree_involute
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j))
    (m : ℕ) {x : Cl} (hx : x ∈ D[m]) :
    CliffordAlgebra.involute x = (-1 : ℂ) ^ m • x := by
  rw [cliffordExteriorDegree_eq_span Q b] at hx
  refine Submodule.span_induction (p := fun z _ ↦ CliffordAlgebra.involute z = (-1 : ℂ) ^ m • z)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨s, hs, rfl⟩
    rw [complexCliffordOrderedBasis_involute Q b horth, show s.card = m from hs]
  · rw [map_zero, smul_zero]
  · intro y z _ _ hy hz
    rw [map_add, hy, hz, smul_add]
  · intro c y _ hy
    rw [map_smul, hy, smul_comm]

/-- The even part of two degrees of opposite parity is the even
one. This statement does not require a choice of coordinates on
the odd degree. -/
theorem cliffordExteriorPair_inf_even_eq_evenDegree
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j))
    (m l : ℕ) (hm : Even m) (hl : Odd l) :
    ((D[m] ⊔ D[l]) ⊓ (CliffordAlgebra.even Q).toSubmodule) = D[m] := by
  apply le_antisymm
  · intro x hx
    obtain ⟨hy, he⟩ := (Submodule.mem_inf.mp hx)
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hy
    have h := CliffordAlgebra.involute_eq_of_mem_even he
    rw [map_add, cliffordExteriorDegree_involute Q b horth m hu,
      cliffordExteriorDegree_involute Q b horth l hv, hm.neg_one_pow, hl.neg_one_pow,
      one_smul, neg_one_smul] at h
    have hv' : -v = v := add_left_cancel h
    have hz : (2 : ℂ) • v = 0 := by
      rw [two_smul]
      exact (congrArg (fun t ↦ v + t) hv'.symm).trans (by simp)
    have hv₀ := (smul_eq_zero.mp hz).resolve_left (by norm_num)
    simpa only [hv₀, add_zero] using hu
  · intro x hx
    apply Submodule.mem_inf.mpr
    refine ⟨(le_sup_left : D[m] ≤ D[m] ⊔ D[l]) hx, ?_⟩
    apply (cliffordInvolute_eq_self_iff_mem_even Q x).mp
    rw [cliffordExteriorDegree_involute Q b horth m hx, hm.neg_one_pow, one_smul]

/-- In odd rank the smaller degree in a complementary pair identifies
with the even Clifford part of the pair. For odd smaller degree the
identification is right multiplication by normalized volume. -/
def oddRankExteriorPairEvenEquiv
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) (hnorm : ∀ i, Q (b i) = -1)
    (hodd : Odd n) (m : ℕ) (hm : m < n - m) :
    (⋀[ℂ]^m V) ≃ₗ[ℂ] ↥((D[m] ⊔ D[n - m]) ⊓ (CliffordAlgebra.even Q).toSubmodule) := by
  classical
  by_cases he : Even m
  · have h₁ : Odd (n - m) := by
      obtain ⟨a, ha⟩ := hodd
      obtain ⟨c, hc⟩ := he
      exact ⟨a - c, by omega⟩
    exact (exteriorPowerEquivCliffordDegree Q m).trans (LinearEquiv.ofEq _ _
      (cliffordExteriorPair_inf_even_eq_evenDegree Q b horth m (n - m) he h₁).symm)
  · have ho : Odd m := (Nat.even_or_odd m).resolve_left he
    have h₁ : Even (n - m) := by
      obtain ⟨a, ha⟩ := hodd
      obtain ⟨c, hc⟩ := ho
      exact ⟨a - c, by omega⟩

    let e : ↥(D[m]) ≃ₗ[ℂ] ↥(D[n - m]) := by
      refine involutiveSubmoduleEquiv Wvol (D[m]) (D[n - m])
        (rightVolume_involutive Q b horth hnorm)
        (fun _ h ↦ cliffordExteriorDegree_mul_volume Q b horth hnorm m h) ?_
      intro x hx
      have h := cliffordExteriorDegree_mul_volume Q b horth hnorm (n - m) hx
      rwa [show n - (n - m) = m by omega] at h
    have hE : (D[m] ⊔ D[n - m]) ⊓ (CliffordAlgebra.even Q).toSubmodule = D[n - m] := by
      rw [sup_comm, cliffordExteriorPair_inf_even_eq_evenDegree Q b horth (n - m) m h₁ ho]
    exact (exteriorPowerEquivCliffordDegree Q m).trans (e.trans (LinearEquiv.ofEq _ _ hE.symm))

/-- The odd-dimensional comparison is the exterior image in even degree,
and the exterior image multiplied by volume in odd degree. -/
theorem oddRankExteriorPairEvenEquiv_apply
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) (hnorm : ∀ i, Q (b i) = -1)
    (hodd : Odd n) (m : ℕ) (hm : m < n - m) (x : ⋀[ℂ]^m V) :
    (oddRankExteriorPairEvenEquiv Q b horth hnorm hodd m hm x).val =
      if Even m then exteriorPowerToClifford Q m x
      else exteriorPowerToClifford Q m x * ω := by
  classical
  by_cases he : Even m
  · simp only [oddRankExteriorPairEvenEquiv, dif_pos he, if_pos he,
      LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
      exteriorPowerEquivCliffordDegree_apply]
  · simp only [oddRankExteriorPairEvenEquiv, dif_neg he, if_neg he,
      LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply]
    rfl

section Middle

variable (Q₀ : QuadraticForm ℂ (I → ℂ))

local notation "b₀" => Pi.basisFun ℂ I
local notation "ω₀" => normalizedCoordinateCliffordVolume Q₀ b₀
local notation "Mdeg[" m "]" => cliffordExteriorDegree Q₀ m
local notation "fdeg[" m "]" => exteriorPowerToClifford Q₀ m
local notation "hphase[" m "]" =>
  (Complex.I ^ cliffordMonomialSquareExponent (Fintype.card I) *
    (-1 : ℂ) ^ cliffordMonomialSquareExponent m)

/-- The Clifford image in middle degree satisfies the two volume eigenvalue
conditions exactly on the indicated Hodge eigenspace. -/
theorem mem_middle_volumeHom_iff
    (horth : ∀ i j, i ≠ j → Q₀.IsOrtho (b₀ i) (b₀ j)) (hnorm : ∀ i, Q₀ (b₀ i) = -1)
    (m : ℕ) (hm : m + m = Fintype.card I) (ε γ : ℂ) (hpar : (-1 : ℂ) ^ m * ε = γ)
    (x : ⋀[ℂ]^m (I → ℂ)) :
    fdeg[m] x ∈ Mdeg[m] ⊓ volumeHomSubmodule ω₀ ε γ ↔
      x ∈ Module.End.eigenspace (orthogonalHodgeOperator (ι := I) m) (ε / hphase[m]) := by
  let a : ℂ := hphase[m]
  have ha : a ≠ 0 := mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  have hc : a * (ε / a) = ε := by field_simp
  have he : Even (Fintype.card I) := ⟨m, hm.symm⟩
  have hh := volumeHomExteriorPair_eq_rightEigenspace Q₀ b₀ horth he m (by omega) ε γ hpar
  rw [show Fintype.card I - m = m by omega, sup_idem] at hh
  rw [hh, Submodule.mem_inf, Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff]
  change (_ ∧ fdeg[m] x * ω₀ = ε • fdeg[m] x) ↔
    orthogonalHodgeOperator m x = (ε / a) • x
  rw [exteriorPowerToClifford_mul_volume_middle Q₀ horth hnorm m hm]
  change (_ ∧ a • fdeg[m] (orthogonalHodgeOperator m x) = ε • fdeg[m] x) ↔ _
  constructor
  · intro h
    apply (exteriorPowerEquivCliffordDegree Q₀ m).injective
    apply Subtype.ext
    simp only [exteriorPowerEquivCliffordDegree_apply, map_smul]
    have hz : a • (fdeg[m] (orthogonalHodgeOperator m x) - (ε / a) • fdeg[m] x) = 0 := by
      rw [smul_sub, h.2, smul_smul, hc, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left ha)
  · intro h
    refine ⟨⟨x, rfl⟩, ?_⟩
    rw [h, map_smul, smul_smul, hc]

/-- The admissible joint Clifford volume eigenspace in middle degree
is the Hodge eigenspace with its eigenvalue divided by the common
phase in the Clifford–Hodge comparison. -/
def middleVolumeHomHodgeEquiv
    (horth : ∀ i j, i ≠ j → Q₀.IsOrtho (b₀ i) (b₀ j)) (hnorm : ∀ i, Q₀ (b₀ i) = -1)
    (m : ℕ) (hm : m + m = Fintype.card I) (ε γ : ℂ) (hpar : (-1 : ℂ) ^ m * ε = γ) :
    ↥(Module.End.eigenspace (orthogonalHodgeOperator (ι := I) m) (ε / hphase[m])) ≃ₗ[ℂ]
      ↥(Mdeg[m] ⊓ volumeHomSubmodule ω₀ ε γ) := by
  let U := Module.End.eigenspace (orthogonalHodgeOperator (ι := I) m) (ε / hphase[m])
  let L := ((fdeg[m]).comp U.subtype).codRestrict _
    (fun x ↦ (mem_middle_volumeHom_iff Q₀ horth hnorm m hm ε γ hpar x.val).mpr x.property)
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · intro x y hxy
    apply Subtype.ext
    apply (exteriorPowerEquivCliffordDegree Q₀ m).injective
    apply Subtype.ext
    exact congrArg (fun z : ↥(Mdeg[m] ⊓ volumeHomSubmodule ω₀ ε γ) ↦ z.val) hxy
  · intro y
    have hD : y.val ∈ Mdeg[m] := (Submodule.mem_inf.mp y.property).1
    obtain ⟨x, hx⟩ := hD
    have hmem : fdeg[m] x ∈ Mdeg[m] ⊓ volumeHomSubmodule ω₀ ε γ := hx.symm ▸ y.property
    exact ⟨⟨x, (mem_middle_volumeHom_iff Q₀ horth hnorm m hm ε γ hpar x).mp hmem⟩,
      Subtype.ext hx⟩

theorem middleVolumeHomHodgeEquiv_apply
    (horth : ∀ i j, i ≠ j → Q₀.IsOrtho (b₀ i) (b₀ j)) (hnorm : ∀ i, Q₀ (b₀ i) = -1)
    (m : ℕ) (hm : m + m = Fintype.card I) (ε γ : ℂ) (hpar : (-1 : ℂ) ^ m * ε = γ)
    (x : Module.End.eigenspace (orthogonalHodgeOperator (ι := I) m) (ε / hphase[m])) :
    (middleVolumeHomHodgeEquiv Q₀ horth hnorm m hm ε γ hpar x).val = fdeg[m] x.val := rfl

end Middle

section AllPairs

local notation "PairIndex" => Fin (Fintype.card I / 2 + 1)

/-- The complementary pair containing a coordinate exterior monomial
is indexed by the smaller of its degree and the complementary degree. -/
def cliffordDegreePairIndex (s : Finset I) : PairIndex :=
  ⟨min s.card (Fintype.card I - s.card), by
    have h := Finset.card_le_univ s
    omega⟩

private theorem cliffordDegreePairIndex_eq_iff (s : Finset I) (m : PairIndex) :
    cliffordDegreePairIndex s = m ↔ s.card = m.val ∨ s.card = Fintype.card I - m.val := by
  rw [Fin.ext_iff]
  change min s.card (Fintype.card I - s.card) = m.val ↔ _
  have hc := Finset.card_le_univ s
  have hm := m.isLt
  omega

/-- The subspace consisting of a pair of complementary Clifford exterior
degrees. The middle degree occurs once. -/
def cliffordExteriorPair (m : PairIndex) : Submodule ℂ Cl :=
  cliffordExteriorDegree Q m.val ⊔ cliffordExteriorDegree Q (Fintype.card I - m.val)

private theorem cliffordExteriorPair_eq_span (m : PairIndex) :
    cliffordExteriorPair Q m =
      Submodule.span ℂ (complexCliffordOrderedBasis Q b '' {s | cliffordDegreePairIndex s = m}) := by
  rw [cliffordExteriorPair, cliffordExteriorDegree_eq_span Q b, cliffordExteriorDegree_eq_span Q b,
    ← Submodule.span_union, ← Set.image_union]
  congr 2
  ext s
  exact (cliffordDegreePairIndex_eq_iff s m).symm

include b in
/-- The complementary exterior pairs, with a single middle degree
in even rank, give an internal direct sum decomposition of the
entire Clifford algebra. -/
theorem cliffordExteriorPairs_isInternal :
    DirectSum.IsInternal (cliffordExteriorPair Q (I := I)) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · rw [iSupIndep_def]
    intro m
    rw [cliffordExteriorPair_eq_span Q b]
    have hd : Disjoint {s : Finset I | cliffordDegreePairIndex s = m}
        {s | cliffordDegreePairIndex s ≠ m} :=
      Set.disjoint_left.mpr (fun _ h₁ h₂ ↦ h₂ h₁)
    apply ((complexCliffordOrderedBasis Q b).linearIndependent.disjoint_span_image hd).mono_right
    refine iSup₂_le (fun j hj ↦ ?_)
    rw [cliffordExteriorPair_eq_span Q b]
    apply Submodule.span_mono
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨s, fun h ↦ hj (hs.symm.trans h), rfl⟩
  · apply top_unique
    rw [← (complexCliffordOrderedBasis Q b).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    let m := cliffordDegreePairIndex s
    apply (le_iSup (cliffordExteriorPair Q (I := I)) m)
    rw [cliffordExteriorPair_eq_span Q b]
    exact Submodule.subset_span ⟨s, rfl, rfl⟩

private theorem rightVolume_preserves_pair
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) (hnorm : ∀ i, Q (b i) = -1)
    (m : PairIndex) (x : Cl) (hx : x ∈ cliffordExteriorPair Q m) :
    Wvol x ∈ cliffordExteriorPair Q m := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  have hm := m.isLt
  have hu' := cliffordExteriorDegree_mul_volume Q b horth hnorm m.val hu
  have hv' := cliffordExteriorDegree_mul_volume Q b horth hnorm (Fintype.card I - m.val) hv
  rw [show Fintype.card I - (Fintype.card I - m.val) = m.val by omega] at hv'
  rw [map_add]
  exact (cliffordExteriorPair Q m).add_mem ((le_sup_right : D[n - m.val] ≤ cliffordExteriorPair Q m) hu')
    ((le_sup_left : D[m.val] ≤ cliffordExteriorPair Q m) hv')

private theorem leftVolume_preserves_pair
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) (hnorm : ∀ i, Q (b i) = -1)
    (heven : Even (Fintype.card I))
    (m : PairIndex) (x : Cl) (hx : x ∈ cliffordExteriorPair Q m) :
    LinearMap.mulLeft ℂ ω x ∈ cliffordExteriorPair Q m := by
  have hm := m.isLt
  change ω * x ∈ cliffordExteriorPair Q m
  rw [volume_mul_pair_evenRank Q b horth heven m.val (by omega) hx]
  exact (cliffordExteriorPair Q m).smul_mem _
    (rightVolume_preserves_pair Q b horth hnorm m x hx)

/-- In even rank the joint Clifford volume space is the direct sum
of its intersections with the complementary exterior pairs. -/
def evenRankVolumeHomDirectSumEquiv
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) (hnorm : ∀ i, Q (b i) = -1)
    (heven : Even (Fintype.card I)) (ε γ : ℂ) :
    (⨁ m : PairIndex, ↥(cliffordExteriorPair Q m ⊓ volumeHomSubmodule ω ε γ)) ≃ₗ[ℂ]
      ↥(volumeHomSubmodule ω ε γ) := by
  let A : PairIndex → Submodule ℂ Cl := cliffordExteriorPair Q
  have hA : DirectSum.IsInternal A := cliffordExteriorPairs_isInternal Q b
  have hi := hA.submodule_iSupIndep
  have hcomm : Commute Wvol (LinearMap.mulLeft ℂ ω : Module.End ℂ Cl) := by
    apply LinearMap.ext
    intro x
    change ω * x * ω = ω * (x * ω)
    exact mul_assoc _ _ _
  refine independentSubmoduleSumEquiv _ (hi.mono (fun _ ↦ inf_le_left)) ?_
  unfold volumeHomSubmodule
  rw [iSup_inf_jointEigenspace_of_independent A hi Wvol (LinearMap.mulLeft ℂ ω) hcomm ε γ
    (rightVolume_preserves_pair Q b horth hnorm)
    (leftVolume_preserves_pair Q b horth hnorm heven), hA.submodule_iSup_eq_top, top_inf_eq]

private theorem involute_preserves_pair
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j))
    (m : PairIndex) (x : Cl) (hx : x ∈ cliffordExteriorPair Q m) :
    CliffordAlgebra.involute x ∈ cliffordExteriorPair Q m := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add, cliffordExteriorDegree_involute Q b horth m.val hu,
    cliffordExteriorDegree_involute Q b horth (Fintype.card I - m.val) hv]
  exact (cliffordExteriorPair Q m).add_mem
    ((le_sup_left : D[m.val] ≤ cliffordExteriorPair Q m) ((D[m.val]).smul_mem _ hu))
    ((le_sup_right : D[n - m.val] ≤ cliffordExteriorPair Q m)
      ((D[n - m.val]).smul_mem _ hv))

/-- The even Clifford algebra decomposes as the direct sum of the even
parts of all complementary pairs. In odd rank each pair has exactly
one even degree. -/
def evenCliffordExteriorPairDirectSumEquiv
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) :
    (⨁ m : PairIndex, ↥(cliffordExteriorPair Q m ⊓ (CliffordAlgebra.even Q).toSubmodule)) ≃ₗ[ℂ]
      ↥(CliffordAlgebra.even Q).toSubmodule := by
  let A : PairIndex → Submodule ℂ Cl := cliffordExteriorPair Q
  have hA : DirectSum.IsInternal A := cliffordExteriorPairs_isInternal Q b
  have hi := hA.submodule_iSupIndep
  let W : Module.End ℂ Cl := (CliffordAlgebra.involute (Q := Q)).toLinearMap
  have he : Module.End.eigenspace W 1 = (CliffordAlgebra.even Q).toSubmodule := by
    ext x
    rw [Module.End.mem_eigenspace_iff, one_smul]
    exact cliffordInvolute_eq_self_iff_mem_even Q x
  refine independentSubmoduleSumEquiv _ (hi.mono (fun _ ↦ inf_le_left)) ?_
  rw [← he, iSup_inf_eigenspace_of_independent A hi W 1
    (involute_preserves_pair Q b horth), hA.submodule_iSup_eq_top, top_inf_eq]

end AllPairs

end Langlands.RealCoveringGroups
