import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Constructions
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCoveringSubgroups
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringCentralizer

/-! # The kernel of multiplication of the connected Levi factors -/

noncomputable section

namespace Langlands.RealCoveringGroups

/-- The kernel of the connected Levi multiplication lies in the product
compact Cartan. Its split central coordinate is trivial by torsion freeness.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem ker_le_pi_of_finite_central_ker
    {ι G : Type*} [Group G] {H : ι → Type*} [∀ i, Group (H i)]
    (q : (∀ i, H i) →* G) [Finite q.ker]
    (hZ : q.ker ≤ Subgroup.center (∀ i, H i)) (c : ι) [IsMulTorsionFree (H c)]
    (M : ∀ i, Subgroup (H i)) (hM : ∀ i ≠ c, Subgroup.center (H i) ≤ M i) :
    q.ker ≤ Subgroup.pi Set.univ M := by
  classical
  intro x hx
  apply (Subgroup.mem_pi Set.univ).mpr
  intro i _
  by_cases hi : i = c
  · subst i
    have hfin : IsOfFinOrder x :=
      q.ker.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨x, hx⟩ : q.ker))
    rw [(hfin.apply c).eq_one']
    exact (M c).one_mem
  · have hz := hZ hx
    rw [Subgroup.center_pi] at hz
    exact hM i hi (hz i (Set.mem_univ i))


private theorem compact_comap_eq_of_positive_factorization
    {G G' : Type*} [Group G] [TopologicalSpace G]
    [Group G'] [TopologicalSpace G']
    (q : G' →* G) (hq : Continuous q) (B K : Subgroup G) (U K' : Subgroup G')
    [ConnectedSpace U] [DiscreteTopology ↥(B ⊓ K)]
    (m : B →* ↥(B ⊓ K)) (hm : Continuous m)
    (hret : ∀ z : ↥(B ⊓ K), m (Subgroup.inclusion inf_le_left z) = z)
    (hUK : ∀ x : G', ∃ u : U, ∃ k : K', (u : G') * (k : G') = x)
    (hU : U ≤ B.comap q) (hK : K' ≤ K.comap q) (hker : q.ker ≤ K') :
    K.comap q = K' := by
  let u : U →* B := (q.comp U.subtype).codRestrict B (fun s ↦ hU s.property)
  have hu : Continuous u := (hq.comp continuous_subtype_val).subtype_mk _
  have hmu (s : U) : m (u s) = 1 := by
    simpa only [Function.comp_apply, map_one] using
      TotallyDisconnectedSpace.eq_of_continuous (m ∘ u) (hm.comp hu) s (1 : U)
  refine le_antisymm ?_ hK
  intro x hx
  obtain ⟨s, k, rfl⟩ := hUK x
  have hx' : q ((s : G') * (k : G')) ∈ K := hx
  have hqk : q k ∈ K := hK k.property
  have hqs : q s ∈ K := by
    simpa only [map_mul, mul_inv_cancel_right] using K.mul_mem hx' (K.inv_mem hqk)
  let z : ↥(B ⊓ K) := ⟨q s, (u s).property, hqs⟩
  have hz : Subgroup.inclusion inf_le_left z = u s := rfl
  have hz₁ : z = 1 := by rw [← hret z, hz, hmu]
  have hsq : (s : G') ∈ q.ker := MonoidHom.mem_ker.mpr (congrArg Subtype.val hz₁)
  exact K'.mul_mem (hker hsq) k.property

private theorem inducing_comap_eq_of_positive_factorization
    {G H : Type*} [Group G] [Group H]
    (p : H →* G) (B K : Subgroup G) (D C S : Subgroup H)
    (hSC : ∀ x : H, ∃ s : S, ∃ k : C, (s : H) * (k : H) = x)
    (hSB : S ≤ B.comap p) (hSD : S ≤ D) (hC : K.comap p = C)
    (hI : (B ⊓ K).comap p = D ⊓ C) : B.comap p = D := by
  ext x
  obtain ⟨s, k, rfl⟩ := hSC x
  change p ((s : H) * (k : H)) ∈ B ↔ (s : H) * (k : H) ∈ D
  rw [map_mul, B.mul_mem_cancel_left (hSB s.property), D.mul_mem_cancel_left (hSD s.property)]
  have hk : (k : H) ∈ K.comap p := hC.symm ▸ k.property
  have h : p k ∈ B ↔ (k : H) ∈ (B ⊓ K).comap p :=
    ⟨fun hb ↦ ⟨hb, hk⟩, fun hb ↦ hb.1⟩
  rw [h, hI]
  exact ⟨fun hm ↦ hm.1, fun hd ↦ ⟨hd, k.property⟩⟩

/-- A factor map identifies the original inducing and compact subgroups
with the inverse images of the ambient subgroups. The positive inducing
factor maps into the kernel of the ambient finite Cartan retraction.
Finiteness of the kernel of the factor map then detects centralization
of the connected split Cartan on that factor.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem comap_inducing_and_compact_eq_on_factor
    {G G' : Type*} [Group G] [TopologicalSpace G]
    [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [T2Space G']
    (q : G' →* G) (hq : Continuous q) [Finite q.ker]
    (B K : Subgroup G) (B' K' S' A' : Subgroup G') [ConnectedSpace S']
    [ConnectedSpace A'] [DiscreteTopology ↥(B ⊓ K)]
    (m : B →* ↥(B ⊓ K)) (hm : Continuous m)
    (hret : ∀ z : ↥(B ⊓ K), m (Subgroup.inclusion inf_le_left z) = z)
    (hSK : ∀ x : G', ∃ s : S', ∃ k : K', (s : G') * (k : G') = x)
    (hSB : S' ≤ B') (hB : B' ≤ B.comap q) (hK : K' ≤ K.comap q)
    (hker : q.ker ≤ K')
    (hM : B ⊓ K ≤ Subgroup.centralizer (q '' (A' : Set G')))
    (hM' : B' ⊓ K' = Subgroup.centralizer (A' : Set G') ⊓ K') :
    B.comap q = B' ∧ K.comap q = K' := by
  have hK' := compact_comap_eq_of_positive_factorization q hq B K S' K' m hm hret
    hSK (hSB.trans hB) hK hker
  have hMC : (B ⊓ K).comap q ≤ B' ⊓ K' := by
    rw [hM', ← hK', ← centralizer_comap_image_eq_of_finite_ker q A', ← Subgroup.comap_inf]
    exact Subgroup.comap_mono (le_inf hM inf_le_right)
  have hI : (B ⊓ K).comap q = B' ⊓ K' := le_antisymm hMC
    (by rw [Subgroup.comap_inf]; exact inf_le_inf hB hK)
  exact ⟨inducing_comap_eq_of_positive_factorization q B K B' K' S' hSK (hSB.trans hB)
    hSB hK' hI, hK'⟩

private theorem connectedSpace_piSubgroup
    {ι : Type*} {H : ι → Type*} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    (A : ∀ i, Subgroup (H i)) [∀ i, ConnectedSpace (A i)] :
    ConnectedSpace (Subgroup.pi Set.univ A) := by
  exact isConnected_iff_connectedSpace.mp
    (isConnected_univ_pi.mpr fun i ↦ isConnected_iff_connectedSpace.mpr
      (inferInstance : ConnectedSpace (A i)))

private theorem centralizer_piSubgroup
    {ι : Type*} {H : ι → Type*} [∀ i, Group (H i)] (A : ∀ i, Subgroup (H i)) :
    Subgroup.centralizer (Subgroup.pi Set.univ A : Set (∀ i, H i)) =
      Subgroup.pi Set.univ (fun i ↦ Subgroup.centralizer (A i : Set (H i))) := by
  classical
  ext x
  simp only [Subgroup.mem_pi, Set.mem_univ, forall_const, Subgroup.mem_centralizer_iff]
  constructor
  · intro hx i a ha
    have h := congrFun (hx (Pi.mulSingle i a)
      (Subgroup.mulSingle_mem_pi i a |>.mpr (fun _ ↦ ha))) i
    simpa only [Pi.mul_apply, Pi.mulSingle_eq_same] using h
  · intro hx a ha
    funext i
    exact hx i (a i) (ha i (Set.mem_univ i))

/-- Multiplication maps a product of subgroups onto the subgroup
generated by their individual images.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem map_pi_noncommPiCoprod_eq_iSup
    {ι G : Type*} [Fintype ι] [Group G] {H : ι → Type*} [∀ i, Group (H i)]
    (f : ∀ i, H i →* G) (hc : Pairwise fun i j ↦ ∀ x y, Commute (f i x) (f j y))
    (D : ∀ i, Subgroup (H i)) :
    (Subgroup.pi Set.univ D).map (MonoidHom.noncommPiCoprod f hc) =
      ⨆ i, (D i).map (f i) := by
  classical
  refine le_antisymm ?_ (iSup_le fun i ↦ ?_)
  · rintro _ ⟨x, hx, rfl⟩
    change Finset.noncommProd Finset.univ (fun i ↦ f i (x i))
      (fun i _ j _ hij ↦ hc hij _ _) ∈ ⨆ i, (D i).map (f i)
    exact (⨆ i, (D i).map (f i)).noncommProd_mem _ (fun i _ ↦
      le_iSup (fun j ↦ (D j).map (f j)) i ⟨x i, hx i (Set.mem_univ i), rfl⟩)
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨Pi.mulSingle i x, (Subgroup.mulSingle_mem_pi i x).mpr (fun _ ↦ hx),
      MonoidHom.noncommPiCoprod_mulSingle _ _ _⟩

/-- The image of a finite product of subgroups is the join of the images
under the restrictions to the individual factors. -/
theorem map_pi_eq_iSup_map_mulSingle
    {ι G : Type*} [Fintype ι] [DecidableEq ι] [Group G]
    {H : ι → Type*} [∀ i, Group (H i)]
    (p : (∀ i, H i) →* G) (D : ∀ i, Subgroup (H i)) :
    (Subgroup.pi Set.univ D).map p =
      ⨆ i, (D i).map (p.comp (MonoidHom.mulSingle H i)) := by
  let c := MonoidHom.noncommPiCoprodEquiv.symm p
  exact (congrArg ((Subgroup.pi Set.univ D).map) (MonoidHom.noncommPiCoprodEquiv.apply_symm_apply p)).symm.trans
    (map_pi_noncommPiCoprod_eq_iSup c.1 c.2 D)

private theorem piSubgroup_inf {ι : Type*} {H : ι → Type*} [∀ i, Group (H i)]
    (D C : ∀ i, Subgroup (H i)) :
    Subgroup.pi Set.univ (fun i ↦ D i ⊓ C i) = Subgroup.pi Set.univ D ⊓ Subgroup.pi Set.univ C := by
  exact SetLike.coe_injective Set.pi_inter_distrib

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The positive–compact factorization and the Cartan centralizer identities
determine both subgroup preimages for the finite Levi product.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem comap_inducing_and_compact_eq_of_positive_factor_product
    {ι G : Type*} [Fintype ι] [DecidableEq ι] [Group G] [TopologicalSpace G]
    {H : ι → Type*} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)]
    (p : (∀ i, H i) →* G) (hp : Continuous p) [Finite p.ker]
    (B K : Subgroup G) [DiscreteTopology ↥(B ⊓ K)]
    (m : B →* ↥(B ⊓ K)) (hm : Continuous m)
    (hret : ∀ z : ↥(B ⊓ K), m (Subgroup.inclusion inf_le_left z) = z)
    (D C U A : ∀ i, Subgroup (H i)) [∀ i, ConnectedSpace (U i)] [∀ i, ConnectedSpace (A i)]
    (hUC : ∀ i (x : H i), ∃ u : U i, ∃ k : C i, (u : H i) * (k : H i) = x)
    (hUD : ∀ i, U i ≤ D i)
    (hU : ∀ i (x : U i), p (Pi.mulSingle i (x : H i)) ∈ B)
    (hC : ∀ i (x : C i), p (Pi.mulSingle i (x : H i)) ∈ K)
    (c : ι) [IsMulTorsionFree (H c)]
    (hcent : ∀ i ≠ c, Subgroup.center (H i) ≤ C i)
    (hcentral : p.ker ≤ Subgroup.center (∀ i, H i))
    (hfactor : ∀ i, D i ⊓ C i = Subgroup.centralizer (A i : Set (H i)) ⊓ C i)
    (hM : B ⊓ K = Subgroup.centralizer (p '' (Subgroup.pi Set.univ A : Set (∀ i, H i))) ⊓ K) :
    B.comap p = Subgroup.pi Set.univ D ∧ K.comap p = Subgroup.pi Set.univ C := by
  let : ConnectedSpace (Subgroup.pi Set.univ U) := connectedSpace_piSubgroup U
  let : ConnectedSpace (Subgroup.pi Set.univ A) := connectedSpace_piSubgroup A
  have hprod (P : Subgroup G) (S : ∀ i, Subgroup (H i))
      (hS : ∀ i (x : S i), p (Pi.mulSingle i (x : H i)) ∈ P) :
      Subgroup.pi Set.univ S ≤ P.comap p := by
    apply Subgroup.map_le_iff_le_comap.mp
    rw [map_pi_eq_iSup_map_mulSingle]
    exact iSup_le fun i ↦ Subgroup.map_le_iff_le_comap.mpr (fun x hx ↦ hS i ⟨x, hx⟩)
  let S := Subgroup.pi Set.univ U
  let B' := Subgroup.pi Set.univ D
  let K' := Subgroup.pi Set.univ C
  have hSK (x : ∀ i, H i) : ∃ s : S, ∃ k : K', (s : ∀ i, H i) * (k : ∀ i, H i) = x := by
    choose u k he using fun i ↦ hUC i (x i)
    exact ⟨⟨fun i ↦ u i, fun i _ ↦ (u i).property⟩,
      ⟨fun i ↦ k i, fun i _ ↦ (k i).property⟩, funext he⟩
  have hBK' : S ≤ B.comap p := hprod B U hU
  have hK' : K.comap p = K' := compact_comap_eq_of_positive_factorization p hp B K S K' m hm hret
    hSK hBK' (hprod K C hC) (ker_le_pi_of_finite_central_ker p hcentral c C hcent)
  have hI : (B ⊓ K).comap p = B' ⊓ K' := by
    rw [hM, Subgroup.comap_inf, centralizer_comap_image_eq_of_finite_ker, hK', centralizer_piSubgroup]
    change Subgroup.pi Set.univ (fun i ↦ Subgroup.centralizer (A i : Set (H i))) ⊓
      Subgroup.pi Set.univ C = Subgroup.pi Set.univ D ⊓ Subgroup.pi Set.univ C
    simp only [← piSubgroup_inf, ← hfactor]
  exact ⟨inducing_comap_eq_of_positive_factorization p B K B' K' S hSK hBK'
    (fun _ hx i hi ↦ hUD i (hx i hi)) hK' hI, hK'⟩

set_option backward.isDefEq.respectTransparency false in
/-- If the product kernel is central, it is finite when the simple centres
are finite and the distinguished central coordinate maps injectively.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem finite_ker_noncommPiCoprod_of_central
    {ι G : Type*} [Fintype ι] [Group G] {H : ι → Type*} [∀ i, Group (H i)]
    (f : ∀ i, H i →* G) (hc : Pairwise fun i j ↦ ∀ x y, Commute (f i x) (f j y))
    (c : ι) (hi : Function.Injective (f c)) (hfin : ∀ i ≠ c, Finite (Subgroup.center (H i)))
    (hcentral : (MonoidHom.noncommPiCoprod f hc).ker ≤ Subgroup.center (∀ i, H i)) :
    Finite (MonoidHom.noncommPiCoprod f hc).ker := by
  classical
  let p := MonoidHom.noncommPiCoprod f hc
  have hcoord (x : p.ker) (i : ι) : (x : ∀ i, H i) i ∈ Subgroup.center (H i) := by
    have hz := hcentral x.property
    rw [Subgroup.center_pi] at hz
    exact hz i (Set.mem_univ i)
  let J := {i : ι // i ≠ c}
  let (i : J) : Finite (Subgroup.center (H i.val)) := hfin i.val i.property
  let π : p.ker →* (∀ i : J, Subgroup.center (H i.val)) :=
    { toFun := fun x i ↦ ⟨(x : ∀ i, H i) i.val, hcoord x i.val⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  apply Finite.of_injective π ((injective_iff_map_eq_one π).mpr ?_)
  intro x hx
  have hsingle : (x : ∀ i, H i) = Pi.mulSingle c ((x : ∀ i, H i) c) := by
    funext i
    by_cases hi' : i = c
    · subst i
      rw [Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne hi']
      exact congrArg Subtype.val (congrFun hx (⟨i, hi'⟩ : J))
  have hx₁ : (x : ∀ i, H i) c = 1 := hi (by
    rw [map_one]
    calc
      _ = p (Pi.mulSingle c ((x : ∀ i, H i) c)) :=
        (MonoidHom.noncommPiCoprod_mulSingle _ _ _).symm
      _ = p x := (congrArg p hsingle).symm
      _ = 1 := x.property)
  apply Subtype.ext
  change (x : ∀ i, H i) = 1
  rw [hsingle, hx₁, Pi.mulSingle_one]

end Langlands.RealCoveringGroups
