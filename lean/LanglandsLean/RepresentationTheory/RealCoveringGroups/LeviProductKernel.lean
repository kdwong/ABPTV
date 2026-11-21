import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCoveringSubgroups
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringCentralizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComponentCartanKernelTopology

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
  · apply hM i hi
    apply Subgroup.mem_center_iff.mpr
    intro y
    have h := congrFun ((Subgroup.mem_center_iff.mp (hZ hx)) (Pi.mulSingle i y)) i
    simpa only [Pi.mul_apply, Pi.mulSingle_eq_same] using h

/-- The compact intersection formula as a centralizer persists under a
finite cover when the connected split Cartan maps to the given Cartan.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem comap_inducing_inf_compact_eq_centralizer_inf
    {G G' : Type*} [Group G] [Group G'] [TopologicalSpace G']
    [IsTopologicalGroup G'] [T2Space G']
    (q : G' →* G) [Finite q.ker] (B K : Subgroup G)
    (A' : Subgroup G') [ConnectedSpace A']
    (h : B ⊓ K = Subgroup.centralizer (q '' (A' : Set G')) ⊓ K) :
    B.comap q ⊓ K.comap q = Subgroup.centralizer (A' : Set G') ⊓ K.comap q := by
  rw [← Subgroup.comap_inf, h, Subgroup.comap_inf, centralizer_comap_image_eq_of_finite_ker]

/-- Multiplicative factorization and compatibility on the intersection
identify the two inverse images under a group homomorphism.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem comap_inducing_and_compact_eq_of_factorization
    {G G' : Type*} [Group G] [Group G'] (q : G' →* G)
    (B K : Subgroup G) (B' K' : Subgroup G')
    (hBK : ∀ x : G', ∃ b : B', ∃ k : K', (b : G') * (k : G') = x)
    (hB : B' ≤ B.comap q) (hK : K' ≤ K.comap q)
    (hM : (B' ⊓ K').map q = B ⊓ K) (hker : q.ker ≤ B' ⊓ K') :
    B.comap q = B' ∧ K.comap q = K' := by
  have hLift {x : G'} (hx : q x ∈ B ⊓ K) : x ∈ B' ⊓ K' := by
    rw [← hM] at hx
    obtain ⟨y, hy, he⟩ := Subgroup.mem_map.mp hx
    have hz : x * y⁻¹ ∈ q.ker := by
      change q (x * y⁻¹) = 1
      rw [map_mul, map_inv, he, mul_inv_cancel]
    simpa only [inv_mul_cancel_right] using (B' ⊓ K').mul_mem (hker hz) hy
  constructor
  · refine le_antisymm ?_ hB
    intro x hx
    obtain ⟨b, k, rfl⟩ := hBK x
    have hqb : q b ∈ B := hB b.property
    have hqx : q ((b : G') * k) ∈ B := hx
    have hqk : q k ∈ B := by
      simpa only [map_mul, inv_mul_cancel_left] using B.mul_mem (B.inv_mem hqb) hqx
    exact B'.mul_mem b.property (hLift ⟨hqk, hK k.property⟩).1
  · refine le_antisymm ?_ hK
    intro x hx
    obtain ⟨b, k, rfl⟩ := hBK x
    have hqk : q k ∈ K := hK k.property
    have hqx : q ((b : G') * k) ∈ K := hx
    have hqb : q b ∈ K := by
      simpa only [map_mul, mul_inv_cancel_right] using K.mul_mem hqx (K.inv_mem hqk)
    exact K'.mul_mem (hLift ⟨hB b.property, hqb⟩).2 k.property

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
  let u : S' →* B := (q.comp S'.subtype).codRestrict B (fun s ↦ hB (hSB s.property))
  have hu : Continuous u := (hq.comp continuous_subtype_val).subtype_mk _
  have hmu (s : S') : m (u s) = 1 := by
    simpa only [Function.comp_apply, map_one] using
      TotallyDisconnectedSpace.eq_of_continuous (m ∘ u) (hm.comp hu) s (1 : S')
  have hK' : K.comap q = K' := by
    refine le_antisymm ?_ hK
    intro x hx
    obtain ⟨s, k, rfl⟩ := hSK x
    have hx' : q ((s : G') * (k : G')) ∈ K := hx
    have hqk : q k ∈ K := hK k.property
    have hqs : q s ∈ K := by
      simpa only [map_mul, mul_inv_cancel_right] using K.mul_mem hx' (K.inv_mem hqk)
    let z : ↥(B ⊓ K) := ⟨q s, (u s).property, hqs⟩
    have hz : Subgroup.inclusion inf_le_left z = u s := rfl
    have hz₁ : z = 1 := by rw [← hret z, hz, hmu]
    have hsq : (s : G') ∈ q.ker := MonoidHom.mem_ker.mpr (congrArg Subtype.val hz₁)
    exact K'.mul_mem (hker hsq) k.property
  have hMC : (B ⊓ K).comap q ≤ B' ⊓ K' := by
    rw [hM', ← hK', ← centralizer_comap_image_eq_of_finite_ker q A', ← Subgroup.comap_inf]
    exact Subgroup.comap_mono (le_inf hM inf_le_right)
  refine ⟨le_antisymm ?_ hB, hK'⟩
  intro x hx
  obtain ⟨s, k, rfl⟩ := hSK x
  have hqs : q s ∈ B := (u s).property
  have hx' : q ((s : G') * (k : G')) ∈ B := hx
  have hqk : q k ∈ B := by
    simpa only [map_mul, inv_mul_cancel_left] using B.mul_mem (B.inv_mem hqs) hx'
  exact B'.mul_mem (hSB s.property) (hMC ⟨hqk, hK k.property⟩).1

/-- For a surjective factor product, the compact Cartan also maps
onto the compact Cartan of the target.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem comap_inducing_and_compact_eq_of_connected_factorization
    {G G' : Type*} [Group G] [Group G'] [TopologicalSpace G]
    [TopologicalSpace G'] [IsTopologicalGroup G'] [T2Space G']
    (q : G' →* G) (hq : Continuous q) (hsurj : Function.Surjective q) [Finite q.ker]
    (B K : Subgroup G) (B' K' S' A' : Subgroup G') [ConnectedSpace S']
    [ConnectedSpace A'] [DiscreteTopology ↥(B ⊓ K)]
    (m : B →* ↥(B ⊓ K)) (hm : Continuous m)
    (hret : ∀ z : ↥(B ⊓ K), m (Subgroup.inclusion inf_le_left z) = z)
    (hSK : ∀ x : G', ∃ s : S', ∃ k : K', (s : G') * (k : G') = x)
    (hSB : S' ≤ B') (hB : B' ≤ B.comap q) (hK : K' ≤ K.comap q)
    (hker : q.ker ≤ K')
    (hM : B ⊓ K = Subgroup.centralizer (q '' (A' : Set G')) ⊓ K)
    (hM' : B' ⊓ K' = Subgroup.centralizer (A' : Set G') ⊓ K') :
    B.comap q = B' ∧ K.comap q = K' ∧ (B' ⊓ K').map q = B ⊓ K := by
  obtain ⟨hBc, hKc⟩ := comap_inducing_and_compact_eq_on_factor q hq B K B' K' S' A' m hm
    hret hSK hSB hB hK hker (hM.le.trans inf_le_left) hM'
  have hMC : (B ⊓ K).comap q = B' ⊓ K' := by
    rw [Subgroup.comap_inf, hBc, hKc]
  have hMi : (B' ⊓ K').map q = B ⊓ K := by
    rw [← hMC, Subgroup.map_comap_eq_self_of_surjective hsurj]
  exact ⟨hBc, hKc, hMi⟩

private theorem connectedSpace_piSubgroup
    {ι : Type*} {H : ι → Type*} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    (A : ∀ i, Subgroup (H i)) [∀ i, ConnectedSpace (A i)] :
    ConnectedSpace (Subgroup.pi Set.univ A) := by
  let f (x : ∀ i, A i) : Subgroup.pi Set.univ A := ⟨fun i ↦ x i, fun i _ ↦ (x i).property⟩
  have hcont : Continuous f :=
    (continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)).subtype_mk _
  have hsurj : Function.Surjective f := fun x ↦
    ⟨fun i ↦ ⟨(x : ∀ i, H i) i, x.property i (Set.mem_univ i)⟩, rfl⟩
  exact hsurj.connectedSpace hcont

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

/-- For multiplication of commuting connected Levi factors, the inverse
images of the inducing and compact subgroups are their respective products,
and the product compact Cartan maps onto the target compact Cartan.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem comap_inducing_and_compact_eq_of_factor_product
    {ι G : Type*} [Fintype ι] [Group G] [TopologicalSpace G]
    {H : ι → Type*} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)]
    (f : ∀ i, H i →* G) (hc : Pairwise fun i j ↦ ∀ x y, Commute (f i x) (f j y))
    (B K : Subgroup G) [DiscreteTopology ↥(B ⊓ K)]
    (m : B →* ↥(B ⊓ K)) (hm : Continuous m)
    (hret : ∀ z : ↥(B ⊓ K), m (Subgroup.inclusion inf_le_left z) = z)
    (D C S A : ∀ i, Subgroup (H i)) [∀ i, ConnectedSpace (S i)] [∀ i, ConnectedSpace (A i)]
    (hSK : ∀ i (x : H i), ∃ s : S i, ∃ k : C i, (s : H i) * (k : H i) = x)
    (hSD : ∀ i, S i ≤ D i) (hB : ∀ i, D i ≤ B.comap (f i))
    (hK : ∀ i, C i ≤ K.comap (f i))
    (c : ι) [IsMulTorsionFree (H c)]
    (hcent : ∀ i ≠ c, Subgroup.center (H i) ≤ C i)
    (hM' : ∀ i, D i ⊓ C i = Subgroup.centralizer (A i : Set (H i)) ⊓ C i) :
    let q := MonoidHom.noncommPiCoprod f hc
    Continuous q → Function.Surjective q → Finite q.ker →
    q.ker ≤ Subgroup.center (∀ i, H i) →
    B ⊓ K = Subgroup.centralizer (q '' (Subgroup.pi Set.univ A : Set (∀ i, H i))) ⊓ K →
    B.comap q = Subgroup.pi Set.univ D ∧ K.comap q = Subgroup.pi Set.univ C ∧
      (Subgroup.pi Set.univ (fun i ↦ D i ⊓ C i)).map q = B ⊓ K := by
  classical
  intro q hq hsurj hfinite hcentral hM
  let : Finite q.ker := hfinite
  let : ConnectedSpace (Subgroup.pi Set.univ S) := connectedSpace_piSubgroup S
  let : ConnectedSpace (Subgroup.pi Set.univ A) := connectedSpace_piSubgroup A
  have hprod (P : Subgroup G) (F : ∀ i, Subgroup (H i))
      (hF : ∀ i, F i ≤ P.comap (f i)) : Subgroup.pi Set.univ F ≤ P.comap q := by
    apply Subgroup.map_le_iff_le_comap.mp
    rw [map_pi_noncommPiCoprod_eq_iSup]
    exact iSup_le fun i ↦ Subgroup.map_le_iff_le_comap.mpr (hF i)
  have hpiInf (F E : ∀ i, Subgroup (H i)) :
      Subgroup.pi Set.univ (fun i ↦ F i ⊓ E i) =
        Subgroup.pi Set.univ F ⊓ Subgroup.pi Set.univ E := by
    ext x
    exact ⟨fun h ↦ ⟨fun i hi ↦ (h i hi).1, fun i hi ↦ (h i hi).2⟩,
      fun h i hi ↦ ⟨h.1 i hi, h.2 i hi⟩⟩
  obtain ⟨hBq, hKq, hMq⟩ := comap_inducing_and_compact_eq_of_connected_factorization
    q hq hsurj B K (Subgroup.pi Set.univ D) (Subgroup.pi Set.univ C)
    (Subgroup.pi Set.univ S) (Subgroup.pi Set.univ A) m hm hret
    (fun x ↦ by
      choose s k he using fun i ↦ hSK i (x i)
      exact ⟨⟨fun i ↦ s i, fun i _ ↦ (s i).property⟩,
        ⟨fun i ↦ k i, fun i _ ↦ (k i).property⟩, funext he⟩)
    (fun _ hx i hi ↦ hSD i (hx i hi)) (hprod B D hB) (hprod K C hK)
    (ker_le_pi_of_finite_central_ker q hcentral c C hcent) hM (by
      rw [centralizer_piSubgroup, ← hpiInf, ← hpiInf]
      exact congrArg (Subgroup.pi Set.univ) (funext hM'))
  exact ⟨hBq, hKq, (hpiInf D C).symm ▸ hMq⟩

/-- For the given product homomorphism, the positive and compact
inclusions imply the full factor Borel inclusions under the compact
Cartan centralizer identities.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem factorBorel_images_of_positive_factor_product
    {ι G : Type*} [DecidableEq ι] [Group G]
    {H : ι → Type*} [∀ i, Group (H i)] (p : (∀ i, H i) →* G)
    (B K : Subgroup G) (D C U A : ∀ i, Subgroup (H i))
    (hUC : ∀ i (x : H i), ∃ u : U i, ∃ k : C i, (u : H i) * (k : H i) = x)
    (hUD : ∀ i, U i ≤ D i)
    (hU : ∀ i (x : U i), p (Pi.mulSingle i (x : H i)) ∈ B)
    (hC : ∀ i (x : C i), p (Pi.mulSingle i (x : H i)) ∈ K)
    (hfactor : ∀ i, D i ⊓ C i = Subgroup.centralizer (A i : Set (H i)) ⊓ C i)
    (hM : B ⊓ K = Subgroup.centralizer (p '' (Subgroup.pi Set.univ A : Set (∀ i, H i))) ⊓ K) :
    ∀ i (x : D i), p (Pi.mulSingle i (x : H i)) ∈ B := by
  intro i x
  obtain ⟨u, k, hprod⟩ := hUC i (x : H i)
  have hkD : (k : H i) ∈ D i := by
    simpa only [← hprod, inv_mul_cancel_left] using
      (D i).mul_mem ((D i).inv_mem (hUD i u.property)) x.property
  have hk' : (k : H i) ∈ D i ⊓ C i := ⟨hkD, k.property⟩
  rw [hfactor i] at hk'
  have hkM : p (Pi.mulSingle i (k : H i)) ∈ B ⊓ K := by
    rw [hM]
    refine ⟨Subgroup.mem_centralizer_iff.mpr ?_, hC i k⟩
    rintro _ ⟨a, ha, rfl⟩
    have hcomm : Commute a (Pi.mulSingle i (k : H i)) := by
      change a * Pi.mulSingle i (k : H i) = Pi.mulSingle i (k : H i) * a
      funext j
      by_cases hj : j = i
      · subst j
        have hai := (Subgroup.mem_pi Set.univ).mp ha i (Set.mem_univ i)
        simpa only [Pi.mul_apply, Pi.mulSingle_eq_same] using
          (Subgroup.mem_centralizer_iff.mp hk'.1 (a i) hai)
      · simp only [Pi.mul_apply, Pi.mulSingle_eq_of_ne hj, mul_one, one_mul]
    exact (hcomm.map p).eq
  change p (MonoidHom.mulSingle H i (x : H i)) ∈ B
  rw [← hprod, map_mul, map_mul]
  exact B.mul_mem (hU i u) hkM.1

open Topology in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The subgroup preimage criteria apply to a central product cover
of the ambient identity component. The Cartan retraction and the
ambient centralizer equality restrict to that component.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem comap_inducing_and_compact_eq_of_identityComponent_factor_product
    {ι G : Type*} [Fintype ι] [DecidableEq ι]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H : ι → Type*} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)]
    (p : (∀ i, H i) →* Subgroup.connectedComponentOfOne G)
    (hp : Continuous p) (hps : Function.Surjective p)
    (hfinite : Finite p.ker) (hcentral : p.ker ≤ Subgroup.center (∀ i, H i))
    (B K : Subgroup G) [DiscreteTopology ↥(B ⊓ K)]
    (m : B →* ↥(B ⊓ K)) (hm : Continuous m)
    (hret : ∀ z : ↥(B ⊓ K), m (Subgroup.inclusion inf_le_left z) = z)
    [SimplyConnectedSpace m.ker] [LocallyPathConnectedSpace m.ker]
    (D C U A : ∀ i, Subgroup (H i)) [∀ i, ConnectedSpace (U i)] [∀ i, ConnectedSpace (A i)]
    (hUC : ∀ i (x : H i), ∃ u : U i, ∃ k : C i, (u : H i) * (k : H i) = x)
    (hUD : ∀ i, U i ≤ D i)
    (hD : ∀ i (x : D i), (p (Pi.mulSingle i (x : H i)) : G) ∈ B)
    (hC : ∀ i (x : C i), (p (Pi.mulSingle i (x : H i)) : G) ∈ K)
    (c : ι) [IsMulTorsionFree (H c)]
    (hcent : ∀ i ≠ c, Subgroup.center (H i) ≤ C i)
    (hfactor : ∀ i, D i ⊓ C i = Subgroup.centralizer (A i : Set (H i)) ⊓ C i)
    (hM : B ⊓ K = Subgroup.centralizer
      (((Subgroup.connectedComponentOfOne G).subtype.comp p) ''
        (Subgroup.pi Set.univ A : Set (∀ i, H i))) ⊓ K) :
    let S := Subgroup.connectedComponentOfOne G
    (B.comap S.subtype).comap p = Subgroup.pi Set.univ D ∧
      (K.comap S.subtype).comap p = Subgroup.pi Set.univ C := by
  intro S
  let B₀ := B.comap S.subtype
  let K₀ := K.comap S.subtype
  obtain ⟨m₀, _, hm₀, _, hret₀, _⟩ :=
    exists_componentCartan_projection_with_kernel_topology B (B ⊓ K) inf_le_left m hm hret
      (cartanRetraction_mem_identityComponent_of_connected_kernel B (B ⊓ K) inf_le_left m hret)
  have hretS : ∀ z : ↥(B₀ ⊓ K₀), m₀ (Subgroup.inclusion inf_le_left z) = z := hret₀
  let j (x : ↥(B₀ ⊓ K₀)) : ↥(B ⊓ K) := ⟨(x.val : G), x.property⟩
  have hje : IsEmbedding j := by
    apply (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : ↥(B ⊓ K) → G)).of_comp_iff.mp
    change IsEmbedding ((Subtype.val : S → G) ∘ (Subtype.val : ↥(B₀ ⊓ K₀) → S))
    exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  let : DiscreteTopology ↥(B₀ ⊓ K₀) := hje.discreteTopology
  have hM₀ : B₀ ⊓ K₀ = Subgroup.centralizer (p '' (Subgroup.pi Set.univ A : Set (∀ i, H i))) ⊓ K₀ := by
    ext x
    change (x : G) ∈ B ⊓ K ↔
      x ∈ Subgroup.centralizer (p '' (Subgroup.pi Set.univ A : Set (∀ i, H i))) ⊓ K₀
    rw [hM]
    constructor
    · intro hx
      refine ⟨Subgroup.mem_centralizer_iff.mpr ?_, hx.2⟩
      rintro _ ⟨a, ha, rfl⟩
      apply Subtype.ext
      exact Subgroup.mem_centralizer_iff.mp hx.1 (p a : G) ⟨a, ha, rfl⟩
    · intro hx
      refine ⟨Subgroup.mem_centralizer_iff.mpr ?_, hx.2⟩
      rintro _ ⟨a, ha, rfl⟩
      exact congrArg Subtype.val (Subgroup.mem_centralizer_iff.mp hx.1 (p a) ⟨a, ha, rfl⟩)
  let f (i : ι) := p.comp (MonoidHom.mulSingle H i)
  have hf : Pairwise fun i j ↦ ∀ x y, Commute (f i x) (f j y) :=
    fun _ _ h x y ↦ (Pi.mulSingle_commute h x y).map p
  have hfprod : MonoidHom.noncommPiCoprod f hf = p := by
    apply MonoidHom.pi_ext
    intro i x
    rw [MonoidHom.noncommPiCoprod_mulSingle]
    rfl
  have hmaps := comap_inducing_and_compact_eq_of_factor_product f hf
    B₀ K₀ m₀ hm₀ hretS D C U A hUC hUD
    (fun i x hx ↦ hD i ⟨x, hx⟩) (fun i x hx ↦ hC i ⟨x, hx⟩) c hcent hfactor
  dsimp only at hmaps
  rw [hfprod] at hmaps
  exact ⟨(hmaps hp hps hfinite hcentral hM₀).1, (hmaps hp hps hfinite hcentral hM₀).2.1⟩

/-- A lift of a homomorphism with finite kernel has finite kernel when
the source projection has finite kernel.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem finite_ker_of_factor_lift
    {G H U V : Type*} [Group G] [Group H] [Group U] [Group V]
    (p : U →* G) (q : V →* H) (f : G →* H) (F : U →* V)
    [Finite p.ker] [Finite f.ker] (h : q.comp F = f.comp p) : Finite F.ker := by
  let S := f.ker.comap p
  let : Finite S := finite_comap_of_finite_ker p f.ker
  have hle : F.ker ≤ S := by
    intro x hx
    change f (p x) = 1
    rw [← show q (F x) = f (p x) from DFunLike.congr_fun h x,
      MonoidHom.mem_ker.mp hx, map_one]
  exact Finite.of_injective (Subgroup.inclusion hle)
    (fun _ _ he ↦ Subtype.ext (congrArg (fun y : S ↦ (y : U)) he))

/-- A surjective homomorphism with finite kernel and finite target center
has finite source center.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem finite_center_of_surjective_finite_ker
    {G H : Type*} [Group G] [Group H] (p : G →* H)
    [Finite p.ker] [Finite (Subgroup.center H)] (hp : Function.Surjective p) :
    Finite (Subgroup.center G) := by
  let S := (Subgroup.center H).comap p
  let : Finite S := finite_comap_of_finite_ker p (Subgroup.center H)
  have hle : Subgroup.center G ≤ S := by
    intro x hx
    change p x ∈ Subgroup.center H
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨z, rfl⟩ := hp y
    rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.mp hx) z]
  exact Finite.of_injective (Subgroup.inclusion hle)
    (fun _ _ he ↦ Subtype.ext (congrArg (fun y : S ↦ (y : G)) he))

set_option backward.isDefEq.respectTransparency false in
/-- In a commuting product of connected factors, finite kernels of the
factor maps force each kernel coordinate to be central. If the central
factor maps injectively and the other centers are finite, the product
kernel is finite.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem finite_central_ker_noncommPiCoprod
    {ι G : Type*} [Fintype ι] [Group G] {H : ι → Type*}
    [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)]
    [∀ i, T2Space (H i)] [∀ i, ConnectedSpace (H i)]
    (f : ∀ i, H i →* G) (hc : Pairwise fun i j ↦ ∀ x y, Commute (f i x) (f j y))
    (hf : ∀ i, Finite (f i).ker) (c : ι) (hi : Function.Injective (f c))
    (hfin : ∀ i ≠ c, Finite (Subgroup.center (H i))) :
    (MonoidHom.noncommPiCoprod f hc).ker ≤ Subgroup.center (∀ i, H i) ∧
      Finite (MonoidHom.noncommPiCoprod f hc).ker := by
  classical
  let p := MonoidHom.noncommPiCoprod f hc
  have hcoord (x : p.ker) (i : ι) : (x : ∀ i, H i) i ∈ Subgroup.center (H i) := by
    let z := (x : ∀ i, H i) i
    have hpx : p (x : ∀ i, H i) = 1 := x.property
    have hcomm (y : H i) : f i (y * z) = f i (z * y) := by
      let u : ∀ j, H j := Pi.mulSingle i y
      let a : ∀ j, H j := Pi.mulSingle i (y * z * y⁻¹)
      let b : ∀ j, H j := Pi.mulSingle i z
      have he : u * (x : ∀ i, H i) * u⁻¹ = a * b⁻¹ * (x : ∀ i, H i) := by
        funext j
        by_cases h : j = i
        · subst j
          simp [u, a, b, z, mul_assoc]
        · simp [u, a, b, Pi.mulSingle_eq_of_ne h]
      have h := congrArg p he
      simp only [map_mul, map_inv, hpx, mul_one, mul_inv_cancel, a, b, u, p,
        MonoidHom.noncommPiCoprod_mulSingle] at h
      have h' := congrArg (fun g : G ↦ g * f i z * f i y) h
      simpa [map_mul, map_inv, mul_assoc] using h'.symm
    let : Finite (f i).ker := hf i
    let comm (y : H i) : (f i).ker := ⟨y * z * y⁻¹ * z⁻¹, by
      apply MonoidHom.mem_ker.mpr
      rw [map_mul, map_mul, hcomm, map_mul, map_inv, map_inv]
      simp [mul_assoc]⟩
    have hcont : Continuous comm :=
      Continuous.subtype_mk (((continuous_id.mul continuous_const).mul continuous_inv).mul
        continuous_const) _
    rw [Subgroup.mem_center_iff]
    intro y
    have hc₀ : comm y = comm 1 := (inferInstance : PreconnectedSpace (H i)).constant hcont
    have he := congrArg Subtype.val hc₀
    have he' : y * z * y⁻¹ * z⁻¹ = 1 := by simpa [comm] using he
    have hy := congrArg (fun t : H i ↦ t * z * y) he'
    simpa [mul_assoc] using hy
  have hcentral : p.ker ≤ Subgroup.center (∀ i, H i) := by
    intro x hx
    apply Subgroup.mem_center_iff.mpr
    intro y
    funext i
    exact (Subgroup.mem_center_iff.mp (hcoord ⟨x, hx⟩ i)) (y i)
  refine ⟨hcentral, ?_⟩
  let J := {i : ι // i ≠ c}
  let (i : J) : Finite (Subgroup.center (H i.val)) := hfin i.val i.property
  let π (x : p.ker) : ∀ i : J, Subgroup.center (H i.val) :=
    fun i ↦ ⟨(x : ∀ i, H i) i.val, hcoord x i.val⟩
  apply Finite.of_injective π
  intro x y hxy
  let u := (x : ∀ i, H i) * (y : ∀ i, H i)⁻¹
  have hu : u = Pi.mulSingle c (u c) := by
    funext i
    by_cases h : i = c
    · subst i
      exact (Pi.mulSingle_eq_same (M := H) c (u c)).symm
    · have he := congrArg Subtype.val (congrFun hxy (⟨i, h⟩ : J))
      change (x : ∀ i, H i) i = (y : ∀ i, H i) i at he
      simp [u, Pi.mulSingle_eq_of_ne h, he]
  have hu₀ : p u = 1 := by
    change p ((x : ∀ i, H i) * (y : ∀ i, H i)⁻¹) = 1
    rw [map_mul, map_inv, MonoidHom.mem_ker.mp x.property, MonoidHom.mem_ker.mp y.property]
    simp
  have huc : u c = 1 := by
    apply hi
    rw [map_one]
    calc
      f c (u c) = p (Pi.mulSingle c (u c)) := (MonoidHom.noncommPiCoprod_mulSingle _ _ _).symm
      _ = p u := (congrArg p hu).symm
      _ = 1 := hu₀
  apply Subtype.ext
  apply mul_inv_eq_one.mp
  calc
    (x : ∀ i, H i) * (y : ∀ i, H i)⁻¹ = u := rfl
    _ = Pi.mulSingle c (u c) := hu
    _ = 1 := by rw [huc, Pi.mulSingle_one]

end Langlands.RealCoveringGroups
