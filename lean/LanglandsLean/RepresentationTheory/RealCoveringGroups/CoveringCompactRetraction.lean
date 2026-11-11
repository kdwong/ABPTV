import LanglandsLean.RepresentationTheory.RealCoveringGroups.SimplyConnectedSubgroupLift

/-!
# The original compact inverse image as a retract

The original inducing kernel supplies the homomorphic covering section.
The original Borel factor determines the actual compact retraction on
the covering group. No degree or compactness is needed for this step.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The original global factors and original simply connected inducing
kernel give a continuous retraction onto the original compact inverse
image under an arbitrary covering homomorphism.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_covering_compact_retraction
    {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (p : E →* G) (hp : IsCoveringMap (p : E → G))
    (B K M : Subgroup G) (m : B →* M)
    [SimplyConnectedSpace m.ker] [LocallyPathConnectedSpace m.ker]
    (b : G → B) (k : G → K) (hb : Continuous b)
    (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hm : ∀ g, m (b g) = 1) (honK : ∀ x : K, b (x : G) = 1) :
    ∃ r : E → K.comap p,
      Continuous r ∧
      (∀ x : K.comap p, r (x : E) = x) ∧
      ∀ x : E, p (r x : E) = (k (p x) : G) := by
  let qB := p.subgroupComap B
  have hqB : IsCoveringMap (qB : B.comap p → B) := hp.restrictPreimage (B : Set G)
  let U := m.ker.comap qB
  let qU := qB.subgroupComap m.ker
  have hqU : IsCoveringMap (qU : U → m.ker) := hqB.restrictPreimage (m.ker : Set B)
  obtain ⟨s, ⟨hs, hproj, _⟩, _⟩ :=
    existsUnique_covering_section_of_simplyConnected qU hqU
  let z (x : E) : m.ker := ⟨b (p x), hm (p x)⟩
  have hz : Continuous z := (hb.comp hp.continuous).subtype_mk _
  let lift (x : E) : E := (((s (z x) : U) : B.comap p) : E)
  have hlift : Continuous lift :=
    continuous_subtype_val.comp (continuous_subtype_val.comp (hs.comp hz))
  have hliftp (x : E) : p (lift x) = (b (p x) : G) := by
    have h := DFunLike.congr_fun hproj (z x)
    exact congrArg (fun y : m.ker ↦ ((y : B) : G)) h
  have hkp (x : E) : p ((lift x)⁻¹ * x) = (k (p x) : G) := by
    rw [map_mul, map_inv, hliftp]
    calc
      (b (p x) : G)⁻¹ * p x =
          (b (p x) : G)⁻¹ * ((b (p x) : G) * (k (p x) : G)) :=
        congrArg (fun g : G ↦ (b (p x) : G)⁻¹ * g) (hBK (p x)).symm
      _ = (k (p x) : G) := inv_mul_cancel_left _ _
  let r (x : E) : K.comap p := ⟨(lift x)⁻¹ * x, by
    change p ((lift x)⁻¹ * x) ∈ K
    rw [hkp]
    exact (k (p x)).property⟩
  have hr : Continuous r := (hlift.inv.mul continuous_id).subtype_mk _
  refine ⟨r, hr, ?_, hkp⟩
  intro x
  have hzx : z (x : E) = 1 := by
    apply Subtype.ext
    exact honK ⟨p (x : E), x.property⟩
  have hliftx : lift (x : E) = 1 := by
    simp only [lift, hzx, map_one, Subgroup.coe_one]
  apply Subtype.ext
  change (lift (x : E))⁻¹ * (x : E) = (x : E)
  rw [hliftx, inv_one, one_mul]

set_option backward.isDefEq.respectTransparency false in
/-- The original compact inverse image is connected whenever the
covering group is connected and the original factors have the stated
original simply connected inducing kernel.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem connectedSpace_covering_compact_of_original_factors
    {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [ConnectedSpace E]
    (p : E →* G) (hp : IsCoveringMap (p : E → G))
    (B K M : Subgroup G) (m : B →* M)
    [SimplyConnectedSpace m.ker] [LocallyPathConnectedSpace m.ker]
    (b : G → B) (k : G → K) (hb : Continuous b)
    (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hm : ∀ g, m (b g) = 1) (honK : ∀ x : K, b (x : G) = 1) :
    ConnectedSpace (K.comap p) := by
  obtain ⟨r, hr, hfix, _⟩ := exists_covering_compact_retraction
    p hp B K M m b k hb hBK hm honK
  have hsurj : Function.Surjective r := fun x ↦ ⟨(x : E), hfix x⟩
  exact hsurj.connectedSpace hr

end Langlands.RealCoveringGroups
