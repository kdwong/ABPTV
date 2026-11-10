import LanglandsLean.RepresentationTheory.RealCoveringGroups.SimplyConnectedSubgroupLift

/-!
# The topology of the original inducing kernel

A section of the original torus projection identifies the kernel of its
composition with the finite Cartan projection with the product of the
two original kernels. This is an identification of topological spaces;
the corresponding group need not be a direct product.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

variable {B T M : Type*} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [Group M]

/-- The original kernel of a composite torus and finite projection is
homeomorphic to the product of their kernels, with the prescribed factors.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_homeomorph_ker_comp_of_section
    (q : B →* T) (hq : Continuous q) (s : T →* B) (hs : Continuous s)
    (hqs : ∀ a, q (s a) = a) (m : T →* M) :
    ∃ e : (m.comp q).ker ≃ₜ m.ker × q.ker,
      (∀ b, ((e b).1 : T) = q b) ∧
      (∀ b, ((e b).2 : B) = (s (q b))⁻¹ * b) := by
  let f (b : (m.comp q).ker) : m.ker × q.ker :=
    (⟨q b, b.property⟩, ⟨(s (q b))⁻¹ * b, by
      change q ((s (q b))⁻¹ * b) = 1
      rw [map_mul, map_inv, hqs, inv_mul_cancel]⟩)
  let g (x : m.ker × q.ker) : (m.comp q).ker := ⟨s x.1 * x.2, by
    change m (q (s x.1 * x.2)) = 1
    rw [map_mul, hqs, show q (x.2 : B) = 1 from x.2.property, mul_one]
    exact x.1.property⟩
  have hleft (b : (m.comp q).ker) : g (f b) = b := by
    apply Subtype.ext
    change s (q b) * ((s (q b))⁻¹ * b) = b
    simp only [← mul_assoc, mul_inv_cancel, one_mul]
  have hright (x : m.ker × q.ker) : f (g x) = x := by
    apply Prod.ext
    · apply Subtype.ext
      change q (s x.1 * x.2) = (x.1 : T)
      rw [map_mul, hqs, show q (x.2 : B) = 1 from x.2.property, mul_one]
    · apply Subtype.ext
      change (s (q (s x.1 * x.2)))⁻¹ * (s x.1 * x.2) = (x.2 : B)
      rw [map_mul, hqs, show q (x.2 : B) = 1 from x.2.property, mul_one]
      simp only [← mul_assoc, inv_mul_cancel, one_mul]
  have hf : Continuous f :=
    ((hq.comp continuous_subtype_val).subtype_mk _).prodMk
      (((hs.comp (hq.comp continuous_subtype_val)).inv.mul
        continuous_subtype_val).subtype_mk _)
  have hg : Continuous g :=
    ((hs.comp (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  let e : (m.comp q).ker ≃ₜ m.ker × q.ker := {
    toFun := f
    invFun := g
    left_inv := hleft
    right_inv := hright
    continuous_toFun := hf
    continuous_invFun := hg }
  exact ⟨e, (fun _ ↦ rfl), (fun _ ↦ rfl)⟩

private theorem simplyConnectedSpace_prod
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y] : SimplyConnectedSpace (X × Y) := by
  apply simply_connected_iff_paths_homotopic'.mpr
  refine ⟨inferInstance, ?_⟩
  intro x y p q
  obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic
    (p.map continuous_fst) (q.map continuous_fst)
  obtain ⟨G⟩ := SimplyConnectedSpace.paths_homotopic
    (p.map continuous_snd) (q.map continuous_snd)
  exact ⟨{
    toFun := fun z ↦ (F z, G z)
    continuous_toFun := F.continuous.prodMk G.continuous
    map_zero_left := fun t ↦ Prod.ext (F.map_zero_left t) (G.map_zero_left t)
    map_one_left := fun t ↦ Prod.ext (F.map_one_left t) (G.map_one_left t)
    prop' := fun t u hu ↦ Prod.ext (F.prop' t u hu) (G.prop' t u hu) }⟩

/-- Simple connectedness of the two original kernels proves simple
connectedness of the actual composite inducing kernel.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem simplyConnectedSpace_ker_comp_of_section
    (q : B →* T) (hq : Continuous q) (s : T →* B) (hs : Continuous s)
    (hqs : ∀ a, q (s a) = a) (m : T →* M)
    [SimplyConnectedSpace m.ker] [SimplyConnectedSpace q.ker] :
    SimplyConnectedSpace (m.comp q).ker := by
  obtain ⟨e, _⟩ := exists_homeomorph_ker_comp_of_section q hq s hs hqs m
  let : SimplyConnectedSpace (m.ker × q.ker) := simplyConnectedSpace_prod
  exact e.toHomotopyEquiv.simplyConnectedSpace

/-- Local path connectedness of the two original kernels is inherited by
the actual composite inducing kernel.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem locallyPathConnectedSpace_ker_comp_of_section
    (q : B →* T) (hq : Continuous q) (s : T →* B) (hs : Continuous s)
    (hqs : ∀ a, q (s a) = a) (m : T →* M)
    [LocallyPathConnectedSpace m.ker] [LocallyPathConnectedSpace q.ker] :
    LocallyPathConnectedSpace (m.comp q).ker := by
  obtain ⟨e, _⟩ := exists_homeomorph_ker_comp_of_section q hq s hs hqs m
  exact e.isOpenEmbedding.locallyPathConnectedSpace

end Langlands.RealCoveringGroups
