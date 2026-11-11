import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneCoverFactorization
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Homotopy.Lifting

/-! # Monodromy of the identity fiber of a central double cover -/

noncomputable section

namespace Langlands.RealCoveringGroups

variable {G E : Type*} [Group G] [Group E] [TopologicalSpace G] [TopologicalSpace E]
  (C : RealCoveringGroup.AlgebraicDoubleCover G E) (hp : IsCoveringMap (C.proj : E → G))

/-- The monodromy of the projection of a path from the covering identity
to a point of its fiber carries the covering identity to that endpoint.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem monodromyPerm_projected_path_apply_identity {x : E} (hx : C.proj x = 1)
    (γ : Path (1 : E) x) :
    hp.monodromyPerm (1 : G) (Path.Homotopic.Quotient.mk
      ((γ.map hp.continuous).cast C.proj.map_one.symm hx.symm))
      (⟨1, C.proj.map_one⟩ : C.proj ⁻¹' ({1} : Set G)) = ⟨x, hx⟩ := by
  rw [IsCoveringMap.coe_monodromyPerm]
  apply hp.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk γ)
  exact congrArg Path.Homotopic.Quotient.mk (by ext t; rfl)

/-- On the two-element identity fiber of the cover, a monodromy permutation
is the identity precisely when the lifted path returns to the covering identity.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem monodromyPerm_projected_path_eq_one_iff {x : E} (hx : C.proj x = 1)
    (γ : Path (1 : E) x) :
    hp.monodromyPerm (1 : G) (Path.Homotopic.Quotient.mk
      ((γ.map hp.continuous).cast C.proj.map_one.symm hx.symm)) = 1 ↔ x = 1 := by
  let F := C.proj ⁻¹' ({1} : Set G)
  let e : F := ⟨1, C.proj.map_one⟩
  let z : F := ⟨C.z, C.proj_z⟩
  let τ := hp.monodromyPerm (1 : G) (Path.Homotopic.Quotient.mk
    ((γ.map hp.continuous).cast C.proj.map_one.symm hx.symm))
  have hτ : τ e = (⟨x, hx⟩ : F) := monodromyPerm_projected_path_apply_identity C hp hx γ
  change τ = 1 ↔ x = 1
  constructor
  · intro h
    rw [h] at hτ
    exact (congrArg Subtype.val hτ).symm
  · intro h
    have he : τ e = e := hτ.trans (Subtype.ext h)
    have hcases (y : F) : y = e ∨ y = z := by
      rcases (C.kernel_iff (y : E)).mp y.property with hy | hy
      · exact Or.inl (Subtype.ext hy)
      · exact Or.inr (Subtype.ext hy)
    have hz : τ z = z := (hcases (τ z)).resolve_left fun hne ↦
      C.z_ne_one (congrArg Subtype.val (τ.injective (hne.trans he.symm)))
    apply Equiv.ext
    intro y
    rcases hcases y with rfl | rfl
    · exact he
    · exact hz

/-- The monodromy of a central double cover with path connected total
space is nontrivial on the identity fiber.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem exists_monodromyPerm_ne_one_of_pathConnected [PathConnectedSpace E] :
    ∃ w : FundamentalGroup G (1 : G), hp.monodromyPerm (1 : G) w ≠ 1 := by
  let γ := PathConnectedSpace.somePath (1 : E) C.z
  refine ⟨Path.Homotopic.Quotient.mk
    ((γ.map hp.continuous).cast C.proj.map_one.symm C.proj_z.symm), ?_⟩
  intro h
  have hz := monodromyPerm_projected_path_apply_identity C hp C.proj_z γ
  rw [h] at hz
  exact C.z_ne_one (congrArg Subtype.val hz).symm

/-- A generating family of loops for the fundamental group of the base
contains a loop with nontrivial monodromy in a connected double cover.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem exists_monodromyPerm_ne_one_of_closure_range [PathConnectedSpace E]
    {ι : Type*} (w : ι → FundamentalGroup G (1 : G))
    (hw : Subgroup.closure (Set.range w) = ⊤) :
    ∃ i, hp.monodromyPerm (1 : G) (w i) ≠ 1 := by
  by_contra! h
  have hle : Subgroup.closure (Set.range w) ≤ (hp.monodromyPerm (1 : G)).ker :=
    (Subgroup.closure_le _).mpr (by rintro _ ⟨i, rfl⟩; exact h i)
  obtain ⟨g, hg⟩ := exists_monodromyPerm_ne_one_of_pathConnected C hp
  exact hg (hle (hw ▸ Subgroup.mem_top g))

/-- In a connected double cover, if the projected full rotations generate
the fundamental group, some lifted half-rotation squares to the kernel
involution.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem exists_rotation_square_eq_kernel_of_projected_loops_generate [PathConnectedSpace E]
    {ι : Type*} (γ : ι → ℝ → E) (hγ : ∀ i, Continuous (γ i))
    (h₀ : ∀ i, γ i 0 = 1) (hadd : ∀ i t u, γ i (t + u) = γ i t * γ i u)
    (s : ℝ) (hproj : ∀ i, C.proj (γ i (s + s)) = 1)
    (hgen :
      let p (i : ι) := ((Path.segment (0 : ℝ) (s + s)).map (hγ i)).cast (h₀ i).symm rfl
      let w (i : ι) : FundamentalGroup G (1 : G) := Path.Homotopic.Quotient.mk
        (((p i).map hp.continuous).cast C.proj.map_one.symm (hproj i).symm)
      Subgroup.closure (Set.range w) = ⊤) : ∃ i, γ i s ^ 2 = C.z := by
  let p (i : ι) := ((Path.segment (0 : ℝ) (s + s)).map (hγ i)).cast (h₀ i).symm rfl
  let w (i : ι) : FundamentalGroup G (1 : G) := Path.Homotopic.Quotient.mk
    (((p i).map hp.continuous).cast C.proj.map_one.symm (hproj i).symm)
  obtain ⟨i, hi⟩ := exists_monodromyPerm_ne_one_of_closure_range C hp w hgen
  have hne : γ i (s + s) ≠ 1 :=
    mt (monodromyPerm_projected_path_eq_one_iff C hp (hproj i) (p i)).mpr hi
  exact ⟨i, by
    rw [pow_two, ← hadd]
    exact ((C.kernel_iff _).mp (hproj i)).resolve_left hne⟩

/-- If the projected full rotation generates the fundamental group, its
half-rotation in the connected double cover has square the distinguished
kernel element. The generating loop is the projection of the original
one-parameter subgroup traversed from zero to `s + s`.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem rotation_square_eq_kernel_of_projected_loop_generates [PathConnectedSpace E]
    (γ : ℝ → E) (hγ : Continuous γ) (h₀ : γ 0 = 1)
    (hadd : ∀ t u, γ (t + u) = γ t * γ u) (s : ℝ) (hproj : C.proj (γ (s + s)) = 1)
    (hgen :
      let p := ((Path.segment (0 : ℝ) (s + s)).map hγ).cast h₀.symm rfl
      let w : FundamentalGroup G (1 : G) := Path.Homotopic.Quotient.mk
        ((p.map hp.continuous).cast C.proj.map_one.symm hproj.symm)
      Subgroup.closure {w} = ⊤) : γ s ^ 2 = C.z := by
  obtain ⟨_, h⟩ := exists_rotation_square_eq_kernel_of_projected_loops_generate C hp
    (fun _ : Unit ↦ γ) (fun _ ↦ hγ) (fun _ ↦ h₀) (fun _ ↦ hadd) s (fun _ ↦ hproj) (by
      simpa only [Set.range_const] using hgen)
  exact h

include hp in
open scoped Manifold in
/-- A rank-one inclusion that is surjective on fundamental groups is
metaplectic in a path-connected double cover. A smooth factor through
the linear group would lift every rank-one loop to a closed loop.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem isMetaplecticRankOneMap_of_fundamentalGroup_surjective [PathConnectedSpace E]
    {U FS HS FE HE : Type*} [Group U]
    [NormedAddCommGroup FS] [NormedSpace ℝ FS] [TopologicalSpace HS]
    [NormedAddCommGroup FE] [NormedSpace ℝ FE] [TopologicalSpace HE]
    {IS : ModelWithCorners ℝ FS HS} {IE : ModelWithCorners ℝ FE HE}
    [ChartedSpace HS (Matrix.SpecialLinearGroup (Fin 2) ℝ)] [ChartedSpace HE E]
    (q : RealCoveringGroup.AlgebraicDoubleCover (Matrix.SpecialLinearGroup (Fin 2) ℝ) U)
    (Φ : U →* E) (φ : Matrix.SpecialLinearGroup (Fin 2) ℝ →* G)
    (hd : C.proj.comp Φ = φ.comp q.proj) (hφ : Continuous φ)
    (hπ : Function.Surjective (FundamentalGroup.mapOfEq ⟨φ, hφ⟩ φ.map_one)) :
    IsMetaplecticRankOneMap (IS := IS) (IE := IE) q Φ := by
  rintro ⟨Ψ, hΨ, hΨq⟩
  have he (x) : C.proj (Ψ x) = φ x := by
    obtain ⟨u, rfl⟩ := q.surjective x
    have h := DFunLike.congr_fun hΨq u
    change Ψ (q.proj u) = Φ u at h
    exact (congrArg C.proj h).trans (DFunLike.congr_fun hd u)
  obtain ⟨w, hw⟩ := exists_monodromyPerm_ne_one_of_pathConnected C hp
  obtain ⟨v, rfl⟩ := hπ w
  induction v using Path.Homotopic.Quotient.ind with
  | mk p =>
    let Γ := (p.map hΨ.continuous).cast Ψ.map_one.symm Ψ.map_one.symm
    have hloop : ((Γ.map hp.continuous).cast C.proj.map_one.symm C.proj.map_one.symm) =
        (p.map hφ).cast φ.map_one.symm φ.map_one.symm := by
      apply Path.ext
      funext t
      exact he (p t)
    apply hw
    rw [FundamentalGroup.mapOfEq_apply]
    change hp.monodromyPerm 1 (Path.Homotopic.Quotient.mk
      ((p.map hφ).cast φ.map_one.symm φ.map_one.symm)) = 1
    rw [← hloop]
    exact (monodromyPerm_projected_path_eq_one_iff C hp C.proj.map_one Γ).mpr rfl

end Langlands.RealCoveringGroups
