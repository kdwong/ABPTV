import LanglandsLean.RepresentationTheory.RealCoveringGroups.AdmissibleCompactMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteRepresentationIrreducibility
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteSmoothSubrepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteSubrepresentationDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraModules
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InfinitesimalCharacters
import LanglandsLean.RepresentationTheory.RealCoveringGroups.JointActionAlgebra
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# The enveloping center on a Harish-Chandra module

An operator commuting with the infinitesimal compact action commutes with
the action of the connected compact group. One proves this by applying
connected-group invariance to the graph on finite-dimensional compact
subrepresentations. A central enveloping operator is then determined by
its restriction to one finite-dimensional compact subrepresentation
containing a finite set of enveloping generators.

Home node: `unitary_shimura.distinguished_factor`.
-/

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

section CompactAction

variable {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [LieGroup I ∞ K] [T2Space K] [ConnectedSpace K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [LieGroup I ∞ K] [T2Space K]
  [ConnectedSpace K] in
private theorem isSmoothFiniteRepresentation_prod_self
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (h : Module.Finite ℂ (V × V)) :
    IsSmoothFiniteRepresentation (I := I) h (ρ.prod ρ) := by
  let := hV
  let e := (Module.finBasis ℂ V).equivFun
  have hsm := (isSmoothFiniteRepresentation_iff_contMDiff hV ρ e).mp hρ
  apply (isSmoothFiniteRepresentation_iff_contMDiff h (ρ.prod ρ) (e.prodCongr e)).mpr
  intro v
  exact (hsm v.1).prodMk_space (hsm v.2)

set_option backward.isDefEq.respectTransparency false in
/-- On a smooth locally finite representation of a connected Lie group,
an operator commuting with the compatible infinitesimal operators
commutes with the group action.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem commute_compact_of_commute_differential
    (ρ : Representation ℂ K V) (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (D : GroupLieAlgebra I K → Module.End ℂ V)
    (hcompat : ∀ (S : Subrepresentation ρ) (hS : Module.Finite ℂ S.toSubmodule)
      (_ : IsSmoothFiniteRepresentation (I := I) hS S.toRepresentation)
      (v : S.toSubmodule) (X : GroupLieAlgebra I K),
      S.toSubmodule.subtype (finiteOrbitDerivative (I := I) hS S.toRepresentation v X) =
        D X (v : V))
    (T : Module.End ℂ V) (hT : ∀ X v, T (D X v) = D X (T v)) :
    ∀ k v, T (ρ k v) = ρ k (T v) := by
  classical
  intro k v
  obtain ⟨S, hs, hS, hsm⟩ := hρ.exists_finite_subrepresentation_containing_finset {v, T v}
  let W := S.toSubmodule
  let := hS
  let τ := S.toRepresentation
  let j : W →ₗ[ℂ] V := S.toSubmodule.subtype
  let σ := τ.prod τ
  let hWW : Module.Finite ℂ (W × W) := inferInstance
  have hσ := isSmoothFiniteRepresentation_prod_self hS τ hsm hWW
  let fst : W × W →ₗ[ℂ] W := LinearMap.fst ℂ W W
  let snd : W × W →ₗ[ℂ] W := LinearMap.snd ℂ W W
  let L : W × W →ₗ[ℂ] V := T.comp (j.comp fst) - j.comp snd
  have hfst (X : GroupLieAlgebra I K) (w : W × W) :
      fst (finiteRepresentationDifferential hWW σ hσ X w) =
        finiteRepresentationDifferential hS τ hsm X (fst w) :=
    finiteRepresentationDifferential_natural_of_intertwining hS hWW τ σ hsm hσ fst
      (fun _ _ ↦ rfl) X w
  have hsnd (X : GroupLieAlgebra I K) (w : W × W) :
      snd (finiteRepresentationDifferential hWW σ hσ X w) =
        finiteRepresentationDifferential hS τ hsm X (snd w) :=
    finiteRepresentationDifferential_natural_of_intertwining hS hWW τ σ hsm hσ snd
      (fun _ _ ↦ rfl) X w
  have hD : ∀ X : GroupLieAlgebra I K, ∀ w ∈ L.ker,
      finiteRepresentationDifferential hWW σ hσ X w ∈ L.ker := by
    intro X w hw
    have he : T (j (fst w)) = j (snd w) := sub_eq_zero.mp (LinearMap.mem_ker.mp hw)
    apply LinearMap.mem_ker.mpr
    change T (j (fst (finiteRepresentationDifferential hWW σ hσ X w))) -
      j (snd (finiteRepresentationDifferential hWW σ hσ X w)) = 0
    rw [hfst, hsnd, finiteRepresentationDifferential_apply,
      finiteRepresentationDifferential_apply]
    change T (S.toSubmodule.subtype (finiteOrbitDerivative (I := I) hS τ (fst w) X)) -
      S.toSubmodule.subtype (finiteOrbitDerivative (I := I) hS τ (snd w) X) = 0
    rw [hcompat S hS hsm, hcompat S hS hsm]
    change T (D X (j (fst w))) - D X (j (snd w)) = 0
    rw [hT, he, sub_self]
  let w : W × W := (⟨v, hs v (by simp)⟩, ⟨T v, hs (T v) (by simp)⟩)
  have hw : w ∈ L.ker := LinearMap.mem_ker.mpr (sub_self _)
  have hk := submodule_invariant_of_finiteRepresentationDifferential hWW σ hσ L.ker hD k w hw
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp hk)

end CompactAction

section Enveloping

variable {E H K g V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [LieGroup I ∞ K] [T2Space K] [ConnectedSpace K]
  [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

local notation "U" => UniversalEnvelopingAlgebra ℂ g

omit [Module ℝ V] [IsScalarTower ℝ ℂ V] in
private theorem envelopingCenter_commute
    (d : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (z : (Subalgebra.center ℂ U).map (UniversalEnvelopingAlgebra.lift ℂ d))
    (a : U) : Commute (UniversalEnvelopingAlgebra.lift ℂ d a) z.val := by
  obtain ⟨u, hu, hz⟩ := z.property
  change UniversalEnvelopingAlgebra.lift ℂ d u = z.val at hz
  rw [← hz, Commute, SemiconjBy, ← map_mul, ← map_mul]
  exact congrArg _ ((Subalgebra.mem_center_iff.mp hu) a)

omit [Module ℝ V] [IsScalarTower ℝ ℂ V] in
/-- The Lie action extends to the enveloping algebra inside the algebra
generated by the compact and Lie actions.

Blueprint: unitary_shimura.distinguished_factor
-/
def jointActionEnvelopingHom (ρ : Representation ℂ K V)
    (d : g →ₗ⁅ℂ⁆ Module.End ℂ V) : U →ₐ[ℂ] jointActionAlgebra ρ d :=
  UniversalEnvelopingAlgebra.lift ℂ
    { d.toLinearMap.codRestrict (jointActionAlgebra ρ d).toSubmodule
        (fun X ↦ Algebra.subset_adjoin (Or.inr ⟨X, rfl⟩)) with
      map_lie' := fun {X Y} ↦ Subtype.ext (d.map_lie X Y) }

omit [TopologicalSpace K] [T2Space K] [ConnectedSpace K] [Module ℝ V] [IsScalarTower ℝ ℂ V] in
theorem jointActionEnvelopingHom_val (ρ : Representation ℂ K V)
    (d : g →ₗ⁅ℂ⁆ Module.End ℂ V) :
    (jointActionAlgebra ρ d).val.comp (jointActionEnvelopingHom ρ d) =
      UniversalEnvelopingAlgebra.lift ℂ d := by
  apply (UniversalEnvelopingAlgebra.lift_unique ℂ d _).mp
  funext X
  change (jointActionAlgebra ρ d).val ((UniversalEnvelopingAlgebra.lift ℂ _)
    (UniversalEnvelopingAlgebra.ι ℂ X)) = d X
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- If the Lie action is finitely generated and the compact multiplicity
spaces for finite-dimensional smooth subrepresentations are finite
dimensional, the image of the enveloping center is finite dimensional.
The compact differential is the prescribed restriction of the Lie action.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem finite_envelopingCenter_image
    (ρ : Representation ℂ K V) (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (d : g →ₗ⁅ℂ⁆ Module.End ℂ V) (hfg : IsFinitelyGeneratedLieAction d)
    (i : GroupLieAlgebra I K → g)
    (hcompat : ∀ (S : Subrepresentation ρ) (hS : Module.Finite ℂ S.toSubmodule)
      (_ : IsSmoothFiniteRepresentation (I := I) hS S.toRepresentation)
      (v : S.toSubmodule) (X : GroupLieAlgebra I K),
      S.toSubmodule.subtype (finiteOrbitDerivative (I := I) hS S.toRepresentation v X) =
        d (i X) (v : V))
    (hfinite : ∀ (S : Subrepresentation ρ) (hS : Module.Finite ℂ S.toSubmodule),
      IsSmoothFiniteRepresentation (I := I) hS S.toRepresentation →
        Module.Finite ℂ (S.toRepresentation.IntertwiningMap ρ)) :
    Module.Finite ℂ ((Subalgebra.center ℂ U).map (UniversalEnvelopingAlgebra.lift ℂ d)) := by
  classical
  let D := UniversalEnvelopingAlgebra.lift ℂ d
  let Z := (Subalgebra.center ℂ U).map D
  have hcomm (z : Z) (a : U) (v : V) : z.val (D a v) = D a (z.val v) := by
    exact DFunLike.congr_fun (envelopingCenter_commute d z a).eq.symm v
  have hcompact (z : Z) : ∀ k v, z.val (ρ k v) = ρ k (z.val v) := by
    apply commute_compact_of_commute_differential ρ hρ (fun X ↦ d (i X)) hcompat
    intro X v
    simpa only [D, UniversalEnvelopingAlgebra.lift_ι_apply] using
      hcomm z (UniversalEnvelopingAlgebra.ι ℂ (i X)) v
  let : Module U V := Module.compHom V D.toRingHom
  let : Module.Finite U V := hfg
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := U) (M := V)
  obtain ⟨S, hcontains, hS, hsm⟩ := hρ.exists_finite_subrepresentation_containing_finset s
  let := hfinite S hS hsm
  let F : Z →ₗ[ℂ] S.toRepresentation.IntertwiningMap ρ :=
    { toFun := fun z ↦ ⟨z.val.comp S.toSubmodule.subtype, fun k ↦ by
        apply LinearMap.ext
        intro x
        exact hcompact z k x.val⟩
      map_add' := fun _ _ ↦ by ext x; rfl
      map_smul' := fun _ _ ↦ by ext x; rfl }
  apply Module.Finite.of_injective F
  intro z z' heq
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  have hv : v ∈ Submodule.span U (↑s : Set V) := hs.symm ▸ Submodule.mem_top
  refine Submodule.span_induction (p := fun v _ ↦ z.val v = z'.val v)
    (fun x hx ↦ ?_) (by simp) (fun x y _ _ hx hy ↦ by simp [hx, hy])
    (fun a x _ hx ↦ ?_) hv
  · exact DFunLike.congr_fun heq (⟨x, hcontains x hx⟩ : S.toSubmodule)
  · change z.val (D a x) = z'.val (D a x)
    rw [hcomm z, hcomm z', hx]

/-- If the compact action is connected and has the prescribed differential,
the image of the enveloping center maps into the center of the algebra
generated by the compact and Lie actions.

Blueprint: unitary_shimura.distinguished_factor
-/
def envelopingCenter_image_to_jointActionCenter
    (ρ : Representation ℂ K V) (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (d : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (i : GroupLieAlgebra I K → g)
    (hcompat : ∀ (S : Subrepresentation ρ) (hS : Module.Finite ℂ S.toSubmodule)
      (_ : IsSmoothFiniteRepresentation (I := I) hS S.toRepresentation)
      (v : S.toSubmodule) (X : GroupLieAlgebra I K),
      S.toSubmodule.subtype (finiteOrbitDerivative (I := I) hS S.toRepresentation v X) =
        d (i X) (v : V)) :
    (Subalgebra.center ℂ U).map (UniversalEnvelopingAlgebra.lift ℂ d) →ₐ[ℂ]
      Subalgebra.center ℂ (jointActionAlgebra ρ d) := by
  let A := jointActionAlgebra ρ d
  let D := UniversalEnvelopingAlgebra.lift ℂ d
  let Z := (Subalgebra.center ℂ U).map D
  have hD := jointActionEnvelopingHom_val ρ d
  have hZA : Z ≤ A := by
    rintro _ ⟨u, _, rfl⟩
    change UniversalEnvelopingAlgebra.lift ℂ d u ∈ A
    rw [← hD]
    exact (jointActionEnvelopingHom ρ d u).property
  refine (Subalgebra.inclusion hZA).codRestrict (Subalgebra.center ℂ A) ?_
  intro z
  apply Subalgebra.mem_center_iff.mpr
  intro a
  apply Subtype.ext
  have ha : a.val ∈ Subalgebra.centralizer ℂ ({z.val} : Set (Module.End ℂ V)) := by
    apply (Algebra.adjoin_le ?_) a.property
    intro b hb
    rcases hb with ⟨k, rfl⟩ | ⟨X, rfl⟩
    · apply (Subalgebra.mem_centralizer_iff ℂ).mpr
      intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      apply LinearMap.ext
      intro v
      apply commute_compact_of_commute_differential ρ hρ (fun X ↦ d (i X)) hcompat
      intro X w
      simpa only [UniversalEnvelopingAlgebra.lift_ι_apply, Module.End.mul_apply] using
        DFunLike.congr_fun
          (envelopingCenter_commute d z (UniversalEnvelopingAlgebra.ι ℂ (i X))).eq.symm w
    · apply (Subalgebra.mem_centralizer_iff ℂ).mpr
      intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      simpa only [UniversalEnvelopingAlgebra.lift_ι_apply] using
        (envelopingCenter_commute d z (UniversalEnvelopingAlgebra.ι ℂ X)).eq.symm
  exact (((Subalgebra.mem_centralizer_iff ℂ).mp ha) z.val (Set.mem_singleton _)).symm

end Enveloping

/-- A finite-dimensional complex algebra acting through the center of an
algebra acts on each simple module by a unique complex character.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem existsUnique_character_of_finite_central_action
    {Z A W : Type*} [Ring Z] [Algebra ℂ Z] [Module.Finite ℂ Z]
    [Ring A] [Algebra ℂ A] [AddCommGroup W] [Module A W] [Module ℂ W]
    [IsScalarTower ℂ A W] [IsSimpleModule A W]
    (f : Z →ₐ[ℂ] Subalgebra.center ℂ A) :
    ∃! χ : Z →ₐ[ℂ] ℂ, ∀ z (w : W), (f z).val • w = χ z • w := by
  classical
  let F : Z →ₐ[ℂ] Module.End A W :=
    { toFun := fun z ↦ Module.End.smulLeft (f z).val (f z).property
      map_one' := LinearMap.ext fun w ↦ by simp [Module.End.smulLeft]
      map_mul' := fun x y ↦ LinearMap.ext fun w ↦ by
        change (f (x * y)).val • w = (f x).val • ((f y).val • w)
        have h : f (x * y) = f x * f y := map_mul f x y
        rw [h]
        exact mul_smul _ _ _
      map_zero' := LinearMap.ext fun w ↦ by simp [Module.End.smulLeft]
      map_add' := fun x y ↦ LinearMap.ext fun w ↦ by
        simp [Module.End.smulLeft, add_smul]
      commutes' := fun c ↦ LinearMap.ext fun w ↦ by
        change (f (algebraMap ℂ Z c)).val • w = c • w
        rw [f.commutes]
        exact algebraMap_smul A c w }
  let R := F.range
  let : Module.Finite ℂ R :=
    Module.Finite.of_surjective F.rangeRestrict.toLinearMap F.rangeRestrict_surjective
  let e : ℂ ≃ₐ[ℂ] R :=
    AlgEquiv.ofBijective (Algebra.ofId ℂ R) IsAlgClosed.algebraMap_bijective_of_isIntegral
  let χ := e.symm.toAlgHom.comp F.rangeRestrict
  have hχ (z : Z) (w : W) : (f z).val • w = χ z • w := by
    have h : e (χ z) = F.rangeRestrict z := e.apply_symm_apply _
    have he : algebraMap ℂ (Module.End A W) (χ z) = F z := congrArg Subtype.val h
    exact (DFunLike.congr_fun he w).symm
  refine ⟨χ, hχ, fun ψ hψ ↦ ?_⟩
  have := IsSimpleModule.nontrivial A W
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  ext z
  exact (smul_left_injective ℂ hw) ((hψ z w).symm.trans (hχ z w))

section InfinitesimalCharacters

variable {E H K g V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [LieGroup I ∞ K] [T2Space K] [ConnectedSpace K]
  [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

local notation "U" => UniversalEnvelopingAlgebra ℂ g

set_option backward.isDefEq.respectTransparency false in
/-- For an admissible, smooth locally finite action of a connected compact
Lie group with compatible, finitely generated Lie action, the infinitesimal
characters of all simple modules over the algebra generated by the two
actions belong to a single finite set. In particular this applies to all
simple subquotients of the original module.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_finset_infinitesimalCharacters_of_isAdmissible
    (ρ : Representation ℂ K V) (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (hAdm : IsAdmissible (I := I) ρ)
    (d : g →ₗ⁅ℂ⁆ Module.End ℂ V) (hfg : IsFinitelyGeneratedLieAction d)
    (i : GroupLieAlgebra I K → g)
    (hcompat : ∀ (S : Subrepresentation ρ) (hS : Module.Finite ℂ S.toSubmodule)
      (_ : IsSmoothFiniteRepresentation (I := I) hS S.toRepresentation)
      (v : S.toSubmodule) (X : GroupLieAlgebra I K),
      S.toSubmodule.subtype (finiteOrbitDerivative (I := I) hS S.toRepresentation v X) =
        d (i X) (v : V)) :
    ∃ s : Finset (Subalgebra.center ℂ U →ₐ[ℂ] ℂ),
      ∀ (W : Type u) [AddCommGroup W] [Module ℂ W] [Module (jointActionAlgebra ρ d) W]
        [IsScalarTower ℂ (jointActionAlgebra ρ d) W] [IsSimpleModule (jointActionAlgebra ρ d) W],
        ∃ χ ∈ s, HasInfinitesimalCharacter (jointActionModuleLieHom ρ d W) χ := by
  classical
  let D := UniversalEnvelopingAlgebra.lift ℂ d
  let Z := (Subalgebra.center ℂ U).map D
  let A := jointActionAlgebra ρ d
  let F := jointActionEnvelopingHom ρ d
  let p : Subalgebra.center ℂ U →ₐ[ℂ] Z :=
    (D.comp (Subalgebra.center ℂ U).val).codRestrict Z (fun z ↦ ⟨z.val, z.property, rfl⟩)
  let f := envelopingCenter_image_to_jointActionCenter ρ hρ d i hcompat
  let : Module.Finite ℂ Z := finite_envelopingCenter_image ρ hρ d hfg i hcompat
    (fun S hS hsm ↦ hAdm.finite_intertwiningMap hS S.toRepresentation hsm)
  let : Fintype (Z →ₐ[ℂ] ℂ) := Fintype.ofFinite _
  refine ⟨Finset.univ.image (fun χ : Z →ₐ[ℂ] ℂ ↦ χ.comp p), ?_⟩
  intro W _ _ _ _ _
  obtain ⟨χ, hχ, _⟩ := existsUnique_character_of_finite_central_action (W := W) f
  refine ⟨χ.comp p, Finset.mem_image.mpr ⟨χ, Finset.mem_univ _, rfl⟩, ?_⟩
  have hF : UniversalEnvelopingAlgebra.lift ℂ (jointActionModuleLieHom ρ d W) =
      (Algebra.lsmul ℂ ℂ W : A →ₐ[ℂ] Module.End ℂ W).comp F := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    change (UniversalEnvelopingAlgebra.lift ℂ (jointActionModuleLieHom ρ d W))
        (UniversalEnvelopingAlgebra.ι ℂ X) = Algebra.lsmul ℂ ℂ W
          ((UniversalEnvelopingAlgebra.lift ℂ _) (UniversalEnvelopingAlgebra.ι ℂ X))
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  intro z w
  have hz : (f (p z)).val = F z.val := by
    apply Subtype.ext
    change D z.val = (A.val.comp F) z.val
    exact (DFunLike.congr_fun (jointActionEnvelopingHom_val ρ d) z.val).symm
  rw [hF]
  change F z.val • w = χ (p z) • w
  rw [← hz]
  exact hχ (p z) w

end InfinitesimalCharacters

end Langlands.RealCoveringGroups
