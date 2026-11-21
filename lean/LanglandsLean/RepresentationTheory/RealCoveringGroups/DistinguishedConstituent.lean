import Mathlib.Order.JordanHolder
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraActionRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactMultiplicityExactness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFiniteSubrepresentations

/-!
# Selection of a composition factor

A property of submodules detected by the presence of a fixed compact type is
increasing along a composition series. Under exactness and multiplicity one,
its single transition detects the distinguished irreducible factor.
-/

namespace Langlands.RealCoveringGroups

open JordanHolderLattice

/-- An increasing property absent at the beginning and present at the end of
a composition series first holds at a unique successive factor.

Blueprint: unitary_shimura.composition_factor_multiplicity_one
-/
theorem existsUnique_compositionSeries_step {L : Type*}
    [Lattice L] [JordanHolderLattice L] (s : CompositionSeries L)
    (P : L → Prop) (hmono : Monotone P) (hfirst : ¬ P s.head) (hlast : P s.last) :
    ∃! i : Fin s.length, ¬ P (s i.castSucc) ∧ P (s i.succ) := by
  classical
  let Q : Fin (s.length + 1) → Prop := fun i ↦ P (s i)
  have hQ : ∃ i, Q i := ⟨Fin.last _, hlast⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin s.length, j.succ = Fin.find Q hQ :=
    Fin.exists_succ_eq.mpr (fun he ↦ hfirst ((Fin.find_eq_zero hQ).mp he))
  have hjQ : Q j.succ := hj.symm ▸ Fin.find_spec hQ
  have hj0 : ¬ Q j.castSucc := by
    apply Fin.find_min hQ
    rw [← hj]
    exact Fin.castSucc_lt_succ
  refine ⟨j, ⟨hj0, hjQ⟩, fun i hi ↦ ?_⟩
  apply le_antisymm
  · by_contra! h
    exact hi.1 (hmono (s.strictMono.monotone (by
      change j.val + 1 ≤ i.val
      omega)) hjQ)
  · by_contra! h
    exact hj0 (hmono (s.strictMono.monotone (by
      change i.val + 1 ≤ j.val
      omega)) hi.2)


/-- If a nonnegative integral multiplicity is one in the whole module,
additivity along a composition series forces exactly one simple factor to
have multiplicity one, and every other factor to have multiplicity zero.

Blueprint: unitary_shimura.composition_factor_multiplicity_one
-/
theorem exists_factor_of_multiplicity_one {L : Type*}
    [Lattice L] [JordanHolderLattice L] (s : CompositionSeries L)
    (m : L → ℕ) (hmono : Monotone m) (hfirst : m s.head = 0) (hlast : m s.last = 1)
    (q : Fin s.length → ℕ)
    (hadd : ∀ i, m (s i.succ) = m (s i.castSucc) + q i) :
    ∃ i, q i = 1 ∧ ∀ j ≠ i, q j = 0 := by
  obtain ⟨i, hi, huniq⟩ := existsUnique_compositionSeries_step s (fun x ↦ 0 < m x)
    (fun _ _ hxy hx ↦ hx.trans_le (hmono hxy)) (by simp [hfirst]) (by simp [hlast])
  have hbound (j : Fin s.length) : m (s j.succ) ≤ 1 := hlast ▸ hmono (s.le_last j.succ)
  refine ⟨i, ?_, fun j hj ↦ ?_⟩
  · have ha := hadd i
    have hb := hbound i
    obtain ⟨hc, hd⟩ := hi
    change ¬ 0 < m (s i.castSucc) at hc
    change 0 < m (s i.succ) at hd
    omega
  · by_contra hq
    have ha := hadd j
    have hb := hbound j
    exact hj (huniq j ⟨by omega, by omega⟩)

section CompactMultiplicity

open scoped Manifold ContDiff

variable {K U : Type*} [Group K] [AddCommGroup U] [Module ℂ U]
  {τ : Representation ℂ K U}

private theorem intertwiningMap_llcomp_injective
    {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {π : Representation ℂ K X} {ρ : Representation ℂ K Y}
    (f : π.IntertwiningMap ρ) (hf : Function.Injective f) :
    Function.Injective (Representation.IntertwiningMap.llcomp τ π ρ f) := by
  intro a b hab
  exact DFunLike.ext a b fun u ↦ hf (DFunLike.congr_fun hab u)

private theorem finrank_intertwiningMap_eq_of_bijective
    {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {π : Representation ℂ K X} {ρ : Representation ℂ K Y}
    (f : π.IntertwiningMap ρ) (hf : Function.Bijective f) :
    Module.finrank ℂ (τ.IntertwiningMap π) = Module.finrank ℂ (τ.IntertwiningMap ρ) := by
  let e := f.ofBijective hf
  let L := Representation.IntertwiningMap.llcomp τ π ρ f
  have hL : Function.Bijective L := by
    constructor
    · exact intertwiningMap_llcomp_injective f hf.1
    · intro b
      refine ⟨e.symm.toIntertwiningMap.comp b, DFunLike.ext _ _ fun u ↦ ?_⟩
      exact e.apply_symm_apply (b u)
  exact (LinearEquiv.ofBijective L hL).finrank_eq

variable {E H A V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace K] [ChartedSpace H K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  [Module ℝ U] [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
  [Ring A] [Algebra ℂ A] [AddCommGroup V] [Module ℂ V] [Module A V]
  [IsScalarTower ℂ A V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  (κ : K →* A)

private theorem finrank_intertwiningMap_submodule_add_quotient
    [Module.Finite ℂ (τ.IntertwiningMap (algebraActionRepresentation κ V))]
    (hτ : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ U) τ)
    (hV : IsSmoothLocallyFinite (I := I) (algebraActionRepresentation κ V))
    {S T : Submodule A V} (hST : S ≤ T) :
    Module.finrank ℂ (τ.IntertwiningMap (algebraActionRepresentation κ T)) =
      Module.finrank ℂ (τ.IntertwiningMap (algebraActionRepresentation κ S)) +
        Module.finrank ℂ (τ.IntertwiningMap
          (algebraActionRepresentation κ (T ⧸ S.comap T.subtype))) := by
  let : Module ℝ T := Module.restrictScalars ℝ ℂ T
  let : IsScalarTower ℝ ℂ T := IsScalarTower.restrictScalars ℝ ℂ T
  let N := S.comap T.subtype
  let q := algebraActionIntertwiner κ N.mkQ
  let j := algebraActionIntertwiner κ (Submodule.inclusion hST)
  let f : (algebraActionRepresentation κ S).IntertwiningMap q.ker.toRepresentation :=
    ⟨j.toLinearMap.codRestrict q.ker.toSubmodule (fun x ↦ by
        change N.mkQ (Submodule.inclusion hST x) = 0
        exact (Submodule.Quotient.mk_eq_zero N).2 x.property),
      fun k ↦ by
        apply LinearMap.ext
        intro x
        exact Subtype.ext (j.isIntertwining _ _ k x)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      exact Submodule.inclusion_injective hST (congrArg Subtype.val hxy)
    · intro y
      have hy : N.mkQ y.val = 0 := y.property
      have hmem : (y.val : V) ∈ S := (Submodule.Quotient.mk_eq_zero N).1 hy
      exact ⟨⟨y.val, hmem⟩, Subtype.ext (Subtype.ext rfl)⟩
  let i := algebraActionIntertwiner κ T.subtype
  let : Module.Finite ℂ (τ.IntertwiningMap (algebraActionRepresentation κ T)) :=
    Module.Finite.of_injective (Representation.IntertwiningMap.llcomp τ _ _ i)
      (intertwiningMap_llcomp_injective i Subtype.val_injective)
  have hT : IsSmoothLocallyFinite (I := I) (algebraActionRepresentation κ T) :=
    hV.of_injective i Subtype.val_injective
  exact (finrank_intertwiningMap_eq_add_of_smoothLocallyFinite hτ hT q
    N.mkQ_surjective).trans (congrArg (· + _) (finrank_intertwiningMap_eq_of_bijective f hf).symm)

/-- A compact type of multiplicity one occurs in exactly one factor of
each composition series of an algebra module, with multiplicity one in
that factor. Compact local finiteness supplies exactness at every step.

Blueprint: unitary_shimura.composition_factor_multiplicity_one
-/
theorem existsUnique_compositionSeries_factor_of_compact_multiplicity_one
    (hτ : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ U) τ)
    (hV : IsSmoothLocallyFinite (I := I) (algebraActionRepresentation κ V))
    (hmult : Module.finrank ℂ (τ.IntertwiningMap (algebraActionRepresentation κ V)) = 1)
    (s : CompositionSeries (Submodule A V)) (hbot : s.head = ⊥) (htop : s.last = ⊤) :
    let F := fun i : Fin s.length ↦
      (s i.succ) ⧸ ((s i.castSucc).comap (s i.succ).subtype)
    ∃! i : Fin s.length,
      Module.finrank ℂ (τ.IntertwiningMap (algebraActionRepresentation κ (F i))) = 1 ∧
      ∀ j ≠ i, Module.finrank ℂ (τ.IntertwiningMap (algebraActionRepresentation κ (F j))) = 0 := by
  classical
  let : Module.Finite ℂ (τ.IntertwiningMap (algebraActionRepresentation κ V)) :=
    Module.finite_of_finrank_pos (by rw [hmult]; exact Nat.zero_lt_one)
  let m := fun S : Submodule A V ↦
    Module.finrank ℂ (τ.IntertwiningMap (algebraActionRepresentation κ S))
  have hmono : Monotone m := by
    intro S T hST
    have h := finrank_intertwiningMap_submodule_add_quotient κ hτ hV hST
    change m T = m S + _ at h
    omega
  have hfirst : m s.head = 0 := by
    rw [hbot]
    let : Subsingleton (τ.IntertwiningMap (algebraActionRepresentation κ
        (⊥ : Submodule A V))) := ⟨fun a b ↦ DFunLike.ext a b fun _ ↦ Subsingleton.elim _ _⟩
    exact Module.finrank_zero_of_subsingleton
  have hlast : m s.last = 1 := by
    rw [htop]
    exact (finrank_intertwiningMap_eq_of_bijective
      (algebraActionIntertwiner κ (⊤ : Submodule A V).subtype)
      ⟨Subtype.val_injective, fun v ↦ ⟨⟨v, Submodule.mem_top⟩, rfl⟩⟩).trans hmult
  intro F
  let n := fun i : Fin s.length ↦
    Module.finrank ℂ (τ.IntertwiningMap (algebraActionRepresentation κ (F i)))
  obtain ⟨i, hi, hzero⟩ := exists_factor_of_multiplicity_one s m hmono hfirst hlast n
    (fun i ↦ finrank_intertwiningMap_submodule_add_quotient κ hτ hV (s.step i).le)
  refine ⟨i, ⟨hi, hzero⟩, fun j hj ↦ ?_⟩
  by_contra hji
  have hz := hzero j hji
  exact (Nat.zero_ne_one (hz.symm.trans hj.1)).elim

/-- A finite-dimensional smooth compact representation with finite ambient
multiplicity bounds the length of a module when it occurs in every nonzero
quotient of invariant subspaces. -/
theorem isFiniteLength_of_detecting_compact_representation
    [Module.Finite ℂ (τ.IntertwiningMap (algebraActionRepresentation κ V))]
    (hτ : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ U) τ)
    (hV : IsSmoothLocallyFinite (I := I) (algebraActionRepresentation κ V))
    (hdetect : ∀ S T : Submodule A V, S < T →
      0 < Module.finrank ℂ (τ.IntertwiningMap
        (algebraActionRepresentation κ (T ⧸ S.comap T.subtype)))) :
    IsFiniteLength A V := by
  let m (S : Submodule A V) :=
    Module.finrank ℂ (τ.IntertwiningMap (algebraActionRepresentation κ S))
  have hm : StrictMono m := by
    intro S T hST
    have h := finrank_intertwiningMap_submodule_add_quotient κ hτ hV hST.le
    have hp := hdetect S T hST
    change m T = m S + _ at h
    omega
  have hbound (S : Submodule A V) : m S ≤ m ⊤ := hm.monotone le_top
  let n (S : (Submodule A V)ᵒᵈ) := m ⊤ - m (OrderDual.ofDual S)
  have hn : StrictMono n := by
    intro S T hST
    have h := hm (show OrderDual.ofDual T < OrderDual.ofDual S from hST)
    have hb := hbound (OrderDual.ofDual S)
    change m ⊤ - m (OrderDual.ofDual S) < m ⊤ - m (OrderDual.ofDual T)
    omega
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_iff'.mpr hn.wellFoundedLT, hm.wellFoundedLT⟩

/-- A finite-dimensional smooth compact representation of finite ambient
multiplicity gives finite length if it occurs in every simple subquotient.
For a strict inclusion, a cyclic submodule generated outside the lower
submodule has a simple quotient in which that generator survives. -/
theorem isFiniteLength_of_detecting_simple_subquotients
    [Module.Finite ℂ (τ.IntertwiningMap (algebraActionRepresentation κ V))]
    (hτ : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ U) τ)
    (hV : IsSmoothLocallyFinite (I := I) (algebraActionRepresentation κ V))
    (hdetect : ∀ (P : Submodule A V) (N : Submodule A P), IsSimpleModule A (P ⧸ N) →
      ∃ f : τ.IntertwiningMap (algebraActionRepresentation κ (P ⧸ N)), f ≠ 0) :
    IsFiniteLength A V := by
  classical
  apply isFiniteLength_of_detecting_compact_representation κ hτ hV
  intro S T hST
  have hTS : ¬ T ≤ S := not_le_of_gt hST
  change ¬ ∀ v ∈ T, v ∈ S at hTS
  push Not at hTS
  obtain ⟨v, hvT, hvS⟩ := hTS
  let P := Submodule.span A ({v} : Set V)
  have hvP : v ∈ P := Submodule.subset_span (Set.mem_singleton v)
  have hPT : P ≤ T := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvT)
  let : Module.Finite A P := Module.Finite.span_of_finite A (Set.finite_singleton v)
  let N₀ := S.comap P.subtype
  have hN₀ : N₀ ≠ ⊤ := by
    intro h
    have hmem : (⟨v, hvP⟩ : P) ∈ N₀ := h ▸ Submodule.mem_top
    exact hvS hmem
  obtain ⟨N, hN, hN₀N⟩ := (eq_top_or_exists_le_coatom N₀).resolve_left hN₀
  obtain ⟨f, hf⟩ := hdetect P N (isSimpleModule_iff_isCoatom.mpr hN)
  let : Module ℝ P := Module.restrictScalars ℝ ℂ P
  let : IsScalarTower ℝ ℂ P := IsScalarTower.restrictScalars ℝ ℂ P
  have hP := hV.of_injective (algebraActionIntertwiner κ P.subtype) Subtype.val_injective
  obtain ⟨a, ha⟩ := exists_intertwining_lift_of_smoothLocallyFinite hτ hP
    (algebraActionIntertwiner κ N.mkQ) N.mkQ_surjective f
  let L := S.comap T.subtype
  let q := algebraActionIntertwiner κ L.mkQ
  let i := algebraActionIntertwiner κ (Submodule.inclusion hPT)
  let b := q.comp (i.comp a)
  have hb : b ≠ 0 := by
    intro he
    apply hf
    apply DFunLike.ext
    intro u
    have hz : L.mkQ (Submodule.inclusion hPT (a u)) = 0 := DFunLike.congr_fun he u
    have hmem : a u ∈ N₀ := (Submodule.Quotient.mk_eq_zero L).mp hz
    exact (ha u).symm.trans ((Submodule.Quotient.mk_eq_zero N).mpr (hN₀N hmem))
  let : Module ℝ T := Module.restrictScalars ℝ ℂ T
  let : IsScalarTower ℝ ℂ T := IsScalarTower.restrictScalars ℝ ℂ T
  let j := algebraActionIntertwiner κ T.subtype
  have hT := hV.of_injective j Subtype.val_injective
  let : Module.Finite ℂ (τ.IntertwiningMap (algebraActionRepresentation κ T)) :=
    Module.Finite.of_injective (Representation.IntertwiningMap.llcomp τ _ _ j)
      (intertwiningMap_llcomp_injective j Subtype.val_injective)
  let Q := Representation.IntertwiningMap.llcomp τ _ _ q
  have hQ : Function.Surjective Q := by
    intro c
    obtain ⟨c', hc'⟩ :=
      exists_intertwining_lift_of_smoothLocallyFinite hτ hT q L.mkQ_surjective c
    exact ⟨c', DFunLike.ext _ _ hc'⟩
  let : Module.Finite ℂ (τ.IntertwiningMap (algebraActionRepresentation κ (T ⧸ L))) :=
    Module.Finite.of_surjective Q hQ
  exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨b, hb⟩

end CompactMultiplicity

section NoetherianComparison

open scoped Manifold ContDiff

universe u

/-- Suppose every simple subquotient of a smooth locally finite module embeds
into a single Noetherian smooth locally finite module. If the former has
finite multiplicities for finite-dimensional smooth compact representations,
then it has finite length. The sum of the simple submodules of the Noetherian
module is generated by one finite-dimensional smooth compact representation,
which detects every simple subquotient. -/
theorem isFiniteLength_of_simple_subquotients_embed_in_noetherian
    {E H K A V : Type*} {W : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Group K] [TopologicalSpace K] [ChartedSpace H K] [IsTopologicalGroup K]
    [T2Space K] [CompactSpace K] [Ring A] [Algebra ℂ A]
    [AddCommGroup V] [Module ℂ V] [Module A V] [IsScalarTower ℂ A V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module A W] [IsScalarTower ℂ A W]
    [Module ℝ W] [IsScalarTower ℝ ℂ W] [IsNoetherian A W]
    (κ : K →* A)
    (hV : IsSmoothLocallyFinite (I := I) (algebraActionRepresentation κ V))
    (hW : IsSmoothLocallyFinite (I := I) (algebraActionRepresentation κ W))
    (hfinite : ∀ (X : Type u) [AddCommGroup X] [Module ℂ X]
      [Module ℝ X] [IsScalarTower ℝ ℂ X] [Module.Finite ℂ X]
      (σ : Representation ℂ K X),
      IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ X) σ →
      Module.Finite ℂ (σ.IntertwiningMap (algebraActionRepresentation κ V)))
    (hembed : ∀ (P : Submodule A V) (N : Submodule A P), IsSimpleModule A (P ⧸ N) →
      ∃ j : (P ⧸ N) →ₗ[A] W, Function.Injective j) :
    IsFiniteLength A V := by
  classical
  let simples : Set (Submodule A W) := {P | IsSimpleModule A P}
  let R : Submodule A W := ⨆ P ∈ simples, P
  let : IsSemisimpleModule A R :=
    isSemisimpleModule_biSup_of_isSemisimpleModule_submodule (s := simples) (p := id)
      (fun P hP ↦ by
        let : IsSimpleModule A P := hP
        change IsSemisimpleModule A P
        infer_instance)
  let : Module ℝ R := Module.restrictScalars ℝ ℂ R
  let : IsScalarTower ℝ ℂ R := IsScalarTower.restrictScalars ℝ ℂ R
  have hR := hW.of_injective (algebraActionIntertwiner κ R.subtype) Subtype.val_injective
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (⊤ : Submodule A R)
  obtain ⟨S, hcontains, hS, hsm⟩ := hR.exists_finite_subrepresentation_containing_finset s
  let := hS
  let : Module ℝ S.toSubmodule := Module.restrictScalars ℝ ℂ S.toSubmodule
  let : IsScalarTower ℝ ℂ S.toSubmodule := IsScalarTower.restrictScalars ℝ ℂ S.toSubmodule
  let := hfinite S.toSubmodule S.toRepresentation hsm
  apply isFiniteLength_of_detecting_simple_subquotients κ hsm hV
  intro P N hsimple
  let := hsimple
  obtain ⟨j, hj⟩ := hembed P N hsimple
  let B := LinearMap.range j
  let e : (P ⧸ N) ≃ₗ[A] B := LinearEquiv.ofInjective j hj
  have hB : IsSimpleModule A B := IsSimpleModule.congr e.symm
  have hBR : B ≤ R := le_iSup_of_le B (le_iSup_of_le (show B ∈ simples from hB) le_rfl)
  let i : (P ⧸ N) →ₗ[A] R := (Submodule.inclusion hBR).comp e.toLinearMap
  have hi : Function.Injective i := (Submodule.inclusion_injective hBR).comp e.injective
  obtain ⟨p, hp⟩ := IsSemisimpleModule.extension_property i hi (LinearMap.id : (P ⧸ N) →ₗ[A] _)
  let incl : S.toRepresentation.IntertwiningMap (algebraActionRepresentation κ R) :=
    ⟨S.toSubmodule.subtype, fun k ↦ by ext x; rfl⟩
  let f := (algebraActionIntertwiner κ p).comp incl
  refine ⟨f, fun hf ↦ ?_⟩
  have hker : (⊤ : Submodule A R) ≤ LinearMap.ker p := by
    rw [← hs]
    apply Submodule.span_le.mpr
    intro x hx
    exact LinearMap.mem_ker.mpr (DFunLike.congr_fun hf ⟨x, hcontains x hx⟩)
  let : Nontrivial (P ⧸ N) := IsSimpleModule.nontrivial A _
  obtain ⟨z, hz⟩ := exists_ne (0 : P ⧸ N)
  apply hz
  exact (DFunLike.congr_fun hp z).symm.trans (hker Submodule.mem_top)

end NoetherianComparison

end Langlands.RealCoveringGroups
