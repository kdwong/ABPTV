---
agent: independent-semisimple-root-reviewer
target:
  node_id: unitary_shimura.semisimple_root_normalization
  path: docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/semisimple_root_normalization.md
decision: accepted
created_at: "2026-11-01"
inputs:
  - lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/SemisimpleRootNormalization.lean
  - docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/semisimple_root_normalization.md
  - lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/NormalizedRootHomomorphisms.lean
  - lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CartanDecomposition.lean
semantic_audit:
  formal_core: pass
  non_descriptive: pass
  dependency_grounding: pass
  source_reference: pass
  lean_link_vs_alignment: pass
generality:
  reviewed: true
  prompt: "Is the rank-one homomorphism constructed from the stated semisimple hypotheses, rather than assumed, and are all proper restrictions distinguished from the full reductive root-rotation theorem?"
  verdict: "Yes. The nondegenerate Killing form and splitting Cartan are explicit. The actual-group application also explicitly assumes negation on the Cartan, smoothness of the actual compact map, and its global differential-range equality with the fixed Lie subalgebra. These structural hypotheses are not proved here. General reductive comparison, integration, and periods remain separate."
---

# Independent review of semisimple root normalization

The ten principal declarations are accepted in the stated semisimple
scope. The review applies the five mdblueprint semantic gates and does
not admit the staged node or certify the full root-rotation theorem.
The source locator is ABPTV (4.3), pp. 710–711. The node is an explicitly
restricted algebraic constituent of that construction.

**Construction.** The source Lie algebra is the existing trace-zero
matrix Lie algebra. For an existing \(\mathfrak{sl}_2\)-triple
\((h,e,f)\), `sl2HomOfTriple` sends a trace-zero matrix \(X\) to
\(X_{00}h+X_{01}e+X_{10}f\). The trace equation determines the remaining
diagonal entry. The defining triple relations prove bracket
preservation. The three comparison lemmas give the images of the
original matrices \(H,E,F\). No replacement matrix algebra or target
bracket is introduced.

**Existence proof.** Mathlib supplies a root triple with the positive
and negative vectors in the actual opposite root spaces. Its diagonal
element is the existing canonical coroot. Since the Cartan involution
negates the given Cartan subalgebra, it carries the positive root space
to the negative root space. The latter is one dimensional under the
explicit splitting and nondegenerate-Killing hypotheses. Consequently
\(\vartheta(e)=cf\) for a real scalar \(c\).

The triple identities and invariance of the Killing form give
\(\kappa(h,h)=2\kappa(e,f)\). Cartan positivity, together with
\(\vartheta(h)=-h\), gives \(\kappa(h,h)>0\), hence
\(\kappa(e,f)>0\). Positivity of
\(-\kappa(e,\vartheta(e))\) therefore gives \(c<0\).
With \(r=\sqrt{-c}>0\), replace \(e,f\) by \(r^{-1}e,rf\).
The triple relations and diagonal element are preserved, and the
rescaled vectors satisfy
\(\vartheta(e)=-f\) and \(\vartheta(f)=-e\).
The second identity follows from involutivity. The resulting matrix
homomorphism intertwines negative transpose with \(\vartheta\).
This proves `exists_cartan_root_sl2Hom` without assuming a desired
homomorphism or a normalized root family. \(\square\)

**Canonical coroot and sign proof.** For any nonzero compatible
homomorphism, the images of the standard matrices form an actual
nonzero triple. Compatibility places the lower image in the opposite
root space, and Mathlib's coroot comparison identifies the diagonal
image with the canonical coroot. For two homomorphisms, one-dimensionality
gives a scalar \(t\) relating their positive root vectors. Compatibility
relates their negative root vectors by the same scalar. Their equal
canonical diagonal images and the bracket relation give
\(t^2h=h\). Since \(h\ne0\), one has \(t^2=1\), hence
\(t=1\) or \(t=-1\). Their compact generators, which are the actual
images of \(J=E-F\), therefore differ by at most sign. \(\square\)

The two full-scope comparisons are now public as
`cartan_root_hom_H_eq_coroot` and
`cartan_root_generator_eq_or_eq_neg`. Their promotion resolves the
initial discrepancy between the node's abstract-Lie-algebra statements
and its formerly public group-tangent specializations. Their proofs
are unchanged. Positivity is needed for the existence construction;
the comparison proofs themselves need only the stated compatibility
and Cartan-negation conditions, in the same splitting Killing scope.

**Actual-group application.** `exists_normalizedRootHom` uses
`GroupLieAlgebra IG G` and the actual `mulAutDifferential` of the
original group automorphism. It obtains the homomorphism from the
preceding construction. The compact generator is fixed by this actual
Cartan differential. The explicit global equality
\(\operatorname{range}(di_1)=\operatorname{Lie}(G)^{d\theta}\)
then proves the required compact-range membership. The proof does not
assume membership of the desired vector or existence of the desired
homomorphism. The smooth map \(i\) and the global equality concern the
original supplied carriers and differentials.

The restrictions are substantive. Nondegeneracy of the Killing form
on the entire ambient Lie algebra excludes a nonzero center. Thus the
theorem does not establish the corresponding assertion for an arbitrary
reductive Lie algebra. That extension requires the actual derived
semisimple algebra, comparison of the splitting Cartan and roots, and
compatibility with the original Cartan and compact maps. Neither
Cartan-negation nor the global fixed-space/range comparison is derived
from the original algebraic-group hypotheses in this file. Integration
to the actual rank-one groups, source-cover periods, prescribed endpoint
membership in the inverse image of \(M\), and spectral periods are not
proved by this result. The coroot obtained here is the existing
Lie-algebra coroot. Identification of an integrated diagonal group map
with the algebraic coroot cocharacter is a further comparison, not a
conclusion of the vector identity proved here.

The source contains no `sorry`, `admit`, or custom axiom. The completed
eight-declaration imported axiom log
`tmp/abptv-semisimple-root-axioms.log` outside the repository was inspected:
every listed declaration uses only `propext`, `Classical.choice`, and
`Quot.sound`. The final compilation with uniquely named local instances
was subsequently confirmed clean, with exit code zero. The semisimple
portion of `tmp/abptv-root-rotation-all36-axioms.log` has also now been
inspected: it contains all ten public declarations, including both
promoted abstract comparisons, and every axiom set is precisely
`propext`, `Classical.choice`, and `Quot.sound`. No custom axiom or
`sorryAx` occurs in these records.

A deterministic knowledge check completed with zero errors and 22
warnings concerning unrelated existing placeholders and the uncommitted
working tree. Its record is
`tmp/abptv-semisimple-review-knowledge-check.log` outside the repository.
Python-generated bounded alignment records for the two promoted
comparisons are under `tmp/abptv-semisimple-*-alignment-bundle.json`.

Reviewed source SHA256:
`DDA231C101FE1EB09ADA78CEA5FC80FB5BA15783E97886B23EEA51794730FF8F`.
Reviewed node SHA256:
`751898B13C04BFDFF42D9EECC55BB12823A4AF94A776552A7DDF9C3430721FB9`.
