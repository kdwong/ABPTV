---
agent: alignment-verifier
node_id: reductive_groups.central_isogeny_definition
repository: langlands
declaration: Langlands.ReductiveGroups.IsCentralIsogeny
classification: aligned
created_at: "2026-10-31T17:17:50+00:00"
---

# Lean Alignment Review: reductive_groups.central_isogeny_definition

```yaml
agent: alignment-verifier
node_id: reductive_groups.central_isogeny_definition
repository: langlands
declaration: Langlands.ReductiveGroups.IsCentralIsogeny
classification: aligned
evidence:
- markdown: A homomorphism has central kernel when its kernel on G(T) lies in the
    center of G(T) for every S-scheme T.
  lean: "HasCentralKernel quantifies T : Over S, takes the kernel of (yonedaGrp.map\
    \ f).app (op T), and compares it with Subgroup.center (T \u27F6 Scheme.asOver\
    \ G S)."
  note: The Yoneda map postcomposes points with f, and the condition tests arbitrary
    nonreduced schemes as well as ordinary field-valued points.
- markdown: A central isogeny is finite faithfully flat with central kernel, where
    faithfully flat means flat and surjective as schemes.
  lean: "IsCentralIsogeny f := IsFinite f \u2227 Flat f \u2227 Surjective f \u2227\
    \ HasCentralKernel f, with IsOver and IsMonHom hypotheses on f."
  note: The finite, flat, and scheme-surjectivity conditions appear literally; real-point
    surjectivity is not substituted.
- markdown: A smooth geometrically connected algebraic group satisfies the central-isogeny
    simple-connectedness condition when every central isogeny from another such group
    onto it is an isomorphism.
  lean: The companion IsAlgebraicallySimplyConnected uses the existing IsAlgebraicGroup
    on source and target, adds Smooth and GeometricallyConnected on both, quantifies
    their group-scheme morphisms over Spec k, and concludes IsIso f.
  note: This matches the written generic condition. Its interpretation as ordinary
    algebraic simple connectedness is restricted to semisimple groups; no generic
    semisimplicity is asserted.
risks:
- This source review does not certify compilation or axioms.
- No existence theorem for a simply connected cover, semisimple comparison theorem,
  real-point surjectivity theorem, or analytic covering result is formalized by these
  definitions.
recommendation: Accept source alignment of IsCentralIsogeny together with HasCentralKernel
  and the explicitly scoped central-isogeny simple-connectedness predicate, subject
  to separate compiler checks.
```
