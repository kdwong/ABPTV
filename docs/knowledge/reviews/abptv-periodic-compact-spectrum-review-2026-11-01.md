---
agent: independent-periodic-spectrum-reviewer
target:
  node_id: unitary_shimura.periodic_compact_spectrum
  path: docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/periodic_compact_spectrum.md
decision: accepted
created_at: "2026-11-01"
inputs:
  - lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PeriodicCompactSpectrum.lean
  - docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/periodic_compact_spectrum.md
  - lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/FiniteRepresentationDifferential.lean
  - lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/RootRotations.lean
semantic_audit:
  formal_core: pass
  non_descriptive: pass
  dependency_grounding: pass
  source_reference: pass
  lean_link_vs_alignment: pass
generality:
  reviewed: true
  prompt: "Does the theorem concern the actual representation differential and an actual proved period, without assuming unitarity, an independent infinitesimal action, or the desired spectral conclusion?"
  verdict: "Yes. The period is an explicit hypothesis. The result is valid even for a charted group with the stated smooth representation and smooth one-parameter curve; smoothness of the group operations is unnecessary in the proof. The stated Lie-group case is therefore fully covered."
---

# Independent review of the periodic spectral theorem

The three principal declarations are accepted as the stated periodicity
theorem and its two corollaries. This recommendation concerns the proper
constituent theorem. It does not certify the existence or the periods of
normalized rank-one rotations, and it does not admit the staged node.

The source is ABPTV, the paragraph preceding Remark 4.10 on p. 712.
The node states a general consequence of a supplied positive period,
rather than replacing that hypothesis by metaplecticity. Its dependencies
provide the actual representation differential and the actual tangent
generator of the curve. Complex eigenvalues, scalar multiplication,
the derivative, and the complex exponential retain their existing
Mathlib meanings.

**Proof review.** Fix an eigenvector $`v\ne0`$ for the actual operator
$`d\mu(iX)`$, with eigenvalue $`\lambda\in\mathbb C`$. Since
$`d\mu(iX)=i\thinspace d\mu(X)`$, the actual orbit derivative satisfies
$`d\mu(X)v=-i\lambda v`$. The private theorem
`orbit_hasDerivAt_zero` obtains this derivative by the manifold chain
rule, using `finiteOrbitDerivative_map` and the actual curve derivative
`rootCompactGenerator`. It does not introduce a separate infinitesimal
representation.

The subgroup law gives
$`\mu(\gamma(s+x))v=\mu(\gamma(s))\mu(\gamma(x))v`$.
The proof transports the original representation to a finite complex
coordinate space only within the argument. The transported linear map
$`\mu(\gamma(s))`$ is continuous and complex linear. Applying this map
to the derivative at zero and translating the real parameter proves
$`f'(s)=-i\lambda f(s)`$ for the actual orbit at every real $`s`$.
No assertion that an infinitesimal operator exponentiates is assumed.

The private theorem `constant_of_linear_ode` differentiates
$`e^{i\lambda t}f(t)`$, proves that its derivative vanishes everywhere,
and uses the real mean-value theorem to conclude that it is constant.
Thus the proof obtains the actual orbit identity
$`\mu(\gamma(t))v=e^{-i\lambda t}v`$. Evaluating at the supplied period
$`T`$ gives $`e^{i\lambda T}=1`$, since $`v\ne0`$.
The existing theorem `Complex.exp_eq_one_iff` then gives
$`i\lambda T=2\pi i n`$ for some $`n\in\mathbb Z`$.
Cancellation of $`i`$ and division by the nonzero real number $`T`$
give $`\lambda=2\pi n/T`$. This also proves reality of the eigenvalue;
reality is not an additional hypothesis. The substitutions
$`T=2\pi`$ and $`T=4\pi`$ give the two stated corollaries. $`\square`$

Half-integral means membership in $`\tfrac12\mathbb Z`$, including
integers. The theorem does not assert that the numerator is odd. Neither
genuineness, irreducibility, unitarity, nor compactness of the group is
required. A stronger parity conclusion for genuine representations needs
the actual action of the distinguished kernel element and remains a
separate assertion.

The source file contains the three listed principal declarations, each
with the exact node marker. There is no `sorry`, `admit`, custom axiom,
replacement representation carrier, or supplied exponentiation formula.
The observed production artifact has timestamp 2026-11-01 14:57:37 and
size 525712 bytes. Its production compilation was reported clean by the
author. The completed imported three-declaration axiom log,
`tmp/periodic-compact-spectrum-axioms.log` outside the repository, has now
been inspected: all three declarations depend only on `propext`,
`Classical.choice`, and `Quot.sound`. No custom axiom or `sorryAx` occurs.
The author reported exit code zero for that completed check.

The bounded alignment evidence is recorded outside the repository in
`tmp/abptv-periodic-spectrum-alignment-bundle.json` and
`tmp/abptv-periodic-spectrum-alignment.yml`. Its theorem-core classification
is `aligned`; the deliberate removal of unused group smoothness hypotheses
is explained in the generality assessment above.

The deterministic knowledge check completed with zero errors and 22
warnings. Those warnings concern unrelated existing placeholders and the
uncommitted working tree. The record is
`tmp/abptv-semisimple-review-knowledge-check.log` outside the repository.

Reviewed source SHA256:
`0C3A41AA3856D40BC1B6FF5CF7A528EF5524D83E4F5F8285A51EB358D706567B`.
Reviewed node SHA256:
`94B32860DE48B5D550DABD6521E3D5FD555C29D8C3934A2A01AD965C7F53A115`.
