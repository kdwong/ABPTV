# Lie algebra of the original Cartan fixed subgroup

Date: 2026-11-01.

The checked module is `LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedDifferential`. Its home node is `unitary_shimura.cartan_fixed_differential`. The statements are auxiliary Lie theory for ABPTV Definition 4.1, pp. 709-710, and the compact normalization following (4.3), p. 710; they are not separately numbered assertions in the paper.

## Mathematical scope

Let $`G`$ be a finite-dimensional Hausdorff real Lie group without boundary and let $`\theta`$ be a smooth automorphism with smooth inverse. A smooth one-parameter subgroup whose tangent generator is fixed by $`d\theta_1`$ takes values in the original fixed subgroup $`K=G^\theta`$. The proof uses uniqueness of smooth one-parameter subgroups applied to $`\theta\circ\gamma`$ and $`\gamma`$.

If the original subgroup $`K`$, with its inherited topology, has a supplied finite-dimensional Lie-group structure without boundary and smooth inclusion $`j`$, then the range of $`dj_1`$ is precisely the fixed subspace of $`d\theta_1`$.

For Ma's original central double cover $`p:\widetilde G\to G`$, the corresponding equality holds for the actual subgroup $`\widetilde K=p^{-1}(K)`$ and actual composite $`i=p\circ\mathrm{incl}`$. The assumptions are that $`\widetilde G`$ has a Hausdorff topology for which $`p`$ is a covering map, that $`\widetilde K`$ has a supplied finite-dimensional Lie-group structure without boundary on its inherited topology, and that $`i`$ is smooth. No Lie-group structure on the ambient $`\widetilde G`$, smoothness of a map into that ambient group, or differential-range equality is assumed.

The forward inclusion differentiates $`\theta\circ i=i`$. For the converse, construct the smooth one-parameter subgroup of $`G`$ with a prescribed fixed tangent generator and lift it continuously through the original covering map, based at the identity. This lift lies in the original $`\widetilde K`$. The finite kernel of $`i`$ makes its differential injective. Smooth cancellation for an injective differential, applied to the continuous lifted curve at zero, gives smoothness at zero for the supplied subgroup Lie structure. The chain rule then gives the required tangent preimage. The base-subgroup assertion is the identity-cover specialization of the same argument.

These assertions do not construct the supplied subgroup Lie structures, prove compactness, or deduce Cartan positivity from algebraic-group hypotheses. They remove the previously separate differential-range assumption once those original subgroup structures and smooth maps are supplied.

## Verification

- Exact production compilation completed with exit code 0 and no diagnostics: `C:/Users/kayue/Desktop/ABPTV/tmp/cartan-fixed-differential-production.log`.
- The three principal declarations are `smooth_oneParameter_fixed_of_mfderiv_fixed`, `range_mfderiv_preimage_cartanFixedSubgroup`, and `range_mfderiv_cartanFixedSubgroup` in namespace `Langlands.RealCoveringGroups`.
- Their `#print axioms` outputs contain only `propext`, `Classical.choice`, and `Quot.sound`: `C:/Users/kayue/Desktop/ABPTV/tmp/cartan-fixed-differential-axioms.log`.
- Full elaborated types of both range equalities were inspected. The covering assertion has no ambient covering-group manifold structure, hidden range hypothesis, or substituted subgroup.
- The module contains no `sorry`, `admit`, or axiom declaration. Each principal declaration has the matching home-node marker, and the node lists all three declarations.
- The root agent independently reviewed the continuous lifting, finite-kernel differential injectivity, smooth cancellation, and chain-rule arguments, including the base-subgroup specialization, and accepted their mathematical scope.

The node is proved with accepted statement and proof and aligned declarations. The full root-rotation theorem remains separate. No full project build, commit, or push was performed as part of this subtask.
