# Independent review of reductive root rotations

Date: 2026-11-01.

Reviewed declaration: `Langlands.RealCoveringGroups.exists_reductiveRootRotation_with_sign_uniqueness`, in `LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveRootRotations`. This is an independent mathematical and scope review; the final combined compilation and declaration checks are recorded separately by the root agent.

## Statement and proof

The declaration concerns the actual tangent Lie algebra $`\mathfrak g`$ of the original real Lie group, its actual derived ideal $`\mathfrak d`$, and the original covering preimage $`\widetilde K=p^{-1}(G^\theta)`$. It assumes a central solvable radical and complements for all Lie ideals of $`\mathfrak g`$. Nondegeneracy of the Killing form on $`\mathfrak d`$ is then proved by the preceding derived-ideal theorem; nondegeneracy on all of $`\mathfrak g`$ is not assumed.

A splitting Cartan subalgebra $`\mathfrak b\subseteq\mathfrak d`$ is supplied, together with Cartan positivity of the restriction of the actual $`d\theta_1`$ to $`\mathfrak d`$ and its action by negation on $`\mathfrak b`$. The root index belongs to the existing root set of this actual derived Cartan. The declaration constructs a nonzero normalized homomorphism from the existing real matrix Lie algebra $`\mathfrak{sl}_2`$ into the original $`\mathfrak g`$. Its diagonal value is the actual derived coroot, its upper-root vector satisfies the stated $`\mathfrak b`$-weight equation, and it intertwines negative transpose with the actual $`d\theta_1`$.

The original $`\widetilde K`$, with inherited topology, is supplied with a finite-dimensional Lie-group structure without boundary; the actual composite $`i=p\circ\mathrm{incl}`$ is smooth. The original $`p`$ is a covering map. The equality between the range of $`di_1`$ and the fixed subspace of $`d\theta_1`$ is proved by `range_mfderiv_preimage_cartanFixedSubgroup`; it is not assumed. Hence the compact generator of the constructed Lie homomorphism has an actual tangent preimage in $`\widetilde K`$. The existing one-parameter theorem constructs the unique normalized smooth curve in this original subgroup. The exponential formula follows from the existing Lie-group exponential theorem.

For any other nonzero Lie homomorphism satisfying the same root equation and Cartan compatibility, canonical factorization through the actual derived ideal gives equality or negation of the compact generators. Uniqueness of one-parameter subgroups gives equality or reversal of the parameter, and evaluation at $`\pi`$ gives equality or inversion. Each inference uses the stated original maps and subgroups. No mathematical defect or circular assumption was found.

## Distinction from the full ABPTV theorem

The explicit central-radical, ideal-complement, derived-Cartan, Cartan-positivity, and subgroup Lie-structure assumptions are constituent hypotheses. This declaration does not deduce them from the split reductive algebraic-group hypotheses of ABPTV Definition 4.1. It does not assert that its derived-Cartan root index is already identified with the original algebraic split-torus root index.

The following obligations remain for the full assertion in the original algebraic-group setting.

1. Deduce the required tangent-algebra properties from the original split reductive algebraic group, construct and identify the derived Cartan from the original split torus, compare the actual algebraic roots and coroots with the derived Lie-algebra roots and coroots, and establish the relevant differential properties of the original Cartan involution. Construct the compatible Lie structures and smooth maps on the original fixed subgroup and covering preimage. Compactness, when required for compact-type assertions, is an additional conclusion to establish.
2. Construct the actual algebraic rank-one homomorphism whose differential is the normalized Lie homomorphism, and identify its diagonal restriction with the original root coroot. Equality of differentials of already supplied algebraic cocharacters can prove equality of those cocharacters; it does not construct the algebraic rank-one homomorphism or establish its algebraicity.
3. Use that algebraic comparison to obtain the original endpoint identity $`f(-I)=\alpha^\vee(-1)`$ and membership of the lifted $`\pi`$-endpoint in the original inverse image of $`M`$. Identify the constructed rotation with the image of the rank-one covering rotation and combine the already proved covering, period, square, and spectral assertions for the original root indices.

The declaration under review makes no period or endpoint-membership assertion. The full nonmetaplectic assertion is a square-one statement, not an unconditional exact-order-two statement. The metaplectic exact-order-four assertion is distinct. The full blueprint theorem must retain its staged status until the original-group comparisons and the complete assertion have been proved.
