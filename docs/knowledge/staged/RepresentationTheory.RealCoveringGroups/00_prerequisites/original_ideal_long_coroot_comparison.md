---
id: unitary_shimura.original_ideal_long_coroot_comparison
title: Original compact long generator-coroot comparisons in an ideal
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.compact_ideal_cartan_conjugacy
  - unitary_shimura.original_ideal_split_conjugacy
  - root_data.cartan_root_pairing_transport
  - unitary_shimura.highest_weight_tested_roots
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalIdealLongCorootComparison
  declarations:
    - Langlands.RealCoveringGroups.exists_compact_ideal_conjugates_long_generator
    - Langlands.RealCoveringGroups.exists_compact_ideal_conjugates_long_noncompact_coroot
verification: {}
---

# Original compact long generator-coroot comparisons in an ideal

Use the original connected compact group \(K\), homomorphism \(p:K\to G\),
and original invariant ideal \(I\) of the compact ideal conjugacy theorem.
Assume that \(\theta_I\) is a Cartan involution. Let \(\mathfrak a\)
be the prescribed split Cartan, with its original normalized root homomorphisms
\(\phi_\alpha\), and let \(\mathfrak b\) be a prescribed fundamental
Cartan of the same ideal. Measure lengths intrinsically in this ideal.

**Theorem.** Every long split root \(\alpha\) admits a noncompact long
imaginary root \(\beta\) at \(\mathfrak b_{\mathbb C}\) and an original
\(k\in K\) such that
\[
\beta^\vee=\operatorname{Ad}(p(k))(iZ_\alpha).
\]
Conversely, suppose that the original ambient algebra is reductive with split
center and derived Cartan involution as in the ideal split conjugacy theorem.
For every noncompact long imaginary root \(\beta\) at the same prescribed
fundamental Cartan, there are an original split root \(\alpha\) and an
original \(k\in K\) such that
\[
\operatorname{Ad}(p(k))\beta^\vee=\pm iZ_\alpha.
\]
The adjoint actions in these identities are restricted from the unchanged
ambient group and are extended complex linearly.

**Proof.** The pure Lie-algebra Cayley construction for the prescribed
long split root gives a fundamental Cartan in the original ideal and a
noncompact long imaginary root whose canonical coroot is \(iZ_\alpha\).
The original compact ideal Cartan conjugacy theorem carries this Cartan to
\(\mathfrak b\). Original root-pairing transport preserves the coroot,
maximal length and noncompact sign, proving the first assertion.

For the converse, the normalized imaginary-root triple construction gives
a real \(\mathfrak{sl}_2\)-triple \((H,X,Y)\) in the original ideal,
with \(H\) anti-fixed, \(\theta_I X=-Y\), and
\(\beta^\vee=i(X-Y)\). Longness implies that the eigenvalue-two
adjoint eigenspace of \(H\) is one-dimensional. The original compact
ideal split conjugacy theorem carries \(H\) into the prescribed split
Cartan. It transports the same triple and commutes with the involution.
The transported triple is therefore the original normalized triple of
some split root, up to simultaneous sign on the two root vectors.
Its compact generator is consequently \(\pm Z_\alpha\), proving the
second identity. \(\square\)
