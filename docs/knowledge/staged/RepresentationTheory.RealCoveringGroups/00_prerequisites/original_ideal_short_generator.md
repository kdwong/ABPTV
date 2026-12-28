---
id: unitary_shimura.original_ideal_short_generator
title: Strictly short split generators and compact imaginary coroots in an ideal
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.compact_ideal_cartan_conjugacy
  - unitary_shimura.original_ideal_compact_rotations
  - unitary_shimura.original_ideal_weyl_transport
  - unitary_shimura.compact_short_coroot_of_cayley
  - root_data.cartan_root_pairing_transport
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalIdealShortGenerator
  declarations:
    - Langlands.RealCoveringGroups.compact_ideal_short_generator_coroot_correspondence
verification: {}
---

# Strictly short split generators and compact imaginary coroots in an ideal

Let $`p:K\to G`$ be the homomorphism of the
[[node:unitary_shimura.compact_ideal_cartan_conjugacy|compact Cartan conjugacy theorem]],
with $`K`$ compact and connected. Let $`I`$ be the invariant ideal in that
theorem. Assume that $`I`$ is semisimple, with Cartan involution
$`\theta_I`$, split Cartan $`\mathfrak a`$ and fundamental Cartan
$`\mathfrak b`$. Assume that the root system of
$`\mathfrak a`$ is not of type $`G_2`$. For every split root $`\alpha`$ let
$`\phi_\alpha`$ be the normalized root homomorphism of (4.3) and put

$$
Z_\alpha=\phi_\alpha\negthinspace\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
$$

Let $`S`$ be a strongly orthogonal family of long split roots such that
the span of the $`Z_\alpha`$ for $`\alpha\in S`$ is self-centralizing in
$`I^{\theta_I}`$. Write $`\ell`$ for the canonical root length in the ideal.
A root is strictly short if some root has greater length.

**Theorem.** For each strictly short split root $`\xi`$ there exist a
compact strictly short imaginary root $`\delta`$ of $`\mathfrak b_{\mathbb C}`$
and an element $`k\in K`$ such that

$$
\ell(\delta)=\ell(\xi),\qquad
\delta^\vee=\pm\mathrm{Ad}(p(k))(iZ_\xi).
$$

Conversely, for every compact strictly short imaginary root $`\delta`$
of $`\mathfrak b_{\mathbb C}`$ there exist a split root $`\xi`$ and an
element $`k\in K`$ satisfying these two identities.

**Proof.** Fix a compact conjugacy from the simultaneous Cayley Cartan
for $`S`$ to $`\mathfrak b`$. Transport of the root pairing preserves the
coroot, the compact sign and the canonical length.

Given $`\xi`$, the short root string in a plane spanned by two members
of $`S`$ gives split roots $`\alpha,\gamma`$ with $`\ell(\alpha)=\ell(\xi)`$.
The [[node:unitary_shimura.compact_short_coroot_of_cayley|Cayley Cartan comparison]]
gives a compact imaginary root $`\beta`$ of this length with

$$
\beta^\vee=\tfrac i2[Z_\gamma,Z_\alpha].
$$

By [[node:unitary_shimura.original_ideal_weyl_transport|Weyl conjugacy]], an element
of $`K`$ carries $`Z_\xi`$ to $`\pm Z_\alpha`$. The
[[node:unitary_shimura.original_ideal_compact_rotations|compact quarter rotation]]
carries $`Z_\alpha`$ to $`\tfrac12[Z_\gamma,Z_\alpha]`$. Compose these
two conjugacies with the fixed Cartan conjugacy. The image $`\delta`$
of $`\beta`$ satisfies the required identities. Transporting a longer
root shows that $`\delta`$ is strictly short.

Conversely, pull $`\delta`$ back by the same Cartan conjugacy. The
resulting root $`\delta_0`$ is compact and strictly short. The converse
Cayley Cartan comparison gives split roots $`\xi,\gamma`$ with
$`\ell(\xi)=\ell(\delta_0)`$ and

$$
\delta_0^\vee=\pm\tfrac i2[Z_\gamma,Z_\xi],\qquad
[Z_\gamma,[Z_\gamma,Z_\xi]]=-4Z_\xi.
$$

The compact quarter rotation thus carries $`Z_\xi`$ to
$`\tfrac12[Z_\gamma,Z_\xi]`$. Composing with the fixed Cartan conjugacy
gives the assertion for $`\delta`$. $`\square`$
