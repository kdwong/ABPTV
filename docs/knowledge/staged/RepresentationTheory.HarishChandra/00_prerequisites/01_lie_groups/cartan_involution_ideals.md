---
id: unitary_shimura.cartan_involution_ideals
title: Cartan involutions on the original simple ideals
kind: proposition
status: staged
primary_topic: RepresentationTheory.HarishChandra
topics:
  - RepresentationTheory.HarishChandra
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.cartan_involutions
  - unitary_shimura.semisimple_root_normalization
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanInvolutionIdeals
  declarations:
    - Langlands.RealCoveringGroups.killingForm_eq_zero_of_disjoint_ideals
    - Langlands.RealCoveringGroups.cartanInvolution_mem_ideal_iff_of_isAtom
    - Langlands.RealCoveringGroups.cartanInvolution_mem_ideal_iff
    - Langlands.RealCoveringGroups.isKilling_ideal
    - Langlands.RealCoveringGroups.exists_cartanInvolution_ideal
verification: {}
---

# Cartan involutions on the original simple ideals

Let \(\mathfrak g\) be a finite-dimensional real semisimple Lie algebra,
let \(B\) be its Killing form, and let \(\theta\) be a Cartan involution.
An ideal is called simple here if it is a nonzero minimal ideal of
\(\mathfrak g\); in a semisimple Lie algebra such an ideal is a simple
Lie algebra.

**Lemma.** If \(\mathfrak i\) and \(\mathfrak j\) are ideals with
\(\mathfrak i\cap\mathfrak j=0\), then
\(B(\mathfrak i,\mathfrak j)=0\).

**Proof.** For \(X\in\mathfrak i\), \(Y\in\mathfrak j\), and
\(Z\in\mathfrak g\), the vector
\([X,[Y,Z]]\) lies in both ideals and is therefore zero. Hence
\(\operatorname{ad}X\operatorname{ad}Y=0\), whose trace is
\(B(X,Y)=0\). \(\square\)

**Proposition.** The automorphism \(\theta\) preserves every ideal of
\(\mathfrak g\). For every ideal \(\mathfrak i\), its actual
restriction \(\theta_{\mathfrak i}\) is a Cartan involution of
\(\mathfrak i\), with its intrinsic Killing form.

**Proof.** First let \(\mathfrak i\) be simple. The image
\(\theta\mathfrak i\) is again a simple ideal. If it were distinct
from \(\mathfrak i\), minimality would give zero intersection, and
the lemma would imply \(B(X,\theta X)=0\) for every
\(X\in\mathfrak i\). This contradicts
\(-B(X,\theta X)>0\) for nonzero \(X\). Thus \(\theta\) preserves
each simple ideal. Every ideal of a semisimple Lie algebra is a sum of
simple ideals, so every ideal is preserved. The restriction is involutive.
The intrinsic Killing form of an ideal is the restriction of \(B\),
and the restricted twisted form is therefore positive definite. This
proves the final assertion. \(\square\)
