---
id: unitary_shimura.lattice_radical
title: "The radical of an even lattice modulo two"
kind: lemma
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.central_cover_pairing
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 3.8 and equation (3.9), p. 708; commutator formula (3.3), p. 707
generality:
  reviewed: true
  prompt: "Are the mathematical assumptions and the scope of this proposed statement explicit?"
  verdict: "The statement retains the specified assumptions; no Lean proof or independent statement review is asserted."
tags:
  - unitary-shimura
  - abptv
---

# The radical of an even lattice modulo two

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), [Lemma 3.8](https://doi.org/10.1090/S0894-0347-06-00530-3) and equation (3.9), p. 708; commutator formula (3.3), p. 707. The abstract even-lattice lemma isolates the lattice calculation used in [ABPTV, Lemma 3.8](https://doi.org/10.1090/S0894-0347-06-00530-3). Its application to the actual covering group additionally needs (3.3); the general lattice statement alone is not the full covering-group assertion.

Let \(L\) be a finite free \(\mathbb Z\)-module with a symmetric bilinear
form \(B:L\times L\to\mathbb Z\). Suppose \(B(x,x)\) is even for all
\(x\in L\) and the extension to \(L_{\mathbb Q}=L\otimes_{\mathbb Z}\mathbb Q\)
is nondegenerate. Define
\[
L^*=\{v\in L_{\mathbb Q}:B(v,L)\subseteq\mathbb Z\}.
\]
Reduction modulo two defines an alternating bilinear form \(\overline B\)
on the \(\mathbb F_2\)-vector space \(L/2L\). Its radical is
\[
\operatorname{rad}(\overline B)=(L\cap2L^*)/2L.
\]
If a central double cover of \(L/2L\) has commutator
\((-1)^{B(x,y)}\), the image of its center is this radical.

*Proof.* Changing \(x\) or \(y\) by an element of \(2L\) changes
\(B(x,y)\) by an even integer. Thus the reduced form is well-defined;
its diagonal vanishes by the evenness assumption. The class of \(x\in L\)
belongs to the radical if and only if \(B(x,L)\subseteq2\mathbb Z\).
This is equivalent to \(x/2\in L^*\), hence to \(x\in L\cap2L^*\).
The assertion about the center follows from
[[node:unitary_shimura.central_cover_pairing|the commutator-pairing lemma]].
\(\square\)

## Remarks

The source is [ABPTV, Lemma 3.8](https://doi.org/10.1090/S0894-0347-06-00530-3) and equation (3.9), p. 708.
For the coroot lattice, \(L^*=\Gamma(P)\) in the notation of
[[node:unitary_shimura.associated_linear_group|the associated linear group]].
The identification with the actual covering group also requires the
commutator formula (3.3), attributed there to Matsumoto; it does not follow
from the lattice lemma alone.
