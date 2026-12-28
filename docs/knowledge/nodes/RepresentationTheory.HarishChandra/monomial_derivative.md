---
id: harish_chandra.monomial_derivative
title: A first-order operator on products of generators
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.polynomial_majorant
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Asymptotics.MonomialDerivative
  declarations:
  - Langlands.HarishChandra.Jacquet.monomial_derivative
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A first-order operator on products of generators

**Lemma.** Let $`T`$ be a linear operator on a commutative complex algebra satisfying $`T(fg)=(Tf-fT1)g+fTg`$. Suppose $`T1`$ and $`Tx-xT1`$ for $`x\in S`$ have polynomial estimates of degree $`d`$ and constant $`C\ge0`$. If a seminorm $`q`$ is bounded by $`t\ge0`$ on monomials of degree at most $`m+d`$, then $`q(Tw)\le(m+1)Ct`$ for each monomial $`w`$ of degree $`m`$ in $`S`$.

**Proof.** For monomials $`u,w`$ of total degree at most $`m`$, induct on the degree of $`w`$ to bound $`q(uTw)`$ by $`(\deg w+1)Ct`$. For $`w=1`$ use the estimate for $`T1`$ with seminorm $`f\mapsto q(uf)`$. For $`w=xw'`$ the term $`u(Tx-xT1)w'`$ is bounded by $`Ct`$ by the same argument, and $`uxTw'`$ satisfies the inductive bound. $`\square`$
