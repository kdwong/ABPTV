---
id: unitary_shimura.simple_real_wall
title: A single reflected wall with its compact representative
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- harish_chandra.relative_levi_stabilizer
- harish_chandra.exist_graded_opposite
- unitary_shimura.wall_from_centralizer
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.SimpleRealWall
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.simple_real_wall
---

# A single reflected wall with its compact representative

**Proposition.** Let $`e:(\mathfrak m,C)\to(\mathfrak g,K)`$,
$`D=eJ`$ and the real and compact forms satisfy the assumptions
of [[node:harish_chandra.relative_levi_stabilizer|the wall stabilizer theorem]].
Assume the conjugate-linear map is involutive, both Lie
algebras of the ambient and Levi pairs are reductive, and the
anti-invariant centre of $`\mathfrak m`$ lies in $`J(V)+\mathrm iJ(V)`$.
Suppose $`e`$ has full compact Lie intersection and
$`e(\mathfrak m)`$ is the centralizer of every regular $`D(v)`$.
Let $`x`$ satisfy $`\gamma_i(x)>0`$ for all weight lines, and
$`Z_K(Dx)=e(C)`$. Suppose
$`\gamma_r(y)=-\gamma_r(x)`$ and $`\gamma_i(y)>0`$ for $`i\ne r`$,
and that the weight line of $`\gamma_r`$ occurs.
Let $`A,B`$ be the splittings of degrees $`Jx,Jy`$. If $`k\in K`$
fixes $`D(\ker\gamma_r)`$ pointwise, there is a wall Levi
for $`A,B`$ with parameter map $`J_{\mathbb C}`$ and form
$`(\gamma_r)_{\mathbb C}`$ whose compact image contains $`k`$.

**Proof.** Put $`o=x/\gamma_r(x)`$. Its stabilizer is unchanged
by the nonzero scalar, and $`\gamma_r(o)=1`$. Construct opposite
splittings for $`Jo`$ from the positive and negative subspaces.
The full wall stabilizer theorem gives a wall Levi pair
containing $`k`$. Apply the two inverse image theorem at the
common face point $`x+y`$. Indeed, $`\gamma_r(x+y)=0`$, whereas
every other form takes positive values on $`x,y,x+y`$.
The resulting wall retains the compact image, as required.
$`\square`$
