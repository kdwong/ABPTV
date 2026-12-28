---
id: reductive_groups.etale_isogeny_center
title: Centers and surjective étale homomorphisms
kind: theorem
status: proved
primary_topic: AlgebraicGroups.ReductiveGroups
topics:
- AlgebraicGroups.ReductiveGroups
uses:
- reductive_groups.etale_central_isogeny
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.ReductiveGroups.EtaleCentralIsogeny
  declarations:
  - Langlands.ReductiveGroups.mem_center_comp_toUnit_of_mem_center
  - Langlands.ReductiveGroups.map_center_of_etale_surjective
  - Langlands.ReductiveGroups.isIso_of_etale_of_card_center_le
  - Langlands.ReductiveGroups.isIso_of_etale_of_card_center_le_of_finite
verification:
  alignment: pending
---

# Centers and surjective étale homomorphisms

**Proposition.** Let $`k`$ be algebraically closed. A central $`k`$-point of a reduced separated algebraic group over $`k`$ remains central on points over every test scheme. Let $`f\colon G\to H`$ be a surjective étale homomorphism of affine algebraic groups over $`k`$, with $`G`$ reduced and geometrically connected. Then $`f`$ maps $`Z(G(k))`$ onto $`Z(H(k))`$. If $`Z(G(k))`$ is finite of order at most $`|Z(H(k))|`$, then $`f`$ is an isomorphism.

**Proof.** Left and right multiplication by a central $`k`$-point agree on all closed points. Reducedness and separatedness give equality of the two morphisms, which yields the assertion on test schemes.

Every $`k`$-point of $`H`$ lifts to a $`k`$-point of $`G`$, since its fiber is a nonempty scheme of finite type over $`k`$. Suppose $`x\in G(k)`$ maps into $`Z(H(k))`$. Composing left and right multiplication by $`x`$ with $`f`$ gives equal morphisms by the same closed-point argument. Their equalizer in $`G`$ is open and closed by the diagonal criterion for a separated étale morphism. It contains the identity, so connectedness gives equality everywhere. Hence $`x`$ is central. Surjectivity on points also gives $`f(Z(G(k)))\subseteq Z(H(k))`$.

The surjection of centers gives finiteness of the target center from
finiteness of the source center. The comparison of orders may therefore
use this finiteness. Under the order bound, the map of centers is
bijective. Its kernel is trivial, and every point of the kernel of $`f`$
is central by the preceding argument. The open diagonal of $`f`$ in
$`G\times_HG`$ contains every closed point and is therefore surjective.
Thus $`f`$ is a faithfully flat monomorphism, hence an isomorphism.
$`\square`$
