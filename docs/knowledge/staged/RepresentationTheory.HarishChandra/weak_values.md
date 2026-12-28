---
id: harish_chandra.weak_values
title: A scalar weak limit on the regular intertwining line
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_limit
- harish_chandra.regular_along
- harish_chandra.regular_minors
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.WeakValues
  declarations:
  - Langlands.HarishChandra.IsRegularAlong.weak_value
---

# A scalar weak limit on the regular intertwining line

**Proposition.** Suppose that $`\pi_z,\sigma_z`$ have fixed admissible compact actions and are simple away from a countable subset on each line parallel to $`u`$. Let $`T:\pi_x\to\sigma_x`$ be regular along $`u`$. Let $`\lbrace\lambda_i\rbrace`$ be any collection of linear functionals on the target with $`\lambda_{i_0}(Tw)\ne0`$ for some $`i_0,w`$. Suppose that $`U\subset\mathbb C`$ has $`0`$ in the closure of $`U\setminus C`$ for every countable $`C`$, and that $`B(t)`$ is a compact intertwiner which intertwines the Lie actions at $`x+tu`$ for all $`t\in U`$ sufficiently close to zero. If

$$
  \lim_{t\to 0,\space t\in U}\lambda_i(B(t)v)=L(v,i)
$$

for every $`v,i`$, then there is exactly one $`c\in\mathbb C`$ with $`L(v,i)=c\lambda_i(Tv)`$ for all $`v,i`$.

**Proof.** Restrict to points of simplicity of both modules at which a regular family representing $`T`$ is defined. At most countably many parameters are lost. The scalar endomorphism theorem gives vanishing of the two-by-two minors of the two families of coefficients. Passing to the limit along the remaining parameters gives

$$
  L(v,i)\lambda_{i_0}(Tw)=\lambda_i(Tv)L(w,i_0).
$$

Division gives existence and uniqueness. $`\square`$
