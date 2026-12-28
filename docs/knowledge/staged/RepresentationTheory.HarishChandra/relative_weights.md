---
id: harish_chandra.relative_weights
title: Relative weights of a real family
kind: definition
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.positive_part
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RelativeWeights
  declarations:
  - Langlands.HarishChandra.Parabolic.HasRelativeWeights
---

# Relative weights of a real family

**Definition.** Let $`V`$ be a real vector space, let
$`D:V\to\mathfrak g`$ be real linear and let
$`(\gamma_i)_{i\in I}`$ be real linear forms on $`V`$. Say that the
relative weights of $`D`$ lie on the lines of the $`\gamma_i`$ if
$`\mathfrak g`$ is spanned over $`\mathbb C`$ by vectors $`X`$ satisfying

$$
[D(v),X]=\lambda(v)X\qquad(v\in V),
$$

where $`\lambda=0`$ or $`\lambda=c\gamma_i`$ for some $`i\in I`$ and
$`c\in\mathbb R^\times`$.
