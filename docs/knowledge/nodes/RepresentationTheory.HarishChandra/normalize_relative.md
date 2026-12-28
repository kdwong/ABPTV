---
id: harish_chandra.normalize_relative
title: Normalization on fixed inverse images of Levi powers
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_powers
- harish_chandra.relative_relations
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Normalization.NormalizeRelative
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.minimal_directions
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.minimal_kernel
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.normalize_relative
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Normalization on fixed inverse images of Levi powers

**Lemma.** Let $`q:V\to E`$ denote surjective evaluation. Suppose the image of the minimal nilpotent Lie algebra is spanned by positive radical directions and the lifts of Levi root vectors $`J`$. Put $`U=\ker q`$ and $`B_j=q^{-1}(J^j E)`$, where $`J^j E`$ is the span of the products of $`j`$ root operators applied to $`E`$. Then $`U`$ is stable under the minimal nilpotent Lie algebra. Fix $`S`$ complementary to $`B_{j+1}`$. Suppose a form is nonzero on $`U`$, kills $`\mathfrak u U`$ and $`U\cap\mathfrak u^{j+1}V`$, and is an eigenform on $`U`$ for a set of parabolic elements normalizing $`\mathfrak u`$. Suppose both evaluation and the form vanish on the radical applied to $`V`$. There is a nonzero extension of the restriction to $`U`$ which vanishes on $`S`$ and the radical applied to $`V`$, satisfies the same eigenvalue equations on $`B_{j+1}`$, and annihilates $`J B_j`$.

**Proof.** The span identity places $`\mathfrak u`$ in the parabolic and the lifted $`J`$ in $`\mathfrak u`$. The evaluation law gives stability of the kernel. By the formula for inverse images, $`B_r=U+\mathfrak u^r V`$. Extend the restricted form by zero on $`\mathfrak u^{j+1}V+S`$. The normalizing condition preserves $`\mathfrak u^{j+1}V`$, and every lifted root operator carries $`\mathfrak u^j V`$ into this subspace. The radical takes values in $`U`$. The assertions follow by linearity. $`\square`$
