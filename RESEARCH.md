# Research and publication notes

Literature screen conducted 14 December 2026, Guatemala time. This is a record of the sources checked and the limits of that search.

## Choice of problem

The two main case studies of [the author’s thesis formalization](https://github.com/RudiksChess/lean_execution) are Kalmár-style propositional completeness and Quicksort correctness. The first organizes a global proof through local cases and an explicit discharge step. The second decomposes lists, tracks multiplicities and proves a specification by induction. The present problem uses both habits, especially the second. The central question becomes how to count all inputs compatible with a recursive output.

The proof is written in English for a mathematics journal. The Lean files include Spanish explanations. Representative thesis sections were the Kalmár lemma in chapter 11 and the count and permutation lemmas in chapter 12.

## Primary sources and scope

- Defant and Kravitz, [Stack-sorting for words](https://ajc.maths.uq.edu.au/pdf/77/ajc_v77_p051.pdf), *Australasian Journal of Combinatorics* 77 (2020), 51–68. Check Definition 1.1, Theorem 4.1 and Question 5.4. The [arXiv text](https://arxiv.org/pdf/1809.09158#page=21) numbers the question 6.4. Theorem 4.1 already provides the seeds used here. The contribution to evaluate is the general multiplicity-completion lemma and its Lean formalization.
- Zixuan He, [Fertility and two-pass sorting of repeated-letter words](https://doi.org/10.5281/zenodo.24665846), November 30, 2026. Section 2 counts ordered splits at maxima. Theorem 1, pp. 3–5, proves the separate spectra for words using every letter twice. This predates this manuscript.
- Defant, [Fertility numbers](https://arxiv.org/abs/1809.04421), and [Fertilitopes](https://arxiv.org/abs/2102.11836) provide the background for permutations. The case k = 1 is excluded for a substantive reason. The permutation spectrum omits some integers.
- Chen, Luo and Zhang, [A Disproof of Two Conjectures on Stack-Sorting Maps for Words](https://link.springer.com/article/10.1007/s00026-025-00791-w), *Annals of Combinatorics*. The abstract identifies the two iteration-count conjectures. These concern iteration counts, a different statistic from fertility.
- Campbell and Rampersad, [Subword enumeration up to stack-sorting equivalence](https://dmtcs.episciences.org/en/articles/18117), *Discrete Mathematics & Theoretical Computer Science* 28:3 (2026), and [preprint](https://arxiv.org/abs/2604.25811). Their subword problem concerns output equivalence classes within specified words. The question here counts all preimages of a prescribed target.
- Khan, [Stack Sorting on Words with Bounded-Repetition](https://arxiv.org/abs/2609.05681). The bound in this title concerns repeated letters on the stack. The condition here fixes multiplicities in the whole target word.

## Search limits

Searches paired both question numbers with the authors, hare, tortoise, fertility, preimages, 2-uniform words and stack sorting. A supplementary screen of the [OpenAlex citation list](https://api.openalex.org/works?filter=cites:W2893279753&select=title,doi) returned 11 titles. This index is incomplete. Title searches found additional material. A subsequent OpenAlex search combining stack-sorting, tortoise and preimages identified He’s earlier solution. Priority for the general k result remains unconfirmed. MathSciNet, zbMATH, unindexed manuscripts and private correspondence have not been comprehensively checked.

## Scope and reproducibility

The manuscript is a preprint. Section 2 identifies the first-maximum and last-maximum recursions with the published definitions. The Lean development proves the spectrum theorem for the corresponding functions. Section 5 gives the size bound and joint-axis corollary as written proofs. The accompanying Python program checks finite instances independently.

OpenAI Codex assisted with literature screening, proposed the construction, drafted the exposition and generated the Lean proofs and Python tests. The software checks do not establish novelty or peer review.

The remaining mathematical question suggested here is to characterize attainable pairs with both entries positive. The two coordinate axes follow from Corollary 6. No claim about the status of this follow-up question is intended.
