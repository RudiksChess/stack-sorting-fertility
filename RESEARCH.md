# Research and publication notes

Literature screen conducted 14 December 2026, Guatemala time. This is a record of the sources checked and the limits of that search.

## Choice of problem

The two main case studies of [Rudik Rompich’s thesis](https://github.com/RudiksChess/tesis-mate) are Kalmár-style propositional completeness and Quicksort correctness. The first organizes a global proof through local cases and an explicit discharge step. The second decomposes lists, tracks multiplicities and proves a specification by induction. The present problem uses both habits, especially the second. The central question becomes how to count all inputs compatible with a recursive output.

The proof is written in English for a mathematics journal. The Lean files include Spanish explanations. Representative thesis sections were the Kalmár lemma in chapter 11 and the count and permutation lemmas in chapter 12. No thesis source was changed.

## Primary sources and scope

- Defant and Kravitz, [Stack-sorting for words](https://ajc.maths.uq.edu.au/pdf/77/ajc_v77_p051.pdf), *Australasian Journal of Combinatorics* 77 (2020), 51–68. Check Definition 1.1, Theorem 4.1 and Question 5.4. The [arXiv text](https://arxiv.org/pdf/1809.09158#page=21) numbers the question 6.4. Theorem 4.1 already provides the seeds used here. The new claim to evaluate for priority is the extension from bounded multiplicities to exactly k copies for each letter, including k = 2.
- Defant, [Fertility numbers](https://arxiv.org/abs/1809.04421), and [Fertilitopes](https://arxiv.org/abs/2102.11836) provide the background for permutations. The case k = 1 is excluded for a substantive reason. The permutation spectrum omits some integers.
- Chen, Luo and Zhang, [A Disproof of Two Conjectures on Stack-Sorting Maps for Words](https://link.springer.com/article/10.1007/s00026-025-00791-w), *Annals of Combinatorics*. The abstract identifies the two iteration-count conjectures. They would be poor choices as open problems.
- Campbell and Rampersad, [Subword enumeration up to stack-sorting equivalence](https://dmtcs.episciences.org/en/articles/18117), *Discrete Mathematics & Theoretical Computer Science* 28:3 (2026), and [preprint](https://arxiv.org/abs/2604.25811). Their subword problem concerns output equivalence classes within specified words. The question here counts all preimages of a prescribed target.
- Khan, [Stack Sorting on Words with Bounded-Repetition](https://arxiv.org/abs/2609.05681). The bound in this title concerns repeated letters on the stack. The condition here fixes multiplicities in the whole target word.

## Search limits

Searches paired both question numbers with the authors, hare, tortoise, fertility, preimages, 2-uniform words and stack sorting. A supplementary screen of the [OpenAlex citation list](https://api.openalex.org/works?filter=cites:W2893279753&select=title,doi) returned 11 titles. This index is incomplete. Title searches found additional material. No prior solution to the specific spectrum question was identified in these checks. This does not establish priority. MathSciNet, zbMATH, unindexed manuscripts and private correspondence have not been comprehensively checked.

## Publication route

1. Independently check the mathematical definitions against the journal, particularly the direction of the inequality at repeated maxima and the distinction between two separate spectra and the joint spectrum. Review the explicit fibers on page 5. The joint-axis corollary and size bound are outside the Lean theorem.
2. Repeat forward citation checks before circulation. An expert familiar with word stack sorting could check for overlapping results. Keep the attribution to Defant and Kravitz for all seed words and counts.
3. A natural first venue is the [Australasian Journal of Combinatorics](https://ajc.maths.uq.edu.au/?page=author_guidelines), where the question appeared. An arXiv preprint would fit math.CO. Confirm current submission, authorship, software and AI disclosure requirements before proceeding.
4. The draft deliberately has no byline or affiliation. No human approval of authorship is implied. AI assistance was substantial, including literature screening, discovery of the proposed construction, mathematical exposition, Lean proofs and test code. An author taking responsibility should check every argument and disclose the assistance in line with the venue's rules. No manuscript has been submitted or publicly posted.

The next mathematical question is to characterize the attainable pairs with both entries positive. The two coordinate axes follow from the paper’s corollary. No claim about the status of this follow-up question is intended.
