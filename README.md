# Stack-sorting fertilities of uniform words

**Rudik Rompich** · December 14, 2026

[Preprint PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Source ZIP](paper/arxiv-source.zip) · [Final Lean theorem](Fertility/Function.lean) · [Literature and publication notes](RESEARCH.md)

**Preprint.** For each of the hare and tortoise stack-sorting maps, each integer k ≥ 2 and each integer f ≥ 0, there exists a word with exactly f distinct preimages in which each letter present occurs exactly k times. The target may depend on the chosen map.

[Zixuan He, Theorem 1](https://doi.org/10.5281/zenodo.24665846) already answered the 2-uniform case of Defant and Kravitz, [Question 5.4 in the journal, p. 65](https://ajc.maths.uq.edu.au/pdf/77/ajc_v77_p051.pdf#page=15), numbered [6.4 in the preprint](https://arxiv.org/pdf/1809.09158#page=21). The starting words are from Defant and Kravitz. This paper extends the spectrum result to every fixed k ≥ 2. The proposed contribution is a way to complete deficient multiplicities while preserving fertility. Priority and independent review remain open.

[![Verify the proof and examples](https://github.com/RudiksChess/stack-sorting-fertility/actions/workflows/check.yml/badge.svg)](https://github.com/RudiksChess/stack-sorting-fertility/actions/workflows/check.yml)

The preprint is available here on GitHub. No arXiv or journal submission is claimed. The [metadata](paper/metadata.md) and source archive are prepared for arXiv. Section 6 describes the use of OpenAI Codex.

## Why the construction works

A nonempty output ends in its largest letter. Arrange a target in blocks so that the last letter of each block exceeds all later letters. No valid factor can cross one of those endpoints. When the inverse recursion supplies exactly as many factors as blocks, all the cuts are forced, including when some factors could otherwise be empty.

For example, the seed 112 has preimages 211, 121, 112. Completing its single 2 gives the following two targets with three preimages each.

| Map | Initial extension | Final 2-uniform target |
| --- | --- | --- |
| hare | 443311255 | 66443311255277 |
| tortoise | 3311244 | 3311244255 |

## Reproduce the result

Install Lean through elan. The project pins Lean 4.29.0 and imports only the standard library. Python 3.9 or later uses only built-in modules. A TeX Live installation with pdfLaTeX builds the paper.

```sh
bash scripts/audit.sh
python3 scripts/check.py
python3 scripts/witness.py 3 -k 2 --list
python3 scripts/preprint.py
```

The preprint script packages the standalone source, extracts it into a clean directory and builds the PDF from that copy. The audit builds every Lean module, prints the dependencies of five declarations and fails on unexpected axioms. The final theorem uses propext, Classical.choice and Quot.sound. The size bound and joint-spectrum corollary in Section 5 are paper proofs. The Lean result concerns the main theorem for the functions defined via the first or last maximum. Section 2 connects those definitions to the original maps.

## Proof guide

| File | What it proves |
| --- | --- |
| [Fertility.lean](Fertility.lean) | The forced-cut argument and a general theorem about completing multiplicities |
| [Seeds](Fertility/Seeds.lean) | Starting words with each possible count, including zero, and the abstract spectrum theorem |
| [Counting](Fertility/Counting.lean) | Unique cardinality through duplicate-free lists, disjoint addition and injective products |
| [Maps](Fertility/Maps.lean) | The two recursive relations, inverse counts, both root rules and Question 5.4 |
| [Function](Fertility/Function.lean) | Existence and uniqueness of outputs, then the theorem for actual functions |

```lean
theorem uniform_spectrum (s : Mode) (k : Nat) (hk : 2 ≤ k) (f : Nat) :
    ∃ w, Uniform k w ∧ Counts (fun a => run s a = w) f
```

The executable checks compare a direct stack simulation with the complete inverse lists, including duplicate checks, on all 52,610 normalized words of lengths zero through seven per map. They also check 104 constructed cases across k = 2, 3, 4, 5 and f = 0 through 12, including examples for both axes of the joint spectrum. Enumeration is intended for small examples. The proof has no computational cutoff.
