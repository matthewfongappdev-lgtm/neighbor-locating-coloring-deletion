# How far vertex and edge deletion can change the neighbor-locating chromatic number

Zenodo (permanent record of the note): [doi.org/10.5281/zenodo.25424143](https://doi.org/10.5281/zenodo.25424143)

Note: [PDF](paper/Fong-neighbor-locating-deletion.pdf). Lean 4 proof by Matthew Fong (Tonbridge School, Tonbridge, UK), December 2026.

**Source.** *On locating and neighbor-locating colorings of sparse graphs*, arXiv:2301.13557, §6, Question 3.

`P047.main_theorem`, for finite simple graphs: deleting one vertex changes χ_NL by some integer ≥ −1, and every integer ≥ −1 occurs; on n ≥ 3 vertices the largest increase is exactly ⌊(n−2)/2⌋; deleting one edge changes χ_NL by −1, 0, 1 or 2, and each occurs.

## What is checked

Every push runs [`.github/workflows/lean.yml`](.github/workflows/lean.yml), which builds `Problems/P047.lean` against a pinned Mathlib, confirms that it contains no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe` or `opaque`, checks that `P047.main_theorem` uses only `propext`, `Classical.choice` and `Quot.sound`, and re-checks the compiled proof with `leanchecker`.

## Build it yourself

```bash
git clone https://github.com/matthewfongappdev-lgtm/neighbor-locating-coloring-deletion
cd neighbor-locating-coloring-deletion
lake exe cache get
lake build
bash scripts/check.sh
```

Lean `v4.37.0-rc2`, Mathlib commit `bdc725ffaa1df8a7d6e06c6ea92c75b5b98ffe96`.

## How the result was found

The result was found with an automated pipeline in which large language models (OpenAI GPT and Anthropic Claude models) proposed problems, wrote proofs, reviewed each other's work and produced this Lean formalisation. The author designed the pipeline, selected the problems and made all judgement calls. No result relies on trusting a model: the theorem is machine-checked.
