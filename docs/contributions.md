# Contributions and review

Chen Yanxi (GitHub [yxchen-leo](https://github.com/yxchen-leo)) directed the
research project, authorized this publication and its licensing terms, and
is the named author and maintainer. OpenAI Codex (`gpt-6.3-astra`) was used
extensively for this work. Its contributions included searching related
work, deriving and testing the lattice argument, developing the arithmetic
comparison and growth bound, writing the Lean and numerical code, running
checks, and preparing the manuscript and repository.

For the 20 December revision Codex also assisted with the sequence and
rank proofs, the strict comparison, the two independent calculations,
the exposition and the correspondence between statements and sources.
The determinant parametrization and initial table follow the credited
work of para1lel. See [the source record](../verification/provenance.json)
for exact inputs, including the original statement by AlfredMelson.

The checks in this release were run with AI assistance. There is no claim
of independent human verification, peer review or established publication
priority. Two implementations of a computation still share the underlying
mathematical specification. In particular, the Lean kernel checks the
listed results and the conditional implication. The paper provides the
unbounded geometric and analytic arguments.

[HISTORY.md](../HISTORY.md) records the original problem, earlier computations
and related Lean contributions. [NOTICE](../NOTICE) describes the software
attributions and the separate rights in the paper.
