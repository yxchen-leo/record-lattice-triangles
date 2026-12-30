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

For the 24 December revision, OpenAI Codex (`gpt-6.3-astra`) developed the
Lean proofs of the outstanding geometric and analytic estimates, the
certified finite sieve, the unconditional conclusions and the accompanying
programs and text. The two arithmetic tests at 189 and 315 use the exact
correction H. Interval endpoints are selected by a program and checked
in the proof.

For the 31 December revision, OpenAI Codex (`gpt-6.3-astra`) developed the
formal corner, gain, divisibility and density arguments, adapted the
determinant parametrization to a proved executable enumeration, and
prepared the revised figures, computations, source checks and documentation.
The uniform result for every permitted divisor and the inclusive
record-count bound are stated separately in [Section 7](../paper/sections/07-divisibility.tex).

The checks in this revision were run with AI assistance. There is no claim
of independent human verification, peer review or established publication
priority. Two implementations of a computation still share the underlying
mathematical specification. In particular, the Lean kernel checks the
two record conjectures and the stronger comparison over the full domain.
The growth and density results also hold in Lean. The external programs
and the printed rows are tested independently of the proof.

[HISTORY.md](../HISTORY.md) records the original problem, earlier computations
and related Lean contributions. [NOTICE](../NOTICE) describes the software
attributions and the separate rights in the paper.
