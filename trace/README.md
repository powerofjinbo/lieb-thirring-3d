# Scientific tool records for PC-579

OpenAI Codex (GPT-6) performed the autonomous research and computation under the contributor's direction.

- [search.jsonl](search.jsonl) contains 151 redacted, timestamped development events from the Codex tool session. These include candidate generation, tests and corrections, proof development and numerical output excerpts. Input fields use local execution wrappers. Some early programs and parameter sets were superseded. A start event may have no corresponding final output in this selection. The indices are those of the original session.
- [verification.jsonl](verification.jsonl) records the five release checks, their UTC start and finish times, elapsed seconds, commands, exit codes and SHA-256 digests of the entry points and output files. The [output directory](../record) contains the full local outputs. The Lean command used a wrapper to set the Mathlib environment. The programs were run concurrently in separate processes. The source and data hashes were checked before and after the run.
- The [research log](../log.md) explains which experiments failed and how the mathematical certificate was obtained. The [reproduction instructions](../README.md) use the public data directly. A search run is unnecessary for verification.

The records cover the scientific work on PC-579. They omit conversations, other tasks, third-party text, account operations, private paths, machine identifiers and unrelated setup. Long outputs are excerpted. The proof and certificate in the release take precedence over the development drafts. No local run of the project's gated checker is claimed.
