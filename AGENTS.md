# Agent instructions

Follow [`CONTRIBUTING.md`](CONTRIBUTING.md), the single source of contributor instructions. Read its participation policy and the sections relevant to your task before beginning work.

When writing or optimizing Lean proofs:

- Consult [`formal/TECHNIQUES.md`](formal/TECHNIQUES.md) and reuse the shared library under `formal/lean/HodgeComputer/Constructions/` whenever its hypotheses apply. You are encouraged to expose clean public interfaces or propose reusable improvements to `/formal` rather than duplicating shared machinery inside `data/<instance-id>/`.
- Follow [`formal/LEAN_GUIDELINES.md`](formal/LEAN_GUIDELINES.md) for mathematical module organization (letting mathematical structure dictate file boundaries rather than artificial memory-driven splits, while avoiding tiny stub sprawl), `.olean` bloat elimination, `decide +kernel` for heavy computational reflection, CI budget verification, and Lean 4.36 `module` / Palomar Registry readiness.
