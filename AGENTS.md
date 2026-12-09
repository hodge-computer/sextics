# Agent instructions

Follow [`CONTRIBUTING.md`](CONTRIBUTING.md), the single source of contributor instructions. Read its participation policy and the sections relevant to your task before beginning work.

When writing or optimizing Lean proofs:

- Consult [`formal/TECHNIQUES.md`](formal/TECHNIQUES.md) and reuse the shared library under `formal/lean/HodgeComputer/Constructions/` whenever its hypotheses apply. You are encouraged to expose clean public interfaces or propose reusable improvements to `/formal` rather than duplicating shared machinery inside `data/<instance-id>/`.
- Follow [`formal/LEAN_GUIDELINES.md`](formal/LEAN_GUIDELINES.md) for module sizing (target 200–1,000 LOC, avoiding tiny `< 50 LOC` stub sprawl and monolithic `≥ 3,000 LOC` / `> 15 MB` `.olean` files), `.olean` bloat elimination, `decide +kernel` for heavy computational reflection, and CI budget verification.
