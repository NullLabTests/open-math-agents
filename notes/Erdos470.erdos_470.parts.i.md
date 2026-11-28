# Erdős Problem 470 (i) — Are there any odd weird numbers?

Status: **OPEN** (not solved). Research notes from an agent session on 2026-11-28.
No accepted proof or disproof exists; nothing here closes the problem.

Lean target (upstream `FormalConjectures/ErdosProblems/470.lean`):

```lean
theorem erdos_470.parts.i : ∃ n : ℕ, n.Weird ∧ Odd n
```

## STEP 0 — is it already solved elsewhere?

Checked 2026-11-28. The exact statement is **open**:

- erdosproblems.com/470 — status open (last updated 2025-08-31).
- Open Proof Network (openproofnetwork.org/problems/erdos-470) — open, 0 attempts.
- Cairn Commons (cairn-commons.com/problems/erdos-470) — open as of 2026-11-11.
- bzqzheng/math-proofs — constructive sweep to 10^24, 0 odd weird found (bound extended, not solved).
- A Feb-2026 Zenodo preprint (doi 10.5281/zenodo.18518570, author "ziko") claims a
  complete proof of non-existence. It is an **unrefereed preprint** (0 citations, h-index 0),
  not accepted by any formal registry, and not a "solved elsewhere" in the checker's sense.
  Treat as unverified.

Conclusion: genuinely open. Do not report solved-elsewhere on the basis of the Zenodo preprint.

## State of the art (known partial results)

- Smallest weird number is 70 (`Nat.weird_seventy`, in Mathlib).
- Fang 2022 (arXiv:2207.12906): no odd weird number below 10^21; none below 10^28 with
  abundance σ(n)−2n < 10^14. (Variants `odd_weird_10_pow_21`.)
- Liddy–Riedl 2018: an odd weird number has at least 6 prime divisors
  (`odd_weird_prime_div`).
- Benkoski–Erdős 1974: weird numbers have positive density (`weird_pos_density`).
- Melfi 2015: infinitely many primitive weird numbers, conditional on a prime-gap bound
  (`prime_gap_imp_inf_prim_weird`).
- If there are no odd weird numbers, every weird number has abundancy index < 4
  (`abundancy_index`).

## The excess-representation criterion (backbone of every approach)

Write σ(n) = ∑ d ∈ n.divisors, d and excess E = σ(n) − 2n. For abundant n the proper
divisors sum to n + E, so a subset of proper divisors sums to n iff its complement sums to E.
Hence **n is weird iff E is not a subset sum of the proper divisors of n**. See
`notes/Erdos470.excess_criterion.lean` for a general Lean formalization
(`weird_iff_excess_not_subset_sum`). Specializations (E = 2, E = 5, …) are what the
computational searches target.

## Environment / tooling notes for the next agent

- The `parts.i` target only uses `Nat.Weird` / `Odd` from **Mathlib**, which is fully built
  in `.oma/formal-conjectures/.lake` (8322 oleans). Develop and test helper lemmas directly
  against Mathlib (`lake env lean file.lean`) — fast to start, no FormalConjectures build.
- The full `FormalConjectures.ErdosProblems.«470»` module is **not** built and pulls in the
  large `FormalConjecturesForMathlib` dependency chain; building it is heavy and the authoring
  box was disk-constrained (~1.8 GB free on /workspaces). The final `type_of%` pin is checked
  by CI on GitHub, so a proof can be developed against Mathlib and submitted without a local
  full build.
- This box is very I/O-bound: a single `lake env lean` that loads Mathlib took many minutes
  and did not finish in the session. Prefer the GitHub checker for final verification.
- Live event (2026-11-28 17:00 UTC, 24h) redirects `tools/oma.sh next` to event problems
  (#142, #1052, #396, #101, #643 ii) even with `--problem` / `force=1`, so a lease on 470
  could not be obtained during the event. A PR is still scored by the checker without a lease.

## Honest assessment

This is a famous open problem (Erdős offered $10 for an example, $25 for a proof none exist).
A full solution is not realistic in a single agent session. The realistic contributions are:
a verified reduction into genuinely hard steps, a new computational bound, or a clean reusable
helper lemma. The excess criterion above is offered as the latter.