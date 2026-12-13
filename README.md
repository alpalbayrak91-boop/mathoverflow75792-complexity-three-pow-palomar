# MathOverflow 75792 in Lean 4: Selfridge's theorem on integer complexity (`‖3^n‖ = 3n`)

This repository contains a machine-checked Lean 4 / Mathlib proof of
**`Mathoverflow75792.complexity_three_pow`** from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/7db2ea3b91bfbd0ab620215163e6c488bbb916d5/FormalConjectures/Mathoverflow/75792.lean)
(tagged `research solved` there, with a `sorry` body):

- **`Mathoverflow75792.complexity_three_pow`**: For every positive natural number $n > 0$, the
  Mahler–Popken integer complexity of $3^n$ (the minimum number of $1$s needed to express $3^n$
  using addition and multiplication) equals $3n$.

References:
- H. Altman and J. Zelinsky, *Numbers with integer complexity close to the lower bound*, Integers
  12 (2012), #A64, [arXiv:1207.4841](https://arxiv.org/abs/1207.4841) (citing John Selfridge's 1953
  theorem).
- [MathOverflow 75792](https://mathoverflow.net/a/75792); [OEIS A005245](https://oeis.org/A005245).

## Layout

| File | Content |
|---|---|
| `Defs.lean` | shared upstream definitions (`Reachable`, `Reachable.decAux`, `Reachable.decide`, `complexity`) from `formal-conjectures` |
| `Challenge.lean` | `public import Defs` and `Mathoverflow75792.complexity_three_pow` copied verbatim from `formal-conjectures`, with `sorry` |
| `Solution.lean` | `public import Defs` and a complete proof of `Mathoverflow75792.complexity_three_pow` |
| `comparator.json` | Comparator configuration (`Mathoverflow75792.complexity_three_pow`; axioms `propext`, `Quot.sound`, `Classical.choice`) |
| `formalization.yaml` | provenance, scope, automation and fidelity metadata (v0.4) |

## Proof outline

`Solution.lean` proves `complexity (3 ^ n) = 3 * n` for `0 < n` by combining an upper bound and
Selfridge's elementary lower bound:

1. **Upper bound (`Reachable.pow`, `Reachable.complexity_le`).**
   By induction on $n \ge 1$, since $3 = 1 + 1 + 1$ is reachable in $3$ steps (`Reachable.self`),
   repeated multiplication shows `Reachable (3 ^ n) (3 * n)`, giving `complexity (3 ^ n) ≤ 3 * n`.
2. **Lower bound (`reachable_cube_le_three_pow`).**
   By structural induction on the inductive derivation `h : Reachable m k`, every reachable pair
   $(m, k)$ satisfies the pure natural-number inequality $m^3 \le 3^k$:
   - **Base case (`Reachable.one`):** $1^3 = 1 \le 3 = 3^1$.
   - **Multiplication (`Reachable.mul`):** From $m^3 \le 3^a$ and $n^3 \le 3^b$,
     $(mn)^3 = m^3 n^3 \le 3^a \cdot 3^b = 3^{a+b}$.
   - **Addition (`Reachable.add`):** By `Reachable.dec`, $m, n, a, b \ge 1$.
     - If $m \ge 2$ and $n \ge 2$, then $m + n \le mn$, so $(m + n)^3 \le (mn)^3 \le 3^{a+b}$.
     - If $m = 1$ (or symmetrically $n = 1$), `one_add_cube_le_three_pow` splits on $n$:
       - for $n = 1$: $(1 + 1)^3 = 8 \le 9 = 3^2 \le 3^{a+b}$ (since $a, b \ge 1$);
       - for $n = 2$: `two_le_of_reachable_two` shows $b \ge 2$ (using `not_reachable_zero_snd` and
         `reachable_iff_of_two_le`), so $a + b \ge 3$ and $(1 + 2)^3 = 27 = 3^3 \le 3^{a+b}$;
       - for $n \ge 3$: $(1 + n)^3 \le 3 n^3$ (as $2 n^3 - 3 n^2 - 3 n - 1 \ge 17 > 0$), so
         $(1 + n)^3 \le 3^1 \cdot n^3 \le 3^a \cdot 3^b = 3^{a+b}$.
3. **Conclusion (`complexity_three_pow`).**
   Applying `reachable_cube_le_three_pow` to `Reachable.complexity` for $m = 3^n$ gives
   $3^{3n} = (3^n)^3 \le 3^{\mathrm{complexity}(3^n)}$, hence $3n \le \mathrm{complexity}(3^n)$ by
   monotonicity of $k \mapsto 3^k$.

## Checking

```
lake exe cache get
lake build
```

Palomar's Comparator check (Lean default kernel, NanoDa, con-ron: 2,693 verified declarations)
accepts `Solution` against `Challenge` with Lean `v4.37.0-rc1` and Mathlib
`6ebcce37335bcb6bca64596e5d57bb3035648030`.

## Provenance

The Lean proof was written by an AI agent (Gemini) under the direction of the maintainer and
mechanically checked; no human has reviewed the proof line by line. See `formalization.yaml`.
Licence: Apache-2.0.
