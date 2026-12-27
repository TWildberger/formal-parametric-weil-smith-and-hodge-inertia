# Parametric CM/QM Weil-Lattice Smith Normal Form Saturation Indices & Hodge–Riemann Lorentzian Inertia Separation

Choice-free, zero-Mathlib (`pure Init`) **Lean `v4.36.0`** formalization (`Palomar v0.4` `module` layout) verifying **14 theorems** across **7 independent Lean 4 kernels** (`lean`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `lean4lean`, `nanoda_bin`, `con-leche --verified`, `con-ron --verified`) with `[propext, Quot.sound]` as maximum axioms (`0 sorry` in `Solution.lean`, `0 Classical.choice`, `0 native_decide`, `0` transitive `Nat.sub`).

## Highlights
- **Intrinsic Exterior-Algebra Cauchy–Binet & Smith Index Certification (`certified_index`):** Defines `latticeIndex C` intrinsically via the greatest common divisor of all full-rank $r \times r$ exterior minors of $C$ and proves that any unimodular Smith certificate $U C V = \operatorname{diag}(d_1 \mid \dots \mid d_r)$ ($\det U, \det V \in \{\pm 1\}$) certifies `latticeIndex C = d_1 * ... * d_r`, while rank-deficient factorizations force `latticeIndex C = 0`.
- **Multi-Family Concatenated Correspondence Saturation & QM $(-1)^p$ Parity Dichotomy:** Formalizes multi-family Bézout correspondence concatenation $[L : \operatorname{im}[C_1 \mid C_2]] \mid \gcd(\operatorname{idx} C_1, \operatorname{idx} C_2)$ across `70D` Abelian fourfolds (`dim 4`), `924D` Abelian sixfolds (`dim 6`, proving odd-codimension $(-1)^3 = -1$ right-quaternion obstruction and additive Deligne derivation separation of `(3,3)` from `(5,1)`), and `256`-monomial QM Abelian eightfolds (`dim 8`, where $(-1)^4 = +1$ restores an $\mathcal{O}^\times$-invariant QM Weil line).
- **`QuotientBridge.B4` Certificate Separation:** Separates rational Lorentzian $(1, -)$-signature inertia (sufficient for Hodge–Riemann reverse Cauchy–Schwarz $B(x,y)^2 \ge B(x,x) B(y,y)$ and Mason ultra-log-concavity) from unimodular $\mathrm{GL}_n(\mathbb{Z})$ diagonalizability (false on the even hyperbolic plane $H = \begin{pmatrix}0&1\\1&0\end{pmatrix}$) and asymmetric unimodular Smith Normal Form.
- **Adversarial Soundness Guards:** Rejects doubled unsaturated ambient generators $2 w_{\mathrm{re}}$ (`K41` / `k41_doubled_weil_generator_rejected`) and separates relative single-family modular non-generation (`ModularSeparator`) from global multi-family saturation.

## Build & Audit
```bash
LEAN_NUM_THREADS=2 lake build
LEAN_NUM_THREADS=2 lake env lean Audit.lean
LEAN_NUM_THREADS=2 lake env leanchecker --fresh Solution
```
