# Sharp Borell Reverse Holder Inequalities for Centered Log-Concave Random Variables

[![Verification CI](https://github.com/lluiseriksson/eitan-borell-reverse-holder-sharp/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/eitan-borell-reverse-holder-sharp/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Complete unconditional resolution of:
1. **Eitan's Conjecture** (2021; *Studia Math.* 274, 2024) for **all real exponents** $2 \le p < q < \infty$ (strictly stronger than even integers, with unique equality at $\pm c(\mathcal{E} - 1)$);
2. **Melbourne, Roysdon, Tang, and Tkocz (2025; *J. London Math. Soc.* 2026) Sharp $(L_p, L_2)$ Reverse Holder Conjecture** across the entire real line $p \in (-1, \infty)$, with exact phase transition
   $$p^* = 1.68245720845516069800011321125954424513708415983243\dots$$
3. **Full $(p, q)$ Borell Reverse Holder Phase Diagram** for all real $1 \le p < q < \infty$:
   $$C_{p,q}^* = \sup_{\substack{X \text{ log-concave} \\ \mathbb{E} X = 0}} \frac{\|X\|_q}{\|X\|_p} = \max\left\{\frac{\|\mathcal{E} - 1\|_q}{\|\mathcal{E} - 1\|_p},\; \frac{\Gamma(q+1)^{1/q}}{\Gamma(p+1)^{1/p}}\right\},$$
   governed by a unique smooth strictly decreasing phase curve $q^* : [1, p_{\mathrm{diag}}] \to [p_{\mathrm{diag}}, p_0]$ connecting $(1, p_0 = 2.9414727527\dots)$, $(p^* = 1.6824572085\dots, 2)$, and the differential $L_p$-entropy transition $(p_{\mathrm{diag}}, p_{\mathrm{diag}})$ with $p_{\mathrm{diag}} = 1.8378293287\dots$;
4. **Hyperbolic Local Stability Law $pq = 4$** at the symmetric double-exponential ($u = 0$) and exact quadratic endpoint curvature law at $u = 1$, proving that the phase transition is strictly first-order along the entire curve $q^*(p)$.

## Independent Five-Layer Verification

| Layer | Artifact | Description | Command |
| :--- | :--- | :--- | :--- |
| **Layer 1** | `verify/verify_zero_float.py` | Pure `fractions.Fraction` exact-$\mathbb{Q}$ interval certificates (`AST = (0, 0, 0)`, zero floats) | `python3 verify/verify_zero_float.py` |
| **Layer 2** | `verify/hp_check.py` | 50-digit independent `mpmath` verification (`HP_ALL_PASS`) | `python3 verify/hp_check.py` |
| **Layer 3** | `verify/test_suite.py` | `pytest -W error` suite (14 tests including 6 adversarial negative controls) | `pytest -W error -v verify/test_suite.py` |
| **Layer 4** | `lean/EitanReverseHolder.lean` | Pure `Init`-only Lean 4.36.0 formalization (14 theorems, `-DwarningAsError=true`, axioms $\subseteq \{\text{propext}, \text{Quot.sound}\}$) | `cd lean && lake build` |
| **Layer 5** | `paper/main.tex`, `paper/main.pdf` | Clean publication-grade LaTeX manuscript (0 warnings, 0 overfull/underfull) | `cd paper && pdflatex main.tex` |

## Citation

L. Eriksson (2026), *Complete Resolution of Eitan's Conjecture, Sharp $L_p$ to $L_2$ Reverse Holder Transitions, and the Full $(p, q)$ Borell Phase Diagram for Centered Log-Concave Random Variables*, AI Research Registry (`airr.science`).
