# The Universal Orthogonal–Unitary Euler-Derivative Law, $S_d$-Bi-Invariant Rank-1 Factorization, Sharp Degree-4/5 Discriminant Floors, and the Dyson $\beta$-Trichotomy for Finite Free Commutators

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

**Author:** Lluis Eriksson (`editor@airr.science`)  
**Licenses:** MIT (code, Lean proofs, certificates, scripts), CC-BY-4.0 (manuscript & figures)

## Main Results

1. **Universal $S_d$-Bi-Invariant Rank-1 Factorization (Theorem 3.3):** For *every* $S_d$-bi-invariant probability measure $\mu$ on $U(d)$ and all $d \ge 2$, every odd coefficient of $(p_A \boxminus_d^\mu p_B)(x) := \mathbb{E}_{U \sim \mu}\det(x I_d - i[A, U B U^*])$ vanishes identically, every even coefficient factorizes as $c_{2j}^\mu(A,B) = \gamma_{d,j}^\mu e_{2j}(\mathrm{Sym}(p_A)) e_{2j}(\mathrm{Sym}(p_B))$, and $p_A \boxminus_d^\mu p_B = \mathrm{Sym}(p_A) \boxtimes_d \mathrm{Sym}(p_B) \boxtimes_d z_d^\mu$.
2. **Universal Orthogonal–Unitary Euler-Derivative Law (Theorem 4.1 & Corollary 4.2):** An elementary six-line proof (rank-1 factorization + Halmos two-projection theorem + Selberg Jacobi integral, zero Weingarten calculus) proves that for all $d \ge 2$ and all $A, B \in \mathrm{Sym}_d(\mathbb{R})$,
   $$(p_A \boxminus_d^{O(d)} p_B)(x) = \frac{1}{2(d+2)}\left((d+4) + x\frac{d}{dx}\right)(p_A \boxminus_d^{U(d)} p_B)(x), \qquad \frac{c_{2j}^{O(d)}}{c_{2j}^{U(d)}} = \frac{d+2-j}{d+2}.$$
   By Rolle's theorem, $U(d)$-real-rootedness automatically implies $O(d)$-real-rootedness with strict root interlacing toward zero.
3. **Sharp Degree-4/5 Discriminant Floors & Universal $S_4$ Wall $9$ (Theorem 5.2):** Unconditional real-rootedness for $U(d), O(d)$ at $d \in \{4,5\}$ with sharp floors $\frac{1}{225}, \frac{2}{405}, \frac{25}{5184}, \frac{275}{63504}$; sharp necessary and sufficient $S_4$-bi-invariant wall $\gamma_{4,2}^\mu/(\gamma_{4,1}^\mu)^2 \le 9$, sharply separating $O(4)$ ($\frac{81}{10}$) and $U(4)$ ($\frac{135}{16}$) from the $576$-element Walsh–Hadamard ensemble $H_4$ ($\frac{27}{2} > 9$, $\Delta = -\frac{128}{9} < 0$).
4. **Dyson $\beta$-Trichotomy & Symplectic $\mathrm{Sp}(m)$ Kramers-Variance Shattering (Theorem 6.1):** Complexified $\mathrm{Sp}(m)$ commutators shatter real-rootedness for every $m \ge 2$ via Kramers degeneracy ($\Delta = -4\mathrm{Var}(Y) < 0$; at $m=2$, $x^4 - \frac{32}{5}x^2 + \frac{384}{35}$, $\Delta = -\frac{512}{175}$), contrasting sharply with the super-unitary Kramers-reduced $\beta=4$ Selberg multiplier $\prod_{k=0}^{j-1}\frac{2(m+1-k)}{2(m-k)+1} > 1$ and all-$\beta > 0$ degree-4 discriminant ratio $\frac{6\beta+4}{6\beta+3} > 1$.

## Verification & Reproducibility

- **Lean 4.36.0 (`lean/CommutatorEuler.lean`):** 28 zero-import constructive theorems (`lean -DwarningAsError=true lean/CommutatorEuler.lean`, `0 sorry`, `0 Classical.choice`, only `[propext, Quot.sound]` or `[]`).
- **Exact-$\mathbb{Q}$ Zero-Float Verifier (`python/verify_zero_float.py`):** Pure Python stdlib (`int`, `fractions.Fraction`), AST-audited (`0` float literals, `0 float()`, `0 /`, `0 **`, `0 limit_denominator`), producing 16 canonical certificates (`certificates/C01.json`–`C16.json`) + `certificates/MANIFEST.json`.
- **Adversarial Test Suite (`tests/test_adversarial.py`):** `79/79` `pytest` checks.
- **Manuscript & Figures (`paper/main.tex`, `paper/main.pdf`, `scripts/generate_figures.py`):** 3 publication-grade 300-DPI STIX figures.

```bash
lean -DwarningAsError=true lean/CommutatorEuler.lean
python3 python/verify_zero_float.py
pytest -v tests/test_adversarial.py
```
