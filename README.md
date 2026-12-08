# Exact Integer Depth-2 Linear Circuits for Partial Match Beyond the Fredman–Volper Barrier

**Author:** Linh V. H. Le · [1-Page Proof Overview (PDF)](proof-overview.pdf) · [Full Note (PDF)](NOTE.pdf) ([`NOTE.tex`](NOTE.tex))

In Section 12.7 of New Perspectives on Depth-2 Linear Circuits (arXiv:2612.05835), Lixi Ye asked (Question 12.28) whether the asymptotic balanced degree exponent of the partial-match seed $P_1 = \bigl(\begin{smallmatrix}1&0&1 0&1&1\end{smallmatrix}\bigr)$ under the $\EXACTZ$ model is smaller than $\gamma_{\mathrm{FV}}$ (that is, $\Gamma_{\delta}(P_1; \EXACTZ) < \gamma_{\mathrm{FV}}$), and whether Theorem 12.24 can be improved by replacing the outer superposition with ownership at the hardest query density. We answer both questions in the affirmative by showing that $\Gamma_{\delta}(P_1; \EXACTZ) \le 0.29371 < 0.2938 < \gamma_{\mathrm{FV}}$ using query-owned single-layer two-cover circuits rebalanced with two Fredman–Volper covering circuits.

## Verification

Requires [`elan`](https://github.com/leanprover/elan) (`leanprover/lean4:v4.35.0`):

```bash
lake exe cache get
lake build
```

`Challenge.lean` states the problem; `Solution.lean` proves it with zero `sorry` using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Contact & License

Contact: `vhlinhle@gmail.com` · Licensed under [Apache-2.0](LICENSE).
