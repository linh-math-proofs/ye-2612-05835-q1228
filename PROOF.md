# Exact -1, 0, +1 Linear Circuits for Partial Match Below the Fredman–Volper Exponent

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/ye-2612-05835-q1228>
- **Source problem:** arXiv:2612.05835
- **Zenodo DOI:** <https://doi.org/10.5281/zenodo.24963014>
- **Palomar Registry (Lean-verified):** [PALOMAR-2026-12-19-000235](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000235&version=1)
- **Canonical files:** [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) · [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
## Abstract

We construct depth-$2$ linear circuits with entries in $\{-1, 0, +1\}$ (and $\{0, 1\}$ on the left) computing the $N$-th Kronecker power $P_1^{\otimes N}$ of the partial-match matrix $P_1 = \bigl(\begin{smallmatrix} 1 & 0 & 1 \\ 0 & 1 & 1 \end{smallmatrix}\bigr)$ with maximum input and output degree $O(N^3 2^{(47/160)N})$ along an infinite sequence of lengths $N$. Hence the asymptotic degree exponent satisfies
\[
\Gamma_\delta(P_1; \EXACT) \le \Gamma_\delta(P_1; \PMone) \le \frac{47}{160} = 0.29375 < \frac{1469}{5000} = 0.2938 < \gamma_{\mathrm{FV}},
\]
where $\gamma_{\mathrm{FV}} = 0.293815373\ldots$ is the Fredman--Volper covering exponent. This answers both parts of Question~12.28 of Lixi Ye (`arXiv:2612.05835v1`) affirmatively: exact integer circuits beat $\gamma_{\mathrm{FV}}$ across all query densities without outer orbit superposition, using only query ownership and a mirror-triangle tensor gadget.

## Introduction and Main Result

Let $P_1 = \bigl(\begin{smallmatrix} 1 & 0 & 1 \\ 0 & 1 & 1 \end{smallmatrix}\bigr)$, with rows indexed by $\{0, 1\}$ and columns by $\{0, 1, *\}$ where $*$ is a wildcard. Its $n$-th Kronecker power $P_1^{\otimes n} \in \{0, 1\}^{\{0, 1\}^n \times \{0, 1, *\}^n}$ ($n \ge 1$) is the partial-match matrix, with $(P_1^{\otimes n})_{\bx, \by} = 1$ if $x_t = y_t$ for all $t \in S(\by) = \{t \in [n] : y_t \ne *\}$ and $0$ otherwise~\cite[Definition~3.1]{Ye26b}. A depth-$2$ linear circuit computing an integer matrix $\cM \in \mathbb{Z}^{\cX \times \cY}$ is a factorization $C = (\bL, \bR)$ with $\bL \in \mathbb{Z}^{\cX \times \Mid(C)}$, $\bR \in \mathbb{Z}^{\Mid(C) \times \cY}$, and $\bL \bR = \cM$ over a finite gate set $\Mid(C)$; it belongs to the model $\EXACT$ in general, to $\PMone$ if all entries lie in $\{-1, 0, +1\}$, and to $\PAR$ if all entries lie in $\{0, 1\}$~\cite[Definitions~3.2--3.3]{Ye26b}. Writing $\degL(C, \bx) = \nnz(\bL_{\bx, *})$, $\degR(C, \by) = \nnz(\bR_{*, \by})$, $\degL(C) = \max_{\bx} \degL(C, \bx)$, $\degR(C) = \max_{\by} \degR(C, \by)$, and $\D(C) = \max\{\degL(C), \degR(C)\}$, Kronecker submultiplicativity and Fekete's lemma~\cite{Fek23} give, for $\mathscr{A} \in \{\PAR, \PMone, \EXACT\}$, the asymptotic degree exponent~\cite[Lemma~3.4]{Ye26b}
\[
\delta_{\mathscr{A}}(P_1) = \lim_{n \to \infty} \D_{\mathscr{A}}(P_1^{\otimes n})^{1/n} = \inf_{n \ge 1} \D_{\mathscr{A}}(P_1^{\otimes n})^{1/n},
\qquad
\Gamma_\delta(P_1; \mathscr{A}) = \log_2 \delta_{\mathscr{A}}(P_1),
\]
satisfying $\Gamma_\delta(P_1; \EXACT) \le \Gamma_\delta(P_1; \PMone) \le \Gamma_\delta(P_1; \PAR)$.

Fredman and Volper's superset covering~\cite{FV82} attains the exact certificate exponent $\Gamma_\delta(P_1; \OR) = \Gamma_\delta(P_1; \PAR) = \gamma_{\mathrm{FV}} = 0.293815373\ldots$, the unique positive root of $\psi(t) = (1 + t)\log_2(1 + t) - t\log_2 t = 1$, peaked at specified query density $s_{\mathrm{FV}} = \frac{1 - \gamma_{\mathrm{FV}}}{2} \approx 0.3531$, lookup fraction $b_{\mathrm{FV}} = \frac{1 + \gamma_{\mathrm{FV}}}{2} \approx 0.6469$, and critical tilt $\tau_{\mathrm{FV}} = 1/\log_2\frac{1 + \gamma_{\mathrm{FV}}}{\gamma_{\mathrm{FV}}} \approx 0.4676$~\cite[Theorem~12.4 and Corollary~12.5(1)]{Ye26b}. Previously, the best $\PMone$ upper bound was $\Gamma_\delta(P_1; \PMone) \le \frac{1}{3}$~\cite[Theorem~2.10]{Ye26a}; in $\EXACT$, Li and Ye~\cite{LY26} beat the $\OR$ sum bound $l + r \ge \frac{1}{2}$ on the half-stars slice $s = \frac{1}{2}$ near full lookup $b = 1$ using merged signed monomials with unbounded binomial integer coefficients~\cite[Theorem~12.20]{Ye26b}; and across all densities Ye broke $\gamma_{\mathrm{FV}}$ only in the support model $\SUP$ via outer orbit superposition~\cite[Theorem~12.24]{Ye26b}. This left open Question~12.28 of Ye~\cite[Section~12.7]{Ye26b}: whether $\Gamma_\delta(P_1; \EXACT) < \gamma_{\mathrm{FV}}$, and whether outer superposition can be replaced by query ownership at the hardest density.

**Theorem ({\cite[Question~12.28).** {Ye26b}}]
Let $P_1 = \bigl(\begin{smallmatrix} 1 & 0 & 1 \\ 0 & 1 & 1 \end{smallmatrix}\bigr)$, and let $\gamma_{\mathrm{FV}} = 0.293815373\ldots$ be the unique positive root of $\psi(t) = (1 + t)\log_2(1 + t) - t\log_2 t = 1$. Then
\[
\Gamma_\delta(P_1; \EXACT) \le \Gamma_\delta(P_1; \PMone) \le \frac{47}{160} = 0.29375 < \frac{1469}{5000} = 0.2938 < \gamma_{\mathrm{FV}}.
\]
In particular, both parts of Question~12.28 of~\cite{Ye26b} have an affirmative answer: query ownership alone beats $\gamma_{\mathrm{FV}}$ at the hardest query density, with circuit entries restricted to $\{-1, 0, +1\}$ (and $\{0, 1\}$ on the left).

The main observation is that at the Fredman--Volper saddle $s = s_{\mathrm{FV}}$, the lookup block $B$ already leaves a large fraction $1 - b_{\mathrm{FV}} = s_{\mathrm{FV}} \approx 0.3531$ of coordinates outside $B$ with zero specified symbols outside $B$. Perturbing directly around $(b_{\mathrm{FV}}, 0)$---letting each query own a lookup block $B$ of fraction $b = \frac{5}{8}$ and a flip mask $\bvarphi$ placing $2a = \frac{3}{200}$ balanced specified symbols on $\overline{B} = [k] \setminus B$---eliminates inner root covers, merged binomial coefficients, and orbit repair altogether. On $\overline{B}$ we tensor the elementary signed triangle $T_+$ or its $0 \leftrightarrow 1$ mirror $T_-$, routing each input string deterministically to its rarer symbol on $\overline{B}$ so that every row degree in color $j$ is capped at $\binom{|\overline{B}|/2}{j}$ without averaging. Rebalancing this circuit with two Fredman--Volper circuits across the danger band of densities and passing to $P_1^{\otimes kd}$ via a random-permutation block-balancing cover completes the proof.

\medskip
\noindent**Conventions and standard tools.**
All logarithms are base $2$, $[n] = \{1, \dots, n\}$, and $0 \log_2 0 = 0$. For $0 \le K \le N$, write $\cY_{N, K} = \{\by \in \{0, 1, *\}^N : |S(\by)| = K\}$ and $P_{N, K} = P_1^{\otimes N}[\{0, 1\}^N, \cY_{N, K}]$. For $0 \le v \le u$, set
\[
h(u, v) = u\log_2 u - v\log_2 v - (u - v)\log_2(u - v), \qquad h(x) = h(1, x),
\]
and for $s, r \in (0, 1)$ with $s + r < 1$, set $\lambda_s(r) = h(s) - h(s + r, s)$. We use three elementary facts throughout:

- *Binomial-entropy bounds:* $\frac{1}{u + 1} 2^{h(u, v)} \le \binom{u}{v} \le 2^{h(u, v)}$ for all integers $0 \le v \le u$ (from $(p + (1 - p))^u = 1$ at $p = v/u$, whose largest term is $v$).

- *Probabilistic covering*~\cite{Ste74, Lov75}: if a random draw from $\mathcal{V}$ covers each element of a finite nonempty set $\mathcal{U}$ with probability at least $q > 0$, then for any integer $M > q^{-1}\ln|\mathcal{U}|$ there exist $M$ elements of $\mathcal{V}$ covering $\mathcal{U}$, since $|\mathcal{U}|(1 - q)^M \le |\mathcal{U}| e^{-qM} < 1$.

- *Monotonicity and convexity:* $\psi'(t) = \log_2\frac{1 + t}{t} > 0$ on $(0, \infty)$ with $\psi(0^+) = 0$ and $\psi(1) = 2$. For fixed $r \in (0, 1)$, $\partial_s \lambda_s(r) = \log_2\frac{1 - s}{s + r}$ vanishes uniquely at $s = \frac{1 - r}{2}$, so $s \mapsto \lambda_s(r)$ is unimodal on $(0, 1 - r)$ with peak $\lambda_{(1 - r)/2}(r) = 1 + r - \psi(r) > 0$ (as $\frac{d}{dr}(1 + r - \psi(r)) = 1 - \log_2\frac{1 + r}{r} < 0$ on $(0, 1)$ and $2 - \psi(1) = 0$). For fixed $v > 0$, $u \mapsto h(u, v)$ is increasing ($\partial_u h(u, v) = \log_2\frac{u}{u - v} > 0$) and $u \mapsto -h(u, v)$ is strictly convex ($\partial_u^2(-h(u, v)) = \frac{v}{u(u - v)\ln 2} > 0$) on $(v, \infty)$.

A *colored circuit* $(C, \chi)$ partitions $\Mid(C)$ into finitely many color classes $\chi^{-1}(\zeta)$ ($\zeta \in \cZ$). Letting $C_\zeta$ be the subcircuit on gates of color $\zeta$ and $\cZ_{\mathrm{use}} = \{\zeta \in \cZ : \min\{\degL(C_\zeta), \degR(C_\zeta)\} \ge 1\}$, its *colored $\tau$-volume*~\cite[Definition~5.2]{Ye26b} is
\[
\Upsilon_{C, \chi}(\tau) = \sum_{\zeta \in \cZ_{\mathrm{use}}} \degL(C_\zeta)^\tau \, \degR(C_\zeta)^{1 - \tau} \qquad (\tau \in [0, 1]).
\]

## Base $\PMone$ Circuits on a Slice

We first record the finite-length degree and $\tau$-volume bounds for the Fredman--Volper circuit~\cite{FV82}, matching~\cite[Construction~12.3]{Ye26b}.

**Lemma (Fredman--Volper $\PAR$ circuit).** 
Let $1 \le K \le N - 1$, $s = K/N$, $r \in (0, 1)$, and $\beta = \min\{N, K + \lceil r N \rceil\}$. There is a $1$-color $\PAR$ (hence $\PMone$) circuit $C_{\mathrm{FV}}(N, K, r)$ computing $P_{N, K}$ with $\degR \le 2 \cdot 2^{rN}$, $\degL = 1$ if $\beta = N$, and $\degL \le (N + 1)^2 2^{\lambda_s(r) N}$ if $\beta < N$. In all cases, for every $\tau \in [0, 1]$,
\[
\Upsilon_{C_{\mathrm{FV}}(N, K, r)}(\tau) \le 2(N + 1)^2 \cdot 2^{\bigl(\tau(1 + r - \psi(r)) + (1 - \tau) r\bigr) N}.
\]

**Proof.** 
A uniform $\beta$-subset of $[N]$ contains a fixed $K$-subset with probability $q = \binom{\beta}{K}/\binom{N}{K}$. Since $\binom{N}{K} \le 2^N$ and $N \ln 2 < N$, probabilistic covering yields a family $\mathscr{B} \subseteq \binom{[N]}{\beta}$ covering $\binom{[N]}{K}$ of size $|\mathscr{B}| = 1$ when $\beta = N$, and $|\mathscr{B}| \le \lceil N q^{-1} \rceil \le (N + 1)\binom{N}{K}/\binom{\beta}{K}$ when $\beta < N$. Assigning each $\by \in \cY_{N, K}$ one owner $B(\by) \in \mathscr{B}$ with $S(\by) \subseteq B(\by)$, take middle gates $(B, \bsigma)$ ($B \in \mathscr{B}$, $\bsigma \in \{0, 1\}^B$) with $\bL_{\bx, (B, \bsigma)} = \mathbf{1}[\bx|_B = \bsigma]$ and $\bR_{(B, \bsigma), \by} = \mathbf{1}[B = B(\by),\, \bsigma \text{ matches } \by|_B]$. Then $\bL \bR = P_{N, K}$, $\degR = 2^{\beta - K} \le 2 \cdot 2^{rN}$, and $\degL = |\mathscr{B}|$. When $\beta < N$, $\beta/N \ge s + r$ and monotonicity of $u \mapsto h(u, s)$ give
\[
\frac{\binom{N}{K}}{\binom{\beta}{K}} \le (\beta + 1) 2^{(h(s) - h(\beta/N, s)) N} \le (N + 1) 2^{\lambda_s(r) N} \le (N + 1) 2^{(1 + r - \psi(r)) N}.
\]
When $\beta = N$, $\degL = 1 \le (N + 1)^2 2^{(1 + r - \psi(r)) N}$ because $1 + r - \psi(r) > 0$. Combining $\degL^\tau \degR^{1 - \tau}$ yields the stated $\tau$-volume bound.

Next comes the single new circuit gadget. To beat $\gamma_{\mathrm{FV}}$ near the critical tilt $\tau_{\mathrm{FV}} \approx 0.468$ without inner root covers or orbit repair, we let each query own a lookup set $B$ and flip mask $\bvarphi$ placing $A$ zeros and $A$ ones outside $B$, and on $\overline{B}$ we tensor two $0 \leftrightarrow 1$ mirror copies of the $2 \times 3$ signed triangle. Every input string $\bx$ then chooses whichever mirror makes its flipped restriction to $\overline{B}$ have at most $|\overline{B}|/2$ active symbols, bounding its left degree deterministically across every color class; Hölder weights $(1/12, 8)$ match the binomial-ratio saddle near $\tau_{\mathrm{FV}}$ and collapse the color sum to a single closed-form exponent.

**Proposition (Mirror-triangle $\PMone$ circuit).** 
Fix rationals $a, b \in (0, 1)$ with $c = 1 - b$ and $4a \le c$. Let $k \ge 1$ and $S \in \{0, \dots, k\}$ be integers such that $A = ak$, $B_{\mathrm{sz}} = bk$, and $C_{\mathrm{sz}}/2 = \frac{c}{2} k$ are positive integers, and $s = S/k$ satisfies $2a < s$ and $c - 2a < 1 - s$. Set
\[
\kappa(s) = h(c) - h(s, 2a) - h(1 - s, c - 2a).
\]
Then there is a colored $\PMone$ circuit $(C_{\mathrm{tri}}, \chi)$ computing $P_{k, S}$, with left entries in $\{0, 1\}$ and right entries in $\{-1, 0, +1\}$, such that for every $\tau \in [\frac{57}{125}, 1]$,
\[
\Upsilon_{C_{\mathrm{tri}}, \chi}(\tau) \le 2(k + 1)^4 \cdot 2^{H(s, \tau) k},
\]
where
\[
H(s, \tau) = \tau\!\left(\kappa(s) + \frac{c}{2}\log_2\frac{13}{12} + 2a\log_2 12\right) + (1 - \tau)\!\left(b - s + 2a + a\log_2\frac{9}{8}\right).
\]

**Proof.** 
Consider the three $1$-coordinate $\PMone$ circuits for $P_1$ on middle-gate set $\{0, 1\}$:
\[
E_{\mathrm{look}} = (I_2, P_1), \qquad
T_+ = \left(\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}, \begin{pmatrix} 1 & -1 & 0 \\ 0 & 1 & 1 \end{pmatrix}\right), \qquad
T_- = \left(\begin{pmatrix} 0 & 1 \\ 1 & 1 \end{pmatrix}, \begin{pmatrix} -1 & 1 & 0 \\ 1 & 0 & 1 \end{pmatrix}\right).
\]
Direct multiplication verifies $\bL_{E_{\mathrm{look}}} \bR_{E_{\mathrm{look}}} = \bL_{T_+} \bR_{T_+} = \bL_{T_-} \bR_{T_-} = P_1$. For any $B \subseteq [k]$ of size $B_{\mathrm{sz}}$ with complement $\overline{B} = [k] \setminus B$ of even size $C_{\mathrm{sz}}$, both Kronecker products
\[
D_B^+ = \bigotimes_{t=1}^k \begin{cases} E_{\mathrm{look}}, & t \in B, \\ T_+, & t \in \overline{B}, \end{cases}
\qquad
D_B^- = \bigotimes_{t=1}^k \begin{cases} E_{\mathrm{look}}, & t \in B, \\ T_-, & t \in \overline{B}, \end{cases}
\]
have middle-gate set $\{0, 1\}^k$, left entries in $\{0, 1\}$, right entries in $\{-1, 0, +1\}$, and compute $P_1^{\otimes k}$. Color each gate $\bsigma \in \{0, 1\}^k$ of $D_B^\pm$ by $j_B(\bsigma) = |\{t \in \overline{B} : \sigma_t = 0\}|$.

Call $\tilde{\by} \in \cY_{k, S}$ *balanced outside $B$* if $\tilde{\by}|_{\overline{B}}$ contains exactly $A$ zeros and $A$ ones (hence $C_{\mathrm{sz}} - 2A$ wildcards on $\overline{B}$ and $B_{\mathrm{sz}} - (S - 2A) = (b - s + 2a)k$ wildcards on $B$). On $t \in \overline{B}$, gate $\sigma_t = 0$ is forced on the right when $\tilde{y}_t = 0$ in $T_+$ (respectively $\tilde{y}_t = 1$ in $T_-$), forbidden when $\tilde{y}_t = *$, and optional when $\tilde{y}_t = 1$ in $T_+$ (respectively $\tilde{y}_t = 0$ in $T_-$). Thus, for any $\tilde{\by}$ balanced outside $B$ and either $\varepsilon \in \{+, -\}$, $(\bR_{D_B^\varepsilon})_{\bsigma, \tilde{\by}} \ne 0$ implies $A \le j_B(\bsigma) \le 2A$, and for each $j \in \{A, \dots, 2A\}$ column $\tilde{\by}$ of $\bR_{D_B^\varepsilon}$ has exactly $2^{(b - s + 2a)k} \binom{A}{j - A}$ nonzero entries of color $j$. On the left, $\sigma_t = 0$ on $t \in \overline{B}$ forces $\tilde{x}_t = 0$ in $T_+$ (respectively $\tilde{x}_t = 1$ in $T_-$), while on $t \in B$ the coordinate $\sigma_t = \tilde{x}_t$ is forced; hence a string $\tilde{\bx} \in \{0, 1\}^k$ with $z$ zeros on $\overline{B}$ has left degree $\binom{z}{j}$ in color $j$ of $D_B^+$ and $\binom{C_{\mathrm{sz}} - z}{j}$ in color $j$ of $D_B^-$.

Sample $(B, \bvarphi) \in \binom{[k]}{B_{\mathrm{sz}}} \times \{0, 1\}^k$ uniformly at random, where $\bvarphi$ flips $\bx \mapsto \bx \oplus \bvarphi$ and flips specified symbols of $\by$ via $\by \mapsto \by \oplus \bvarphi$, preserving matching. For a fixed $\by \in \cY_{k, S}$, $\by \oplus \bvarphi$ is balanced outside $B$ with probability
\[
p_{\mathrm{bal}} = \frac{\binom{S}{2A}\binom{k - S}{C_{\mathrm{sz}} - 2A}}{\binom{k}{C_{\mathrm{sz}}}} \binom{2A}{A} 2^{-2A} \ge (k + 1)^{-3} 2^{-\kappa(s) k},
\]
by the binomial-entropy bounds (using $h(2A, A) = 2A$ and $2A \le C_{\mathrm{sz}} < k$). Since $|\cY_{k, S}| \le 3^k$ and $k\ln 3 < 2k$, probabilistic covering with $M = \lceil 2k \, p_{\mathrm{bal}}^{-1} \rceil \le (2k + 1) p_{\mathrm{bal}}^{-1} < 2(k + 1)^4 2^{\kappa(s) k}$ gives pairs $(B_1, \bvarphi_1), \dots, (B_M, \bvarphi_M)$ such that every $\by \in \cY_{k, S}$ has an owned index $i(\by) \in [M]$ balancing $\by \oplus \bvarphi_{i(\by)}$ outside $B_{i(\by)}$. For each $\bx \in \{0, 1\}^k$ and $i \in [M]$, set $\varepsilon_i(\bx) = +$ if $|\{t \in \overline{B}_i : x_t \oplus \varphi_{i, t} = 0\}| \le C_{\mathrm{sz}}/2$, and $\varepsilon_i(\bx) = -$ otherwise (in which case $|\{t \in \overline{B}_i : x_t \oplus \varphi_{i, t} = 1\}| < C_{\mathrm{sz}}/2$).

Define $C_{\mathrm{tri}}$ on middle gates $(i, \varepsilon, \bsigma) \in [M] \times \{+, -\} \times \{0, 1\}^k$ of color $\chi(i, \varepsilon, \bsigma) = j_{B_i}(\bsigma) \in \{A, \dots, 2A\}$ by
\[
\bL_{\bx, (i, \varepsilon, \bsigma)} = \mathbf{1}[\varepsilon = \varepsilon_i(\bx)] \, (\bL_{D_{B_i}^\varepsilon})_{\bx \oplus \bvarphi_i, \bsigma},
\qquad
\bR_{(i, \varepsilon, \bsigma), \by} = \mathbf{1}[i = i(\by)] \, (\bR_{D_{B_i}^\varepsilon})_{\bsigma, \by \oplus \bvarphi_i}.
\]
For every $(\bx, \by) \in \{0, 1\}^k \times \cY_{k, S}$, only $i = i(\by)$ and $\varepsilon = \varepsilon_i(\bx)$ contribute, and gates outside colors $\{A, \dots, 2A\}$ vanish on column $\by \oplus \bvarphi_i$, so $(\bL \bR)_{\bx, \by} = (\bL_{D_{B_i}^\varepsilon} \bR_{D_{B_i}^\varepsilon})_{\bx \oplus \bvarphi_i, \by \oplus \bvarphi_i} = (P_{k, S})_{\bx, \by}$. For each color $j = A + u$ ($0 \le u \le A$), the choice of $\varepsilon_i(\bx)$ ensures $\degL((C_{\mathrm{tri}})_j, \bx) \le M \binom{C_{\mathrm{sz}}/2}{A + u}$ for all $\bx$, while summing over $\varepsilon \in \{+, -\}$ gives $\degR((C_{\mathrm{tri}})_j, \by) = 2 \cdot 2^{(b - s + 2a)k} \binom{A}{u}$ for all $\by$.

Now let $\tau \in [\frac{57}{125}, 1]$. Since $3^{19} = 1{,}162{,}261{,}467 > 1{,}073{,}741{,}824 = 2^{30}$, cubing yields $3^{57} > 2^{90}$ and hence $12^{57} = 3^{57} 2^{114} > 2^{204} = 8^{68}$. Thus $12^\tau \ge 12^{57/125} > 8^{68/125} \ge 8^{1 - \tau}$, so for every $u \in \{0, \dots, A\}$ we have $12^{\tau(A + u)} 8^{-(1 - \tau)u} = 12^{\tau A}(12^\tau / 8^{1 - \tau})^u \le 12^{2\tau A} 8^{-(1 - \tau)A}$. By Hölder's inequality and the binomial theorem,
\begin{align*}
\sum_{u = 0}^{A} \binom{C_{\mathrm{sz}}/2}{A + u}^\tau \binom{A}{u}^{1 - \tau}
&\le 12^{2\tau A} 8^{-(1 - \tau)A} \sum_{u = 0}^{A} \left(\binom{C_{\mathrm{sz}}/2}{A + u} 12^{-(A + u)}\right)^\tau \left(\binom{A}{u} 8^u\right)^{1 - \tau} \\
&\le 12^{2\tau A} 8^{-(1 - \tau)A} \left(\sum_{j = 0}^{C_{\mathrm{sz}}/2} \binom{C_{\mathrm{sz}}/2}{j} 12^{-j}\right)^\tau \left(\sum_{u = 0}^{A} \binom{A}{u} 8^u\right)^{1 - \tau} \\
&= 12^{2\tau A} \left(\frac{13}{12}\right)^{\tau C_{\mathrm{sz}}/2} \left(\frac{9}{8}\right)^{(1 - \tau)A}.
\end{align*}
Multiplying by $M^\tau (2 \cdot 2^{(b - s + 2a)k})^{1 - \tau} \le 2(k + 1)^4 2^{(\tau \kappa(s) + (1 - \tau)(b - s + 2a))k}$ gives $\Upsilon_{C_{\mathrm{tri}}, \chi}(\tau) \le 2(k + 1)^4 \cdot 2^{H(s, \tau) k}$.

## Uniform Mixed-Slice Rebalancing and Block Balancing

Alman and Li's rebalancing theorem~\cite[Theorem~B.2]{AL25} converts colored $\tau$-volume bounds into balanced Kronecker-power circuits for a single matrix. For a finite family of slice matrices we need a uniform mixed-slice version; using an explicit finite-sum Gaussian potential diagonalizes the degree recursion in a few lines without compactness passes over distributions.

**Lemma (Uniform mixed-slice rebalancing; cf.\ {\cite[Theorem~B.2).** {AL25}}]
Let $\{\cN^{(S)} : S \in \cS\}$ be a finite family of nonzero integer matrices. Suppose that for each $S \in \cS$ there exist colored $\PMone$ circuits $(B_{S, 1}, \chi_{S, 1}), \dots, (B_{S, h}, \chi_{S, h})$ computing $\cN^{(S)}$ and a constant $M > 0$ such that
\[
\min_{1 \le i \le h} \Upsilon_{B_{S, i}, \chi_{S, i}}(\tau) < M \qquad \text{for all } S \in \cS \text{ and all } \tau \in [0, 1].
\]
Then there is a constant $C_0 > 0$ (independent of $d$) such that for every integer $d \ge 1$ and every $(S_1, \dots, S_d) \in \cS^d$, there exists a $\PMone$ circuit $E$ computing $\bigotimes_{t=1}^d \cN^{(S_t)}$ with $\D(E) \le C_0 M^d$. Moreover, if all left factor matrices of the $B_{S, i}$ have entries in $\{0, 1\}$, then so does $E$.

**Proof.** 
Drop from each $B_{S, i}$ all gates whose color is not in use (they contribute zero to $\bL \bR$ and $0$ to $\Upsilon$). Let $[(a_{S, i, 1}, b_{S, i, 1}), \dots, (a_{S, i, \ell_{S, i}}, b_{S, i, \ell_{S, i}})]$ be the remaining positive integer color-degree pairs ($\ell_{S, i} \ge 1$ since $\cN^{(S)} \ne 0$). Set $A_{\max} = \max_{S, i, j} \max\{a_{S, i, j}, b_{S, i, j}\} \ge 1$ and $L_{\max} = \max_{S, i} \ell_{S, i} \ge 1$. On $[0, 1]$, each $\Upsilon_{S, i}(\tau) = \sum_j a_{S, i, j}^\tau b_{S, i, j}^{1 - \tau}$ satisfies $\Upsilon_{S, i}(\tau) \le L_{\max} A_{\max}$ and $|\Upsilon'_{S, i}(\tau)| \le L_{\max} A_{\max} \ln A_{\max}$. By compactness of $[0, 1]$ and finiteness of $\cS$, pick $\varepsilon > 0$ such that $\min_i \Upsilon_{S, i}(\tau) \le M - 2\varepsilon$ for all $S \in \cS$ and $\tau \in [0, 1]$. Put $\delta = \frac{\varepsilon}{L_{\max} A_{\max} \ln A_{\max} + 1}$, $T = \max\{2, \lceil 2/\delta \rceil\}$, and choose $K_0 > 0$ so that $(T + 1) L_{\max} A_{\max} e^{-K_0 \delta^2 / 4} \le \varepsilon$.

For $\lambda > 0$, define $\Phi(\lambda) = \sum_{r = 0}^T \lambda^{1 - r/T} e^{-\frac{K_0}{2}(r/T)^2} = \sum_{r = 0}^T e^{g(r)}$, where $g(r) = (1 - r/T)\ln \lambda - \beta r^2$ and $\beta = \frac{K_0}{2T^2}$. Let $r_* \in \{0, \dots, T\}$ maximize $g$ on $\{0, \dots, T\}$. For any $r \in \{0, \dots, T\} \setminus \{r_*\}$, put $m = |r - r_*| \ge 1$ and $\sigma = \operatorname{sgn}(r - r_*) \in \{\pm 1\}$; then $r_* + \sigma \in \{0, \dots, T\}$, so $g(r_* + \sigma) \le g(r_*)$, and expanding the quadratic gives
\[
g(r) - g(r_*) = m\bigl(g(r_* + \sigma) - g(r_*)\bigr) - \beta m(m - 1) \le -\beta m(m - 1).
\]
Whenever $|r/T - r_*/T| \ge \delta$, we have $m \ge \delta T \ge 2$, hence $m - 1 \ge m/2 \ge \delta T / 2$ and $\beta m(m - 1) \ge K_0 \delta^2 / 4$. Since $e^{g(r_*)} \le \Phi(\lambda)$, summing over the at most $T + 1$ such indices gives $\sum_{|r/T - r_*/T| \ge \delta} e^{g(r)} \le (T + 1) e^{-K_0 \delta^2 / 4} \Phi(\lambda)$. For any $S \in \cS$, choose $i \in [h]$ with $\Upsilon_{S, i}(r_*/T) \le M - 2\varepsilon$; then $|\tau - r_*/T| < \delta$ implies $\Upsilon_{S, i}(\tau) \le M - \varepsilon$, so
\begin{align*}
\sum_{j = 1}^{\ell_{S, i}} a_{S, i, j} \, \Phi\!\left(\lambda \frac{b_{S, i, j}}{a_{S, i, j}}\right)
&= \sum_{r = 0}^T \Upsilon_{S, i}(r/T) \, e^{g(r)} \\
&\le (M - \varepsilon)\Phi(\lambda) + L_{\max} A_{\max}(T + 1) e^{-K_0 \delta^2 / 4} \Phi(\lambda) \le M \Phi(\lambda).
\end{align*}

We prove by induction on $d \ge 0$ that for every $(S_1, \dots, S_d) \in \cS^d$ and $\lambda > 0$, there is a $\PMone$ circuit $E_\lambda$ computing $\bigotimes_{t=1}^d \cN^{(S_t)}$ with $\degL(E_\lambda) + \lambda \degR(E_\lambda) \le e^{K_0/2} M^d \Phi(\lambda)$ (preserving $\{0, 1\}$ left entries). For $d = 0$ ($\cN^{\otimes 0} = [1]$), the $1$-gate identity circuit satisfies $1 + \lambda \le e^{K_0/2}(\lambda + e^{-K_0/2}) \le e^{K_0/2}\Phi(\lambda)$, keeping the $r = 0$ and $r = T$ terms of $\Phi(\lambda)$. For $d \ge 1$, select $i$ satisfying the contraction inequality above for $S = S_1$ and $\lambda$, apply the induction hypothesis to $(S_2, \dots, S_d)$ at weights $\lambda_j = \lambda b_{S_1, i, j}/a_{S_1, i, j}$ to obtain $\PMone$ circuits $E'_j$ for $\mathcal{Q} = \bigotimes_{t=2}^d \cN^{(S_t)}$, and form the disjoint-gate concatenation sum $E_\lambda = \sum_{j = 1}^{\ell_{S_1, i}} (B_{S_1, i})_{\zeta_j} \otimes E'_j$. Then $E_\lambda$ computes $\cN^{(S_1)} \otimes \mathcal{Q}$, inherits the entry constraints, and obeys
\begin{align*}
\degL(E_\lambda) + \lambda \degR(E_\lambda)
&\le \sum_{j = 1}^{\ell_{S_1, i}} a_{S_1, i, j}\bigl(\degL(E'_j) + \lambda_j \degR(E'_j)\bigr) \\
&\le e^{K_0/2} M^{d - 1} \sum_{j = 1}^{\ell_{S_1, i}} a_{S_1, i, j} \Phi(\lambda_j) \le e^{K_0/2} M^d \Phi(\lambda).
\end{align*}
Taking $\lambda = 1$ (where $\Phi(1) \le T + 1$) gives $\D(E_1) \le C_0 M^d$ with $C_0 = (T + 1) e^{K_0/2}$.

To lift a mixed tensor product of length-$k$ slices to an arbitrary slice $P_{kd, K}$ with only a subexponential $(k + 1)^d$ left-degree penalty, a random coordinate permutation suffices.

**Lemma (Random-permutation block balancing).** 
Let $k, d \ge 1$ and $0 \le K \le kd$ be integers, and write $K = (d - w)S + w(S + 1)$ with $S = \lfloor K/d \rfloor$ and $w = K \bmod d \in \{0, \dots, d - 1\}$ (taking $(P_{k, k + 1})^{\otimes 0} = [1]$ when $K = kd$). Given any $\PMone$ circuit $E$ computing $(P_{k, S})^{\otimes(d - w)} \otimes (P_{k, S + 1})^{\otimes w}$, there is a $\PMone$ circuit $C$ computing $P_{kd, K}$ with $\degL(C) \le kd(k + 1)^d \degL(E)$ and $\degR(C) \le \degR(E)$ (preserving $\{0, 1\}$ left entries).

**Proof.** 
Partition $[kd]$ into $d$ consecutive blocks of size $k$, and expand $\binom{kd}{K} = \sum_{k_1 + \cdots + k_d = K} \prod_{t=1}^d \binom{k}{k_t}$ over tuples $(k_1, \dots, k_d) \in \{0, \dots, k\}^d$. Whenever $k_v - k_u \ge 2$, the identity $(k - k_u)k_v - (k_u + 1)(k - k_v + 1) = (k + 1)(k_v - k_u - 1) > 0$ shows that replacing $(k_u, k_v)$ by $(k_u + 1, k_v - 1)$ strictly increases $\prod_{t=1}^d \binom{k}{k_t}$ while decreasing $\sum_{u < v} |k_u - k_v|$. Repeating finitely many times shows every summand is at most $\binom{k}{S}^{d - w}\binom{k}{S + 1}^w$. Since there are at most $(k + 1)^d$ summands, a uniformly random permutation $\iota \in S_{kd}$ maps a fixed $K$-subset $U \subseteq [kd]$ to a subset $\iota(U)$ intersecting the first $d - w$ blocks in $S$ elements and the last $w$ blocks in $S + 1$ elements with probability $\binom{k}{S}^{d - w}\binom{k}{S + 1}^w / \binom{kd}{K} \ge (k + 1)^{-d}$.

Because $|\binom{[kd]}{K}| \le 2^{kd}$ and $\ln(2^{kd}) < kd$, probabilistic covering yields a subset $\Pi \subseteq S_{kd}$ of size $|\Pi| = kd(k + 1)^d$ containing a balancing permutation $\iota(U)$ for every $U \in \binom{[kd]}{K}$. Letting $\iota \in S_{kd}$ act on strings by $(\iota \cdot \mathbf{z})_t = z_{\iota^{-1}(t)}$ (so $S(\iota \cdot \by) = \iota(S(\by))$), define $C$ on middle gates $(m, \iota) \in \Mid(E) \times \Pi$ by $(\bL_C)_{\bx, (m, \iota)} = (\bL_E)_{\iota \cdot \bx, m}$ and $(\bR_C)_{(m, \iota), \by} = \mathbf{1}[\iota = \iota(S(\by))] (\bR_E)_{m, \iota \cdot \by}$. Then $C$ computes $P_{kd, K}$ with the stated entry and degree bounds.

## Rational Certificate and Proof of Theorem~(thm:main
)

Fix the rational parameters
\begin{align*}
a &= \frac{3}{400}, & b &= \frac{5}{8}, & c &= \frac{3}{8}, & s_- &= \frac{69}{200} = 0.345, & s_+ &= \frac{181}{500} = 0.362, \\
t_2 &= \frac{57}{125} = 0.456, & t_3 &= \frac{239}{500} = 0.478, & r_0 &= \frac{47}{160} = 0.29375, & r_1 &= \frac{7}{25} = 0.28, & r_2 &= \frac{61}{200} = 0.305,
\end{align*}
together with $\gamma_0 = \frac{29369}{100000} = 0.29369$ and $\gamma_{\mathrm{lo}} = \frac{1469}{5000} = 0.2938$.

**Lemma (Rational certificate).** 
The following strict inequalities hold:

- $\psi(\gamma_{\mathrm{lo}}) = \psi(\frac{1469}{5000}) = 0.9999671213\ldots < 1$, whence $\gamma_{\mathrm{FV}} > \frac{1469}{5000} = 0.2938$ by strict monotonicity of $\psi$.

- $\lambda_{s_-}(r_0) = 0.2937425834\ldots < r_0$ and $\lambda_{s_+}(r_0) = 0.2937141459\ldots < r_0$. Since $0 < s_- < \frac{1 - r_0}{2} = \frac{113}{320} < s_+ < 1 - r_0$, unimodality of $s \mapsto \lambda_s(r_0)$ implies $\lambda_s(r_0) < r_0 = \frac{47}{160}$ for all $s \in (0, 1 - r_0) \setminus [s_-, s_+]$.

- For $\tau \in [0, t_2]$, the affine function $\tau \mapsto \tau(1 + r_1 - \psi(r_1)) + (1 - \tau)r_1$ satisfies the strict bound ${< \gamma_0}$, as its endpoint values are $r_1 = 0.28 < \gamma_0$ and $t_2(1 + r_1 - \psi(r_1)) + (1 - t_2)r_1 = 0.2936414989\ldots < \gamma_0$.

- For $\tau \in [t_3, 1]$, the affine function $\tau \mapsto \tau(1 + r_2 - \psi(r_2)) + (1 - \tau)r_2$ satisfies the strict bound ${< \gamma_0}$, as its endpoint values are $t_3(1 + r_2 - \psi(r_2)) + (1 - t_3)r_2 = 0.2936779736\ldots < \gamma_0$ and $1 + r_2 - \psi(r_2) = 0.2813137522\ldots < \gamma_0$.

- For $(s, \tau) \in [s_-, s_+] \times [t_2, t_3]$, $H(s, \tau) < \gamma_0$. Indeed, since $2a = \frac{3}{200} < s_-$ and $c - 2a = \frac{9}{25} < \frac{319}{500} = 1 - s_+$, the function $s \mapsto \kappa(s)$ is strictly convex on $[s_-, s_+]$; therefore $H(s, \tau)$ is convex in $s$ (for fixed $\tau$) and affine in $\tau$ (for fixed $s$), so it attains its maximum on the rectangle at one of the four corners:
\begin{align*}
H(s_-, t_2) &= 0.2936433971\ldots < \gamma_0, & H(s_-, t_3) &= 0.2935164610\ldots < \gamma_0, \\
H(s_+, t_2) &= 0.2930134381\ldots < \gamma_0, & H(s_+, t_3) &= 0.2936762845\ldots < \gamma_0.
\end{align*}

**Proof.** 
Each of the ten transcendental strict inequalities (one in (1), two in (2), one non-trivial in (3), two in (4), and four in (5)) is a rational linear combination of $\log_2$ values at positive rationals. Clearing denominators reduces each inequality to an exact integer comparison $\prod_p p^{e_p} < \prod_q q^{f_q}$ between products of prime powers, which is verified directly in exact arithmetic (and independently checked in the archived Lean proof). The structural deductions in (1)--(5) follow from the monotonicity, unimodality, and convexity facts recorded in Section~1.

**Proof (Proof of Theorem~(thm:main)).** 
Fix the block length $k = 2{,}000{,}000$. Then $A = ak = 15{,}000$, $B_{\mathrm{sz}} = bk = 1{,}250{,}000$, $C_{\mathrm{sz}}/2 = \frac{c}{2}k = 375{,}000$ (with $4a = \frac{3}{100} \le \frac{3}{8} = c$), $S_- = s_- k = 690{,}000$, and $S_+ = s_+ k = 724{,}000$ are all positive integers. Put $\cS = \{S_-, S_- + 1, \dots, S_+\}$ and $M = 2(k + 1)^4 \cdot 2^{\gamma_0 k}$.

For every $S \in \cS$, the density $s = S/k \in [s_-, s_+]$ satisfies the hypotheses of Proposition~(prop:tri), and the three colored $\PMone$ circuits $B_{S, 1} = C_{\mathrm{FV}}(k, S, r_1)$, $B_{S, 2} = C_{\mathrm{FV}}(k, S, r_2)$, and $B_{S, 3} = C_{\mathrm{tri}}$ (all having $\{0, 1\}$ left entries) compute $P_{k, S}$ and obey
\[
\min\bigl\{\Upsilon_{B_{S, 1}}(\tau),\, \Upsilon_{B_{S, 2}}(\tau),\, \Upsilon_{B_{S, 3}}(\tau)\bigr\} < 2(k + 1)^4 \cdot 2^{\gamma_0 k} = M \qquad \text{for all } \tau \in [0, 1]
\]
by Lemma~(lem:fv), Proposition~(prop:tri), and Lemma~(lem:cert)(3)--(5). Lemma~(lem:rebal) therefore supplies a constant $C_0 > 0$ such that for every $d \ge 1$ and every $(S_1, \dots, S_d) \in \cS^d$, the tensor product $\bigotimes_{t=1}^d P_{k, S_t}$ admits a $\PMone$ circuit (with $\{0, 1\}$ left entries) of maximum degree at most $C_0 M^d$.

Now let $d \ge 1$ be any integer and set $N = kd$. We construct a $\PMone$ circuit $C_{N, K}$ with $\{0, 1\}$ left entries for each slice $P_{N, K}$ ($0 \le K \le N$). When $K = 0$ or $K = N$, $P_{N, 0}$ is the all-ones $2^N \times 1$ column and $P_{N, N} = I_{2^N}$, each computed by a $\{0, 1\}$ circuit with $\D(C_{N, K}) = 1$. When $1 \le K \le N - 1$ and $K/N \notin [s_-, s_+]$, we take $C_{N, K} = C_{\mathrm{FV}}(N, K, r_0)$, which satisfies $\D(C_{N, K}) \le (N + 1)^2 2^{r_0 N}$ by Lemma~(lem:fv) and Lemma~(lem:cert)(2) (noting that $\beta = N$ gives $\degL = 1$ and $\degR \le 2 \cdot 2^{r_0 N}$). Finally, when $K/N \in [s_-, s_+]$, we have $S_- d \le K \le S_+ d$; writing $K = (d - w)S + w(S + 1)$ with $S = \lfloor K/d \rfloor$ and $w = K \bmod d$, we have $S \in \cS$, and if $w > 0$ then $S < S_+$ so $S + 1 \in \cS$ as well. Applying Lemma~(lem:rebal) to $(S^{d - w}, (S + 1)^w)$ and then Lemma~(lem:balance) yields a $\PMone$ circuit $C_{N, K}$ for $P_{N, K}$ with
\[
\D(C_{N, K}) \le C_0 N (k + 1)^d M^d = C_0 N \bigl(2(k + 1)^5\bigr)^d 2^{\gamma_0 N}.
\]
Because $k + 1 = 2{,}000{,}001 < 2{,}097{,}152 = 2^{21}$, we have $2(k + 1)^5 < 2^{106}$, whence
\[
\gamma_0 + \frac{\log_2(2(k + 1)^5)}{k} < \frac{29369}{100000} + \frac{106}{2{,}000{,}000} = 0.293743 < 0.29375 = r_0,
\]
and therefore $\D(C_{N, K}) \le C_0 N \, 2^{r_0 N}$.

Concatenating $C_{N, 0}, \dots, C_{N, N}$ across the $N + 1$ disjoint query slices produces a $\PMone$ (hence $\EXACT$) circuit $C_N$ computing $P_1^{\otimes N}$, with left entries in $\{0, 1\}$, satisfying
\[
\D_{\EXACT}(P_1^{\otimes N}) \le \D_{\PMone}(P_1^{\otimes N}) \le \D(C_N) \le (N + 1)\max\bigl\{(N + 1)^2,\, C_0 N\bigr\} \, 2^{r_0 N}.
\]
Taking $N$-th roots, letting $d \to \infty$ (so $N = kd \to \infty$), and invoking Lemma~(lem:cert)(1) gives
\[
\Gamma_\delta(P_1; \EXACT) \le \Gamma_\delta(P_1; \PMone) \le r_0 = \frac{47}{160} = 0.29375 < \frac{1469}{5000} = 0.2938 < \gamma_{\mathrm{FV}}. \qedhere
\]

## Verification and Acknowledgments

The language models Gemini 4 Carbon and Gemini 4 Neon did the heavy lifting on both the proof and the prose; the author claims no mastery of the subject. A computer-checked Lean proof of the main result is archived at <https://doi.org/10.5281/zenodo.24963015>. The formalization is independently verified and registered in the Palomar Registry (`PALOMAR-2026-12-19-000235`, <https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000235&version=1>).

## References

- **[AL25]** J.~Alman and B.~Li,
*Kronecker powers, orthogonal vectors, and the asymptotic spectrum*,
Proc.\ 66th IEEE Symp.\ Foundations of Computer Science (FOCS), IEEE, 2025, pp.~1411--1441,
doi:\nolinkurl{10.1109/FOCS63196.2025.00074}, `arXiv:2509.14489`.

- **[Fek23]** M.~Fekete,
*{\"U*ber die Verteilung der Wurzeln bei gewissen algebraischen Gleichungen mit ganzzahligen Koeffizienten},
Math.\ Z.\ **17** (1923), 228--249,
doi:\nolinkurl{10.1007/BF01504345}.

- **[FV82]** M.~L.~Fredman and D.~J.~Volper,
*The complexity of partial match retrieval in a dynamic setting*,
J.\ Algorithms **3** (1982), no.~1, 68--78,
doi:\nolinkurl{10.1016/0196-6774(82)90009-8}.

- **[Lov75]** L.~Lov{\'a}sz,
*On the ratio of optimal integral and fractional covers*,
Discrete Math.\ **13** (1975), no.~4, 383--390,
doi:\nolinkurl{10.1016/0012-365X(75)90058-8}.

- **[LY26]** B.~Li and L.~Ye,
*Subset Sum via Partial Match*,
preprint (2026), `arXiv:2610.10446v2`.

- **[Ste74]** S.~K.~Stein,
*Two combinatorial covering theorems*,
J.\ Combin.\ Theory Ser.\ A **16** (1974), no.~3, 391--397,
doi:\nolinkurl{10.1016/0097-3165(74)90062-4}.

- **[Ye26a]** L.~Ye,
*Improved depth-2 linear circuits for disjointness via quenched Lyapunov exponents*,
preprint (2026), `arXiv:2603.15565v2`.

- **[Ye26b]** L.~Ye,
*New perspectives on depth-2 linear circuits*,
preprint (2026), `arXiv:2612.05835v1`.
