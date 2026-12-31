# Complete Pairing-Graph and Minimum-Loop Classification of the Polymer Folding Entropy Rate

## Definitions

- Let $\Sigma$ be a finite alphabet of size $q := |\Sigma| \ge 2$, and let $R \subseteq \Sigma \times \Sigma$ be a nonempty symmetric pairing relation (i.e., $(x, y) \in R \iff (y, x) \in R$, with self-pairs $(x, x) \in R$ permitted unless excluded).
- Let $A \in \{0, 1\}^{\Sigma \times \Sigma}$ be the symmetric adjacency matrix of $R$ ($A_{xy} := \mathbf{1}_{(x, y) \in R}$), let $J \in \mathbb{R}^{\Sigma \times \Sigma}$ be the all-ones matrix, and let $\rho(A) := \max\{|\lambda| : \lambda \text{ is an eigenvalue of } A\}$ be the spectral radius of $A$.
- Define the vertex degrees, total ordered pair count, and single-bulge parameter by
  $$d_x := \sum_{y \in \Sigma} A_{xy} \quad (x \in \Sigma), \qquad D := \sum_{x, y \in \Sigma} A_{xy} = \sum_{x \in \Sigma} d_x \ge 1, \qquad b := \frac{1}{2D} \sum_{x \in \Sigma} d_x (q - d_x) \ge 0.$$
- For integers $m \ge 1$, $s \ge 0$, and $\ell \ge 0$, put $n := 2m + s$ and consider indexed linear words $w = w_1 w_2 \cdots w_n \in \Sigma^n$. A *fold with minimum hairpin loop $\ell$* on $\{1, \dots, n\}$ is a set $M$ of ordered integer pairs $(i, j)$ with $1 \le i < j \le n$ such that:
  1. *(Disjointness)* no index appears in more than one pair of $M$;
  2. *(Non-crossing)* there are no two pairs $(i, j), (k, h) \in M$ with $i < k < j < h$;
  3. *(Minimum hairpin loop $\ell$)* every pair $(i, j) \in M$ satisfies $j - i - 1 \ge \ell$.
- A word $w \in \Sigma^n$ *admits* a fold $M$ under $R$ if $(w_i, w_j) \in R$ for every $(i, j) \in M$, with no further restrictions.
- Let $N_{\ell, R}(m, s)$ be the number of distinct words $w \in \Sigma^{2m+s}$ that admit at least one fold with minimum hairpin loop $\ell$ and at most $s$ unpaired positions, each word counted once regardless of how many folds it admits. (Equivalently, by deleting surplus pairs, $N_{\ell, R}(m, s)$ is the number of distinct words $w \in \Sigma^{2m+s}$ admitting a fold with minimum hairpin loop $\ell$ and exactly $m$ pairs.)
- For each fixed integer $\ell \ge 0$ and each fixed real $t > 0$, define the *folding entropy rate* (in natural logarithm per base pair) by
  $$G_{\ell, R}(t) := \lim_{m \to \infty} \frac{1}{m} \log N_{\ell, R}(m, \lfloor t m \rfloor),$$
  where the limit is taken over integers $m \ge m_0(\ell, t) := \max(1, \lceil \ell / t \rceil)$, and $\log$ denotes the natural logarithm.
- On $\mathbb{R}^{\Sigma \times \Sigma}$ equipped with the Frobenius inner product $\langle X, Y \rangle_F := \mathrm{Tr}(X^T Y)$, define the symmetric linear operator $\mathcal{A}(X) := A X A$. When $\mathrm{rank}(A) \ge 2$ (equivalently $\rho(A)^2 < D$, so $\mathcal{I} - D^{-1}\mathcal{A}$ is positive definite and invertible), define the rational pairing-graph invariants
  $$g_2(A) := \frac{1}{D} \sum_{x \in \Sigma} d_x (q - d_x)^2, \qquad r_2(A) := \frac{1}{D} \sum_{v \in \Sigma} (q - d_v) \sum_{\substack{u \in \Sigma \\ (u, v) \notin R}} d_u,$$
  $$\mathsf{S}(A) := \left\langle J - A,\; \left(\mathcal{I} - \frac{1}{D}\mathcal{A}\right)^{-1}(J - A)\right\rangle_F = \sum_{d=0}^{\infty} \frac{\mathrm{Tr}\!\big((J - A) A^d (J - A) A^d\big)}{D^d},$$
  $$\kappa(A) := 2 g_2(A) + 2 r_2(A) - 8 b^2 - \mathsf{S}(A), \qquad c_{\mathrm{stem}}(A) := \frac{\kappa(A)}{16 b^2}.$$
  For an integer $r \ge 1$, the *$r$-fold blow-up* of $(\Sigma, R)$ is $(\Sigma \times \{1, \dots, r\}, \widetilde{R})$ with $((x, a), (y, c)) \in \widetilde{R} \iff (x, y) \in R$ (adjacency matrix $A \otimes J_r$).

## Main Theorem

Let $\Sigma$ be any finite alphabet of size $q \ge 2$ and let $R \subseteq \Sigma \times \Sigma$ be any nonempty symmetric pairing relation with adjacency matrix $A$.

### Part 1. Universal Existence, Finiteness, and Concavity

For every integer $\ell \ge 0$ and every real $t > 0$, the limit $G_{\ell, R}(t)$ exists and is finite, satisfies
$$G_{\ell, R}(t) = \sup_{m \ge m_0(\ell, t)} \frac{1}{m} \log N_{\ell, R}(m, \lfloor t m \rfloor) \in \bigl[\log D,\, (2 + t)\log q\bigr],$$
and as a function of $t \in (0, \infty)$ is nondecreasing, concave, and continuous. In particular, the right-hand limit $G_{\ell, R}(0^+) := \lim_{t \to 0^+} G_{\ell, R}(t) \in [\log D, 2\log q]$ exists for every $\ell \ge 0$.

### Part 2. Exact Three-Class Pairing-Graph Trichotomy

Every nonempty symmetric pairing relation $(\Sigma, R)$ belongs to exactly one of the following three classes:

1. **Class I (Complete pairing: $R = \Sigma \times \Sigma$, equivalently $b = 0$).**
   For every integer $\ell \ge 0$ and every real $t > 0$,
   $$G_{\ell, R}(t) = (2 + t)\log q.$$

2. **Class II (Rank-$1$ clique pairing: $R = S \times S$ for a nonempty proper subset $S \subsetneq \Sigma$, equivalently $b > 0$ and $\rho(A)^2 = D$).**
   Put $k := |S| = \sqrt{D} \in \{1, \dots, q - 1\}$ (so $2b = q - k$). For every integer $\ell \ge 0$, $G_{\ell, R}(t)$ is independent of $\ell$ and given identically for all $t > 0$ by
   $$G_{\ell, R}(t) = \begin{cases} 2\log k + t\log(q - k) + (2 + t)\log(2 + t) - 2\log 2 - t\log t, & 0 < t < \dfrac{2(q - k)}{k}, \\[8pt] (2 + t)\log q, & t \ge \dfrac{2(q - k)}{k}. \end{cases}$$
   In particular, for every $\ell \ge 0$, $G_{\ell, R}(0^+) = \log D$, and as $t \to 0^+$,
   $$G_{\ell, R}(t) = \log D + t \log\!\left(\frac{4 b e}{t}\right) + \frac{1}{4} t^2 - \frac{1}{24} t^3 + O(t^4),$$
   with no zero-gap jump at $\ell = 0$, no slope doubling at $\ell = 1$, no leading fugacity shift at $\ell = 2$, and no non-analytic $t^{3/2}$ term at $\ell = 3$.

3. **Class III (Spectral-gap pairing: $\mathrm{rank}(A) \ge 2$, equivalently $0 < \rho(A)^2 < D$).**
   This class automatically contains every nonempty irreflexive pairing relation ($A_{xx} = 0$ for all $x \in \Sigma$). Every relation in Class III satisfies $b > 0$, $\rho(A)^2 < D$, $\mathsf{S}(A) \in \mathbb{Q}_{>0}$, and $c_{\mathrm{stem}}(A) \in \mathbb{Q}$.

### Part 3. Complete Six-Regime Minimum-Loop Law for Class III ($\mathrm{rank}(A) \ge 2$)

Fix any $(\Sigma, R)$ with $\mathrm{rank}(A) \ge 2$. As $t \to 0^+$ (with $(\Sigma, R)$ and $\ell$ fixed; no uniformity in $\ell$ or $A$ is claimed):

1. **Regime $\ell = 0$ (Zero-gap entropy jump):**
   $$G_{0, R}(0^+) \ge \frac{1}{2}\log\!\big(2 D^2 - \mathrm{Tr}(A^4)\big) > \log D.$$
   Combined with Parts 1–2, among all nonempty symmetric relations with $b > 0$, the zero-gap entropy jump $G_{0, R}(0^+) > \log D$ occurs if and only if $\mathrm{rank}(A) \ge 2$.

2. **Regime $\ell = 1$ (Branching-dominated slope doubling):**
   $$G_{1, R}(t) = \log D + 2 t \log\!\left(\frac{\sqrt{q}\, e}{t}\right) + O_A\!\big(t^2 \log(1/t)\big).$$

3. **Regime $\ell = 2$ (Co-dominant bulge–branching fugacity shift):**
   $$G_{2, R}(t) = \log D + t \log\!\left(\frac{(4 b + 2 q) e}{t}\right) + O_A\!\big(t^2 \log(1/t)\big).$$

4. **Regime $\ell = 3$ (Non-analytic branching singularity and depletion shift):**
   $$G_{3, R}(t) = \log D + t \log\!\left(\frac{4 b e}{t}\right) + 2\left(\frac{q}{4 b}\right)^{3/2} t^{3/2} + c_3(A)\, t^2 + O_A\!\big(t^{9/4}\log^3(1/t)\big),$$
   where
   $$c_3(A) := c_{\mathrm{stem}}(A) - \frac{9}{2}\left(\frac{q}{4 b}\right)^3 \in \mathbb{Q}.$$

5. **Regime $\ell = 4$ (Analytic quadratic branching shift):**
   $$G_{4, R}(t) = \log D + t \log\!\left(\frac{4 b e}{t}\right) + c_4(A)\, t^2 + O_A\!\big(t^{9/4}\log^3(1/t)\big),$$
   where
   $$c_4(A) := c_{\mathrm{stem}}(A) + 2\left(\frac{q}{4 b}\right)^2 \in \mathbb{Q}.$$

6. **Regime $\ell \ge 5$ (Universal $\ell$-independent stem-dominated law):**
   For every fixed integer $\ell \ge 5$,
   $$G_{\ell, R}(t) = \log D + t \log\!\left(\frac{4 b e}{t}\right) + c_{\mathrm{stem}}(A)\, t^2 + O_{\ell, A}\!\big(t^{9/4}\log^3(1/t)\big).$$

### Part 4. Blow-Up Invariance, Exact Families, and DNA Specializations

1. **Exact blow-up law:** For every $(\Sigma, R)$ and every integer $r \ge 1$, the $r$-fold blow-up $(\Sigma \times \{1, \dots, r\}, \widetilde{R})$ satisfies $N_{\ell, \widetilde{R}}(m, s) = r^{2m+s} N_{\ell, R}(m, s)$ and $G_{\ell, \widetilde{R}}(t) = G_{\ell, R}(t) + (2 + t)\log r$ for all $\ell \ge 0$ and $t > 0$. In Class III, $q/(4b)$, $c_{\mathrm{stem}}(A)$, $c_4(A)$, and $c_3(A)$ are invariant under blow-ups.

2. **Involutive ($1$-regular) pairings ($A^2 = I_q$, $q \ge 2$):** This family encompasses $q$-letter Watson–Crick pairings ($r K_2$, $q = 2r$) and palindrome matchings ($I_q$). Here $D = q$, $b = (q - 1)/2$, $\mathsf{S}(A) = q^2$, and
   $$c_{\mathrm{stem}}(A) = \frac{q^2 - 4q + 2}{4(q - 1)^2}, \qquad c_4(A) = \frac{3q^2 - 4q + 2}{4(q - 1)^2} > 0, \qquad c_3(A) = -\frac{5q^3 + 20q^2 - 24q + 8}{16(q - 1)^3} < 0.$$
   In particular, $c_{\mathrm{stem}}(A) < 0$ for $q \in \{2, 3\}$ and $c_{\mathrm{stem}}(A) > 0$ for all $q \ge 4$, so $q = 4$ is the exact minimal alphabet size for positivity of $c_{\mathrm{stem}}$ among involutive pairings.

3. **Complete simple pairings ($K_q$, $A = J - I_q$, $q \ge 2$):** Here $D = q(q - 1)$, $b = 1/2$, $\mathsf{S}(K_q) = \dfrac{q^2(2q - 3)}{q^2 - q - 1}$, and
   $$c_{\mathrm{stem}}(K_q) = -\frac{2q^3 - 5q^2 + 2q + 2}{4(q^2 - q - 1)} < 0, \qquad c_4(K_q) = \frac{2q^4 - 4q^3 + 3q^2 - 2q - 2}{4(q^2 - q - 1)} > 0,$$
   $$c_3(K_q) = -\frac{9q^5 - 9q^4 - q^3 - 20q^2 + 8q + 8}{16(q^2 - q - 1)} < 0.$$

4. **DNA pairing rules ($q = 4$, $\Sigma = \{A, C, G, T\}$):**
   - *Watson–Crick* ($\{AT, CG\}$, $A \cong 2 K_2$, $D = 4$, $b = 3/2$): $(c_3, c_4, c_{\mathrm{stem}}) = \left(-\frac{23}{18},\, \frac{17}{18},\, \frac{1}{18}\right)$, and as $t \to 0^+$ (by Parts 3.2–3.3), $G_{1, R}(t) = \log 4 + 2t\log(2e/t) + O(t^2\log(1/t))$ and $G_{2, R}(t) = \log 4 + t\log(14e/t) + O(t^2\log(1/t))$.
   - *Wobble* ($\{AT, CG, GT\}$, $A \cong P_4$, $D = 6$, $b = 7/6$): $(c_3, c_4, c_{\mathrm{stem}}) = \left(-\frac{19388}{6517},\, \frac{8656}{6517},\, -\frac{920}{6517}\right)$, and as $t \to 0^+$ (by Parts 3.2–3.3), $G_{1, R}(t) = \log 6 + 2t\log(2e/t) + O(t^2\log(1/t))$ and $G_{2, R}(t) = \log 6 + t\log(\frac{38}{3}e/t) + O(t^2\log(1/t))$.
