# Proof of the Complete Pairing-Graph and Minimum-Loop Classification of the Polymer Folding Entropy Rate

We retain all notation and definitions from [target.md](target.md). Throughout, $\Sigma$ is a finite alphabet of size $q \ge 2$, $R \subseteq \Sigma \times \Sigma$ is a nonempty symmetric pairing relation with adjacency matrix $A \in \{0, 1\}^{\Sigma \times \Sigma}$, $x \sim y$ denotes $(x, y) \in R$, $D = \sum_{x, y} A_{xy} \ge 1$, $d_x = \sum_y A_{xy}$, and $b = \frac{1}{2D} \sum_x d_x (q - d_x) \ge 0$. All logarithms are natural ($\log = \ln$). Positive constants denoted $C, C_1, C_2, \dots$ depend only on $(\Sigma, R)$ and (where indicated) $\ell$, and may vary between displays; "for all sufficiently small $t > 0$" (or $x > 0$) means smaller than a positive threshold depending only on $(\Sigma, R)$ and $\ell$.

**Relation to prior findings.** The two-matching spectral bound (Lemma 1) and deterministic stack-tree rigidity (Proposition R) adapt and generalize techniques from "Exact Asymptotic Count of Foldable DNA Strands with Few Unpaired Bases and Minimum Loop Three" (not published) from 4-letter Watson–Crick/wobble pairing at $\ell = 3$ to arbitrary symmetric pairing graphs of rank $\ge 2$ and arbitrary minimum hairpin loops $\ell \ge 1$. Every lemma and step is proved in full below so that this proof is completely self-contained.

---

## 1. Preliminaries, Existence, Finiteness, and Concavity (Part 1)

For integers $m \ge 1$, $s \ge 0$, and $\ell \ge 0$ with $n = 2m + s$, let $\mathcal{F}_\ell(m, s)$ denote the set of all folds on $\{1, \dots, n\}$ with minimum hairpin loop $\ell$ and exactly $m$ pairs. For $M \in \mathcal{F}_\ell(m, s)$, set
$$W_R(M) := \{ w \in \Sigma^n : (w_i, w_j) \in R \text{ for all } (i, j) \in M \},$$
so $|W_R(M)| = q^s D^m$.

**Equivalence of "at most $s$ unpaired" and "exactly $m$ pairs".** If $w \in \Sigma^{2m+s}$ admits a fold $M'$ with minimum loop $\ell$ and $s' \le s$ unpaired positions, then $|M'| = (2m + s - s')/2 \ge m$. Deleting any $|M'| - m$ pairs from $M'$ preserves disjointness, non-crossing, and minimum loop length $\ell$, yielding $M \in \mathcal{F}_\ell(m, s)$ admitted by $w$. Conversely, every $M \in \mathcal{F}_\ell(m, s)$ leaves $s$ unpaired positions. Hence
$$N_{\ell, R}(m, s) = \left| \bigcup_{M \in \mathcal{F}_\ell(m, s)} W_R(M) \right|.$$

**Basic bounds, monotonicity, and supermultiplicativity.**
1. *Positivity for $s \ge \ell$:* If $m \ge 1$ and $s \ge \ell$, the single nested stem $M_0 = \{(k, 2m + \ell + 1 - k) : 1 \le k \le m\}$ belongs to $\mathcal{F}_\ell(m, s)$ (every pair satisfies $(2m + \ell + 1 - k) - k - 1 \ge \ell$), giving
   $$q^s D^m = |W_R(M_0)| \le N_{\ell, R}(m, s) \le q^{2m + s}.$$
2. *Monotonicity in $s$:* Appending any letter $c \in \Sigma$ to a word $w \in \Sigma^{2m+s}$ admitting $M \in \mathcal{F}_\ell(m, s)$ produces $wc \in \Sigma^{2m+s+1}$ admitting the same fold $M \in \mathcal{F}_\ell(m, s + 1)$. Since $(w, c) \mapsto wc$ is injective,
   $$N_{\ell, R}(m, s + 1) \ge q N_{\ell, R}(m, s) \ge N_{\ell, R}(m, s).$$
3. *Concatenation supermultiplicativity:* Let $m_1, m_2 \ge 1$ and $s_1, s_2 \ge 0$, with $n_r = 2m_r + s_r$. If $w^{(r)} \in \Sigma^{n_r}$ admits $M_r \in \mathcal{F}_\ell(m_r, s_r)$ ($r = 1, 2$), then $w^{(1)} w^{(2)} \in \Sigma^{n_1 + n_2}$ admits $M_1 \cup \{(i + n_1, j + n_1) : (i, j) \in M_2\} \in \mathcal{F}_\ell(m_1 + m_2, s_1 + s_2)$, since shifts preserve pair spans and the two matchings occupy disjoint intervals. By injectivity of concatenation at fixed lengths,
   $$N_{\ell, R}(m_1 + m_2, s_1 + s_2) \ge N_{\ell, R}(m_1, s_1)\, N_{\ell, R}(m_2, s_2).$$

**Proof of Part 1.** Fix $\ell \ge 0$ and $t > 0$, and set $m_0 := m_0(\ell, t) = \max(1, \lceil \ell / t \rceil)$. For every integer $m \ge m_0$, we have $\lfloor t m \rfloor \ge \ell$, so $a_m := \log N_{\ell, R}(m, \lfloor t m \rfloor)$ is finite and satisfies
$$\log D + \frac{\lfloor tm \rfloor}{m}\log q \le \frac{a_m}{m} \le \left(2 + \frac{\lfloor tm \rfloor}{m}\right)\log q \le (2 + t)\log q.$$
In particular $a_m \ge 0$ and $L := \sup_{p \ge m_0} \frac{a_p}{p} \in [\log D, (2 + t)\log q]$. For any $m_1, m_2 \ge m_0$, we have $\lfloor t(m_1 + m_2) \rfloor \ge \lfloor t m_1 \rfloor + \lfloor t m_2 \rfloor$, so monotonicity in $s$ and concatenation supermultiplicativity yield $a_{m_1 + m_2} \ge a_{m_1} + a_{m_2}$.

Fix any integer $p \ge m_0$. For every integer $m \ge m_0 + p$, write $m - m_0 = k p + r'$ with integer $k \ge 1$ and $0 \le r' \le p - 1$, and put $r := m_0 + r' \in \{m_0, \dots, m_0 + p - 1\}$. By induction on $k \ge 1$, superadditivity gives $a_{kp} \ge k a_p$, and since $kp \ge m_0$ and $r \ge m_0$,
$$a_m = a_{kp + r} \ge a_{kp} + a_r \ge k a_p + a_r = \frac{m - r}{p} a_p + a_r.$$
Dividing by $m$ and letting $m \to \infty$ (with $r$ bounded and $a_r \ge 0$) yields $\liminf_{m \to \infty} a_m / m \ge a_p / p$. Taking the supremum over $p \ge m_0$ gives $\liminf_{m \to \infty} a_m / m \ge L \ge \limsup_{m \to \infty} a_m / m$, so $G_{\ell, R}(t) = L \in [\log D, (2 + t)\log q]$ exists and is finite. In particular,
$$G_{\ell, R}(t) \ge \frac{1}{m} \log N_{\ell, R}(m, s) \qquad \text{whenever } m \ge 1 \text{ and } \ell \le s \le t m.\tag{1.1}$$

*Monotonicity, concavity, and continuity:* If $0 < t_1 < t_2$, then $\lfloor t_1 m \rfloor \le \lfloor t_2 m \rfloor$ for all $m$, so monotonicity in $s$ gives $G_{\ell, R}(t_1) \le G_{\ell, R}(t_2)$. Next, let $0 < t_1 \le t_2$ and let $\lambda = p / (p + r) \in (0, 1) \cap \mathbb{Q}$ with positive integers $p, r$. For every sufficiently large integer $k$ (so $kp \ge m_0(\ell, t_1)$ and $kr \ge m_0(\ell, t_2)$), we have $\lfloor (\lambda t_1 + (1 - \lambda) t_2) k(p + r) \rfloor = \lfloor t_1 k p + t_2 k r \rfloor \ge \lfloor t_1 k p \rfloor + \lfloor t_2 k r \rfloor$, whence monotonicity and concatenation give
$$N_{\ell, R}\!\big(k(p+r), \lfloor (\lambda t_1 + (1-\lambda)t_2) k(p+r) \rfloor\big) \ge N_{\ell, R}(kp, \lfloor t_1 kp \rfloor)\, N_{\ell, R}(kr, \lfloor t_2 kr \rfloor).$$
Taking $\frac{1}{k(p+r)}\log$ and letting $k \to \infty$ gives $G_{\ell, R}(\lambda t_1 + (1 - \lambda) t_2) \ge \lambda G_{\ell, R}(t_1) + (1 - \lambda) G_{\ell, R}(t_2)$. For arbitrary real $\lambda \in (0, 1)$, choose rationals $\lambda_j \in (0, 1) \cap \mathbb{Q}$ with $\lambda_j \downarrow \lambda$. Since $t_1 \le t_2$, we have $\lambda_j t_1 + (1 - \lambda_j) t_2 \le \lambda t_1 + (1 - \lambda) t_2$, so monotonicity gives
$$G_{\ell, R}(\lambda t_1 + (1 - \lambda) t_2) \ge G_{\ell, R}(\lambda_j t_1 + (1 - \lambda_j) t_2) \ge \lambda_j G_{\ell, R}(t_1) + (1 - \lambda_j) G_{\ell, R}(t_2) \xrightarrow{j \to \infty} \lambda G_{\ell, R}(t_1) + (1 - \lambda) G_{\ell, R}(t_2).$$
Thus $G_{\ell, R}$ is concave on the open interval $(0, \infty)$, hence automatically continuous there. Since $G_{\ell, R}$ is nondecreasing and bounded below by $\log D$ (and above by $(2 + t)\log q$), the right-hand limit $G_{\ell, R}(0^+) = \lim_{t \to 0^+} G_{\ell, R}(t)$ exists and lies in $[\log D, 2\log q]$. $\square$

---

## 2. Three-Class Pairing-Graph Trichotomy (Part 2) and Zero-Gap Jump (Part 3.1)

### 2.1 Spectral and rank classification of symmetric $0$-$1$ matrices

Let $\lambda_1, \dots, \lambda_q \in \mathbb{R}$ be the eigenvalues of the real symmetric $0$-$1$ matrix $A$, ordered so that $\rho(A) = |\lambda_1| \ge |\lambda_2| \ge \dots \ge |\lambda_q|$. Because $A_{xy} \in \{0, 1\}$, we have $A_{xy}^2 = A_{xy}$, so
$$D = \sum_{x, y \in \Sigma} A_{xy} = \sum_{x, y \in \Sigma} A_{xy}^2 = \mathrm{Tr}(A^2) = \sum_{i=1}^{q} \lambda_i^2 \ge \lambda_1^2 = \rho(A)^2.$$
Since $D \ge 1$, we have $\lambda_1 \ne 0$, and equality $\rho(A)^2 = D$ holds if and only if $\lambda_2 = \dots = \lambda_q = 0$, i.e., if and only if $\mathrm{rank}(A) = 1$.

- **Characterization of $b = 0$:** Since $0 \le d_x \le q$ for all $x \in \Sigma$, $b = \frac{1}{2D}\sum_x d_x(q - d_x) = 0$ holds if and only if $d_x \in \{0, q\}$ for every $x$. Because $D \ge 1$, some $x_0$ has $d_{x_0} > 0$, hence $d_{x_0} = q$. By symmetry of $A$, $A_{y, x_0} = A_{x_0, y} = 1$ for all $y \in \Sigma$, so $d_y \ge 1$ and hence $d_y = q$ for every $y \in \Sigma$, i.e., $A = J$ ($R = \Sigma \times \Sigma$). Conversely $A = J \implies b = 0$.
- **Characterization of $\mathrm{rank}(A) = 1$:** If $A \in \{0, 1\}^{\Sigma \times \Sigma}$ is symmetric of rank $1$, write $A = \lambda v v^T$ with $\lambda \ne 0$ and $v \ne 0$, and let $S := \{x \in \Sigma : v_x \ne 0\} \ne \emptyset$. For every $x \in S$, $A_{xx} = \lambda v_x^2 \ne 0$, so $A_{xx} = 1$, forcing $\lambda > 0$ and $|v_x| = \lambda^{-1/2}$. For any $x, y \in S$, $A_{xy} = \lambda v_x v_y \in \{+1, -1\} \cap \{0, 1\} = \{1\}$, so all $v_x$ ($x \in S$) share the same sign and $A = \mathbf{1}_S \mathbf{1}_S^T$ ($R = S \times S$). Conversely, $A = \mathbf{1}_S \mathbf{1}_S^T$ has rank $1$. When $S = \Sigma$ this is Class I ($b = 0$); when $1 \le |S| < q$ this is Class II ($b = (q - |S|)/2 > 0$ and $\rho(A)^2 = D$).
- **Class III ($\mathrm{rank}(A) \ge 2$):** All remaining nonempty symmetric $0$-$1$ matrices have $\mathrm{rank}(A) \ge 2$, equivalently $0 < \rho(A)^2 < D$; since $\mathrm{rank}(J) = 1$, they automatically have $b > 0$. If $R$ is nonempty and irreflexive ($A_{xx} = 0$ for all $x$), then $\sum_{i=1}^q \lambda_i = \mathrm{Tr}(A) = 0$ while $\sum_{i=1}^q \lambda_i^2 = D \ge 1$, so $A$ has both a positive and a negative eigenvalue, hence $\mathrm{rank}(A) \ge 2$.

### 2.2 Class I and Class II exact formulas

- **Class I ($R = \Sigma \times \Sigma$):** For every $\ell \ge 0$, every $t > 0$, and every $m \ge m_0(\ell, t)$, we have $s = \lfloor tm \rfloor \ge \ell$, so the single nested stem $M_0 \in \mathcal{F}_\ell(m, s)$ is admitted by every word in $\Sigma^{2m+s}$. Thus $N_{\ell, R}(m, s) = q^{2m+s}$ and $G_{\ell, R}(t) = \lim_{m \to \infty} \frac{2m + \lfloor tm \rfloor}{m} \log q = (2 + t)\log q$.

- **Class II ($R = S \times S$, $1 \le k := |S| < q$):** Here $D = k^2$, $2b = q - k$, and $4b = 2(q - k)$. Fix any $\ell \ge 0$, $t > 0$, and $m \ge m_0(\ell, t)$, and put $s := \lfloor tm \rfloor \ge \ell$ and $n := 2m + s \ge 2m + \ell$. Set $a_r := \binom{n}{r} k^r (q - k)^{n - r}$ for $0 \le r \le n$ (the number of words in $\Sigma^n$ containing exactly $r$ letters from $S$).
  - *Upper bound:* Every fold $M \in \mathcal{F}_\ell(m, s)$ has $2m$ paired positions, all of which must carry letters from $S$. Hence $N_{\ell, R}(m, s) \le \sum_{r = 2m}^{n} a_r$.
  - *Lower bound:* Take any word $w \in \Sigma^n$ containing $r \ge 2m + \ell$ letters from $S$, at positions $1 \le p_1 < p_2 < \dots < p_r \le n$. Because $p_m < p_{m+1} < \dots < p_{m+\ell+1}$ are strictly increasing integers, $p_{m+\ell+1} - p_m - 1 \ge \ell$. Therefore the nested matching $M = \{(p_j, p_{2m + \ell + 1 - j}) : 1 \le j \le m\}$ belongs to $\mathcal{F}_\ell(m, s)$ and is admitted by $w$. Hence
    $$\sum_{r = 2m + \ell}^{n} a_r \le N_{\ell, R}(m, s) \le \sum_{r = 2m}^{n} a_r.$$
  - *Limit evaluation:*
    - If $t > \frac{2(q - k)}{k}$, then $\frac{k}{q} n = \frac{k(2 + t)}{q} m + O(1) > 2m + \ell$ for all large $m$. Setting $r^* := \lfloor \frac{k}{q} n \rfloor \ge 2m + \ell$, Stirling's formula gives $a_{r^*} = \Omega(n^{-1/2} q^n)$, while $N_{\ell, R}(m, s) \le q^n$, so $G_{\ell, R}(t) = (2 + t)\log q$.
    - If $t = \frac{2(q - k)}{k}$, then $r := 2m + \ell$ satisfies $r / n = \frac{k}{q} + O(1/m)$, so Stirling's formula gives $\frac{1}{m}\log a_{2m + \ell} \to \frac{2 + t}{1} \big(\frac{k}{q}\log q + \frac{q-k}{q}\log q\big) = (2 + t)\log q$, while $N_{\ell, R}(m, s) \le q^n$, so $G_{\ell, R}(t) = (2 + t)\log q$.
    - If $0 < t < \frac{2(q - k)}{k}$, then for every $2m \le r < n$,
      $$\frac{a_{r+1}}{a_r} = \frac{n - r}{r + 1}\cdot\frac{k}{q - k} \le \frac{s}{2m}\cdot\frac{k}{q - k} \le \frac{t k}{2(q - k)} < 1,$$
      so $a_r$ is strictly decreasing for $r \ge 2m$. Thus $a_{2m + \ell} \le N_{\ell, R}(m, s) \le (s + 1) a_{2m}$. Moreover, since $\frac{a_{2m + j}}{a_{2m + j + 1}} = \frac{2m + j + 1}{s - j} \cdot \frac{q - k}{k}$ with $2m + j + 1 \le n$, $s - j \ge 1$, and $\frac{q - k}{k} \le q - 1 < q$ for every $0 \le j < \ell$ (when $s \ge \ell$; the empty product is $1$ at $\ell = 0$),
      $$\frac{a_{2m}}{a_{2m + \ell}} = \prod_{j=0}^{\ell - 1} \left(\frac{2m + j + 1}{s - j} \cdot \frac{q - k}{k}\right) \le (n q)^\ell \qquad (\text{for } s \ge \ell),$$
      whose logarithm divided by $m$ vanishes as $m \to \infty$. By Stirling's formula applied to $a_{2m} = \binom{2m + s}{2m} k^{2m} (q - k)^s$ with $s / m \to t$,
      $$G_{\ell, R}(t) = \lim_{m \to \infty} \frac{1}{m}\log a_{2m} = 2\log k + t\log(q - k) + (2 + t)\log(2 + t) - 2\log 2 - t\log t.$$
  - *Small-$t$ expansion:* For $0 < t < \min\bigl(2, \frac{2(q-k)}{k}\bigr)$, using $2\log k = \log D$, $2(q - k) = 4b$, and $(2 + t)\log(2 + t) - 2\log 2 = t\log 2 + (2 + t)\log(1 + t/2)$,
    $$G_{\ell, R}(t) = \log D + t\log\!\left(\frac{4b}{t}\right) + (2 + t)\left(\frac{t}{2} - \frac{t^2}{8} + \frac{t^3}{24} + O(t^4)\right) = \log D + t\log\!\left(\frac{4be}{t}\right) + \frac{1}{4} t^2 - \frac{1}{24} t^3 + O(t^4),$$
    which yields $G_{\ell, R}(0^+) = \log D$ for every $\ell \ge 0$.

### 2.3 Well-definedness and rationality of $\mathsf{S}(A)$ and $c_{\mathrm{stem}}(A)$ in Class III

Let $A$ be in Class III ($\mathrm{rank}(A) \ge 2$, so $\rho(A)^2 < D$ and $b > 0$). Let $\{v_1, \dots, v_q\}$ be an orthonormal eigenbasis of $A$ with $A v_i = \lambda_i v_i$. Then the matrices $E_{ij} := v_i v_j^T$ ($1 \le i, j \le q$) form an orthonormal eigenbasis of $\mathcal{A}(X) = A X A$ with respect to the Frobenius inner product $\langle X, Y \rangle_F = \mathrm{Tr}(X^T Y)$, with eigenvalues $\lambda_i \lambda_j$ satisfying $|\lambda_i \lambda_j| \le \rho(A)^2 < D$. Hence $\mathcal{I} - D^{-1}\mathcal{A}$ is symmetric positive definite (all eigenvalues $\ge 1 - \rho(A)^2 / D > 0$), invertible, and its Neumann series converges absolutely:
$$\left(\mathcal{I} - \frac{1}{D}\mathcal{A}\right)^{-1} = \sum_{d=0}^{\infty} \frac{\mathcal{A}^d}{D^d}.$$
Taking the inner product with $N := J - A$ gives
$$\mathsf{S}(A) = \left\langle N,\; \left(\mathcal{I} - \frac{1}{D}\mathcal{A}\right)^{-1} N \right\rangle_F = \sum_{d=0}^{\infty} \frac{\mathrm{Tr}(N A^d N A^d)}{D^d} > 0$$
(strictly positive because $N \ne 0$ since $A \ne J$, and $\mathcal{I} - D^{-1}\mathcal{A}$ is positive definite). Moreover, in the standard matrix basis, $\mathcal{I} - D^{-1}\mathcal{A}$ has rational matrix $I_{q^2} - D^{-1}(A \otimes A) \in \mathbb{Q}^{q^2 \times q^2}$ and $N$ has integer entries, so $\mathsf{S}(A) \in \mathbb{Q}_{>0}$. Since $b, g_2(A), r_2(A) \in \mathbb{Q}$ with $b > 0$, we obtain $\kappa(A), c_{\mathrm{stem}}(A) \in \mathbb{Q}$. This completes the proof of Part 2. $\square$

### 2.4 Proof of Part 3.1 ($\ell = 0$ zero-gap jump)

Let $A$ be in Class III ($\mathrm{rank}(A) \ge 2$). At $\ell = 0$, $m = 2$, $s = 0$ ($n = 4$), the two non-crossing matchings of size $2$ on $\{1, 2, 3, 4\}$ are $M_1 = \{(1, 2), (3, 4)\}$ and $M_2 = \{(1, 4), (2, 3)\}$. A word $w_1 w_2 w_3 w_4 \in \Sigma^4$ lies in $W_R(M_1) \cap W_R(M_2)$ if and only if $(w_1, w_2), (w_2, w_3), (w_3, w_4), (w_4, w_1) \in R$, i.e., a closed walk of length $4$ in $R$. Thus $|W_R(M_1) \cap W_R(M_2)| = \mathrm{Tr}(A^4) = \sum_{i=1}^q \lambda_i^4$, and inclusion–exclusion gives
$$N_{0, R}(2, 0) = |W_R(M_1) \cup W_R(M_2)| = 2 D^2 - \mathrm{Tr}(A^4).$$
Because $\mathrm{rank}(A) \ge 2$, at least two eigenvalues $\lambda_i$ are nonzero, so $\sum_{i=1}^q \lambda_i^4 < \left(\sum_{i=1}^q \lambda_i^2\right)^2 = D^2$ strictly; hence $N_{0, R}(2, 0) = 2 D^2 - \mathrm{Tr}(A^4) > D^2$. For every $t > 0$ and every integer $k \ge 1$, monotonicity in $s$ and concatenation supermultiplicativity give $N_{0, R}(2k, \lfloor 2tk \rfloor) \ge N_{0, R}(2k, 0) \ge N_{0, R}(2, 0)^k$. Taking $\frac{1}{2k}\log$ and letting $k \to \infty$ yields $G_{0, R}(t) \ge \frac{1}{2}\log(2 D^2 - \mathrm{Tr}(A^4)) > \log D$ for every $t > 0$, and hence $G_{0, R}(0^+) \ge \frac{1}{2}\log(2 D^2 - \mathrm{Tr}(A^4)) > \log D$. Together with Parts 2.1 and 2.2, among all relations with $b > 0$, $G_{0, R}(0^+) > \log D$ holds if and only if $\mathrm{rank}(A) \ge 2$. $\square$

---

## 3. Universal Two-Matching Spectral Contraction

For the remainder of Sections 3–6, fix a pairing relation $(\Sigma, R)$ in Class III ($\mathrm{rank}(A) \ge 2$, so $b > 0$ and $\gamma := \rho(A)^2 / D \in (0, 1)$).

**Lemma 1 (Universal two-matching spectral bound).** *Define*
$$\gamma := \frac{\rho(A)^2}{D} \in (0, 1), \qquad \beta_1 := \frac{\mathbf{1}^T A^3 \mathbf{1}}{D^2}, \qquad k_0 := \left\lceil \frac{\log q}{\log(1/\gamma)} \right\rceil + 1, \qquad \theta_A := \max\!\left(\gamma^{1/2},\; \frac{D}{q^2},\; \beta_1^{1/(2k_0)}\right).$$
*Then $\theta_A \in (0, 1)$, and for every matching $M$ on $\{1, \dots, n\}$ and every matching $Q$ on $\{1, \dots, n\}$ with $Q \cap M = \emptyset$, under the uniform distribution on $W_R(M)$ (paired couples independent uniform in $R$, remaining letters independent uniform in $\Sigma$),*
$$\mathbb{P}_{w \sim \mathrm{Unif}(W_R(M))}\!\bigl((w_x, w_y) \in R \text{ for all } (x, y) \in Q\bigr) \le \theta_A^{|Q|}.$$

*Proof.* First we show $\theta_A < 1$. We already have $\gamma < 1$, and $D / q^2 < 1$ because $A \ne J$ ($\mathrm{rank}(A) \ge 2$). For $\beta_1$:
$$\mathbf{1}^T A^3 \mathbf{1} = \sum_{x, y \in \Sigma} d_x A_{xy} d_y \le \sum_{x, y \in \Sigma} d_x d_y = D^2.$$
Equality would force $A_{xy} = 1$ for all $x, y \in S := \{z \in \Sigma : d_z > 0\}$ (and $A_{xy} = 0$ whenever $x \notin S$ or $y \notin S$), giving $A = \mathbf{1}_S \mathbf{1}_S^T$ of rank $1$, contradicting $\mathrm{rank}(A) \ge 2$. Hence $\beta_1 < 1$, and therefore $\theta_A \in (0, 1)$.

Now color edges of $M$ blue and edges of $Q$ red in the simple graph $G = (\{1, \dots, n\}, M \cup Q)$. Since $Q \cap M = \emptyset$ and every vertex has degree $\le 1$ in each color, every connected component $C$ containing $k = k_C \ge 1$ red edges is either an alternating even cycle ($k \ge 2$ red, $k$ blue) or an alternating path ($k \ge 1$ red, $b_C \in \{k - 1, k, k + 1\}$ blue). Different components occupy disjoint sets of blue pairs and unpaired vertices, so their red-validity events are mutually independent under $\mathrm{Unif}(W_R(M))$. Let $P(C)$ be the red-validity probability of component $C$, and let $\{v_1, \dots, v_q\}$ be an orthonormal eigenbasis of $A$ with eigenvalues $\lambda_1, \dots, \lambda_q$. We check $P(C) \le \theta_A^k$ in all four cases:

1. *Even cycle ($k \ge 2$ red, $k$ blue):*
   $$P(C) = \frac{\mathrm{Tr}(A^{2k})}{D^k} = \sum_{i=1}^q \left(\frac{\lambda_i^2}{D}\right)^k \le \gamma^{k - 1} \sum_{i=1}^q \frac{\lambda_i^2}{D} = \gamma^{k - 1} \le \gamma^{k/2} \le \theta_A^k.$$
2. *Blue–red path ($k \ge 1$ red, $k$ blue, $1$ unpaired endpoint):* Since $\sum_{i=1}^q (\mathbf{1}^T v_i)^2 = \|\mathbf{1}\|_2^2 = q$,
   $$P(C) = \frac{\mathbf{1}^T A^{2k} \mathbf{1}}{q D^k} = \frac{1}{q} \sum_{i=1}^q (\mathbf{1}^T v_i)^2 \left(\frac{\lambda_i^2}{D}\right)^k \le \gamma^k \le \theta_A^k.$$
3. *Red–red path ($k \ge 1$ red, $k - 1$ blue, $2$ unpaired endpoints):* For $k = 1$, $P(C) = \frac{\mathbf{1}^T A \mathbf{1}}{q^2} = \frac{D}{q^2} \le \theta_A$. For $k \ge 2$, using $\rho(A) \le \|A\|_\infty \le q$,
   $$P(C) = \frac{\mathbf{1}^T A^{2k - 1} \mathbf{1}}{q^2 D^{k - 1}} \le \frac{\|\mathbf{1}\|_2^2\, \rho(A)^{2k - 1}}{q^2 D^{k - 1}} = \frac{\rho(A)}{q}\, \gamma^{k - 1} \le \gamma^{k - 1} \le \gamma^{k/2} \le \theta_A^k.$$
4. *Blue–blue path ($k \ge 1$ red, $k + 1$ blue, $0$ unpaired endpoints):*
   - If $1 \le k < 2 k_0$: dropping all red-edge constraints except the first gives $P(C) \le \frac{\mathbf{1}^T A^3 \mathbf{1}}{D^2} = \beta_1 \le (\beta_1^{1/(2k_0)})^k \le \theta_A^k$.
   - If $k \ge 2 k_0$: using $\|A \mathbf{1}\|_2^2 = \sum_x d_x^2 \le q D$ and $\rho(A) < \sqrt{D}$,
     $$P(C) = \frac{(A\mathbf{1})^T A^{2k - 1} (A\mathbf{1})}{D^{k + 1}} \le \frac{\|A\mathbf{1}\|_2^2\, \rho(A)^{2k - 1}}{D^{k + 1}} \le \frac{q}{\sqrt{D}}\, \gamma^{k - 1/2} \le q\, \gamma^{k - 1/2}.$$
     By definition of $k_0$, $q \le \gamma^{-(k_0 - 1)}$, so $q\, \gamma^{k - 1/2} \le \gamma^{k - k_0 + 1/2} \le \gamma^{k/2} \le \theta_A^k$ (as $k \ge 2 k_0 \implies k - k_0 + 1/2 > k/2$).

Multiplying $P(C) \le \theta_A^{k_C}$ over all components $C$ yields $\prod_C P(C) \le \theta_A^{|Q|}$. $\square$

---

## 4. String-Pair Factorization and Tree Generating Function Upper Bounds

### 4.1 String pairs and exact $\mathcal{C}_B$ counts

For strings $u, v \in \Sigma^*$, an *alignment* is an order-preserving partial matching of positions of $u$ with positions of $v$ whose matched letters satisfy $u_a \sim v_b$. Let $\mathrm{LCS}(u, v)$ be the maximum size of an alignment, and put
$$e(u, v) := |u| + |v| - 2\,\mathrm{LCS}(u, v) \ge 0.$$
Clearly $\mathrm{LCS}(u u', v v') \ge \mathrm{LCS}(u, v) + \mathrm{LCS}(u', v')$. Write $u^-$ for $u$ with its last letter deleted, reserve $U_r$ and $V_r$ for the prefixes of length $r$ of $U$ and $V$, and write $U[r]$ and $V[r]$ for their $r$-th individual letters ($1 \le r \le |U|$ and $1 \le r \le |V|$). For every integer $B \ge 1$, define
$$\mathcal{C}_B := \bigl\{(u, v) \in \Sigma^* \times \Sigma^* : \mathrm{LCS}(u, v) = B,\; \mathrm{LCS}(u^-, v) = \mathrm{LCS}(u, v^-) = B - 1\bigr\},$$
$$Y_B(x) := \sum_{(u, v) \in \mathcal{C}_B} x^{e(u, v)} =: \sum_{j = 0}^{\infty} y_j(B)\, x^j.$$
For $(u, v) \in \mathcal{C}_B$, every maximum alignment must use the last letter of $u$ and the last letter of $v$, hence matches them to each other.

**Lemma 2 (Minimal-cut factorization).** *If $\mathrm{LCS}(U, V) = m = k B + r$ with integers $k \ge 0$ and $0 \le r < B$, then $(U, V)$ can be written as a concatenation of $k$ members of $\mathcal{C}_B$ followed by one pair with $\mathrm{LCS} = r$, with $e$ additive across all factors. Consequently, for every real $x \in (0, 1/q)$,*
$$\sum_{\mathrm{LCS}(U, V) = m} x^{e(U, V)} \le Y_B(x)^k\, D^r (1 - q x)^{-2r - 2}.$$

*Proof.* Suppose $m \ge B$. Cutting a maximum alignment of $(U, V)$ immediately after its $B$-th matched pair produces $(a, c)$ with $\mathrm{LCS}(U_a, V_c) \ge B$ and remaining suffixes $(U', V')$ having $\mathrm{LCS}(U', V') \ge m - B$; superadditivity forces equality in both. Choose such $(a, c)$ minimizing $a + c$. If $\mathrm{LCS}(U_{a - 1}, V_c) = B$, then the suffix pair after $(a - 1, c)$ extends $(U', V')$, so its LCS is $\ge m - B$ and by superadditivity equals $m - B$, contradicting minimality of $a + c$. Similarly $\mathrm{LCS}(U_a, V_{c - 1}) = B - 1$, so $(U_a, V_c) \in \mathcal{C}_B$. Iterating $k$ times yields the factorization, and $e$ is additive because lengths and LCS add. Since concatenation of the $k + 1$ factors determines $(U, V)$ and $x > 0$,
$$\sum_{\mathrm{LCS}(U, V) = m} x^{e(U, V)} \le Y_B(x)^k \sum_{\mathrm{LCS}(u, v) = r} x^{e(u, v)}.$$
Every pair $(u, v)$ with $\mathrm{LCS}(u, v) = r$ is determined by $r$ matched pairs in $R$ ($D^r$ choices) and arbitrary strings over $\Sigma$ in the $2(r + 1)$ gaps around them, so the final sum is bounded above by $D^r \bigl(\sum_{j \ge 0} (q x)^j\bigr)^{2r + 2} = D^r (1 - q x)^{-2r - 2}$ for $0 < x < 1/q$. $\square$

**Lemma 3 (Exact low-defect counts in $\mathcal{C}_B$).** *For every Class III matrix $A$ and every integer $B \ge 1$:*
1. $y_0(B) = D^B$ and $y_1(B) = 4 b B\, D^B$;
2. $y_2(B) = D^B\bigl(8 b^2 B^2 + \kappa(A) B + O_A(1)\bigr)$, where $\kappa(A) = 2 g_2(A) + 2 r_2(A) - 8 b^2 - \mathsf{S}(A)$;
3. $y_j(B) \le \binom{2B + j - 1}{j} q^j D^B$ for every integer $j \ge 0$.

*Proof.*
*Part (3) and $j = 0$:* Every $(u, v) \in \mathcal{C}_B$ with $e(u, v) = j$ admits a maximum alignment of $B$ pairs ending with $(u_{|u|}, v_{|v|}) \in R$, leaving $j$ unmatched letters distributed across the $2B$ gaps preceding the $B$ matched positions in $u$ and $v$. Choosing gap sizes ($\binom{2B + j - 1}{j}$), matched pairs ($D^B$), and unmatched letters ($q^j$) yields (3). At $j = 0$, $(u, v) \in \mathcal{C}_B$ iff $|u| = |v| = B$ and $u_k \sim v_k$ for all $1 \le k \le B$, so $y_0(B) = D^B$.

*One-sided members ($|u| = B + j, |v| = B$, or vice versa):* For $|u| = B + j$ and $|v| = B$, $\mathrm{LCS}(u, v) = B$ holds iff all letters of $v$ embed in order into $u$, which holds iff the greedy (leftmost) embedding of $v$ into $u$ succeeds; then $\mathrm{LCS}(u, v^-) = B - 1$ is automatic, and $\mathrm{LCS}(u^-, v) = B - 1$ holds iff the greedy embedding lands on the final letter of $u$. Before matching $v_k = y$, the greedy scan skips any number of letters $\not\sim y$ ($q - d_y$ choices each) and then picks a partner $\sim y$ ($d_y$ choices). Therefore the generating function of one-sided members with $|u| \ge |v| = B$ is
$$\left(\sum_{y \in \Sigma} \frac{d_y}{1 - (q - d_y) x}\right)^B = D^B\bigl(1 + 2 b x + g_2(A) x^2 + O_A(x^3)\bigr)^B,$$
because $\frac{1}{D}\sum_y d_y(q - d_y) = 2b$ and $\frac{1}{D}\sum_y d_y(q - d_y)^2 = g_2(A)$. By symmetry between $u$ and $v$, we obtain $y_1(B) = 2 \cdot 2b B\, D^B = 4b B\, D^B$, and one-sided members contribute $2 D^B \left[\binom{B}{2} 4 b^2 + B g_2(A)\right]$ to $y_2(B)$.

*Two-sided members with $j = 2$:* Here $|u| = |v| = n := B + 1$ and $\mathrm{LCS}(u, v) = B$. Let $T_B$ count such pairs in $\mathcal{C}_B$. An alignment of size $n - 1$ leaves one letter $u_\alpha$ and one letter $v_\beta$ unmatched. Call it *type X* with range $[a, c] = [\alpha, \beta]$ if $\alpha \le \beta$: it requires $u_k \sim v_k$ for $k \notin [a, c]$ and $u_{k+1} \sim v_k$ for $a \le k < c$. *Type Y* ($\alpha \ge \beta$) is symmetric with $u, v$ exchanged. Condition $\mathrm{LCS}(u, v) = B$ means that not all $u_k \sim v_k$ (so the first mismatch index $i$ and last mismatch index $j$ with $u_k \not\sim v_k$ exist, $1 \le i \le j \le n$) and a type X or type Y alignment exists. Every valid type X range $[a, c]$ satisfies $a \le i \le j \le c$, and if $[a, c]$ is valid then so are $[i, c]$ and $[i, j]$. For $1 \le c \le n$, let $X_c$ be the set of non-fully-matched pairs $(u, v)$ admitting a type X alignment whose largest valid right endpoint of a range $[i, c]$ is $c$; define $Y_c$ symmetrically, and put $X = \bigsqcup_{c=1}^n X_c$ and $Y = \bigsqcup_{c=1}^n Y_c$. Because $\mathrm{LCS}(u^-, v) = \mathrm{LCS}(u, v^-) = B - 1$ holds iff no maximum alignment omits $u_n$ or $v_n$—equivalently, no valid range of type X or Y ends at $n$—we have
$$T_B = |(X \cup Y) \setminus (X_n \cup Y_n)| = |X| + |Y| - |X \cap Y| - |X_n| - |Y_n| + |X_n \cap Y_n| = 2 \sum_{c=1}^{B} |X_c| - |X \cap Y| + |X_n \cap Y_n|.$$

1. *$\sum_{c=1}^{B} |X_c|$:* Fix $1 \le i \le c \le B$. Membership in $X_c$ with first mismatch $i$ means: $u_k \sim v_k$ for $k < i$ and $k > c$, $u_{k+1} \sim v_k$ for $i \le k < c$, $u_i \not\sim v_i$ (first mismatch at $i$), and $u_{c+1} \not\sim v_c$ (maximality of $c$, since $[i, c+1]$ fails).
   - If $i < c$: the $B$ matched couples $\{(u_k, v_k) : k < i \text{ or } k > c\} \cup \{(u_{k+1}, v_k) : i \le k < c\}$ are disjoint and free in $R$. The two remaining letters $u_i$ and $v_c$ are constrained only by $u_i \not\sim v_i$ (where $v_i$ sits in couple $(u_{i+1}, v_i)$) and $v_c \not\sim u_{c+1}$ (where $u_{c+1}$ sits in the distinct couple $(u_{c+1}, v_{c+1})$). Summing over those two couples gives $\bigl(\sum_v d_v(q - d_v)\bigr)\bigl(\sum_u d_u(q - d_u)\bigr) = (2b D)^2$, times $D^{B - 2}$ for the other $B - 2$ couples, giving $4 b^2 D^B$.
   - If $i = c$: the $B$ matched couples are $(u_k, v_k)$ for $k \ne i$, and the remaining letters $(u_i, v_i)$ satisfy $u_i \not\sim v_i$ and $u_{i+1} \not\sim v_i$, where $(u_{i+1}, v_{i+1}) \in R$. Fixing $v_i = v$ gives $q - d_v$ choices for $u_i$ and $\sum_{u \not\sim v} d_u$ choices for $(u_{i+1}, v_{i+1})$, times $D^{B - 1}$ for the remaining $B - 1$ couples, yielding $D^{B-1} \sum_v (q - d_v)\sum_{u \not\sim v} d_u = r_2(A) D^B$.
   Summing over $1 \le i \le c \le B$ gives $\sum_{c=1}^{B} |X_c| = D^B \left[\binom{B}{2} 4 b^2 + B r_2(A)\right]$.

2. *$|X \cap Y|$:* Fix $1 \le i \le j \le n$ and set $d := j - i \in \{0, \dots, B\}$. Membership in $X \cap Y$ with first and last mismatches $i, j$ means $u_k \sim v_k$ for $k \notin [i, j]$ ($D^{B - d}$ choices), $u_i \not\sim v_i$, $u_j \not\sim v_j$, and $u_{k+1} \sim v_k$ and $u_k \sim v_{k+1}$ for $i \le k < j$. These shift adjacencies partition the $2(d + 1)$ position variables $\{u_k, v_k : i \le k \le j\}$ into two disjoint alternating paths of length $d$—namely $u_i - v_{i+1} - u_{i+2} - \cdots$ and $v_i - u_{i+1} - v_{i+2} - \cdots$—starting at $u_i, v_i$ and ending at $u_j, v_j$ (in the same order if $d$ is even, swapped if $d$ is odd), with non-adjacent endpoints. Because the two variable paths share no position variables, their letter assignments are independent unrestricted walks of length $d$ in $R$ given their endpoint letters. By symmetry of $A$ and $N = J - A$, the number of assignments on $[i, j]$ is
   $$I_d := \sum_{x \not\sim y} \sum_{x' \not\sim y'} (A^d)_{x x'} (A^d)_{y y'} = \mathrm{Tr}(N A^d N A^d).$$
   Since there are $n - d = B + 1 - d$ choices of $(i, j)$ with $j - i = d$,
   $$|X \cap Y| = D^B \sum_{d = 0}^{B} (B + 1 - d) \frac{I_d}{D^d}.$$
   Because $0 \le I_d = \langle N, \mathcal{A}^d N \rangle_F \le \|N\|_F^2 \rho(A)^{2d} \le q^2 \rho(A)^{2d}$ and $\gamma = \rho(A)^2 / D < 1$, both $\sum_{d = 0}^{\infty} I_d D^{-d} = \mathsf{S}(A)$ and $\sum_{d = 0}^{\infty} d\, I_d D^{-d}$ converge absolutely, while $\sum_{d > B} B I_d D^{-d} \le q^2 B \gamma^{B+1} / (1 - \gamma) = O_A(1)$. Thus $|X \cap Y| = D^B\bigl(B \mathsf{S}(A) + O_A(1)\bigr)$.

3. *$|X_n \cap Y_n|$:* If $(u, v) \in X_n \cap Y_n$ with first mismatch $i \in \{1, \dots, n\}$ and $d := n - i \in \{0, \dots, B\}$, then $u_k \sim v_k$ for $k < i$ ($D^{B - d}$ choices), while on $[i, n]$ both shifts $u_{k+1} \sim v_k$ and $u_k \sim v_{k+1}$ hold for $i \le k < n$ (forming two walks of length $d$ in $R$ on disjoint position-variable paths, with $u_i \not\sim v_i$ and no additional terminal restriction on $(u_n, v_n)$). Dropping the mismatch constraint $u_i \not\sim v_i$ for an upper bound (at $d = 0$, this relaxes the $q^2 - D$ nonedges $(u_n, v_n)$ to all $q^2 = (\mathbf{1}^T A^0 \mathbf{1})^2$ pairs) leaves at most $(\mathbf{1}^T A^d \mathbf{1})^2 \le \|\mathbf{1}\|_2^4 \rho(A)^{2d} = q^2 \rho(A)^{2d}$ choices on $[i, n]$, giving
   $$0 \le |X_n \cap Y_n| \le \sum_{d = 0}^{B} D^{B - d} (\mathbf{1}^T A^d \mathbf{1})^2 \le D^B \sum_{d = 0}^{\infty} q^2 \gamma^d = \frac{q^2}{1 - \gamma} D^B = O_A(D^B).$$

Combining the three pieces gives $T_B = D^B\bigl(4 b^2 B(B - 1) + (2 r_2(A) - \mathsf{S}(A)) B + O_A(1)\bigr)$. Adding the one-sided contribution $D^B\bigl(4 b^2 B(B - 1) + 2 g_2(A) B\bigr)$ yields
$$y_2(B) = D^B\Bigl(8 b^2 B^2 + \bigl(2 g_2(A) + 2 r_2(A) - 8 b^2 - \mathsf{S}(A)\bigr) B + O_A(1)\Bigr). \quad \square$$

**Corollary 4.** *For all $B \ge 1$ and $x > 0$ with $q B x \le 1/4$, both $Y = Y_B(x)$ and the truncation $Y = y_0(B) + y_1(B) x + y_2(B) x^2$ satisfy*
$$\frac{1}{B}\log \frac{Y}{D^B} = 4 b x + \kappa(A) x^2 + O_A\!\left(\frac{x^2}{B} + B^2 x^3\right).$$

*Proof.* For every $B \ge 1$ and $j \ge 0$, ordering each size-$j$ multiset from $\{1, \dots, 2B\}$ (equivalently, noting $\frac{2B + r - 1}{r} \le 2B$ for each $1 \le r \le j$) gives $\binom{2B + j - 1}{j} \le (2B)^j$. By Lemma 3(3), for $q B x \le 1/4$ (so $2 B q x \le 1/2$),
$$0 \le \sum_{j = 3}^{\infty} y_j(B) x^j \le D^B \sum_{j = 3}^{\infty} \binom{2B + j - 1}{j} (q x)^j \le D^B \sum_{j = 3}^{\infty} (2 B q x)^j = D^B \frac{(2 B q x)^3}{1 - 2 B q x} \le 16 D^B (B q x)^3 = O_A\bigl(D^B (B x)^3\bigr).$$
Moreover, $u := Y / D^B - 1$ satisfies $0 \le u \le \sum_{j = 1}^{\infty} (2 B q x)^j \le 4 B q x \le 1$, so $u - \frac{1}{2} u^2 \le \log(1 + u) \le u - \frac{1}{2} u^2 + \frac{1}{3} u^3$. Since $y_1(B) / D^B = 4 b B$ and $y_2(B) / D^B = 8 b^2 B^2 + \kappa(A) B + O_A(1)$, expanding $u - \frac{1}{2} u^2 + O(u^3)$ cancels $\frac{1}{2}(4 b B)^2 = 8 b^2 B^2$ and yields the claim upon dividing by $B$. $\square$

### 4.2 Tree generating function and upper bounds (Propositions U1 and U2)

Fix an integer $\ell \ge 1$. For any word $w \in \Sigma^*$ (including the empty word of length $0$), let $\mu_\ell(w) \in \{0, 1, \dots, |w|\}$ be the minimum number of unpaired positions in a fold of $w$ under $R$ with minimum hairpin loop $\ell$. For real weights $x \in (0, 1/q)$ and $z \ge 0$, define the nonnegative series
$$Z_\ell(z, x) := \sum_{w \in \Sigma^*} z^{(|w| - \mu_\ell(w))/2}\, x^{\mu_\ell(w)}, \qquad X(z, x) := \sum_{\substack{u, v \in \Sigma^* \\ \mathrm{LCS}(u, v) \ge 1}} z^{\mathrm{LCS}(u, v)}\, x^{e(u, v)},$$
and put $o := (1 - q x)^{-1} > 1$ and $h_\ell := (q x)^\ell o > 0$.

If $w \in \Sigma^{2m+s}$ is counted by $N_{\ell, R}(m, s)$, then $\mu_\ell(w) = s - 2i$ for some integer $i \ge 0$, so $w$ contributes $z^{m + i} x^{s - 2i} = z^m x^s (z / x^2)^i$ to $Z_\ell(z, x)$. Because all terms of $Z_\ell(z, x)$ are nonnegative and $z / x^2 \ge 1$ whenever $z \ge x^2 > 0$,
$$N_{\ell, R}(m, s) \le z^{-m} x^{-s} Z_\ell(z, x) \qquad \text{for all } 0 < x < \frac{1}{q},\; z \ge x^2,\; m \ge 1,\; s \ge 0.\tag{4.1}$$

**Lemma 5 (Chain-tree generating function bound).** *Let $\ell \ge 1$, $0 < x < 1/q$, and $z \ge 0$. If $o \sqrt{h_\ell} < 1$ and*
$$X(z, x) \left(h_\ell + \frac{o^3 h_\ell}{1 - o \sqrt{h_\ell}}\right) \le \sqrt{h_\ell},$$
*then $Z_\ell(z, x) \le \dfrac{o}{1 - o \sqrt{h_\ell}} < \infty$.*

*Proof.* For each $w \in \Sigma^*$, choose one fold $M$ of $w$ with minimum loop $\ell$ leaving $\mu_\ell(w)$ unpaired positions. Partition $M$ into maximal *chains* $(i_1, j_1) \supset \dots \supset (i_r, j_r)$ ($r \ge 1$) in which each pair except $(i_r, j_r)$ has the next pair as its unique maximal enclosed pair. The innermost pair $(i_r, j_r)$ either encloses no pair (a *hairpin*, containing an unpaired word of length $\ge \ell$) or has $c \ge 2$ maximal enclosed pairs (a *branching*). Associate to each chain the string pair $u = w[i_1..i_r]$ and $v = w_{j_1} w_{j_1 - 1} \cdots w_{j_r}$. The fold $M$ induces an alignment of $(u, v)$ of size $r$; it must be maximum, because any alignment of size $> r$ would replace the $r$ pairs of the chain by $> r$ non-crossing pairs $(a, b)$ all satisfying $a \le i_r < j_r \le b$ (hence $b - a - 1 \ge j_r - i_r - 1 \ge \ell$ and enclosing all pairs inside $(i_r, j_r)$), reducing the unpaired count below $\mu_\ell(w)$, a contradiction. Thus each chain has $r = \mathrm{LCS}(u, v) \ge 1$ pairs and $e(u, v)$ unpaired letters.

The word $w$ is uniquely reconstructed from: the rooted plane tree whose non-root vertices are the chains (empty tree when $M = \emptyset$), the string pair $(u, v)$ at each chain, the hairpin word of length $\ge \ell$ at each leaf chain, and the gap words in the $c + 1$ gaps at each branching chain ($c \ge 2$) and the $c_0 + 1$ exterior gaps at the root ($c_0 \ge 0$). Hence the map $w \mapsto \text{tree data}$ is injective and multiplicative in weights, with gap-word generating function $\sum_{j \ge 0} (qx)^j = o$ and hairpin-word generating function $\sum_{j \ge \ell} (qx)^j = h_\ell$. Let $\tau_k$ be the nonnegative sum of weights of all subtrees rooted at a chain of tree height $\le k$. Then $\tau_0 = 0$ and $\tau_{k+1} = X(z, x) \bigl(h_\ell + \sum_{c = 2}^{\infty} o^{c+1} \tau_k^c\bigr)$. By induction, if $0 \le \tau_k \le \sqrt{h_\ell}$, then $o \tau_k \le o \sqrt{h_\ell} < 1$ and $\tau_{k+1} \le X(z, x)\bigl(h_\ell + \frac{o^3 h_\ell}{1 - o \sqrt{h_\ell}}\bigr) \le \sqrt{h_\ell}$. Letting $k \to \infty$ bounds the full subtree generating function by $\sqrt{h_\ell}$, so $Z_\ell(z, x) \le \sum_{c_0 = 0}^{\infty} o^{c_0 + 1} (\sqrt{h_\ell})^{c_0} = \frac{o}{1 - o \sqrt{h_\ell}}$. $\square$

**Proposition U1 (Upper bounds for $\ell = 1$ and $\ell = 2$).** *For every Class III matrix $A$, as $t \to 0^+$:*
$$G_{1, R}(t) \le \log D + 2 t \log\!\left(\frac{\sqrt{q}\, e}{t}\right) + O_A(t^2), \qquad G_{2, R}(t) \le \log D + t \log\!\left(\frac{(4 b + 2 q) e}{t}\right) + O_A(t^2).$$

*Proof.* Apply Lemma 2 with $B = 1$ (so $r = 0$ and $Y_1(x) = D(1 + 4 b x + O_A(x^2))$ for $0 < x < 1/(4q)$ by Corollary 4): for any $z > 0$ with $z Y_1(x) < 1$,
$$X(z, x) = \sum_{m = 1}^{\infty} z^m \sum_{\mathrm{LCS}(U, V) = m} x^{e(U, V)} \le \sum_{m = 1}^{\infty} (z Y_1(x))^m (1 - q x)^{-2} = \frac{z Y_1(x)}{1 - z Y_1(x)}\, o^2.$$
Put $z := (1 - \varepsilon) / Y_1(x)$, where we choose $\varepsilon \in (0, 1/2)$ below; note $z \ge (2 Y_1(x))^{-1} \ge x^2$ for all small $x > 0$, and $X(z, x) \le o^2 / \varepsilon$. The condition of Lemma 5 is equivalent to
$$X(z, x) \le \frac{1}{\sqrt{h_\ell}} \left(1 + \frac{o^3}{1 - o \sqrt{h_\ell}}\right)^{-1} = \frac{1}{2 (q x)^{\ell/2}} \bigl(1 - O_A(x^{\ell/2} + x)\bigr).$$
- *Case $\ell = 1$:* Here $\sqrt{h_1} = \sqrt{q x}(1 + O(x))$, and the right-hand side is $\ge \frac{1}{2\sqrt{qx}}(1 - C_1 \sqrt{x})$. Choosing $\varepsilon := 2\sqrt{q x}(1 + C_2 \sqrt{x})$ for $C_2$ sufficiently large satisfies $o^2 / \varepsilon \le \frac{1}{2\sqrt{qx}}(1 - C_1 \sqrt{x})$ and $o\sqrt{h_1} < 1$ for all small $x > 0$. By Lemma 5 and (4.1) (taking $\frac{1}{m}\log$ with $s = \lfloor tm \rfloor$, $x^{-s} \le x^{-tm}$, and letting $m \to \infty$),
  $$G_{1, R}(t) \le -\log z - t \log x = \log Y_1(x) - \log(1 - \varepsilon) - t\log x \le \log D + 2\sqrt{q x} + C_3 x - t\log x.$$
  Setting $x := t^2 / q$ gives $2\sqrt{q x} = 2 t$, $-t\log x = 2 t\log(\sqrt{q}/t)$, and $C_3 x = O_A(t^2)$, proving the $\ell = 1$ bound.
- *Case $\ell = 2$:* Here $\sqrt{h_2} = q x (1 + O(x))$, and the right-hand side is $\ge \frac{1}{2 q x}(1 - C_4 x)$. Choosing $\varepsilon := 2 q x(1 + C_5 x)$ for $C_5$ sufficiently large satisfies Lemma 5 for all small $x > 0$, giving
  $$G_{2, R}(t) \le \log Y_1(x) - \log(1 - \varepsilon) - t\log x \le \log D + (4 b + 2 q) x + C_6 x^2 - t\log x.$$
  Setting $x := \frac{t}{4 b + 2 q}$ proves the $\ell = 2$ bound. $\square$

**Proposition U2 (Upper bound for every $\ell \ge 3$).** *Fix a Class III matrix $A$ and an integer $\ell \ge 3$. Put*
$$\Phi_{\ell, t}(x) := 4 b x + \kappa(A) x^2 + 2 (q x)^{\ell/2} - t \log x.$$
*Then for all sufficiently small $x > 0$ (depending on $\ell, A$) and all $t > 0$,*
$$G_{\ell, R}(t) \le \log D + \Phi_{\ell, t}(x) + C_{\ell, A}\, x^{9/4}.$$

*Proof.* For small $x > 0$, set $B := \lceil x^{-1/4} \rceil$, $\lambda := Y_B(x)^{1/B} \ge D$, $\varepsilon := 2 \sqrt{h_\ell} (1 + C' x^{3/4})$ (with $C' > 0$ chosen below), and $z := (1 - \varepsilon) / \lambda$. For small $x$, $0 < x < 1/(4 q B)$, $0 < \varepsilon < 1/2$, $z \ge x^2$, and $z D \le 1$. By Lemma 2,
$$X(z, x) \le \sum_{k = 0}^{\infty} (z^B Y_B(x))^k \sum_{r = 0}^{B - 1} (z D)^r (1 - q x)^{-2r - 2} \le \frac{B (1 - q x)^{-2 B}}{1 - (1 - \varepsilon)^B}.$$
Since $\ell \ge 3$, $\sqrt{h_\ell} = O_{\ell, A}(x^{3/2})$, so $B \varepsilon = O_{\ell, A}(x^{5/4})$ and $B x = O(x^{3/4})$. Using $(1 - \varepsilon)^B \le e^{-B\varepsilon} \le 1 - B\varepsilon + \frac{1}{2} B^2 \varepsilon^2$, we obtain $X(z, x) \le \varepsilon^{-1}(1 + C_1 x^{3/4})$ where $C_1$ is independent of $C'$ once $x$ is sufficiently small relative to $C'$. Meanwhile, Lemma 5 requires $X(z, x) \le \frac{1}{2\sqrt{h_\ell}}(1 - C_2 x)$. Choosing $C' := C_1 + 1$ satisfies Lemma 5 (and $o \sqrt{h_\ell} < 1$) for all small $x > 0$, so $Z_\ell(z, x) \le 2$.

Finally, by Corollary 4, $\log \lambda = \log D + 4 b x + \kappa(A) x^2 + O_A(x^2 / B + B^2 x^3) = \log D + 4 b x + \kappa(A) x^2 + O_A(x^{9/4})$, while $-\log(1 - \varepsilon) \le \varepsilon + \varepsilon^2 = 2 (q x)^{\ell/2} + O_{\ell, A}(x^{9/4})$ (since $\ell \ge 3 \implies x^{\ell/2 + 3/4} \le x^{9/4}$ and $x^\ell \le x^3$). Applying (4.1) with $s = \lfloor tm \rfloor$ (so $x^{-s} \le x^{-tm}$), taking $\frac{1}{m}\log$, and letting $m \to \infty$ gives the claimed bound. $\square$

---

## 5. Matching Lower Bounds for $\ell = 1$ and $\ell = 2$ (Parts 3.2 and 3.3)

Fix a Class III matrix $A$ and $\ell \in \{1, 2\}$. We use stack-tree deterministic rigidity on simple long-stack folds to match Proposition U1 up to $O_A(t^2 \log(1/t))$.

### 5.1 Simple good folds, blocking, and deterministic rigidity

For a fold $M \in \mathcal{F}_\ell(m, s)$, partition $M$ into maximal chains of consecutively nested pairs $(i_{\mathrm{out}} + r, j_{\mathrm{out}} - r)$ ($0 \le r < a$), called *stacks*, with length $|S| = a$, outermost pair $(i_{\mathrm{out}}, j_{\mathrm{out}})$, innermost pair $(i_{\mathrm{in}}, j_{\mathrm{in}})$, and constant *anti-diagonal* $\sigma(S) := i_{\mathrm{out}} + j_{\mathrm{out}} = i_{\mathrm{in}} + j_{\mathrm{in}}$. Form the rooted ordered *stack tree* $\mathcal{T}(M)$ with virtual root $v_0$ representing $[0, n + 1]$ and stacks ordered by nesting and left endpoint.

Fix an integer threshold $K \ge 2$. Define $\mathcal{F}_{\mathrm{simple}}(m, s; \ell, K) \subseteq \mathcal{F}_\ell(m, s)$ to be the set of folds $M \in \mathcal{F}_\ell(m, s)$ such that:
1. $v_0$ has $1$ child and $0$ exterior unpaired bases (so the outermost pair is $(1, n)$);
2. among non-root vertices (stacks) of $\mathcal{T}(M)$, every leaf has hairpin loop size exactly $\ell$, every branching vertex is binary ($2$ children) with $0$ junction unpaired bases, and every unary vertex is a *single bulge* (exactly $1$ unpaired base: left gap $(1, 0)$ or right gap $(0, 1)$);
3. every stack $S$ of $M$ has length $|S| \ge K$.

At each single bulge $v$ with innermost pair $(i_v, j_v)$, define its *forbidden slide pair* $e_{\mathrm{blk}}(v)$ and *blocking triple* $T_v$ by:
- left bulge: $e_{\mathrm{blk}}(v) := (i_v + 1, j_v)$, $T_v := \{i_v, i_v + 1, j_v\}$;
- right bulge: $e_{\mathrm{blk}}(v) := (i_v, j_v - 1)$, $T_v := \{i_v, j_v - 1, j_v\}$.

For $M \in \mathcal{F}_{\mathrm{simple}}(m, s; \ell, K)$, define
$$W_{\mathrm{can}}(M) := \{ w \in W_R(M) : (w_x, w_y) \notin R \text{ for every single bulge } v \text{ of } M \text{ with } (x, y) = e_{\mathrm{blk}}(v) \},$$
and let $E_{\mathrm{bad}}(M) \subseteq W_{\mathrm{can}}(M)$ be the set of words in $W_{\mathrm{can}}(M)$ admitting a valid nested run $R(p, p', K) := \{(p + r, p' - r) : 0 \le r < K\}$ (with $p + K - 1 < p' - K + 1$) satisfying $R(p, p', K) \cap M = \emptyset$. Put $W_{\mathrm{good}}(M) := W_{\mathrm{can}}(M) \setminus E_{\mathrm{bad}}(M)$.

**Lemma 5.1 (Blocking independence, separation, and false-run bound).** *Let $M \in \mathcal{F}_{\mathrm{simple}}(m, s; \ell, K)$ have $u$ single bulges, and put $n = 2m + s$. Then:*
1. *The triples $T_v$ are pairwise disjoint and satisfy $|x_1 - x_2| \ge K$ for all $x_1 \in T_{v_1}, x_2 \in T_{v_2}$ with $v_1 \ne v_2$.*
2. $|W_{\mathrm{can}}(M)| = q^s D^m (2 b / q)^u$.
3. $|E_{\mathrm{bad}}(M)| / |W_{\mathrm{can}}(M)| \le \frac{1}{2} n^2 \left(\frac{q}{2 b}\right)^2 \theta_A^K$.

*Proof.*
(1) Let $v_1 \ne v_2$ be single bulges of $M$, with $|v_1|, |v_2| \ge K$. Each $T_v$ splits into left and right parts $L(T_v) \cup R(T_v) \subseteq [i_{\mathrm{in}}(v), j_{\mathrm{in}}(v)]$. If $v_1$ is an ancestor of $v_2$, then $i_{\mathrm{out}}(v_2) \ge \max L(T_{v_1}) + 1$ and $j_{\mathrm{out}}(v_2) \le \min R(T_{v_1}) - 1$, so every $x_2 \in T_{v_2}$ satisfies $x_2 \ge i_{\mathrm{in}}(v_2) = i_{\mathrm{out}}(v_2) + |v_2| - 1 \ge \max L(T_{v_1}) + K$ and $x_2 \le j_{\mathrm{in}}(v_2) \le \min R(T_{v_1}) - K$, whence $|x_1 - x_2| \ge K$. If neither is an ancestor of the other (say $v_1$ lies left of $v_2$), then $i_{\mathrm{out}}(v_2) \ge j_{\mathrm{out}}(v_1) + 1$, so $x_2 - x_1 \ge i_{\mathrm{in}}(v_2) - j_{\mathrm{in}}(v_1) \ge 1 + (|v_1| - 1) + (|v_2| - 1) \ge 2K - 1 \ge K$.

(2) By (1), under $\mathrm{Unif}(W_R(M))$ the events $\{(w_x, w_y) \notin R\}$ at distinct single bulges are mutually independent. For a left bulge, conditioning on $w_{j_v} = y$ gives $d_y$ choices for $w_{i_v}$ and $q - d_y$ choices for $w_{i_v + 1}$ out of $q D$, yielding probability $\frac{1}{q D}\sum_y d_y(q - d_y) = 2b / q > 0$; right bulges are identical by symmetry of $R$.

(3) Any interval of length $K$ has diameter $K - 1 < K$, so by (1) it meets at most one triple $T_v$. Thus the two endpoint intervals $[p, p + K - 1]$ and $[p' - K + 1, p']$ of a run $Q = R(p, p', K)$ disjoint from $M$ intersect a set $\mathcal{H}$ of at most $2$ blocking triples. Under $\mathrm{Unif}(W_R(M))$, validity of $Q$ is independent of the blocking events outside $\mathcal{H}$, so conditioning on $W_{\mathrm{can}}(M)$ divides by at least $(2b / q)^{|\mathcal{H}|} \ge (2b / q)^2$. By Lemma 1, $\mathbb{P}_{\mathrm{Unif}(W_{\mathrm{can}}(M))}(Q \text{ valid}) \le (q / (2b))^2 \theta_A^K$. Summing over fewer than $\binom{n}{2} < n^2 / 2$ choices of $(p, p')$ gives (3). $\square$

**Proposition R (Deterministic rigidity on $\mathcal{F}_{\mathrm{simple}}(m, s; \ell, K)$ for $\ell \in \{1, 2\}$).** *For every $\ell \ge 1$ and $K \ge 2$, the sets $W_{\mathrm{good}}(M)$ for $M \in \mathcal{F}_{\mathrm{simple}}(m, s; \ell, K)$ are pairwise disjoint.*

*Proof.* Suppose for contradiction that $M, M' \in \mathcal{F}_{\mathrm{simple}}(m, s; \ell, K)$ are distinct and $w \in W_{\mathrm{good}}(M) \cap W_{\mathrm{good}}(M')$. Then $w \in W_{\mathrm{can}}(M) \cap W_{\mathrm{can}}(M')$, no run of length $K$ lies in $M' \setminus M$, and no run of length $K$ lies in $M \setminus M'$.

*Step 1: Every stack $S'$ of $M'$ intersects a unique stack $f(S')$ of $M$.* Since $|S'| \ge K$ and $w \notin E_{\mathrm{bad}}(M)$, $S' \cap M \ne \emptyset$. Suppose $S'$ meets two distinct stacks of $M$ on anti-diagonal $\sigma(S')$, and choose consecutive stacks $S_a, S_b$ of $M$ on anti-diagonal $\sigma(S')$ met by $S'$, with $S_a$ enclosing $S_b$ along path $S_a = v_0 \to v_1 \to \dots \to v_d = S_b$ in $\mathcal{T}(M)$.
- If $d = 1$: if $S_a$ is a single bulge, then $\sigma(S_b) = \sigma(S_a) \pm 1 \ne \sigma(S_a)$. If $S_a$ is binary with innermost pair $(i_a, j_a)$, left child outermost pair $(i_a + 1, h)$, and right child outermost pair $(h + 1, j_a - 1)$ (where $i_a + 1 < h < j_a - 1$), then $\sigma(\text{left child}) = i_a + 1 + h < i_a + j_a = \sigma(S_a)$ and $\sigma(\text{right child}) = h + j_a > i_a + j_a = \sigma(S_a)$. Thus $d = 1$ is impossible.
- If $d \ge 2$: let $(i_a, j_a)$ be the innermost pair of $S_a$ and $(i_b, j_b)$ the outermost pair of $S_b$. Since $S_a$ encloses $v_1$ ($|v_1| \ge K$) and $v_1$ strictly encloses $S_b$, we have $i_b \ge i_{\mathrm{in}}(v_1) + 1 = i_{\mathrm{out}}(v_1) + |v_1| \ge i_a + 1 + K$, so $i_b - i_a - 1 \ge K$. Because $S'$ contains both $(i_a, j_a)$ and $(i_b, j_b)$ while $S_a, S_b$ are consecutive stacks of $M$ on anti-diagonal $\sigma(S')$ met by $S'$, all $K$ pairs $(i_a + r, j_a - r)$ ($1 \le r \le K$) belong to $S' \setminus M$, contradicting $w \notin E_{\mathrm{bad}}(M)$.

Hence $S' \cap M$ lies inside a unique stack $f(S')$ of $M$, with $\sigma(f(S')) = \sigma(S')$.

*Step 2: $f : \mathcal{T}(M') \to \mathcal{T}(M)$ is an isomorphism of rooted ordered trees preserving anti-diagonals.* Witness pairs $p(S') \in S' \cap f(S')$ show immediately that $f$ preserves nesting and left-to-right order. Suppose $f(S'_1) = f(S'_2) = S$ with $S'_1 \ne S'_2$; then $\sigma(S'_1) = \sigma(S) = \sigma(S'_2)$, so without loss of generality $S'_1$ encloses $S'_2$, with witness pairs $(x_1, y_1) \in S'_1 \cap S$ and $(x_2, y_2) \in S'_2 \cap S$. Every position in $(x_1, x_2) \cup (y_2, y_1)$ is paired by $S \subseteq M$ on anti-diagonal $\sigma(S)$.
- If $S'_1$ is binary, let $u'$ be the child of $S'_1$ not containing $S'_2$. All endpoints of $u'$ lie strictly inside $(x_1, x_2)$ or strictly inside $(y_2, y_1)$, so no pair of $u'$ can match $(x_1, x_2)$ to $(y_2, y_1)$; thus $u' \subseteq M' \setminus M$ is a false run of length $|u'| \ge K$, contradiction.
- If $S'_1$ is a single bulge with unique child $u'$, then $\sigma(u') = \sigma(S) \pm 1 \ne \sigma(S)$, so $u' \ne S'_2$ and hence $u'$ strictly encloses $S'_2$. Thus every endpoint of $u'$ lies in $(x_1, x_2) \cup (y_2, y_1)$, where $M$ only forms pairs of anti-diagonal $\sigma(S) \ne \sigma(u')$; hence $u' \subseteq M' \setminus M$ is a false run of length $|u'| \ge K$, contradiction.

Thus $f$ is injective; by symmetry the reverse map $g$ is injective with $g(f(S')) = S'$, so $f$ is a tree isomorphism preserving anti-diagonals.

*Step 3: All stack boundaries coincide.* Identify corresponding stacks $S_v$ of $M$ and $S'_v = f^{-1}(S_v)$ of $M'$ with common anti-diagonal $\sigma_v$. The root's child starts at $(1, n)$ in both folds. Every leaf $v$ has innermost pair $(i, j)$ solving $i + j = \sigma_v$ and $j - i = \ell + 1$, uniquely determined. Every binary vertex $v$ with children $u_1, u_2$ has innermost pair $(i, j)$ and child outermost pairs $(i + 1, h), (h + 1, j - 1)$ solving $i + j = \sigma_v$, $i + 1 + h = \sigma_{u_1}$, $h + j = \sigma_{u_2}$, uniquely determined. Finally, at any single-bulge edge $v \to u$ with $\sigma_u - \sigma_v = +1$ (left bulge; $-1$ is symmetric), write $i_{\mathrm{in}}(S'_v) = i_{\mathrm{in}}(S_v) + \delta$. If $\delta > 0$, then for every $1 \le r \le \min(\delta, |S_u|)$, position $j_{\mathrm{in}}(S_v) - r$ is paired in $S_u \subseteq M$ with $i_{\mathrm{in}}(S_v) + 1 + r \ne i_{\mathrm{in}}(S_v) + r$, so $(i_{\mathrm{in}}(S_v) + r, j_{\mathrm{in}}(S_v) - r) \in S'_v \setminus M$. Since $|S_u| \ge K$ and $w \notin E_{\mathrm{bad}}(M)$, we must have $1 \le \delta < K \le |S_u|$; then $e'_{\mathrm{blk}}(S'_v) = (i_{\mathrm{in}}(S_v) + \delta + 1, j_{\mathrm{in}}(S_v) - \delta)$ is the $\delta$-th pair of $S_u \subseteq M$, contradicting $w \in W_{\mathrm{can}}(M')$. Symmetrically $\delta < 0$ is impossible, so $\delta = 0$. Hence $M = M'$, contradiction. $\square$

### 5.2 Proof of Parts 3.2 and 3.3 ($\ell = 1$ and $\ell = 2$ matching lower bounds)

For small $t > 0$, set
$$m := \lceil t^{-3} \rceil, \qquad s := \lfloor t m \rfloor, \qquad n := 2m + s \le 3m, \qquad K := \left\lceil \frac{\log\bigl(4 n^2 (q / (2 b))^2\bigr)}{\log(1/\theta_A)} \right\rceil = \Theta_A(\log(1/t)).$$
By Lemma 5.1(3), $|W_{\mathrm{good}}(M)| \ge \frac{1}{2}|W_{\mathrm{can}}(M)|$ for every $M \in \mathcal{F}_{\mathrm{simple}}(m, s; \ell, K)$. By (1.1) and Proposition R,
$$G_{\ell, R}(t) \ge \frac{1}{m}\log N_{\ell, R}(m, s) \ge \frac{1}{m}\log\!\left(\frac{1}{2} \sum_{M \in \mathcal{F}_{\mathrm{simple}}(m, s; \ell, K)} |W_{\mathrm{can}}(M)|\right).$$
Recall Robbins' Stirling inequalities $\sqrt{2\pi a}(a/e)^a \le a! \le e \sqrt{a}(a/e)^a$ ($a \ge 1$, with $0! = 1$), and note $\hat{s} := s / m = t + O(t^3)$.

- **Case $\ell = 1$:** Restrict to folds with $j := s - 1$ binary vertices ($j + 1 = s$ leaves of size $1$) and $u := 0$ single bulges, having $r := 2j + 1 = 2s - 1$ stacks each of length $\ge K$. Choosing a plane binary tree ($\mathrm{Cat}(j) = \frac{(2j)!}{j!(j+1)!}$) and assigning stack lengths $\ge K$ summing to $m$ ($\binom{M_0}{2j}$, where $M_0 := m - 1 - r(K - 1)$) gives $\frac{1}{j+1}\frac{M_0!}{(j!)^2 (M_0 - 2j)!}$ distinct folds, each with $|W_{\mathrm{can}}(M)| = q^s D^m$. Here $\hat{M} := M_0 / m = 1 - 2(K - 1)\hat{s} + O(K t^3)$ and $\hat{M} - 2\hat{s} = 1 - O(K t) > 0$ for small $t$. Applying Stirling's bounds (all $e^{-a}$ factors cancel identically; polynomial prefactors cost $O((\log m)/m) = O(t^3\log(1/t))$),
  $$G_{1, R}(t) \ge \log D + \hat{s}\log q + \hat{M}\log \hat{M} - (\hat{M} - 2\hat{s})\log(\hat{M} - 2\hat{s}) - 2\hat{s}\log \hat{s} - O(t^3 \log(1/t)).$$
  Using $\hat{M}\log\hat{M} - (\hat{M} - 2\hat{s})\log(\hat{M} - 2\hat{s}) = 2\hat{s}\log\hat{M} - \hat{M}(1 - 2\hat{s}/\hat{M})\log(1 - 2\hat{s}/\hat{M}) = 2\hat{s} - O(K t^2)$, we obtain
  $$G_{1, R}(t) \ge \log D + 2\hat{s} + \hat{s}\log q - 2\hat{s}\log\hat{s} - O_A(K t^2) = \log D + 2 t \log\!\left(\frac{\sqrt{q}\, e}{t}\right) - O_A(t^2 \log(1/t)).$$
  Combined with Proposition U1, this proves Part 3.2.

- **Case $\ell = 2$:** Set $\alpha := \frac{q}{4 b + 2 q} t$, $j := \lfloor \alpha m \rfloor$, $u := s - 2(j + 1)$, $r := 2j + 1 + u = s - 1$, and $M_0 := m - 1 - r(K - 1)$. Restrict to folds with $j$ binary vertices ($j + 1$ leaves of size $2$) and $u$ single bulges. Choosing a contracted binary tree ($\mathrm{Cat}(j)$), placing $u$ single bulges on the $2j + 1$ edges ($\binom{u + 2j}{2j}$), choosing left/right sides for each bulge ($2^u$), and assigning stack lengths $\ge K$ summing to $m$ ($\binom{M_0}{r - 1}$, where $r - 1 = 2j + u$) cancels $(2j)!$ and $(r - 1)!$, yielding
  $$\frac{1}{2} \sum_{M \in \mathcal{F}_{\mathrm{simple}}(m, s; 2, K)} |W_{\mathrm{can}}(M)| \ge \frac{1}{2(j + 1)} \cdot \frac{M_0!}{(j!)^2\, u!\, (M_0 - r + 1)!}\, D^m\, q^s\, 2^u \left(\frac{2 b}{q}\right)^u.$$
  Note $q^s 2^u (2b / q)^u = q^{2(j + 1)} (4 b)^u$. Put $\hat{\alpha} := j/m = \alpha + O(t^3)$, $\hat{u} := u/m = t - 2\alpha + O(t^3) = \frac{4 b}{4 b + 2 q} t + O(t^3)$, $\hat{r} := (r - 1)/m = 2\hat{\alpha} + \hat{u} = t + O(t^3)$, and $\hat{M} := M_0 / m = 1 - (K - 1)\hat{r} + O(K t^3)$. By Stirling's bounds,
  $$G_{2, R}(t) \ge \log D + \hat{M}\log\hat{M} - (\hat{M} - \hat{r})\log(\hat{M} - \hat{r}) - 2\hat{\alpha}\log(\hat{\alpha}/q) - \hat{u}\log(\hat{u}/(4b)) - O(t^3\log(1/t)).$$
  Since $\hat{M}\log\hat{M} - (\hat{M} - \hat{r})\log(\hat{M} - \hat{r}) = \hat{r} - O(K t^2) = t - O(K t^2)$ while $\hat{\alpha}/q = \frac{t}{4b + 2q}(1 + O(t^2))$ and $\hat{u}/(4b) = \frac{t}{4b + 2q}(1 + O(t^2))$, we get
  $$G_{2, R}(t) \ge \log D + t + (2\hat{\alpha} + \hat{u})\log\!\left(\frac{4 b + 2 q}{t}\right) - O_A(K t^2) = \log D + t \log\!\left(\frac{(4 b + 2 q) e}{t}\right) - O_A(t^2 \log(1/t)).$$
  Combined with Proposition U1, this proves Part 3.3. $\square$

---

## 6. Matching Lower Bound for $\ell \ge 3$ and Completion of Part 3

Fix a Class III matrix $A$ and an integer $\ell \ge 3$.

### 6.1 Random foldable word construction

For small $t > 0$, set
$$B := \lceil t^{-1/4} \rceil, \qquad m := \lceil t^{-(\ell + 10)} \rceil, \qquad \eta := \left(\frac{q t}{4 b}\right)^{\ell/2}, \qquad L := \lceil \eta m \rceil, \qquad K := \left\lceil \frac{\log(144 m^4)}{\log(1/\theta_A)} \right\rceil.$$
Note $K = O_{\ell, A}(\log(1/t))$, $L \ge 2$, and $B \ge 10 K + \ell$ for all sufficiently small $t > 0$.

For $x \in \left[\frac{t}{8 b}, \frac{t}{2 b}\right]$, let $\nu = \nu_x$ be the probability measure on $\{(u, v) \in \mathcal{C}_B : e(u, v) \le 2\}$ with $\nu_x(u, v) = x^{e(u, v)} / Y'$, where $Y' := y_0(B) + y_1(B) x + y_2(B) x^2$, and let $\bar{e}$ be the mean of $e$ under $\nu_x$. By Lemma 3,
$$\frac{\bar{e}}{B} = 4 b x \bigl(1 + O_A(B t)\bigr), \qquad \nu_x(e = 2) \le C_A B^2 t^2.\tag{6.1}$$
Because $\ell \ge 3$, $\eta = O_{\ell, A}(t^{3/2}) = o(t)$. At $x = \frac{t}{8b}$, $\bar{e}/B = \frac{t}{2}(1 + O(Bt)) < t - \ell\eta - t^3$; at $x = \frac{t}{2b}$, $\bar{e}/B = 2t(1 + O(Bt)) > t - \ell\eta - t^3$. By continuity we fix $x \in \left[\frac{t}{8b}, \frac{t}{2b}\right]$ satisfying
$$\frac{\bar{e}}{B} = t - \ell \eta - t^3.\tag{6.2}$$
Writing $x_0 := \frac{t}{4 b}$ and $x = x_0(1 + \delta)$, (6.1)–(6.2) imply $|\delta| \le C_{\ell, A}(\eta / t + t^{3/4})$, hence
$$|\delta| \le C_A t^{1/2} \quad (\ell = 3), \qquad |\delta| \le C_{\ell, A} t^{3/4} \quad (\ell \ge 4).\tag{6.3}$$

*Random configuration $\mathsf{C}$:* Sample $\mathsf{C}$ as follows:
1. Choose uniformly $\tau = (T, (m_\epsilon)_\epsilon)$, where $T$ is a rooted plane binary tree with $L$ leaves whose root has degree $1$ ($\mathrm{Cat}(L - 1)$ choices, $2L - 1$ edges $\epsilon$), and $(m_\epsilon)$ are integers with $m_\epsilon \ge 2B$ and $\sum_\epsilon m_\epsilon = m$. For each edge $\epsilon$, write uniquely $m_\epsilon = B + k_\epsilon B + r_\epsilon$ with integers $k_\epsilon \ge 0$ and $B \le r_\epsilon < 2B$.
2. Conditionally independent given $\tau$: for each edge $\epsilon$, generate from top to bottom a *straight piece* of $B$ couples (pairs $(u_i, v_i)$ independent uniform in $R$), $k_\epsilon$ *middle pieces* i.i.d. from $\nu_x$, and a straight piece of $r_\epsilon$ couples; concatenate them into $(u_\epsilon, v_\epsilon)$. For each leaf, draw a uniform loop word $g \in \Sigma^\ell$.

The word $w = w(\mathsf{C})$ is formed by nesting: an edge $\epsilon$ ending at a leaf with loop word $g$ yields $u_\epsilon\, g\, \overleftarrow{v_\epsilon}$; an edge ending at a branching yields $u_\epsilon\, w' w''\, \overleftarrow{v_\epsilon}$ where $w', w''$ are the words of its two child edges ($\overleftarrow{v}$ denotes $v$ reversed). Fix one maximum alignment for every $(u, v) \in \mathcal{C}_B$, taking the greedy embedding of Lemma 3 whenever $e(u, v) = 1$. This induces a fold $M = M(\mathsf{C})$ of $w$ with minimum loop $\ell$, exactly $m$ pairs, all loops of length $\ell$, and $S := \ell L + \sum e(\text{middle pieces})$ unpaired positions. The total number of middle pieces $k := \sum_\epsilon k_\epsilon$ satisfies $2B(2L - 1) \le m - kB < 3B(2L - 1)$, so
$$\frac{m}{B} - 6 L \le k \le \frac{m}{B},\tag{6.4}$$
and $|w| = 2m + S \le 2m + \ell L + 2k \le n_{\max} := 3m$ for all small $t$.

### 6.2 Rare false runs and skeleton recovery

Let $\mathcal{G}$ be the event that $w$ contains no valid run $Q = \{(p + a, p' - a) : 0 \le a < K\}$ ($p + K - 1 < p' - K + 1$) with $Q \cap M(\mathsf{C}) = \emptyset$.

**Lemma 6 (False-run probability).** *For all sufficiently small $t > 0$ and every $\tau$, $\mathbb{P}(\mathcal{G}^c \mid \tau) \le m^{-2}$.*

*Proof.* Fix $\tau$. The word $w$ is a concatenation of *parts*: the left and right strands of all pieces, and the $L$ loops, in an order determined by $\tau$. Each straight piece of length $r$ has $2r$ strand positions, each loop has $\ell$ positions, and each middle piece has strand lengths in $[B, B + 2]$ (at most $2(B + 2)$ possible `(strand, offset)` pairs). Summing over all pieces and loops yields at most $2m + 4k + \ell L \le 3m$ possible `(part, offset)` descriptions, hence at most $9 m^2$ pairs of descriptions for the start and end positions $(p, p')$ of a run $Q$.

Fix one pair of descriptions. Since every piece strand has length $\ge B > K$, the $K$-interval starting at $p$ lies within its starting part, the immediately following strand, and at most one loop between them; similarly for the $K$-interval ending at $p'$. Hence the letters of $Q$ and the condition $Q \cap M = \emptyset$ depend only on the loops and a deterministic set $F$ of at most $4$ pieces (determined by $\tau$ and the description).

For any alignment $\beta$ of $B$ pairs ending with a matched couple and leaving $e(\beta) \le 2$ unmatched letters, let $P_\beta$ be the uniform distribution on the $q^{e(\beta)} D^B$ string pairs compatible with $\beta$. Since $Y' \ge y_0(B) = D^B$, for any set $E$ of string pairs,
$$\nu_x\bigl(E \cap \{\text{chosen alignment is } \beta\}\bigr) \le \frac{x^{e(\beta)} q^{e(\beta)} D^B}{Y'} P_\beta(E) \le (q x)^{e(\beta)} P_\beta(E).$$
Summing over all tuples of chosen alignments for the middle pieces in $F$, whenever $Q \cap M = \emptyset$ Lemma 1 applied under the product of the laws $P_\beta$ (and uniform laws on straight pieces and loops) bounds the probability that $Q$ is valid by $\theta_A^K$. Counting gap placements as in Lemma 3(3), $\sum_\beta (q x)^{e(\beta)} \le \sum_{j = 0}^{\infty} \binom{2B + j - 1}{j} (q x)^j = (1 - q x)^{-2B} \le 2$ for small $t$ (as $B x = O(t^{3/4})$). Hence each description contributes at most $2^4 \theta_A^K = 16 \theta_A^K$, and a union bound over at most $9 m^2$ descriptions gives $\mathbb{P}(\mathcal{G}^c \mid \tau) \le 144 m^2 \theta_A^K \le m^{-2}$ by definition of $K$. $\square$

Define the *skeleton* $\sigma(\mathsf{C})$ to be the set of the $L$ loop intervals of $M(\mathsf{C})$ together with its $L - 1$ *junctions*: triples $(i, h, j)$ such that $(i, j)$ is the innermost pair of an edge ending at a branching and $(i + 1, h), (h + 1, j - 1)$ are the outermost pairs of its two child edges.

**Lemma 7 (Skeleton recovery on $\mathcal{G}$).** *For all small $t$, if configurations $\mathsf{C}, \mathsf{C}'$ produce the same word $w$ and $\mathcal{G}$ holds for $\mathsf{C}$, then $\sigma(\mathsf{C}) = \sigma(\mathsf{C}')$.*

*Proof.* Put $M = M(\mathsf{C})$ and $M' = M(\mathsf{C}')$. Since every pair of $M'$ is valid in $w$ and $\mathcal{G}$ holds for $\mathsf{C}$, every run of length $K$ contained in $M'$ must intersect $M$. Recall that in both folds every edge has $\ge 2B$ pairs, begins with a straight stack of $B$ pairs, and ends with a straight stack of $\ge B$ pairs, with $B \ge 10 K + \ell$.

*Loops:* The $K$ innermost pairs closing any loop of $M'$ form a run, hence contain a pair $(i, j) \in M$. This pair encloses at most $\ell + 2K - 2 < B$ positions, so in $M$ it cannot enclose a branching (each child edge has $\ge 2B$ pairs) and encloses fewer than $B$ pairs. Thus $(i, j)$ belongs to the final straight stack of a leaf edge of $M$. Both loops have length $\ell$ and common midpoint $(i + j)/2$, so they coincide. Since both folds have $L$ loops, their loop sets are equal.

*Junctions:* For any junction $(i, h, j)$ of $M'$, applying $\mathcal{G}$ to the $K$ pairs of $M'$ nearest to the junction on each of the three incident edges produces pairs of $M$:
$$p_0 = (i - a, j + a), \qquad p_1 = (i + 1 + a', h - a'), \qquad p_2 = (h + 1 + a'', j - 1 - a''), \qquad 0 \le a, a', a'' < K.$$
In $M$, $p_0$ encloses both $p_1$ and $p_2$, which lie side by side. Taking the lowest common ancestor of $p_1$ and $p_2$ in $M$ yields a junction $(i^*, h^*, j^*)$ of $M$ such that $p_0$ equals or encloses $(i^*, j^*)$, $p_1$ equals or is enclosed by $(i^* + 1, h^*)$, and $p_2$ equals or is enclosed by $(h^* + 1, j^* - 1)$. The pairs of $M$ from $p_0$ to $(i^*, j^*)$ have distinct left endpoints in $[i - a, i + a']$, so there are fewer than $2K < B$ of them; hence $p_0$ lies in the final straight stack ending at $(i^*, j^*)$, giving $i + j = i^* + j^*$. Similarly, the pairs from $(i^* + 1, h^*)$ down to $p_1$ have distinct left endpoints in $[i - a + 1, i + 1 + a']$ (at most $2K < B$), so $p_1$ lies in the initial straight stack of its edge, giving $i + 1 + h = i^* + 1 + h^*$; and using right endpoints in $[j - 1 - a'', j + a - 1]$ gives $h + j = h^* + j^*$. Solving these three linear equations yields $(i, h, j) = (i^*, h^*, j^*)$. Since both folds have $L - 1$ junctions, their junction sets coincide. $\square$

### 6.3 Cut decoding (with $\mathcal{G}^c$ union bound)

The word $w$ and skeleton $\sigma(\mathsf{C})$ determine $T$ and every edge string pair $(u_\epsilon, v_\epsilon)$: the top edge starts at $(1, |w|)$, other edges start at their junction pairs, and each edge ends at the outermost loop or junction inside its start pair. Order all middle pieces by depth-first order of edges and top-to-bottom within each edge. Given $(w, \sigma)$ and the end cuts $c_1, \dots, c_{j - 1}$ of the first $j - 1$ middle pieces, we know the remaining suffix pair $(U, V)$ of the current edge after removing its initial straight piece of length $B$ and prior middle pieces: no middle piece remains on this edge iff $|U| + |V| = 2 r_\epsilon \le 4B - 2$ (otherwise $|U| + |V| \ge 4B$). Let $c_j := (a, c)$ be the lengths $(|u|, |v|)$ of the $j$-th middle piece $(U_a, V_c)$ when $j \le k$, and $c_j := \varnothing$ when $j > k$. Then
$$\mathsf{C} \text{ is a deterministic function of } (w, \sigma, c_1, \dots, c_{\lfloor m / B \rfloor}).\tag{6.5}$$

*Cut decoder:* Given $(w, \sigma, c_1, \dots, c_{j - 1})$ with $j \le k$ and remaining suffix pair $(U, V)$, form the candidate set
$$\mathcal{K} := \bigl\{(a, c) : a, c \ge B,\; a + c \le 2B + 2,\; (U_a, V_c) \in \mathcal{C}_B\bigr\}.$$
Clearly $c_j \in \mathcal{K}$ (and since $|U|, |V| \ge 2B$ and $a, c \le B + 2$, at least $B - 2 \ge 2K$ letters follow $(U_a, V_c)$ in both strands for every $(a, c) \in \mathcal{K}$). If $|\mathcal{K}| = 1$, output its unique element. Otherwise, test which $(a, c) \in \mathcal{K}$ satisfy the individual-letter pairing conditions $U[a + r] \sim V[c + r]$ for all $1 \le r \le 2K$; if exactly one element passes, output it, and otherwise output $(B, B)$.

**Lemma 8 (Cut decoder error bound).** *For all sufficiently small $t$, every $\tau$, and every $1 \le j \le \lfloor m / B \rfloor$,*
$$\mathbb{P}(j \le k,\text{ the decoder errs at } j \mid \tau) \le C_{\ell, A}\, K^2 t^2.$$

*Proof.* Since $\tau$ determines $k$, assume $j \le k$. Note that $\mathcal{K}$ is an antichain under coordinatewise order: if $(a, c) \le (a', c')$ are distinct elements of $\mathcal{K}$, then $(U_a, V_c)$ is a prefix of $(U_{a' - 1}, V_{c'})$ or $(U_{a'}, V_{c' - 1})$, both of which have $\mathrm{LCS} = B - 1$, contradicting $\mathrm{LCS}(U_a, V_c) = B$. Write $c_j = (a_0, c_0)$ and $e := a_0 + c_0 - 2B \in \{0, 1, 2\}$. If $e = 0$, then $c_j = (B, B)$ lies strictly below every other element of $\mathcal{K}$, so $|\mathcal{K}| = 1$ and no error occurs. Thus any error requires $e \in \{1, 2\}$ and $|\mathcal{K}| \ge 2$.

Call the piece immediately following piece $j$ on the same edge *good* if it is the final straight piece, or a middle piece with $e = 0$, or a middle piece with $e = 1$ whose greedy skip occurs immediately before matched couple $i' > 2K$; every good piece starts with $2K$ straight matched pairs in $M$. By Lemma 3, for any $J \subseteq \{1, \dots, B\}$, a piece in $\mathcal{C}_B$ with $e = 1$ and greedy skip index $i' \in J$ is determined by the longer side ($2$ choices), $i' \in J$, and $D^{B - 1} \sum_y d_y(q - d_y) = 2b D^B$ letter choices, so ($Y' \ge D^B$)
$$\nu_x(e = 1,\; i' \in J) = \frac{4 b |J| D^B x}{Y'} \le 4 b |J| x.\tag{6.6}$$
By (6.6) and (6.1), $\mathbb{P}(\text{next piece not good} \mid \tau) \le C_A (K t + B^2 t^2) \le C'_A K t$ (since $B^2 t = O(t^{1/2})$). Moreover, the $j$-th piece and the next piece are conditionally independent given $\tau$.

First decompose the error event as
$$\{\text{decoder errs at } j\} \subseteq \mathcal{G}^c \;\cup\; \bigl(\{\text{decoder errs at } j\} \cap \mathcal{G}\bigr).$$
By Lemma 6, $\mathbb{P}(\mathcal{G}^c \mid \tau) \le m^{-2} \le t^2$. Now suppose the decoder errs at $j$ **and** $\mathcal{G}$ holds:
- *Claim: the next piece cannot be good.* Indeed, if the next piece is good, then $c_j = (a_0, c_0)$ passes the $2K$-lookahead test, so an error means some other $(a, c) \in \mathcal{K}$ also passes it. By the antichain property and $B \le a, a_0, c, c_0 \le B + 2$, $a - a_0$ and $c - c_0$ have opposite signs and magnitude $\le 2$, so $c - c_0 \ne a - a_0$. For every $3 \le r \le 2K - 2$, we have $(U[a + r], V[c + r]) \in R$, while $1 \le a - a_0 + r \le 2K$ implies that in $M$ the left-strand position $a + r = a_0 + (a - a_0 + r)$ of $U$ is paired with the right-strand position $c_0 + a - a_0 + r$ of $V$, whose index satisfies $c_0 + a - a_0 + r \ne c + r$. Hence the position pair corresponding to $(a + r, c + r)$ does not belong to $M$, so these $2K - 4 \ge K$ pairs contain a valid run of length $K$ disjoint from $M$, contradicting $\mathcal{G}$.
- Hence on $\{\text{decoder errs at } j\} \cap \mathcal{G}$, the next piece is **not good**, and either:
  - *(Case 1)* $e = 2$ and the next piece is not good; or
  - *(Case 2)* $e = 1$, the next piece is not good, $|\mathcal{K}| \ge 2$, and $\mathcal{G}$ holds. By symmetry let $c_j = (B + 1, B)$; by the antichain property another candidate in $\mathcal{K}$ must have the form $(B, c)$ with $c \in \{B + 1, B + 2\}$. Since $\mathrm{LCS}(U_B, V_c) = B$, all $B$ letters of the prefix $U_B$ embed in order into the prefix $V_c$: $U[r] \sim V[r + \Delta_r]$ ($1 \le r \le B$) with nondecreasing integers $0 \le \Delta_1 \le \dots \le \Delta_B \le 2$. Let $i'$ be the greedy skip index of piece $j$, so in $M$ the left-strand position $r$ of $U$ is paired with the right-strand position $r - 1$ of $V$ for all $i' < r \le B$. If $B - i' \ge 3K$, then by the pigeonhole principle the nondecreasing sequence $\Delta_r \in \{0, 1, 2\}$ is constant on some $K$ consecutive indices in $(i', B]$, producing a valid run of length $K$ disjoint from $M$ (since right-strand indices satisfy $r + \Delta_r \ge r > r - 1$), contradicting $\mathcal{G}$. Hence Case 2 implies the event $\{e = 1,\; B - i' < 3K\} \cap \{\text{next piece not good}\}$.

Dropping $\mathcal{G}$ before evaluating probabilities, we obtain the unconditional (given $\tau$) event cover
$$\{\text{decoder errs at } j\} \subseteq \mathcal{G}^c \;\cup\; \bigl(\{e = 2\} \cap \{\text{next not good}\}\bigr) \;\cup\; \bigl(\{e = 1,\, B - i' < 3K\} \cap \{\text{next not good}\}\bigr).$$
Using conditional independence of piece $j$ and the next piece given $\tau$, together with (6.1), (6.6), and Lemma 6,
$$\mathbb{P}(\text{decoder errs at } j \mid \tau) \le m^{-2} + C_A B^2 t^2 \cdot C'_A K t + (12 b K x) \cdot C'_A K t \le C_{\ell, A} K^2 t^2. \quad \square$$

### 6.4 Entropy accounting and Proposition L

Let $H$ denote Shannon entropy in nats.

1. *Conditional entropy loss $H(\mathsf{C} \mid w)$:* By (6.5) and the chain rule,
   $$H(\mathsf{C} \mid w) \le H(\sigma \mid w) + \sum_{j = 1}^{\lfloor m / B \rfloor} H(c_j \mid w, \sigma, c_1, \dots, c_{j - 1}).$$
   Recover $\sigma$ as the skeleton of any configuration producing $w$; by Lemmas 6 and 7 this errs with probability $\le m^{-2}$. A skeleton consists of $L$ loops of fixed length $\ell$ ($\le n_{\max}^L$ choices) and $L - 1$ junctions ($\le n_{\max}^{3L}$ choices), so there are at most $(3m)^{4L}$ skeletons. By Fano's inequality, $H(\sigma \mid w) \le \log 2 + m^{-2} \cdot 4 L \log(3m) \le C_{\ell, A}$. Next, whether $j \le k$ is known deterministically from $(w, \sigma, c_1, \dots, c_{j-1})$, and when $j \le k$, $c_j$ takes at most $6$ values ($a, c \ge B$, $a + c \le 2B + 2$). By Lemma 8 and Fano's inequality, with $p := C_{\ell, A} K^2 t^2$, each summand is at most $p \log(1/p) + p(1 + \log 6) \le C'_{\ell, A} K^2 t^2 \log(1/t) \le C''_{\ell, A} t^2 \log^3(1/t)$. Multiplying by $\lfloor m / B \rfloor \le m t^{1/4}$ gives
   $$H(\mathsf{C} \mid w) \le C'''_{\ell, A}\, m\, t^{9/4} \log^3(1/t).\tag{6.7}$$

2. *Entropy of $\mathsf{C}$:* The number of choices for $\tau$ is $\mathrm{Cat}(L - 1)\binom{m'}{2L - 2}$, where $m' := m - (2L - 1)(2B - 1) - 1$. Using $\mathrm{Cat}(a) = \frac{1}{a+1}\binom{2a}{a} \ge \frac{4^a}{(a+1)(2a+1)}$, $a! \le e\sqrt{a}(a/e)^a$ ($a \ge 1$), and $m' - (2L - 2) = m - 2B(2L - 1) \ge m - 4 L B$,
   $$H(\tau) \ge (2L - 2)\left[\log 2 + \log\frac{e m}{2 L} + \log\!\left(1 - \frac{4 L B}{m}\right)\right] - C \log m.$$
   Since $L / m = \eta + O(1/m) = O(t^{3/2})$ and $L \ge \eta m$, the monotonicity of $u \mapsto u \log(e/u)$ on $(0, 1]$ and $L^2 B / m = O(m t^{11/4})$ yield
   $$\frac{1}{m} H(\tau) \ge 2 \eta \log\!\left(\frac{e}{\eta}\right) - C_{\ell, A} t^{9/4}.\tag{6.8}$$
   Given $\tau$, the straight pieces contribute $\log D$ per pair, the loops contribute $\ell L \log q \ge \ell \eta m \log q$, and each of the $k$ middle pieces has entropy $\log Y' - \bar{e}\log x = B\log D + \theta$, where $\theta := \log(Y'/D^B) - \bar{e}\log x$ satisfies $0 \le \theta \le C_A B t \log(1/t)$ (both $\log(Y'/D^B)$ and $-\bar{e}\log x$ are positive for small $x < 1$). By (6.4), $k \ge m / B - 6 L$, and $L \theta / m \le C_{\ell, A} t^{3/2} \cdot t^{3/4}\log(1/t) = C_{\ell, A} t^{9/4}\log(1/t)$. Substituting Corollary 4 and (6.2) into $H(\mathsf{C}) = H(\tau) + H(\mathsf{C} \mid \tau)$ gives
   $$\frac{1}{m} H(\mathsf{C}) \ge \log D + 4 b x + \kappa(A) x^2 - (t - \ell\eta - t^3)\log x + \ell\eta\log q + 2\eta\log\!\left(\frac{e}{\eta}\right) - C_{\ell, A} t^{9/4}\log(1/t).$$
   Since $\eta = (q x_0)^{\ell/2}$ and $x = x_0(1 + \delta)$,
   $$\ell\eta\log(q x) + 2\eta - 2\eta\log\eta = \eta\bigl(2 + \ell\log(1 + \delta)\bigr) \ge 2(q x)^{\ell/2} - C_\ell \eta \delta^2,$$
   where $\eta \delta^2 = O_{\ell, A}(t^{5/2})$ by (6.3). Hence
   $$\frac{1}{m} H(\mathsf{C}) \ge \log D + \Phi_{\ell, t}(x) - C_{\ell, A} t^{9/4} \log(1/t).\tag{6.9}$$

3. *From entropy to counting:* Since $w$ is a function of $\mathsf{C}$, $H(w) = H(\mathsf{C}) - H(\mathsf{C} \mid w)$. Put $s^* := \lfloor t m \rfloor$. Given $\tau$, $S - \ell L$ is a sum of $k \le m$ independent variables in $[0, 2]$, and by (6.2),
   $$\mathbb{E}[S \mid \tau] = k \bar{e} + \ell L \le m \frac{\bar{e}}{B} + \ell(\eta m + 1) = m(t - t^3) + \ell.$$
   If $S > s^*$, then $S - \mathbb{E}[S \mid \tau] > \frac{1}{2} t^3 m$ for small $t$; by Hoeffding's inequality (each summand has range $2$), $\mathbb{P}(S > s^* \mid \tau) \le \exp(-t^6 m / 8) \le \exp(-t^{-7} / 8)$ (as $m \ge t^{-13}$). Whenever $S \le s^*$, $|w| = 2m + S$ determines $S$ and $w$ is counted by $N_{\ell, R}(m, S) \le N_{\ell, R}(m, s^*)$; there are at most $\sum_{n = 0}^{3m} q^n \le 2 q^{3m} \le e^{(3\log q + 1) m}$ words of length $\le 3m$. Splitting on $\mathbf{1}_{\{S \le s^*\}}$ gives
   $$H(w) \le \log 2 + \log\bigl((s^* + 1) N_{\ell, R}(m, s^*)\bigr) + (3\log q + 1) m\, e^{-t^{-7} / 8}.$$
   Combining this with (1.1), (6.7), (6.9), and $(\log m)/m \le t^{9/4}$ establishes:

**Proposition L.** *For every Class III matrix $A$, every fixed $\ell \ge 3$, and all sufficiently small $t > 0$, there exists $x = \frac{t}{4 b}(1 + \delta)$ with $\delta$ satisfying (6.3) such that*
$$G_{\ell, R}(t) \ge \log D + \Phi_{\ell, t}(x) - C_{\ell, A}\, t^{9/4} \log^3(1/t).$$

### 6.5 Variational completion (Proof of Parts 3.4, 3.5, and 3.6)

Write $x = x_0(1 + \delta)$ with $x_0 = \frac{t}{4 b}$ and $|\delta| \le C_{\ell, A} t^{1/2}$, and put $\mathsf{A} := 2\left(\frac{q t}{4 b}\right)^{\ell/2}$. Using $4 b x_0 = t$, $q x_0 = \frac{q t}{4 b}$, $c_{\mathrm{stem}}(A) = \frac{\kappa(A)}{16 b^2}$, and $\delta - \log(1 + \delta) = \frac{1}{2}\delta^2 + O(|\delta|^3)$,
$$\Phi_{\ell, t}(x) = t\log\!\left(\frac{4 b e}{t}\right) + t\bigl(\delta - \log(1 + \delta)\bigr) + \mathsf{A}(1 + \delta)^{\ell/2} + c_{\mathrm{stem}}(A)\, t^2 (1 + \delta)^2$$
$$= t\log\!\left(\frac{4 b e}{t}\right) + \mathsf{A} + c_{\mathrm{stem}}(A)\, t^2 + \frac{t \delta^2}{2} + \frac{\ell \mathsf{A} \delta}{2} + O_{\ell, A}(t^{5/2}).\tag{6.10}$$

- **Regime $\ell = 3$:** Complete the square:
  $$\frac{t \delta^2}{2} + \frac{3 \mathsf{A} \delta}{2} = \frac{t}{2}\left(\delta + \frac{3 \mathsf{A}}{2 t}\right)^2 - \frac{9 \mathsf{A}^2}{8 t}, \qquad \frac{9 \mathsf{A}^2}{8 t} = \frac{9}{2}\left(\frac{q}{4 b}\right)^3 t^2.$$
  For the upper bound, evaluate Proposition U2 at $\delta := -\frac{3 \mathsf{A}}{2 t} = -3\left(\frac{q}{4 b}\right)^{3/2} t^{1/2}$. For the lower bound, apply Proposition L and drop the nonnegative square $\frac{t}{2}(\delta + \frac{3\mathsf{A}}{2t})^2 \ge 0$. This yields Part 3.4.
- **Regimes $\ell = 4$ and $\ell \ge 5$:** For the upper bound, evaluate Proposition U2 at $\delta = 0$. For the lower bound, apply Proposition L, drop $\frac{t\delta^2}{2} \ge 0$, and note $\mathsf{A}|\delta| = O_{\ell, A}(t^2 \cdot t^{3/4}) = O_{\ell, A}(t^{11/4})$ by (6.3). For $\ell = 4$, $\mathsf{A} = 2\left(\frac{q}{4b}\right)^2 t^2$, giving Part 3.5; for $\ell \ge 5$, $\mathsf{A} = O_{\ell, A}(t^{5/2})$, which is absorbed into $O_{\ell, A}(t^{9/4}\log^3(1/t))$, giving Part 3.6. $\square$

---

## 7. Blow-Up Invariance, Exact Families, and DNA Specializations (Part 4)

### 7.1 Exact blow-up law (Part 4.1)

Let $(\Sigma \times \{1, \dots, r\}, \widetilde{R})$ be the $r$-fold blow-up of $(\Sigma, R)$ ($r \ge 1$). A word $\widetilde{w} = ((w_1, a_1), \dots, (w_n, a_n))$ admits a fold $M$ under $\widetilde{R}$ if and only if its projection $w = w_1 \cdots w_n \in \Sigma^n$ admits $M$ under $R$, independently of $(a_1, \dots, a_n) \in \{1, \dots, r\}^n$. Hence $N_{\ell, \widetilde{R}}(m, s) = r^{2m + s} N_{\ell, R}(m, s)$ for all $m, s, \ell$, giving
$$G_{\ell, \widetilde{R}}(t) = G_{\ell, R}(t) + (2 + t)\log r \qquad (\text{for all } \ell \ge 0,\; t > 0).$$
Algebraically, $\widetilde{A} = A \otimes J_r$ satisfies $\widetilde{q} = r q$, $\widetilde{D} = r^2 D$, $\widetilde{b} = r b$, $\widetilde{g}_2 = r^2 g_2$, $\widetilde{r}_2 = r^2 r_2$, and $\widetilde{J} - \widetilde{A} = (J - A) \otimes J_r$. Since $\widetilde{A}^0 = I_q \otimes I_r$ and $\widetilde{A}^d = r^{d - 1}(A^d \otimes J_r)$ for $d \ge 1$, we have $\widetilde{I}_0 = \mathrm{Tr}((J - A)^2)\mathrm{Tr}(J_r^2) = r^2 I_0$ and $\widetilde{I}_d = r^{2d - 2} I_d\,\mathrm{Tr}(J_r^4) = r^{2d + 2} I_d$ for $d \ge 1$; dividing by $\widetilde{D}^d = r^{2d} D^d$ gives $\widetilde{\mathsf{S}} = r^2 \mathsf{S}$. Therefore $\widetilde{\kappa} = r^2 \kappa$, leaving $\widetilde{q}/(4\widetilde{b}) = q/(4b)$ and $c_{\mathrm{stem}}, c_4, c_3$ invariant. $\square$

### 7.2 Involutive ($1$-regular) pairings (Part 4.2)

Let $A \in \{0, 1\}^{q \times q}$ ($q \ge 2$) be symmetric with $A^2 = I_q$ (a symmetric permutation matrix). Then $\mathrm{rank}(A) = q \ge 2$, $d_x = 1$ for all $x$, $D = q$, $b = \frac{q - 1}{2}$, $g_2(A) = (q - 1)^2$, $r_2(A) = (q - 1)^2$, and $\frac{q}{4 b} = \frac{q}{2(q - 1)}$. Since $A J = J A = J$ and $A^2 = I_q$, we have $A N A = A(J - A)A = J - A = N$, so by induction $A^d N A^d = N$ for all $d \ge 0$. Hence
$$I_d = \mathrm{Tr}(N^2) = \mathrm{Tr}(q J - 2 J + I_q) = q(q - 1) \qquad (d \ge 0), \qquad \mathsf{S}(A) = \sum_{d = 0}^{\infty} \frac{q(q - 1)}{q^d} = q^2.$$
Therefore $\kappa(A) = 2(q - 1)^2 + 2(q - 1)^2 - 2(q - 1)^2 - q^2 = q^2 - 4q + 2$, and $16 b^2 = 4(q - 1)^2$, giving
$$c_{\mathrm{stem}}(A) = \frac{q^2 - 4q + 2}{4(q - 1)^2}, \qquad c_4(A) = c_{\mathrm{stem}}(A) + \frac{2 q^2}{4(q - 1)^2} = \frac{3 q^2 - 4q + 2}{4(q - 1)^2},$$
$$c_3(A) = c_{\mathrm{stem}}(A) - \frac{9 q^3}{16(q - 1)^3} = -\frac{5 q^3 + 20 q^2 - 24 q + 8}{16(q - 1)^3}.$$
For $q \ge 2$: $3 q^2 - 4q + 2 = 3(q - 2/3)^2 + 2/3 > 0$, so $c_4(A) > 0$; $5q^3 + 20q^2 - 24q + 8 = 5q^3 + 8q^2 + 12q(q - 2) + 8 > 0$, so $c_3(A) < 0$; and $q^2 - 4q + 2 = (q - 2)^2 - 2$ is negative at $q \in \{2, 3\}$ ($-2, -1$) and strictly positive for all $q \ge 4$ ($\ge 2$). $\square$

### 7.3 Complete simple pairings $K_q$ (Part 4.3)

For $A = J - I_q$ ($q \ge 2$), $\mathrm{rank}(A) = q \ge 2$, $d_x = q - 1$, $D = q(q - 1)$, $b = 1/2$, $g_2(K_q) = 1$, $r_2(K_q) = 1$, and $\frac{q}{4 b} = \frac{q}{2}$. Since $N = I_q$ and $A$ has eigenvalue $q - 1$ (multiplicity $1$) and $-1$ (multiplicity $q - 1$), we have $I_d = \mathrm{Tr}(A^{2d}) = (q - 1)^{2d} + (q - 1)$ for all $d \ge 0$, so
$$\mathsf{S}(K_q) = \sum_{d = 0}^{\infty} \frac{(q - 1)^{2d} + (q - 1)}{\bigl(q(q - 1)\bigr)^d} = \frac{1}{1 - \frac{q - 1}{q}} + \frac{q - 1}{1 - \frac{1}{q(q - 1)}} = q + \frac{q(q - 1)^2}{q^2 - q - 1} = \frac{q^2(2q - 3)}{q^2 - q - 1}.$$
Thus $\kappa(K_q) = 2 + 2 - 2 - \mathsf{S}(K_q) = 2 - \mathsf{S}(K_q)$ and $16 b^2 = 4$, giving
$$c_{\mathrm{stem}}(K_q) = \frac{2 - \mathsf{S}(K_q)}{4} = -\frac{2q^3 - 5q^2 + 2q + 2}{4(q^2 - q - 1)},$$
$$c_4(K_q) = c_{\mathrm{stem}}(K_q) + \frac{q^2}{2} = \frac{2q^4 - 4q^3 + 3q^2 - 2q - 2}{4(q^2 - q - 1)}, \qquad c_3(K_q) = c_{\mathrm{stem}}(K_q) - \frac{9 q^3}{16} = -\frac{9q^5 - 9q^4 - q^3 - 20q^2 + 8q + 8}{16(q^2 - q - 1)}.$$
For $q \ge 2$, $q^2 - q - 1 \ge 1$. For the numerators: at $q = 2$, $2q^3 - 5q^2 + 2q + 2 = 2 > 0$, while for $q \ge 3$, $q^2(2q - 5) + 2q + 2 > 0$, so $c_{\mathrm{stem}}(K_q) < 0$; $2q^4 - 4q^3 + 3q^2 - 2q - 2 = 2q^3(q - 2) + (3q^2 - 2q - 2) \ge 6 > 0$, so $c_4(K_q) > 0$; at $q = 2$, $9q^5 - 9q^4 - q^3 - 20q^2 + 8q + 8 = 80 > 0$, while for $q \ge 3$, $9q^4(q - 1) \ge 18q^4 > q^3 + 20q^2$, so $c_3(K_q) < 0$. $\square$

### 7.4 DNA specializations (Part 4.4)

- **Watson–Crick ($q = 4$, $A \cong 2 K_2$, $A^2 = I_4$):** Plugging $q = 4$ into Part 4.2 gives $D = 4$, $b = 3/2$, $4b + 2q = 14$, $\sqrt{q} = 2$, and $(c_3, c_4, c_{\mathrm{stem}}) = (-23/18, 17/18, 1/18)$.
- **Wobble ($q = 4$, $A \cong P_4$ on $(A, T, G, C)$):** Here $(d_A, d_T, d_G, d_C) = (1, 2, 2, 1)$, $D = 6$, $b = \frac{2(1 \cdot 3) + 2(2 \cdot 2)}{12} = \frac{7}{6}$, $4b + 2q = \frac{38}{3}$, $g_2 = \frac{2(1 \cdot 9) + 2(2 \cdot 4)}{6} = \frac{17}{3}$, and $r_2 = \frac{2 \cdot 3(6 - 2) + 2 \cdot 2(6 - 3)}{6} = 6$. The path $P_4$ has eigenvalues $\pm\varphi, \pm\varphi^{-1}$ ($\varphi = \frac{1+\sqrt{5}}{2}$), $A^k \mathbf{1} = (F_{k+1}, F_{k+2}, F_{k+2}, F_{k+1})^T$ (Fibonacci numbers $F_1 = F_2 = 1$), so $\mathbf{1}^T A^k \mathbf{1} = 2 F_{k+3}$ and $\mathrm{Tr}(A^{2k}) = 2 L_{2k}$ (Lucas numbers). Expanding $I_d = \mathrm{Tr}((J - A) A^d (J - A) A^d) = (\mathbf{1}^T A^d \mathbf{1})^2 - 2\,\mathbf{1}^T A^{2d+1}\mathbf{1} + \mathrm{Tr}(A^{2d+2})$ and using $5 F_n^2 = L_{2n} - 2(-1)^n$ gives $I_d = \frac{4}{5} L_{2d+6} + \frac{8}{5}(-1)^d - 4 F_{2d+4} + 2 L_{2d+2}$. Since every sequence satisfying $u_{d+1} = 3 u_d - u_{d-1}$ has $\sum_{d=0}^{\infty} u_d y^d = \frac{u_0 + (u_1 - 3 u_0) y}{1 - 3 y + y^2}$ (denominator $19/36$ at $y = 1/6$), summing at $y = 1/6$ yields
  $$\mathsf{S}(P_4) = \frac{4}{5}\cdot\frac{606}{19} + \frac{8}{5}\cdot\frac{6}{7} - 4\cdot\frac{102}{19} + 2\cdot\frac{96}{19} = \frac{2064}{133}.$$
  Hence $\kappa(P_4) = \frac{34}{3} + 12 - \frac{98}{9} - \frac{2064}{133} = -\frac{3680}{1197}$, $16 b^2 = \frac{196}{9}$, and
  $$c_{\mathrm{stem}}(P_4) = -\frac{920}{6517}, \qquad c_4(P_4) = -\frac{920}{6517} + \frac{72}{49} = \frac{8656}{6517}, \qquad c_3(P_4) = -\frac{920}{6517} - \frac{972}{343} = -\frac{19388}{6517}.$$
Substituting these values of $D$, $\sqrt{q} = 2$, and $4b + 2q$ into Parts 3.2 and 3.3 yields the stated $t \to 0^+$ asymptotic laws for $G_{1, R}(t)$ and $G_{2, R}(t)$ in both DNA models. $\square$

---

## 8. Computational Verification

The standalone script [verify.py](verify.py) independently checks the algebraic identities and finite combinatorial assertions of this proof (no step of the proof rests on it):

1. **Exact invariants and closed-form families (Part 4):** Exact rational linear-system evaluation of $\mathsf{S}(A) = \langle J - A, (\mathcal{I} - D^{-1}\mathcal{A})^{-1}(J - A)\rangle_F$ and $(c_3, c_4, c_{\mathrm{stem}})$ for Watson–Crick ($2K_2$), wobble ($P_4$), involutive graphs $A^2 = I_q$ ($q = 2..8$), complete simple graphs $K_q$ ($q = 2..7$), $K_{1,3}$, $K_2 + 2\text{ isolated}$, and the universal-vertex graph $\begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$, plus blow-up invariance for $r = 2, 3$.
2. **Zero-gap jump and Rank-1 exact sandwich (Parts 2 and 3.1):** Across all nonempty symmetric $0$-$1$ matrices on $q \in \{2, 3, 4\}$, verification of $2 D^2 - \mathrm{Tr}(A^4) > D^2$ iff $\mathrm{rank}(A) \ge 2$ (using numerical matrix rank), together with brute-force word enumeration confirming $N_{0, R}(2, 0) = 2 D^2 - \mathrm{Tr}(A^4)$ for all nonempty symmetric $0$-$1$ matrices on $q \in \{2, 3\}$; exhaustive check of the Rank-1 binomial sandwich for all $m \ge 1$ and $s \ge \ell$ with $2m + s \le 8$, $\ell \in \{0, 1, 2, 3\}$ on $(q, k) = (2, 1)$ and $2m + s \le 6$ on $(q, k) \in \{(3, 1), (3, 2)\}$.
3. **Universal spectral two-matching bound (Lemma 1):** Exact rational verification of $\beta_1 < 1$ and exact rational computation of the component probabilities $P(C)$ for all four component types (even cycles $2 \le k \le 30$; paths $1 \le k \le 30$) across nine diverse Class III graphs including the universal-vertex graph $\begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$, together with numerical comparisons verifying $\rho(A)^2 < D$ and $P(C) \le \theta_A^{k_C}$ (using numerical eigenvalues for $\rho(A)$, floating-point logarithms and roots for $k_0$ and $\theta_A$, and floating-point tolerance $10^{-12}$).
4. **Minimal-cut factorization (Lemma 2):** Exhaustive verification of minimal first cuts for all pairs $(U, V)$ of positive-length strings ($|U|, |V| \ge 1$) with $\mathrm{LCS}(U, V) \ge 1$ and every $1 \le B \le \mathrm{LCS}(U, V)$, over $|U| + |V| \le 6$ (including $(1, 5)$ and $(5, 1)$) for $q = 2$ ($K_2$ and $\begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$) and $q = 3$ ($K_3, P_3, I_3$), and $|U| + |V| \le 5$ for $q = 4$ (Watson–Crick and wobble).
5. **Exact $\mathcal{C}_B$ counts and band-DP cross-check (Lemma 3):** Exhaustive enumeration of $y_0, y_1, y_{2,\mathrm{one}}, T_B$ for $B \in \{1, 2\}$ across $I_3, K_3, K_2 + \text{iso}, P_3$, Watson–Crick ($B = 1$), wobble ($B = 1$), and $\begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$ ($B = 1, 2, 3$), together with exact band-DP computation of $T_B$ up to $B = 100$ for Watson–Crick, wobble, $K_3$, and $\begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$ followed by a floating-point finite-difference slope check of $y_2(B)/D^B - 8 b^2 B^2$ at $B = 99, 100$ against $\kappa(A)$ (tolerance $10^{-4}$).
6. **Chain-tree generating function bound (Lemma 5):** Exact coefficientwise verification of the chain-tree upper bound for all words of lengths $0 \le n \le 8$ (including the empty word $n = 0$) for $K_2$ and $\begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$ at $\ell \in \{1, 2, 3, 4\}$, and lengths $0 \le n \le 6$ for Watson–Crick and wobble at $\ell \in \{1, 2, 3, 4\}$.
7. **Deterministic rigidity for $\ell \in \{1, 2\}$ (Proposition R):** Exhaustive pairwise disjointness check of $W_{\mathrm{good}}(M)$ across all distinct fold pairs in $\mathcal{F}_{\mathrm{simple}}(m, s; \ell, K)$ at $K = 2$ for $(\ell, m, s) \in \{(1, 6, 2), (2, 6, 3), (2, 7, 3)\}$ under $K_2$ and $\begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$.
8. **Cut-decoder event cover (Lemma 8):** Verification of the local two-piece event cover $\mathcal{G}^c \cup \text{Case 1} \cup \text{Case 2}$ at large-block parameters satisfying $2K - 4 \ge K$ and $B \ge 10K + 3$: four explicit Watson–Crick witnesses at $(B, K) = (43, 4)$ exercising each disjoint branch separately—$(e = 1, \text{bad next piece}, \text{local }\mathcal{G}\text{ true})$ (exclusively Case 2), $(e = 2, \text{bad next piece}, \text{local }\mathcal{G}\text{ true})$ (exclusively Case 1), and $(e = 1, \text{early skip}, \text{local }\mathcal{G}\text{ false})$ with both bad and good next pieces (exclusively $\mathcal{G}^c$)—together with seeded random two-piece samples across Watson–Crick, wobble, and $\begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$ at $(B, K) = (43, 4)$ and Watson–Crick at $(B, K) = (83, 8)$ with disjoint error counters.
