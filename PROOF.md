# Non-SCNP Postnikov–Stanley Polynomials for `4231`/`1324` Permutations and Frozen-Entry Inheritance

This note gives a self-contained mathematical proof of the results formalized in Lean 4 (`v4.35.0`) in this repository. Each definition, lemma, and theorem is annotated with its Lean declaration in the `PostnikovStanley` namespace.

---

## 1. Statements and context

Let $S_n$ be the symmetric group on $\{0, 1, \dots, n - 1\}$ (`Equiv.Perm (Fin n)`). The **inversion count** (*Lean:* `PostnikovStanley.invCount`) of $w \in S_n$ is
$$\ell(w) := \#\{(i, j) : 0 \le i < j < n,\; w(j) < w(i)\}.$$
A pair $(u, v)$ with $a < b$ forms a **strong Bruhat cover step** $u \lessdot v$ via $(a, b)$ (*Lean:* `PostnikovStanley.BruhatCoverStep`) if $u(a) < u(b)$, $v = u \cdot (a\; b)$, and no $c \in (a, b)$ satisfies $u(a) < u(c) < u(b)$. A **saturated chain** (*Lean:* `PostnikovStanley.SaturatedChain`) from $u$ to $w$ is a finite sequence of cover steps $u = u_0 \lessdot u_1 \lessdot \dots \lessdot u_k = w$, and **strong Bruhat order** $u \le w$ (*Lean:* `PostnikovStanley.BruhatLe`) holds if such a chain exists.

To each cover step $(a, b)$ with $a < b$, associate the linear edge label in $\mathbb{Q}[x_0, \dots, x_{n-2}]$ (*Lean:* `PostnikovStanley.stepLabel`)
$$\alpha_{a,b} := \sum_{a \le c < b} x_c.$$
The **chain weight** (*Lean:* `PostnikovStanley.chainWeight`) of a saturated chain $C = (e_1, \dots, e_k)$ is $w(C) := \prod_{j=1}^k \alpha_{e_j}$, and the **Postnikov–Stanley polynomial** (*Lean:* `PostnikovStanley.postnikovStanleyPoly`) of $[u, w]$ is
$$D_u^w(x_0, \dots, x_{n-2}) := \frac{1}{(\ell(w) - \ell(u))!} \sum_{C \in \mathcal{C}(u, w)} w(C).$$
The **Newton polytope** (*Lean:* `PostnikovStanley.newtonPolytope`) of $f \in \mathbb{Q}[x_0, \dots, x_{m-1}]$ is $\operatorname{Newt}(f) := \operatorname{conv}(\operatorname{supp}(f)) \subseteq \mathbb{R}^m$, where exponent vectors are embedded via `PostnikovStanley.exponentToReal`.

We formalize both standard formulations of the **single-chain Newton polytope (SCNP)** property:
- **Real convex-hull SCNP** (*Lean:* `PostnikovStanley.HasSCNP`): $\exists C \in \mathcal{C}(u, w),\; \operatorname{Newt}(w(C)) = \operatorname{Newt}(D_u^w)$.
- **Monomial-support SCNP** (*Lean:* `PostnikovStanley.HasSupportSCNP`; An–Tung–Zhang Def. 3.1, Shah Def. 1.3): $\exists C \in \mathcal{C}(u, w),\; \operatorname{supp}(w(C)) = \operatorname{supp}(D_u^w)$.

Clearly `HasSupportSCNP u w` implies `HasSCNP u w` (*Lean:* `PostnikovStanley.hasSCNP_of_hasSupportSCNP`), so `¬ HasSCNP u w` implies `¬ HasSupportSCNP u w` (*Lean:* `PostnikovStanley.not_hasSupportSCNP_of_not_hasSCNP`). By An–Tung–Zhang Proposition 3.3 (saturated Newton polytopes), the two formulations are equivalent; our proofs do not invoke any SNP theorem.

A permutation $w \in S_n$ **contains a pattern** $\pi \in S_k$ (*Lean:* `PostnikovStanley.ContainsPattern`) if there is an order-preserving embedding $e : \{0, \dots, k-1\} \hookrightarrow \{0, \dots, n-1\}$ such that $w(e(i)) < w(e(j)) \iff \pi(i) < \pi(j)$ for all $i, j$. In $0$-indexed notation, `4231` is the transposition $(0\; 3) \in S_4$ (*Lean:* `PostnikovStanley.pattern4231`) and `1324` is $(1\; 2) \in S_4$ (*Lean:* `PostnikovStanley.pattern1324`).

**Theorem 1 (All-$n$ non-SCNP for `4231` and `1324`)** (*Lean:* `PostnikovStanley.exists_not_hasSCNP_of_contains_4231`, `PostnikovStanley.exists_not_hasSCNP_of_contains_1324`, `PostnikovStanley.exists_not_hasSupportSCNP_of_contains_4231`, `PostnikovStanley.exists_not_hasSupportSCNP_of_contains_1324`).
1. *For every $n \in \mathbb{N}$ and every $w \in S_n$ containing `4231`, there exists $u \in S_n$ with $u \le w$ in strong Bruhat order such that $D_u^w$ fails both `HasSCNP` and `HasSupportSCNP`.*
2. *For every $n \in \mathbb{N}$ and every $u \in S_n$ containing `1324`, there exists $w \in S_n$ with $u \le w$ in strong Bruhat order such that $D_u^w$ fails both `HasSCNP` and `HasSupportSCNP`.*

**Theorem 2 (Frozen single-entry insertion inheritance)** (*Lean:* `PostnikovStanley.bruhatLe_and_not_hasSCNP_of_frozen_insert`, `PostnikovStanley.bruhatLe_and_not_hasSupportSCNP_of_frozen_insert`).
*For $\sigma \in S_k$ and $q, v \in \{0, \dots, k\}$, let $\mathrm{ins}_{q,v}(\sigma) \in S_{k+1}$ (`PostnikovStanley.insertPerm`) send $q \mapsto v$ and preserve the relative order of all other positions and values. Let $\mathrm{lg}(u, q) := \#\{i < q : u(i) > u(q)\}$ (`PostnikovStanley.leftGreaterCount`). If $\sigma \le \pi$ in $S_k$ and $\mathrm{lg}(\mathrm{ins}_{q,v}(\sigma), q) = \mathrm{lg}(\mathrm{ins}_{q,v}(\pi), q)$, then $\mathrm{ins}_{q,v}(\sigma) \le \mathrm{ins}_{q,v}(\pi)$ in $S_{k+1}$, and failure of `HasSCNP` (resp. `HasSupportSCNP`) for $[\sigma, \pi]$ implies failure of `HasSCNP` (resp. `HasSupportSCNP`) for $[\mathrm{ins}_{q,v}(\sigma), \mathrm{ins}_{q,v}(\pi)]$.*

Serena An, Katherine Tung, and Yuchong Zhang (*Algebraic Combinatorics* 8(6), pp. 1459–1472, `doi:10.5802/alco.450`, `arXiv:2411.16654`) posed Conjecture 6.2 (numbered Conjecture 5.2 in `arXiv:2411.16654v1`), asserting "if and only if" characterizations of non-SCNP intervals via `1324` and `4231`. Kian C. Shah (`arXiv:2611.37903v1`, Theorem 2.1) disproved both "only if" directions at $n = 6$, labelled the two halves Conjecture 1.1(a) and 1.1(b), checked the `4231` "if" direction computationally only for $n \le 10$, and posed Open Problem 1 asking whether SCNP failure is inherited under general pattern containment. Theorem 1 proves both "if" directions for every $n \in \mathbb{N}$ (and settles the $\pi = 4231$ case of Open Problem 1), while Theorem 2 gives a partial result toward Open Problem 1 in the frozen-entry regime (including all four boundary insertions). Non-frozen interior insertions for arbitrary bad patterns outside `4231`/`1324` (Open Problem 1 in full generality) and completeness of Shah's eight minimal bad patterns for $n \le 10$ (Open Problem 2) remain open.

---

## 2. Strong Bruhat order, Ehresmann's criterion, and symmetries

This section summarizes `PostnikovStanley/Bruhat.lean`.

### 2.1 Covers, length, and finiteness of chains

If $u \lessdot v$ via $(a, b)$, then the transposition $(a\; b)$ is uniquely determined by $u$ and $v$ (*Lean:* `PostnikovStanley.bruhatCoverStep_unique`), and $\ell(v) = \ell(u) + 1$ (*Lean:* `PostnikovStanley.invCount_of_bruhatCoverStep`). The latter is proved by an explicit involution $\varphi$ on pairs $(i, j)$ swapping $(c, a) \leftrightarrow (c, b)$ for $c < a$ and $(a, c) \leftrightarrow (b, c)$ for $b < c$, which bijects the inversion set of $u$ onto the inversion set of $v$ minus $\{(a, b)\}$ using the no-intermediate-value condition of `BruhatCoverStep`.

Consequently, every saturated chain $C \in \mathcal{C}(u, w)$ has length $\ell(w) - \ell(u)$ (*Lean:* `PostnikovStanley.SaturatedChain.invCount_add_length`, `PostnikovStanley.SaturatedChain.length_eq_invCount_sub`), is uniquely determined by its list of swap pairs (*Lean:* `PostnikovStanley.SaturatedChain.steps_injective`), and $\mathcal{C}(u, w)$ is finite (*Lean:* `PostnikovStanley.SaturatedChain.instFinite`, `PostnikovStanley.SaturatedChain.instFintype`, proved directly via the strictly decreasing potential $\Phi(z) = \sum_{i=0}^{n-1} i \cdot z(i)$). Concatenation (*Lean:* `PostnikovStanley.SaturatedChain.append`) makes `BruhatLe` a partial order (`bruhatLe_refl`, `bruhatLe_trans`, `bruhatLe_antisymm`).

### 2.2 Ehresmann's rank-matrix criterion

Define the rank-matrix entry (*Lean:* `PostnikovStanley.rankCount`)
$$R_u(r, c) := \#\{i \le r : c \le u(i)\}$$
and write $u \le_{\mathrm{rank}} w$ (*Lean:* `PostnikovStanley.RankLe`) if $R_u(r, c) \le R_w(r, c)$ for all $r, c \in \{0, \dots, n-1\}$.

**Theorem 2.1 (Ehresmann's criterion)** (*Lean:* `PostnikovStanley.bruhatLe_iff_rankLe`).
*For all $u, w \in S_n$, $u \le w$ in cover-generated strong Bruhat order if and only if $u \le_{\mathrm{rank}} w$.*

*Proof.* For any transposition $(a\; b)$ with $a < b$ and $u(a) < u(b)$, direct counting gives
$$R_{u \cdot (a\; b)}(r, c) = R_u(r, c) + \mathbf{1}[a \le r < b \text{ and } u(a) < c \le u(b)]$$
(*Lean:* `PostnikovStanley.rankCount_swap_of_lt`). Hence every Bruhat cover increases $R$ componentwise, proving $u \le w \implies u \le_{\mathrm{rank}} w$ (`rankLe_of_bruhatLe`).

Conversely, suppose $u \le_{\mathrm{rank}} w$ and $u \neq w$ (*Lean:* `PostnikovStanley.exists_cover_of_rankLe_ne`). Let $v$ be the largest value where $x := u^{-1}(v) \neq w^{-1}(v) =: y$. All values strictly above $v$ occupy identical positions in $u$ and $w$. Evaluating $R_u(x, v) \le R_w(x, v)$ forces $y < x$, and $u(y) < v$. Choose $a \in [y, x)$ maximizing $u(a)$ subject to $u(a) < v$. Then $u \lessdot u \cdot (a\; x)$ is a Bruhat cover step. For any $(r, c)$ inside the increment rectangle $a \le r < x$, $u(a) < c \le v$, maximality of $u(a)$ implies that every $i \in [y, r]$ with $c \le u(i)$ actually has $v < u(i)$, where $u$ and $w$ agree, while $w(y) = v \ge c$ supplies an extra element in $\{i \le r : c \le w(i)\}$ beyond $\{i < y : c \le w(i)\}$. Thus $u \cdot (a\; x) \le_{\mathrm{rank}} w$, while the total rank deficit $\sum_{r,c} (R_w(r, c) - R_u(r, c))$ strictly decreases. Induction on the deficit produces a saturated chain from $u$ to $w$ (`bruhatLe_of_rankLe`). $\square$

### 2.3 Reversal symmetries

Let $w_0(i) := n - 1 - i$ (`Fin.revPerm`). Left reversal $w \mapsto w_0 w$ (*Lean:* `PostnikovStanley.revLeft`) reverses Bruhat covers without changing swap pairs (`bruhatCoverStep_revLeft_iff`), reversing chains (`SaturatedChain.revLeft`, `bruhatLe_revLeft_iff`). Reverse-complement conjugation $w \mapsto w_0 w w_0$ (*Lean:* `PostnikovStanley.revConj`) preserves Bruhat order while mapping each cover step $(a, b) \mapsto (b^{\mathrm{rev}}, a^{\mathrm{rev}})$ (`bruhatCoverStep_revConj_iff`, `SaturatedChain.revConj`, `bruhatLe_revConj_iff`).

---

## 3. Postnikov–Stanley polynomials and the Two-Window Obstruction

This section summarizes `PostnikovStanley/Polynomial.lean`.

Every edge label $\alpha_{a,b}$ has nonnegative rational coefficients (`stepLabel_coeff_nonneg`), so every $w(C)$ has nonnegative coefficients (`chainWeight_coeff_nonneg`) and no cancellation occurs in products (`add_mem_support_mul_of_nonneg`) or in the sum defining $D_u^w$, giving $\operatorname{supp}(w(C)) \subseteq \operatorname{supp}(D_u^w)$ for every $C \in \mathcal{C}(u, w)$ (`chainWeight_support_subset_poly`).

For integers $\mathrm{lo}, \mathrm{hi}$, define for a chain $C \in \mathcal{C}(u, w)$ the **window step count** (*Lean:* `PostnikovStanley.windowCount`)
$$\mathrm{wc}_{\mathrm{lo},\mathrm{hi}}(C) := \#\{(a, b) \in C : \mathrm{lo} \le a \text{ and } b \le \mathrm{hi}\},$$
and for an exponent vector $d \in \mathbb{N}^{n-1}$ the **window degree** (*Lean:* `PostnikovStanley.windowSum`)
$$\mathrm{ws}_{\mathrm{lo},\mathrm{hi}}(d) := \sum_{\mathrm{lo} \le c < \mathrm{hi}} d_c.$$

Every step $(a, b)$ completely inside $[\mathrm{lo}, \mathrm{hi}]$ contributes $+1$ to $\mathrm{ws}_{\mathrm{lo},\mathrm{hi}}(d)$ for every monomial in $\alpha_{a,b}$, so $\mathrm{wc}_{\mathrm{lo},\mathrm{hi}}(C) \le \mathrm{ws}_{\mathrm{lo},\mathrm{hi}}(d)$ for every $d \in \operatorname{supp}(w(C))$ (`windowCount_le_windowSum`). Conversely, for every step $(a, b)$ not contained in $[\mathrm{lo}, \mathrm{hi}]$, either $a < \mathrm{lo}$ (pick $x_a$) or $b - 1 \ge \mathrm{hi}$ (pick $x_{b-1}$), avoiding the window; thus some $d \in \operatorname{supp}(w(C))$ achieves exact equality $\mathrm{ws}_{\mathrm{lo},\mathrm{hi}}(d) = \mathrm{wc}_{\mathrm{lo},\mathrm{hi}}(C)$ (`exists_mem_support_windowSum_eq`). By convexity of the half-space $\{x \in \mathbb{R}^{n-1} : \sum_{\mathrm{lo} \le c < \mathrm{hi}} x_c \ge \mathrm{wc}_{\mathrm{lo},\mathrm{hi}}(C)\}$, every $x \in \operatorname{Newt}(w(C))$ satisfies the same lower bound (`windowCount_le_real_sum_of_mem_newtonPolytope`).

**Proposition 3.1 (Master Two-Window Obstruction)** (*Lean:* `PostnikovStanley.not_hasSCNP_of_two_windows`).
*Suppose $C_1, C_2 \in \mathcal{C}(u, w)$ and windows $[\mathrm{lo}_1, \mathrm{hi}_1), [\mathrm{lo}_2, \mathrm{hi}_2)$ satisfy*
$$\mathrm{wc}_{\mathrm{lo}_1,\mathrm{hi}_1}(C_1) + \mathrm{wc}_{\mathrm{lo}_2,\mathrm{hi}_2}(C_2) < \mathrm{wc}_{\mathrm{lo}_1,\mathrm{hi}_1}(C) + \mathrm{wc}_{\mathrm{lo}_2,\mathrm{hi}_2}(C)$$
*for every $C \in \mathcal{C}(u, w)$. Then $\neg\,\mathrm{HasSCNP}(u, w)$ (and hence $\neg\,\mathrm{HasSupportSCNP}(u, w)$).*

*Proof.* Suppose $C \in \mathcal{C}(u, w)$ satisfies $\operatorname{Newt}(w(C)) = \operatorname{Newt}(D_u^w)$. Pick $d_i \in \operatorname{supp}(w(C_i))$ with $\mathrm{ws}_{\mathrm{lo}_i,\mathrm{hi}_i}(d_i) = \mathrm{wc}_{\mathrm{lo}_i,\mathrm{hi}_i}(C_i)$ for $i = 1, 2$. Since $d_i \in \operatorname{supp}(D_u^w)$, its real image lies in $\operatorname{Newt}(D_u^w) = \operatorname{Newt}(w(C))$, forcing $\mathrm{wc}_{\mathrm{lo}_i,\mathrm{hi}_i}(C) \le \mathrm{wc}_{\mathrm{lo}_i,\mathrm{hi}_i}(C_i)$ for $i = 1, 2$. Summing contradicts the strict inequality. $\square$

Because left reversal $C \mapsto C^{\mathrm{revLeft}}$ reverses the order of the same edge labels, $w(C^{\mathrm{revLeft}}) = w(C)$ (`chainWeight_revLeft`) and $D_{w_0 w}^{w_0 u} = D_u^w$ (`postnikovStanleyPoly_revLeft`), giving left-reversal invariance of both SCNP notions (`hasSCNP_revLeft_iff`, `hasSupportSCNP_revLeft_iff`, Shah Lemma 2.3).

---

## 4. Frozen-entry Bruhat interval isomorphism and SCNP inheritance

This section summarizes `PostnikovStanley/FrozenEmbedding.lean` and proves Theorem 2.

### 4.1 The Frozen-Entry Lemma

**Lemma 4.1 (Frozen-Entry Lemma)** (*Lean:* `PostnikovStanley.frozen_entry_of_rankLe`).
*Suppose $u \le_{\mathrm{rank}} z \le_{\mathrm{rank}} w$ in $S_n$, $u(q) = w(q) =: v$, and $\mathrm{lg}(u, q) = \mathrm{lg}(w, q)$. Then $z(q) = v$ and $\mathrm{lg}(z, q) = \mathrm{lg}(w, q)$.*

*Proof.* Compare four counts at $(q, v)$: $R_x(q, v)$, $R_x^{<}(q, v) := \#\{i < q : v \le x(i)\}$, $R_x^{\mathrm{st}}(q, v) := \#\{i \le q : v < x(i)\}$, and $R_x^{<,\mathrm{st}}(q, v) := \#\{i < q : v < x(i)\}$. Each is monotone in $x$ under $\le_{\mathrm{rank}}$. For $x \in \{u, w\}$, we have $R_x(q, v) = \mathrm{lg}(w, q) + 1$ while the other three counts equal $\mathrm{lg}(w, q)$. Squeezing $z$ between $u$ and $w$ gives
$$R_z(q, v) = R_z^{<}(q, v) + \mathbf{1}[v \le z(q)] = \mathrm{lg}(w, q) + 1, \qquad R_z^{\mathrm{st}}(q, v) = R_z^{<,\mathrm{st}}(q, v) + \mathbf{1}[v < z(q)] = \mathrm{lg}(w, q),$$
forcing $v \le z(q)$ and $\neg(v < z(q))$, hence $z(q) = v$ and $\mathrm{lg}(z, q) = R_z^{<,\mathrm{st}}(q, v) = \mathrm{lg}(w, q)$. $\square$

### 4.2 General frozen-entry reduction and supporting-face projection

A **frozen reduction** (*Lean:* `PostnikovStanley.FrozenData`) from $[u, w]$ in $S_n$ to $[u', w']$ in $S_m$ consists of order embeddings $e_{\mathrm{pos}}, e_{\mathrm{val}} : \{0, \dots, m-1\} \hookrightarrow \{0, \dots, n-1\}$ such that $u(e_{\mathrm{pos}}(i)) = e_{\mathrm{val}}(u'(i))$ and $w(e_{\mathrm{pos}}(i)) = e_{\mathrm{val}}(w'(i))$ for all $i$, while every inactive position $q \notin \operatorname{range}(e_{\mathrm{pos}})$ satisfies $u(q) = w(q)$ and $\mathrm{lg}(u, q) = \mathrm{lg}(w, q)$.

**Theorem 4.2 (Frozen-entry Bruhat interval isomorphism and SCNP inheritance)** (*Lean:* `PostnikovStanley.FrozenData.chainEquiv`, `PostnikovStanley.FrozenData.hasSCNP_reduced`, `PostnikovStanley.FrozenData.not_hasSCNP`, `PostnikovStanley.FrozenData.hasSupportSCNP_reduced`, `PostnikovStanley.FrozenData.not_hasSupportSCNP`).
*Given `FrozenData u w u' w'`:*
1. *Lifting (`liftPerm`) and restricting (`restrictPerm`) preserve $\le_{\mathrm{rank}}$ (`rankLe_liftPerm_iff`) and Bruhat covers (`bruhatCoverStep_lift`, using `leftGreaterCount_swap_of_between` to forbid an inactive entry from blocking a lifted cover), yielding a bijection $\mathcal{C}(u, w) \simeq \mathcal{C}(u', w')$ (`chainEquiv`) under which steps correspond via $(a, b) \leftrightarrow (e_{\mathrm{pos}}(a), e_{\mathrm{pos}}(b))$.*
2. *Define the variable embedding $\iota : \{0, \dots, m-2\} \hookrightarrow \{0, \dots, n-2\}$ by $\iota(j) := e_{\mathrm{pos}}(j)$ (`embedVar`), and the $\mathbb{Q}$-algebra projection $\Pi : \mathbb{Q}[x_0, \dots, x_{n-2}] \to \mathbb{Q}[y_0, \dots, y_{m-2}]$ sending $x_{\iota(j)} \mapsto y_j$ and all other $x_c \mapsto 0$ (`varProj`). Then $\Pi(w(C)) = w(\widetilde{C})$ (`varProj_chainWeight`) and $\Pi(D_u^w) = D_{u'}^{w'}$ (`varProj_postnikovStanleyPoly`), with $[\mathbf{y}^{d'}]\Pi(f) = [\mathbf{x}^{\iota_* d'}]f$ (`coeff_varProj`).*
3. *Let $P : \mathbb{R}^{m-1} \hookrightarrow \mathbb{R}^{n-1}$ pad coordinates outside $\operatorname{range}(\iota)$ with $0$ (`padReal`). For every polynomial $f \in \mathbb{Q}[x_0, \dots, x_{n-2}]$,*
   $$P(\operatorname{Newt}(\Pi(f))) = \operatorname{Newt}(f) \cap \{x \in \mathbb{R}^{n-1} : x_c = 0 \text{ for all } c \notin \operatorname{range}(\iota)\}$$
   *(`image_newtonPolytope_varProj`). Consequently, $\mathrm{HasSCNP}(u, w) \implies \mathrm{HasSCNP}(u', w')$ and $\mathrm{HasSupportSCNP}(u, w) \implies \mathrm{HasSupportSCNP}(u', w')$.*

*Proof sketch of (3).* Every exponent vector lies in the nonnegative orthant $\mathbb{R}_{\ge 0}^{n-1}$. A convex combination $a x_1 + b x_2$ ($a, b > 0$) of points in $\mathbb{R}_{\ge 0}^{n-1}$ vanishes on a coordinate $c \notin \operatorname{range}(\iota)$ if and only if both $x_1$ and $x_2$ vanish at $c$. Thus the set $K$ of points in $\mathbb{R}_{\ge 0}^{n-1}$ whose intersection with the coordinate face $F = \{x_c = 0 : c \notin \operatorname{range}(\iota)\}$ lies in $P(\operatorname{Newt}(\Pi(f)))$ is convex and contains $\operatorname{supp}(f)$, hence contains $\operatorname{Newt}(f)$. Injectivity of $P$ (`padReal_injective`) then yields `hasSCNP_reduced`; `hasSupportSCNP_reduced` follows directly from `coeff_varProj`. $\square$

*Proof of Theorem 2.* Specialize Theorem 4.2 to $e_{\mathrm{pos}} = \mathrm{succAbove}_q$ and $e_{\mathrm{val}} = \mathrm{succAbove}_v$ (`insertPermFrozenData`). Whenever $q = 0$, $q = k$, $v = 0$, or $v = k$, $\mathrm{lg}(\mathrm{ins}_{q,v}(\sigma), q)$ depends only on $(k, q, v)$ and not on $\sigma$, giving the four automatic boundary corollaries (`not_hasSCNP_of_insert_pos_zero`, `not_hasSCNP_of_insert_pos_last`, `not_hasSCNP_of_insert_val_zero`, `not_hasSCNP_of_insert_val_last`). $\square$

---

## 5. Proof of Theorem 1: minimal `4231` intervals and the 4-Cycle Barrier

This section summarizes `PostnikovStanley/Pattern4231.lean`.

### 5.1 Canonical `4231` intervals and reduction

A **canonical `4231` configuration** of size $m \ge 4$ (*Lean:* `PostnikovStanley.Canonical4231`) consists of $w \in S_m$ and $p \in \{1, \dots, m - 3\}$ such that:
- $w(0) = m - 1$ and $w(m - 1) = 0$;
- $b := w(p) < w(p + 1) =: c$;
- $w(i) < c$ for all $0 < i < p$, and $w(j) > b$ for all $p + 1 < j < m - 1$.

Set $u := w \cdot (0\; m-1) \cdot (p\; p+1)$ (*Lean:* `Canonical4231.bottom`), so $u(0) = 0$, $u(m - 1) = m - 1$, $u(p) = c$, $u(p + 1) = b$, and $u(i) = w(i)$ elsewhere. Counting inversions involving positions $0$ and $m - 1$ and the single cover step swapping $(p, p+1)$ shows that the Bruhat length of $[u, w]$ is exactly $2m - 4$ (*Lean:* `Canonical4231.invCount_w_eq_bottom_add`). Define the left and right middle index sets (*Lean:* `Canonical4231.setA`, `Canonical4231.setB`):
$$S_A := \{i : 0 < i < p,\; b < w(i) < c\}, \qquad S_B := \{j : p + 1 < j < m - 1,\; b < w(j) < c\}.$$

**Reduction from arbitrary `4231`-containing $w \in S_n$.** Given $w \in S_n$ containing `4231`, choose an occurrence $(i_1 < i_2 < i_3 < i_4)$ minimizing the lexicographic score $(i_4 - i_1)n + (i_3 - i_2)$ (`exists_not_hasSCNP_of_contains_4231`). Minimality implies:
- every $q \in (i_1, i_2)$ has $w(q) < w(i_3)$;
- every $q \in (i_3, i_4)$ has $w(q) > w(i_2)$;
- no $q \in (i_2, i_3)$ lies in the value box $[w(i_4), w(i_1)]$.

Set $u := w \cdot (i_1\; i_4) \cdot (i_2\; i_3)$ and let $R := \{q : i_1 \le q \le i_4,\; w(i_4) \le w(q) \le w(i_1)\}$ of size $m \ge 4$. Standardizing $w$ on $R$ yields a `Canonical4231 m` with $i_2, i_3$ becoming adjacent positions $p, p + 1$. Every position $q \notin R$ satisfies $u(q) = w(q)$ and $\mathrm{lg}(u, q) = \mathrm{lg}(w, q)$ (trivial for $q < i_1$; for $q > i_4$, $(i_1\; i_4)(i_2\; i_3)$ permutes $\{i < q\}$ bijectively; for $i_1 \le q \le i_4$ with $q \notin R$, $w(q)$ lies outside $[w(i_4), w(i_1)]$, so swapping $i_1 \leftrightarrow i_4$ and $i_2 \leftrightarrow i_3$ preserves the relation $w(q) < \cdot$). By Theorem 4.2, it suffices to prove $\neg\,\mathrm{HasSCNP}(u, w)$ and $u \le w$ for every `Canonical4231 m`.

### 5.2 The 4-Cycle Barrier

Let $K$ be a `Canonical4231 m` with bottom $u = K.\mathrm{bottom}$ and top $w = K.w$, and let $C \in \mathcal{C}(u, w)$ be any saturated chain with intermediate permutations $z_t = \mathrm{chainAt}(C, t)$ ($0 \le t \le 2m - 4$).

1. **Rank constancy across position $p$** (*Lean:* `Canonical4231.rankCount_p_const`): For every $v$ with $b < v \le c$, direct comparison shows $R_u(p, v) = R_w(p, v)$, so $R_z(p, v) = R_w(p, v)$ for every $z \in [u, w]$.
2. **Side-invariance of middle values** (*Lean:* `Canonical4231.symm_le_p_iff_of_between`): Differencing $R_z(p, v) - R_z(p, v + 1)$ shows that for every $v$ with $b < v < c$, $z^{-1}(v) \le p \iff w^{-1}(v) \le p$. In particular, no value in $w(S_B)$ ever reaches position $0$, and no value in $w(S_A)$ ever reaches position $m - 1$.
3. **Monotone endpoint visits** (*Lean:* `chainAt_idx0_mono`, `chainAt_idxLast_anti`, `card_image_chainAt_idx0`, `card_image_chainAt_idxLast`): Along $C$, $t \mapsto z_t(0)$ is nondecreasing and $t \mapsto z_t(m - 1)$ is nonincreasing. Letting $s_0$ (resp. $s_L$) be the number of steps of $C$ touching position $0$ (resp. $m - 1$), the sets of values visiting position $0$ and position $m - 1$,
   $$V_0 := \{z_t(0) : 0 \le t \le 2m - 4\}, \qquad V_L := \{z_t(m - 1) : 0 \le t \le 2m - 4\},$$
   have cardinalities $|V_0| = s_0 + 1$ and $|V_L| = s_L + 1$, and satisfy $V_0 \cap w(S_B) = \emptyset$ and $V_L \cap w(S_A) = \emptyset$. Thus $|V_0| + |S_B| \le m$ and $|V_L| + |S_A| \le m$.

**Theorem 5.1 (4-Cycle Barrier)** (*Lean:* `PostnikovStanley.Canonical4231.two_window_lower_bound`).
*For every saturated chain $C \in \mathcal{C}(u, w)$ in a `Canonical4231 m`,*
$$2m - 5 + |S_A| + |S_B| \le \mathrm{wc}_{0, m-2}(C) + \mathrm{wc}_{1, m-1}(C).$$

*Proof.* Since $|C| = 2m - 4$, $\mathrm{wc}_{0, m-2}(C) = (2m - 4) - s_L$ and $\mathrm{wc}_{1, m-1}(C) = (2m - 4) - s_0$. Thus the bound is equivalent to $|V_0| + |V_L| + |S_A| + |S_B| < 2m$. Suppose for contradiction that equality holds in both $|V_0| + |S_B| = m$ and $|V_L| + |S_A| = m$. Since $b, c \notin w(S_A) \cup w(S_B)$, both $b$ and $c$ must lie in $V_0 \cap V_L$: choose times $t_{0b}, t_{0c}, t_{1b}, t_{1c}$ with
$$z_{t_{0b}}(0) = b, \quad z_{t_{0c}}(0) = c, \quad z_{t_{1b}}(m - 1) = b, \quad z_{t_{1c}}(m - 1) = c.$$
We obtain four strict inequalities forming a 4-cycle:
- $t_{0b} < t_{0c}$ because $z_t(0)$ is nondecreasing and $b < c$;
- $t_{1c} < t_{1b}$ because $z_t(m - 1)$ is nonincreasing and $b < c$;
- $t_{0c} < t_{1c}$: rank constancy $R_{z_t}(p, c) = \mathrm{const}$ forbids any cover step $(a, b')$ with $a \le p < b'$ and $z_t(a) < c \le z_t(b')$, so once $z_t^{-1}(c) > p$ it remains $> p$ forever. Since $z_{t_{1c}}^{-1}(c) = m - 1 > p$ while $z_{t_{0c}}^{-1}(c) = 0 \le p$, we must have $t_{0c} < t_{1c}$;
- $t_{1b} < t_{0b}$: rank constancy $R_{z_t}(p, b + 1) = \mathrm{const}$ forbids any cover step $(a, b')$ with $a \le p < b'$ and $z_t(a) \le b < z_t(b')$, so once $z_t^{-1}(b) \le p$ it remains $\le p$ forever. Since $z_{t_{0b}}^{-1}(b) = 0 \le p$ while $z_{t_{1b}}^{-1}(b) = m - 1 > p$, we must have $t_{1b} < t_{0b}$.

Therefore $t_{0b} < t_{0c} < t_{1c} < t_{1b} < t_{0b}$, a contradiction. $\square$

### 5.3 Witness chains and closing the proof

Let $V := \{0, \dots, m - 2\} \setminus w(S_A)$ (`valSetV`), of cardinality $r = m - 1 - |S_A| \ge 2$, sorted as $0 = v_0 < v_1 < \dots < v_{r-1} = m - 2$ (`enumV`). For $0 \le s < r$, let $\gamma_s \in S_m$ (`cycShift`) cyclically shift $(v_0, v_1, \dots, v_s) \mapsto (v_s, v_0, \dots, v_{s-1})$ while fixing all other values.

- **Tail chain:** For each $s + 1 < r$, setting $q := w^{-1}(v_{s+1})$, $(\gamma_{s+1} w) \lessdot (\gamma_s w)$ is a Bruhat cover step swapping $(q, m - 1)$ (`cycShift_step_cover`): any value strictly between $v_s$ and $v_{s+1}$ lies in $w(S_A)$, which if placed between $q$ and $m - 1$ would force $q \in S_A$, contradicting $v_{s+1} \notin w(S_A)$. Iterating yields a saturated chain $C_2$ of length $r - 1$ from $z^* := \gamma_{r-1} w$ to $w$ whose steps all touch $m - 1$ (`tailChain`, `tailChain_windowCount_zero`).
- **Middle cover and Ehresmann lift:** Set $z^\dagger := z^* \cdot (0\; m-1)$. Then $z^\dagger(0) = m - 2$ and $z^\dagger(m - 1) = m - 1$, so $z^\dagger \lessdot z^*$ via $(0, m - 1)$. Checking $R_u(r, c) \le R_{z^\dagger}(r, c)$ directly across all $(r, c)$ (`rankLe_bottom_zDag`) — noting that for any interior $c$, at most one position $0 < i < m - 1$ drops from $\ge c$ to $< c$ under $\gamma_{r-1}$, compensated by $z^\dagger(0) = m - 2 \ge c$ while $u(0) = 0 < c$ — yields $u \le z^\dagger$ by Theorem 2.1. Pick any saturated chain $C_1 \in \mathcal{C}(u, z^\dagger)$. Because $u(m - 1) = z^\dagger(m - 1) = m - 1$ is frozen (Lemma 4.1), no step of $C_1$ touches $m - 1$. Concatenating $C_L := C_1 \cdot (z^\dagger \lessdot z^*) \cdot C_2$ gives a chain in $\mathcal{C}(u, w)$ (*Lean:* `Canonical4231.exists_witness_CL`, `Canonical4231.bruhatLe_bottom`) with
  $$\mathrm{wc}_{0, m-2}(C_L) = |C_1| = (2m - 4) - 1 - (r - 1) = m - 3 + |S_A|.$$
- **Right witness chain by reverse-complement duality:** Applying `revConj` maps $K$ to a dual canonical configuration $K^{\mathrm{dual}}$ (`Canonical4231.revConjDual`) with $(K^{\mathrm{dual}}).\mathrm{bottom} = w_0 u w_0$ (`revConjDual_bottom`) and $|S_A(K^{\mathrm{dual}})| = |S_B(K)|$ (`card_revConjDual_setA`). Conjugating the left witness chain of $K^{\mathrm{dual}}$ back via `SaturatedChain.revConj` produces $C_R \in \mathcal{C}(u, w)$ (*Lean:* `Canonical4231.exists_witness_CR`) with
  $$\mathrm{wc}_{1, m-1}(C_R) = m - 3 + |S_B|.$$

Combining $C_L$, $C_R$, and Theorem 5.1:
$$\mathrm{wc}_{0, m-2}(C_L) + \mathrm{wc}_{1, m-1}(C_R) = 2m - 6 + |S_A| + |S_B| < 2m - 5 + |S_A| + |S_B| \le \mathrm{wc}_{0, m-2}(C) + \mathrm{wc}_{1, m-1}(C)$$
for every $C \in \mathcal{C}(u, w)$. Proposition 3.1 therefore proves $\neg\,\mathrm{HasSCNP}(u, w)$ (`Canonical4231.not_hasSCNP`). Theorem 4.2 lifts this back to any `4231`-containing permutation (`exists_not_hasSCNP_of_contains_4231`). Since $w_0 \cdot 4231 = 1324$ (`revLeft_pattern4231`) and left reversal preserves pattern containment (`containsPattern_revLeft_iff`), strong Bruhat order (`bruhatLe_revLeft_iff`), and SCNP (`hasSCNP_revLeft_iff`), applying the `4231` theorem to $w_0 u$ yields the `1324` theorem (`exists_not_hasSCNP_of_contains_1324`). Both `HasSupportSCNP` statements follow immediately via `not_hasSupportSCNP_of_not_hasSCNP`. $\blacksquare$

---

## 6. Cross-reference table

| Mathematical result | Lean file | Declaration (`PostnikovStanley.*`) |
|---|---|---|
| Bruhat definitions (`invCount`, covers, chains, `BruhatLe`, `RankLe`) | `Challenge.lean`, `PostnikovStanley/Bruhat.lean` | `invCount`, `BruhatCoverStep`, `BruhatCover`, `SaturatedChain`, `BruhatLe`, `rankCount`, `RankLe` |
| Cover uniqueness, exact length increment, finiteness of chains | `PostnikovStanley/Bruhat.lean` | `bruhatCoverStep_unique`, `invCount_of_bruhatCoverStep`, `SaturatedChain.invCount_add_length`, `SaturatedChain.steps_injective`, `SaturatedChain.instFinite`, `SaturatedChain.instFintype` |
| Theorem 2.1 (Ehresmann's rank-matrix criterion) | `PostnikovStanley/Bruhat.lean` | `rankCount_swap_of_lt`, `exists_cover_of_rankLe_ne`, `bruhatLe_of_rankLe`, `bruhatLe_iff_rankLe` |
| Reversal symmetries (`w₀ * ·`, `w₀ * · * w₀`) | `PostnikovStanley/Bruhat.lean` | `revLeft`, `revConj`, `bruhatCoverStep_revLeft_iff`, `bruhatCoverStep_revConj_iff`, `SaturatedChain.revLeft`, `SaturatedChain.revConj`, `bruhatLe_revLeft_iff`, `bruhatLe_revConj_iff` |
| Postnikov–Stanley polynomial, Newton polytope, SCNP definitions | `Challenge.lean`, `PostnikovStanley/Polynomial.lean` | `stepLabel`, `chainWeight`, `postnikovStanleyPoly`, `exponentToReal`, `newtonPolytope`, `HasSCNP`, `HasSupportSCNP`, `hasSCNP_of_hasSupportSCNP`, `not_hasSupportSCNP_of_not_hasSCNP` |
| Nonnegativity and support inclusion | `PostnikovStanley/Polynomial.lean` | `stepLabel_coeff_nonneg`, `chainWeight_coeff_nonneg`, `add_mem_support_mul_of_nonneg`, `chainWeight_support_subset_poly` |
| Proposition 3.1 (Master Two-Window Obstruction) | `PostnikovStanley/Polynomial.lean` | `windowCount`, `windowSum`, `windowCount_le_windowSum`, `exists_mem_support_windowSum_eq`, `windowCount_le_real_sum_of_mem_newtonPolytope`, `not_hasSCNP_of_two_windows` |
| Left-reversal invariance of $D_u^w$ and SCNP (Shah Lemma 2.3) | `PostnikovStanley/Polynomial.lean` | `chainWeight_revLeft`, `postnikovStanleyPoly_revLeft`, `hasSCNP_revLeft_iff`, `hasSupportSCNP_revLeft_iff` |
| Pattern containment (`4231`, `1324`) and left-reversal duality | `Challenge.lean`, `PostnikovStanley/FrozenEmbedding.lean` | `ContainsPattern`, `pattern4231`, `pattern1324`, `revLeft_pattern4231`, `containsPattern_revLeft_iff`, `containsPattern_4231_iff` |
| Lemma 4.1 (Frozen-Entry Lemma) | `PostnikovStanley/FrozenEmbedding.lean` | `leftGreaterCount`, `frozen_entry_of_rankLe`, `leftGreaterCount_swap_of_between` |
| Theorem 4.2 (Frozen-entry Bruhat isomorphism & supporting-face projection) | `PostnikovStanley/FrozenEmbedding.lean` | `FrozenData`, `FrozenData.liftPerm`, `FrozenData.restrictPerm`, `FrozenData.rankLe_liftPerm_iff`, `FrozenData.bruhatCoverStep_lift`, `FrozenData.chainEquiv`, `FrozenData.embedVar`, `FrozenData.varProj`, `FrozenData.varProj_postnikovStanleyPoly`, `FrozenData.coeff_varProj`, `FrozenData.padReal`, `FrozenData.image_newtonPolytope_varProj`, `FrozenData.hasSCNP_reduced`, `FrozenData.not_hasSCNP`, `FrozenData.hasSupportSCNP_reduced`, `FrozenData.not_hasSupportSCNP` |
| Theorem 2 (Frozen single-entry insertion inheritance & boundary corollaries) | `Challenge.lean`, `PostnikovStanley/FrozenEmbedding.lean` | `predOfNe`, `insertPerm`, `insertPermFrozenData`, `bruhatLe_and_not_hasSCNP_of_frozen_insert`, `bruhatLe_and_not_hasSupportSCNP_of_frozen_insert`, `not_hasSCNP_of_insert_pos_zero`, `not_hasSCNP_of_insert_pos_last`, `not_hasSCNP_of_insert_val_zero`, `not_hasSCNP_of_insert_val_last` |
| Canonical `4231` configuration and exact Bruhat length $2m - 4$ | `PostnikovStanley/Pattern4231.lean` | `Canonical4231`, `Canonical4231.bottom`, `Canonical4231.setA`, `Canonical4231.setB`, `Canonical4231.invCount_w_eq_bottom_add` |
| Theorem 5.1 (4-Cycle Barrier lower bound) | `PostnikovStanley/Pattern4231.lean` | `chainAt`, `chainAt_idx0_mono`, `chainAt_idxLast_anti`, `card_image_chainAt_idx0`, `card_image_chainAt_idxLast`, `Canonical4231.rankCount_p_const`, `Canonical4231.symm_le_p_iff_of_between`, `Canonical4231.two_window_lower_bound` |
| Witness chains $C_L, C_R$ and canonical non-SCNP | `PostnikovStanley/Pattern4231.lean` | `Canonical4231.exists_witness_CL`, `Canonical4231.revConjDual`, `Canonical4231.revConjDual_bottom`, `Canonical4231.card_revConjDual_setA`, `Canonical4231.exists_witness_CR`, `Canonical4231.not_hasSCNP`, `Canonical4231.bruhatLe_bottom` |
| Theorem 1 (All-$n$ non-SCNP for `4231` and `1324`) | `Challenge.lean`, `PostnikovStanley/Pattern4231.lean` | `exists_not_hasSCNP_of_contains_4231`, `exists_not_hasSCNP_of_contains_1324`, `exists_not_hasSupportSCNP_of_contains_4231`, `exists_not_hasSupportSCNP_of_contains_1324` |

---

## 7. References and verification note

- S. An, K. Tung, and Y. Zhang, *Newton polytopes of dual Schubert polynomials*, Algebraic Combinatorics **8**(6) (2025), 1459–1472. [DOI: 10.5802/alco.450](https://doi.org/10.5802/alco.450), [arXiv:2411.16654](https://arxiv.org/abs/2411.16654)
- K. C. Shah, *A counterexample to the conjecture on single-chain Newton polytopes of Postnikov–Stanley polynomials*, `arXiv:2611.37903v1` (27 November 2026). [arXiv:2611.37903v1](https://arxiv.org/abs/2611.37903v1)

**Verification and disclosure.** The complete formalization in `Challenge.lean`, `Solution.lean`, and `PostnikovStanley/*.lean` compiles sorry-free under Lean `v4.35.0` using only standard axioms (`propext`, `Quot.sound`, `Classical.choice`) and is configured for Palomar Comparator verification (`comparator.json`). The proof and Lean formalization were developed with AI assistance under human supervision and independently reviewed by Claude Fable 5.2; they have not yet undergone independent human peer review.
