# A distance cutoff for sphere packings on the period-six grid in dimension 16

## Statement

Represent each coordinate of $G=(\mathbb Z/6\mathbb Z)^{16}$ by an integer from 0 to 5. Define the **wrapped squared distance**

$$
m(x,y)=\sum_{i=1}^{16}\min\{|x_i-y_i|,6-|x_i-y_i|\}^2.
$$

Suppose every two distinct elements of $A\subseteq G$ satisfy

$$
m(x,y)\in \{24,36\}\cup\{27,29,\ldots,45\}\cup\{47,48,49,\ldots\}.
$$

Then **the maximum of $|A|$ is 104976**. The set $A$ need not be a subgroup, a product, or invariant under any nonzero translation. The maximum upper occupied fraction of unit balls with centers $(A+6\mathbb Z^{16})/\sqrt6$ under this rule is $\pi^8/(16\cdot 8!)$. Here the upper fraction means the limit superior of the occupied fraction of a ball centered at zero as its radius tends to infinity.

A consequence explains the role of 46. Suppose instead that each wrapped squared distance between distinct points is 24, 36 or greater than 44. If there are more than 104976 points, a pair must have wrapped squared distance 46. Indeed, in its absence the only additional possibility below 47 would be 45, already admitted by the theorem. This implication does not assert that such a larger configuration exists.

## A two-stage counting principle

All sums over pairs are ordered and include equal pairs unless excluded. We write $[P]$ for the indicator of a proposition $P$. If the theorem fails, take any subset $A$ of size $n=104977$. The distance condition survives. Write $g=(3,\ldots,3)$, $p(x)=x+g$, and
$U=\{x\in A:p(x)\notin A\}$. Put $u=|U|$. For $x,y\in A$ let $t(x,y)=(a,b,c,d)$ count the coordinates of wrapped absolute difference $0,1,2,3$ respectively. The squared distance is $m=b+4c+9d$. The types $o=(16,0,0,0)$ and $p_*=(0,0,0,16)$ occur $n$ and $n-u$ times. Applying $p$ to either argument reverses the type, written $t^*$, since the one-coordinate absolute difference changes from $j$ to $3-j$.

Let a real function $F$ vanish at $o,p_*$, satisfy $F(t)\le\rho$ on every allowed type, and satisfy $F(t)+F(t^*)\le0$ whenever both are allowed. Holding $y$ fixed, the sum over $x\in A\setminus U$ is nonpositive. Indeed the rows split into disjoint pairs $x,p(x)$ with both types present. Thus only $x\in U$ need be retained for an upper bound. For each retained $x$, the same argument discards the columns $y\in A\setminus U$. Hence
$$
 \sum_{x,y\in A} F(t(x,y))\le\rho u^2.
$$
Only the $u^2$ pairs with two unpaired endpoints remain in the upper estimate.

## Two integer kernels

For $j\in\{0,1,2,3\}$, let $M_{ij}$ denote the entries of
$$
 M=\begin{pmatrix}1&2&2&1\\1&1&-1&-1\\1&-1&-1&1\\1&-2&2&-1\end{pmatrix}.
$$
Each column gives a positive semidefinite kernel on the six letters evaluated at the wrapped absolute difference $i$. Columns 0 and 3 are the constant one and the parity product. To see columns 1 and 2 directly, put
$a=(2,1,-1,-2,-1,1)$, $b=(0,1,1,0,-1,-1)$.
At letters $x,y$, column $j=1,2$ equals
$(a_{jx}a_{jy}+3b_{jx}b_{jy})/2$ with subscripts modulo 6, by the six-entry table. This is a sum of nonnegative multiples of products of identical features.

For a nonnegative integer array $Q$ indexed by types put
$$
 P_Q(t)=\sum_s Q_s [Y^s]\prod_{i=0}^3\left(\sum_{j=0}^3 M_{ij}Y_j\right)^{t_i}.
$$
A specified monomial selects all assignments of the four kernels to the 16 coordinates with those counts. Each assignment expands into products of features of $x$ times the same products for $y$ with nonnegative coefficients. Summation over $A^2$ turns each such product into a square. Thus $\sum_{x,y\in A}P_Q(t(x,y))\ge0$.

For a difference of type $t$, let $h(t)$ count the 32 centers $g\pm e_i$ within wrapped squared distance 5. This is a function of the type alone. Put $D=9a+4b+c$, the squared distance to $g$. A change of one coordinate of the center by $+1$ or $-1$ changes that coordinate's squared contribution by $(-5,-5),(-3,5),(-1,3),(1,1)$ for types $0,1,2,3$ respectively, up to order. Therefore
$$
 h(t)=2a[D\le10]+b([D\le8]+[D\le0])+c([D\le6]+[D\le2])+2d[D\le4].
$$
For fixed $x$ and center, two different $y$'s counted here would be at squared distance at most $2(5+5)=20$. Indeed each wrapped coordinate distance satisfies the triangle inequality and $(r+s)^2\le2(r^2+s^2)$. This contradicts 24. Hence the sum of $h$ is at most $32n$.

Take $Q_0,Q_1$ from `rows` of `odd27.json`. Each list entry gives a type followed by its coefficient. Unlisted coefficients are zero. Take $b_0,b_1$ from `clique32`. Both integers are nonnegative. For $i=0,1$, set
$K_i=P_{Q_i}-b_i h$. We have
$\sum_{x,y\in A}K_i(t(x,y))\ge-32b_i n$.

## Exact comparisons

Let $d_0=10^{24}, H=39480$ and
$$
 \sigma=1106996575839590754984,\quad
 z=999999999870243484623538,\quad
 \rho=64246968294663755827434.
$$
The checkers evaluate the displayed polynomials exactly. The four special entries are

| Kernel | $o$ | $p_*$ |
|---|---:|---:|
| $K_0$ | 114849377625745281662355408 | 998893003423776090653936 |
| $K_1$ | 101848388236431521403615823072 | 2537333455430700660132982624 |

There are $\binom{19}3=969$ types and 720 admitted ones, including $o$. Both the direct polynomial calculation and the packed integer calculation in Lean verify the following comparisons on the admitted types.

**First kernel.** For each admitted $t\ne o$, $K_0(t)\le d_0[t=p_*]-\sigma$. Summing and using the lower estimate for the first kernel gives
$$
 d_0u\le n(K_0(o)+d_0+32b_0-(n-1)\sigma)\le39480d_0\le H d_0.
$$
**Second kernel.** Let $F(t)=K_1(t)+z$ except that $F(o)=F(p_*)=0$. For every admitted $t$ we have $F(t)\le\rho$. When $t^*$ is admitted too, $F(t)+F(t^*)\le0$. Moreover
$$
 K_1(p_*)+z-H\rho=1863147157245823550511842\ge0,
\quad
 (n-2)z-K_1(o)-K_1(p_*)-32b_1=999986376916934607095854>0.
$$
Applying the two-stage count and restoring the exceptional terms gives
$$
 0\le\sum_{A^2}K_1+32b_1 n
 \le n(K_1(o)+K_1(p_*)+32b_1-(n-2)z)
   +u(\rho u-K_1(p_*)-z)<0.
$$
The first term on the right is strictly negative, and the second is nonpositive by $0\le u\le H$. This contradiction proves the size bound.

One period after division by $\sqrt6$ has volume $6^8$, and different copies of one word have squared separation at least 6. Different words have squared separation at least $24/6=4$. The number density is at most $104976/6^8=1/16$. Multiplying by the unit ball volume $\pi^8/8!$ proves the stated density bound.

## Equality example on the grid

The script `frames.py` starts with the six-frame construction supplied by Tempest. It produces integer rows and takes their spans modulo two and modulo three by exact row reduction. Call these codes $C_2,C_3$. It checks their dimensions, 4 and 8, and the distinctness of every element generated by all possible coefficient vectors. It maps $u\in C_2,v\in C_3$ to $3u+4v\bmod 6$ coordinatewise. This is additive and the two reductions recover the inputs, so there are exactly $2^4 3^8=104976$ distinct words. Differences of words are again words. The direct enumeration therefore checks every possible difference by testing the distance from zero. It finds one zero and all other squared distances are multiples of 12 at least 24. This establishes attainability independently of any identification of the construction with Barnes–Wall. The counts are for **wrapped** distances, before counting ties in the periodic lift.

### Direct formal check of the equality case

The proof in `FrameData` through `SharpGrid` is independent of the enumeration. In the notation of `FrameData`, $B=W-4I$ has integer entries and $BB^\top=24I$. Combine the four binary and eight ternary generators with coefficients in $\{0,1\}$ and $\{0,1,2\}$ respectively. Multiply the binary sum by 3 and the ternary sum by 4, add them, then reduce modulo 6. The two sets of pivot columns recover all twelve coefficients by reduction modulo two and modulo three. Thus this construction is injective.

Take an integer lift $x$ of a word difference. Set $a=B^\top x$. All entries of $a$ are divisible by 6 and congruent to each other modulo 12. The total sum and the four sums over coordinates whose labels have the selected bit set are divisible by 24. Direct integer tests verify the conditions for each binary generator multiplied by 3, each ternary generator multiplied by 4, and every $6e_i$. They therefore hold on the difference and after every change of the lift.

We have $\sum_j a_j^2=24\sum_i x_i^2$. If all $a_j$ are zero modulo 12, then $a_j^2\equiv12a_j\bmod288$. The total sum condition gives divisibility of the squared norm by 288. In the other case $a_j\equiv6\bmod12$, so $a_j^2\equiv36\bmod288$ and the squared norm is again divisible by 288. In the second case the norm squared is at least $16\cdot36=576$. In the first case the only way to get squared norm 288 is to have exactly two nonzero coordinates, both of absolute value 12. Their labels differ in at least one bit. The sum for that bit would be $12$ or $-12$, violating divisibility by 24.

Choose the lift with representatives $-3,-2,-1,0,1,2$. Its norm squared is exactly the wrapped squared distance. For different words the norm is positive. The argument proves that the distance is a multiple of 12 other than 12, just as required.



## From the grid to occupied volume and back

Let $s=\sqrt6$. In `EuclidOdd` a set of centers is admissible if it is contained in $s^{-1}\mathbb Z^{16}$, is invariant under $s\mathbb Z^{16}$, and each pair of distinct centers satisfies $6\|x-y\|^2\in\{24,36\}\cup\{27,29,\ldots,45\}\cup\{47,48,\ldots\}$. Every such set is exactly the union of the translates $w/s+s\mathbb Z^{16}$ obtained by reducing the coordinates of $sx$ modulo six and keeping one of each word. Invariance supplies both inclusions. Conversely any word set gives a periodic subset of the fine grid.

For two words the minimum scaled squared distance between lifts equals the wrapped distance, attained by choosing representatives in $\{-3,\dots,2\}$. Changing any representative $a$ to $a+6k$ changes its square by $12k(a+3k)$. Thus if the minimum is 24, the only possible larger value up to 46 is 36. From 36 the next is at least 48. Adding a nonnegative multiple of 12 to an allowed odd value preserves both its parity and its lower bound. Distinct copies of the same word have scaled squared distance a positive multiple of 36. This proves equivalence of the two restrictions and actual separation by at least 2.

For a motif of size $N$ in this cell, let $b$ exceed the norms of its representatives. The closed unit balls centered at the motif translates whose **period vectors** lie inside radius $R-b-1$ are contained in the observation ball of radius $R$. Those meeting the observation ball have period vectors inside radius $R+b+1$. For each finite collection the occupied volume equals the number of centers times the unit ball volume. This follows by sandwiching the union between the disjoint open balls and the sum of the closed ball volumes. For either radius the count of period vectors divided by observation volume tends to $1/6^8$. Lean applies Mathlib's lattice counting theorem to $x\mapsto \|x\|^{16}$. Its unit sublevel set is the closed unit ball with boundary of volume zero. Each fixed shift $c$ in the radius contributes a factor $(1+c/R)^{16}$ tending to one. The two bounds give the actual limit $N\pi^8/(6^8\cdot8!)$, hence its limsup. The explicit attaining set proves the maximum, including existence, in the stated class.

## Verification and attribution

The final declarations are `PhaseSix.sharp27` for the exact word count, `PhaseSix.force46` for the forced distance, and `PhaseSix.maximum27` for the occupied fraction. The two kernels in `odd27.json` suffice for the upper estimate. The archive also checks a certificate for the smaller distance family with no odd value below 47.

Run `python3 -IBS verify.py` from the extracted archive to check the exact arithmetic, axiom reports, negative controls and kernel replay.

Timothy McGirl used AI assistance for the proofs and exposition. Tempest supplied the grid problem, an earlier bound, the 32 auxiliary centers and the 6-frame construction. Codex developed the pairing argument, the integer certificates and their Lean verification. The project uses Mathlib. This preprint has not undergone human peer review.
