# Linear growth of the one-deletion constant

For every $n\ge 2$, the bounds in [Solution.lean](../Solution.lean) give

$$
\frac{3}{10}\,n< C(n)\le 21.5\,n-0.8.
$$

All lower witnesses use binary variables. We get $C(2)>2.852$, $C(3)>3.911$ and $C(n)>\max(4.172,3n/10)$ for $n\ge4$. The smallest size separated from two in this submission is 46, since $C(2)\le13.96<13.965<C(46)$. For $n\ge47$ the linear lower bound alone separates $C(n)$ from $C(2)$.

For every $n\ge2$, one binary law gives the linear lower bound together with an **absolute gap** in bits, $T(p)>1/7$ and $n\tau(p)<0.505$. In particular, for any $c$ and any $\varepsilon>0$, one binary law satisfies all three inequalities

$$
\tau(p)<\varepsilon,\qquad T(p)>1/7,\qquad T(p)>c\tau(p).
$$

Here $C(n)$ denotes the best factor in $T(p)\le C(n)\tau(p)$, uniformly over all finite alphabets. The formal statements use `UpperAt` and `LowerAt`, so they also cover the case $\tau(p)=0$ without a division. The coefficients leave room for improvement. The exponent is exact.

| Theorem in the `Solution` namespace | Conclusion |
| --- | --- |
| `binary_gap` and `linear_lower` | A binary law simultaneously gives the linear factor and the two absolute score estimates. |
| `all_budget_lower` | For $1\le m\le n$ a binary law gives $T_m(p)>\frac{3n}{49m}\tau_m(p)$. |
| `all_budget_unbounded_of_vanishing_ratio` | If $\inf_{n\ge2}m(n)/n=0$, every uniform factor fails on a binary law. |
| `arbitrary_gap` | The deterministic cost can exceed one seventh of a bit for arbitrarily small stochastic cost. |
| `Replicas.finite_upper` | The finer coefficient $1+21.5n-2.4n/(n+1)$ holds for $n\ge3$. |
| `linear_upper` | The bound $21.5n-0.8$ holds for all the laws in the challenge. |
| `exponent_le_one` | Any strictly positive coefficient in `GrowsAt` requires exponent at most one. |
| `growth_iff` | For $0<c\le 3/10$, `GrowsAt c e` holds exactly when $e\le1$. |
| `optimal_exponent` | The greatest real exponent admitting any positive coefficient is one. |
| `growth` and `resolution` | The advertised growth claim and `Unbounded`. |
| `FiniteLaw.witness` | Score bounds from tables of integer weights, valid after appending constant coordinates. |
| `combined_lower` | The maximum of the linear and four-bit bounds for $n\ge4$. |
| `lower_46`, `upper_46` and `beyond_two` | $13.965<C(46)\le232098/235$ and $C(n)>13.965$ for all $n\ge46$. |
| `lower_64` and `upper_64` | The general estimates give $19.395<C(64)\le446757/325$. |
| `upper_2`, `upper_3` and `upper_4` | The two-variable bridge gives $C(2)\le13.96$. The general estimate gives $C(3)\le63.7$ and $C(4)\le85.08$. |

## Scores and proof outline

Let $X$ have joint law $p$, and let $X_{-i}$ be the word with coordinate $i$ omitted. Given any finite label $A$, its conditional total correlation and score are

$$
\begin{aligned}
\operatorname{TC}(X\mid A)&=\sum_i H(X_i\mid A)-H(X\mid A),\\
s(A)&=\operatorname{TC}(X\mid A)+\max_i I(A;X_i\mid X_{-i}).
\end{aligned}
$$

The stochastic score $\tau(p)$ is the infimum of $s(A)$ over all joint laws with the given marginal $p$. The deterministic score $T(p)$ restricts to $A=g(X)$. In that case the recovery term becomes $\max_i H(g(X)\mid X_{-i})$. These are the [challenge definitions](../Challenge/A2.lean.in). Entropies are in bits unless stated otherwise.

In the [large-dimensional example](#lower-bound-by-a-quadratic-log-density) the bits are independent given a stochastic label. Deleting one bit barely changes the distribution of that label, so the recovery charge is of order $1/n$. A deterministic label partitions the same cube. If the label rarely changes along edges then, on average, its cells leave many bits nearly unbiased. The quadratic term in the log density keeps those bits dependent inside a cell. The walk estimate makes that tradeoff quantitative. The [small examples](#small-binary-laws) use the same two parts of the score directly.

For the [general upper bound](#upper-bound-from-entropy-inequalities-on-the-posterior-pair) we start from an arbitrary stochastic label. The conditional total correlation and the recovery charges control the cost of replacing it by a deterministic code. A second sample from the same posterior connects this replacement to a two-variable optimization problem. An entropy inequality for the optimal components lets us sum the estimates across coordinates by the chain rule. Thus the cost grows by at most one factor of $n$. The [two-variable upper bound](#two-variable-upper-bound) also uses the exponential race and gives a sharper coefficient at $n=2$.

The challenge format has a field for a general lower growth rate and fields for fixed-size upper bounds. The proof of `growth` uses `growth_iff`, which includes the general upper bound in the dependency chain of a checked claim.

## Lower bound by a quadratic log density

Identify binary variables with spins in $\{-1,1\}$. Write $S(x)=\sum_i x_i$. For $n$ visible spins and $m=10^6 n^2$ hidden spins set $g=\sqrt{7/(10nm)}$. Use the finite joint law

$$
\mathbb P(X=x,Y=y)=\frac{\exp(g S(x)S(y))}{Z},\qquad
p(x)=\frac{(2\cosh(g S(x)))^m}{Z}.
$$

Each layer is a product conditional on the other. The proof uses nats in the estimates below and converts the challenge scores by multiplying by $\log 2$.

### Predicting the latent

Write $S=S(X)$, $T=S(Y)$ and $a=0.7/n$. The hidden posterior given $X$ is a product in field $gS$. After deleting visible spin $i$, use the product in field $g(1+a)(S-X_i)$ as the predictor. Since the second derivative of $\log\cosh$ is at most one, the divergence between two single-spin channels is bounded by half the squared difference of their fields. Conditional mutual information is at most the average divergence to any predictor based on the survivors. Thus

$$
(\log 2)\tau(p)\le\frac{7}{20n}\mathbb E\big[((1+a)X_i-aS)^2\big],
$$

where the expectation of the square is the same for all $i$. See [Scalar](Field/Scalar.lean), [Predict](Field/Predict.lean) and [Model](Field/Model.lean).

To evaluate the right side, let $V=\mathbb E S^2/n$ and $\beta=\mathbb E\tanh^2(gT)$. Conditional independence given $Y$ gives $\mathbb E X_i X_j=\beta$ for distinct $i,j$. Hence $\mathbb E X_i S=V=1+(n-1)\beta$. We claim

$$
(0.0900014n+0.9099986)V\ge0.3n+0.7.
$$

Indeed, expanding the nonnegative mean square of $\tanh(gT)-gT$ and conditioning in both orders gives

$$
n\beta\ge 2m\mathbb E[gS\tanh(gS)]-ng^2\mathbb E T^2.
$$

The inequalities $\tanh^2 z\le z\tanh z\le z^2\le(1+z^2)\tanh^2z$ and $(gS)^2\le10^{-6}$ imply $\mathbb E[gS\tanh(gS)]\ge0.999999g^2nV$. Also $\mathbb E T^2\le m(1+mg^2nV)$ by the hidden-layer second moment. Since $nmg^2=0.7$, we have $n\beta\ge 0.9099986V-0.7$, proving the claim.

The prediction error is $(1+a)^2-a(1.3+2a)V$. Substitution bounds it by $1-0.741/n$ for $n\ge13$, by $1-1.26/46$ at $n=46$ and by $1-1.352/64$ at $n=64$. See [Magnetization](Field/Magnetization.lean), [Correlation](Field/Correlation.lean) and [Refine](Field/Refine.lean).

### Biases inside code cells

Fix any deterministic code $U$. Write $R$ for the conditional law of $X$ in a cell of positive mass, $Q=\prod_i R_i$ and $B=\sum_i|\mathbb E_R X_i|$. Let $r$ be the worst recovery entropy of the code in **bits**. The key estimate is

$$
\mathbb E_{\rm cells} B\le (10/3)nr.
$$

For each label $u$ allow an odd test $f_u$ on the cube that changes by at most two along every edge. Let $M$ be the supremum of $\mathbb E f_U(X)$ over such families. It is finite since the path from $x$ to $-x$ has length $n$.

Let $K_i$ resample coordinate $i$ conditional on all others. Changing a different bit changes this conditional probability by at most $mg^2=7/(10n)$. This follows from a second difference of $\log\cosh$ and the derivative bound for the logistic function. Consequently $\sum_i K_i f_u$ changes by at most $2(n-3/10)$ on an edge. It remains odd by the global spin symmetry.

On any pair differing at site $i$, replacing $f_U$ by $K_i f_U$ with the label held fixed has zero average cost if the labels agree. If they differ, the drop in the conditional mean is at most $4t(1-t)$, where $t,1-t$ are the conditional weights. This is at most the binary entropy in bits, paid in full by the code. Summing gives

$$
nM\le(n-3/10)M+nr.
$$

Taking $f_u(x)=\sum_i x_i\operatorname{sgn}(\mathbb E[X_i\mid U=u])$ with sign $+1$ at zero proves the estimate. See [Flip](Field/Flip.lean), [Influence](Field/Influence.lean), [Heat](Field/Heat.lean), [BitEntropy](Field/BitEntropy.lean), [Boundary](Field/Boundary.lean), [Transport](Field/Transport.lean) and [Budget](Field/Budget.lean).

### Opposite corners of a subcube

On the support of $R$, restriction to its cell multiplies $p$ by a constant. Replacing $\log\cosh v$ by $v^2/2$ incurs error at most $v^4/4$. Thus on this support, with $a=1.11$,

$$
L(x)=\log\frac{R(x)}{aQ(x)}
=C-\sum_i\log R_i(x_i)+\frac{7}{20n} S(x)^2+e(x),
\qquad |e(x)|\le10^{-6}.
$$

Consider $h(z)=1+(z-1)e^z$. Put $H(x)=h(L(x))$ where $R(x)>0$, and $H(x)=1$ elsewhere. Then

$$
D(R\Vert Q)=a\mathbb E_Q H+\log a+1-a.
$$

To sample $Q$, independently choose at each coordinate either its favored sign with probability $|\mathbb E_R X_i|$ or a fair sign with the remaining probability. Conditional on this mask we have a uniform subcube with $k$ free signs. The mean of $k$ is $n-B$.

Pair any corner $x$ with its opposite $x'$ on this subcube. Write $J$ for the sum of the free signs at $x$ and $M$ for the sum of the fixed signs. The two total spins are $M+J$ and $M-J$. For a mask-dependent intercept $c$ and $s=7J^2/(20n)$, the two log likelihoods are

$$
c+s+v+\epsilon_1,\qquad c+s-v+\epsilon_2,\qquad
v=\sum_{i\ {\rm free}}\left(\frac{7M}{10n}-\frac12\log\frac{R_i(+1)}{R_i(-1)}\right)x_i.
$$

Each formula holds when its corner is present. We have shifted $c$ by $-10^{-6}$ so that both errors lie between zero and $2\cdot10^{-6}$. See [Mask](Field/Mask.lean), [Subcube](Field/Subcube.lean) and [Likelihood](Field/Likelihood.lean).

### Using the linear part of the log likelihood

Let $A$ be the sum of squares of the coefficients in $v$. Then $\mathbb E v^2=A$ and $\mathbb E v^4\le3A^2$ by expanding one variable at a time. We will lower bound the paired cost $(H(x)+H(x'))/2$ by a function $F_c(s)$ of the squared walk plus a correction depending on $v$, up to an error of $10^{-6}$. Denote a lower bound on the mean correction by $q$.

With both corners present, the errors cost at most $10^{-6}$ since $h'(z)=ze^z\ge-0.368$. At $z=c+s\ge-1$ we have

$$
\frac{h(z+v)+h(z-v)}{2}-h(z)
=e^z[(z-1)(\cosh v-1)+v\sinh v]
\ge e^z(z+1)(\cosh v-1).
$$

The last step follows by differentiation from $\tanh v\le v$ for $v\ge0$. For $z<-1$ one still has a bound of $h(-1)$ by monotonicity on the negative half-line and the midpoint inequality at $-1$. When either corner is missing the paired cost is at least $1/2$. Thus the bound

$$
F_c(s)=\min(1/2,h(\max(-1,\min(c,0)+s))),\qquad q=0
$$

works without assumptions. Use this estimate for $c\le-0.63$ and when the fraction $u=k/n$ of free signs is at most $3/4$. See [Loss](Field/Loss.lean) and [Curve](Field/Curve.lean).

Suppose $c\ge -0.63$ and put $c_0=\min(c,0)$, $r=\exp(c_0+0.4)-1$ and $K=0.201+0.536r$. By [Tilt](Field/Tilt.lean),

$$
-0.21\le r\le0.5,\qquad
0\le K+0.42s\le e^{c+s}(1+c+s)/2.
$$

When both corners are present, this gives the lower bound $h(c_0+s)+(K+0.42s)v^2$ up to the same tiny error.

* For $A\ge0.26$ set $w=\sqrt{0.26/A}\,v$. Use the correction $K(w^2-w^4/1.56)$, which is at most both $Kv^2$ and $0.39K$. Its expectation is at least $q=0.13K$. Take $F_c(s)=\min(h(c_0+s),1/2-0.39K)$.
* On each remaining band $A\in[L,U]$ use the correction $P(v)=av^2-bv^4$, with $b=a/(3(L+U))$. Its mean is at least $q=aL-3bL^2$ because $aA-3bA^2$ takes the same value at both endpoints. Write $M=a^2/(4b)$ for the maximum of $P$.

The seven bands use the following parameters in [Band](Field/Band.lean) and [Regimes](Field/Regimes.lean).

| $[L,U]$ | $a$ | $\lambda$ | $\mu$ |
| --- | ---: | ---: | ---: |
| $[0,0.02]$ | 0.36 | 0.536 | 0.42 |
| $[0.02,0.04]$ | 0.37 | 0.536 | 0.42 |
| $[0.04,0.06]$ | 0.36 | 0.536 | 0.42 |
| $[0.06,0.09]$ | 0.34 | 0.536 | 0.42 |
| $[0.09,0.14]$ | 0.325 | 0.536 | 0.42 |
| $[0.14,0.20]$ | 0.30 | 0.50 | 0.32 |
| $[0.20,0.26]$ | 0.255 | 0.35 | 0.20 |

Consider the slopes $m=0,0.17,0.35,0.58,0.84$. For each one [Tangent](Field/Tangent.lean) verifies a rational intercept $\alpha_m$ with

$$
\alpha_m+m(x-v)+P(v)\le (1+h(x))/2
$$

for every $x,v$. The proof uses a Taylor lower bound on $h$ and completes squares for the quartic. For the flat line $\alpha_0=1/2-M$. Define

$$
R(s)=\max_m\left(\alpha_m+m(s+r-0.4-\tfrac23r^2)\right),\qquad
C=1-M,\qquad B(s)=\min(C,R(s)).
$$

With just one corner present, choose the sign of $v$ so that its log likelihood $x$ satisfies $x\ge c_0+s+v$. Then $\log(1+r)\ge r-2r^2/3$ shows that $R(s)+P(v)$ is paid by this pair. With neither corner present, $C+P(v)\le1$ suffices.

To combine these estimates, put $t=\min(s,0.35u)$, $K'=0.08844+\lambda(r+0.21)+\mu t$ and $D=(K'-a)^2/(4b)$. Then $K'\le K+0.42s$. Take

$$
F_c(s)=
\begin{cases}
h(c_0+s)-D & h(c_0+s)\le B(s),\\
B(s) & h(c_0+s)>B(s).
\end{cases}
$$

In the first case, $P(v)-D\le K'v^2$ by completing a square. In the second case, $B(s)\ge0.3$ forces $c_0+s>0.6$ since $h\le0.3$ on $[-1,0.6]$. Thus $K+0.42s\ge a$, so the full correction is affordable even when both corners are present. See [LinearForm](Field/LinearForm.lean) for the moment estimates and [Bonus](Field/Bonus.lean) for the paired bounds.

### A uniform finite walk estimate

For $n\ge13$, $u=k/n\ge7/15$ and $c\ge-0.96u$, [Price](Field/Stein/Price.lean) proves

$$
\mathbb E F_c(7J^2/(20n))\ge 0.09972-0.0704/n-0.187(1-u)-q.
$$

When $u<7/15$ the desired bound before subtracting $q$ is negative, so use nonnegativity of the paired cost. For $c\le-0.96u$ use the unconditional estimate with $h(-1)\ge0.264$, the slope bound and $\mathbb E J^2=k$. In the remaining cases clip $c$ to zero from above. Set $b=1/\sqrt{k}$, $d=b^2$ and $Y=bJ$. Flipping a single spin gives the identity in [Walk](Field/Stein/Walk.lean)

$$
\mathbb E Lf(Y)=0,\qquad
Lf(y)=\frac{(1-by)f(y+b)-(1+by)f(y-b)}{2b}
$$

for any function on the edge midpoints. The two coefficients $1\pm by$ are nonnegative on the support.

Let $s=0.35uy^2$ and $T_0=0.09972-0.0704ud-0.187(1-u)-q$. We seek an odd function $f$ satisfying $T_0\le F_c(s)+Lf(y)$. In each of the seven bands use three formulas.

* On the central interval $h(c+s)\le B(s)$ use an odd polynomial $f_i$. Here the test must pay the penalty $D$.
* In the middle, where $h(c+s)>B(s)$ and $R(s)<C$, use a second odd polynomial $f_m$. Divide the interval into sectors in $y^2$ and select a single line under $R(s)$ in each sector. The breakpoints in [Domains](Field/Stein/Domains.lean) are the same at both interpolation endpoints.
* On the tails use $f_o=(C-T_0)M_6$, where $C-T_0\ge0$ and $M_6$ is the sixth convergent of the continued fraction for the discrete Mills ratio. Its partial denominators are $y$ and partial numerators $j(1+jd)$ for $j=1,\ldots,5$ after the initial numerator 1. [Tail](Field/Stein/Tail.lean) verifies that $1+LM_6$ has numerator $720\prod_{j=1}^6(1+jd)$ over a positive denominator.

For the unconditional and high variance bounds, take the constant ceiling as $C$, set $D=0$, and use the tail formula for $f_m$ too. By [Active](Field/Stein/Active.lean) the first interval is central since outside the small region $c+s\le0.6$ the derivative of $h$ exceeds all five slopes. The second switch uses the monotonicity of $R$. In each splice check that the inner test is below the outer one at every possible positive crossing midpoint. At $y\ge0$ inside the transition only the right edge can change formula, making the difference larger. Outside, only the left edge can change, again making the difference larger. Oddness handles the negative side. See [Splice](Field/Stein/Splice.lean) and [Barrier](Field/Stein/Barrier.lean).

For the center put $z=y^2$ and $r=\exp(c+0.4)-1$. Use $w=0.661$ on $[7/15,3/4]$ and $w=0.96$ on $[3/4,1]$ except in the first variance band, which uses $0.95$ on this upper interval. Concavity of $1-h$ on $[-1,\infty)$ gives an upper tangent at $c+0.35wz$. Write $s'=0.35wz$, $t=s'-0.4$, $v=0.35(w-u)z$. Using $(1+r)\log(1+r)\ge r+0.4r^2$ gives

$$
1-h(c+0.35uz)\le e^t\big[1-t+vt+r(v-t+vt)-0.4(1-v)r^2\big].
$$

In the central interval the bracket is nonnegative. Replace $e^t$ by its upper bound $0.670321(\sum_{i=0}^7(s')^i/i! + 1.67(s')^8/8!)$ from [Scalar](Field/Stein/Scalar.lean). This gives a polynomial quadratic in $r$ and affine in $u$. The only nonlinear dependence on $u$ in the central bound comes from $D$, a convex quadratic. Thus endpoint tests interpolate by [Blend](Field/Stein/Blend.lean) and [Endpoints](Field/Stein/Endpoints.lean).

The four tables [A](Field/Stein/TableA.lean), [B](Field/Stein/TableB.lean), [C](Field/Stein/TableC.lean) and [D](Field/Stein/TableD.lean) give twenty certificates. Each polynomial has the form $y(P(z,r)+dQ(z,r))$. We chose coefficients by numerical conic optimization. The kernel verifies the rational certificates independently. [Operator](Field/Stein/Operator.lean) separates the two terms of $f(y+b)$ proportional to $y$ and $b$, with polynomial coefficients in $z,d,r$. This computes $Lf$ and reduces all the remaining inequalities to polynomial nonnegativity.

[Intervals](Field/Stein/Intervals.lean) checks all prefix sums of the coefficients in $7d$ for $u\in[7/15,3/4]$ and $10d$ for $u\in[3/4,1]$. The respective lower bounds $k\ge7$ and $k\ge10$ allow summation by parts on $[0,1]$. To check a prefix sum on $z\in[A/10,B/10)$ put $z=(A+Bx)/(10+10x)$ for $x\ge0$ and clear the denominator. Each coefficient in $x$ is a quadratic in $r$. [Check](Field/Stein/Check.lean) and [Middle](Field/Stein/Middle.lean) use exact integer arithmetic. The test accepts either a globally nonnegative quadratic or one with nonnegative coefficients after a second interval substitution. The ranges are $[-1,0.5]$ for the lower interval of $u$, and $[-1,-0.205]$ for $c\le-0.63$ or $[-0.21,0.5]$ otherwise on the upper interval.

Averaging the masks in [Test](Field/Test.lean) and using $\log(1.11)\ge0.10436$ yields

$$
0.10504809 n-0.078144\le0.20757 B+nD(R\Vert Q).
$$

Average over cells and use $0.20757\cdot10/3<\log 2$ to absorb the bias term in the recovery cost. [Estimate](Field/Estimate.lean) yields $(\log 2)T(p)\ge0.10504809-0.078144/n$. At $n=13$ the right side is already larger than $(\log 2)/7$ and it increases with $n$. The predictor gives $n\tau(p)\le 0.35/(\log 2)<0.505$ bits, and retaining its $1-0.741/n$ factor gives $C(n)>3n/10$ for $n\ge13$. The sharper prediction estimates at 46 and 64 give $C(46)>13.965$ and $C(64)>19.395$. The finite tables below cover dimensions 2 through 12.

## Small binary laws

One argument covers all four examples, including their extensions with any number of extra zero coordinates. The [numerical lab](../lab/README.md) motivated the search for good examples. Each linked file gives a complete table of binary words and joint masses in millionths. Here $T$ and $\tau$ use bits. In the first three rows, multiplying the last column by $2.852$, $3.911$ and $4.172$, respectively, gives strictly less than the preceding column.

| Active bits | Words | Latent values | Masks | $T$ at least | $\tau$ at most |
| ---: | ---: | ---: | ---: | ---: | ---: |
| [2](FiniteLaw/Two.lean) | 4 | 2 | 8 | 0.488064 | 0.171121 |
| [3](FiniteLaw/Three.lean) | 8 | 2 | 128 | 0.444553 | 0.113660 |
| [4](FiniteLaw/Four.lean) | 9 | 2 | 256 | 0.410229 | 0.098319 |
| [5](FiniteLaw/Diluted.lean) | 6 | 3 | 32 | 0.151400 | 0.039500 |

### One cell suffices

Index the rows by $s$, and write $X(s)$ for the corresponding word. Column $q_j(s)$ gives the joint weight of row $s$ and latent value $j$. The row weights are $p=\sum_j q_j$, with total $M=10^6$. For a function $f$ of the row write

$$
H_f(w)=\sum_{s:w_s>0} w_s\log_2\frac{\sum_r w_r}{\sum_{r:f(r)=f(s)} w_r}.
$$

This is the entropy of the image under $f$, weighted by the total mass. Write $E_i$ for the word with bit $i$ replaced by zero, $D(w)=\sum_i H_{X_i}(w)-H_X(w)$ and $L_i(w)=H_X(w)-H_{E_i}(w)$.

Given any deterministic code, let $F$ indicate membership in the cell containing row zero. Discard the nonnegative contributions of all other cells to conditional total correlation. Since $F$ is a function of the code, recovering $F$ costs at most as much as recovering the code. Consequently, for any deletion $i$, the code score times $M$ is at least

$$
D(pF)+H_{(F,E_i)}(p)-H_{E_i}(p).
$$

For $m$ rows we need only $2^{m-1}$ masks $F$ containing the first row. Each mask can use a different $i$. This proves a bound for every deterministic code, with no restriction on the number of labels. See [Anchor](FiniteLaw/Anchor.lean).

For the stochastic score, [Columns](FiniteLaw/Columns.lean) uses the normalized columns as components, with priors given by their column sums divided by $M$. For every deletion we check the upper bound, again scaled by $M$, on

$$
\sum_j D(q_j)+L_i(p)-\sum_j L_i(q_j).
$$

Deleting an extra zero coordinate costs only $\sum_j D(q_j)$ in the same units. See [Padding](FiniteLaw/Padding.lean) and [Scale](FiniteLaw/Scale.lean).

### Entropy comparisons in the kernel

[Log](FiniteLaw/Log.lean) encloses $2^{22}\log_2(x/y)$ with integers. First multiply both counts by $2^{30}$ to reduce rounding error. For either scaled count $x$, choose $b$ with $2^b\le x$ and put $z=\lfloor x^2/2^b\rfloor$. Then

$$
b+\log_2 z\le 2\log_2 x\le b+\log_2(z+1).
$$

Repeat on the appropriate integer for each side, using the integer part of the binary logarithm and its successor as the final bounds. Subtract the two enclosures with opposite endpoints. [Entropy](FiniteLaw/Entropy.lean) and [Scores](FiniteLaw/Scores.lean) propagate the bounds to the two score expressions. [Check](FiniteLaw/Check.lean) proves that the resulting finite test implies both inequalities for the original challenge scores. The kernel evaluates the integer tests for each table.

[Examples](FiniteLaw/Examples.lean) uses the fourth law for the absolute gap in dimensions 5 through 12. It assigns probability $0.659999$ to the word $00011$ in a separate latent component. All other words end in $00$. The score estimates give $n\tau(p)\le12(0.0395)=0.474$ and $T(p)\ge0.1514>\max(1/7,0.3\cdot0.474)$. For the stronger fixed lower bound $C(n)>4.172$ in these same dimensions use the padded four-bit law.

## Every positive deletion budget

[AllBudgets](Field/AllBudgets.lean) proves `Solution.all_budget_lower` for $n\ge2$ and $1\le m\le n$, where $T_m$ and $\tau_m$ maximize the recovery charge over all sets of $m$ deletions. Enlarging a deletion set can only increase a fixed code's conditional entropy. Taking maxima and then infima gives $T_1\le T_m$. A deterministic code is a feasible latent, so $\tau_m\le T_m$. For $2\le n\le12$, use the positive $T_1$ from [`binary_gap`](Field/BinaryGap.lean) and $3n/(49m)<1$.

For $n\ge13$ write $M$ for the hidden layer size in the spin model. Use the same parameters $10nMg^2=7$, $M\ge10^6n^2$ and the same deterministic estimate $T_1>1/7$. If $S_X,S_Y$ are the spin sums and $\beta=\mathbb E[\tanh^2(gS_Y)]$, conditioning on each layer in turn gives

$$
n\beta\le g\,\mathbb E[S_X S_Y]\le Mg^2\,\mathbb E[S_X^2]
=\frac7{10}\bigl(1+(n-1)\beta\bigr).
$$

Thus $\beta\le7/(3n+7)$. Given $Y$, the observed bits are independent, and each has conditional entropy at least $1-\beta$ bits on average by $h_2(u)\ge4u(1-u)$. For $|D|=m$, $H(X_D\mid X_{-D})\le m$, so the latent $Y$ has zero conditional total correlation and recovery charge at most $m\beta$. Consequently

$$
\frac{3n}{49m}\tau_m(p)\le\frac{3n}{7(3n+7)}<\frac17<T_1(p)\le T_m(p).
$$

The strict witness inequality avoids dividing by $\tau_m$. If $\inf_{n\ge2}m(n)/n=0$, for any real $c$ choose $n$ with $m(n)/n<3/(49(|c|+1))$. Nonnegativity of $\tau_m$ then gives $c\tau_m(p)<T_m(p)$, as formalized in `Solution.all_budget_unbounded_of_vanishing_ratio`.

## Two-variable upper bound

For a finite law of $(X,Y)$ let $T_+$ and $\tau_+$ use the **sum** of the two recovery charges. [Pair](Pair.lean) proves

$$
T_+\le K\tau_+,\qquad K=349/50=6.98.
$$

We adapted [Alexis Olson’s proof of the factor 6.9995](https://github.com/AlexisOlson/natural-latents/tree/f67a1a5f622dfa91f3a147db5c95fa2cf4c8591c) to the challenge’s pinned definitions. See the [port notes](Olson/README.md), [license](Olson/LICENSE) and [credits](Olson/NOTICE). The argument bounds the cost of an exponential race by information terms and the probability of posterior disagreement. It then controls this probability by studying pairs of components of an optimal latent.

To reach 6.98, [Certificate](Olson/PairCharge/Certificate.lean) changes the correction slope to $(17-33s)/25$ at separation $s$. For $0\le s\le 2$ it proves the cubic estimate

$$
0.1012s+0.019s^2+0.009s^3
\le 0.09\left[-2\log(1-9s/16+3s^2/64)\right].
$$

After multiplying by the positive argument of the logarithm, the derivative of the difference has a certificate consisting of squares and positive terms. On $[0,1]$ the complementary estimate reduces to three quintics. The verification writes each as a sum of a positive constant and nonnegative multiples of products of $s$, $1-s$ and squares. The interpolation in the quartic ratio is exact. For $s\ge1$ the cubic alone suffices. [PairCharge](Olson/PairCharge.lean) gives the revised parameters $\beta=0.09$, $\gamma=187/1600$. For the sum estimate [Pricing](Olson/Pricing.lean) uses race exponent $4.682$ and price cap $0.1974$. The two coefficients in the final bound are $1+3(0.1974)(1+2\beta)/\gamma$ and $(3(4.682)-1)/2+3(0.1974)\beta/\gamma$, both below $6.98$.

We use the pinned reduction from general to connected supports. [Two](Two.lean) converts a length-two word to an ordered pair. A deterministic code has maximum at most the sum, and a stochastic latent has sum at most twice the maximum. Applying these inequalities to the two infima gives $C(2)\le 2K=13.96$.

## Upper bound from entropy inequalities on the posterior pair

For a latent $A$ write $t=\operatorname{TC}(X\mid A)$ and $r=\max_i I(A;X_i\mid X_{-i})$. Draw $B$ independently from the posterior of $A$ given $X$. The replica defect satisfies

$$
\Delta=I(B;X\mid A)=I(A;X\mid B)\le(n-1)t+nr.
$$

[Replica](Replica.lean) expands the left side by dual total correlation. The dual total correlation given $A$ is at most $(n-1)t$, and the one given $(A,B)$ is nonnegative. Each remaining coordinate entropy drops by at most $r$ by conditional independence of $A,B$ given $X$.

### A label for the posterior pair

For the pair $(X,A)$ the candidate latent $B$ has sum score $2\Delta$ by conditional independence and exchangeability. Take an optimal latent $U$ for this pair and set

$$
M=I(X;A\mid U),\qquad J_1=I(U;X\mid A),\qquad J_2=I(U;A\mid X).
$$

Thus $M+J_1+J_2\le2\Delta$. First assume the support of the pair is connected. We use the optimal latent from [Setup](Olson/Setup.lean). Each component, the law of $(X,A)$ conditional on $U=u$, is a contact for the same dual problem. This gives two useful properties. The first controls the coordinate entropies inside a component. The second controls the cost of choosing a component by a shared exponential race.

### Entropy inside a component

Fix a component and let $V$ be any function of $X$, such as a prefix of the word. The contact inequality in the pinned library implies

$$
\mathbb E[f(V)g(A)]
\le (\mathbb E f(V)^{3/2})^{2/3}(\mathbb E g(A)^{3/2})^{2/3}
$$

for any nonnegative $f,g$. Denote the law of $(V,A)$ in this component by $P$. For a second law $Q$ absolutely continuous with respect to $P$, take $f=(Q_V/P_V)^{2/3}$ and $g=(Q_A/P_A)^{2/3}$. Then $Pfg$ has total mass at most one. Comparing $Q$ with this subprobability gives

$$
2D(Q_V\Vert P_V)+2D(Q_A\Vert P_A)\le3D(Q\Vert P).
$$

[Contraction](Coarse/Contraction.lean) proves this for projections of laws, including the zero-mass cases. Choose $Q$ by conditioning on a value of another variable $C$ and average over those values. [InformationBound](Coarse/InformationBound.lean) gives

$$
2I(C;V)+2I(C;A)\le3I(C;V,A).
$$

Equivalently, $H(C)\le 2H(C\mid V)+2H(C\mid A)-3H(C\mid V,A)$. Take $V=X_{<i}$ and $C=X_i$. The first prefix is constant, so the slack at this step is exactly $I(X_i;A)$ within the component.

Let $h_i=H(X_i\mid U)$, $b_i=H(X_i\mid A,U)$. Start the ordering with coordinate $j$. Average over $u$ and sum over coordinates. The chain rule in [Prefix](Coarse/Prefix.lean) and [Components](Coarse/Components.lean) gives

$$
\sum_i h_i+(h_j-b_j)\le
2H(X\mid U)+2\sum_i b_i-3H(X\mid A,U).
$$

Average over the choice of the first coordinate $j$. Use $b_i\le H(X_i\mid A)$, $H(X\mid U)-H(X\mid A,U)=M$ and $H(X\mid A)-H(X\mid A,U)=J_1$ to obtain

$$
\sum_i h_i-H(X\mid A)\le \frac{2n+1}{n+1}t+\frac{n}{n+1}(2M+J_1).
$$

### Fixing two random seeds

Olson’s exponential race provides a random choice of a **complete map** $q$ on the pair, independent of the pair. Its calibration means that $(X,A,q(X,A))$ has the joint law of $(X,A,U)$. For a fixed map put $e(q)=H(q(X,A)\mid X)+H(q(X,A)\mid A)$, and let $E$ denote the average of $e(q)$ over maps.

For a fixed deterministic label $G=g(X)$, recovery after any deletion costs at most $r+H(G\mid B)$ by [Recovery](Recovery.lean). Since $H(X\mid G)=H(X)-H(G)$, we have

$$
T(p)\le r-H(X)+\sum_i H(X_i\mid G)+H(G)+H(G\mid B).
$$

Every entropy depending on the label has a positive coefficient. We can bound its average over deterministic codes by the entropy of an averaged law.

Fix the map $q$. Independently of $(X,B)$ sample an entire table with one draw from the posterior of $A$ at each possible input. For each table, define $g(x)$ by applying $q$ to $x$ and its table entry. After averaging over the table, $(X,B,G)$ has the law of $(X,B,Z)$ for $Z=q(X,A)$. By concavity the average of the sum of coordinate entropies is at most $\sum_i H(X_i\mid Z)$. See [Product](Coarse/Product.lean). The other two averages are bounded by

$$
\begin{aligned}
H(Z)&\le I(X;A)+e(q),\\
H(Z\mid B)&\le \Delta+e(q).
\end{aligned}
$$

The first inequality follows from $I(X;A\mid Z)\ge0$ and determinism of $Z$ given $(X,A)$. For the second, $H(Z\mid B)\le H(Z\mid X)+I(X;Z\mid B)$, and adjoining $A$ to $Z$ bounds the last information by $I(X;A\mid B)+H(Z\mid A)$. See [Information](Coarse/Information.lean) and [Compress](Compress.lean).

Finally average over $q$. Calibration and concavity bound the sum of coordinate entropies by $\sum_i H(X_i\mid U)$. Thus [Charge](Coarse/Charge.lean) and [Input](Coarse/Input.lean) give

$$
\begin{aligned}
T(p)&\le r-H(X\mid A)+\sum_i H(X_i\mid U)+\Delta+2E\\
&\le 2t+r+\Delta+\frac{n}{n+1}(2M+J_1)+2E.
\end{aligned}
$$

### Two reference exponents for the same race

For this calculation use nats throughout. Let $d$ be the probability that two independent posterior draws of $U$ given $(X,A)$ disagree. Olson’s [mismatch payment](Olson/Payment.lean) gives

$$
\gamma d\le (1+2\beta)M+\beta(J_1+J_2),
\qquad\gamma=187/1600,\quad\beta=9/100.
$$

The winning map in the race is independent of the exponent of the reference law used to estimate its entropy. We can use a different exponent for each conditional entropy. The generalized [transport lemma](Olson/RaceTransport.lean) and [race estimate](Olson/ExponentialRace.lean) give

$$
E\le aJ_1+bJ_2+(u(a)+u(b))d,
$$

where $u$ is the Gamma-function price of the race. To bound $w(2M+J_1)+2E$, take $b-a=w/2$ so the coefficients of $J_1$ and $J_2$ agree. The [price cap](Olson/Cap.lean) and [Price](Coarse/Price.lean) give two estimates.

| $w$ | $a$ | $b$ | Upper bound on $u(a)+u(b)$ | Upper bound on $w(2M+J_1)+2E$ |
| ---: | ---: | ---: | ---: | ---: |
| $3/4$ | 4.275 | 4.65 | 0.418 | $9.95(M+J_1+J_2)\le19.9\Delta$ |
| $1$ | 4.31 | 4.81 | 0.4084 | $10.25(M+J_1+J_2)\le20.5\Delta$ |

The estimates have the same form in bits. For $n\ge3$, take the weighted average of the two bounds on $T$ with weights $4/(n+1)$ and $(n-3)/(n+1)$. This eliminates $2M+J_1$, giving

$$
\begin{aligned}
T(p)&\le2t+r+\left(21.5-\frac{2.4}{n+1}\right)\Delta\\
&\le\left(1+21.5n-\frac{2.4n}{n+1}\right)(t+r).
\end{aligned}
$$

For a general posterior pair, mix each component of $A$ with the same small amount of the source law. This preserves the source and gives rectangular support for the pair. Its stochastic score converges to the original score by continuity of entropy and of a finite maximum. [Limit](Coarse/Limit.lean) takes the limit, and [Linear](Linear.lean) takes the infimum over $A$. In particular $C(n)\le21.5n-0.8$ for $n\ge3$. The two-variable result gives this estimate at $n=2$ as well.
