# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Weight dimensions of binary bond-two uniform matrix product states

## Original statement

    For every positive integer $d$, let $A_0$ and $A_1$ range freely over the complex $2\times 2$ matrices. Define $\phi_d(A_0,A_1)$ in the standard basis of $(\mathbb C^2)^{\otimes d}$ by the trace coordinates below.
    
    $$
    \phi_d(A_0,A_1)_{(i_1,\ldots,i_d)}
      = \operatorname{tr}(A_{i_1}\cdots A_{i_d}),
    \qquad (i_1,\ldots,i_d)\in\{0,1\}^d.
    $$
    
    Let $\mathrm{uMPS}(2,2,d)$ be the Zariski closure of the image of $\phi_d$, and let $S_d$ be its complex linear span. For each integer $w$ with $0\le w\le d$, let $D_w$ be the complex dimension of the weight space in $S_d$ on which every $\operatorname{diag}(t_0,t_1)$ with $t_0,t_1\in\mathbb C^\times$ acts as multiplication by $t_0^w t_1^{d-w}$ under the natural tensor action.
    
    Prove the following formula for every $d\ge 1$ and every $0\le w\le\lfloor d/2\rfloor$, where $v$ is the nonnegative integer specified in each case.
    
    $$
    D_w =
    \begin{cases}
    1+\dfrac{d(v-1)v}{2}-\dfrac{2(v-1)v(2v-1)}{3}
      +v\left\lfloor\dfrac d2\right\rfloor-2v^2+v,
      & w=2v,\\[6pt]
    1+\dfrac{dv(v+1)}{2}-\dfrac{2v(v+1)(2v+1)}{3},
      & w=2v+1.
    \end{cases}
    $$
    
    For $\lfloor d/2\rfloor<w\le d$, use $D_w=D_{d-w}$, the symmetry that exchanges the two basis vectors.

## Source or original work

    Claudia De Lazzari, Harshit J. Motwani, and Tim Seynnaeve, The Linear Span of Uniform Matrix Product States, SIGMA 18 (2022), 099, DOI 10.3842/SIGMA.2022.099. Conjecture 3.7 is in Section 3.2 on page 9. Definition 2.1 and equation 2.1 give the parametrization on page 3. Section 2.2 defines weights on page 5, and Table 1 gives the symmetry on page 10.

## Definitions and assumptions

    The bond and physical dimensions are both two. The image and its Zariski closure have the same complex linear span because a linear subspace of the tensor space is Zariski closed. The diagonal action preserves that span and its weight projection is coordinate restriction to words with exactly $w$ zeros. The Lean target takes the span of those projected trace tensors, uses $\min(w,d-w)$ in the formula, and reads the dimension equality in $\mathbb Q$.
