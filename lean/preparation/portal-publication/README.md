# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A maximum-degree vertex in io-decomposable Bell-type Riordan graphs

## Original statement

    Set $p=\lfloor\log_2(n-1)\rfloor$. In every graph satisfying the assumptions below, the vertex labelled $2^p+1$ attains the maximum degree. Thus $$\forall v\in[n],\qquad \sum_{j=1}^{n}A_{vj}\leq \sum_{j=1}^{n}A_{2^p+1,j}.$$ Other vertices may attain the same degree.

## Source or original work

    Gi-Sang Cheon, Ji-Hwan Jung, Sergey Kitaev, and Seyed Ahmad Mojallal, Riordan graphs II: Spectral properties, first arXiv version, January 2018. Section Four on vertex degrees, Conjecture Four dot Eight, page eighteen.

## Definitions and assumptions

    Let $n\geq 2$ be an integer and let $g(z)\in\mathbb{Z}[[z]]$. Put $f(z)=zg(z)$. The Bell-type Riordan graph $G_n(g,zg)$ has labelled vertex set $[n]=\{1,\ldots,n\}$ and symmetric adjacency matrix $A$. Its diagonal is zero. For $1\leq j<i\leq n$, the entry $A_{ij}=A_{ji}$ is the unique element of $\{0,1\}$ satisfying $$A_{ij}\equiv [z^{i-2}]\,g(z)f(z)^{j-1}\pmod{2}.$$
    
    Use the proper io-decomposable Bell-type class given by the coefficient characterization in Lemma Two dot Eleven of the source. Its conditions are $$[z^0]g(z)\equiv 1\pmod{2},\qquad [z^{2k+1}]g(z)\equiv [z^k]g(z)\pmod{2}\quad\text{for all integers }k\geq 0.$$ The first condition gives properness. The even-labelled vertices induce an edgeless graph, and the odd-labelled vertices induce $G_{\lceil n/2\rceil}(g,zg)$ under the relabelling $2r-1\mapsto r$.
