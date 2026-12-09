# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Strong subadditivity violations for bosonic Gaussian Rényi entropy at every order α > 2

## Original statement

    For a set of modes \(X\), let \(V_X\) and \(\Omega_X\) be the principal submatrices of \(V\) and \(\Omega\) retaining both quadratures of each mode in \(X\). Define
    
    $$
    s_\alpha(\nu)=\frac{\log\!\left[\left(\frac{\nu+1}{2}\right)^\alpha-\left(\frac{\nu-1}{2}\right)^\alpha\right]}{\alpha-1},
    \qquad
    S_\alpha(V_X)=\frac12\sum_{\lambda\in\operatorname{spec}(V_X^{1/2}(i\Omega_X)V_X^{1/2})}s_\alpha(|\lambda|).
    $$
    
    Use the natural logarithm and count eigenvalues with multiplicity. For every finite real Rényi order \(\alpha>2\), does there exist a finite number of modes \(n\), a physical covariance \(V\), and a partition of its modes into three nonempty subsystems \(A,B,C\) such that
    
    $$
    I_\alpha(A:C\mid B)=S_\alpha(V_{A\cup B})+S_\alpha(V_{B\cup C})-S_\alpha(V_{A\cup B\cup C})-S_\alpha(V_B)<0.
    $$

## Source or original work

    Camilo, Landi and Eliëns, arXiv:1810.07070v2, § IV.A, p. 5, discussion of Fig. 1 after Eq. (47).

## Definitions and assumptions

    For \(n\) modes, put \(\Omega=\bigoplus_{j=1}^{n}\begin{pmatrix}0&1\\-1&0\end{pmatrix}\). A physical covariance \(V\) is a real symmetric \(2n\times2n\) matrix satisfying \(V-i\Omega\succeq 0\) in the complex Hermitian positive semidefinite order. Symplectic eigenvalues equal to \(1\) are allowed.
