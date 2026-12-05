module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tea Štrekelj, "Quantum Max Cut for complete
   tripartite graphs", arXiv:2512.03740 (v1), https://arxiv.org/abs/2512.03740. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_03740.QubitTripartite
public import Papers.arxiv_2512_03740.QutritTripartite
public import Papers.arxiv_2512_03740.SwapAlgebra

/-!
# Main Quantum Max-Cut Theorems for Complete Tripartite Graphs ($d \le 3$)

Final assembly of the main spectral and combinatorial theorems of *Quantum Max Cut for complete
tripartite graphs* (`arXiv:2512.03740v1`) for local dimensions $d \in \{1, 2, 3\}$:

1. **Qubit ($d = 2$) solutions**: attainment of the greatest eigenvalue of $H_{K_{p,q,r}}^2$ at
   `optimalQubitPartition p q r`, uniqueness among valid height-$\le 2$ tuples, and exact
   closed-form expressions across $q + r \le p$, $p < q + r$ ($n$ even), and $p < q + r$ ($n$ odd).
2. **Qutrit ($d = 3$) solutions**: attainment of the greatest eigenvalue of $H_{K_{p,q,r}}^3$ at
   `optimalQutritPartition p q r hpq hqr`, global height-$\le 3$ $\Xi$-bound, and the closed-form
   eigenvalue $2n(2 + p + q) - 2(p^2 + q + q^2 + p(2 + q))$.
3. **Coordinate-free `SimpleGraph.completeMultipartiteGraph` theorems and $K_{2,3,3} \simeq
   K_{3,3,2}$**: invariance of `qmcMaxEigenvalue` under arbitrary graph isomorphisms to
   `SimpleGraph.completeMultipartiteGraph V` for $d = 1, 2, 3$, plus the TikZ diagram isomorphism
   $K_{2,3,3} \simeq K_{3,3,2}$ and its $d = 2, 3$ eigenvalues ($40$ and $56$).
4. **Operator-level errata counterexamples and intended-domain witnesses**: explicit refutation of
   the printed odd/even formulas on $K_{2,2,2}$ and $K_{1,1,1}$ at the operator eigenvalue level,
   together with concrete $d = 1, 2, 3$ evaluations on $K_{3,3,2}$, $K_{4,2,1}$, and $K_{2,2,1}$.

## Main declarations

- `Papers.arxiv_2512_03740.isGreatest_qmcHamiltonian_two_completeTripartiteGraph`,
  `Papers.arxiv_2512_03740.qmcMaxEigenvalue_two_completeTripartiteGraph_eq_xiValue`,
  `Papers.arxiv_2512_03740.isGreatest_qmcHamiltonian_two_completeTripartiteGraph_of_ge`,
  `Papers.arxiv_2512_03740.qmcMaxEigenvalue_two_completeTripartiteGraph_of_ge`,
  `Papers.arxiv_2512_03740.isGreatest_qmcHamiltonian_two_completeTripartiteGraph_of_lt_even`,
  `Papers.arxiv_2512_03740.qmcMaxEigenvalue_two_completeTripartiteGraph_of_lt_even`,
  `Papers.arxiv_2512_03740.isGreatest_qmcHamiltonian_two_completeTripartiteGraph_of_lt_odd`,
  `Papers.arxiv_2512_03740.qmcMaxEigenvalue_two_completeTripartiteGraph_of_lt_odd`,
  `Papers.arxiv_2512_03740.qubitTripartite_solution`
- `Papers.arxiv_2512_03740.isGreatest_qmcHamiltonian_three_completeTripartiteGraph`,
  `Papers.arxiv_2512_03740.qmcMaxEigenvalue_three_completeTripartiteGraph`,
  `Papers.arxiv_2512_03740.qutritTripartite_solution`
- `Papers.arxiv_2512_03740.qmcMaxEigenvalue_eq_of_iso_completeMultipartiteGraph`,
  `Papers.arxiv_2512_03740.qmcMaxEigenvalue_one_of_iso_completeMultipartiteGraph`,
  `Papers.arxiv_2512_03740.qmcMaxEigenvalue_two_of_iso_completeMultipartiteGraph_of_ge`,
  `Papers.arxiv_2512_03740.qmcMaxEigenvalue_two_of_iso_completeMultipartiteGraph_of_lt_even`,
  `Papers.arxiv_2512_03740.qmcMaxEigenvalue_two_of_iso_completeMultipartiteGraph_of_lt_odd`,
  `Papers.arxiv_2512_03740.qmcMaxEigenvalue_three_of_iso_completeMultipartiteGraph`,
  `Papers.arxiv_2512_03740.completeTripartiteGraph_two_three_three_iso`
- `Papers.arxiv_2512_03740.counterexample_qubit_even_K222`,
  `Papers.arxiv_2512_03740.counterexample_qubit_odd_K111`,
  `Papers.arxiv_2512_03740.witness_K332`,
  `Papers.arxiv_2512_03740.witness_K421`,
  `Papers.arxiv_2512_03740.witness_K221`

## Source correspondence

Source file: `swaps2.tex` (`arXiv:2512.03740v1`)

- `\label{th:prelim}` (`swaps2.tex:287-299`):
  `isGreatest_qmcHamiltonian_two_completeTripartiteGraph_of_ge`,
  `qmcMaxEigenvalue_two_completeTripartiteGraph_of_ge`,
  `isGreatest_qmcHamiltonian_two_completeTripartiteGraph_of_lt_even`,
  `qmcMaxEigenvalue_two_completeTripartiteGraph_of_lt_even`,
  `isGreatest_qmcHamiltonian_two_completeTripartiteGraph_of_lt_odd`,
  `qmcMaxEigenvalue_two_completeTripartiteGraph_of_lt_odd`,
  `isGreatest_qmcHamiltonian_three_completeTripartiteGraph`,
  `qmcMaxEigenvalue_three_completeTripartiteGraph`.
- `\label{th:main}` (`swaps2.tex:559-571`): `qubitTripartite_solution`,
  `qutritTripartite_solution`.
- TikZ diagram of $K_{3,3,2}$ (`swaps2.tex:348-412`, drawn with block sizes $(2, 3, 3)$):
  `completeTripartiteGraph_two_three_three_iso`,
  `qmcMaxEigenvalue_two_completeTripartiteGraph_two_three_three`,
  `qmcMaxEigenvalue_three_completeTripartiteGraph_two_three_three`.

## Formalization Notes

- In Theorem 1.3(a)(ii)-(iii) (`\label{th:prelim}`, `swaps2.tex:293-294`) and Theorem 2.8(a)(ii)
  (`\label{th:main}`, `swaps2.tex:567`), for $d = 2$ and $p < q + r$, the printed formulas
  $4k^2 - 1$ ($n = 2k$) and $4k(k + 1) - 3$ ($n = 2k + 1$) do not match $\eta_\lambda$ at the
  balanced two-row partition $(\lceil n / 2 \rceil, \lfloor n / 2 \rfloor)$. The true maximum
  eigenvalues are $2k(k + 1)$ and $2k(k + 2)$, respectively; `counterexample_qubit_even_K222`
  ($24 \ne 35$ and $35$ is not an eigenvalue of $H_{K_{2,2,2}}^2$) and
  `counterexample_qubit_odd_K111` ($6 \ne 5$ and $5$ is not an eigenvalue of $H_{K_{1,1,1}}^2$)
  witness these discrepancies directly on the Hamiltonians. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2512_03740

/-! ### Section 1: Qubit ($d = 2$) main theorems (`\label{th:prelim}`(a), `\label{th:main}`(a)) -/

/-- For $p \ge q \ge r > 0$, the greatest eigenvalue of the $2$-QMC Hamiltonian
$H_{K_{p,q,r}}^2$ is $\Xi(\lambda^*, (p), (q), (r))$, where $\lambda^*$ is
`optimalQubitPartition p q r`. -/
theorem isGreatest_qmcHamiltonian_two_completeTripartiteGraph {p q r : ℕ}
    (hpq : q ≤ p) (hqr : r ≤ q) (hr : 0 < r) :
    IsGreatest
      {μ : ℝ | (qmcHamiltonian 2 (completeTripartiteGraph p q r)).HasEigenvalue (μ : ℂ)}
      (xiValue (optimalQubitPartition p q r) (Nat.Partition.indiscrete p)
        (Nat.Partition.indiscrete q) (Nat.Partition.indiscrete r) : ℝ) :=
  isGreatest_qmcHamiltonian_completeTripartiteGraph_of_xiValue
    ⟨optimalQubitPartition p q r, Nat.Partition.indiscrete p, Nat.Partition.indiscrete q,
      Nat.Partition.indiscrete r, partitionHeight_optimalQubitPartition_le p q r,
      isValidLRTuple_optimalQubitPartition hpq hqr, rfl⟩
    (fun _ _ _ _ hht hval ↦ xiValue_le_optimalQubitPartition hpq hqr hr hht hval)

/-- For $p \ge q \ge r > 0$, `qmcMaxEigenvalue 2 (completeTripartiteGraph p q r)` equals
$\Xi(\lambda^*, (p), (q), (r))$. -/
theorem qmcMaxEigenvalue_two_completeTripartiteGraph_eq_xiValue {p q r : ℕ}
    (hpq : q ≤ p) (hqr : r ≤ q) (hr : 0 < r) :
    qmcMaxEigenvalue 2 (completeTripartiteGraph p q r) =
      (xiValue (optimalQubitPartition p q r) (Nat.Partition.indiscrete p)
        (Nat.Partition.indiscrete q) (Nat.Partition.indiscrete r) : ℝ) :=
  qmcMaxEigenvalue_eq_of_isGreatest (by decide) _
    (isGreatest_qmcHamiltonian_two_completeTripartiteGraph hpq hqr hr)

/-- For $p \ge q \ge r > 0$ with $q + r \le p$ and $n = p + q + r$, the greatest eigenvalue of
$H_{K_{p,q,r}}^2$ is $2(n - p)(p + 1)$. -/
theorem isGreatest_qmcHamiltonian_two_completeTripartiteGraph_of_ge {n p q r : ℕ}
    (hn : p + q + r = n) (hpq : q ≤ p) (hqr : r ≤ q) (hr : 0 < r) (hge : q + r ≤ p) :
    IsGreatest
      {μ : ℝ | (qmcHamiltonian 2 (completeTripartiteGraph p q r)).HasEigenvalue (μ : ℂ)}
      (2 * ((n : ℝ) - p) * (p + 1)) := by
  have h := isGreatest_qmcHamiltonian_two_completeTripartiteGraph hpq hqr hr
  have hxi : (xiValue (optimalQubitPartition p q r) (Nat.Partition.indiscrete p)
      (Nat.Partition.indiscrete q) (Nat.Partition.indiscrete r) : ℝ) =
      2 * ((n : ℝ) - p) * (p + 1) := by
    rw [xiValue_optimalQubitPartition_of_ge hge]
    have hn' : (p : ℝ) + q + r = n := by exact_mod_cast hn
    push_cast
    rw [hn']
  rwa [hxi] at h

/-- When $p \ge q \ge r > 0$, $q + r \le p$, and $n = p + q + r$,
`qmcMaxEigenvalue 2 (completeTripartiteGraph p q r) = 2 * (n - p) * (p + 1)`. -/
theorem qmcMaxEigenvalue_two_completeTripartiteGraph_of_ge {n p q r : ℕ}
    (hn : p + q + r = n) (hpq : q ≤ p) (hqr : r ≤ q) (hr : 0 < r) (hge : q + r ≤ p) :
    qmcMaxEigenvalue 2 (completeTripartiteGraph p q r) = 2 * ((n : ℝ) - p) * (p + 1) :=
  qmcMaxEigenvalue_eq_of_isGreatest (by decide) _
    (isGreatest_qmcHamiltonian_two_completeTripartiteGraph_of_ge hn hpq hqr hr hge)

/-- For $p \ge q \ge r > 0$ with $p < q + r$ and $n = p + q + r = 2k$ even, the greatest
eigenvalue of $H_{K_{p,q,r}}^2$ is $2k(k + 1)$. -/
theorem isGreatest_qmcHamiltonian_two_completeTripartiteGraph_of_lt_even {n p q r k : ℕ}
    (hn : p + q + r = n) (hpq : q ≤ p) (hqr : r ≤ q) (hr : 0 < r) (hlt : p < q + r)
    (heven : n = 2 * k) :
    IsGreatest
      {μ : ℝ | (qmcHamiltonian 2 (completeTripartiteGraph p q r)).HasEigenvalue (μ : ℂ)}
      (2 * (k : ℝ) * (k + 1)) := by
  have h := isGreatest_qmcHamiltonian_two_completeTripartiteGraph hpq hqr hr
  have hxi : (xiValue (optimalQubitPartition p q r) (Nat.Partition.indiscrete p)
      (Nat.Partition.indiscrete q) (Nat.Partition.indiscrete r) : ℝ) =
      2 * (k : ℝ) * (k + 1) := by
    rw [xiValue_optimalQubitPartition_of_lt_even hlt (hn.trans heven)]
    push_cast
    rfl
  rwa [hxi] at h

/-- When $p \ge q \ge r > 0$, $p < q + r$, and $n = p + q + r = 2k$ even,
`qmcMaxEigenvalue 2 (completeTripartiteGraph p q r) = 2 * k * (k + 1)`. -/
theorem qmcMaxEigenvalue_two_completeTripartiteGraph_of_lt_even {n p q r k : ℕ}
    (hn : p + q + r = n) (hpq : q ≤ p) (hqr : r ≤ q) (hr : 0 < r) (hlt : p < q + r)
    (heven : n = 2 * k) :
    qmcMaxEigenvalue 2 (completeTripartiteGraph p q r) = 2 * (k : ℝ) * (k + 1) :=
  qmcMaxEigenvalue_eq_of_isGreatest (by decide) _
    (isGreatest_qmcHamiltonian_two_completeTripartiteGraph_of_lt_even hn hpq hqr hr hlt heven)

/-- For $p \ge q \ge r > 0$ with $p < q + r$ and $n = p + q + r = 2k + 1$ odd, the greatest
eigenvalue of $H_{K_{p,q,r}}^2$ is $2k(k + 2)$. -/
theorem isGreatest_qmcHamiltonian_two_completeTripartiteGraph_of_lt_odd {n p q r k : ℕ}
    (hn : p + q + r = n) (hpq : q ≤ p) (hqr : r ≤ q) (hr : 0 < r) (hlt : p < q + r)
    (hodd : n = 2 * k + 1) :
    IsGreatest
      {μ : ℝ | (qmcHamiltonian 2 (completeTripartiteGraph p q r)).HasEigenvalue (μ : ℂ)}
      (2 * (k : ℝ) * (k + 2)) := by
  have h := isGreatest_qmcHamiltonian_two_completeTripartiteGraph hpq hqr hr
  have hxi : (xiValue (optimalQubitPartition p q r) (Nat.Partition.indiscrete p)
      (Nat.Partition.indiscrete q) (Nat.Partition.indiscrete r) : ℝ) =
      2 * (k : ℝ) * (k + 2) := by
    rw [xiValue_optimalQubitPartition_of_lt_odd hlt (hn.trans hodd)]
    push_cast
    rfl
  rwa [hxi] at h

/-- When $p \ge q \ge r > 0$, $p < q + r$, and $n = p + q + r = 2k + 1$ odd,
`qmcMaxEigenvalue 2 (completeTripartiteGraph p q r) = 2 * k * (k + 2)`. -/
theorem qmcMaxEigenvalue_two_completeTripartiteGraph_of_lt_odd {n p q r k : ℕ}
    (hn : p + q + r = n) (hpq : q ≤ p) (hqr : r ≤ q) (hr : 0 < r) (hlt : p < q + r)
    (hodd : n = 2 * k + 1) :
    qmcMaxEigenvalue 2 (completeTripartiteGraph p q r) = 2 * (k : ℝ) * (k + 2) :=
  qmcMaxEigenvalue_eq_of_isGreatest (by decide) _
    (isGreatest_qmcHamiltonian_two_completeTripartiteGraph_of_lt_odd hn hpq hqr hr hlt hodd)

/-- Complete characterization of the $2$-QMC problem on $K_{p,q,r}$ for $p \ge q \ge r > 0$
($n = p + q + r$), bundling attainment, height $2$, validity, uniqueness among valid height-$\le 2$
LR tuples, balanced/two-row partition shape, and all three closed-form eigenvalue branches. -/
theorem qubitTripartite_solution {n p q r : ℕ}
    (hn : p + q + r = n) (hpq : q ≤ p) (hqr : r ≤ q) (hr : 0 < r) :
    partitionHeight (optimalQubitPartition p q r) = 2 ∧
    IsValidLRTuple (optimalQubitPartition p q r) (Nat.Partition.indiscrete p)
      (Nat.Partition.indiscrete q) (Nat.Partition.indiscrete r) ∧
    IsGreatest
      {μ : ℝ | (qmcHamiltonian 2 (completeTripartiteGraph p q r)).HasEigenvalue (μ : ℂ)}
      (xiValue (optimalQubitPartition p q r) (Nat.Partition.indiscrete p)
        (Nat.Partition.indiscrete q) (Nat.Partition.indiscrete r) : ℝ) ∧
    (∀ (lam : (p + q + r).Partition) (mu : p.Partition) (nu : q.Partition)
      (zeta : r.Partition),
      partitionHeight lam ≤ 2 → IsValidLRTuple lam mu nu zeta →
        xiValue lam mu nu zeta ≤
          xiValue (optimalQubitPartition p q r) (Nat.Partition.indiscrete p)
            (Nat.Partition.indiscrete q) (Nat.Partition.indiscrete r) ∧
        (xiValue lam mu nu zeta =
            xiValue (optimalQubitPartition p q r) (Nat.Partition.indiscrete p)
              (Nat.Partition.indiscrete q) (Nat.Partition.indiscrete r) ↔
          lam = optimalQubitPartition p q r ∧ mu = Nat.Partition.indiscrete p ∧
            nu = Nat.Partition.indiscrete q ∧ zeta = Nat.Partition.indiscrete r)) ∧
    (∀ hge : q + r ≤ p,
      optimalQubitPartition p q r = Nat.Partition.twoRow (p + q + r) (q + r) (by omega)) ∧
    (p < q + r →
      optimalQubitPartition p q r =
        Nat.Partition.twoRow (p + q + r) ((p + q + r) / 2) (by omega) ∧
      (YoungDiagram.ofPartition (optimalQubitPartition p q r)).rowLen 0 -
        (YoungDiagram.ofPartition (optimalQubitPartition p q r)).rowLen 1 ≤ 1) ∧
    (q + r ≤ p →
      qmcMaxEigenvalue 2 (completeTripartiteGraph p q r) = 2 * ((n : ℝ) - p) * (p + 1)) ∧
    (∀ k : ℕ, p < q + r → n = 2 * k →
      qmcMaxEigenvalue 2 (completeTripartiteGraph p q r) = 2 * (k : ℝ) * (k + 1)) ∧
    (∀ k : ℕ, p < q + r → n = 2 * k + 1 →
      qmcMaxEigenvalue 2 (completeTripartiteGraph p q r) = 2 * (k : ℝ) * (k + 2)) := by
  refine ⟨partitionHeight_optimalQubitPartition hqr hr,
    isValidLRTuple_optimalQubitPartition hpq hqr,
    isGreatest_qmcHamiltonian_two_completeTripartiteGraph hpq hqr hr,
    fun lam mu nu zeta hht hval ↦
      ⟨xiValue_le_optimalQubitPartition hpq hqr hr hht hval,
        xiValue_eq_optimalQubitPartition_iff hpq hqr hr hht hval⟩,
    fun hge ↦ optimalQubitPartition_of_ge hge,
    fun hlt ↦ ⟨optimalQubitPartition_of_lt hlt, ?_⟩,
    fun hge ↦ qmcMaxEigenvalue_two_completeTripartiteGraph_of_ge hn hpq hqr hr hge,
    fun k hlt heven ↦
      qmcMaxEigenvalue_two_completeTripartiteGraph_of_lt_even hn hpq hqr hr hlt heven,
    fun k hlt hodd ↦
      qmcMaxEigenvalue_two_completeTripartiteGraph_of_lt_odd hn hpq hqr hr hlt hodd⟩
  rw [optimalQubitPartition_of_lt hlt, YoungDiagram.rowLen_ofPartition_twoRow_zero,
    YoungDiagram.rowLen_ofPartition_twoRow_one]
  omega

/-! ### Section 2: Qutrit ($d = 3$) main theorems (`\label{th:prelim}`(b), `\label{th:main}`(b)) -/

/-- For $p \ge q \ge r > 0$ and $n = p + q + r$, the greatest eigenvalue of $H_{K_{p,q,r}}^3$ is
$2n(2 + p + q) - 2(p^2 + q + q^2 + p(2 + q))$. -/
theorem isGreatest_qmcHamiltonian_three_completeTripartiteGraph {n p q r : ℕ}
    (hn : p + q + r = n) (hpq : q ≤ p) (hqr : r ≤ q) (hr : 0 < r) :
    IsGreatest
      {μ : ℝ | (qmcHamiltonian 3 (completeTripartiteGraph p q r)).HasEigenvalue (μ : ℂ)}
      (2 * (n : ℝ) * (2 + p + q) - 2 * ((p : ℝ) ^ 2 + q + q ^ 2 + p * (2 + q))) := by
  have h := isGreatest_qmcHamiltonian_completeTripartiteGraph_of_xiValue (d := 3)
    ⟨optimalQutritPartition p q r hpq hqr, Nat.Partition.indiscrete p,
      Nat.Partition.indiscrete q, Nat.Partition.indiscrete r,
      partitionHeight_optimalQutritPartition_le p q r hpq hqr,
      isValidLRTuple_optimalQutritPartition p q r hpq hqr, rfl⟩
    (fun lam mu nu zeta hht hval ↦
      xiValue_le_optimalQutritPartition hpq hqr hr lam mu nu zeta hht hval)
  have hxi : (xiValue (optimalQutritPartition p q r hpq hqr) (Nat.Partition.indiscrete p)
      (Nat.Partition.indiscrete q) (Nat.Partition.indiscrete r) : ℝ) =
      2 * (n : ℝ) * (2 + p + q) - 2 * ((p : ℝ) ^ 2 + q + q ^ 2 + p * (2 + q)) := by
    rw [xiValue_optimalQutritPartition p q r hpq hqr]
    have hn' : (p : ℝ) + q + r = n := by exact_mod_cast hn
    push_cast
    rw [hn']
  rwa [hxi] at h

/-- For $p \ge q \ge r > 0$ and $n = p + q + r$,
`qmcMaxEigenvalue 3 (completeTripartiteGraph p q r)` equals
$2n(2 + p + q) - 2(p^2 + q + q^2 + p(2 + q))$. -/
theorem qmcMaxEigenvalue_three_completeTripartiteGraph {n p q r : ℕ}
    (hn : p + q + r = n) (hpq : q ≤ p) (hqr : r ≤ q) (hr : 0 < r) :
    qmcMaxEigenvalue 3 (completeTripartiteGraph p q r) =
      2 * (n : ℝ) * (2 + p + q) - 2 * ((p : ℝ) ^ 2 + q + q ^ 2 + p * (2 + q)) :=
  qmcMaxEigenvalue_eq_of_isGreatest (by decide) _
    (isGreatest_qmcHamiltonian_three_completeTripartiteGraph hn hpq hqr hr)

/-- Complete characterization of the $3$-QMC problem on $K_{p,q,r}$ for $p \ge q \ge r > 0$
($n = p + q + r$), bundling height $3$, LR validity at $((p, q, r), (p), (q), (r))$, the global
$\Xi$-bound on height $\le 3$, eigenvalue attainment, and the closed-form value of
`qmcMaxEigenvalue`. -/
theorem qutritTripartite_solution {n p q r : ℕ}
    (hn : p + q + r = n) (hpq : q ≤ p) (hqr : r ≤ q) (hr : 0 < r) :
    partitionHeight (optimalQutritPartition p q r hpq hqr) = 3 ∧
    IsValidLRTuple (optimalQutritPartition p q r hpq hqr) (Nat.Partition.indiscrete p)
      (Nat.Partition.indiscrete q) (Nat.Partition.indiscrete r) ∧
    (∀ (lam : (p + q + r).Partition) (mu : p.Partition) (nu : q.Partition)
      (zeta : r.Partition),
      partitionHeight lam ≤ 3 → IsValidLRTuple lam mu nu zeta →
        xiValue lam mu nu zeta ≤
          xiValue (optimalQutritPartition p q r hpq hqr) (Nat.Partition.indiscrete p)
            (Nat.Partition.indiscrete q) (Nat.Partition.indiscrete r)) ∧
    IsGreatest
      {μ : ℝ | (qmcHamiltonian 3 (completeTripartiteGraph p q r)).HasEigenvalue (μ : ℂ)}
      (xiValue (optimalQutritPartition p q r hpq hqr) (Nat.Partition.indiscrete p)
        (Nat.Partition.indiscrete q) (Nat.Partition.indiscrete r) : ℝ) ∧
    qmcMaxEigenvalue 3 (completeTripartiteGraph p q r) =
      2 * (n : ℝ) * (2 + p + q) - 2 * ((p : ℝ) ^ 2 + q + q ^ 2 + p * (2 + q)) := by
  have hmax := qmcMaxEigenvalue_three_completeTripartiteGraph hn hpq hqr hr
  have hxi : (xiValue (optimalQutritPartition p q r hpq hqr) (Nat.Partition.indiscrete p)
      (Nat.Partition.indiscrete q) (Nat.Partition.indiscrete r) : ℝ) =
      2 * (n : ℝ) * (2 + p + q) - 2 * ((p : ℝ) ^ 2 + q + q ^ 2 + p * (2 + q)) := by
    rw [xiValue_optimalQutritPartition p q r hpq hqr]
    have hn' : (p : ℝ) + q + r = n := by exact_mod_cast hn
    push_cast
    rw [hn']
  refine ⟨partitionHeight_optimalQutritPartition hpq hqr hr,
    isValidLRTuple_optimalQutritPartition p q r hpq hqr,
    fun lam mu nu zeta hht hval ↦
      xiValue_le_optimalQutritPartition hpq hqr hr lam mu nu zeta hht hval,
    ?_, hmax⟩
  rw [hxi]
  exact isGreatest_qmcHamiltonian_three_completeTripartiteGraph hn hpq hqr hr

/-! ### Section 3: Coordinate-free `SimpleGraph.completeMultipartiteGraph` theorems & TikZ
$K_{2,3,3} \simeq K_{3,3,2}$ -/

private def completeMultipartiteGraphIsoOfEquiv {ι₁ ι₂ : Type*}
    {V₁ : ι₁ → Type*} {V₂ : ι₂ → Type*} (f : ι₁ ≃ ι₂) (φ : ∀ i, V₁ i ≃ V₂ (f i)) :
    SimpleGraph.completeMultipartiteGraph V₁ ≃g SimpleGraph.completeMultipartiteGraph V₂ where
  toEquiv := Equiv.sigmaCongr f φ
  map_rel_iff' := by
    intro u v
    simp only [SimpleGraph.completeMultipartiteGraph, SimpleGraph.comap_adj,
      SimpleGraph.top_adj]
    change f u.1 ≠ f v.1 ↔ u.1 ≠ v.1
    exact f.injective.ne_iff

/-- Any graph `G` on `Fin n` isomorphic to Mathlib's `SimpleGraph.completeMultipartiteGraph V`
for a three-part family `V : Fin 3 → Type*` of cardinalities `p, q, r` (`p + q + r = n`) has the
same `qmcMaxEigenvalue d` as `completeTripartiteGraph p q r`. -/
theorem qmcMaxEigenvalue_eq_of_iso_completeMultipartiteGraph (d : ℕ) {n p q r : ℕ}
    (hn : p + q + r = n) {V : Fin 3 → Type*} [∀ i, Fintype (V i)]
    (hc0 : Fintype.card (V 0) = p) (hc1 : Fintype.card (V 1) = q)
    (hc2 : Fintype.card (V 2) = r) {G : SimpleGraph (Fin n)}
    (e : G ≃g SimpleGraph.completeMultipartiteGraph V) :
    qmcMaxEigenvalue d G = qmcMaxEigenvalue d (completeTripartiteGraph p q r) := by
  subst hn
  let φ : ∀ i : Fin 3, V i ≃ tripartiteBlockType p q r i
    | ⟨0, _⟩ => Fintype.equivFinOfCardEq hc0
    | ⟨1, _⟩ => Fintype.equivFinOfCardEq hc1
    | ⟨2, _⟩ => Fintype.equivFinOfCardEq hc2
  exact qmcMaxEigenvalue_congr d <|
    e.trans <|
      (completeMultipartiteGraphIsoOfEquiv (Equiv.refl (Fin 3)) φ).trans
        (completeTripartiteGraphIso p q r).symm

/-- Coordinate-free $d = 1$ solution for any graph on `Fin n` isomorphic to
`SimpleGraph.completeMultipartiteGraph V` with block sizes $p, q, r$. -/
theorem qmcMaxEigenvalue_one_of_iso_completeMultipartiteGraph {n p q r : ℕ}
    (hn : p + q + r = n) {V : Fin 3 → Type*} [∀ i, Fintype (V i)]
    (hc0 : Fintype.card (V 0) = p) (hc1 : Fintype.card (V 1) = q)
    (hc2 : Fintype.card (V 2) = r) {G : SimpleGraph (Fin n)}
    (e : G ≃g SimpleGraph.completeMultipartiteGraph V) :
    qmcMaxEigenvalue 1 G = 0 := by
  rw [qmcMaxEigenvalue_eq_of_iso_completeMultipartiteGraph 1 hn hc0 hc1 hc2 e,
    qmcMaxEigenvalue_one_completeTripartiteGraph]

/-- Coordinate-free $d = 2$ corollary ($q + r \le p$) for any graph on `Fin n` isomorphic to
`SimpleGraph.completeMultipartiteGraph V` with block sizes $p \ge q \ge r > 0$. -/
theorem qmcMaxEigenvalue_two_of_iso_completeMultipartiteGraph_of_ge {n p q r : ℕ}
    (hn : p + q + r = n) (hpq : q ≤ p) (hqr : r ≤ q) (hr : 0 < r) (hge : q + r ≤ p)
    {V : Fin 3 → Type*} [∀ i, Fintype (V i)]
    (hc0 : Fintype.card (V 0) = p) (hc1 : Fintype.card (V 1) = q)
    (hc2 : Fintype.card (V 2) = r) {G : SimpleGraph (Fin n)}
    (e : G ≃g SimpleGraph.completeMultipartiteGraph V) :
    qmcMaxEigenvalue 2 G = 2 * ((n : ℝ) - p) * (p + 1) := by
  rw [qmcMaxEigenvalue_eq_of_iso_completeMultipartiteGraph 2 hn hc0 hc1 hc2 e]
  exact qmcMaxEigenvalue_two_completeTripartiteGraph_of_ge hn hpq hqr hr hge

/-- Coordinate-free $d = 2$ corollary ($p < q + r$, $n = 2k$) for any graph on `Fin n` isomorphic
to `SimpleGraph.completeMultipartiteGraph V` with block sizes $p \ge q \ge r > 0$. -/
theorem qmcMaxEigenvalue_two_of_iso_completeMultipartiteGraph_of_lt_even {n p q r k : ℕ}
    (hn : p + q + r = n) (hpq : q ≤ p) (hqr : r ≤ q) (hr : 0 < r) (hlt : p < q + r)
    (heven : n = 2 * k) {V : Fin 3 → Type*} [∀ i, Fintype (V i)]
    (hc0 : Fintype.card (V 0) = p) (hc1 : Fintype.card (V 1) = q)
    (hc2 : Fintype.card (V 2) = r) {G : SimpleGraph (Fin n)}
    (e : G ≃g SimpleGraph.completeMultipartiteGraph V) :
    qmcMaxEigenvalue 2 G = 2 * (k : ℝ) * (k + 1) := by
  rw [qmcMaxEigenvalue_eq_of_iso_completeMultipartiteGraph 2 hn hc0 hc1 hc2 e]
  exact qmcMaxEigenvalue_two_completeTripartiteGraph_of_lt_even hn hpq hqr hr hlt heven

/-- Coordinate-free $d = 2$ corollary ($p < q + r$, $n = 2k + 1$) for any graph on `Fin n`
isomorphic to `SimpleGraph.completeMultipartiteGraph V` with block sizes $p \ge q \ge r > 0$. -/
theorem qmcMaxEigenvalue_two_of_iso_completeMultipartiteGraph_of_lt_odd {n p q r k : ℕ}
    (hn : p + q + r = n) (hpq : q ≤ p) (hqr : r ≤ q) (hr : 0 < r) (hlt : p < q + r)
    (hodd : n = 2 * k + 1) {V : Fin 3 → Type*} [∀ i, Fintype (V i)]
    (hc0 : Fintype.card (V 0) = p) (hc1 : Fintype.card (V 1) = q)
    (hc2 : Fintype.card (V 2) = r) {G : SimpleGraph (Fin n)}
    (e : G ≃g SimpleGraph.completeMultipartiteGraph V) :
    qmcMaxEigenvalue 2 G = 2 * (k : ℝ) * (k + 2) := by
  rw [qmcMaxEigenvalue_eq_of_iso_completeMultipartiteGraph 2 hn hc0 hc1 hc2 e]
  exact qmcMaxEigenvalue_two_completeTripartiteGraph_of_lt_odd hn hpq hqr hr hlt hodd

/-- Coordinate-free $d = 3$ corollary for any graph on `Fin n` isomorphic to
`SimpleGraph.completeMultipartiteGraph V` with block sizes $p \ge q \ge r > 0$. -/
theorem qmcMaxEigenvalue_three_of_iso_completeMultipartiteGraph {n p q r : ℕ}
    (hn : p + q + r = n) (hpq : q ≤ p) (hqr : r ≤ q) (hr : 0 < r)
    {V : Fin 3 → Type*} [∀ i, Fintype (V i)]
    (hc0 : Fintype.card (V 0) = p) (hc1 : Fintype.card (V 1) = q)
    (hc2 : Fintype.card (V 2) = r) {G : SimpleGraph (Fin n)}
    (e : G ≃g SimpleGraph.completeMultipartiteGraph V) :
    qmcMaxEigenvalue 3 G =
      2 * (n : ℝ) * (2 + p + q) - 2 * ((p : ℝ) ^ 2 + q + q ^ 2 + p * (2 + q)) := by
  rw [qmcMaxEigenvalue_eq_of_iso_completeMultipartiteGraph 3 hn hc0 hc1 hc2 e]
  exact qmcMaxEigenvalue_three_completeTripartiteGraph hn hpq hqr hr

/-- Graph isomorphism $K_{2,3,3} \simeq K_{3,3,2}$ identifying the complete tripartite graph with
block sizes $(2, 3, 3)$ and the canonical ordered graph $K_{3,3,2}$. -/
theorem completeTripartiteGraph_two_three_three_iso :
    Nonempty (completeTripartiteGraph 2 3 3 ≃g completeTripartiteGraph 3 3 2) := by
  let φ : ∀ i : Fin 3,
      tripartiteBlockType 2 3 3 i ≃ tripartiteBlockType 3 3 2 (Equiv.swap 0 2 i)
    | ⟨0, _⟩ => Equiv.refl (Fin 2)
    | ⟨1, _⟩ => Equiv.refl (Fin 3)
    | ⟨2, _⟩ => Equiv.refl (Fin 3)
  exact ⟨(completeTripartiteGraphIso 2 3 3).trans
    ((completeMultipartiteGraphIsoOfEquiv (Equiv.swap (0 : Fin 3) 2) φ).trans
      (completeTripartiteGraphIso 3 3 2).symm)⟩

/-- Qubit ($d = 2$) solution on $K_{2,3,3} \simeq K_{3,3,2}$:
`qmcMaxEigenvalue 2 (completeTripartiteGraph 2 3 3) = 40`. -/
theorem qmcMaxEigenvalue_two_completeTripartiteGraph_two_three_three :
    qmcMaxEigenvalue 2 (completeTripartiteGraph 2 3 3) = 40 := by
  obtain ⟨e⟩ := completeTripartiteGraph_two_three_three_iso
  rw [qmcMaxEigenvalue_congr 2 e,
    qmcMaxEigenvalue_two_completeTripartiteGraph_of_lt_even (n := 8) (k := 4)
      rfl (by decide) (by decide) (by decide) (by decide) rfl]
  norm_num

/-- Qutrit ($d = 3$) solution on $K_{2,3,3} \simeq K_{3,3,2}$:
`qmcMaxEigenvalue 3 (completeTripartiteGraph 2 3 3) = 56`. -/
theorem qmcMaxEigenvalue_three_completeTripartiteGraph_two_three_three :
    qmcMaxEigenvalue 3 (completeTripartiteGraph 2 3 3) = 56 := by
  obtain ⟨e⟩ := completeTripartiteGraph_two_three_three_iso
  rw [qmcMaxEigenvalue_congr 3 e,
    qmcMaxEigenvalue_three_completeTripartiteGraph (n := 8) rfl (by decide) (by decide) (by decide)]
  norm_num

/-! ### Section 4: Operator-level errata counterexamples & intended-domain non-vacuity witnesses -/

private theorem two_dvd_cliqueEigenvalue {m : ℕ} (kap : m.Partition) :
    (2 : ℤ) ∣ cliqueEigenvalue kap := by
  rw [cliqueEigenvalue_def]
  have h2 : (2 : ℤ) ∣ (m : ℤ) ^ 2 - m := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨2 * (k : ℤ) ^ 2 - k, ?_⟩; push_cast; ring
    · refine ⟨2 * (k : ℤ) ^ 2 + k, ?_⟩; push_cast; ring
  exact dvd_sub h2 (dvd_mul_right 2 _)

/-- Operator-level counterexample for the even $p < q + r$ qubit case (`K_{2,2,2}`,
$n = 6 = 2 \cdot 3$): the true greatest eigenvalue of $H_{K_{2,2,2}}^2$ is $24$, whereas
$4k^2 - 1$ evaluates to $35 \ne 24$, and $35$ is not an eigenvalue of $H_{K_{2,2,2}}^2$. -/
theorem counterexample_qubit_even_K222 :
    qmcMaxEigenvalue 2 (completeTripartiteGraph 2 2 2) = 24 ∧
    (4 * (3 : ℝ) ^ 2 - 1 : ℝ) = 35 ∧
    (24 : ℝ) ≠ 35 ∧
    ¬ (qmcHamiltonian 2 (completeTripartiteGraph 2 2 2)).HasEigenvalue (35 : ℂ) := by
  have h24 : qmcMaxEigenvalue 2 (completeTripartiteGraph 2 2 2) = 24 := by
    rw [qmcMaxEigenvalue_two_completeTripartiteGraph_of_lt_even (n := 6) (k := 3)
      rfl (by decide) (by decide) (by decide) (by decide) rfl]
    norm_num
  have hgr := isGreatest_qmcMaxEigenvalue (by decide : 0 < 2) (completeTripartiteGraph 2 2 2)
  rw [h24] at hgr
  refine ⟨h24, by norm_num, by norm_num, fun h35 ↦ ?_⟩
  have hle : (35 : ℝ) ≤ 24 := hgr.2 h35
  norm_num at hle

/-- Operator-level counterexample for the odd $p < q + r$ qubit case (`K_{1,1,1}`,
$n = 3 = 2 \cdot 1 + 1$): the true greatest eigenvalue of $H_{K_{1,1,1}}^2$ is $6$, whereas
$4k(k + 1) - 3$ evaluates to $5 \ne 6$, and $5$ is not an eigenvalue of $H_{K_{1,1,1}}^2$ (every
eigenvalue of $H_{K_{p,q,r}}^d$ is an even integer). -/
theorem counterexample_qubit_odd_K111 :
    qmcMaxEigenvalue 2 (completeTripartiteGraph 1 1 1) = 6 ∧
    (4 * (1 : ℝ) * (1 + 1) - 3 : ℝ) = 5 ∧
    (6 : ℝ) ≠ 5 ∧
    ¬ (qmcHamiltonian 2 (completeTripartiteGraph 1 1 1)).HasEigenvalue (5 : ℂ) := by
  have h6 : qmcMaxEigenvalue 2 (completeTripartiteGraph 1 1 1) = 6 := by
    rw [qmcMaxEigenvalue_two_completeTripartiteGraph_of_lt_odd (n := 3) (k := 1)
      rfl (by decide) (by decide) (by decide) (by decide) rfl]
    norm_num
  refine ⟨h6, by norm_num, by norm_num, fun h5 ↦ ?_⟩
  rw [hasEigenvalue_qmcHamiltonian_completeTripartiteGraph_iff] at h5
  obtain ⟨lam, mu, nu, zeta, -, -, heq⟩ := h5
  have heqZ : (5 : ℤ) = xiValue lam mu nu zeta := by exact_mod_cast heq
  have hdvd : (2 : ℤ) ∣ xiValue lam mu nu zeta := by
    rw [xiValue_def]
    exact dvd_sub (dvd_sub (dvd_sub (two_dvd_cliqueEigenvalue lam)
      (two_dvd_cliqueEigenvalue mu)) (two_dvd_cliqueEigenvalue nu))
      (two_dvd_cliqueEigenvalue zeta)
  rw [← heqZ] at hdvd
  norm_num at hdvd

/-- Intended-domain witness on $K_{3,3,2}$ ($n = 8 = 2 \cdot 4$, $p < q + r$ even) for
$d = 1, 2, 3$: largest eigenvalues $0, 40, 56$. -/
theorem witness_K332 :
    qmcMaxEigenvalue 1 (completeTripartiteGraph 3 3 2) = 0 ∧
    qmcMaxEigenvalue 2 (completeTripartiteGraph 3 3 2) = 40 ∧
    qmcMaxEigenvalue 3 (completeTripartiteGraph 3 3 2) = 56 ∧
    (qmcHamiltonian 2 (completeTripartiteGraph 3 3 2)).HasEigenvalue (40 : ℂ) ∧
    (qmcHamiltonian 3 (completeTripartiteGraph 3 3 2)).HasEigenvalue (56 : ℂ) := by
  have h1 : qmcMaxEigenvalue 1 (completeTripartiteGraph 3 3 2) = 0 :=
    qmcMaxEigenvalue_one_completeTripartiteGraph 3 3 2
  have h2 : qmcMaxEigenvalue 2 (completeTripartiteGraph 3 3 2) = 40 := by
    rw [qmcMaxEigenvalue_two_completeTripartiteGraph_of_lt_even (n := 8) (k := 4)
      rfl (by decide) (by decide) (by decide) (by decide) rfl]
    norm_num
  have h3 : qmcMaxEigenvalue 3 (completeTripartiteGraph 3 3 2) = 56 := by
    rw [qmcMaxEigenvalue_three_completeTripartiteGraph (n := 8) rfl
      (by decide) (by decide) (by decide)]
    norm_num
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · have h2' := (isGreatest_qmcMaxEigenvalue (by decide : 0 < 2)
      (completeTripartiteGraph 3 3 2)).1
    rw [h2] at h2'
    simpa using h2'
  · have h3' := (isGreatest_qmcMaxEigenvalue (by decide : 0 < 3)
      (completeTripartiteGraph 3 3 2)).1
    rw [h3] at h3'
    simpa using h3'

/-- Intended-domain witness on $K_{4,2,1}$ ($n = 7$, $q + r \le p$) for $d = 1, 2, 3$: largest
eigenvalues $0, 30, 36$. -/
theorem witness_K421 :
    qmcMaxEigenvalue 1 (completeTripartiteGraph 4 2 1) = 0 ∧
    qmcMaxEigenvalue 2 (completeTripartiteGraph 4 2 1) = 30 ∧
    qmcMaxEigenvalue 3 (completeTripartiteGraph 4 2 1) = 36 ∧
    (qmcHamiltonian 2 (completeTripartiteGraph 4 2 1)).HasEigenvalue (30 : ℂ) ∧
    (qmcHamiltonian 3 (completeTripartiteGraph 4 2 1)).HasEigenvalue (36 : ℂ) := by
  have h1 : qmcMaxEigenvalue 1 (completeTripartiteGraph 4 2 1) = 0 :=
    qmcMaxEigenvalue_one_completeTripartiteGraph 4 2 1
  have h2 : qmcMaxEigenvalue 2 (completeTripartiteGraph 4 2 1) = 30 := by
    rw [qmcMaxEigenvalue_two_completeTripartiteGraph_of_ge (n := 7)
      rfl (by decide) (by decide) (by decide) (by decide)]
    norm_num
  have h3 : qmcMaxEigenvalue 3 (completeTripartiteGraph 4 2 1) = 36 := by
    rw [qmcMaxEigenvalue_three_completeTripartiteGraph (n := 7) rfl
      (by decide) (by decide) (by decide)]
    norm_num
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · have h2' := (isGreatest_qmcMaxEigenvalue (by decide : 0 < 2)
      (completeTripartiteGraph 4 2 1)).1
    rw [h2] at h2'
    simpa using h2'
  · have h3' := (isGreatest_qmcMaxEigenvalue (by decide : 0 < 3)
      (completeTripartiteGraph 4 2 1)).1
    rw [h3] at h3'
    simpa using h3'

/-- Intended-domain witness on $K_{2,2,1}$ ($n = 5 = 2 \cdot 2 + 1$, $p < q + r$ odd) for
$d = 1, 2, 3$: largest eigenvalues $0, 16, 24$. -/
theorem witness_K221 :
    qmcMaxEigenvalue 1 (completeTripartiteGraph 2 2 1) = 0 ∧
    qmcMaxEigenvalue 2 (completeTripartiteGraph 2 2 1) = 16 ∧
    qmcMaxEigenvalue 3 (completeTripartiteGraph 2 2 1) = 24 ∧
    (qmcHamiltonian 2 (completeTripartiteGraph 2 2 1)).HasEigenvalue (16 : ℂ) ∧
    (qmcHamiltonian 3 (completeTripartiteGraph 2 2 1)).HasEigenvalue (24 : ℂ) := by
  have h1 : qmcMaxEigenvalue 1 (completeTripartiteGraph 2 2 1) = 0 :=
    qmcMaxEigenvalue_one_completeTripartiteGraph 2 2 1
  have h2 : qmcMaxEigenvalue 2 (completeTripartiteGraph 2 2 1) = 16 := by
    rw [qmcMaxEigenvalue_two_completeTripartiteGraph_of_lt_odd (n := 5) (k := 2)
      rfl (by decide) (by decide) (by decide) (by decide) rfl]
    norm_num
  have h3 : qmcMaxEigenvalue 3 (completeTripartiteGraph 2 2 1) = 24 := by
    rw [qmcMaxEigenvalue_three_completeTripartiteGraph (n := 5) rfl
      (by decide) (by decide) (by decide)]
    norm_num
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · have h2' := (isGreatest_qmcMaxEigenvalue (by decide : 0 < 2)
      (completeTripartiteGraph 2 2 1)).1
    rw [h2] at h2'
    simpa using h2'
  · have h3' := (isGreatest_qmcMaxEigenvalue (by decide : 0 < 3)
      (completeTripartiteGraph 2 2 1)).1
    rw [h3] at h3'
    simpa using h3'

end Papers.arxiv_2512_03740
