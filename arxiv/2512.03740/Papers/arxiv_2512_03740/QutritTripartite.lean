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

public import Papers.arxiv_2512_03740.MinimalTableau

/-!
# Qutrit ($d = 3$) Tripartite Quantum Max-Cut Maximization

Complete formalization of the $d = 3$ combinatorial maximization of the tripartite block eigenvalue
functional $\Xi(\lambda, \mu, \nu, \zeta)$ from Subsection 3.2 (`\label{sec:d3}`,
`swaps2.tex:683, 689-755, 763-778, 789-800`) of *Quantum Max Cut for complete tripartite graphs*
(`arXiv:2512.03740v1`).

For $p \ge q \ge r > 0$ and $n = p + q + r$, we construct the height-$3$ partition
$\lambda^* = (p, q, r) \vdash n$ (`optimalQutritPartition`), establish Littlewood–Richardson
validity and the closed-form eigenvalue identity at $(\lambda^*, (p), (q), (r))$, and formalize all
five Robin Hood reduction stages (a)–(e) (`swaps2.tex:693-755, 763-778, 789-799`) on minimal
Littlewood–Richardson three-row chains $\mu \le \tau \le \lambda$ to prove that
$\Xi(\lambda, \mu, \nu, \zeta)$ attains its maximum over all valid tuples with
$\mathrm{ht}(\lambda) \le 3$ at $((p, q, r), (p), (q), (r))$.

## Main declarations

- `Papers.arxiv_2512_03740.optimalQutritPartition`: the optimal three-row partition $(p, q, r)$
  of $p + q + r$ for $q \le p$ and $r \le q$.
- `Papers.arxiv_2512_03740.partitionHeight_optimalQutritPartition`,
  `Papers.arxiv_2512_03740.partitionHeight_optimalQutritPartition_le`: height characterization
  ($\mathrm{ht}(p, q, r) = 3$ when $0 < r$, and $\le 3$ unconditionally).
- `Papers.arxiv_2512_03740.isValidLRTuple_optimalQutritPartition`: validity of the tuple
  $((p, q, r), (p), (q), (r))$.
- `Papers.arxiv_2512_03740.cliqueEigenvalue_optimalQutritPartition`,
  `Papers.arxiv_2512_03740.xiValue_optimalQutritPartition`: closed-form value
  $2 (p + q + r)(2 + p + q) - 2(p^2 + q + q^2 + p(2 + q))$.
- `Papers.arxiv_2512_03740.xiValue_le_optimalQutritPartition`: global upper bound over all valid
  tuples $(\lambda, \mu, \nu, \zeta)$ with $\mathrm{ht}(\lambda) \le 3$ when $0 < r \le q \le p$.

## Source correspondence

Source file: `swaps2.tex` (`arXiv:2512.03740v1`)

- `\label{th:main}`(b) (`swaps2.tex:569-570`) & Subsection 3.2 (`\label{sec:d3}`,
  `swaps2.tex:683, 689-755, 763-778, 789-800`): `optimalQutritPartition`,
  `partitionHeight_optimalQutritPartition`, `isValidLRTuple_optimalQutritPartition`,
  `xiValue_optimalQutritPartition`, `xiValue_le_optimalQutritPartition`.
  - Stage (a) (`swaps2.tex:693-712`, moving white boxes out of row $3$): `exists_stageA`.
  - Stage (b) (`swaps2.tex:714-722`, moving black boxes out of row $1$): `exists_stageB`.
  - Stage (c) (`swaps2.tex:726-755, 763-769`, moving white boxes from row $2$ to row $1$):
    `exists_stageC`.
  - Stage (d) (`swaps2.tex:773-778`, moving black boxes from row $2$ to row $3$): `exists_stageD`.
  - Stage (e) (`swaps2.tex:789-799`, concentrating grey boxes into row $2$): `stageE_step1`,
    `stageE_step2`, `chainScore_le_optimalChain`.

## Formalization Notes

None in Subsection 3.2 (note that distinct valid height-$3$ tuples can tie for the maximal $\Xi$
value, e.g. $((2, 2, 2), (2, 1), (2), (1))$ and $((3, 2, 1), (3), (2), (1))$ both yield $\Xi = 30$
for $K_{3,2,1}$, so individual Robin Hood steps establish non-decrease $\Xi \le \Xi'$ alongside a
strictly decreasing termination measure).
-/

public section

namespace Papers.arxiv_2512_03740

/-! ### Section 1: Optimal height-$3$ partition $(p, q, r)$ and closed-form $\Xi$ value -/

/-- The three-row partition $\lambda = (p, q, r) \vdash p + q + r$ of height at most $3$ (and exact
height $3$ when $0 < r$) for $q \le p$ and $r \le q$, maximizing the qutrit ($d = 3$) objective
$\Xi$ on $K_{p,q,r}$ when $0 < r$. -/
def optimalQutritPartition (p q r : ℕ) (hpq : q ≤ p) (hqr : r ≤ q) : (p + q + r).Partition :=
  threeRowPartition p q r hpq hqr rfl

theorem optimalQutritPartition_def (p q r : ℕ) (hpq : q ≤ p) (hqr : r ≤ q) :
    optimalQutritPartition p q r hpq hqr = threeRowPartition p q r hpq hqr rfl := (rfl)

/-- Every `optimalQutritPartition p q r hpq hqr` has height at most $3$. -/
theorem partitionHeight_optimalQutritPartition_le (p q r : ℕ) (hpq : q ≤ p) (hqr : r ≤ q) :
    partitionHeight (optimalQutritPartition p q r hpq hqr) ≤ 3 := by
  rw [optimalQutritPartition_def]
  exact partitionHeight_threeRowPartition_le p q r hpq hqr rfl

/-- When $0 < r$, `optimalQutritPartition p q r hpq hqr` has exact height $3$. -/
theorem partitionHeight_optimalQutritPartition {p q r : ℕ} (hpq : q ≤ p) (hqr : r ≤ q)
    (hr : 0 < r) :
    partitionHeight (optimalQutritPartition p q r hpq hqr) = 3 := by
  rw [optimalQutritPartition_def, partitionHeight_threeRowPartition, ite_eq_left hr]

/-- For $q \le p$ and $r \le q$, $((p, q, r), (p), (q), (r))$ is a valid Littlewood–Richardson
tuple via the intermediate two-row partition $\tau = (p, q, 0) \vdash p + q$. -/
theorem isValidLRTuple_optimalQutritPartition (p q r : ℕ) (hpq : q ≤ p) (hqr : r ≤ q) :
    IsValidLRTuple (optimalQutritPartition p q r hpq hqr)
      (Nat.Partition.indiscrete p) (Nat.Partition.indiscrete q) (Nat.Partition.indiscrete r) := by
  let mu3 : p.Partition := threeRowPartition p 0 0 (Nat.zero_le p) le_rfl (by omega)
  let nu3 : q.Partition := threeRowPartition q 0 0 (Nat.zero_le q) le_rfl (by omega)
  let z3 : r.Partition := threeRowPartition r 0 0 (Nat.zero_le r) le_rfl (by omega)
  let tau : (p + q).Partition := threeRowPartition p q 0 hpq (Nat.zero_le q) (by omega)
  let lam : (p + q + r).Partition := optimalQutritPartition p q r hpq hqr
  have h1 : YoungDiagram.ofPartition mu3 ≤ YoungDiagram.ofPartition tau := by simp [mu3, tau]
  have h2 : YoungDiagram.ofPartition tau ≤ YoungDiagram.ofPartition lam := by
    simp [tau, lam, optimalQutritPartition_def]
  have hmin1 : minimalLRPartition mu3 tau h1 = nu3 :=
    minimalLRPartition_threeRowPartition_eq h1 (by omega) (by omega) (by omega)
  have hmin2 : minimalLRPartition tau lam h2 = z3 :=
    minimalLRPartition_threeRowPartition_eq h2 (by omega) (by omega) (by omega)
  have hval := isValidLRTuple_minimalLRPartition lam mu3 tau h1 h2
  rwa [hmin1, hmin2, show mu3 = Nat.Partition.indiscrete p from threeRowPartition_zero_zero p,
    show nu3 = Nat.Partition.indiscrete q from threeRowPartition_zero_zero q,
    show z3 = Nat.Partition.indiscrete r from threeRowPartition_zero_zero r] at hval

/-- Simplified bilinear formula for the clique eigenvalue $\eta_{(p, q, r)}$. -/
theorem cliqueEigenvalue_optimalQutritPartition (p q r : ℕ) (hpq : q ≤ p) (hqr : r ≤ q) :
    cliqueEigenvalue (optimalQutritPartition p q r hpq hqr) =
      2 * ((p : ℤ) * q + p * r + q * r + q + 2 * r) := by
  rw [optimalQutritPartition_def, cliqueEigenvalue_threeRowPartition]
  push_cast
  ring

/-- Closed-form value of $\Xi$ at the optimal qutrit tuple $((p, q, r), (p), (q), (r))$, matching
$2 n (2 + p + q) - 2 (p^2 + q + q^2 + p (2 + q))$ for $n = p + q + r$. -/
theorem xiValue_optimalQutritPartition (p q r : ℕ) (hpq : q ≤ p) (hqr : r ≤ q) :
    xiValue (optimalQutritPartition p q r hpq hqr)
        (Nat.Partition.indiscrete p) (Nat.Partition.indiscrete q) (Nat.Partition.indiscrete r) =
      2 * (p + q + r : ℤ) * (2 + p + q) -
        2 * ((p : ℤ) ^ 2 + q + q ^ 2 + p * (2 + q)) := by
  rw [xiValue_indiscrete, cliqueEigenvalue_optimalQutritPartition]
  ring

/-! ### Section 2: Three-row chains, quadratic score, and dominance monotonicity -/

private structure ThreeRowChain (p q r : ℕ) where
  (m₀ m₁ m₂ t₀ t₁ t₂ l₀ l₁ l₂ : ℕ)
  (hm₁₀ : m₁ ≤ m₀) (hm₂₁ : m₂ ≤ m₁) (hm_sum : m₀ + m₁ + m₂ = p)
  (ht₁₀ : t₁ ≤ t₀) (ht₂₁ : t₂ ≤ t₁) (ht_sum : t₀ + t₁ + t₂ = p + q)
  (hl₁₀ : l₁ ≤ l₀) (hl₂₁ : l₂ ≤ l₁) (hl_sum : l₀ + l₁ + l₂ = p + q + r)
  (hmt₀ : m₀ ≤ t₀) (hmt₁ : m₁ ≤ t₁) (hmt₂ : m₂ ≤ t₂)
  (htl₀ : t₀ ≤ l₀) (htl₁ : t₁ ≤ l₁) (htl₂ : t₂ ≤ l₂)

private def mkChain {p q r : ℕ} (m₀ m₁ m₂ t₀ t₁ t₂ l₀ l₁ l₂ : ℕ)
    (hv : m₁ ≤ m₀ ∧ m₂ ≤ m₁ ∧ m₀ + m₁ + m₂ = p ∧ t₁ ≤ t₀ ∧ t₂ ≤ t₁ ∧ t₀ + t₁ + t₂ = p + q ∧
      l₁ ≤ l₀ ∧ l₂ ≤ l₁ ∧ l₀ + l₁ + l₂ = p + q + r ∧ m₀ ≤ t₀ ∧ m₁ ≤ t₁ ∧ m₂ ≤ t₂ ∧
      t₀ ≤ l₀ ∧ t₁ ≤ l₁ ∧ t₂ ≤ l₂) : ThreeRowChain p q r :=
  ⟨m₀, m₁, m₂, t₀, t₁, t₂, l₀, l₁, l₂, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1,
    hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1,
    hv.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.1,
    hv.2.2.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private def lrRow0 (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) : ℕ :=
  (a₂ - a₁) + (min b₂ a₁ - b₁) + (min c₂ b₁ - c₁)

private def lrRow1 (a₁ b₁ b₂ c₂ : ℕ) : ℕ :=
  (b₂ - min b₂ a₁) + (min c₂ a₁ - min c₂ b₁)

private def lrRow2 (a₁ c₂ : ℕ) : ℕ :=
  c₂ - min c₂ a₁

private theorem lrRow_valid {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (hba₁ : b₁ ≤ a₁) (hcb₁ : c₁ ≤ b₁) (hba₂ : b₂ ≤ a₂) (hcb₂ : c₂ ≤ b₂)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) :
    lrRow1 a₁ b₁ b₂ c₂ ≤ lrRow0 a₁ b₁ c₁ a₂ b₂ c₂ ∧
      lrRow2 a₁ c₂ ≤ lrRow1 a₁ b₁ b₂ c₂ ∧
      lrRow0 a₁ b₁ c₁ a₂ b₂ c₂ + lrRow1 a₁ b₁ b₂ c₂ + lrRow2 a₁ c₂ =
        (a₂ + b₂ + c₂) - (a₁ + b₁ + c₁) := by
  unfold lrRow0 lrRow1 lrRow2
  omega

private def sqSum (a b c : ℕ) : ℤ :=
  (a : ℤ) ^ 2 + ((b : ℤ) - 1) ^ 2 + ((c : ℤ) - 2) ^ 2

private theorem sqSum_le_of_dom {a b c a' b' c' : ℕ}
    (hba : b ≤ a) (hcb : c ≤ b) (hsum : a + b + c = a' + b' + c')
    (ha : a ≤ a') (hc : c' ≤ c) :
    sqSum a b c ≤ sqSum a' b' c' := by
  unfold sqSum
  have hsumZ : (a : ℤ) + b + c = (a' : ℤ) + b' + c' := by exact_mod_cast hsum
  have hbaZ : (b : ℤ) ≤ a := by exact_mod_cast hba
  have hcbZ : (c : ℤ) ≤ b := by exact_mod_cast hcb
  have haZ : (a : ℤ) ≤ a' := by exact_mod_cast ha
  have hcZ : (c' : ℤ) ≤ c := by exact_mod_cast hc
  have hb' : (b' : ℤ) = b + (c - c') - (a' - a) := by linarith
  by_cases hxy : (c : ℤ) - c' ≤ (a' : ℤ) - a
  · have hid : ((a' : ℤ) ^ 2 + ((b' : ℤ) - 1) ^ 2 + ((c' : ℤ) - 2) ^ 2) -
        ((a : ℤ) ^ 2 + ((b : ℤ) - 1) ^ 2 + ((c : ℤ) - 2) ^ 2) =
        2 * (((a' : ℤ) - a) - ((c : ℤ) - c')) *
          (((a : ℤ) - b) + ((c : ℤ) - c') + (((a' : ℤ) - a) - ((c : ℤ) - c')) + 1) +
        2 * ((c : ℤ) - c') * (((a : ℤ) - c) + ((c : ℤ) - c') + 2) := by rw [hb']; ring
    have h1 : 0 ≤ 2 * (((a' : ℤ) - a) - ((c : ℤ) - c')) *
        (((a : ℤ) - b) + ((c : ℤ) - c') + (((a' : ℤ) - a) - ((c : ℤ) - c')) + 1) :=
      mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ 2 * ((c : ℤ) - c') * (((a : ℤ) - c) + ((c : ℤ) - c') + 2) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · have hid : ((a' : ℤ) ^ 2 + ((b' : ℤ) - 1) ^ 2 + ((c' : ℤ) - 2) ^ 2) -
        ((a : ℤ) ^ 2 + ((b : ℤ) - 1) ^ 2 + ((c : ℤ) - 2) ^ 2) =
        2 * (((c : ℤ) - c') - ((a' : ℤ) - a)) * (((b : ℤ) - c) + ((c : ℤ) - c') + 1) +
        2 * ((a' : ℤ) - a) * (((a : ℤ) - c) + ((a' : ℤ) - a) + 2) := by rw [hb']; ring
    have h1 : 0 ≤ 2 * (((c : ℤ) - c') - ((a' : ℤ) - a)) * (((b : ℤ) - c) + ((c : ℤ) - c') + 1) :=
      mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ 2 * ((a' : ℤ) - a) * (((a : ℤ) - c) + ((a' : ℤ) - a) + 2) :=
      mul_nonneg (by linarith) (by linarith)
    linarith

private theorem sqSum_lrRow_le {a₁ b₁ c₁ a₂ b₂ c₂ a₁' b₁' c₁' a₂' b₂' c₂' : ℕ}
    (hba₁ : b₁ ≤ a₁) (hcb₁ : c₁ ≤ b₁) (hba₂ : b₂ ≤ a₂) (hcb₂ : c₂ ≤ b₂)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂)
    (hba₁' : b₁' ≤ a₁') (hcb₁' : c₁' ≤ b₁') (hba₂' : b₂' ≤ a₂') (hcb₂' : c₂' ≤ b₂')
    (ha' : a₁' ≤ a₂') (hb' : b₁' ≤ b₂') (hc' : c₁' ≤ c₂')
    (hdiff : (a₂ + b₂ + c₂) - (a₁ + b₁ + c₁) = (a₂' + b₂' + c₂') - (a₁' + b₁' + c₁'))
    (hr0 : lrRow0 a₁ b₁ c₁ a₂ b₂ c₂ ≤ lrRow0 a₁' b₁' c₁' a₂' b₂' c₂')
    (hr2 : lrRow2 a₁' c₂' ≤ lrRow2 a₁ c₂) :
    sqSum (lrRow0 a₁ b₁ c₁ a₂ b₂ c₂) (lrRow1 a₁ b₁ b₂ c₂) (lrRow2 a₁ c₂) ≤
      sqSum (lrRow0 a₁' b₁' c₁' a₂' b₂' c₂') (lrRow1 a₁' b₁' b₂' c₂') (lrRow2 a₁' c₂') := by
  have hv := lrRow_valid hba₁ hcb₁ hba₂ hcb₂ ha hb hc
  have hv' := lrRow_valid hba₁' hcb₁' hba₂' hcb₂' ha' hb' hc'
  exact sqSum_le_of_dom hv.1 hv.2.1 (hv.2.2.trans (hdiff.trans hv'.2.2.symm)) hr0 hr2

private def ThreeRowChain.nuScore {p q r : ℕ} (C : ThreeRowChain p q r) : ℤ :=
  sqSum (lrRow0 C.m₀ C.m₁ C.m₂ C.t₀ C.t₁ C.t₂) (lrRow1 C.m₀ C.m₁ C.t₁ C.t₂) (lrRow2 C.m₀ C.t₂)

private def ThreeRowChain.zScore {p q r : ℕ} (C : ThreeRowChain p q r) : ℤ :=
  sqSum (lrRow0 C.t₀ C.t₁ C.t₂ C.l₀ C.l₁ C.l₂) (lrRow1 C.t₀ C.t₁ C.l₁ C.l₂) (lrRow2 C.t₀ C.l₂)

private def chainScore {p q r : ℕ} (C : ThreeRowChain p q r) : ℤ :=
  sqSum C.m₀ C.m₁ C.m₂ + C.nuScore + C.zScore - sqSum C.l₀ C.l₁ C.l₂

private theorem nuScore_le {p q r : ℕ} (C C' : ThreeRowChain p q r)
    (hr0 : lrRow0 C.m₀ C.m₁ C.m₂ C.t₀ C.t₁ C.t₂ ≤ lrRow0 C'.m₀ C'.m₁ C'.m₂ C'.t₀ C'.t₁ C'.t₂)
    (hr2 : lrRow2 C'.m₀ C'.t₂ ≤ lrRow2 C.m₀ C.t₂) :
    C.nuScore ≤ C'.nuScore :=
  sqSum_lrRow_le C.hm₁₀ C.hm₂₁ C.ht₁₀ C.ht₂₁ C.hmt₀ C.hmt₁ C.hmt₂
    C'.hm₁₀ C'.hm₂₁ C'.ht₁₀ C'.ht₂₁ C'.hmt₀ C'.hmt₁ C'.hmt₂
    (by have := C.hm_sum; have := C.ht_sum; have := C'.hm_sum; have := C'.ht_sum; omega) hr0 hr2

private theorem zScore_le {p q r : ℕ} (C C' : ThreeRowChain p q r)
    (hr0 : lrRow0 C.t₀ C.t₁ C.t₂ C.l₀ C.l₁ C.l₂ ≤ lrRow0 C'.t₀ C'.t₁ C'.t₂ C'.l₀ C'.l₁ C'.l₂)
    (hr2 : lrRow2 C'.t₀ C'.l₂ ≤ lrRow2 C.t₀ C.l₂) :
    C.zScore ≤ C'.zScore :=
  sqSum_lrRow_le C.ht₁₀ C.ht₂₁ C.hl₁₀ C.hl₂₁ C.htl₀ C.htl₁ C.htl₂
    C'.ht₁₀ C'.ht₂₁ C'.hl₁₀ C'.hl₂₁ C'.htl₀ C'.htl₁ C'.htl₂
    (by have := C.ht_sum; have := C.hl_sum; have := C'.ht_sum; have := C'.hl_sum; omega) hr0 hr2

private theorem chainScore_le_of_parts {p q r : ℕ} (C C' : ThreeRowChain p q r)
    (hml : sqSum C.m₀ C.m₁ C.m₂ - sqSum C.l₀ C.l₁ C.l₂ ≤
      sqSum C'.m₀ C'.m₁ C'.m₂ - sqSum C'.l₀ C'.l₁ C'.l₂)
    (hnu0 : lrRow0 C.m₀ C.m₁ C.m₂ C.t₀ C.t₁ C.t₂ ≤ lrRow0 C'.m₀ C'.m₁ C'.m₂ C'.t₀ C'.t₁ C'.t₂)
    (hnu2 : lrRow2 C'.m₀ C'.t₂ ≤ lrRow2 C.m₀ C.t₂)
    (hz0 : lrRow0 C.t₀ C.t₁ C.t₂ C.l₀ C.l₁ C.l₂ ≤ lrRow0 C'.t₀ C'.t₁ C'.t₂ C'.l₀ C'.l₁ C'.l₂)
    (hz2 : lrRow2 C'.t₀ C'.l₂ ≤ lrRow2 C.t₀ C.l₂) :
    chainScore C ≤ chainScore C' := by
  have hnu := nuScore_le C C' hnu0 hnu2
  have hz := zScore_le C C' hz0 hz2
  unfold chainScore; linarith

private def optimalChain (p q r : ℕ) (hpq : q ≤ p) (hqr : r ≤ q) : ThreeRowChain p q r :=
  mkChain p 0 0 p q 0 p q r (by omega)

private theorem nuScore_le_sqSum_q {p q r : ℕ} (C : ThreeRowChain p q r) :
    C.nuScore ≤ sqSum q 0 0 := by
  have hv := lrRow_valid C.hm₁₀ C.hm₂₁ C.ht₁₀ C.ht₂₁ C.hmt₀ C.hmt₁ C.hmt₂
  have hq : lrRow0 C.m₀ C.m₁ C.m₂ C.t₀ C.t₁ C.t₂ +
      lrRow1 C.m₀ C.m₁ C.t₁ C.t₂ + lrRow2 C.m₀ C.t₂ = q := by
    have := C.hm_sum; have := C.ht_sum; omega
  exact sqSum_le_of_dom hv.1 hv.2.1 (by omega) (by omega) (Nat.zero_le _)

private theorem zScore_le_sqSum_r {p q r : ℕ} (C : ThreeRowChain p q r) :
    C.zScore ≤ sqSum r 0 0 := by
  have hv := lrRow_valid C.ht₁₀ C.ht₂₁ C.hl₁₀ C.hl₂₁ C.htl₀ C.htl₁ C.htl₂
  have hr : lrRow0 C.t₀ C.t₁ C.t₂ C.l₀ C.l₁ C.l₂ +
      lrRow1 C.t₀ C.t₁ C.l₁ C.l₂ + lrRow2 C.t₀ C.l₂ = r := by
    have := C.ht_sum; have := C.hl_sum; omega
  exact sqSum_le_of_dom hv.1 hv.2.1 (by omega) (by omega) (Nat.zero_le _)

private theorem chainScore_optimalChain (p q r : ℕ) (hpq : q ≤ p) (hqr : r ≤ q) :
    chainScore (optimalChain p q r hpq hqr) =
      sqSum p 0 0 + sqSum q 0 0 + sqSum r 0 0 - sqSum p q r := by
  unfold chainScore ThreeRowChain.nuScore ThreeRowChain.zScore optimalChain mkChain; dsimp only
  rw [show lrRow0 p 0 0 p q 0 = q by unfold lrRow0; omega,
    show lrRow1 p 0 q 0 = 0 by unfold lrRow1; omega, show lrRow2 p 0 = 0 by unfold lrRow2; omega,
    show lrRow0 p q 0 p q r = r by unfold lrRow0; omega,
    show lrRow1 p q q r = 0 by unfold lrRow1; omega, show lrRow2 p r = 0 by unfold lrRow2; omega]

private theorem minimalLRPartition_congr {a b : ℕ} {mu mu' : a.Partition}
    {tau tau' : (a + b).Partition} (hmu : mu = mu') (htau : tau = tau')
    (h : YoungDiagram.ofPartition mu ≤ YoungDiagram.ofPartition tau)
    (h' : YoungDiagram.ofPartition mu' ≤ YoungDiagram.ofPartition tau') :
    minimalLRPartition mu tau h = minimalLRPartition mu' tau' h' := by
  subst hmu htau; rfl

private theorem exists_threeRowChain_le {p q r : ℕ}
    {lam : (p + q + r).Partition} {mu : p.Partition} {nu : q.Partition} {zeta : r.Partition}
    (hht : partitionHeight lam ≤ 3) (hval : IsValidLRTuple lam mu nu zeta) :
    ∃ C : ThreeRowChain p q r,
      xiValue lam mu nu zeta ≤
        ((p + q + r : ℤ) ^ 2 - (p : ℤ) ^ 2 - (q : ℤ) ^ 2 - (r : ℤ) ^ 2 - 10) + chainScore C := by
  obtain ⟨tau, h1, h2, _, hxi⟩ := exists_minimal_chain_le_xiValue hval
  have htau := (partitionHeight_le_of_isSubpartition ((isSubpartition_iff _ _).mpr h2)).trans hht
  have hmu := (partitionHeight_le_of_isSubpartition ((isSubpartition_iff _ _).mpr h1)).trans htau
  let Dmu := YoungDiagram.ofPartition mu; let Dtau := YoungDiagram.ofPartition tau
  let Dlam := YoungDiagram.ofPartition lam
  have hm₁₀ := Dmu.rowLen_anti 0 1 (by omega); have hm₂₁ := Dmu.rowLen_anti 1 2 (by omega)
  have ht₁₀ := Dtau.rowLen_anti 0 1 (by omega); have ht₂₁ := Dtau.rowLen_anti 1 2 (by omega)
  have hl₁₀ := Dlam.rowLen_anti 0 1 (by omega); have hl₂₁ := Dlam.rowLen_anti 1 2 (by omega)
  have hm_sum := rowLen_sum_of_height_le_three hmu
  have ht_sum := rowLen_sum_of_height_le_three htau
  have hl_sum := rowLen_sum_of_height_le_three hht
  let C : ThreeRowChain p q r :=
    ⟨Dmu.rowLen 0, Dmu.rowLen 1, Dmu.rowLen 2, Dtau.rowLen 0, Dtau.rowLen 1, Dtau.rowLen 2,
      Dlam.rowLen 0, Dlam.rowLen 1, Dlam.rowLen 2, hm₁₀, hm₂₁, hm_sum, ht₁₀, ht₂₁, ht_sum,
      hl₁₀, hl₂₁, hl_sum, YoungDiagram.rowLen_le_of_le h1 0, YoungDiagram.rowLen_le_of_le h1 1,
      YoungDiagram.rowLen_le_of_le h1 2, YoungDiagram.rowLen_le_of_le h2 0,
      YoungDiagram.rowLen_le_of_le h2 1, YoungDiagram.rowLen_le_of_le h2 2⟩
  refine ⟨C, hxi.trans (le_of_eq ?_)⟩
  have hmu_eq := eq_threeRowPartition_of_height_le_three hmu
  have htau_eq := eq_threeRowPartition_of_height_le_three htau
  have hlam_eq := eq_threeRowPartition_of_height_le_three hht
  have h1' : YoungDiagram.ofPartition (threeRowPartition _ _ _ hm₁₀ hm₂₁ hm_sum) ≤
      YoungDiagram.ofPartition (threeRowPartition _ _ _ ht₁₀ ht₂₁ ht_sum) := by
    rwa [← hmu_eq, ← htau_eq]
  have h2' : YoungDiagram.ofPartition (threeRowPartition _ _ _ ht₁₀ ht₂₁ ht_sum) ≤
      YoungDiagram.ofPartition (threeRowPartition _ _ _ hl₁₀ hl₂₁ hl_sum) := by
    rwa [← htau_eq, ← hlam_eq]
  have hnu_eq : cliqueEigenvalue (minimalLRPartition mu tau h1) =
      cliqueEigenvalue (minimalLRPartition _ _ h1') :=
    congrArg cliqueEigenvalue (minimalLRPartition_congr hmu_eq htau_eq h1 h1')
  have hz_eq : cliqueEigenvalue (minimalLRPartition tau lam h2) =
      cliqueEigenvalue (minimalLRPartition _ _ h2') :=
    congrArg cliqueEigenvalue (minimalLRPartition_congr htau_eq hlam_eq h2 h2')
  rw [xiValue_def, hnu_eq, hz_eq, hlam_eq, hmu_eq, cliqueEigenvalue_threeRowPartition,
    cliqueEigenvalue_threeRowPartition, cliqueEigenvalue_minimalLRPartition_threeRowPartition h1',
    cliqueEigenvalue_minimalLRPartition_threeRowPartition h2']
  unfold chainScore ThreeRowChain.nuScore ThreeRowChain.zScore sqSum lrRow0 lrRow1 lrRow2
  dsimp only [C, Dmu, Dtau, Dlam]; push_cast; ring

/-! ### Section 3: Stage (a) (`swaps2.tex:693-712`) — Move white boxes from row $3$ to row $1$ -/

private theorem ThreeRowChain.forall_iff {p q r : ℕ} (P : ThreeRowChain p q r → Prop) :
    (∀ C, P C) ↔ ∀ (m₀ m₁ m₂ t₀ t₁ t₂ l₀ l₁ l₂ : ℕ)
      (hm₁₀ : m₁ ≤ m₀) (hm₂₁ : m₂ ≤ m₁) (hm_sum : m₀ + m₁ + m₂ = p)
      (ht₁₀ : t₁ ≤ t₀) (ht₂₁ : t₂ ≤ t₁) (ht_sum : t₀ + t₁ + t₂ = p + q)
      (hl₁₀ : l₁ ≤ l₀) (hl₂₁ : l₂ ≤ l₁) (hl_sum : l₀ + l₁ + l₂ = p + q + r)
      (hmt₀ : m₀ ≤ t₀) (hmt₁ : m₁ ≤ t₁) (hmt₂ : m₂ ≤ t₂)
      (htl₀ : t₀ ≤ l₀) (htl₁ : t₁ ≤ l₁) (htl₂ : t₂ ≤ l₂),
      P ⟨m₀, m₁, m₂, t₀, t₁, t₂, l₀, l₁, l₂, hm₁₀, hm₂₁, hm_sum, ht₁₀, ht₂₁, ht_sum,
        hl₁₀, hl₂₁, hl_sum, hmt₀, hmt₁, hmt₂, htl₀, htl₁, htl₂⟩ :=
  ⟨fun h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ h _,
   fun h ⟨m₀, m₁, m₂, t₀, t₁, t₂, l₀, l₁, l₂, hm₁₀, hm₂₁, hm_sum, ht₁₀, ht₂₁, ht_sum,
     hl₁₀, hl₂₁, hl_sum, hmt₀, hmt₁, hmt₂, htl₀, htl₁, htl₂⟩ ↦
     h m₀ m₁ m₂ t₀ t₁ t₂ l₀ l₁ l₂ hm₁₀ hm₂₁ hm_sum ht₁₀ ht₂₁ ht_sum hl₁₀ hl₂₁ hl_sum
       hmt₀ hmt₁ hmt₂ htl₀ htl₁ htl₂⟩

private theorem stageA_step {p q r : ℕ} (C : ThreeRowChain p q r) (hm₂ : 0 < C.m₂) :
    ∃ C' : ThreeRowChain p q r, C'.m₂ < C.m₂ ∧ chainScore C ≤ chainScore C' := by
  revert C hm₂; rw [ThreeRowChain.forall_iff]
  intro m₀ m₁ m₂ t₀ t₁ t₂ l₀ l₁ l₂ hm₁₀ hm₂₁ hm_sum ht₁₀ ht₂₁ ht_sum hl₁₀ hl₂₁ hl_sum
    hmt₀ hmt₁ hmt₂ htl₀ htl₁ htl₂ hm₂
  let C₀ : ThreeRowChain p q r :=
    ⟨m₀, m₁, m₂, t₀, t₁, t₂, l₀, l₁, l₂, hm₁₀, hm₂₁, hm_sum, ht₁₀, ht₂₁, ht_sum,
      hl₁₀, hl₂₁, hl_sum, hmt₀, hmt₁, hmt₂, htl₀, htl₁, htl₂⟩
  change 0 < m₂ at hm₂
  change ∃ C' : ThreeRowChain p q r, C'.m₂ < m₂ ∧ chainScore C₀ ≤ chainScore C'
  by_cases hl₀m₀ : l₀ = m₀
  · -- Subcase (a)(i): only white boxes in row 1; move all m₂ white boxes from row 3 to row 1.
    let C' := mkChain (p := p) (q := q) (r := r)
      (m₀ + m₂) m₁ 0 (t₀ + m₂) t₁ (t₂ - m₂) (l₀ + m₂) l₁ (l₂ - m₂) (by omega)
    have hml : (sqSum (m₀ + m₂) m₁ 0 - sqSum m₀ m₁ m₂) -
        (sqSum (l₀ + m₂) l₁ (l₂ - m₂) - sqSum l₀ l₁ l₂) = 2 * (m₂ : ℤ) * ((l₂ : ℤ) - m₂) := by
      unfold sqSum
      have hl₂m₂ : ((l₂ - m₂ : ℕ) : ℤ) = (l₂ : ℤ) - m₂ := by omega
      rw [hl₂m₂, hl₀m₀]; push_cast; ring
    have hml_nonneg : 0 ≤ 2 * (m₂ : ℤ) * ((l₂ : ℤ) - m₂) := mul_nonneg (by omega) (by omega)
    exact ⟨C', hm₂, chainScore_le_of_parts C₀ C' (by dsimp [C₀, C', mkChain]; linarith)
      (by dsimp [C₀, C', mkChain, lrRow0]; omega) (by dsimp [C₀, C', mkChain, lrRow2]; omega)
      (by dsimp [C₀, C', mkChain, lrRow0]; omega) (by dsimp [C₀, C', mkChain, lrRow2]; omega)⟩
  · -- Subcase (a)(ii): non-white box in row 1 (m₀ < l₀).
    have hm := sqSum_le_of_dom hm₁₀ hm₂₁ (a' := m₀ + 1) (b' := m₁) (c' := m₂ - 1)
      (by omega) (by omega) (by omega)
    by_cases hm₀t₀ : m₀ < t₀
    · -- Left-most non-white box in row 1 is grey.
      let C' := mkChain (p := p) (q := q) (r := r) (m₀ + 1) m₁ (m₂ - 1) t₀ t₁ t₂ l₀ l₁ l₂ (by omega)
      exact ⟨C', by dsimp [C', mkChain]; omega,
        chainScore_le_of_parts C₀ C' (by dsimp [C₀, C', mkChain]; linarith)
          (by dsimp [C₀, C', mkChain, lrRow0]; omega) (by dsimp [C₀, C', mkChain, lrRow2]; omega)
          le_rfl le_rfl⟩
    · -- Left-most non-white box in row 1 is black (t₀ = m₀ < l₀).
      let C' := mkChain (p := p) (q := q) (r := r)
        (m₀ + 1) m₁ (m₂ - 1) (t₀ + 1) t₁ (t₂ - 1) l₀ l₁ l₂ (by omega)
      exact ⟨C', by dsimp [C', mkChain]; omega,
        chainScore_le_of_parts C₀ C' (by dsimp [C₀, C', mkChain]; linarith)
          (by dsimp [C₀, C', mkChain, lrRow0]; omega) (by dsimp [C₀, C', mkChain, lrRow2]; omega)
          (by dsimp [C₀, C', mkChain, lrRow0]; omega) (by dsimp [C₀, C', mkChain, lrRow2]; omega)⟩

private theorem exists_stageA {p q r : ℕ} (C : ThreeRowChain p q r) :
    ∃ C' : ThreeRowChain p q r, C'.m₂ = 0 ∧ chainScore C ≤ chainScore C' := by
  suffices ∀ N : ℕ, ∀ C : ThreeRowChain p q r, C.m₂ ≤ N →
      ∃ C' : ThreeRowChain p q r, C'.m₂ = 0 ∧ chainScore C ≤ chainScore C' from this C.m₂ C le_rfl
  intro N; induction N with
  | zero => exact fun C hN ↦ ⟨C, Nat.eq_zero_of_le_zero hN, le_rfl⟩
  | succ N ih =>
    intro C hN
    by_cases hm₂ : 0 < C.m₂
    · obtain ⟨C₁, hlt, hsc⟩ := stageA_step C hm₂
      obtain ⟨C', hm₂', hsc'⟩ := ih C₁ (by omega)
      exact ⟨C', hm₂', hsc.trans hsc'⟩
    · exact ⟨C, by omega, le_rfl⟩

/-! ### Section 4: Stage (b) (`swaps2.tex:714-722`) — Move black boxes out of row $1$ -/

private theorem stageB_step {p q r : ℕ} (hpq : q ≤ p) (hqr : r ≤ q)
    (C : ThreeRowChain p q r) (hm₂ : C.m₂ = 0) (htl : C.t₀ < C.l₀) :
    ∃ C' : ThreeRowChain p q r, C'.m₂ = 0 ∧
      2 * (C'.l₀ - C'.t₀) + (C'.l₁ - C'.t₁) < 2 * (C.l₀ - C.t₀) + (C.l₁ - C.t₁) ∧
      chainScore C ≤ chainScore C' := by
  revert C hm₂ htl; rw [ThreeRowChain.forall_iff]
  intro m₀ m₁ m₂ t₀ t₁ t₂ l₀ l₁ l₂ hm₁₀ hm₂₁ hm_sum ht₁₀ ht₂₁ ht_sum hl₁₀ hl₂₁ hl_sum
    hmt₀ hmt₁ hmt₂ htl₀ htl₁ htl₂ hm₂ htl
  let C₀ : ThreeRowChain p q r :=
    ⟨m₀, m₁, m₂, t₀, t₁, t₂, l₀, l₁, l₂, hm₁₀, hm₂₁, hm_sum, ht₁₀, ht₂₁, ht_sum,
      hl₁₀, hl₂₁, hl_sum, hmt₀, hmt₁, hmt₂, htl₀, htl₁, htl₂⟩
  dsimp only at hm₂ htl
  change ∃ C' : ThreeRowChain p q r, C'.m₂ = 0 ∧
    2 * (C'.l₀ - C'.t₀) + (C'.l₁ - C'.t₁) < 2 * (l₀ - t₀) + (l₁ - t₁) ∧
    chainScore C₀ ≤ chainScore C'
  by_cases ht₂ : 0 < t₂
  · -- Exchange left-most black box in row 1 with right-most grey box in row 3.
    let C' := mkChain (p := p) (q := q) (r := r) m₀ m₁ m₂ (t₀ + 1) t₁ (t₂ - 1) l₀ l₁ l₂ (by omega)
    exact ⟨C', hm₂, by dsimp [C', mkChain]; omega, chainScore_le_of_parts C₀ C' le_rfl
      (by dsimp [C₀, C', mkChain, lrRow0]; omega) (by dsimp [C₀, C', mkChain, lrRow2]; omega)
      (by dsimp [C₀, C', mkChain, lrRow0]; omega) (by dsimp [C₀, C', mkChain, lrRow2]; omega)⟩
  · -- Only black boxes in row 3 (t₂ = 0); place a black box right below a non-black box.
    by_cases hl₁t₀ : l₁ < t₀
    · -- Move a black box from row 1 to row 2 (right below a non-black box in row 1).
      let C' := mkChain (p := p) (q := q) (r := r) m₀ m₁ m₂ t₀ t₁ t₂ (l₀ - 1) (l₁ + 1) l₂ (by omega)
      have hl : sqSum (l₀ - 1) (l₁ + 1) l₂ ≤ sqSum l₀ l₁ l₂ :=
        sqSum_le_of_dom (by omega) (by omega) (by omega) (by omega) le_rfl
      exact ⟨C', hm₂, by dsimp [C', mkChain]; omega,
        chainScore_le_of_parts C₀ C' (by dsimp [C₀, C', mkChain]; linarith) le_rfl le_rfl
          (by dsimp [C₀, C', mkChain, lrRow0]; omega) (by dsimp [C₀, C', mkChain, lrRow2]; omega)⟩
    · by_cases hl₁l₀ : l₁ < l₀
      · -- Move a black box from row 1 to row 3 (since r ≤ q ≤ p forces l₂ < t₁).
        let C' := mkChain (p := p) (q := q) (r := r)
          m₀ m₁ m₂ t₀ t₁ t₂ (l₀ - 1) l₁ (l₂ + 1) (by omega)
        have hl : sqSum (l₀ - 1) l₁ (l₂ + 1) ≤ sqSum l₀ l₁ l₂ :=
          sqSum_le_of_dom (by omega) (by omega) (by omega) (by omega) (by omega)
        exact ⟨C', hm₂, by dsimp [C', mkChain]; omega,
          chainScore_le_of_parts C₀ C' (by dsimp [C₀, C', mkChain]; linarith) le_rfl le_rfl
            (by dsimp [C₀, C', mkChain, lrRow0]; omega) (by dsimp [C₀, C', mkChain, lrRow2]; omega)⟩
      · -- l₁ = l₀: move a black box from row 2 to row 3 (since l₂ < t₁ < t₀ + 1 ≤ l₁).
        let C' := mkChain (p := p) (q := q) (r := r)
          m₀ m₁ m₂ t₀ t₁ t₂ l₀ (l₁ - 1) (l₂ + 1) (by omega)
        have hl : sqSum l₀ (l₁ - 1) (l₂ + 1) ≤ sqSum l₀ l₁ l₂ :=
          sqSum_le_of_dom (by omega) (by omega) (by omega) le_rfl (by omega)
        exact ⟨C', hm₂, by dsimp [C', mkChain]; omega,
          chainScore_le_of_parts C₀ C' (by dsimp [C₀, C', mkChain]; linarith) le_rfl le_rfl
            (by dsimp [C₀, C', mkChain, lrRow0]; omega) (by dsimp [C₀, C', mkChain, lrRow2]; omega)⟩

private theorem exists_stageB {p q r : ℕ} (hpq : q ≤ p) (hqr : r ≤ q)
    (C : ThreeRowChain p q r) (hm₂ : C.m₂ = 0) :
    ∃ C' : ThreeRowChain p q r, C'.m₂ = 0 ∧ C'.t₀ = C'.l₀ ∧ chainScore C ≤ chainScore C' := by
  suffices ∀ N : ℕ, ∀ C : ThreeRowChain p q r, C.m₂ = 0 →
      2 * (C.l₀ - C.t₀) + (C.l₁ - C.t₁) ≤ N →
      ∃ C' : ThreeRowChain p q r, C'.m₂ = 0 ∧ C'.t₀ = C'.l₀ ∧ chainScore C ≤ chainScore C' from
    this (2 * (C.l₀ - C.t₀) + (C.l₁ - C.t₁)) C hm₂ le_rfl
  intro N; induction N with
  | zero => intro C hm₂ hN; have := C.htl₀; exact ⟨C, hm₂, by omega, le_rfl⟩
  | succ N ih =>
    intro C hm₂ hN
    by_cases htl : C.t₀ < C.l₀
    · obtain ⟨C₁, hm₂₁, hlt, hsc⟩ := stageB_step hpq hqr C hm₂ htl
      obtain ⟨C', hm₂', heq, hsc'⟩ := ih C₁ hm₂₁ (by omega)
      exact ⟨C', hm₂', heq, hsc.trans hsc'⟩
    · have := C.htl₀; exact ⟨C, hm₂, by omega, le_rfl⟩

/-! ### Section 5: Stage (c) (`swaps2.tex:726-769`) — Move white boxes from row $2$ to row $1$ -/

-- Score bound against `optimalChain` when row 1 is all white (`m₀ = t₀ = l₀`), `m₂ = 0`, and
-- `t₁ = l₁` (covers both Subcase (c)(iii) for `0 < m₁` and Stage (e)(ii) for `m₁ = 0`).
private theorem chainScore_le_optimalChain_of_white_row1_no_black_row2
    {p q r : ℕ} (hpq : q ≤ p) (hqr : r ≤ q) (hr : 0 < r)
    (C : ThreeRowChain p q r) (hm₂ : C.m₂ = 0) (hm₀t₀ : C.m₀ = C.t₀)
    (ht₀l₀ : C.t₀ = C.l₀) (ht₁l₁ : C.t₁ = C.l₁) :
    chainScore C ≤ chainScore (optimalChain p q r hpq hqr) := by
  revert C hm₂ hm₀t₀ ht₀l₀ ht₁l₁; rw [ThreeRowChain.forall_iff]
  intro m₀ m₁ m₂ t₀ t₁ t₂ l₀ l₁ l₂ hm₁₀ hm₂₁ hm_sum ht₁₀ ht₂₁ ht_sum hl₁₀ hl₂₁ hl_sum
    hmt₀ hmt₁ hmt₂ htl₀ htl₁ htl₂ hm₂ hm₀t₀ ht₀l₀ ht₁l₁
  dsimp only at hm₂ hm₀t₀ ht₀l₀ ht₁l₁ ⊢; rw [chainScore_optimalChain]
  have hz : sqSum (lrRow0 t₀ t₁ t₂ l₀ l₁ l₂) (lrRow1 t₀ t₁ l₁ l₂) (lrRow2 t₀ l₂) =
      sqSum r 0 0 := by
    rw [show lrRow0 t₀ t₁ t₂ l₀ l₁ l₂ = r by unfold lrRow0; omega,
      show lrRow1 t₀ t₁ l₁ l₂ = 0 by unfold lrRow1; omega,
      show lrRow2 t₀ l₂ = 0 by unfold lrRow2; omega]
  by_cases ht₂m₁ : t₂ ≤ m₁
  · have hnu : sqSum (lrRow0 m₀ m₁ m₂ t₀ t₁ t₂) (lrRow1 m₀ m₁ t₁ t₂) (lrRow2 m₀ t₂) =
        sqSum q 0 0 := by
      rw [show lrRow0 m₀ m₁ m₂ t₀ t₁ t₂ = q by unfold lrRow0; omega,
        show lrRow1 m₀ m₁ t₁ t₂ = 0 by unfold lrRow1; omega,
        show lrRow2 m₀ t₂ = 0 by unfold lrRow2; omega]
    unfold chainScore ThreeRowChain.nuScore ThreeRowChain.zScore; dsimp only; rw [hnu, hz]
    unfold sqSum; push_cast
    have hid : ((p : ℤ) ^ 2 + ((0 : ℤ) - 1) ^ 2 + ((0 : ℤ) - 2) ^ 2 -
          ((p : ℤ) ^ 2 + ((q : ℤ) - 1) ^ 2 + ((r : ℤ) - 2) ^ 2)) -
        ((m₀ : ℤ) ^ 2 + ((m₁ : ℤ) - 1) ^ 2 + ((m₂ : ℤ) - 2) ^ 2 -
          ((l₀ : ℤ) ^ 2 + ((l₁ : ℤ) - 1) ^ 2 + ((l₂ : ℤ) - 2) ^ 2)) =
        2 * ((m₁ : ℤ) - t₂) * ((q : ℤ) - t₂) + 2 * (t₂ : ℤ) * ((r : ℤ) - 1) := by
      rw [show (m₀ : ℤ) = p - m₁ by omega, show (m₂ : ℤ) = 0 by omega,
        show (l₀ : ℤ) = p - m₁ by omega, show (l₁ : ℤ) = q + m₁ - t₂ by omega,
        show (l₂ : ℤ) = t₂ + r by omega]; ring
    have h1 : 0 ≤ 2 * ((m₁ : ℤ) - t₂) * ((q : ℤ) - t₂) := mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ 2 * (t₂ : ℤ) * ((r : ℤ) - 1) := mul_nonneg (by omega) (by omega)
    linarith
  · set k : ℕ := t₂ - m₁
    have hnu : sqSum (lrRow0 m₀ m₁ m₂ t₀ t₁ t₂) (lrRow1 m₀ m₁ t₁ t₂) (lrRow2 m₀ t₂) =
        sqSum (q - k) k 0 := by
      rw [show lrRow0 m₀ m₁ m₂ t₀ t₁ t₂ = q - k by unfold lrRow0; omega,
        show lrRow1 m₀ m₁ t₁ t₂ = k by unfold lrRow1; omega,
        show lrRow2 m₀ t₂ = 0 by unfold lrRow2; omega]
    unfold chainScore ThreeRowChain.nuScore ThreeRowChain.zScore; dsimp only; rw [hnu, hz]
    unfold sqSum; push_cast
    have hid : ((p : ℤ) ^ 2 + ((0 : ℤ) - 1) ^ 2 + ((0 : ℤ) - 2) ^ 2 +
          ((q : ℤ) ^ 2 + ((0 : ℤ) - 1) ^ 2 + ((0 : ℤ) - 2) ^ 2) -
          ((p : ℤ) ^ 2 + ((q : ℤ) - 1) ^ 2 + ((r : ℤ) - 2) ^ 2)) -
        ((m₀ : ℤ) ^ 2 + ((m₁ : ℤ) - 1) ^ 2 + ((m₂ : ℤ) - 2) ^ 2 +
          (((q - k : ℕ) : ℤ) ^ 2 + ((k : ℤ) - 1) ^ 2 + ((0 : ℤ) - 2) ^ 2) -
          ((l₀ : ℤ) ^ 2 + ((l₁ : ℤ) - 1) ^ 2 + ((l₂ : ℤ) - 2) ^ 2)) =
        2 * (m₁ : ℤ) * ((k : ℤ) + r - 1) + 2 * (k : ℤ) * r := by
      rw [show (m₀ : ℤ) = p - m₁ by omega, show (m₂ : ℤ) = 0 by omega,
        show ((q - k : ℕ) : ℤ) = q - k by omega, show (l₀ : ℤ) = p - m₁ by omega,
        show (l₁ : ℤ) = q - k by omega, show (l₂ : ℤ) = m₁ + k + r by omega]; ring
    have h1 : 0 ≤ 2 * (m₁ : ℤ) * ((k : ℤ) + r - 1) := mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ 2 * (k : ℤ) * r := mul_nonneg (by omega) (by omega)
    linarith

private theorem stageC_step {p q r : ℕ} (hpq : q ≤ p) (hqr : r ≤ q) (hr : 0 < r)
    (C : ThreeRowChain p q r) (hm₂ : C.m₂ = 0) (ht₀l₀ : C.t₀ = C.l₀) (hm₁ : 0 < C.m₁) :
    ∃ C' : ThreeRowChain p q r, C'.m₂ = 0 ∧ C'.t₀ = C'.l₀ ∧
      3 * C'.m₁ + C'.t₂ + (C'.l₁ - C'.t₁) < 3 * C.m₁ + C.t₂ + (C.l₁ - C.t₁) ∧
      chainScore C ≤ chainScore C' := by
  revert C hm₂ ht₀l₀ hm₁; rw [ThreeRowChain.forall_iff]
  intro m₀ m₁ m₂ t₀ t₁ t₂ l₀ l₁ l₂ hm₁₀ hm₂₁ hm_sum ht₁₀ ht₂₁ ht_sum hl₁₀ hl₂₁ hl_sum
    hmt₀ hmt₁ hmt₂ htl₀ htl₁ htl₂ hm₂ ht₀l₀ hm₁
  let C₀ : ThreeRowChain p q r :=
    ⟨m₀, m₁, m₂, t₀, t₁, t₂, l₀, l₁, l₂, hm₁₀, hm₂₁, hm_sum, ht₁₀, ht₂₁, ht_sum,
      hl₁₀, hl₂₁, hl_sum, hmt₀, hmt₁, hmt₂, htl₀, htl₁, htl₂⟩
  dsimp only at hm₂ ht₀l₀ hm₁
  change ∃ C' : ThreeRowChain p q r, C'.m₂ = 0 ∧ C'.t₀ = C'.l₀ ∧
    3 * C'.m₁ + C'.t₂ + (C'.l₁ - C'.t₁) < 3 * m₁ + t₂ + (l₁ - t₁) ∧
    chainScore C₀ ≤ chainScore C'
  by_cases hm₀t₀ : m₀ < t₀
  · -- Subcases (c)(i) & (c)(ii): grey box ⋆ in row 1 (m₀ < t₀ = l₀) and white box ⋆' in row 2.
    have hm_step := sqSum_le_of_dom hm₁₀ hm₂₁ (a' := m₀ + 1) (b' := m₁ - 1) (c' := 0)
      (by omega) (by omega) (by omega)
    by_cases hsimple : t₂ < m₁ ∨ m₀ < t₁
    · -- Simple exchange of ⋆ and ⋆' when black/nothing under ⋆' or grey under ⋆.
      let C' := mkChain (p := p) (q := q) (r := r) (m₀ + 1) (m₁ - 1) 0 t₀ t₁ t₂ l₀ l₁ l₂ (by omega)
      exact ⟨C', rfl, ht₀l₀, by dsimp [C', mkChain]; omega,
        chainScore_le_of_parts C₀ C' (by dsimp [C₀, C', mkChain]; linarith)
          (by dsimp [C₀, C', mkChain, lrRow0]; omega) (by dsimp [C₀, C', mkChain, lrRow2]; omega)
          le_rfl le_rfl⟩
    · -- Now m₁ ≤ t₂ (grey box ⋆''' under ⋆') and t₁ ≤ m₀ (black or empty under ⋆).
      by_cases ht₁l₁ : t₁ < l₁
      · -- Subcase (c)(i) with black box ⋆'' in row 2 (`swaps2.tex:738-745`).
        by_cases hswap23 : t₁ < m₀ ∨ m₁ < t₂
        · -- Exchange ⋆'' in row 2 with right-most grey box in row 3.
          let C' := mkChain (p := p) (q := q) (r := r)
            m₀ m₁ 0 t₀ (t₁ + 1) (t₂ - 1) l₀ l₁ l₂ (by omega)
          exact ⟨C', rfl, ht₀l₀, by dsimp [C', mkChain]; omega,
            chainScore_le_of_parts C₀ C' (by dsimp [C₀, C', mkChain]; rw [hm₂])
              (by dsimp [C₀, C', mkChain, lrRow0]; omega)
              (by dsimp [C₀, C', mkChain, lrRow2]; omega)
              (by dsimp [C₀, C', mkChain, lrRow0]; omega)
              (by dsimp [C₀, C', mkChain, lrRow2]; omega)⟩
        · -- Four-cycle permutation ⋆ → ⋆'' → ⋆''' → ⋆' → ⋆ (`swaps2.tex:743`, t₁ = m₀ ∧ t₂ = m₁).
          let C' := mkChain (p := p) (q := q) (r := r)
            (m₀ + 1) (m₁ - 1) 0 t₀ (t₁ + 1) (t₂ - 1) l₀ l₁ l₂ (by omega)
          exact ⟨C', rfl, ht₀l₀, by dsimp [C', mkChain]; omega,
            chainScore_le_of_parts C₀ C' (by dsimp [C₀, C', mkChain]; linarith)
              (by dsimp [C₀, C', mkChain, lrRow0]; omega)
              (by dsimp [C₀, C', mkChain, lrRow2]; omega)
              (by dsimp [C₀, C', mkChain, lrRow0]; omega)
              (by dsimp [C₀, C', mkChain, lrRow2]; omega)⟩
      · -- Subcase (c)(ii) (`swaps2.tex:748-750`): t₁ = l₁ ≤ m₀ and m₁ ≤ t₂ ≤ l₂.
        let C' := mkChain (p := p) (q := q) (r := r)
          (m₀ + 1) (m₁ - 1) 0 t₀ (t₁ + 1) (t₂ - 1) l₀ (l₁ + 1) (l₂ - 1) (by omega)
        have hml : (sqSum (m₀ + 1) (m₁ - 1) 0 - sqSum m₀ m₁ m₂) -
            (sqSum l₀ (l₁ + 1) (l₂ - 1) - sqSum l₀ l₁ l₂) =
            2 * (((m₀ : ℤ) - l₁) + ((l₂ : ℤ) - m₁)) := by
          unfold sqSum
          have hm₁Z : ((m₁ - 1 : ℕ) : ℤ) = (m₁ : ℤ) - 1 := by omega
          have hm₂Z : (m₂ : ℤ) = 0 := by omega
          have hl₂Z : ((l₂ - 1 : ℕ) : ℤ) = (l₂ : ℤ) - 1 := by omega
          rw [hm₁Z, hm₂Z, hl₂Z]; push_cast; ring
        have hml_nonneg : 0 ≤ 2 * (((m₀ : ℤ) - l₁) + ((l₂ : ℤ) - m₁)) := by omega
        exact ⟨C', rfl, ht₀l₀, by dsimp [C', mkChain]; omega,
          chainScore_le_of_parts C₀ C' (by dsimp [C₀, C', mkChain]; linarith)
            (by dsimp [C₀, C', mkChain, lrRow0]; omega) (by dsimp [C₀, C', mkChain, lrRow2]; omega)
            (by dsimp [C₀, C', mkChain, lrRow0]; omega) (by dsimp [C₀, C', mkChain, lrRow2]; omega)⟩
  · -- Subcase (c)(iii) (`swaps2.tex:763-769`): only white boxes in row 1 (m₀ = t₀ = l₀).
    by_cases ht₁l₁ : t₁ < l₁
    · by_cases ht₂ : 0 < t₂
      · -- Exchange left-most black box in row 2 with right-most grey box in row 3.
        let C' := mkChain (p := p) (q := q) (r := r)
          m₀ m₁ 0 t₀ (t₁ + 1) (t₂ - 1) l₀ l₁ l₂ (by omega)
        exact ⟨C', rfl, ht₀l₀, by dsimp [C', mkChain]; omega,
          chainScore_le_of_parts C₀ C' (by dsimp [C₀, C', mkChain]; rw [hm₂])
            (by dsimp [C₀, C', mkChain, lrRow0]; omega) (by dsimp [C₀, C', mkChain, lrRow2]; omega)
            (by dsimp [C₀, C', mkChain, lrRow0]; omega) (by dsimp [C₀, C', mkChain, lrRow2]; omega)⟩
      · -- Move remaining black boxes from row 2 to row 3 (`swaps2.tex:766`, l₂ + l₁ - t₁ = r ≤ t₁).
        let C' := mkChain (p := p) (q := q) (r := r)
          m₀ m₁ 0 t₀ t₁ 0 l₀ t₁ (l₂ + (l₁ - t₁)) (by omega)
        have hl : sqSum l₀ t₁ (l₂ + (l₁ - t₁)) ≤ sqSum l₀ l₁ l₂ :=
          sqSum_le_of_dom (by omega) (by omega) (by omega) le_rfl (by omega)
        exact ⟨C', rfl, ht₀l₀, by dsimp [C', mkChain]; omega,
          chainScore_le_of_parts C₀ C' (by dsimp [C₀, C', mkChain]; rw [hm₂]; linarith)
            (by dsimp [C₀, C', mkChain, lrRow0]; omega) (by dsimp [C₀, C', mkChain, lrRow2]; omega)
            (by dsimp [C₀, C', mkChain, lrRow0]; omega) (by dsimp [C₀, C', mkChain, lrRow2]; omega)⟩
    · -- All black boxes are in row 3 (t₁ = l₁) and row 1 is all white (`swaps2.tex:768`).
      refine ⟨optimalChain p q r hpq hqr, rfl, rfl, by dsimp [optimalChain, mkChain]; omega, ?_⟩
      exact chainScore_le_optimalChain_of_white_row1_no_black_row2 hpq hqr hr C₀
        hm₂ (by dsimp [C₀]; omega) ht₀l₀ (by dsimp [C₀]; omega)

private theorem exists_stageC {p q r : ℕ} (hpq : q ≤ p) (hqr : r ≤ q) (hr : 0 < r)
    (C : ThreeRowChain p q r) (hm₂ : C.m₂ = 0) (ht₀l₀ : C.t₀ = C.l₀) :
    ∃ C' : ThreeRowChain p q r,
      C'.m₀ = p ∧ C'.m₁ = 0 ∧ C'.m₂ = 0 ∧ C'.t₀ = C'.l₀ ∧ chainScore C ≤ chainScore C' := by
  suffices ∀ N : ℕ, ∀ C : ThreeRowChain p q r, C.m₂ = 0 → C.t₀ = C.l₀ →
      3 * C.m₁ + C.t₂ + (C.l₁ - C.t₁) ≤ N →
      ∃ C' : ThreeRowChain p q r,
        C'.m₀ = p ∧ C'.m₁ = 0 ∧ C'.m₂ = 0 ∧ C'.t₀ = C'.l₀ ∧ chainScore C ≤ chainScore C' from
    this (3 * C.m₁ + C.t₂ + (C.l₁ - C.t₁)) C hm₂ ht₀l₀ le_rfl
  intro N; induction N with
  | zero =>
    intro C hm₂ ht₀l₀ hN; have := C.hm_sum
    exact ⟨C, by omega, by omega, hm₂, ht₀l₀, le_rfl⟩
  | succ N ih =>
    intro C hm₂ ht₀l₀ hN
    by_cases hm₁ : 0 < C.m₁
    · obtain ⟨C₁, hm₂₁, ht₀l₀₁, hlt, hsc⟩ := stageC_step hpq hqr hr C hm₂ ht₀l₀ hm₁
      obtain ⟨C', hm₀', hm₁', hm₂', ht₀l₀', hsc'⟩ := ih C₁ hm₂₁ ht₀l₀₁ (by omega)
      exact ⟨C', hm₀', hm₁', hm₂', ht₀l₀', hsc.trans hsc'⟩
    · have := C.hm_sum; exact ⟨C, by omega, by omega, hm₂, ht₀l₀, le_rfl⟩

/-! ### Section 6: Stage (d) (`swaps2.tex:773-778`) — Move black boxes from row $2$ to row $3$ -/

private theorem stageD_step {p q r : ℕ} (hpq : q ≤ p) (hqr : r ≤ q)
    (C : ThreeRowChain p q r) (hm₀ : C.m₀ = p) (hm₁ : C.m₁ = 0) (hm₂ : C.m₂ = 0)
    (ht₀l₀ : C.t₀ = C.l₀) (ht₁l₁ : C.t₁ < C.l₁) :
    ∃ C' : ThreeRowChain p q r,
      C'.m₀ = p ∧ C'.m₁ = 0 ∧ C'.m₂ = 0 ∧ C'.t₀ = C'.l₀ ∧
      C'.l₁ - C'.t₁ < C.l₁ - C.t₁ ∧ chainScore C ≤ chainScore C' := by
  revert C hm₀ hm₁ hm₂ ht₀l₀ ht₁l₁; rw [ThreeRowChain.forall_iff]
  intro m₀ m₁ m₂ t₀ t₁ t₂ l₀ l₁ l₂ hm₁₀ hm₂₁ hm_sum ht₁₀ ht₂₁ ht_sum hl₁₀ hl₂₁ hl_sum
    hmt₀ hmt₁ hmt₂ htl₀ htl₁ htl₂ hm₀ hm₁ hm₂ ht₀l₀ ht₁l₁
  let C₀ : ThreeRowChain p q r :=
    ⟨m₀, m₁, m₂, t₀, t₁, t₂, l₀, l₁, l₂, hm₁₀, hm₂₁, hm_sum, ht₁₀, ht₂₁, ht_sum,
      hl₁₀, hl₂₁, hl_sum, hmt₀, hmt₁, hmt₂, htl₀, htl₁, htl₂⟩
  dsimp only at hm₀ hm₁ hm₂ ht₀l₀ ht₁l₁
  change ∃ C' : ThreeRowChain p q r, C'.m₀ = p ∧ C'.m₁ = 0 ∧ C'.m₂ = 0 ∧ C'.t₀ = C'.l₀ ∧
    C'.l₁ - C'.t₁ < l₁ - t₁ ∧ chainScore C₀ ≤ chainScore C'
  by_cases ht₂ : 0 < t₂
  · -- Exchange left-most black box in row 2 with right-most grey box in row 3 (`swaps2.tex:775`).
    let C' := mkChain (p := p) (q := q) (r := r) m₀ 0 0 t₀ (t₁ + 1) (t₂ - 1) l₀ l₁ l₂ (by omega)
    exact ⟨C', hm₀, rfl, rfl, ht₀l₀, by dsimp [C', mkChain]; omega,
      chainScore_le_of_parts C₀ C' (by dsimp [C₀, C', mkChain]; rw [hm₁, hm₂])
        (by dsimp [C₀, C', mkChain, lrRow0]; omega) (by dsimp [C₀, C', mkChain, lrRow2]; omega)
        (by dsimp [C₀, C', mkChain, lrRow0]; omega) (by dsimp [C₀, C', mkChain, lrRow2]; omega)⟩
  · -- No grey boxes in row 3 (t₂ = 0): move grey boxes row 1 → row 2 and black boxes row 2 → row 3.
    refine ⟨optimalChain p q r hpq hqr, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · dsimp [optimalChain, mkChain]; omega
    · rw [chainScore_optimalChain]
      have hm : sqSum C₀.m₀ C₀.m₁ C₀.m₂ = sqSum p 0 0 := by dsimp [C₀]; rw [hm₀, hm₁, hm₂]
      have hnu : C₀.nuScore ≤ sqSum q 0 0 := nuScore_le_sqSum_q C₀
      have hz : C₀.zScore ≤ sqSum r 0 0 := zScore_le_sqSum_r C₀
      have hl : sqSum p q r ≤ sqSum C₀.l₀ C₀.l₁ C₀.l₂ :=
        sqSum_le_of_dom hpq hqr hl_sum.symm (by dsimp [C₀]; omega) (by dsimp [C₀]; omega)
      unfold chainScore at *; linarith

private theorem exists_stageD {p q r : ℕ} (hpq : q ≤ p) (hqr : r ≤ q)
    (C : ThreeRowChain p q r) (hm₀ : C.m₀ = p) (hm₁ : C.m₁ = 0) (hm₂ : C.m₂ = 0)
    (ht₀l₀ : C.t₀ = C.l₀) :
    ∃ C' : ThreeRowChain p q r,
      C'.m₀ = p ∧ C'.m₁ = 0 ∧ C'.m₂ = 0 ∧ C'.t₀ = C'.l₀ ∧ C'.t₁ = C'.l₁ ∧
        chainScore C ≤ chainScore C' := by
  suffices ∀ N : ℕ, ∀ C : ThreeRowChain p q r, C.m₀ = p → C.m₁ = 0 → C.m₂ = 0 →
      C.t₀ = C.l₀ → C.l₁ - C.t₁ ≤ N →
      ∃ C' : ThreeRowChain p q r,
        C'.m₀ = p ∧ C'.m₁ = 0 ∧ C'.m₂ = 0 ∧ C'.t₀ = C'.l₀ ∧ C'.t₁ = C'.l₁ ∧
          chainScore C ≤ chainScore C' from
    this (C.l₁ - C.t₁) C hm₀ hm₁ hm₂ ht₀l₀ le_rfl
  intro N; induction N with
  | zero =>
    intro C hm₀ hm₁ hm₂ ht₀l₀ hN; have := C.htl₁
    exact ⟨C, hm₀, hm₁, hm₂, ht₀l₀, by omega, le_rfl⟩
  | succ N ih =>
    intro C hm₀ hm₁ hm₂ ht₀l₀ hN
    by_cases ht₁l₁ : C.t₁ < C.l₁
    · obtain ⟨C₁, hm₀₁, hm₁₁, hm₂₁, ht₀l₀₁, hlt, hsc⟩ :=
        stageD_step hpq hqr C hm₀ hm₁ hm₂ ht₀l₀ ht₁l₁
      obtain ⟨C', hm₀', hm₁', hm₂', ht₀l₀', ht₁l₁', hsc'⟩ :=
        ih C₁ hm₀₁ hm₁₁ hm₂₁ ht₀l₀₁ (by omega)
      exact ⟨C', hm₀', hm₁', hm₂', ht₀l₀', ht₁l₁', hsc.trans hsc'⟩
    · have := C.htl₁; exact ⟨C, hm₀, hm₁, hm₂, ht₀l₀, by omega, le_rfl⟩

/-! ### Section 7: Stage (e) (`swaps2.tex:789-799`) & Main $d = 3$ Maximization Theorem -/

/-- Step (e)(i): move all grey boxes from row $1$ to row $2$. -/
private theorem stageE_step1 {p q r : ℕ} (hpq : q ≤ p)
    (C : ThreeRowChain p q r) (hm₀ : C.m₀ = p) (hm₁ : C.m₁ = 0) (hm₂ : C.m₂ = 0)
    (ht₀l₀ : C.t₀ = C.l₀) (ht₁l₁ : C.t₁ = C.l₁) :
    ∃ C' : ThreeRowChain p q r,
      C'.m₀ = p ∧ C'.m₁ = 0 ∧ C'.m₂ = 0 ∧ C'.t₀ = p ∧ C'.l₀ = p ∧ C'.t₁ = C'.l₁ ∧
        chainScore C ≤ chainScore C' := by
  revert C hm₀ hm₁ hm₂ ht₀l₀ ht₁l₁; rw [ThreeRowChain.forall_iff]
  intro m₀ m₁ m₂ t₀ t₁ t₂ l₀ l₁ l₂ hm₁₀ hm₂₁ hm_sum ht₁₀ ht₂₁ ht_sum hl₁₀ hl₂₁ hl_sum
    hmt₀ hmt₁ hmt₂ htl₀ htl₁ htl₂ hm₀ hm₁ hm₂ ht₀l₀ ht₁l₁
  let C₀ : ThreeRowChain p q r :=
    ⟨m₀, m₁, m₂, t₀, t₁, t₂, l₀, l₁, l₂, hm₁₀, hm₂₁, hm_sum, ht₁₀, ht₂₁, ht_sum,
      hl₁₀, hl₂₁, hl_sum, hmt₀, hmt₁, hmt₂, htl₀, htl₁, htl₂⟩
  dsimp only at hm₀ hm₁ hm₂ ht₀l₀ ht₁l₁
  let C' := mkChain (p := p) (q := q) (r := r)
    p 0 0 p (t₁ + (l₀ - p)) t₂ p (l₁ + (l₀ - p)) l₂ (by omega)
  have hl : sqSum p (l₁ + (l₀ - p)) l₂ ≤ sqSum l₀ l₁ l₂ :=
    sqSum_le_of_dom (by omega) (by omega) (by omega) (by omega) le_rfl
  exact ⟨C', rfl, rfl, rfl, rfl, rfl, by dsimp [C', mkChain]; omega,
    chainScore_le_of_parts C₀ C' (by dsimp [C₀, C', mkChain]; rw [hm₀, hm₁, hm₂]; linarith)
      (by dsimp [C₀, C', mkChain, lrRow0]; omega) (by dsimp [C₀, C', mkChain, lrRow2]; omega)
      (by dsimp [C₀, C', mkChain, lrRow0]; omega) (by dsimp [C₀, C', mkChain, lrRow2]; omega)⟩

/-- Step (e)(ii): move all grey boxes from row $3$ to row $2$, reaching
`optimalChain p q r hpq hqr`. -/
private theorem stageE_step2 {p q r : ℕ} (hpq : q ≤ p) (hqr : r ≤ q) (hr : 0 < r)
    (C : ThreeRowChain p q r) (hm₀ : C.m₀ = p) (hm₂ : C.m₂ = 0)
    (ht₀ : C.t₀ = p) (hl₀ : C.l₀ = p) (ht₁l₁ : C.t₁ = C.l₁) :
    chainScore C ≤ chainScore (optimalChain p q r hpq hqr) :=
  chainScore_le_optimalChain_of_white_row1_no_black_row2 hpq hqr hr C hm₂
    (hm₀.trans ht₀.symm) (ht₀.trans hl₀.symm) ht₁l₁

private theorem chainScore_le_optimalChain {p q r : ℕ} (hpq : q ≤ p) (hqr : r ≤ q) (hr : 0 < r)
    (C : ThreeRowChain p q r) :
    chainScore C ≤ chainScore (optimalChain p q r hpq hqr) := by
  obtain ⟨C_a, hm₂_a, hsc_a⟩ := exists_stageA C
  obtain ⟨C_b, hm₂_b, ht₀l₀_b, hsc_b⟩ := exists_stageB hpq hqr C_a hm₂_a
  obtain ⟨C_c, hm₀_c, hm₁_c, hm₂_c, ht₀l₀_c, hsc_c⟩ := exists_stageC hpq hqr hr C_b hm₂_b ht₀l₀_b
  obtain ⟨C_d, hm₀_d, hm₁_d, hm₂_d, ht₀l₀_d, ht₁l₁_d, hsc_d⟩ :=
    exists_stageD hpq hqr C_c hm₀_c hm₁_c hm₂_c ht₀l₀_c
  obtain ⟨C_e1, hm₀_e1, _, hm₂_e1, ht₀_e1, hl₀_e1, ht₁l₁_e1, hsc_e1⟩ :=
    stageE_step1 hpq C_d hm₀_d hm₁_d hm₂_d ht₀l₀_d ht₁l₁_d
  have hsc_e2 := stageE_step2 hpq hqr hr C_e1 hm₀_e1 hm₂_e1 ht₀_e1 hl₀_e1 ht₁l₁_e1
  exact hsc_a.trans (hsc_b.trans (hsc_c.trans (hsc_d.trans (hsc_e1.trans hsc_e2))))

/-- For $0 < r \le q \le p$, every valid Littlewood–Richardson tuple $(\lambda, \mu, \nu, \zeta)$
with $\lambda \vdash p + q + r$, $\mu \vdash p$, $\nu \vdash q$, $\zeta \vdash r$, and
$\mathrm{ht}(\lambda) \le 3$ satisfies
$\Xi(\lambda, \mu, \nu, \zeta) \le \Xi((p, q, r), (p), (q), (r))$. -/
theorem xiValue_le_optimalQutritPartition {p q r : ℕ} (hpq : q ≤ p) (hqr : r ≤ q) (hr : 0 < r)
    (lam : (p + q + r).Partition) (mu : p.Partition) (nu : q.Partition) (zeta : r.Partition)
    (hht : partitionHeight lam ≤ 3) (hval : IsValidLRTuple lam mu nu zeta) :
    xiValue lam mu nu zeta ≤
      xiValue (optimalQutritPartition p q r hpq hqr)
        (Nat.Partition.indiscrete p) (Nat.Partition.indiscrete q) (Nat.Partition.indiscrete r) := by
  obtain ⟨C, hxiC⟩ := exists_threeRowChain_le hht hval
  have hopt_sc := chainScore_le_optimalChain hpq hqr hr C
  have hopt_eq : ((p + q + r : ℤ) ^ 2 - (p : ℤ) ^ 2 - (q : ℤ) ^ 2 - (r : ℤ) ^ 2 - 10) +
      chainScore (optimalChain p q r hpq hqr) =
      xiValue (optimalQutritPartition p q r hpq hqr)
        (Nat.Partition.indiscrete p) (Nat.Partition.indiscrete q) (Nat.Partition.indiscrete r) := by
    rw [chainScore_optimalChain, xiValue_indiscrete, optimalQutritPartition_def,
      cliqueEigenvalue_threeRowPartition]
    unfold sqSum; push_cast; ring
  linarith

end Papers.arxiv_2512_03740
