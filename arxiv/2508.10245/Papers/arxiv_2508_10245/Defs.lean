module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, Manuel Kauers, Doron
   Zeilberger, "The Challenge of Computing Geode Numbers", arXiv:2508.10245,
   https://arxiv.org/abs/2508.10245. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Order.Sub.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Finsupp.Fin
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The Challenge of Computing Geode Numbers: Core Definitions and the Geode Theorem

This module formalizes the core definitions and foundational polynomial identities from
Tewodros Amdeberhan, Manuel Kauers, and Doron Zeilberger,
*"The Challenge of Computing Geode Numbers"* (`arXiv:2508.10245`, `Cgeode.tex:53-98` and
`Cgeode.tex:220-223`):

1. **Hyper-Catalan numbers** `hyperCatalan` ($C(m_1, \dots, m_k)$, `Cgeode.tex:63`):
   $$C(m_1, \dots, m_k) :=
     \frac{(2m_1 + 3m_2 + \dots + (k+1)m_k)!}{(1 + m_1 + 2m_2 + \dots + km_k)!\,
       m_1! \cdots m_k!}.$$
2. **The Hyper-Catalan homogeneous polynomial** `geodeNumPoly` ($P_{n,k}(t_1, \dots, t_k)$,
   `Cgeode.tex:68`):
   $$P_{n,k}(t_1, \dots, t_k) :=
     \sum_{m_1 + \dots + m_k = n} C(m_1, \dots, m_k) t_1^{m_1} \cdots t_k^{m_k}.$$
3. **The Geode Theorem** (`geode_theorem`, Rubine and Wildberger Theorem 12, `Cgeode.tex:73-74`):
   For all positive integers $n$ and $k$, $P_{n,k}(t_1, \dots, t_k)$ is divisible by
   $t_1 + \dots + t_k$ (`varSum k`).
4. **The Geode polynomial** `geodePoly` ($Q_{n,k}(t_1, \dots, t_k)$, `Cgeode.tex:78-81`):
   $$Q_{n,k}(t_1, \dots, t_k) := \frac{P_{n+1,k}(t_1, \dots, t_k)}{t_1 + \dots + t_k},$$
   verified by `varSum_mul_geodePoly` (`(t_1 + \dots + t_k) Q_{n,k} = P_{n+1,k}`).
5. **The Geode numbers** `geodeNumber` ($G(m_1, \dots, m_k)$, `Cgeode.tex:85-86`):
   The coefficient of $t_1^{m_1} \cdots t_k^{m_k}$ in
   $Q_{m_1 + \dots + m_k, k}(t_1, \dots, t_k)$, together with the fundamental step-sum
   recurrence (`geodeNumber_step_sum`) and uniqueness
   (`geodeNumber_unique_of_step_sum`, `Cgeode.tex:220-223`).
-/

public section

namespace Papers.arxiv_2508_10245

open scoped BigOperators
open Finset MvPolynomial

/-- Total degree $\sum_{i=1}^k m_i$ of a multi-index $m : \mathrm{Fin}\ k \to \mathbb{N}$. -/
def indexSum {k : ℕ} (m : Fin k → ℕ) : ℕ :=
  ∑ i : Fin k, m i

@[simp]
theorem indexSum_def {k : ℕ} (m : Fin k → ℕ) :
    indexSum m = ∑ i : Fin k, m i := by rfl

/-- Shift a multi-index $m : \mathrm{Fin}\ k \to \mathbb{N}$ down by $1$ at coordinate $i$. -/
def subOneAt {k : ℕ} (m : Fin k → ℕ) (i : Fin k) : Fin k → ℕ :=
  fun j => if j = i then m i - 1 else m j

@[simp]
theorem subOneAt_apply {k : ℕ} (m : Fin k → ℕ) (i j : Fin k) :
    subOneAt m i j = if j = i then m i - 1 else m j := by rfl

/-- Shift a multi-index $m : \mathrm{Fin}\ k \to \mathbb{N}$ up by $1$ at coordinate $i$. -/
def addOneAt {k : ℕ} (m : Fin k → ℕ) (i : Fin k) : Fin k → ℕ :=
  fun j => if j = i then m i + 1 else m j

@[simp]
theorem addOneAt_apply {k : ℕ} (m : Fin k → ℕ) (i j : Fin k) :
    addOneAt m i j = if j = i then m i + 1 else m j := by rfl

@[simp]
theorem subOneAt_addOneAt_self {k : ℕ} (m : Fin k → ℕ) (i : Fin k) :
    subOneAt (addOneAt m i) i = m := by
  ext j
  simp only [subOneAt_apply, addOneAt_apply]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

theorem coe_sub_single_one {k : ℕ} (d : Fin k →₀ ℕ) (i : Fin k) :
    ((d - Finsupp.single i 1 : Fin k →₀ ℕ) : Fin k → ℕ) = subOneAt d i := by
  ext j
  simp only [Finsupp.coe_tsub, Pi.sub_apply, subOneAt_apply]
  by_cases hji : j = i
  · subst hji; simp
  · rw [ite_eq_right hji, Finsupp.single_eq_of_ne hji, Nat.sub_zero]

theorem symm_subOneAt {k : ℕ} (m : Fin k → ℕ) (i : Fin k) :
    Finsupp.equivFunOnFinite.symm (subOneAt m i) =
      Finsupp.equivFunOnFinite.symm m - Finsupp.single i 1 := by
  apply Finsupp.equivFunOnFinite.injective
  rw [Finsupp.equivFunOnFinite.apply_symm_apply]
  exact (coe_sub_single_one (Finsupp.equivFunOnFinite.symm m) i).symm

/-- Weighted sum $\sum_{i=1}^k i m_i = m_1 + 2m_2 + \dots + k m_k$ appearing in the denominator
factorial $(1 + m_1 + 2m_2 + \dots + k m_k)!$ of the hyper-Catalan number (`Cgeode.tex:63`). -/
def hyperCatalanDenWeight {k : ℕ} (m : Fin k → ℕ) : ℕ :=
  ∑ i : Fin k, (i.1 + 1) * m i

@[simp]
theorem hyperCatalanDenWeight_def {k : ℕ} (m : Fin k → ℕ) :
    hyperCatalanDenWeight m = ∑ i : Fin k, (i.1 + 1) * m i := by rfl

/-- Weighted sum $\sum_{i=1}^k (i+1) m_i = 2m_1 + 3m_2 + \dots + (k+1) m_k$ appearing in the
numerator factorial $(2m_1 + 3m_2 + \dots + (k+1) m_k)!$ of the hyper-Catalan number
(`Cgeode.tex:63`). -/
def hyperCatalanNumWeight {k : ℕ} (m : Fin k → ℕ) : ℕ :=
  ∑ i : Fin k, (i.1 + 2) * m i

@[simp]
theorem hyperCatalanNumWeight_def {k : ℕ} (m : Fin k → ℕ) :
    hyperCatalanNumWeight m = ∑ i : Fin k, (i.1 + 2) * m i := by rfl

/-- The numerator weight satisfies
$2m_1 + 3m_2 + \dots + (k+1)m_k = (m_1 + \dots + m_k) + (m_1 + 2m_2 + \dots + k m_k)$. -/
theorem hyperCatalanNumWeight_eq_add {k : ℕ} (m : Fin k → ℕ) :
    hyperCatalanNumWeight m = indexSum m + hyperCatalanDenWeight m := by
  simp only [hyperCatalanNumWeight_def, indexSum_def, hyperCatalanDenWeight_def, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

private theorem hyperCatalanNumWeight_zero {k : ℕ} :
    hyperCatalanNumWeight ((0 : Fin k →₀ ℕ) : Fin k → ℕ) = 0 := by
  simp [hyperCatalanNumWeight_def]

private theorem hyperCatalanNumWeight_add {k : ℕ} (s₁ s₂ : Fin k →₀ ℕ) :
    hyperCatalanNumWeight ((s₁ + s₂ : Fin k →₀ ℕ) : Fin k → ℕ) =
      hyperCatalanNumWeight s₁ + hyperCatalanNumWeight s₂ := by
  simp only [hyperCatalanNumWeight_def, Finsupp.coe_add, Pi.add_apply, mul_add, sum_add_distrib]

private theorem hyperCatalanNumWeight_single {k : ℕ} (i : Fin k) (e : ℕ) :
    hyperCatalanNumWeight ((Finsupp.single i e : Fin k →₀ ℕ) : Fin k → ℕ) = (i.1 + 2) * e := by
  rw [hyperCatalanNumWeight_def, sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Finsupp.single_eq_of_ne hji, mul_zero]
  · intro hnot
    exact False.elim (hnot (mem_univ i))

/-- Multinomial factorial quotient $\frac{(\sum_i m_i)!}{\prod_i m_i!}$ over $\mathbb{Q}$. -/
def multiFact {k : ℕ} (m : Fin k → ℕ) : ℚ :=
  ((indexSum m).factorial : ℚ) / ∏ i : Fin k, ((m i).factorial : ℚ)

theorem multiFact_def {k : ℕ} (m : Fin k → ℕ) :
    multiFact m = ((indexSum m).factorial : ℚ) / ∏ i : Fin k, ((m i).factorial : ℚ) := by rfl

/-- The hyper-Catalan number $C(m_1, \dots, m_k)$ over $\mathbb{Q}$ (`Cgeode.tex:63`):
$$C(m_1, \dots, m_k) :=
  \frac{(2m_1 + 3m_2 + \dots + (k+1)m_k)!}{(1 + m_1 + 2m_2 + \dots + k m_k)!\, m_1! \cdots m_k!}.$$
-/
def hyperCatalan {k : ℕ} (m : Fin k → ℕ) : ℚ :=
  ((hyperCatalanNumWeight m).factorial : ℚ) /
    (((1 + hyperCatalanDenWeight m).factorial : ℚ) * ∏ i : Fin k, ((m i).factorial : ℚ))

theorem hyperCatalan_def {k : ℕ} (m : Fin k → ℕ) :
    hyperCatalan m =
      ((hyperCatalanNumWeight m).factorial : ℚ) /
        (((1 + hyperCatalanDenWeight m).factorial : ℚ) * ∏ i : Fin k, ((m i).factorial : ℚ)) := by
  rfl

/-- Every hyper-Catalan number $C(m_1, \dots, m_k)$ is strictly positive. -/
theorem hyperCatalan_pos {k : ℕ} (m : Fin k → ℕ) : 0 < hyperCatalan m := by
  rw [hyperCatalan_def]
  refine div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) ?_
  refine mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) ?_
  exact prod_pos fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos _)

/-- The natural-number hyper-Catalan number $C_{\mathbb{N}}(m_1, \dots, m_k) \in \mathbb{N}$
(`Cgeode.tex:63`). -/
def hyperCatalanNat {k : ℕ} (m : Fin k → ℕ) : ℕ :=
  (hyperCatalanNumWeight m).factorial /
    ((1 + hyperCatalanDenWeight m).factorial * ∏ i : Fin k, (m i).factorial)

theorem hyperCatalanNat_def {k : ℕ} (m : Fin k → ℕ) :
    hyperCatalanNat m =
      (hyperCatalanNumWeight m).factorial /
        ((1 + hyperCatalanDenWeight m).factorial * ∏ i : Fin k, (m i).factorial) := by
  rfl

/-- Exact divisibility for every hyper-Catalan number (`Cgeode.tex:63`):
$$(1 + m_1 + 2m_2 + \dots + k m_k)!\, m_1! \cdots m_k! \;\mid\;
  (2m_1 + 3m_2 + \dots + (k+1) m_k)!.$$ -/
theorem hyperCatalan_den_dvd_num {k : ℕ} (m : Fin k → ℕ) :
    ((1 + hyperCatalanDenWeight m).factorial * ∏ i : Fin k, (m i).factorial) ∣
      (hyperCatalanNumWeight m).factorial := by
  set N : ℕ := indexSum m
  set D : ℕ := hyperCatalanDenWeight m
  set A : ℕ := (hyperCatalanNumWeight m).factorial
  set B : ℕ := (1 + D).factorial * ∏ i : Fin k, (m i).factorial
  have hND : hyperCatalanNumWeight m = N + D := hyperCatalanNumWeight_eq_add m
  have hA : A = (N + D).factorial := by dsimp [A]; rw [hND]
  have h1 : B ∣ (1 + D) * A := by
    refine ⟨(N + D).choose D * Nat.multinomial univ m, ?_⟩
    have hch : (N + D).choose D * N.factorial * D.factorial = (N + D).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left D N)
      rw [Nat.add_sub_cancel] at h
      calc (N + D).choose D * N.factorial * D.factorial
          = (N + D).choose D * D.factorial * N.factorial := by ring
        _ = (N + D).factorial := h
    have hmult : (∏ i : Fin k, (m i).factorial) * Nat.multinomial univ m = N.factorial := by
      simpa [N, indexSum_def] using Nat.multinomial_spec (univ : Finset (Fin k)) m
    have hfac : (1 + D).factorial = (1 + D) * D.factorial := by
      rw [add_comm 1 D, Nat.factorial_succ]
    calc (1 + D) * A
        = (1 + D) * ((N + D).choose D * N.factorial * D.factorial) := by rw [hA, ← hch]
      _ = (1 + D) * ((N + D).choose D *
            ((∏ i : Fin k, (m i).factorial) * Nat.multinomial univ m) * D.factorial) := by
          rw [hmult]
      _ = ((1 + D) * D.factorial * ∏ i : Fin k, (m i).factorial) *
            ((N + D).choose D * Nat.multinomial univ m) := by ring
      _ = B * ((N + D).choose D * Nat.multinomial univ m) := by rw [← hfac]
  have h2 : B ∣ D * A := by
    have hD : D * A = ∑ j : Fin k, (j.1 + 1) * (m j * A) := by
      rw [show D = ∑ j : Fin k, (j.1 + 1) * m j from rfl, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      ring
    rw [hD]
    refine Finset.dvd_sum fun j _ => ?_
    refine dvd_mul_of_dvd_right ?_ (j.1 + 1)
    by_cases hmj : m j = 0
    · rw [hmj, zero_mul]; exact dvd_zero B
    · have hmj1 : 1 ≤ m j := Nat.pos_of_ne_zero hmj
      have hN1 : 1 ≤ N := by
        have hle : m j ≤ ∑ i : Fin k, m i :=
          single_le_sum (fun i _ => Nat.zero_le (m i)) (mem_univ j)
        exact le_trans hmj1 hle
      have hsum_sub : indexSum (subOneAt m j) = N - 1 := by
        rw [indexSum_def, ← add_sum_erase univ _ (mem_univ j)]
        have hN_split : N = m j + ∑ i ∈ univ.erase j, m i := by
          rw [show N = ∑ i : Fin k, m i from rfl, ← add_sum_erase univ _ (mem_univ j)]
        have hrest : ∑ i ∈ univ.erase j, subOneAt m j i = ∑ i ∈ univ.erase j, m i := by
          refine sum_congr rfl fun i hi => ?_
          simp [subOneAt_apply, ne_of_mem_erase hi]
        rw [subOneAt_apply, ite_eq_left rfl, hrest]
        omega
      have hprod_sub : ∏ i : Fin k, (m i).factorial =
          m j * ∏ i : Fin k, (subOneAt m j i).factorial := by
        rw [← mul_prod_erase univ _ (mem_univ j),
          ← mul_prod_erase univ (fun i => (subOneAt m j i).factorial) (mem_univ j)]
        have hrest :
            ∏ i ∈ univ.erase j, (subOneAt m j i).factorial =
              ∏ i ∈ univ.erase j, (m i).factorial := by
          refine prod_congr rfl fun i hi => ?_
          simp [subOneAt_apply, ne_of_mem_erase hi]
        have hfacj : (m j).factorial = m j * (m j - 1).factorial := by
          rcases Nat.exists_eq_succ_of_ne_zero hmj with ⟨r, hr⟩
          rw [hr, Nat.succ_sub_one, Nat.factorial_succ]
        rw [subOneAt_apply, ite_eq_left rfl, hrest, hfacj, mul_assoc]
      refine ⟨(N + D).choose (1 + D) * Nat.multinomial univ (subOneAt m j), ?_⟩
      have hle : 1 + D ≤ N + D := by omega
      have hsub : N + D - (1 + D) = N - 1 := by omega
      have hch : (N + D).choose (1 + D) * (1 + D).factorial * (N - 1).factorial =
          (N + D).factorial := by
        rw [← hsub]
        exact Nat.choose_mul_factorial_mul_factorial hle
      have hmult :
          (∏ i : Fin k, (subOneAt m j i).factorial) * Nat.multinomial univ (subOneAt m j) =
            (N - 1).factorial := by
        have hspec := Nat.multinomial_spec (univ : Finset (Fin k)) (subOneAt m j)
        rw [← indexSum_def, hsum_sub] at hspec
        exact hspec
      calc m j * A
          = m j * ((N + D).choose (1 + D) * (1 + D).factorial * (N - 1).factorial) := by
            rw [hA, ← hch]
        _ = m j * ((N + D).choose (1 + D) * (1 + D).factorial *
              ((∏ i : Fin k, (subOneAt m j i).factorial) *
                Nat.multinomial univ (subOneAt m j))) := by rw [hmult]
        _ = ((1 + D).factorial * (m j * ∏ i : Fin k, (subOneAt m j i).factorial)) *
              ((N + D).choose (1 + D) * Nat.multinomial univ (subOneAt m j)) := by ring
        _ = B * ((N + D).choose (1 + D) * Nat.multinomial univ (subOneAt m j)) := by
            rw [← hprod_sub]
  have hsplit : (1 + D) * A = D * A + A := by ring
  rw [hsplit] at h1
  exact (Nat.dvd_add_right h2).mp h1

/-- Every rational hyper-Catalan number equals the cast of its natural-number value
`hyperCatalanNat` (`Cgeode.tex:63`). -/
theorem hyperCatalan_eq_natCast {k : ℕ} (m : Fin k → ℕ) :
    hyperCatalan m = (hyperCatalanNat m : ℚ) := by
  rw [hyperCatalan_def, hyperCatalanNat_def]
  have hdvd := hyperCatalan_den_dvd_num m
  have hden_ne :
      (((1 + hyperCatalanDenWeight m).factorial : ℚ) *
        ∏ i : Fin k, ((m i).factorial : ℚ)) ≠ 0 := by
    refine mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) ?_
    exact prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_eq_iff hden_ne]
  have hcancel :
      (hyperCatalanNumWeight m).factorial /
          ((1 + hyperCatalanDenWeight m).factorial * ∏ i : Fin k, (m i).factorial) *
        ((1 + hyperCatalanDenWeight m).factorial * ∏ i : Fin k, (m i).factorial) =
      (hyperCatalanNumWeight m).factorial :=
    Nat.div_mul_cancel hdvd
  have hcancelQ :
      ((((hyperCatalanNumWeight m).factorial /
          ((1 + hyperCatalanDenWeight m).factorial * ∏ i : Fin k, (m i).factorial) : ℕ) : ℚ) *
        (((1 + hyperCatalanDenWeight m).factorial : ℚ) *
          ∏ i : Fin k, ((m i).factorial : ℚ))) =
      ((hyperCatalanNumWeight m).factorial : ℚ) := by
    exact_mod_cast hcancel
  exact hcancelQ.symm

/-- When $\sum_i m_i = n + 1$, the hyper-Catalan number satisfies
$$(n + 1)\, C(m_1, \dots, m_k) =
  \binom{2m_1 + 3m_2 + \dots + (k+1)m_k}{n} \frac{(n+1)!}{m_1! \cdots m_k!}.$$ -/
theorem mul_hyperCatalan_eq_choose_mul_multiFact {k n : ℕ} (m : Fin k → ℕ)
    (hm : indexSum m = n + 1) :
    ((n + 1 : ℕ) : ℚ) * hyperCatalan m =
      (((hyperCatalanNumWeight m).choose n : ℕ) : ℚ) * multiFact m := by
  rw [hyperCatalan_def, multiFact_def, hm]
  have hS : hyperCatalanNumWeight m = n + 1 + hyperCatalanDenWeight m := by
    rw [hyperCatalanNumWeight_eq_add, hm]
  have hle : n ≤ hyperCatalanNumWeight m := by omega
  have hsub : hyperCatalanNumWeight m - n = 1 + hyperCatalanDenWeight m := by omega
  have hchoose :
      (hyperCatalanNumWeight m).choose n * n.factorial *
        (1 + hyperCatalanDenWeight m).factorial =
      (hyperCatalanNumWeight m).factorial := by
    rw [← hsub]
    exact Nat.choose_mul_factorial_mul_factorial hle
  have hchooseQ :
      (((hyperCatalanNumWeight m).choose n : ℕ) : ℚ) * (n.factorial : ℚ) *
        ((1 + hyperCatalanDenWeight m).factorial : ℚ) =
      ((hyperCatalanNumWeight m).factorial : ℚ) := by
    exact_mod_cast hchoose
  have hfac1 : (((n + 1).factorial : ℕ) : ℚ) = ((n + 1 : ℕ) : ℚ) * (n.factorial : ℚ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hden1 : (((1 + hyperCatalanDenWeight m).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hden2 : (∏ i : Fin k, ((m i).factorial : ℚ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← hchooseQ, hfac1]
  field_simp

/-- The finite set of exponent vectors $d : \mathrm{Fin}\ k \to_0 \mathbb{N}$ of total
degree $n$. -/
noncomputable def simplexFinsupp (k n : ℕ) : Finset (Fin k →₀ ℕ) :=
  ((Fintype.piFinset fun _ : Fin k => range (n + 1)).map
    Finsupp.equivFunOnFinite.symm.toEmbedding).filter fun d => indexSum d = n

@[simp]
theorem mem_simplexFinsupp {k n : ℕ} {d : Fin k →₀ ℕ} :
    d ∈ simplexFinsupp k n ↔ indexSum d = n := by
  simp only [simplexFinsupp, mem_filter, mem_map, Fintype.mem_piFinset, mem_range,
    Function.Embedding.coeFn_mk, and_iff_right_iff_imp]
  intro hd
  refine ⟨d, fun i => ?_, Finsupp.equivFunOnFinite.symm_apply_apply d⟩
  have hle : d i ≤ ∑ j : Fin k, d j := single_le_sum (fun j _ => Nat.zero_le (d j)) (mem_univ i)
  rw [← indexSum_def, hd] at hle
  omega

/-- The homogeneous polynomial $P_{n,k}(t_1, \dots, t_k)$ of degree $n$ with hyper-Catalan
coefficients (`Cgeode.tex:68`):
$$P_{n,k}(t_1, \dots, t_k) :=
  \sum_{m_1 + \dots + m_k = n} C(m_1, \dots, m_k) t_1^{m_1} \cdots t_k^{m_k}.$$ -/
noncomputable def geodeNumPoly (n k : ℕ) : MvPolynomial (Fin k) ℚ :=
  ∑ d ∈ simplexFinsupp k n, monomial d (hyperCatalan d)

theorem geodeNumPoly_def (n k : ℕ) :
    geodeNumPoly n k = ∑ d ∈ simplexFinsupp k n, monomial d (hyperCatalan d) := by rfl

@[simp]
theorem coeff_geodeNumPoly (n k : ℕ) (d : Fin k →₀ ℕ) :
    (geodeNumPoly n k).coeff d = if indexSum d = n then hyperCatalan d else 0 := by
  rw [geodeNumPoly_def, coeff_sum]
  simp only [coeff_monomial]
  by_cases hd : indexSum d = n
  · rw [ite_eq_left hd, sum_eq_single d]
    · simp
    · intro b _ hbd
      exact ite_eq_right hbd
    · intro hnot
      exfalso
      exact hnot (mem_simplexFinsupp.mpr hd)
  · rw [ite_eq_right hd]
    refine sum_eq_zero fun b hb => ?_
    have hbd : b ≠ d := by
      rintro rfl
      exact hd (mem_simplexFinsupp.mp hb)
    exact ite_eq_right hbd

/-- The linear polynomial $t_1 + \dots + t_k \in \mathbb{Q}[t_1, \dots, t_k]$ (`Cgeode.tex:74`). -/
noncomputable def varSum (k : ℕ) : MvPolynomial (Fin k) ℚ :=
  ∑ i : Fin k, X i

theorem varSum_def (k : ℕ) : varSum k = ∑ i : Fin k, X i := by rfl

/-- When $k \ge 1$, the linear form $t_1 + \dots + t_k$ is nonzero. -/
theorem varSum_ne_zero {k : ℕ} (hk : 1 ≤ k) : varSum k ≠ 0 := by
  intro h
  have i0 : Fin k := ⟨0, by omega⟩
  have hc : (varSum k).coeff (Finsupp.single i0 1) = 0 := by rw [h]; simp
  rw [varSum_def, coeff_sum] at hc
  have h1 : (∑ i : Fin k, (X i : MvPolynomial (Fin k) ℚ).coeff (Finsupp.single i0 1)) = 1 := by
    rw [sum_eq_single i0]
    · simp [coeff_X]
    · intro b _ hbi
      rw [coeff_X, ite_eq_right]
      intro hsingle
      exact hbi (Finsupp.single_left_injective (by decide : (1 : ℕ) ≠ 0) hsingle)
    · intro hnot
      exact False.elim (hnot (mem_univ i0))
  linarith

/-- Coefficient of $(t_1 + \dots + t_k) \cdot p$ at exponent vector $d$. -/
theorem coeff_varSum_mul {k : ℕ} (p : MvPolynomial (Fin k) ℚ) (d : Fin k →₀ ℕ) :
    (varSum k * p).coeff d =
      ∑ i : Fin k, if 1 ≤ d i then p.coeff (d - Finsupp.single i 1) else 0 := by
  rw [varSum_def, sum_mul, coeff_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [X, coeff_monomial_mul', one_mul]
  simp [Finsupp.single_le_iff]

theorem indexSum_subOneAt {k : ℕ} (m : Fin k → ℕ) (i : Fin k) (hi : 1 ≤ m i) :
    indexSum (subOneAt m i) + 1 = indexSum m := by
  simp only [indexSum_def, subOneAt_apply]
  rw [← add_sum_erase univ _ (mem_univ i)]
  symm
  rw [← add_sum_erase univ _ (mem_univ i)]
  have hrest :
      (∑ j ∈ univ.erase i, if j = i then m i - 1 else m j) = ∑ j ∈ univ.erase i, m j := by
    refine sum_congr rfl fun j hj => ?_
    exact ite_eq_right (ne_of_mem_erase hj)
  rw [ite_eq_left rfl, hrest]
  omega

theorem indexSum_addOneAt {k : ℕ} (m : Fin k → ℕ) (i : Fin k) :
    indexSum (addOneAt m i) = indexSum m + 1 := by
  have h1 := indexSum_subOneAt (addOneAt m i) i (by simp)
  rw [subOneAt_addOneAt_self] at h1
  omega

private theorem prod_factorial_subOneAt {k : ℕ} (m : Fin k → ℕ) (i : Fin k) (hi : 1 ≤ m i) :
    ((m i : ℕ) : ℚ) * (∏ j : Fin k, ((subOneAt m i j).factorial : ℚ)) =
      ∏ j : Fin k, ((m j).factorial : ℚ) := by
  rw [← mul_prod_erase univ _ (mem_univ i)]
  symm
  rw [← mul_prod_erase univ _ (mem_univ i)]
  have hhead : ((m i).factorial : ℚ) = ((m i : ℕ) : ℚ) * ((subOneAt m i i).factorial : ℚ) := by
    simp only [subOneAt_apply, ite_true]
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : m i ≠ 0) with ⟨r, hr⟩
    rw [hr, Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul]
  rw [hhead, mul_assoc]
  congr 2
  refine prod_congr rfl fun j hj => ?_
  have hji : j ≠ i := ne_of_mem_erase hj
  simp [subOneAt_apply, hji]

/-- Multinomial expansion of $(t_1 + \dots + t_k)^n$ on coefficients:
$$[t^d] (t_1 + \dots + t_k)^n =
  \begin{cases} \frac{n!}{d_1! \cdots d_k!} & \text{if } \sum_i d_i = n, \\ 0 & \text{otherwise.}
  \end{cases}$$ -/
theorem coeff_varSum_pow {k : ℕ} (n : ℕ) (d : Fin k →₀ ℕ) :
    ((varSum k) ^ n).coeff d = if indexSum d = n then multiFact d else 0 := by
  induction n generalizing d with
  | zero =>
    rw [pow_zero, coeff_one]
    by_cases hd : d = 0
    · subst hd
      simp [multiFact_def, indexSum_def]
    · have h0d : (0 : Fin k →₀ ℕ) ≠ d := Ne.symm hd
      have hsum : indexSum d ≠ 0 := by
        intro hs
        apply hd
        ext i
        have hle : d i ≤ ∑ j : Fin k, d j :=
          single_le_sum (fun j _ => Nat.zero_le (d j)) (mem_univ i)
        rw [← indexSum_def, hs] at hle
        simpa using Nat.eq_zero_of_le_zero hle
      rw [ite_eq_right h0d, ite_eq_right hsum]
  | succ n ih =>
    rw [pow_succ', coeff_varSum_mul]
    simp only [ih, coe_sub_single_one]
    by_cases hd : indexSum d = n + 1
    · rw [ite_eq_left hd]
      have hterm :
          ∀ i : Fin k,
            (if 1 ≤ d i then
              if indexSum (subOneAt d i) = n then multiFact (subOneAt d i) else 0
            else 0) =
              ((d i : ℕ) : ℚ) * ((n.factorial : ℚ) / ∏ j : Fin k, ((d j).factorial : ℚ)) := by
        intro i
        by_cases hi : 1 ≤ d i
        · have hsum_sub : indexSum (subOneAt d i) = n := by
            have := indexSum_subOneAt d i hi
            omega
          rw [ite_eq_left hi, ite_eq_left hsum_sub, multiFact_def, hsum_sub,
            ← prod_factorial_subOneAt d i hi]
          have hdi : ((d i : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : d i ≠ 0)
          field_simp
        · have hdi0 : d i = 0 := by omega
          rw [ite_eq_right hi, hdi0]
          simp
      simp only [hterm, ← sum_mul]
      have hsum_cast : (∑ i : Fin k, ((d i : ℕ) : ℚ)) = ((n + 1 : ℕ) : ℚ) := by
        rw [← Nat.cast_sum, ← indexSum_def, hd]
      rw [hsum_cast, multiFact_def, hd, Nat.factorial_succ, Nat.cast_mul, mul_div_assoc]
    · rw [ite_eq_right hd]
      refine sum_eq_zero fun i _ => ?_
      by_cases hi : 1 ≤ d i
      · have hsum_ne : indexSum (subOneAt d i) ≠ n := by
          have := indexSum_subOneAt d i hi
          omega
        rw [ite_eq_left hi, ite_eq_right hsum_ne]
      · exact ite_eq_right hi

/-- Generating algebra homomorphism
$\Psi : \mathbb{Q}[t_1, \dots, t_k] \to (\mathbb{Q}[t_1, \dots, t_k])[X]$ sending
$t_i \mapsto t_i (1 + X)^{i+1}$. -/
noncomputable def psiHom (k : ℕ) :
    MvPolynomial (Fin k) ℚ →ₐ[ℚ] Polynomial (MvPolynomial (Fin k) ℚ) :=
  aeval fun i : Fin k => Polynomial.C (X i) * (1 + Polynomial.X) ^ (i.1 + 2)

private theorem psiHom_monomial_one {k : ℕ} (s : Fin k →₀ ℕ) :
    psiHom k (monomial s 1) =
      Polynomial.C (monomial s 1) * (1 + Polynomial.X) ^ (hyperCatalanNumWeight s) := by
  induction s using Finsupp.induction_linear with
  | zero =>
    rw [hyperCatalanNumWeight_zero, pow_zero, mul_one]
    change psiHom k 1 = Polynomial.C 1
    simp
  | add s₁ s₂ ih₁ ih₂ =>
    have hmul : (monomial (s₁ + s₂) (1 : ℚ) : MvPolynomial (Fin k) ℚ) =
        monomial s₁ 1 * monomial s₂ 1 := by
      rw [monomial_mul_monomial, one_mul]
    rw [hmul, map_mul, ih₁, ih₂, Polynomial.C.map_mul, hyperCatalanNumWeight_add, pow_add]
    ring
  | single i e =>
    rw [← X_pow_eq_monomial, map_pow, psiHom, aeval_X, mul_pow, ← Polynomial.C.map_pow, ← pow_mul,
      hyperCatalanNumWeight_single]

private theorem psiHom_monomial {k : ℕ} (s : Fin k →₀ ℕ) (a : ℚ) :
    psiHom k (monomial s a) =
      Polynomial.C (monomial s a) * (1 + Polynomial.X) ^ (hyperCatalanNumWeight s) := by
  have hca : (monomial s a : MvPolynomial (Fin k) ℚ) = C a * monomial s 1 := by
    rw [C_mul_monomial, mul_one]
  rw [hca, map_mul, psiHom_monomial_one, Polynomial.C.map_mul, ← mul_assoc]
  congr 1
  simp [psiHom]

private theorem coeff_one_add_X_pow_mv {k : ℕ} (S n : ℕ) :
    ((1 + Polynomial.X : Polynomial (MvPolynomial (Fin k) ℚ)) ^ S).coeff n =
      C ((S.choose n : ℕ) : ℚ) := by
  have hmap :
      (1 + Polynomial.X : Polynomial (MvPolynomial (Fin k) ℚ)) ^ S =
        ((1 + Polynomial.X : Polynomial ℚ) ^ S).map (C : ℚ →+* MvPolynomial (Fin k) ℚ) := by
    simp
  rw [hmap, Polynomial.coeff_map, Polynomial.coeff_one_add_X_pow]

/-- For every polynomial $p \in \mathbb{Q}[t_1, \dots, t_k]$, extracting $[X^n]$ from $\Psi(p)$
multiplies the $t^d$-coefficient by $\binom{2d_1 + 3d_2 + \dots + (k+1)d_k}{n}$. -/
theorem coeff_coeff_psiHom {k : ℕ} (p : MvPolynomial (Fin k) ℚ) (n : ℕ) (d : Fin k →₀ ℕ) :
    ((psiHom k p).coeff n).coeff d =
      p.coeff d * (((hyperCatalanNumWeight d).choose n : ℕ) : ℚ) := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [psiHom_monomial, Polynomial.coeff_C_mul, coeff_one_add_X_pow_mv, mul_comm (monomial s a),
      coeff_C_mul, coeff_monomial]
    by_cases hsd : s = d
    · subst hsd; simp [mul_comm]
    · simp [hsd]
  | add p q ihp ihq =>
    simp [map_add, ihp, ihq, add_mul]

/-- The Hyper-Catalan generating identity:
$$P_{n+1, k}(t_1, \dots, t_k) =
  \frac{1}{n + 1} [X^n] \left( \sum_{i=1}^k t_i (1 + X)^{i+1} \right)^{n+1}.$$ -/
theorem geodeNumPoly_succ_eq_coeff_psiHom {k : ℕ} (n : ℕ) :
    geodeNumPoly (n + 1) k =
      (((n + 1 : ℕ) : ℚ)⁻¹) • ((psiHom k ((varSum k) ^ (n + 1))).coeff n) := by
  ext d
  rw [coeff_smul, smul_eq_mul, coeff_coeff_psiHom, coeff_varSum_pow, coeff_geodeNumPoly]
  by_cases hd : indexSum d = n + 1
  · rw [ite_eq_left hd, ite_eq_left hd]
    have hmul := mul_hyperCatalan_eq_choose_mul_multiFact d hd
    have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [eq_inv_mul_iff_mul_eq₀ hn1, hmul, mul_comm]
  · rw [ite_eq_right hd, ite_eq_right hd, zero_mul, mul_zero]

/-- Auxiliary polynomial $B_k(X) = \sum_{i=1}^k t_i \sum_{r=0}^{i+1} (1 + X)^r$ satisfying
$\Psi(t_1 + \dots + t_k) = (t_1 + \dots + t_k) + X B_k(X)$. -/
noncomputable def geodeRemPoly (k : ℕ) : Polynomial (MvPolynomial (Fin k) ℚ) :=
  ∑ i : Fin k,
    Polynomial.C (X i) * ∑ r ∈ range (i.1 + 2), (1 + Polynomial.X) ^ r

theorem psiHom_varSum_eq_C_add_X_mul (k : ℕ) :
    psiHom k (varSum k) = Polynomial.C (varSum k) + Polynomial.X * geodeRemPoly k := by
  rw [varSum_def, map_sum, map_sum Polynomial.C, geodeRemPoly, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [psiHom, aeval_X]
  have hgeom :
      (∑ r ∈ range (i.1 + 2), (1 + Polynomial.X : Polynomial (MvPolynomial (Fin k) ℚ)) ^ r) *
        ((1 + Polynomial.X) - 1) =
      (1 + Polynomial.X) ^ (i.1 + 2) - 1 :=
    geom_sum_mul (1 + Polynomial.X) (i.1 + 2)
  have hX : (1 + Polynomial.X : Polynomial (MvPolynomial (Fin k) ℚ)) - 1 = Polynomial.X := by ring
  rw [hX] at hgeom
  have hpow :
      (1 + Polynomial.X : Polynomial (MvPolynomial (Fin k) ℚ)) ^ (i.1 + 2) =
        1 + Polynomial.X * ∑ r ∈ range (i.1 + 2), (1 + Polynomial.X) ^ r := by
    calc (1 + Polynomial.X : Polynomial (MvPolynomial (Fin k) ℚ)) ^ (i.1 + 2)
        = ((1 + Polynomial.X) ^ (i.1 + 2) - 1) + 1 := by ring
      _ = (∑ r ∈ range (i.1 + 2), (1 + Polynomial.X) ^ r) * Polynomial.X + 1 := by rw [← hgeom]
      _ = 1 + Polynomial.X * ∑ r ∈ range (i.1 + 2), (1 + Polynomial.X) ^ r := by ring
  rw [hpow]
  ring

/-- The Geode polynomial $Q_{n,k}(t_1, \dots, t_k)$ (`Cgeode.tex:78-81`):
$$Q_{n,k}(t_1, \dots, t_k) := \frac{P_{n+1,k}(t_1, \dots, t_k)}{t_1 + \dots + t_k}.$$ -/
noncomputable def geodePoly (n k : ℕ) : MvPolynomial (Fin k) ℚ :=
  (((n + 1 : ℕ) : ℚ)⁻¹) •
    ((∑ j ∈ range (n + 1),
      (psiHom k (varSum k)) ^ j * (Polynomial.X * geodeRemPoly k) ^ (n - j)).coeff n)

theorem geodePoly_def (n k : ℕ) :
    geodePoly n k =
      (((n + 1 : ℕ) : ℚ)⁻¹) •
        ((∑ j ∈ range (n + 1),
          (psiHom k (varSum k)) ^ j * (Polynomial.X * geodeRemPoly k) ^ (n - j)).coeff n) := by
  rfl

/-- Defining quotient identity for the Geode polynomial (`Cgeode.tex:78-81`):
$$(t_1 + \dots + t_k)\, Q_{n,k}(t_1, \dots, t_k) = P_{n+1,k}(t_1, \dots, t_k).$$ -/
theorem varSum_mul_geodePoly (n k : ℕ) :
    varSum k * geodePoly n k = geodeNumPoly (n + 1) k := by
  rw [geodePoly_def, geodeNumPoly_succ_eq_coeff_psiHom, mul_smul_comm]
  congr 1
  rw [map_pow]
  let a : Polynomial (MvPolynomial (Fin k) ℚ) := psiHom k (varSum k)
  let b : Polynomial (MvPolynomial (Fin k) ℚ) := Polynomial.X * geodeRemPoly k
  have hab : a - b = Polynomial.C (varSum k) := by
    dsimp [a, b]
    rw [psiHom_varSum_eq_C_add_X_mul]
    ring
  have hgeom : (∑ j ∈ range (n + 1), a ^ j * b ^ (n - j)) * (a - b) = a ^ (n + 1) - b ^ (n + 1) :=
    geom_sum₂_mul a b (n + 1)
  have ha :
      a ^ (n + 1) =
        Polynomial.C (varSum k) * (∑ j ∈ range (n + 1), a ^ j * b ^ (n - j)) + b ^ (n + 1) := by
    calc a ^ (n + 1) = (a ^ (n + 1) - b ^ (n + 1)) + b ^ (n + 1) := by ring
      _ = (∑ j ∈ range (n + 1), a ^ j * b ^ (n - j)) * (a - b) + b ^ (n + 1) := by rw [← hgeom]
      _ = Polynomial.C (varSum k) * (∑ j ∈ range (n + 1), a ^ j * b ^ (n - j)) + b ^ (n + 1) := by
        rw [hab, mul_comm]
  have hb_coeff : (b ^ (n + 1)).coeff n = 0 := by
    dsimp [b]
    rw [mul_pow, Polynomial.coeff_X_pow_mul']
    have hnot : ¬ n + 1 ≤ n := by omega
    exact ite_eq_right hnot
  change varSum k * (∑ j ∈ range (n + 1), a ^ j * b ^ (n - j)).coeff n = (a ^ (n + 1)).coeff n
  rw [ha, Polynomial.coeff_add, hb_coeff, add_zero, Polynomial.coeff_C_mul]

/-- **The Geode Theorem** (Rubine and Wildberger, Theorem 12 of [WR]; `Cgeode.tex:73-74`):
For all positive integers $n$ and $k$, the polynomial $P_{n,k}(t_1, \dots, t_k)$ is divisible
by $t_1 + \dots + t_k$. -/
theorem geode_theorem (n k : ℕ) (hn : 1 ≤ n) :
    varSum k ∣ geodeNumPoly n k := by
  refine ⟨geodePoly (n - 1) k, ?_⟩
  have hn1 : n - 1 + 1 = n := by omega
  rw [varSum_mul_geodePoly, hn1]

/-- **Definition** (The Geode numbers, `Cgeode.tex:85-86`):
For every list of non-negative integers $[m_1, \dots, m_k]$, $G(m_1, \dots, m_k)$ is the
coefficient of $t_1^{m_1} \cdots t_k^{m_k}$ in $Q_{m_1 + \dots + m_k, k}(t_1, \dots, t_k)$. -/
noncomputable def geodeNumber {k : ℕ} (m : Fin k → ℕ) : ℚ :=
  (geodePoly (indexSum m) k).coeff (Finsupp.equivFunOnFinite.symm m)

theorem geodeNumber_def {k : ℕ} (m : Fin k → ℕ) :
    geodeNumber m = (geodePoly (indexSum m) k).coeff (Finsupp.equivFunOnFinite.symm m) := by rfl

/-- Fundamental step-sum recurrence for the Geode numbers (`Cgeode.tex:220-222`):
For every multi-index $m = (m_1, \dots, m_k)$ with $\sum_{i=1}^k m_i \ge 1$,
$$\sum_{\substack{i=1 \\ m_i \ge 1}}^k G(m - e_i) = C(m_1, \dots, m_k).$$ -/
theorem geodeNumber_step_sum {k : ℕ} (m : Fin k → ℕ) (hm : 1 ≤ indexSum m) :
    (∑ i : Fin k, if 1 ≤ m i then geodeNumber (subOneAt m i) else 0) = hyperCatalan m := by
  let n := indexSum m - 1
  have hn : indexSum m = n + 1 := by omega
  let d : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm m
  have hdm : (d : Fin k → ℕ) = m := rfl
  have h1 : (varSum k * geodePoly n k).coeff d = (geodeNumPoly (n + 1) k).coeff d := by
    rw [varSum_mul_geodePoly]
  rw [coeff_varSum_mul, coeff_geodeNumPoly, hdm, ite_eq_left hn] at h1
  rw [← h1]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : 1 ≤ m i
  · rw [ite_eq_left hi, ite_eq_left hi, geodeNumber_def]
    have hsum : indexSum (subOneAt m i) = n := by
      have := indexSum_subOneAt m i hi
      omega
    rw [hsum, symm_subOneAt]
  · rw [ite_eq_right hi, ite_eq_right hi]

private theorem sum_erase_subOneAt_addOneAt_lt {k : ℕ} (m : Fin k → ℕ) (i₀ i : Fin k)
    (hi : i ∈ univ.erase i₀) (hmi : 1 ≤ m i) :
    (∑ j ∈ univ.erase i₀, subOneAt (addOneAt m i₀) i j) < ∑ j ∈ univ.erase i₀, m j := by
  have hii0 : i ≠ i₀ := ne_of_mem_erase hi
  rw [← add_sum_erase (univ.erase i₀) _ hi]
  conv_rhs => rw [← add_sum_erase (univ.erase i₀) _ hi]
  have hhead : subOneAt (addOneAt m i₀) i i = m i - 1 := by
    simp [subOneAt_apply, addOneAt_apply, hii0]
  have hrest :
      (∑ j ∈ (univ.erase i₀).erase i, subOneAt (addOneAt m i₀) i j) =
        ∑ j ∈ (univ.erase i₀).erase i, m j := by
    refine sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := ne_of_mem_erase hj
    have hji0 : j ≠ i₀ := ne_of_mem_erase (mem_of_mem_erase hj)
    simp [subOneAt_apply, addOneAt_apply, hji, hji0]
  rw [hhead, hrest]
  omega

/-- Uniqueness characterization of the Geode numbers (`Cgeode.tex:220-222`):
For $k \ge 1$, `geodeNumber` is the unique function $G : (\mathrm{Fin}\ k \to \mathbb{N}) \to
\mathbb{Q}$ satisfying the step-sum recurrence $\sum_{i : m_i \ge 1} G(m - e_i) = C(m)$ for all
$m$ with $\sum_i m_i \ge 1$. -/
theorem geodeNumber_unique_of_step_sum {k : ℕ} (hk : 1 ≤ k)
    (G : (Fin k → ℕ) → ℚ)
    (hG : ∀ m : Fin k → ℕ, 1 ≤ indexSum m →
      (∑ i : Fin k, if 1 ≤ m i then G (subOneAt m i) else 0) = hyperCatalan m) :
    ∀ m : Fin k → ℕ, G m = geodeNumber m := by
  let i₀ : Fin k := ⟨0, by omega⟩
  have hrec : ∀ (F : (Fin k → ℕ) → ℚ),
      (∀ m : Fin k → ℕ, 1 ≤ indexSum m →
        (∑ i : Fin k, if 1 ≤ m i then F (subOneAt m i) else 0) = hyperCatalan m) →
      ∀ m : Fin k → ℕ,
        F m = hyperCatalan (addOneAt m i₀) -
          ∑ i ∈ univ.erase i₀,
            if 1 ≤ m i then F (subOneAt (addOneAt m i₀) i) else 0 := by
    intro F hF m
    have hm1 : 1 ≤ indexSum (addOneAt m i₀) := by
      rw [indexSum_addOneAt]; omega
    have hstep := hF (addOneAt m i₀) hm1
    rw [← add_sum_erase univ _ (mem_univ i₀)] at hstep
    have hhead :
        (if 1 ≤ addOneAt m i₀ i₀ then F (subOneAt (addOneAt m i₀) i₀) else 0) = F m := by
      simp [subOneAt_addOneAt_self]
    have htail :
        (∑ i ∈ univ.erase i₀,
          if 1 ≤ addOneAt m i₀ i then F (subOneAt (addOneAt m i₀) i) else 0) =
        ∑ i ∈ univ.erase i₀,
          if 1 ≤ m i then F (subOneAt (addOneAt m i₀) i) else 0 := by
      refine sum_congr rfl fun i hi => ?_
      have hii0 : i ≠ i₀ := ne_of_mem_erase hi
      simp [addOneAt_apply, hii0]
    rw [hhead, htail] at hstep
    linarith
  have hmain : ∀ s : ℕ, ∀ m : Fin k → ℕ, (∑ j ∈ univ.erase i₀, m j) = s →
      G m = geodeNumber m := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro m hms
      rw [hrec G hG m, hrec geodeNumber geodeNumber_step_sum m]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      by_cases hmi : 1 ≤ m i
      · rw [ite_eq_left hmi, ite_eq_left hmi]
        have hlt : (∑ j ∈ univ.erase i₀, subOneAt (addOneAt m i₀) i j) < s := by
          rw [← hms]
          exact sum_erase_subOneAt_addOneAt_lt m i₀ i hi hmi
        exact ih _ hlt _ rfl
      · rw [ite_eq_right hmi, ite_eq_right hmi]
  intro m
  exact hmain _ m rfl

end Papers.arxiv_2508_10245
