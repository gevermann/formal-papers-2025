module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Naima Tasnim, Atefeh Gilani, Lalitha Sankar, and Oliver Kosut, "Reveal-or-Obscure: A
Differentially Private Sampling Algorithm for Discrete Distributions", arXiv:2504.14696 (v1),
https://arxiv.org/abs/2504.14696. Original paper copyright (c) 2025 Naima Tasnim, Atefeh Gilani,
Lalitha Sankar, and Oliver Kosut, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2504_14696.ROO

/-!
# Data-Specific Reveal-or-Obscure (`DS-ROO`), Recursion Lemmas, and Differential Privacy

Formalization of Section 4, Section 4.1, and Appendices C–D of Naima Tasnim, Atefeh Gilani,
Lalitha Sankar, and Oliver Kosut, *Reveal-or-Obscure: A Differentially Private Sampling Algorithm
for Discrete Distributions* (`main.tex`, `arXiv:2504.14696v1`):

- **Minimum empirical symbol count (`minEmpCount`)**: $m(x^n) = \min_{y \in \mathrm{Fin}\,k}
  \mathrm{empCount}(x^n, y)$, together with the cardinality bound $k \cdot m(x^n) \le n$ and the
  unit-sensitivity bound $|m(x^n) - m(x'^n)| \le 1$ under `AdjacentDatasets`.
- **Algorithm 2**: The adaptive Data-Specific Reveal-or-Obscure (`DS-ROO`) transition kernel
  `dsRooKernel`, recursion coefficients `dsRooU`, `dsRooV`, `dsRooW` (Eqs. (10)–(12)), adaptive
  mixing probability `dsRooQ` (Eqs. (9), (13)), threshold `dsRooThreshold` (Eqs. (60), (101)),
  probability bounds $0 \le q_m \le 1$, and Markov kernel validity
  `isDiscreteMarkovKernel_dsRooKernel`.
- **Lemma 2 (Appendix D)**: Antitonicity `dsRooQ_antitone` ($q_m \le q_{m-1}$ for $1 \le m$ with
  $m k \le n$).
- **Repaired Lemma 3 (Appendix D, Eq. (93))**: Non-strict threshold lower bound $t_m \le q_m$ for
  $(m + 1) k \le n$ (`dsRooThreshold_le_dsRooQ`), and strict bound $t_m < q_m$ whenever $m \ge 1$
  and $(m + 1) k < n$ (`dsRooThreshold_lt_dsRooQ`) or $1 < m (e^\varepsilon - 1)$
  (`dsRooThreshold_lt_dsRooQ_of_one_lt`).
- **Repaired Lemma 4 (Appendix D, Eq. (111))**: Non-strict recursion inequality
  $u_m q_{m+1} \le v_m q_m + w_m$ for $(m + 1) k \le n$ (`dsRooU_mul_dsRooQ_succ_le`), and strict
  inequality when $(m + 1) k < n$ (`dsRooU_mul_dsRooQ_succ_lt`).
- **Repaired Theorem 2 (Section 4 & Appendix C)**: Exact conditional privacy theorem
  `dsRooKernel_isEpsilonDP_of_conditions` (requiring the step-decay condition
  $1 - q_{m+1} \le e^\varepsilon (1 - q_m)$ for $(m + 1) k < n$ and the non-divisible top-boundary
  condition $t_{\lfloor n/k \rfloor} \le q_{\lfloor n/k \rfloor}$ when $k \nmid n$ and
  $\lfloor n/k \rfloor \ge 1$), plus unconditional privacy theorems for $\varepsilon \ge \log 2$
  (`dsRooKernel_isEpsilonDP_of_exp_ge_two`) and $n \le k$ (`dsRooKernel_isEpsilonDP_of_le`).
- **Section 4.1 Utility & Concrete Instantiation**: Output marginal formula
  `outputMarginal_dsRooKernel`, total variation upper bound
  `finTvDist_outputMarginal_dsRooKernel_le`, strict improvement over fixed-parameter `ROO` on
  full-support distributions for $k \le n$ (`finTvDist_outputMarginal_dsRooKernel_lt`), and
  benchmarks `dsRooBenchmark_fin3` and `dsRooBenchmark_nondiv_fin2`.

## Main declarations

- `Papers.arxiv_2504_14696.minEmpCount`, `Papers.arxiv_2504_14696.minEmpCount_mul_le`,
  `Papers.arxiv_2504_14696.minEmpCount_sub_le_one`: minimum empirical symbol count and
  sensitivity bounds.
- `Papers.arxiv_2504_14696.dsRooU`, `Papers.arxiv_2504_14696.dsRooV`,
  `Papers.arxiv_2504_14696.dsRooW`, `Papers.arxiv_2504_14696.dsRooQ`,
  `Papers.arxiv_2504_14696.dsRooThreshold`, `Papers.arxiv_2504_14696.dsRooKernel`,
  `Papers.arxiv_2504_14696.isDiscreteMarkovKernel_dsRooKernel`: Algorithm 2 parameters, kernel,
  and Markov kernel validity.
- `Papers.arxiv_2504_14696.dsRooQ_antitone`,
  `Papers.arxiv_2504_14696.dsRooThreshold_le_dsRooQ`,
  `Papers.arxiv_2504_14696.dsRooThreshold_lt_dsRooQ`,
  `Papers.arxiv_2504_14696.dsRooU_mul_dsRooQ_succ_le`,
  `Papers.arxiv_2504_14696.dsRooU_mul_dsRooQ_succ_lt`: Lemmas 2, 3 (repaired), and 4 (repaired).
- `Papers.arxiv_2504_14696.dsRooKernel_isEpsilonDP_of_conditions`,
  `Papers.arxiv_2504_14696.dsRooKernel_isDifferentiallyPrivate_of_conditions`,
  `Papers.arxiv_2504_14696.dsRooKernel_isEpsilonDP_of_exp_ge_two`,
  `Papers.arxiv_2504_14696.dsRooKernel_isEpsilonDP_of_le`: Repaired Theorem 2 and unconditional
  parameter regimes.
- `Papers.arxiv_2504_14696.outputMarginal_dsRooKernel`,
  `Papers.arxiv_2504_14696.finTvDist_outputMarginal_dsRooKernel_le`,
  `Papers.arxiv_2504_14696.finTvDist_outputMarginal_dsRooKernel_lt`,
  `Papers.arxiv_2504_14696.dsRooBenchmark_fin3`,
  `Papers.arxiv_2504_14696.dsRooBenchmark_nondiv_fin2`: Section 4.1 utility analysis and
  concrete benchmarks.

## Source correspondence

Anchored to Section 4 (`main.tex:276-400`, Algorithm 2, Theorem 2, Section 4.1) and Appendices C–D
(`main.tex:553-771`, Lemmas 2–4).

## Formalization notes

See `Papers/arxiv_2504_14696/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2504_14696/Errata.lean` for strictness and boundary-condition notes on Lemmas 3–4
and Theorem 2 of `arXiv:2504.14696v1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators

namespace Papers.arxiv_2504_14696

section MinimumEmpiricalCount

variable {n k : ℕ}

/-- Minimum number of occurrences of any symbol $y \in \mathrm{Fin}\,k$ in dataset
$x : \mathrm{Fin}\,n \to \mathrm{Fin}\,k$ for $k > 0$ (totalized to $0$ when $k = 0$). -/
def minEmpCount (x : Fin n → Fin k) : ℕ :=
  if hk : 0 < k then
    (Finset.univ : Finset (Fin k)).inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (empCount x)
  else 0

/-- Unfolding formula for `Papers.arxiv_2504_14696.minEmpCount`. -/
lemma minEmpCount_def (x : Fin n → Fin k) :
    minEmpCount x =
      if hk : 0 < k then
        (Finset.univ : Finset (Fin k)).inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (empCount x)
      else 0 := rfl

/-- Evaluation formula for `Papers.arxiv_2504_14696.minEmpCount` when $k > 0$. -/
@[simp, grind =]
lemma minEmpCount_of_pos (hk : 0 < k) (x : Fin n → Fin k) :
    minEmpCount x =
      (Finset.univ : Finset (Fin k)).inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (empCount x) := by
  simp [minEmpCount_def, hk]

/-- Every symbol count is at least `minEmpCount x`. -/
lemma minEmpCount_le (hk : 0 < k) (x : Fin n → Fin k) (y : Fin k) :
    minEmpCount x ≤ empCount x y := by
  rw [minEmpCount_of_pos hk]
  exact Finset.inf'_le (empCount x) (Finset.mem_univ y)

/-- When $k > 0$, some symbol $y \in \mathrm{Fin}\,k$ attains `empCount x y = minEmpCount x`. -/
lemma exists_empCount_eq_minEmpCount (hk : 0 < k) (x : Fin n → Fin k) :
    ∃ y : Fin k, empCount x y = minEmpCount x := by
  rw [minEmpCount_of_pos hk]
  obtain ⟨y, _, hy⟩ :=
    Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset (Fin k)))
      ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (empCount x)
  exact ⟨y, hy.symm⟩

/-- Cardinality bound $k \cdot m(x^n) \le n$ on the minimum empirical symbol count. -/
lemma minEmpCount_mul_le (hk : 0 < k) (x : Fin n → Fin k) :
    k * minEmpCount x ≤ n := by
  calc
    k * minEmpCount x = ∑ _y : Fin k, minEmpCount x := by simp
    _ ≤ ∑ y : Fin k, empCount x y := Finset.sum_le_sum fun y _ ↦ minEmpCount_le hk x y
    _ = n := sum_empCount x

/-- Quotient bound $m(x^n) \le \lfloor n / k \rfloor$ on the minimum empirical symbol count. -/
lemma minEmpCount_le_div (hk : 0 < k) (x : Fin n → Fin k) :
    minEmpCount x ≤ n / k :=
  (Nat.le_div_iff_mul_le hk).mpr (by rw [mul_comm]; exact minEmpCount_mul_le hk x)

/-- Under `AdjacentDatasets x x'`, the minimum empirical symbol count increases by at most $1$. -/
lemma minEmpCount_le_add_one_of_adjacentDatasets (hk : 0 < k) {x x' : Fin n → Fin k}
    (hadj : AdjacentDatasets x x') :
    minEmpCount x ≤ minEmpCount x' + 1 := by
  obtain ⟨y, hy⟩ := exists_empCount_eq_minEmpCount hk x'
  calc
    minEmpCount x ≤ empCount x y := minEmpCount_le hk x y
    _ ≤ empCount x' y + 1 := empCount_le_add_one_of_adjacentDatasets hadj y
    _ = minEmpCount x' + 1 := by rw [hy]

/-- Sensitivity of `minEmpCount` under `AdjacentDatasets`:
$|m(x^n) - m(x'^n)| \le 1$. -/
lemma minEmpCount_sub_le_one (hk : 0 < k) {x x' : Fin n → Fin k}
    (hadj : AdjacentDatasets x x') :
    |(minEmpCount x : ℝ) - (minEmpCount x' : ℝ)| ≤ 1 := by
  rw [abs_sub_le_iff]
  have h1 : (minEmpCount x : ℝ) ≤ (minEmpCount x' : ℝ) + 1 := by
    exact_mod_cast minEmpCount_le_add_one_of_adjacentDatasets hk hadj
  have h2 : (minEmpCount x' : ℝ) ≤ (minEmpCount x : ℝ) + 1 := by
    exact_mod_cast minEmpCount_le_add_one_of_adjacentDatasets hk hadj.symm
  exact ⟨by linarith, by linarith⟩

/-- When $k \cdot m(x^n) = n$, every symbol $y \in \mathrm{Fin}\,k$ appears with count
`minEmpCount x`. -/
lemma empCount_eq_of_minEmpCount_mul_eq (hk : 0 < k) {x : Fin n → Fin k}
    (hkm : k * minEmpCount x = n) (y : Fin k) :
    empCount x y = minEmpCount x := by
  have hsum : ∑ z : Fin k, minEmpCount x = ∑ z : Fin k, empCount x z := by
    simp [hkm, sum_empCount]
  exact ((Finset.sum_eq_sum_iff_of_le (fun z _ ↦ minEmpCount_le hk x z)).mp hsum y
    (Finset.mem_univ y)).symm

/-- When $k \cdot m(x^n) = n$ and $n > 0$, the empirical distribution `empDist x` is identically
uniform ($\frac{1}{k}$). -/
lemma empDist_eq_inv_of_minEmpCount_mul_eq (hk : 0 < k) (hn : 0 < n) {x : Fin n → Fin k}
    (hkm : k * minEmpCount x = n) (y : Fin k) :
    empDist x y = (k : ℝ)⁻¹ := by
  rw [empDist_of_pos hn, empCount_eq_of_minEmpCount_mul_eq hk hkm y]
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hkmR : (k : ℝ) * (minEmpCount x : ℝ) = n := by exact_mod_cast hkm
  field_simp
  linarith

end MinimumEmpiricalCount

section Algorithm2

/-- Coefficient $u_m = -\frac{m}{n} + \frac{1}{k} - \frac{1}{n}$ (Eq. (10)) of
Algorithm 2 (`DS-ROO`). -/
noncomputable def dsRooU (k n m : ℕ) : ℝ :=
  -(m : ℝ) / n + (k : ℝ)⁻¹ - (n : ℝ)⁻¹

/-- Unfolding formula for `Papers.arxiv_2504_14696.dsRooU`. -/
lemma dsRooU_def (k n m : ℕ) :
    dsRooU k n m = -(m : ℝ) / n + (k : ℝ)⁻¹ - (n : ℝ)⁻¹ := rfl

/-- Coefficient $v_m = e^\varepsilon \left(\frac{1}{k} - \frac{m}{n}\right)$ (Eq. (11))
of Algorithm 2 (`DS-ROO`). -/
noncomputable def dsRooV (k n : ℕ) (ε : ℝ) (m : ℕ) : ℝ :=
  Real.exp ε * ((k : ℝ)⁻¹ - (m : ℝ) / n)

/-- Unfolding formula for `Papers.arxiv_2504_14696.dsRooV`. -/
lemma dsRooV_def (k n : ℕ) (ε : ℝ) (m : ℕ) :
    dsRooV k n ε m = Real.exp ε * ((k : ℝ)⁻¹ - (m : ℝ) / n) := rfl

/-- Coefficient $w_m = -\frac{1}{n} - \frac{m}{n} + \frac{m}{n} e^\varepsilon$ (Eq. (12))
of Algorithm 2 (`DS-ROO`). -/
noncomputable def dsRooW (n : ℕ) (ε : ℝ) (m : ℕ) : ℝ :=
  -(n : ℝ)⁻¹ - (m : ℝ) / n + ((m : ℝ) / n) * Real.exp ε

/-- Unfolding formula for `Papers.arxiv_2504_14696.dsRooW`. -/
lemma dsRooW_def (n : ℕ) (ε : ℝ) (m : ℕ) :
    dsRooW n ε m = -(n : ℝ)⁻¹ - (m : ℝ) / n + ((m : ℝ) / n) * Real.exp ε := rfl

/-- Recursive uniform-sampling probability $q_m$ (Eqs. (9) and (13)) of Algorithm 2
(`DS-ROO`). -/
noncomputable def dsRooQ (k n : ℕ) (ε : ℝ) : ℕ → ℝ
  | 0 => (1 + ((n : ℝ) / k) * (Real.exp ε - 1))⁻¹
  | m + 1 =>
      max 0
        ((dsRooU k n (m + 1) / dsRooV k n ε (m + 1)) * dsRooQ k n ε m -
          dsRooW n ε (m + 1) / dsRooV k n ε (m + 1))

/-- Base value $q_0 = \left(1 + \frac{n}{k}(e^\varepsilon - 1)\right)^{-1}$ (Eq. (9))
for `Papers.arxiv_2504_14696.dsRooQ`. -/
@[simp, grind =]
lemma dsRooQ_zero (k n : ℕ) (ε : ℝ) :
    dsRooQ k n ε 0 = (1 + ((n : ℝ) / k) * (Real.exp ε - 1))⁻¹ := rfl

/-- Recursive step $q_{m+1} = \max\left\{0, \frac{u_{m+1}}{v_{m+1}} q_m -
\frac{w_{m+1}}{v_{m+1}}\right\}$ (Eq. (13)) for
`Papers.arxiv_2504_14696.dsRooQ`. -/
@[simp, grind =]
lemma dsRooQ_succ (k n : ℕ) (ε : ℝ) (m : ℕ) :
    dsRooQ k n ε (m + 1) =
      max 0
        ((dsRooU k n (m + 1) / dsRooV k n ε (m + 1)) * dsRooQ k n ε m -
          dsRooW n ε (m + 1) / dsRooV k n ε (m + 1)) := rfl

/-- Same-stratum threshold $t_m = \frac{w_m}{u_m - v_m}$ (Eqs. (60) and (101))
appearing in Lemma 3 and Theorem 2. -/
noncomputable def dsRooThreshold (k n : ℕ) (ε : ℝ) (m : ℕ) : ℝ :=
  dsRooW n ε m / (dsRooU k n m - dsRooV k n ε m)

/-- Unfolding formula for `Papers.arxiv_2504_14696.dsRooThreshold`. -/
lemma dsRooThreshold_def (k n : ℕ) (ε : ℝ) (m : ℕ) :
    dsRooThreshold k n ε m = dsRooW n ε m / (dsRooU k n m - dsRooV k n ε m) := rfl

/-- Algorithm 2 (Section 4): Data-Specific Reveal-or-Obscure (`DS-ROO`)
sampling mechanism
$M_{\mathrm{DS\text{-}ROO}}(x^n, y) = \frac{q_{m(x^n)}}{k} + (1 - q_{m(x^n)})\hat{P}_{x^n}(y)$
where $m(x^n) = \min_{z \in \mathrm{Fin}\,k} \mathrm{empCount}(x^n, z)$. -/
noncomputable def dsRooKernel (k n : ℕ) (ε : ℝ) (x : Fin n → Fin k) (y : Fin k) : ℝ :=
  let q := dsRooQ k n ε (minEmpCount x)
  q * uniformDist k y + (1 - q) * empDist x y

/-- Unfolding formula for `Papers.arxiv_2504_14696.dsRooKernel`. -/
lemma dsRooKernel_def (k n : ℕ) (ε : ℝ) (x : Fin n → Fin k) (y : Fin k) :
    dsRooKernel k n ε x y =
      dsRooQ k n ε (minEmpCount x) * uniformDist k y +
        (1 - dsRooQ k n ε (minEmpCount x)) * empDist x y := rfl

/-- Evaluation formula for `Papers.arxiv_2504_14696.dsRooKernel`. -/
@[simp, grind =]
lemma dsRooKernel_apply (k n : ℕ) (ε : ℝ) (x : Fin n → Fin k) (y : Fin k) :
    dsRooKernel k n ε x y =
      dsRooQ k n ε (minEmpCount x) * uniformDist k y +
        (1 - dsRooQ k n ε (minEmpCount x)) * empDist x y := rfl

/-- Explicit coordinate formula $\frac{q_m}{k} + (1 - q_m)\hat{P}_{x^n}(y)$ for `dsRooKernel`
when $k > 0$. -/
lemma dsRooKernel_of_pos {k n : ℕ} (hk : 0 < k) (ε : ℝ) (x : Fin n → Fin k) (y : Fin k) :
    dsRooKernel k n ε x y =
      dsRooQ k n ε (minEmpCount x) / k +
        (1 - dsRooQ k n ε (minEmpCount x)) * empDist x y := by
  rw [dsRooKernel_apply, uniformDist_of_pos hk, div_eq_mul_inv]

/-- For $k > 0$, $n > 0$, and $\varepsilon > 0$, the base parameter `dsRooQ k n ε 0` recovers
privacy budget $\varepsilon$ in `rooPrivacyBudget`. -/
lemma dsRooPrivacyBudget_zero {k n : ℕ} (hk : 0 < k) (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    rooPrivacyBudget k n (dsRooQ k n ε 0) = ε := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hexp : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  rw [rooPrivacyBudget_def, dsRooQ_zero]
  have hden : 1 + (n : ℝ) / k * (Real.exp ε - 1) ≠ 0 := by positivity
  have hinner :
      1 + (k : ℝ) * (1 - (1 + (n : ℝ) / k * (Real.exp ε - 1))⁻¹) /
          ((n : ℝ) * (1 + (n : ℝ) / k * (Real.exp ε - 1))⁻¹) =
        Real.exp ε := by
    field_simp
    ring
  rw [hinner, Real.log_exp]

end Algorithm2

section RecursionProperties

private lemma dsRooU_sub_dsRooV_eq {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (ε : ℝ) (m : ℕ) :
    dsRooU k n m - dsRooV k n ε m =
      -(((k : ℝ)⁻¹ - (m : ℝ) / n) * (Real.exp ε - 1) + (n : ℝ)⁻¹) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [dsRooU_def, dsRooV_def]
  field_simp
  ring

private lemma dsRooU_sub_dsRooV_neg {k n m : ℕ} (hk : 0 < k) (hn : 0 < n) {ε : ℝ} (hε : 0 < ε)
    (hmk : m * k ≤ n) :
    dsRooU k n m - dsRooV k n ε m < 0 := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hmkR : (m : ℝ) * k ≤ n := by exact_mod_cast hmk
  have hle : (m : ℝ) / n ≤ (k : ℝ)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ hnpos hkpos, one_mul]
    linarith
  have hsub : 0 ≤ (k : ℝ)⁻¹ - (m : ℝ) / n := sub_nonneg.mpr hle
  have hexp : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hinv : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr hnpos
  rw [dsRooU_sub_dsRooV_eq hk hn ε m]
  nlinarith

private lemma dsRooV_pos {k n m : ℕ} (hk : 0 < k) (hn : 0 < n) (ε : ℝ) (hmk : m * k < n) :
    0 < dsRooV k n ε m := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hmkR : (m : ℝ) * k < n := by exact_mod_cast hmk
  have hlt : (m : ℝ) / n < (k : ℝ)⁻¹ := by
    rw [← one_div, div_lt_div_iff₀ hnpos hkpos, one_mul]
    linarith
  rw [dsRooV_def]
  exact mul_pos (Real.exp_pos ε) (sub_pos.mpr hlt)

private lemma dsRooV_eq_zero {k n m : ℕ} (hk : 0 < k) (hn : 0 < n) (ε : ℝ) (hmk : m * k = n) :
    dsRooV k n ε m = 0 := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hmkR : (m : ℝ) * k = n := by exact_mod_cast hmk
  rw [dsRooV_def]
  have hsub : (k : ℝ)⁻¹ - (m : ℝ) / n = 0 := by
    field_simp
    linarith
  rw [hsub, mul_zero]

private lemma dsRooU_nonneg {k n m : ℕ} (hk : 0 < k) (hn : 0 < n) (hmk : (m + 1) * k ≤ n) :
    0 ≤ dsRooU k n m := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hmkR : ((m : ℝ) + 1) * k ≤ n := by exact_mod_cast hmk
  rw [dsRooU_def]
  have hid : -(m : ℝ) / n + (k : ℝ)⁻¹ - (n : ℝ)⁻¹ = (k : ℝ)⁻¹ - ((m : ℝ) + 1) / n := by
    field_simp
    ring
  rw [hid, sub_nonneg, ← one_div, div_le_div_iff₀ hnpos hkpos, one_mul]
  linarith

private lemma dsRooU_pos {k n m : ℕ} (hk : 0 < k) (hn : 0 < n) (hmk : (m + 1) * k < n) :
    0 < dsRooU k n m := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hmkR : ((m : ℝ) + 1) * k < n := by exact_mod_cast hmk
  rw [dsRooU_def]
  have hid : -(m : ℝ) / n + (k : ℝ)⁻¹ - (n : ℝ)⁻¹ = (k : ℝ)⁻¹ - ((m : ℝ) + 1) / n := by
    field_simp
    ring
  rw [hid, sub_pos, ← one_div, div_lt_div_iff₀ hnpos hkpos, one_mul]
  linarith

private lemma dsRooThreshold_zero {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (ε : ℝ) :
    dsRooThreshold k n ε 0 = dsRooQ k n ε 0 := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hw0 : dsRooW n ε 0 = -(n : ℝ)⁻¹ := by simp [dsRooW_def]
  have huv0 : dsRooU k n 0 - dsRooV k n ε 0 =
      -(n : ℝ)⁻¹ * (1 + (n : ℝ) / k * (Real.exp ε - 1)) := by
    rw [dsRooU_def, dsRooV_def]
    simp only [CharP.cast_eq_zero, zero_div, sub_zero]
    field_simp
    ring
  rw [dsRooThreshold_def, hw0, huv0, dsRooQ_zero, neg_mul, neg_div_neg_eq,
    div_mul_cancel_left₀ (inv_ne_zero (ne_of_gt hnpos))]

private lemma dsRooThreshold_eq_one_sub {k n m : ℕ} (hk : 0 < k) (hn : 0 < n) {ε : ℝ}
    (hε : 0 < ε) (hmk : m * k ≤ n) :
    dsRooThreshold k n ε m =
      1 - ((k : ℝ)⁻¹ * (Real.exp ε - 1)) /
        (((k : ℝ)⁻¹ - (m : ℝ) / n) * (Real.exp ε - 1) + (n : ℝ)⁻¹) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hmkR : (m : ℝ) * k ≤ n := by exact_mod_cast hmk
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have huv : dsRooU k n m - dsRooV k n ε m ≠ 0 :=
    ne_of_lt (dsRooU_sub_dsRooV_neg hk hn hε hmk)
  rw [dsRooU_sub_dsRooV_eq hk hn ε m] at huv
  have hden : ((k : ℝ)⁻¹ - (m : ℝ) / n) * (Real.exp ε - 1) + (n : ℝ)⁻¹ ≠ 0 := by
    intro h0
    apply huv
    rw [h0, neg_zero]
  have hden2 :
      -((m : ℝ) * Real.exp ε * k) + m * k + Real.exp ε * n + k - n ≠ 0 := by
    nlinarith
  rw [dsRooThreshold_def, dsRooU_sub_dsRooV_eq hk hn ε m, dsRooW_def]
  field_simp
  ring

private lemma dsRooThreshold_strictAnti {k n m : ℕ} (hk : 0 < k) (hn : 0 < n) {ε : ℝ}
    (hε : 0 < ε) (hmk : (m + 1) * k ≤ n) :
    dsRooThreshold k n ε (m + 1) < dsRooThreshold k n ε m := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hmk0 : m * k ≤ n := le_trans (Nat.mul_le_mul_right k (Nat.le_succ m)) hmk
  rw [dsRooThreshold_eq_one_sub hk hn hε hmk, dsRooThreshold_eq_one_sub hk hn hε hmk0]
  have hexp : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hnum : 0 < (k : ℝ)⁻¹ * (Real.exp ε - 1) := mul_pos (inv_pos.mpr hkpos) hexp
  have hmk1R : ((m + 1 : ℕ) : ℝ) * k ≤ n := by exact_mod_cast hmk
  have hle1 : ((m + 1 : ℕ) : ℝ) / n ≤ (k : ℝ)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ hnpos hkpos, one_mul]
    linarith
  have hden1 : 0 < ((k : ℝ)⁻¹ - ((m + 1 : ℕ) : ℝ) / n) * (Real.exp ε - 1) + (n : ℝ)⁻¹ := by
    have hsub : 0 ≤ (k : ℝ)⁻¹ - ((m + 1 : ℕ) : ℝ) / n := sub_nonneg.mpr hle1
    have hinv : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr hnpos
    nlinarith
  have hlt_m : (m : ℝ) / n < ((m + 1 : ℕ) : ℝ) / n := by
    rw [div_lt_div_iff_of_pos_right hnpos, Nat.cast_succ]
    linarith
  have hden_lt :
      ((k : ℝ)⁻¹ - ((m + 1 : ℕ) : ℝ) / n) * (Real.exp ε - 1) + (n : ℝ)⁻¹ <
        ((k : ℝ)⁻¹ - (m : ℝ) / n) * (Real.exp ε - 1) + (n : ℝ)⁻¹ := by
    nlinarith
  have hfrac :
      ((k : ℝ)⁻¹ * (Real.exp ε - 1)) /
          (((k : ℝ)⁻¹ - (m : ℝ) / n) * (Real.exp ε - 1) + (n : ℝ)⁻¹) <
        ((k : ℝ)⁻¹ * (Real.exp ε - 1)) /
          (((k : ℝ)⁻¹ - ((m + 1 : ℕ) : ℝ) / n) * (Real.exp ε - 1) + (n : ℝ)⁻¹) :=
    div_lt_div_of_pos_left hnum hden1 hden_lt
  linarith

private lemma dsRooThreshold_fixedPoint {k n m : ℕ} (hk : 0 < k) (hn : 0 < n) {ε : ℝ}
    (hε : 0 < ε) (hmk : m * k < n) :
    (dsRooU k n m / dsRooV k n ε m) * dsRooThreshold k n ε m -
        dsRooW n ε m / dsRooV k n ε m =
      dsRooThreshold k n ε m := by
  have hv : dsRooV k n ε m ≠ 0 := ne_of_gt (dsRooV_pos hk hn ε hmk)
  have huv : dsRooU k n m - dsRooV k n ε m ≠ 0 :=
    ne_of_lt (dsRooU_sub_dsRooV_neg hk hn hε (le_of_lt hmk))
  rw [dsRooThreshold_def]
  field_simp
  ring

/-- Repaired Lemma 3 (Appendix D, Eq. (93), non-strict bound): for any $k > 0$, $n > 0$,
$\varepsilon > 0$, and $m \in \mathbb{N}$ with $(m + 1) k \le n$,
$t_m = \frac{w_m}{u_m - v_m} \le q_m$. -/
theorem dsRooThreshold_le_dsRooQ {k n m : ℕ} (hk : 0 < k) (hn : 0 < n) {ε : ℝ} (hε : 0 < ε)
    (hmk : (m + 1) * k ≤ n) :
    dsRooThreshold k n ε m ≤ dsRooQ k n ε m := by
  induction m with
  | zero =>
      rw [dsRooThreshold_zero hk hn ε]
  | succ m ih =>
      have hmk_m : (m + 1) * k ≤ n :=
        le_trans (Nat.mul_le_mul_right k (Nat.le_succ (m + 1))) hmk
      have hmk_lt : (m + 1) * k < n := by
        have hsucc : (m + 1) * k + k ≤ n := by simpa [Nat.succ_mul] using hmk
        omega
      have ht_le : dsRooThreshold k n ε m ≤ dsRooQ k n ε m := ih hmk_m
      have ht_lt : dsRooThreshold k n ε (m + 1) < dsRooThreshold k n ε m :=
        dsRooThreshold_strictAnti (m := m) hk hn hε hmk_m
      have hu_nonneg : 0 ≤ dsRooU k n (m + 1) := dsRooU_nonneg hk hn hmk
      have hv_pos : 0 < dsRooV k n ε (m + 1) := dsRooV_pos hk hn ε hmk_lt
      have hratio : 0 ≤ dsRooU k n (m + 1) / dsRooV k n ε (m + 1) :=
        div_nonneg hu_nonneg (le_of_lt hv_pos)
      calc
        dsRooThreshold k n ε (m + 1)
            = (dsRooU k n (m + 1) / dsRooV k n ε (m + 1)) * dsRooThreshold k n ε (m + 1) -
                dsRooW n ε (m + 1) / dsRooV k n ε (m + 1) :=
              (dsRooThreshold_fixedPoint hk hn hε hmk_lt).symm
        _ ≤ (dsRooU k n (m + 1) / dsRooV k n ε (m + 1)) * dsRooQ k n ε m -
              dsRooW n ε (m + 1) / dsRooV k n ε (m + 1) := by
              exact sub_le_sub_right
                (mul_le_mul_of_nonneg_left (le_of_lt (lt_of_lt_of_le ht_lt ht_le)) hratio) _
        _ ≤ dsRooQ k n ε (m + 1) := by
              rw [dsRooQ_succ]
              exact le_max_right _ _

/-- Repaired Lemma 3 (Appendix D, Eq. (93), strict interior bound): for any $k > 0$, $n > 0$,
$\varepsilon > 0$, $m \ge 1$, and $(m + 1) k < n$,
$t_m = \frac{w_m}{u_m - v_m} < q_m$. -/
theorem dsRooThreshold_lt_dsRooQ {k n m : ℕ} (hk : 0 < k) (hn : 0 < n) {ε : ℝ} (hε : 0 < ε)
    (hm : 1 ≤ m) (hmk : (m + 1) * k < n) :
    dsRooThreshold k n ε m < dsRooQ k n ε m := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  have hmk_le : (m' + 1 + 1) * k ≤ n := le_of_lt hmk
  have hmk_m : (m' + 1) * k ≤ n :=
    le_trans (Nat.mul_le_mul_right k (Nat.le_succ (m' + 1))) hmk_le
  have hmk_lt : (m' + 1) * k < n := by
    have hsucc : (m' + 1) * k + k ≤ n := by simpa [Nat.succ_mul] using hmk_le
    omega
  have ht_le : dsRooThreshold k n ε m' ≤ dsRooQ k n ε m' :=
    dsRooThreshold_le_dsRooQ hk hn hε hmk_m
  have ht_lt : dsRooThreshold k n ε (m' + 1) < dsRooThreshold k n ε m' :=
    dsRooThreshold_strictAnti (m := m') hk hn hε hmk_m
  have hu_pos : 0 < dsRooU k n (m' + 1) := dsRooU_pos hk hn hmk
  have hv_pos : 0 < dsRooV k n ε (m' + 1) := dsRooV_pos hk hn ε hmk_lt
  have hratio : 0 < dsRooU k n (m' + 1) / dsRooV k n ε (m' + 1) := div_pos hu_pos hv_pos
  calc
    dsRooThreshold k n ε (m' + 1)
        = (dsRooU k n (m' + 1) / dsRooV k n ε (m' + 1)) * dsRooThreshold k n ε (m' + 1) -
            dsRooW n ε (m' + 1) / dsRooV k n ε (m' + 1) :=
          (dsRooThreshold_fixedPoint hk hn hε hmk_lt).symm
    _ < (dsRooU k n (m' + 1) / dsRooV k n ε (m' + 1)) * dsRooQ k n ε m' -
          dsRooW n ε (m' + 1) / dsRooV k n ε (m' + 1) := by
          exact sub_lt_sub_right
            (mul_lt_mul_of_pos_left (lt_of_lt_of_le ht_lt ht_le) hratio) _
    _ ≤ dsRooQ k n ε (m' + 1) := by
          rw [dsRooQ_succ]
          exact le_max_right _ _

/-- Every `dsRooQ k n ε m` is nonnegative when $\varepsilon > 0$. -/
lemma dsRooQ_nonneg (k n : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ m : ℕ, 0 ≤ dsRooQ k n ε m
  | 0 => by
      rw [dsRooQ_zero]
      have hexp : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp (le_of_lt hε))
      positivity
  | m + 1 => by
      rw [dsRooQ_succ]
      exact le_max_left 0 _

/-- Repaired Lemma 3 (Appendix D, Eq. (93), negative-threshold regime): whenever $m k \le n$ and
$1 < m (e^\varepsilon - 1)$, we have $t_m < 0 \le q_m$. -/
theorem dsRooThreshold_lt_dsRooQ_of_one_lt {k n m : ℕ} (hk : 0 < k) (hn : 0 < n) {ε : ℝ}
    (hε : 0 < ε) (hmk : m * k ≤ n) (hm_eps : 1 < (m : ℝ) * (Real.exp ε - 1)) :
    dsRooThreshold k n ε m < dsRooQ k n ε m := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hw_pos : 0 < dsRooW n ε m := by
    rw [dsRooW_def]
    have hid : -(n : ℝ)⁻¹ - (m : ℝ) / n + (m : ℝ) / n * Real.exp ε =
        ((m : ℝ) * (Real.exp ε - 1) - 1) / n := by
      field_simp
      ring
    rw [hid]
    exact div_pos (sub_pos.mpr hm_eps) hnpos
  have huv_neg : dsRooU k n m - dsRooV k n ε m < 0 := dsRooU_sub_dsRooV_neg hk hn hε hmk
  have ht_neg : dsRooThreshold k n ε m < 0 := by
    rw [dsRooThreshold_def]
    exact div_neg_of_pos_of_neg hw_pos huv_neg
  exact lt_of_lt_of_le ht_neg (dsRooQ_nonneg k n hε m)

/-- Base mixing probability `dsRooQ k n ε 0` is strictly positive for $k > 0$, $n > 0$,
$\varepsilon > 0$. -/
lemma dsRooQ_zero_pos {k n : ℕ} (hk : 0 < k) (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    0 < dsRooQ k n ε 0 := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hexp : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  rw [dsRooQ_zero]
  positivity

/-- Base mixing probability `dsRooQ k n ε 0` is at most $1$ for $k > 0$, $n > 0$,
$\varepsilon > 0$. -/
lemma dsRooQ_zero_le_one {k n : ℕ} (hk : 0 < k) (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    dsRooQ k n ε 0 ≤ 1 := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hexp : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  rw [dsRooQ_zero]
  exact inv_le_one_of_one_le₀ (by linarith [mul_pos (div_pos hnpos hkpos) hexp])

/-- Lemma 2 (Appendix D): for any $k > 0$, $n > 0$, $\varepsilon > 0$, and
$1 \le m$ with $m k \le n$, the adaptive mixing sequence $q_m$ is non-increasing:
$q_m \le q_{m-1}$. -/
theorem dsRooQ_antitone {k n m : ℕ} (hk : 0 < k) (hn : 0 < n) {ε : ℝ} (hε : 0 < ε)
    (hm : 1 ≤ m) (hmk : m * k ≤ n) :
    dsRooQ k n ε m ≤ dsRooQ k n ε (m - 1) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  change dsRooQ k n ε (m' + 1) ≤ dsRooQ k n ε m'
  rcases lt_or_eq_of_le hmk with hlt | heq
  · have hv_pos : 0 < dsRooV k n ε (m' + 1) := dsRooV_pos hk hn ε hlt
    have huv_neg : dsRooU k n (m' + 1) - dsRooV k n ε (m' + 1) < 0 :=
      dsRooU_sub_dsRooV_neg hk hn hε hmk
    have ht_le : dsRooThreshold k n ε m' ≤ dsRooQ k n ε m' :=
      dsRooThreshold_le_dsRooQ hk hn hε (le_of_lt hlt)
    have ht_lt : dsRooThreshold k n ε (m' + 1) < dsRooThreshold k n ε m' :=
      dsRooThreshold_strictAnti (m := m') hk hn hε (le_of_lt hlt)
    have ht_q : dsRooThreshold k n ε (m' + 1) < dsRooQ k n ε m' := lt_of_lt_of_le ht_lt ht_le
    rw [dsRooThreshold_def] at ht_q
    have hmul :
        dsRooQ k n ε m' * (dsRooU k n (m' + 1) - dsRooV k n ε (m' + 1)) <
          dsRooW n ε (m' + 1) :=
      (div_lt_iff_of_neg huv_neg).mp ht_q
    have hbranch :
        (dsRooU k n (m' + 1) / dsRooV k n ε (m' + 1)) * dsRooQ k n ε m' -
            dsRooW n ε (m' + 1) / dsRooV k n ε (m' + 1) ≤
          dsRooQ k n ε m' := by
      have hid :
          (dsRooU k n (m' + 1) / dsRooV k n ε (m' + 1)) * dsRooQ k n ε m' -
              dsRooW n ε (m' + 1) / dsRooV k n ε (m' + 1) =
            (dsRooU k n (m' + 1) * dsRooQ k n ε m' - dsRooW n ε (m' + 1)) /
              dsRooV k n ε (m' + 1) := by
        ring
      rw [hid, div_le_iff₀ hv_pos]
      linarith
    rw [dsRooQ_succ]
    exact max_le (dsRooQ_nonneg k n hε m') hbranch
  · rw [dsRooQ_succ, dsRooV_eq_zero hk hn ε heq]
    simp [dsRooQ_nonneg k n hε m']

private lemma dsRooQ_strictAnti_of_pos {k n m : ℕ} (hk : 0 < k) (hn : 0 < n) {ε : ℝ}
    (hε : 0 < ε) (hmk : (m + 1) * k ≤ n) (hq : 0 < dsRooQ k n ε m) :
    dsRooQ k n ε (m + 1) < dsRooQ k n ε m := by
  rcases lt_or_eq_of_le hmk with hlt | heq
  · have hv_pos : 0 < dsRooV k n ε (m + 1) := dsRooV_pos hk hn ε hlt
    have huv_neg : dsRooU k n (m + 1) - dsRooV k n ε (m + 1) < 0 :=
      dsRooU_sub_dsRooV_neg hk hn hε hmk
    have ht_le : dsRooThreshold k n ε m ≤ dsRooQ k n ε m :=
      dsRooThreshold_le_dsRooQ hk hn hε (le_of_lt hlt)
    have ht_lt : dsRooThreshold k n ε (m + 1) < dsRooThreshold k n ε m :=
      dsRooThreshold_strictAnti (m := m) hk hn hε (le_of_lt hlt)
    have ht_q : dsRooThreshold k n ε (m + 1) < dsRooQ k n ε m := lt_of_lt_of_le ht_lt ht_le
    rw [dsRooThreshold_def] at ht_q
    have hmul :
        dsRooQ k n ε m * (dsRooU k n (m + 1) - dsRooV k n ε (m + 1)) <
          dsRooW n ε (m + 1) :=
      (div_lt_iff_of_neg huv_neg).mp ht_q
    have hbranch :
        (dsRooU k n (m + 1) / dsRooV k n ε (m + 1)) * dsRooQ k n ε m -
            dsRooW n ε (m + 1) / dsRooV k n ε (m + 1) <
          dsRooQ k n ε m := by
      have hid :
          (dsRooU k n (m + 1) / dsRooV k n ε (m + 1)) * dsRooQ k n ε m -
              dsRooW n ε (m + 1) / dsRooV k n ε (m + 1) =
            (dsRooU k n (m + 1) * dsRooQ k n ε m - dsRooW n ε (m + 1)) /
              dsRooV k n ε (m + 1) := by
        ring
      rw [hid, div_lt_iff₀ hv_pos]
      linarith
    rw [dsRooQ_succ]
    exact max_lt hq hbranch
  · rw [dsRooQ_succ, dsRooV_eq_zero hk hn ε heq]
    simpa using hq

/-- Every $q_m$ with $m k \le n$ is bounded above by the base value $q_0$. -/
lemma dsRooQ_le_zero {k n : ℕ} (hk : 0 < k) (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    ∀ m : ℕ, m * k ≤ n → dsRooQ k n ε m ≤ dsRooQ k n ε 0
  | 0, _ => le_rfl
  | m + 1, hmk => by
      have hmk_m : m * k ≤ n := le_trans (Nat.mul_le_mul_right k (Nat.le_succ m)) hmk
      have hstep : dsRooQ k n ε (m + 1) ≤ dsRooQ k n ε m := by
        simpa using dsRooQ_antitone hk hn hε (by omega) hmk
      exact hstep.trans (dsRooQ_le_zero hk hn hε m hmk_m)

/-- Every $q_m$ with $m k \le n$ satisfies $q_m \le 1$. -/
lemma dsRooQ_le_one {k n m : ℕ} (hk : 0 < k) (hn : 0 < n) {ε : ℝ} (hε : 0 < ε)
    (hmk : m * k ≤ n) :
    dsRooQ k n ε m ≤ 1 :=
  (dsRooQ_le_zero hk hn hε m hmk).trans (dsRooQ_zero_le_one hk hn hε)

/-- Algorithm 2 (`dsRooKernel k n ε`) defines a valid discrete Markov kernel for all $k > 0$,
$n > 0$, and $\varepsilon > 0$. -/
theorem isDiscreteMarkovKernel_dsRooKernel {k n : ℕ} (hk : 0 < k) (hn : 0 < n) {ε : ℝ}
    (hε : 0 < ε) :
    IsDiscreteMarkovKernel (dsRooKernel k n ε) := by
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [dsRooKernel_apply]
    have hmk : minEmpCount x * k ≤ n := by
      rw [mul_comm]
      exact minEmpCount_mul_le hk x
    have hq0 : 0 ≤ dsRooQ k n ε (minEmpCount x) := dsRooQ_nonneg k n hε (minEmpCount x)
    have hq1 : 0 ≤ 1 - dsRooQ k n ε (minEmpCount x) :=
      sub_nonneg.mpr (dsRooQ_le_one hk hn hε hmk)
    exact add_nonneg (mul_nonneg hq0 (uniformDist_nonneg k y))
      (mul_nonneg hq1 (empDist_nonneg x y))
  · simp only [dsRooKernel_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_uniformDist_eq_one hk, sum_empDist_eq_one hn, mul_one]
    ring

private lemma dsRooV_mul_zero_add_dsRooW {k n : ℕ} (hk : 0 < k) (hn : 0 < n) {ε : ℝ}
    (hε : 0 < ε) :
    dsRooV k n ε 0 * dsRooQ k n ε 0 + dsRooW n ε 0 = dsRooU k n 0 * dsRooQ k n ε 0 := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hexp : Real.exp ε - 1 ≠ 0 := ne_of_gt hexp_pos
  have hden : 1 + (n : ℝ) / k * (Real.exp ε - 1) ≠ 0 := by positivity
  have hden2 : Real.exp ε * (n : ℝ) - n + k ≠ 0 := by nlinarith
  rw [dsRooU_def, dsRooV_def, dsRooW_def, dsRooQ_zero]
  field_simp
  ring

private lemma dsRooU_mul_pred_le {k n m : ℕ} (hk : 0 < k) (hn : 0 < n) (ε : ℝ)
    (hmk : (m + 1) * k < n) :
    dsRooU k n (m + 1) * dsRooQ k n ε m ≤
      dsRooV k n ε (m + 1) * dsRooQ k n ε (m + 1) + dsRooW n ε (m + 1) := by
  have hv_pos : 0 < dsRooV k n ε (m + 1) := dsRooV_pos hk hn ε hmk
  have hq :
      (dsRooU k n (m + 1) / dsRooV k n ε (m + 1)) * dsRooQ k n ε m -
          dsRooW n ε (m + 1) / dsRooV k n ε (m + 1) ≤
        dsRooQ k n ε (m + 1) := by
    rw [dsRooQ_succ]
    exact le_max_right _ _
  have hid :
      (dsRooU k n (m + 1) / dsRooV k n ε (m + 1)) * dsRooQ k n ε m -
          dsRooW n ε (m + 1) / dsRooV k n ε (m + 1) =
        (dsRooU k n (m + 1) * dsRooQ k n ε m - dsRooW n ε (m + 1)) /
          dsRooV k n ε (m + 1) := by
    ring
  rw [hid, div_le_iff₀ hv_pos] at hq
  linarith

/-- Repaired Lemma 4 (Appendix D, Eq. (111), non-strict bound): for any $k > 0$, $n > 0$,
$\varepsilon > 0$, and $m \in \mathbb{N}$ with $(m + 1) k \le n$,
$u_m q_{m+1} \le v_m q_m + w_m$. -/
theorem dsRooU_mul_dsRooQ_succ_le {k n m : ℕ} (hk : 0 < k) (hn : 0 < n) {ε : ℝ} (hε : 0 < ε)
    (hmk : (m + 1) * k ≤ n) :
    dsRooU k n m * dsRooQ k n ε (m + 1) ≤
      dsRooV k n ε m * dsRooQ k n ε m + dsRooW n ε m := by
  have hu : 0 ≤ dsRooU k n m := dsRooU_nonneg hk hn hmk
  cases m with
  | zero =>
      rw [dsRooV_mul_zero_add_dsRooW hk hn hε]
      have hq : dsRooQ k n ε 1 ≤ dsRooQ k n ε 0 := by
        simpa using dsRooQ_antitone hk hn hε (by omega) hmk
      exact mul_le_mul_of_nonneg_left hq hu
  | succ m' =>
      have hmk_lt : (m' + 1) * k < n := by
        have hsucc : (m' + 1) * k + k ≤ n := by simpa [Nat.succ_mul] using hmk
        omega
      have hpred :
          dsRooU k n (m' + 1) * dsRooQ k n ε m' ≤
            dsRooV k n ε (m' + 1) * dsRooQ k n ε (m' + 1) + dsRooW n ε (m' + 1) :=
        dsRooU_mul_pred_le hk hn ε hmk_lt
      have hq1 : dsRooQ k n ε (m' + 2) ≤ dsRooQ k n ε (m' + 1) := by
        simpa using dsRooQ_antitone hk hn hε (by omega) hmk
      have hq2 : dsRooQ k n ε (m' + 1) ≤ dsRooQ k n ε m' := by
        simpa using dsRooQ_antitone hk hn hε (by omega) (le_of_lt hmk_lt)
      have hmul : dsRooU k n (m' + 1) * dsRooQ k n ε (m' + 2) ≤
          dsRooU k n (m' + 1) * dsRooQ k n ε m' :=
        mul_le_mul_of_nonneg_left (hq1.trans hq2) hu
      linarith

/-- Repaired Lemma 4 (Appendix D, Eq. (111), strict interior bound): for any $k > 0$, $n > 0$,
$\varepsilon > 0$, and $m \in \mathbb{N}$ with $(m + 1) k < n$,
$u_m q_{m+1} < v_m q_m + w_m$. -/
theorem dsRooU_mul_dsRooQ_succ_lt {k n m : ℕ} (hk : 0 < k) (hn : 0 < n) {ε : ℝ} (hε : 0 < ε)
    (hmk : (m + 1) * k < n) :
    dsRooU k n m * dsRooQ k n ε (m + 1) <
      dsRooV k n ε m * dsRooQ k n ε m + dsRooW n ε m := by
  have hu_pos : 0 < dsRooU k n m := dsRooU_pos hk hn hmk
  cases m with
  | zero =>
      rw [dsRooV_mul_zero_add_dsRooW hk hn hε]
      have hq : dsRooQ k n ε 1 < dsRooQ k n ε 0 :=
        dsRooQ_strictAnti_of_pos hk hn hε (le_of_lt hmk) (dsRooQ_zero_pos hk hn hε)
      exact mul_lt_mul_of_pos_left hq hu_pos
  | succ m' =>
      have hmk_lt : (m' + 1) * k < n := by
        have hsucc : (m' + 1) * k + k ≤ n := by simpa [Nat.succ_mul] using le_of_lt hmk
        omega
      have hpred :
          dsRooU k n (m' + 1) * dsRooQ k n ε m' ≤
            dsRooV k n ε (m' + 1) * dsRooQ k n ε (m' + 1) + dsRooW n ε (m' + 1) :=
        dsRooU_mul_pred_le hk hn ε hmk_lt
      by_cases hqm : 0 < dsRooQ k n ε m'
      · have hq1 : dsRooQ k n ε (m' + 2) ≤ dsRooQ k n ε (m' + 1) := by
          simpa using dsRooQ_antitone hk hn hε (by omega) (le_of_lt hmk)
        have hq2 : dsRooQ k n ε (m' + 1) < dsRooQ k n ε m' :=
          dsRooQ_strictAnti_of_pos hk hn hε (le_of_lt hmk_lt) hqm
        have hmul : dsRooU k n (m' + 1) * dsRooQ k n ε (m' + 2) <
            dsRooU k n (m' + 1) * dsRooQ k n ε m' :=
          mul_lt_mul_of_pos_left (lt_of_le_of_lt hq1 hq2) hu_pos
        linarith
      · have hqm0 : dsRooQ k n ε m' = 0 :=
          le_antisymm (not_lt.mp hqm) (dsRooQ_nonneg k n hε m')
        have hqm1 : dsRooQ k n ε (m' + 1) = 0 := by
          have hle : dsRooQ k n ε (m' + 1) ≤ dsRooQ k n ε m' := by
            simpa using dsRooQ_antitone hk hn hε (by omega) (le_of_lt hmk_lt)
          linarith [dsRooQ_nonneg k n hε (m' + 1)]
        have hqm2 : dsRooQ k n ε (m' + 2) = 0 := by
          have hle : dsRooQ k n ε (m' + 2) ≤ dsRooQ k n ε (m' + 1) := by
            simpa using dsRooQ_antitone hk hn hε (by omega) (le_of_lt hmk)
          linarith [dsRooQ_nonneg k n hε (m' + 2)]
        have hm'k_le : m' * k ≤ n :=
          le_trans (Nat.mul_le_mul_right k (Nat.le_succ m')) (le_of_lt hmk_lt)
        have ht_le : dsRooThreshold k n ε m' ≤ dsRooQ k n ε m' :=
          dsRooThreshold_le_dsRooQ hk hn hε (le_of_lt hmk_lt)
        rw [hqm0, dsRooThreshold_def] at ht_le
        have huv_neg : dsRooU k n m' - dsRooV k n ε m' < 0 :=
          dsRooU_sub_dsRooV_neg hk hn hε hm'k_le
        have hw_nonneg : 0 ≤ dsRooW n ε m' := by
          by_contra hw_neg
          push Not at hw_neg
          have hpos : 0 < dsRooW n ε m' / (dsRooU k n m' - dsRooV k n ε m') :=
            div_pos_of_neg_of_neg hw_neg huv_neg
          linarith
        have hw_succ_pos : 0 < dsRooW n ε (m' + 1) := by
          have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
          have hexp : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
          have hdiff : dsRooW n ε (m' + 1) - dsRooW n ε m' = (Real.exp ε - 1) / n := by
            rw [dsRooW_def, dsRooW_def]
            push_cast
            ring
          linarith [div_pos hexp hnpos]
        rw [hqm1, hqm2, mul_zero, mul_zero, zero_add]
        exact hw_succ_pos

end RecursionProperties

section Theorem2

private lemma dsRoo_step_identity (k n : ℕ) (ε : ℝ) (m m' c c' : ℕ) :
    Real.exp ε * (dsRooQ k n ε m * (k : ℝ)⁻¹ + (1 - dsRooQ k n ε m) * ((c : ℝ) / n)) -
        (dsRooQ k n ε m' * (k : ℝ)⁻¹ + (1 - dsRooQ k n ε m') * ((c' : ℝ) / n)) =
      (dsRooV k n ε m * dsRooQ k n ε m + dsRooW n ε m - dsRooU k n m * dsRooQ k n ε m') +
        (Real.exp ε * (1 - dsRooQ k n ε m) - (1 - dsRooQ k n ε m')) *
          ((c : ℝ) / n - (m : ℝ) / n) +
        (1 - dsRooQ k n ε m') * (((c : ℝ) + 1 - (c' : ℝ)) / n) := by
  rw [dsRooU_def, dsRooV_def, dsRooW_def]
  ring

private lemma dsRoo_same_stratum_identity (k n : ℕ) (ε : ℝ) (m c c' : ℕ) :
    Real.exp ε * (dsRooQ k n ε m * (k : ℝ)⁻¹ + (1 - dsRooQ k n ε m) * ((c : ℝ) / n)) -
        (dsRooQ k n ε m * (k : ℝ)⁻¹ + (1 - dsRooQ k n ε m) * ((c' : ℝ) / n)) =
      ((dsRooV k n ε m - dsRooU k n m) * dsRooQ k n ε m + dsRooW n ε m) +
        (Real.exp ε - 1) * (1 - dsRooQ k n ε m) * ((c : ℝ) / n - (m : ℝ) / n) +
        (1 - dsRooQ k n ε m) * (((c : ℝ) + 1 - (c' : ℝ)) / n) := by
  rw [dsRooU_def, dsRooV_def, dsRooW_def]
  ring

/-- Repaired Theorem 2 (Section 4 & Appendix C): Algorithm 2 (`dsRooKernel k n ε`) satisfies
$\varepsilon$-differential privacy whenever $k > 0$, $n > 0$, $\varepsilon > 0$, the step-decay
condition $1 - q_{m+1} \le e^\varepsilon (1 - q_m)$ holds for every $m$ with $(m + 1) k < n$,
and the top-boundary condition $t_{\lfloor n/k \rfloor} \le q_{\lfloor n/k \rfloor}$ holds whenever
$k \nmid n$ and $\lfloor n/k \rfloor \ge 1$. -/
theorem dsRooKernel_isEpsilonDP_of_conditions {k n : ℕ} (hk : 0 < k) (hn : 0 < n) {ε : ℝ}
    (hε : 0 < ε)
    (hdecay : ∀ m : ℕ, (m + 1) * k < n →
      1 - dsRooQ k n ε (m + 1) ≤ Real.exp ε * (1 - dsRooQ k n ε m))
    (htop : ¬ k ∣ n → 1 ≤ n / k →
      dsRooThreshold k n ε (n / k) ≤ dsRooQ k n ε (n / k)) :
    IsEpsilonDP (dsRooKernel k n ε) ε := by
  rw [isEpsilonDP_iff_pointwise]
  intro x x' hadj y
  rw [dsRooKernel_of_pos hk, dsRooKernel_of_pos hk, empDist_of_pos hn, empDist_of_pos hn,
    div_eq_mul_inv _ (k : ℝ), div_eq_mul_inv _ (k : ℝ)]
  set m := minEmpCount x'
  set m' := minEmpCount x
  set c := empCount x' y
  set c' := empCount x y
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hmk : m * k ≤ n := by rw [mul_comm]; exact minEmpCount_mul_le hk x'
  have hm'k : m' * k ≤ n := by rw [mul_comm]; exact minEmpCount_mul_le hk x
  have hmc_nat : m ≤ c := minEmpCount_le hk x' y
  have hmc : (m : ℝ) / n ≤ (c : ℝ) / n :=
    div_le_div_of_nonneg_right (by exact_mod_cast hmc_nat) (le_of_lt hnpos)
  have hcc'_nat : c' ≤ c + 1 := empCount_le_add_one_of_adjacentDatasets hadj y
  have hcc' : (c' : ℝ) ≤ (c : ℝ) + 1 := by exact_mod_cast hcc'_nat
  have hqm1 : 0 ≤ 1 - dsRooQ k n ε m := sub_nonneg.mpr (dsRooQ_le_one hk hn hε hmk)
  have hqm'1 : 0 ≤ 1 - dsRooQ k n ε m' := sub_nonneg.mpr (dsRooQ_le_one hk hn hε hm'k)
  have hm_adj1 : m' ≤ m + 1 := minEmpCount_le_add_one_of_adjacentDatasets hk hadj
  have hm_adj2 : m ≤ m' + 1 := minEmpCount_le_add_one_of_adjacentDatasets hk hadj.symm
  have hm_cases : m' = m ∨ m' = m + 1 ∨ m = m' + 1 := by omega
  rcases hm_cases with hm_eq | hm_eq | hm_eq
  · rw [hm_eq]
    rcases lt_or_eq_of_le hmk with hlt | heq
    · have ht_le : dsRooThreshold k n ε m ≤ dsRooQ k n ε m := by
        by_cases hsucc : (m + 1) * k ≤ n
        · exact dsRooThreshold_le_dsRooQ hk hn hε hsucc
        · push Not at hsucc
          rcases Nat.eq_zero_or_pos m with hm0 | hmpos
          · rw [hm0, dsRooThreshold_zero hk hn ε]
          · have hndiv : ¬ k ∣ n := by
              rintro ⟨q, rfl⟩
              have hq1 : m < q := by nlinarith
              have hq2 : q < m + 1 := by nlinarith
              omega
            have hdiv_eq : n / k = m := by
              have hmod : n % k < k := Nat.mod_lt n hk
              have hdm : k * (n / k) + n % k = n := Nat.div_add_mod n k
              have hlt' : k * m < n := by rw [mul_comm]; exact hlt
              have hsucc' : n < k * (m + 1) := by rw [mul_comm]; exact hsucc
              have hlt1 : k * m < k * (n / k + 1) := by rw [mul_add, mul_one]; omega
              have hlt2 : k * (n / k) < k * (m + 1) := by omega
              have h3 : m < n / k + 1 := (Nat.mul_lt_mul_left hk).mp hlt1
              have h4 : n / k < m + 1 := (Nat.mul_lt_mul_left hk).mp hlt2
              omega
            rw [← hdiv_eq]
            exact htop hndiv (by omega)
      have huv_neg : dsRooU k n m - dsRooV k n ε m < 0 := dsRooU_sub_dsRooV_neg hk hn hε hmk
      rw [dsRooThreshold_def] at ht_le
      have hmul : dsRooQ k n ε m * (dsRooU k n m - dsRooV k n ε m) ≤ dsRooW n ε m :=
        (div_le_iff_of_neg huv_neg).mp ht_le
      have hterm1 : 0 ≤ (dsRooV k n ε m - dsRooU k n m) * dsRooQ k n ε m + dsRooW n ε m := by
        linarith
      have hterm2 :
          0 ≤ (Real.exp ε - 1) * (1 - dsRooQ k n ε m) * ((c : ℝ) / n - (m : ℝ) / n) :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (le_of_lt hε))) hqm1)
          (sub_nonneg.mpr hmc)
      have hterm3 : 0 ≤ (1 - dsRooQ k n ε m) * (((c : ℝ) + 1 - (c' : ℝ)) / n) :=
        mul_nonneg hqm1 (div_nonneg (by linarith) (le_of_lt hnpos))
      linarith [dsRoo_same_stratum_identity k n ε m c c']
    · have hkm_eq : k * minEmpCount x' = n := by rw [mul_comm]; exact heq
      have hkm'_eq : k * minEmpCount x = n := by
        change k * m' = n
        rw [hm_eq, mul_comm]
        exact heq
      have hc_eq : (c : ℝ) / n = (k : ℝ)⁻¹ := by
        simpa [empDist_of_pos hn, c] using empDist_eq_inv_of_minEmpCount_mul_eq hk hn hkm_eq y
      have hc'_eq : (c' : ℝ) / n = (k : ℝ)⁻¹ := by
        simpa [empDist_of_pos hn, c'] using empDist_eq_inv_of_minEmpCount_mul_eq hk hn hkm'_eq y
      rw [hc_eq, hc'_eq]
      have hid1 : dsRooQ k n ε m * (k : ℝ)⁻¹ + (1 - dsRooQ k n ε m) * (k : ℝ)⁻¹ = (k : ℝ)⁻¹ := by
        ring
      rw [hid1]
      exact le_mul_of_one_le_left (inv_nonneg.mpr (le_of_lt hkpos))
        (Real.one_le_exp (le_of_lt hε))
  · rw [hm_eq] at hm'k hqm'1 ⊢
    have hterm1 :
        0 ≤ dsRooV k n ε m * dsRooQ k n ε m + dsRooW n ε m -
          dsRooU k n m * dsRooQ k n ε (m + 1) :=
      sub_nonneg.mpr (dsRooU_mul_dsRooQ_succ_le hk hn hε hm'k)
    have hterm3 : 0 ≤ (1 - dsRooQ k n ε (m + 1)) * (((c : ℝ) + 1 - (c' : ℝ)) / n) :=
      mul_nonneg hqm'1 (div_nonneg (by linarith) (le_of_lt hnpos))
    rcases lt_or_eq_of_le hm'k with hlt | heq
    · have hterm2 :
          0 ≤ (Real.exp ε * (1 - dsRooQ k n ε m) - (1 - dsRooQ k n ε (m + 1))) *
            ((c : ℝ) / n - (m : ℝ) / n) :=
        mul_nonneg (sub_nonneg.mpr (hdecay m hlt)) (sub_nonneg.mpr hmc)
      linarith [dsRoo_step_identity k n ε m (m + 1) c c']
    · have hkm'_eq : k * minEmpCount x = n := by
        change k * m' = n
        rw [hm_eq, mul_comm]
        exact heq
      have hc'_eq : (c' : ℝ) / n = (k : ℝ)⁻¹ := by
        simpa [empDist_of_pos hn, c'] using empDist_eq_inv_of_minEmpCount_mul_eq hk hn hkm'_eq y
      rw [hc'_eq]
      have hlhs : dsRooQ k n ε (m + 1) * (k : ℝ)⁻¹ +
          (1 - dsRooQ k n ε (m + 1)) * (k : ℝ)⁻¹ = (k : ℝ)⁻¹ := by ring
      have hu_zero : dsRooU k n m = 0 := by
        rw [dsRooU_def]
        have heqR : ((m + 1 : ℕ) : ℝ) * k = n := by exact_mod_cast heq
        push_cast at heqR
        rw [← heqR]
        field_simp
        ring
      have hvw_nonneg : 0 ≤ dsRooV k n ε m * dsRooQ k n ε m + dsRooW n ε m := by
        simpa [hu_zero] using hterm1
      have hmin_le :
          Real.exp ε * (dsRooQ k n ε m * (k : ℝ)⁻¹ + (1 - dsRooQ k n ε m) * ((m : ℝ) / n)) ≤
            Real.exp ε * (dsRooQ k n ε m * (k : ℝ)⁻¹ + (1 - dsRooQ k n ε m) * ((c : ℝ) / n)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add_right (mul_le_mul_of_nonneg_left hmc hqm1) _)
          (le_of_lt (Real.exp_pos ε))
      have htop_eq :
          Real.exp ε * (dsRooQ k n ε m * (k : ℝ)⁻¹ + (1 - dsRooQ k n ε m) * ((m : ℝ) / n)) -
              (k : ℝ)⁻¹ =
            dsRooV k n ε m * dsRooQ k n ε m + dsRooW n ε m := by
        rw [dsRooV_def, dsRooW_def]
        have heqR : ((m + 1 : ℕ) : ℝ) * k = n := by exact_mod_cast heq
        push_cast at heqR
        rw [← heqR]
        field_simp
        ring
      linarith
  · rw [hm_eq] at hmk hqm1 hmc ⊢
    have hq_anti : dsRooQ k n ε (m' + 1) ≤ dsRooQ k n ε m' := by
      simpa using dsRooQ_antitone hk hn hε (by omega) hmk
    have hdecay_up : 1 - dsRooQ k n ε m' ≤ Real.exp ε * (1 - dsRooQ k n ε (m' + 1)) := by
      have hsub : 1 - dsRooQ k n ε m' ≤ 1 - dsRooQ k n ε (m' + 1) := by linarith
      have hexp1 : 1 - dsRooQ k n ε (m' + 1) ≤ Real.exp ε * (1 - dsRooQ k n ε (m' + 1)) :=
        le_mul_of_one_le_left hqm1 (Real.one_le_exp (le_of_lt hε))
      exact hsub.trans hexp1
    have hterm2 :
        0 ≤ (Real.exp ε * (1 - dsRooQ k n ε (m' + 1)) - (1 - dsRooQ k n ε m')) *
          ((c : ℝ) / n - ((m' + 1 : ℕ) : ℝ) / n) :=
      mul_nonneg (sub_nonneg.mpr hdecay_up) (sub_nonneg.mpr hmc)
    have hterm3 : 0 ≤ (1 - dsRooQ k n ε m') * (((c : ℝ) + 1 - (c' : ℝ)) / n) :=
      mul_nonneg hqm'1 (div_nonneg (by linarith) (le_of_lt hnpos))
    rcases lt_or_eq_of_le hmk with hlt | heq
    · have hterm1 :
          0 ≤ dsRooV k n ε (m' + 1) * dsRooQ k n ε (m' + 1) + dsRooW n ε (m' + 1) -
            dsRooU k n (m' + 1) * dsRooQ k n ε m' :=
        sub_nonneg.mpr (dsRooU_mul_pred_le hk hn ε hlt)
      linarith [dsRoo_step_identity k n ε (m' + 1) m' c c']
    · have hkm_eq : k * minEmpCount x' = n := by
        change k * m = n
        rw [hm_eq, mul_comm]
        exact heq
      have hc_eq : (c : ℝ) / n = (k : ℝ)⁻¹ := by
        simpa [empDist_of_pos hn, c] using empDist_eq_inv_of_minEmpCount_mul_eq hk hn hkm_eq y
      rw [hc_eq]
      have hrhs : dsRooQ k n ε (m' + 1) * (k : ℝ)⁻¹ +
          (1 - dsRooQ k n ε (m' + 1)) * (k : ℝ)⁻¹ = (k : ℝ)⁻¹ := by ring
      have hu_zero : dsRooU k n m' = 0 := by
        rw [dsRooU_def]
        have heqR : ((m' + 1 : ℕ) : ℝ) * k = n := by exact_mod_cast heq
        push_cast at heqR
        rw [← heqR]
        field_simp
        ring
      have hvw_nonneg : 0 ≤ dsRooV k n ε m' * dsRooQ k n ε m' + dsRooW n ε m' := by
        have hle := dsRooU_mul_dsRooQ_succ_le hk hn hε hmk
        simpa [hu_zero] using hle
      have hvw_simp :
          Real.exp ε * (1 - dsRooQ k n ε m') ≤ ((m' + 1 : ℕ) : ℝ) * (Real.exp ε - 1) := by
        rw [dsRooV_def, dsRooW_def] at hvw_nonneg
        have heqR : ((m' + 1 : ℕ) : ℝ) * k = n := by exact_mod_cast heq
        push_cast at heqR
        have hid :
            Real.exp ε * ((k : ℝ)⁻¹ - (m' : ℝ) / n) * dsRooQ k n ε m' +
                (-(n : ℝ)⁻¹ - (m' : ℝ) / n + (m' : ℝ) / n * Real.exp ε) =
              (((m' + 1 : ℕ) : ℝ) * (Real.exp ε - 1) -
                Real.exp ε * (1 - dsRooQ k n ε m')) / n := by
          rw [← heqR]
          field_simp
          push_cast
          ring
        rw [hid, div_nonneg_iff] at hvw_nonneg
        rcases hvw_nonneg with ⟨hnum, _⟩ | ⟨_, hneg⟩
        · linarith
        · linarith
      have h1qm'_le : 1 - dsRooQ k n ε m' ≤ ((m' + 1 : ℕ) : ℝ) * (Real.exp ε - 1) := by
        have hle : 1 - dsRooQ k n ε m' ≤ Real.exp ε * (1 - dsRooQ k n ε m') :=
          le_mul_of_one_le_left hqm'1 (Real.one_le_exp (le_of_lt hε))
        exact hle.trans hvw_simp
      have hc'_le_inv : (c' : ℝ) / n ≤ (k : ℝ)⁻¹ + (n : ℝ)⁻¹ := by
        have hc'_le : (c' : ℝ) ≤ (m' + 1 : ℕ) + 1 := by
          have hc_nat : c = m' + 1 := by
            have h1 : empCount x' y = minEmpCount x' :=
              empCount_eq_of_minEmpCount_mul_eq hk hkm_eq y
            change c = m at h1
            rw [← hm_eq]
            exact h1
          have h1 : (c' : ℝ) ≤ (c : ℝ) + 1 := hcc'
          have h2 : (c : ℝ) = ((m' + 1 : ℕ) : ℝ) := by exact_mod_cast hc_nat
          linarith
        have heqR : ((m' + 1 : ℕ) : ℝ) * k = n := by exact_mod_cast heq
        rw [div_le_iff₀ hnpos]
        calc
          (c' : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) + 1 := hc'_le
          _ = ((k : ℝ)⁻¹ + (n : ℝ)⁻¹) * n := by
                field_simp
                linarith
      calc
        dsRooQ k n ε m' * (k : ℝ)⁻¹ + (1 - dsRooQ k n ε m') * ((c' : ℝ) / n)
            ≤ dsRooQ k n ε m' * (k : ℝ)⁻¹ +
                (1 - dsRooQ k n ε m') * ((k : ℝ)⁻¹ + (n : ℝ)⁻¹) :=
              (add_le_add_iff_left _).mpr (mul_le_mul_of_nonneg_left hc'_le_inv hqm'1)
        _ = (k : ℝ)⁻¹ + (1 - dsRooQ k n ε m') / n := by ring
        _ ≤ (k : ℝ)⁻¹ + (((m' + 1 : ℕ) : ℝ) * (Real.exp ε - 1)) / n :=
              (add_le_add_iff_left _).mpr (div_le_div_of_nonneg_right h1qm'_le (le_of_lt hnpos))
        _ = Real.exp ε * (k : ℝ)⁻¹ := by
              have heqR : ((m' + 1 : ℕ) : ℝ) * k = n := by exact_mod_cast heq
              push_cast at heqR
              rw [← heqR]
              field_simp
              push_cast
              ring
        _ = Real.exp ε * (dsRooQ k n ε (m' + 1) * (k : ℝ)⁻¹ +
              (1 - dsRooQ k n ε (m' + 1)) * (k : ℝ)⁻¹) := by
              rw [hrhs]

/-- Measure-theoretic differential privacy corollary for Algorithm 2 (`dsRooKernel`). -/
theorem dsRooKernel_isDifferentiallyPrivate_of_conditions {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε)
    (hdecay : ∀ m : ℕ, (m + 1) * k < n →
      1 - dsRooQ k n ε (m + 1) ≤ Real.exp ε * (1 - dsRooQ k n ε m))
    (htop : ¬ k ∣ n → 1 ≤ n / k →
      dsRooThreshold k n ε (n / k) ≤ dsRooQ k n ε (n / k)) :
    IsDifferentiallyPrivate (isDiscreteMarkovKernel_dsRooKernel hk hn hε).toMeasure ε 0 :=
  (dsRooKernel_isEpsilonDP_of_conditions hk hn hε hdecay htop).isDifferentiallyPrivate_toMeasure
    (isDiscreteMarkovKernel_dsRooKernel hk hn hε)

/-- Repaired Lemma 3 (Appendix D, Eq. (93), nonpositive-threshold regime): whenever $m k \le n$
and $1 \le m (e^\varepsilon - 1)$, we have $t_m \le 0 \le q_m$. -/
theorem dsRooThreshold_le_dsRooQ_of_one_le {k n m : ℕ} (hk : 0 < k) (hn : 0 < n) {ε : ℝ}
    (hε : 0 < ε) (hmk : m * k ≤ n) (hm_eps : 1 ≤ (m : ℝ) * (Real.exp ε - 1)) :
    dsRooThreshold k n ε m ≤ dsRooQ k n ε m := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hw_nonneg : 0 ≤ dsRooW n ε m := by
    rw [dsRooW_def]
    have hid : -(n : ℝ)⁻¹ - (m : ℝ) / n + (m : ℝ) / n * Real.exp ε =
        ((m : ℝ) * (Real.exp ε - 1) - 1) / n := by
      field_simp
      ring
    rw [hid]
    exact div_nonneg (sub_nonneg.mpr hm_eps) (le_of_lt hnpos)
  have huv_neg : dsRooU k n m - dsRooV k n ε m < 0 := dsRooU_sub_dsRooV_neg hk hn hε hmk
  have ht_nonpos : dsRooThreshold k n ε m ≤ 0 := by
    rw [dsRooThreshold_def, div_nonpos_iff]
    exact Or.inl ⟨hw_nonneg, le_of_lt huv_neg⟩
  exact ht_nonpos.trans (dsRooQ_nonneg k n hε m)

/-- Unconditional privacy regime for $\varepsilon \ge \log 2$ ($e^\varepsilon \ge 2$):
for all $k > 0$, $n > 0$, and $\varepsilon \ge \log 2$, Algorithm 2 (`dsRooKernel k n ε`) is
$\varepsilon$-differentially private without any auxiliary parameter conditions. -/
theorem dsRooKernel_isEpsilonDP_of_exp_ge_two {k n : ℕ} (hk : 0 < k) (hn : 0 < n) {ε : ℝ}
    (hε : Real.log 2 ≤ ε) :
    IsEpsilonDP (dsRooKernel k n ε) ε := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hεpos : 0 < ε := lt_of_lt_of_le hlog2 hε
  have hexp2 : (2 : ℝ) ≤ Real.exp ε := by
    calc
      (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp ε := Real.exp_le_exp.mpr hε
  have hexp1 : (1 : ℝ) ≤ Real.exp ε - 1 := by linarith
  refine dsRooKernel_isEpsilonDP_of_conditions hk hn hεpos (fun m hmk ↦ ?_) (fun _ hdiv ↦ ?_)
  · have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hkn_lt : (1 : ℝ) < (n : ℝ) / k := by
      rw [one_lt_div hkpos]
      have hlt : k < n := by nlinarith
      exact_mod_cast hlt
    have hq0_lt : dsRooQ k n ε 0 < 1 / 2 := by
      rw [dsRooQ_zero]
      have hprod : 1 < (n : ℝ) / k * (Real.exp ε - 1) := by nlinarith
      rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
      linarith
    have hmk_m : m * k ≤ n := le_trans (Nat.mul_le_mul_right k (Nat.le_succ m)) (le_of_lt hmk)
    have hqm_lt : dsRooQ k n ε m < 1 / 2 :=
      lt_of_le_of_lt (dsRooQ_le_zero hk hn hεpos m hmk_m) hq0_lt
    have hqm1_nonneg : 0 ≤ dsRooQ k n ε (m + 1) := dsRooQ_nonneg k n hεpos (m + 1)
    nlinarith
  · have hdiv_mul : (n / k) * k ≤ n := Nat.div_mul_le_self n k
    have hdivR : (1 : ℝ) ≤ ((n / k : ℕ) : ℝ) := by exact_mod_cast hdiv
    have hm_eps : 1 ≤ ((n / k : ℕ) : ℝ) * (Real.exp ε - 1) := by nlinarith
    exact dsRooThreshold_le_dsRooQ_of_one_le hk hn hεpos hdiv_mul hm_eps

/-- Unconditional small-sample privacy regime ($n \le k$): for all $k > 0$, $0 < n \le k$, and
$\varepsilon > 0$, Algorithm 2 (`dsRooKernel k n ε`) is $\varepsilon$-differentially private. -/
theorem dsRooKernel_isEpsilonDP_of_le {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hnk : n ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    IsEpsilonDP (dsRooKernel k n ε) ε := by
  refine dsRooKernel_isEpsilonDP_of_conditions hk hn hε (fun m hmk ↦ ?_) (fun hndiv hdiv ↦ ?_)
  · have : k ≤ (m + 1) * k := Nat.le_mul_of_pos_left k (Nat.succ_pos m)
    omega
  · have hk_le_n : k ≤ n := by
      calc
        k = k * 1 := (mul_one k).symm
        _ ≤ k * (n / k) := Nat.mul_le_mul_left k hdiv
        _ ≤ n := Nat.mul_div_le n k
    have hkn_eq : k = n := le_antisymm hk_le_n hnk
    exact False.elim (hndiv ⟨1, by omega⟩)

end Theorem2

section Section41UtilityAndBenchmark

/-- Output marginal formula for Algorithm 2 (`DS-ROO`): under
$X^n \stackrel{\mathrm{i.i.d.}}{\sim} P$, for any $k > 0$ and $n > 0$,
$Q_{\mathrm{DS\text{-}ROO}}(y) = P(y) +
\sum_{x^n} q_{m(x^n)} \left(\frac{1}{k} - \hat{P}_{x^n}(y)\right) \prod_{i=1}^n P(x_i)$. -/
theorem outputMarginal_dsRooKernel {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (ε : ℝ)
    {P : Fin k → ℝ} (hP : IsProbDist P) (y : Fin k) :
    outputMarginal (dsRooKernel k n ε) P y =
      (∑ x : Fin n → Fin k, dsRooQ k n ε (minEmpCount x) *
        ((k : ℝ)⁻¹ - empDist x y) * ∏ i : Fin n, P (x i)) + P y := by
  calc
    outputMarginal (dsRooKernel k n ε) P y
        = ∑ x : Fin n → Fin k,
            (dsRooQ k n ε (minEmpCount x) * ((k : ℝ)⁻¹ - empDist x y) * ∏ i : Fin n, P (x i) +
              empDist x y * ∏ i : Fin n, P (x i)) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [dsRooKernel_apply, uniformDist_of_pos hk]
          ring
    _ = (∑ x : Fin n → Fin k, dsRooQ k n ε (minEmpCount x) *
          ((k : ℝ)⁻¹ - empDist x y) * ∏ i : Fin n, P (x i)) +
        (∑ x : Fin n → Fin k, empDist x y * ∏ i : Fin n, P (x i)) :=
        Finset.sum_add_distrib
    _ = (∑ x : Fin n → Fin k, dsRooQ k n ε (minEmpCount x) *
          ((k : ℝ)⁻¹ - empDist x y) * ∏ i : Fin n, P (x i)) + P y := by
        rw [sum_empDist_mul_prod_eq hn hP y]

/-- Expected-obscuration total variation bound for `DS-ROO` (Section 4.1):
$d_{\mathrm{TV}}(Q_{\mathrm{DS\text{-}ROO}}, P) \le
\mathbb{E}[q_{m(X^n)}] \left(1 - \frac{1}{k}\right)$. -/
theorem finTvDist_outputMarginal_dsRooKernel_le {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) {P : Fin k → ℝ} (hP : IsProbDist P) :
    finTvDist (outputMarginal (dsRooKernel k n ε) P) P ≤
      (∑ x : Fin n → Fin k, dsRooQ k n ε (minEmpCount x) * ∏ i : Fin n, P (x i)) *
        (1 - (k : ℝ)⁻¹) := by
  rw [finTvDist_apply]
  calc
    1 / 2 * ∑ y : Fin k, |outputMarginal (dsRooKernel k n ε) P y - P y|
        = 1 / 2 * ∑ y : Fin k,
            |∑ x : Fin n → Fin k, dsRooQ k n ε (minEmpCount x) *
              ((k : ℝ)⁻¹ - empDist x y) * ∏ i : Fin n, P (x i)| := by
          refine congr_arg (1 / 2 * ·) (Finset.sum_congr rfl fun y _ ↦ ?_)
          rw [outputMarginal_dsRooKernel hk hn ε hP y, add_sub_cancel_right]
    _ ≤ 1 / 2 * ∑ y : Fin k, ∑ x : Fin n → Fin k,
          |dsRooQ k n ε (minEmpCount x) * ((k : ℝ)⁻¹ - empDist x y) * ∏ i : Fin n, P (x i)| :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun y _ ↦ Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ = 1 / 2 * ∑ y : Fin k, ∑ x : Fin n → Fin k,
          dsRooQ k n ε (minEmpCount x) * (∏ i : Fin n, P (x i)) * |(k : ℝ)⁻¹ - empDist x y| := by
        refine congr_arg (1 / 2 * ·) (Finset.sum_congr rfl fun y _ ↦
          Finset.sum_congr rfl fun x _ ↦ ?_)
        have hq : 0 ≤ dsRooQ k n ε (minEmpCount x) := dsRooQ_nonneg k n hε (minEmpCount x)
        have hp : 0 ≤ ∏ i : Fin n, P (x i) := Finset.prod_nonneg fun i _ ↦ hP.nonneg (x i)
        rw [abs_mul, abs_mul, abs_of_nonneg hq, abs_of_nonneg hp]
        ring
    _ = ∑ x : Fin n → Fin k, dsRooQ k n ε (minEmpCount x) * (∏ i : Fin n, P (x i)) *
          finTvDist (uniformDist k) (empDist x) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [finTvDist_apply, ← Finset.mul_sum]
        simp_rw [uniformDist_of_pos hk]
        ring
    _ ≤ ∑ x : Fin n → Fin k, dsRooQ k n ε (minEmpCount x) * (∏ i : Fin n, P (x i)) *
          (1 - (k : ℝ)⁻¹) := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        have hq : 0 ≤ dsRooQ k n ε (minEmpCount x) := dsRooQ_nonneg k n hε (minEmpCount x)
        have hp : 0 ≤ ∏ i : Fin n, P (x i) := Finset.prod_nonneg fun i _ ↦ hP.nonneg (x i)
        exact mul_le_mul_of_nonneg_left (finTvDist_uniformDist_le hk (isProbDist_empDist hn x))
          (mul_nonneg hq hp)
    _ = (∑ x : Fin n → Fin k, dsRooQ k n ε (minEmpCount x) * ∏ i : Fin n, P (x i)) *
          (1 - (k : ℝ)⁻¹) := (Finset.sum_mul _ _ _).symm

/-- Worst-case utility dominance of `DS-ROO` over `ROO` (Section 4.1): for every distribution $P$,
$d_{\mathrm{TV}}(Q_{\mathrm{DS\text{-}ROO}}, P) \le q_0 \left(1 - \frac{1}{k}\right)$. -/
theorem finTvDist_outputMarginal_dsRooKernel_le_rooAccuracy {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) {P : Fin k → ℝ} (hP : IsProbDist P) :
    finTvDist (outputMarginal (dsRooKernel k n ε) P) P ≤
      rooAccuracy k (dsRooQ k n ε 0) := by
  have h1k : 0 ≤ 1 - (k : ℝ)⁻¹ := by
    rw [sub_nonneg, inv_le_one_iff₀]
    exact Or.inr (by exact_mod_cast hk)
  have hsum_le : (∑ x : Fin n → Fin k, dsRooQ k n ε (minEmpCount x) * ∏ i : Fin n, P (x i)) ≤
      dsRooQ k n ε 0 := by
    calc
      (∑ x : Fin n → Fin k, dsRooQ k n ε (minEmpCount x) * ∏ i : Fin n, P (x i))
          ≤ ∑ x : Fin n → Fin k, dsRooQ k n ε 0 * ∏ i : Fin n, P (x i) := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            have hmk : minEmpCount x * k ≤ n := by rw [mul_comm]; exact minEmpCount_mul_le hk x
            exact mul_le_mul_of_nonneg_right (dsRooQ_le_zero hk hn hε _ hmk)
              (Finset.prod_nonneg fun i _ ↦ hP.nonneg (x i))
      _ = dsRooQ k n ε 0 * ∑ x : Fin n → Fin k, ∏ i : Fin n, P (x i) :=
          (Finset.mul_sum _ _ _).symm
      _ = dsRooQ k n ε 0 := by
          have hprod : ∑ x : Fin n → Fin k, ∏ i : Fin n, P (x i) = 1 := by
            rw [← Fintype.prod_sum fun _ y ↦ P y]
            exact Finset.prod_eq_one fun _ _ ↦ hP.sum_eq_one
          rw [hprod, mul_one]
  rw [rooAccuracy_def]
  exact (finTvDist_outputMarginal_dsRooKernel_le hk hn hε hP).trans
    (mul_le_mul_of_nonneg_right hsum_le h1k)

/-- Strict utility improvement of `DS-ROO` over `ROO`'s worst-case accuracy guarantee on
full-support distributions (Section 4.1): whenever $k \ge 2$, $k \le n$, $\varepsilon > 0$, and
$P(y) > 0$ for all $y \in \mathrm{Fin}\,k$,
$d_{\mathrm{TV}}(Q_{\mathrm{DS\text{-}ROO}}, P) < q_0 \left(1 - \frac{1}{k}\right)$. -/
theorem finTvDist_outputMarginal_dsRooKernel_lt {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {ε : ℝ} (hε : 0 < ε) {P : Fin k → ℝ} (hP : IsProbDist P) (hsupp : ∀ y : Fin k, 0 < P y) :
    finTvDist (outputMarginal (dsRooKernel k n ε) P) P <
      rooAccuracy k (dsRooQ k n ε 0) := by
  have hkpos : 0 < k := lt_of_lt_of_le (by norm_num) hk
  have hnpos : 0 < n := lt_of_lt_of_le hkpos hkn
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1k_pos : 0 < 1 - (k : ℝ)⁻¹ := by
    have hinv : (k : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [← one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  let x₀ : Fin n → Fin k := fun i ↦ ⟨i.1 % k, Nat.mod_lt i.1 hkpos⟩
  have hx₀_min : 1 ≤ minEmpCount x₀ := by
    rw [minEmpCount_of_pos hkpos]
    refine (Finset.le_inf'_iff _ _).mpr fun y _ ↦ ?_
    rw [Nat.succ_le_iff, empCount_eq_count, Finset.card_pos]
    refine ⟨⟨y.1, lt_of_lt_of_le y.2 hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    ext
    simp [x₀, Nat.mod_eq_of_lt y.2]
  have hmk₀ : minEmpCount x₀ * k ≤ n := by rw [mul_comm]; exact minEmpCount_mul_le hkpos x₀
  have hq1_lt : dsRooQ k n ε 1 < dsRooQ k n ε 0 :=
    dsRooQ_strictAnti_of_pos hkpos hnpos hε (by simpa using hkn) (dsRooQ_zero_pos hkpos hnpos hε)
  have hmono : ∀ m : ℕ, 1 ≤ m → m * k ≤ n → dsRooQ k n ε m ≤ dsRooQ k n ε 1 := by
    intro m hm hmk
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    clear hm
    induction m' with
    | zero => exact le_rfl
    | succ m' ih =>
        have hmk' : (m' + 1) * k ≤ n :=
          le_trans (Nat.mul_le_mul_right k (Nat.le_succ (m' + 1))) hmk
        have hstep : dsRooQ k n ε (m' + 1 + 1) ≤ dsRooQ k n ε (m' + 1) := by
          simpa using dsRooQ_antitone hkpos hnpos hε (by omega) hmk
        exact hstep.trans (ih hmk')
  have hqx₀_lt : dsRooQ k n ε (minEmpCount x₀) < dsRooQ k n ε 0 :=
    lt_of_le_of_lt (hmono (minEmpCount x₀) hx₀_min hmk₀) hq1_lt
  have hpx₀_pos : 0 < ∏ i : Fin n, P (x₀ i) := Finset.prod_pos fun i _ ↦ hsupp (x₀ i)
  have hsum_lt : (∑ x : Fin n → Fin k, dsRooQ k n ε (minEmpCount x) * ∏ i : Fin n, P (x i)) <
      dsRooQ k n ε 0 := by
    have hlt :
        (∑ x : Fin n → Fin k, dsRooQ k n ε (minEmpCount x) * ∏ i : Fin n, P (x i)) <
          ∑ x : Fin n → Fin k, dsRooQ k n ε 0 * ∏ i : Fin n, P (x i) := by
      refine Finset.sum_lt_sum (fun x _ ↦ ?_) ⟨x₀, Finset.mem_univ x₀, ?_⟩
      · have hmk : minEmpCount x * k ≤ n := by rw [mul_comm]; exact minEmpCount_mul_le hkpos x
        exact mul_le_mul_of_nonneg_right (dsRooQ_le_zero hkpos hnpos hε _ hmk)
          (Finset.prod_nonneg fun i _ ↦ hP.nonneg (x i))
      · exact mul_lt_mul_of_pos_right hqx₀_lt hpx₀_pos
    have hprod : ∑ x : Fin n → Fin k, ∏ i : Fin n, P (x i) = 1 := by
      rw [← Fintype.prod_sum fun _ y ↦ P y]
      exact Finset.prod_eq_one fun _ _ ↦ hP.sum_eq_one
    calc
      (∑ x : Fin n → Fin k, dsRooQ k n ε (minEmpCount x) * ∏ i : Fin n, P (x i))
          < ∑ x : Fin n → Fin k, dsRooQ k n ε 0 * ∏ i : Fin n, P (x i) := hlt
      _ = dsRooQ k n ε 0 * ∑ x : Fin n → Fin k, ∏ i : Fin n, P (x i) :=
          (Finset.mul_sum _ _ _).symm
      _ = dsRooQ k n ε 0 := by rw [hprod, mul_one]
  rw [rooAccuracy_def]
  exact lt_of_le_of_lt (finTvDist_outputMarginal_dsRooKernel_le hkpos hnpos hε hP)
    (mul_lt_mul_of_pos_right hsum_lt h1k_pos)

/-- Concrete intended-domain benchmark for `DS-ROO` on $k = 3$, $n = 6$, and
$\varepsilon = \log(5/4)$: verifies Markov kernel validity, exact adaptive mixing sequence
$(q_0, q_1, q_2) = (2/3, 3/5, 0)$, $\varepsilon$-differential privacy, and strict total variation
improvement over `ROO` on $P = (1/2, 1/3, 1/6)$. -/
theorem dsRooBenchmark_fin3 :
    let ε : ℝ := Real.log (5 / 4)
    let P : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
    IsDiscreteMarkovKernel (dsRooKernel 3 6 ε) ∧
      dsRooQ 3 6 ε 0 = 2 / 3 ∧
      dsRooQ 3 6 ε 1 = 3 / 5 ∧
      dsRooQ 3 6 ε 2 = 0 ∧
      IsEpsilonDP (dsRooKernel 3 6 ε) ε ∧
      finTvDist (outputMarginal (dsRooKernel 3 6 ε) P) P <
        rooAccuracy 3 (dsRooQ 3 6 ε 0) := by
  intro ε P
  have hε : 0 < ε := Real.log_pos (by norm_num)
  have hexp : Real.exp ε = 5 / 4 := Real.exp_log (by norm_num)
  have hq0 : dsRooQ 3 6 ε 0 = 2 / 3 := by
    rw [dsRooQ_zero, hexp]
    norm_num
  have hq1 : dsRooQ 3 6 ε 1 = 3 / 5 := by
    rw [dsRooQ_succ, dsRooU_def, dsRooV_def, dsRooW_def, hq0, hexp]
    norm_num
  have hq2 : dsRooQ 3 6 ε 2 = 0 := by
    rw [dsRooQ_succ, dsRooV_def, hexp]
    norm_num
  have hDP : IsEpsilonDP (dsRooKernel 3 6 ε) ε := by
    refine dsRooKernel_isEpsilonDP_of_conditions (by norm_num) (by norm_num) hε
      (fun m hm ↦ ?_) (fun hndiv _ ↦ False.elim (hndiv ⟨2, rfl⟩))
    have hm0 : m = 0 := by omega
    subst hm0
    rw [hq0, hq1, hexp]
    norm_num
  have hP : IsProbDist P := by
    rw [isProbDist_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [P]
    · simp [P, Fin.sum_univ_three]
      norm_num
  have hsupp : ∀ y : Fin 3, 0 < P y := fun y ↦ by fin_cases y <;> norm_num [P]
  have hut := finTvDist_outputMarginal_dsRooKernel_lt (k := 3) (n := 6) (by norm_num) (by norm_num)
    hε hP hsupp
  exact ⟨isDiscreteMarkovKernel_dsRooKernel (by norm_num) (by norm_num) hε,
    hq0, hq1, hq2, hDP, hut⟩

/-- Joint intended-domain non-vacuity benchmark for `DS-ROO` in the non-divisible small-budget
regime ($k = 2$, $n = 5$, $k \nmid n$, $0 < \varepsilon = \log(3/2) < \log 2$): verifies that
both the step-decay and top-boundary hypotheses of `dsRooKernel_isEpsilonDP_of_conditions` hold
non-vacuously, yielding $\varepsilon$-differential privacy and strict total variation improvement
over `ROO` on $P = (2/3, 1/3)$. -/
theorem dsRooBenchmark_nondiv_fin2 :
    let ε : ℝ := Real.log (3 / 2)
    let P : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    0 < ε ∧ ε < Real.log 2 ∧ ¬ 2 ∣ 5 ∧ 1 ≤ 5 / 2 ∧
      (∀ m : ℕ, (m + 1) * 2 < 5 →
        1 - dsRooQ 2 5 ε (m + 1) ≤ Real.exp ε * (1 - dsRooQ 2 5 ε m)) ∧
      dsRooThreshold 2 5 ε (5 / 2) ≤ dsRooQ 2 5 ε (5 / 2) ∧
      IsDiscreteMarkovKernel (dsRooKernel 2 5 ε) ∧
      IsEpsilonDP (dsRooKernel 2 5 ε) ε ∧
      finTvDist (outputMarginal (dsRooKernel 2 5 ε) P) P <
        rooAccuracy 2 (dsRooQ 2 5 ε 0) := by
  intro ε P
  have hε : 0 < ε := Real.log_pos (by norm_num)
  have hε_lt : ε < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
  have hexp : Real.exp ε = 3 / 2 := Real.exp_log (by norm_num)
  have hq0 : dsRooQ 2 5 ε 0 = 4 / 9 := by
    rw [dsRooQ_zero, hexp]
    norm_num
  have hq1 : dsRooQ 2 5 ε 1 = 26 / 81 := by
    rw [dsRooQ_succ, dsRooU_def, dsRooV_def, dsRooW_def, hq0, hexp]
    norm_num
  have hq2 : dsRooQ 2 5 ε 2 = 0 := by
    rw [dsRooQ_succ, dsRooU_def, dsRooV_def, dsRooW_def, hq1, hexp]
    norm_num
  have ht2 : dsRooThreshold 2 5 ε 2 = 0 := by
    rw [dsRooThreshold_def, dsRooU_def, dsRooV_def, dsRooW_def, hexp]
    norm_num
  have hdecay : ∀ m : ℕ, (m + 1) * 2 < 5 →
      1 - dsRooQ 2 5 ε (m + 1) ≤ Real.exp ε * (1 - dsRooQ 2 5 ε m) := by
    intro m hm
    have hm_cases : m = 0 ∨ m = 1 := by omega
    rcases hm_cases with rfl | rfl
    · rw [hq0, hq1, hexp]
      norm_num
    · rw [hq1, hq2, hexp]
      norm_num
  have htop : dsRooThreshold 2 5 ε (5 / 2) ≤ dsRooQ 2 5 ε (5 / 2) := by
    have hdiv : 5 / 2 = 2 := by norm_num
    rw [hdiv, ht2, hq2]
  have hDP : IsEpsilonDP (dsRooKernel 2 5 ε) ε :=
    dsRooKernel_isEpsilonDP_of_conditions (by norm_num) (by norm_num) hε hdecay fun _ _ ↦ htop
  have hP : IsProbDist P := by
    rw [isProbDist_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [P]
    · simp [P, Fin.sum_univ_two]
      norm_num
  have hsupp : ∀ y : Fin 2, 0 < P y := fun y ↦ by fin_cases y <;> norm_num [P]
  have hut := finTvDist_outputMarginal_dsRooKernel_lt (k := 2) (n := 5) (by norm_num) (by norm_num)
    hε hP hsupp
  exact ⟨hε, hε_lt, by omega, by omega, hdecay, htop,
    isDiscreteMarkovKernel_dsRooKernel (by norm_num) (by norm_num) hε, hDP, hut⟩

end Section41UtilityAndBenchmark

end Papers.arxiv_2504_14696
