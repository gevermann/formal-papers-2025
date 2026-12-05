module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangshuo Liao, Wenyi Su, Anastasios
   Kyrillidis, "Provable Model-Parallel Distributed Principal Component Analysis with Parallel
   Deflation", arXiv:2502.17615 (v1), https://arxiv.org/abs/2502.17615. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17615.Algorithms
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Lambert-$W_{-1}$ Inequalities, Worker Convergence Rates, and Delay Schedules

This module establishes the analytical properties of the modified lower Lambert-$W$ function
`hatW`, the worker convergence-rate sequence `convRate`, logarithmic-exponential tail bounds via
`Real.lambertWLower`, Chatzigeorgiou's explicit upper bound on `hatW`, existence of valid
starting-round delay schedules `IsValidStartSchedule`, and the delay-decay inequalities governing
worker $2$ and higher-index workers $k \ge 2$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_17615.one_le_hatW`, `hatW_pos`, `one_lt_hatW_of_mem_Ioo`,
  `hatW_mul_exp_neg_hatW`, `hatW_antitoneOn`, `one_le_hatW_div_log_inv_self`: range, root
  identity, antitonicity, and self-logarithmic ratio bound for `hatW`.
* `Papers.arxiv_2502_17615.convRate_mem_Ioo`, `convRate_strictMono`,
  `half_lt_convRate_of_pos`, `two_le_six_mul_convRate_pow_of_le_three`,
  `tendsto_conv_bound_atTop_zero`: worker convergence rates $m_k \in (0, 1)$ and tail decay.
* `Papers.arxiv_2502_17615.literalConvRate`, `literal_convRate_eq_one`,
  `sSup_strict_lt_one_eq_one`: counterexamples for literal $k = 1$ recursion collapse and
  infinite-horizon contraction suprema.
* `Papers.arxiv_2502_17615.rpow_mul_add_one_le_peak`, `lambert_bound_of_ge_crit`,
  `lambert_bound_of_le_crit`, `pow_mul_add_one_le_of_hatW`, `not_lambert_bound_of_nonpos`:
  peak and Lambert-$W_{-1}$ threshold bounds for $m^x(x + 1) \le \varepsilon$, plus the
  $\varepsilon \le 0$ counterexample.
* `Papers.arxiv_2502_17615.lambertWLower_neg_exp_ge_chatzigeorgiou`,
  `hatW_le_log_inv_add_sqrt`, `hatW_le_log_inv_add_sqrt_add_one`: Chatzigeorgiou lower bound on
  $W_{-1}(-e^{-u-1})$ and explicit upper bounds on $\hat{W}(a)$.
* `Papers.arxiv_2502_17615.exists_isValidStartSchedule`, `worker_two_delay_decay`,
  `higher_worker_delay_decay`: existence of monotone starting schedules and quantitative error
  decay across inter-worker communication delays.

## Source correspondence

* Section 4 (`main.tex`, lines 318–344, `arXiv:2502.17615v1`):
  $\hat{W}$ (lines 318–323), Remark 1 (line 338), Remark 2 (lines 340–344).
* Appendix B (`main.tex`, lines 592–599, 802–817,
  `arXiv:2502.17615v1`): `\label{lem:lambert_bound}` and `\label{sec:proof_lamber_bound}`.

## Formalization Notes

* In `\label{theo:conv_theo}` (`main.tex:324`, `arXiv:2502.17615v1`), evaluating
  $m_k = \max\{\mathcal{F}_k, \frac{1}{k} + \frac{k-1}{k} m_{k-1}\}$ literally at $k = 1$ from
  $m_0 = \mathcal{F}_1 < 1$ yields $m_k = 1$ for every $k \ge 1$ (`literalConvRate`,
  `literal_convRate_eq_one`), whereas setting $m_1 = \mathcal{F}_1$ (`convRate`, matching
  `\label{lem:ub_seq_conv}` at `main.tex:550`) ensures $m_k \in (0, 1)$ (`convRate_mem_Ioo`).
  Moreover, $a_\ell \in (0, 1)$ for all $\ell$ allows $\sup_{\ell \ge 1} a_\ell = 1$
  (`sSup_strict_lt_one_eq_one`).
* In `\label{lem:lambert_bound}` (`main.tex:597`, `arXiv:2502.17615v1`), Part 2 requires
  $\varepsilon > 0$ (`lambert_bound_of_le_crit`), since for $\varepsilon \le 0$ and
  $m \in (0, 1)$ one has $\varepsilon \le -1 / (e m \log m)$ while $\varepsilon < m^x (x + 1)$
  for every $x > -1$ (`not_lambert_bound_of_nonpos`).
* In Remark 2 (`main.tex:340`, `arXiv:2502.17615v1`), Chatzigeorgiou's bound applies to
  $W_{-1}(-e^{-u-1})$ (`lambertWLower_neg_exp_ge_chatzigeorgiou`), yielding
  $\hat{W}(a) \le \log(1/a) + \sqrt{2(\log(1/a) - 1)}$ (`hatW_le_log_inv_add_sqrt`) and
  $\hat{W}(a) \le \log(1/a) + \sqrt{2(\log(1/a) - 1)} + 1$ (`hatW_le_log_inv_add_sqrt_add_one`).
  See `README.md#formalization-notes` for details.
-/

public section

namespace Papers.arxiv_2502_17615

/-! ### Properties of the modified lower Lambert-$W$ function `hatW` -/

private lemma mul_exp_neg_le_exp_neg_one (t : ℝ) : t * Real.exp (-t) ≤ Real.exp (-1) := by
  have h : t ≤ Real.exp (t - 1) := by linarith [Real.add_one_le_exp (t - 1)]
  calc
    t * Real.exp (-t) ≤ Real.exp (t - 1) * Real.exp (-t) :=
      mul_le_mul_of_nonneg_right h (Real.exp_nonneg (-t))
    _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf

private lemma sq_mul_exp_neg_two_mul_le {t : ℝ} (ht : 0 ≤ t) :
    t ^ 2 * Real.exp (-2 * t) ≤ Real.exp (-2) := by
  have hsq := mul_self_le_mul_self (by positivity) (mul_exp_neg_le_exp_neg_one t)
  have hlhs : (t * Real.exp (-t)) * (t * Real.exp (-t)) = t ^ 2 * Real.exp (-2 * t) := by
    rw [mul_mul_mul_comm, ← sq, ← Real.exp_add]; ring_nf
  have hrhs : Real.exp (-1) * Real.exp (-1) = Real.exp (-2) := by rw [← Real.exp_add]; norm_num
  rwa [hlhs, hrhs] at hsq

private lemma eq_exp_neg_log_inv {m : ℝ} (hm : 0 < m) :
    m = Real.exp (-Real.log (1 / m)) := by
  rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hm), one_div, inv_inv]

private lemma pow_eq_exp_neg_mul_log_inv {m : ℝ} (hm : 0 < m) (n : ℕ) :
    m ^ n = Real.exp (-((n : ℝ) * Real.log (1 / m))) := by
  conv_lhs => rw [eq_exp_neg_log_inv hm]
  rw [← Real.exp_nat_mul]; ring_nf

/-- For every $a \in \mathbb{R}$, the modified lower Lambert-$W$ function satisfies
$1 \le \hat{W}(a)$. -/
theorem one_le_hatW (a : ℝ) : 1 ≤ hatW a := by
  rw [hatW_def]
  split_ifs with ha
  · linarith [Real.lambertWLower_le_neg_one ⟨neg_le_neg ha.2.le, neg_lt_zero.mpr ha.1⟩]
  · exact le_rfl

/-- The modified lower Lambert-$W$ function is strictly positive everywhere on $\mathbb{R}$. -/
theorem hatW_pos (a : ℝ) : 0 < hatW a :=
  lt_of_lt_of_le zero_lt_one (one_le_hatW a)

/-- On the open branch interval $(0, e^{-1})$, $\hat{W}(a)$ is strictly greater than $1$. -/
theorem one_lt_hatW_of_mem_Ioo {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (Real.exp (-1))) :
    1 < hatW a := by
  rw [hatW_of_mem_Ioo ha]
  linarith [Real.lambertWLower_lt_neg_one ⟨neg_lt_neg ha.2, neg_lt_zero.mpr ha.1⟩]

/-- Defining root identity $\hat{W}(a) e^{-\hat{W}(a)} = a$ on $(0, e^{-1}]$. -/
theorem hatW_mul_exp_neg_hatW {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) (Real.exp (-1))) :
    hatW a * Real.exp (-hatW a) = a := by
  rcases lt_or_eq_of_le ha.2 with hlt | rfl
  · have ha' : a ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)) := ⟨ha.1, hlt⟩
    have hmem : -a ∈ Set.Ico (-Real.exp (-1)) 0 := ⟨neg_le_neg hlt.le, neg_lt_zero.mpr ha.1⟩
    rw [hatW_of_mem_Ioo ha', neg_neg, neg_mul, Real.lambertWLower_mul_exp hmem, neg_neg]
  · rw [hatW_of_ge le_rfl, one_mul]

/-- The modified lower Lambert-$W$ function `hatW` is antitone on $(0, \infty)$. -/
theorem hatW_antitoneOn : AntitoneOn hatW (Set.Ioi (0 : ℝ)) := by
  intro a ha b hb hab
  by_cases hbe : Real.exp (-1) ≤ b
  · rw [hatW_of_ge hbe]; exact one_le_hatW a
  · push Not at hbe
    have ha' : a ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)) := ⟨ha, lt_of_le_of_lt hab hbe⟩
    have hb' : b ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)) := ⟨hb, hbe⟩
    rw [hatW_of_mem_Ioo ha', hatW_of_mem_Ioo hb', neg_le_neg_iff]
    exact Real.lambertWLower_antiOn ⟨neg_le_neg hbe.le, neg_lt_zero.mpr hb⟩
      ⟨neg_le_neg ha'.2.le, neg_lt_zero.mpr ha⟩ (neg_le_neg hab)

/-- For every $m \in (0, 1)$, the ratio $\hat{W}(m \log(1/m)) / \log(1/m)$ is at least $1$. -/
theorem one_le_hatW_div_log_inv_self {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) :
    1 ≤ hatW (m * Real.log (1 / m)) / Real.log (1 / m) := by
  set u := Real.log (1 / m)
  have hu : 0 < u := Real.log_pos (one_lt_one_div hm.1 hm.2)
  rw [one_le_div hu]
  rcases le_or_gt u 1 with hu1 | hu1
  · exact hu1.trans (one_le_hatW _)
  · have hmu : m * u = u * Real.exp (-u) := by rw [← eq_exp_neg_log_inv hm.1, mul_comm]
    have hw : Real.lambertWLower (-(u * Real.exp (-u))) = -u := by
      rw [show -(u * Real.exp (-u)) = (-u) * Real.exp (-u) by ring]
      exact Real.lambertWLower_mul_exp_self (by linarith)
    have hne : u * Real.exp (-u) ≠ Real.exp (-1) := fun heq ↦ by
      rw [heq, Real.lambertWLower_neg_exp_neg_one] at hw; linarith
    have hmem : m * u ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)) := by
      rw [hmu]
      exact ⟨mul_pos hu (Real.exp_pos (-u)), lt_of_le_of_ne (mul_exp_neg_le_exp_neg_one u) hne⟩
    rw [hatW_of_mem_Ioo hmem, hmu, hw, neg_neg]

private lemma lt_hatW_of_lt_mul_exp_neg {a t : ℝ} (ht : 1 ≤ t) (ha_pos : 0 < a)
    (hlt : a < t * Real.exp (-t)) :
    a ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)) ∧ t < hatW a := by
  have ha_lt : a < Real.exp (-1) := lt_of_lt_of_le hlt (mul_exp_neg_le_exp_neg_one t)
  have hmem : a ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)) := ⟨ha_pos, ha_lt⟩
  exact ⟨hmem, hatW_of_mem_Ioo hmem ▸ (Real.lt_neg_mul_exp_neg_iff ht ⟨ha_pos, ha_lt.le⟩).mp hlt⟩

/-! ### Worker convergence rates, asymptotic tail decay, and recursion counterexamples -/

/-- If every local contraction factor $F_k$ lies in $(0, 1)$, then every worker convergence rate
`convRate F k` also lies in $(0, 1)$. -/
theorem convRate_mem_Ioo {K : ℕ} {F : Fin K → ℝ}
    (hF : ∀ k, F k ∈ Set.Ioo (0 : ℝ) 1) (k : Fin K) :
    convRate F k ∈ Set.Ioo (0 : ℝ) 1 := by
  suffices ∀ (j : ℕ) (hj : j < K), convRate F ⟨j, hj⟩ ∈ Set.Ioo (0 : ℝ) 1 from this k.1 k.2
  intro j
  induction j with
  | zero => intro hj; rw [convRate_zero]; exact hF ⟨0, hj⟩
  | succ j ih =>
    intro hj; rw [convRate_succ F hj]
    have hprev := ih (Nat.lt_of_succ_lt hj)
    have hcur := hF ⟨j + 1, hj⟩
    have hj2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    refine ⟨lt_max_of_lt_left hcur.1, max_lt hcur.2 ?_⟩
    have hsum : 1 / ((j : ℝ) + 2) + ((j : ℝ) + 1) / ((j : ℝ) + 2) * 1 = 1 := by field_simp; ring
    have hcoef : 0 < ((j : ℝ) + 1) / ((j : ℝ) + 2) := by positivity
    linarith [mul_lt_mul_of_pos_left hprev.2 hcoef]

/-- Whenever every $F_k$ lies in $(0, 1)$, the worker convergence-rate sequence `convRate F` is
strictly increasing across worker indices. -/
theorem convRate_strictMono {K : ℕ} {F : Fin K → ℝ}
    (hF : ∀ k, F k ∈ Set.Ioo (0 : ℝ) 1) :
    StrictMono (convRate F) := by
  have hstep : ∀ (j : ℕ) (hj : j + 1 < K),
      convRate F ⟨j, Nat.lt_of_succ_lt hj⟩ < convRate F ⟨j + 1, hj⟩ := by
    intro j hj; rw [convRate_succ F hj]
    set mj := convRate F ⟨j, Nat.lt_of_succ_lt hj⟩
    have hmj : mj < 1 := (convRate_mem_Ioo hF ⟨j, Nat.lt_of_succ_lt hj⟩).2
    have hj2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have hdiff : 1 / ((j : ℝ) + 2) + ((j : ℝ) + 1) / ((j : ℝ) + 2) * mj - mj =
        (1 - mj) / ((j : ℝ) + 2) := by field_simp; ring
    exact lt_of_lt_of_le (by linarith [div_pos (sub_pos.mpr hmj) hj2]) (le_max_right _ _)
  intro a b hab
  have haux : ∀ (d : ℕ) (hd : 0 < d) (h : a.1 + d < K),
      convRate F a < convRate F ⟨a.1 + d, h⟩ := by
    intro d; induction d with
    | zero => intro hd; omega
    | succ d ih =>
      intro _ h
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · simpa using hstep a.1 h
      · exact lt_trans (ih hd_pos (Nat.lt_of_succ_lt h)) (hstep (a.1 + d) h)
  have hbd : a.1 + (b.1 - a.1) = b.1 := by omega
  have hb_eq : (⟨a.1 + (b.1 - a.1), hbd.symm ▸ b.2⟩ : Fin K) = b := Fin.ext hbd
  exact hb_eq ▸ haux (b.1 - a.1) (by omega) (hbd.symm ▸ b.2)

/-- Every worker of index $k \ge 1$ has convergence rate strictly above $1 / 2$. -/
theorem half_lt_convRate_of_pos {K : ℕ} {F : Fin K → ℝ}
    (hF : ∀ k, F k ∈ Set.Ioo (0 : ℝ) 1) {k : Fin K} (hk : 1 ≤ k.1) :
    1 / 2 < convRate F k := by
  have h1K : 1 < K := lt_of_le_of_lt hk k.2
  have hf0 : 0 < F ⟨0, Nat.lt_trans Nat.zero_lt_one h1K⟩ :=
    (hF ⟨0, Nat.lt_trans Nat.zero_lt_one h1K⟩).1
  have h1 : 1 / 2 < convRate F ⟨1, h1K⟩ := by
    rw [convRate_succ F (j := 0) h1K, convRate_zero]
    exact lt_of_lt_of_le (by norm_num; linarith) (le_max_right _ _)
  exact lt_of_lt_of_le h1 ((convRate_strictMono hF).monotone hk)

/-- Elementary lower bound $2 \le 6(r + 1)m^r$ for $m \ge 1 / 2$ and $r \in \{0, 1, 2, 3\}$. -/
theorem two_le_six_mul_convRate_pow_of_le_three {m : ℝ} (hm : 1 / 2 ≤ m) {r : ℕ} (hr : r ≤ 3) :
    2 ≤ 6 * ((r : ℝ) + 1) * m ^ r := by
  have hpow : (1 / 2 : ℝ) ^ r ≤ m ^ r := pow_le_pow_left₀ (by norm_num) hm r
  interval_cases r <;> norm_num at hpow ⊢ <;> linarith

/-- For every $m \in (0, 1)$ and starting round $s \in \mathbb{N}$, the upper bound
$6(\ell - s + 2)m^{\ell + 1 - s}$ converges to $0$ as $\ell \to \infty$. -/
theorem tendsto_conv_bound_atTop_zero {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) (s : ℕ) :
    Filter.Tendsto (fun ℓ : ℕ ↦ 6 * ((ℓ : ℝ) - (s : ℝ) + 2) * m ^ (ℓ + 1 - s))
      Filter.atTop (nhds 0) := by
  rw [← Filter.tendsto_add_atTop_iff_nat s]
  have hlin := tendsto_self_mul_const_pow_of_lt_one hm.1.le hm.2
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hm.1.le hm.2
  have hcomb : Filter.Tendsto
      (fun n : ℕ ↦ 6 * m * ((n : ℝ) * m ^ n) + 12 * m * m ^ n) Filter.atTop (nhds 0) := by
    simpa using (hlin.const_mul (6 * m)).add (hpow.const_mul (12 * m))
  refine hcomb.congr fun n ↦ ?_
  rw [show n + s + 1 - s = n + 1 by omega, Nat.cast_add, pow_succ]; ring

/-- Literal $1$-indexed recurrence $m_0 = F_1$ and
$m_{k+1} = \max\{F_{k+1}, \frac{1}{k+1} + \frac{k}{k+1} m_k\}$ evaluated starting at $k = 0$. -/
noncomputable def literalConvRate (F : ℕ → ℝ) : ℕ → ℝ
  | 0 => F 1
  | k + 1 =>
    max (F (k + 1)) (1 / (k + 1 : ℝ) + ((k : ℝ) / (k + 1 : ℝ)) * literalConvRate F k)

@[simp]
theorem literalConvRate_zero (F : ℕ → ℝ) : literalConvRate F 0 = F 1 := by rfl

@[simp]
theorem literalConvRate_succ (F : ℕ → ℝ) (k : ℕ) :
    literalConvRate F (k + 1) =
      max (F (k + 1)) (1 / (k + 1 : ℝ) + ((k : ℝ) / (k + 1 : ℝ)) * literalConvRate F k) := by
  rfl

/-- Evaluating `literalConvRate` from $k = 0$ collapses to `literalConvRate F k = 1` for every
$k \ge 1$ whenever $F_k < 1$ for all $k$. -/
theorem literal_convRate_eq_one {F : ℕ → ℝ} (hF : ∀ k, F k < 1) {k : ℕ} (hk : 1 ≤ k) :
    literalConvRate F k = 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction j with
  | zero => rw [Nat.zero_add, literalConvRate_succ]; norm_num; exact (hF 1).le
  | succ j ih =>
    rw [Nat.succ_add, literalConvRate_succ, ih (Nat.le_add_left 1 j)]
    have hj2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have hsum : 1 / ((j + 1 : ℕ) + 1 : ℝ) +
        ((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) + 1 : ℝ) * 1 = 1 := by push_cast; field_simp; ring
    rw [hsum]; exact max_eq_right (hF (j + 2)).le

/-- Explicit sequence $a_\ell = 1 - 1 / (\ell + 2)$ satisfying $a_\ell \in (0, 1)$ for every
$\ell \in \mathbb{N}$ whose supremum over $\ell \ge 1$ equals $1$. -/
theorem sSup_strict_lt_one_eq_one :
    let a : ℕ → ℝ := fun ℓ ↦ 1 - 1 / ((ℓ : ℝ) + 2)
    (∀ ℓ, a ℓ ∈ Set.Ioo (0 : ℝ) 1) ∧ sSup (a '' Set.Ici 1) = 1 := by
  intro a
  have ha : ∀ ℓ, a ℓ ∈ Set.Ioo (0 : ℝ) 1 := fun ℓ ↦ by
    have hden : (2 : ℝ) ≤ (ℓ : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) ℓ]
    have hpos : 0 < 1 / ((ℓ : ℝ) + 2) := by positivity
    have hle : 1 / ((ℓ : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hden
    exact ⟨by linarith, by linarith⟩
  refine ⟨ha, le_antisymm (csSup_le ⟨a 1, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_) ?_⟩
  · rintro _ ⟨ℓ, -, rfl⟩; exact (ha ℓ).2.le
  · have hbdd : BddAbove (a '' Set.Ici 1) := ⟨1, by rintro _ ⟨ℓ, -, rfl⟩; exact (ha ℓ).2.le⟩
    by_contra hlt; push Not at hlt
    set s := sSup (a '' Set.Ici 1)
    have hδ : 0 < 1 - s := sub_pos.mpr hlt
    set ℓ := max 1 (Nat.ceil (1 / (1 - s)))
    have hceil : 1 / (1 - s) ≤ (ℓ : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have hinv : 1 / ((ℓ : ℝ) + 2) < 1 - s :=
      (div_lt_iff₀ (by positivity)).mpr
        (((div_lt_iff₀ hδ).mp (by linarith : 1 / (1 - s) < (ℓ : ℝ) + 2)).trans_eq (mul_comm _ _))
    have hsa : s < a ℓ := by change s < 1 - 1 / ((ℓ : ℝ) + 2); linarith
    exact not_le_of_gt hsa (le_csSup hbdd ⟨ℓ, Set.mem_Ici.mpr (le_max_left _ _), rfl⟩)

/-! ### Logarithmic-exponential peak and Lambert-$W_{-1}$ threshold bounds -/

/-- Global maximum bound $m^x (x + 1) \le -1 / (e m \log m)$ valid for all $m \in (0, 1)$ and
$x \in \mathbb{R}$. -/
theorem rpow_mul_add_one_le_peak {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    m ^ x * (x + 1) ≤ -1 / (Real.exp 1 * m * Real.log m) := by
  set L := -Real.log m
  have hL : 0 < L := neg_pos.mpr (Real.log_neg hm.1 hm.2)
  have hexp : (x + 1) * L ≤ Real.exp ((x + 1) * L - 1) := by
    linarith [Real.add_one_le_exp ((x + 1) * L - 1)]
  have hprod : m ^ x * (x + 1) * (Real.exp 1 * m * L) ≤ 1 := by
    have hm_exp : m = Real.exp (-L) := by simp [L, Real.exp_log hm.1]
    have hrpow : m ^ x = Real.exp (-L * x) := by rw [Real.rpow_def_of_pos hm.1]; simp [L]
    calc
      m ^ x * (x + 1) * (Real.exp 1 * m * L)
          = Real.exp (-L * x) * (Real.exp 1 * Real.exp (-L)) * ((x + 1) * L) := by
            rw [hrpow, hm_exp]; ring
      _ = Real.exp (1 - L - L * x) * ((x + 1) * L) := by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (1 - L - L * x) * Real.exp ((x + 1) * L - 1) :=
            mul_le_mul_of_nonneg_left hexp (Real.exp_nonneg _)
      _ = 1 := by
            rw [← Real.exp_add, show 1 - L - L * x + ((x + 1) * L - 1) = 0 by ring, Real.exp_zero]
  have hden : 0 < Real.exp 1 * m * L := mul_pos (mul_pos (Real.exp_pos 1) hm.1) hL
  refine ((le_div_iff₀ hden).mpr hprod).trans_eq ?_
  simp only [L]; ring

/-- Above the peak value $-1 / (e m \log m)$, the inequality $m^x (x + 1) \le \varepsilon$ holds
for every $x \in \mathbb{R}$. -/
theorem lambert_bound_of_ge_crit {m ε : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1)
    (hε : -1 / (Real.exp 1 * m * Real.log m) ≤ ε) (x : ℝ) :
    m ^ x * (x + 1) ≤ ε :=
  (rpow_mul_add_one_le_peak hm x).trans hε

/-- For $m \in (0, 1)$ and $0 < \varepsilon \le -1 / (e m \log m)$, every
$x \ge W_{-1}(\varepsilon m \log m) / \log m - 1$ satisfies $m^x (x + 1) \le \varepsilon$. -/
theorem lambert_bound_of_le_crit {m ε x : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1)
    (hε_pos : 0 < ε) (hε : ε ≤ -1 / (Real.exp 1 * m * Real.log m))
    (hx : Real.lambertWLower (ε * m * Real.log m) / Real.log m - 1 ≤ x) :
    m ^ x * (x + 1) ≤ ε := by
  have hlog : Real.log m < 0 := Real.log_neg hm.1 hm.2
  have hmlog : m * Real.log m < 0 := mul_neg_of_pos_of_neg hm.1 hlog
  set z := ε * m * Real.log m
  have hz_ge : -Real.exp (-1) ≤ z := by
    have hmul := mul_le_mul_of_nonpos_right hε hmlog.le
    have hm_ne : m ≠ 0 := hm.1.ne'
    have hlog_ne : Real.log m ≠ 0 := hlog.ne
    have hexp_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    have hlhs : -1 / (Real.exp 1 * m * Real.log m) * (m * Real.log m) = -Real.exp (-1) := by
      rw [Real.exp_neg]; field_simp
    rwa [hlhs, ← mul_assoc] at hmul
  have hz : z ∈ Set.Ico (-Real.exp (-1)) 0 :=
    ⟨hz_ge, mul_neg_of_pos_of_neg (mul_pos hε_pos hm.1) hlog⟩
  set w := (x + 1) * Real.log m
  have hw_le_W : w ≤ Real.lambertWLower z :=
    (div_le_iff_of_neg hlog).mp (sub_le_iff_le_add.mp hx)
  have hzw : z ≤ w * Real.exp w :=
    (Real.le_lambertWLower_iff hz (hw_le_W.trans (Real.lambertWLower_le_neg_one hz))).mp hw_le_W
  have hexp_w : Real.exp w = m ^ x * m := by
    rw [show w = Real.log m * x + Real.log m by simp [w]; ring, Real.exp_add,
      ← Real.rpow_def_of_pos hm.1 x, Real.exp_log hm.1]
  have hprod : ε * (m * Real.log m) ≤ m ^ x * (x + 1) * (m * Real.log m) := by
    calc
      ε * (m * Real.log m) = z := by ring
      _ ≤ w * Real.exp w := hzw
      _ = m ^ x * (x + 1) * (m * Real.log m) := by rw [hexp_w]; simp only [w]; ring
  nlinarith

/-- Unified natural-exponent consequence of the Lambert-$W_{-1}$ threshold bound via `hatW`:
for $m \in (0, 1)$, $\varepsilon > 0$, and $d \in \mathbb{N}$ with
$\hat{W}(\varepsilon m \log(1/m)) / \log(1/m) - 1 \le d$, $m^d (d + 1) \le \varepsilon$. -/
theorem pow_mul_add_one_le_of_hatW {m ε : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε)
    {d : ℕ} (hd : hatW (ε * m * Real.log (1 / m)) / Real.log (1 / m) - 1 ≤ (d : ℝ)) :
    m ^ d * ((d : ℝ) + 1) ≤ ε := by
  have hlog : Real.log m < 0 := Real.log_neg hm.1 hm.2
  have hlog_inv : Real.log (1 / m) = -Real.log m := by rw [one_div, Real.log_inv]
  have hmlog_pos : 0 < -m * Real.log m := by nlinarith [hm.1]
  have hexp1 : Real.exp (-1) = 1 / Real.exp 1 := by rw [Real.exp_neg, one_div]
  set a := ε * m * Real.log (1 / m)
  have ha_eq : a = -ε * m * Real.log m := by simp only [a, hlog_inv]; ring
  rw [← Real.rpow_natCast m d]
  rcases le_or_gt (Real.exp (-1)) a with ha | ha
  · have hexp : 1 / Real.exp 1 ≤ ε * (-m * Real.log m) := by linarith
    have hdiv := (div_le_iff₀ hmlog_pos).mpr hexp
    have hε_ge : -1 / (Real.exp 1 * m * Real.log m) ≤ ε :=
      (by ring : -1 / (Real.exp 1 * m * Real.log m) = 1 / Real.exp 1 / (-m * Real.log m)).trans_le
        hdiv
    exact lambert_bound_of_ge_crit hm hε_ge (d : ℝ)
  · have hmem : a ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)) := ⟨by rw [ha_eq]; nlinarith, ha⟩
    have hexp : ε * (-m * Real.log m) ≤ 1 / Real.exp 1 := by linarith
    have hε_le : ε ≤ -1 / (Real.exp 1 * m * Real.log m) :=
      ((le_div_iff₀ hmlog_pos).mpr hexp).trans_eq (by ring)
    have hratio : hatW a / Real.log (1 / m) =
        Real.lambertWLower (ε * m * Real.log m) / Real.log m := by
      have hneg_a : -a = ε * m * Real.log m := by linarith
      rw [hatW_of_mem_Ioo hmem, hneg_a, hlog_inv, neg_div_neg_eq]
    exact lambert_bound_of_le_crit hm hε hε_le (by linarith)

/-- For any $m \in (0, 1)$ and $\varepsilon \le 0$, the inequality
$\varepsilon \le -1 / (e m \log m)$ holds, yet $\varepsilon < m^x (x + 1)$ for every $x > -1$
(and in particular at $x = \max(0, W_{-1}(\varepsilon m \log m) / \log m - 1) \ge 0$). -/
theorem not_lambert_bound_of_nonpos {m ε : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) (hε : ε ≤ 0) :
    ε ≤ -1 / (Real.exp 1 * m * Real.log m) ∧
      (∀ x : ℝ, -1 < x → ε < m ^ x * (x + 1)) ∧
      ∃ x : ℝ, 0 ≤ x ∧
        Real.lambertWLower (ε * m * Real.log m) / Real.log m - 1 ≤ x ∧
        ε < m ^ x * (x + 1) := by
  have hden : Real.exp 1 * m * Real.log m < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (Real.exp_pos 1) hm.1) (Real.log_neg hm.1 hm.2)
  have hcrit_pos : 0 < -1 / (Real.exp 1 * m * Real.log m) := by
    rw [neg_div]; exact neg_pos.mpr (div_neg_of_pos_of_neg zero_lt_one hden)
  have hall : ∀ x : ℝ, -1 < x → ε < m ^ x * (x + 1) := fun x hx ↦
    lt_of_le_of_lt hε (mul_pos (Real.rpow_pos_of_pos hm.1 x) (by linarith))
  exact ⟨hε.trans hcrit_pos.le, hall,
    ⟨max 0 (Real.lambertWLower (ε * m * Real.log m) / Real.log m - 1),
      le_max_left _ _, le_max_right _ _,
      hall _ (lt_of_lt_of_le (by norm_num) (le_max_left _ _))⟩⟩

/-! ### Chatzigeorgiou lower bound on $W_{-1}$ and upper bounds on $\hat{W}$ -/

/-- Chatzigeorgiou lower bound $-1 - \sqrt{2u} - u \le W_{-1}(-e^{-u-1})$ for $u \ge 0$. -/
theorem lambertWLower_neg_exp_ge_chatzigeorgiou {u : ℝ} (hu : 0 ≤ u) :
    -1 - Real.sqrt (2 * u) - u ≤ Real.lambertWLower (-Real.exp (-u - 1)) := by
  set s := Real.sqrt (2 * u)
  have hquad : 1 + s + u ≤ Real.exp s := by
    have hs_sq : s ^ 2 / 2 = u := by rw [Real.sq_sqrt (by linarith)]; ring
    rw [← hs_sq]
    exact Real.quadratic_le_exp_of_nonneg (Real.sqrt_nonneg (2 * u))
  have hx : -Real.exp (-u - 1) ∈ Set.Ico (-Real.exp (-1)) 0 :=
    ⟨neg_le_neg (Real.exp_le_exp.mpr (by linarith)), neg_lt_zero.mpr (Real.exp_pos _)⟩
  have hw : -1 - s - u ≤ -1 := by linarith [Real.sqrt_nonneg (2 * u)]
  rw [Real.le_lambertWLower_iff hx hw]
  have hmul : (1 + s + u) * Real.exp (-1 - s - u) ≤ Real.exp (-u - 1) := by
    calc
      (1 + s + u) * Real.exp (-1 - s - u) ≤ Real.exp s * Real.exp (-1 - s - u) :=
        mul_le_mul_of_nonneg_right hquad (Real.exp_nonneg _)
      _ = Real.exp (-u - 1) := by rw [← Real.exp_add]; ring_nf
  linarith

/-- Sharp Chatzigeorgiou upper bound $\hat{W}(a) \le \log(1/a) + \sqrt{2(\log(1/a) - 1)}$ for
$a \in (0, e^{-1})$. -/
theorem hatW_le_log_inv_add_sqrt {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (Real.exp (-1))) :
    hatW a ≤ Real.log (1 / a) + Real.sqrt (2 * (Real.log (1 / a) - 1)) := by
  set u := Real.log (1 / a) - 1
  have ha_inv : Real.exp 1 < 1 / a := by
    have h1 : 1 / Real.exp (-1) = Real.exp 1 := by rw [Real.exp_neg, one_div, inv_inv]
    exact h1 ▸ one_div_lt_one_div_of_lt ha.1 ha.2
  have hu : 0 ≤ u := by
    have hlog : 1 < Real.log (1 / a) :=
      (Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1) ha_inv)
    linarith
  have hexp : -Real.exp (-u - 1) = -a := by
    rw [show -u - 1 = -Real.log (1 / a) by simp only [u]; ring, ← eq_exp_neg_log_inv ha.1]
  rw [hatW_of_mem_Ioo ha, ← hexp]
  linarith [lambertWLower_neg_exp_ge_chatzigeorgiou hu]

/-- Upper bound $\hat{W}(a) \le \log(1/a) + \sqrt{2(\log(1/a) - 1)} + 1$ on $(0, e^{-1})$. -/
theorem hatW_le_log_inv_add_sqrt_add_one {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (Real.exp (-1))) :
    hatW a ≤ Real.log (1 / a) + Real.sqrt (2 * (Real.log (1 / a) - 1)) + 1 := by
  linarith [hatW_le_log_inv_add_sqrt ha]

/-! ### Existence of starting schedules and inter-worker delay-decay inequalities -/

private noncomputable def startScheduleStep {d K : ℕ} (lamStar : Fin d → ℝ)
    (m : Fin K → ℝ) (k k' : Fin K) (sk' : ℕ) : ℝ :=
  max (hatW (m k * Real.log (1 / m k)) / Real.log (1 / m k))
      (((k.1 + 1 : ℝ) * m k + 1) / (1 - m k)) +
    hatW ((extEigenvalue lamStar (k.1 + 1) - extEigenvalue lamStar (k.1 + 2)) /
        (12 * (k.1 + 1 : ℝ) * extEigenvalue lamStar k'.1) * (Real.log (1 / m k)) ^ 2) /
      Real.log (1 / m k') +
    (sk' : ℝ)

private noncomputable def startScheduleNat {d K : ℕ} (lamStar : Fin d → ℝ)
    (m : Fin K → ℝ) : ℕ → ℕ
  | 0 => 1
  | j + 1 =>
    if hj : j < K then
      (Finset.univ : Finset (Fin (j + 1))).sup' Finset.univ_nonempty fun i ↦
        Nat.ceil (startScheduleStep lamStar m ⟨j, hj⟩ ⟨i.1, by omega⟩
          (startScheduleNat lamStar m i.1))
    else 1

/-- For every eigenvalue vector `lamStar` and worker rates $m_k \in (0, 1)$, there exists a
monotone starting-round schedule $s : \mathrm{Fin}\,K \to \mathbb{N}$ satisfying
`IsValidStartSchedule lamStar m s` and $1 \le s_k$ for all $k$. -/
theorem exists_isValidStartSchedule {d K : ℕ} (lamStar : Fin d → ℝ) {m : Fin K → ℝ}
    (hm : ∀ k, m k ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ s : Fin K → ℕ, IsValidStartSchedule lamStar m s ∧ Monotone s ∧ ∀ k, 1 ≤ s k := by
  set s : Fin K → ℕ := fun k ↦ startScheduleNat lamStar m k.1
  have hvalid : IsValidStartSchedule lamStar m s := by
    rw [isValidStartSchedule_def]
    refine ⟨fun _ ↦ by simp [s, startScheduleNat], fun k k' hk1 hk' ↦ ?_⟩
    have hj : k.1 < K := k.2
    let i : Fin (k.1 + 1) := ⟨k'.1, Nat.lt_succ_of_le hk'⟩
    have hsup : Nat.ceil (startScheduleStep lamStar m k k' (s k')) ≤ s ⟨k.1 + 1, hk1⟩ := by
      change _ ≤ startScheduleNat lamStar m (k.1 + 1)
      simp only [startScheduleNat, hj, ↓reduceDIte]
      exact Finset.le_sup'
        (f := fun i : Fin (k.1 + 1) ↦ Nat.ceil (startScheduleStep lamStar m ⟨k.1, hj⟩
          ⟨i.1, by omega⟩ (startScheduleNat lamStar m i.1))) (Finset.mem_univ i)
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hsup)
  have hstep_le : ∀ (j : ℕ) (hj1 : j + 1 < K),
      s ⟨j, Nat.lt_of_succ_lt hj1⟩ ≤ s ⟨j + 1, hj1⟩ := by
    intro j hj1
    set k : Fin K := ⟨j, Nat.lt_of_succ_lt hj1⟩
    have hmk := hm k
    have hineq := (isValidStartSchedule_def lamStar m s ▸ hvalid).2 k k hj1 le_rfl
    have hmax_pos : 0 < max (hatW (m k * Real.log (1 / m k)) / Real.log (1 / m k))
        (((k.1 + 1 : ℝ) * m k + 1) / (1 - m k)) :=
      lt_of_lt_of_le (div_pos (by nlinarith [hmk.1]) (sub_pos.mpr hmk.2)) (le_max_right _ _)
    have hhat_pos : 0 <
        hatW ((extEigenvalue lamStar (k.1 + 1) - extEigenvalue lamStar (k.1 + 2)) /
            (12 * (k.1 + 1 : ℝ) * extEigenvalue lamStar k.1) * (Real.log (1 / m k)) ^ 2) /
          Real.log (1 / m k) :=
      div_pos (hatW_pos _) (Real.log_pos (one_lt_one_div hmk.1 hmk.2))
    have hcast : (s k : ℝ) ≤ (s ⟨j + 1, hj1⟩ : ℝ) := by
      have heq : s ⟨k.1 + 1, hj1⟩ = s ⟨j + 1, hj1⟩ := rfl
      rw [heq] at hineq
      linarith
    exact Nat.cast_le.mp hcast
  have hmono : Monotone s := by
    intro a b hab
    have haux : ∀ (n : ℕ) (h : a.1 + n < K), s a ≤ s ⟨a.1 + n, h⟩ := by
      intro n; induction n with
      | zero => intro _; exact le_rfl
      | succ n ih => intro h; exact (ih (Nat.lt_of_succ_lt h)).trans (hstep_le (a.1 + n) h)
    have hn : a.1 + (b.1 - a.1) = b.1 := by omega
    have hb_eq : (⟨a.1 + (b.1 - a.1), hn.symm ▸ b.2⟩ : Fin K) = b := Fin.ext hn
    exact hb_eq ▸ haux (b.1 - a.1) (hn.symm ▸ b.2)
  refine ⟨s, hvalid, hmono, fun k ↦ ?_⟩
  have h0 : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le k.1) k.2
  exact (isValidStartSchedule_def lamStar m s ▸ hvalid).1 h0 ▸ hmono (Nat.zero_le k.1)

/-- Delay-decay bound for worker $2$: if $m_0 \in (0, 1)$, $R > 0$, and $s_1$ satisfies the
two-worker delay inequality, then $3 \le s_1$ and $2 m_0^{s_1 - 1} \le \frac{1}{8} R$. -/
theorem worker_two_delay_decay {m₀ R : ℝ} {s₁ : ℕ}
    (hm₀ : m₀ ∈ Set.Ioo (0 : ℝ) 1) (hR_pos : 0 < R)
    (hs₁ : max (hatW (m₀ * Real.log (1 / m₀)) / Real.log (1 / m₀))
        ((m₀ + 1) / (1 - m₀)) +
      hatW (R / 12 * (Real.log (1 / m₀)) ^ 2) / Real.log (1 / m₀) + 1 ≤ (s₁ : ℝ)) :
    3 ≤ s₁ ∧ 2 * m₀ ^ (s₁ - 1) ≤ (1 / 8 : ℝ) * R := by
  set u := Real.log (1 / m₀)
  have hu : 0 < u := Real.log_pos (one_lt_one_div hm₀.1 hm₀.2)
  have hmax_gt : 1 < max (hatW (m₀ * u) / u) ((m₀ + 1) / (1 - m₀)) :=
    lt_of_lt_of_le ((one_lt_div (by linarith [hm₀.2])).mpr (by linarith [hm₀.1]))
      (le_max_right _ _)
  set α := R / 12 * u ^ 2
  have hα_pos : 0 < α := by positivity
  have hhat_div_pos : 0 < hatW α / u := div_pos (hatW_pos α) hu
  have hs₁_ge : 3 ≤ s₁ := by
    have h2 : 2 < s₁ := by exact_mod_cast (by linarith : (2 : ℝ) < (s₁ : ℝ))
    omega
  refine ⟨hs₁_ge, ?_⟩
  rcases le_or_gt (Real.exp (-1)) α with hα | hα
  · have hm_pow : m₀ ^ (s₁ - 1) ≤ m₀ ^ 2 :=
      pow_le_pow_of_le_one hm₀.1.le hm₀.2.le (by omega)
    have hsq : u ^ 2 * Real.exp (-2 * u) ≤ Real.exp (-1) * Real.exp (-1) := by
      have h2 : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
      exact h2 ▸ sq_mul_exp_neg_two_mul_le hu.le
    have h12 : 12 * Real.exp (-1) ≤ R * u ^ 2 := by
      change Real.exp (-1) ≤ R / 12 * u ^ 2 at hα; linarith
    have hmul : 12 * Real.exp (-1) * Real.exp (-2 * u) ≤
        R * (Real.exp (-1) * Real.exp (-1)) := by
      calc
        12 * Real.exp (-1) * Real.exp (-2 * u) ≤ (R * u ^ 2) * Real.exp (-2 * u) :=
          mul_le_mul_of_nonneg_right h12 (Real.exp_nonneg _)
        _ = R * (u ^ 2 * Real.exp (-2 * u)) := by ring
        _ ≤ R * (Real.exp (-1) * Real.exp (-1)) := mul_le_mul_of_nonneg_left hsq hR_pos.le
    have hm2 : m₀ ^ 2 = Real.exp (-2 * u) := by
      simpa [u] using pow_eq_exp_neg_mul_log_inv hm₀.1 2
    have h12_sq : 12 * m₀ ^ 2 ≤ R * Real.exp (-1) := by rw [hm2]; nlinarith [Real.exp_pos (-1)]
    nlinarith [Real.exp_neg_one_lt_half]
  · set w := hatW α
    have hw_root : w * Real.exp (-w) = R / 12 * u ^ 2 := hatW_mul_exp_neg_hatW ⟨hα_pos, hα.le⟩
    have hexp_w : Real.exp (-w) ≤ R / 12 * u ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right (one_le_hatW α) (Real.exp_nonneg (-w))]
    have hs_sub : 1 + w / u ≤ ((s₁ - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ s₁)]; linarith
    have huw : u + w ≤ ((s₁ - 1 : ℕ) : ℝ) * u := by
      have hmul := mul_le_mul_of_nonneg_right hs_sub hu.le
      have hlhs : (1 + w / u) * u = u + w := by field_simp
      linarith
    have hm_pow : m₀ ^ (s₁ - 1) ≤ Real.exp (-u) * Real.exp (-w) := by
      rw [pow_eq_exp_neg_mul_log_inv hm₀.1 (s₁ - 1), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hu2_exp : u ^ 2 * Real.exp (-u) ≤ 4 * Real.exp (-2) := by
      have hhalf := sq_mul_exp_neg_two_mul_le (t := u / 2) (by positivity)
      rw [show -2 * (u / 2) = -u by ring] at hhalf; linarith
    have hexp2 : Real.exp (-2) ≤ 4 / 25 := by
      have he1 : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have he2 : (25 / 4 : ℝ) < Real.exp 2 := by
        have hmul := mul_lt_mul'' he1 he1 (by norm_num) (by norm_num)
        rw [← Real.exp_add] at hmul; norm_num at hmul ⊢; exact hmul
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]; linarith
    have hprod : m₀ ^ (s₁ - 1) ≤ (R / 3) * Real.exp (-2) := by
      calc
        m₀ ^ (s₁ - 1) ≤ Real.exp (-u) * Real.exp (-w) := hm_pow
        _ ≤ Real.exp (-u) * (R / 12 * u ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_w (Real.exp_nonneg _)
        _ = (R / 12) * (u ^ 2 * Real.exp (-u)) := by ring
        _ ≤ (R / 12) * (4 * Real.exp (-2)) := mul_le_mul_of_nonneg_left hu2_exp (by positivity)
        _ = (R / 3) * Real.exp (-2) := by ring
    nlinarith

private lemma add_mul_exp_neg_le {w z c : ℝ} (hw : 1 ≤ w) (hc : 0 ≤ c) (hwz : w ≤ z) :
    (z + c) * Real.exp (-z) ≤ (w + c) * Real.exp (-w) := by
  have hmul : z + c ≤ (w + c) * Real.exp (z - w) :=
    (by nlinarith : z + c ≤ (w + c) * (z - w + 1)).trans
      (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (z - w)) (by linarith))
  calc
    (z + c) * Real.exp (-z) ≤ (w + c) * Real.exp (z - w) * Real.exp (-z) :=
      mul_le_mul_of_nonneg_right hmul (Real.exp_nonneg _)
    _ = (w + c) * Real.exp (-w) := by rw [mul_assoc, ← Real.exp_add]; ring_nf

private lemma log_inv_lt_seven_tenths {m : ℝ} (hm : m ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    Real.log (1 / m) < 7 / 10 := by
  have hm_pos : 0 < m := by linarith [hm.1]
  have hlt2 : 1 / m < 2 := (div_lt_iff₀ hm_pos).mpr (by linarith [hm.1])
  exact (Real.log_lt_log (one_div_pos.mpr hm_pos) hlt2).trans
    (lt_trans Real.log_two_lt_d9 (by norm_num))

private lemma delay_gap_bounds {Ak q : ℝ} {dAfter s sNext : ℕ}
    (hdAfter : (dAfter : ℝ) ≤ Ak) (hq : 0 < q) (hs : Ak + q + (s : ℝ) ≤ (sNext : ℝ)) :
    s + dAfter + 1 ≤ sNext ∧ q ≤ ((sNext - dAfter - s : ℕ) : ℝ) := by
  have hlt_nat : dAfter + s < sNext := by
    exact_mod_cast (by linarith : (dAfter : ℝ) + (s : ℝ) < (sNext : ℝ))
  refine ⟨by omega, ?_⟩
  have hcast : ((sNext - dAfter - s : ℕ) : ℝ) = (sNext : ℝ) - (dAfter : ℝ) - (s : ℝ) := by
    rw [show sNext - dAfter - s = sNext - (dAfter + s) by omega,
      Nat.cast_sub (by omega : dAfter + s ≤ sNext), Nat.cast_add]
    ring
  linarith

/-- Delay-decay bounds for higher-index workers $k_{\mathrm{Tex}} \ge 2$: establishes the
post-delay step threshold `dAfter` properties and the simultaneous error decay bounds for
worker $1$ and intermediate workers $k'$ with $1 / 2 < m_{k'} \le m_k < 1$. -/
theorem higher_worker_delay_decay {kTex : ℕ} (hkTex : 2 ≤ kTex)
    {mk R : ℝ} (hmk : mk ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hR_pos : 0 < R) (hR_le : R ≤ 1 / (kTex : ℝ))
    {sNext : ℕ} :
    let uk := Real.log (1 / mk)
    let Ak := max (hatW (mk * uk) / uk) (((kTex : ℝ) * mk + 1) / (1 - mk))
    let dAfter := Nat.floor Ak
    (dAfter < sNext →
      ((kTex + 1 : ℝ) * mk / (1 - mk) ≤ (dAfter : ℝ) ∧
        mk ^ dAfter * ((dAfter : ℝ) + 1) ≤ 1)) ∧
    (∀ {m₀ : ℝ} {s₀ : ℕ}, m₀ ∈ Set.Ioc (0 : ℝ) mk →
      Ak + hatW (R / 12 * uk ^ 2) / Real.log (1 / m₀) + (s₀ : ℝ) ≤ (sNext : ℝ) →
      s₀ + dAfter + 1 ≤ sNext ∧
        (∀ d : ℕ, sNext - dAfter - s₀ ≤ d → 2 * m₀ ^ d ≤ (2 / 5 : ℝ) * R) ∧
        (1 / (Real.exp 1 * mk * uk)) * (2 * m₀ ^ (sNext - dAfter - s₀)) ≤ (1 / 2 : ℝ) * R) ∧
    (∀ {mkp : ℝ} {skp : ℕ}, mkp ∈ Set.Ioc (1 / 2 : ℝ) mk →
      Ak + hatW (R / 12 * uk ^ 2) / Real.log (1 / mkp) + (skp : ℝ) ≤ (sNext : ℝ) →
      skp + dAfter + 1 ≤ sNext ∧
        (∀ d : ℕ, sNext - dAfter - skp ≤ d →
          6 * ((d : ℝ) + 1) * mkp ^ d ≤ (2 / 5 : ℝ) * R) ∧
        (1 / (Real.exp 1 * mk * uk)) *
          (6 * ((sNext - dAfter - skp : ℕ) + 1 : ℝ) * mkp ^ (sNext - dAfter - skp)) ≤
            (1 / 2 : ℝ) * R) := by
  intro uk Ak dAfter
  have hmk_pos : 0 < mk := by linarith [hmk.1]
  have huk_pos : 0 < uk := Real.log_pos (one_lt_one_div hmk_pos hmk.2)
  have huk_lt : uk < 7 / 10 := log_inv_lt_seven_tenths hmk
  have huk_sq : uk ^ 2 < 49 / 100 := by nlinarith
  have hdAfter_le : (dAfter : ℝ) ≤ Ak :=
    Nat.floor_le (le_trans (div_pos (by positivity) (sub_pos.mpr hmk.2)).le (le_max_right _ _))
  have hAk_sub_lt : Ak - 1 < (dAfter : ℝ) := Nat.sub_one_lt_floor Ak
  have hR_half : R ≤ 1 / 2 :=
    hR_le.trans (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hkTex))
  set α := R / 12 * uk ^ 2
  have hα_pos : 0 < α := by positivity
  have hα_bound : α ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)) ∧ 5 < hatW α := by
    have hα_lt_num : α < 1 / 30 := by change R / 12 * uk ^ 2 < 1 / 30; nlinarith
    have he1 : Real.exp 1 < 68 / 25 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he5 : Real.exp 5 < 150 := by
      have hpow := pow_lt_pow_left₀ he1 (Real.exp_nonneg 1) (by omega : 5 ≠ 0)
      have heq : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      exact lt_trans (heq ▸ hpow) (by norm_num)
    have hexp5 : (1 / 30 : ℝ) < 5 * Real.exp (-5) := by
      rw [Real.exp_neg]
      have hinv := (one_div (150 : ℝ)) ▸ inv_strictAnti₀ (Real.exp_pos 5) he5
      linarith
    exact lt_hatW_of_lt_mul_exp_neg (by norm_num) hα_pos (lt_trans hα_lt_num hexp5)
  set w := hatW α
  have hw_gt : 5 < w := hα_bound.2
  have hw_pos : 0 < w := by linarith
  have hexp_w_eq : Real.exp (-w) = R * uk ^ 2 / (12 * w) := by
    apply eq_div_of_mul_eq (by positivity)
    have hw_root := hatW_mul_exp_neg_hatW ⟨hα_pos, hα_bound.1.2.le⟩
    change w * Real.exp (-w) = R / 12 * uk ^ 2 at hw_root; linarith
  have hemk : (27 / 20 : ℝ) < Real.exp 1 * mk := by
    nlinarith [lt_trans (by norm_num : (27 / 10 : ℝ) < 2.7182818283) Real.exp_one_gt_d9, hmk.1]
  refine ⟨imp_intro ⟨?_, ?_⟩, ?_, ?_⟩
  · have hid : (kTex + 1 : ℝ) * mk / (1 - mk) = ((kTex : ℝ) * mk + 1) / (1 - mk) - 1 := by
      have hne : 1 - mk ≠ 0 := (sub_pos.mpr hmk.2).ne'; field_simp; ring
    linarith [le_max_right (hatW (mk * uk) / uk) (((kTex : ℝ) * mk + 1) / (1 - mk))]
  · refine pow_mul_add_one_le_of_hatW ⟨hmk_pos, hmk.2⟩ zero_lt_one ?_
    rw [one_mul]; linarith [le_max_left (hatW (mk * uk) / uk) (((kTex : ℝ) * mk + 1) / (1 - mk))]
  · intro m₀ s₀ hm₀ hs₀
    have hm₀_lt : m₀ < 1 := lt_of_le_of_lt hm₀.2 hmk.2
    set u₀ := Real.log (1 / m₀)
    have hu₀_pos : 0 < u₀ := Real.log_pos (one_lt_one_div hm₀.1 hm₀_lt)
    obtain ⟨hs_nat, hd₀_ge⟩ := delay_gap_bounds hdAfter_le (div_pos hw_pos hu₀_pos) hs₀
    set d₀ := sNext - dAfter - s₀
    have hm₀_d₀ : m₀ ^ d₀ ≤ R * uk ^ 2 / (12 * w) := by
      have hwu : w ≤ (d₀ : ℝ) * u₀ := (div_le_iff₀ hu₀_pos).mp hd₀_ge
      rw [pow_eq_exp_neg_mul_log_inv hm₀.1 d₀, ← hexp_w_eq]
      exact Real.exp_le_exp.mpr (by linarith)
    have h2_d₀ : 2 * m₀ ^ d₀ ≤ R * uk ^ 2 / 30 := by
      linarith [div_le_div_of_nonneg_left (show 0 ≤ R * uk ^ 2 by positivity)
        (by positivity : (0 : ℝ) < 60) (by linarith : (60 : ℝ) ≤ 12 * w)]
    refine ⟨hs_nat, fun d hd ↦ ?_, ?_⟩
    · have hmon : m₀ ^ d ≤ m₀ ^ d₀ := pow_le_pow_of_le_one hm₀.1.le hm₀_lt.le hd
      nlinarith
    · have hmul := mul_le_mul_of_nonneg_left h2_d₀
        (by positivity : 0 ≤ 1 / (Real.exp 1 * mk * uk))
      rw [show (1 / (Real.exp 1 * mk * uk)) * (R * uk ^ 2 / 30) =
          R * uk / (30 * (Real.exp 1 * mk)) by field_simp] at hmul
      exact hmul.trans ((div_le_iff₀ (by positivity)).mpr (by nlinarith))
  · intro mkp skp hmkp hskp
    have hmkp_pos : 0 < mkp := by linarith [hmkp.1]
    have hmkp_lt : mkp < 1 := lt_of_le_of_lt hmkp.2 hmk.2
    set ukp := Real.log (1 / mkp)
    have hukp_pos : 0 < ukp := Real.log_pos (one_lt_one_div hmkp_pos hmkp_lt)
    have huk_le_ukp : uk ≤ ukp :=
      Real.log_le_log (one_div_pos.mpr hmk_pos) (one_div_le_one_div_of_le hmkp_pos hmkp.2)
    have hukp_lt : ukp < 7 / 10 := log_inv_lt_seven_tenths ⟨hmkp.1, hmkp_lt⟩
    obtain ⟨hs_nat, hdkp_ge⟩ := delay_gap_bounds hdAfter_le (div_pos hw_pos hukp_pos) hskp
    set dkp := sNext - dAfter - skp
    have hmaster : ∀ d : ℕ, dkp ≤ d →
        6 * ((d : ℝ) + 1) * mkp ^ d ≤ (R / 2) * uk * (1 + ukp / w) := by
      intro d hd
      set z := (d : ℝ) * ukp
      have hstep := add_mul_exp_neg_le (by linarith : 1 ≤ w) hukp_pos.le
        ((div_le_iff₀ hukp_pos).mp (hdkp_ge.trans (Nat.cast_le.mpr hd)))
      have hlhs : 6 * ((d : ℝ) + 1) * mkp ^ d * ukp = 6 * ((z + ukp) * Real.exp (-z)) := by
        rw [pow_eq_exp_neg_mul_log_inv hmkp_pos d]; simp only [ukp, z]; ring
      have hrhs : 6 * ((w + ukp) * Real.exp (-w)) = (R / 2) * uk ^ 2 * (1 + ukp / w) := by
        rw [hexp_w_eq]; field_simp; ring
      have hmul_ukp : 6 * ((d : ℝ) + 1) * mkp ^ d * ukp ≤
          (R / 2) * uk * (1 + ukp / w) * ukp := by
        calc
          6 * ((d : ℝ) + 1) * mkp ^ d * ukp = 6 * ((z + ukp) * Real.exp (-z)) := hlhs
          _ ≤ 6 * ((w + ukp) * Real.exp (-w)) := by linarith
          _ = (R / 2) * uk * (1 + ukp / w) * uk := by rw [hrhs]; ring
          _ ≤ (R / 2) * uk * (1 + ukp / w) * ukp :=
            mul_le_mul_of_nonneg_left huk_le_ukp (by positivity)
      exact le_of_mul_le_mul_right hmul_ukp hukp_pos
    have hratio_lt : 1 + ukp / w < 57 / 50 := by
      linarith [(div_lt_iff₀ hw_pos).mpr (by linarith : ukp < (7 / 10) / 5 * w)]
    refine ⟨hs_nat, fun d hd ↦ ?_, ?_⟩
    · nlinarith [hmaster d hd, mul_lt_mul'' huk_lt hratio_lt huk_pos.le (by positivity)]
    · have hmul := mul_le_mul_of_nonneg_left (hmaster dkp le_rfl)
        (by positivity : 0 ≤ 1 / (Real.exp 1 * mk * uk))
      rw [show (1 / (Real.exp 1 * mk * uk)) * ((R / 2) * uk * (1 + ukp / w)) =
          (R / 2) * ((1 + ukp / w) / (Real.exp 1 * mk)) by field_simp] at hmul
      nlinarith [(div_le_one (by positivity)).mpr (by linarith : 1 + ukp / w ≤ Real.exp 1 * mk)]

end Papers.arxiv_2502_17615
