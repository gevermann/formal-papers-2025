module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pitchayut Saengrungkongka, "On
   $t$-intersecting Families of Spanning Trees", arXiv:2507.18629 (v1),
   https://arxiv.org/abs/2507.18629v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18629.SpreadPreliminaries

/-!
# Density Boost Lemma

This module formalizes Section 3 of Pitchayut Saengrungkongka, *"On $t$-intersecting Families
of Spanning Trees"* (`arXiv:2507.18629v1`):

1. **Canonical density-boost parameter**: `Papers.arxiv_2507_18629.densityBoostDelta`
   defines an explicit parameter $\delta(\varepsilon) \in (0, 1 / 200)$ satisfying
   $64 \delta (1 - \log \delta) < \min(\varepsilon, 1)$ and
   $12 \delta (1 - \log \delta) < \min(\varepsilon / 4, 1)$ for every $\varepsilon > 0$.
2. **Density boost**: `Papers.arxiv_2507_18629.density_boost_core`,
   `Papers.arxiv_2507_18629.density_boost_of_delta`, and
   `Papers.arxiv_2507_18629.exists_density_boost` extract a subset $X$ of cardinality
   $t - \lceil n^{1 - \delta} \rceil$ with
   $|\mathcal{A}[X]| \ge e^{-\varepsilon t} |\mathcal{A}|$.

## Main declarations

- `Papers.arxiv_2507_18629.exp_one_lt_three`, `Papers.arxiv_2507_18629.half_lt_log_two`,
  `Papers.arxiv_2507_18629.rpow_le_one_div_thousand_of_half_lt`,
  `Papers.arxiv_2507_18629.mul_one_add_log_div_lt`,
  `Papers.arxiv_2507_18629.exp_one_mul_lt_ceil_succ_mul_rpow`,
  `Papers.arxiv_2507_18629.maxDegreeAt_pos_of_nonempty_sized`
- `Papers.arxiv_2507_18629.densityBoostDelta`,
  `Papers.arxiv_2507_18629.densityBoostDelta_def`,
  `Papers.arxiv_2507_18629.densityBoostDelta_pos`,
  `Papers.arxiv_2507_18629.densityBoostDelta_lt`,
  `Papers.arxiv_2507_18629.densityBoostDelta_mul_one_sub_log_lt`,
  `Papers.arxiv_2507_18629.twelve_mul_densityBoostDelta_mul_one_sub_log_lt`
- `Papers.arxiv_2507_18629.density_boost_core`,
  `Papers.arxiv_2507_18629.density_boost_of_delta`,
  `Papers.arxiv_2507_18629.exists_density_boost`

## Source correspondence

From `tree_paper_O_n_.tex` (`arXiv:2507.18629v1`, Section 3):

- `\label{sec:density_boost}`, `\label{lem:density_boost}`:
  `Papers.arxiv_2507_18629.densityBoostDelta`,
  `Papers.arxiv_2507_18629.density_boost_core`,
  `Papers.arxiv_2507_18629.density_boost_of_delta`,
  `Papers.arxiv_2507_18629.exists_density_boost`.

## Formalization Notes

- **Section 3 (`\label{lem:density_boost}`, line 384 of `arXiv:2507.18629v1`)**: Averaging over
  $\mathcal{U} \subseteq \binom{[N]}{n}$ yields $d_t(\mathcal{U}) \ge \binom{n}{t} / \binom{N}{t}$
  rather than $n^{-t}$. Maximizing $r^{2 \delta |S|} |\mathcal{A}[S]|$ directly avoids any lower
  bound on $d_t(\mathcal{U})$, and requiring $t \le n$ ensures $c_t(\mathcal{U}) \ge 1$.
-/

public section

namespace Papers.arxiv_2507_18629

open Finset

/-! ### 1. Elementary Real Estimates and Canonical `densityBoostDelta` -/

section DensityBoostDelta

/-- Elementary upper bound `Real.exp 1 < 3`. -/
theorem exp_one_lt_three : Real.exp 1 < 3 := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
  have h2 : (5 / 6 : ℝ) ^ 6 ≤ Real.exp (-(1 / 6 : ℝ)) ^ 6 := pow_le_pow_left₀ (by positivity) h1 6
  rw [← Real.exp_nat_mul, show (6 : ℕ) * -(1 / 6 : ℝ) = -1 by norm_num, Real.exp_neg] at h2
  have hlt : (1 / 3 : ℝ) < (Real.exp 1)⁻¹ := lt_of_lt_of_le (by norm_num) h2
  have hmul := mul_lt_mul_of_pos_right hlt (Real.exp_pos 1)
  rw [inv_mul_cancel₀ (Real.exp_pos 1).ne'] at hmul; linarith

/-- Elementary lower bound `1 / 2 < Real.log 2`. -/
theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  have h2 : (3 / 4 : ℝ) ^ 2 ≤ Real.exp (-(1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [← Real.exp_nat_mul, show (2 : ℕ) * -(1 / 4 : ℝ) = -(1 / 2 : ℝ) by norm_num,
    Real.exp_neg] at h2
  have hexp_pos : 0 < Real.exp (1 / 2) := Real.exp_pos _
  have hlt : (1 / 2 : ℝ) < (Real.exp (1 / 2))⁻¹ := lt_of_lt_of_le (by norm_num) h2
  have hmul := mul_lt_mul_of_pos_right hlt hexp_pos
  rw [inv_mul_cancel₀ hexp_pos.ne'] at hmul
  simpa using Real.log_lt_log hexp_pos (show Real.exp (1 / 2) < 2 by linarith)

private lemma mul_log_div_le_of_le {x y A : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hyA : Real.exp 1 * y ≤ A) : x * Real.log (A / x) ≤ y * Real.log (A / y) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hA : 0 < A := lt_of_lt_of_le (mul_pos (Real.exp_pos 1) hy) hyA
  have hlog_yx : x * Real.log (y / x) ≤ y - x := by
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hy hx)) hx.le
    linarith [show x * (y / x - 1) = y - x by field_simp]
  have h1_le_log : 1 ≤ Real.log (A / y) := by
    simpa using Real.log_le_log (Real.exp_pos 1) ((le_div_iff₀ hy).mpr hyA)
  rw [show A / x = (A / y) * (y / x) by field_simp,
    Real.log_mul (div_pos hA hy).ne' (div_pos hy hx).ne']
  nlinarith

private lemma choose_lt_exp_of_sub_le {s t m₀ : ℕ} {β γ ε' : ℝ}
    (hm₀ : m₀ < t) (hβ_pos : 0 < β) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 + β) (hε'_pos : 0 < ε')
    (hs_le : (s : ℝ) ≤ (1 + β) * (t : ℝ)) (hsub : β * (t : ℝ) + (m₀ : ℝ) ≤ γ * (t : ℝ))
    (hent : γ * (1 + Real.log ((1 + β) / γ)) < ε') :
    (s.choose (t - m₀) : ℝ) < Real.exp (ε' * (t : ℝ)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hst : s < t - m₀
  · rw [Nat.choose_eq_zero_of_lt hst, Nat.cast_zero]; exact Real.exp_pos _
  · push Not at hst
    rcases eq_or_lt_of_le hst with rfl | hlt
    · rw [Nat.choose_self, Nat.cast_one, ← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (mul_pos hε'_pos ht_pos)
    · set k : ℕ := s - (t - m₀)
      have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega : 1 ≤ k)
      have hk_cast : (k : ℝ) = (s : ℝ) - (t : ℝ) + (m₀ : ℝ) := by
        have h3 : ((k + t : ℕ) : ℝ) = ((s + m₀ : ℕ) : ℝ) := by
          exact_mod_cast (by omega : k + t = s + m₀)
        push_cast at h3; linarith
      set A : ℝ := Real.exp 1 * (1 + β) * (t : ℝ)
      have hsA : Real.exp 1 * (s : ℝ) ≤ A := by dsimp only [A]; nlinarith [(Real.exp_pos 1).le]
      have hchoose : (s.choose (t - m₀) : ℝ) ≤ (A / (k : ℝ)) ^ k := by
        rw [← Nat.choose_symm hst]
        exact (choose_le_exp_mul_div_pow (Nat.sub_le s _)).trans
          (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hsA hk_real_pos.le) k)
      have hpow_eq : (A / (k : ℝ)) ^ k = Real.exp ((k : ℝ) * Real.log (A / (k : ℝ))) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (div_pos (by positivity) hk_real_pos),
          mul_comm]
      have hyA : Real.exp 1 * (γ * (t : ℝ)) ≤ A := by
        dsimp only [A]; rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hγ_le ht_pos.le)
          (Real.exp_pos 1).le
      have hmono := mul_log_div_le_of_le hk_real_pos (by linarith : (k : ℝ) ≤ γ * (t : ℝ)) hyA
      rw [show A / (γ * (t : ℝ)) = Real.exp 1 * ((1 + β) / γ) by dsimp only [A]; field_simp,
        Real.log_mul (Real.exp_pos 1).ne' (div_pos (by linarith) hγ_pos).ne',
        Real.log_exp] at hmono
      exact hchoose.trans_lt (hpow_eq ▸ Real.exp_lt_exp.mpr (by nlinarith))

/-- For `1000 ≤ n`, `n ^ (1 / 2) < r`, and `p ≤ -2`, we have `r ^ p ≤ 1 / 1000`. -/
theorem rpow_le_one_div_thousand_of_half_lt {n : ℕ} {r p : ℝ}
    (hn : 1000 ≤ n) (hr : (n : ℝ) ^ (1 / 2 : ℝ) < r) (hp : p ≤ -2) : r ^ p ≤ 1 / 1000 := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hr_one : 1 < r := (Real.one_lt_rpow hn1 (by norm_num)).trans hr
  calc r ^ p ≤ r ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr_one.le hp
    _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (-2 : ℝ) := by
        rw [Real.rpow_neg (zero_lt_one.trans hr_one).le, Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity) hr.le (by norm_num))
    _ = (n : ℝ)⁻¹ := by
        rw [← Real.rpow_mul (zero_lt_one.trans hn1).le,
          show (1 / 2 : ℝ) * (-2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    _ ≤ 1 / 1000 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hn)

/-- Entropy comparison estimate `c * δ * (1 + log ((1 + b * δ) / (c * δ))) < c * δ * (1 - log δ)`
when `0 < δ`, `0 < c`, `0 ≤ b`, and `1 + b * δ < c`. -/
theorem mul_one_add_log_div_lt {δ : ℝ} (hδ : 0 < δ) (b c : ℝ) (hc : 0 < c)
    (hb : 0 ≤ b) (hbc : 1 + b * δ < c) :
    c * δ * (1 + Real.log ((1 + b * δ) / (c * δ))) < c * δ * (1 - Real.log δ) := by
  have hdiv : (1 + b * δ) / (c * δ) < δ⁻¹ := by
    rw [show (1 + b * δ) / (c * δ) = ((1 + b * δ) / c) * δ⁻¹ by ring]
    simpa only [one_mul] using mul_lt_mul_of_pos_right ((div_lt_one hc).mpr hbc) (inv_pos.mpr hδ)
  have hlog : Real.log ((1 + b * δ) / (c * δ)) < -Real.log δ := by
    rw [← Real.log_inv]; exact Real.log_lt_log (by positivity) hdiv
  exact mul_lt_mul_of_pos_left (by linarith) (mul_pos hc hδ)

/-- Power-balance inequality `e * x < (⌈x ^ (1 - c)⌉₊ + 1) * r ^ α_wt` from `x ^ p < r` and
`e < x ^ (p * α_wt - c)`. -/
theorem exp_one_mul_lt_ceil_succ_mul_rpow {x r c p α_wt : ℝ}
    (hx : 0 < x) (hα : 0 < α_wt) (hxr : x ^ p < r) (he : Real.exp 1 < x ^ (p * α_wt - c)) :
    Real.exp 1 * x < ((⌈x ^ (1 - c)⌉₊ + 1 : ℕ) : ℝ) * r ^ α_wt := by
  have hm : x ^ (1 - c) < ((⌈x ^ (1 - c)⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.le_ceil (x ^ (1 - c))]
  have hrp : x ^ (p * α_wt) < r ^ α_wt :=
    (Real.rpow_mul hx.le p α_wt).symm ▸ Real.rpow_lt_rpow (Real.rpow_nonneg hx.le p) hxr hα
  calc Real.exp 1 * x < x ^ (p * α_wt - c) * x ^ (1 : ℝ) := by
        rw [Real.rpow_one]; exact mul_lt_mul_of_pos_right he hx
    _ = x ^ (1 - c) * x ^ (p * α_wt) := by
        rw [← Real.rpow_add hx, ← Real.rpow_add hx]; congr 1; ring
    _ < ((⌈x ^ (1 - c)⌉₊ + 1 : ℕ) : ℝ) * r ^ α_wt :=
        mul_lt_mul'' hm hrp (by positivity) (by positivity)

/-- Canonical positive exponent parameter `δ(ε) = exp(-(256 / min ε 1 + 12))` for the
density boost and strong spread approximation lemmas. -/
noncomputable def densityBoostDelta (ε : ℝ) : ℝ := Real.exp (-(256 / min ε 1 + 12))

/-- Definitional unfolding of `Papers.arxiv_2507_18629.densityBoostDelta`. -/
theorem densityBoostDelta_def (ε : ℝ) :
    densityBoostDelta ε = Real.exp (-(256 / min ε 1 + 12)) := by rfl

/-- `Papers.arxiv_2507_18629.densityBoostDelta ε` is strictly positive for every `ε : ℝ`. -/
theorem densityBoostDelta_pos (ε : ℝ) : 0 < densityBoostDelta ε := by
  rw [densityBoostDelta_def]; exact Real.exp_pos _

/-- For every `ε > 0`, `Papers.arxiv_2507_18629.densityBoostDelta ε < 1 / 200`. -/
theorem densityBoostDelta_lt {ε : ℝ} (hε : 0 < ε) : densityBoostDelta ε < 1 / 200 := by
  rw [densityBoostDelta_def]
  set M : ℝ := 256 / min ε 1 + 12
  have hdiv_ge : 256 ≤ 256 / min ε 1 :=
    (le_div_iff₀ (lt_min hε zero_lt_one)).mpr (by linarith [min_le_right ε 1])
  have hM_ge : 268 ≤ M := by dsimp only [M]; linarith
  have h2 : (M / 2 + 1) ^ 2 ≤ Real.exp M := by
    calc (M / 2 + 1) ^ 2 ≤ Real.exp (M / 2) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp (M / 2)) 2
      _ = Real.exp M := by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [Real.exp_neg]
  exact (inv_lt_comm₀ (Real.exp_pos M) (by norm_num)).mpr (by nlinarith)

/-- Entropy-type upper bound on `densityBoostDelta`: for every `ε > 0`,
`64 * densityBoostDelta ε * (1 - log (densityBoostDelta ε)) < min ε 1`. -/
theorem densityBoostDelta_mul_one_sub_log_lt {ε : ℝ} (hε : 0 < ε) :
    64 * densityBoostDelta ε * (1 - Real.log (densityBoostDelta ε)) < min ε 1 := by
  rw [densityBoostDelta_def]
  set ε₀ : ℝ := min ε 1
  set M : ℝ := 256 / ε₀ + 12
  have hε₀_pos : 0 < ε₀ := lt_min hε zero_lt_one
  have hM_pos : 0 < M := by positivity
  have h2 : (M / 2 + 1) ^ 2 ≤ Real.exp M := by
    calc (M / 2 + 1) ^ 2 ≤ Real.exp (M / 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (M / 2)) 2
      _ = Real.exp M := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hprod : Real.exp (-M) * (1 - Real.log (Real.exp (-M))) < 4 / M := by
    rw [Real.log_exp (-M), show 1 - -M = 1 + M by ring, Real.exp_neg, ← div_eq_inv_mul,
      div_lt_div_iff₀ (Real.exp_pos M) hM_pos]
    nlinarith
  have h4M : 4 / M < ε₀ / 64 := by
    rw [div_lt_div_iff₀ hM_pos (by norm_num : (0 : ℝ) < 64)]
    linarith [(div_lt_iff₀ hε₀_pos).mp (show 256 / ε₀ < M by dsimp only [M]; linarith)]
  linarith

/-- For every `ε > 0`,
`12 * densityBoostDelta ε * (1 - log (densityBoostDelta ε)) < min (ε / 4) 1`. -/
theorem twelve_mul_densityBoostDelta_mul_one_sub_log_lt {ε : ℝ} (hε : 0 < ε) :
    12 * densityBoostDelta ε * (1 - Real.log (densityBoostDelta ε)) < min (ε / 4) 1 := by
  have h64 := densityBoostDelta_mul_one_sub_log_lt hε
  have hδ_pos := densityBoostDelta_pos ε
  have hlog_neg := Real.log_neg hδ_pos ((densityBoostDelta_lt hε).trans (by norm_num))
  have hprod_pos : 0 < densityBoostDelta ε * (1 - Real.log (densityBoostDelta ε)) :=
    mul_pos hδ_pos (by linarith)
  exact lt_min (by linarith [min_le_left ε 1]) (by linarith [min_le_right ε 1])

end DensityBoostDelta

/-! ### 2. Core Density Boost Engine and Density Boost Lemma -/

section DensityBoost

/-- For any nonempty `n`-uniform family `𝒰` with `t ≤ n`, the maximum `t`-degree satisfies
`1 ≤ 𝒰.maxDegreeAt t`. -/
theorem maxDegreeAt_pos_of_nonempty_sized {α : Type*} [Fintype α] [DecidableEq α]
    {n t : ℕ} {𝒰 : Finset (Finset α)}
    (h𝒰_ne : 𝒰.Nonempty) (h𝒰_sz : (𝒰 : Set (Finset α)).Sized n) (htn : t ≤ n) :
    1 ≤ 𝒰.maxDegreeAt t := by
  obtain ⟨U₀, hU₀⟩ := h𝒰_ne
  obtain ⟨T₀, hT₀U₀, hT₀c⟩ := exists_subset_card_eq (h𝒰_sz hU₀ ▸ htn)
  exact (Nat.succ_le_of_lt (card_pos.mpr ⟨U₀, mem_starAt.mpr ⟨hU₀, hT₀U₀⟩⟩)).trans
    (card_starAt_le_maxDegreeAt 𝒰 hT₀c)

private lemma double_count_powersetCard_inter {α : Type*} [DecidableEq α]
    (𝒜 : Finset (Finset α)) (S : Finset α) (t' : ℕ) :
    ∑ F ∈ 𝒜, #((F ∩ S).powersetCard t') = ∑ X ∈ S.powersetCard t', #(𝒜.starAt X) := by
  have hlhs : ∀ F : Finset α,
      #((F ∩ S).powersetCard t') = ∑ X ∈ S.powersetCard t', if X ⊆ F then 1 else 0 := fun F ↦ by
    rw [← card_filter]; congr 1; ext X
    simp only [mem_powersetCard, mem_filter, subset_inter_iff]; tauto
  simp_rw [hlhs]; rw [sum_comm]
  exact sum_congr rfl fun X _ ↦ by rw [starAt_def, card_filter]

/-- Parameterized core density boost estimate: maximizes `r ^ (α_wt * |X|) * |𝒜[X]|` and
extracts a subset `X` of cardinality `t - m₀` with `exp(-ε' * t) * |𝒜| ≤ |𝒜[X]|` under
explicit numeric threshold hypotheses. -/
theorem density_boost_core {α : Type*} [Fintype α] [DecidableEq α]
    {n t m₀ : ℕ} {r α_wt β γ ε' : ℝ} {𝒰 𝒜 : Finset (Finset α)}
    (h𝒰_ne : 𝒰.Nonempty) (h𝒰_sz : (𝒰 : Set (Finset α)).Sized n) (h𝒰_sp : IsRTSpread r t 𝒰)
    (h𝒜_sub : 𝒜 ⊆ 𝒰) (h𝒜_int : (𝒜 : Set (Finset α)).IsTIntersecting t)
    (h𝒜_card : (1 / 1000 : ℝ) * (𝒰.maxDegreeAt t : ℝ) ≤ (#𝒜 : ℝ))
    (htn : t ≤ n) (hm₀ : m₀ < t) (hr_one : 1 < r) (hα_lt : α_wt < 1)
    (hβ_pos : 0 < β) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 + β) (hε'_pos : 0 < ε')
    (hc1 : r ^ ((α_wt * (1 + β) - β) * (t : ℝ)) ≤ 1 / 1000)
    (hc2 : β * (t : ℝ) + (m₀ : ℝ) ≤ γ * (t : ℝ))
    (hc3 : γ * (1 + Real.log ((1 + β) / γ)) < ε')
    (hc4 : Real.exp 1 * (n : ℝ) < ((m₀ + 1 : ℕ) : ℝ) * r ^ α_wt) :
    ∃ X : Finset α,
      #X = t - m₀ ∧ Real.exp (-ε' * (t : ℝ)) * (#𝒜 : ℝ) ≤ (#(𝒜.starAt X) : ℝ) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr_one
  have hΔ_pos : (0 : ℝ) < (𝒰.maxDegreeAt t : ℝ) :=
    Nat.cast_pos.mpr (maxDegreeAt_pos_of_nonempty_sized h𝒰_ne h𝒰_sz htn)
  have h𝒜_pos : (0 : ℝ) < (#𝒜 : ℝ) := lt_of_lt_of_le (by positivity) h𝒜_card
  let score : Finset α → ℝ := fun X ↦ r ^ (α_wt * (#X : ℝ)) * (#(𝒜.starAt X) : ℝ)
  obtain ⟨S, -, hS_max⟩ := exists_max_image (Finset.univ : Finset α).powerset score
    ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  have hS_ge_empty : (#𝒜 : ℝ) ≤ score S := by
    simpa [score] using hS_max ∅ (mem_powerset.mpr (empty_subset _))
  have hS_star_pos : (0 : ℝ) < (#(𝒜.starAt S) : ℝ) := by
    by_contra hle; push Not at hle
    have h0 : #(𝒜.starAt S) = 0 := Nat.le_zero.mp (by exact_mod_cast hle)
    simp only [score, h0, Nat.cast_zero, mul_zero] at hS_ge_empty; linarith
  have hS_card_le : (#S : ℝ) ≤ (1 + β) * (t : ℝ) := by
    by_contra hgt; push Not at hgt
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have htS : t ≤ #S := (Nat.cast_lt.mp (show (t : ℝ) < (#S : ℝ) by nlinarith)).le
    have hstar_le : (#(𝒜.starAt S) : ℝ) ≤ r⁻¹ ^ (#S - t) * (𝒰.maxDegreeAt t : ℝ) :=
      (by exact_mod_cast card_le_card (starAt_mono h𝒜_sub S) :
        (#(𝒜.starAt S) : ℝ) ≤ (#(𝒰.starAt S) : ℝ)).trans
          ((isWeaklySpread_iff.mp (h𝒰_sp.isWeaklySpread le_rfl)).2 S htS)
    have hscore_le : score S ≤
        r ^ (α_wt * (#S : ℝ) - ((#S - t : ℕ) : ℝ)) * (𝒰.maxDegreeAt t : ℝ) := by
      calc score S ≤ r ^ (α_wt * (#S : ℝ)) * (r⁻¹ ^ (#S - t) * (𝒰.maxDegreeAt t : ℝ)) :=
            mul_le_mul_of_nonneg_left hstar_le (Real.rpow_nonneg hr_pos.le _)
        _ = r ^ (α_wt * (#S : ℝ) - ((#S - t : ℕ) : ℝ)) * (𝒰.maxDegreeAt t : ℝ) := by
            rw [inv_pow, ← Real.rpow_natCast r (#S - t), ← Real.rpow_neg hr_pos.le, ← mul_assoc,
              ← Real.rpow_add hr_pos, sub_eq_add_neg]
    have hexp_lt : α_wt * (#S : ℝ) - ((#S - t : ℕ) : ℝ) < (α_wt * (1 + β) - β) * (t : ℝ) := by
      rw [Nat.cast_sub htS]; nlinarith
    have hrpow_lt := (Real.rpow_lt_rpow_of_exponent_lt hr_one hexp_lt).trans_le hc1
    linarith [hscore_le.trans_lt (mul_lt_mul_of_pos_right hrpow_lt hΔ_pos)]
  set t' : ℕ := t - m₀
  by_contra hno; push Not at hno
  have hex_F : ∃ F ∈ 𝒜, #(F ∩ S) < t' := by
    by_contra hall; push Not at hall
    have hlhs : (#𝒜 : ℝ) ≤ ∑ F ∈ 𝒜, (#((F ∩ S).powersetCard t') : ℝ) := by
      calc (#𝒜 : ℝ) = ∑ _F ∈ 𝒜, (1 : ℝ) := by simp
        _ ≤ ∑ F ∈ 𝒜, (#((F ∩ S).powersetCard t') : ℝ) := sum_le_sum fun F hF ↦ by
            rw [card_powersetCard]; exact_mod_cast Nat.choose_pos (hall F hF)
    have hrhs : ∑ X ∈ S.powersetCard t', (#(𝒜.starAt X) : ℝ) ≤
        ((#S).choose t' : ℝ) * (Real.exp (-ε' * (t : ℝ)) * (#𝒜 : ℝ)) :=
      (sum_le_sum fun X hX ↦ (hno X (mem_powersetCard.mp hX).2).le).trans_eq
        (by rw [sum_const, card_powersetCard, nsmul_eq_mul])
    have hdc : ∑ F ∈ 𝒜, (#((F ∩ S).powersetCard t') : ℝ) =
        ∑ X ∈ S.powersetCard t', (#(𝒜.starAt X) : ℝ) := by
      exact_mod_cast double_count_powersetCard_inter 𝒜 S t'
    have hchoose_lt := choose_lt_exp_of_sub_le hm₀ hβ_pos hγ_pos hγ_le hε'_pos hS_card_le hc2 hc3
    have hprod_lt : ((#S).choose t' : ℝ) * (Real.exp (-ε' * (t : ℝ)) * (#𝒜 : ℝ)) < (#𝒜 : ℝ) :=
      (mul_lt_mul_of_pos_right hchoose_lt (by positivity)).trans_eq (by
        rw [show -ε' * (t : ℝ) = -(ε' * (t : ℝ)) by ring, ← mul_assoc, ← Real.exp_add,
          add_neg_cancel, Real.exp_zero, one_mul])
    linarith
  obtain ⟨F, hF𝒜, hFS_lt⟩ := hex_F
  set m : ℕ := m₀ + 1
  have hm_inter : ∀ A ∈ 𝒜.starAt S, m ≤ #(A ∩ (F \ S)) := fun A hA ↦ by
    have hAF : t ≤ #(A ∩ F) := h𝒜_int (mem_starAt.mp hA).1 hF𝒜
    have hsub_AF : A ∩ F ⊆ (F ∩ S) ∪ (A ∩ (F \ S)) := fun x hx ↦ by
      obtain ⟨hxA, hxF⟩ := mem_inter.mp hx
      by_cases hxS : x ∈ S
      · exact mem_union_left _ (mem_inter.mpr ⟨hxF, hxS⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hxA, mem_sdiff.mpr ⟨hxF, hxS⟩⟩)
    have hcard_AF := (card_le_card hsub_AF).trans (card_union_le _ _); omega
  obtain ⟨A₀, hA₀⟩ := card_pos.mp (by exact_mod_cast hS_star_pos : 0 < #(𝒜.starAt S))
  have hm_le_FS : m ≤ #(F \ S) := (hm_inter A₀ hA₀).trans (card_le_card inter_subset_right)
  have hFS_le_n : #(F \ S) ≤ n := (card_le_card sdiff_subset).trans_eq (h𝒰_sz (h𝒜_sub hF𝒜))
  have hcov : 𝒜.starAt S ⊆ ((F \ S).powersetCard m).biUnion (fun T ↦ 𝒜.starAt (S ∪ T)) :=
    fun A hA ↦ by
      obtain ⟨T, hTsub, hTc⟩ := exists_subset_card_eq (hm_inter A hA)
      exact mem_biUnion.mpr ⟨T, mem_powersetCard.mpr ⟨hTsub.trans inter_subset_right, hTc⟩,
        mem_starAt.mpr ⟨(mem_starAt.mp hA).1,
          union_subset (mem_starAt.mp hA).2 (hTsub.trans inter_subset_left)⟩⟩
  have hT_bound : ∀ T ∈ (F \ S).powersetCard m,
      (#(𝒜.starAt (S ∪ T)) : ℝ) ≤ (r ^ α_wt)⁻¹ ^ m * (#(𝒜.starAt S) : ℝ) := fun T hT ↦ by
    obtain ⟨hTFS, hTc⟩ := mem_powersetCard.mp hT
    have hmax_ST := hS_max (S ∪ T) (mem_powerset.mpr (subset_univ _))
    dsimp only [score] at hmax_ST
    rw [card_union_of_disjoint (disjoint_sdiff_self_right.mono_right hTFS), hTc, Nat.cast_add,
      mul_add, Real.rpow_add hr_pos, mul_assoc] at hmax_ST
    have hrM_pos : 0 < r ^ (α_wt * (m : ℝ)) := Real.rpow_pos_of_pos hr_pos _
    have hle1 := le_of_mul_le_mul_left hmax_ST (Real.rpow_pos_of_pos hr_pos (α_wt * (#S : ℝ)))
    have hle2 := mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr hrM_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hrM_pos.ne', one_mul,
      Real.rpow_mul hr_pos.le, Real.rpow_natCast, ← inv_pow] at hle2
  have hsum_le : (#(𝒜.starAt S) : ℝ) ≤
      ((#(F \ S)).choose m : ℝ) * (r ^ α_wt)⁻¹ ^ m * (#(𝒜.starAt S) : ℝ) :=
    (by exact_mod_cast (card_le_card hcov).trans card_biUnion_le :
      (#(𝒜.starAt S) : ℝ) ≤ _).trans ((sum_le_sum hT_bound).trans_eq
        (by rw [sum_const, card_powersetCard, nsmul_eq_mul, mul_assoc]))
  have hchoose_le : ((#(F \ S)).choose m : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m :=
    (by exact_mod_cast Nat.choose_le_choose m hFS_le_n :
      ((#(F \ S)).choose m : ℝ) ≤ (n.choose m : ℝ)).trans
        (choose_le_exp_mul_div_pow (hm_le_FS.trans hFS_le_n))
  have hprod_le : ((#(F \ S)).choose m : ℝ) * (r ^ α_wt)⁻¹ ^ m ≤
      (Real.exp 1 * (n : ℝ) / ((m : ℝ) * r ^ α_wt)) ^ m :=
    (mul_le_mul_of_nonneg_right hchoose_le (by positivity)).trans_eq
      (by rw [← mul_pow, div_mul_eq_div_mul_one_div, div_eq_mul_inv (1 : ℝ), one_mul])
  have hdenom_pos : 0 < (m : ℝ) * r ^ α_wt :=
    mul_pos (Nat.cast_pos.mpr (Nat.succ_pos m₀)) (Real.rpow_pos_of_pos hr_pos α_wt)
  have hpow_lt : (Real.exp 1 * (n : ℝ) / ((m : ℝ) * r ^ α_wt)) ^ m < 1 :=
    pow_lt_one₀ (by positivity) ((div_lt_one hdenom_pos).mpr (by simpa [m] using hc4))
      (Nat.succ_ne_zero m₀)
  have hlt_self := (mul_le_mul_of_nonneg_right hprod_le hS_star_pos.le).trans_lt
    ((mul_lt_mul_of_pos_right hpow_lt hS_star_pos).trans_eq (one_mul _))
  linarith

/-- **Density Boost** (with canonical parameter `δ = densityBoostDelta ε`): for every `ε > 0`,
there exists `n₀ : ℕ` such that for every finite ground type `α`, every nonempty `n`-uniform
`(r, t)`-spread family `𝒰`, and every `t`-intersecting subfamily `𝒜 ⊆ 𝒰` satisfying
`0.001 * c_t(𝒰) ≤ |𝒜|`, `t ≤ n`, `n ^ (1 - δ) / δ < t`, `n ^ (99 / 100) < r`, and `n₀ < n`,
there exists a subset `X` of cardinality `t - ⌈n ^ (1 - δ)⌉₊` with
`exp(-ε * t) * |𝒜| ≤ |𝒜[X]|`. -/
theorem density_boost_of_delta {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ {α : Type*} [Fintype α] [DecidableEq α] {n t : ℕ} {r : ℝ}
      {𝒰 𝒜 : Finset (Finset α)},
      𝒰.Nonempty → (𝒰 : Set (Finset α)).Sized n → IsRTSpread r t 𝒰 → 𝒜 ⊆ 𝒰 →
      (𝒜 : Set (Finset α)).IsTIntersecting t →
      (1 / 1000 : ℝ) * (𝒰.maxDegreeAt t : ℝ) ≤ (#𝒜 : ℝ) → t ≤ n →
      (n : ℝ) ^ (1 - densityBoostDelta ε) / densityBoostDelta ε < (t : ℝ) →
      (n : ℝ) ^ (99 / 100 : ℝ) < r → n₀ < n →
      ∃ X : Finset α,
        #X = t - ⌈(n : ℝ) ^ (1 - densityBoostDelta ε)⌉₊ ∧
        Real.exp (-ε * (t : ℝ)) * (#𝒜 : ℝ) ≤ (#(𝒜.starAt X) : ℝ) := by
  set δ := densityBoostDelta ε
  have hδ_pos : 0 < δ := densityBoostDelta_pos ε
  have hδ_lt : δ < 1 / 200 := densityBoostDelta_lt hε
  have hδ_ent : 64 * δ * (1 - Real.log δ) < min ε 1 := densityBoostDelta_mul_one_sub_log_lt hε
  refine ⟨max 1000 ⌈Real.exp (3 / δ)⌉₊, ?_⟩
  intro α _ _ n t r 𝒰 𝒜 h𝒰_ne h𝒰_sz h𝒰_sp h𝒜_sub h𝒜_int h𝒜_card htn ht_gt hr_gt hn_gt
  have hn1000 : 1000 < n := (le_max_left _ _).trans_lt hn_gt
  have hn_exp : Real.exp (3 / δ) < (n : ℝ) :=
    (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr ((le_max_right _ _).trans_lt hn_gt))
  have hn_one : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hr_half : (n : ℝ) ^ (1 / 2 : ℝ) < r :=
    (Real.rpow_lt_rpow_of_exponent_lt hn_one (by norm_num)).trans hr_gt
  have hr_one : 1 < r := (Real.one_lt_rpow hn_one (by norm_num)).trans hr_half
  have hn1δ_ge_one : (1 : ℝ) ≤ (n : ℝ) ^ (1 - δ) := Real.one_le_rpow hn_one.le (by linarith)
  have hδt_gt : (n : ℝ) ^ (1 - δ) < δ * (t : ℝ) := by linarith [(div_lt_iff₀ hδ_pos).mp ht_gt]
  have ht_pos : (0 : ℝ) < (t : ℝ) := by nlinarith
  set m₀ : ℕ := ⌈(n : ℝ) ^ (1 - δ)⌉₊
  have hm₀_lt_add : (m₀ : ℝ) < (n : ℝ) ^ (1 - δ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm₀_lt_t : m₀ < t := (Nat.cast_lt (α := ℝ)).mp (by nlinarith)
  have hc1 : r ^ ((2 * δ * (1 + 6 * δ) - 6 * δ) * (t : ℝ)) ≤ 1 / 1000 :=
    rpow_le_one_div_thousand_of_half_lt hn1000.le hr_half (by nlinarith)
  have hc3 : 8 * δ * (1 + Real.log ((1 + 6 * δ) / (8 * δ))) < ε := by
    have hstep := mul_one_add_log_div_lt hδ_pos 6 8 (by norm_num) (by norm_num) (by linarith)
    have hlog_neg := Real.log_neg hδ_pos (by linarith : δ < 1)
    nlinarith [min_le_left ε 1]
  have hn_98 : Real.exp 1 < (n : ℝ) ^ ((99 / 100 : ℝ) * (2 * δ) - δ) := by
    have h1 : Real.exp ((49 / 50 : ℝ) * 3) < (n : ℝ) ^ ((49 / 50 : ℝ) * δ) :=
      (show Real.exp ((49 / 50 : ℝ) * 3) = (Real.exp (3 / δ)) ^ ((49 / 50 : ℝ) * δ) by
        rw [← Real.exp_mul]; congr 1; field_simp) ▸
        Real.rpow_lt_rpow (Real.exp_pos _).le hn_exp (by positivity)
    simpa [show (99 / 100 : ℝ) * (2 * δ) - δ = (49 / 50 : ℝ) * δ by ring] using
      (Real.exp_lt_exp.mpr (by norm_num : (1 : ℝ) < (49 / 50 : ℝ) * 3)).trans h1
  have hc4 := exp_one_mul_lt_ceil_succ_mul_rpow (zero_lt_one.trans hn_one) (by positivity)
    hr_gt hn_98
  exact density_boost_core h𝒰_ne h𝒰_sz h𝒰_sp h𝒜_sub h𝒜_int h𝒜_card htn hm₀_lt_t hr_one
    (by linarith) (by positivity) (by positivity) (by linarith) hε hc1 (by linarith) hc3 hc4

/-- **Density Boost** (existential quantifier form): for every `ε > 0`, there exist `δ > 0` and
`n₀ : ℕ` such that for every finite ground type `α`, every nonempty `n`-uniform `(r, t)`-spread
family `𝒰`, and every `t`-intersecting subfamily `𝒜 ⊆ 𝒰` with `0.001 * c_t(𝒰) ≤ |𝒜|`, `t ≤ n`,
`n ^ (1 - δ) / δ < t`, `n ^ (99 / 100) < r`, and `n₀ < n`, there exists `X` of cardinality
`t - ⌈n ^ (1 - δ)⌉₊` satisfying `exp(-ε * t) * |𝒜| ≤ |𝒜[X]|`. -/
theorem exists_density_boost {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ n₀ : ℕ, ∀ {α : Type*} [Fintype α] [DecidableEq α] {n t : ℕ} {r : ℝ}
      {𝒰 𝒜 : Finset (Finset α)},
      𝒰.Nonempty → (𝒰 : Set (Finset α)).Sized n → IsRTSpread r t 𝒰 → 𝒜 ⊆ 𝒰 →
      (𝒜 : Set (Finset α)).IsTIntersecting t →
      (1 / 1000 : ℝ) * (𝒰.maxDegreeAt t : ℝ) ≤ (#𝒜 : ℝ) → t ≤ n →
      (n : ℝ) ^ (1 - δ) / δ < (t : ℝ) → (n : ℝ) ^ (99 / 100 : ℝ) < r → n₀ < n →
      ∃ X : Finset α,
        #X = t - ⌈(n : ℝ) ^ (1 - δ)⌉₊ ∧
        Real.exp (-ε * (t : ℝ)) * (#𝒜 : ℝ) ≤ (#(𝒜.starAt X) : ℝ) :=
  ⟨densityBoostDelta ε, densityBoostDelta_pos ε, density_boost_of_delta hε⟩

end DensityBoost

end Papers.arxiv_2507_18629
