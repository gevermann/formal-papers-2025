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

public import Papers.arxiv_2507_18629.DensityBoost

/-!
# Finding a Spread Set, Strong Spread Approximation, and Nontrivial Cores

This module formalizes Section 4 of Pitchayut Saengrungkongka, *"On $t$-intersecting Families
of Spanning Trees"* (`arXiv:2507.18629v1`):

1. **Finding a spread link**: `Papers.arxiv_2507_18629.find_spread_set_of_sqrt_lt` and
   `Papers.arxiv_2507_18629.find_spread_set` extract $Y$ with $|Y| \le (1 + \varepsilon) t$ such
   that $\mathcal{A}(Y)$ is $(r / 2)$-spread.
2. **Strong spread approximation**: `Papers.arxiv_2507_18629.strong_spread_approx` approximates
   $\mathcal{A}$ by a $t$-intersecting family $\mathcal{S}$ of sets of size at most
   $(1 + \varepsilon) t$ up to a remainder $\mathcal{A}' \subseteq \mathcal{A}$ with
   $|\mathcal{A}'| \le 0.001 c_t(\mathcal{U})$.
3. **Structure of nontrivial cores**: `Papers.arxiv_2507_18629.IsNontrivialTIntersecting`,
   `Papers.arxiv_2507_18629.structure_of_nontrivial_tIntersecting_of_isWeaklySpread`,
   `Papers.arxiv_2507_18629.structure_of_nontrivial_tIntersecting_of_isRTSpread`, and
   `Papers.arxiv_2507_18629.structure_of_nontrivial_tIntersecting` prove
   $|\mathcal{A}[\mathcal{S}]| \le \varepsilon |\mathcal{A}[T]|$ for some $t$-element set $T$.

## Main declarations

- `Papers.arxiv_2507_18629.find_spread_set_of_sqrt_lt`,
  `Papers.arxiv_2507_18629.find_spread_set`: extracting a $(r / 2)$-spread link $Y$ with
  $|Y| \le (1 + \varepsilon) t$.
- `Papers.arxiv_2507_18629.isRSpread_third_subfamily`,
  `Papers.arxiv_2507_18629.strong_spread_approx`: strong spread approximation with
  $t$-intersecting core $\mathcal{S}$.
- `Papers.arxiv_2507_18629.IsNontrivialTIntersecting`,
  `Papers.arxiv_2507_18629.isNontrivialTIntersecting_def`,
  `Papers.arxiv_2507_18629.isNontrivialTIntersecting_iff`,
  `Papers.arxiv_2507_18629.IsNontrivialTIntersecting.isNontriviallyTIntersecting`,
  `Papers.arxiv_2507_18629.isNontrivialTIntersecting_iff_isNontriviallyTIntersecting`,
  `Papers.arxiv_2507_18629.structure_of_nontrivial_tIntersecting_of_isWeaklySpread`,
  `Papers.arxiv_2507_18629.structure_of_nontrivial_tIntersecting_of_isRTSpread`,
  `Papers.arxiv_2507_18629.structure_of_nontrivial_tIntersecting`,
  `Papers.arxiv_2507_18629.exists_isNontriviallyTIntersecting_not_exists_card_eq_fin_two`:
  structure of nontrivial cores and witness for nonemptiness of $\mathcal{S}$.

## Source correspondence

From `tree_paper_O_n_.tex` (`arXiv:2507.18629v1`, Section 4):

- `\label{sec:spread_approximation}`, `\label{lem:find_spread_set}`:
  `Papers.arxiv_2507_18629.find_spread_set_of_sqrt_lt`,
  `Papers.arxiv_2507_18629.find_spread_set`.
- `\label{lem:strong_spread_approx}`: `Papers.arxiv_2507_18629.isRSpread_third_subfamily`,
  `Papers.arxiv_2507_18629.strong_spread_approx`.
- `\label{thm:structure}`: `Papers.arxiv_2507_18629.IsNontrivialTIntersecting`,
  `Papers.arxiv_2507_18629.structure_of_nontrivial_tIntersecting_of_isWeaklySpread`,
  `Papers.arxiv_2507_18629.structure_of_nontrivial_tIntersecting_of_isRTSpread`,
  `Papers.arxiv_2507_18629.structure_of_nontrivial_tIntersecting`.

## Formalization Notes

- **Section 4 (`\label{lem:find_spread_set}`, line 465 of `arXiv:2507.18629v1`)**: Line 465
  writes $\log(0.001 e^{-\varepsilon t} c_{t'}(\mathcal{U}))$ in place of
  $\log(0.001 e^{-\varepsilon t} c_t(\mathcal{U}))$, and `\label{lem:strong_spread_approx}`
  invokes the lemma under $r > \max(20 \varepsilon t, \sqrt{n})$. Splitting on
  $r > n^{1 / \delta}$ ($|X| = t$) versus $\sqrt{n} < r \le n^{1 / \delta}$
  ($|X| = t - \lceil n^{1 - 2 \delta} \rceil$) proves the bound for all $r > \sqrt{n}$
  (`Papers.arxiv_2507_18629.find_spread_set_of_sqrt_lt`).
- **Section 4 (`\label{lem:strong_spread_approx}`, lines 494, 505–507, and 560 of
  `arXiv:2507.18629v1`)**: Line 494 writes $\mathcal{A}_i \setminus \mathcal{A}_i(Y_i)$ rather
  than $\mathcal{A}_i \setminus \mathcal{A}_i[Y_i]$. For even $x = t - |Y_i \cap Y_j| \ge 2$, the
  symmetric threshold $\lfloor x / 2 \rfloor$ gives $(t - x) + 2 \lfloor x / 2 \rfloor = t$ rather
  than $< t$; the asymmetric thresholds $\lfloor (x - 1) / 2 \rfloor$ and $\lfloor x / 2 \rfloor$
  sum to $x - 1$ for all $x \ge 1$.
- **Section 4 (`\label{thm:structure}`, lines 569–581 of `arXiv:2507.18629v1`)**: When $N < t$,
  $\mathcal{S} = \emptyset$ is vacuously $t$-intersecting and contains no $t$-subset, yet no
  $t$-element subset $T \subseteq [N]$ exists
  (`Papers.arxiv_2507_18629.exists_isNontriviallyTIntersecting_not_exists_card_eq_fin_two`).
  Requiring $\mathcal{S}$ to be nonempty in `Papers.arxiv_2507_18629.IsNontrivialTIntersecting`
  (equivalent to `Finset.IsNontriviallyTIntersecting` whenever $t \le |\alpha|$) guarantees
  $t \le |\alpha|$.
-/

public section

namespace Papers.arxiv_2507_18629

open Finset

/-! ### 1. Finding a Spread Set -/

section FindSpreadSet

private lemma exists_linkAt_isRSpread_of_boost {α : Type*} [Fintype α] [DecidableEq α]
    {t m₀ : ℕ} {r ε : ℝ} {𝒰 𝒜 : Finset (Finset α)} {X : Finset α}
    (h𝒰_sp : IsRTSpread r t 𝒰) (h𝒜_sub : 𝒜 ⊆ 𝒰)
    (hΔ_pos : (0 : ℝ) < (𝒰.maxDegreeAt t : ℝ)) (hr_one : 1 < r) (hm₀ : m₀ ≤ t)
    (hXc : #X = t - m₀)
    (hXstar : (1 / 1000 : ℝ) * Real.exp (-(ε / 4) * (t : ℝ)) * (𝒰.maxDegreeAt t : ℝ) ≤
      (#(𝒜.starAt X) : ℝ)) :
    ∃ Y : Finset α, (𝒜.linkAt Y).IsRSpread (r / 2) ∧
      (t < #Y → (2 : ℝ) ^ (#Y - t) ≤ 1000 * Real.exp ((ε / 4) * (t : ℝ)) * r ^ m₀) := by
  have hr2_pos : 0 < r / 2 := by linarith
  let score : Finset α → ℝ := fun Z ↦ (r / 2) ^ #Z * (#(𝒜.starAt Z) : ℝ)
  obtain ⟨Y, -, hY_max⟩ := exists_max_image (Finset.univ : Finset α).powerset score
    ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  have hX_le_Y : score X ≤ score Y := hY_max X (mem_powerset.mpr (subset_univ X))
  have hX_score_pos : 0 < score X :=
    mul_pos (pow_pos hr2_pos #X) (lt_of_lt_of_le (by positivity) hXstar)
  have hY_star_pos : (0 : ℝ) < (#(𝒜.starAt Y) : ℝ) := by
    by_contra hle; push Not at hle
    have h0 : #(𝒜.starAt Y) = 0 := Nat.le_zero.mp (by exact_mod_cast hle)
    simp only [score, h0, Nat.cast_zero, mul_zero] at hX_le_Y; linarith
  refine ⟨Y, isRSpread_iff.mpr ⟨hr2_pos,
    card_pos.mp (by rw [card_linkAt]; exact_mod_cast hY_star_pos), fun Z ↦ ?_⟩, fun htY ↦ ?_⟩
  · by_cases hYZ : Disjoint Y Z
    · rw [card_starAt_linkAt_of_disjoint 𝒜 hYZ, card_linkAt]
      have hmax_YZ := hY_max (Y ∪ Z) (mem_powerset.mpr (subset_univ _))
      dsimp only [score] at hmax_YZ
      rw [card_union_of_disjoint hYZ, pow_add, mul_assoc] at hmax_YZ
      have hle2 := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left hmax_YZ (pow_pos hr2_pos #Y))
        (inv_nonneg.mpr (pow_nonneg hr2_pos.le #Z))
      rwa [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hr2_pos.ne'), one_mul, ← inv_pow] at hle2
    · have hemp : (𝒜.linkAt Y).starAt Z = ∅ := eq_empty_iff_forall_notMem.mpr fun P hP ↦
        hYZ ((disjoint_of_mem_linkAt (mem_starAt.mp hP).1).symm.mono_right (mem_starAt.mp hP).2)
      rw [hemp, card_empty, Nat.cast_zero]; positivity
  · have hY_star_le : (#(𝒜.starAt Y) : ℝ) ≤ r⁻¹ ^ (#Y - t) * (𝒰.maxDegreeAt t : ℝ) :=
      (by exact_mod_cast card_le_card (starAt_mono h𝒜_sub Y) :
        (#(𝒜.starAt Y) : ℝ) ≤ (#(𝒰.starAt Y) : ℝ)).trans
          ((isWeaklySpread_iff.mp (h𝒰_sp.isWeaklySpread le_rfl)).2 Y htY.le)
    have hpow_split : (r / 2) ^ #Y = (r / 2) ^ (t - m₀) * (r / 2) ^ m₀ * (r / 2) ^ (#Y - t) := by
      conv_lhs => rw [show #Y = (t - m₀) + m₀ + (#Y - t) by omega, pow_add, pow_add]
    have hpow_Y : (r / 2) ^ #Y * r⁻¹ ^ (#Y - t) ≤
        (r / 2) ^ (t - m₀) * r ^ m₀ * (2 : ℝ)⁻¹ ^ (#Y - t) := by
      rw [hpow_split, mul_assoc ((r / 2) ^ (t - m₀) * (r / 2) ^ m₀), ← mul_pow,
        show (r / 2) * r⁻¹ = (2 : ℝ)⁻¹ by field_simp]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr2_pos.le (by linarith) m₀)
          (pow_nonneg hr2_pos.le _)) (by positivity)
    have hX_sc : (r / 2) ^ (t - m₀) *
        ((1 / 1000 : ℝ) * Real.exp (-(ε / 4) * (t : ℝ)) * (𝒰.maxDegreeAt t : ℝ)) ≤ score X := by
      dsimp only [score]; rw [hXc]
      exact mul_le_mul_of_nonneg_left hXstar (pow_nonneg hr2_pos.le _)
    have hX' : (r / 2) ^ (t - m₀) *
        ((1 / 1000 : ℝ) * Real.exp (-(ε / 4) * (t : ℝ)) * (𝒰.maxDegreeAt t : ℝ)) ≤
        ((r / 2) ^ #Y * r⁻¹ ^ (#Y - t)) * (𝒰.maxDegreeAt t : ℝ) :=
      (hX_sc.trans (hX_le_Y.trans (mul_le_mul_of_nonneg_left hY_star_le
        (pow_nonneg hr2_pos.le _)))).trans_eq (mul_assoc ..).symm
    have hcomb : ((r / 2) ^ (t - m₀) * (𝒰.maxDegreeAt t : ℝ)) *
        ((1 / 1000 : ℝ) * Real.exp (-(ε / 4) * (t : ℝ))) ≤
        ((r / 2) ^ (t - m₀) * (𝒰.maxDegreeAt t : ℝ)) * (r ^ m₀ * (2 : ℝ)⁻¹ ^ (#Y - t)) := by
      linarith [hX'.trans (mul_le_mul_of_nonneg_right hpow_Y hΔ_pos.le)]
    have hcancel := le_of_mul_le_mul_left hcomb (mul_pos (pow_pos hr2_pos (t - m₀)) hΔ_pos)
    have hmul := mul_le_mul_of_nonneg_left hcancel
      (by positivity : 0 ≤ (2 : ℝ) ^ (#Y - t) * 1000 * Real.exp ((ε / 4) * (t : ℝ)))
    rw [show -(ε / 4) * (t : ℝ) = -((ε / 4) * (t : ℝ)) by ring, Real.exp_neg, inv_pow] at hmul
    have h2ne : ((2 : ℝ) ^ (#Y - t)) ≠ 0 := by positivity
    have hexp_ne : (Real.exp ((ε / 4) * (t : ℝ))) ≠ 0 := (Real.exp_pos _).ne'
    have hlhs : ((2 : ℝ) ^ (#Y - t) * 1000 * Real.exp ((ε / 4) * (t : ℝ))) *
        ((1 / 1000 : ℝ) * (Real.exp ((ε / 4) * (t : ℝ)))⁻¹) = (2 : ℝ) ^ (#Y - t) := by field_simp
    have hrhs : ((2 : ℝ) ^ (#Y - t) * 1000 * Real.exp ((ε / 4) * (t : ℝ))) *
        (r ^ m₀ * ((2 : ℝ) ^ (#Y - t))⁻¹) =
        1000 * Real.exp ((ε / 4) * (t : ℝ)) * r ^ m₀ := by field_simp
    linarith

private lemma find_spread_set_regime_large_r {α : Type*} [Fintype α] [DecidableEq α]
    {n t : ℕ} {r ε : ℝ} {𝒰 𝒜 : Finset (Finset α)} (hε : 0 < ε)
    (h𝒰_ne : 𝒰.Nonempty) (h𝒰_sz : (𝒰 : Set (Finset α)).Sized n) (h𝒰_sp : IsRTSpread r t 𝒰)
    (h𝒜_sub : 𝒜 ⊆ 𝒰) (h𝒜_int : (𝒜 : Set (Finset α)).IsTIntersecting t)
    (h𝒜_card : (1 / 1000 : ℝ) * (𝒰.maxDegreeAt t : ℝ) ≤ (#𝒜 : ℝ))
    (htn : t ≤ n) (hn1000 : 1000 < n) (hn_pos : (0 : ℝ) < (n : ℝ)) (hr_one : 1 < r)
    (hΔ_pos : (0 : ℝ) < (𝒰.maxDegreeAt t : ℝ))
    (hδt_gt : (1 : ℝ) ≤ densityBoostDelta ε * (t : ℝ))
    (hr_half : (n : ℝ) ^ (1 / 2 : ℝ) < r) (hr_big : (n : ℝ) ^ (1 / densityBoostDelta ε) < r) :
    ∃ Y : Finset α, (𝒜.linkAt Y).IsRSpread (r / 2) ∧
      (t < #Y → (2 : ℝ) ^ (#Y - t) ≤ 1000 * Real.exp ((7 / 20) * ε * (t : ℝ))) := by
  set δ := densityBoostDelta ε
  have hδ_pos : 0 < δ := densityBoostDelta_pos ε
  have hδ_lt : δ < 1 / 200 := densityBoostDelta_lt hε
  have hδ_ent : 64 * δ * (1 - Real.log δ) < min ε 1 := densityBoostDelta_mul_one_sub_log_lt hε
  have ht_pos : (0 : ℝ) < (t : ℝ) := by nlinarith
  have hc1 : r ^ ((2 * δ * (1 + 6 * δ) - 6 * δ) * (t : ℝ)) ≤ 1 / 1000 :=
    rpow_le_one_div_thousand_of_half_lt hn1000.le hr_half (by nlinarith)
  have hc3 : 8 * δ * (1 + Real.log ((1 + 6 * δ) / (8 * δ))) < ε / 4 := by
    have hstep := mul_one_add_log_div_lt hδ_pos 6 8 (by norm_num) (by norm_num) (by linarith)
    have hlog_neg := Real.log_neg hδ_pos (by linarith : δ < 1)
    nlinarith [min_le_left ε 1]
  have hc4 : Real.exp 1 * (n : ℝ) < ((0 + 1 : ℕ) : ℝ) * r ^ (2 * δ) := by
    have hr_pow : (n : ℝ) ^ (2 : ℝ) < r ^ (2 * δ) :=
      (show (n : ℝ) ^ (2 : ℝ) = ((n : ℝ) ^ (1 / δ)) ^ (2 * δ) by
        rw [← Real.rpow_mul hn_pos.le]; congr 1; field_simp) ▸
        Real.rpow_lt_rpow (by positivity) hr_big (by positivity)
    rw [Real.rpow_two] at hr_pow
    have hn1000' : (1000 : ℝ) < (n : ℝ) := by exact_mod_cast hn1000
    push_cast; nlinarith [exp_one_lt_three]
  obtain ⟨X, hXc, hXstar⟩ := density_boost_core h𝒰_ne h𝒰_sz h𝒰_sp h𝒜_sub h𝒜_int h𝒜_card htn
    (Nat.cast_pos.mp ht_pos) hr_one (by linarith) (by positivity) (by positivity) (by linarith)
    (by positivity) hc1 (by simp; nlinarith) hc3 hc4
  have hXstar' : (1 / 1000 : ℝ) * Real.exp (-(ε / 4) * (t : ℝ)) * (𝒰.maxDegreeAt t : ℝ) ≤
      (#(𝒜.starAt X) : ℝ) := by
    linarith [mul_le_mul_of_nonneg_left h𝒜_card (Real.exp_pos (-(ε / 4) * (t : ℝ))).le]
  obtain ⟨Y, hYsp, hYbd⟩ := exists_linkAt_isRSpread_of_boost h𝒰_sp h𝒜_sub hΔ_pos hr_one
    (Nat.zero_le t) hXc hXstar'
  refine ⟨Y, hYsp, fun htY ↦ (hYbd htY).trans ?_⟩
  rw [pow_zero, mul_one]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by norm_num)

private lemma find_spread_set_regime_small_r {α : Type*} [Fintype α] [DecidableEq α]
    {n t : ℕ} {r ε : ℝ} {𝒰 𝒜 : Finset (Finset α)} (hε : 0 < ε)
    (h𝒰_ne : 𝒰.Nonempty) (h𝒰_sz : (𝒰 : Set (Finset α)).Sized n) (h𝒰_sp : IsRTSpread r t 𝒰)
    (h𝒜_sub : 𝒜 ⊆ 𝒰) (h𝒜_int : (𝒜 : Set (Finset α)).IsTIntersecting t)
    (h𝒜_card : (1 / 1000 : ℝ) * (𝒰.maxDegreeAt t : ℝ) ≤ (#𝒜 : ℝ))
    (htn : t ≤ n) (hn1000 : 1000 < n) (hn_one : (1 : ℝ) < (n : ℝ)) (hr_one : 1 < r)
    (hΔ_pos : (0 : ℝ) < (𝒰.maxDegreeAt t : ℝ))
    (hn_exp80 : Real.exp (80 / (densityBoostDelta ε ^ 2 * min ε 1)) < (n : ℝ))
    (hδt_gt : (n : ℝ) ^ (1 - densityBoostDelta ε) < densityBoostDelta ε * (t : ℝ))
    (hr_half : (n : ℝ) ^ (1 / 2 : ℝ) < r) (hr_le : r ≤ (n : ℝ) ^ (1 / densityBoostDelta ε)) :
    ∃ Y : Finset α, (𝒜.linkAt Y).IsRSpread (r / 2) ∧
      (t < #Y → (2 : ℝ) ^ (#Y - t) ≤ 1000 * Real.exp ((7 / 20) * ε * (t : ℝ))) := by
  set δ := densityBoostDelta ε; set ε₀ := min ε 1
  have hδ_pos : 0 < δ := densityBoostDelta_pos ε
  have hδ_lt : δ < 1 / 200 := densityBoostDelta_lt hε
  have hδ_ent : 64 * δ * (1 - Real.log δ) < ε₀ := densityBoostDelta_mul_one_sub_log_lt hε
  have hε₀_pos : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀_le_ε : ε₀ ≤ ε := min_le_left ε 1; have hε₀_le_one : ε₀ ≤ 1 := min_le_right ε 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn_one
  have hn1δ_ge_one : (1 : ℝ) ≤ (n : ℝ) ^ (1 - δ) := Real.one_le_rpow hn_one.le (by linarith)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by nlinarith
  set m₀ : ℕ := ⌈(n : ℝ) ^ (1 - 2 * δ)⌉₊
  have hn2δ_le : (n : ℝ) ^ (1 - 2 * δ) ≤ (n : ℝ) ^ (1 - δ) :=
    Real.rpow_le_rpow_of_exponent_le hn_one.le (by linarith)
  have hm₀_lt_add : (m₀ : ℝ) < (n : ℝ) ^ (1 - 2 * δ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm₀_lt_t : m₀ < t := (Nat.cast_lt (α := ℝ)).mp (by nlinarith)
  have hc1 : r ^ ((5 * δ * (1 + 12 * δ) - 12 * δ) * (t : ℝ)) ≤ 1 / 1000 :=
    rpow_le_one_div_thousand_of_half_lt hn1000.le hr_half (by nlinarith)
  have hc3 : 16 * δ * (1 + Real.log ((1 + 12 * δ) / (16 * δ))) < ε / 4 := by
    have hstep := mul_one_add_log_div_lt hδ_pos 12 16 (by norm_num) (by norm_num) (by linarith)
    have hlog_neg := Real.log_neg hδ_pos (by linarith : δ < 1); nlinarith
  have hn_δ2 : Real.exp (40 / (δ * ε₀)) < (n : ℝ) ^ (δ / 2) :=
    (show Real.exp (40 / (δ * ε₀)) = (Real.exp (80 / (δ ^ 2 * ε₀))) ^ (δ / 2) by
      rw [← Real.exp_mul]; congr 1; field_simp; ring) ▸
      Real.rpow_lt_rpow (Real.exp_pos _).le hn_exp80 (by positivity)
  have hc4 : Real.exp 1 * (n : ℝ) < ((m₀ + 1 : ℕ) : ℝ) * r ^ (5 * δ) := by
    have hexp_lt : Real.exp 1 < (n : ℝ) ^ ((1 / 2 : ℝ) * (5 * δ) - 2 * δ) := by
      rw [show (1 / 2 : ℝ) * (5 * δ) - 2 * δ = δ / 2 by ring]
      exact (Real.exp_lt_exp.mpr ((one_lt_div (by positivity)).mpr (by nlinarith))).trans hn_δ2
    exact exp_one_mul_lt_ceil_succ_mul_rpow hn_pos (by positivity) hr_half hexp_lt
  obtain ⟨X, hXc, hXstar⟩ := density_boost_core h𝒰_ne h𝒰_sz h𝒰_sp h𝒜_sub h𝒜_int h𝒜_card htn
    hm₀_lt_t hr_one (by linarith) (by positivity) (by positivity) (by linarith) (by positivity)
    hc1 (by nlinarith) hc3 hc4
  have hXstar' : (1 / 1000 : ℝ) * Real.exp (-(ε / 4) * (t : ℝ)) * (𝒰.maxDegreeAt t : ℝ) ≤
      (#(𝒜.starAt X) : ℝ) := by
    linarith [mul_le_mul_of_nonneg_left h𝒜_card (Real.exp_pos (-(ε / 4) * (t : ℝ))).le]
  obtain ⟨Y, hYsp, hYbd⟩ := exists_linkAt_isRSpread_of_boost h𝒰_sp h𝒜_sub hΔ_pos hr_one
    hm₀_lt_t.le hXc hXstar'
  refine ⟨Y, hYsp, fun htY ↦ (hYbd htY).trans ?_⟩
  have hm₀_le_2 : (m₀ : ℝ) ≤ 2 * (n : ℝ) ^ (1 - 2 * δ) := by
    linarith [Real.one_le_rpow hn_one.le (show 0 ≤ 1 - 2 * δ by linarith)]
  have hlog_n : Real.log (n : ℝ) ≤ (2 / δ) * (n : ℝ) ^ (δ / 2) := by
    have h1 : Real.log ((n : ℝ) ^ (δ / 2)) ≤ (n : ℝ) ^ (δ / 2) := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (δ / 2))]
    rw [Real.log_rpow hn_pos] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / δ)
    linarith [show (2 / δ) * (δ / 2 * Real.log (n : ℝ)) = Real.log (n : ℝ) by field_simp]
  have hrm₀_le : r ^ m₀ ≤ Real.exp ((1 / 10) * ε * (t : ℝ)) := by
    refine (pow_le_pow_left₀ (zero_lt_one.trans hr_one).le hr_le m₀).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, Real.rpow_def_of_pos hn_pos,
      show Real.log (n : ℝ) * (1 / δ * (m₀ : ℝ)) = (m₀ : ℝ) * Real.log (n : ℝ) * (1 / δ) by ring]
    refine Real.exp_le_exp.mpr ?_
    have hinv_δ : 1 / δ ≤ (t : ℝ) * (n : ℝ) ^ (δ - 1) := by
      rw [div_le_iff₀ hδ_pos]
      have hpos_d1 : 0 < (n : ℝ) ^ (δ - 1) := Real.rpow_pos_of_pos hn_pos _
      have hmul := mul_le_mul_of_nonneg_right hδt_gt.le hpos_d1.le
      rw [show (n : ℝ) ^ (1 - δ) = ((n : ℝ) ^ (δ - 1))⁻¹ by
        rw [← Real.rpow_neg hn_pos.le]; congr 1; ring, inv_mul_cancel₀ hpos_d1.ne'] at hmul
      linarith
    have hstep1 : (m₀ : ℝ) * Real.log (n : ℝ) * (1 / δ) ≤
        (4 / δ) * (n : ℝ) ^ (-(δ / 2)) * (t : ℝ) :=
      (mul_le_mul (mul_le_mul hm₀_le_2 hlog_n (Real.log_pos hn_one).le (by positivity))
        hinv_δ (by positivity) (by positivity)).trans_eq (by
          rw [show (2 * (n : ℝ) ^ (1 - 2 * δ)) * ((2 / δ) * (n : ℝ) ^ (δ / 2)) *
              ((t : ℝ) * (n : ℝ) ^ (δ - 1)) =
              (4 / δ) * ((n : ℝ) ^ (1 - 2 * δ) * (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (δ - 1)) * (t : ℝ)
            by ring, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
            show 1 - 2 * δ + δ / 2 + (δ - 1) = -(δ / 2) by ring])
    have h40_lt : 40 / (δ * ε₀) < (n : ℝ) ^ (δ / 2) :=
      (lt_of_lt_of_le (by linarith) (Real.add_one_le_exp (40 / (δ * ε₀)))).trans hn_δ2
    have hsmall : (4 / δ) * (n : ℝ) ^ (-(δ / 2)) ≤ (1 / 10) * ε := by
      rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
      have hmul : 40 < (n : ℝ) ^ (δ / 2) * (δ * ε₀) :=
        (div_lt_iff₀ (by positivity : 0 < δ * ε₀)).mp h40_lt
      have hdiv := (div_le_iff₀ hδ_pos).mpr (show 4 ≤ (1 / 10) * ε₀ * (n : ℝ) ^ (δ / 2) * δ by
        rw [show (1 / 10) * ε₀ * (n : ℝ) ^ (δ / 2) * δ =
          (1 / 10) * ((n : ℝ) ^ (δ / 2) * (δ * ε₀)) by ring]; linarith)
      linarith [mul_le_mul_of_nonneg_right (show (1 / 10) * ε₀ ≤ (1 / 10) * ε by linarith)
        (Real.rpow_nonneg hn_pos.le (δ / 2))]
    exact hstep1.trans (mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg t))
  exact (mul_le_mul_of_nonneg_left hrm₀_le (by positivity)).trans_eq
    (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)

/-- **Finding a Spread Set** (under `√n < r`): for every `ε > 0` with
`δ = densityBoostDelta ε`, there exists `n₀ : ℕ` such that for every finite ground type `α`,
every nonempty `n`-uniform `(r, t)`-spread family `𝒰`, and every `t`-intersecting subfamily
`𝒜 ⊆ 𝒰` with `0.001 * c_t(𝒰) ≤ |𝒜|`, `t ≤ n`, `n ^ (1 - δ) / δ < t`, `√n < r`, and `n₀ < n`,
there exists `Y` with `#Y ≤ (1 + ε) * t` such that `𝒜.linkAt Y` is `(r / 2)`-spread. -/
theorem find_spread_set_of_sqrt_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ {α : Type*} [Fintype α] [DecidableEq α] {n t : ℕ} {r : ℝ}
      {𝒰 𝒜 : Finset (Finset α)},
      𝒰.Nonempty → (𝒰 : Set (Finset α)).Sized n → IsRTSpread r t 𝒰 → 𝒜 ⊆ 𝒰 →
      (𝒜 : Set (Finset α)).IsTIntersecting t →
      (1 / 1000 : ℝ) * (𝒰.maxDegreeAt t : ℝ) ≤ (#𝒜 : ℝ) → t ≤ n →
      (n : ℝ) ^ (1 - densityBoostDelta ε) / densityBoostDelta ε < (t : ℝ) →
      Real.sqrt (n : ℝ) < r → n₀ < n →
      ∃ Y : Finset α, (#Y : ℝ) ≤ (1 + ε) * (t : ℝ) ∧ (𝒜.linkAt Y).IsRSpread (r / 2) := by
  set δ := densityBoostDelta ε; set ε₀ : ℝ := min ε 1
  have hδ_pos : 0 < δ := densityBoostDelta_pos ε
  have hδ_lt : δ < 1 / 200 := densityBoostDelta_lt hε
  have hε₀_pos : 0 < ε₀ := lt_min hε zero_lt_one; have hε₀_le_ε : ε₀ ≤ ε := min_le_left ε 1
  refine ⟨max 1000 ⌈Real.exp (80 / (δ ^ 2 * ε₀)) + (200 / ε₀) ^ 2⌉₊, ?_⟩
  intro α _ _ n t r 𝒰 𝒜 h𝒰_ne h𝒰_sz h𝒰_sp h𝒜_sub h𝒜_int h𝒜_card htn ht_gt hr_sqrt hn_gt
  have hn1000 : 1000 < n := (le_max_left _ _).trans_lt hn_gt
  have hn_large : Real.exp (80 / (δ ^ 2 * ε₀)) + (200 / ε₀) ^ 2 < (n : ℝ) :=
    (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr ((le_max_right _ _).trans_lt hn_gt))
  have hn_exp80 : Real.exp (80 / (δ ^ 2 * ε₀)) < (n : ℝ) := by linarith [sq_nonneg (200 / ε₀)]
  have hn_sq200 : (200 / ε₀) ^ 2 < (n : ℝ) := by linarith [(Real.exp_pos (80 / (δ ^ 2 * ε₀))).le]
  have hn_one : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hr_half : (n : ℝ) ^ (1 / 2 : ℝ) < r := by rwa [← Real.sqrt_eq_rpow]
  have hr_one : 1 < r := (Real.one_lt_rpow hn_one (by norm_num)).trans hr_half
  have hΔ_pos : (0 : ℝ) < (𝒰.maxDegreeAt t : ℝ) :=
    Nat.cast_pos.mpr (maxDegreeAt_pos_of_nonempty_sized h𝒰_ne h𝒰_sz htn)
  have hn1δ_ge_one : (1 : ℝ) ≤ (n : ℝ) ^ (1 - δ) := Real.one_le_rpow hn_one.le (by linarith)
  have hδt_gt : (n : ℝ) ^ (1 - δ) < δ * (t : ℝ) := by linarith [(div_lt_iff₀ hδ_pos).mp ht_gt]
  have ht_pos : (0 : ℝ) < (t : ℝ) := by nlinarith
  have ht_gt_200 : 200 / ε < (t : ℝ) := by
    have hsqrt_gt : 200 / ε₀ < (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      simpa [Real.sqrt_sq (by positivity : 0 ≤ 200 / ε₀)] using
        Real.sqrt_lt_sqrt (sq_nonneg _) hn_sq200
    have hpow_le := Real.rpow_le_rpow_of_exponent_le hn_one.le (by linarith : (1 / 2 : ℝ) ≤ 1 - δ)
    have hdiv_le := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 200) hε₀_pos hε₀_le_ε
    nlinarith
  obtain ⟨Y, hYsp, hYbd⟩ : ∃ Y : Finset α, (𝒜.linkAt Y).IsRSpread (r / 2) ∧
      (t < #Y → (2 : ℝ) ^ (#Y - t) ≤ 1000 * Real.exp ((7 / 20) * ε * (t : ℝ))) := by
    by_cases hr_big : (n : ℝ) ^ (1 / δ) < r
    · exact find_spread_set_regime_large_r hε h𝒰_ne h𝒰_sz h𝒰_sp h𝒜_sub h𝒜_int h𝒜_card htn
        hn1000 (zero_lt_one.trans hn_one) hr_one hΔ_pos (hn1δ_ge_one.trans hδt_gt.le) hr_half
        hr_big
    · exact find_spread_set_regime_small_r hε h𝒰_ne h𝒰_sz h𝒰_sp h𝒜_sub h𝒜_int h𝒜_card htn
        hn1000 hn_one hr_one hΔ_pos hn_exp80 hδt_gt hr_half (not_lt.mp hr_big)
  refine ⟨Y, ?_, hYsp⟩
  by_contra hgt; push Not at hgt
  have htY : t < #Y := Nat.cast_lt.mp (show (t : ℝ) < (#Y : ℝ) by nlinarith)
  have h1000 : (1000 : ℝ) < (2 : ℝ) ^ (10 : ℝ) := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have hexp_pow2 : Real.exp ((7 / 20) * ε * (t : ℝ)) < (2 : ℝ) ^ ((7 / 10) * ε * (t : ℝ)) := by
    rw [Real.rpow_def_of_pos zero_lt_two]
    exact Real.exp_lt_exp.mpr (by nlinarith [half_lt_log_two, mul_pos hε ht_pos])
  have h2pow_lt : (2 : ℝ) ^ (((#Y - t : ℕ) : ℝ)) < (2 : ℝ) ^ (10 + (7 / 10) * ε * (t : ℝ)) := by
    rw [Real.rpow_natCast, Real.rpow_add zero_lt_two]
    exact (hYbd htY).trans_lt (mul_lt_mul'' h1000 hexp_pow2 (by norm_num) (Real.exp_pos _).le)
  have hexp_lt : ((#Y - t : ℕ) : ℝ) < 10 + (7 / 10) * ε * (t : ℝ) := by
    by_contra hge; push Not at hge
    exact not_lt_of_ge (Real.rpow_le_rpow_of_exponent_le one_le_two hge) h2pow_lt
  rw [Nat.cast_sub htY.le] at hexp_lt
  linarith [(div_lt_iff₀ hε).mp ht_gt_200]

/-- **Finding a Spread Set**: for every `ε > 0` with `δ = densityBoostDelta ε`, there exists
`n₀ : ℕ` such that for every finite ground type `α`, every nonempty `n`-uniform `(r, t)`-spread
family `𝒰`, and every `t`-intersecting subfamily `𝒜 ⊆ 𝒰` with `0.001 * c_t(𝒰) ≤ |𝒜|`, `t ≤ n`,
`n ^ (1 - δ) / δ < t`, `n ^ (99 / 100) < r`, and `n₀ < n`, there exists `Y` with
`#Y ≤ (1 + ε) * t` such that `𝒜.linkAt Y` is `(r / 2)`-spread. -/
theorem find_spread_set {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ {α : Type*} [Fintype α] [DecidableEq α] {n t : ℕ} {r : ℝ}
      {𝒰 𝒜 : Finset (Finset α)},
      𝒰.Nonempty → (𝒰 : Set (Finset α)).Sized n → IsRTSpread r t 𝒰 → 𝒜 ⊆ 𝒰 →
      (𝒜 : Set (Finset α)).IsTIntersecting t →
      (1 / 1000 : ℝ) * (𝒰.maxDegreeAt t : ℝ) ≤ (#𝒜 : ℝ) → t ≤ n →
      (n : ℝ) ^ (1 - densityBoostDelta ε) / densityBoostDelta ε < (t : ℝ) →
      (n : ℝ) ^ (99 / 100 : ℝ) < r → n₀ < n →
      ∃ Y : Finset α, (#Y : ℝ) ≤ (1 + ε) * (t : ℝ) ∧ (𝒜.linkAt Y).IsRSpread (r / 2) := by
  obtain ⟨n₀, hn₀⟩ := find_spread_set_of_sqrt_lt hε
  refine ⟨max 1 n₀, ?_⟩
  intro α _ _ n t r 𝒰 𝒜 h𝒰_ne h𝒰_sz h𝒰_sp h𝒜_sub h𝒜_int h𝒜_card htn ht_gt hr_gt hn_gt
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (le_max_left 1 n₀).trans_lt hn_gt
  have hsqrt_lt : Real.sqrt (n : ℝ) < r := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_lt_rpow_of_exponent_lt hn1 (by norm_num)).trans hr_gt
  exact hn₀ h𝒰_ne h𝒰_sz h𝒰_sp h𝒜_sub h𝒜_int h𝒜_card htn ht_gt hsqrt_lt
    ((le_max_right 1 n₀).trans_lt hn_gt)

end FindSpreadSet

/-! ### 2. Strong Spread Approximation -/

section StrongSpreadApprox

/-- Any nonempty subfamily `ℬ ⊆ 𝒜` of an `R`-spread family `𝒜` with `#𝒜 ≤ 3 * #ℬ` is
`(R / 3)`-spread. -/
theorem isRSpread_third_subfamily {α : Type*} [DecidableEq α] {R : ℝ} {𝒜 ℬ : Finset (Finset α)}
    (h : 𝒜.IsRSpread R) (hsub : ℬ ⊆ 𝒜) (hne : ℬ.Nonempty) (hcard : (#𝒜 : ℝ) ≤ 3 * (#ℬ : ℝ)) :
    ℬ.IsRSpread (R / 3) := by
  obtain ⟨hR, -, hsp⟩ := isRSpread_iff.mp h
  refine isRSpread_iff.mpr ⟨by positivity, hne, fun X ↦ ?_⟩
  by_cases hX : X = ∅
  · subst hX; simp
  · have hXpos : 1 ≤ #X :=
      Nat.one_le_iff_ne_zero.mpr (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hX))
    have h3le : (3 : ℝ) ≤ 3 ^ #X := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hXpos
    calc (#(ℬ.starAt X) : ℝ)
        ≤ (#(𝒜.starAt X) : ℝ) := by exact_mod_cast card_le_card (starAt_mono hsub X)
      _ ≤ R⁻¹ ^ #X * (3 * (#ℬ : ℝ)) :=
          (hsp X).trans (mul_le_mul_of_nonneg_left hcard (pow_nonneg (inv_nonneg.mpr hR.le) #X))
      _ = (3 * R⁻¹ ^ #X) * (#ℬ : ℝ) := by ring
      _ ≤ (3 ^ #X * R⁻¹ ^ #X) * (#ℬ : ℝ) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h3le (pow_nonneg (inv_nonneg.mpr hR.le) #X))
          (Nat.cast_nonneg _)
      _ = (R / 3)⁻¹ ^ #X * (#ℬ : ℝ) := by
          rw [div_eq_mul_inv, mul_inv, inv_inv, mul_pow]; ring

private lemma nat_log_bound_sqrt {n : ℕ} (hn : 2 ^ 26 ≤ n) :
    32 * (Nat.log 2 n + 1 : ℝ) ≤ Real.sqrt (n : ℝ) / 6 := by
  have hm_ind : ∀ m : ℕ, 13 ≤ m → 192 * (2 * m + 2) ≤ 2 ^ m := fun m hm ↦ by
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk : 13 ≤ k
      · have h1 := ih hk; rw [pow_succ]; omega
      · have hk12 : k = 12 := by omega
        subst hk12; norm_num
  set k : ℕ := Nat.log 2 n
  have hk_ge : 26 ≤ k := by
    have hmono := Nat.log_mono_right (b := 2) hn
    rwa [Nat.log_pow one_lt_two] at hmono
  set m : ℕ := k / 2
  have h1 : 192 * (k + 1) ≤ 2 ^ m :=
    (Nat.mul_le_mul_left 192 (by omega : k + 1 ≤ 2 * m + 2)).trans (hm_ind m (by omega))
  have h2m_sq : (2 ^ m) ^ 2 ≤ n :=
    (pow_mul 2 m 2).symm ▸ (Nat.pow_le_pow_right (by omega) (by omega)).trans
      (Nat.pow_log_le_self 2 (by omega))
  have hsqrt_ge : ((2 ^ m : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := by
    simpa [Real.sqrt_sq] using
      Real.sqrt_le_sqrt (by exact_mod_cast h2m_sq : (((2 ^ m : ℕ) : ℝ)) ^ 2 ≤ (n : ℝ))
  have h1_real : 192 * (k + 1 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast h1
  linarith

private lemma filter_inter_sdiff_isRSpread {α : Type*} [DecidableEq α]
    {n t a : ℕ} {r ε : ℝ} {𝒢 : Finset (Finset α)} {Y₁ Y₂ : Finset α}
    (h𝒢_sp : 𝒢.IsRSpread (r / 2)) (hY₂_le : (#Y₂ : ℝ) ≤ (1 + ε) * (t : ℝ))
    (hinter_lt : #(Y₁ ∩ Y₂) < t) (hx_le : t - #(Y₁ ∩ Y₂) ≤ 2 * (a + 1))
    (hε : 0 < ε) (hr_max : max (20 * ε * (t : ℝ)) (Real.sqrt (n : ℝ)) < r) (hn : 10000 ≤ n) :
    (𝒢.filter (fun P ↦ #(P ∩ (Y₂ \ Y₁)) ≤ a)).IsRSpread (r / 6) := by
  obtain ⟨hr2_pos, h𝒢_ne, h𝒢_star⟩ := isRSpread_iff.mp h𝒢_sp
  set D : Finset α := Y₂ \ Y₁
  set m : ℕ := a + 1
  set ℬ : Finset (Finset α) := 𝒢.filter (fun P ↦ #(P ∩ D) ≤ a)
  have hD_card : (#D : ℝ) ≤ ε * (t : ℝ) + ((t - #(Y₁ ∩ Y₂) : ℕ) : ℝ) := by
    have hadd : (#D : ℝ) + (#(Y₁ ∩ Y₂) : ℝ) = (#Y₂ : ℝ) := by
      exact_mod_cast (inter_comm Y₂ Y₁ ▸ card_sdiff_add_card_inter Y₂ Y₁)
    rw [Nat.cast_sub hinter_lt.le]; linarith
  have hcov : 𝒢 \ ℬ ⊆ (D.powersetCard m).biUnion (fun T ↦ 𝒢.starAt T) := fun P hP ↦ by
    obtain ⟨hP𝒢, hPnot⟩ := mem_sdiff.mp hP
    simp only [ℬ, mem_filter, hP𝒢, true_and, not_le] at hPnot
    obtain ⟨T, hTsub, hTc⟩ := exists_subset_card_eq (by omega : m ≤ #(P ∩ D))
    exact mem_biUnion.mpr ⟨T, mem_powersetCard.mpr ⟨hTsub.trans inter_subset_right, hTc⟩,
      mem_starAt.mpr ⟨hP𝒢, hTsub.trans inter_subset_left⟩⟩
  have hdiff_sum : (#(𝒢 \ ℬ) : ℝ) ≤ ((#D).choose m : ℝ) * (r / 2)⁻¹ ^ m * (#𝒢 : ℝ) := by
    calc (#(𝒢 \ ℬ) : ℝ) ≤ ∑ T ∈ D.powersetCard m, (#(𝒢.starAt T) : ℝ) := by
          exact_mod_cast (card_le_card hcov).trans card_biUnion_le
      _ ≤ ∑ _T ∈ D.powersetCard m, (r / 2)⁻¹ ^ m * (#𝒢 : ℝ) := sum_le_sum fun T hT ↦ by
          simpa [(mem_powersetCard.mp hT).2] using h𝒢_star T
      _ = ((#D).choose m : ℝ) * (r / 2)⁻¹ ^ m * (#𝒢 : ℝ) := by
          rw [sum_const, card_powersetCard, nsmul_eq_mul, mul_assoc]
  have hcoef_le : ((#D).choose m : ℝ) * (r / 2)⁻¹ ^ m ≤ 2 / 3 := by
    by_cases hmD : m ≤ #D
    · have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_pos a
      have hx_le' : ((t - #(Y₁ ∩ Y₂) : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hx_le
      have hDm_le : (#D : ℝ) / (m : ℝ) ≤ ε * (t : ℝ) + 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith [le_mul_of_one_le_right (by positivity : 0 ≤ ε * (t : ℝ)) hm_ge1]
      have hnum_le : Real.exp 1 * (#D : ℝ) / (m : ℝ) ≤ 3 * ε * (t : ℝ) + 6 := by
        rw [mul_div_assoc]
        nlinarith [exp_one_lt_three, show 0 ≤ (#D : ℝ) / (m : ℝ) by positivity]
      have hr_20 : 20 * ε * (t : ℝ) < r := (le_max_left _ _).trans_lt hr_max
      have hr_100 : 100 < r := by
        have hn' : (100 : ℝ) ^ 2 ≤ (n : ℝ) := by
          linarith [show (10000 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
        exact (by simpa [Real.sqrt_sq] using Real.sqrt_le_sqrt hn' :
          (100 : ℝ) ≤ Real.sqrt (n : ℝ)).trans_lt ((le_max_right _ _).trans_lt hr_max)
      have hbase_le : (Real.exp 1 * (#D : ℝ) / (m : ℝ)) / (r / 2) ≤ 2 / 3 := by
        rw [div_le_iff₀ hr2_pos]; linarith
      calc ((#D).choose m : ℝ) * (r / 2)⁻¹ ^ m
          ≤ (Real.exp 1 * (#D : ℝ) / (m : ℝ)) ^ m * (r / 2)⁻¹ ^ m :=
            mul_le_mul_of_nonneg_right (choose_le_exp_mul_div_pow hmD) (by positivity)
        _ = ((Real.exp 1 * (#D : ℝ) / (m : ℝ)) / (r / 2)) ^ m := by
            rw [← mul_pow, ← div_eq_mul_inv]
        _ ≤ (2 / 3 : ℝ) ^ 1 := (pow_le_pow_left₀ (by positivity) hbase_le m).trans
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos a))
        _ = 2 / 3 := pow_one _
    · rw [Nat.choose_eq_zero_of_lt (not_le.mp hmD), Nat.cast_zero, zero_mul]; norm_num
  have hdiff_le : (#(𝒢 \ ℬ) : ℝ) ≤ (2 / 3 : ℝ) * (#𝒢 : ℝ) :=
    hdiff_sum.trans (mul_le_mul_of_nonneg_right hcoef_le (Nat.cast_nonneg _))
  have hadd_card : (#(𝒢 \ ℬ) : ℝ) + (#ℬ : ℝ) = (#𝒢 : ℝ) := by
    exact_mod_cast card_sdiff_add_card_eq_card (filter_subset _ 𝒢)
  have h𝒢_pos : (0 : ℝ) < (#𝒢 : ℝ) := Nat.cast_pos.mpr h𝒢_ne.card_pos
  have hℬ_ne : ℬ.Nonempty := card_pos.mp (by exact_mod_cast (show (0 : ℝ) < (#ℬ : ℝ) by linarith))
  simpa [show (r / 2) / 3 = r / 6 by ring] using
    isRSpread_third_subfamily h𝒢_sp (filter_subset _ 𝒢) hℬ_ne (by linarith)

private lemma strong_spread_approx_iter {α : Type*} [Fintype α] [DecidableEq α]
    {n t : ℕ} {r ε : ℝ} {𝒰 𝒜 : Finset (Finset α)}
    (h𝒰_sz : (𝒰 : Set (Finset α)).Sized n) (h𝒜_sub : 𝒜 ⊆ 𝒰)
    (hstep : ∀ 𝒜c : Finset (Finset α), 𝒜c ⊆ 𝒜 →
      (1 / 1000 : ℝ) * (𝒰.maxDegreeAt t : ℝ) ≤ (#𝒜c : ℝ) →
      ∃ Y : Finset α, (#Y : ℝ) ≤ (1 + ε) * (t : ℝ) ∧ (𝒜c.linkAt Y).IsRSpread (r / 2)) :
    ∀ (k : ℕ) (𝒜c 𝒮 : Finset (Finset α)),
      #𝒜c = k → 𝒜c ⊆ 𝒜 → (∀ Y ∈ 𝒮, (#Y : ℝ) ≤ (1 + ε) * (t : ℝ)) →
      𝒜 \ 𝒜c ⊆ 𝒰.starUnion 𝒮 →
      (∀ Y ∈ 𝒮, ∃ 𝒢 : Finset (Finset α),
        𝒢.IsRSpread (r / 2) ∧ ∀ P ∈ 𝒢, Disjoint P Y ∧ P ∪ Y ∈ 𝒜 ∧ #P ≤ n) →
      ∃ 𝒮' 𝒜' : Finset (Finset α),
        (∀ Y ∈ 𝒮', (#Y : ℝ) ≤ (1 + ε) * (t : ℝ)) ∧
        (∀ Y ∈ 𝒮', ∃ 𝒢 : Finset (Finset α),
          𝒢.IsRSpread (r / 2) ∧ ∀ P ∈ 𝒢, Disjoint P Y ∧ P ∪ Y ∈ 𝒜 ∧ #P ≤ n) ∧
        𝒜' ⊆ 𝒜 ∧ 𝒜 \ 𝒜' ⊆ 𝒰.starUnion 𝒮' ∧
        (#𝒜' : ℝ) ≤ (1 / 1000 : ℝ) * (𝒰.maxDegreeAt t : ℝ) := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro 𝒜c 𝒮 hcard h𝒜c_sub h𝒮_le hcov hwit
    by_cases hbig : (1 / 1000 : ℝ) * (𝒰.maxDegreeAt t : ℝ) ≤ (#𝒜c : ℝ)
    · obtain ⟨Y, hY_le, hY_sp⟩ := hstep 𝒜c h𝒜c_sub hbig
      have hY_star_pos : 0 < #(𝒜c.starAt Y) := by
        rw [← card_linkAt]; exact (isRSpread_iff.mp hY_sp).2.1.card_pos
      have hlt : #(𝒜c \ 𝒜c.starAt Y) < k := by
        have := card_starAt_le_card 𝒜c Y
        rw [card_sdiff_of_subset (starAt_subset 𝒜c Y)]; omega
      refine ih _ hlt (𝒜c \ 𝒜c.starAt Y) (insert Y 𝒮) rfl (sdiff_subset.trans h𝒜c_sub)
        (fun B hB ↦ (mem_insert.mp hB).elim (fun hEq ↦ hEq ▸ hY_le) (h𝒮_le B))
        (fun A hA ↦ by
          obtain ⟨hA𝒜, hAnot⟩ := mem_sdiff.mp hA
          by_cases hAc : A ∈ 𝒜c
          · have hAstar : A ∈ 𝒜c.starAt Y := by
              by_contra hns; exact hAnot (mem_sdiff.mpr ⟨hAc, hns⟩)
            exact mem_starUnion.mpr
              ⟨h𝒜_sub hA𝒜, Y, mem_insert_self Y 𝒮, (mem_starAt.mp hAstar).2⟩
          · exact starUnion_mono_right 𝒰 (subset_insert Y 𝒮) (hcov (mem_sdiff.mpr ⟨hA𝒜, hAc⟩)))
        fun B hB ↦ (mem_insert.mp hB).elim (fun hEq ↦ by
          rw [hEq]; refine ⟨𝒜c.linkAt Y, hY_sp, fun P hP ↦ ?_⟩
          obtain ⟨hdisj, hmem⟩ := mem_linkAt.mp hP
          exact ⟨hdisj, h𝒜c_sub hmem,
            (card_le_card subset_union_left).trans_eq (h𝒰_sz (h𝒜_sub (h𝒜c_sub hmem)))⟩) (hwit B)
    · push Not at hbig
      exact ⟨𝒮, 𝒜c, h𝒮_le, hwit, h𝒜c_sub, hcov, hbig.le⟩

/-- **Strong Spread Approximation**: for every `ε > 0` with `δ = densityBoostDelta ε`, there
exists `n₀ : ℕ` such that for every finite ground type `α`, every nonempty `n`-uniform
`(r, t)`-spread family `𝒰`, and every `t`-intersecting subfamily `𝒜 ⊆ 𝒰` with
`0.001 * c_t(𝒰) ≤ |𝒜|`, `t ≤ n`, `max (20 * ε * t) √n < r`, `n ^ (1 - δ) / δ < t`, and `n₀ < n`,
there exist a `t`-intersecting family `𝒮` of sets of cardinality at most `(1 + ε) * t` and a
remainder `𝒜' ⊆ 𝒜` such that `𝒜 \ 𝒜' ⊆ 𝒰.starUnion 𝒮` and `|𝒜'| ≤ 0.001 * c_t(𝒰)`. -/
theorem strong_spread_approx {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ {α : Type*} [Fintype α] [DecidableEq α] {n t : ℕ} {r : ℝ}
      {𝒰 𝒜 : Finset (Finset α)},
      𝒰.Nonempty → (𝒰 : Set (Finset α)).Sized n → IsRTSpread r t 𝒰 → 𝒜 ⊆ 𝒰 →
      (𝒜 : Set (Finset α)).IsTIntersecting t →
      (1 / 1000 : ℝ) * (𝒰.maxDegreeAt t : ℝ) ≤ (#𝒜 : ℝ) → t ≤ n →
      max (20 * ε * (t : ℝ)) (Real.sqrt (n : ℝ)) < r →
      (n : ℝ) ^ (1 - densityBoostDelta ε) / densityBoostDelta ε < (t : ℝ) → n₀ < n →
      ∃ 𝒮 𝒜' : Finset (Finset α),
        (∀ Y ∈ 𝒮, (#Y : ℝ) ≤ (1 + ε) * (t : ℝ)) ∧ 𝒜' ⊆ 𝒜 ∧
        𝒜 \ 𝒜' ⊆ 𝒰.starUnion 𝒮 ∧
        (#𝒜' : ℝ) ≤ (1 / 1000 : ℝ) * (𝒰.maxDegreeAt t : ℝ) ∧
        (𝒮 : Set (Finset α)).IsTIntersecting t := by
  obtain ⟨n₀_find, hfind⟩ := find_spread_set_of_sqrt_lt hε
  refine ⟨max n₀_find (2 ^ 26), ?_⟩
  intro α _ _ n t r 𝒰 𝒜 h𝒰_ne h𝒰_sz h𝒰_sp h𝒜_sub h𝒜_int h𝒜_card htn hr_max ht_gt hn_gt
  have hn_find : n₀_find < n := (le_max_left _ _).trans_lt hn_gt
  have hn_26 : 2 ^ 26 ≤ n := ((le_max_right _ _).trans_lt hn_gt).le
  have hn_10000 : 10000 ≤ n := (by norm_num : 10000 ≤ 2 ^ 26).trans hn_26
  have hr_sqrt : Real.sqrt (n : ℝ) < r := (le_max_right _ _).trans_lt hr_max
  have hstep : ∀ 𝒜c : Finset (Finset α), 𝒜c ⊆ 𝒜 →
      (1 / 1000 : ℝ) * (𝒰.maxDegreeAt t : ℝ) ≤ (#𝒜c : ℝ) →
      ∃ Y : Finset α, (#Y : ℝ) ≤ (1 + ε) * (t : ℝ) ∧ (𝒜c.linkAt Y).IsRSpread (r / 2) :=
    fun 𝒜c hsub hbig ↦
      hfind h𝒰_ne h𝒰_sz h𝒰_sp (hsub.trans h𝒜_sub)
        (fun A hA B hB ↦ h𝒜_int (hsub hA) (hsub hB)) hbig htn ht_gt hr_sqrt hn_find
  obtain ⟨𝒮, 𝒜', h𝒮_le, hwit, h𝒜'_sub, hcov, h𝒜'_card⟩ :=
    strong_spread_approx_iter h𝒰_sz h𝒜_sub hstep #𝒜 𝒜 ∅ rfl Subset.rfl
      (by simp) (by simp) (by simp)
  refine ⟨𝒮, 𝒜', h𝒮_le, h𝒜'_sub, hcov, h𝒜'_card, ?_⟩
  intro Y_a hY_a Y_b hY_b
  by_contra hinter_lt; push Not at hinter_lt
  obtain ⟨𝒢₁, h𝒢₁_sp, h𝒢₁_prop⟩ := hwit Y_a hY_a
  obtain ⟨𝒢₂, h𝒢₂_sp, h𝒢₂_prop⟩ := hwit Y_b hY_b
  set x : ℕ := t - #(Y_a ∩ Y_b)
  set a₁ : ℕ := (x - 1) / 2
  set a₂ : ℕ := x / 2
  have hℬ₁_sp := filter_inter_sdiff_isRSpread h𝒢₁_sp (h𝒮_le Y_b hY_b) hinter_lt
    (by omega : x ≤ 2 * (a₁ + 1)) hε hr_max hn_10000
  have hℬ₂_sp := filter_inter_sdiff_isRSpread h𝒢₂_sp (h𝒮_le Y_a hY_a)
    (by rwa [inter_comm]) (by rw [inter_comm]; omega : t - #(Y_b ∩ Y_a) ≤ 2 * (a₂ + 1))
    hε hr_max hn_10000
  have hr6_log : 32 * (Nat.log 2 n + 1 : ℝ) ≤ r / 6 :=
    (nat_log_bound_sqrt hn_26).trans (by linarith)
  obtain ⟨F₁', hF₁', F₂', hF₂', hdisj₁₂⟩ := exists_disjoint_of_isRSpread hℬ₁_sp hℬ₂_sp
    (fun P hP ↦ (h𝒢₁_prop P (mem_filter.mp hP).1).2.2)
    (fun P hP ↦ (h𝒢₂_prop P (mem_filter.mp hP).1).2.2) hr6_log
  obtain ⟨hF₁'𝒢, hF₁'le⟩ := mem_filter.mp hF₁'
  obtain ⟨hF₂'𝒢, hF₂'le⟩ := mem_filter.mp hF₂'
  have hinter_sub : (F₁' ∪ Y_a) ∩ (F₂' ∪ Y_b) ⊆
      (Y_a ∩ Y_b) ∪ (F₁' ∩ (Y_b \ Y_a)) ∪ (F₂' ∩ (Y_a \ Y_b)) := fun z hz ↦ by
    obtain ⟨hz1, hz2⟩ := mem_inter.mp hz
    by_cases hza : z ∈ Y_a <;> by_cases hzb : z ∈ Y_b
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hza, hzb⟩))
    · exact mem_union_right _
        (mem_inter.mpr ⟨(mem_union.mp hz2).resolve_right hzb, mem_sdiff.mpr ⟨hza, hzb⟩⟩)
    · exact mem_union_left _ (mem_union_right _
        (mem_inter.mpr ⟨(mem_union.mp hz1).resolve_right hza, mem_sdiff.mpr ⟨hzb, hza⟩⟩))
    · exact (disjoint_left.mp hdisj₁₂ ((mem_union.mp hz1).resolve_right hza)
        ((mem_union.mp hz2).resolve_right hzb)).elim
  have hcard_inter : #((F₁' ∪ Y_a) ∩ (F₂' ∪ Y_b)) ≤
      #(Y_a ∩ Y_b) + #(F₁' ∩ (Y_b \ Y_a)) + #(F₂' ∩ (Y_a \ Y_b)) :=
    (card_le_card hinter_sub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have ht_le : t ≤ #((F₁' ∪ Y_a) ∩ (F₂' ∪ Y_b)) :=
    h𝒜_int (h𝒢₁_prop F₁' hF₁'𝒢).2.1 (h𝒢₂_prop F₂' hF₂'𝒢).2.1
  omega

end StrongSpreadApprox

/-! ### 3. Structure of Nontrivial `t`-Intersecting Cores -/

section StructureNontrivialCores

/-- A finite set family `𝒮` is *nontrivially `t`-intersecting* if it is nonempty,
`t`-intersecting, and not trivially `t`-intersecting. -/
def IsNontrivialTIntersecting {α : Type*} [DecidableEq α] (t : ℕ) (𝒮 : Finset (Finset α)) :
    Prop :=
  𝒮.Nonempty ∧ (𝒮 : Set (Finset α)).IsTIntersecting t ∧
    ¬ (𝒮 : Set (Finset α)).IsTriviallyTIntersecting t

/-- Definitional unfolding of `Papers.arxiv_2507_18629.IsNontrivialTIntersecting`. -/
theorem isNontrivialTIntersecting_def {α : Type*} [DecidableEq α] (t : ℕ)
    (𝒮 : Finset (Finset α)) :
    IsNontrivialTIntersecting t 𝒮 =
      (𝒮.Nonempty ∧ (𝒮 : Set (Finset α)).IsTIntersecting t ∧
        ¬ (𝒮 : Set (Finset α)).IsTriviallyTIntersecting t) := by rfl

/-- Simp characterization of `Papers.arxiv_2507_18629.IsNontrivialTIntersecting`. -/
@[simp, grind =] theorem isNontrivialTIntersecting_iff {α : Type*} [DecidableEq α]
    {t : ℕ} {𝒮 : Finset (Finset α)} :
    IsNontrivialTIntersecting t 𝒮 ↔
      𝒮.Nonempty ∧ (𝒮 : Set (Finset α)).IsTIntersecting t ∧
        ¬ (𝒮 : Set (Finset α)).IsTriviallyTIntersecting t := by rfl

/-- Every family satisfying `Papers.arxiv_2507_18629.IsNontrivialTIntersecting t` satisfies
`Finset.IsNontriviallyTIntersecting t` on any finite ground type. -/
theorem IsNontrivialTIntersecting.isNontriviallyTIntersecting {α : Type*} [Fintype α]
    [DecidableEq α] {t : ℕ} {𝒮 : Finset (Finset α)} (h : IsNontrivialTIntersecting t 𝒮) :
    𝒮.IsNontriviallyTIntersecting t :=
  isNontriviallyTIntersecting_iff_not_isTriviallyTIntersecting.mpr
    ⟨(isNontrivialTIntersecting_iff.mp h).2.1, (isNontrivialTIntersecting_iff.mp h).2.2⟩

/-- Whenever `t ≤ Fintype.card α`, `Papers.arxiv_2507_18629.IsNontrivialTIntersecting t` agrees
with `Finset.IsNontriviallyTIntersecting t`. -/
theorem isNontrivialTIntersecting_iff_isNontriviallyTIntersecting {α : Type*} [Fintype α]
    [DecidableEq α] {t : ℕ} {𝒮 : Finset (Finset α)} (ht : t ≤ Fintype.card α) :
    IsNontrivialTIntersecting t 𝒮 ↔ 𝒮.IsNontriviallyTIntersecting t := by
  rw [isNontrivialTIntersecting_iff, isNontriviallyTIntersecting_iff_not_isTriviallyTIntersecting]
  refine ⟨fun ⟨_, hint, hnot⟩ ↦ ⟨hint, hnot⟩, fun ⟨hint, hnot⟩ ↦ ⟨?_, hint, hnot⟩⟩
  by_contra hemp
  rw [not_nonempty_iff_eq_empty.mp hemp] at hnot
  obtain ⟨T, -, hTc⟩ := exists_subset_card_eq (s := (Finset.univ : Finset α)) (by simpa using ht)
  exact hnot (Set.isTriviallyTIntersecting_iff.mpr ⟨T, hTc, fun _ hF ↦ (notMem_empty _ hF).elim⟩)

/-- **Structure of Nontrivial `t`-Intersecting Cores** (for weakly `(r, t)`-spread families and
real spread parameter `r`): if `ε ∈ (0, 1)`, `24 * q ≤ ε * r`, `𝒜` is weakly `(r, t)`-spread, and
`𝒮` is a nontrivially `t`-intersecting family of sets of size at most `q`, then there exists a
`t`-element set `T` such that `|𝒜[𝒮]| ≤ ε * |𝒜[T]|`. -/
theorem structure_of_nontrivial_tIntersecting_of_isWeaklySpread {α : Type*} [Fintype α]
    [DecidableEq α] {q t : ℕ} {r ε : ℝ} {𝒜 𝒮 : Finset (Finset α)}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hεr : 24 * (q : ℝ) ≤ ε * r)
    (h𝒜 : 𝒜.IsWeaklySpread r t) (h𝒮_le : ∀ S ∈ 𝒮, #S ≤ q)
    (h𝒮 : IsNontrivialTIntersecting t 𝒮) :
    ∃ T : Finset α, #T = t ∧ (#(𝒜.starUnion 𝒮) : ℝ) ≤ ε * (#(𝒜.starAt T) : ℝ) := by
  obtain ⟨S₀, hS₀⟩ := (isNontrivialTIntersecting_iff.mp h𝒮).1
  have ht_card : t ≤ Fintype.card α :=
    (by simpa using (isNontrivialTIntersecting_iff.mp h𝒮).2.1 hS₀ hS₀ : t ≤ #S₀).trans
      (card_le_univ S₀)
  obtain ⟨T, hTc, hTmax⟩ := exists_card_starAt_eq_maxDegreeAt 𝒜 ht_card
  have hbound := kupavskii_nontrivial_cores h𝒜 h𝒮.isNontriviallyTIntersecting h𝒮_le
    hε.1.le hε.2.le hεr
  exact ⟨T, hTc, by rwa [← hTmax] at hbound⟩

/-- **Structure of Nontrivial `t`-Intersecting Cores** (for `(r, t)`-spread families and real
spread parameter `r`): if `ε ∈ (0, 1)`, `24 * q ≤ ε * r`, `𝒜` is `(r, t)`-spread on a finite
ground type `α`, and `𝒮` is a nontrivially `t`-intersecting family of sets of size at most `q`,
then there exists a `t`-element set `T` such that `|𝒜[𝒮]| ≤ ε * |𝒜[T]|`. -/
theorem structure_of_nontrivial_tIntersecting_of_isRTSpread {α : Type*} [Finite α]
    [DecidableEq α] {q t : ℕ} {r ε : ℝ} {𝒜 𝒮 : Finset (Finset α)}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hεr : 24 * (q : ℝ) ≤ ε * r)
    (h𝒜 : IsRTSpread r t 𝒜) (h𝒮_le : ∀ S ∈ 𝒮, #S ≤ q)
    (h𝒮 : IsNontrivialTIntersecting t 𝒮) :
    ∃ T : Finset α, #T = t ∧ (#(𝒜.starUnion 𝒮) : ℝ) ≤ ε * (#(𝒜.starAt T) : ℝ) := by
  classical
  have := Fintype.ofFinite α
  exact structure_of_nontrivial_tIntersecting_of_isWeaklySpread hε hεr
    (h𝒜.isWeaklySpread le_rfl) h𝒮_le h𝒮

/-- **Structure of Nontrivial `t`-Intersecting Cores** (integer parameter specialization): if
`ε ∈ (0, 1)`, `24 * q ≤ ε * r` (`r, q, t : ℕ`), `𝒜` is `(r, t)`-spread on a finite ground type
`α`, and `𝒮` is a nontrivially `t`-intersecting family of sets of size at most `q`, then there
exists a `t`-element set `T` such that `|𝒜[𝒮]| ≤ ε * |𝒜[T]|`. -/
theorem structure_of_nontrivial_tIntersecting {α : Type*} [Finite α] [DecidableEq α]
    {r q t : ℕ} {ε : ℝ} {𝒜 𝒮 : Finset (Finset α)}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hεr : 24 * (q : ℝ) ≤ ε * (r : ℝ))
    (h𝒜 : IsRTSpread (r : ℝ) t 𝒜) (h𝒮_le : ∀ S ∈ 𝒮, #S ≤ q)
    (h𝒮 : IsNontrivialTIntersecting t 𝒮) :
    ∃ T : Finset α, #T = t ∧ (#(𝒜.starUnion 𝒮) : ℝ) ≤ ε * (#(𝒜.starAt T) : ℝ) :=
  structure_of_nontrivial_tIntersecting_of_isRTSpread hε hεr h𝒜 h𝒮_le h𝒮

/-- On `Fin 2` with `t = 3`, the nonempty `(200, 3)`-spread family `𝒜 = {∅}` and the empty core
family `𝒮 = ∅` satisfy `∀ S ∈ 𝒮, #S ≤ 3` and `Finset.IsNontriviallyTIntersecting 3 ∅`, yet no
`3`-element subset `T : Finset (Fin 2)` exists; this witnesses why
`Papers.arxiv_2507_18629.IsNontrivialTIntersecting` requires `𝒮.Nonempty`. -/
theorem exists_isNontriviallyTIntersecting_not_exists_card_eq_fin_two :
    ∃ 𝒜 𝒮 : Finset (Finset (Fin 2)),
      𝒜.Nonempty ∧ IsRTSpread 200 3 𝒜 ∧ (∀ S ∈ 𝒮, #S ≤ 3) ∧
      𝒮.IsNontriviallyTIntersecting 3 ∧ ¬ ∃ T : Finset (Fin 2), #T = 3 := by
  let 𝒜 : Finset (Finset (Fin 2)) := {∅}
  refine ⟨𝒜, ∅, ⟨∅, mem_singleton_self _⟩, isRTSpread_iff.mpr ⟨by norm_num, fun T _ S ↦ ?_⟩,
    by simp, ?_, ?_⟩
  · by_cases hS : S = ∅
    · subst hS; simp
    · have hemp : (𝒜.linkAt T).starAt S = ∅ := eq_empty_iff_forall_notMem.mpr fun P hP ↦ by
        obtain ⟨hPlink, hSP⟩ := mem_starAt.mp hP
        obtain ⟨_, hmem⟩ := mem_linkAt.mp hPlink
        have hP0 : P = ∅ := subset_empty.mp (subset_union_left.trans (mem_singleton.mp hmem).le)
        exact hS (subset_empty.mp (hP0 ▸ hSP))
      rw [hemp, card_empty, Nat.cast_zero]; positivity
  · rw [isNontriviallyTIntersecting_iff_not_isTriviallyTIntersecting]
    exact ⟨fun _ hA ↦ (notMem_empty _ hA).elim,
      Set.not_isTriviallyTIntersecting_of_card_lt (by decide : Fintype.card (Fin 2) < 3) _⟩
  · rintro ⟨T, hTc⟩; have hle := card_le_univ T; rw [hTc, Fintype.card_fin] at hle; omega

end StructureNontrivialCores

end Papers.arxiv_2507_18629
