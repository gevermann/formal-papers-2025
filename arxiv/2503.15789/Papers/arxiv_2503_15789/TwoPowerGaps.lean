module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, "Distribution of
   $\theta-$powers and their sums", arXiv:2503.15789, https://arxiv.org/abs/2503.15789. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15789.TwoPowerLocal
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.Positivity

/-!
# Gaps in Sums of Two Powers and Fractional-Part Bounds

Formalizes the gap bounds for sums of two nonnegative integer $\theta$-powers across all
$\theta > 0$, together with the resulting modulo-one approximation bounds for sums of two powers
and single powers, from Siddharth Iyer, *Distribution of $\theta$-powers and their sums*
(`arXiv:2503.15789v1`, 2025).

## Main declarations

* `intOffset`, `intOffset_def`: the integer offset $l_\theta(x)$ obtained by flooring or ceiling
  the continuous offset $k_\theta(x)$.
* `exists_twoPowerSumSet_mem_Icc_of_lt_two`: gap estimate in
  $\{u^\theta + v^\theta : u, v \in \mathbb{N}\}$ for $\theta \in (0, 1) \cup (1, 2)$.
* `lowerPowApprox`, `upperPowApprox`: the floor and ceiling power approximations
  $f_{-,\theta}(x) = \lfloor x^{1/\theta} \rfloor^\theta$ and
  $f_{+,\theta}(x) = \lceil x^{1/\theta} \rceil^\theta$.
* `exists_twoPowerSumSet_mem_Icc_of_two_le`, `exists_twoPowerSumSet_mem_Icc_one`: gap estimates
  for $\theta \ge 2$ and $\theta = 1$.
* `exists_twoPowerSumSet_mem_Icc`, `exists_twoPowerSumSet_mem_Icc_at`: uniform and pointwise
  gap theorem for $\{u^\theta + v^\theta : u, v \in \mathbb{N}\}$ across all $\theta > 0$.
* `exists_two_rpow_distInt_le`, `inf'_two_rpow_distInt_le`: modulo-one approximation
  $\min_{1 \le u, v \le n} \|u^\theta + v^\theta - \alpha\| \le C_\theta n^{\theta - 3/2}$ for
  $\theta \in (0, 1) \cup (1, 3/2)$.
* `exists_single_rpow_distInt_le`, `inf'_single_rpow_distInt_le`: modulo-one approximation
  $\min_{1 \le a \le n} \|a^\theta - \alpha\| \le C_\theta n^{\theta - 1}$ for $\theta \in (0, 1)$.

## Source correspondence

`main.tex` (`arXiv:2503.15789v1`):

* Section 1, Lemma (lines 288–304): `exists_single_rpow_distInt_le`,
  `inf'_single_rpow_distInt_le`.
* Section 1, Corollary `\ref{cortwotheta}` (lines 306–312) & Section 4.3 (lines 751–769):
  `exists_two_rpow_distInt_le`, `inf'_two_rpow_distInt_le`.
* Section 1, Theorem `\ref{main5}` (lines 318–329): `exists_twoPowerSumSet_mem_Icc`,
  `exists_twoPowerSumSet_mem_Icc_at`.
* Section 4.1 (lines 703–732): `intOffset`, `exists_twoPowerSumSet_mem_Icc_of_lt_two`.
* Section 4.2 (lines 734–750): `lowerPowApprox`, `upperPowApprox`,
  `exists_twoPowerSumSet_mem_Icc_of_two_le`, and line 574 (`exists_twoPowerSumSet_mem_Icc_one`).

## Formalization Notes

* In Section 4.2 (lines 742–750), the bound $f_{+,\theta}(y) - y \le \theta \cdot y^{1 - 1/\theta}$
  with $y = x - f_{-,\theta}(x)$ fails when $0 < y < 1$ (since $f_{+,\theta}(y) = 1$) and can
  also fail for $y \ge 1$ because the mean value point in $(y^{1/\theta}, \lceil y^{1/\theta}
  \rceil)$ can exceed $y^{1/\theta}$. Splitting the estimate into $y < 1$ (where
  $f_{+,\theta}(y) - y \le 1$) and $1 \le y$ (with the factor $2^{\theta - 1}$ on
  $\lceil y^{1/\theta} \rceil \le 2 y^{1/\theta}$) establishes the full gap bound
  $x \le f_{+,\theta}(x - f_{-,\theta}(x)) + f_{-,\theta}(x) \le
  x + D_\theta x^{\Psi(\theta)}$ for $\theta \ge 2$.
-/

public section

namespace Papers.arxiv_2503_15789

/-! ### Integer offset and gap estimate for $\theta \in (0, 1) \cup (1, 2)$ -/

/-- The integer offset $l_\theta(x)$: $\lfloor k_\theta(x) \rfloor$ when $\theta < 1$, and
$\lceil k_\theta(x) \rceil$ when $\theta \ge 1$. -/
@[expose] noncomputable def intOffset (θ x : ℝ) : ℕ :=
  if θ < 1 then ⌊localOffset θ x⌋₊ else ⌈localOffset θ x⌉₊

/-- Definitional equality for `intOffset`. -/
theorem intOffset_def (θ x : ℝ) :
    intOffset θ x = if θ < 1 then ⌊localOffset θ x⌋₊ else ⌈localOffset θ x⌉₊ :=
  rfl

private lemma intOffset_le_localOffset_add_one {θ x : ℝ} (hk : 0 ≤ localOffset θ x) :
    (intOffset θ x : ℝ) ≤ localOffset θ x + 1 := by
  rw [intOffset_def]
  split_ifs
  · exact (Nat.floor_le hk).trans (le_add_of_nonneg_right zero_le_one)
  · exact (Nat.ceil_lt_add_one hk).le

private lemma abs_intOffset_sub_localOffset_le_one {θ x : ℝ} (hk : 0 ≤ localOffset θ x) :
    |(intOffset θ x : ℝ) - localOffset θ x| ≤ 1 := by
  rw [intOffset_def]
  split_ifs
  · have hle : (⌊localOffset θ x⌋₊ : ℝ) ≤ localOffset θ x := Nat.floor_le hk
    have hlt : localOffset θ x < (⌊localOffset θ x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith
  · have hle : localOffset θ x ≤ (⌈localOffset θ x⌉₊ : ℝ) := Nat.le_ceil _
    have hlt : (⌈localOffset θ x⌉₊ : ℝ) < localOffset θ x + 1 := Nat.ceil_lt_add_one hk
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith

private lemma le_localSymSum_intOffset {θ x : ℝ} (hθ0 : 0 < θ) (hθne : θ ≠ 1) (hθ2 : θ < 2)
    (hs_pos : 0 < (approxBase θ x : ℝ))
    (hk_mem : localOffset θ x ∈ Set.Icc 0 (approxBase θ x : ℝ))
    (hk_eq : localSymSum θ x (localOffset θ x) = x)
    (hl_le : (intOffset θ x : ℝ) ≤ (approxBase θ x : ℝ)) :
    x ≤ localSymSum θ x (intOffset θ x) := by
  have hl_mem : (intOffset θ x : ℝ) ∈ Set.Icc 0 (approxBase θ x : ℝ) :=
    ⟨Nat.cast_nonneg _, hl_le⟩
  calc x = localSymSum θ x (localOffset θ x) := hk_eq.symm
    _ ≤ localSymSum θ x (intOffset θ x) := by
        rw [localSymSum_def, localSymSum_def]
        rcases lt_or_gt_of_ne hθne with hlt1 | hgt1
        · have hl_le_k : (intOffset θ x : ℝ) ≤ localOffset θ x := by
            rw [intOffset_def, ite_eq_left hlt1]
            exact Nat.floor_le hk_mem.1
          exact (strictAntiOn_symPowerSum hθ0 hlt1 hs_pos).antitoneOn hl_mem hk_mem hl_le_k
        · have hk_le_l : localOffset θ x ≤ (intOffset θ x : ℝ) := by
            rw [intOffset_def, ite_eq_right (not_lt.mpr hgt1.le)]
            exact Nat.le_ceil _
          exact (strictMonoOn_symPowerSum hgt1 hθ2 hs_pos).monotoneOn hk_mem hl_mem hk_le_l

private lemma localSymSum_eq_rpow_mul_unitSymSum {θ x t : ℝ} (hs_pos : 0 < (approxBase θ x : ℝ))
    (ht : t ∈ Set.Icc 0 (approxBase θ x : ℝ)) :
    localSymSum θ x t = (approxBase θ x : ℝ) ^ θ * unitSymSum θ (t / (approxBase θ x : ℝ)) := by
  have h1 : 1 + t / (approxBase θ x : ℝ) = ((approxBase θ x : ℝ) + t) / (approxBase θ x : ℝ) := by
    field_simp [hs_pos.ne']
  have h2 : 1 - t / (approxBase θ x : ℝ) = ((approxBase θ x : ℝ) - t) / (approxBase θ x : ℝ) := by
    field_simp [hs_pos.ne']
  rw [localSymSum_def, symPowerSum_def, unitSymSum_def, h1, h2,
    Real.div_rpow (by linarith [ht.1]) hs_pos.le,
    Real.div_rpow (by linarith [ht.2]) hs_pos.le]
  have hsθ_ne : (approxBase θ x : ℝ) ^ θ ≠ 0 := (Real.rpow_pos_of_pos hs_pos θ).ne'
  field_simp [hsθ_ne]

private lemma exists_large_twoPowerSumSet_mem_Icc_of_lt_two {θ : ℝ} (hθ0 : 0 < θ) (hθne : θ ≠ 1)
    (hθ2 : θ < 2) :
    ∃ N ≥ (2 : ℝ), ∃ D > 0, ∀ x ≥ N,
      ∃ z ∈ twoPowerSumSet θ, z ∈ Set.Icc x (x + D * x ^ gapExponent θ) := by
  obtain ⟨N₁, hN₁2, hspec⟩ := localOffset_spec hθ0 hθne hθ2
  obtain ⟨N₂, _, C_k, hCk, hk_bound⟩ := exists_localOffset_le_rpow hθ0 hθne hθ2
  obtain ⟨c₁, _, hc₁, _, hasymp⟩ := approxBase_asymp hθ0
  obtain ⟨N₃, hN₃⟩ :=
    Metric.tendsto_atTop.mp (tendsto_localOffset_div_approxBase hθ0 hθne hθ2) (1 / 4) (by norm_num)
  let N : ℝ := max (max N₁ N₂) (max N₃ ((4 / c₁) ^ θ))
  let D : ℝ := (2 * θ * |θ - 1| + 48) * (C_k + 1) * c₁ ^ (θ - 2) + 1
  have hN2 : 2 ≤ N := hN₁2.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hD : 0 < D := by positivity
  refine ⟨N, hN2, D, hD, fun x hx ↦ ?_⟩
  have hx1 : N₁ ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx2 : N₂ ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hx3 : N₃ ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx4 : (4 / c₁) ^ θ ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hx_ge2 : 2 ≤ x := hN₁2.trans hx1
  have hx0 : 0 < x := by linarith
  have hx_ge1 : 1 ≤ x := by linarith
  have hs_pos : 0 < (approxBase θ x : ℝ) := by exact_mod_cast one_le_approxBase hθ0 hx_ge2
  have hk_mem : localOffset θ x ∈ Set.Icc 0 (approxBase θ x : ℝ) := (hspec x hx1).1
  have hk_eq : localSymSum θ x (localOffset θ x) = x := (hspec x hx1).2
  have hs_low : c₁ * x ^ (1 / θ) ≤ (approxBase θ x : ℝ) := (hasymp x hx_ge2).1
  have hs_ge4 : 4 ≤ (approxBase θ x : ℝ) := by
    have h4 : 4 / c₁ ≤ x ^ (1 / θ) := by
      have hpow := Real.rpow_le_rpow (by positivity) hx4 (div_nonneg zero_le_one hθ0.le)
      rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hθ0.ne', Real.rpow_one] at hpow
    calc (4 : ℝ) = c₁ * (4 / c₁) := by field_simp [hc₁.ne']
      _ ≤ c₁ * x ^ (1 / θ) := mul_le_mul_of_nonneg_left h4 hc₁.le
      _ ≤ (approxBase θ x : ℝ) := hs_low
  let z_k : ℝ := localOffset θ x / (approxBase θ x : ℝ)
  let z_l : ℝ := (intOffset θ x : ℝ) / (approxBase θ x : ℝ)
  have hzk0 : 0 ≤ z_k := div_nonneg hk_mem.1 hs_pos.le
  have hzl0 : 0 ≤ z_l := div_nonneg (Nat.cast_nonneg _) hs_pos.le
  have hzk_lt : z_k < 1 / 4 := by
    have hdist := hN₃ x hx3
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hzk0] at hdist
  have hzl_le_half : z_l ≤ 1 / 2 := by
    have hl_le : (intOffset θ x : ℝ) ≤ localOffset θ x + 1 :=
      intOffset_le_localOffset_add_one hk_mem.1
    have hinv_le : 1 / (approxBase θ x : ℝ) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) hs_ge4
    calc z_l = (intOffset θ x : ℝ) / (approxBase θ x : ℝ) := rfl
      _ ≤ (localOffset θ x + 1) / (approxBase θ x : ℝ) :=
          div_le_div_of_nonneg_right hl_le hs_pos.le
      _ = z_k + 1 / (approxBase θ x : ℝ) := by ring
      _ ≤ 1 / 4 + 1 / 4 := add_le_add hzk_lt.le hinv_le
      _ = 1 / 2 := by norm_num
  have hzk_le_half : z_k ≤ 1 / 2 := hzk_lt.le.trans (by norm_num)
  have hl_le_s : (intOffset θ x : ℝ) ≤ (approxBase θ x : ℝ) := by
    rw [← (div_le_one hs_pos)]
    exact hzl_le_half.trans (by norm_num)
  have hl_le_s_nat : intOffset θ x ≤ approxBase θ x := Nat.cast_le.mp hl_le_s
  have hl_mem : (intOffset θ x : ℝ) ∈ Set.Icc 0 (approxBase θ x : ℝ) :=
    ⟨Nat.cast_nonneg _, hl_le_s⟩
  refine ⟨localSymSum θ x (intOffset θ x), ?_, ?_, ?_⟩
  · rw [mem_twoPowerSumSet_iff]
    refine ⟨approxBase θ x + intOffset θ x, approxBase θ x - intOffset θ x, ?_⟩
    rw [localSymSum_def, symPowerSum_def, Nat.cast_add, Nat.cast_sub hl_le_s_nat]
  · exact le_localSymSum_intOffset hθ0 hθne hθ2 hs_pos hk_mem hk_eq hl_le_s
  · have hsub_eq : localSymSum θ x (intOffset θ x) - x =
        localSymSum θ x (intOffset θ x) - localSymSum θ x (localOffset θ x) := by
      rw [hk_eq]
    have hdiff_eq : localSymSum θ x (intOffset θ x) - x =
        (approxBase θ x : ℝ) ^ θ * (unitSymSum θ z_l - unitSymSum θ z_k) := by
      rw [hsub_eq, localSymSum_eq_rpow_mul_unitSymSum hs_pos hl_mem,
        localSymSum_eq_rpow_mul_unitSymSum hs_pos hk_mem, mul_sub]
    have hdiff_le : localSymSum θ x (intOffset θ x) - x ≤ D * x ^ gapExponent θ := by
      have hG_bound : |unitSymSum θ z_l - unitSymSum θ z_k| ≤
          (2 * θ * |θ - 1| + 48) * ((localOffset θ x + 1) / (approxBase θ x : ℝ)) *
            (1 / (approxBase θ x : ℝ)) := by
        let a : ℝ := min z_k z_l
        let b : ℝ := max z_k z_l
        have ha0 : 0 ≤ a := le_min hzk0 hzl0
        have hb_half : b ≤ 1 / 2 := max_le hzk_le_half hzl_le_half
        have habs_eq : |unitSymSum θ z_l - unitSymSum θ z_k| =
            |unitSymSum θ b - unitSymSum θ a| := by
          rcases le_total z_k z_l with h | h
          · simp [a, b, min_eq_left h, max_eq_right h]
          · simp [a, b, min_eq_right h, max_eq_left h, abs_sub_comm]
        have hk0 : 0 ≤ localOffset θ x := hk_mem.1
        rcases eq_or_lt_of_le (min_le_max : a ≤ b) with heq | hlt
        · change a = b at heq
          rw [habs_eq, heq, sub_self, abs_zero]
          positivity
        · obtain ⟨m, hm, hslope⟩ := exists_hasDerivAt_eq_slope (unitSymSum θ)
            (fun z ↦ θ * (1 + z) ^ (θ - 1) - θ * (1 - z) ^ (θ - 1)) hlt
            (fun z hz ↦ (hasDerivAt_unitSymSum (by linarith [ha0, hz.1])
              (by linarith [hb_half, hz.2])).continuousAt.continuousWithinAt)
            (fun z hz ↦ hasDerivAt_unitSymSum (by linarith [ha0, hz.1])
              (by linarith [hb_half, hz.2]))
          have hm_mem : m ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨ha0.trans hm.1.le, hm.2.le.trans hb_half⟩
          have hm0 : 0 ≤ m := hm_mem.1
          have hm_deriv : θ * (1 + m) ^ (θ - 1) - θ * (1 - m) ^ (θ - 1) =
              deriv (unitSymSum θ) m :=
            (hasDerivAt_unitSymSum (by linarith [hm_mem.1]) (by linarith [hm_mem.2])).deriv.symm
          have htaylor := (unitSymSum_taylor_bounds hθ0 hθ2 (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
            hm_mem).2
          have hderiv_bound : |deriv (unitSymSum θ) m| ≤ (2 * θ * |θ - 1| + 48) * m := by
            linarith [htaylor]
          have hm_le_upp : m ≤ (localOffset θ x + 1) / (approxBase θ x : ℝ) := by
            have hb_le : b ≤ (localOffset θ x + 1) / (approxBase θ x : ℝ) := by
              refine max_le ?_ ?_
              · exact div_le_div_of_nonneg_right (by linarith) hs_pos.le
              · exact div_le_div_of_nonneg_right
                  (intOffset_le_localOffset_add_one hk_mem.1) hs_pos.le
            exact hm.2.le.trans hb_le
          have hba_le : b - a ≤ 1 / (approxBase θ x : ℝ) := by
            calc b - a = |z_l - z_k| := max_sub_min_eq_abs z_k z_l
              _ = |(intOffset θ x : ℝ) - localOffset θ x| / (approxBase θ x : ℝ) := by
                  dsimp only [z_l, z_k]
                  rw [← sub_div, abs_div, abs_of_pos hs_pos]
              _ ≤ 1 / (approxBase θ x : ℝ) :=
                  div_le_div_of_nonneg_right (abs_intOffset_sub_localOffset_le_one hk_mem.1)
                    hs_pos.le
          have hba_pos : 0 < b - a := sub_pos.mpr hlt
          have hslope' : θ * (1 + m) ^ (θ - 1) - θ * (1 - m) ^ (θ - 1) =
              (unitSymSum θ b - unitSymSum θ a) / (b - a) := hslope
          have hslope_eq : unitSymSum θ b - unitSymSum θ a =
              deriv (unitSymSum θ) m * (b - a) := by
            rw [← hm_deriv]
            exact ((eq_div_iff hba_pos.ne').mp hslope').symm
          rw [habs_eq, hslope_eq, abs_mul, abs_of_pos hba_pos]
          calc |deriv (unitSymSum θ) m| * (b - a)
              ≤ ((2 * θ * |θ - 1| + 48) * m) * (1 / (approxBase θ x : ℝ)) :=
                  mul_le_mul hderiv_bound hba_le hba_pos.le (by positivity)
            _ ≤ (2 * θ * |θ - 1| + 48) * ((localOffset θ x + 1) / (approxBase θ x : ℝ)) *
                  (1 / (approxBase θ x : ℝ)) := by
                  gcongr
      have hk1_le : localOffset θ x + 1 ≤ (C_k + 1) * x ^ (1 / (2 * θ)) := by
        have h1 : 1 ≤ x ^ (1 / (2 * θ)) := Real.one_le_rpow hx_ge1 (by positivity)
        linarith [hk_bound x hx2]
      have hs_pow_bound : (approxBase θ x : ℝ) ^ (θ - 2) ≤ c₁ ^ (θ - 2) * x ^ (1 - 2 / θ) := by
        have hle := Real.rpow_le_rpow_of_nonpos (mul_pos hc₁ (Real.rpow_pos_of_pos hx0 _))
          hs_low (by linarith : θ - 2 ≤ 0)
        refine hle.trans_eq ?_
        rw [Real.mul_rpow hc₁.le (Real.rpow_nonneg hx0.le _), ← Real.rpow_mul hx0.le]
        congr 2
        field_simp [hθ0.ne']
      have hexp_eq : x ^ (1 - 2 / θ) * x ^ (1 / (2 * θ)) = x ^ gapExponent θ := by
        rw [← Real.rpow_add hx0]
        congr 1
        rcases lt_or_gt_of_ne hθne with hlt1 | hgt1
        · rw [gapExponent_of_lt_one hlt1]; ring
        · rw [gapExponent_of_one_lt_of_lt_two hgt1 hθ2]; ring
      have hs_mul_div : (approxBase θ x : ℝ) ^ θ / (approxBase θ x : ℝ) / (approxBase θ x : ℝ) =
          (approxBase θ x : ℝ) ^ (θ - 2) := by
        rw [Real.rpow_sub hs_pos, Real.rpow_two, div_div, sq]
      calc localSymSum θ x (intOffset θ x) - x
          ≤ |localSymSum θ x (intOffset θ x) - x| := le_abs_self _
        _ = (approxBase θ x : ℝ) ^ θ * |unitSymSum θ z_l - unitSymSum θ z_k| := by
            rw [hdiff_eq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs_pos θ)]
        _ ≤ (approxBase θ x : ℝ) ^ θ * ((2 * θ * |θ - 1| + 48) *
              ((localOffset θ x + 1) / (approxBase θ x : ℝ)) * (1 / (approxBase θ x : ℝ))) :=
            mul_le_mul_of_nonneg_left hG_bound (Real.rpow_nonneg hs_pos.le θ)
        _ = (2 * θ * |θ - 1| + 48) * (localOffset θ x + 1) *
              ((approxBase θ x : ℝ) ^ θ / (approxBase θ x : ℝ) / (approxBase θ x : ℝ)) := by
            ring
        _ = (2 * θ * |θ - 1| + 48) * (localOffset θ x + 1) * (approxBase θ x : ℝ) ^ (θ - 2) := by
            rw [hs_mul_div]
        _ ≤ (2 * θ * |θ - 1| + 48) * ((C_k + 1) * x ^ (1 / (2 * θ))) *
              (c₁ ^ (θ - 2) * x ^ (1 - 2 / θ)) := by
            gcongr
        _ = (2 * θ * |θ - 1| + 48) * (C_k + 1) * c₁ ^ (θ - 2) *
              (x ^ (1 - 2 / θ) * x ^ (1 / (2 * θ))) := by ring
        _ = (D - 1) * x ^ gapExponent θ := by
            rw [hexp_eq]; dsimp only [D]; ring
        _ ≤ D * x ^ gapExponent θ := by
            gcongr; linarith
    linarith

/-- Gap bound in $\{u^\theta + v^\theta : u, v \in \mathbb{N}\}$ for
$\theta \in (0, 1) \cup (1, 2)$. -/
theorem exists_twoPowerSumSet_mem_Icc_of_lt_two {θ : ℝ} (hθ0 : 0 < θ) (hθne : θ ≠ 1)
    (hθ2 : θ < 2) :
    ∃ D > 0, ∀ x : ℝ, 1 ≤ x →
      ∃ z ∈ twoPowerSumSet θ, z ∈ Set.Icc x (x + D * x ^ gapExponent θ) := by
  obtain ⟨N, _, D₁, hD₁, hlarge⟩ := exists_large_twoPowerSumSet_mem_Icc_of_lt_two hθ0 hθne hθ2
  have hN0 : 0 < N := by linarith
  let m₀ : ℝ := min 1 (N ^ gapExponent θ)
  have hm₀ : 0 < m₀ := lt_min zero_lt_one (Real.rpow_pos_of_pos hN0 _)
  let D : ℝ := max D₁ ((N ^ (1 / θ) + 1) ^ θ / m₀)
  refine ⟨D, lt_of_lt_of_le hD₁ (le_max_left _ _), fun x hx ↦ ?_⟩
  rcases le_or_gt N x with hNx | hxN
  · obtain ⟨z, hz_mem, hzx, hzu⟩ := hlarge x hNx
    have hD₁_le : D₁ ≤ D := le_max_left _ _
    have hxp : 0 ≤ x ^ gapExponent θ := Real.rpow_nonneg (by linarith) _
    exact ⟨z, hz_mem, hzx, hzu.trans (by gcongr)⟩
  · have hx0 : 0 ≤ x := by linarith
    let u : ℕ := ⌈x ^ (1 / θ)⌉₊
    refine ⟨(u : ℝ) ^ θ + ((0 : ℕ) : ℝ) ^ θ, mem_twoPowerSumSet_iff.mpr ⟨u, 0, rfl⟩, ?_, ?_⟩
    · rw [Nat.cast_zero, Real.zero_rpow hθ0.ne', add_zero]
      have hceil : x ^ (1 / θ) ≤ (u : ℝ) := Nat.le_ceil _
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hx0 _) hceil hθ0.le
      rwa [← Real.rpow_mul hx0, one_div_mul_cancel hθ0.ne', Real.rpow_one] at hpow
    · rw [Nat.cast_zero, Real.zero_rpow hθ0.ne', add_zero]
      have hu_lt : (u : ℝ) ≤ N ^ (1 / θ) + 1 := by
        have h1 : (u : ℝ) ≤ x ^ (1 / θ) + 1 := (Nat.ceil_lt_add_one (Real.rpow_nonneg hx0 _)).le
        have h2 : x ^ (1 / θ) ≤ N ^ (1 / θ) :=
          Real.rpow_le_rpow hx0 hxN.le (div_nonneg zero_le_one hθ0.le)
        linarith
      have hpow_le : (u : ℝ) ^ θ ≤ (N ^ (1 / θ) + 1) ^ θ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hu_lt hθ0.le
      have hm₀_le : m₀ ≤ x ^ gapExponent θ := by
        rcases le_total 0 (gapExponent θ) with hpsi | hpsi
        · exact (min_le_left _ _).trans (Real.one_le_rpow hx hpsi)
        · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (by linarith) hxN.le hpsi)
      have hupp : (N ^ (1 / θ) + 1) ^ θ ≤ D * x ^ gapExponent θ := by
        have h1 : (N ^ (1 / θ) + 1) ^ θ / m₀ ≤ D := le_max_right _ _
        have h2 : (N ^ (1 / θ) + 1) ^ θ ≤ D * m₀ := (div_le_iff₀ hm₀).mp h1
        exact h2.trans (mul_le_mul_of_nonneg_left hm₀_le (lt_of_lt_of_le hD₁ (le_max_left _ _)).le)
      linarith

/-! ### Floor and ceiling power approximations and the case $\theta \ge 2$ -/

/-- The lower $\theta$-power approximation
$f_{-,\theta}(x) = \lfloor x^{1/\theta} \rfloor^\theta$. -/
@[expose] noncomputable def lowerPowApprox (θ x : ℝ) : ℝ :=
  (⌊x ^ (1 / θ)⌋₊ : ℝ) ^ θ

/-- Definitional equality for `lowerPowApprox`. -/
theorem lowerPowApprox_def (θ x : ℝ) :
    lowerPowApprox θ x = (⌊x ^ (1 / θ)⌋₊ : ℝ) ^ θ :=
  rfl

/-- The upper $\theta$-power approximation
$f_{+,\theta}(x) = \lceil x^{1/\theta} \rceil^\theta$. -/
@[expose] noncomputable def upperPowApprox (θ x : ℝ) : ℝ :=
  (⌈x ^ (1 / θ)⌉₊ : ℝ) ^ θ

/-- Definitional equality for `upperPowApprox`. -/
theorem upperPowApprox_def (θ x : ℝ) :
    upperPowApprox θ x = (⌈x ^ (1 / θ)⌉₊ : ℝ) ^ θ :=
  rfl

/-- Lower-approximation bound $f_{-,\theta}(x) \le x$ for $\theta > 0$ and $x \ge 0$. -/
theorem lowerPowApprox_le {θ x : ℝ} (hθ : 0 < θ) (hx : 0 ≤ x) : lowerPowApprox θ x ≤ x := by
  rw [lowerPowApprox_def]
  have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _)
    (Nat.floor_le (Real.rpow_nonneg hx (1 / θ))) hθ.le
  rwa [← Real.rpow_mul hx, one_div_mul_cancel hθ.ne', Real.rpow_one] at h1

/-- Upper-approximation bound $x \le f_{+,\theta}(x)$ for $\theta > 0$ and $x \ge 0$. -/
theorem le_upperPowApprox {θ x : ℝ} (hθ : 0 < θ) (hx : 0 ≤ x) : x ≤ upperPowApprox θ x := by
  rw [upperPowApprox_def]
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hx (1 / θ)) (Nat.le_ceil _) hθ.le
  rwa [← Real.rpow_mul hx, one_div_mul_cancel hθ.ne', Real.rpow_one] at h1

private lemma rpow_sub_rpow_le_of_one_le {θ a b : ℝ} (hθ : 1 ≤ θ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hdiff : b - a ≤ 1) :
    b ^ θ - a ^ θ ≤ θ * b ^ (θ - 1) := by
  have hθ0 : 0 < θ := by linarith
  have hb : 0 ≤ b := ha.trans hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [sub_self]
    positivity
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ θ)
      (fun t ↦ θ * t ^ (θ - 1)) hlt
      (fun t ht ↦ (continuousOn_id.rpow_const (fun _ _ ↦ Or.inr hθ0.le)).continuousWithinAt ht)
      (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_le_of_lt ha ht.1).ne'))
    have hba_pos : 0 < b - a := sub_pos.mpr hlt
    have heq : b ^ θ - a ^ θ = θ * c ^ (θ - 1) * (b - a) := by
      rw [eq_div_iff hba_pos.ne'] at hslope
      linarith
    have hc_pow : c ^ (θ - 1) ≤ b ^ (θ - 1) :=
      Real.rpow_le_rpow (ha.trans hc.1.le) hc.2.le (by linarith)
    rw [heq]
    calc θ * c ^ (θ - 1) * (b - a)
        ≤ θ * b ^ (θ - 1) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hc_pow hθ0.le) hdiff hba_pos.le (by positivity)
      _ = θ * b ^ (θ - 1) := mul_one _

/-- Mean-value upper bound $x - f_{-,\theta}(x) \le \theta x^{1 - 1/\theta}$ for $\theta \ge 1$
and $x \ge 0$. -/
theorem sub_lowerPowApprox_le {θ x : ℝ} (hθ : 1 ≤ θ) (hx : 0 ≤ x) :
    x - lowerPowApprox θ x ≤ θ * x ^ (1 - 1 / θ) := by
  have hθ0 : 0 < θ := by linarith
  have hxpow_eq : (x ^ (1 / θ)) ^ θ = x := by
    rw [← Real.rpow_mul hx, one_div_mul_cancel hθ0.ne', Real.rpow_one]
  have hdiff : x ^ (1 / θ) - (⌊x ^ (1 / θ)⌋₊ : ℝ) ≤ 1 := by
    linarith [Nat.lt_floor_add_one (x ^ (1 / θ))]
  have hmvt := rpow_sub_rpow_le_of_one_le hθ (Nat.cast_nonneg _)
    (Nat.floor_le (Real.rpow_nonneg hx _)) hdiff
  rw [hxpow_eq, ← lowerPowApprox_def] at hmvt
  refine hmvt.trans_eq ?_
  rw [← Real.rpow_mul hx]
  congr 2
  field_simp [hθ0.ne']

/-- Repaired small-remainder bound $f_{+,\theta}(y) - y \le 1$ when $0 \le y < 1$ and
$\theta > 0$. -/
theorem upperPowApprox_sub_le_one_of_lt_one {θ y : ℝ} (hθ : 0 < θ) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    upperPowApprox θ y - y ≤ 1 := by
  rw [upperPowApprox_def]
  rcases eq_or_lt_of_le hy0 with rfl | hy_pos
  · have h0 : (0 : ℝ) ^ (1 / θ) = 0 := Real.zero_rpow (one_div_pos.mpr hθ).ne'
    rw [h0, Nat.ceil_zero, Nat.cast_zero, Real.zero_rpow hθ.ne']
    norm_num
  · have hpow_pos : 0 < y ^ (1 / θ) := Real.rpow_pos_of_pos hy_pos _
    have hpow_lt : y ^ (1 / θ) < 1 := Real.rpow_lt_one hy0 hy1 (one_div_pos.mpr hθ)
    have hceil_eq : ⌈y ^ (1 / θ)⌉₊ = 1 :=
      le_antisymm (Nat.ceil_le.mpr (by exact_mod_cast hpow_lt.le))
        (Nat.one_le_ceil_iff.mpr hpow_pos)
    rw [hceil_eq, Nat.cast_one, Real.one_rpow]
    linarith

/-- Repaired large-remainder bound $f_{+,\theta}(y) - y \le \theta \cdot 2^{\theta - 1}
y^{1 - 1/\theta}$ when $1 \le y$ and $\theta \ge 1$. -/
theorem upperPowApprox_sub_le_of_one_le {θ y : ℝ} (hθ : 1 ≤ θ) (hy : 1 ≤ y) :
    upperPowApprox θ y - y ≤ θ * (2 : ℝ) ^ (θ - 1) * y ^ (1 - 1 / θ) := by
  have hθ0 : 0 < θ := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hypow_eq : (y ^ (1 / θ)) ^ θ = y := by
    rw [← Real.rpow_mul hy0, one_div_mul_cancel hθ0.ne', Real.rpow_one]
  have hdiff : (⌈y ^ (1 / θ)⌉₊ : ℝ) - y ^ (1 / θ) ≤ 1 := by
    linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg hy0 (1 / θ))]
  have hmvt := rpow_sub_rpow_le_of_one_le hθ (Real.rpow_nonneg hy0 _) (Nat.le_ceil _) hdiff
  rw [hypow_eq, ← upperPowApprox_def] at hmvt
  have hceil_le : (⌈y ^ (1 / θ)⌉₊ : ℝ) ≤ 2 * y ^ (1 / θ) := by
    have hy_pow_ge : 1 ≤ y ^ (1 / θ) := Real.one_le_rpow hy (one_div_pos.mpr hθ0).le
    linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg hy0 (1 / θ))]
  have hpow_le : (⌈y ^ (1 / θ)⌉₊ : ℝ) ^ (θ - 1) ≤ (2 : ℝ) ^ (θ - 1) * y ^ (1 - 1 / θ) := by
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hceil_le (by linarith : 0 ≤ θ - 1)
    refine h1.trans_eq ?_
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hy0 _), ← Real.rpow_mul hy0]
    congr 2
    field_simp [hθ0.ne']
  calc upperPowApprox θ y - y
      ≤ θ * (⌈y ^ (1 / θ)⌉₊ : ℝ) ^ (θ - 1) := hmvt
    _ ≤ θ * ((2 : ℝ) ^ (θ - 1) * y ^ (1 - 1 / θ)) := mul_le_mul_of_nonneg_left hpow_le hθ0.le
    _ = θ * (2 : ℝ) ^ (θ - 1) * y ^ (1 - 1 / θ) := by ring

/-- Gap bound in $\{u^\theta + v^\theta : u, v \in \mathbb{N}\}$ for $\theta \ge 2$. -/
theorem exists_twoPowerSumSet_mem_Icc_of_two_le {θ : ℝ} (hθ : 2 ≤ θ) :
    ∃ D > 0, ∀ x : ℝ, 1 ≤ x →
      ∃ z ∈ twoPowerSumSet θ, z ∈ Set.Icc x (x + D * x ^ gapExponent θ) := by
  have hθ0 : 0 < θ := by linarith
  have hθ1 : 1 ≤ θ := by linarith
  let D : ℝ := θ ^ (2 - 1 / θ) * (2 : ℝ) ^ (θ - 1) + 1
  refine ⟨D, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 ≤ x := by linarith
  let v : ℕ := ⌊x ^ (1 / θ)⌋₊
  let y : ℝ := x - lowerPowApprox θ x
  let u : ℕ := ⌈y ^ (1 / θ)⌉₊
  have hy0 : 0 ≤ y := sub_nonneg.mpr (lowerPowApprox_le hθ0 hx0)
  have hu_eq : (u : ℝ) ^ θ = upperPowApprox θ y := (upperPowApprox_def θ y).symm
  have hv_eq : (v : ℝ) ^ θ = lowerPowApprox θ x := (lowerPowApprox_def θ x).symm
  have hge : x ≤ (u : ℝ) ^ θ + (v : ℝ) ^ θ := by
    have hu := le_upperPowApprox hθ0 hy0
    have hy : y = x - (v : ℝ) ^ θ := by rw [hv_eq]
    rw [hu_eq]
    linarith
  have hpsi_nonneg : 0 ≤ gapExponent θ := by
    rw [gapExponent_of_two_le hθ]
    have h1 : (1 - 1 / θ) ^ 2 = 1 - 2 / θ + 1 / θ ^ 2 := by ring
    rw [← h1]
    exact sq_nonneg _
  have hdiff : (u : ℝ) ^ θ + (v : ℝ) ^ θ - x ≤ D * x ^ gapExponent θ := by
    have heq : (u : ℝ) ^ θ + (v : ℝ) ^ θ - x = upperPowApprox θ y - y := by
      rw [hu_eq, hv_eq]
      dsimp only [y]
      ring
    rw [heq]
    rcases lt_or_ge y 1 with hy1 | hy1
    · have h1 := upperPowApprox_sub_le_one_of_lt_one hθ0 hy0 hy1
      have hpos : 0 ≤ θ ^ (2 - 1 / θ) * (2 : ℝ) ^ (θ - 1) := by positivity
      have hD1 : 1 ≤ D := by dsimp only [D]; linarith
      have hxp : 1 ≤ x ^ gapExponent θ := Real.one_le_rpow hx hpsi_nonneg
      exact h1.trans (by nlinarith)
    · have h1 := upperPowApprox_sub_le_of_one_le hθ1 hy1
      have hy_upp : y ≤ θ * x ^ (1 - 1 / θ) := sub_lowerPowApprox_le hθ1 hx0
      have h1sub : 0 ≤ 1 - 1 / θ := by
        have : 1 / θ ≤ 1 := div_le_one_of_le₀ hθ1 hθ0.le
        linarith
      have hy_pow : y ^ (1 - 1 / θ) ≤ θ ^ (1 - 1 / θ) * x ^ gapExponent θ := by
        have hpow := Real.rpow_le_rpow hy0 hy_upp h1sub
        refine hpow.trans_eq ?_
        rw [Real.mul_rpow hθ0.le (Real.rpow_nonneg hx0 _), ← Real.rpow_mul hx0,
          gapExponent_of_two_le hθ]
        congr 2
        ring
      have hcoef : θ * (2 : ℝ) ^ (θ - 1) * θ ^ (1 - 1 / θ) ≤ D := by
        have hmul : θ * θ ^ (1 - 1 / θ) = θ ^ (2 - 1 / θ) := by
          conv_lhs => lhs; rw [← Real.rpow_one θ]
          rw [← Real.rpow_add hθ0]
          congr 1
          ring
        calc θ * (2 : ℝ) ^ (θ - 1) * θ ^ (1 - 1 / θ)
            = θ * θ ^ (1 - 1 / θ) * (2 : ℝ) ^ (θ - 1) := by ring
          _ = θ ^ (2 - 1 / θ) * (2 : ℝ) ^ (θ - 1) := by rw [hmul]
          _ ≤ D := by dsimp only [D]; linarith
      calc upperPowApprox θ y - y
          ≤ θ * (2 : ℝ) ^ (θ - 1) * y ^ (1 - 1 / θ) := h1
        _ ≤ θ * (2 : ℝ) ^ (θ - 1) * (θ ^ (1 - 1 / θ) * x ^ gapExponent θ) :=
            mul_le_mul_of_nonneg_left hy_pow (by positivity)
        _ = (θ * (2 : ℝ) ^ (θ - 1) * θ ^ (1 - 1 / θ)) * x ^ gapExponent θ := by ring
        _ ≤ D * x ^ gapExponent θ :=
            mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hx0 _)
  exact ⟨(u : ℝ) ^ θ + (v : ℝ) ^ θ, mem_twoPowerSumSet_iff.mpr ⟨u, v, rfl⟩, hge, by linarith⟩

/-! ### The case $\theta = 1$ and the full two-power gap theorem -/

/-- Gap bound in $\{u + v : u, v \in \mathbb{N}\}$ for $\theta = 1$. -/
theorem exists_twoPowerSumSet_mem_Icc_one :
    ∃ D > 0, ∀ x : ℝ, 1 ≤ x →
      ∃ z ∈ twoPowerSumSet 1, z ∈ Set.Icc x (x + D * x ^ gapExponent 1) := by
  refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
  let u : ℕ := ⌈x⌉₊
  refine ⟨(u : ℝ) ^ (1 : ℝ) + ((0 : ℕ) : ℝ) ^ (1 : ℝ),
    mem_twoPowerSumSet_iff.mpr ⟨u, 0, rfl⟩, ?_, ?_⟩
  · simp only [Nat.cast_zero, Real.rpow_one, add_zero]
    exact Nat.le_ceil x
  · simp only [Nat.cast_zero, Real.rpow_one, add_zero, gapExponent_one, Real.rpow_zero,
      mul_one]
    exact (Nat.ceil_lt_add_one (by linarith)).le

/-- For every $\theta > 0$, there exists $D_\theta > 0$ such that every interval
$[x, x + D_\theta x^{\Psi(\theta)}]$ with $x \ge 1$ contains an element of
$\{u^\theta + v^\theta : u, v \in \mathbb{N}\}$. -/
theorem exists_twoPowerSumSet_mem_Icc {θ : ℝ} (hθ : 0 < θ) :
    ∃ D > 0, ∀ x : ℝ, 1 ≤ x →
      ∃ z ∈ twoPowerSumSet θ, z ∈ Set.Icc x (x + D * x ^ gapExponent θ) := by
  rcases lt_trichotomy θ 1 with hlt1 | rfl | hgt1
  · exact exists_twoPowerSumSet_mem_Icc_of_lt_two hθ hlt1.ne (hlt1.trans one_lt_two)
  · exact exists_twoPowerSumSet_mem_Icc_one
  · rcases lt_or_ge θ 2 with hlt2 | hge2
    · exact exists_twoPowerSumSet_mem_Icc_of_lt_two hθ hgt1.ne' hlt2
    · exact exists_twoPowerSumSet_mem_Icc_of_two_le hge2

/-- Pointwise form of the two-power gap theorem: for every $\theta > 0$ and $x \ge 1$, there
exists $D > 0$ and an element of $\{u^\theta + v^\theta : u, v \in \mathbb{N}\}$ in
$[x, x + D x^{\Psi(\theta)}]$. -/
theorem exists_twoPowerSumSet_mem_Icc_at {θ x : ℝ} (hθ : 0 < θ) (hx : 1 ≤ x) :
    ∃ D > 0, ∃ z ∈ twoPowerSumSet θ, z ∈ Set.Icc x (x + D * x ^ gapExponent θ) := by
  obtain ⟨D, hD, hmem⟩ := exists_twoPowerSumSet_mem_Icc hθ
  exact ⟨D, hD, hmem x hx⟩

/-! ### Modulo-one approximation by sums of two powers -/

/-- For $\theta \in (0, 1) \cup (1, 3/2)$, there exists $C_\theta > 0$ such that for all
$n \ge 1$ and $\alpha \in \mathbb{R}$, there exist integers $1 \le u, v \le n$ with
$\|u^\theta + v^\theta - \alpha\| \le C_\theta n^{\theta - 3/2}$. -/
theorem exists_two_rpow_distInt_le {θ : ℝ} (hθ0 : 0 < θ) (hθne : θ ≠ 1) (hθ32 : θ < 3 / 2) :
    ∃ C > 0, ∀ (n : ℕ) (α : ℝ), 1 ≤ n →
      ∃ u ∈ Finset.Icc 1 n, ∃ v ∈ Finset.Icc 1 n,
        Real.distInt ((u : ℝ) ^ θ + (v : ℝ) ^ θ - α) ≤ C * (n : ℝ) ^ (θ - 3 / 2) := by
  have hθ2 : θ < 2 := by linarith
  have hgap : gapExponent θ = 1 - 3 / (2 * θ) := by
    rcases lt_or_gt_of_ne hθne with hlt1 | hgt1
    · exact gapExponent_of_lt_one hlt1
    · exact gapExponent_of_one_lt_of_lt_two hgt1 hθ2
  have hgap_neg : gapExponent θ < 0 := by
    rw [hgap]
    have hmul : 2 * θ < 3 := by linarith
    have hgt1 : 1 < 3 / (2 * θ) := (one_lt_div (by positivity)).mpr hmul
    linarith
  obtain ⟨D, hD, hgap_thm⟩ := exists_twoPowerSumSet_mem_Icc hθ0
  let C₁ : ℝ := D * (5 : ℝ) ^ (3 / (2 * θ) - 1)
  have hC₁ : 0 < C₁ := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((5 : ℝ) ^ (1 / θ))
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((2 * C₁) ^ (2 / 3 : ℝ))
  let N₀ : ℕ := max 2 (max N₁ N₂)
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (by omega : 0 < N₀)
  let C : ℝ := max C₁ ((1 / 2) * (N₀ : ℝ) ^ (3 / 2 - θ))
  refine ⟨C, lt_of_lt_of_le hC₁ (le_max_left _ _), fun n α hn ↦ ?_⟩
  rcases lt_or_ge n N₀ with hn_small | hn_large
  · refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, 1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, ?_⟩
    have h_dist := Real.distInt_le_half (((1 : ℕ) : ℝ) ^ θ + ((1 : ℕ) : ℝ) ^ θ - α)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_le_N : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hn_small.le
    have hpow_le : (N₀ : ℝ) ^ (θ - 3 / 2) ≤ (n : ℝ) ^ (θ - 3 / 2) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hn_le_N (by linarith)
    have hhalf_eq : (1 / 2 : ℝ) = ((1 / 2) * (N₀ : ℝ) ^ (3 / 2 - θ)) * (N₀ : ℝ) ^ (θ - 3 / 2) := by
      have hexp : (3 / 2 - θ) + (θ - 3 / 2) = 0 := by ring
      rw [mul_assoc, ← Real.rpow_add hN₀_pos, hexp, Real.rpow_zero, mul_one]
    have hC_ge : (1 / 2) * (N₀ : ℝ) ^ (3 / 2 - θ) ≤ C := le_max_right _ _
    calc Real.distInt (((1 : ℕ) : ℝ) ^ θ + ((1 : ℕ) : ℝ) ^ θ - α)
        ≤ 1 / 2 := h_dist
      _ = ((1 / 2) * (N₀ : ℝ) ^ (3 / 2 - θ)) * (N₀ : ℝ) ^ (θ - 3 / 2) := hhalf_eq
      _ ≤ C * (n : ℝ) ^ (θ - 3 / 2) :=
          mul_le_mul hC_ge hpow_le (Real.rpow_nonneg (by linarith) _) (by positivity)
  · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hnθ_ge5 : 5 ≤ (n : ℝ) ^ θ := by
      have hN₁_le : (N₁ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (le_trans (le_max_left _ _) (le_max_right 2 _)).trans hn_large
      have h5 : (5 : ℝ) ^ (1 / θ) ≤ (n : ℝ) := hN₁.le.trans hN₁_le
      have hpow := Real.rpow_le_rpow (by positivity) h5 hθ0.le
      rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hθ0.ne', Real.rpow_one] at hpow
    have hC₁_small : C₁ * (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / 2 := by
      have hN₂_le : (N₂ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (le_trans (le_max_right _ _) (le_max_right 2 _)).trans hn_large
      have h2C : (2 * C₁) ^ (2 / 3 : ℝ) ≤ (n : ℝ) := hN₂.le.trans hN₂_le
      have hpow := Real.rpow_le_rpow (by positivity) h2C (by norm_num : (0 : ℝ) ≤ 3 / 2)
      rw [← Real.rpow_mul (by positivity), show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num,
        Real.rpow_one] at hpow
      have hinv : C₁ / (n : ℝ) ^ (3 / 2 : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hn0 _)]
        linarith
      rwa [Real.rpow_neg hn0.le, ← div_eq_mul_inv]
    let L : ℝ := (n : ℝ) ^ θ / 5
    have hL1 : 1 ≤ L := by dsimp only [L]; linarith
    let α' : ℝ := L + Int.fract (α - L)
    have hα'_ge : L ≤ α' := le_add_of_nonneg_right (Int.fract_nonneg _)
    have hα'_lt : α' < L + 1 := by dsimp only [α']; linarith [Int.fract_lt_one (α - L)]
    have hα'_le : α' ≤ 2 * L := by linarith
    have hα'_ge1 : 1 ≤ α' := hL1.trans hα'_ge
    obtain ⟨z, hz_mem, hzx, hzu⟩ := hgap_thm α' hα'_ge1
    obtain ⟨u, v, rfl⟩ := mem_twoPowerSumSet_iff.mp hz_mem
    have hpow_err : D * α' ^ gapExponent θ ≤ C₁ * (n : ℝ) ^ (θ - 3 / 2) := by
      have h1 : α' ^ gapExponent θ ≤ L ^ gapExponent θ :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hα'_ge hgap_neg.le
      have hL_eq : L ^ gapExponent θ = (5 : ℝ) ^ (3 / (2 * θ) - 1) * (n : ℝ) ^ (θ - 3 / 2) := by
        dsimp only [L]
        rw [div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg hn0.le _) (by norm_num),
          ← Real.rpow_mul hn0.le, Real.inv_rpow (by norm_num),
          ← Real.rpow_neg (by norm_num), hgap]
        have he1 : θ * (1 - 3 / (2 * θ)) = θ - 3 / 2 := by field_simp [hθ0.ne']
        have he2 : -(1 - 3 / (2 * θ)) = 3 / (2 * θ) - 1 := by ring
        rw [he1, he2, mul_comm]
      calc D * α' ^ gapExponent θ
          ≤ D * L ^ gapExponent θ := mul_le_mul_of_nonneg_left h1 hD.le
        _ = C₁ * (n : ℝ) ^ (θ - 3 / 2) := by rw [hL_eq]; dsimp only [C₁]; ring
    have hz_sub_le : (u : ℝ) ^ θ + (v : ℝ) ^ θ - α' ≤ C₁ * (n : ℝ) ^ (θ - 3 / 2) := by linarith
    have hdist_z : Real.distInt ((u : ℝ) ^ θ + (v : ℝ) ^ θ - α) ≤ C₁ * (n : ℝ) ^ (θ - 3 / 2) := by
      have hα_eq : (u : ℝ) ^ θ + (v : ℝ) ^ θ - α =
          ((u : ℝ) ^ θ + (v : ℝ) ^ θ - α') - (⌊α - L⌋ : ℤ) := by
        dsimp only [α']
        rw [Int.fract]
        ring
      rw [hα_eq, Real.distInt_sub_intCast]
      have h0 := Real.distInt_le_abs_sub_int ((u : ℝ) ^ θ + (v : ℝ) ^ θ - α') 0
      rw [Int.cast_zero, sub_zero, abs_of_nonneg (sub_nonneg.mpr hzx)] at h0
      exact h0.trans hz_sub_le
    have hz_lt_n : (u : ℝ) ^ θ + (v : ℝ) ^ θ < (n : ℝ) ^ θ := by
      have hmul : C₁ * (n : ℝ) ^ (θ - 3 / 2) ≤ (1 / 2) * (n : ℝ) ^ θ := by
        have hexp : (n : ℝ) ^ (θ - 3 / 2) = (n : ℝ) ^ (-(3 / 2 : ℝ)) * (n : ℝ) ^ θ := by
          rw [← Real.rpow_add hn0]; congr 1; ring
        rw [hexp, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hC₁_small (Real.rpow_nonneg hn0.le _)
      have h2L : 2 * L = (2 / 5) * (n : ℝ) ^ θ := by dsimp only [L]; ring
      have hnθ_pos : 0 < (n : ℝ) ^ θ := Real.rpow_pos_of_pos hn0 θ
      linarith
    have hu_lt : u < n := by
      have huθ : (u : ℝ) ^ θ < (n : ℝ) ^ θ := by
        linarith [Real.rpow_nonneg (Nat.cast_nonneg v) θ]
      have hu_real : (u : ℝ) < (n : ℝ) := by
        have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg (Nat.cast_nonneg u) θ) huθ
          (one_div_pos.mpr hθ0)
        rwa [← Real.rpow_mul (Nat.cast_nonneg u), ← Real.rpow_mul hn0.le,
          mul_one_div_cancel hθ0.ne', Real.rpow_one, Real.rpow_one] at h1
      exact Nat.cast_lt.mp hu_real
    have hv_lt : v < n := by
      have hvθ : (v : ℝ) ^ θ < (n : ℝ) ^ θ := by
        linarith [Real.rpow_nonneg (Nat.cast_nonneg u) θ]
      have hv_real : (v : ℝ) < (n : ℝ) := by
        have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg (Nat.cast_nonneg v) θ) hvθ
          (one_div_pos.mpr hθ0)
        rwa [← Real.rpow_mul (Nat.cast_nonneg v), ← Real.rpow_mul hn0.le,
          mul_one_div_cancel hθ0.ne', Real.rpow_one, Real.rpow_one] at h1
      exact Nat.cast_lt.mp hv_real
    let u' : ℕ := if u = 0 then 1 else u
    let v' : ℕ := if v = 0 then 1 else v
    have hu'_mem : u' ∈ Finset.Icc 1 n := by
      rw [Finset.mem_Icc]
      dsimp only [u']
      split_ifs <;> omega
    have hv'_mem : v' ∈ Finset.Icc 1 n := by
      rw [Finset.mem_Icc]
      dsimp only [v']
      split_ifs <;> omega
    refine ⟨u', hu'_mem, v', hv'_mem, ?_⟩
    have hshift : ∃ m : ℤ, (u' : ℝ) ^ θ + (v' : ℝ) ^ θ = (u : ℝ) ^ θ + (v : ℝ) ^ θ + (m : ℝ) := by
      have hu_s : ∃ m₁ : ℤ, (u' : ℝ) ^ θ = (u : ℝ) ^ θ + (m₁ : ℝ) := by
        dsimp only [u']
        split_ifs with hu0
        · refine ⟨1, ?_⟩
          rw [hu0, Nat.cast_zero, Nat.cast_one, Real.zero_rpow hθ0.ne', Real.one_rpow,
            Int.cast_one, zero_add]
        · exact ⟨0, by simp⟩
      have hv_s : ∃ m₂ : ℤ, (v' : ℝ) ^ θ = (v : ℝ) ^ θ + (m₂ : ℝ) := by
        dsimp only [v']
        split_ifs with hv0
        · refine ⟨1, ?_⟩
          rw [hv0, Nat.cast_zero, Nat.cast_one, Real.zero_rpow hθ0.ne', Real.one_rpow,
            Int.cast_one, zero_add]
        · exact ⟨0, by simp⟩
      obtain ⟨m₁, hm₁⟩ := hu_s
      obtain ⟨m₂, hm₂⟩ := hv_s
      refine ⟨m₁ + m₂, ?_⟩
      push_cast
      linarith
    obtain ⟨m, hm⟩ := hshift
    have hdist_eq : Real.distInt ((u' : ℝ) ^ θ + (v' : ℝ) ^ θ - α) =
        Real.distInt ((u : ℝ) ^ θ + (v : ℝ) ^ θ - α) := by
      rw [hm, show (u : ℝ) ^ θ + (v : ℝ) ^ θ + (m : ℝ) - α =
        ((u : ℝ) ^ θ + (v : ℝ) ^ θ - α) + (m : ℤ) by ring, Real.distInt_add_intCast]
    rw [hdist_eq]
    calc Real.distInt ((u : ℝ) ^ θ + (v : ℝ) ^ θ - α)
        ≤ C₁ * (n : ℝ) ^ (θ - 3 / 2) := hdist_z
      _ ≤ C * (n : ℝ) ^ (θ - 3 / 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn0.le _)

/-- Minimum over $\{1, \dots, n\}^2$ form of the two-power modulo-one approximation bound for
$\theta \in (0, 1) \cup (1, 3/2)$. -/
theorem inf'_two_rpow_distInt_le {θ : ℝ} (hθ0 : 0 < θ) (hθne : θ ≠ 1) (hθ32 : θ < 3 / 2) :
    ∃ C > 0, ∀ (n : ℕ) (α : ℝ) (hn : 1 ≤ n),
      (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).inf'
        ⟨(1, 1), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hn⟩,
          Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩⟩
        (fun p ↦ Real.distInt ((p.1 : ℝ) ^ θ + (p.2 : ℝ) ^ θ - α)) ≤
        C * (n : ℝ) ^ (θ - 3 / 2) := by
  obtain ⟨C, hC, hbound⟩ := exists_two_rpow_distInt_le hθ0 hθne hθ32
  refine ⟨C, hC, fun n α hn ↦ ?_⟩
  obtain ⟨u, hu, v, hv, huv⟩ := hbound n α hn
  have hmem : (u, v) ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n := Finset.mem_product.mpr ⟨hu, hv⟩
  have hle := Finset.inf'_le (fun p : ℕ × ℕ ↦ Real.distInt ((p.1 : ℝ) ^ θ + (p.2 : ℝ) ^ θ - α))
    hmem
  exact hle.trans huv

/-! ### Single-power modulo-one approximation for $\theta \in (0, 1)$ -/

private lemma rpow_sub_rpow_le_of_lt_one {θ a b : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (ha : 0 < a) (hab : a ≤ b) (hdiff : b - a ≤ 1) :
    b ^ θ - a ^ θ ≤ θ * a ^ (θ - 1) := by
  have ha0 : 0 ≤ a := ha.le
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [sub_self]
    positivity
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ θ)
      (fun t ↦ θ * t ^ (θ - 1)) hlt
      (fun t ht ↦ (Real.hasDerivAt_rpow_const
        (Or.inl (lt_of_lt_of_le ha ht.1).ne')).continuousAt.continuousWithinAt)
      (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_trans ha ht.1).ne'))
    have hba_pos : 0 < b - a := sub_pos.mpr hlt
    have heq : b ^ θ - a ^ θ = θ * c ^ (θ - 1) * (b - a) := by
      rw [eq_div_iff hba_pos.ne'] at hslope
      linarith
    have hc_pow : c ^ (θ - 1) ≤ a ^ (θ - 1) :=
      Real.rpow_le_rpow_of_nonpos ha hc.1.le (by linarith)
    rw [heq]
    calc θ * c ^ (θ - 1) * (b - a)
        ≤ θ * a ^ (θ - 1) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hc_pow hθ0.le) hdiff hba_pos.le (by positivity)
      _ = θ * a ^ (θ - 1) := mul_one _

/-- For $\theta \in (0, 1)$, there exists $C_\theta > 0$ such that for all $n \ge 1$ and
$\alpha \in \mathbb{R}$, there exists an integer $1 \le a \le n$ with
$\|a^\theta - \alpha\| \le C_\theta n^{\theta - 1}$. -/
theorem exists_single_rpow_distInt_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C > 0, ∀ (n : ℕ) (α : ℝ), 1 ≤ n →
      ∃ a ∈ Finset.Icc 1 n, Real.distInt ((a : ℝ) ^ θ - α) ≤ C * (n : ℝ) ^ (θ - 1) := by
  let C₁ : ℝ := θ * (1 / 2 : ℝ) ^ (1 - 1 / θ)
  let C₂ : ℝ := (1 / 2 : ℝ) * (4 : ℝ) ^ (1 / θ - 1)
  have hC₁ : 0 < C₁ := by positivity
  let C : ℝ := max C₁ C₂
  refine ⟨C, lt_of_lt_of_le hC₁ (le_max_left _ _), fun n α hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rcases lt_or_ge ((n : ℝ) ^ θ) 4 with hn_small | hn_large
  · refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, ?_⟩
    have hn_lt4 : (n : ℝ) ≤ (4 : ℝ) ^ (1 / θ) := by
      have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hn0.le θ) hn_small (one_div_pos.mpr hθ0)
      rw [← Real.rpow_mul hn0.le, mul_one_div_cancel hθ0.ne', Real.rpow_one] at hpow
      exact hpow.le
    have hpow_le : (4 : ℝ) ^ (1 - 1 / θ) ≤ (n : ℝ) ^ (θ - 1) := by
      have h1 := Real.rpow_le_rpow_of_nonpos hn0 hn_lt4 (by linarith : θ - 1 ≤ 0)
      refine le_of_eq_of_le ?_ h1
      rw [← Real.rpow_mul (by norm_num)]
      congr 2
      field_simp [hθ0.ne']
    have hhalf : (1 / 2 : ℝ) = C₂ * (4 : ℝ) ^ (1 - 1 / θ) := by
      dsimp only [C₂]
      have hexp : (1 / θ - 1) + (1 - 1 / θ) = 0 := by ring
      rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 4), hexp, Real.rpow_zero, mul_one]
    calc Real.distInt (((1 : ℕ) : ℝ) ^ θ - α)
        ≤ 1 / 2 := Real.distInt_le_half _
      _ = C₂ * (4 : ℝ) ^ (1 - 1 / θ) := hhalf
      _ ≤ C * (n : ℝ) ^ (θ - 1) :=
          mul_le_mul (le_max_right _ _) hpow_le (by positivity) (by positivity)
  · let M : ℕ := ⌊(n : ℝ) ^ θ⌋₊
    have hM4 : 4 ≤ M := Nat.le_floor hn_large
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    have hM_gt : (1 / 2 : ℝ) * (n : ℝ) ^ θ ≤ (M : ℝ) - 1 := by
      have hlt : (n : ℝ) ^ θ < (M : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    let r : ℝ := ((M : ℝ) - 1 + Int.fract α) ^ (1 / θ)
    have hr_base_ge : (1 / 2 : ℝ) * (n : ℝ) ^ θ ≤ (M : ℝ) - 1 + Int.fract α :=
      hM_gt.trans (le_add_of_nonneg_right (Int.fract_nonneg _))
    have hr_base_lt : (M : ℝ) - 1 + Int.fract α < (n : ℝ) ^ θ := by
      have hM_le : (M : ℝ) ≤ (n : ℝ) ^ θ := Nat.floor_le (Real.rpow_nonneg hn0.le θ)
      linarith [Int.fract_lt_one α]
    have hr_base_nonneg : 0 ≤ (M : ℝ) - 1 + Int.fract α := by
      linarith [Int.fract_nonneg α]
    have hrθ : r ^ θ = (M : ℝ) - 1 + Int.fract α := by
      dsimp only [r]
      rw [← Real.rpow_mul hr_base_nonneg, one_div_mul_cancel hθ0.ne', Real.rpow_one]
    have hr_low : (1 / 2 : ℝ) ^ (1 / θ) * (n : ℝ) ≤ r := by
      have h1 := Real.rpow_le_rpow (by positivity) hr_base_ge (one_div_pos.mpr hθ0).le
      refine le_trans ?_ h1
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hn0.le θ), ← Real.rpow_mul hn0.le,
        mul_one_div_cancel hθ0.ne', Real.rpow_one]
    have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr_low
    have hr_lt_n : r < (n : ℝ) := by
      have h1 := Real.rpow_lt_rpow hr_base_nonneg hr_base_lt (one_div_pos.mpr hθ0)
      rwa [← Real.rpow_mul hn0.le, mul_one_div_cancel hθ0.ne', Real.rpow_one] at h1
    let q : ℕ := ⌈r⌉₊
    have hq_mem : q ∈ Finset.Icc 1 n := by
      rw [Finset.mem_Icc]
      refine ⟨Nat.one_le_ceil_iff.mpr hr_pos, Nat.ceil_le.mpr hr_lt_n.le⟩
    refine ⟨q, hq_mem, ?_⟩
    have hq_diff : (q : ℝ) - r ≤ 1 := by linarith [Nat.ceil_lt_add_one hr_pos.le]
    have hmvt := rpow_sub_rpow_le_of_lt_one hθ0 hθ1 hr_pos (Nat.le_ceil r) hq_diff
    have hr_pow_le : r ^ (θ - 1) ≤ (1 / 2 : ℝ) ^ (1 - 1 / θ) * (n : ℝ) ^ (θ - 1) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hr_low (by linarith : θ - 1 ≤ 0)
      refine h1.trans_eq ?_
      rw [Real.mul_rpow (by positivity) hn0.le, ← Real.rpow_mul (by norm_num)]
      congr 2
      field_simp [hθ0.ne']
    have hq_sub_r_le : (q : ℝ) ^ θ - r ^ θ ≤ C₁ * (n : ℝ) ^ (θ - 1) := by
      calc (q : ℝ) ^ θ - r ^ θ
          ≤ θ * r ^ (θ - 1) := hmvt
        _ ≤ θ * ((1 / 2 : ℝ) ^ (1 - 1 / θ) * (n : ℝ) ^ (θ - 1)) :=
            mul_le_mul_of_nonneg_left hr_pow_le hθ0.le
        _ = C₁ * (n : ℝ) ^ (θ - 1) := by dsimp only [C₁]; ring
    have hdist_eq : Real.distInt ((q : ℝ) ^ θ - α) = Real.distInt ((q : ℝ) ^ θ - r ^ θ) := by
      have hα_eq : (q : ℝ) ^ θ - α = ((q : ℝ) ^ θ - r ^ θ) + ((M : ℤ) - 1 - ⌊α⌋ : ℤ) := by
        rw [hrθ, Int.fract]
        push_cast
        ring
      rw [hα_eq, Real.distInt_add_intCast]
    have hq_ge_r : 0 ≤ (q : ℝ) ^ θ - r ^ θ :=
      sub_nonneg.mpr (Real.rpow_le_rpow hr_pos.le (Nat.le_ceil r) hθ0.le)
    calc Real.distInt ((q : ℝ) ^ θ - α)
        = Real.distInt ((q : ℝ) ^ θ - r ^ θ) := hdist_eq
      _ ≤ (q : ℝ) ^ θ - r ^ θ := by
          have h0 := Real.distInt_le_abs_sub_int ((q : ℝ) ^ θ - r ^ θ) 0
          rwa [Int.cast_zero, sub_zero, abs_of_nonneg hq_ge_r] at h0
      _ ≤ C₁ * (n : ℝ) ^ (θ - 1) := hq_sub_r_le
      _ ≤ C * (n : ℝ) ^ (θ - 1) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn0.le _)

/-- Minimum over $\{1, \dots, n\}$ form of the single-power modulo-one approximation bound for
$\theta \in (0, 1)$. -/
theorem inf'_single_rpow_distInt_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C > 0, ∀ (n : ℕ) (α : ℝ) (hn : 1 ≤ n),
      (Finset.Icc 1 n).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
        (fun a ↦ Real.distInt ((a : ℝ) ^ θ - α)) ≤ C * (n : ℝ) ^ (θ - 1) := by
  obtain ⟨C, hC, hbound⟩ := exists_single_rpow_distInt_le hθ0 hθ1
  refine ⟨C, hC, fun n α hn ↦ ?_⟩
  obtain ⟨a, ha, hda⟩ := hbound n α hn
  have hle := Finset.inf'_le (fun a : ℕ ↦ Real.distInt ((a : ℝ) ^ θ - α)) ha
  exact hle.trans hda

end Papers.arxiv_2503_15789
