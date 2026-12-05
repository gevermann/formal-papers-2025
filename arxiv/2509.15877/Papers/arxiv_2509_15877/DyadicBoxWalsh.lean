module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Dick, Friedrich Pillichshammer, "The
   star discrepancy of a union of randomly digitally shifted Korobov polynomial lattice point
   sets depends polynomially on the dimension", arXiv:2509.15877 (v2),
   https://arxiv.org/abs/2509.15877, DOI: https://doi.org/10.1016/j.jco.2026.102032. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2509_15877.DyadicWalsh
import Mathlib.MeasureTheory.Function.Floor
/-!
# Dyadic Box Walsh Expansions and Shift Unbiasedness (`arXiv:2509.15877v2`)

Finite Walsh expansions of dyadic anchored box indicators, unbiasedness of signed local discrepancy
under random depth-$m$ digital shifts, measurability/uniform-measure expectations, and moment
identities for dyadic box Walsh coefficients in `Papers.«arxiv-2509.15877»` for Josef Dick and
Friedrich Pillichshammer, *The star discrepancy of a union of randomly digitally shifted Korobov
polynomial lattice point sets depends polynomially on the dimension* (`arXiv:2509.15877v2`,
`Lat_Star_Dis_acc.tex`, Section 2.1).

## Main declarations

* `Papers.«arxiv-2509.15877».dyadicBoxWalshCoeff`,
  `Papers.«arxiv-2509.15877».dyadicBoxWalshCoeffMulti`,
  `Papers.«arxiv-2509.15877».indicator_Ico_eq_sum_dyadicWalsh`,
  `Papers.«arxiv-2509.15877».indicator_anchoredBox_eq_sum_dyadicWalshMulti`,
  `Papers.«arxiv-2509.15877».signedLocalDiscrepancy_anchoredBox_eq_sum_walsh`: finite Walsh
  expansions of dyadic anchored box indicators and signed local discrepancy (Lemma 2.1).
* `Papers.«arxiv-2509.15877».avg_signedLocalDiscrepancy_digitalShiftPointSet_eq_zero`,
  `Papers.«arxiv-2509.15877».integral_uniformOn_dyadicGridCube`,
  `Papers.«arxiv-2509.15877».integral_indicator_anchoredBox_digitalShiftVec`,
  `Papers.«arxiv-2509.15877».integral_signedLocalDiscrepancy_digitalShiftPointSet_eq_zero`:
  unbiasedness of signed local discrepancy under a uniformly distributed depth-$m$ shift
  (Lemma 2.2).
* `Papers.«arxiv-2509.15877».sum_nonzeroFreqCube_dyadicBoxWalshCoeffMulti`,
  `Papers.«arxiv-2509.15877».sum_nonzeroFreqCube_dyadicBoxWalshCoeffMulti_eq_ite`,
  `Papers.«arxiv-2509.15877».sum_nonzeroFreqCube_dyadicBoxWalshCoeffMulti_eq_iff`,
  `Papers.«arxiv-2509.15877».sum_nonzeroFreqCube_dyadicBoxWalshCoeffMulti_zero_corner_ne`,
  `Papers.«arxiv-2509.15877».sum_nonzeroFreqCube_dyadicBoxWalshCoeffMulti_sq`: first- and
  second-moment identities for nonzero dyadic box Walsh coefficients (Lemma 2.3).

## Formalization notes

* Statement discrepancy in Lemma 2.3 (`\label{lem_aux}`, `Lat_Star_Dis_acc.tex`, Section 2.1,
  `arXiv:2509.15877v2`): the first display
  $\sum_{\bm{k} \in \{0, \dots, 2^m - 1\}^s \setminus \{\bm{0}\}} c_{\bm{k}}(\bm{b})
  = 1 - \prod_{j=1}^s b_j$ is stated for all $\bm{b} \in \overline{\mathbb{Q}}_{2^m}^s$, where
  $0 \in \overline{\mathbb{Q}}_{2^m}$ by line 119. When $b_j = 0$ for some coordinate $j$, the
  defining sum $c_{k_j}(0) = 2^{-m} \sum_{v=0}^{-1} \mathrm{wal}_{k_j}(v 2^{-m}) = 0$ vanishes for
  every $k_j$, so the left-hand side equals $0$ while the right-hand side equals $1 - 0 = 1$ (on
  line 274, splitting off the $v = 0$ term requires $2^m b_j \ge 1$, i.e., $b_j > 0$). We record
  the non-degenerate counterexample `sum_nonzeroFreqCube_dyadicBoxWalshCoeffMulti_zero_corner_ne` at
  $m = 2, s = 2, \bm{b} = (0, 1/2) \in \overline{\mathbb{Q}}_4^2$, prove the sharp positive-corner
  identity `sum_nonzeroFreqCube_dyadicBoxWalshCoeffMulti` (`∀ j, 0 < b j`, verified necessary and
  sufficient in `sum_nonzeroFreqCube_dyadicBoxWalshCoeffMulti_eq_iff`), and prove the unconditional
  formula `sum_nonzeroFreqCube_dyadicBoxWalshCoeffMulti_eq_ite`. The second display of Lemma 2.3
  (`sum_nonzeroFreqCube_dyadicBoxWalshCoeffMulti_sq`) holds unconditionally for all
  $\bm{b} \in \overline{\mathbb{Q}}_{2^m}^s$.
-/

public section

namespace Papers.arxiv_2509_15877

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

/-! ### 1. Dyadic Box Walsh Coefficients and Expansions (`\label{fine3}`) -/

/-- Univariate dyadic box Walsh coefficient
$c_k(b) = 2^{-m} \sum_{v=0}^{\lfloor b 2^m \rfloor - 1} \mathrm{wal}_k(v / 2^m)$. -/
noncomputable def dyadicBoxWalshCoeff (m k : ℕ) (b : ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ m) *
    ∑ v ∈ Finset.range (Nat.floor (b * (2 : ℝ) ^ m)), dyadicWalsh k ((v : ℝ) / (2 : ℝ) ^ m)
theorem dyadicBoxWalshCoeff_def (m k : ℕ) (b : ℝ) :
    dyadicBoxWalshCoeff m k b =
      (1 / (2 : ℝ) ^ m) *
        ∑ v ∈ Finset.range (Nat.floor (b * (2 : ℝ) ^ m)),
          dyadicWalsh k ((v : ℝ) / (2 : ℝ) ^ m) := by rfl
/-- Multivariate dyadic box Walsh coefficient $c_{\bm{k}}(\bm{b}) = \prod_{j=1}^s c_{k_j}(b_j)$. -/
noncomputable def dyadicBoxWalshCoeffMulti (m : ℕ) {s : ℕ} (k : Fin s → ℕ)
    (b : Fin s → ℝ) : ℝ :=
  ∏ j : Fin s, dyadicBoxWalshCoeff m (k j) (b j)
theorem dyadicBoxWalshCoeffMulti_def (m : ℕ) {s : ℕ} (k : Fin s → ℕ) (b : Fin s → ℝ) :
    dyadicBoxWalshCoeffMulti m k b = ∏ j : Fin s, dyadicBoxWalshCoeff m (k j) (b j) := by rfl
/-- For $b \in \overline{\mathbb{Q}}_{2^m}$, the zeroth Walsh coefficient equals $b$. -/
theorem dyadicBoxWalshCoeff_zero {m : ℕ} {b : ℝ} (hb : b ∈ dyadicClosedGrid m) :
    dyadicBoxWalshCoeff m 0 b = b := by
  rcases exists_nat_le_of_mem_dyadicClosedGrid.mp hb with ⟨w, _, rfl⟩
  have hfl : Nat.floor ((w : ℝ) / (2 : ℝ) ^ m * (2 : ℝ) ^ m) = w := by
    rw [div_mul_cancel₀ _ (by positivity), Nat.floor_natCast]
  rw [dyadicBoxWalshCoeff_def, hfl]
  simp only [dyadicWalsh_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; ring
/-- For $b \in \overline{\mathbb{Q}}_{2^m}$ and $k < 2^m$, `dyadicBoxWalshCoeff m k b` equals
$\int_0^b \mathrm{wal}_k(x)\,dx$. -/
theorem dyadicBoxWalshCoeff_eq_integral {m k : ℕ} {b : ℝ} (hb : b ∈ dyadicClosedGrid m)
    (hk : k < 2 ^ m) :
    dyadicBoxWalshCoeff m k b = ∫ x in (0 : ℝ)..b, dyadicWalsh k x := by
  rcases exists_nat_le_of_mem_dyadicClosedGrid.mp hb with ⟨w, _, rfl⟩
  have hfl : Nat.floor ((w : ℝ) / (2 : ℝ) ^ m * (2 : ℝ) ^ m) = w := by
    rw [div_mul_cancel₀ _ (by positivity), Nat.floor_natCast]
  rw [dyadicBoxWalshCoeff_def, hfl]
  have hcell_int : ∀ v < w,
      IntervalIntegrable (dyadicWalsh k) volume
        ((v : ℝ) / (2 : ℝ) ^ m) (((v + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) := by
    intro v _
    have hle : (v : ℝ) / (2 : ℝ) ^ m ≤ ((v + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m := by gcongr; omega
    rw [intervalIntegrable_iff_integrableOn_Ico_of_le hle]
    exact (integrableOn_const (C := dyadicWalsh k ((v : ℝ) / (2 : ℝ) ^ m)) (by simp)).congr_fun
      (fun x hx ↦ (dyadicWalsh_eq_on_cell hk hx.1 hx.2).symm) measurableSet_Ico
  have hsplit : ∀ n ≤ w,
      ∫ x in (0 : ℝ)..((n : ℝ) / (2 : ℝ) ^ m), dyadicWalsh k x =
        ∑ v ∈ Finset.range n,
          ∫ x in ((v : ℝ) / (2 : ℝ) ^ m)..(((v + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m), dyadicWalsh k x := by
    intro n _
    induction n with
    | zero => simp
    | succ n ih =>
      have hprev := QMC.intervalIntegrable_trans_range
        (a := fun i : ℕ ↦ (i : ℝ) / (2 : ℝ) ^ m) n fun i hi ↦ hcell_int i (by omega)
      simp only [Nat.cast_zero, zero_div] at hprev
      rw [Finset.sum_range_succ, ← ih (by omega),
        intervalIntegral.integral_add_adjacent_intervals hprev (hcell_int n (by omega))]
  rw [hsplit w le_rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hle : (v : ℝ) / (2 : ℝ) ^ m ≤ ((v + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m := by gcongr; omega
  rw [intervalIntegral.integral_of_le hle, ← integral_Ico_eq_integral_Ioc,
    setIntegral_congr_fun measurableSet_Ico fun x hx ↦ dyadicWalsh_eq_on_cell hk hx.1 hx.2,
    setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le hle]
  have hlen : ((v + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m - (v : ℝ) / (2 : ℝ) ^ m = 1 / (2 : ℝ) ^ m := by
    push_cast; ring
  rw [hlen]
/-- For $\bm{b} \in \overline{\mathbb{Q}}_{2^m}^s$, the zeroth multivariate Walsh coefficient
equals $\prod_{j=1}^s b_j$. -/
theorem dyadicBoxWalshCoeffMulti_zero {m s : ℕ} {b : Fin s → ℝ}
    (hb : b ∈ dyadicClosedGridCube m s) :
    dyadicBoxWalshCoeffMulti m (0 : Fin s → ℕ) b = ∏ j : Fin s, b j := by
  rw [dyadicBoxWalshCoeffMulti_def]
  exact Finset.prod_congr rfl fun j _ ↦
    dyadicBoxWalshCoeff_zero (mem_dyadicClosedGridCube_iff_forall.mp hb j)
/-- Sum-over-cells representation of `dyadicBoxWalshCoeffMulti`. -/
theorem dyadicBoxWalshCoeffMulti_eq_sum (m : ℕ) {s : ℕ} (k : Fin s → ℕ) (b : Fin s → ℝ) :
    dyadicBoxWalshCoeffMulti m k b =
      (1 / (2 : ℝ) ^ (m * s)) *
        ∑ v ∈ (Fintype.piFinset fun j : Fin s ↦ Finset.range (Nat.floor (b j * (2 : ℝ) ^ m))),
          dyadicWalshMulti k (fun j ↦ (v j : ℝ) / (2 : ℝ) ^ m) := by
  simp_rw [dyadicBoxWalshCoeffMulti_def, dyadicBoxWalshCoeff_def, dyadicWalshMulti_def]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div_pow,
    ← pow_mul, Finset.prod_univ_sum]
private lemma sum_dyadicWalsh_mul_eq_ite (m : ℕ) (x t : ℝ) :
    ∑ k ∈ Finset.range (2 ^ m), dyadicWalsh k x * dyadicWalsh k t =
      if ∀ a < m, QMC.realDigit 2 x a = QMC.realDigit 2 t a then (2 : ℝ) ^ m else 0 := by
  apply Complex.ofReal_injective
  have hdir := QMC.sum_walsh_dirichletKernel (b := 2) (by norm_num) m x t
  have hcongr : ∑ k ∈ Finset.range (2 ^ m), ((dyadicWalsh k x * dyadicWalsh k t : ℝ) : ℂ) =
      ∑ k ∈ Finset.range (2 ^ m), QMC.walsh 2 k x * star (QMC.walsh 2 k t) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.ofReal_mul, ← Complex.conj_ofReal (dyadicWalsh k t), ← Complex.star_def,
      coe_dyadicWalsh, coe_dyadicWalsh]
  rw [Complex.ofReal_sum, hcongr, hdir]; split_ifs <;> simp
/-- Finite Walsh series representation of $\mathbf{1}_{[0, b)}(x)$ for
$b \in \overline{\mathbb{Q}}_{2^m}$ and $x \in [0, 1)$. -/
theorem indicator_Ico_eq_sum_dyadicWalsh {m : ℕ} {b x : ℝ} (hb : b ∈ dyadicClosedGrid m)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (Set.Ico (0 : ℝ) b).indicator (1 : ℝ → ℝ) x =
      ∑ k ∈ Finset.range (2 ^ m), dyadicBoxWalshCoeff m k b * dyadicWalsh k x := by
  rcases exists_nat_le_of_mem_dyadicClosedGrid.mp hb with ⟨w, hw, rfl⟩
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hfl_w : Nat.floor ((w : ℝ) / (2 : ℝ) ^ m * (2 : ℝ) ^ m) = w := by
    rw [div_mul_cancel₀ _ hpow_pos.ne', Nat.floor_natCast]
  simp_rw [dyadicBoxWalshCoeff_def, hfl_w, mul_assoc, Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  set c : ℕ := Nat.floor (x * (2 : ℝ) ^ m)
  have hx_nonneg : 0 ≤ x * (2 : ℝ) ^ m := mul_nonneg hx.1 hpow_pos.le
  have hc_lt : c < 2 ^ m := by
    refine (Nat.floor_lt hx_nonneg).mpr ?_
    calc x * (2 : ℝ) ^ m < 1 * (2 : ℝ) ^ m := mul_lt_mul_of_pos_right hx.2 hpow_pos
      _ = ((2 ^ m : ℕ) : ℝ) := by push_cast; ring
  have hx_lo : (c : ℝ) / ((2 : ℕ) : ℝ) ^ m ≤ x := by
    rw [Nat.cast_ofNat]; exact (div_le_iff₀ hpow_pos).mpr (Nat.floor_le hx_nonneg)
  have hx_hi : x < ((c + 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ m := by
    have hlt_c : x * (2 : ℝ) ^ m < (c : ℝ) + 1 := Nat.lt_floor_add_one (x * (2 : ℝ) ^ m)
    rw [Nat.cast_ofNat, lt_div_iff₀ hpow_pos]; exact_mod_cast hlt_c
  have hterm : ∀ v ∈ Finset.range w,
      (∑ k ∈ Finset.range (2 ^ m), dyadicWalsh k ((v : ℝ) / (2 : ℝ) ^ m) * dyadicWalsh k x) =
        if v = c then (2 : ℝ) ^ m else 0 := by
    intro v hv
    have hv_lt : v < 2 ^ m := (Finset.mem_range.mp hv).trans_le hw
    have hv_lo : (v : ℝ) / ((2 : ℕ) : ℝ) ^ m ≤ (v : ℝ) / (2 : ℝ) ^ m := by rw [Nat.cast_ofNat]
    have hv_hi : (v : ℝ) / (2 : ℝ) ^ m < ((v + 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ m := by
      rw [Nat.cast_ofNat]; gcongr; exact Nat.lt_succ_self v
    rw [sum_dyadicWalsh_mul_eq_ite]
    have hiff : (∀ a < m, QMC.realDigit 2 ((v : ℝ) / (2 : ℝ) ^ m) a = QMC.realDigit 2 x a) ↔
        v = c := by
      refine ⟨fun hall ↦ ?_, ?_⟩
      · rw [← QMC.sum_digit_mul_pow (b := 2) (by norm_num) hv_lt,
          ← QMC.sum_digit_mul_pow (b := 2) (by norm_num) hc_lt]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have him : i < m := Finset.mem_range.mp hi
        have ha : m - 1 - i < m := by omega
        have hidx : m - 1 - (m - 1 - i) = i := by omega
        have h1 := QMC.realDigit_of_mem_cell (b := 2) (by norm_num) ha hv_lo hv_hi
        have h2 := QMC.realDigit_of_mem_cell (b := 2) (by norm_num) ha hx_lo hx_hi
        rw [hidx] at h1 h2; rw [← h1, ← h2, hall _ ha]
      · rintro rfl a ha
        rw [QMC.realDigit_of_mem_cell (b := 2) (by norm_num) ha hx_lo hx_hi,
          QMC.realDigit_of_mem_cell (b := 2) (by norm_num) ha hv_lo hv_hi]
    by_cases hvc : v = c
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd (hiff.mpr hvc) hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd hvc hn]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hvc,
        ite_eq_right_iff.mpr fun h ↦ absurd h hvc]
  rw [Finset.sum_congr rfl hterm]
  have hlt_iff : x < (w : ℝ) / (2 : ℝ) ^ m ↔ c < w := by
    rw [lt_div_iff₀ hpow_pos]
    refine ⟨fun h ↦ (Nat.floor_lt hx_nonneg).mpr h, fun h ↦ ?_⟩
    have hc1 : (c : ℝ) + 1 ≤ w := by exact_mod_cast Nat.succ_le_of_lt h
    exact (Nat.lt_floor_add_one (x * (2 : ℝ) ^ m)).trans_le hc1
  by_cases hxb : x < (w : ℝ) / (2 : ℝ) ^ m
  · have hcw : c ∈ Finset.range w := Finset.mem_range.mpr (hlt_iff.mp hxb)
    have hmem : x ∈ Set.Ico (0 : ℝ) ((w : ℝ) / (2 : ℝ) ^ m) := ⟨hx.1, hxb⟩
    rw [Set.indicator_of_mem hmem, Pi.one_apply, Finset.sum_ite_eq' _ _ (fun _ ↦ (2 : ℝ) ^ m),
      ite_eq_left_iff.mpr fun hn ↦ absurd hcw hn]
    exact (one_div_mul_cancel hpow_pos.ne').symm
  · have hcw : c ∉ Finset.range w := by rw [Finset.mem_range]; exact mt hlt_iff.mpr hxb
    have hnot : x ∉ Set.Ico (0 : ℝ) ((w : ℝ) / (2 : ℝ) ^ m) := fun h ↦ hxb h.2
    rw [Set.indicator_of_notMem hnot, Finset.sum_ite_eq' _ _ (fun _ ↦ (2 : ℝ) ^ m),
      ite_eq_right_iff.mpr fun h ↦ absurd h hcw, mul_zero]

/-- Multivariate Walsh series representation of $\mathbf{1}_{[\bm{0}, \bm{b})}(\bm{x})$ for
$\bm{b} \in \overline{\mathbb{Q}}_{2^m}^s$ and $\bm{x} \in [0, 1)^s$. -/
theorem indicator_anchoredBox_eq_sum_dyadicWalshMulti {m s : ℕ} {b x : Fin s → ℝ}
    (hb : b ∈ dyadicClosedGridCube m s) (hx : x ∈ unitCube s) :
    (NumberTheory.BracketingCover.anchoredBox b).indicator (1 : (Fin s → ℝ) → ℝ) x =
      ∑ k ∈ freqCube m s, dyadicBoxWalshCoeffMulti m k b * dyadicWalshMulti k x := by
  have hind : (NumberTheory.BracketingCover.anchoredBox b).indicator (1 : (Fin s → ℝ) → ℝ) x =
      ∏ j : Fin s, (Set.Ico (0 : ℝ) (b j)).indicator (1 : ℝ → ℝ) (x j) := by
    by_cases hmem : x ∈ NumberTheory.BracketingCover.anchoredBox b
    · rw [Set.indicator_of_mem hmem, Pi.one_apply]
      refine (Finset.prod_eq_one fun j _ ↦ ?_).symm
      have hj : x j ∈ Set.Ico (0 : ℝ) (b j) :=
        NumberTheory.BracketingCover.mem_anchoredBox_iff.mp hmem j
      rw [Set.indicator_of_mem hj, Pi.one_apply]
    · rw [Set.indicator_of_notMem hmem]
      rw [NumberTheory.BracketingCover.mem_anchoredBox_iff] at hmem; push Not at hmem
      rcases hmem with ⟨j₀, hj₀⟩
      have hnot : x j₀ ∉ Set.Ico (0 : ℝ) (b j₀) := fun h ↦ (hj₀ h.1).not_gt h.2
      exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (Set.indicator_of_notMem hnot _)).symm
  rw [hind]
  have hcoord : ∀ j : Fin s,
      (Set.Ico (0 : ℝ) (b j)).indicator (1 : ℝ → ℝ) (x j) =
        ∑ k ∈ Finset.range (2 ^ m), dyadicBoxWalshCoeff m k (b j) * dyadicWalsh k (x j) :=
    fun j ↦ indicator_Ico_eq_sum_dyadicWalsh
      (mem_dyadicClosedGridCube_iff_forall.mp hb j) (mem_unitCube.mp hx j)
  simp_rw [hcoord, freqCube_def, dyadicBoxWalshCoeffMulti_def, dyadicWalshMulti_def,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_univ_sum (fun _ : Fin s ↦ Finset.range (2 ^ m))
    fun j k ↦ dyadicBoxWalshCoeff m k (b j) * dyadicWalsh k (x j)

private lemma volume_real_anchoredBox_of_mem_dyadicClosedGridCube {m s : ℕ} {b : Fin s → ℝ}
    (hb : b ∈ dyadicClosedGridCube m s) :
    MeasureTheory.volume.real (NumberTheory.BracketingCover.anchoredBox b) =
      ∏ j : Fin s, b j := by
  have hb0 : (0 : Fin s → ℝ) ≤ b :=
    (NumberTheory.BracketingCover.mem_closedUnitCube_iff_le.mp
      (mem_closedUnitCube_of_mem_dyadicClosedGridCube hb)).1
  rw [NumberTheory.BracketingCover.volume_real_anchoredBox hb0,
    NumberTheory.BracketingCover.cornerVolume_def]

/-- Exact finite Walsh expansion of signed local discrepancy on a dyadic anchored box
$[\bm{0}, \bm{b})$ for an $N$-point set in $[0, 1)^s$ with $N \ne 0$. -/
theorem signedLocalDiscrepancy_anchoredBox_eq_sum_walsh {m s N : ℕ} (hN : N ≠ 0)
    {E : Fin N → Fin s → ℝ} (hE : ∀ n, E n ∈ unitCube s)
    {b : Fin s → ℝ} (hb : b ∈ dyadicClosedGridCube m s) :
    signedLocalDiscrepancy E (NumberTheory.BracketingCover.anchoredBox b) =
      ∑ k ∈ nonzeroFreqCube m s,
        dyadicBoxWalshCoeffMulti m k b *
          ((1 / (N : ℝ)) * ∑ n : Fin N, dyadicWalshMulti k (E n)) := by
  rw [signedLocalDiscrepancy_eq_sum_indicator E _ hN,
    volume_real_anchoredBox_of_mem_dyadicClosedGridCube hb]
  simp_rw [fun n ↦ indicator_anchoredBox_eq_sum_dyadicWalshMulti hb (hE n)]
  rw [Finset.sum_comm, Finset.mul_sum]
  have h0_mem : (0 : Fin s → ℕ) ∈ freqCube m s := mem_freqCube_iff.mpr fun _ ↦ by positivity
  rw [← Finset.insert_erase h0_mem, Finset.sum_insert (Finset.notMem_erase _ _),
    ← nonzeroFreqCube_def]
  have hzero : (1 / (N : ℝ)) *
      (∑ x : Fin N, dyadicBoxWalshCoeffMulti m 0 b * dyadicWalshMulti 0 (E x)) =
      ∏ j : Fin s, b j := by
    simp only [dyadicWalshMulti_zero, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, dyadicBoxWalshCoeffMulti_zero hb]
    have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    field_simp [hNr]
  rw [hzero, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum, mul_left_comm]

/-! ### 2. Shift Unbiasedness, Measurability, and Uniform-Measure Expectations -/

/-- Finite average over $\bm{\sigma} \in \mathbb{Q}_{2^m}^s$ of the signed local discrepancy of
$E \oplus \bm{\sigma}$ in $J(\bm{b})$ vanishes for any $E \subseteq [0, 1)^s$ and
$\bm{b} \in \overline{\mathbb{Q}}_{2^m}^s$. -/
theorem avg_signedLocalDiscrepancy_digitalShiftPointSet_eq_zero {m s N : ℕ}
    {E : Fin N → Fin s → ℝ} (hE : ∀ n, E n ∈ unitCube s)
    {b : Fin s → ℝ} (hb : b ∈ dyadicClosedGridCube m s) :
    (1 / (2 : ℝ) ^ (m * s)) *
      (∑ σ ∈ dyadicGridCube m s,
        signedLocalDiscrepancy (digitalShiftPointSet m E σ)
          (NumberTheory.BracketingCover.anchoredBox b)) = 0 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [signedLocalDiscrepancy_def]
  · have hshift : ∀ σ ∈ dyadicGridCube m s,
        signedLocalDiscrepancy (digitalShiftPointSet m E σ)
          (NumberTheory.BracketingCover.anchoredBox b) =
        ∑ k ∈ nonzeroFreqCube m s,
          dyadicBoxWalshCoeffMulti m k b *
            ((1 / (N : ℝ)) * ∑ n : Fin N,
              dyadicWalshMulti k (digitalShiftVec m (E n) σ)) := fun σ _ ↦ by
      simpa only [digitalShiftPointSet_apply] using
        signedLocalDiscrepancy_anchoredBox_eq_sum_walsh (E := digitalShiftPointSet m E σ) hN
          (fun n ↦ by
            rw [digitalShiftPointSet_apply]
            exact digitalShiftVec_mem_unitCube (hE n) σ) hb
    rw [Finset.sum_congr rfl hshift, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rcases mem_nonzeroFreqCube_iff.mp hk with ⟨hk0, hkl⟩
    have hmul : ∀ σ ∈ dyadicGridCube m s,
        dyadicBoxWalshCoeffMulti m k b *
          ((1 / (N : ℝ)) * ∑ n : Fin N, dyadicWalshMulti k (digitalShiftVec m (E n) σ)) =
        (dyadicBoxWalshCoeffMulti m k b *
          ((1 / (N : ℝ)) * ∑ n : Fin N, dyadicWalshMulti k (E n))) *
          dyadicWalshMulti k σ := by
      intro σ _; simp_rw [dyadicWalshMulti_digitalShiftVec hkl (hE _) σ, ← Finset.sum_mul]; ring
    rw [Finset.sum_congr rfl hmul, ← Finset.mul_sum, mul_left_comm,
      sum_dyadicWalshMulti_dyadicGridCube (mem_freqCube_iff.mpr hkl),
      ite_eq_right_iff.mpr fun h ↦ absurd h hk0, mul_zero]

private lemma measurable_realDigit (b a : ℕ) : Measurable fun x : ℝ ↦ QMC.realDigit b x a := by
  have heq : (fun x : ℝ ↦ QMC.realDigit b x a) =
      (fun n : ℕ ↦ n % b) ∘ fun x : ℝ ↦ Nat.floor (x * (b : ℝ) ^ (a + 1)) :=
    funext fun x ↦ QMC.realDigit_def b x a
  rw [heq]; exact Measurable.of_discrete.comp ((measurable_id.mul_const _).nat_floor)

/-- Joint measurability of `digitalShift m` on `ℝ × ℝ`. -/
theorem measurable_digitalShift (m : ℕ) : Measurable fun p : ℝ × ℝ ↦ digitalShift m p.1 p.2 := by
  simp_rw [digitalShift_def]
  have h1 : Measurable fun p : ℝ × ℝ ↦
      ∑ j ∈ Finset.range m,
        (((QMC.realDigit 2 p.1 j + QMC.realDigit 2 p.2 j) % 2 : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1) := by
    refine Finset.measurable_sum _ fun j _ ↦ ?_
    have hmod : Measurable fun q : ℕ × ℕ ↦ (((q.1 + q.2) % 2 : ℕ) : ℝ) := Measurable.of_discrete
    have hpair : Measurable fun p : ℝ × ℝ ↦ (QMC.realDigit 2 p.1 j, QMC.realDigit 2 p.2 j) :=
      ((measurable_realDigit 2 j).comp measurable_fst).prodMk
        ((measurable_realDigit 2 j).comp measurable_snd)
    exact (hmod.comp hpair).div_const _
  have hcast : Measurable fun n : ℕ ↦ (n : ℝ) := Measurable.of_discrete
  have h2 : Measurable fun p : ℝ × ℝ ↦
      p.1 - ∑ j ∈ Finset.range m, (QMC.realDigit 2 p.1 j : ℝ) / (2 : ℝ) ^ (j + 1) :=
    measurable_fst.sub (Finset.measurable_sum _ fun j _ ↦
      (hcast.comp ((measurable_realDigit 2 j).comp measurable_fst)).div_const _)
  exact h1.add h2

/-- Measurability of `x ↦ digitalShift m x σ`. -/
theorem measurable_digitalShift_left (m : ℕ) (σ : ℝ) :
    Measurable fun x : ℝ ↦ digitalShift m x σ := by
  have heq : (fun x : ℝ ↦ digitalShift m x σ) =
      ((fun p : ℝ × ℝ ↦ digitalShift m p.1 p.2) ∘ fun x : ℝ ↦ (x, σ)) := by
    funext x; simp only [Function.comp_apply]
  rw [heq]; exact (measurable_digitalShift m).comp (measurable_id'.prodMk measurable_const)
/-- Measurability of `σ ↦ digitalShift m x σ`. -/
theorem measurable_digitalShift_right (m : ℕ) (x : ℝ) :
    Measurable fun σ : ℝ ↦ digitalShift m x σ := by
  have heq : (fun σ : ℝ ↦ digitalShift m x σ) =
      ((fun p : ℝ × ℝ ↦ digitalShift m p.1 p.2) ∘ fun σ : ℝ ↦ (x, σ)) := by
    funext σ; simp only [Function.comp_apply]
  rw [heq]; exact (measurable_digitalShift m).comp (measurable_const.prodMk measurable_id')
/-- Joint measurability of `digitalShiftVec m` on `(Fin s → ℝ) × (Fin s → ℝ)`. -/
theorem measurable_digitalShiftVec (m : ℕ) {s : ℕ} :
    Measurable fun p : (Fin s → ℝ) × (Fin s → ℝ) ↦ digitalShiftVec m p.1 p.2 := by
  rw [measurable_pi_iff]; intro j
  have heq : (fun p : (Fin s → ℝ) × (Fin s → ℝ) ↦ digitalShiftVec m p.1 p.2 j) =
      ((fun q : ℝ × ℝ ↦ digitalShift m q.1 q.2) ∘
        fun p : (Fin s → ℝ) × (Fin s → ℝ) ↦ (((fun u : Fin s → ℝ ↦ u j) ∘ Prod.fst) p,
          ((fun u : Fin s → ℝ ↦ u j) ∘ Prod.snd) p)) := by
    funext p; simp only [Function.comp_apply, digitalShiftVec_apply]
  rw [heq]
  exact (measurable_digitalShift m).comp
    (((measurable_pi_apply j).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd))
/-- Measurability of `x ↦ digitalShiftVec m x σ`. -/
theorem measurable_digitalShiftVec_left (m : ℕ) {s : ℕ} (σ : Fin s → ℝ) :
    Measurable fun x : Fin s → ℝ ↦ digitalShiftVec m x σ := by
  rw [measurable_pi_iff]; intro j
  have heq : (fun x : Fin s → ℝ ↦ digitalShiftVec m x σ j) =
      ((fun t : ℝ ↦ digitalShift m t (σ j)) ∘ fun x : Fin s → ℝ ↦ x j) := by
    funext x; simp only [Function.comp_apply, digitalShiftVec_apply]
  rw [heq]; exact (measurable_digitalShift_left m (σ j)).comp (measurable_pi_apply j)
/-- Measurability of `σ ↦ digitalShiftVec m x σ`. -/
theorem measurable_digitalShiftVec_right (m : ℕ) {s : ℕ} (x : Fin s → ℝ) :
    Measurable fun σ : Fin s → ℝ ↦ digitalShiftVec m x σ := by
  rw [measurable_pi_iff]; intro j
  have heq : (fun σ : Fin s → ℝ ↦ digitalShiftVec m x σ j) =
      ((fun t : ℝ ↦ digitalShift m (x j) t) ∘ fun σ : Fin s → ℝ ↦ σ j) := by
    funext σ; simp only [Function.comp_apply, digitalShiftVec_apply]
  rw [heq]; exact (measurable_digitalShift_right m (x j)).comp (measurable_pi_apply j)
/-- Measurability of `dyadicWalsh k`. -/
@[fun_prop] theorem measurable_dyadicWalsh (k : ℕ) : Measurable (dyadicWalsh k) := by
  rw [funext (dyadicWalsh_def k)]
  have hexp : Measurable fun x : ℝ ↦
      ∑ j ∈ Finset.range (QMC.digitLen 2 k), QMC.digit 2 k j * QMC.realDigit 2 x j :=
    Finset.measurable_sum _ fun j _ ↦
      (Measurable.of_discrete (f := fun d : ℕ ↦ QMC.digit 2 k j * d)).comp
        (measurable_realDigit 2 j)
  exact (Measurable.of_discrete (f := fun n : ℕ ↦ (-1 : ℝ) ^ n)).comp hexp
/-- Measurability of `dyadicWalshMulti k`. -/
@[fun_prop] theorem measurable_dyadicWalshMulti {s : ℕ} (k : Fin s → ℕ) :
    Measurable (dyadicWalshMulti k) := by
  rw [funext (dyadicWalshMulti_def k)]
  exact Finset.measurable_prod _ fun j _ ↦
    (measurable_dyadicWalsh (k j)).comp (measurable_pi_apply j)
/-- Measurability of `u ↦ signedLocalDiscrepancy (digitalShiftPointSet m E u) J` for any
measurable set `J`. -/
theorem measurable_signedLocalDiscrepancy_digitalShiftPointSet (m : ℕ) {s N : ℕ}
    (E : Fin N → Fin s → ℝ) {J : Set (Fin s → ℝ)} (hJ : MeasurableSet J) :
    Measurable fun u : Fin s → ℝ ↦ signedLocalDiscrepancy (digitalShiftPointSet m E u) J := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [signedLocalDiscrepancy_def]
  · simp_rw [signedLocalDiscrepancy_eq_sum_indicator _ J hN, digitalShiftPointSet_apply]
    exact (measurable_const.mul (Finset.measurable_sum _ fun n _ ↦
      (measurable_const.indicator hJ).comp (measurable_digitalShiftVec_right m (E n)))).sub
      measurable_const
/-- Measurability of `u ↦ signedLocalDiscrepancy (digitalShiftPointSet m E u) (anchoredBox b)`. -/
theorem measurable_signedLocalDiscrepancy_digitalShiftPointSet_anchoredBox (m : ℕ) {s N : ℕ}
    (E : Fin N → Fin s → ℝ) (b : Fin s → ℝ) :
    Measurable fun u : Fin s → ℝ ↦
      signedLocalDiscrepancy (digitalShiftPointSet m E u)
        (NumberTheory.BracketingCover.anchoredBox b) := by
  exact measurable_signedLocalDiscrepancy_digitalShiftPointSet m E
    (NumberTheory.BracketingCover.measurableSet_anchoredBox b)
/-- `ProbabilityTheory.uniformOn (dyadicGridCube m s)` is a probability measure. -/
theorem isProbabilityMeasure_uniformOn_dyadicGridCube (m s : ℕ) :
    IsProbabilityMeasure (ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ))) := by
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn (dyadicGridCube m s).finite_toSet
    (Finset.coe_nonempty.mpr (dyadicGridCube_nonempty m s))

private lemma integrableOn_count_dyadicGridCube {m s : ℕ} {f : (Fin s → ℝ) → ℝ}
    (hf : Measurable f) :
    IntegrableOn f (dyadicGridCube m s : Set (Fin s → ℝ)) Measure.count := by
  have hfin : Measure.count (dyadicGridCube m s : Set (Fin s → ℝ)) < ⊤ := by
    rw [Measure.count_apply_finset]; exact ENNReal.natCast_lt_top _
  let C : ℝ := (dyadicGridCube m s).sup' (dyadicGridCube_nonempty m s) fun v ↦ ‖f v‖
  refine IntegrableOn.of_bound hfin hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (dyadicGridCube m s).measurableSet] with u hu
  exact Finset.le_sup' (fun v ↦ ‖f v‖) (Finset.mem_coe.mp hu)
/-- Any measurable real-valued function on `Fin s → ℝ` is integrable under the uniform distribution
on `dyadicGridCube m s`. -/
theorem integrable_uniformOn_dyadicGridCube {m s : ℕ} {f : (Fin s → ℝ) → ℝ}
    (hf : Measurable f) :
    Integrable f (ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ))) := by
  have hcnt : Measure.count (dyadicGridCube m s : Set (Fin s → ℝ)) ≠ 0 := by
    rw [Measure.count_apply_finset, Nat.cast_ne_zero, card_dyadicGridCube]; positivity
  exact (integrableOn_count_dyadicGridCube hf).integrable.smul_measure (ENNReal.inv_ne_top.mpr hcnt)
/-- Pullback integrability for `ω ↦ f (σ ω)` when `σ` has law `uniformOn (dyadicGridCube m s)`. -/
theorem integrable_comp_uniformOn_dyadicGridCube {m s : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {σ : Ω → Fin s → ℝ} (hσ : AEMeasurable σ μ)
    (hmap : Measure.map σ μ =
      ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ)))
    {f : (Fin s → ℝ) → ℝ} (hf : Measurable f) :
    Integrable (fun ω ↦ f (σ ω)) μ := by
  exact (integrable_map_measure hf.aestronglyMeasurable hσ).mp
    (hmap ▸ integrable_uniformOn_dyadicGridCube hf)
/-- Integrability of `ω ↦ signedLocalDiscrepancy (digitalShiftPointSet m E (σ ω)) (anchoredBox b)`
under any random shift `σ` uniformly distributed on `dyadicGridCube m s`. -/
theorem integrable_signedLocalDiscrepancy_digitalShiftPointSet_anchoredBox {m s N : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {σ : Ω → Fin s → ℝ}
    (hσ : AEMeasurable σ μ)
    (hmap : Measure.map σ μ =
      ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ)))
    (E : Fin N → Fin s → ℝ) (b : Fin s → ℝ) :
    Integrable (fun ω ↦
      signedLocalDiscrepancy (digitalShiftPointSet m E (σ ω))
        (NumberTheory.BracketingCover.anchoredBox b)) μ := by
  exact integrable_comp_uniformOn_dyadicGridCube hσ hmap
    (measurable_signedLocalDiscrepancy_digitalShiftPointSet_anchoredBox m E b)

/-- Expectation of a measurable function `f (σ ω)` when `σ` is uniformly distributed on
`dyadicGridCube m s` equals the normalized finite sum over `dyadicGridCube m s`. -/
theorem integral_uniformOn_dyadicGridCube {m s : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {σ : Ω → Fin s → ℝ} (hσ : AEMeasurable σ μ)
    (hmap : Measure.map σ μ =
      ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ)))
    {f : (Fin s → ℝ) → ℝ} (hf : Measurable f) :
    ∫ ω, f (σ ω) ∂μ = (1 / (2 : ℝ) ^ (m * s)) * ∑ u ∈ dyadicGridCube m s, f u := by
  rw [← integral_map hσ hf.aestronglyMeasurable, hmap]
  change ∫ u, f u ∂((Measure.count (dyadicGridCube m s : Set (Fin s → ℝ)))⁻¹ •
    Measure.count.restrict (dyadicGridCube m s : Set (Fin s → ℝ))) = _
  rw [integral_smul_measure, setIntegral_finset (dyadicGridCube m s)
    (integrableOn_count_dyadicGridCube hf), Measure.count_apply_finset, card_dyadicGridCube]
  have hcard : (((2 ^ (m * s) : ℕ) : ℝ≥0∞)⁻¹).toReal = 1 / (2 : ℝ) ^ (m * s) := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat, one_div]
  have hsum : ∑ u ∈ dyadicGridCube m s, Measure.count.real {u} • f u =
      ∑ u ∈ dyadicGridCube m s, f u := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  rw [hcard, hsum, smul_eq_mul]

/-- For $\bm{x} \in [0, 1)^s$, $\bm{b} \in \overline{\mathbb{Q}}_{2^m}^s$, and $\bm{\sigma}$
uniformly distributed on $\mathbb{Q}_{2^m}^s$,
$\mathbb{E}_{\bm{\sigma}}[\mathbf{1}_{[\bm{0}, \bm{b})}(\bm{x} \oplus \bm{\sigma})]
= \prod_{j=1}^s b_j$. -/
theorem integral_indicator_anchoredBox_digitalShiftVec {m s : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {σ : Ω → Fin s → ℝ} (hσ : AEMeasurable σ μ)
    (hmap : Measure.map σ μ =
      ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ)))
    {x b : Fin s → ℝ} (hx : x ∈ unitCube s)
    (hb : b ∈ dyadicClosedGridCube m s) :
    ∫ ω, (NumberTheory.BracketingCover.anchoredBox b).indicator
      (1 : (Fin s → ℝ) → ℝ) (digitalShiftVec m x (σ ω)) ∂μ = ∏ j : Fin s, b j := by
  have hmeas : Measurable fun u : Fin s → ℝ ↦
      (NumberTheory.BracketingCover.anchoredBox b).indicator (1 : (Fin s → ℝ) → ℝ)
        (digitalShiftVec m x u) :=
    (measurable_const.indicator
      (NumberTheory.BracketingCover.measurableSet_anchoredBox b)).comp
      (measurable_digitalShiftVec_right m x)
  rw [integral_uniformOn_dyadicGridCube hσ hmap hmeas]
  have hexp : ∀ u ∈ dyadicGridCube m s,
      (NumberTheory.BracketingCover.anchoredBox b).indicator (1 : (Fin s → ℝ) → ℝ)
        (digitalShiftVec m x u) =
      ∑ k ∈ freqCube m s,
        (dyadicBoxWalshCoeffMulti m k b * dyadicWalshMulti k x) * dyadicWalshMulti k u := by
    intro u _
    rw [indicator_anchoredBox_eq_sum_dyadicWalshMulti hb (digitalShiftVec_mem_unitCube hx u)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [dyadicWalshMulti_digitalShiftVec (mem_freqCube_iff.mp hk) hx u, mul_assoc]
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm, Finset.mul_sum]
  have hterm : ∀ k ∈ freqCube m s,
      (1 / (2 : ℝ) ^ (m * s)) *
        ∑ u ∈ dyadicGridCube m s,
          (dyadicBoxWalshCoeffMulti m k b * dyadicWalshMulti k x) * dyadicWalshMulti k u =
      if k = 0 then ∏ j : Fin s, b j else 0 := by
    intro k hk
    rw [← Finset.mul_sum, mul_left_comm, sum_dyadicWalshMulti_dyadicGridCube hk]
    by_cases hk0 : k = 0
    · subst hk0; simp [dyadicBoxWalshCoeffMulti_zero hb]
    · simp [hk0]
  have h0 : (0 : Fin s → ℕ) ∈ freqCube m s := mem_freqCube_iff.mpr fun _ ↦ by positivity
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ _ (fun _ ↦ ∏ j : Fin s, b j)]
  simp [h0]

/-- Measure-theoretic expectation form of shift unbiasedness: for any $E \subseteq [0, 1)^s$ and
$\bm{b} \in \overline{\mathbb{Q}}_{2^m}^s$, the expected signed local discrepancy of
$E \oplus \bm{\sigma}$ vanishes. -/
theorem integral_signedLocalDiscrepancy_digitalShiftPointSet_eq_zero {m s N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {σ : Ω → Fin s → ℝ} (hσ : AEMeasurable σ μ)
    (hmap : Measure.map σ μ =
      ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ)))
    {E : Fin N → Fin s → ℝ} (hE : ∀ n, E n ∈ unitCube s)
    {b : Fin s → ℝ} (hb : b ∈ dyadicClosedGridCube m s) :
    ∫ ω, signedLocalDiscrepancy (digitalShiftPointSet m E (σ ω))
      (NumberTheory.BracketingCover.anchoredBox b) ∂μ = 0 := by
  rw [integral_uniformOn_dyadicGridCube hσ hmap
    (measurable_signedLocalDiscrepancy_digitalShiftPointSet_anchoredBox m E b)]
  exact avg_signedLocalDiscrepancy_digitalShiftPointSet_eq_zero hE hb

/-! ### 3. Nonzero Walsh Coefficient Sums (`\label{lem_aux}`, `Lat_Star_Dis_acc.tex`,
  Section 2.1) -/

private lemma sum_dyadicBoxWalshCoeff_eq_ite {m : ℕ} {b : ℝ} (hb : b ∈ dyadicClosedGrid m) :
    ∑ k ∈ Finset.range (2 ^ m), dyadicBoxWalshCoeff m k b = if 0 < b then 1 else 0 := by
  have hind := indicator_Ico_eq_sum_dyadicWalsh hb
    (show (0 : ℝ) ∈ Set.Ico 0 1 from ⟨le_rfl, zero_lt_one⟩)
  have hwal0 : ∀ k ∈ Finset.range (2 ^ m),
      dyadicBoxWalshCoeff m k b * dyadicWalsh k 0 = dyadicBoxWalshCoeff m k b := by
    intro k _; rw [show dyadicWalsh k 0 = 1 by simp [dyadicWalsh_def], mul_one]
  rw [Finset.sum_congr rfl hwal0] at hind
  rw [← hind]
  by_cases hb0 : 0 < b <;> simp [hb0]

private lemma sum_dyadicBoxWalshCoeff_sq {m : ℕ} {b : ℝ} (hb : b ∈ dyadicClosedGrid m) :
    ∑ k ∈ Finset.range (2 ^ m), dyadicBoxWalshCoeff m k b ^ 2 = b := by
  rcases exists_nat_le_of_mem_dyadicClosedGrid.mp hb with ⟨w, hw, rfl⟩
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hfl : Nat.floor ((w : ℝ) / (2 : ℝ) ^ m * (2 : ℝ) ^ m) = w := by
    rw [div_mul_cancel₀ _ hpow.ne', Nat.floor_natCast]
  simp_rw [dyadicBoxWalshCoeff_def, hfl, mul_pow]
  rw [← Finset.mul_sum]
  have hexp : ∀ k ∈ Finset.range (2 ^ m),
      (∑ v ∈ Finset.range w, dyadicWalsh k ((v : ℝ) / (2 : ℝ) ^ m)) ^ 2 =
      ∑ u ∈ Finset.range w, ∑ v ∈ Finset.range w,
        dyadicWalsh k ((u : ℝ) / (2 : ℝ) ^ m) * dyadicWalsh k ((v : ℝ) / (2 : ℝ) ^ m) := by
    intro k _; rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  have hinner : ∀ u ∈ Finset.range w,
      (∑ k ∈ Finset.range (2 ^ m), ∑ v ∈ Finset.range w,
        dyadicWalsh k ((u : ℝ) / (2 : ℝ) ^ m) * dyadicWalsh k ((v : ℝ) / (2 : ℝ) ^ m)) =
      (2 : ℝ) ^ m := by
    intro u hu; rw [Finset.sum_comm]
    have hpair : ∀ v ∈ Finset.range w,
        (∑ k ∈ Finset.range (2 ^ m),
          dyadicWalsh k ((u : ℝ) / (2 : ℝ) ^ m) * dyadicWalsh k ((v : ℝ) / (2 : ℝ) ^ m)) =
        if v = u then (2 : ℝ) ^ m else 0 := by
      intro v hv; rw [sum_dyadicWalsh_mul_eq_ite]
      have hu_lt : u < 2 ^ m := (Finset.mem_range.mp hu).trans_le hw
      have hv_lt : v < 2 ^ m := (Finset.mem_range.mp hv).trans_le hw
      have hu_mem : (u : ℝ) / (2 : ℝ) ^ m ∈ dyadicGrid m := mem_dyadicGrid_iff.mpr ⟨u, hu_lt, rfl⟩
      have hv_mem : (v : ℝ) / (2 : ℝ) ^ m ∈ dyadicGrid m := mem_dyadicGrid_iff.mpr ⟨v, hv_lt, rfl⟩
      have hiff : (∀ a < m, QMC.realDigit 2 ((u : ℝ) / (2 : ℝ) ^ m) a =
          QMC.realDigit 2 ((v : ℝ) / (2 : ℝ) ^ m) a) ↔ v = u := by
        refine ⟨fun hall ↦ ?_, ?_⟩
        · have hsum_eq : (u : ℝ) / (2 : ℝ) ^ m = (v : ℝ) / (2 : ℝ) ^ m := by
            rw [← sum_realDigit_of_mem_dyadicGrid hu_mem, ← sum_realDigit_of_mem_dyadicGrid hv_mem]
            exact Finset.sum_congr rfl fun j hj ↦ by rw [hall j (Finset.mem_range.mp hj)]
          exact (Nat.cast_injective (div_left_inj₀ hpow.ne' |>.mp hsum_eq)).symm
        · rintro rfl _ _; rfl
      by_cases hvu : v = u
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd (hiff.mpr hvu) hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd hvu hn]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hvu,
          ite_eq_right_iff.mpr fun h ↦ absurd h hvu]
    rw [Finset.sum_congr rfl hpair, Finset.sum_ite_eq' _ _ (fun _ ↦ (2 : ℝ) ^ m)]
    simp [hu]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hpow.ne']

/-- Unconditional formula for $\sum_{\bm{k} \ne \bm{0}} c_{\bm{k}}(\bm{b})$ over all
$\bm{b} \in \overline{\mathbb{Q}}_{2^m}^s$, accounting for vanishing coordinates $b_j = 0$. -/
theorem sum_nonzeroFreqCube_dyadicBoxWalshCoeffMulti_eq_ite {m s : ℕ} {b : Fin s → ℝ}
    (hb : b ∈ dyadicClosedGridCube m s) :
    ∑ k ∈ nonzeroFreqCube m s, dyadicBoxWalshCoeffMulti m k b =
      (if ∀ j, 0 < b j then (1 : ℝ) else 0) - ∏ j : Fin s, b j := by
  have h0 : (0 : Fin s → ℕ) ∈ freqCube m s := mem_freqCube_iff.mpr fun _ ↦ by positivity
  have hfull : ∑ k ∈ freqCube m s, dyadicBoxWalshCoeffMulti m k b =
      if ∀ j, 0 < b j then (1 : ℝ) else 0 := by
    simp_rw [freqCube_def, dyadicBoxWalshCoeffMulti_def]
    rw [Finset.sum_prod_piFinset (Finset.range (2 ^ m))
      fun j k ↦ dyadicBoxWalshCoeff m k (b j)]
    have hcoord : ∀ j : Fin s,
        ∑ k ∈ Finset.range (2 ^ m), dyadicBoxWalshCoeff m k (b j) =
          if 0 < b j then (1 : ℝ) else 0 :=
      fun j ↦ sum_dyadicBoxWalshCoeff_eq_ite (mem_dyadicClosedGridCube_iff_forall.mp hb j)
    simp_rw [hcoord]
    by_cases hall : ∀ j, 0 < b j
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hall hn]
      exact Finset.prod_eq_one fun j _ ↦ ite_eq_left_iff.mpr fun hn ↦ absurd (hall j) hn
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall]
      push Not at hall; rcases hall with ⟨j₀, hj₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j₀)
        (ite_eq_right_iff.mpr fun h ↦ absurd h hj₀.not_gt)
  have hsplit := Finset.add_sum_erase (freqCube m s) (fun k ↦ dyadicBoxWalshCoeffMulti m k b) h0
  rw [← nonzeroFreqCube_def, dyadicBoxWalshCoeffMulti_zero hb, hfull] at hsplit
  linarith

/-- First identity for nonzero dyadic box Walsh coefficients when all coordinates of
$\bm{b} \in \overline{\mathbb{Q}}_{2^m}^s$ are strictly positive:
$\sum_{\bm{k} \ne \bm{0}} c_{\bm{k}}(\bm{b}) = 1 - \prod_{j=1}^s b_j$. -/
theorem sum_nonzeroFreqCube_dyadicBoxWalshCoeffMulti {m s : ℕ} {b : Fin s → ℝ}
    (hb : b ∈ dyadicClosedGridCube m s) (hb_pos : ∀ j, 0 < b j) :
    ∑ k ∈ nonzeroFreqCube m s, dyadicBoxWalshCoeffMulti m k b = 1 - ∏ j : Fin s, b j := by
  rw [sum_nonzeroFreqCube_dyadicBoxWalshCoeffMulti_eq_ite hb]; simp [hb_pos]
/-- Necessary and sufficient characterization of when
$\sum_{\bm{k} \ne \bm{0}} c_{\bm{k}}(\bm{b}) = 1 - \prod_{j=1}^s b_j$ holds on
$\overline{\mathbb{Q}}_{2^m}^s$. -/
theorem sum_nonzeroFreqCube_dyadicBoxWalshCoeffMulti_eq_iff {m s : ℕ} {b : Fin s → ℝ}
    (hb : b ∈ dyadicClosedGridCube m s) :
    ∑ k ∈ nonzeroFreqCube m s, dyadicBoxWalshCoeffMulti m k b = 1 - ∏ j : Fin s, b j ↔
      ∀ j, 0 < b j := by
  rw [sum_nonzeroFreqCube_dyadicBoxWalshCoeffMulti_eq_ite hb]
  by_cases hall : ∀ j, 0 < b j
  · simp [hall]
  · simp only [hall, ↓reduceIte]; exact ⟨fun h ↦ by linarith, False.elim⟩
/-- Concrete non-degenerate counterexample at $m = 2, s = 2, \bm{b} = (0, 1/2) \in
\overline{\mathbb{Q}}_4^2$ showing that
$\sum_{\bm{k} \ne \bm{0}} c_{\bm{k}}(\bm{b}) = 1 - \prod_{j=1}^s b_j$ fails when a coordinate of
$\bm{b}$ vanishes (`0 ≠ 1`). -/
theorem sum_nonzeroFreqCube_dyadicBoxWalshCoeffMulti_zero_corner_ne :
    (![0, 1 / 2] : Fin 2 → ℝ) ∈ dyadicClosedGridCube 2 2 ∧
      ∑ k ∈ nonzeroFreqCube 2 2,
          dyadicBoxWalshCoeffMulti 2 k (![0, 1 / 2] : Fin 2 → ℝ) ≠
        1 - ∏ j : Fin 2, (![0, 1 / 2] : Fin 2 → ℝ) j := by
  have hb : (![0, 1 / 2] : Fin 2 → ℝ) ∈ dyadicClosedGridCube 2 2 := by
    refine mem_dyadicClosedGridCube_iff.mpr fun j ↦ ?_
    fin_cases j
    · exact Or.inr ⟨0, by norm_num, by simp⟩
    · exact Or.inr ⟨2, by norm_num, by norm_num⟩
  refine ⟨hb, ?_⟩
  rw [ne_eq, sum_nonzeroFreqCube_dyadicBoxWalshCoeffMulti_eq_iff hb]
  exact fun hall ↦ (lt_irrefl (0 : ℝ)) (by simpa using hall 0)
/-- Parseval identity for nonzero dyadic box Walsh coefficients over all
$\bm{b} \in \overline{\mathbb{Q}}_{2^m}^s$:
$\sum_{\bm{k} \ne \bm{0}} c_{\bm{k}}(\bm{b})^2 = (\prod_{j=1}^s b_j)(1 - \prod_{j=1}^s b_j)$. -/
theorem sum_nonzeroFreqCube_dyadicBoxWalshCoeffMulti_sq {m s : ℕ} {b : Fin s → ℝ}
    (hb : b ∈ dyadicClosedGridCube m s) :
    ∑ k ∈ nonzeroFreqCube m s, dyadicBoxWalshCoeffMulti m k b ^ 2 =
      (∏ j : Fin s, b j) * (1 - ∏ j : Fin s, b j) := by
  have h0 : (0 : Fin s → ℕ) ∈ freqCube m s := mem_freqCube_iff.mpr fun _ ↦ by positivity
  have hfull : ∑ k ∈ freqCube m s, dyadicBoxWalshCoeffMulti m k b ^ 2 = ∏ j : Fin s, b j := by
    simp_rw [freqCube_def, dyadicBoxWalshCoeffMulti_def, ← Finset.prod_pow]
    rw [Finset.sum_prod_piFinset (Finset.range (2 ^ m))
      fun j k ↦ dyadicBoxWalshCoeff m k (b j) ^ 2]
    exact Finset.prod_congr rfl fun j _ ↦
      sum_dyadicBoxWalshCoeff_sq (mem_dyadicClosedGridCube_iff_forall.mp hb j)
  have hsplit := Finset.add_sum_erase (freqCube m s)
    (fun k ↦ dyadicBoxWalshCoeffMulti m k b ^ 2) h0
  rw [← nonzeroFreqCube_def, dyadicBoxWalshCoeffMulti_zero hb, hfull] at hsplit
  linarith [show (∏ j : Fin s, b j) * (1 - ∏ j : Fin s, b j) =
    (∏ j : Fin s, b j) - (∏ j : Fin s, b j) ^ 2 by ring]

end Papers.arxiv_2509_15877
