module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Altizio, "Zeros of Stern polynomials in the complex plane", arXiv:2511.03847 (v1),
https://arxiv.org/abs/2511.03847. Original paper copyright (c) 2025 David Altizio, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2511_03847.DiskGeomBounds
public import Papers.arxiv_2511_03847.Parabola
public import Papers.arxiv_2511_03847.SetInclusions
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Root-Freeness of the Stern Disk and Irreducibility of Prime Stern Polynomials

Section 5 (*Proof of the Nonvanishing Criterion*) and the main theorems from Sections 1 and 3 of
David Altizio, *Zeros of Stern polynomials in the complex plane* (`arXiv:2511.03847v1`).

## Main declarations (in `namespace Papers.arxiv_2511_03847`)

* `Papers.arxiv_2511_03847.sternRatio_mem_sternParabola_of_mem_upperHalfSet_sternDisk`,
  `Papers.arxiv_2511_03847.sternRatioSet_subset_sternParabola_of_mem_upperHalfSet_sternDisk`:
  for every $z \in \mathcal{B}^+ = \{w \in \mathbb{C} : |w - 2| \le 1,\; \mathrm{Im}(w) \ge 0\}$
  and all integers $a, b \ge 1$, the continued-fraction ratio $z_{a,b} = z^a / ((z)_a (z)_b)$ lies
  in the parabolic element set $E = E_{\pi/12}$, so $\mathcal{A}_z \subseteq E$.
* `Papers.arxiv_2511_03847.sternRatioSet_sternBoundaryArc_seven_pi_subset_sternParabola`:
  concrete boundary specialization at $z = (2 - \cos(\pi / 7)) + i\sin(\pi / 7) \in
  \partial \mathcal{B}^+$.
* `Papers.arxiv_2511_03847.eval_sternPoly_ne_zero_of_mem_sternDisk`,
  `Papers.arxiv_2511_03847.notMem_roots_sternPoly_of_mem_sternDisk`,
  `Papers.arxiv_2511_03847.notMem_oddRootSet_of_mem_sternDisk`,
  `Papers.arxiv_2511_03847.disjoint_oddRootSet_sternDisk`: no Stern polynomial $S_n(\lambda)$
  ($n \neq 0$) vanishes at any point of $\mathcal{B} = \{z \in \mathbb{C} : |z - 2| \le 1\}$, and
  $\mathcal{S} \cap \mathcal{B} = \emptyset$.
* `Papers.arxiv_2511_03847.isPrimitive_sternPoly_int`,
  `Papers.arxiv_2511_03847.one_lt_abs_eval_two_of_dvd_sternPoly_int`,
  `Papers.arxiv_2511_03847.irreducible_sternPoly_int`,
  `Papers.arxiv_2511_03847.irreducible_sternPoly_rat`: primitivity of
  $S_n(\lambda) \in \mathbb{Z}[\lambda]$ for odd $n$ and $n = 2$, the evaluation lower bound
  $|P(2)| > 1$ for every non-constant integer divisor $P \mid S_n$, and irreducibility of
  $S_p(\lambda)$ in both $\mathbb{Z}[\lambda]$ and $\mathbb{Q}[\lambda]$ for every prime $p$
  (resolving the conjecture of Ulas and Ulas).

## Source correspondence

* Section 5 (`arXiv:2511.03847v1`, seven-case proof of $z_{a,b} \in E_{\pi/12}$ on $\mathcal{B}^+$,
  lines 975–1068) and `\label{fig:Az-sample}` (line 377):
  `Papers.arxiv_2511_03847.sternRatio_mem_sternParabola_of_mem_upperHalfSet_sternDisk`,
  `Papers.arxiv_2511_03847.sternRatioSet_subset_sternParabola_of_mem_upperHalfSet_sternDisk`,
  `Papers.arxiv_2511_03847.sternRatioSet_sternBoundaryArc_seven_pi_subset_sternParabola`.
* `\label{thm:roots-disk}` (`arXiv:2511.03847v1`, line 144):
  `Papers.arxiv_2511_03847.eval_sternPoly_ne_zero_of_mem_sternDisk`,
  `Papers.arxiv_2511_03847.notMem_roots_sternPoly_of_mem_sternDisk`,
  `Papers.arxiv_2511_03847.notMem_oddRootSet_of_mem_sternDisk`,
  `Papers.arxiv_2511_03847.disjoint_oddRootSet_sternDisk`.
* `\label{thm:prime-poly-irred}` (`arXiv:2511.03847v1`, Abstract line 55, Section 1 line 152, and
  Section 3 proof lines 382–392):
  `Papers.arxiv_2511_03847.one_lt_abs_eval_two_of_dvd_sternPoly_int`,
  `Papers.arxiv_2511_03847.irreducible_sternPoly_int`,
  `Papers.arxiv_2511_03847.irreducible_sternPoly_rat`.

## Formalization notes

* Section 5 (`arXiv:2511.03847v1`, Case 3 lines 1023–1025): writes $z - 1 \in B_1(2)^+$ and uses the
  literal sumset $\mathcal{E}_c = B_{1/5}(0) + B_1(2)^+$; for $z \in \mathcal{B}^+ =
  \overline{B}_1[2]^+$, $z - 1$ lies in the closed shifted half-disk $\overline{B}_1[1]^+$, and the
  inclusion into $E_{\pi/12}$ uses the closed sumset sharpening
  `Papers.arxiv_2511_03847.closedBall_add_upperHalfSet_closedBall_subset_sternParabola`.
  Similarly, deducing nonvanishing of $S_n(z)$ for all $n \neq 0$ on $\mathcal{B}$ uses $z \neq 0$
  and $(z)_a \neq 0$ via
  `Papers.arxiv_2511_03847.eval_sternPoly_ne_zero_of_sternRatio_mem_sternParabola`.
-/

@[expose] public section

namespace Papers.arxiv_2511_03847

open Polynomial
open scoped Pointwise

/-! ### 1. Case-by-case inclusion $z_{a,b} \in E_{\pi/12}$ on $\mathcal{B}^+$ -/

section SevenCases

private lemma norm_sub_ofReal_sq_eq (z : ℂ) (r : ℝ) :
    ‖z - (r : ℂ)‖ ^ 2 = (z.re - r) ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq]

private lemma sternGeom_two_eq (z : ℂ) : sternGeom ℂ z 2 = 1 + z := by
  rw [sternGeom_succ, sternGeom_one, pow_one]

private lemma sternGeom_three_eq (z : ℂ) : sternGeom ℂ z 3 = 1 + z + z ^ 2 := by
  rw [sternGeom_succ, sternGeom_two_eq]

private lemma sternGeom_four_eq (z : ℂ) : sternGeom ℂ z 4 = 1 + z + z ^ 2 + z ^ 3 := by
  rw [sternGeom_succ, sternGeom_three_eq]

private lemma re_inv_pow_two_add_four_nonneg {z : ℂ} (hz : z ∈ upperHalfSet sternDisk) :
    0 ≤ ((z ^ 2)⁻¹).re + ((z ^ 4)⁻¹).re := by
  have h2 : 0 ≤ ((z ^ 2)⁻¹).re := re_inv_pow_nonneg_of_le_three hz (by decide)
  have habs := abs_re_inv_pow_four_le_abs_re_inv_pow_two hz
  rw [abs_of_nonneg h2] at habs
  linarith [(abs_le.mp habs).1]

private lemma re_zpow_neg_two_add_neg_four_nonneg {z : ℂ} (hz : z ∈ upperHalfSet sternDisk) :
    0 ≤ (z ^ (-2 : ℤ)).re + (z ^ (-4 : ℤ)).re := by
  simpa [zpow_neg, zpow_natCast] using re_inv_pow_two_add_four_nonneg hz

/-- For $b = 1$ and $1 \le a \le 4$, $(z)_a / z^a = z^{-1} + \dots + z^{-a}$ satisfies
$\mathrm{Re}((z)_a / z^a) \ge 1/3$ and $\mathrm{Im}((z)_a / z^a) \le 0$, so
$z_{a,1} \in \overline{B}_{3/2}[3/2]^+ \subseteq \overline{B}_{7/4}[3/2]^+ \subseteq E_{\pi/12}$. -/
private lemma sternRatio_mem_case1 {z : ℂ} (hz : z ∈ upperHalfSet sternDisk)
    {a : ℕ} (ha1 : 1 ≤ a) (ha4 : a ≤ 4) :
    sternRatio z a 1 ∈ sternParabola := by
  have hzB : z ∈ sternDisk := (mem_upperHalfSet_iff.mp hz).1
  have hz0 : z ≠ 0 := ne_zero_of_mem_sternDisk hzB
  have h1_re : 1 / 3 ≤ (z⁻¹).re := one_third_le_re_inv hz
  have h2_re : 0 ≤ ((z ^ 2)⁻¹).re := re_inv_pow_nonneg_of_le_three hz (by decide)
  have h3_re : 0 ≤ ((z ^ 3)⁻¹).re := re_inv_pow_nonneg_of_le_three hz (by decide)
  have h24_re : 0 ≤ ((z ^ 2)⁻¹).re + ((z ^ 4)⁻¹).re := re_inv_pow_two_add_four_nonneg hz
  have h1_im : (z⁻¹).im ≤ 0 := by simpa using im_inv_pow_nonpos hz (j := 1) (by decide)
  have h2_im : ((z ^ 2)⁻¹).im ≤ 0 := im_inv_pow_nonpos hz (by decide)
  have h3_im : ((z ^ 3)⁻¹).im ≤ 0 := im_inv_pow_nonpos hz (by decide)
  have h4_im : ((z ^ 4)⁻¹).im ≤ 0 := im_inv_pow_nonpos hz (by decide)
  set w : ℂ := sternGeom ℂ z a / z ^ a
  have hw_bounds : 1 / 3 ≤ w.re ∧ w.im ≤ 0 := by
    rcases (by omega : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4) with rfl | rfl | rfl | rfl
    · have hw : w = z⁻¹ := by simp [w, one_div]
      rw [hw]; exact ⟨h1_re, h1_im⟩
    · have hw : w = z⁻¹ + (z ^ 2)⁻¹ := by
        dsimp [w]; rw [sternGeom_two_eq]; field_simp [hz0]; ring
      rw [hw]; simp only [Complex.add_re, Complex.add_im]
      exact ⟨by linarith, by linarith⟩
    · have hw : w = z⁻¹ + (z ^ 2)⁻¹ + (z ^ 3)⁻¹ := by
        dsimp [w]; rw [sternGeom_three_eq]; field_simp [hz0]; ring
      rw [hw]; simp only [Complex.add_re, Complex.add_im]
      exact ⟨by linarith, by linarith⟩
    · have hw : w = z⁻¹ + (z ^ 3)⁻¹ + ((z ^ 2)⁻¹ + (z ^ 4)⁻¹) := by
        dsimp [w]; rw [sternGeom_four_eq]; field_simp [hz0]; ring
      rw [hw]; simp only [Complex.add_re, Complex.add_im]
      exact ⟨by linarith, by linarith⟩
  obtain ⟨hw_re, hw_im⟩ := hw_bounds
  have hw0 : w ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hw_re; linarith
  set u : ℂ := sternRatio z a 1
  have hu_eq : u = w⁻¹ := by
    simp only [u, w, sternRatio_apply, sternGeom_one, mul_one, inv_div]
  have hu0 : u ≠ 0 := by rw [hu_eq]; exact inv_ne_zero hw0
  have hu_im : 0 ≤ u.im := by
    rw [hu_eq, Complex.inv_im]
    exact div_nonneg (neg_nonneg.mpr hw_im) (Complex.normSq_nonneg w)
  have hu_inv_re : 1 / 3 ≤ (u⁻¹).re := by rwa [hu_eq, inv_inv]
  have hnsq_pos : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu0
  rw [Complex.inv_re, le_div_iff₀ hnsq_pos, Complex.normSq_apply] at hu_inv_re
  have hball : u ∈ Metric.closedBall (3 / 2 : ℂ) (7 / 4) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsq : ‖u - ((3 / 2 : ℝ) : ℂ)‖ ^ 2 ≤ (7 / 4) ^ 2 := by
      rw [norm_sub_ofReal_sq_eq]; linarith [sq u.re, sq u.im]
    push_cast at hsq
    nlinarith [norm_nonneg (u - 3 / 2)]
  exact upperHalfSet_closedBall_subset_sternParabola (mem_upperHalfSet_iff.mpr ⟨hball, hu_im⟩)

private lemma sternGeom_mul_div_pow_eq_sum {z : ℂ} (hz0 : z ≠ 0) (a b : ℕ) :
    (sternGeom ℂ z a * sternGeom ℂ z b) / z ^ a =
      ∑ p ∈ Finset.range b ×ˢ Finset.Icc 1 a, z ^ ((p.1 : ℤ) - (p.2 : ℤ)) := by
  have hdiv : sternGeom ℂ z a / z ^ a = ∑ k ∈ Finset.Icc 1 a, z ^ (-(k : ℤ)) := by
    induction a with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotMem : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hIcc, Finset.sum_insert hnotMem, sternGeom_succ', ← ih]
      have hpow : z ^ (-(m + 1 : ℕ) : ℤ) = (z ^ (m + 1))⁻¹ := by
        rw [zpow_neg, zpow_natCast]
      push_cast at hpow ⊢
      rw [hpow, pow_succ]
      field_simp [hz0]
  rw [mul_comm, mul_div_assoc, hdiv, sternGeom_def, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← zpow_natCast z p.1, ← zpow_add₀ hz0, sub_eq_add_neg]

/-- For $2 \le b \le 4$ and $1 \le a \le 4$, expanding $(z)_a (z)_b / z^a =
\sum_{j=0}^{b-1} \sum_{k=1}^a z^{j-k}$ gives real part at least $1 + 1/3 = 4/3 > 23/20$, so
$z_{a,b} \in \{\mathrm{Re}\,w \ge 23/20\}^{-1} \subseteq E_{\pi/12}$. -/
private lemma sternRatio_mem_case2 {z : ℂ} (hz : z ∈ upperHalfSet sternDisk)
    {a b : ℕ} (ha1 : 1 ≤ a) (ha4 : a ≤ 4) (hb2 : 2 ≤ b) (hb4 : b ≤ 4) :
    sternRatio z a b ∈ sternParabola := by
  have hzB : z ∈ sternDisk := (mem_upperHalfSet_iff.mp hz).1
  have hz0 : z ≠ 0 := ne_zero_of_mem_sternDisk hzB
  have h1_re : 1 / 3 ≤ (z ^ (-1 : ℤ)).re := by simpa using one_third_le_re_inv hz
  set S : Finset (ℕ × ℕ) := Finset.range b ×ˢ Finset.Icc 1 a
  set w : ℂ := (sternGeom ℂ z a * sternGeom ℂ z b) / z ^ a
  have hw_sum : w.re = ∑ p ∈ S, (z ^ ((p.1 : ℤ) - (p.2 : ℤ))).re := by
    dsimp [w]
    rw [sternGeom_mul_div_pow_eq_sum hz0, Complex.re_sum]
  have hw_ge : 23 / 20 ≤ w.re := by
    rcases (by omega : a ≤ 3 ∨ a = 4) with ha3 | rfl
    · set T : Finset (ℕ × ℕ) := {(1, 1), (0, 1)}
      have hTS : T ⊆ S := by
        intro p hp
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;>
          simp only [S, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] <;> omega
      have hT_sum : ∑ p ∈ T, (z ^ ((p.1 : ℤ) - (p.2 : ℤ))).re = 1 + (z ^ (-1 : ℤ)).re := by
        rw [Finset.sum_pair (by decide)]; norm_num
      have hrest : 0 ≤ ∑ p ∈ S \ T, (z ^ ((p.1 : ℤ) - (p.2 : ℤ))).re := by
        refine Finset.sum_nonneg fun p hp ↦ ?_
        have hpS := (Finset.mem_sdiff.mp hp).1
        simp only [S, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hpS
        refine re_zpow_nonneg_of_abs_le_three hz (abs_le.mpr ⟨by omega, by omega⟩)
      have hsplit := (Finset.sum_sdiff hTS (f := fun p : ℕ × ℕ ↦
        (z ^ ((p.1 : ℤ) - (p.2 : ℤ))).re)).symm
      rw [hw_sum, hsplit, hT_sum]
      linarith
    · set T : Finset (ℕ × ℕ) := {(1, 1), (0, 1), (0, 2), (0, 4)}
      have hTS : T ⊆ S := by
        intro p hp
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl <;>
          simp only [S, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] <;> omega
      have hT_sum : ∑ p ∈ T, (z ^ ((p.1 : ℤ) - (p.2 : ℤ))).re =
          1 + (z ^ (-1 : ℤ)).re + ((z ^ (-2 : ℤ)).re + (z ^ (-4 : ℤ)).re) := by
        dsimp [T]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        norm_num; ring
      have hrest : 0 ≤ ∑ p ∈ S \ T, (z ^ ((p.1 : ℤ) - (p.2 : ℤ))).re := by
        refine Finset.sum_nonneg fun p hp ↦ ?_
        obtain ⟨hpS, hpT⟩ := Finset.mem_sdiff.mp hp
        simp only [S, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hpS
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hpT
        have hne04 : p ≠ (0, 4) := fun h ↦ hpT (Or.inr (Or.inr (Or.inr h)))
        have hgt : -3 ≤ (p.1 : ℤ) - (p.2 : ℤ) := by
          by_contra hlt
          apply hne04
          ext <;> omega
        exact re_zpow_nonneg_of_abs_le_three hz (abs_le.mpr ⟨hgt, by omega⟩)
      have h24 := re_zpow_neg_two_add_neg_four_nonneg hz
      have hsplit := (Finset.sum_sdiff hTS (f := fun p : ℕ × ℕ ↦
        (z ^ ((p.1 : ℤ) - (p.2 : ℤ))).re)).symm
      rw [hw_sum, hsplit, hT_sum]
      linarith
  refine parabolaSetDHalfPlaneInv_subset_sternParabola ?_
  rw [mem_parabolaSetDHalfPlaneInv_iff]
  have hinv : (sternRatio z a b)⁻¹ = w := by
    simp only [w, sternRatio_apply, inv_div]
  rwa [hinv]

private lemma five_le_norm_sternGeom_of_five_le {z : ℂ} (hzB : z ∈ sternDisk)
    {a : ℕ} (ha5 : 5 ≤ a) : (5 : ℝ) ≤ ‖sternGeom ℂ z a‖ := by
  have hmin := min_le_norm_sternGeom_of_mem_sternDisk (by omega : 1 ≤ a) hzB
  have ha_real : (5 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha5
  have hle : (5 : ℝ) ≤ min (a : ℝ) (11 / 2) := le_min ha_real (by norm_num)
  exact hle.trans hmin

/-- For $b = 1$ and $a \ge 5$, $z_{a,1} = (z - 1) + (z)_a^{-1} \in
\overline{B}_{1/5}[0] + \overline{B}_1[1]^+ \subseteq E_{\pi/12}$. -/
private lemma sternRatio_mem_case3 {z : ℂ} (hz : z ∈ upperHalfSet sternDisk)
    {a : ℕ} (ha5 : 5 ≤ a) :
    sternRatio z a 1 ∈ sternParabola := by
  obtain ⟨hzB, him⟩ := mem_upperHalfSet_iff.mp hz
  have hre1 : 1 ≤ z.re := one_le_re_of_mem_sternDisk hzB
  have hga_ne : sternGeom ℂ z a ≠ 0 := sternGeom_ne_zero_of_one_le_re hre1 (by omega)
  have hga_ge : (5 : ℝ) ≤ ‖sternGeom ℂ z a‖ := five_le_norm_sternGeom_of_five_le hzB ha5
  have hdecomp : sternRatio z a 1 = (sternGeom ℂ z a)⁻¹ + (z - 1) := by
    rw [sternRatio_apply, sternGeom_one, mul_one]
    have hpow : z ^ a = (z - 1) * sternGeom ℂ z a + 1 := by
      linear_combination -(mul_sub_one_sternGeom z a)
    rw [hpow, add_div, mul_div_cancel_right₀ _ hga_ne, one_div, add_comm]
  rw [hdecomp]
  refine closedBall_add_upperHalfSet_closedBall_subset_sternParabola
    ⟨(sternGeom ℂ z a)⁻¹, ?_, z - 1, ?_, rfl⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_inv, one_div]
    exact inv_anti₀ (by norm_num) hga_ge
  · refine mem_upperHalfSet_iff.mpr ⟨?_, by simp [him]⟩
    rw [Metric.mem_closedBall, dist_eq_norm, show z - 1 - 1 = z - 2 by ring]
    exact mem_sternDisk_iff.mp hzB

private lemma sternRatio_decomp {z : ℂ} {a b : ℕ} (hga_ne : sternGeom ℂ z a ≠ 0)
    (hgb_ne : sternGeom ℂ z b ≠ 0) :
    sternRatio z a b = (z - 1) / sternGeom ℂ z b + (sternGeom ℂ z a * sternGeom ℂ z b)⁻¹ := by
  rw [sternRatio_apply]
  have hpow : z ^ a = (z - 1) * sternGeom ℂ z a + 1 := by
    linear_combination -(mul_sub_one_sternGeom z a)
  rw [hpow, add_div, one_div]
  congr 1
  field_simp [hga_ne, hgb_ne]

/-- For $b = 2$ and $a \ge 5$, the Möbius map $\eta(z) = (z - 1) / (z + 1)$ sends $\mathcal{B}$
into $\overline{B}_{1/4}[1/4]$, and $|((z)_a (z + 1))^{-1}| \le 1/10$, placing $z_{a,2}$ in
$\overline{B}_{7/20}[1/4] \subseteq E_{\pi/12}$. -/
private lemma sternRatio_mem_case4 {z : ℂ} (hz : z ∈ upperHalfSet sternDisk)
    {a : ℕ} (ha5 : 5 ≤ a) :
    sternRatio z a 2 ∈ sternParabola := by
  have hzB : z ∈ sternDisk := (mem_upperHalfSet_iff.mp hz).1
  have hre1 : 1 ≤ z.re := one_le_re_of_mem_sternDisk hzB
  have hga_ne : sternGeom ℂ z a ≠ 0 := sternGeom_ne_zero_of_one_le_re hre1 (by omega)
  have hgb_ne : sternGeom ℂ z 2 ≠ 0 := sternGeom_ne_zero_of_one_le_re hre1 (by decide)
  have hz1_pos : (2 : ℝ) ≤ ‖z + 1‖ := by
    have habs := Complex.abs_re_le_norm (z + 1)
    rw [Complex.add_re, Complex.one_re] at habs
    linarith [le_abs_self (z.re + 1)]
  have hz1_ne : z + 1 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hz1_pos; linarith
  have hmob : ‖(z - 1) / (z + 1) - 1 / 4‖ ≤ 1 / 4 := by
    have hdiff : (z - 1) / (z + 1) - 1 / 4 = (3 * z - 5) / (4 * (z + 1)) := by
      field_simp [hz1_ne]; ring
    rw [hdiff, norm_div, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num,
      div_le_iff₀ (by positivity : 0 < 4 * ‖z + 1‖)]
    have hdisk := sq_sub_two_add_im_sq_le_one_of_mem_sternDisk hzB
    have hsq : ‖3 * z - 5‖ ^ 2 ≤ ‖z + 1‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
        sub_zero, Complex.add_re, Complex.one_re, Complex.sub_im, Complex.mul_im,
        Complex.add_im, Complex.one_im, add_zero]
      linarith [sq z.re, sq z.im]
    have hle : ‖3 * z - 5‖ ≤ ‖z + 1‖ := by nlinarith [norm_nonneg (3 * z - 5), norm_nonneg (z + 1)]
    linarith
  have hga_ge : (5 : ℝ) ≤ ‖sternGeom ℂ z a‖ := five_le_norm_sternGeom_of_five_le hzB ha5
  have hrem : ‖(sternGeom ℂ z a * sternGeom ℂ z 2)⁻¹‖ ≤ 1 / 10 := by
    rw [sternGeom_two_eq, add_comm (1 : ℂ) z, norm_inv, norm_mul, one_div]
    have h10 : (10 : ℝ) ≤ ‖sternGeom ℂ z a‖ * ‖z + 1‖ := by nlinarith
    exact inv_anti₀ (by norm_num) h10
  refine closedBall_quarter_subset_sternParabola ?_
  rw [Metric.mem_closedBall, dist_eq_norm, sternRatio_decomp hga_ne hgb_ne]
  have hg2 : (z - 1) / sternGeom ℂ z 2 = (z - 1) / (z + 1) := by
    rw [sternGeom_two_eq, add_comm]
  rw [hg2, show (z - 1) / (z + 1) + (sternGeom ℂ z a * sternGeom ℂ z 2)⁻¹ - 1 / 4 =
    ((z - 1) / (z + 1) - 1 / 4) + (sternGeom ℂ z a * sternGeom ℂ z 2)⁻¹ by ring]
  linarith [norm_add_le ((z - 1) / (z + 1) - 1 / 4) (sternGeom ℂ z a * sternGeom ℂ z 2)⁻¹]

/-- For $b \in \{3, 4\}$ and $a \ge 5$, $\mathrm{Re}((z)_b / (z - 1)) \ge 9/2$ for $z \neq 1$,
so $(z - 1) / (z)_b \in \overline{B}_{1/9}[1/9]$ and
$z_{a,b} \in \overline{B}_{19/60}[1/4] \subseteq \overline{B}_{7/20}[1/4] \subseteq E_{\pi/12}$. -/
private lemma sternRatio_mem_case5 {z : ℂ} (hz : z ∈ upperHalfSet sternDisk)
    {a b : ℕ} (ha5 : 5 ≤ a) (hb34 : b = 3 ∨ b = 4) :
    sternRatio z a b ∈ sternParabola := by
  have hzB : z ∈ sternDisk := (mem_upperHalfSet_iff.mp hz).1
  have hre1 : 1 ≤ z.re := one_le_re_of_mem_sternDisk hzB
  have hb1 : 1 ≤ b := by rcases hb34 with rfl | rfl <;> decide
  have hga_ne : sternGeom ℂ z a ≠ 0 := sternGeom_ne_zero_of_one_le_re hre1 (by omega)
  have hgb_ne : sternGeom ℂ z b ≠ 0 := sternGeom_ne_zero_of_one_le_re hre1 hb1
  have hga_ge : (5 : ℝ) ≤ ‖sternGeom ℂ z a‖ := five_le_norm_sternGeom_of_five_le hzB ha5
  have hgb_ge : (3 : ℝ) ≤ ‖sternGeom ℂ z b‖ := by
    have hmin := min_le_norm_sternGeom_of_mem_sternDisk hb1 hzB
    rcases hb34 with rfl | rfl <;> norm_num at hmin <;> linarith
  have hrem : ‖(sternGeom ℂ z a * sternGeom ℂ z b)⁻¹‖ ≤ 1 / 15 := by
    rw [norm_inv, norm_mul, one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith : (15 : ℝ) ≤ ‖sternGeom ℂ z a‖ * ‖sternGeom ℂ z b‖)
  set q : ℂ := (z - 1) / sternGeom ℂ z b
  have hq_ball : ‖q - 1 / 9‖ ≤ 1 / 9 := by
    by_cases hz1 : z = 1
    · subst hz1
      simp only [q, sub_self, zero_div, zero_sub, norm_neg, norm_div, norm_one,
        Complex.norm_ofNat, le_rfl]
    · have hz1_sub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
      have hinv_re : 1 / 2 ≤ ((z - 1)⁻¹).re := half_le_re_inv_sub_one_of_mem_sternDisk hzB hz1
      set w : ℂ := sternGeom ℂ z b / (z - 1)
      have hw_re : 9 / 2 ≤ w.re := by
        rcases hb34 with rfl | rfl
        · have hw_eq : w = z + 2 + 3 * (z - 1)⁻¹ := by
            dsimp [w]; rw [sternGeom_three_eq]; field_simp [hz1_sub]; ring
          rw [hw_eq]
          simp only [Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.im_ofNat,
             zero_mul, sub_zero]
          linarith
        · have hz2_re : 0 ≤ (z ^ 2).re := re_pow_nonneg_of_le_three hz (by decide)
          have hw_eq : w = z ^ 2 + 2 * z + 3 + 4 * (z - 1)⁻¹ := by
            dsimp [w]; rw [sternGeom_four_eq]; field_simp [hz1_sub]; ring
          rw [hw_eq]
          simp only [Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.im_ofNat,
            zero_mul, sub_zero]
          linarith
      have hq_inv : q⁻¹ = w := by simp only [q, w, inv_div]
      have hq0 : q ≠ 0 := div_ne_zero hz1_sub hgb_ne
      have hnsq_pos : 0 < Complex.normSq q := Complex.normSq_pos.mpr hq0
      have hre_q : 9 / 2 ≤ (q⁻¹).re := by rwa [hq_inv]
      rw [Complex.inv_re, le_div_iff₀ hnsq_pos, Complex.normSq_apply] at hre_q
      have hsq : ‖q - ((1 / 9 : ℝ) : ℂ)‖ ^ 2 ≤ (1 / 9) ^ 2 := by
        rw [norm_sub_ofReal_sq_eq]; linarith [sq q.re, sq q.im]
      push_cast at hsq
      nlinarith [norm_nonneg (q - 1 / 9)]
  have hcenter : ‖(1 / 9 : ℂ) - 1 / 4‖ = 5 / 36 := by
    rw [show (1 / 9 : ℂ) - 1 / 4 = ↑(-(5 / 36 : ℝ)) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
    norm_num
  refine closedBall_quarter_subset_sternParabola ?_
  rw [Metric.mem_closedBall, dist_eq_norm, sternRatio_decomp hga_ne hgb_ne]
  have hsplit : q + (sternGeom ℂ z a * sternGeom ℂ z b)⁻¹ - 1 / 4 =
      (q - 1 / 9) + ((1 / 9 : ℂ) - 1 / 4) + (sternGeom ℂ z a * sternGeom ℂ z b)⁻¹ := by ring
  change ‖q + (sternGeom ℂ z a * sternGeom ℂ z b)⁻¹ - 1 / 4‖ ≤ 7 / 20
  rw [hsplit]
  have htri1 := norm_add_le ((q - 1 / 9) + ((1 / 9 : ℂ) - 1 / 4))
    (sternGeom ℂ z a * sternGeom ℂ z b)⁻¹
  have htri2 := norm_add_le (q - 1 / 9) ((1 / 9 : ℂ) - 1 / 4)
  linarith

private lemma norm_sternRatio_le_norm_div_sternGeom {z : ℂ} (hzB : z ∈ sternDisk)
    {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    ‖sternRatio z a b‖ ≤ ‖z‖ / ‖sternGeom ℂ z b‖ := by
  have hre1 : 1 ≤ z.re := one_le_re_of_mem_sternDisk hzB
  have hga_pos : 0 < ‖sternGeom ℂ z a‖ :=
    norm_pos_iff.mpr (sternGeom_ne_zero_of_one_le_re hre1 ha)
  have hmit : ‖z‖ ^ (a - 1) ≤ ‖sternGeom ℂ z a‖ := norm_pow_pred_le_norm_sternGeom hre1 ha
  have hpow : ‖z ^ a‖ = ‖z‖ ^ (a - 1) * ‖z‖ := by
    rw [norm_pow, ← pow_succ, Nat.sub_add_cancel ha]
  rw [sternRatio_apply, norm_div, norm_mul, hpow,
    show (‖z‖ ^ (a - 1) * ‖z‖) / (‖sternGeom ℂ z a‖ * ‖sternGeom ℂ z b‖) =
      (‖z‖ ^ (a - 1) / ‖sternGeom ℂ z a‖) * (‖z‖ / ‖sternGeom ℂ z b‖) by ring]
  have hle1 : ‖z‖ ^ (a - 1) / ‖sternGeom ℂ z a‖ ≤ 1 := (div_le_one hga_pos).mpr hmit
  exact mul_le_of_le_one_left (div_nonneg (norm_nonneg z) (norm_nonneg _)) hle1

/-- For $b \in \{5, 6\}$ and $a \ge 1$, Mitrinović's bound and $|(z)_b| \ge b |z|$ yield
$|z_{a,b}| \le |z / (z)_b| \le 1 / 5 < 23 / 100$, so $z_{a,b} \in \mathcal{E}_a \subseteq
E_{\pi/12}$. -/
private lemma sternRatio_mem_case6 {z : ℂ} (hzB : z ∈ sternDisk)
    {a b : ℕ} (ha : 1 ≤ a) (hb56 : b = 5 ∨ b = 6) :
    sternRatio z a b ∈ sternParabola := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr (ne_zero_of_mem_sternDisk hzB)
  have hdiv_le : ‖z‖ / ‖sternGeom ℂ z b‖ ≤ 1 / 5 := by
    rcases hb56 with rfl | rfl
    · have h5 := five_mul_norm_le_norm_sternGeom_five hzB
      have hpos : 0 < ‖sternGeom ℂ z 5‖ := by linarith
      rw [div_le_iff₀ hpos]; linarith
    · have h6 := six_mul_norm_le_norm_sternGeom_six hzB
      have hpos : 0 < ‖sternGeom ℂ z 6‖ := by linarith
      rw [div_le_iff₀ hpos]; linarith
  have hlt : ‖sternRatio z a b‖ < 23 / 100 := by
    linarith [norm_sternRatio_le_norm_div_sternGeom hzB ha b]
  exact parabolaSetA_subset_sternParabola (mem_parabolaSetA_iff.mpr hlt)

/-- For $b \ge 7$ and $a \ge 1$, $|(z)_b / z| = |z^{-1} + (z)_{b-1}| \ge 11/2 - 1 = 9/2$, so
$|z_{a,b}| \le |z / (z)_b| \le 2 / 9 < 23 / 100$ and $z_{a,b} \in \mathcal{E}_a \subseteq
E_{\pi/12}$. -/
private lemma sternRatio_mem_case7 {z : ℂ} (hzB : z ∈ sternDisk)
    {a b : ℕ} (ha : 1 ≤ a) (hb7 : 7 ≤ b) :
    sternRatio z a b ∈ sternParabola := by
  have hz0 : z ≠ 0 := ne_zero_of_mem_sternDisk hzB
  have hz1 : 1 ≤ ‖z‖ := one_le_norm_of_mem_sternDisk hzB
  have hb_pred : 6 ≤ b - 1 := by omega
  have hmin := min_le_norm_sternGeom_of_mem_sternDisk (by omega : 1 ≤ b - 1) hzB
  have h11 : 11 / 2 ≤ ‖sternGeom ℂ z (b - 1)‖ := by
    have hb_real : (6 : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hb_pred
    have hle : (11 / 2 : ℝ) ≤ min ((b - 1 : ℕ) : ℝ) (11 / 2) := le_min (by linarith) le_rfl
    exact hle.trans hmin
  have hstep : sternGeom ℂ z b / z = sternGeom ℂ z (b - 1) + z⁻¹ := by
    conv_lhs => rw [show b = (b - 1) + 1 by omega, sternGeom_succ']
    field_simp [hz0]; ring
  have hinv_le : ‖z⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hz1
  have htri : ‖sternGeom ℂ z (b - 1)‖ ≤ ‖sternGeom ℂ z (b - 1) + z⁻¹‖ + ‖z⁻¹‖ := by
    simpa using norm_sub_le (sternGeom ℂ z (b - 1) + z⁻¹) z⁻¹
  have hquot_ge : 9 / 2 ≤ ‖sternGeom ℂ z b / z‖ := by
    rw [hstep]; linarith
  rw [norm_div] at hquot_ge
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hgb_ge : 9 / 2 * ‖z‖ ≤ ‖sternGeom ℂ z b‖ := (le_div_iff₀ hz_pos).mp hquot_ge
  have hgb_pos : 0 < ‖sternGeom ℂ z b‖ := by nlinarith
  have hdiv_le : ‖z‖ / ‖sternGeom ℂ z b‖ ≤ 2 / 9 := by
    rw [div_le_iff₀ hgb_pos]; linarith
  have hlt : ‖sternRatio z a b‖ < 23 / 100 := by
    linarith [norm_sternRatio_le_norm_div_sternGeom hzB ha b]
  exact parabolaSetA_subset_sternParabola (mem_parabolaSetA_iff.mpr hlt)

/-- For every $z \in \mathcal{B}^+$ and all positive integers $a, b \ge 1$, the Stern
continued-fraction ratio $z_{a,b} = z^a / ((z)_a (z)_b)$ lies in $E = E_{\pi/12}$. -/
theorem sternRatio_mem_sternParabola_of_mem_upperHalfSet_sternDisk {z : ℂ}
    (hz : z ∈ upperHalfSet sternDisk) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    sternRatio z a b ∈ sternParabola := by
  have hzB : z ∈ sternDisk := (mem_upperHalfSet_iff.mp hz).1
  rcases (by omega : b = 1 ∨ b = 2 ∨ (b = 3 ∨ b = 4) ∨ (b = 5 ∨ b = 6) ∨ 7 ≤ b) with
      rfl | rfl | hb34 | hb56 | hb7
  · rcases le_or_gt a 4 with ha4 | ha5
    · exact sternRatio_mem_case1 hz ha ha4
    · exact sternRatio_mem_case3 hz ha5
  · rcases le_or_gt a 4 with ha4 | ha5
    · exact sternRatio_mem_case2 hz ha ha4 (by decide) (by decide)
    · exact sternRatio_mem_case4 hz ha5
  · rcases le_or_gt a 4 with ha4 | ha5
    · exact sternRatio_mem_case2 hz ha ha4 (by rcases hb34 with rfl | rfl <;> decide)
        (by rcases hb34 with rfl | rfl <;> decide)
    · exact sternRatio_mem_case5 hz ha5 hb34
  · exact sternRatio_mem_case6 hzB ha hb56
  · exact sternRatio_mem_case7 hzB ha hb7

/-- For every $z \in \mathcal{B}^+$, the entire Stern ratio set $\mathcal{A}_z =
\{z_{a,b} : a, b \ge 1\}$ is contained in $E = E_{\pi/12}$. -/
theorem sternRatioSet_subset_sternParabola_of_mem_upperHalfSet_sternDisk {z : ℂ}
    (hz : z ∈ upperHalfSet sternDisk) :
    sternRatioSet z ⊆ sternParabola := by
  rintro w hw
  rcases mem_sternRatioSet_iff.mp hw with ⟨a, ha, b, hb, rfl⟩
  exact sternRatio_mem_sternParabola_of_mem_upperHalfSet_sternDisk hz ha hb

/-- Boundary witness $z = (2 - \cos(\pi / 7)) + i\sin(\pi / 7) \in \partial \mathcal{B}^+$
satisfying $\mathcal{A}_z \subseteq E_{\pi/12}$. -/
theorem sternRatioSet_sternBoundaryArc_seven_pi_subset_sternParabola :
    sternBoundaryArc 7 Real.pi ∈ Metric.sphere (2 : ℂ) 1 ∧
      sternBoundaryArc 7 Real.pi ∈ upperHalfSet sternDisk ∧
      sternRatioSet (sternBoundaryArc 7 Real.pi) ⊆ sternParabola := by
  have hmem : sternBoundaryArc 7 Real.pi ∈ upperHalfSet sternDisk := by
    refine mem_upperHalfSet_iff.mpr ⟨sternBoundaryArc_mem_sternDisk 7 Real.pi, ?_⟩
    rw [sternBoundaryArc_im]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  exact ⟨sternBoundaryArc_mem_sphere 7 Real.pi, hmem,
    sternRatioSet_subset_sternParabola_of_mem_upperHalfSet_sternDisk hmem⟩

end SevenCases

/-! ### 2. Root-freeness of the closed disk $\mathcal{B} = \{|z - 2| \le 1\}$ -/

section DiskRootFreeness

private lemma eval_sternPoly_ne_zero_of_mem_upperHalfSet_sternDisk {n : ℕ} (hn : n ≠ 0)
    {z : ℂ} (hz : z ∈ upperHalfSet sternDisk) :
    eval z (sternPoly ℂ n) ≠ 0 := by
  have hzB : z ∈ sternDisk := (mem_upperHalfSet_iff.mp hz).1
  exact eval_sternPoly_ne_zero_of_sternRatio_mem_sternParabola
    (ne_zero_of_mem_sternDisk hzB)
    (fun a ha ↦ sternGeom_ne_zero_of_one_le_re (one_le_re_of_mem_sternDisk hzB) ha)
    (fun a ha b hb ↦ sternRatio_mem_sternParabola_of_mem_upperHalfSet_sternDisk hz ha hb)
    hn

/-- Every Stern polynomial $S_n(\lambda)$ ($n \neq 0$) is nonzero throughout the closed disk
$\mathcal{B} = \{z \in \mathbb{C} : |z - 2| \le 1\}$. -/
theorem eval_sternPoly_ne_zero_of_mem_sternDisk {n : ℕ} (hn : n ≠ 0) {z : ℂ}
    (hz : z ∈ sternDisk) : eval z (sternPoly ℂ n) ≠ 0 := by
  rcases le_or_gt 0 z.im with him | him
  · exact eval_sternPoly_ne_zero_of_mem_upperHalfSet_sternDisk hn
      (mem_upperHalfSet_iff.mpr ⟨hz, him⟩)
  · have hconj : starRingEnd ℂ z ∈ upperHalfSet sternDisk :=
      mem_upperHalfSet_iff.mpr ⟨star_mem_sternDisk_iff.mpr hz, by simp [him.le]⟩
    have hne := eval_sternPoly_ne_zero_of_mem_upperHalfSet_sternDisk hn hconj
    rw [eval_star_sternPoly] at hne
    exact fun h0 ↦ hne (by rw [h0, map_zero])

/-- All polynomial roots of $S_n(\lambda)$ ($n \in \mathbb{N}$) in $\mathbb{C}$ lie strictly
outside the closed disk $\mathcal{B} = \{z \in \mathbb{C} : |z - 2| \le 1\}$. -/
theorem notMem_roots_sternPoly_of_mem_sternDisk (n : ℕ) {z : ℂ} (hz : z ∈ sternDisk) :
    z ∉ (sternPoly ℂ n).roots := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [Polynomial.mem_roots (sternPoly_ne_zero hn), Polynomial.IsRoot.def]
    exact eval_sternPoly_ne_zero_of_mem_sternDisk hn hz

/-- No point of the closed disk $\mathcal{B} = \{z \in \mathbb{C} : |z - 2| \le 1\}$ belongs to
the odd Stern root set $\mathcal{S}$. -/
theorem notMem_oddRootSet_of_mem_sternDisk {z : ℂ} (hz : z ∈ sternDisk) : z ∉ oddRootSet := by
  rintro hodd
  rcases mem_oddRootSet_iff.mp hodd with ⟨n, hn, heval⟩
  exact eval_sternPoly_ne_zero_of_mem_sternDisk hn.pos.ne' hz heval

/-- The odd Stern root set $\mathcal{S}$ and the closed disk $\mathcal{B} = \overline{B}_1[2]$
are disjoint. -/
theorem disjoint_oddRootSet_sternDisk : Disjoint oddRootSet sternDisk :=
  Set.disjoint_left.mpr fun _ hodd hz ↦ notMem_oddRootSet_of_mem_sternDisk hz hodd

end DiskRootFreeness

/-! ### 3. Irreducibility of $S_p(\lambda)$ in $\mathbb{Z}[\lambda]$ and $\mathbb{Q}[\lambda]$ -/

section PrimeIrreducibility

private lemma one_lt_multiset_prod {m : Multiset ℝ} (hne : m ≠ 0) (hgt : ∀ x ∈ m, 1 < x) :
    1 < m.prod := by
  induction m using Multiset.induction_on with
  | empty => exact absurd rfl hne
  | cons a s ih =>
    have ha : 1 < a := hgt a (Multiset.mem_cons_self a s)
    rw [Multiset.prod_cons]
    rcases eq_or_ne s 0 with rfl | hs
    · simpa using ha
    · have hs_gt : 1 < s.prod := ih hs fun x hx ↦ hgt x (Multiset.mem_cons_of_mem hx)
      nlinarith

private lemma norm_multiset_prod_complex (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map (‖·‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, ih]

private lemma eval_map_intCast_two (P : ℤ[X]) :
    eval (2 : ℂ) (P.map (Int.castRingHom ℂ)) = ((eval 2 P : ℤ) : ℂ) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => simp [ihp, ihq]
  | monomial k c => simp

/-- For every $n \neq 0$, every integer polynomial divisor $P \mid S_n(\lambda)$ in
$\mathbb{Z}[\lambda]$ of positive degree satisfies $|P(2)| > 1$. -/
theorem one_lt_abs_eval_two_of_dvd_sternPoly_int {n : ℕ} (hn : n ≠ 0) {P : ℤ[X]}
    (hdvd : P ∣ sternPoly ℤ n) (hdeg : 1 ≤ P.natDegree) :
    (1 : ℤ) < |eval 2 P| := by
  have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  set PC : ℂ[X] := P.map (Int.castRingHom ℂ)
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hPC_deg : PC.natDegree = P.natDegree := Polynomial.natDegree_map_eq_of_injective hinj P
  have hPC_ne : PC ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hP0
  have hPC_dvd : PC ∣ sternPoly ℂ n := by
    rcases hdvd with ⟨Q, hQ⟩
    refine ⟨Q.map (Int.castRingHom ℂ), ?_⟩
    rw [← Polynomial.map_mul, ← hQ, map_sternPoly]
  have hsplits : PC.Splits := IsAlgClosed.splits PC
  have hcard : 1 ≤ PC.roots.card := by
    rw [← hsplits.natDegree_eq_card_roots, hPC_deg]
    exact hdeg
  have hroots_ne : PC.roots ≠ 0 := by
    intro h0; rw [h0, Multiset.card_zero] at hcard; omega
  have hfactors_gt : ∀ x ∈ PC.roots.map (fun μ : ℂ ↦ ‖(2 : ℂ) - μ‖), 1 < x := by
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨μ, hμ, rfl⟩
    have hroot_PC : eval μ PC = 0 := (Polynomial.mem_roots hPC_ne).mp hμ
    rcases hPC_dvd with ⟨QC, hQC⟩
    have hroot_S : eval μ (sternPoly ℂ n) = 0 := by
      rw [hQC, eval_mul, hroot_PC, zero_mul]
    have hnotDisk : μ ∉ sternDisk :=
      fun hdisk ↦ eval_sternPoly_ne_zero_of_mem_sternDisk hn hdisk hroot_S
    rw [mem_sternDisk_iff, not_le, norm_sub_rev] at hnotDisk
    exact hnotDisk
  have hprod_gt : 1 < (PC.roots.map (fun μ : ℂ ↦ ‖(2 : ℂ) - μ‖)).prod :=
    one_lt_multiset_prod (by simpa using hroots_ne) hfactors_gt
  have hlead_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hlead_ge1 : (1 : ℝ) ≤ ‖PC.leadingCoeff‖ := by
    rw [Polynomial.leadingCoeff_map_of_injective hinj, Int.coe_castRingHom, Complex.norm_intCast]
    have habs : (1 : ℤ) ≤ |P.leadingCoeff| := Int.one_le_abs hlead_ne
    exact_mod_cast habs
  have heval_map : eval (2 : ℂ) PC = ((eval 2 P : ℤ) : ℂ) := eval_map_intCast_two P
  have heval_prod := hsplits.eval_eq_prod_roots (2 : ℂ)
  have hnorm_prod : ‖(PC.roots.map ((2 : ℂ) - ·)).prod‖ =
      (PC.roots.map (fun μ : ℂ ↦ ‖(2 : ℂ) - μ‖)).prod := by
    rw [norm_multiset_prod_complex, Multiset.map_map]
    rfl
  have hnorm_eval : 1 < ‖((eval 2 P : ℤ) : ℂ)‖ := by
    rw [← heval_map, heval_prod, norm_mul, hnorm_prod]
    nlinarith
  rw [Complex.norm_intCast] at hnorm_eval
  exact_mod_cast hnorm_eval

/-- For every odd $n$ or $n = 2$, the integer Stern polynomial
$S_n(\lambda) \in \mathbb{Z}[\lambda]$ is primitive. -/
theorem isPrimitive_sternPoly_int {n : ℕ} (hn : Odd n ∨ n = 2) :
    (sternPoly ℤ n).IsPrimitive := by
  rcases hn with hodd | rfl
  · rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    rintro r ⟨Q, hQ⟩
    have hc0 := congrArg (fun p ↦ p.coeff 0) hQ
    rw [coeff_zero_sternPoly_of_odd hodd, Polynomial.coeff_C_mul] at hc0
    exact IsUnit.of_mul_eq_one (Q.coeff 0) hc0.symm
  · rw [sternPoly_two]
    exact Polynomial.monic_X.isPrimitive

/-- For every prime number $p$, the Stern polynomial $S_p(\lambda)$ is irreducible in
$\mathbb{Z}[\lambda]$. -/
theorem irreducible_sternPoly_int {p : ℕ} (hp : Nat.Prime p) :
    Irreducible (sternPoly ℤ p) := by
  rcases Nat.even_or_odd p with heven | hodd
  · rw [(hp.even_iff).mp heven, sternPoly_two]
    exact Polynomial.irreducible_X
  · refine Irreducible.mk ?_ ?_
    · intro hu
      have hu2 : IsUnit (eval 2 (sternPoly ℤ p)) := hu.map (Polynomial.evalRingHom 2)
      rw [eval_two_sternPoly, Int.isUnit_iff_abs_eq, abs_of_nonneg (Nat.cast_nonneg p)] at hu2
      have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
      linarith
    · intro P Q hPQ
      by_cases hPdeg : P.natDegree = 0
      · left
        rw [Polynomial.eq_C_of_natDegree_eq_zero hPdeg]
        have hc0 := congrArg (fun f ↦ f.coeff 0) hPQ
        rw [coeff_zero_sternPoly_of_odd hodd, Polynomial.mul_coeff_zero] at hc0
        exact Polynomial.isUnit_C.mpr (IsUnit.of_mul_eq_one (Q.coeff 0) hc0.symm)
      · by_cases hQdeg : Q.natDegree = 0
        · right
          rw [Polynomial.eq_C_of_natDegree_eq_zero hQdeg]
          have hc0 := congrArg (fun f ↦ f.coeff 0) hPQ
          rw [coeff_zero_sternPoly_of_odd hodd, Polynomial.mul_coeff_zero, mul_comm] at hc0
          exact Polynomial.isUnit_C.mpr (IsUnit.of_mul_eq_one (P.coeff 0) hc0.symm)
        · exfalso
          have hP_gt : (1 : ℤ) < |eval 2 P| :=
            one_lt_abs_eval_two_of_dvd_sternPoly_int hp.ne_zero ⟨Q, hPQ⟩ (by omega)
          have hQ_gt : (1 : ℤ) < |eval 2 Q| :=
            one_lt_abs_eval_two_of_dvd_sternPoly_int hp.ne_zero ⟨P, hPQ.trans (mul_comm P Q)⟩
              (by omega)
          have hP_nat : 2 ≤ (eval 2 P).natAbs := by
            have : (2 : ℤ) ≤ ((eval 2 P).natAbs : ℤ) := by
              rw [Int.natCast_natAbs]; omega
            exact_mod_cast this
          have hQ_nat : 2 ≤ (eval 2 Q).natAbs := by
            have : (2 : ℤ) ≤ ((eval 2 Q).natAbs : ℤ) := by
              rw [Int.natCast_natAbs]; omega
            exact_mod_cast this
          have heval2 := congrArg (eval 2) hPQ
          rw [eval_two_sternPoly, eval_mul] at heval2
          have hnat := congrArg Int.natAbs heval2
          rw [Int.natAbs_natCast, Int.natAbs_mul] at hnat
          rcases hp.eq_one_or_self_of_dvd (eval 2 P).natAbs ⟨(eval 2 Q).natAbs, hnat⟩ with
              h1 | hp_eq
          · omega
          · rw [hp_eq] at hnat
            have hlt : p * 1 < p * (eval 2 Q).natAbs :=
              Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
            omega

/-- For every prime number $p$, the Stern polynomial $S_p(\lambda)$ is irreducible in
$\mathbb{Q}[\lambda]$. -/
theorem irreducible_sternPoly_rat {p : ℕ} (hp : Nat.Prime p) :
    Irreducible (sternPoly ℚ p) := by
  have hprim : (sternPoly ℤ p).IsPrimitive := by
    rcases Nat.even_or_odd p with heven | hodd
    · exact isPrimitive_sternPoly_int (Or.inr ((hp.even_iff).mp heven))
    · exact isPrimitive_sternPoly_int (Or.inl hodd)
  rw [← map_sternPoly (Int.castRingHom ℚ) p]
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp
    (irreducible_sternPoly_int hp)

end PrimeIrreducibility

end Papers.arxiv_2511_03847
