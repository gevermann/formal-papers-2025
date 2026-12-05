module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuli Chen, Maarten V. de Hoop, Youjun
   Deng, Ching-Lung Lin, Gen Nakamura, "Clustered Eigenvalue Problem for Glassy State Relaxation
   and Its Inverse Problem", arXiv:2509.16714, https://arxiv.org/abs/2509.16714v1, DOI:
   https://doi.org/10.1137/25m1767315. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16714.ExplicitSeparation

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Explicit Derivative and Off-Root Lower Bounds for the Limit Polynomial

Explicit outer interval radius $R = 2 r_N + N B / D + 1$, root-isolation radius
$\delta = \frac{r^{N-2}}{2 N R^{N-2}} \mu$, derivative lower-bound constant
$\epsilon = D \mu r^{N-2} / 4$, off-root value lower-bound constant
$m = D \mu \delta r^{N-2} / 2$, and uniform lower bounds $|P_N'(\lambda)| \ge 2 \epsilon$ on
$\bigcup_j [a_j - \delta, a_j + \delta]$ and $|P_N(\lambda)| \ge 2 m$ outside
$\bigcup_j (a_j - \delta, a_j + \delta)$ (`arXiv:2509.16714v1`,
`Loreti_problem_submitted_version.tex`).

## Main declarations

* `ebmOuterBound`: outer interval radius $R = 2 r_N + N B / D + 1$.
* `ebmRootRadius`: root-isolation radius $\delta = \frac{r^{N-2}}{2 N R^{N-2}} \mu$.
* `ebmDerivLowerConst`: derivative lower-bound constant $\epsilon = D \mu r^{N-2} / 4$.
* `ebmValLowerConst`: off-root value lower-bound constant $m = D \mu \delta r^{N-2} / 2$.
* `ebmRootRadius_lt_half_root_gap`, `ebm_explicit_limit_bounds`: strict disjointness condition
  $\delta < \frac{1}{2} (a_i - a_j)$ and uniform lower bounds on $|P_N'|$ and $|P_N|$.

## Source correspondence

* Explicit $\delta, \epsilon, m$ and uniform bounds on $P_N$ and $P_N'$ (`\label{lem6.3}`,
  `\eqref{choice_delta}`, `\eqref{n5.2}`, `\eqref{n5.3}`, `\eqref{n6.1}`, `\eqref{n6.2}`,
  `\eqref{n6.7}`, `\eqref{n6.8}`): `ebmOuterBound`, `ebmRootRadius`, `ebmDerivLowerConst`,
  `ebmValLowerConst`, `ebmRootRadius_lt_half_root_gap`, `ebm_explicit_limit_bounds`.

## Formalization Notes

None. (As in `ExplicitSeparation`, `2 ≤ N` makes the index range of $r = \min_{1 \le i \le N - 1}
|r_{i+1} - r_i|$ and exponent $N - 2$ explicit.)
-/

public section

namespace Papers.arxiv_2509_16714

section
open Polynomial

private lemma sub_le_abs_sub (u v : ℝ) : v - u ≤ |u - v| := by
  linarith [neg_le_abs (u - v)]

/-- Outer interval bound $R = 2 r_N + N B / D + 1$. -/
noncomputable def ebmOuterBound (D : ℝ) {N : ℕ} (hN : 1 ≤ N) (r b : Fin N → ℝ) : ℝ :=
  2 * r ⟨N - 1, by omega⟩ + (N : ℝ) * ebmMaxCoupling hN b / D + 1

theorem ebmOuterBound_def (D : ℝ) {N : ℕ} (hN : 1 ≤ N) (r b : Fin N → ℝ) :
    ebmOuterBound D hN r b =
      2 * r ⟨N - 1, by omega⟩ + (N : ℝ) * ebmMaxCoupling hN b / D + 1 := by rfl

/-- Under $D > 0$, $r_i > 0$, and $b_i > 0$, `ebmOuterBound D hN r b > 1`. -/
theorem one_lt_ebmOuterBound {D : ℝ} {N : ℕ} (hN : 1 ≤ N) {r b : Fin N → ℝ} (hD : 0 < D)
    (hr_pos : ∀ i, 0 < r i) (hb : ∀ i, 0 < b i) :
    1 < ebmOuterBound D hN r b := by
  rw [ebmOuterBound_def]
  have hrN := hr_pos ⟨N - 1, by omega⟩
  have hB := ebmMaxCoupling_pos hN hb
  have hdiv : 0 < (N : ℝ) * ebmMaxCoupling hN b / D := div_pos (by positivity) hD
  linarith

/-- The minimum adjacent relaxation-rate gap is strictly smaller than `ebmOuterBound`. -/
theorem ebmMinRateGap_lt_ebmOuterBound {D : ℝ} {N : ℕ} (hN₂ : 2 ≤ N) {r b : Fin N → ℝ}
    (hD : 0 < D) (hr : StrictMono r) (hr_pos : ∀ i, 0 < r i) (hb : ∀ i, 0 < b i) :
    ebmMinRateGap hN₂ r < ebmOuterBound D (by omega) r b := by
  have hgap_le := mul_ebmMinRateGap_le_sub hN₂ hr
    (show (⟨0, by omega⟩ : Fin N) ≤ ⟨N - 1, by omega⟩ from Fin.le_def.mpr (by dsimp; omega))
  have hd : (1 : ℝ) ≤ ((N - 1 - 0 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N - 1 - 0)
  have h1 : ebmMinRateGap hN₂ r ≤ r ⟨N - 1, by omega⟩ - r ⟨0, by omega⟩ := by
    simpa using (mul_le_mul_of_nonneg_right hd (ebmMinRateGap_pos hN₂ hr).le).trans hgap_le
  rw [ebmOuterBound_def]
  have hB := ebmMaxCoupling_pos (by omega) hb
  have hdiv : 0 < (N : ℝ) * ebmMaxCoupling (by omega) b / D := div_pos (by positivity) hD
  linarith [hr_pos ⟨0, by omega⟩, hr_pos ⟨N - 1, by omega⟩]

/-- Root-isolation radius $\delta = \frac{r^{N-2}}{2 N R^{N-2}} \mu$ for $N \ge 2$. -/
noncomputable def ebmRootRadius (D : ℝ) {N : ℕ} (hN₂ : 2 ≤ N) (r b : Fin N → ℝ) : ℝ :=
  (ebmMinRateGap hN₂ r) ^ (N - 2) /
    (2 * (N : ℝ) * (ebmOuterBound D (by omega) r b) ^ (N - 2)) *
    ebmSepRadius D hN₂ r b

theorem ebmRootRadius_def (D : ℝ) {N : ℕ} (hN₂ : 2 ≤ N) (r b : Fin N → ℝ) :
    ebmRootRadius D hN₂ r b =
      (ebmMinRateGap hN₂ r) ^ (N - 2) /
        (2 * (N : ℝ) * (ebmOuterBound D (by omega) r b) ^ (N - 2)) *
        ebmSepRadius D hN₂ r b := by rfl

/-- Derivative lower-bound parameter $\epsilon = D \mu r^{N-2} / 4$ for $N \ge 2$. -/
noncomputable def ebmDerivLowerConst (D : ℝ) {N : ℕ} (hN₂ : 2 ≤ N) (r b : Fin N → ℝ) : ℝ :=
  D * ebmSepRadius D hN₂ r b * (ebmMinRateGap hN₂ r) ^ (N - 2) / 4

theorem ebmDerivLowerConst_def (D : ℝ) {N : ℕ} (hN₂ : 2 ≤ N) (r b : Fin N → ℝ) :
    ebmDerivLowerConst D hN₂ r b =
      D * ebmSepRadius D hN₂ r b * (ebmMinRateGap hN₂ r) ^ (N - 2) / 4 := by rfl

/-- Off-root value lower-bound parameter $m = D \mu \delta r^{N-2} / 2$ for $N \ge 2$. -/
noncomputable def ebmValLowerConst (D : ℝ) {N : ℕ} (hN₂ : 2 ≤ N) (r b : Fin N → ℝ) : ℝ :=
  D * ebmSepRadius D hN₂ r b * ebmRootRadius D hN₂ r b * (ebmMinRateGap hN₂ r) ^ (N - 2) / 2

theorem ebmValLowerConst_def (D : ℝ) {N : ℕ} (hN₂ : 2 ≤ N) (r b : Fin N → ℝ) :
    ebmValLowerConst D hN₂ r b =
      D * ebmSepRadius D hN₂ r b * ebmRootRadius D hN₂ r b * (ebmMinRateGap hN₂ r) ^ (N - 2) /
        2 := by rfl

/-- Under $D > 0$, `StrictMono r`, $r_i > 0$, and $b_i > 0$, `ebmRootRadius D hN₂ r b` is strictly
positive and satisfies $\delta \le \mu / (2 N) < \mu$. -/
theorem ebmRootRadius_pos_and_le_div {D : ℝ} {N : ℕ} (hN₂ : 2 ≤ N) {r b : Fin N → ℝ}
    (hD : 0 < D) (hr : StrictMono r) (hr_pos : ∀ i, 0 < r i) (hb : ∀ i, 0 < b i) :
    0 < ebmRootRadius D hN₂ r b ∧
      ebmRootRadius D hN₂ r b ≤ ebmSepRadius D hN₂ r b / (2 * (N : ℝ)) ∧
      ebmRootRadius D hN₂ r b < ebmSepRadius D hN₂ r b := by
  have hgap := ebmMinRateGap_pos hN₂ hr
  have hR := (one_lt_ebmOuterBound (by omega) hD hr_pos hb).trans' zero_lt_one
  have hμ := ebmSepRadius_pos hN₂ hD hr hr_pos hb
  have hpos : 0 < ebmRootRadius D hN₂ r b := by
    rw [ebmRootRadius_def]; positivity
  have hpow_le : (ebmMinRateGap hN₂ r) ^ (N - 2) ≤
      (ebmOuterBound D (by omega) r b) ^ (N - 2) :=
    pow_le_pow_left₀ hgap.le (ebmMinRateGap_lt_ebmOuterBound hN₂ hD hr hr_pos hb).le _
  have hle : ebmRootRadius D hN₂ r b ≤ ebmSepRadius D hN₂ r b / (2 * (N : ℝ)) := by
    rw [ebmRootRadius_def, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hpow_le
      (by positivity : 0 ≤ 2 * (N : ℝ) * ebmSepRadius D hN₂ r b)
    linarith
  have hN_ge : (4 : ℝ) ≤ 2 * (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN₂
    linarith
  have hlt : ebmSepRadius D hN₂ r b / (2 * (N : ℝ)) < ebmSepRadius D hN₂ r b :=
    div_lt_self hμ (by linarith)
  exact ⟨hpos, hle, hle.trans_lt hlt⟩

/-- Strict isolation condition $\delta < \frac{1}{2} (a_i - a_j)$ for all $i < j$. -/
theorem ebmRootRadius_lt_half_root_gap {D : ℝ} {N : ℕ} (hN₂ : 2 ≤ N) {r b : Fin N → ℝ}
    (hD : 0 < D) (hr : StrictMono r) (hr_pos : ∀ i, 0 < r i) (hb : ∀ i, 0 < b i)
    ⦃i j : Fin N⦄ (hij : i < j) :
    ebmRootRadius D hN₂ r b < (ebmLimitRoot D r b i - ebmLimitRoot D r b j) / 2 := by
  have hlt := (ebmRootRadius_pos_and_le_div hN₂ hD hr hr_pos hb).2.2
  have hsep := ebmLimitRoot_sub_gt_gap_add_two_mul_ebmSepRadius hN₂ hD hr hr_pos hb hij
  have hnonneg : 0 ≤ ((j.val - 1 - i.val : ℕ) : ℝ) * ebmMinRateGap hN₂ r :=
    mul_nonneg (Nat.cast_nonneg _) (ebmMinRateGap_pos hN₂ hr).le
  linarith

/-- Under $D > 0$, `StrictMono r`, $r_i > 0$, and $b_i > 0$, both `ebmDerivLowerConst` and
`ebmValLowerConst` are strictly positive. -/
theorem ebmDerivLowerConst_and_ebmValLowerConst_pos {D : ℝ} {N : ℕ} (hN₂ : 2 ≤ N)
    {r b : Fin N → ℝ} (hD : 0 < D) (hr : StrictMono r) (hr_pos : ∀ i, 0 < r i)
    (hb : ∀ i, 0 < b i) :
    0 < ebmDerivLowerConst D hN₂ r b ∧ 0 < ebmValLowerConst D hN₂ r b := by
  have hgap := ebmMinRateGap_pos hN₂ hr
  have hμ := ebmSepRadius_pos hN₂ hD hr hr_pos hb
  have hδ := (ebmRootRadius_pos_and_le_div hN₂ hD hr hr_pos hb).1
  rw [ebmDerivLowerConst_def, ebmValLowerConst_def]
  exact ⟨by positivity, by positivity⟩

private lemma mul_ge_of_gt_add {u v μ rGap : ℝ} (hμ : 0 < μ)
    (hu : μ < u) (hv : μ < v) (hsum : rGap + 2 * μ < u + v) :
    μ * rGap < u * v := by
  nlinarith [sq_nonneg (u - v)]

private lemma mul_ge_delta_of_gt_add {w z δ μ rGap : ℝ} (hδ : 0 < δ) (hδ_lt : δ < μ)
    (hμ_le : μ ≤ rGap / 4) (hw : δ ≤ w) (hw_le : w ≤ rGap / 2) (hsum : rGap + 2 * μ < w + z) :
    δ * rGap < w * z := by
  have h1 : 0 ≤ (w - δ) * (rGap + 2 * μ - δ - w) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

private lemma prod_erase_root_ge {N : ℕ} (hN₂ : 2 ≤ N) {a : Fin N → ℝ} {rGap μ δ : ℝ}
    (hrGap : 0 < rGap) (hμ : 0 < μ) (hδ_lt : δ < μ)
    (hsep : ∀ ⦃u v : Fin N⦄, u < v → ((v.val - 1 - u.val : ℕ) : ℝ) * rGap + 2 * μ < a u - a v)
    (i : Fin N) {x : ℝ} (hx : x ∈ Set.Icc (a i - δ) (a i + δ)) :
    μ * rGap ^ (N - 2) ≤ ∏ j ∈ Finset.univ.erase i, |x - a j| := by
  by_cases hi0 : i.val = 0
  · let p : Fin N := ⟨1, hN₂⟩
    have hpi : p ≠ i := by simp [p, Fin.ext_iff, hi0]
    have hp_mem : p ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hpi, Finset.mem_univ p⟩
    have hip : i < p := Fin.lt_def.mpr (by dsimp [p]; omega)
    have hp_ge : μ ≤ |x - a p| := by
      have hs := hsep hip; simp [hi0, p] at hs
      linarith [hx.1, le_abs_self (x - a p)]
    have hrest : ∀ j ∈ (Finset.univ.erase i).erase p, rGap ≤ |x - a j| := fun j hj ↦ by
      have hjp : j ≠ p := (Finset.mem_erase.mp hj).1
      have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hj2 : 2 ≤ j.val := by
        have h1 : j.val ≠ 0 := fun h ↦ hji (Fin.ext (h.trans hi0.symm))
        have h2 : j.val ≠ 1 := fun h ↦ hjp (Fin.ext h)
        omega
      have hij : i < j := Fin.lt_def.mpr (by omega)
      have hs := hsep hij
      have hd : (1 : ℝ) ≤ ((j.val - 1 - i.val : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ j.val - 1 - i.val)
      have hdiff := (mul_le_mul_of_nonneg_right hd hrGap.le).trans
        (by linarith : _ ≤ a i - a j - 2 * μ)
      linarith [hx.1, le_abs_self (x - a j)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun j ↦ |x - a j|) hp_mem]
    have hcard : ((Finset.univ.erase i).erase p).card = N - 2 := by
      rw [Finset.card_erase_of_mem hp_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_fin]
      omega
    have hprod_ge : rGap ^ (N - 2) ≤ ∏ j ∈ (Finset.univ.erase i).erase p, |x - a j| := by
      rw [← hcard, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ hrGap.le) hrest
    exact mul_le_mul hp_ge hprod_ge (pow_nonneg hrGap.le _) (abs_nonneg _)
  · by_cases hiN : i.val + 1 < N
    · have hN3 : 3 ≤ N := by omega
      let p : Fin N := ⟨i.val - 1, by omega⟩
      let q : Fin N := ⟨i.val + 1, hiN⟩
      have hpi : p ≠ i := by simp [p, Fin.ext_iff]; omega
      have hqi : q ≠ i := by simp [q, Fin.ext_iff]
      have hqp : q ≠ p := by simp [p, q, Fin.ext_iff]; omega
      have hp_mem : p ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hpi, Finset.mem_univ p⟩
      have hq_mem : q ∈ (Finset.univ.erase i).erase p :=
        Finset.mem_erase.mpr ⟨hqp, Finset.mem_erase.mpr ⟨hqi, Finset.mem_univ q⟩⟩
      have hpi_lt : p < i := Fin.lt_def.mpr (by dsimp [p]; omega)
      have hiq_lt : i < q := Fin.lt_def.mpr (by dsimp [q]; omega)
      have hpq_lt : p < q := hpi_lt.trans hiq_lt
      have hu : μ < a p - x := by
        have hs := hsep hpi_lt
        have hd : i.val - 1 - p.val = 0 := by dsimp [p]; omega
        rw [hd, Nat.cast_zero, zero_mul, zero_add] at hs
        linarith [hx.2]
      have hv : μ < x - a q := by
        have hs := hsep hiq_lt
        have hd : q.val - 1 - i.val = 0 := by dsimp [q]; omega
        rw [hd, Nat.cast_zero, zero_mul, zero_add] at hs
        linarith [hx.1]
      have hsum : rGap + 2 * μ < (a p - x) + (x - a q) := by
        have hs := hsep hpq_lt
        have hd : ((q.val - 1 - p.val : ℕ) : ℝ) = 1 := by
          exact_mod_cast (show q.val - 1 - p.val = 1 by dsimp [p, q]; omega)
        rw [hd, one_mul] at hs
        linarith
      have hpq_prod : μ * rGap ≤ |x - a p| * |x - a q| :=
        (mul_ge_of_gt_add hμ hu hv hsum).le.trans
          (mul_le_mul (sub_le_abs_sub x (a p)) (le_abs_self (x - a q))
            (by linarith) (abs_nonneg _))
      have hrest : ∀ j ∈ ((Finset.univ.erase i).erase p).erase q, rGap ≤ |x - a j| :=
        fun j hj ↦ by
          have hjq : j ≠ q := (Finset.mem_erase.mp hj).1
          have hjp : j ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          have hji : j ≠ i :=
            (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1
          rcases lt_or_gt_of_ne hji with hlt | hgt
          · have hj_le : j.val + 2 ≤ i.val := by
              have : j.val ≠ i.val - 1 := fun h ↦ hjp (by simp [p, Fin.ext_iff, h])
              omega
            have hs := hsep hlt
            have hd : (1 : ℝ) ≤ ((i.val - 1 - j.val : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 1 ≤ i.val - 1 - j.val)
            have hdiff := (mul_le_mul_of_nonneg_right hd hrGap.le).trans
              (by linarith : _ ≤ a j - a i - 2 * μ)
            linarith [hx.2, neg_le_abs (x - a j)]
          · have hi_le : i.val + 2 ≤ j.val := by
              have : j.val ≠ i.val + 1 := fun h ↦ hjq (by simp [q, Fin.ext_iff, h])
              omega
            have hs := hsep hgt
            have hd : (1 : ℝ) ≤ ((j.val - 1 - i.val : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 1 ≤ j.val - 1 - i.val)
            have hdiff := (mul_le_mul_of_nonneg_right hd hrGap.le).trans
              (by linarith : _ ≤ a i - a j - 2 * μ)
            linarith [hx.1, le_abs_self (x - a j)]
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun j ↦ |x - a j|) hp_mem,
        ← Finset.mul_prod_erase ((Finset.univ.erase i).erase p) (fun j ↦ |x - a j|) hq_mem,
        ← mul_assoc]
      have hcard : (((Finset.univ.erase i).erase p).erase q).card = N - 3 := by
        rw [Finset.card_erase_of_mem hq_mem, Finset.card_erase_of_mem hp_mem,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
        omega
      have hprod_ge : rGap ^ (N - 3) ≤
          ∏ j ∈ ((Finset.univ.erase i).erase p).erase q, |x - a j| := by
        rw [← hcard, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ hrGap.le) hrest
      calc
        μ * rGap ^ (N - 2) = (μ * rGap) * rGap ^ (N - 3) := by
          rw [show N - 2 = (N - 3) + 1 by omega, pow_succ]; ring
        _ ≤ (|x - a p| * |x - a q|) *
              ∏ j ∈ ((Finset.univ.erase i).erase p).erase q, |x - a j| :=
          mul_le_mul hpq_prod hprod_ge (pow_nonneg hrGap.le _)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    · let p : Fin N := ⟨N - 2, by omega⟩
      have hi_eq : i.val = N - 1 := by omega
      have hpi : p ≠ i := by simp [p, Fin.ext_iff, hi_eq]; omega
      have hp_mem : p ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hpi, Finset.mem_univ p⟩
      have hpi_lt : p < i := Fin.lt_def.mpr (by dsimp [p]; omega)
      have hp_ge : μ ≤ |x - a p| := by
        have hs := hsep hpi_lt
        have hd : i.val - 1 - p.val = 0 := by dsimp [p]; omega
        rw [hd, Nat.cast_zero, zero_mul, zero_add] at hs
        linarith [hx.2, neg_le_abs (x - a p)]
      have hrest : ∀ j ∈ (Finset.univ.erase i).erase p, rGap ≤ |x - a j| := fun j hj ↦ by
        have hjp : j ≠ p := (Finset.mem_erase.mp hj).1
        have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hj_le : j.val + 3 ≤ N := by
          have h1 : j.val ≠ N - 1 := fun h ↦ hji (Fin.ext (h.trans hi_eq.symm))
          have h2 : j.val ≠ N - 2 := fun h ↦ hjp (Fin.ext h)
          omega
        have hji_lt : j < i := Fin.lt_def.mpr (by omega)
        have hs := hsep hji_lt
        have hd : (1 : ℝ) ≤ ((i.val - 1 - j.val : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ i.val - 1 - j.val)
        have hdiff := (mul_le_mul_of_nonneg_right hd hrGap.le).trans
          (by linarith : _ ≤ a j - a i - 2 * μ)
        linarith [hx.2, neg_le_abs (x - a j)]
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun j ↦ |x - a j|) hp_mem]
      have hcard : ((Finset.univ.erase i).erase p).card = N - 2 := by
        rw [Finset.card_erase_of_mem hp_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_fin]
        omega
      have hprod_ge : rGap ^ (N - 2) ≤ ∏ j ∈ (Finset.univ.erase i).erase p, |x - a j| := by
        rw [← hcard, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ hrGap.le) hrest
      exact mul_le_mul hp_ge hprod_ge (pow_nonneg hrGap.le _) (abs_nonneg _)

private lemma prod_outside_balls_half {N : ℕ} (hN₂ : 2 ≤ N) {a : Fin N → ℝ} {rGap μ δ : ℝ}
    (hrGap : 0 < rGap) (hμ : 0 < μ) (hδ : 0 < δ) (hδ_lt : δ < μ) (hμ_le : μ ≤ rGap / 4)
    (hsep : ∀ ⦃u v : Fin N⦄, u < v → ((v.val - 1 - u.val : ℕ) : ℝ) * rGap + 2 * μ < a u - a v)
    (k : Fin N) (hk : k.val + 1 < N) {x : ℝ}
    (hx1 : a ⟨k.val + 1, hk⟩ + δ ≤ x) (hx2 : x ≤ a k - δ)
    (hcloser : x - a ⟨k.val + 1, hk⟩ ≤ a k - x) :
    μ * δ * rGap ^ (N - 2) ≤ ∏ j : Fin N, |x - a j| := by
  let k₁ : Fin N := ⟨k.val + 1, hk⟩
  have hkk₁ : k < k₁ := Fin.lt_def.mpr (by dsimp [k₁]; omega)
  have hk_ne : k ≠ k₁ := hkk₁.ne
  have hd_near : δ ≤ x - a k₁ := by linarith
  have hd_opp : μ < a k - x := by
    have hs := hsep hkk₁
    have hd : k₁.val - 1 - k.val = 0 := by dsimp [k₁]; omega
    rw [hd, Nat.cast_zero, zero_mul, zero_add] at hs
    linarith
  by_cases hk0 : 1 ≤ k.val
  · let p : Fin N := ⟨k.val - 1, by omega⟩
    have hpk : p < k := Fin.lt_def.mpr (by dsimp [p]; omega)
    have hpk₁ : p < k₁ := hpk.trans hkk₁
    have hs_pk₁ := hsep hpk₁
    have hd_pk₁ : ((k₁.val - 1 - p.val : ℕ) : ℝ) = 1 := by
      exact_mod_cast (show k₁.val - 1 - p.val = 1 by dsimp [k₁, p]; omega)
    rw [hd_pk₁, one_mul] at hs_pk₁
    have hsum_p : rGap + 2 * μ < (x - a k₁) + (a p - x) := by linarith
    have hd_prev : a k - x < a p - x := by
      have hs := hsep hpk; have : 0 ≤ ((k.val - 1 - p.val : ℕ) : ℝ) * rGap := by positivity
      linarith
    by_cases hk2 : k.val + 2 < N
    · have hN4 : 4 ≤ N := by omega
      let q : Fin N := ⟨k.val + 2, hk2⟩
      have hk₁q : k₁ < q := Fin.lt_def.mpr (by dsimp [k₁, q]; omega)
      have hkq : k < q := hkk₁.trans hk₁q
      have hs_kq := hsep hkq
      have hd_kq : ((q.val - 1 - k.val : ℕ) : ℝ) = 1 := by
        exact_mod_cast (show q.val - 1 - k.val = 1 by dsimp [q]; omega)
      rw [hd_kq, one_mul] at hs_kq
      have hd_next : μ < x - a q := by
        have hs := hsep hk₁q; have : 0 ≤ ((q.val - 1 - k₁.val : ℕ) : ℝ) * rGap := by positivity
        linarith
      have hkq_prod : μ * rGap ≤ |x - a k| * |x - a q| :=
        (mul_ge_of_gt_add hμ hd_opp hd_next (by linarith)).le.trans
          (mul_le_mul (sub_le_abs_sub x (a k)) (le_abs_self (x - a q))
            (by linarith) (abs_nonneg _))
      have hp_prod : δ * rGap ≤ |x - a k₁| * |x - a p| ∨
          (rGap / 2) ^ 4 ≤ |x - a k₁| * |x - a p| * (|x - a k| * |x - a q|) := by
        rcases le_or_gt (x - a k₁) (rGap / 2) with hle | hgt
        · exact Or.inl ((mul_ge_delta_of_gt_add hδ hδ_lt hμ_le hd_near hle hsum_p).le.trans
            (mul_le_mul (le_abs_self (x - a k₁)) (sub_le_abs_sub x (a p))
              (by linarith) (abs_nonneg _)))
        · refine Or.inr ?_
          have h1 : rGap / 2 ≤ |x - a k₁| := hgt.le.trans (le_abs_self _)
          have h2 : rGap / 2 ≤ |x - a k| := (hgt.le.trans hcloser).trans (sub_le_abs_sub x (a k))
          have h3 : rGap / 2 ≤ |x - a p| :=
            ((hgt.le.trans hcloser).trans hd_prev.le).trans (sub_le_abs_sub x (a p))
          have h4 : rGap / 2 ≤ |x - a q| := by
            have hs := hsep hk₁q; have : 0 ≤ ((q.val - 1 - k₁.val : ℕ) : ℝ) * rGap := by positivity
            linarith [le_abs_self (x - a q)]
          have hr2 : 0 ≤ rGap / 2 := by positivity
          calc
            (rGap / 2) ^ 4 = ((rGap / 2) * (rGap / 2)) * ((rGap / 2) * (rGap / 2)) := by ring
            _ ≤ (|x - a k₁| * |x - a p|) * (|x - a k| * |x - a q|) :=
              mul_le_mul (mul_le_mul h1 h3 hr2 (abs_nonneg _))
                (mul_le_mul h2 h4 hr2 (abs_nonneg _)) (by positivity) (by positivity)
      let S₄ := (((Finset.univ.erase k₁).erase p).erase k).erase q
      have hm1 : k₁ ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
      have hm2 : p ∈ Finset.univ.erase k₁ :=
        Finset.mem_erase.mpr ⟨hpk₁.ne, Finset.mem_univ _⟩
      have hm3 : k ∈ (Finset.univ.erase k₁).erase p :=
        Finset.mem_erase.mpr ⟨hpk.ne', Finset.mem_erase.mpr ⟨hk_ne, Finset.mem_univ _⟩⟩
      have hm4 : q ∈ ((Finset.univ.erase k₁).erase p).erase k :=
        Finset.mem_erase.mpr ⟨hkq.ne', Finset.mem_erase.mpr
          ⟨(hpk₁.trans hk₁q).ne', Finset.mem_erase.mpr ⟨hk₁q.ne', Finset.mem_univ _⟩⟩⟩
      have hrest : ∀ j ∈ S₄, rGap ≤ |x - a j| := fun j hj ↦ by
        have hjq : j ≠ q := (Finset.mem_erase.mp hj).1
        have hjk : j ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hjp : j ≠ p :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1
        have hjk₁ : j ≠ k₁ := (Finset.mem_erase.mp
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).2).1
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · have : j.val + 2 ≤ k.val := by
            have : j.val ≠ k.val - 1 := fun h ↦ hjp (by simp [p, Fin.ext_iff, h])
            omega
          have hs := hsep hlt
          have hd : (1 : ℝ) ≤ ((k.val - 1 - j.val : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 1 ≤ k.val - 1 - j.val)
          have hdiff := (mul_le_mul_of_nonneg_right hd hrGap.le).trans
            (by linarith : _ ≤ a j - a k - 2 * μ)
          linarith [neg_le_abs (x - a j)]
        · have : k₁.val + 2 ≤ j.val := by
            have h1 : j.val ≠ k.val + 1 := fun h ↦ hjk₁ (by simp [k₁, Fin.ext_iff, h])
            have h2 : j.val ≠ k.val + 2 := fun h ↦ hjq (by simp [q, Fin.ext_iff, h])
            dsimp [k₁]; omega
          have hk₁j : k₁ < j := Fin.lt_def.mpr (by omega)
          have hs := hsep hk₁j
          have hd : (1 : ℝ) ≤ ((j.val - 1 - k₁.val : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 1 ≤ j.val - 1 - k₁.val)
          have hdiff := (mul_le_mul_of_nonneg_right hd hrGap.le).trans
            (by linarith : _ ≤ a k₁ - a j - 2 * μ)
          linarith [le_abs_self (x - a j)]
      have hcard : S₄.card = N - 4 := by
        dsimp [S₄]
        rw [Finset.card_erase_of_mem hm4, Finset.card_erase_of_mem hm3,
          Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem hm1, Finset.card_fin]
        omega
      have hprod_S₄ : rGap ^ (N - 4) ≤ ∏ j ∈ S₄, |x - a j| := by
        rw [← hcard, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ hrGap.le) hrest
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ |x - a j|) hm1,
        ← Finset.mul_prod_erase (Finset.univ.erase k₁) (fun j ↦ |x - a j|) hm2,
        ← Finset.mul_prod_erase ((Finset.univ.erase k₁).erase p) (fun j ↦ |x - a j|) hm3,
        ← Finset.mul_prod_erase (((Finset.univ.erase k₁).erase p).erase k)
            (fun j ↦ |x - a j|) hm4]
      have hfour : μ * δ * rGap ^ 2 ≤
          (|x - a k₁| * |x - a p|) * (|x - a k| * |x - a q|) := by
        rcases hp_prod with hp1 | hp2
        · calc
            μ * δ * rGap ^ 2 = (δ * rGap) * (μ * rGap) := by ring
            _ ≤ (|x - a k₁| * |x - a p|) * (|x - a k| * |x - a q|) :=
              mul_le_mul hp1 hkq_prod (by positivity) (by positivity)
        · have hμδ : μ * δ ≤ (rGap / 4) * (rGap / 4) :=
            mul_le_mul hμ_le (hδ_lt.le.trans hμ_le) hδ.le (by positivity)
          have h16 : μ * δ * rGap ^ 2 ≤ (rGap / 2) ^ 4 := by nlinarith
          exact h16.trans hp2
      calc
        μ * δ * rGap ^ (N - 2) = (μ * δ * rGap ^ 2) * rGap ^ (N - 4) := by
          rw [show N - 2 = 2 + (N - 4) by omega, pow_add]; ring
        _ ≤ ((|x - a k₁| * |x - a p|) * (|x - a k| * |x - a q|)) * ∏ j ∈ S₄, |x - a j| :=
          mul_le_mul hfour hprod_S₄ (pow_nonneg hrGap.le _) (by positivity)
        _ = |x - a k₁| * (|x - a p| * (|x - a k| * (|x - a q| * ∏ j ∈ S₄, |x - a j|))) := by
          ring
    · have hN3 : 3 ≤ N := by omega
      let S₃ := ((Finset.univ.erase k₁).erase p).erase k
      have hm1 : k₁ ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
      have hm2 : p ∈ Finset.univ.erase k₁ :=
        Finset.mem_erase.mpr ⟨hpk₁.ne, Finset.mem_univ _⟩
      have hm3 : k ∈ (Finset.univ.erase k₁).erase p :=
        Finset.mem_erase.mpr ⟨hpk.ne', Finset.mem_erase.mpr ⟨hk_ne, Finset.mem_univ _⟩⟩
      have hrest : ∀ j ∈ S₃, rGap ≤ |x - a j| := fun j hj ↦ by
        have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
        have hjp : j ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hjk₁ : j ≠ k₁ :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1
        have hlt : j < k := by
          have h1 : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
          have h2 : j.val ≠ k.val + 1 := fun h ↦ hjk₁ (by simp [k₁, Fin.ext_iff, h])
          have hj_lt := j.isLt
          exact Fin.lt_def.mpr (by omega)
        have : j.val + 2 ≤ k.val := by
          have : j.val ≠ k.val - 1 := fun h ↦ hjp (by simp [p, Fin.ext_iff, h])
          omega
        have hs := hsep hlt
        have hd : (1 : ℝ) ≤ ((k.val - 1 - j.val : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ k.val - 1 - j.val)
        have hdiff := (mul_le_mul_of_nonneg_right hd hrGap.le).trans
          (by linarith : _ ≤ a j - a k - 2 * μ)
        linarith [neg_le_abs (x - a j)]
      have hcard : S₃.card = N - 3 := by
        dsimp [S₃]
        rw [Finset.card_erase_of_mem hm3, Finset.card_erase_of_mem hm2,
          Finset.card_erase_of_mem hm1, Finset.card_fin]
        omega
      have hprod_S₃ : rGap ^ (N - 3) ≤ ∏ j ∈ S₃, |x - a j| := by
        rw [← hcard, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ hrGap.le) hrest
      have hthree : μ * δ * rGap ≤ |x - a k₁| * |x - a p| * |x - a k| := by
        rcases le_or_gt (x - a k₁) (rGap / 2) with hle | hgt
        · have hp1 := (mul_ge_delta_of_gt_add hδ hδ_lt hμ_le hd_near hle hsum_p).le.trans
            (mul_le_mul (le_abs_self (x - a k₁)) (sub_le_abs_sub x (a p))
              (by linarith) (abs_nonneg _))
          calc
            μ * δ * rGap = (δ * rGap) * μ := by ring
            _ ≤ (|x - a k₁| * |x - a p|) * |x - a k| :=
              mul_le_mul hp1 (hd_opp.le.trans (sub_le_abs_sub x (a k))) hμ.le (by positivity)
        · have h1 : rGap / 2 ≤ |x - a k₁| := hgt.le.trans (le_abs_self _)
          have h2 : rGap / 2 ≤ |x - a k| := (hgt.le.trans hcloser).trans (sub_le_abs_sub x (a k))
          have h3 : rGap / 2 ≤ |x - a p| :=
            ((hgt.le.trans hcloser).trans hd_prev.le).trans (sub_le_abs_sub x (a p))
          have hμδ : μ * δ ≤ (rGap / 4) * (rGap / 4) :=
            mul_le_mul hμ_le (hδ_lt.le.trans hμ_le) hδ.le (by positivity)
          have hcube : μ * δ * rGap ≤ (rGap / 2) ^ 3 := by nlinarith
          calc
            μ * δ * rGap ≤ ((rGap / 2) * (rGap / 2)) * (rGap / 2) := by linarith [hcube]
            _ ≤ (|x - a k₁| * |x - a p|) * |x - a k| :=
              mul_le_mul (mul_le_mul h1 h3 (by positivity) (abs_nonneg _)) h2
                (by positivity) (by positivity)
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ |x - a j|) hm1,
        ← Finset.mul_prod_erase (Finset.univ.erase k₁) (fun j ↦ |x - a j|) hm2,
        ← Finset.mul_prod_erase ((Finset.univ.erase k₁).erase p) (fun j ↦ |x - a j|) hm3]
      calc
        μ * δ * rGap ^ (N - 2) = (μ * δ * rGap) * rGap ^ (N - 3) := by
          rw [show N - 2 = (N - 3) + 1 by omega, pow_succ]; ring
        _ ≤ (|x - a k₁| * |x - a p| * |x - a k|) * ∏ j ∈ S₃, |x - a j| :=
          mul_le_mul hthree hprod_S₃ (pow_nonneg hrGap.le _) (by positivity)
        _ = |x - a k₁| * (|x - a p| * (|x - a k| * ∏ j ∈ S₃, |x - a j|)) := by ring
  · have hk_eq : k.val = 0 := by omega
    by_cases hk2 : k.val + 2 < N
    · have hN3 : 3 ≤ N := by omega
      let q : Fin N := ⟨k.val + 2, hk2⟩
      have hk₁q : k₁ < q := Fin.lt_def.mpr (by dsimp [k₁, q]; omega)
      have hkq : k < q := hkk₁.trans hk₁q
      have hs_kq := hsep hkq
      have hd_kq : ((q.val - 1 - k.val : ℕ) : ℝ) = 1 := by
        exact_mod_cast (show q.val - 1 - k.val = 1 by dsimp [q]; omega)
      rw [hd_kq, one_mul] at hs_kq
      have hd_next : μ < x - a q := by
        have hs := hsep hk₁q; have : 0 ≤ ((q.val - 1 - k₁.val : ℕ) : ℝ) * rGap := by positivity
        linarith
      have hkq_prod : μ * rGap ≤ |x - a k| * |x - a q| :=
        (mul_ge_of_gt_add hμ hd_opp hd_next (by linarith)).le.trans
          (mul_le_mul (sub_le_abs_sub x (a k)) (le_abs_self (x - a q))
            (by linarith) (abs_nonneg _))
      let S₃ := ((Finset.univ.erase k₁).erase k).erase q
      have hm1 : k₁ ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
      have hm2 : k ∈ Finset.univ.erase k₁ := Finset.mem_erase.mpr ⟨hk_ne, Finset.mem_univ _⟩
      have hm3 : q ∈ (Finset.univ.erase k₁).erase k :=
        Finset.mem_erase.mpr ⟨hkq.ne', Finset.mem_erase.mpr ⟨hk₁q.ne', Finset.mem_univ _⟩⟩
      have hrest : ∀ j ∈ S₃, rGap ≤ |x - a j| := fun j hj ↦ by
        have hjq : j ≠ q := (Finset.mem_erase.mp hj).1
        have hjk : j ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hjk₁ : j ≠ k₁ :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1
        have : k₁.val + 2 ≤ j.val := by
          have h0 : j.val ≠ 0 := fun h ↦ hjk (Fin.ext (h.trans hk_eq.symm))
          have h1 : j.val ≠ 1 := fun h ↦ hjk₁ (by simp [k₁, hk_eq, Fin.ext_iff, h])
          have h2 : j.val ≠ 2 := fun h ↦ hjq (by simp [q, hk_eq, Fin.ext_iff, h])
          dsimp [k₁]; omega
        have hk₁j : k₁ < j := Fin.lt_def.mpr (by omega)
        have hs := hsep hk₁j
        have hd : (1 : ℝ) ≤ ((j.val - 1 - k₁.val : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ j.val - 1 - k₁.val)
        have hdiff := (mul_le_mul_of_nonneg_right hd hrGap.le).trans
          (by linarith : _ ≤ a k₁ - a j - 2 * μ)
        linarith [le_abs_self (x - a j)]
      have hcard : S₃.card = N - 3 := by
        dsimp [S₃]
        rw [Finset.card_erase_of_mem hm3, Finset.card_erase_of_mem hm2,
          Finset.card_erase_of_mem hm1, Finset.card_fin]
        omega
      have hprod_S₃ : rGap ^ (N - 3) ≤ ∏ j ∈ S₃, |x - a j| := by
        rw [← hcard, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ hrGap.le) hrest
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ |x - a j|) hm1,
        ← Finset.mul_prod_erase (Finset.univ.erase k₁) (fun j ↦ |x - a j|) hm2,
        ← Finset.mul_prod_erase ((Finset.univ.erase k₁).erase k) (fun j ↦ |x - a j|) hm3]
      calc
        μ * δ * rGap ^ (N - 2) = δ * (μ * rGap) * rGap ^ (N - 3) := by
          rw [show N - 2 = (N - 3) + 1 by omega, pow_succ]; ring
        _ ≤ |x - a k₁| * (|x - a k| * |x - a q|) * ∏ j ∈ S₃, |x - a j| :=
          mul_le_mul (mul_le_mul (hd_near.trans (le_abs_self _)) hkq_prod
            (by positivity) (abs_nonneg _)) hprod_S₃ (pow_nonneg hrGap.le _) (by positivity)
        _ = |x - a k₁| * (|x - a k| * (|x - a q| * ∏ j ∈ S₃, |x - a j|)) := by ring
    · have hN_eq : N = 2 := by omega
      subst hN_eq
      have hk0' : k = 0 := Fin.ext hk_eq
      have hk₁' : k₁ = 1 := Fin.ext (by simp [k₁, hk_eq])
      rw [Fin.prod_univ_two, pow_zero, mul_one, ← hk0', ← hk₁']
      exact mul_le_mul (hd_opp.le.trans (sub_le_abs_sub x (a k)))
        (hd_near.trans (le_abs_self (x - a k₁))) hδ.le (abs_nonneg _)

private lemma prod_outside_balls_ge {N : ℕ} (hN₂ : 2 ≤ N) {a : Fin N → ℝ} {rGap μ δ : ℝ}
    (hrGap : 0 < rGap) (hμ : 0 < μ) (hδ : 0 < δ) (hδ_lt : δ < μ) (hμ_le : μ ≤ rGap / 4)
    (hsep : ∀ ⦃u v : Fin N⦄, u < v → ((v.val - 1 - u.val : ℕ) : ℝ) * rGap + 2 * μ < a u - a v)
    {x : ℝ} (hx : ∀ j : Fin N, δ ≤ |x - a j|) :
    μ * δ * rGap ^ (N - 2) ≤ ∏ j : Fin N, |x - a j| := by
  by_cases htop : a ⟨0, by omega⟩ ≤ x
  · have hx0 : a ⟨0, by omega⟩ + δ ≤ x := by
      have h0 := hx ⟨0, by omega⟩; rw [abs_of_nonneg (by linarith)] at h0; linarith
    have hrest := prod_erase_root_ge hN₂ hrGap hμ hδ_lt hsep ⟨0, by omega⟩
      (x := a ⟨0, by omega⟩) ⟨by linarith, by linarith⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ |x - a j|) (Finset.mem_univ ⟨0, by omega⟩)]
    have hmono : (∏ j ∈ Finset.univ.erase ⟨0, by omega⟩, |a ⟨0, by omega⟩ - a j|) ≤
        ∏ j ∈ Finset.univ.erase ⟨0, by omega⟩, |x - a j| := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j hj ↦ ?_
      have h0j : (⟨0, by omega⟩ : Fin N) < j := by
        have hne := (Finset.mem_erase.mp hj).1
        refine Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext (by simp [h])))
      have hs := hsep h0j; have : 0 ≤ ((j.val - 1 - 0 : ℕ) : ℝ) * rGap := by positivity
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
      linarith
    calc
      μ * δ * rGap ^ (N - 2) = δ * (μ * rGap ^ (N - 2)) := by ring
      _ ≤ |x - a ⟨0, by omega⟩| * ∏ j ∈ Finset.univ.erase ⟨0, by omega⟩, |x - a j| :=
        mul_le_mul ((by linarith : δ ≤ x - a ⟨0, by omega⟩).trans (le_abs_self _))
          (hrest.trans hmono) (by positivity) (abs_nonneg _)
  · push Not at htop
    by_cases hbot : x ≤ a ⟨N - 1, by omega⟩
    · have hxN : x ≤ a ⟨N - 1, by omega⟩ - δ := by
        have hN0 := hx ⟨N - 1, by omega⟩; rw [abs_of_nonpos (by linarith)] at hN0; linarith
      have hrest := prod_erase_root_ge hN₂ hrGap hμ hδ_lt hsep ⟨N - 1, by omega⟩
        (x := a ⟨N - 1, by omega⟩) ⟨by linarith, by linarith⟩
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ |x - a j|)
        (Finset.mem_univ ⟨N - 1, by omega⟩)]
      have hmono : (∏ j ∈ Finset.univ.erase ⟨N - 1, by omega⟩, |a ⟨N - 1, by omega⟩ - a j|) ≤
          ∏ j ∈ Finset.univ.erase ⟨N - 1, by omega⟩, |x - a j| := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j hj ↦ ?_
        have hjN : j < (⟨N - 1, by omega⟩ : Fin N) := by
          have hne := (Finset.mem_erase.mp hj).1
          have hj_lt := j.isLt
          have hj_ne : j.val ≠ N - 1 := fun h ↦ hne (Fin.ext (by simp [h]))
          exact Fin.lt_def.mpr (by dsimp; omega)
        have hs := hsep hjN; have : 0 ≤ ((N - 1 - 1 - j.val : ℕ) : ℝ) * rGap := by positivity
        rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
        linarith
      calc
        μ * δ * rGap ^ (N - 2) = δ * (μ * rGap ^ (N - 2)) := by ring
        _ ≤ |x - a ⟨N - 1, by omega⟩| *
              ∏ j ∈ Finset.univ.erase ⟨N - 1, by omega⟩, |x - a j| :=
          mul_le_mul ((by linarith : δ ≤ a ⟨N - 1, by omega⟩ - x).trans
            (sub_le_abs_sub x (a ⟨N - 1, by omega⟩)))
            (hrest.trans hmono) (by positivity) (abs_nonneg _)
    · push Not at hbot
      let S : Finset (Fin N) := Finset.univ.filter fun m ↦ x < a m
      have hS_ne : S.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htop⟩⟩
      let k : Fin N := S.max' hS_ne
      have hk_gt : x < a k := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
      have hk_lt_N : k.val + 1 < N := by
        by_contra hge
        have hk_lt := k.isLt
        have hk_eq : k = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hk_eq] at hk_gt; linarith
      have hk1_le : a ⟨k.val + 1, hk_lt_N⟩ ≤ x := by
        by_contra hlt; push Not at hlt
        have hmem : (⟨k.val + 1, hk_lt_N⟩ : Fin N) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        have hle : (⟨k.val + 1, hk_lt_N⟩ : Fin N) ≤ k := Finset.le_max' S ⟨k.val + 1, hk_lt_N⟩ hmem
        rw [Fin.le_def] at hle
        dsimp at hle
        omega
      have hx1 : a ⟨k.val + 1, hk_lt_N⟩ + δ ≤ x := by
        have h1 := hx ⟨k.val + 1, hk_lt_N⟩; rw [abs_of_nonneg (by linarith)] at h1; linarith
      have hx2 : x ≤ a k - δ := by
        have h0 := hx k; rw [abs_of_neg (by linarith)] at h0; linarith
      rcases le_total (x - a ⟨k.val + 1, hk_lt_N⟩) (a k - x) with hcloser | hfarther
      · exact prod_outside_balls_half hN₂ hrGap hμ hδ hδ_lt hμ_le hsep k hk_lt_N hx1 hx2 hcloser
      · let a' : Fin N → ℝ := fun j ↦ -a j.rev
        have hsep' : ∀ ⦃u v : Fin N⦄, u < v →
            ((v.val - 1 - u.val : ℕ) : ℝ) * rGap + 2 * μ < a' u - a' v := fun u v huv ↦ by
          have hrev : v.rev < u.rev := Fin.rev_lt_rev.mpr huv
          have hs := hsep hrev
          have hd : u.rev.val - 1 - v.rev.val = v.val - 1 - u.val := by
            simp [Fin.val_rev]; omega
          rw [hd] at hs; dsimp [a']; linarith
        let k' : Fin N := ⟨N - 2 - k.val, by omega⟩
        have hk'_lt : k'.val + 1 < N := by dsimp [k']; omega
        have hrev_k : k'.rev = ⟨k.val + 1, hk_lt_N⟩ := by ext; simp [k', Fin.val_rev]; omega
        have hrev_k1 : (⟨k'.val + 1, hk'_lt⟩ : Fin N).rev = k := by
          ext; simp [k', Fin.val_rev]; omega
        have hprod_rev : (∏ j : Fin N, |(-x) - a' j|) = ∏ j : Fin N, |x - a j| := by
          have hbij := Equiv.prod_comp Fin.revPerm (fun j : Fin N ↦ |x - a j|)
          rw [← hbij]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          dsimp [a', Fin.revPerm]
          rw [show -x - -a j.rev = -(x - a j.rev) by ring, abs_neg]
        rw [← hprod_rev]
        refine prod_outside_balls_half hN₂ hrGap hμ hδ hδ_lt hμ_le hsep' k' hk'_lt ?_ ?_ ?_
        · dsimp [a']; rw [hrev_k1]; linarith
        · dsimp [a']; rw [hrev_k]; linarith
        · dsimp [a']; rw [hrev_k1, hrev_k]; linarith

/-- Uniform derivative lower bound $|P_N'(\lambda)| \ge 2 \epsilon$ on every root neighborhood
$[a_i - \delta, a_i + \delta]$, and off-ball value lower bound $|P_N(\lambda)| \ge 2 m$ outside
$\bigcup_{j=1}^N (a_j - \delta, a_j + \delta)$. -/
theorem ebm_explicit_limit_bounds {D : ℝ} {N : ℕ} (hN₂ : 2 ≤ N) {r b : Fin N → ℝ}
    (hD : 0 < D) (hr : StrictMono r) (hr_pos : ∀ i, 0 < r i) (hb : ∀ i, 0 < b i) :
    let δ := ebmRootRadius D hN₂ r b
    let ε := ebmDerivLowerConst D hN₂ r b
    let m := ebmValLowerConst D hN₂ r b
    0 < δ ∧ 0 < ε ∧ 0 < m ∧
      (∀ ⦃i j : Fin N⦄, i < j → δ < (ebmLimitRoot D r b i - ebmLimitRoot D r b j) / 2) ∧
      (∀ x ∈ ⋃ j : Fin N, Set.Icc (ebmLimitRoot D r b j - δ) (ebmLimitRoot D r b j + δ),
        2 * ε ≤ |(ebmLimitPoly D r b).derivative.eval x|) ∧
      (∀ x : ℝ, (∀ j : Fin N, x ∉ Set.Ioo (ebmLimitRoot D r b j - δ)
          (ebmLimitRoot D r b j + δ)) →
        2 * m ≤ |(ebmLimitPoly D r b).eval x|) ∧
      (∀ x ∈ Set.Icc (-r ⟨N - 1, by omega⟩) (ebmLimitRoot D r b ⟨0, by omega⟩ + 1) \
          ⋃ j : Fin N, Set.Icc (ebmLimitRoot D r b j - δ) (ebmLimitRoot D r b j + δ),
        2 * m ≤ |(ebmLimitPoly D r b).eval x|) := by
  dsimp only
  set hN : 1 ≤ N := by omega
  set a := ebmLimitRoot D r b
  set rGap := ebmMinRateGap hN₂ r
  set μ := ebmSepRadius D hN₂ r b
  set R := ebmOuterBound D hN r b
  set δ := ebmRootRadius D hN₂ r b
  set ε := ebmDerivLowerConst D hN₂ r b
  set m := ebmValLowerConst D hN₂ r b
  have hrGap := ebmMinRateGap_pos hN₂ hr
  have hμ := ebmSepRadius_pos hN₂ hD hr hr_pos hb
  have hδ_props := ebmRootRadius_pos_and_le_div hN₂ hD hr hr_pos hb
  have hεm := ebmDerivLowerConst_and_ebmValLowerConst_pos hN₂ hD hr hr_pos hb
  have hsep := ebmLimitRoot_sub_gt_gap_add_two_mul_ebmSepRadius hN₂ hD hr hr_pos hb
  have hμ_le := ebmSepRadius_le_div_four_gap D hN₂ r b
  have hoff : ∀ x : ℝ, (∀ j : Fin N, x ∉ Set.Ioo (a j - δ) (a j + δ)) →
      2 * m ≤ |(ebmLimitPoly D r b).eval x| := fun x hx ↦ by
    have hx_abs : ∀ j : Fin N, δ ≤ |x - a j| := fun j ↦ by
      have hnj := hx j
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hnj
      rcases hnj with hle | hge
      · linarith [neg_le_abs (x - a j)]
      · linarith [le_abs_self (x - a j)]
    have hprod := prod_outside_balls_ge hN₂ hrGap hμ hδ_props.1 hδ_props.2.2 hμ_le hsep hx_abs
    rw [ebmLimitPoly_eq_C_mul_prod hD hr hb, eval_mul, eval_C, eval_prod, abs_mul, abs_of_pos hD,
      Finset.abs_prod]
    simp only [eval_sub, eval_X, eval_C]
    have h2m : 2 * m = D * (μ * δ * rGap ^ (N - 2)) := by
      dsimp [m, μ, δ, rGap]; rw [ebmValLowerConst_def]; ring
    rw [h2m]
    exact mul_le_mul_of_nonneg_left hprod hD.le
  refine ⟨hδ_props.1, hεm.1, hεm.2,
    ebmRootRadius_lt_half_root_gap hN₂ hD hr hr_pos hb, ?_, hoff, fun x hx ↦ ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    have hderiv : (ebmLimitPoly D r b).derivative.eval x =
        D * (∏ j ∈ Finset.univ.erase i, (x - a j)) +
          ∑ l ∈ Finset.univ.erase i, D * ∏ j ∈ Finset.univ.erase l, (x - a j) := by
      rw [ebmLimitPoly_eq_C_mul_prod hD hr hb, derivative_C_mul, derivative_prod_finset,
        eval_mul, eval_C, eval_finsetSum, Finset.mul_sum,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp [a, derivative_sub, derivative_X, derivative_C, eval_prod]
    have hmain : D * μ * rGap ^ (N - 2) ≤ |D * ∏ j ∈ Finset.univ.erase i, (x - a j)| := by
      rw [abs_mul, abs_of_pos hD, Finset.abs_prod]
      calc
        D * μ * rGap ^ (N - 2) = D * (μ * rGap ^ (N - 2)) := by ring
        _ ≤ D * ∏ j ∈ Finset.univ.erase i, |x - a j| :=
          mul_le_mul_of_nonneg_left
            (prod_erase_root_ge hN₂ hrGap hμ hδ_props.2.2 hsep i hi) hD.le
    have ha_le_R : ∀ j : Fin N, |x - a j| ≤ R := fun j ↦ by
      have ha0_le := ebmLimitRoot_zero_le_maxCoupling_div hN hD hr hr_pos hb
      have hai_le : a i ≤ a ⟨0, hN⟩ :=
        (ebmLimitRoot_strictAnti hD hr hb).antitone (Nat.zero_le i.val)
      have haj_le : a j ≤ a ⟨0, hN⟩ :=
        (ebmLimitRoot_strictAnti hD hr hb).antitone (Nat.zero_le j.val)
      have hai_gt : -r ⟨N - 1, by omega⟩ < a i :=
        (neg_le_neg (hr.monotone
          (show i ≤ ⟨N - 1, by omega⟩ from Fin.le_def.mpr (by dsimp; omega)))).trans_lt
          (neg_rate_lt_ebmLimitRoot hD hr hb i)
      have haj_gt : -r ⟨N - 1, by omega⟩ < a j :=
        (neg_le_neg (hr.monotone
          (show j ≤ ⟨N - 1, by omega⟩ from Fin.le_def.mpr (by dsimp; omega)))).trans_lt
          (neg_rate_lt_ebmLimitRoot hD hr hb j)
      have hδ_rN : δ < r ⟨N - 1, by omega⟩ := by
        have hr0_le : r ⟨0, hN⟩ ≤ r ⟨N - 1, by omega⟩ :=
          hr.monotone (show (⟨0, hN⟩ : Fin N) ≤ ⟨N - 1, by omega⟩ from
            Fin.le_def.mpr (by dsimp; omega))
        have hμ_bot := ebmSepRadius_le_div_four_bot D hN₂ r b
        linarith [hδ_props.2.2, hr_pos ⟨0, hN⟩]
      dsimp [R]; rw [ebmOuterBound_def]
      exact abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
    have hrem : |∑ l ∈ Finset.univ.erase i, D * ∏ j ∈ Finset.univ.erase l, (x - a j)| ≤
        D * (N : ℝ) * δ * R ^ (N - 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have heach : ∀ l ∈ Finset.univ.erase i,
          |D * ∏ j ∈ Finset.univ.erase l, (x - a j)| ≤ D * (δ * R ^ (N - 2)) := fun l hl ↦ by
        have hil : i ≠ l := (Finset.mem_erase.mp hl).1.symm
        have hi_mem : i ∈ Finset.univ.erase l := Finset.mem_erase.mpr ⟨hil, Finset.mem_univ i⟩
        rw [abs_mul, abs_of_pos hD, Finset.abs_prod,
          ← Finset.mul_prod_erase (Finset.univ.erase l) (fun j ↦ |x - a j|) hi_mem]
        have hcard : ((Finset.univ.erase l).erase i).card = N - 2 := by
          rw [Finset.card_erase_of_mem hi_mem, Finset.card_erase_of_mem (Finset.mem_univ l),
            Finset.card_fin]
          omega
        have hprod_R : (∏ j ∈ (Finset.univ.erase l).erase i, |x - a j|) ≤ R ^ (N - 2) := by
          rw [← hcard, ← Finset.prod_const]
          exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ha_le_R j
        have hx_ai : |x - a i| ≤ δ := abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hx_ai hprod_R (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hδ_props.1.le)
          hD.le
      have hR_pos := (one_lt_ebmOuterBound hN hD hr_pos hb).trans' zero_lt_one
      calc
        (∑ l ∈ Finset.univ.erase i, |D * ∏ j ∈ Finset.univ.erase l, (x - a j)|) ≤
            ∑ _l ∈ Finset.univ.erase i, D * (δ * R ^ (N - 2)) := Finset.sum_le_sum heach
        _ = ((N - 1 : ℕ) : ℝ) * (D * (δ * R ^ (N - 2))) := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
        _ ≤ (N : ℝ) * (D * (δ * R ^ (N - 2))) := by
          refine mul_le_mul_of_nonneg_right ?_
            (mul_nonneg hD.le (mul_nonneg hδ_props.1.le (pow_nonneg hR_pos.le _)))
          exact_mod_cast Nat.sub_le N 1
        _ = D * (N : ℝ) * δ * R ^ (N - 2) := by ring
    have hδ_cancel : D * (N : ℝ) * δ * R ^ (N - 2) = D * μ * rGap ^ (N - 2) / 2 := by
      have hR_pos := (one_lt_ebmOuterBound hN hD hr_pos hb).trans' zero_lt_one
      have hden_ne : (2 * (N : ℝ) * R ^ (N - 2)) ≠ 0 := by
        exact ne_of_gt (mul_pos (by positivity) (pow_pos hR_pos _))
      dsimp [δ, R, μ, rGap]; rw [ebmRootRadius_def]; field_simp
    have h2ε : 2 * ε = D * μ * rGap ^ (N - 2) / 2 := by
      dsimp [ε, μ, rGap]; rw [ebmDerivLowerConst_def]; ring
    have htri := abs_add_le ((ebmLimitPoly D r b).derivative.eval x)
      (-∑ l ∈ Finset.univ.erase i, D * ∏ j ∈ Finset.univ.erase l, (x - a j))
    have hcan : (ebmLimitPoly D r b).derivative.eval x +
        (-∑ l ∈ Finset.univ.erase i, D * ∏ j ∈ Finset.univ.erase l, (x - a j)) =
        D * ∏ j ∈ Finset.univ.erase i, (x - a j) := by
      rw [hderiv]; ring
    rw [hcan, abs_neg] at htri
    linarith
  · refine hoff x fun j hj ↦ hx.2 (Set.mem_iUnion.mpr ⟨j, ⟨hj.1.le, hj.2.le⟩⟩)

end

end Papers.arxiv_2509_16714

end
