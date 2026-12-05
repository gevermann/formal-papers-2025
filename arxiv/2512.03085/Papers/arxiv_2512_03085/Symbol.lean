module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Grieshop, "Explicit constants for
   Fejer-type smoothing on finite cyclic groups", arXiv:2512.03085 (v1),
   https://arxiv.org/abs/2512.03085v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_03085.Kernel

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Autocorrelation Representation, Fourier Symbol, and Positivity of $F_r$

Formalizes Section 4 of Justin Grieshop, *Explicit constants for Fejér-type smoothing on finite
cyclic groups* (`arXiv:2512.03085v1`):

1. **Autocorrelation representation**: expresses $F_r(n)$ as the
   normalized cyclic autocorrelation
   $\frac{1}{r^2} \sum_{m \in \mathbb{Z}/N\mathbb{Z}} g(m) g(n + m)$ of the boxcar window
   $g = \mathbf{1}_{\{0, \dots, r-1\}}$.
2. **Fourier symbol and $[0, 1]$ bounds**: computes
   $\widehat{F_r}(k) = \frac{1}{r^2} \|\widehat{g}(k)\|^2$, evaluates it explicitly as
   $\left(\frac{\sin(\pi r k / N)}{r \sin(\pi k / N)}\right)^2$ for $k \not\equiv 0 \pmod N$
   and $1$ for $k \equiv 0 \pmod N$, and establishes $\widehat{F_r}(k) \in [0, 1]$.
3. **$\ell^2$ contraction, self-adjointness, and positive semidefiniteness**: shows that
   circular convolution $f \mapsto f * F_r$ is a self-adjoint, positive semidefinite contraction
   on `EuclideanSpace ℂ (ZMod N)`.

## Main declarations

* `boxcarWindow`, `boxcarWindowC`: indicator window $\mathbf{1}_{\{0, \dots, r-1\}}$ on `ZMod N`.
* `fejerKernel_eq_autocorr`: autocorrelation identity for $F_r$.
* `dft_fejerKernelC_eq_normSq`, `dft_fejerKernelC_zero`, `dft_fejerKernelC_of_ne_zero`,
  `dft_fejerKernelC_eq`, `dft_fejerKernelC_of_ne_zero_intCast`: exact closed-form evaluation of
  $\widehat{F_r}(k)$.
* `dft_fejerKernelC_im`, `dft_fejerKernelC_re_nonneg`, `dft_fejerKernelC_re_le_one`: reality
  and $[0, 1]$ spectral bounds for $\widehat{F_r}(k)$.
* `norm_cyclicConv_fejerKernelC_le`, `inner_cyclicConv_fejerKernelC_symm`,
  `inner_cyclicConv_fejerKernelC_nonneg`: self-adjoint positive semidefinite $\ell^2$ contraction
  properties of smoothing by $F_r$.

## Source correspondence

* `main3.tex` (`arXiv:2512.03085v1`):
  - `\label{lem:autocorr}` (`main3.tex:198-207`): `boxcarWindow`, `boxcarWindowC`,
    `fejerKernel_eq_autocorr`.
  - `\label{prop:Fejer-symbol}` (`main3.tex:232-243`): `dft_fejerKernelC_eq_normSq`,
    `dft_fejerKernelC_zero`, `dft_fejerKernelC_of_ne_zero`, `dft_fejerKernelC_eq`,
    `dft_fejerKernelC_of_ne_zero_intCast`, `dft_fejerKernelC_im`,
    `dft_fejerKernelC_re_nonneg`, `dft_fejerKernelC_re_le_one`.
  - Remark (`main3.tex:288-290`): `norm_cyclicConv_fejerKernelC_le`,
    `inner_cyclicConv_fejerKernelC_symm`, `inner_cyclicConv_fejerKernelC_nonneg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_03085

open scoped BigOperators InnerProductSpace ZMod

/-! ### Boxcar Window and Autocorrelation Representation -/

section Autocorrelation

/-- Real-valued boxcar window $g(n) = \mathbf{1}_{\{0, \dots, r-1\}}(n)$ on `ZMod N`. -/
def boxcarWindow (N r : ℕ) (n : ZMod N) : ℝ :=
  if n.val < r then 1 else 0

/-- Definitional formula for `boxcarWindow`. -/
theorem boxcarWindow_def (N r : ℕ) (n : ZMod N) :
    boxcarWindow N r n = if n.val < r then 1 else 0 := by rfl

/-- Pointwise evaluation of `boxcarWindow`. -/
@[simp, grind =]
theorem boxcarWindow_apply (N r : ℕ) (n : ZMod N) :
    boxcarWindow N r n = if n.val < r then 1 else 0 := by rfl

/-- Complex-valued boxcar window $g(n) = \mathbf{1}_{\{0, \dots, r-1\}}(n)$ on `ZMod N`. -/
def boxcarWindowC (N r : ℕ) (n : ZMod N) : ℂ :=
  if n.val < r then 1 else 0

/-- Definitional formula for `boxcarWindowC`. -/
theorem boxcarWindowC_def (N r : ℕ) (n : ZMod N) :
    boxcarWindowC N r n = if n.val < r then 1 else 0 := by rfl

/-- Pointwise evaluation of `boxcarWindowC`. -/
@[simp, grind =]
theorem boxcarWindowC_apply (N r : ℕ) (n : ZMod N) :
    boxcarWindowC N r n = if n.val < r then 1 else 0 := by rfl

/-- Relating `boxcarWindowC` and `boxcarWindow`. -/
theorem ofReal_boxcarWindow (N r : ℕ) (n : ZMod N) :
    (boxcarWindow N r n : ℂ) = boxcarWindowC N r n := by
  simp only [boxcarWindow_apply, boxcarWindowC_apply]
  split_ifs <;> simp

/-- Nonnegativity of `boxcarWindow`. -/
theorem boxcarWindow_nonneg (N r : ℕ) (n : ZMod N) :
    0 ≤ boxcarWindow N r n := by
  rw [boxcarWindow_apply]
  split_ifs <;> norm_num

/-- Upper bound `boxcarWindow N r n ≤ 1`. -/
theorem boxcarWindow_le_one (N r : ℕ) (n : ZMod N) :
    boxcarWindow N r n ≤ 1 := by
  rw [boxcarWindow_apply]
  split_ifs <;> norm_num

private lemma card_shift_window_of_ge {r : ℕ} {z : ℤ} (hz : (r : ℤ) ≤ z.natAbs) :
    ((Finset.range r).filter fun a : ℕ ↦
      ∃ b ∈ Finset.range r, (b : ℤ) - (a : ℤ) = z).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a ha
  rw [Finset.mem_range] at ha
  rintro ⟨b, hb, hba⟩
  rw [Finset.mem_range] at hb
  omega

private lemma card_shift_window_of_nonneg_lt {r : ℕ} {z : ℤ} (hz0 : 0 ≤ z)
    (hzr : z.natAbs < r) :
    ((Finset.range r).filter fun a : ℕ ↦
      ∃ b ∈ Finset.range r, (b : ℤ) - (a : ℤ) = z).card = r - z.natAbs := by
  have hfilter :
      ((Finset.range r).filter fun a : ℕ ↦
        ∃ b ∈ Finset.range r, (b : ℤ) - (a : ℤ) = z) =
        Finset.range (r - z.natAbs) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨ha, b, hb, hba⟩
      omega
    · intro ha
      refine ⟨by omega, a + z.natAbs, by omega, by omega⟩
  rw [hfilter, Finset.card_range]

private lemma card_shift_window_of_neg_lt {r : ℕ} {z : ℤ} (hz0 : z < 0) :
    ((Finset.range r).filter fun a : ℕ ↦
      ∃ b ∈ Finset.range r, (b : ℤ) - (a : ℤ) = z).card = r - z.natAbs := by
  have hfilter :
      ((Finset.range r).filter fun a : ℕ ↦
        ∃ b ∈ Finset.range r, (b : ℤ) - (a : ℤ) = z) =
        Finset.Ico z.natAbs r := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨ha, b, hb, hba⟩
      omega
    · intro ⟨ha1, ha2⟩
      refine ⟨ha2, a - z.natAbs, by omega, by omega⟩
  rw [hfilter, Nat.card_Ico]

/-- Autocorrelation representation of the triangular Fejér-type kernel:
$F_r(n) = \frac{1}{r^2} \sum_{m \in \mathbb{Z}/N\mathbb{Z}} g(m) g(n + m)$
for $1 \le r \le \lfloor N/2 \rfloor$ and all $n \in \mathbb{Z}/N\mathbb{Z}$. -/
theorem fejerKernel_eq_autocorr {N r : ℕ} [NeZero N] (hr1 : 1 ≤ r) (hr2 : r ≤ N / 2)
    (n : ZMod N) :
    fejerKernel N r n =
      (r : ℝ)⁻¹ ^ 2 * ∑ m : ZMod N, boxcarWindow N r m * boxcarWindow N r (n + m) := by
  have hrN : r < N := by omega
  have hsum_card :
      ∑ m : ZMod N, boxcarWindow N r m * boxcarWindow N r (n + m) =
        ((Finset.univ.filter fun m : ZMod N ↦ m.val < r ∧ (n + m).val < r).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [boxcarWindow_apply]
    split_ifs <;> simp_all
  have hbij :
      (Finset.univ.filter fun m : ZMod N ↦ m.val < r ∧ (n + m).val < r).card =
        ((Finset.range r).filter fun a : ℕ ↦
          ∃ b ∈ Finset.range r, (b : ℤ) - (a : ℤ) = n.valMinAbs).card := by
    refine Finset.card_bij (fun m _ ↦ m.val) ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨hm.1, (n + m).val, hm.2, ?_⟩
      have hmhalf : (((n + m).val : ℤ) - (m.val : ℤ)).natAbs < (N + 1) / 2 := by omega
      have hcast : ((n + m).val : ZMod N) - (m.val : ZMod N) = n := by
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_sub_cancel_right]
      have hv := valMinAbs_intCast_of_abs_lt_half (N := N) hmhalf
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, hcast] at hv
      exact hv.symm
    · intro m₁ _ m₂ _ h
      exact ZMod.val_injective N h
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_range] at ha
      rcases ha with ⟨ha, b, hb, hba⟩
      have haN : a < N := lt_trans ha hrN
      have hbN : b < N := lt_trans hb hrN
      have hadd : n + (a : ZMod N) = (b : ZMod N) := by
        calc
          n + (a : ZMod N) = (n.valMinAbs : ZMod N) + (a : ZMod N) := by
            rw [ZMod.coe_valMinAbs]
          _ = (((b : ℤ) - (a : ℤ) : ℤ) : ZMod N) + (a : ZMod N) := by rw [hba]
          _ = (b : ZMod N) := by push_cast; ring
      refine ⟨(a : ZMod N), ?_, ZMod.val_natCast_of_lt haN⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_natCast_of_lt haN,
        hadd, ZMod.val_natCast_of_lt hbN]
      exact ⟨ha, hb⟩
  rw [hsum_card, hbij]
  by_cases hsupp : r ≤ n.valMinAbs.natAbs
  · rw [fejerKernel_eq_zero_of_le hsupp, card_shift_window_of_ge (Nat.cast_le.mpr hsupp)]
    simp
  · push Not at hsupp
    rw [fejerKernel_eq_of_lt hr1 hsupp]
    have hcard :
        ((Finset.range r).filter fun a : ℕ ↦
          ∃ b ∈ Finset.range r, (b : ℤ) - (a : ℤ) = n.valMinAbs).card =
          r - n.valMinAbs.natAbs := by
      rcases le_or_gt 0 n.valMinAbs with h0 | h0
      · exact card_shift_window_of_nonneg_lt h0 hsupp
      · exact card_shift_window_of_neg_lt h0
    rw [hcard, Nat.cast_sub hsupp.le]
    have hrpos : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hrpos]

end Autocorrelation

/-! ### Fourier Symbol and Bounds for $F_r$ -/

section FourierSymbol

private lemma star_stdAddChar_neg_mul {N : ℕ} [NeZero N] (m k : ZMod N) :
    star (ZMod.stdAddChar (-(m * k))) = ZMod.stdAddChar (m * k) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj, Complex.star_def, Complex.conj_conj]

/-- Fourier transform of $F_r$ in terms of the squared modulus of the boxcar DFT:
$\widehat{F_r}(k) = \frac{1}{r^2} \|\widehat{g}(k)\|^2$. -/
theorem dft_fejerKernelC_eq_normSq {N r : ℕ} [NeZero N] (hr1 : 1 ≤ r) (hr2 : r ≤ N / 2)
    (k : ZMod N) :
    𝓕 (fejerKernelC N r) k =
      (((r : ℝ)⁻¹ ^ 2 * ‖𝓕 (boxcarWindowC N r) k‖ ^ 2 : ℝ) : ℂ) := by
  have hprod :
      𝓕 (boxcarWindowC N r) k * star (𝓕 (boxcarWindowC N r) k) =
        ((‖𝓕 (boxcarWindowC N r) k‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast, ← hprod]
  rw [ZMod.dft_apply]
  have hk_expand :
      ∑ n : ZMod N, ZMod.stdAddChar (-(n * k)) • fejerKernelC N r n =
        ((r : ℂ)⁻¹ ^ 2) *
          ∑ m : ZMod N, ∑ n : ZMod N,
            boxcarWindowC N r m * boxcarWindowC N r (n + m) * ZMod.stdAddChar (-(n * k)) := by
    have hterm :
        ∑ n : ZMod N, ZMod.stdAddChar (-(n * k)) • fejerKernelC N r n =
          ∑ n : ZMod N,
            ((r : ℂ)⁻¹ ^ 2) *
              ∑ m : ZMod N,
                boxcarWindowC N r m * boxcarWindowC N r (n + m) * ZMod.stdAddChar (-(n * k)) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [smul_eq_mul, fejerKernelC_apply, fejerKernel_eq_autocorr hr1 hr2 n,
        Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast,
        Complex.ofReal_sum, ← mul_assoc, mul_comm (ZMod.stdAddChar (-(n * k))), mul_assoc,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Complex.ofReal_mul, ofReal_boxcarWindow, ofReal_boxcarWindow]
      ring
    rw [hterm, ← Finset.mul_sum, Finset.sum_comm]
  rw [hk_expand]
  congr 1
  have hshift_sum :
      ∑ m : ZMod N, ∑ n : ZMod N,
        boxcarWindowC N r m * boxcarWindowC N r (n + m) * ZMod.stdAddChar (-(n * k)) =
      ∑ m : ZMod N, ∑ u : ZMod N,
        boxcarWindowC N r m * boxcarWindowC N r u * ZMod.stdAddChar (-((u - m) * k)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    refine Fintype.sum_equiv (Equiv.addRight m) _ _ fun n ↦ ?_
    have heq : (Equiv.addRight m) n = n + m := rfl
    rw [heq, add_sub_cancel_right]
  rw [hshift_sum, Finset.sum_comm, ZMod.dft_apply (boxcarWindowC N r) k, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_eq_mul, smul_eq_mul, star_mul, star_stdAddChar_neg_mul]
  have hbox_star : star (boxcarWindowC N r m) = boxcarWindowC N r m := by
    rw [← ofReal_boxcarWindow, Complex.star_def, Complex.conj_ofReal]
  rw [hbox_star]
  have hchar :
      ZMod.stdAddChar (-((u - m) * k)) =
        ZMod.stdAddChar (-(u * k)) * ZMod.stdAddChar (m * k) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [hchar]
  ring

/-- Zeroth Fourier coefficient of $F_r$: $\widehat{F_r}(0) = 1$. -/
@[simp]
theorem dft_fejerKernelC_zero {N r : ℕ} [NeZero N] (hr1 : 1 ≤ r) (hr2 : r ≤ N / 2) :
    𝓕 (fejerKernelC N r) 0 = 1 := by
  have h0 : 𝓕 (fejerKernelC N r) 0 = ∑ n : ZMod N, fejerKernelC N r n :=
    ZMod.dft_apply_zero (fejerKernelC N r)
  rw [h0]
  simp_rw [fejerKernelC_apply, ← Complex.ofReal_sum, sum_fejerKernel hr1 hr2, Complex.ofReal_one]

private lemma norm_exp_neg_two_pi_mul_I_sub_one_sq (θ : ℝ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ)) - 1‖ ^ 2 =
      4 * Real.sin (Real.pi * θ) ^ 2 := by
  have hcos_neg : Real.cos (-2 * Real.pi * θ) = Real.cos (2 * Real.pi * θ) := by
    rw [show -2 * Real.pi * θ = -(2 * Real.pi * θ) by ring, Real.cos_neg]
  have hsin_neg : Real.sin (-2 * Real.pi * θ) = -Real.sin (2 * Real.pi * θ) := by
    rw [show -2 * Real.pi * θ = -(2 * Real.pi * θ) by ring, Real.sin_neg]
  have hexp :
      Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ)) =
        ((Real.cos (2 * Real.pi * θ) : ℝ) : ℂ) +
          ((-Real.sin (2 * Real.pi * θ) : ℝ) : ℂ) * Complex.I := by
    have harg : -2 * Real.pi * Complex.I * (θ : ℂ) = ((-2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_neg, hsin_neg]
  have hdiff :
      Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ)) - 1 =
        ((Real.cos (2 * Real.pi * θ) - 1 : ℝ) : ℂ) +
          ((-Real.sin (2 * Real.pi * θ) : ℝ) : ℂ) * Complex.I := by
    rw [hexp, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [← Complex.normSq_eq_norm_sq, hdiff, Complex.normSq_add_mul_I]
  have hcos : Real.cos (2 * Real.pi * θ) = 1 - 2 * Real.sin (Real.pi * θ) ^ 2 := by
    rw [show 2 * Real.pi * θ = 2 * (Real.pi * θ) by ring, Real.cos_two_mul]
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * θ)
    linarith
  have hsin : Real.sin (2 * Real.pi * θ) =
      2 * Real.sin (Real.pi * θ) * Real.cos (Real.pi * θ) := by
    rw [show 2 * Real.pi * θ = 2 * (Real.pi * θ) by ring, Real.sin_two_mul]
  rw [hcos, hsin]
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * θ)
  calc
    (1 - 2 * Real.sin (Real.pi * θ) ^ 2 - 1) ^ 2 +
        (-(2 * Real.sin (Real.pi * θ) * Real.cos (Real.pi * θ))) ^ 2
      = 4 * Real.sin (Real.pi * θ) ^ 2 *
          (Real.sin (Real.pi * θ) ^ 2 + Real.cos (Real.pi * θ) ^ 2) := by ring
    _ = 4 * Real.sin (Real.pi * θ) ^ 2 := by rw [hsc, mul_one]

private lemma sin_pi_mul_val_div_ne_zero {N : ℕ} [NeZero N] {k : ZMod N} (hk : k ≠ 0) :
    Real.sin (Real.pi * (k.val : ℝ) / (N : ℝ)) ≠ 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hkpos : 0 < k.val := Nat.pos_of_ne_zero fun h0 ↦ hk ((ZMod.val_eq_zero k).mp h0)
  have hlt : k.val < N := ZMod.val_lt k
  have hlo : 0 < Real.pi * (k.val : ℝ) / (N : ℝ) := by
    have : (0 : ℝ) < k.val := Nat.cast_pos.mpr hkpos
    positivity
  have hhi : Real.pi * (k.val : ℝ) / (N : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hNpos]
    have : (k.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hlt
    nlinarith [Real.pi_pos]
  exact (Real.sin_pos_of_pos_of_lt_pi hlo hhi).ne'

private lemma dft_boxcarWindowC_eq_geom {N r : ℕ} [NeZero N] (hrN : r ≤ N) (k : ZMod N) :
    𝓕 (boxcarWindowC N r) k = ∑ j ∈ Finset.range r, (ZMod.stdAddChar (-k)) ^ j := by
  rw [ZMod.dft_apply]
  have hsum :
      ∑ n : ZMod N, ZMod.stdAddChar (-(n * k)) • boxcarWindowC N r n =
        ∑ n ∈ Finset.univ.filter (fun n : ZMod N ↦ n.val < r), ZMod.stdAddChar (-(n * k)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun n : ZMod N ↦ n.val < r)]
    have h0 :
        ∑ n ∈ Finset.univ.filter (fun n : ZMod N ↦ ¬n.val < r),
          ZMod.stdAddChar (-(n * k)) • boxcarWindowC N r n = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hn
      simp [boxcarWindowC_apply, Nat.not_lt.mpr hn]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
    simp [boxcarWindowC_apply, hn]
  rw [hsum]
  refine Finset.sum_nbij (fun n : ZMod N ↦ n.val) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
    exact Finset.mem_range.mpr hn
  · intro n₁ _ n₂ _ h
    exact ZMod.val_injective N h
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_range] at hj
    have hjN : j < N := lt_of_lt_of_le hj hrN
    refine ⟨(j : ZMod N), ?_, ZMod.val_natCast_of_lt hjN⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      ZMod.val_natCast_of_lt hjN]
    exact hj
  · intro n _
    have hpow : -((n.val : ZMod N) * k) = n.val • (-k) := by
      rw [nsmul_eq_mul, mul_neg]
    have hval : (n.val : ZMod N) = n := ZMod.natCast_zmod_val n
    rw [← hval, hpow, AddChar.map_nsmul_eq_pow, hval]

private lemma stdAddChar_neg_natCast {N : ℕ} [NeZero N] (m : ℕ) :
    ZMod.stdAddChar (-((m : ℕ) : ZMod N)) =
      Complex.exp (-2 * Real.pi * Complex.I * (((m : ℝ) / (N : ℝ) : ℝ) : ℂ)) := by
  have h : (-((m : ℕ) : ZMod N)) = (((-(m : ℤ)) : ℤ) : ZMod N) := by simp
  rw [h, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- Closed-form Fourier symbol of $F_r$ at any nonzero frequency $k \not\equiv 0 \pmod N$:
$\widehat{F_r}(k) = \left(\frac{\sin(\pi r k / N)}{r \sin(\pi k / N)}\right)^2$. -/
theorem dft_fejerKernelC_of_ne_zero {N r : ℕ} [NeZero N] (hr1 : 1 ≤ r) (hr2 : r ≤ N / 2)
    {k : ZMod N} (hk : k ≠ 0) :
    𝓕 (fejerKernelC N r) k =
      (((Real.sin (Real.pi * (r : ℝ) * (k.val : ℝ) / (N : ℝ)) /
        ((r : ℝ) * Real.sin (Real.pi * (k.val : ℝ) / (N : ℝ)))) ^ 2 : ℝ) : ℂ) := by
  have hrN : r ≤ N := by omega
  have hrpos : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsin_ne : Real.sin (Real.pi * (k.val : ℝ) / (N : ℝ)) ≠ 0 :=
    sin_pi_mul_val_div_ne_zero hk
  rw [dft_fejerKernelC_eq_normSq hr1 hr2 k]
  congr 1
  set z : ℂ := ZMod.stdAddChar (-k)
  have hz_ne : z ≠ 1 := by
    intro hz1
    have hneg0 : -k = 0 :=
      ZMod.injective_stdAddChar (hz1.trans (ZMod.stdAddChar (N := N)).map_zero_eq_one.symm)
    exact hk (neg_eq_zero.mp hneg0)
  have hgeom : 𝓕 (boxcarWindowC N r) k = (z ^ r - 1) / (z - 1) := by
    rw [dft_boxcarWindowC_eq_geom hrN k]
    exact geom_sum_eq hz_ne r
  have hz_exp :
      z = Complex.exp (-2 * Real.pi * Complex.I * (((k.val : ℝ) / (N : ℝ) : ℝ) : ℂ)) := by
    change ZMod.stdAddChar (-k) = _
    conv_lhs => rw [← ZMod.natCast_zmod_val k]
    exact stdAddChar_neg_natCast k.val
  have hzr_exp :
      z ^ r = Complex.exp
        (-2 * Real.pi * Complex.I * ((((r : ℝ) * (k.val : ℝ)) / (N : ℝ) : ℝ) : ℂ)) := by
    change (ZMod.stdAddChar (-k)) ^ r = _
    conv_lhs => rw [← AddChar.map_nsmul_eq_pow, ← ZMod.natCast_zmod_val k]
    rw [nsmul_eq_mul, mul_neg, ← Nat.cast_mul, stdAddChar_neg_natCast, Nat.cast_mul]
  have hnorm_num :
      ‖z ^ r - 1‖ ^ 2 = 4 * Real.sin (Real.pi * (r : ℝ) * (k.val : ℝ) / (N : ℝ)) ^ 2 := by
    rw [hzr_exp, norm_exp_neg_two_pi_mul_I_sub_one_sq]
    ring_nf
  have hnorm_den :
      ‖z - 1‖ ^ 2 = 4 * Real.sin (Real.pi * (k.val : ℝ) / (N : ℝ)) ^ 2 := by
    rw [hz_exp, norm_exp_neg_two_pi_mul_I_sub_one_sq]
    ring_nf
  rw [hgeom, norm_div, div_pow, hnorm_num, hnorm_den]
  field_simp [hrpos, hsin_ne]

/-- Combined piecewise Fourier symbol of $F_r$ for all $k \in \mathbb{Z}/N\mathbb{Z}$
(`prop:Fejer-symbol`): $\widehat{F_r}(0) = 1$ and
$\widehat{F_r}(k) = \left(\frac{\sin(\pi r k / N)}{r \sin(\pi k / N)}\right)^2$ for
$k \not\equiv 0 \pmod N$. -/
theorem dft_fejerKernelC_eq {N r : ℕ} [NeZero N] (hr1 : 1 ≤ r) (hr2 : r ≤ N / 2)
    (k : ZMod N) :
    𝓕 (fejerKernelC N r) k =
      if k = 0 then 1
      else (((Real.sin (Real.pi * (r : ℝ) * (k.val : ℝ) / (N : ℝ)) /
        ((r : ℝ) * Real.sin (Real.pi * (k.val : ℝ) / (N : ℝ)))) ^ 2 : ℝ) : ℂ) := by
  split_ifs with hk
  · subst hk
    exact dft_fejerKernelC_zero hr1 hr2
  · exact dft_fejerKernelC_of_ne_zero hr1 hr2 hk

/-- Representative-invariant version of `dft_fejerKernelC_of_ne_zero` for any integer
representative `m : ℤ` of `k = (m : ZMod N) ≠ 0`. -/
theorem dft_fejerKernelC_of_ne_zero_intCast {N r : ℕ} [NeZero N] (hr1 : 1 ≤ r)
    (hr2 : r ≤ N / 2) {m : ℤ} (hm : (m : ZMod N) ≠ 0) :
    𝓕 (fejerKernelC N r) (m : ZMod N) =
      (((Real.sin (Real.pi * (r : ℝ) * (m : ℝ) / (N : ℝ)) /
        ((r : ℝ) * Real.sin (Real.pi * (m : ℝ) / (N : ℝ)))) ^ 2 : ℝ) : ℂ) := by
  have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [dft_fejerKernelC_of_ne_zero hr1 hr2 hm]
  congr 1
  set k : ZMod N := (m : ZMod N)
  have hmod : (k.val : ℤ) ≡ m [ZMOD N] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp [k]
  rcases Int.modEq_iff_dvd.mp hmod with ⟨q, hq⟩
  have hm_eq : (m : ℝ) = (k.val : ℝ) + (q : ℝ) * (N : ℝ) := by
    exact_mod_cast (by linarith : m = (k.val : ℤ) + q * (N : ℤ))
  have harg1 :
      Real.pi * (m : ℝ) / (N : ℝ) =
        Real.pi * (k.val : ℝ) / (N : ℝ) + (q : ℝ) * Real.pi := by
    rw [hm_eq]
    field_simp [hNpos]
  have harg2 :
      Real.pi * (r : ℝ) * (m : ℝ) / (N : ℝ) =
        Real.pi * (r : ℝ) * (k.val : ℝ) / (N : ℝ) + ((r : ℤ) * q : ℤ) * Real.pi := by
    rw [hm_eq]
    push_cast
    field_simp [hNpos]
  have hneg1_sq : ∀ z : ℤ, ((-1 : ℝ) ^ z) ^ 2 = 1 := fun z ↦ by
    rw [← zpow_natCast, ← zpow_mul, mul_comm z, zpow_mul]
    norm_num
  have hsin1 :
      Real.sin (Real.pi * (m : ℝ) / (N : ℝ)) ^ 2 =
        Real.sin (Real.pi * (k.val : ℝ) / (N : ℝ)) ^ 2 := by
    rw [harg1, Real.sin_add_int_mul_pi, mul_pow, hneg1_sq, one_mul]
  have hsin2 :
      Real.sin (Real.pi * (r : ℝ) * (m : ℝ) / (N : ℝ)) ^ 2 =
        Real.sin (Real.pi * (r : ℝ) * (k.val : ℝ) / (N : ℝ)) ^ 2 := by
    rw [harg2, Real.sin_add_int_mul_pi, mul_pow, hneg1_sq, one_mul]
  rw [div_pow, mul_pow, ← hsin2, ← hsin1, div_pow, mul_pow]

/-- The Fourier symbol $\widehat{F_r}(k)$ is real-valued for every
$k \in \mathbb{Z}/N\mathbb{Z}$. -/
@[simp]
theorem dft_fejerKernelC_im {N r : ℕ} [NeZero N] (hr1 : 1 ≤ r) (hr2 : r ≤ N / 2)
    (k : ZMod N) :
    (𝓕 (fejerKernelC N r) k).im = 0 := by
  rw [dft_fejerKernelC_eq_normSq hr1 hr2 k, Complex.ofReal_im]

/-- Nonnegativity of the Fourier symbol: $\widehat{F_r}(k) \ge 0$ for all
$k \in \mathbb{Z}/N\mathbb{Z}$. -/
theorem dft_fejerKernelC_re_nonneg {N r : ℕ} [NeZero N] (hr1 : 1 ≤ r) (hr2 : r ≤ N / 2)
    (k : ZMod N) :
    0 ≤ (𝓕 (fejerKernelC N r) k).re := by
  rw [dft_fejerKernelC_eq_normSq hr1 hr2 k, Complex.ofReal_re]
  positivity

/-- Upper bound $\widehat{F_r}(k) \le 1$ for all $k \in \mathbb{Z}/N\mathbb{Z}$. -/
theorem dft_fejerKernelC_re_le_one {N r : ℕ} [NeZero N] (hr1 : 1 ≤ r) (hr2 : r ≤ N / 2)
    (k : ZMod N) :
    (𝓕 (fejerKernelC N r) k).re ≤ 1 := by
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hbox_le : ‖𝓕 (boxcarWindowC N r) k‖ ≤ (r : ℝ) := by
    calc
      ‖𝓕 (boxcarWindowC N r) k‖ ≤ ∑ n : ZMod N, ‖boxcarWindowC N r n‖ :=
        ZMod.norm_dft_le_sum_norm (boxcarWindowC N r) k
      _ = ∑ n : ZMod N, boxcarWindow N r n := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [← ofReal_boxcarWindow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (boxcarWindow_nonneg N r n)]
      _ = ((Finset.univ.filter fun n : ZMod N ↦ n.val < r).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        simp only [boxcarWindow_apply]
        split_ifs <;> simp
      _ ≤ (r : ℝ) := by
        have hsub : (Finset.univ.filter fun n : ZMod N ↦ n.val < r).card ≤ r := by
          calc
            (Finset.univ.filter fun n : ZMod N ↦ n.val < r).card
              ≤ ((Finset.range r).image (fun j : ℕ ↦ (j : ZMod N))).card := by
                refine Finset.card_le_card fun n hn ↦ ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
                exact Finset.mem_image.mpr
                  ⟨n.val, Finset.mem_range.mpr hn, ZMod.natCast_zmod_val n⟩
            _ ≤ (Finset.range r).card := Finset.card_image_le
            _ = r := Finset.card_range r
        exact Nat.cast_le.mpr hsub
  rw [dft_fejerKernelC_eq_normSq hr1 hr2 k, Complex.ofReal_re]
  have hsq : ‖𝓕 (boxcarWindowC N r) k‖ ^ 2 ≤ (r : ℝ) ^ 2 := by
    nlinarith [norm_nonneg (𝓕 (boxcarWindowC N r) k)]
  have hinv : (r : ℝ)⁻¹ ^ 2 * ‖𝓕 (boxcarWindowC N r) k‖ ^ 2 ≤ (r : ℝ)⁻¹ ^ 2 * (r : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have h1 : (r : ℝ)⁻¹ ^ 2 * (r : ℝ) ^ 2 = 1 := by field_simp [hrpos.ne']
  linarith

/-- Smoothing by $F_r$ is a contraction on $\ell^2(\mathbb{Z}/N\mathbb{Z})$:
$\|f * F_r\|_2 \le \|f\|_2$. -/
theorem norm_cyclicConv_fejerKernelC_le {N r : ℕ} [NeZero N] (hr1 : 1 ≤ r) (hr2 : r ≤ N / 2)
    (f : ZMod N → ℂ) :
    ‖toL2 (ZMod.cyclicConv f (fejerKernelC N r))‖ ≤ ‖toL2 f‖ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hsq :
      ‖toL2 (ZMod.cyclicConv f (fejerKernelC N r))‖ ^ 2 ≤ ‖toL2 f‖ ^ 2 := by
    rw [norm_toL2_sq_eq_sum, norm_toL2_sq_eq_sum,
      parseval_norm_sq (ZMod.cyclicConv f (fejerKernelC N r)), parseval_norm_sq f]
    have hNinv : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
    refine mul_le_mul_of_nonneg_left ?_ hNinv
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [ZMod.dft_cyclicConv_apply, norm_mul, mul_pow]
    have hhat_eq : 𝓕 (fejerKernelC N r) k = ((𝓕 (fejerKernelC N r) k).re : ℂ) := by
      apply Complex.ext
      · rfl
      · simp [dft_fejerKernelC_im hr1 hr2 k]
    have hnorm_hat : ‖𝓕 (fejerKernelC N r) k‖ ≤ 1 := by
      rw [hhat_eq, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (dft_fejerKernelC_re_nonneg hr1 hr2 k)]
      exact dft_fejerKernelC_re_le_one hr1 hr2 k
    have hnorm_0 : 0 ≤ ‖𝓕 (fejerKernelC N r) k‖ := norm_nonneg _
    have hnorm_sq : ‖𝓕 (fejerKernelC N r) k‖ ^ 2 ≤ 1 := by nlinarith
    calc
      ‖𝓕 f k‖ ^ 2 * ‖𝓕 (fejerKernelC N r) k‖ ^ 2
        ≤ ‖𝓕 f k‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hnorm_sq (sq_nonneg ‖𝓕 f k‖)
      _ = ‖𝓕 f k‖ ^ 2 := mul_one _
  nlinarith [norm_nonneg (toL2 (ZMod.cyclicConv f (fejerKernelC N r))), norm_nonneg (toL2 f)]

/-- Smoothing by $F_r$ is self-adjoint (Hermitian) on $\ell^2(\mathbb{Z}/N\mathbb{Z})$:
$\langle f * F_r, g \rangle = \langle f, g * F_r \rangle$. -/
theorem inner_cyclicConv_fejerKernelC_symm {N r : ℕ} [NeZero N] (hr1 : 1 ≤ r) (hr2 : r ≤ N / 2)
    (f g : ZMod N → ℂ) :
    ⟪toL2 (ZMod.cyclicConv f (fejerKernelC N r)), toL2 g⟫_ℂ =
      ⟪toL2 f, toL2 (ZMod.cyclicConv g (fejerKernelC N r))⟫_ℂ := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [inner_toL2_eq_sum, inner_toL2_eq_sum]
  have hplanchL := ZMod.sum_inner_dft_eq (ZMod.cyclicConv f (fejerKernelC N r)) g
  have hplanchR := ZMod.sum_inner_dft_eq f (ZMod.cyclicConv g (fejerKernelC N r))
  simp only [inner] at hplanchL hplanchR
  have hL :
      ∑ n : ZMod N, g n * star (ZMod.cyclicConv f (fejerKernelC N r) n) =
        (N : ℂ)⁻¹ * ∑ k : ZMod N, 𝓕 g k * star (𝓕 (ZMod.cyclicConv f (fejerKernelC N r)) k) := by
    rw [hplanchL, inv_mul_cancel_left₀ hN]
  have hR :
      ∑ n : ZMod N, ZMod.cyclicConv g (fejerKernelC N r) n * star (f n) =
        (N : ℂ)⁻¹ * ∑ k : ZMod N, 𝓕 (ZMod.cyclicConv g (fejerKernelC N r)) k * star (𝓕 f k) := by
    rw [hplanchR, inv_mul_cancel_left₀ hN]
  rw [hL, hR]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ZMod.dft_cyclicConv_apply, ZMod.dft_cyclicConv_apply, star_mul]
  have hstar : star (𝓕 (fejerKernelC N r) k) = 𝓕 (fejerKernelC N r) k := by
    rw [Complex.star_def, Complex.conj_eq_iff_im]
    exact dft_fejerKernelC_im hr1 hr2 k
  rw [hstar]
  ring

/-- Smoothing by $F_r$ is positive semidefinite on $\ell^2(\mathbb{Z}/N\mathbb{Z})$:
$\langle f, f * F_r \rangle \in \mathbb{R}_{\ge 0}$. -/
theorem inner_cyclicConv_fejerKernelC_nonneg {N r : ℕ} [NeZero N] (hr1 : 1 ≤ r) (hr2 : r ≤ N / 2)
    (f : ZMod N → ℂ) :
    0 ≤ (⟪toL2 f, toL2 (ZMod.cyclicConv f (fejerKernelC N r))⟫_ℂ).re ∧
      (⟪toL2 f, toL2 (ZMod.cyclicConv f (fejerKernelC N r))⟫_ℂ).im = 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hparseval :
      ⟪toL2 f, toL2 (ZMod.cyclicConv f (fejerKernelC N r))⟫_ℂ =
        (N : ℂ)⁻¹ *
          ∑ k : ZMod N,
            ((‖𝓕 f k‖ ^ 2 * (𝓕 (fejerKernelC N r) k).re : ℝ) : ℂ) := by
    rw [inner_toL2_eq_sum]
    have hplanch := ZMod.sum_inner_dft_eq f (ZMod.cyclicConv f (fejerKernelC N r))
    simp only [inner] at hplanch
    have hmul :
        ∑ j : ZMod N, ZMod.cyclicConv f (fejerKernelC N r) j * star (f j) =
          (N : ℂ)⁻¹ * ∑ k : ZMod N, 𝓕 (ZMod.cyclicConv f (fejerKernelC N r)) k * star (𝓕 f k) := by
      rw [hplanch, inv_mul_cancel_left₀ hN]
    rw [hmul]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ZMod.dft_cyclicConv_apply]
    have hhat_eq : 𝓕 (fejerKernelC N r) k = ((𝓕 (fejerKernelC N r) k).re : ℂ) := by
      apply Complex.ext
      · rfl
      · simp [dft_fejerKernelC_im hr1 hr2 k]
    have hff : 𝓕 f k * star (𝓕 f k) = ((‖𝓕 f k‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc
      𝓕 f k * 𝓕 (fejerKernelC N r) k * star (𝓕 f k)
        = (𝓕 f k * star (𝓕 f k)) * 𝓕 (fejerKernelC N r) k := by ring
      _ = ((‖𝓕 f k‖ ^ 2 : ℝ) : ℂ) * ((𝓕 (fejerKernelC N r) k).re : ℂ) := by
          conv_lhs => rw [hff, hhat_eq]
      _ = ((‖𝓕 f k‖ ^ 2 * (𝓕 (fejerKernelC N r) k).re : ℝ) : ℂ) := by
          rw [Complex.ofReal_mul]
  rw [hparseval]
  have hreal_sum :
      (N : ℂ)⁻¹ * ∑ k : ZMod N, ((‖𝓕 f k‖ ^ 2 * (𝓕 (fejerKernelC N r) k).re : ℝ) : ℂ) =
        (((N : ℝ)⁻¹ * ∑ k : ZMod N, ‖𝓕 f k‖ ^ 2 * (𝓕 (fejerKernelC N r) k).re : ℝ) : ℂ) := by
    simp [Complex.ofReal_sum]
  rw [hreal_sum, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, rfl⟩
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) ?_
  refine Finset.sum_nonneg fun k _ ↦ ?_
  exact mul_nonneg (sq_nonneg _) (dft_fejerKernelC_re_nonneg hr1 hr2 k)

end FourierSymbol

end Papers.arxiv_2512_03085
