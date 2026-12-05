module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordan Frery, Roman Bredehoft, Jakub
   Klemsa, Arthur Meyre, Andrei Stoian, "Private LoRA Fine-tuning of Open-Source LLMs with
   Homomorphic Encryption", arXiv:2505.07329, https://arxiv.org/abs/2505.07329. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Affine and Symmetric Quantization for Homomorphic Encryption

Formalizes Section 4.2 (`Quantization`, `main.tex:167-221`) of arXiv:2505.07329:
* Affine quantization parameters `affineScale`, `affineZeroPoint`, `affineQuantize`, and
  `affineDequantize` (`main.tex:174-182`, Eq. `eq:uniformq`);
* Per-entry quantization rounding error bound `≤ s / 2` and range enclosure;
* Exact four-term expansion of the affine-quantized inner product (`main.tex:203-216`);
* Symmetric signed quantization (`zp_x = zp_w = 0`, `main.tex:218`) eliminating the three offset
  sums so the server computes only the encrypted integer dot product `∑ x_q^{(i)} w_q^{(i)}`,
  along with an explicit inner-product approximation error bound.
-/

public section

namespace Papers.arxiv_2505_07329

/-! ### Affine Quantization (Eq. `eq:uniformq`, `main.tex:174-182`) -/

/-- Affine quantization scale factor `s_x = (x_max - x_min) / (2^n - 1)`
(`main.tex:177`, Eq. `eq:uniformq`). -/
noncomputable def affineScale (n : ℕ) (xMin xMax : ℝ) : ℝ :=
  (xMax - xMin) / ((2 : ℝ) ^ n - 1)

/-- Affine quantization zero-point `zp_x = round(-x_min / s_x)`
(`main.tex:178`, Eq. `eq:uniformq`). -/
noncomputable def affineZeroPoint (s xMin : ℝ) : ℤ :=
  round (-xMin / s)

/-- Affine quantization map `x_q = round(x_f / s_x + zp_x)`
(`main.tex:179`, Eq. `eq:uniformq`). -/
noncomputable def affineQuantize (s : ℝ) (zp : ℤ) (x : ℝ) : ℤ :=
  round (x / s + (zp : ℝ))

/-- Affine dequantization map `s_x · (x_q - zp_x)` (`main.tex:174`). -/
def affineDequantize (s : ℝ) (zp : ℤ) (xq : ℤ) : ℝ :=
  s * ((xq : ℝ) - (zp : ℝ))

/-- Symmetric signed quantization (`zp = 0`, `main.tex:218`). -/
noncomputable def symQuantize (s : ℝ) (x : ℝ) : ℤ :=
  affineQuantize s 0 x

/-- Symmetric signed dequantization `s · x_q` (`main.tex:218`). -/
def symDequantize (s : ℝ) (xq : ℤ) : ℝ :=
  affineDequantize s 0 xq

/-- `symDequantize` simplifies to `s * xq`. -/
@[simp] theorem symDequantize_eq (s : ℝ) (xq : ℤ) :
    symDequantize s xq = s * (xq : ℝ) := by
  simp [symDequantize, affineDequantize]

/-- For `1 ≤ n` and `xMin < xMax`, the affine scale factor is strictly positive. -/
theorem affineScale_pos {n : ℕ} (hn : 1 ≤ n) {xMin xMax : ℝ} (h : xMin < xMax) :
    0 < affineScale n xMin xMax := by
  rw [affineScale]
  have hpow : (1 : ℝ) < (2 : ℝ) ^ n := by
    have h1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ n := by
      exact pow_le_pow_right₀ (by norm_num) hn
    linarith
  exact div_pos (sub_pos.mpr h) (sub_pos.mpr hpow)

/-- Quantizing and dequantizing any real value `x` with positive scale `s` incurs error at most
`s / 2` (`main.tex:174-180`). -/
theorem affineQuantize_dequantize_error {s : ℝ} (hs : 0 < s) (zp : ℤ) (x : ℝ) :
    |affineDequantize s zp (affineQuantize s zp x) - x| ≤ s / 2 := by
  have hround : |(round (x / s + (zp : ℝ)) : ℝ) - (x / s + (zp : ℝ))| ≤ 1 / 2 := by
    simpa [abs_sub_comm] using abs_sub_round (x / s + (zp : ℝ))
  have heq :
      affineDequantize s zp (affineQuantize s zp x) - x =
        s * ((round (x / s + (zp : ℝ)) : ℝ) - (x / s + (zp : ℝ))) := by
    rw [affineDequantize, affineQuantize]
    field_simp [hs.ne']
    ring
  rw [heq, abs_mul, abs_of_pos hs]
  calc
    s * |(round (x / s + (zp : ℝ)) : ℝ) - (x / s + (zp : ℝ))| ≤ s * (1 / 2) :=
      mul_le_mul_of_nonneg_left hround hs.le
    _ = s / 2 := by ring

/-- Range enclosure for affine quantization (Eq. `eq:uniformq`): any `x ∈ [xMin, xMax]` maps to
an integer in `[0, 2^n]` (where the upper endpoint `2^n` can be reached only on half-integer
zero-point ties prior to clamping). -/
theorem affineQuantize_mem_range {n : ℕ} (hn : 1 ≤ n) {xMin xMax x : ℝ}
    (hlt : xMin < xMax) (hlo : xMin ≤ x) (hhi : x ≤ xMax) :
    0 ≤ affineQuantize (affineScale n xMin xMax)
          (affineZeroPoint (affineScale n xMin xMax) xMin) x ∧
      affineQuantize (affineScale n xMin xMax)
          (affineZeroPoint (affineScale n xMin xMax) xMin) x ≤ (2 : ℤ) ^ n := by
  set s := affineScale n xMin xMax
  set zp := affineZeroPoint s xMin
  have hs : 0 < s := affineScale_pos hn hlt
  have hzp : |(zp : ℝ) - (-xMin / s)| ≤ 1 / 2 := by
    simpa [zp, affineZeroPoint, abs_sub_comm] using abs_sub_round (-xMin / s)
  have hzp_lo : -(1 / 2 : ℝ) ≤ (zp : ℝ) + xMin / s := by
    have h1 := (abs_le.mp hzp).1
    linarith [neg_div s xMin]
  have hzp_hi : (zp : ℝ) + xMin / s ≤ 1 / 2 := by
    have h2 := (abs_le.mp hzp).2
    linarith [neg_div s xMin]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by
    have h1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
    linarith
  have hspan : (xMax - xMin) / s = (2 : ℝ) ^ n - 1 := by
    simp only [s, affineScale]
    have hdiff : xMax - xMin ≠ 0 := (sub_pos.mpr hlt).ne'
    field_simp [hdiff, hpow_pos.ne']
  have hfrac_lo : 0 ≤ (x - xMin) / s := div_nonneg (sub_nonneg.mpr hlo) hs.le
  have hfrac_hi : (x - xMin) / s ≤ (2 : ℝ) ^ n - 1 := by
    rw [← hspan]
    exact div_le_div_of_nonneg_right (sub_le_sub_right hhi xMin) hs.le
  have harg : x / s + (zp : ℝ) = (x - xMin) / s + ((zp : ℝ) + xMin / s) := by ring
  rw [affineQuantize, round_eq, harg]
  constructor
  · exact Int.floor_nonneg.mpr (by linarith)
  · have hlt_succ : (x - xMin) / s + ((zp : ℝ) + xMin / s) + 1 / 2 < ((2 : ℤ) ^ n : ℝ) + 1 := by
      push_cast
      linarith
    have hfloor_lt :
        ⌊(x - xMin) / s + ((zp : ℝ) + xMin / s) + 1 / 2⌋ < (2 : ℤ) ^ n + 1 := by
      exact Int.floor_lt.mpr (by push_cast; exact hlt_succ)
    omega

/-- In unsigned affine quantization (Eq. `eq:uniformq`), a symmetric interval `[-M, M]` yields
unsigned zero-point `2^(n-1)` rather than `0`, explaining why symmetric zero-point `zp = 0` in
`main.tex:218` uses signed integer representation. -/
theorem affineZeroPoint_symmetric_unsigned {n : ℕ} (hn : 1 ≤ n) {M : ℝ} (hM : 0 < M) :
    affineZeroPoint (affineScale n (-M) M) (-M) = (2 : ℤ) ^ (n - 1) := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by
    have h1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
    linarith
  have hratio : -(-M) / affineScale n (-M) M = ((2 : ℝ) ^ n - 1) / 2 := by
    rw [affineScale]
    field_simp [hM.ne', hpow_pos.ne']
    ring
  rw [affineZeroPoint, hratio, round_eq]
  have hhalf : ((2 : ℝ) ^ n - 1) / 2 + 1 / 2 = (((2 : ℤ) ^ (n - 1) : ℤ) : ℝ) := by
    have h2 : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    push_cast
    linarith
  rw [hhalf, Int.floor_intCast]

/-! ### Inner Product Expansion & Symmetric Quantization (`main.tex:202-218`) -/

/-- Exact four-term expansion of the inner product of affine-dequantized vectors
(`main.tex:203-216`):
`∑ s_x(x_q^{(i)} - zp_x) · s_w(w_q^{(i)} - zp_w)` equals `s_x s_w` times
`∑ x_q^{(i)} w_q^{(i)} - zp_w ∑ x_q^{(i)} - zp_x ∑ w_q^{(i)} + K · zp_x zp_w`. -/
theorem affine_dotProduct_expansion {ι : Type*} [Fintype ι]
    (sX sW : ℝ) (zpX zpW : ℤ) (xQ wQ : ι → ℤ) :
    (∑ i : ι, affineDequantize sX zpX (xQ i) * affineDequantize sW zpW (wQ i)) =
      sX * sW * (((∑ i : ι, xQ i * wQ i : ℤ) : ℝ) -
        (zpW : ℝ) * ((∑ i : ι, xQ i : ℤ) : ℝ) -
        (zpX : ℝ) * ((∑ i : ι, wQ i : ℤ) : ℝ) +
        (Fintype.card ι : ℝ) * (zpX : ℝ) * (zpW : ℝ)) := by
  have hterm : ∀ i : ι,
      affineDequantize sX zpX (xQ i) * affineDequantize sW zpW (wQ i) =
        sX * sW * ((xQ i : ℝ) * (wQ i : ℝ) - (zpW : ℝ) * (xQ i : ℝ) -
          (zpX : ℝ) * (wQ i : ℝ) + (zpX : ℝ) * (zpW : ℝ)) := by
    intro i
    simp only [affineDequantize]
    ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  push_cast
  ring

/-- Symmetric quantization (`zp_x = zp_w = 0`) eliminates all three offset terms, reducing the
dequantized inner product to `s_x s_w ∑ x_q^{(i)} w_q^{(i)}` (`main.tex:218`). -/
theorem symmetric_dotProduct_eq {ι : Type*} [Fintype ι]
    (sX sW : ℝ) (xQ wQ : ι → ℤ) :
    (∑ i : ι, symDequantize sX (xQ i) * symDequantize sW (wQ i)) =
      sX * sW * ((∑ i : ι, xQ i * wQ i : ℤ) : ℝ) := by
  have h := affine_dotProduct_expansion sX sW 0 0 xQ wQ
  simpa [symDequantize] using h

/-- Per-entry rounding error of symmetric quantization is at most `s / 2`. -/
theorem symQuantize_dequantize_error {s : ℝ} (hs : 0 < s) (x : ℝ) :
    |symDequantize s (symQuantize s x) - x| ≤ s / 2 :=
  affineQuantize_dequantize_error hs 0 x

/-- End-to-end approximation error bound for a symmetrically quantized inner product
(`main.tex:202-218`): if `|x_i| ≤ B_x` and `|w_i| ≤ B_w`, the discrepancy between the
dequantized quantized dot product and the real inner product is at most
`K · ((s_x / 2) B_w + B_x (s_w / 2) + s_x s_w / 4)`. -/
theorem symQuantize_dotProduct_error {ι : Type*} [Fintype ι]
    {sX sW Bx Bw : ℝ} (hsX : 0 < sX) (hsW : 0 < sW)
    (x w : ι → ℝ) (hx : ∀ i, |x i| ≤ Bx) (hw : ∀ i, |w i| ≤ Bw) :
    |(∑ i : ι, symDequantize sX (symQuantize sX (x i)) *
        symDequantize sW (symQuantize sW (w i))) - ∑ i : ι, x i * w i| ≤
      (Fintype.card ι : ℝ) * (sX / 2 * Bw + Bx * (sW / 2) + sX * sW / 4) := by
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ i : ι, (symDequantize sX (symQuantize sX (x i)) *
        symDequantize sW (symQuantize sW (w i)) - x i * w i)|
      ≤ ∑ i : ι, |symDequantize sX (symQuantize sX (x i)) *
          symDequantize sW (symQuantize sW (w i)) - x i * w i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, (sX / 2 * Bw + Bx * (sW / 2) + sX * sW / 4) := by
        refine Finset.sum_le_sum fun i _ => ?_
        set δx := symDequantize sX (symQuantize sX (x i)) - x i
        set δw := symDequantize sW (symQuantize sW (w i)) - w i
        have hδx : |δx| ≤ sX / 2 := symQuantize_dequantize_error hsX (x i)
        have hδw : |δw| ≤ sW / 2 := symQuantize_dequantize_error hsW (w i)
        have hid :
            symDequantize sX (symQuantize sX (x i)) *
              symDequantize sW (symQuantize sW (w i)) - x i * w i =
              δx * w i + x i * δw + δx * δw := by
          simp only [δx, δw]
          ring
        rw [hid]
        have h1 : |δx * w i| ≤ sX / 2 * Bw := by
          rw [abs_mul]
          exact mul_le_mul hδx (hw i) (abs_nonneg _) (by positivity)
        have h2 : |x i * δw| ≤ Bx * (sW / 2) := by
          rw [abs_mul]
          exact mul_le_mul (hx i) hδw (abs_nonneg _)
            ((abs_nonneg (x i)).trans (hx i))
        have h3 : |δx * δw| ≤ sX * sW / 4 := by
          rw [abs_mul]
          calc
            |δx| * |δw| ≤ (sX / 2) * (sW / 2) :=
              mul_le_mul hδx hδw (abs_nonneg _) (by positivity)
            _ = sX * sW / 4 := by ring
        calc
          |δx * w i + x i * δw + δx * δw|
            ≤ |δx * w i + x i * δw| + |δx * δw| := abs_add_le _ _
          _ ≤ (|δx * w i| + |x i * δw|) + |δx * δw| := add_le_add (abs_add_le _ _) le_rfl
          _ ≤ sX / 2 * Bw + Bx * (sW / 2) + sX * sW / 4 := by linarith
    _ = (Fintype.card ι : ℝ) * (sX / 2 * Bw + Bx * (sW / 2) + sX * sW / 4) := by
        simp

end Papers.arxiv_2505_07329
