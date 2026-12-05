module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal O. Vontobel, "Understanding the
   ratio of the partition sum to its Bethe approximation via double covers", arXiv:2509.19910
   (v1), https://arxiv.org/abs/2509.19910. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19910.LoopCalculus

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Double-Cover Transform of the Loop-Calculus Transform (Section V-D & Appendix C)

This module formalizes Section V-D and Appendix C of Pascal O. Vontobel,
*Understanding the Ratio of the Partition Sum to its Bethe Approximation via Double Covers*
(`arXiv:2509.19910v1`):

- **Appendix C $4 \times 4 \times 4$ DCT Arrays (`AppendixCArrays`)**: the general double-cover
  transform array $\mathbf{T}_{\hat{f}}$ for a ternary binary-alphabet local function $f$, its
  orthogonal change-of-basis characterization in the Bell basis
  $\{(0,0), \hat{0}, \hat{1}, (1,1)\}$, and the five successive specializations culminating in
  `dctLCTPotential θ` for $f_0^{\mathrm{LCT}}$ with $\alpha = (2 + 6\theta)/\sqrt{8}$ and
  $\beta = (2 - 2\theta)/\sqrt{8}$.
- **Exact Second-Moment Identity (`DoubleCoverNFG`)**: construction of the double-cover
  transformed NFG $\mathcal{N}_{\mathrm{LCT,DCT}}$ on the $4$-ary alphabet
  $\{(0,0), (0,1), (1,0), (1,1)\}$ and proof that
  $$\bigl(Z_{\mathrm{B},2}(\mathcal{N})\bigr)^2 = Z(\mathcal{N}_{\mathrm{LCT,DCT}}).$$
- **$(0,1)$-Cycle Subseries & Ratio Bound (`DCTLoopSeriesAndRatio`)**: exact bijection between
  $(0,1)$-configurations in $\mathcal{N}_{\mathrm{LCT,DCT}}$ and codewords of
  $\mathcal{C}_{\mathrm{LCT}}$ preserving normalized weights
  $g_{\mathrm{LCT,DCT}}(\hat{\mathbf{a}})/Z_{\mathrm{B}}(\mathcal{N})^2 =
  g_{\mathrm{LCT}}(\mathbf{a})/Z_{\mathrm{B}}(\mathcal{N})$, together with the inequality
  $\rho(\mathcal{N}) \le 1$ for $1/5 \le \theta \le 1$.
-/

open scoped BigOperators

namespace Papers.arxiv_2509_19910

@[expose] public section

section AppendixCArrays

/-! ### Appendix C: $4 \times 4 \times 4$ Double-Cover Transform Arrays -/

/-- Auxiliary constructor for a $3$-tuple indexed by `Fin 3`. -/
def mkFin3 {α : Type*} (a b c : α) : Fin 3 → α
  | 0 => a
  | 1 => b
  | 2 => c

/-- Orthogonal $4 \times 4$ change-of-basis matrix $U$ between the standard product basis
$\{(0,0), (0,1), (1,0), (1,1)\}$ and the double-cover Bell basis
$\{(0,0), \hat{0}, \hat{1}, (1,1)\}$ where $\hat{0} = \frac{1}{\sqrt{2}}((0,1) + (1,0))$ and
$\hat{1} = \frac{1}{\sqrt{2}}((0,1) - (1,0))$ (Appendix C). -/
noncomputable def dctBasisMatrix : (Bool × Bool) → (Bool × Bool) → ℝ
  | (false, false), (false, false) => 1
  | (false, true), (false, true) => 1 / Real.sqrt 2
  | (false, true), (true, false) => 1 / Real.sqrt 2
  | (true, false), (false, true) => 1 / Real.sqrt 2
  | (true, false), (true, false) => -(1 / Real.sqrt 2)
  | (true, true), (true, true) => 1
  | _, _ => 0

/-- General $4 \times 4 \times 4$ double-cover transform array $\mathbf{T}_{\hat{f}}$
for an arbitrary ternary function $t : (\mathrm{Fin}\ 3 \to \mathrm{Bool}) \to \mathbb{R}$
(Appendix C, first $4 \times 4 \times 4$ array). -/
noncomputable def dctArrayGeneral (t : (Fin 3 → Bool) → ℝ)
    (x₀ x₁ x₂ : Bool × Bool) : ℝ :=
  let t000 := t (mkFin3 false false false)
  let t001 := t (mkFin3 false false true)
  let t010 := t (mkFin3 false true false)
  let t011 := t (mkFin3 false true true)
  let t100 := t (mkFin3 true false false)
  let t101 := t (mkFin3 true false true)
  let t110 := t (mkFin3 true true false)
  let t111 := t (mkFin3 true true true)
  let permA3_0 := t000 * t110 + t010 * t100
  let detA3_0 := t000 * t110 - t010 * t100
  let permA3_1 := t001 * t111 + t011 * t101
  let detA3_1 := t001 * t111 - t011 * t101
  let permA1_0 := t000 * t011 + t001 * t010
  let detA1_0 := t000 * t011 - t001 * t010
  let permA1_1 := t100 * t111 + t101 * t110
  let detA1_1 := t100 * t111 - t101 * t110
  let permA2_0 := t000 * t101 + t001 * t100
  let detA2_0 := t000 * t101 - t001 * t100
  let permA2_1 := t010 * t111 + t011 * t110
  let detA2_1 := t010 * t111 - t011 * t110
  let γ := 1 / Real.sqrt 2
  let fhat000 := γ * (t000 * t111 + t100 * t011 + t010 * t101 + t001 * t110)
  let fhat101 := γ * (t000 * t111 - t100 * t011 + t010 * t101 - t001 * t110)
  let fhat011 := γ * (t000 * t111 + t100 * t011 - t010 * t101 - t001 * t110)
  let fhat110 := γ * (t000 * t111 - t100 * t011 - t010 * t101 + t001 * t110)
  match x₂, x₀, x₁ with
  -- Slice x₂ = (0, 0)
  | (false, false), (false, false), (false, false) => t000 * t000
  | (false, false), (false, false), (false, true) => Real.sqrt 2 * t000 * t010
  | (false, false), (false, false), (true, true) => t010 * t010
  | (false, false), (false, true), (false, false) => Real.sqrt 2 * t000 * t100
  | (false, false), (false, true), (false, true) => permA3_0
  | (false, false), (false, true), (true, true) => Real.sqrt 2 * t010 * t110
  | (false, false), (true, false), (true, false) => detA3_0
  | (false, false), (true, true), (false, false) => t100 * t100
  | (false, false), (true, true), (false, true) => Real.sqrt 2 * t100 * t110
  | (false, false), (true, true), (true, true) => t110 * t110
  -- Slice x₂ = (0, 1)
  | (false, true), (false, false), (false, false) => Real.sqrt 2 * t000 * t001
  | (false, true), (false, false), (false, true) => permA1_0
  | (false, true), (false, false), (true, true) => Real.sqrt 2 * t010 * t011
  | (false, true), (false, true), (false, false) => permA2_0
  | (false, true), (false, true), (false, true) => fhat000
  | (false, true), (false, true), (true, true) => permA2_1
  | (false, true), (true, false), (true, false) => fhat110
  | (false, true), (true, true), (false, false) => Real.sqrt 2 * t100 * t101
  | (false, true), (true, true), (false, true) => permA1_1
  | (false, true), (true, true), (true, true) => Real.sqrt 2 * t110 * t111
  -- Slice x₂ = (1, 0)
  | (true, false), (false, false), (true, false) => detA1_0
  | (true, false), (false, true), (true, false) => fhat011
  | (true, false), (true, false), (false, false) => detA2_0
  | (true, false), (true, false), (false, true) => fhat101
  | (true, false), (true, false), (true, true) => detA2_1
  | (true, false), (true, true), (true, false) => detA1_1
  -- Slice x₂ = (1, 1)
  | (true, true), (false, false), (false, false) => t001 * t001
  | (true, true), (false, false), (false, true) => Real.sqrt 2 * t001 * t011
  | (true, true), (false, false), (true, true) => t011 * t011
  | (true, true), (false, true), (false, false) => Real.sqrt 2 * t001 * t101
  | (true, true), (false, true), (false, true) => permA3_1
  | (true, true), (false, true), (true, true) => Real.sqrt 2 * t011 * t111
  | (true, true), (true, false), (true, false) => detA3_1
  | (true, true), (true, true), (false, false) => t101 * t101
  | (true, true), (true, true), (false, true) => Real.sqrt 2 * t101 * t111
  | (true, true), (true, true), (true, true) => t111 * t111
  | _, _, _ => 0

private theorem inv_sqrt2_mul_inv_sqrt2 :
    (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  field_simp [hpos.ne']
  linarith

/-- Orthogonality of the Bell-basis change-of-basis matrix $U$ ($U U^T = I_4$, Appendix C). -/
theorem dctBasisMatrix_orthogonal (x y : Bool × Bool) :
    (∑ p : Bool × Bool, dctBasisMatrix x p * dctBasisMatrix y p) =
      if x = y then 1 else 0 := by
  have hhalf : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := inv_sqrt2_mul_inv_sqrt2
  rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;>
    · simp only [Fintype.sum_prod_type, Fintype.sum_bool, dctBasisMatrix,
        zero_mul, mul_zero, add_zero, zero_add, mul_one, neg_mul, mul_neg,
        neg_neg, hhalf]
      norm_num

/-- Basis-transformation identity for `dctArrayGeneral`: every entry of $\mathbf{T}_{\hat{f}}$
equals the $(U \otimes U \otimes U)$-transform of the two-sheet product potential
$t(a_0, a_1, a_2) \, t(a'_0, a'_1, a'_2)$. -/
theorem dctArrayGeneral_eq_basisTransform (t : (Fin 3 → Bool) → ℝ)
    (x₀ x₁ x₂ : Bool × Bool) :
    dctArrayGeneral t x₀ x₁ x₂ =
      ∑ p₀ : Bool × Bool, ∑ p₁ : Bool × Bool, ∑ p₂ : Bool × Bool,
        dctBasisMatrix x₀ p₀ * dctBasisMatrix x₁ p₁ * dctBasisMatrix x₂ p₂ *
          t (mkFin3 p₀.1 p₁.1 p₂.1) * t (mkFin3 p₀.2 p₁.2 p₂.2) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcube : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    rw [pow_succ, hsq]
  have hinv : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    have hpos : (Real.sqrt 2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hpos]
    linarith [hsq]
  rcases x₂ with ⟨_ | _, _ | _⟩ <;>
    rcases x₀ with ⟨_ | _, _ | _⟩ <;>
    rcases x₁ with ⟨_ | _, _ | _⟩ <;>
    simp only [dctArrayGeneral, Fintype.sum_prod_type, Fintype.sum_bool,
        dctBasisMatrix, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one,
        neg_mul, mul_neg] <;>
      ring_nf <;>
      simp only [hinv] <;>
      ring_nf <;>
      simp only [hsq, hcube] <;>
      ring

/-- Second $4 \times 4 \times 4$ array of Appendix C: specialization of `dctArrayGeneral`
when $t(1,0,0) = t(0,1,0) = t(0,0,1) = 0$ (as holds for any LCT local function). -/
noncomputable def dctArrayLCTGeneral (t : (Fin 3 → Bool) → ℝ)
    (x₀ x₁ x₂ : Bool × Bool) : ℝ :=
  let t000 := t (mkFin3 false false false)
  let t011 := t (mkFin3 false true true)
  let t101 := t (mkFin3 true false true)
  let t110 := t (mkFin3 true true false)
  let t111 := t (mkFin3 true true true)
  let γ := 1 / Real.sqrt 2
  match x₂, x₀, x₁ with
  -- Slice x₂ = (0, 0)
  | (false, false), (false, false), (false, false) => t000 * t000
  | (false, false), (false, true), (false, true) => t000 * t110
  | (false, false), (true, false), (true, false) => t000 * t110
  | (false, false), (true, true), (true, true) => t110 * t110
  -- Slice x₂ = (0, 1)
  | (false, true), (false, false), (false, true) => t000 * t011
  | (false, true), (false, true), (false, false) => t000 * t101
  | (false, true), (false, true), (false, true) => γ * (t000 * t111)
  | (false, true), (false, true), (true, true) => t011 * t110
  | (false, true), (true, false), (true, false) => γ * (t000 * t111)
  | (false, true), (true, true), (false, true) => t101 * t110
  | (false, true), (true, true), (true, true) => Real.sqrt 2 * t110 * t111
  -- Slice x₂ = (1, 0)
  | (true, false), (false, false), (true, false) => t000 * t011
  | (true, false), (false, true), (true, false) => γ * (t000 * t111)
  | (true, false), (true, false), (false, false) => t000 * t101
  | (true, false), (true, false), (false, true) => γ * (t000 * t111)
  | (true, false), (true, false), (true, true) => -(t011 * t110)
  | (true, false), (true, true), (true, false) => -(t101 * t110)
  -- Slice x₂ = (1, 1)
  | (true, true), (false, false), (true, true) => t011 * t011
  | (true, true), (false, true), (false, true) => t011 * t101
  | (true, true), (false, true), (true, true) => Real.sqrt 2 * t011 * t111
  | (true, true), (true, false), (true, false) => -(t011 * t101)
  | (true, true), (true, true), (false, false) => t101 * t101
  | (true, true), (true, true), (false, true) => Real.sqrt 2 * t101 * t111
  | (true, true), (true, true), (true, true) => t111 * t111
  | _, _, _ => 0

/-- Appendix C reduction from Array 1 to Array 2 when $t_{100} = t_{010} = t_{001} = 0$. -/
theorem dctArrayGeneral_of_lctZeroes {t : (Fin 3 → Bool) → ℝ}
    (h100 : t (mkFin3 true false false) = 0)
    (h010 : t (mkFin3 false true false) = 0)
    (h001 : t (mkFin3 false false true) = 0)
    (x₀ x₁ x₂ : Bool × Bool) :
    dctArrayGeneral t x₀ x₁ x₂ = dctArrayLCTGeneral t x₀ x₁ x₂ := by
  rcases x₂ with ⟨_ | _, _ | _⟩ <;>
    rcases x₀ with ⟨_ | _, _ | _⟩ <;>
    rcases x₁ with ⟨_ | _, _ | _⟩ <;>
    simp only [dctArrayGeneral, dctArrayLCTGeneral, h100, h010, h001, zero_mul, mul_zero,
      add_zero, zero_add, sub_zero, zero_sub]

/-- Third $4 \times 4 \times 4$ array of Appendix C: obtained from `dctArrayLCTGeneral` by
setting entries with any argument equal to $(1, 0)$ ($\hat{1}$) to zero, since $(1, 0)$ does
not appear in the calculation of $Z_{\mathrm{B},2}(\mathcal{N})$. -/
noncomputable def dctArrayReducedGeneral (t : (Fin 3 → Bool) → ℝ)
    (x₀ x₁ x₂ : Bool × Bool) : ℝ :=
  if x₀ = (true, false) ∨ x₁ = (true, false) ∨ x₂ = (true, false) then 0
  else dctArrayLCTGeneral t x₀ x₁ x₂

/-- Specialized $4 \times 4 \times 4$ DCT local potential $\hat{f}_0^{\mathrm{LCT}}$ for
$f_0^{\mathrm{LCT}}$ with $\alpha = \frac{2 + 6\theta}{\sqrt{8}}$ and
$\beta = \frac{2 - 2\theta}{\sqrt{8}}$ (Appendix C, final $4 \times 4 \times 4$ array). -/
noncomputable def dctLCTPotential (θ : ℝ) (y : Fin 3 → Bool × Bool) : ℝ :=
  let α := (2 + 6 * θ) / Real.sqrt 8
  let β := (2 - 2 * θ) / Real.sqrt 8
  match y 0, y 1, y 2 with
  | (false, false), (false, false), (false, false) => α * α
  | (false, false), (false, true), (false, true) => α * β
  | (false, true), (false, false), (false, true) => α * β
  | (false, true), (false, true), (false, false) => α * β
  | (false, false), (true, true), (true, true) => β * β
  | (true, true), (false, false), (true, true) => β * β
  | (true, true), (true, true), (false, false) => β * β
  | (false, true), (false, true), (true, true) => β * β
  | (false, true), (true, true), (false, true) => β * β
  | (true, true), (false, true), (false, true) => β * β
  | _, _, _ => 0

/-- Fourth $4 \times 4 \times 4$ array of Appendix C: specialization of `dctArrayLCTGeneral`
when $t(1,1,1) = 0$ (in addition to $t(1,0,0) = t(0,1,0) = t(0,0,1) = 0$). -/
noncomputable def dctArrayLCTZero111 (t : (Fin 3 → Bool) → ℝ)
    (x₀ x₁ x₂ : Bool × Bool) : ℝ :=
  let t000 := t (mkFin3 false false false)
  let t011 := t (mkFin3 false true true)
  let t101 := t (mkFin3 true false true)
  let t110 := t (mkFin3 true true false)
  match x₂, x₀, x₁ with
  -- Slice x₂ = (0, 0)
  | (false, false), (false, false), (false, false) => t000 * t000
  | (false, false), (false, true), (false, true) => t000 * t110
  | (false, false), (true, false), (true, false) => t000 * t110
  | (false, false), (true, true), (true, true) => t110 * t110
  -- Slice x₂ = (0, 1)
  | (false, true), (false, false), (false, true) => t000 * t011
  | (false, true), (false, true), (false, false) => t000 * t101
  | (false, true), (false, true), (true, true) => t011 * t110
  | (false, true), (true, true), (false, true) => t101 * t110
  -- Slice x₂ = (1, 0)
  | (true, false), (false, false), (true, false) => t000 * t011
  | (true, false), (true, false), (false, false) => t000 * t101
  | (true, false), (true, false), (true, true) => -(t011 * t110)
  | (true, false), (true, true), (true, false) => -(t101 * t110)
  -- Slice x₂ = (1, 1)
  | (true, true), (false, false), (true, true) => t011 * t011
  | (true, true), (false, true), (false, true) => t011 * t101
  | (true, true), (true, false), (true, false) => -(t011 * t101)
  | (true, true), (true, true), (false, false) => t101 * t101
  | _, _, _ => 0

/-- Appendix C reduction from Array 2 to Array 4 when $t_{111} = 0$. -/
theorem dctArrayLCTGeneral_of_t111_zero {t : (Fin 3 → Bool) → ℝ}
    (h111 : t (mkFin3 true true true) = 0)
    (x₀ x₁ x₂ : Bool × Bool) :
    dctArrayLCTGeneral t x₀ x₁ x₂ = dctArrayLCTZero111 t x₀ x₁ x₂ := by
  rcases x₂ with ⟨_ | _, _ | _⟩ <;>
    rcases x₀ with ⟨_ | _, _ | _⟩ <;>
    rcases x₁ with ⟨_ | _, _ | _⟩ <;>
    simp only [dctArrayLCTGeneral, dctArrayLCTZero111, h111, mul_zero]

/-- Fifth $4 \times 4 \times 4$ array of Appendix C: obtained from `dctArrayLCTZero111` by
setting entries with any argument equal to $(1, 0)$ ($\hat{1}$) to zero. -/
noncomputable def dctArrayReducedZero111 (t : (Fin 3 → Bool) → ℝ)
    (x₀ x₁ x₂ : Bool × Bool) : ℝ :=
  let t000 := t (mkFin3 false false false)
  let t011 := t (mkFin3 false true true)
  let t101 := t (mkFin3 true false true)
  let t110 := t (mkFin3 true true false)
  match x₂, x₀, x₁ with
  -- Slice x₂ = (0, 0)
  | (false, false), (false, false), (false, false) => t000 * t000
  | (false, false), (false, true), (false, true) => t000 * t110
  | (false, false), (true, true), (true, true) => t110 * t110
  -- Slice x₂ = (0, 1)
  | (false, true), (false, false), (false, true) => t000 * t011
  | (false, true), (false, true), (false, false) => t000 * t101
  | (false, true), (false, true), (true, true) => t011 * t110
  | (false, true), (true, true), (false, true) => t101 * t110
  -- Slice x₂ = (1, 1)
  | (true, true), (false, false), (true, true) => t011 * t011
  | (true, true), (false, true), (false, true) => t011 * t101
  | (true, true), (true, true), (false, false) => t101 * t101
  | _, _, _ => 0

/-- Appendix C reduction from Array 3 to Array 5 when $t_{111} = 0$. -/
theorem dctArrayReducedGeneral_of_t111_zero {t : (Fin 3 → Bool) → ℝ}
    (h111 : t (mkFin3 true true true) = 0)
    (x₀ x₁ x₂ : Bool × Bool) :
    dctArrayReducedGeneral t x₀ x₁ x₂ = dctArrayReducedZero111 t x₀ x₁ x₂ := by
  rw [dctArrayReducedGeneral, dctArrayLCTGeneral_of_t111_zero h111]
  rcases x₂ with ⟨_ | _, _ | _⟩ <;>
    rcases x₀ with ⟨_ | _, _ | _⟩ <;>
    rcases x₁ with ⟨_ | _, _ | _⟩ <;>
    simp [dctArrayReducedZero111, dctArrayLCTZero111]

/-- Appendix C specialization: the $(1, 0)$-reduced double-cover transform of
`ternaryPotentialLCT θ` equals `dctLCTPotential θ` across all $64$ entries. -/
theorem dctArrayReducedGeneral_ternaryPotentialLCT_eq (θ : ℝ) (y : Fin 3 → Bool × Bool) :
    dctArrayReducedGeneral (ternaryPotentialLCT θ) (y 0) (y 1) (y 2) =
      dctLCTPotential θ y := by
  rcases hy2 : y 2 with ⟨_ | _, _ | _⟩ <;>
    rcases hy0 : y 0 with ⟨_ | _, _ | _⟩ <;>
    rcases hy1 : y 1 with ⟨_ | _, _ | _⟩ <;>
    · simp only [dctArrayReducedGeneral, dctArrayLCTGeneral, dctLCTPotential,
        ternaryPotentialLCT_def, mkFin3, hy0, hy1, hy2]
      norm_num

end AppendixCArrays

section DoubleCoverNFG

/-! ### Double-Cover Transformed NFG $\mathcal{N}_{\mathrm{LCT,DCT}}$ and
$(Z_{\mathrm{B},2}(\mathcal{N}))^2 = Z(\mathcal{N}_{\mathrm{LCT,DCT}})$ -/

/-- The double-cover transformed normal factor graph $\mathcal{N}_{\mathrm{LCT,DCT}}$ on the
$4$-ary edge alphabet $\mathrm{Bool} \times \mathrm{Bool} \cong \{(0,0), (0,1), (1,0), (1,1)\}$
(Section V-D). -/
noncomputable def dctLCTNFG {F E : Type*} (N : NormalFactorGraph F Empty E Bool) (θ : ℝ) :
    NormalFactorGraph F Empty E (Bool × Bool) where
  arity := N.arity
  potential f x := dctLCTPotential θ (fun i : Fin 3 ↦
    if h : i.1 < N.arity f then x ⟨i.1, h⟩ else (false, false))
  halfAttach := N.halfAttach
  fullAttach := N.fullAttach
  portEquiv := N.portEquiv
  portEquiv_halfAttach := N.portEquiv_halfAttach
  portEquiv_fullAttach := N.portEquiv_fullAttach

private noncomputable def dctReducedBasis (x p : Bool × Bool) : ℝ :=
  if x = (true, false) then 0 else dctBasisMatrix x p

private theorem dctArrayReducedGeneral_eq_reducedBasis (t : (Fin 3 → Bool) → ℝ)
    (h100 : t (mkFin3 true false false) = 0)
    (h010 : t (mkFin3 false true false) = 0)
    (h001 : t (mkFin3 false false true) = 0)
    (x₀ x₁ x₂ : Bool × Bool) :
    dctArrayReducedGeneral t x₀ x₁ x₂ =
      ∑ p₀ : Bool × Bool, ∑ p₁ : Bool × Bool, ∑ p₂ : Bool × Bool,
        dctReducedBasis x₀ p₀ * dctReducedBasis x₁ p₁ * dctReducedBasis x₂ p₂ *
          t (mkFin3 p₀.1 p₁.1 p₂.1) * t (mkFin3 p₀.2 p₁.2 p₂.2) := by
  by_cases hx : x₀ = (true, false) ∨ x₁ = (true, false) ∨ x₂ = (true, false)
  · have hzero : dctArrayReducedGeneral t x₀ x₁ x₂ = 0 :=
      ite_eq_left_iff.mpr fun h ↦ absurd hx h
    rw [hzero]
    symm
    refine Finset.sum_eq_zero fun p₀ _ ↦ Finset.sum_eq_zero fun p₁ _ ↦
      Finset.sum_eq_zero fun p₂ _ ↦ ?_
    rcases hx with rfl | rfl | rfl <;> simp [dctReducedBasis]
  · have hnot : ¬ (x₀ = (true, false) ∨ x₁ = (true, false) ∨ x₂ = (true, false)) := hx
    push Not at hx
    rcases hx with ⟨hx₀, hx₁, hx₂⟩
    simp only [dctArrayReducedGeneral, ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
      dctReducedBasis, ite_eq_right_iff.mpr fun h ↦ absurd h hx₀,
      ite_eq_right_iff.mpr fun h ↦ absurd h hx₁,
      ite_eq_right_iff.mpr fun h ↦ absurd h hx₂]
    rw [← dctArrayGeneral_of_lctZeroes h100 h010 h001, dctArrayGeneral_eq_basisTransform]

private theorem edge_swap_avg_eq_dctReducedBasis (p q : Bool × Bool) :
    ((if p = q then (1 : ℝ) else 0) + (if p = q.swap then 1 else 0)) / 2 =
      ∑ x : Bool × Bool, dctReducedBasis x p * dctReducedBasis x q := by
  have hhalf : (1 / 2 : ℝ) = (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ := by
    simpa only [one_div] using inv_sqrt2_mul_inv_sqrt2.symm
  rcases p with ⟨_ | _, _ | _⟩ <;> rcases q with ⟨_ | _, _ | _⟩ <;>
    · simp only [Fintype.sum_prod_type, Fintype.sum_bool, dctReducedBasis, dctBasisMatrix,
        Prod.swap]
      simp [hhalf.symm]

private def closeEmptyProd {F' E' : Type*}
    (G : NormalFactorGraph F' (Empty × Fin 2) E' Bool) :
    NormalFactorGraph F' Empty E' Bool where
  arity := G.arity
  potential := G.potential
  halfAttach h := Empty.elim h
  fullAttach := G.fullAttach
  portEquiv := G.portEquiv.trans
    (Equiv.sumCongr
      { toFun := fun p ↦ Empty.elim p.1
        invFun := fun h ↦ Empty.elim h
        left_inv := fun p ↦ Empty.elim p.1
        right_inv := fun h ↦ Empty.elim h }
      (Equiv.refl _))
  portEquiv_halfAttach h := Empty.elim h
  portEquiv_fullAttach e b := by
    simp [Equiv.trans_apply, G.portEquiv_fullAttach]

private theorem closeEmptyProd_partitionSum {F' E' : Type*} [Fintype F'] [Fintype E']
    [DecidableEq E'] (G : NormalFactorGraph F' (Empty × Fin 2) E' Bool) :
    (closeEmptyProd G).partitionSum = G.partitionSum := by
  classical
  let eHalf : Empty ≃ Empty × Fin 2 :=
    { toFun := fun h ↦ Empty.elim h
      invFun := fun p ↦ Empty.elim p.1
      left_inv := fun h ↦ Empty.elim h
      right_inv := fun p ↦ Empty.elim p.1 }
  let eDom : (Empty ⊕ E') ≃ ((Empty × Fin 2) ⊕ E') :=
    Equiv.sumCongr eHalf (Equiv.refl E')
  refine Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ ↦ Bool) eDom) _ _ fun a ↦ ?_
  simp only [NormalFactorGraph.globalFun]
  refine Finset.prod_congr rfl fun f _ ↦ ?_
  congr 1
  funext i
  obtain ⟨p | eb, hq⟩ : ∃ q, G.portEquiv ⟨f, i⟩ = q := ⟨_, rfl⟩
  · exact Empty.elim p.1
  · dsimp only [NormalFactorGraph.localConfig, NormalFactorGraph.edgeOfPort,
      Equiv.piCongrLeft'_apply, closeEmptyProd]
    rw [Equiv.trans_apply, hq]
    rfl

/-- Fundamental identity of Section V-D: for any $(2,3)$-regular closed NFG $\mathcal{N}$
with ternary potential `ternaryLogSupermodularPotential θ` ($\theta > 0$),
$$\bigl(Z_{\mathrm{B},2}(\mathcal{N})\bigr)^2 = Z(\mathcal{N}_{\mathrm{LCT,DCT}}).$$ -/
theorem sq_degreeTwoBethePartitionSum_eq_partitionSum_dctLCTNFG {F E : Type*}
    [Fintype F] [Fintype E] [DecidableEq E]
    {N : NormalFactorGraph F Empty E Bool} {θ : ℝ}
    (hN : IsRegularTernaryLogSupermodularNFG N θ) (hθ : 0 < θ) :
    (N.degreeMBethePartitionSum 2) ^ 2 = (dctLCTNFG N θ).partitionSum := by
  classical
  -- Step 1: Unwrap `((∑ π, Z(N^(π))) / |P_2|) ^ (1/2) ^ 2`
  have hnonneg_sum : 0 ≤ ∑ π : NormalFactorGraph.CoverPermutation E 2,
      (N.graphCover 2 π).partitionSum := by
    refine Finset.sum_nonneg fun π _ ↦ NormalFactorGraph.partitionSum_nonneg _ fun f x ↦ ?_
    have hpot := hN.potential_eq f.1 x
    change 0 ≤ N.potential f.1 x
    rw [hpot]
    unfold ternaryLogSupermodularPotential
    split_ifs <;> linarith
  have hcard_perm : (Fintype.card (NormalFactorGraph.CoverPermutation E 2) : ℝ) =
      (2 : ℝ) ^ Fintype.card E := by
    simp [NormalFactorGraph.CoverPermutation, Fintype.card_perm, Fintype.card_fin]
  have hdeg2 : (N.degreeMBethePartitionSum 2) ^ 2 =
      (∏ _e : E, (1 / 2 : ℝ)) *
        ∑ π : NormalFactorGraph.CoverPermutation E 2, (N.graphCover 2 π).partitionSum := by
    rw [NormalFactorGraph.degreeMBethePartitionSum, ← Real.rpow_natCast, ← Real.rpow_mul
      (div_nonneg hnonneg_sum (Nat.cast_nonneg _)), hcard_perm]
    norm_num
    simp [div_eq_mul_inv, mul_comm]
  rw [hdeg2]
  -- Step 2: Apply LCT invariance `Z(N^(π)) = Z((N^(π))_LCT)` to every 2-cover
  have hlct_cov : ∀ π : NormalFactorGraph.CoverPermutation E 2,
      (N.graphCover 2 π).partitionSum =
        (lctNFG (closeEmptyProd (N.graphCover 2 π))).partitionSum := by
    intro π
    rw [← closeEmptyProd_partitionSum, ← partitionSum_lctNFG]
  simp_rw [hlct_cov]
  -- Step 3: Reindex `CoverPermutation E 2 ≃ (E → Bool)` and `Config ≃ (E → Bool × Bool)`
  let ePerm : NormalFactorGraph.CoverPermutation E 2 ≃ (E → Bool) :=
    { toFun := fun π e ↦ decide (π e 0 = 1)
      invFun := fun s e ↦ if s e then Equiv.swap 0 1 else 1
      left_inv := fun π ↦ funext fun e ↦ by
        ext x
        have hπ : π e 0 = 0 ∨ π e 0 = 1 := by
          generalize π e 0 = v
          fin_cases v
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hπ with h0 | h1
        · have h1' : π e 1 = 1 := by
            have hinj := (π e).injective
            generalize hv : π e 1 = v
            fin_cases v
            · exact absurd (hinj (hv.trans h0.symm)) (by decide)
            · rfl
          fin_cases x <;> simp [h0, h1']
        · have h0' : π e 1 = 0 := by
            have hinj := (π e).injective
            generalize hv : π e 1 = v
            fin_cases v
            · rfl
            · exact absurd (hinj (hv.trans h1.symm)) (by decide)
          fin_cases x <;> simp [h1, h0']
      right_inv := fun s ↦ funext fun e ↦ by cases hs : s e <;> simp [hs] }
  let eCfg2 : NormalFactorGraph.Config Empty (E × Fin 2) Bool ≃
      (E → Bool × Bool) :=
    { toFun := fun a e ↦ (a (Sum.inr (e, 0)), a (Sum.inr (e, 1)))
      invFun := fun p q ↦ match q with
        | Sum.inl h => Empty.elim h
        | Sum.inr (e, m) => if m = 0 then (p e).1 else (p e).2
      left_inv := fun a ↦ funext fun q ↦ by
        rcases q with h | ⟨e, m⟩
        · exact Empty.elim h
        · fin_cases m <;> rfl
      right_inv := fun p ↦ funext fun e ↦ rfl }
  -- Local potential of `lctNFG (closeEmptyProd (N.graphCover 2 (ePerm.symm s)))` at `(f, m)`
  let portPair (s : E → Bool) (p : E → Bool × Bool) (f : F) (i : Fin (N.arity f)) :
      Bool × Bool :=
    match N.portEquiv ⟨f, i⟩ with
    | Sum.inl h => Empty.elim h
    | Sum.inr (e, false) => p e
    | Sum.inr (e, true) => if s e then (p e).swap else p e
  have hcov_global : ∀ (s : E → Bool) (p : E → Bool × Bool),
      (lctNFG (closeEmptyProd (N.graphCover 2 (ePerm.symm s)))).globalFun (eCfg2.symm p) =
        ∏ f : F,
          ternaryPotentialLCT θ (fun i : Fin 3 ↦
            (portPair s p f ⟨i.1, (hN.arity_eq_three f).symm ▸ i.2⟩).1) *
          ternaryPotentialLCT θ (fun i : Fin 3 ↦
            (portPair s p f ⟨i.1, (hN.arity_eq_three f).symm ▸ i.2⟩).2) := by
    intro s p
    simp only [NormalFactorGraph.globalFun, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun f _ ↦ ?_
    rw [Fin.prod_univ_two]
    have hfarity : N.arity f = 3 := hN.arity_eq_three f
    let eIdx : Fin (N.arity f) ≃ Fin 3 := finCongr hfarity
    have hm : ∀ m : Fin 2,
        hadamardLCTPotential ((closeEmptyProd (N.graphCover 2 (ePerm.symm s))).potential (f, m))
          ((closeEmptyProd (N.graphCover 2 (ePerm.symm s))).localConfig (eCfg2.symm p) (f, m)) =
        ternaryPotentialLCT θ (fun i : Fin 3 ↦
          if m = 0 then (portPair s p f ⟨i.1, hfarity.symm ▸ i.2⟩).1
          else (portPair s p f ⟨i.1, hfarity.symm ▸ i.2⟩).2) := by
      intro m
      have hpot1 : hadamardLCTPotential
            ((closeEmptyProd (N.graphCover 2 (ePerm.symm s))).potential (f, m))
            ((closeEmptyProd (N.graphCover 2 (ePerm.symm s))).localConfig (eCfg2.symm p) (f, m)) =
          hadamardLCTPotential (ternaryLogSupermodularPotential θ) (fun i : Fin 3 ↦
            if m = 0 then (portPair s p f ⟨i.1, hfarity.symm ▸ i.2⟩).1
            else (portPair s p f ⟨i.1, hfarity.symm ▸ i.2⟩).2) := by
        simp only [hadamardLCTPotential_def, closeEmptyProd, NormalFactorGraph.graphCover]
        congr 1
        · rw [hfarity]
        · refine Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ ↦ Bool) eIdx) _ _ fun x ↦ ?_
          rw [hN.potential_eq f x]
          congr 1
          refine Fintype.prod_equiv eIdx _ _ fun i ↦ ?_
          congr 1
          dsimp only [NormalFactorGraph.localConfig, NormalFactorGraph.edgeOfPort]
          cases hq : N.portEquiv ⟨f, i⟩ with
          | inl h => exact Empty.elim h
          | inr eb =>
            have hcov_port : ∃ b', (N.coverPortEquiv 2 (ePerm.symm s)) ⟨(f, m), i⟩ =
                Sum.inr ((eb.1, if eb.2 then (ePerm.symm s eb.1).symm m else m), b') := by
              have hedge := N.graphCover_edgeOfPort 2 (ePerm.symm s) f m i
              dsimp only [NormalFactorGraph.edgeOfPort, NormalFactorGraph.graphCover] at hedge
              simp only [hq] at hedge
              cases hcp : (N.coverPortEquiv 2 (ePerm.symm s)) ⟨(f, m), i⟩ with
              | inl h0 => exact Empty.elim h0.1
              | inr eb' =>
                rcases eb with ⟨e, _ | _⟩ <;> rcases eb' with ⟨⟨e', m'⟩, b'⟩ <;>
                  simp only [hcp, Sum.inr.injEq, Prod.mk.injEq] at hedge <;>
                  rcases hedge with ⟨rfl, rfl⟩ <;> exact ⟨b', rfl⟩
            rcases hcov_port with ⟨b', hcov_port⟩
            dsimp only [closeEmptyProd, Equiv.trans_apply]
            rw [hcov_port]
            simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply, portPair,
              eIdx, finCongr_apply, Fin.val_cast, hq, eCfg2, Equiv.coe_fn_symm_mk]
            rcases eb with ⟨e, _ | _⟩
            · fin_cases m <;> rfl
            · cases hs : s e <;> fin_cases m <;>
                simp only [ePerm, Equiv.coe_fn_symm_mk, hs, Bool.false_eq_true, ↓reduceIte] <;> rfl
      rw [hpot1, hadamardLCTPotential_ternary_eq]
    have hlct_pot : ∀ m : Fin 2,
        (lctNFG (closeEmptyProd (N.graphCover 2 (ePerm.symm s)))).potential (f, m) =
          hadamardLCTPotential
            ((closeEmptyProd (N.graphCover 2 (ePerm.symm s))).potential (f, m)) :=
      fun _ ↦ rfl
    have hlct_lc : ∀ m : Fin 2,
        (lctNFG (closeEmptyProd (N.graphCover 2 (ePerm.symm s)))).localConfig
          (eCfg2.symm p) (f, m) =
          (closeEmptyProd (N.graphCover 2 (ePerm.symm s))).localConfig
            (eCfg2.symm p) (f, m) :=
      fun _ ↦ rfl
    rw [hlct_pot 0, hlct_pot 1, hlct_lc 0, hlct_lc 1, hm 0, hm 1]
    simp only [↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)]
  -- Step 4: Replace sum over `s : E → Bool` by sum over endpoint-pair configurations
  -- `(p, q) : (E → Bool × Bool) × (E → Bool × Bool)` weighted by `edge_swap_avg_eq_dctReducedBasis`
  have hsum_s : ((∏ _e : E, (1 / 2 : ℝ)) *
      ∑ π : NormalFactorGraph.CoverPermutation E 2,
        (lctNFG (closeEmptyProd (N.graphCover 2 π))).partitionSum) =
      ∑ p : E → Bool × Bool, ∑ q : E → Bool × Bool,
        (∏ e : E, ((if p e = q e then (1 : ℝ) else 0) +
          (if p e = (q e).swap then 1 else 0)) / 2) *
        ∏ f : F,
          let y : Fin 3 → (Bool × Bool) × (Bool × Bool) := fun i : Fin 3 ↦
            match N.portEquiv ⟨f, ⟨i.1, (hN.arity_eq_three f).symm ▸ i.2⟩⟩ with
            | Sum.inl h => Empty.elim h
            | Sum.inr (e, false) => (p e, p e)
            | Sum.inr (e, true) => (q e, q e)
          ternaryPotentialLCT θ (fun i ↦ (y i).1.1) *
            ternaryPotentialLCT θ (fun i ↦ (y i).1.2) := by
    rw [Fintype.sum_equiv ePerm _
      (fun s ↦ ∑ p : E → Bool × Bool,
        (lctNFG (closeEmptyProd (N.graphCover 2 (ePerm.symm s)))).globalFun (eCfg2.symm p))
      (fun π ↦ by
        simp only [NormalFactorGraph.partitionSum, ePerm.symm_apply_apply]
        exact Fintype.sum_equiv eCfg2 _ _ fun a ↦ by simp)]
    simp_rw [hcov_global, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    -- Group `s : E → Bool` by fibers of `twist : (E → Bool) → (E → Bool × Bool)`
    let twist (s : E → Bool) (e : E) : Bool × Bool := if s e then (p e).swap else p e
    have hfiber : ∀ q : E → Bool × Bool,
        ((Finset.univ.filter fun s : E → Bool ↦ twist s = q).card : ℝ) * (∏ _e : E, (1 / 2 : ℝ)) =
        ∏ e : E, ((if p e = q e then (1 : ℝ) else 0) +
          (if p e = (q e).swap then 1 else 0)) / 2 := by
      intro q
      have hcard_eq : (Finset.univ.filter fun s : E → Bool ↦ twist s = q).card =
          ∏ e : E, (Finset.univ.filter fun b : Bool ↦
            (if b then (p e).swap else p e) = q e).card := by
        have hpi : (Finset.univ.filter fun s : E → Bool ↦ twist s = q) =
            Fintype.piFinset fun e : E ↦ Finset.univ.filter fun b : Bool ↦
              (if b then (p e).swap else p e) = q e := by
          ext s
          simp [twist, funext_iff]
        rw [hpi, Fintype.card_piFinset]
      rw [hcard_eq, Nat.cast_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      rw [Finset.card_filter, Fintype.sum_bool]
      rcases hp : p e with ⟨_ | _, _ | _⟩ <;> rcases hq : q e with ⟨_ | _, _ | _⟩ <;>
        simp [Prod.swap]
    have hrewrite : ∀ s : E → Bool,
        (∏ f : F,
          ternaryPotentialLCT θ (fun i : Fin 3 ↦
            (portPair s p f ⟨i.1, (hN.arity_eq_three f).symm ▸ i.2⟩).1) *
          ternaryPotentialLCT θ (fun i : Fin 3 ↦
            (portPair s p f ⟨i.1, (hN.arity_eq_three f).symm ▸ i.2⟩).2)) =
        ∏ f : F,
          let y : Fin 3 → (Bool × Bool) × (Bool × Bool) := fun i : Fin 3 ↦
            match N.portEquiv ⟨f, ⟨i.1, (hN.arity_eq_three f).symm ▸ i.2⟩⟩ with
            | Sum.inl h => Empty.elim h
            | Sum.inr (e, false) => (p e, p e)
            | Sum.inr (e, true) => (twist s e, twist s e)
          ternaryPotentialLCT θ (fun i ↦ (y i).1.1) *
            ternaryPotentialLCT θ (fun i ↦ (y i).1.2) := by
      intro s
      refine Finset.prod_congr rfl fun f _ ↦ ?_
      congr 1 <;> congr 1 <;> funext i <;>
      · simp only [portPair, twist]
        cases N.portEquiv ⟨f, ⟨i.1, (hN.arity_eq_three f).symm ▸ i.2⟩⟩ with
        | inl h => exact Empty.elim h
        | inr eb => rcases eb with ⟨e, _ | _⟩ <;> rfl
    simp_rw [hrewrite]
    trans (∑ q : E → Bool × Bool,
        ((Finset.univ.filter fun s : E → Bool ↦ twist s = q).card : ℝ) *
          (∏ _e : E, (1 / 2 : ℝ)) *
          ∏ f : F,
            let y : Fin 3 → (Bool × Bool) × (Bool × Bool) := fun i : Fin 3 ↦
              match N.portEquiv ⟨f, ⟨i.1, (hN.arity_eq_three f).symm ▸ i.2⟩⟩ with
              | Sum.inl h => Empty.elim h
              | Sum.inr (e, false) => (p e, p e)
              | Sum.inr (e, true) => (q e, q e)
            ternaryPotentialLCT θ (fun i ↦ (y i).1.1) *
              ternaryPotentialLCT θ (fun i ↦ (y i).1.2))
    · simp_rw [← Finset.sum_fiberwise Finset.univ twist]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      trans (∑ s ∈ Finset.univ.filter (fun s : E → Bool ↦ twist s = q),
          (∏ _e : E, (1 / 2 : ℝ)) *
            ∏ f : F,
              let y : Fin 3 → (Bool × Bool) × (Bool × Bool) := fun i : Fin 3 ↦
                match N.portEquiv ⟨f, ⟨i.1, (hN.arity_eq_three f).symm ▸ i.2⟩⟩ with
                | Sum.inl h => Empty.elim h
                | Sum.inr (e, false) => (p e, p e)
                | Sum.inr (e, true) => (q e, q e)
              ternaryPotentialLCT θ (fun i ↦ (y i).1.1) *
                ternaryPotentialLCT θ (fun i ↦ (y i).1.2))
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        rw [hs]
      · rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hfiber q]
  rw [hsum_s]
  -- Step 5: Substitute `edge_swap_avg_eq_dctReducedBasis` and contract via `dctArrayReducedGeneral`
  simp_rw [edge_swap_avg_eq_dctReducedBasis, Fintype.prod_sum]
  have h100 : ternaryPotentialLCT θ (mkFin3 true false false) = 0 := by
    simp [ternaryPotentialLCT_def, mkFin3]
  have h010 : ternaryPotentialLCT θ (mkFin3 false true false) = 0 := by
    simp [ternaryPotentialLCT_def, mkFin3]
  have h001 : ternaryPotentialLCT θ (mkFin3 false false true) = 0 := by
    simp [ternaryPotentialLCT_def, mkFin3]
  let eCfg4 : NormalFactorGraph.Config Empty E (Bool × Bool) ≃ (E → Bool × Bool) :=
    { toFun := fun a e ↦ a (Sum.inr e)
      invFun := fun x q ↦ match q with
        | Sum.inl h => Empty.elim h
        | Sum.inr e => x e
      left_inv := fun a ↦ funext fun q ↦ by
        rcases q with h | e
        · exact Empty.elim h
        · rfl
      right_inv := fun _ ↦ rfl }
  simp only [NormalFactorGraph.partitionSum, NormalFactorGraph.globalFun, dctLCTNFG]
  rw [Fintype.sum_equiv eCfg4 _
    (fun x : E → Bool × Bool ↦ ∏ f : F, dctLCTPotential θ (fun i : Fin 3 ↦
      if h : i.1 < N.arity f then
        match N.edgeOfPort f ⟨i.1, h⟩ with
        | Sum.inl h0 => Empty.elim h0
        | Sum.inr e => x e
      else (false, false)))
    (fun a ↦ by
      refine Finset.prod_congr rfl fun f _ ↦ ?_
      congr 1; funext i
      split_ifs with h
      · simp only [NormalFactorGraph.localConfig, NormalFactorGraph.edgeOfPort, eCfg4]
        cases N.portEquiv ⟨f, ⟨i.1, h⟩⟩ with
        | inl h0 => exact Empty.elim h0
        | inr eb => rfl
      · rfl)]
  -- Exchange sums over `(p, q)` and `x : E → Bool × Bool` and factor across nodes `f : F`
  trans (∑ x : E → Bool × Bool,
      ∑ p : E → Bool × Bool, ∑ q : E → Bool × Bool,
        (∏ e : E, dctReducedBasis (x e) (p e) * dctReducedBasis (x e) (q e)) *
          ∏ f : F,
            let y : Fin 3 → (Bool × Bool) × (Bool × Bool) := fun i : Fin 3 ↦
              match N.portEquiv ⟨f, ⟨i.1, (hN.arity_eq_three f).symm ▸ i.2⟩⟩ with
              | Sum.inl h => Empty.elim h
              | Sum.inr (e, false) => (p e, p e)
              | Sum.inr (e, true) => (q e, q e)
            ternaryPotentialLCT θ (fun i ↦ (y i).1.1) *
              ternaryPotentialLCT θ (fun i ↦ (y i).1.2))
  · simp_rw [Finset.sum_mul]
    trans (∑ p : E → Bool × Bool, ∑ x : E → Bool × Bool, ∑ q : E → Bool × Bool,
      (∏ e : E, dctReducedBasis (x e) (p e) * dctReducedBasis (x e) (q e)) *
        ∏ f : F,
          let y : Fin 3 → (Bool × Bool) × (Bool × Bool) := fun i : Fin 3 ↦
            match N.portEquiv ⟨f, ⟨i.1, (hN.arity_eq_three f).symm ▸ i.2⟩⟩ with
            | Sum.inl h => Empty.elim h
            | Sum.inr (e, false) => (p e, p e)
            | Sum.inr (e, true) => (q e, q e)
          ternaryPotentialLCT θ (fun i ↦ (y i).1.1) *
            ternaryPotentialLCT θ (fun i ↦ (y i).1.2))
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  -- Distribute `∏ e : E, dctReducedBasis (x e) (p e) * dctReducedBasis (x e) (q e)` across ports
  have hport_basis : ∀ (p q : E → Bool × Bool),
      (∏ e : E, dctReducedBasis (x e) (p e) * dctReducedBasis (x e) (q e)) =
      ∏ f : F, ∏ i : Fin 3,
        let e : E := match N.portEquiv ⟨f, ⟨i.1, (hN.arity_eq_three f).symm ▸ i.2⟩⟩ with
          | Sum.inl h => Empty.elim h
          | Sum.inr (e, _) => e
        let pq : Bool × Bool :=
          match N.portEquiv ⟨f, ⟨i.1, (hN.arity_eq_three f).symm ▸ i.2⟩⟩ with
          | Sum.inl h => Empty.elim h
          | Sum.inr (_, false) => p e
          | Sum.inr (_, true) => q e
        dctReducedBasis (x e) pq := by
    intro p q
    have hsigma : (∏ f : F, ∏ i : Fin 3,
        let e : E := match N.portEquiv ⟨f, ⟨i.1, (hN.arity_eq_three f).symm ▸ i.2⟩⟩ with
          | Sum.inl h => Empty.elim h
          | Sum.inr (e, _) => e
        let pq : Bool × Bool :=
          match N.portEquiv ⟨f, ⟨i.1, (hN.arity_eq_three f).symm ▸ i.2⟩⟩ with
          | Sum.inl h => Empty.elim h
          | Sum.inr (_, false) => p e
          | Sum.inr (_, true) => q e
        dctReducedBasis (x e) pq) =
        ∏ r : Σ f : F, Fin (N.arity f),
          match N.portEquiv r with
          | Sum.inl h => Empty.elim h
          | Sum.inr (e, false) => dctReducedBasis (x e) (p e)
          | Sum.inr (e, true) => dctReducedBasis (x e) (q e) := by
      rw [Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun f _ ↦ ?_
      have hfarity : N.arity f = 3 := hN.arity_eq_three f
      rw [← Equiv.prod_comp (finCongr hfarity).symm]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [finCongr_symm_apply, Fin.cast]
      cases N.portEquiv ⟨f, ⟨i.1, hfarity.symm ▸ i.2⟩⟩ with
      | inl h => exact Empty.elim h
      | inr eb => rcases eb with ⟨e, _ | _⟩ <;> rfl
    rw [hsigma, Fintype.prod_equiv N.portEquiv _
      (fun u : Empty ⊕ (E × Bool) ↦ match u with
        | Sum.inl h => Empty.elim h
        | Sum.inr (e, false) => dctReducedBasis (x e) (p e)
        | Sum.inr (e, true) => dctReducedBasis (x e) (q e))
      (fun r ↦ by
        cases N.portEquiv r with
        | inl h => exact Empty.elim h
        | inr eb => rcases eb with ⟨e, _ | _⟩ <;> rfl)]
    simp only [Fintype.prod_sum_type, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
      Fintype.prod_prod_type, Fintype.prod_bool]
    refine Finset.prod_congr rfl fun e _ ↦ mul_comm _ _
  -- Reindex `(p, q) : (E → Bool × Bool) × (E → Bool × Bool)` by port assignments
  -- `w : ∀ f : F, Fin 3 → Bool × Bool` via `N.portEquiv`
  let ePortAssign : ((E → Bool × Bool) × (E → Bool × Bool)) ≃
      (∀ f : F, Fin 3 → Bool × Bool) :=
    { toFun := fun pq f i ↦
        match N.portEquiv ⟨f, ⟨i.1, (hN.arity_eq_three f).symm ▸ i.2⟩⟩ with
        | Sum.inl h => Empty.elim h
        | Sum.inr (e, false) => pq.1 e
        | Sum.inr (e, true) => pq.2 e
      invFun := fun w ↦
        (fun e ↦ w (N.fullAttach e false).1
          ⟨(N.fullAttach e false).2.1,
            Nat.lt_of_lt_of_eq (N.fullAttach e false).2.2 (hN.arity_eq_three _)⟩,
         fun e ↦ w (N.fullAttach e true).1
          ⟨(N.fullAttach e true).2.1,
            Nat.lt_of_lt_of_eq (N.fullAttach e true).2.2 (hN.arity_eq_three _)⟩)
      left_inv := fun ⟨p, q⟩ ↦ by
        ext e <;> simp [N.portEquiv_fullAttach]
      right_inv := fun w ↦ funext fun f ↦ funext fun i ↦ by
        dsimp only
        cases hq : N.portEquiv ⟨f, ⟨i.1, (hN.arity_eq_three f).symm ▸ i.2⟩⟩ with
        | inl h => exact Empty.elim h
        | inr eb =>
          rcases eb with ⟨e, b⟩
          have hp : N.fullAttach e b = ⟨f, ⟨i.1, (hN.arity_eq_three f).symm ▸ i.2⟩⟩ := by
            apply N.portEquiv.injective
            rw [N.portEquiv_fullAttach, hq]
          have hp_fst : (N.fullAttach e b).1 = f := congrArg Sigma.fst hp
          have hp_val : (N.fullAttach e b).2.1 = i.1 :=
            congrArg (fun p : Σ f : F, Fin (N.arity f) ↦ p.2.1) hp
          rcases b with _ | _ <;>
          · dsimp only
            exact congr (congrArg w hp_fst) (Fin.ext hp_val) }
  rw [← Fintype.sum_prod_type']
  rw [Fintype.sum_equiv ePortAssign _
    (fun w : ∀ f : F, Fin 3 → Bool × Bool ↦ ∏ f : F,
      (dctReducedBasis (x (match N.portEquiv ⟨f, ⟨0, (hN.arity_eq_three f).symm ▸ (by decide)⟩⟩ with
        | Sum.inl h => Empty.elim h | Sum.inr (e, _) => e)) (w f 0) *
       dctReducedBasis (x (match N.portEquiv ⟨f, ⟨1, (hN.arity_eq_three f).symm ▸ (by decide)⟩⟩ with
        | Sum.inl h => Empty.elim h | Sum.inr (e, _) => e)) (w f 1) *
       dctReducedBasis (x (match N.portEquiv ⟨f, ⟨2, (hN.arity_eq_three f).symm ▸ (by decide)⟩⟩ with
        | Sum.inl h => Empty.elim h | Sum.inr (e, _) => e)) (w f 2) *
       ternaryPotentialLCT θ (mkFin3 (w f 0).1 (w f 1).1 (w f 2).1) *
       ternaryPotentialLCT θ (mkFin3 (w f 0).2 (w f 1).2 (w f 2).2)))
    (fun ⟨p, q⟩ ↦ by
      rw [hport_basis p q, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun f _ ↦ ?_
      simp only [Fin.prod_univ_three, ePortAssign, Equiv.coe_fn_mk]
      obtain ⟨h0 | ⟨e0, _ | _⟩, hq0⟩ :
          ∃ q, N.portEquiv ⟨f, ⟨0, (hN.arity_eq_three f).symm ▸ (by decide)⟩⟩ = q := ⟨_, rfl⟩
      · exact Empty.elim h0
      all_goals
        obtain ⟨h1' | ⟨e1, _ | _⟩, hq1⟩ :
            ∃ q, N.portEquiv ⟨f, ⟨1, (hN.arity_eq_three f).symm ▸ (by decide)⟩⟩ = q := ⟨_, rfl⟩
        · exact Empty.elim h1'
        all_goals
          obtain ⟨h2' | ⟨e2, _ | _⟩, hq2⟩ :
              ∃ q, N.portEquiv ⟨f, ⟨2, (hN.arity_eq_three f).symm ▸ (by decide)⟩⟩ = q := ⟨_, rfl⟩
          · exact Empty.elim h2'
          all_goals
            have h1 : (fun i : Fin 3 ↦
                (match N.portEquiv ⟨f, ⟨i.1, (hN.arity_eq_three f).symm ▸ i.2⟩⟩ with
                | Sum.inl h => Empty.elim h
                | Sum.inr (e, false) => (p e, p e)
                | Sum.inr (e, true) => (q e, q e)).1.1) =
                mkFin3
                  (match N.portEquiv ⟨f, ⟨0, (hN.arity_eq_three f).symm ▸ (by decide)⟩⟩ with
                  | Sum.inl h => Empty.elim h
                  | Sum.inr (e, false) => p e | Sum.inr (e, true) => q e).1
                  (match N.portEquiv ⟨f, ⟨1, (hN.arity_eq_three f).symm ▸ (by decide)⟩⟩ with
                  | Sum.inl h => Empty.elim h
                  | Sum.inr (e, false) => p e | Sum.inr (e, true) => q e).1
                  (match N.portEquiv ⟨f, ⟨2, (hN.arity_eq_three f).symm ▸ (by decide)⟩⟩ with
                  | Sum.inl h => Empty.elim h
                  | Sum.inr (e, false) => p e | Sum.inr (e, true) => q e).1 := by
              funext i
              fin_cases i <;> simp only [hq0, hq1, hq2, mkFin3]
            have h2 : (fun i : Fin 3 ↦
                (match N.portEquiv ⟨f, ⟨i.1, (hN.arity_eq_three f).symm ▸ i.2⟩⟩ with
                | Sum.inl h => Empty.elim h
                | Sum.inr (e, false) => (p e, p e)
                | Sum.inr (e, true) => (q e, q e)).1.2) =
                mkFin3
                  (match N.portEquiv ⟨f, ⟨0, (hN.arity_eq_three f).symm ▸ (by decide)⟩⟩ with
                  | Sum.inl h => Empty.elim h
                  | Sum.inr (e, false) => p e | Sum.inr (e, true) => q e).2
                  (match N.portEquiv ⟨f, ⟨1, (hN.arity_eq_three f).symm ▸ (by decide)⟩⟩ with
                  | Sum.inl h => Empty.elim h
                  | Sum.inr (e, false) => p e | Sum.inr (e, true) => q e).2
                  (match N.portEquiv ⟨f, ⟨2, (hN.arity_eq_three f).symm ▸ (by decide)⟩⟩ with
                  | Sum.inl h => Empty.elim h
                  | Sum.inr (e, false) => p e | Sum.inr (e, true) => q e).2 := by
              funext i
              fin_cases i <;> simp only [hq0, hq1, hq2, mkFin3]
            rw [h1, h2]
            simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hq0, hq1, hq2]
            ring)]
  rw [← Fintype.prod_sum (fun (f : F) (wf : Fin 3 → Bool × Bool) ↦
    dctReducedBasis (x (match N.portEquiv ⟨f, ⟨0, (hN.arity_eq_three f).symm ▸ (by decide)⟩⟩ with
      | Sum.inl h => Empty.elim h | Sum.inr (e, _) => e)) (wf 0) *
    dctReducedBasis (x (match N.portEquiv ⟨f, ⟨1, (hN.arity_eq_three f).symm ▸ (by decide)⟩⟩ with
      | Sum.inl h => Empty.elim h | Sum.inr (e, _) => e)) (wf 1) *
    dctReducedBasis (x (match N.portEquiv ⟨f, ⟨2, (hN.arity_eq_three f).symm ▸ (by decide)⟩⟩ with
      | Sum.inl h => Empty.elim h | Sum.inr (e, _) => e)) (wf 2) *
    ternaryPotentialLCT θ (mkFin3 (wf 0).1 (wf 1).1 (wf 2).1) *
    ternaryPotentialLCT θ (mkFin3 (wf 0).2 (wf 1).2 (wf 2).2))]
  refine Finset.prod_congr rfl fun f _ ↦ ?_
  have hsum3 : ∀ g : (Fin 3 → Bool × Bool) → ℝ,
      (∑ wf : Fin 3 → Bool × Bool, g wf) =
        ∑ p₀ : Bool × Bool, ∑ p₁ : Bool × Bool, ∑ p₂ : Bool × Bool,
          g (mkFin3 p₀ p₁ p₂) := by
    intro g
    let e3 : (Fin 3 → Bool × Bool) ≃ (Bool × Bool) × (Bool × Bool) × (Bool × Bool) :=
      { toFun := fun wf ↦ (wf 0, wf 1, wf 2)
        invFun := fun t ↦ mkFin3 t.1 t.2.1 t.2.2
        left_inv := fun wf ↦ funext fun i ↦ by fin_cases i <;> rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    rw [Fintype.sum_equiv e3 _ (fun t ↦ g (mkFin3 t.1 t.2.1 t.2.2))
      (fun wf ↦ by congr 1; exact (e3.left_inv wf).symm)]
    simp only [Fintype.sum_prod_type]
  rw [hsum3]
  have hmk0 : ∀ (a b c : Bool × Bool), mkFin3 a b c 0 = a := fun _ _ _ ↦ rfl
  have hmk1 : ∀ (a b c : Bool × Bool), mkFin3 a b c 1 = b := fun _ _ _ ↦ rfl
  have hmk2 : ∀ (a b c : Bool × Bool), mkFin3 a b c 2 = c := fun _ _ _ ↦ rfl
  simp only [hmk0, hmk1, hmk2]
  have harray := dctArrayReducedGeneral_eq_reducedBasis (ternaryPotentialLCT θ) h100 h010 h001
    (x (match N.portEquiv ⟨f, ⟨0, (hN.arity_eq_three f).symm ▸ (by decide)⟩⟩ with
      | Sum.inl h => Empty.elim h | Sum.inr (e, _) => e))
    (x (match N.portEquiv ⟨f, ⟨1, (hN.arity_eq_three f).symm ▸ (by decide)⟩⟩ with
      | Sum.inl h => Empty.elim h | Sum.inr (e, _) => e))
    (x (match N.portEquiv ⟨f, ⟨2, (hN.arity_eq_three f).symm ▸ (by decide)⟩⟩ with
      | Sum.inl h => Empty.elim h | Sum.inr (e, _) => e))
  rw [← harray]
  have harg : ∀ j : Fin 3,
      (if h : j.1 < N.arity f then
        match N.edgeOfPort f ⟨j.1, h⟩ with
        | Sum.inl h0 => Empty.elim h0
        | Sum.inr e => x e
      else (false, false)) =
      x (match N.portEquiv ⟨f, ⟨j.1, (hN.arity_eq_three f).symm ▸ j.2⟩⟩ with
        | Sum.inl h => Empty.elim h | Sum.inr (e, _) => e) := by
    intro j
    have hj : j.1 < N.arity f := (hN.arity_eq_three f).symm ▸ j.2
    simp only [NormalFactorGraph.edgeOfPort, hj, ↓reduceDIte]
    obtain ⟨h0 | ⟨e, _⟩, hq⟩ : ∃ q, N.portEquiv ⟨f, ⟨j.1, hj⟩⟩ = q := ⟨_, rfl⟩
    · exact Empty.elim h0
    · simp [hq]
  have harg0 := harg 0
  have harg1 := harg 1
  have harg2 := harg 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at harg0 harg1 harg2
  rw [← harg0, ← harg1, ← harg2]
  exact dctArrayReducedGeneral_ternaryPotentialLCT_eq θ (fun i : Fin 3 ↦
    if h : i.1 < N.arity f then
      match N.edgeOfPort f ⟨i.1, h⟩ with
      | Sum.inl h0 => Empty.elim h0
      | Sum.inr e => x e
    else (false, false))

end DoubleCoverNFG

section DCTLoopSeriesAndRatio

/-! ### $(0,1)$-Cycles in $\mathcal{N}_{\mathrm{LCT,DCT}}$ and Proof of $\rho(\mathcal{N}) \le 1$ -/

/-- Valid configuration predicate for $\mathcal{N}_{\mathrm{LCT,DCT}}$ (Section V-D):
every edge carries a state in $\{(0,0), (0,1), (1,1)\}$ and every node potential is nonzero. -/
def IsValidDCTConfig {F E : Type*} (N : NormalFactorGraph F Empty E Bool) (θ : ℝ)
    (a : NormalFactorGraph.Config Empty E (Bool × Bool)) : Prop :=
  (∀ e : E, a (Sum.inr e) ≠ (true, false)) ∧
  (∀ f : F, (dctLCTNFG N θ).potential f ((dctLCTNFG N θ).localConfig a f) ≠ 0)

/-- A configuration of $\mathcal{N}_{\mathrm{LCT,DCT}}$ is a $(0,1)$-configuration if every edge
takes a value in $\{(0,0), (0,1)\}$ (Section V-D). -/
def IsZeroOneDCTConfig {E : Type*}
    (a : NormalFactorGraph.Config Empty E (Bool × Bool)) : Prop :=
  ∀ e : E, a (Sum.inr e) = (false, false) ∨ a (Sum.inr e) = (false, true)

/-- Embedding a binary codeword $c \in \mathbb{F}_2^E$ into a $(0,1)$-configuration
$\hat{\mathbf{a}}_c$ of $\mathcal{N}_{\mathrm{LCT,DCT}}$ via $0 \mapsto (0,0)$ and
$1 \mapsto (0,1)$ (Section V-D). -/
def cycleCodeToZeroOneDCT {E : Type*} (c : E → ZMod 2) :
    NormalFactorGraph.Config Empty E (Bool × Bool)
  | Sum.inl h => Empty.elim h
  | Sum.inr e => if c e = 1 then (false, true) else (false, false)

theorem cycleCodeToZeroOneDCT_injective {E : Type*} :
    Function.Injective (cycleCodeToZeroOneDCT (E := E)) := by
  intro c₁ c₂ h
  funext e
  have he := congr_fun h (Sum.inr e)
  simp only [cycleCodeToZeroOneDCT] at he
  suffices ∀ x y : ZMod 2,
      ((if x = 1 then (false, true) else (false, false)) =
        (if y = 1 then (false, true) else (false, false))) → x = y from
    this (c₁ e) (c₂ e) he
  intro x y hxy
  fin_cases x <;> fin_cases y <;> first | rfl | exact absurd hxy (by decide)

theorem cycleCodeToZeroOneDCT_isZeroOne {E : Type*} (c : E → ZMod 2) :
    IsZeroOneDCTConfig (cycleCodeToZeroOneDCT c) := by
  intro e
  simp only [cycleCodeToZeroOneDCT]
  split_ifs <;> simp

private theorem dctLCTNFG_potential_cycleCode {F E : Type*}
    (N : NormalFactorGraph F Empty E Bool) (θ : ℝ)
    (hN : IsRegularTernaryLogSupermodularNFG N θ)
    (c : E → ZMod 2) (f : F) :
    (dctLCTNFG N θ).potential f ((dctLCTNFG N θ).localConfig (cycleCodeToZeroOneDCT c) f) =
      dctLCTPotential θ (fun i : Fin 3 ↦
        if N.localConfig (fun q : Empty ⊕ E ↦ match q with
          | Sum.inl h => Empty.elim h
          | Sum.inr e => decide (c e = 1)) f ⟨i.1, (hN.arity_eq_three f).symm ▸ i.2⟩
        then (false, true) else (false, false)) := by
  dsimp only [dctLCTNFG, NormalFactorGraph.localConfig, NormalFactorGraph.edgeOfPort]
  congr 1
  funext i
  have hi : i.1 < N.arity f := (hN.arity_eq_three f).symm ▸ i.2
  simp only [hi, ↓reduceDIte]
  obtain ⟨h | ⟨e, _⟩, hq⟩ : ∃ q, N.portEquiv ⟨f, ⟨i.1, hi⟩⟩ = q := ⟨_, rfl⟩
  · exact Empty.elim h
  · simp [hq, cycleCodeToZeroOneDCT]

/-- For $1/5 \le \theta < 1$, `cycleCodeToZeroOneDCT` is a bijection from the cycle code
$\mathcal{C}_{\mathrm{LCT}}$ onto the valid $(0,1)$-configurations of
$\mathcal{N}_{\mathrm{LCT,DCT}}$ (Section V-D). -/
theorem validZeroOneDCT_iff_mem_cycleCode {F E : Type*} [Fintype E] [DecidableEq E]
    {N : NormalFactorGraph F Empty E Bool} {θ : ℝ}
    (hN : IsRegularTernaryLogSupermodularNFG N θ) (hθ0 : 1 / 5 ≤ θ) (hθ1 : θ < 1)
    (c : E → ZMod 2) :
    IsValidDCTConfig N θ (cycleCodeToZeroOneDCT c) ↔ c ∈ lctCycleCode N := by
  have hα : (2 + 6 * θ) / Real.sqrt 8 ≠ 0 := by positivity
  have hβ : (2 - 2 * θ) / Real.sqrt 8 ≠ 0 := by
    have : 0 < 2 - 2 * θ := by linarith
    positivity
  let aBool : NormalFactorGraph.Config Empty E Bool := fun q ↦ match q with
    | Sum.inl h => Empty.elim h
    | Sum.inr e => decide (c e = 1)
  have hc_eq : boolToZMod2Equiv E (fun e ↦ aBool (Sum.inr e)) = c :=
    (boolToZMod2Equiv E).right_inv c
  rw [← hc_eq, ← validLCTConfig_iff_mem_cycleCode hN aBool]
  simp only [IsValidDCTConfig]
  refine ⟨fun ⟨_, hpot⟩ f ↦ ?_, fun heven ↦ ⟨fun e ↦ by
    simp only [cycleCodeToZeroOneDCT]; split_ifs <;> decide, fun f ↦ ?_⟩⟩
  · have hf := hpot f
    rw [hc_eq, dctLCTNFG_potential_cycleCode N θ hN c f] at hf
    have hfarity : N.arity f = 3 := hN.arity_eq_three f
    change IsEvenTernaryTriple (fun i : Fin 3 ↦ N.localConfig aBool f ⟨i.1, hfarity.symm ▸ i.2⟩)
    dsimp only [aBool] at hf ⊢
    rcases hb0 : N.localConfig (fun q : Empty ⊕ E ↦ match q with
        | Sum.inl h => Empty.elim h | Sum.inr e => decide (c e = 1))
        f ⟨0, hfarity.symm ▸ (by decide)⟩ with _ | _ <;>
      rcases hb1 : N.localConfig (fun q : Empty ⊕ E ↦ match q with
        | Sum.inl h => Empty.elim h | Sum.inr e => decide (c e = 1))
        f ⟨1, hfarity.symm ▸ (by decide)⟩ with _ | _ <;>
      rcases hb2 : N.localConfig (fun q : Empty ⊕ E ↦ match q with
        | Sum.inl h => Empty.elim h | Sum.inr e => decide (c e = 1))
        f ⟨2, hfarity.symm ▸ (by decide)⟩ with _ | _ <;>
      simp_all [dctLCTPotential, IsEvenTernaryTriple_def]
  · rw [hc_eq, dctLCTNFG_potential_cycleCode N θ hN c f]
    rcases heven f with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    · dsimp only [aBool, Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2 ⊢
      simp [dctLCTPotential, h0, h1, h2, hα, hβ]

/-- Explicit bijection between valid $(0,1)$-configurations of $\mathcal{N}_{\mathrm{LCT,DCT}}$
and codewords of $\mathcal{C}_{\mathrm{LCT}}$ for $1/5 \le \theta < 1$ (Section V-D). -/
def validZeroOneDCTEquivCycleCode {F E : Type*} [Fintype E] [DecidableEq E]
    {N : NormalFactorGraph F Empty E Bool} {θ : ℝ}
    (hN : IsRegularTernaryLogSupermodularNFG N θ) (hθ0 : 1 / 5 ≤ θ) (hθ1 : θ < 1) :
    {a : NormalFactorGraph.Config Empty E (Bool × Bool) //
      IsValidDCTConfig N θ a ∧ IsZeroOneDCTConfig a} ≃ lctCycleCode N where
  toFun a :=
    ⟨fun e ↦ if a.1 (Sum.inr e) = (false, true) then 1 else 0, by
      have ha_eq : cycleCodeToZeroOneDCT
          (fun e ↦ if a.1 (Sum.inr e) = (false, true) then 1 else 0) = a.1 := by
        funext q
        rcases q with h | e
        · exact Empty.elim h
        · rcases a.2.2 e with he | he <;> simp [cycleCodeToZeroOneDCT, he]
      exact (validZeroOneDCT_iff_mem_cycleCode hN hθ0 hθ1 _).mp (ha_eq.symm ▸ a.2.1)⟩
  invFun c :=
    ⟨cycleCodeToZeroOneDCT c.1,
      (validZeroOneDCT_iff_mem_cycleCode hN hθ0 hθ1 c.1).mpr c.2,
      cycleCodeToZeroOneDCT_isZeroOne c.1⟩
  left_inv a := Subtype.ext <| funext fun q ↦ by
    rcases q with h | e
    · exact Empty.elim h
    · rcases a.2.2 e with he | he <;> simp [cycleCodeToZeroOneDCT, he]
  right_inv c := Subtype.ext <| funext fun e ↦ by
    simp only [cycleCodeToZeroOneDCT]
    exact (by decide : ∀ v : ZMod 2,
      (if (if v = 1 then (false, true) else (false, false)) = (false, true) then (1 : ZMod 2)
        else 0) = v) (c.1 e)

/-- Exact global function value on $(0,1)$-cycles (Section V-D): for every
$c \in \mathcal{C}_{\mathrm{LCT}}$ and $1/5 \le \theta \le 1$,
$$g_{\mathrm{LCT,DCT}}(\hat{\mathbf{a}}_c)
= \bigl(Z_{\mathrm{B}}(\mathcal{N})\bigr)^2 \cdot
\left(\frac{2 - 2\theta}{2 + 6\theta}\right)^{w_{\mathrm{H}}(c)},$$
so $g_{\mathrm{LCT,DCT}}(\hat{\mathbf{a}}_c) / Z_{\mathrm{B}}(\mathcal{N})^2 =
g_{\mathrm{LCT}}(\mathbf{a}_c) / Z_{\mathrm{B}}(\mathcal{N})$. -/
theorem globalFun_dctLCTNFG_of_mem_cycleCode {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]
    {N : NormalFactorGraph F Empty E Bool} {θ : ℝ}
    (hN : IsRegularTernaryLogSupermodularNFG N θ) (hθ0 : 1 / 5 ≤ θ) (hθ1 : θ ≤ 1)
    {c : E → ZMod 2} (hc : c ∈ lctCycleCode N) :
    (dctLCTNFG N θ).globalFun (cycleCodeToZeroOneDCT c) =
      (N.spaBethePartitionSum (uniformSPAMessage 1)) ^ 2 *
        ((2 - 2 * θ) / (2 + 6 * θ)) ^ hammingNorm c := by
  let aBool : NormalFactorGraph.Config Empty E Bool := fun q ↦ match q with
    | Sum.inl h => Empty.elim h
    | Sum.inr e => decide (c e = 1)
  have hc_eq : boolToZMod2Equiv E (fun e ↦ aBool (Sum.inr e)) = c :=
    (boolToZMod2Equiv E).right_inv c
  have hc_mem : boolToZMod2Equiv E (fun e ↦ aBool (Sum.inr e)) ∈ lctCycleCode N := by
    rw [hc_eq]; exact hc
  have hlct_val := globalFun_lctNFG_of_mem_cycleCode hN hθ0 hθ1 hc_mem
  rw [hc_eq] at hlct_val
  have heven := (validLCTConfig_iff_mem_cycleCode hN aBool).mpr hc_mem
  have hα_pos : 0 < (2 + 6 * θ) / Real.sqrt 8 := by positivity
  set α : ℝ := (2 + 6 * θ) / Real.sqrt 8
  set β : ℝ := (2 - 2 * θ) / Real.sqrt 8
  have hnode : ∀ f : F,
      (dctLCTNFG N θ).potential f ((dctLCTNFG N θ).localConfig (cycleCodeToZeroOneDCT c) f) =
        α * (lctNFG N).potential f (N.localConfig aBool f) := by
    intro f
    have hfarity : N.arity f = 3 := hN.arity_eq_three f
    let eIdx : Fin (N.arity f) ≃ Fin 3 := finCongr hfarity
    have hlct_node : (lctNFG N).potential f (N.localConfig aBool f) =
        ternaryPotentialLCT θ
          (fun i : Fin 3 ↦ N.localConfig aBool f ⟨i.1, hfarity.symm ▸ i.2⟩) := by
      simp only [lctNFG_potential, hadamardLCTPotential_def, hfarity]
      rw [← hadamardLCTPotential_ternary_eq]
      simp only [hadamardLCTPotential_def]
      congr 1
      refine Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ ↦ Bool) eIdx) _ _ fun x ↦ ?_
      rw [hN.potential_eq f x]
      congr 1
      refine Fintype.prod_equiv eIdx _ _ fun i ↦ ?_
      simp [Equiv.piCongrLeft'_apply, eIdx]
    rw [dctLCTNFG_potential_cycleCode N θ hN c f, hlct_node]
    rcases heven f with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    · dsimp only [aBool, Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2 ⊢
      simp [dctLCTPotential, ternaryPotentialLCT_def, h0, h1, h2, α]
  rw [NormalFactorGraph.globalFun]
  trans (∏ f : F, α * (lctNFG N).potential f (N.localConfig aBool f))
  · exact Finset.prod_congr rfl fun f _ ↦ hnode f
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  change α ^ Fintype.card F * (lctNFG N).globalFun aBool = _
  rw [hlct_val, (regularTernary_spaBethePartitionSum hN hθ0 hθ1).2.2]
  have hZB_eq : ((2 + 6 * θ) / Real.sqrt 8) ^ Fintype.card F = α ^ Fintype.card F := rfl
  rw [hZB_eq]
  ring

private theorem dctLCTPotential_nonneg {θ : ℝ} (hθ0 : 1 / 5 ≤ θ) (hθ1 : θ ≤ 1)
    (y : Fin 3 → Bool × Bool) : 0 ≤ dctLCTPotential θ y := by
  have _hα : 0 ≤ (2 + 6 * θ) / Real.sqrt 8 := by positivity
  have _hβ : 0 ≤ (2 - 2 * θ) / Real.sqrt 8 := div_nonneg (by linarith) (by positivity)
  rcases hy0 : y 0 with ⟨_ | _, _ | _⟩ <;>
    rcases hy1 : y 1 with ⟨_ | _, _ | _⟩ <;>
    rcases hy2 : y 2 with ⟨_ | _, _ | _⟩ <;>
    · simp only [dctLCTPotential, hy0, hy1, hy2]
      positivity

private theorem dctLCTPotential_eq_zero_of_eq_true_false {θ : ℝ}
    {y : Fin 3 → Bool × Bool} {i : Fin 3} (hi : y i = (true, false)) :
    dctLCTPotential θ y = 0 := by
  fin_cases i <;>
    · rcases hy0 : y 0 with ⟨_ | _, _ | _⟩ <;>
      rcases hy1 : y 1 with ⟨_ | _, _ | _⟩ <;>
      rcases hy2 : y 2 with ⟨_ | _, _ | _⟩ <;>
      simp_all [dctLCTPotential]

/-- Section V-D normalized expansion of the degree-$2$ Bethe partition sum:
$$\bigl(Z_{\mathrm{B},2}(\mathcal{N})\bigr)^2
= \bigl(Z_{\mathrm{B}}(\mathcal{N})\bigr)^2 \cdot
\Biggl(1 + \sum_{\hat{\mathbf{a}} \in \mathcal{C}_{\mathrm{LCT,DCT}}
  \setminus \{\mathbf{0}\}}
\frac{g_{\mathrm{LCT,DCT}}(\hat{\mathbf{a}})}
  {\bigl(Z_{\mathrm{B}}(\mathcal{N})\bigr)^2}\Biggr).$$ -/
theorem sq_degreeTwoBethePartitionSum_eq_sq_bethe_mul_dctSum {F E : Type*}
    [Fintype F] [Fintype E] [DecidableEq E]
    {N : NormalFactorGraph F Empty E Bool} {θ : ℝ}
    (hN : IsRegularTernaryLogSupermodularNFG N θ) (hθ0 : 1 / 5 ≤ θ) (hθ1 : θ ≤ 1) :
    (N.degreeMBethePartitionSum 2) ^ 2 =
      (N.spaBethePartitionSum (uniformSPAMessage 1)) ^ 2 *
        (1 + ∑ a ∈ @Finset.filter (NormalFactorGraph.Config Empty E (Bool × Bool))
            (fun a ↦ IsValidDCTConfig N θ a ∧ a ≠ fun _ ↦ (false, false))
            (Classical.decPred _) Finset.univ,
          (dctLCTNFG N θ).globalFun a /
            (N.spaBethePartitionSum (uniformSPAMessage 1)) ^ 2) := by
  classical
  have hZB_pos : 0 < N.spaBethePartitionSum (uniformSPAMessage 1) := by
    rw [(regularTernary_spaBethePartitionSum hN hθ0 hθ1).2.2]
    positivity
  have hZB2_ne : (N.spaBethePartitionSum (uniformSPAMessage 1)) ^ 2 ≠ 0 :=
    (sq_pos_of_pos hZB_pos).ne'
  let a₀ : NormalFactorGraph.Config Empty E (Bool × Bool) := fun _ ↦ (false, false)
  have ha₀_eq : a₀ = cycleCodeToZeroOneDCT (0 : E → ZMod 2) := by
    funext q
    rcases q with h | e
    · exact Empty.elim h
    · simp [a₀, cycleCodeToZeroOneDCT]
  have ha₀_val : (dctLCTNFG N θ).globalFun a₀ =
      (N.spaBethePartitionSum (uniformSPAMessage 1)) ^ 2 := by
    rw [ha₀_eq, globalFun_dctLCTNFG_of_mem_cycleCode hN hθ0 hθ1 (lctCycleCode N).zero_mem,
      hammingNorm_zero, pow_zero, mul_one]
  have hzero_of_not_valid : ∀ a : NormalFactorGraph.Config Empty E (Bool × Bool),
      ¬ IsValidDCTConfig N θ a → (dctLCTNFG N θ).globalFun a = 0 := by
    intro a hnot
    simp only [IsValidDCTConfig, not_and_or, not_forall, Classical.not_not] at hnot
    rcases hnot with ⟨e, he⟩ | ⟨f, hf⟩
    · let p := N.fullAttach e false
      have hp_port : N.portEquiv p = Sum.inr (e, false) := N.portEquiv_fullAttach e false
      have hloc : (dctLCTNFG N θ).localConfig a p.1 p.2 = (true, false) := by
        dsimp only [dctLCTNFG, NormalFactorGraph.localConfig, NormalFactorGraph.edgeOfPort]
        rw [hp_port]
        exact he
      have hpot : (dctLCTNFG N θ).potential p.1 ((dctLCTNFG N θ).localConfig a p.1) = 0 := by
        dsimp only [dctLCTNFG]
        refine dctLCTPotential_eq_zero_of_eq_true_false
          (i := ⟨p.2.1, (hN.arity_eq_three p.1) ▸ p.2.2⟩) ?_
        simp only [p.2.2, ↓reduceDIte]
        exact hloc
      exact Finset.prod_eq_zero (Finset.mem_univ p.1) hpot
    · exact Finset.prod_eq_zero (Finset.mem_univ f) hf
  have ha₀_valid : IsValidDCTConfig N θ a₀ := by
    by_contra h
    exact hZB2_ne (ha₀_val ▸ hzero_of_not_valid a₀ h)
  set V : Finset (NormalFactorGraph.Config Empty E (Bool × Bool)) :=
    @Finset.filter _ (fun a ↦ IsValidDCTConfig N θ a) (Classical.decPred _) Finset.univ
  set V' : Finset (NormalFactorGraph.Config Empty E (Bool × Bool)) :=
    @Finset.filter _ (fun a ↦ IsValidDCTConfig N θ a ∧ a ≠ a₀) (Classical.decPred _) Finset.univ
  have hpart_V : (dctLCTNFG N θ).partitionSum = ∑ a ∈ V, (dctLCTNFG N θ).globalFun a := by
    rw [NormalFactorGraph.partitionSum]
    refine (Finset.sum_subset (Finset.subset_univ V) fun a _ ha ↦ ?_).symm
    exact hzero_of_not_valid a (by simpa [V] using ha)
  have hsplit : V = insert a₀ V' := by
    ext a
    simp only [V, V', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hv
      by_cases h0 : a = a₀
      · exact Or.inl h0
      · exact Or.inr ⟨hv, h0⟩
    · rintro (rfl | ⟨hv, _⟩)
      · exact ha₀_valid
      · exact hv
  have ha₀_not_mem : a₀ ∉ V' := by simp [V']
  rw [sq_degreeTwoBethePartitionSum_eq_partitionSum_dctLCTNFG hN (by linarith),
    hpart_V, hsplit, Finset.sum_insert ha₀_not_mem, ha₀_val]
  have hterm : ∀ a ∈ V', (dctLCTNFG N θ).globalFun a =
      (N.spaBethePartitionSum (uniformSPAMessage 1)) ^ 2 *
        ((dctLCTNFG N θ).globalFun a /
          (N.spaBethePartitionSum (uniformSPAMessage 1)) ^ 2) := by
    intro a _
    exact (mul_div_cancel₀ _ hZB2_ne).symm
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  ring

/-- Theorem (Section V-D): for every $(2,3)$-regular closed ternary log-supermodular NFG
$\mathcal{N}$ with $1/5 \le \theta \le 1$, the double-cover Bethe partition sum satisfies
$$Z(\mathcal{N}) \cdot Z_{\mathrm{B}}(\mathcal{N}) \le \bigl(Z_{\mathrm{B},2}(\mathcal{N})\bigr)^2
\quad\text{and}\quad
\rho(\mathcal{N}) = \frac{Z(\mathcal{N}) \cdot Z_{\mathrm{B}}(\mathcal{N})}
{\bigl(Z_{\mathrm{B},2}(\mathcal{N})\bigr)^2} \le 1.$$ -/
theorem betheRatio_le_one {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]
    {N : NormalFactorGraph F Empty E Bool} {θ : ℝ}
    (hN : IsRegularTernaryLogSupermodularNFG N θ) (hθ0 : 1 / 5 ≤ θ) (hθ1 : θ ≤ 1) :
    N.partitionSum * N.spaBethePartitionSum (uniformSPAMessage 1) ≤
      (N.degreeMBethePartitionSum 2) ^ 2 ∧
    N.betheRatio (N.spaBethePartitionSum (uniformSPAMessage 1)) ≤ 1 := by
  classical
  have hZB_pos : 0 < N.spaBethePartitionSum (uniformSPAMessage 1) := by
    rw [(regularTernary_spaBethePartitionSum hN hθ0 hθ1).2.2]
    positivity
  have hsq_pos : 0 < (N.spaBethePartitionSum (uniformSPAMessage 1)) ^ 2 := sq_pos_of_pos hZB_pos
  -- Sum over `(0,1)`-cycles `cycleCodeToZeroOneDCT '' lctCycleCode N`
  -- inside `(dctLCTNFG N θ).partitionSum`
  set C0 : Finset (E → ZMod 2) := Finset.univ.filter fun c : E → ZMod 2 ↦ c ∈ lctCycleCode N
  have hsub : (∑ c ∈ C0, (dctLCTNFG N θ).globalFun (cycleCodeToZeroOneDCT c)) ≤
      (dctLCTNFG N θ).partitionSum := by
    rw [← Finset.sum_image (fun _ _ _ _ h ↦ cycleCodeToZeroOneDCT_injective h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ ↦ ?_
    refine NormalFactorGraph.globalFun_nonneg _ (fun f x ↦ ?_) a
    dsimp only [dctLCTNFG]
    exact dctLCTPotential_nonneg hθ0 hθ1 _
  have h01_sum : (∑ c ∈ C0, (dctLCTNFG N θ).globalFun (cycleCodeToZeroOneDCT c)) =
      N.partitionSum * N.spaBethePartitionSum (uniformSPAMessage 1) := by
    have hterm : ∀ c ∈ C0, (dctLCTNFG N θ).globalFun (cycleCodeToZeroOneDCT c) =
        (N.spaBethePartitionSum (uniformSPAMessage 1)) ^ 2 *
          ((2 - 2 * θ) / (2 + 6 * θ)) ^ hammingNorm c := by
      intro c hc
      simp only [C0, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      exact globalFun_dctLCTNFG_of_mem_cycleCode hN hθ0 hθ1 hc
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have h0_mem : (0 : E → ZMod 2) ∈ C0 := by
      simp [C0]
    set S : Finset (E → ZMod 2) := @Finset.filter (E → ZMod 2)
      (fun c ↦ c ∈ lctCycleCode N ∧ c ≠ 0) (Classical.decPred _) Finset.univ
    have hsplit : C0 = insert 0 S := by
      ext c
      simp only [C0, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hc
        by_cases h0 : c = 0
        · exact Or.inl h0
        · exact Or.inr ⟨hc, h0⟩
      · rintro (rfl | ⟨hc, _⟩)
        · exact (lctCycleCode N).zero_mem
        · exact hc
    rw [hsplit, Finset.sum_insert (by simp [S]), hammingNorm_zero, pow_zero]
    have hloop := partitionSum_eq_bethe_mul_cycleCodeSum hN hθ0 hθ1
    rw [hloop]
    ring
  have hmain : N.partitionSum * N.spaBethePartitionSum (uniformSPAMessage 1) ≤
      (N.degreeMBethePartitionSum 2) ^ 2 := by
    rw [sq_degreeTwoBethePartitionSum_eq_partitionSum_dctLCTNFG hN (by linarith), ← h01_sum]
    exact hsub
  have hZB2_pos : 0 < (N.degreeMBethePartitionSum 2) ^ 2 := by
    have hZ_pos : 0 < N.partitionSum := by
      refine Finset.sum_pos (fun a _ ↦ Finset.prod_pos fun f _ ↦ ?_) Finset.univ_nonempty
      rw [hN.potential_eq]
      unfold ternaryLogSupermodularPotential
      split_ifs <;> linarith
    nlinarith
  refine ⟨hmain, ?_⟩
  rw [NormalFactorGraph.betheRatio, div_le_one hZB2_pos]
  exact hmain

private theorem dctLCTPotential_one_eq_zero_of_ne {y : Fin 3 → Bool × Bool} {i : Fin 3}
    (hi : y i ≠ (false, false)) : dctLCTPotential 1 y = 0 := by
  fin_cases i <;>
    · rcases hy0 : y 0 with ⟨_ | _, _ | _⟩ <;>
      rcases hy1 : y 1 with ⟨_ | _, _ | _⟩ <;>
      rcases hy2 : y 2 with ⟨_ | _, _ | _⟩ <;>
      simp_all [dctLCTPotential]

/-- Strict positivity and $\theta = 1$ sharpness of the ratio bound in Section V-D:
for $1/5 \le \theta \le 1$, $0 < \rho(\mathcal{N}) \le 1$, with $\rho(\mathcal{N}) = 1$
at $\theta = 1$. -/
theorem betheRatio_pos_and_eq_one {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]
    {N : NormalFactorGraph F Empty E Bool} {θ : ℝ}
    (hN : IsRegularTernaryLogSupermodularNFG N θ) (hθ0 : 1 / 5 ≤ θ) (hθ1 : θ ≤ 1) :
    0 < N.betheRatio (N.spaBethePartitionSum (uniformSPAMessage 1)) ∧
    (θ = 1 → N.betheRatio (N.spaBethePartitionSum (uniformSPAMessage 1)) = 1) := by
  have hZB_pos : 0 < N.spaBethePartitionSum (uniformSPAMessage 1) := by
    rw [(regularTernary_spaBethePartitionSum hN hθ0 hθ1).2.2]
    positivity
  have hZ_pos : 0 < N.partitionSum := by
    refine Finset.sum_pos (fun a _ ↦ Finset.prod_pos fun f _ ↦ ?_) Finset.univ_nonempty
    rw [hN.potential_eq]
    unfold ternaryLogSupermodularPotential
    split_ifs <;> linarith
  have hZB2_pos : 0 < (N.degreeMBethePartitionSum 2) ^ 2 :=
    lt_of_lt_of_le (mul_pos hZ_pos hZB_pos) (betheRatio_le_one hN hθ0 hθ1).1
  refine ⟨?_, ?_⟩
  · rw [NormalFactorGraph.betheRatio]
    exact div_pos (mul_pos hZ_pos hZB_pos) hZB2_pos
  · rintro rfl
    have hZ_eq : N.partitionSum = N.spaBethePartitionSum (uniformSPAMessage 1) := by
      rw [partitionSum_eq_bethe_mul_cycleCodeSum hN hθ0 hθ1,
        Finset.sum_eq_zero, add_zero, mul_one]
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      have hne : hammingNorm c ≠ 0 := mt hammingNorm_eq_zero.mp hc.2
      rw [show (2 - 2 * (1 : ℝ)) / (2 + 6 * 1) = 0 by norm_num, zero_pow hne]
    have hZB2_eq : (N.degreeMBethePartitionSum 2) ^ 2 =
        (N.spaBethePartitionSum (uniformSPAMessage 1)) ^ 2 := by
      rw [sq_degreeTwoBethePartitionSum_eq_sq_bethe_mul_dctSum hN hθ0 hθ1,
        Finset.sum_eq_zero, add_zero, mul_one]
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      obtain ⟨q, hq⟩ : ∃ q, a q ≠ (false, false) := by
        by_contra h
        push Not at h
        exact ha.2 (funext h)
      rcases q with h | e₀
      · exact Empty.elim h
      · let p := N.fullAttach e₀ false
        have hp_port : N.portEquiv p = Sum.inr (e₀, false) := N.portEquiv_fullAttach e₀ false
        have hloc : (dctLCTNFG N 1).localConfig a p.1 p.2 ≠ (false, false) := by
          dsimp only [dctLCTNFG, NormalFactorGraph.localConfig, NormalFactorGraph.edgeOfPort]
          rw [hp_port]
          exact hq
        have hpot : (dctLCTNFG N 1).potential p.1 ((dctLCTNFG N 1).localConfig a p.1) = 0 := by
          dsimp only [dctLCTNFG]
          refine dctLCTPotential_one_eq_zero_of_ne
            (i := ⟨p.2.1, (hN.arity_eq_three p.1) ▸ p.2.2⟩) ?_
          simp only [p.2.2, ↓reduceDIte]
          exact hloc
        exact absurd hpot (ha.1.2 p.1)
    rw [NormalFactorGraph.betheRatio, hZ_eq, hZB2_eq, ← sq, div_self (sq_pos_of_pos hZB_pos).ne']

end DCTLoopSeriesAndRatio

end

end Papers.arxiv_2509_19910
