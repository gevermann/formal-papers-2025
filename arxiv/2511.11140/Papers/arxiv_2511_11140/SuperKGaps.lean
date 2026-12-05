module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Ruchiev, Bryn Davies, "Energy
   estimates for wave amplification in quasiperiodic Fibonacci time-modulated media",
   arXiv:2511.11140 (v1), https://arxiv.org/abs/2511.11140v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11140.BlochDispersion

/-!
# Kohmoto Trace Map, Fricke-Vogt Invariant, and Super $k$ Gaps

This module formalizes super $k$ gaps, the Kohmoto trace-map recurrence
`x_{n+3} = x_{n+2} x_{n+1} - x_n`, the Fricke-Vogt dynamical invariant, and super $k$-gap
persistence for Fibonacci time quasicrystals.

## Main declarations

- `InSuperKGap`: super `$k$`-gap membership (`\exists n_0, \forall n \ge n_0`,
  `\mathcal{M}_{\mathcal{F}_n}` lies in a `$k$` gap).
- `fibTrace`, `fibTrace_add_three`: Kohmoto trace-map recurrence
  `x_{n+3} = x_{n+2} x_{n+1} - x_n` (`x_{m+1} = x_m x_{m-1} - x_{m-2}`).
- `frickeInvariant`, `frickeInvariant_fibTrace_const`: Fricke-Vogt invariant
  `I(x, y, z) = x^2 + y^2 + z^2 - x y z - 4` conserved along `fibTrace`.
- `fibTrace_escape_persistence`: strict super-exponential trace growth once `|x_{k+1}| > 2`,
  `|x_{k+2}| > 2`, and `|x_k| \le |x_{k+2}|`.
- `frickeInvariant_su11Form_formula`, `frickeInvariant_blockTransferMatrix_nonneg`: exact
  commutator formula for `frickeInvariant` on `SU(1,1)` and proof that `I \ge 0` for all
  temporal modulation slab blocks `blockTransferMatrix`.
- `inSuperKGap_of_escape_regime`, `inSuperKGap_of_two_consecutive_of_fricke_neg`:
  unconditional proof of `InSuperKGap M_A M_B` once the trace orbit enters the escape regime
  (`2 < |x_{k+1}|`, `2 < |x_{k+2}|`, `|x_k| \le |x_{k+2}|`), and for any two consecutive `$k$`
  gaps whenever `I(x_0, x_1, x_2) < 0`.
- `blockTransferMatrix_consecutive_inKGap_not_persistent_counterexample`: concrete physical
  temporal-slab parameters (`\Omega_0 = 3\pi/4`, `\Omega_A = \pi/4`, `\Omega_B = 9\pi/4`,
  `\tau_0 = \tau_A = \tau_B = 1`, `I = 128/81 > 0`) showing `|x_0| = 8/3 > 2` and
  `|x_1| = 8/3 > 2` can enter a passband `|x_2| = 14/9 < 2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2511.11140v1`):
- `\eqref{eq:kohmoto}` and super `$k$` gaps (`main.tex:191-199`, `\cite{SBGcomment}`) —
  `InSuperKGap`, `fibTrace`, `fibTrace_add_three`, `frickeInvariant`,
  `frickeInvariant_fibTrace_const`, `frickeInvariant_su11Form_formula`,
  `frickeInvariant_blockTransferMatrix_nonneg`, `fibTrace_escape_persistence`,
  `inSuperKGap_of_escape_regime`, `inSuperKGap_of_two_consecutive_of_fricke_neg`,
  `blockTransferMatrix_consecutive_inKGap_not_persistent_counterexample`.

## Formalization Notes

See `README.md#formalization-notes`
(`blockTransferMatrix_consecutive_inKGap_not_persistent_counterexample`) for the super `$k$`-gap
persistence refinement (`\cite{SBGcomment}`).
-/

public section

namespace Papers.arxiv_2511_11140

/-! ### Kohmoto Trace Map, Fricke-Vogt Invariant, and Super $k$ Gaps -/

/-- A pair of modulation transfer matrices `(M_A, M_B)` lies in a **super `$k$` gap** if there
exists `n_0 \in \mathbb{N}` such that `\mathcal{M}_{\mathcal{F}_n}` lies in a `$k$` gap for all
`n \ge n_0`. -/
def InSuperKGap (M_A M_B : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, InKGap (fibTransferMatrix M_A M_B n)

/-- Definitional unfolding of `InSuperKGap`. -/
lemma inSuperKGap_def (M_A M_B : Matrix (Fin 2) (Fin 2) ℂ) :
    InSuperKGap M_A M_B ↔ ∃ n₀ : ℕ, ∀ n ≥ n₀, InKGap (fibTransferMatrix M_A M_B n) := by
  simp [InSuperKGap]

/-- Real trace sequence `x_n = \mathrm{Re}(\mathrm{tr}(\mathcal{M}_{\mathcal{F}_n}))` of the
Fibonacci supercells. -/
def fibTrace (M_A M_B : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) : ℝ :=
  (fibTransferMatrix M_A M_B n).trace.re

/-- Definitional unfolding of `fibTrace`. -/
lemma fibTrace_def (M_A M_B : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) :
    fibTrace M_A M_B n = (fibTransferMatrix M_A M_B n).trace.re := by
  simp [fibTrace]

@[simp]
lemma fibTrace_zero (M_A M_B : Matrix (Fin 2) (Fin 2) ℂ) :
    fibTrace M_A M_B 0 = M_B.trace.re := by
  simp [fibTrace]

@[simp]
lemma fibTrace_one (M_A M_B : Matrix (Fin 2) (Fin 2) ℂ) :
    fibTrace M_A M_B 1 = M_A.trace.re := by
  simp [fibTrace]

@[simp]
lemma fibTrace_two (M_A M_B : Matrix (Fin 2) (Fin 2) ℂ) :
    fibTrace M_A M_B 2 = (M_B * M_A).trace.re := by
  simp [fibTrace, fibTransferMatrix_add_two]

/-- `\mathcal{M}_{\mathcal{F}_n}` lies in a `$k$` gap if and only if `2 < |fibTrace M_A M_B n|`. -/
lemma inKGap_fibTransferMatrix_iff (M_A M_B : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) :
    InKGap (fibTransferMatrix M_A M_B n) ↔ 2 < |fibTrace M_A M_B n| := by
  rw [inKGap_def, fibTrace_def]

/-- For `M_A, M_B \in SU(1,1)`, `(fibTrace M_A M_B n : ℂ)` equals the full complex trace
`(\mathcal{M}_{\mathcal{F}_n}).trace`. -/
lemma coe_fibTrace_eq_trace {M_A M_B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : IsSU11 M_A) (hB : IsSU11 M_B) (n : ℕ) :
    (fibTrace M_A M_B n : ℂ) = (fibTransferMatrix M_A M_B n).trace :=
  (isSU11_trace_eq_re (isSU11_fibTransferMatrix hA hB n)).symm

/-- `2 × 2` Cayley-Hamilton trace identity: for any `2 × 2` matrix `B` with `\det(B) = 1` and any
`2 × 2` matrix `A`, `\mathrm{tr}(A B^2) = \mathrm{tr}(B) \mathrm{tr}(A B) - \mathrm{tr}(A)`. -/
theorem trace_mul_sq_of_det_eq_one (A B : Matrix (Fin 2) (Fin 2) ℂ) (hB : B.det = 1) :
    (A * (B * B)).trace = B.trace * (A * B).trace - A.trace := by
  rw [Matrix.det_fin_two] at hB
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.mul_apply]
  linear_combination -(A 0 0 + A 1 1) * hB

/-- **Kohmoto trace-map recurrence** (`\eqref{eq:kohmoto}`): for any `M_A, M_B \in SU(1,1)` and
every `n \in \mathbb{N}`, `x_{n+3} = x_{n+2} x_{n+1} - x_n`
(equivalently `x_{m+1} = x_m x_{m-1} - x_{m-2}` for `m \ge 2`). -/
theorem fibTrace_add_three {M_A M_B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : IsSU11 M_A) (hB : IsSU11 M_B) (n : ℕ) :
    fibTrace M_A M_B (n + 3) =
      fibTrace M_A M_B (n + 2) * fibTrace M_A M_B (n + 1) - fibTrace M_A M_B n := by
  apply Complex.ofReal_injective
  push_cast
  rw [coe_fibTrace_eq_trace hA hB (n + 3), coe_fibTrace_eq_trace hA hB (n + 2),
    coe_fibTrace_eq_trace hA hB (n + 1), coe_fibTrace_eq_trace hA hB n]
  have hrec3 : fibTransferMatrix M_A M_B (n + 3) =
      fibTransferMatrix M_A M_B (n + 1) * fibTransferMatrix M_A M_B (n + 2) :=
    fibTransferMatrix_add_two M_A M_B (n + 1)
  have hrec2 : fibTransferMatrix M_A M_B (n + 2) =
      fibTransferMatrix M_A M_B n * fibTransferMatrix M_A M_B (n + 1) :=
    fibTransferMatrix_add_two M_A M_B n
  rw [hrec3, hrec2, Matrix.trace_mul_comm, Matrix.mul_assoc,
    trace_mul_sq_of_det_eq_one _ _ (det_fibTransferMatrix_eq_one hA hB (n + 1)), mul_comm]

/-- Fricke-Vogt dynamical invariant `I(x, y, z) = x^2 + y^2 + z^2 - x y z - 4` of the
Kohmoto trace map. -/
def frickeInvariant (x y z : ℝ) : ℝ :=
  x ^ 2 + y ^ 2 + z ^ 2 - x * y * z - 4

/-- Definitional unfolding of `frickeInvariant`. -/
lemma frickeInvariant_def (x y z : ℝ) :
    frickeInvariant x y z = x ^ 2 + y ^ 2 + z ^ 2 - x * y * z - 4 := by
  simp [frickeInvariant]

/-- One step `(x, y, z) \mapsto (y, z, z y - x)` of the Kohmoto trace map preserves
`frickeInvariant`. -/
theorem frickeInvariant_step (x y z : ℝ) :
    frickeInvariant y z (z * y - x) = frickeInvariant x y z := by
  simp only [frickeInvariant_def]
  ring

/-- Along any Fibonacci supercell trace sequence `x_n = fibTrace M_A M_B n` with
`M_A, M_B \in SU(1,1)`, `frickeInvariant` is independent of `n`. -/
theorem frickeInvariant_fibTrace_const {M_A M_B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : IsSU11 M_A) (hB : IsSU11 M_B) (n : ℕ) :
    frickeInvariant (fibTrace M_A M_B n) (fibTrace M_A M_B (n + 1)) (fibTrace M_A M_B (n + 2)) =
      frickeInvariant (fibTrace M_A M_B 0) (fibTrace M_A M_B 1) (fibTrace M_A M_B 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show n + 1 + 1 = n + 2 from rfl, show n + 1 + 2 = n + 3 from rfl,
      fibTrace_add_three hA hB n, frickeInvariant_step]
    exact ih

/-- Single-block modulation transfer matrix `M(\Omega_j) M(\Omega_0)` consisting of free
propagation in background `\Omega_0` for duration `\tau_0` followed by slab `\Omega_1` of
duration `\tau_1`. -/
noncomputable def blockTransferMatrix (Ω₀ Ω₁ τ₀ τ₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  slabTransferMatrix Ω₀ Ω₁ τ₁ * propTransferMatrix Ω₀ τ₀

/-- Definitional unfolding of `blockTransferMatrix`. -/
lemma blockTransferMatrix_def (Ω₀ Ω₁ τ₀ τ₁ : ℝ) :
    blockTransferMatrix Ω₀ Ω₁ τ₀ τ₁ =
      slabTransferMatrix Ω₀ Ω₁ τ₁ * propTransferMatrix Ω₀ τ₀ := by
  simp [blockTransferMatrix]

/-- `blockTransferMatrix Ω₀ Ω₁ τ₀ τ₁` belongs to `SU(1,1)` whenever `\Omega_0 > 0` and
`\Omega_1 > 0`. -/
theorem isSU11_blockTransferMatrix {Ω₀ Ω₁ : ℝ} (hΩ₀ : 0 < Ω₀) (hΩ₁ : 0 < Ω₁) (τ₀ τ₁ : ℝ) :
    IsSU11 (blockTransferMatrix Ω₀ Ω₁ τ₀ τ₁) :=
  isSU11_mul (isSU11_slabTransferMatrix hΩ₀ hΩ₁ τ₁) (isSU11_propTransferMatrix Ω₀ τ₀)

/-- Explicit real trace of a single modulation block `blockTransferMatrix Ω₀ Ω₁ τ₀ τ₁`. -/
theorem trace_re_blockTransferMatrix (Ω₀ Ω₁ τ₀ τ₁ : ℝ) :
    (blockTransferMatrix Ω₀ Ω₁ τ₀ τ₁).trace.re =
      2 * (Real.cos (Ω₁ * τ₁) * Real.cos (Ω₀ * τ₀) -
        ((Ω₁ / Ω₀ + Ω₀ / Ω₁) / 2) * Real.sin (Ω₁ * τ₁) * Real.sin (Ω₀ * τ₀)) := by
  have heuler_pos : Complex.exp (Complex.I * (Ω₀ : ℂ) * (τ₀ : ℂ)) =
      (Real.cos (Ω₀ * τ₀) : ℂ) + Complex.I * (Real.sin (Ω₀ * τ₀) : ℂ) := by
    have harg : Complex.I * (Ω₀ : ℂ) * (τ₀ : ℂ) = ((Ω₀ * τ₀ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have heuler_neg : Complex.exp (-Complex.I * (Ω₀ : ℂ) * (τ₀ : ℂ)) =
      (Real.cos (Ω₀ * τ₀) : ℂ) - Complex.I * (Real.sin (Ω₀ * τ₀) : ℂ) := by
    have harg : -Complex.I * (Ω₀ : ℂ) * (τ₀ : ℂ) = ((-(Ω₀ * τ₀) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  simp only [blockTransferMatrix, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply,
    Matrix.mul_apply, slabTransferMatrix_zero_zero, slabTransferMatrix_zero_one,
    slabTransferMatrix_one_zero, slabTransferMatrix_one_one, propTransferMatrix_zero_zero,
    propTransferMatrix_zero_one, propTransferMatrix_one_zero, propTransferMatrix_one_one,
    heuler_pos, heuler_neg, ← Complex.ofReal_div, mul_zero, add_zero, zero_add, Complex.add_re,
    Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  ring

/-- Escape lemma for Kohmoto trace sequences: if at step `k` we have `2 < |x_{k+1}|`,
`2 < |x_{k+2}|`, and `|x_k| ≤ |x_{k+2}|`, then `2 < |x_{k+1+d}|` for all `d \ge 0` and
`|x_{k+d}| < |x_{k+1+d}|` for all `d \ge 2` (strictly growing trace magnitudes from `k + 2`). -/
theorem fibTrace_escape_persistence {M_A M_B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : IsSU11 M_A) (hB : IsSU11 M_B) {k : ℕ}
    (hk1 : 2 < |fibTrace M_A M_B (k + 1)|)
    (hk2 : 2 < |fibTrace M_A M_B (k + 2)|)
    (hle : |fibTrace M_A M_B k| ≤ |fibTrace M_A M_B (k + 2)|) :
    ∀ d : ℕ, 2 < |fibTrace M_A M_B (k + 1 + d)| ∧
      (2 ≤ d → |fibTrace M_A M_B (k + d)| < |fibTrace M_A M_B (k + 1 + d)|) := by
  have hstep : ∀ j : ℕ,
      2 < |fibTrace M_A M_B (j + 1)| →
      2 < |fibTrace M_A M_B (j + 2)| →
      |fibTrace M_A M_B j| ≤ |fibTrace M_A M_B (j + 2)| →
      |fibTrace M_A M_B (j + 1)| < |fibTrace M_A M_B (j + 3)| ∧
        |fibTrace M_A M_B (j + 2)| < |fibTrace M_A M_B (j + 3)| := by
    intro j hj1 hj2 hjle
    have hrec := fibTrace_add_three hA hB j
    have htri : |fibTrace M_A M_B (j + 2)| * |fibTrace M_A M_B (j + 1)| - |fibTrace M_A M_B j| ≤
        |fibTrace M_A M_B (j + 3)| := by
      rw [hrec, ← abs_mul]
      linarith [abs_sub_abs_le_abs_sub (fibTrace M_A M_B (j + 2) * fibTrace M_A M_B (j + 1))
        (fibTrace M_A M_B j)]
    have hgt2 : |fibTrace M_A M_B (j + 2)| < |fibTrace M_A M_B (j + 3)| := by
      have : |fibTrace M_A M_B (j + 2)| * 2 <
          |fibTrace M_A M_B (j + 2)| * |fibTrace M_A M_B (j + 1)| :=
        mul_lt_mul_of_pos_left hj1 (by linarith)
      linarith
    have hgt1 : |fibTrace M_A M_B (j + 1)| < |fibTrace M_A M_B (j + 3)| := by
      by_cases hcmp : |fibTrace M_A M_B (j + 1)| ≤ |fibTrace M_A M_B (j + 2)|
      · linarith
      · push Not at hcmp
        have hcalc : |fibTrace M_A M_B (j + 1)| <
            |fibTrace M_A M_B (j + 2)| * |fibTrace M_A M_B (j + 1)| - |fibTrace M_A M_B j| := by
          nlinarith
        linarith
    exact ⟨hgt1, hgt2⟩
  have hbase2 : |fibTrace M_A M_B (k + 1)| < |fibTrace M_A M_B (k + 3)| ∧
      |fibTrace M_A M_B (k + 2)| < |fibTrace M_A M_B (k + 3)| :=
    hstep k hk1 hk2 hle
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    match d with
    | 0 => exact ⟨hk1, fun h ↦ absurd h (by omega)⟩
    | 1 => exact ⟨hk2, fun h ↦ absurd h (by omega)⟩
    | 2 =>
      refine ⟨?_, fun _ ↦ hbase2.2⟩
      linarith [hbase2.2]
    | d' + 3 =>
      have ih1 := ih (d' + 1) (by omega)
      have ih2 := ih (d' + 2) (by omega)
      have hj1 : 2 < |fibTrace M_A M_B ((k + 1 + d') + 1)| := by
        rw [show (k + 1 + d') + 1 = k + 1 + (d' + 1) by omega]; exact ih1.1
      have hj2 : 2 < |fibTrace M_A M_B ((k + 1 + d') + 2)| := by
        rw [show (k + 1 + d') + 2 = k + 1 + (d' + 2) by omega]; exact ih2.1
      have hcmp12 : |fibTrace M_A M_B ((k + 1 + d') + 1)| <
          |fibTrace M_A M_B ((k + 1 + d') + 2)| := by
        rw [show (k + 1 + d') + 1 = k + (d' + 2) by omega,
          show (k + 1 + d') + 2 = k + 1 + (d' + 2) by omega]
        exact ih2.2 (by omega)
      have hjle : |fibTrace M_A M_B (k + 1 + d')| ≤ |fibTrace M_A M_B ((k + 1 + d') + 2)| := by
        cases d' with
        | zero => exact le_of_lt hbase2.1
        | succ m =>
          have h01 : |fibTrace M_A M_B (k + (m + 2))| < |fibTrace M_A M_B (k + 1 + (m + 2))| :=
            ih1.2 (by omega)
          rw [show k + (m + 2) = k + 1 + (m + 1) by omega,
            show k + 1 + (m + 2) = (k + 1 + (m + 1)) + 1 by omega] at h01
          exact le_of_lt (lt_trans h01 hcmp12)
      obtain ⟨_, hgt3⟩ := hstep (k + 1 + d') hj1 hj2 hjle
      have hj2' : 2 < |fibTrace M_A M_B (k + (d' + 3))| := by
        rwa [show k + (d' + 3) = (k + 1 + d') + 2 by omega]
      have hgt3' : |fibTrace M_A M_B (k + (d' + 3))| <
          |fibTrace M_A M_B (k + 1 + (d' + 3))| := by
        rwa [show k + (d' + 3) = (k + 1 + d') + 2 by omega,
          show k + 1 + (d' + 3) = (k + 1 + d') + 3 by omega]
      exact ⟨lt_trans hj2' hgt3', fun _ ↦ hgt3'⟩

/-- Exact commutator identity for the Fricke-Vogt invariant of two `SU(1,1)` matrices
`M_B = mat2 a₁ b₁ (star b₁) (star a₁)` and `M_A = mat2 a₂ b₂ (star b₂) (star a₂)`:
`I(\mathrm{Re}\,\mathrm{tr}(M_B), \mathrm{Re}\,\mathrm{tr}(M_A), \mathrm{Re}\,\mathrm{tr}(M_B M_A))
  = 4 |\mathrm{Im}(a_2) b_1 - \mathrm{Im}(a_1) b_2|^2 - 4 (\mathrm{Im}(b_2 \bar{b}_1))^2`. -/
theorem frickeInvariant_su11Form_formula {a₁ b₁ a₂ b₂ : ℂ}
    (hdet₁ : (mat2 a₁ b₁ (star b₁) (star a₁)).det = 1)
    (hdet₂ : (mat2 a₂ b₂ (star b₂) (star a₂)).det = 1) :
    frickeInvariant
        (mat2 a₁ b₁ (star b₁) (star a₁)).trace.re
        (mat2 a₂ b₂ (star b₂) (star a₂)).trace.re
        (mat2 a₁ b₁ (star b₁) (star a₁) * mat2 a₂ b₂ (star b₂) (star a₂)).trace.re =
      4 * ((a₂.im * b₁.re - a₁.im * b₂.re) ^ 2 + (a₂.im * b₁.im - a₁.im * b₂.im) ^ 2) -
        4 * (b₂ * star b₁).im ^ 2 := by
  have hd1 : a₁.re ^ 2 + a₁.im ^ 2 - b₁.re ^ 2 - b₁.im ^ 2 = 1 := by
    have h := congr_arg Complex.re hdet₁
    simp only [det_mat2, Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.one_re] at h
    linarith
  have hd2 : a₂.re ^ 2 + a₂.im ^ 2 - b₂.re ^ 2 - b₂.im ^ 2 = 1 := by
    have h := congr_arg Complex.re hdet₂
    simp only [det_mat2, Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.one_re] at h
    linarith
  have h1 : a₁.re ^ 2 = 1 - a₁.im ^ 2 + b₁.re ^ 2 + b₁.im ^ 2 := by linarith
  have h2 : a₂.re ^ 2 = 1 - a₂.im ^ 2 + b₂.re ^ 2 + b₂.im ^ 2 := by linarith
  simp only [frickeInvariant_def, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply,
    Matrix.mul_apply, mat2_zero_zero, mat2_zero_one, mat2_one_zero, mat2_one_one,
    Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  linear_combination
    4 * (a₂.im ^ 2 - b₂.re ^ 2 - b₂.im ^ 2) * h1 + 4 * (1 - a₁.re ^ 2) * h2

/-- Helper factoring `blockTransferMatrix` into `mat2 a b (star b) (star a)`. -/
private lemma blockTransferMatrix_eq_su11Form (Ω₀ Ω₁ τ₀ τ₁ : ℝ) :
    let ePos := Complex.exp (Complex.I * (Ω₀ : ℂ) * (τ₀ : ℂ))
    let eNeg := Complex.exp (-Complex.I * (Ω₀ : ℂ) * (τ₀ : ℂ))
    let p : ℂ := ((Ω₁ : ℂ) / (Ω₀ : ℂ) + (Ω₀ : ℂ) / (Ω₁ : ℂ)) / 2
    let m : ℝ := (Ω₁ / Ω₀ - Ω₀ / Ω₁) / 2
    let a : ℂ := ((Real.cos (Ω₁ * τ₁) : ℂ) - Complex.I * p * (Real.sin (Ω₁ * τ₁) : ℂ)) * eNeg
    let b : ℂ := (-Complex.I * (m : ℂ) * (Real.sin (Ω₁ * τ₁) : ℂ)) * ePos
    blockTransferMatrix Ω₀ Ω₁ τ₀ τ₁ = mat2 a b (star b) (star a) := by
  intro ePos eNeg p m a b
  have hstar_ePos : star ePos = eNeg := by
    change starRingEnd ℂ (Complex.exp (Complex.I * (Ω₀ : ℂ) * (τ₀ : ℂ))) =
      Complex.exp (-Complex.I * (Ω₀ : ℂ) * (τ₀ : ℂ))
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal]
  have hstar_eNeg : star eNeg = ePos := by
    change starRingEnd ℂ (Complex.exp (-Complex.I * (Ω₀ : ℂ) * (τ₀ : ℂ))) =
      Complex.exp (Complex.I * (Ω₀ : ℂ) * (τ₀ : ℂ))
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal]
  have hstar_p : star p = p := by
    dsimp [p]
    simp [Complex.conj_ofReal, Complex.conj_ofNat]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [blockTransferMatrix, Matrix.mul_apply, Fin.sum_univ_two, a, p, eNeg]
  · simp [blockTransferMatrix, Matrix.mul_apply, Fin.sum_univ_two, b, m, ePos]
  · simp only [blockTransferMatrix, Matrix.mul_apply, Fin.sum_univ_two, Fin.mk_one, Fin.zero_eta,
      slabTransferMatrix_one_zero, slabTransferMatrix_one_one, propTransferMatrix_zero_zero,
      propTransferMatrix_one_zero, mat2_one_zero, mul_zero, add_zero, b, star_mul, star_neg,
      hstar_ePos]
    simp only [Complex.star_def, Complex.conj_I, Complex.conj_ofReal, m, eNeg]
    push_cast
    ring
  · simp only [blockTransferMatrix, Matrix.mul_apply, Fin.sum_univ_two, Fin.mk_one,
      slabTransferMatrix_one_zero, slabTransferMatrix_one_one, propTransferMatrix_zero_one,
      propTransferMatrix_one_one, mat2_one_one, mul_zero, zero_add, a, star_mul, star_sub,
      hstar_p, hstar_eNeg]
    simp only [Complex.star_def, Complex.conj_I, Complex.conj_ofReal, p, ePos]
    ring

/-- For every pair of temporal modulation blocks `M_A = blockTransferMatrix Ω₀ Ω_A τ₀ τ_A` and
`M_B = blockTransferMatrix Ω₀ Ω_B τ₀ τ_B` with `\Omega_0, \Omega_A, \Omega_B > 0`, the
Fricke-Vogt invariant `I(x_0, x_1, x_2)` is non-negative (`I \ge 0`). -/
theorem frickeInvariant_blockTransferMatrix_nonneg {Ω₀ Ω_A Ω_B : ℝ}
    (hΩ₀ : 0 < Ω₀) (hΩ_A : 0 < Ω_A) (hΩ_B : 0 < Ω_B) (τ₀ τ_A τ_B : ℝ) :
    0 ≤ frickeInvariant
      (fibTrace (blockTransferMatrix Ω₀ Ω_A τ₀ τ_A) (blockTransferMatrix Ω₀ Ω_B τ₀ τ_B) 0)
      (fibTrace (blockTransferMatrix Ω₀ Ω_A τ₀ τ_A) (blockTransferMatrix Ω₀ Ω_B τ₀ τ_B) 1)
      (fibTrace (blockTransferMatrix Ω₀ Ω_A τ₀ τ_A) (blockTransferMatrix Ω₀ Ω_B τ₀ τ_B) 2) := by
  let ePos := Complex.exp (Complex.I * (Ω₀ : ℂ) * (τ₀ : ℂ))
  let eNeg := Complex.exp (-Complex.I * (Ω₀ : ℂ) * (τ₀ : ℂ))
  let mA : ℝ := (Ω_A / Ω₀ - Ω₀ / Ω_A) / 2
  let mB : ℝ := (Ω_B / Ω₀ - Ω₀ / Ω_B) / 2
  let a₂ : ℂ := ((Real.cos (Ω_A * τ_A) : ℂ) -
      Complex.I * (((Ω_A : ℂ) / (Ω₀ : ℂ) + (Ω₀ : ℂ) / (Ω_A : ℂ)) / 2) *
        (Real.sin (Ω_A * τ_A) : ℂ)) * eNeg
  let b₂ : ℂ := (-Complex.I * (mA : ℂ) * (Real.sin (Ω_A * τ_A) : ℂ)) * ePos
  let a₁ : ℂ := ((Real.cos (Ω_B * τ_B) : ℂ) -
      Complex.I * (((Ω_B : ℂ) / (Ω₀ : ℂ) + (Ω₀ : ℂ) / (Ω_B : ℂ)) / 2) *
        (Real.sin (Ω_B * τ_B) : ℂ)) * eNeg
  let b₁ : ℂ := (-Complex.I * (mB : ℂ) * (Real.sin (Ω_B * τ_B) : ℂ)) * ePos
  have hMA : blockTransferMatrix Ω₀ Ω_A τ₀ τ_A = mat2 a₂ b₂ (star b₂) (star a₂) :=
    blockTransferMatrix_eq_su11Form Ω₀ Ω_A τ₀ τ_A
  have hMB : blockTransferMatrix Ω₀ Ω_B τ₀ τ_B = mat2 a₁ b₁ (star b₁) (star a₁) :=
    blockTransferMatrix_eq_su11Form Ω₀ Ω_B τ₀ τ_B
  have hdet₁ : (mat2 a₁ b₁ (star b₁) (star a₁)).det = 1 := by
    rw [← hMB]
    exact isSU11_det_eq_one (isSU11_blockTransferMatrix hΩ₀ hΩ_B τ₀ τ_B)
  have hdet₂ : (mat2 a₂ b₂ (star b₂) (star a₂)).det = 1 := by
    rw [← hMA]
    exact isSU11_det_eq_one (isSU11_blockTransferMatrix hΩ₀ hΩ_A τ₀ τ_A)
  have hb_prod : b₂ * star b₁ =
      ((mA * Real.sin (Ω_A * τ_A) * (mB * Real.sin (Ω_B * τ_B)) : ℝ) : ℂ) := by
    have hexp_one : ePos * star ePos = 1 := by
      simp only [ePos, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      have hsum0 : Complex.I * (Ω₀ : ℂ) * (τ₀ : ℂ) +
          starRingEnd ℂ (Complex.I * (Ω₀ : ℂ) * (τ₀ : ℂ)) = 0 := by
        simp [Complex.conj_ofReal]
      rw [hsum0, Complex.exp_zero]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI_star : -Complex.I * star (-Complex.I) = 1 := by
      simp only [star_neg, Complex.star_def, Complex.conj_I]
      linear_combination -hI
    calc
      b₂ * star b₁
        = (-Complex.I * star (-Complex.I)) *
            ((mA : ℂ) * (Real.sin (Ω_A * τ_A) : ℂ) * ((mB : ℂ) * (Real.sin (Ω_B * τ_B) : ℂ))) *
            (ePos * star ePos) := by
          simp only [Complex.star_def, b₂, b₁, map_mul, Complex.conj_ofReal]
          ring
      _ = ((mA * Real.sin (Ω_A * τ_A) * (mB * Real.sin (Ω_B * τ_B)) : ℝ) : ℂ) := by
          rw [hI_star, hexp_one]
          push_cast
          ring
  have hb_im : (b₂ * star b₁).im = 0 := by
    rw [hb_prod, Complex.ofReal_im]
  rw [fibTrace_zero, fibTrace_one, fibTrace_two, hMA, hMB,
    frickeInvariant_su11Form_formula hdet₁ hdet₂, hb_im]
  nlinarith [sq_nonneg (a₂.im * b₁.re - a₁.im * b₂.re), sq_nonneg (a₂.im * b₁.im - a₁.im * b₂.im)]

/-- Super `$k$`-gap escape theorem (`\cite{SBGcomment}`, Davies-Morini Theorem 3.1): for any
`M_A, M_B \in SU(1,1)`, once the trace sequence enters the escape regime
`2 < |\mathrm{tr}(\mathcal{M}_{\mathcal{F}_{k+1}})|`,
`2 < |\mathrm{tr}(\mathcal{M}_{\mathcal{F}_{k+2}})|`, and
`|\mathrm{tr}(\mathcal{M}_{\mathcal{F}_k})| \le |\mathrm{tr}(\mathcal{M}_{\mathcal{F}_{k+2}})|`,
every subsequent supercell `\mathcal{F}_n` (`n \ge k + 1`) lies in a `$k$` gap with strictly
growing trace magnitudes, establishing `InSuperKGap M_A M_B`. -/
theorem inSuperKGap_of_escape_regime {M_A M_B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : IsSU11 M_A) (hB : IsSU11 M_B) {k : ℕ}
    (hk1 : InKGap (fibTransferMatrix M_A M_B (k + 1)))
    (hk2 : InKGap (fibTransferMatrix M_A M_B (k + 2)))
    (hle : |fibTrace M_A M_B k| ≤ |fibTrace M_A M_B (k + 2)|) :
    InSuperKGap M_A M_B := by
  rw [inKGap_fibTransferMatrix_iff] at hk1 hk2
  refine ⟨k + 1, fun n hn ↦ ?_⟩
  rw [inKGap_fibTransferMatrix_iff]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact (fibTrace_escape_persistence hA hB hk1 hk2 hle d).1

private lemma step_fricke_neg {x y z : ℝ} (hI : frickeInvariant x y z < 0)
    (hx : 2 < |x|) (hy : 2 < |y|) : 2 < |z| := by
  rw [frickeInvariant_def] at hI
  have hxyz : x * y * z ≤ |x| * |y| * |z| := by
    simpa [abs_mul] using le_abs_self (x * y * z)
  have hid : (|x| - |y|) ^ 2 + (2 - |z|) * (|x| * |y| - 2 - |z|) =
      |x| ^ 2 + |y| ^ 2 + |z| ^ 2 - 4 - |x| * |y| * |z| := by ring
  rw [sq_abs, sq_abs, sq_abs] at hid
  by_contra hz
  push Not at hz
  have h1 : 0 ≤ (|x| - |y|) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 2 - |z| := by linarith
  have h3 : 0 < |x| * |y| - 2 - |z| := by nlinarith
  nlinarith

/-- In the negative Fricke-Vogt regime `I(x_0, x_1, x_2) < 0` (the classical Schr\"odinger
`SL(2, \mathbb{R})` regime), two consecutive `$k$` gaps at `N` and `N + 1` always persist for
all `n \ge N`. -/
theorem inSuperKGap_of_two_consecutive_of_fricke_neg {M_A M_B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : IsSU11 M_A) (hB : IsSU11 M_B)
    (hI : frickeInvariant (fibTrace M_A M_B 0) (fibTrace M_A M_B 1) (fibTrace M_A M_B 2) < 0)
    {N : ℕ} (hN : InKGap (fibTransferMatrix M_A M_B N))
    (hN1 : InKGap (fibTransferMatrix M_A M_B (N + 1))) :
    ∀ n ≥ N, InKGap (fibTransferMatrix M_A M_B n) := by
  rw [inKGap_fibTransferMatrix_iff] at hN hN1
  have hall : ∀ d : ℕ, 2 < |fibTrace M_A M_B (N + d)| := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      match d with
      | 0 => exact hN
      | 1 => exact hN1
      | m + 2 =>
        have hm := ih m (by omega)
        have hm1 := ih (m + 1) (by omega)
        have hIm : frickeInvariant (fibTrace M_A M_B (N + m))
            (fibTrace M_A M_B (N + m + 1)) (fibTrace M_A M_B (N + m + 2)) < 0 := by
          rw [show N + m + 2 = (N + m) + 2 from rfl, show N + m + 1 = (N + m) + 1 from rfl,
            frickeInvariant_fibTrace_const hA hB (N + m)]
          exact hI
        have hstep := step_fricke_neg hIm hm hm1
        rwa [show N + (m + 2) = N + m + 2 by omega]
  intro n hn
  rw [inKGap_fibTransferMatrix_iff]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact hall d

/-- Concrete physical counterexample (`\Omega_0 = 3\pi/4`, `\Omega_A = \pi/4`, `\Omega_B = 9\pi/4`,
`\tau_0 = \tau_A = \tau_B = 1`, with Fricke-Vogt invariant `I = 128/81 > 0`) showing that for
temporal modulation blocks in `SU(1,1)`, having `$k$` gaps at `\mathcal{F}_0`
(`|x_0| = 8/3 > 2`) and `\mathcal{F}_1` (`|x_1| = 8/3 > 2`) alone—without the growth condition
`|x_N| \le |x_{N+2}|` of `inSuperKGap_of_escape_regime`—does not guarantee `\mathcal{F}_2`
lies in a `$k$` gap (`|x_2| = 14/9 < 2`). -/
theorem blockTransferMatrix_consecutive_inKGap_not_persistent_counterexample :
    let Ω₀ : ℝ := 3 * Real.pi / 4
    let Ω_A : ℝ := Real.pi / 4
    let Ω_B : ℝ := 9 * Real.pi / 4
    let M_A := blockTransferMatrix Ω₀ Ω_A 1 1
    let M_B := blockTransferMatrix Ω₀ Ω_B 1 1
    0 < Ω₀ ∧ 0 < Ω_A ∧ 0 < Ω_B ∧
      InKGap (fibTransferMatrix M_A M_B 0) ∧
      InKGap (fibTransferMatrix M_A M_B 1) ∧
      ¬ InKGap (fibTransferMatrix M_A M_B 2) := by
  intro Ω₀ Ω_A Ω_B M_A M_B
  have hpi : 0 < Real.pi := Real.pi_pos
  have hΩ₀ : 0 < Ω₀ := by dsimp [Ω₀]; linarith
  have hΩ_A : 0 < Ω_A := by dsimp [Ω_A]; linarith
  have hΩ_B : 0 < Ω_B := by dsimp [Ω_B]; linarith
  have hcos_A : Real.cos (Ω_A * 1) = Real.sqrt 2 / 2 := by
    have : Ω_A * 1 = Real.pi / 4 := by dsimp [Ω_A]; ring
    rw [this, Real.cos_pi_div_four]
  have hsin_A : Real.sin (Ω_A * 1) = Real.sqrt 2 / 2 := by
    have : Ω_A * 1 = Real.pi / 4 := by dsimp [Ω_A]; ring
    rw [this, Real.sin_pi_div_four]
  have hcos_B : Real.cos (Ω_B * 1) = Real.sqrt 2 / 2 := by
    have : Ω_B * 1 = Real.pi / 4 + 2 * Real.pi := by dsimp [Ω_B]; ring
    rw [this, Real.cos_add_two_pi, Real.cos_pi_div_four]
  have hsin_B : Real.sin (Ω_B * 1) = Real.sqrt 2 / 2 := by
    have : Ω_B * 1 = Real.pi / 4 + 2 * Real.pi := by dsimp [Ω_B]; ring
    rw [this, Real.sin_add_two_pi, Real.sin_pi_div_four]
  have hcos_0 : Real.cos (Ω₀ * 1) = -(Real.sqrt 2 / 2) := by
    have : Ω₀ * 1 = Real.pi - Real.pi / 4 := by dsimp [Ω₀]; ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hsin_0 : Real.sin (Ω₀ * 1) = Real.sqrt 2 / 2 := by
    have : Ω₀ * 1 = Real.pi - Real.pi / 4 := by dsimp [Ω₀]; ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hp_A : (Ω_A / Ω₀ + Ω₀ / Ω_A) / 2 = 5 / 3 := by
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
    dsimp [Ω_A, Ω₀]
    field_simp [hpi_ne]
    ring
  have hp_B : (Ω_B / Ω₀ + Ω₀ / Ω_B) / 2 = 5 / 3 := by
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
    dsimp [Ω_B, Ω₀]
    field_simp [hpi_ne]
    ring
  have hm_A : (Ω_A / Ω₀ - Ω₀ / Ω_A) / 2 = -(4 / 3) := by
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
    dsimp [Ω_A, Ω₀]
    field_simp [hpi_ne]
    ring
  have hm_B : (Ω_B / Ω₀ - Ω₀ / Ω_B) / 2 = 4 / 3 := by
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
    dsimp [Ω_B, Ω₀]
    field_simp [hpi_ne]
    ring
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hx0 : M_B.trace.re = -(8 / 3) := by
    dsimp [M_B]
    rw [trace_re_blockTransferMatrix, hcos_B, hsin_B, hcos_0, hsin_0, hp_B]
    linear_combination -(4 / 3 : ℝ) * hsq2
  have hx1 : M_A.trace.re = -(8 / 3) := by
    dsimp [M_A]
    rw [trace_re_blockTransferMatrix, hcos_A, hsin_A, hcos_0, hsin_0, hp_A]
    linear_combination -(4 / 3 : ℝ) * hsq2
  have hx2 : (M_B * M_A).trace.re = 14 / 9 := by
    have heuler_pos : Complex.exp (Complex.I * (Ω₀ : ℂ) * (1 : ℂ)) =
        ((-(Real.sqrt 2 / 2) : ℝ) : ℂ) + Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
      have harg : Complex.I * (Ω₀ : ℂ) * (1 : ℂ) = ((Ω₀ * 1 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_0, hsin_0]
      ring
    have heuler_neg : Complex.exp (-Complex.I * (Ω₀ : ℂ) * (1 : ℂ)) =
        ((-(Real.sqrt 2 / 2) : ℝ) : ℂ) - Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
      have harg : -Complex.I * (Ω₀ : ℂ) * (1 : ℂ) = ((-(Ω₀ * 1) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, hcos_0, hsin_0]
      ring
    have hp_Ac : ((Ω_A : ℂ) / (Ω₀ : ℂ) + (Ω₀ : ℂ) / (Ω_A : ℂ)) / 2 = 5 / 3 := by
      have h : (((Ω_A / Ω₀ + Ω₀ / Ω_A) / 2 : ℝ) : ℂ) = ((5 / 3 : ℝ) : ℂ) := congr_arg _ hp_A
      simpa using h
    have hp_Bc : ((Ω_B : ℂ) / (Ω₀ : ℂ) + (Ω₀ : ℂ) / (Ω_B : ℂ)) / 2 = 5 / 3 := by
      have h : (((Ω_B / Ω₀ + Ω₀ / Ω_B) / 2 : ℝ) : ℂ) = ((5 / 3 : ℝ) : ℂ) := congr_arg _ hp_B
      simpa using h
    have hm_Ac : (((Ω_A / Ω₀ - Ω₀ / Ω_A) / 2 : ℝ) : ℂ) = -(4 / 3) := by
      have h : (((Ω_A / Ω₀ - Ω₀ / Ω_A) / 2 : ℝ) : ℂ) = ((-(4 / 3) : ℝ) : ℂ) := congr_arg _ hm_A
      simpa using h
    have hm_Bc : (((Ω_B / Ω₀ - Ω₀ / Ω_B) / 2 : ℝ) : ℂ) = 4 / 3 := by
      have h : (((Ω_B / Ω₀ - Ω₀ / Ω_B) / 2 : ℝ) : ℂ) = ((4 / 3 : ℝ) : ℂ) := congr_arg _ hm_B
      simpa using h
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    have hsq2_c : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast hsq2
    have hMA_su := blockTransferMatrix_eq_su11Form Ω₀ Ω_A 1 1
    have hMB_su := blockTransferMatrix_eq_su11Form Ω₀ Ω_B 1 1
    dsimp only at hMA_su hMB_su
    rw [Complex.ofReal_one, heuler_pos, heuler_neg, hcos_A, hsin_A, hp_Ac, hm_Ac] at hMA_su
    rw [Complex.ofReal_one, heuler_pos, heuler_neg, hcos_B, hsin_B, hp_Bc, hm_Bc] at hMB_su
    have htr_c : (M_B * M_A).trace = (14 / 9 : ℂ) := by
      change (blockTransferMatrix Ω₀ Ω_B 1 1 * blockTransferMatrix Ω₀ Ω_A 1 1).trace = 14 / 9
      rw [hMB_su, hMA_su]
      simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.mul_apply,
        mat2_zero_zero, mat2_zero_one, mat2_one_zero, mat2_one_one, star_mul, star_sub,
        star_add, star_neg, star_div₀, map_ofNat, Complex.star_def, Complex.conj_I,
        Complex.conj_ofReal]
      norm_num
      ring_nf
      rw [show ((Real.sqrt 2 : ℝ) : ℂ) ^ 4 = (((Real.sqrt 2 : ℝ) : ℂ) ^ 2) ^ 2 by ring,
        hsq2_c, hI]
      norm_num
    rw [htr_c]
    norm_num
  refine ⟨hΩ₀, hΩ_A, hΩ_B, ?_, ?_, ?_⟩
  · rw [inKGap_def, fibTransferMatrix_zero, hx0]
    norm_num
  · rw [inKGap_def, fibTransferMatrix_one, hx1]
    norm_num
  · rw [inKGap_def, fibTransferMatrix_add_two, fibTransferMatrix_zero, fibTransferMatrix_one, hx2]
    norm_num

end Papers.arxiv_2511_11140
