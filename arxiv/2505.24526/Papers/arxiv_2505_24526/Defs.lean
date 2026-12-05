module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kobos, "Spaces with the maximal
   projection constant revisited", arXiv:2505.24526 (v2), https://arxiv.org/abs/2505.24526v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EquiangularTightFrame.GerzonBound

/-!
# Tight Frames, Maximal ETFs, and the König–Tomczak-Jaegermann Bound

This module establishes the scalar sign conventions, dimension constants, tight-frame identities,
and maximal equiangular tight frame (ETF) predicates in `EuclideanSpace 𝕜 (Fin n)` used throughout
the formalization of Tomasz Kobos, *Spaces with the maximal projection constant revisited*
(`arXiv:2505.24526v2`), proved under standard Lean axioms.

In `arXiv:2505.24526v2`, the Euclidean inner product on $\mathbb{K}^n$ is linear in the first
argument and conjugate-linear in the second ($\langle x, y \rangle = \sum_r x_r \overline{y_r}$),
which coincides with `⟪y, x⟫_𝕜` on `EuclideanSpace 𝕜 (Fin n)` in Mathlib's conjugate-first
convention.

## Main declarations

- `Papers.arxiv_2505_24526.scalarSign`: unimodular scalar sign $\mathrm{sgn}(z)$ on any
  `RCLike` scalar field `𝕜`, defined by `scalarSign 0 = 1` and `scalarSign z = star z / ‖z‖` for
  `z ≠ 0`, satisfying `‖scalarSign z‖ = 1` and `z * scalarSign z = ‖z‖` for all `z`.
- `Papers.arxiv_2505_24526.konigTomczakBound`: the König–Tomczak-Jaegermann dimension bound
  $\delta_{\mathbb{K}}(n)$, its closed-form algebraic rewritings, and strict monotonicity in `n`.
- `Papers.arxiv_2505_24526.HasTightFrameConstant`: tight frames with constant $\alpha \in 𝕜$
  ($x = \alpha \sum_i \langle x, u_i \rangle u_i$), bridged to `InnerProductSpace.IsParsevalFrame`
  with trace and Parseval norm identities.
- `Papers.arxiv_2505_24526.IsMaximalETF`, `Papers.arxiv_2505_24526.ExistsMaximalETF`: maximal
  equiangular tight frames of cardinality `Matrix.gerzonBound 𝕜 n` in `EuclideanSpace 𝕜 (Fin n)`,
  with explicit witnesses in `ℝ²` and `ℂ²`.

## Source correspondence

Corresponds to Section 1 of `MaxProjConstRevised.tex`
(`arXiv:2505.24526v2`):
- König–Tomczak-Jaegermann constant $\delta_{\mathbb{K}}(n)$ (lines 79–81): `konigTomczakBound`,
  `konigTomczakBound_eq_etf_formula`, `konigTomczakBound_eq_bukhCox_formula`,
  `konigTomczakBound_strictMono`.
- Tight frames, trace identity `\label{eqtrace}` (lines 154–156), and Parseval identity
  `\label{eqnorma}` (lines 159–161): `HasTightFrameConstant`,
  `HasTightFrameConstant.hasSum_norm_sq`, `HasTightFrameConstant.hasSum_norm_inner_sq`.
- Maximal ETFs (lines 82–85, 106–110): `IsMaximalETF`, `ExistsMaximalETF`,
  `isMaximalETF_of_unit_equiangular`, `existsMaximalETF_real_two`, `existsMaximalETF_complex_two`.
- Unimodular scalar sign $\mathrm{sgn}(z)$ (line 152): `scalarSign`, `eq_scalarSign_iff`.

## Formalization notes

None in this module (see `Papers/arxiv_2505_24526/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2505_24526

open scoped InnerProductSpace ComplexConjugate

/-! ### 1. Unimodular Scalar Sign `scalarSign` -/

section ScalarSign

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The unimodular scalar sign $\mathrm{sgn}(z)$ of `z : 𝕜`, defined as `1` for `z = 0` and
`star z / ‖z‖` for `z ≠ 0`, so that `‖scalarSign z‖ = 1` and `z * scalarSign z = (‖z‖ : 𝕜)` for
every `z : 𝕜` (Section 1, line 152 of `arXiv:2505.24526v2`). -/
noncomputable def scalarSign (z : 𝕜) : 𝕜 :=
  if z = 0 then 1 else star z / (‖z‖ : 𝕜)

/-- Defining formula for `scalarSign`. -/
theorem scalarSign_def (z : 𝕜) :
    scalarSign z = if z = 0 then 1 else star z / (‖z‖ : 𝕜) := by rfl

@[simp, grind =]
theorem scalarSign_zero : scalarSign (0 : 𝕜) = 1 := by
  simp [scalarSign_def]

@[simp, grind =]
theorem scalarSign_one : scalarSign (1 : 𝕜) = 1 := by
  simp [scalarSign_def]

@[simp, grind =]
theorem norm_scalarSign (z : 𝕜) : ‖scalarSign z‖ = 1 := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [scalarSign_def, ite_eq_right hz, norm_div, norm_star, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg z)]
    exact div_self (norm_ne_zero_iff.mpr hz)

theorem scalarSign_ne_zero (z : 𝕜) : scalarSign z ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_scalarSign]; exact one_ne_zero)

theorem norm_scalarSign_le_one (z : 𝕜) : ‖scalarSign z‖ ≤ 1 :=
  (norm_scalarSign z).le

@[simp, grind =]
theorem mul_scalarSign (z : 𝕜) : z * scalarSign z = (‖z‖ : 𝕜) := by
  by_cases hz : z = 0
  · simp [hz]
  · have hn : (‖z‖ : 𝕜) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    rw [scalarSign_def, ite_eq_right hz, mul_div_assoc', RCLike.star_def, RCLike.mul_conj,
      sq, mul_div_cancel_right₀ _ hn]

@[simp, grind =]
theorem scalarSign_mul_self (z : 𝕜) : scalarSign z * z = (‖z‖ : 𝕜) := by
  rw [mul_comm, mul_scalarSign]

theorem star_scalarSign (z : 𝕜) : star (scalarSign z) = scalarSign (star z) := by
  by_cases hz : z = 0
  · simp [hz]
  · have hsz : star z ≠ 0 := by simpa using hz
    rw [scalarSign_def, ite_eq_right hz, scalarSign_def, ite_eq_right hsz, star_div₀, star_star,
      norm_star, RCLike.star_def, RCLike.conj_ofReal]

theorem star_scalarSign_mul_norm (z : 𝕜) : star (scalarSign z) * (‖z‖ : 𝕜) = z := by
  by_cases hz : z = 0
  · simp [hz]
  · have hn : (‖z‖ : 𝕜) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    rw [scalarSign_def, ite_eq_right hz, star_div₀, star_star, RCLike.star_def, RCLike.conj_ofReal,
      div_mul_cancel₀ z hn]

theorem norm_mul_star_scalarSign (z : 𝕜) : (‖z‖ : 𝕜) * star (scalarSign z) = z := by
  rw [mul_comm, star_scalarSign_mul_norm]

theorem scalarSign_inv (z : 𝕜) : (scalarSign z)⁻¹ = star (scalarSign z) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [RCLike.star_def, RCLike.mul_conj, norm_scalarSign, RCLike.ofReal_one, one_pow]

theorem scalarSign_ofReal_pos {r : ℝ} (hr : 0 < r) : scalarSign (r : 𝕜) = 1 := by
  have hrk : (r : 𝕜) ≠ 0 := by exact_mod_cast hr.ne'
  rw [scalarSign_def, ite_eq_right hrk, RCLike.star_def, RCLike.conj_ofReal, RCLike.norm_ofReal,
    abs_of_pos hr]
  exact div_self hrk

theorem scalarSign_mul_ofReal_pos {r : ℝ} (hr : 0 < r) (z : 𝕜) :
    scalarSign ((r : 𝕜) * z) = scalarSign z := by
  by_cases hz : z = 0
  · simp [hz]
  · have hrk : (r : 𝕜) ≠ 0 := by exact_mod_cast hr.ne'
    have hrz : (r : 𝕜) * z ≠ 0 := mul_ne_zero hrk hz
    rw [scalarSign_def, ite_eq_right hrz, scalarSign_def, ite_eq_right hz, star_mul',
      RCLike.star_def, RCLike.conj_ofReal, norm_mul,
      RCLike.norm_ofReal, abs_of_pos hr, RCLike.ofReal_mul]
    exact mul_div_mul_left (starRingEnd 𝕜 z) (‖z‖ : 𝕜) hrk

theorem scalarSign_mul_of_norm_eq_one {η : 𝕜} (hη : ‖η‖ = 1) {z : 𝕜} (hz : z ≠ 0) :
    scalarSign (η * z) = star η * scalarSign z := by
  have hη0 : η ≠ 0 := norm_ne_zero_iff.mp (by rw [hη]; exact one_ne_zero)
  have hηz : η * z ≠ 0 := mul_ne_zero hη0 hz
  rw [scalarSign_def, ite_eq_right hηz, scalarSign_def, ite_eq_right hz, star_mul',
    norm_mul, hη, one_mul, mul_div_assoc]

/-- Uniqueness characterization of `scalarSign z` for nonzero `z : 𝕜`: `scalarSign z` is the unique
scalar of norm `1` satisfying `z * s = ‖z‖`. -/
theorem eq_scalarSign_iff {z s : 𝕜} (hz : z ≠ 0) :
    (‖s‖ = 1 ∧ z * s = (‖z‖ : 𝕜)) ↔ s = scalarSign z := by
  refine ⟨fun ⟨_, hzs⟩ ↦ ?_, fun hs ↦ ?_⟩
  · have h1 : z * s = z * scalarSign z := hzs.trans (mul_scalarSign z).symm
    exact mul_left_cancel₀ hz h1
  · subst hs
    exact ⟨norm_scalarSign z, mul_scalarSign z⟩

/-- Polarization identity `|z| - Re(z * w) = (1 / 2) * |z| * |sgn(z) - w|²` for any unimodular
`w : 𝕜` (used in Lemma 4.3 `\label{lemtiuistab}`). -/
theorem norm_sub_re_mul_eq_half_norm_mul_sq (z : 𝕜) {w : 𝕜} (hw : ‖w‖ = 1) :
    ‖z‖ - RCLike.re (z * w) = (1 / 2 : ℝ) * ‖z‖ * ‖scalarSign z - w‖ ^ 2 := by
  by_cases hz : z = 0
  · simp [hz]
  · have h1 : ‖scalarSign z - w‖ ^ 2 = 2 - 2 * RCLike.re (star (scalarSign z) * w) := by
      have hsq : ((‖scalarSign z - w‖ ^ 2 : ℝ) : 𝕜) =
          (scalarSign z - w) * star (scalarSign z - w) := by
        rw [RCLike.star_def, RCLike.mul_conj, RCLike.ofReal_pow]
      have hre := congrArg (RCLike.re (K := 𝕜)) hsq
      rw [RCLike.ofReal_re] at hre
      rw [hre, star_sub, mul_sub, sub_mul, sub_mul,
        RCLike.star_def, RCLike.mul_conj, RCLike.mul_conj,
        norm_scalarSign, hw, RCLike.ofReal_one, one_pow,
        map_sub, map_sub, map_sub, RCLike.one_re]
      have hconj : RCLike.re (scalarSign z * conj w) = RCLike.re (conj (scalarSign z) * w) := by
        have := RCLike.conj_re (scalarSign z * conj w)
        rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] at this
        rw [← this, mul_comm]
      have hcomm : RCLike.re (w * conj (scalarSign z)) = RCLike.re (conj (scalarSign z) * w) := by
        rw [mul_comm]
      linarith [hconj, hcomm]
    have h2 : RCLike.re (z * w) = ‖z‖ * RCLike.re (star (scalarSign z) * w) := by
      calc RCLike.re (z * w)
          = RCLike.re (((‖z‖ : 𝕜) * star (scalarSign z)) * w) := by rw [norm_mul_star_scalarSign]
        _ = RCLike.re ((‖z‖ : 𝕜) * (star (scalarSign z) * w)) := by rw [mul_assoc]
        _ = ‖z‖ * RCLike.re (star (scalarSign z) * w) := RCLike.re_ofReal_mul _ _
    rw [h1, h2]
    ring

end ScalarSign

/-! ### 2. König–Tomczak-Jaegermann Bound $\delta_{\mathbb{K}}(n)$ -/

section KonigTomczakBound

/-- The König–Tomczak-Jaegermann upper bound $\delta_{\mathbb{K}}(n)$ on the absolute projection
constant of `n`-dimensional normed spaces over `𝕜`:
$\frac{2}{n + 1} (1 + \frac{n - 1}{2} \sqrt{n + 2})$ in the real case (`(RCLike.I : 𝕜) = 0`) and
$\frac{1}{n} (1 + (n - 1) \sqrt{n + 1})$ in the complex case (`(RCLike.I : 𝕜) ≠ 0`). -/
noncomputable def konigTomczakBound (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : ℝ :=
  if (RCLike.I : 𝕜) = 0 then
    (2 / ((n : ℝ) + 1)) * (1 + (((n : ℝ) - 1) / 2) * √((n : ℝ) + 2))
  else
    (1 / (n : ℝ)) * (1 + ((n : ℝ) - 1) * √((n : ℝ) + 1))

/-- Defining formula for `konigTomczakBound`. -/
theorem konigTomczakBound_def (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    konigTomczakBound 𝕜 n =
      if (RCLike.I : 𝕜) = 0 then
        (2 / ((n : ℝ) + 1)) * (1 + (((n : ℝ) - 1) / 2) * √((n : ℝ) + 2))
      else
        (1 / (n : ℝ)) * (1 + ((n : ℝ) - 1) * √((n : ℝ) + 1)) := by rfl

@[simp low, grind =]
theorem konigTomczakBound_of_I_eq_zero {𝕜 : Type*} [RCLike 𝕜] (hI : (RCLike.I : 𝕜) = 0) (n : ℕ) :
    konigTomczakBound 𝕜 n =
      (2 / ((n : ℝ) + 1)) * (1 + (((n : ℝ) - 1) / 2) * √((n : ℝ) + 2)) := by
  simp [konigTomczakBound_def, hI]

@[simp low, grind =]
theorem konigTomczakBound_of_I_ne_zero {𝕜 : Type*} [RCLike 𝕜] (hI : (RCLike.I : 𝕜) ≠ 0) (n : ℕ) :
    konigTomczakBound 𝕜 n = (1 / (n : ℝ)) * (1 + ((n : ℝ) - 1) * √((n : ℝ) + 1)) := by
  simp [konigTomczakBound_def, hI]

@[simp, grind =]
theorem konigTomczakBound_real (n : ℕ) :
    konigTomczakBound ℝ n =
      (2 / ((n : ℝ) + 1)) * (1 + (((n : ℝ) - 1) / 2) * √((n : ℝ) + 2)) := by
  simp [konigTomczakBound_def]

@[simp, grind =]
theorem konigTomczakBound_complex (n : ℕ) :
    konigTomczakBound ℂ n = (1 / (n : ℝ)) * (1 + ((n : ℝ) - 1) * √((n : ℝ) + 1)) := by
  simp [konigTomczakBound_def]

@[simp, grind =]
theorem konigTomczakBound_one (𝕜 : Type*) [RCLike 𝕜] : konigTomczakBound 𝕜 1 = 1 := by
  by_cases hI : (RCLike.I : 𝕜) = 0
  · simp [konigTomczakBound_def, hI]; norm_num
  · simp [konigTomczakBound_def, hI]

theorem konigTomczakBound_real_two : konigTomczakBound ℝ 2 = 4 / 3 := by
  rw [konigTomczakBound_real]
  have h4 : √((2 : ℕ) + (2 : ℝ)) = 2 := by
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  rw [h4]
  norm_num

theorem konigTomczakBound_complex_two : konigTomczakBound ℂ 2 = (1 + √3) / 2 := by
  rw [konigTomczakBound_complex]
  norm_num
  ring

/-- Rewriting $\delta_{\mathbb{R}}(n) = \sqrt{n + 2} - \frac{2}{\sqrt{n + 2} + 1}$ in the real
case, making strict monotonicity immediate. -/
theorem konigTomczakBound_eq_sqrt_sub_of_I_eq_zero {𝕜 : Type*} [RCLike 𝕜]
    (hI : (RCLike.I : 𝕜) = 0) (n : ℕ) :
    konigTomczakBound 𝕜 n = √((n : ℝ) + 2) - 2 / (√((n : ℝ) + 2) + 1) := by
  rw [konigTomczakBound_of_I_eq_zero hI]
  set s : ℝ := √((n : ℝ) + 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = (n : ℝ) + 2 := Real.sq_sqrt (by positivity)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hs1 : (0 : ℝ) < s + 1 := by positivity
  field_simp [hn1.ne', hs1.ne']
  nlinarith

/-- Rewriting $\delta_{\mathbb{C}}(n) = \sqrt{n + 1} - \frac{1}{\sqrt{n + 1} + 1}$ in the complex
case (`n ≥ 1`), making strict monotonicity immediate. -/
theorem konigTomczakBound_eq_sqrt_sub_of_I_ne_zero {𝕜 : Type*} [RCLike 𝕜]
    (hI : (RCLike.I : 𝕜) ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    konigTomczakBound 𝕜 n = √((n : ℝ) + 1) - 1 / (√((n : ℝ) + 1) + 1) := by
  rw [konigTomczakBound_of_I_ne_zero hI]
  set s : ℝ := √((n : ℝ) + 1)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hs1 : (0 : ℝ) < s + 1 := by positivity
  field_simp [hn_pos.ne', hs1.ne']
  nlinarith

/-- Strict monotonicity of $\delta_{\mathbb{K}}(n)$ for `1 ≤ m < n`. -/
theorem konigTomczakBound_strictMono (𝕜 : Type*) [RCLike 𝕜] {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m < n) : konigTomczakBound 𝕜 m < konigTomczakBound 𝕜 n := by
  have hcast : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
  by_cases hI : (RCLike.I : 𝕜) = 0
  · rw [konigTomczakBound_eq_sqrt_sub_of_I_eq_zero hI m,
      konigTomczakBound_eq_sqrt_sub_of_I_eq_zero hI n]
    have hsq : √((m : ℝ) + 2) < √((n : ℝ) + 2) :=
      Real.sqrt_lt_sqrt (by positivity) (by linarith)
    have hdiv : 2 / (√((n : ℝ) + 2) + 1) < 2 / (√((m : ℝ) + 2) + 1) :=
      div_lt_div_of_pos_left two_pos (by positivity) (by linarith)
    linarith
  · rw [konigTomczakBound_eq_sqrt_sub_of_I_ne_zero hI hm,
      konigTomczakBound_eq_sqrt_sub_of_I_ne_zero hI (by omega)]
    have hsq : √((m : ℝ) + 1) < √((n : ℝ) + 1) :=
      Real.sqrt_lt_sqrt (by positivity) (by linarith)
    have hdiv : 1 / (√((n : ℝ) + 1) + 1) < 1 / (√((m : ℝ) + 1) + 1) :=
      div_lt_div_of_pos_left one_pos (by positivity) (by linarith)
    linarith

theorem one_le_konigTomczakBound (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ konigTomczakBound 𝕜 n := by
  rcases eq_or_lt_of_le hn with rfl | hlt
  · simp
  · exact (konigTomczakBound_one 𝕜).symm.trans_le (konigTomczakBound_strictMono 𝕜 le_rfl hlt).le

theorem one_lt_konigTomczakBound (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n) :
    1 < konigTomczakBound 𝕜 n :=
  (konigTomczakBound_one 𝕜) ▸ konigTomczakBound_strictMono 𝕜 le_rfl (by omega)

theorem konigTomczakBound_pos (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n) :
    0 < konigTomczakBound 𝕜 n :=
  zero_lt_one.trans_le (one_le_konigTomczakBound 𝕜 hn)

private lemma cast_gerzonBound_of_I_eq_zero {𝕜 : Type*} [RCLike 𝕜] (hI : (RCLike.I : 𝕜) = 0)
    (n : ℕ) : (Matrix.gerzonBound 𝕜 n : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  rw [Matrix.gerzonBound_of_I_eq_zero hI]
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self n
  rw [show n * (n + 1) = 2 * k by omega, Nat.mul_div_cancel_left k two_pos]
  have hk_real : (2 * k : ℝ) = (n : ℝ) * ((n : ℝ) + 1) := by
    exact_mod_cast (show 2 * k = n * (n + 1) by omega)
  linarith

/-- Expressing $\delta_{\mathbb{K}}(n)$ in terms of $d_{\mathbb{K}}(n)$ and
$\varphi_{\mathbb{K}}(n)$: $\delta_{\mathbb{K}}(n) = \frac{n}{d} ((d - 1)\varphi + 1)$. -/
theorem konigTomczakBound_eq_etf_formula (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n) :
    konigTomczakBound 𝕜 n =
      ((n : ℝ) / Matrix.gerzonBound 𝕜 n) *
        (((Matrix.gerzonBound 𝕜 n : ℝ) - 1) * Matrix.welchMaxCoherence 𝕜 n + 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  by_cases hI : (RCLike.I : 𝕜) = 0
  · rw [konigTomczakBound_of_I_eq_zero hI, cast_gerzonBound_of_I_eq_zero hI,
      Matrix.welchMaxCoherence_of_I_eq_zero hI]
    set s : ℝ := √((n : ℝ) + 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hs2 : s ^ 2 = (n : ℝ) + 2 := Real.sq_sqrt (by positivity)
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    field_simp [hn_pos.ne', hn1.ne', hs_pos.ne']
    nlinarith
  · rw [konigTomczakBound_of_I_ne_zero hI, Matrix.gerzonBound_of_I_ne_zero hI,
      Matrix.welchMaxCoherence_of_I_ne_zero hI]
    push_cast
    set s : ℝ := √((n : ℝ) + 1)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hs2 : s ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
    field_simp [hn_pos.ne', hs_pos.ne']
    nlinarith

private lemma mul_welchMaxCoherence_sq (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n) :
    (0 : ℝ) < Matrix.gerzonBound 𝕜 n ∧
      (n : ℝ) * ((Matrix.gerzonBound 𝕜 n : ℝ) - 1) * Matrix.welchMaxCoherence 𝕜 n ^ 2 =
        (Matrix.gerzonBound 𝕜 n : ℝ) - n := by
  have hd_gt : 1 < Matrix.gerzonBound 𝕜 n := Matrix.one_lt_gerzonBound 𝕜 (by omega)
  have hd_pos : (0 : ℝ) < Matrix.gerzonBound 𝕜 n := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (Matrix.gerzonBound 𝕜 n : ℝ) - 1 := by
    have : (1 : ℝ) < Matrix.gerzonBound 𝕜 n := by exact_mod_cast hd_gt
    linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hφ_sq := Matrix.welchMaxCoherence_sq 𝕜 (d := n) (by omega)
  refine ⟨hd_pos, ?_⟩
  have := (eq_div_iff (mul_pos hn_pos hd1_pos).ne').mp hφ_sq
  linarith

/-- Expressing $\delta_{\mathbb{K}}(n)$ in the Bukh–Cox / Deręgowska–Lewandowska form
$\frac{1}{2\varphi} + \frac{n}{2\varphi} \left(\varphi^2 - \frac{(1 - \varphi)^2}{d}\right)$. -/
theorem konigTomczakBound_eq_bukhCox_formula (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n) :
    konigTomczakBound 𝕜 n =
      1 / (2 * Matrix.welchMaxCoherence 𝕜 n) +
        ((n : ℝ) / (2 * Matrix.welchMaxCoherence 𝕜 n)) *
          (Matrix.welchMaxCoherence 𝕜 n ^ 2 -
            (1 - Matrix.welchMaxCoherence 𝕜 n) ^ 2 / Matrix.gerzonBound 𝕜 n) := by
  rw [konigTomczakBound_eq_etf_formula 𝕜 hn]
  obtain ⟨hd_pos, hrel⟩ := mul_welchMaxCoherence_sq 𝕜 hn
  have hφ_pos : 0 < Matrix.welchMaxCoherence 𝕜 n := Matrix.welchMaxCoherence_pos 𝕜 n
  field_simp [hd_pos.ne', hφ_pos.ne']
  nlinarith

/-- Strict positivity $\varphi_{\mathbb{K}}(n)^2 - \frac{(1 - \varphi_{\mathbb{K}}(n))^2}{d} > 0$
for all `2 ≤ n`, ensuring monotonicity in $\left(\sum_i t_i \|u_i\|\right)^2$ in Theorem 1.1. -/
theorem bukhCox_coeff_pos (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n) :
    0 < Matrix.welchMaxCoherence 𝕜 n ^ 2 -
      (1 - Matrix.welchMaxCoherence 𝕜 n) ^ 2 / Matrix.gerzonBound 𝕜 n := by
  obtain ⟨hd_pos, hrel⟩ := mul_welchMaxCoherence_sq 𝕜 hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [sub_pos, div_lt_iff₀ hd_pos]
  have hnum : (0 : ℝ) < (Matrix.gerzonBound 𝕜 n : ℝ) - 2 * (n : ℝ) +
      2 * (n : ℝ) * Matrix.welchMaxCoherence 𝕜 n := by
    by_cases hI : (RCLike.I : 𝕜) = 0
    · rw [cast_gerzonBound_of_I_eq_zero hI, Matrix.welchMaxCoherence_of_I_eq_zero hI]
      rcases eq_or_lt_of_le hn with rfl | hn3
      · have h4 : √((2 : ℕ) + (2 : ℝ)) = 2 := by
          norm_num
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
        rw [h4]; norm_num
      · have hn3_real : (3 : ℝ) ≤ n := by exact_mod_cast hn3
        have h1 : (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 1) / 2 - 2 * (n : ℝ) := by nlinarith
        have h2 : (0 : ℝ) < 2 * (n : ℝ) * (1 / √((n : ℝ) + 2)) := by positivity
        linarith
    · rw [Matrix.gerzonBound_of_I_ne_zero hI]
      push_cast
      have hn2_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have h1 : (0 : ℝ) ≤ (n : ℝ) ^ 2 - 2 * (n : ℝ) := by nlinarith
      have h2 : (0 : ℝ) < 2 * (n : ℝ) * Matrix.welchMaxCoherence 𝕜 n :=
        mul_pos (by positivity) (Matrix.welchMaxCoherence_pos 𝕜 n)
      linarith
  nlinarith

/-- Key algebraic cancellation in Lemma 3.1:
$\frac{d - n + n \varphi}{d \delta \varphi} = 1$. -/
theorem etf_sign_sum_factor_eq_one (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n) :
    ((Matrix.gerzonBound 𝕜 n : ℝ) - n + n * Matrix.welchMaxCoherence 𝕜 n) /
        ((Matrix.gerzonBound 𝕜 n : ℝ) * konigTomczakBound 𝕜 n *
          Matrix.welchMaxCoherence 𝕜 n) = 1 := by
  obtain ⟨hd_pos, hrel⟩ := mul_welchMaxCoherence_sq 𝕜 hn
  have hδ_pos : 0 < konigTomczakBound 𝕜 n := konigTomczakBound_pos 𝕜 (by omega)
  have hφ_pos : 0 < Matrix.welchMaxCoherence 𝕜 n := Matrix.welchMaxCoherence_pos 𝕜 n
  have hδ := konigTomczakBound_eq_etf_formula 𝕜 hn
  rw [div_eq_one_iff_eq (mul_pos (mul_pos hd_pos hδ_pos) hφ_pos).ne', hδ]
  field_simp [hd_pos.ne']
  nlinarith

end KonigTomczakBound

/-! ### 3. Tight Frames with Constant $\alpha$ and Maximal ETFs in $\mathbb{K}^n$ -/

section TightFramesAndMaximalETFs

/-- A family `u : ι → EuclideanSpace 𝕜 (Fin n)` forms a tight frame with constant `α : 𝕜` in the
sense of Kobos ($x = \alpha \sum_i \langle x, u_i \rangle u_i$, where Kobos's
$\langle x, u_i \rangle$ is `⟪u i, x⟫_𝕜`). -/
def HasTightFrameConstant (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} {ι : Type*} (α : 𝕜)
    (u : ι → EuclideanSpace 𝕜 (Fin n)) : Prop :=
  ∀ x : EuclideanSpace 𝕜 (Fin n), HasSum (fun i ↦ α • ⟪u i, x⟫_𝕜 • u i) x

/-- Defining formula for `HasTightFrameConstant`. -/
theorem hasTightFrameConstant_def (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} {ι : Type*} (α : 𝕜)
    (u : ι → EuclideanSpace 𝕜 (Fin n)) :
    HasTightFrameConstant 𝕜 α u =
      ∀ x : EuclideanSpace 𝕜 (Fin n), HasSum (fun i ↦ α • ⟪u i, x⟫_𝕜 • u i) x := by rfl

@[simp, grind =]
theorem hasTightFrameConstant_iff {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {ι : Type*} {α : 𝕜}
    {u : ι → EuclideanSpace 𝕜 (Fin n)} :
    HasTightFrameConstant 𝕜 α u ↔
      ∀ x : EuclideanSpace 𝕜 (Fin n), HasSum (fun i ↦ α • ⟪u i, x⟫_𝕜 • u i) x := Iff.rfl

theorem hasTightFrameConstant_fintype_iff {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {ι : Type*} [Fintype ι]
    {α : 𝕜} {u : ι → EuclideanSpace 𝕜 (Fin n)} :
    HasTightFrameConstant 𝕜 α u ↔
      ∀ x : EuclideanSpace 𝕜 (Fin n), ∑ i : ι, α • ⟪u i, x⟫_𝕜 • u i = x := by
  rw [hasTightFrameConstant_iff]
  refine forall_congr' fun x ↦ ⟨fun h ↦ (hasSum_fintype _).unique h, fun hx ↦ ?_⟩
  have hf := hasSum_fintype (fun i : ι ↦ α • ⟪u i, x⟫_𝕜 • u i)
  rwa [hx] at hf

/-- Parseval identity `\label{eqnorma}` for a tight frame with constant `1`:
$\sum_i |\langle x, u_i \rangle|^2 = \|x\|^2$. -/
theorem HasTightFrameConstant.hasSum_norm_inner_sq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {ι : Type*}
    {u : ι → EuclideanSpace 𝕜 (Fin n)} (hu : HasTightFrameConstant 𝕜 1 u)
    (x : EuclideanSpace 𝕜 (Fin n)) :
    HasSum (fun i ↦ ‖⟪u i, x⟫_𝕜‖ ^ 2) (‖x‖ ^ 2) := by
  let φ : EuclideanSpace 𝕜 (Fin n) →L[ℝ] ℝ :=
    RCLike.reCLM.comp ((innerSL 𝕜 x).restrictScalars ℝ)
  have hsum := φ.hasSum (hu x)
  have hterm (i : ι) : φ ((1 : 𝕜) • ⟪u i, x⟫_𝕜 • u i) = ‖⟪u i, x⟫_𝕜‖ ^ 2 := by
    dsimp [φ]
    rw [one_smul, inner_smul_right, ← inner_conj_symm (u i) x, mul_comm, RCLike.mul_conj,
      ← RCLike.ofReal_pow, RCLike.ofReal_re, RCLike.norm_conj]
  have hrhs : φ x = ‖x‖ ^ 2 := by
    dsimp [φ]
    rw [inner_self_eq_norm_sq]
  rw [hrhs] at hsum
  exact hsum.congr_fun fun i ↦ (hterm i).symm

theorem HasTightFrameConstant.tsum_norm_inner_sq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {ι : Type*}
    {u : ι → EuclideanSpace 𝕜 (Fin n)} (hu : HasTightFrameConstant 𝕜 1 u)
    (x : EuclideanSpace 𝕜 (Fin n)) :
    (∑' i : ι, ‖⟪u i, x⟫_𝕜‖ ^ 2) = ‖x‖ ^ 2 :=
  (hu.hasSum_norm_inner_sq x).tsum_eq

theorem HasTightFrameConstant.sum_norm_inner_sq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {ι : Type*}
    [Fintype ι] {u : ι → EuclideanSpace 𝕜 (Fin n)} (hu : HasTightFrameConstant 𝕜 1 u)
    (x : EuclideanSpace 𝕜 (Fin n)) :
    (∑ i : ι, ‖⟪u i, x⟫_𝕜‖ ^ 2) = ‖x‖ ^ 2 := by
  simpa [tsum_fintype] using hu.tsum_norm_inner_sq x

/-- Equivalence between `HasTightFrameConstant 𝕜 1 u` and
`InnerProductSpace.IsParsevalFrame 𝕜 u`. -/
theorem hasTightFrameConstant_one_iff_isParsevalFrame {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {ι : Type*} {u : ι → EuclideanSpace 𝕜 (Fin n)} :
    HasTightFrameConstant 𝕜 1 u ↔ InnerProductSpace.IsParsevalFrame 𝕜 u := by
  rw [InnerProductSpace.isParsevalFrame_iff, InnerProductSpace.isHilbertFrame_iff]
  refine ⟨fun hu ↦ ⟨zero_lt_one, le_rfl, fun x ↦ ?_⟩, fun ⟨_, _, hframe⟩ x ↦ ?_⟩
  · have hx := hu.hasSum_norm_inner_sq x
    exact ⟨hx.summable, by simp [hx.tsum_eq], by simp [hx.tsum_eq]⟩
  · have hpf : InnerProductSpace.IsHilbertFrame 𝕜 u 1 1 :=
      InnerProductSpace.isHilbertFrame_iff.mpr ⟨zero_lt_one, le_rfl, hframe⟩
    let S := hpf.isBesselFamily.frameCLM
    let D : EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n) :=
      S - ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin n))
    have hDsym : D.toLinearMap.IsSymmetric := fun y z ↦ by
      have hS := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        hpf.isBesselFamily.isSelfAdjoint_frameCLM y z
      change ⟪S y - y, z⟫_𝕜 = ⟪y, S z - z⟫_𝕜
      rw [inner_sub_left, inner_sub_right]
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [show ⟪S y, z⟫_𝕜 = ⟪y, S z⟫_𝕜 from hS])
    have hDzero : D.toLinearMap = 0 := by
      rw [← LinearMap.IsSymmetric.inner_map_self_eq_zero hDsym]
      intro y
      have hy := hframe y
      have htsum : (∑' i, ‖⟪u i, y⟫_𝕜‖ ^ 2) = ‖y‖ ^ 2 := by linarith [hy.2.1, hy.2.2]
      have hre : RCLike.re ⟪D.toLinearMap y, y⟫_𝕜 = 0 := by
        change RCLike.re ⟪S y - y, y⟫_𝕜 = 0
        rw [inner_sub_left, map_sub, hpf.isBesselFamily.re_inner_frameCLM_self,
          inner_self_eq_norm_sq, htsum, sub_self]
      rw [← hDsym.coe_re_inner_apply_self, hre, RCLike.ofReal_zero]
    have hSx : S x = x := by
      have := LinearMap.congr_fun hDzero x
      exact sub_eq_zero.mp this
    have hsyn := hpf.isBesselFamily.hasSum_synthesisCLM (hpf.isBesselFamily.analysisCLM x)
    rw [← hpf.isBesselFamily.frameCLM_apply, hSx] at hsyn
    exact hsyn.congr_fun fun i ↦ by simp [hpf.isBesselFamily.analysisCLM_apply]

/-- Trace identity `\label{eqtrace}` for a tight frame with constant `1`:
$\sum_i \|u_i\|^2 = n$. -/
theorem HasTightFrameConstant.hasSum_norm_sq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {ι : Type*}
    {u : ι → EuclideanSpace 𝕜 (Fin n)} (hu : HasTightFrameConstant 𝕜 1 u) :
    HasSum (fun i ↦ ‖u i‖ ^ 2) (n : ℝ) := by
  let b := EuclideanSpace.basisFun (Fin n) 𝕜
  have hcoord (r : Fin n) : HasSum (fun i ↦ ‖⟪u i, b r⟫_𝕜‖ ^ 2) 1 := by
    simpa [b.orthonormal.1 r] using hu.hasSum_norm_inner_sq (b r)
  have hsum := hasSum_sum (s := (Finset.univ : Finset (Fin n))) fun r _ ↦ hcoord r
  have hterm (i : ι) : (∑ r : Fin n, ‖⟪u i, b r⟫_𝕜‖ ^ 2) = ‖u i‖ ^ 2 := by
    have hbr := b.sum_sq_norm_inner_right (u i)
    refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans hbr
    rw [norm_inner_symm]
  have hrhs : (∑ _r : Fin n, (1 : ℝ)) = (n : ℝ) := by simp
  rw [hrhs] at hsum
  exact hsum.congr_fun fun i ↦ (hterm i).symm

theorem HasTightFrameConstant.tsum_norm_sq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {ι : Type*}
    {u : ι → EuclideanSpace 𝕜 (Fin n)} (hu : HasTightFrameConstant 𝕜 1 u) :
    (∑' i : ι, ‖u i‖ ^ 2) = (n : ℝ) :=
  (hu.hasSum_norm_sq).tsum_eq

theorem HasTightFrameConstant.sum_norm_sq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {ι : Type*} [Fintype ι]
    {u : ι → EuclideanSpace 𝕜 (Fin n)} (hu : HasTightFrameConstant 𝕜 1 u) :
    (∑ i : ι, ‖u i‖ ^ 2) = (n : ℝ) := by
  simpa [tsum_fintype] using hu.tsum_norm_sq

/-- Column matrix associated with an indexed family of vectors in `EuclideanSpace 𝕜 (Fin n)`. -/
def vectorMatrix {𝕜 : Type*} {n : ℕ} {ι : Type*} (w : ι → EuclideanSpace 𝕜 (Fin n)) :
    Matrix (Fin n) ι 𝕜 :=
  Matrix.of fun r j ↦ w j r

theorem vectorMatrix_def {𝕜 : Type*} {n : ℕ} {ι : Type*} (w : ι → EuclideanSpace 𝕜 (Fin n)) :
    vectorMatrix w = Matrix.of fun r j ↦ w j r := by rfl

@[simp, grind =]
theorem vectorMatrix_apply {𝕜 : Type*} {n : ℕ} {ι : Type*} (w : ι → EuclideanSpace 𝕜 (Fin n))
    (r : Fin n) (j : ι) : vectorMatrix w r j = w j r := by rfl

@[simp, grind =]
theorem frameCol_vectorMatrix {𝕜 : Type*} {n : ℕ} {ι : Type*} (w : ι → EuclideanSpace 𝕜 (Fin n))
    (j : ι) : Matrix.frameCol (vectorMatrix w) j = w j := by
  ext r
  simp [vectorMatrix_apply]

/-- A family `w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n)` is a **maximal
equiangular tight frame** (maximal ETF) in $\mathbb{K}^n$ if its column matrix is a unit-norm ETF
of cardinality $d_{\mathbb{K}}(n)$ (`Matrix.gerzonBound 𝕜 n`) with frame bound $d_{\mathbb{K}}(n)/n$
and Welch coherence $\varphi_{\mathbb{K}}(n)$ (`Matrix.welchMaxCoherence 𝕜 n`). -/
def IsMaximalETF (𝕜 : Type*) [RCLike 𝕜] {n : ℕ}
    (w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n)) : Prop :=
  Matrix.IsETF (vectorMatrix w) ((Matrix.gerzonBound 𝕜 n : ℝ) / n) 1 (Matrix.welchMaxCoherence 𝕜 n)

theorem isMaximalETF_def (𝕜 : Type*) [RCLike 𝕜] {n : ℕ}
    (w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n)) :
    IsMaximalETF 𝕜 w =
      Matrix.IsETF (vectorMatrix w) ((Matrix.gerzonBound 𝕜 n : ℝ) / n) 1
        (Matrix.welchMaxCoherence 𝕜 n) := by rfl

@[simp, grind =]
theorem isMaximalETF_iff {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n)} :
    IsMaximalETF 𝕜 w ↔
      Matrix.IsETF (vectorMatrix w) ((Matrix.gerzonBound 𝕜 n : ℝ) / n) 1
        (Matrix.welchMaxCoherence 𝕜 n) := Iff.rfl

theorem IsMaximalETF.norm_eq_one {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n)} (hw : IsMaximalETF 𝕜 w)
    (j : Fin (Matrix.gerzonBound 𝕜 n)) : ‖w j‖ = 1 := by
  have hsq : ‖w j‖ ^ 2 = 1 := by simpa using hw.2.norm_frameCol_sq j
  nlinarith [norm_nonneg (w j)]

theorem IsMaximalETF.norm_inner_of_ne {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n)} (hw : IsMaximalETF 𝕜 w)
    {j k : Fin (Matrix.gerzonBound 𝕜 n)} (hjk : j ≠ k) :
    ‖⟪w j, w k⟫_𝕜‖ = Matrix.welchMaxCoherence 𝕜 n := by
  simpa using hw.2.norm_inner_frameCol_of_ne hjk

/-- Tight-frame reconstruction formula $x = \frac{n}{d} \sum_{i=1}^d \langle x, w_i \rangle w_i$
for a maximal ETF `w` in $\mathbb{K}^n$ (`n ≥ 1`). -/
theorem IsMaximalETF.hasTightFrameConstant {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n)
    {w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n)} (hw : IsMaximalETF 𝕜 w) :
    HasTightFrameConstant 𝕜 (((n : ℝ) / Matrix.gerzonBound 𝕜 n : ℝ) : 𝕜) w := by
  rw [hasTightFrameConstant_fintype_iff]
  intro x
  have hd_pos : (0 : ℝ) < Matrix.gerzonBound 𝕜 n := by
    have := Matrix.self_le_gerzonBound 𝕜 n
    exact Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hmat := hw.1.2
  ext r
  have hrow := congrFun (congrArg (fun M : Matrix (Fin n) (Fin n) 𝕜 ↦ M.mulVec x.ofLp) hmat) r
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    vectorMatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hrow
  have hlhs : (∑ s : Fin n, (∑ i : Fin (Matrix.gerzonBound 𝕜 n), w i r * star (w i s)) * x s) =
      ∑ i : Fin (Matrix.gerzonBound 𝕜 n), ⟪w i, x⟫_𝕜 * w i r := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  have hrhs : (∑ s : Fin n, (((Matrix.gerzonBound 𝕜 n : ℝ) / n : ℝ) : 𝕜) *
      (if r = s then 1 else 0) * x s) =
      (((Matrix.gerzonBound 𝕜 n : ℝ) / n : ℝ) : 𝕜) * x r := by
    rw [Finset.sum_eq_single r (fun s _ hsr ↦ by simp [hsr.symm]) (by simp)]
    simp
  rw [hlhs, hrhs] at hrow
  have hinv_real :
      ((n : ℝ) / Matrix.gerzonBound 𝕜 n) * ((Matrix.gerzonBound 𝕜 n : ℝ) / n) = 1 := by
    field_simp [hn_pos.ne', hd_pos.ne']
  have hinv : (((n : ℝ) / Matrix.gerzonBound 𝕜 n : ℝ) : 𝕜) *
      (((Matrix.gerzonBound 𝕜 n : ℝ) / n : ℝ) : 𝕜) = 1 := by
    rw [← RCLike.ofReal_mul, hinv_real, RCLike.ofReal_one]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc ∑ i : Fin (Matrix.gerzonBound 𝕜 n),
        (((n : ℝ) / Matrix.gerzonBound 𝕜 n : ℝ) : 𝕜) * (⟪w i, x⟫_𝕜 * w i r)
      = (((n : ℝ) / Matrix.gerzonBound 𝕜 n : ℝ) : 𝕜) *
          ∑ i : Fin (Matrix.gerzonBound 𝕜 n), ⟪w i, x⟫_𝕜 * w i r := by
        rw [Finset.mul_sum]
    _ = (((n : ℝ) / Matrix.gerzonBound 𝕜 n : ℝ) : 𝕜) *
          ((((Matrix.gerzonBound 𝕜 n : ℝ) / n : ℝ) : 𝕜) * x r) := by
        rw [hrow]
    _ = x r := by rw [← mul_assoc, hinv, one_mul]

/-- Foucart–Rauhut Theorem 5.10 specialized to unit vectors in $\mathbb{K}^n$ (`n ≥ 2`): any
equiangular family of $d_{\mathbb{K}}(n)$ unit vectors with off-diagonal coherence `a < 1` is
automatically a maximal ETF. -/
theorem isMaximalETF_of_unit_equiangular {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n)} {a : ℝ}
    (ha_nonneg : 0 ≤ a) (ha_lt : a < 1) (hunit : ∀ j, ‖w j‖ = 1)
    (hequi : ∀ j k, j ≠ k → ‖⟪w j, w k⟫_𝕜‖ = a) :
    IsMaximalETF 𝕜 w := by
  have heq : Matrix.IsEquiangular (vectorMatrix w) 1 a :=
    ⟨zero_lt_one, ha_nonneg, fun j ↦ by simp [hunit j], fun j k hjk ↦ by simp [hequi j k hjk]⟩
  have hI : 1 < Fintype.card (Fin n) := by simp; omega
  have hcard : Fintype.card (Fin (Matrix.gerzonBound 𝕜 n)) =
      Matrix.gerzonBound 𝕜 (Fintype.card (Fin n)) := by simp
  obtain ⟨hetf, ha_eq⟩ := heq.isETF_of_card_eq_gerzonBound ha_lt hI hcard
  simp only [Fintype.card_fin, mul_one, one_mul] at hetf ha_eq
  rw [isMaximalETF_iff, ← ha_eq]
  exact hetf

/-- Existence of a maximal ETF of cardinality $d_{\mathbb{K}}(n)$ in $\mathbb{K}^n$. -/
def ExistsMaximalETF (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : Prop :=
  ∃ w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n), IsMaximalETF 𝕜 w

theorem existsMaximalETF_def (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    ExistsMaximalETF 𝕜 n =
      ∃ w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n), IsMaximalETF 𝕜 w := by rfl

@[simp, grind =]
theorem existsMaximalETF_iff {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} :
    ExistsMaximalETF 𝕜 n ↔
      ∃ w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n), IsMaximalETF 𝕜 w := Iff.rfl

/-- A maximal ETF of cardinality `3` exists in `ℝ²`. -/
theorem existsMaximalETF_real_two : ExistsMaximalETF ℝ 2 := by
  have h3 : Matrix.gerzonBound ℝ 2 = 3 := by simp
  let e : Fin (Matrix.gerzonBound ℝ 2) ≃ Fin 3 := finCongr h3
  refine ⟨fun j ↦ Matrix.frameCol Matrix.planarEquilateralETF (e j), ?_⟩
  rw [isMaximalETF_iff]
  have hetf := Matrix.isETF_planarEquilateralETF
  have hbound : (Matrix.gerzonBound ℝ 2 : ℝ) / (2 : ℕ) = 3 / 2 := by
    rw [h3]; norm_num
  have hcoh : Matrix.welchMaxCoherence ℝ 2 = 1 / 2 := by
    rw [Matrix.welchMaxCoherence_real]
    have h4 : √((2 : ℕ) + (2 : ℝ)) = 2 := by
      norm_num
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    rw [h4]
  rw [hbound, hcoh]
  refine ⟨⟨by norm_num, ?_⟩, ⟨zero_lt_one, by positivity, fun j ↦ ?_, fun j k hjk ↦ ?_⟩⟩
  · rw [← hetf.1.2]
    ext r s
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, vectorMatrix_apply,
      Matrix.frameCol_apply]
    exact e.sum_comp fun m ↦
      Matrix.planarEquilateralETF r m * star (Matrix.planarEquilateralETF s m)
  · simpa using hetf.2.norm_frameCol_sq (e j)
  · simpa using hetf.2.norm_inner_frameCol_of_ne (e.injective.ne hjk)

/-- A maximal ETF of cardinality `4` exists in `ℂ²`. -/
theorem existsMaximalETF_complex_two : ExistsMaximalETF ℂ 2 := by
  have h4 : Matrix.gerzonBound ℂ 2 = 4 := by simp
  let e : Fin (Matrix.gerzonBound ℂ 2) ≃ Fin 4 := finCongr h4
  refine ⟨fun j ↦ Matrix.frameCol Matrix.complexTetrahedralETF (e j), ?_⟩
  rw [isMaximalETF_iff]
  have hetf := Matrix.isETF_complexTetrahedralETF
  have hbound : (Matrix.gerzonBound ℂ 2 : ℝ) / (2 : ℕ) = 2 := by
    rw [h4]; norm_num
  have hcoh : Matrix.welchMaxCoherence ℂ 2 = 1 / √3 := by
    rw [Matrix.welchMaxCoherence_complex]
    norm_num
  rw [hbound, hcoh]
  refine ⟨⟨by norm_num, ?_⟩, ⟨zero_lt_one, by positivity, fun j ↦ ?_, fun j k hjk ↦ ?_⟩⟩
  · rw [← hetf.1.2]
    ext r s
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, vectorMatrix_apply,
      Matrix.frameCol_apply]
    exact e.sum_comp fun m ↦
      Matrix.complexTetrahedralETF r m * star (Matrix.complexTetrahedralETF s m)
  · simpa using hetf.2.norm_frameCol_sq (e j)
  · simpa using hetf.2.norm_inner_frameCol_of_ne (e.injective.ne hjk)

end TightFramesAndMaximalETFs

end Papers.arxiv_2505_24526
