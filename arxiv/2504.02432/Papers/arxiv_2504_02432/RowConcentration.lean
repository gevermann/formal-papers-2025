module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidan Tiruvan, "Robust Randomized Low-Rank
   Approximation with Row-Wise Outlier Detection", arXiv:2504.02432 (v1),
   https://arxiv.org/abs/2504.02432. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_02432.Defs

/-!
# Row-Wise Concentration of the Sketch (Section 3.1 and Appendix A.1)

This module formalizes Section 3 (`\label{sec:row_concentration}`, Lemma 3.1
`\label{lem:row_concentration}`, `main.tex:148–259`) and Appendix A.1 (`\label{app:lemma3.1}`,
Lemma A.1 Restated, `main.tex:982–1011`) of `arXiv:2504.02432v1`:

1. **Deterministic JL row-distortion predicate and signal-noise-cross expansion**
   (`main.tex:169–195`):
   `IsCleanRowJLDistortion`, `sketchMatrix_N_rowNorm_sq_le`, `rowVec_sketchMatrix_add`, and
   `rowNorm_sketchMatrix_sq_add_expansion`.
2. **Cauchy–Schwarz and signal-to-noise ratio cross-term bounds** (`main.tex:196–223`):
   `abs_inner_sketchMatrix_le_mul_rowNorm`, `rowNorm_sketchMatrix_le_sqrt_mul`,
   `abs_inner_sketchMatrix_le`, `delta_le_rowNorm_div_kappa`, and
   `abs_inner_sketchMatrix_le_div_kappa`.
3. **Unrescaled two-sided row concentration inequality** (`main.tex:224–235, 995–997`):
   `rowNorm_sketchMatrix_sq_bounds_unrescaled`.
4. **Cross-term absorption and rescaled Lemma 3.1 / Appendix A.1**
   (`main.tex:151–166, 236–246, 985–1011`):
   `two_mul_one_add_div_le_half`, `rowNorm_sketchMatrix_sq_bounds_three_halves`,
   `rescaled_kappa_threshold_eq`, `lem_row_concentration_rescaled`, and `crossTermConst_le_two`.
5. **High-probability Gaussian Johnson–Lindenstrauss row concentration**
   (`main.tex:151–166, 248–257`):
   `measureReal_not_isCleanRowJLDistortion_le`, `lem_row_concentration_gaussian_prob`,
   `algSketchDim_pos`, and `lem_row_concentration_gaussian_prob_of_algSketchDim`.
6. **Counterexample to literal Lemma 3.1 under $\kappa > 1$ without
   $\kappa \ge 4(1+\varepsilon)/\varepsilon$ and non-vacuity witness**:
   `lem_row_concentration_counterexample`, `lem_row_concentration_gaussian_prob_refuted`,
   and `lem_row_concentration_nonvacuous` (generalized to arbitrary column dimension $n \ge 1$
   with $\mathrm{rank}(B) = 1$, exact outlier count $|S_{\mathrm{adv}}| = \alpha m$, and
   $s_0 \le 2400$).

## Main declarations

- `Papers.arxiv_2504_02432.IsCleanRowJLDistortion`,
  `Papers.arxiv_2504_02432.rowNorm_sketchMatrix_sq_add_expansion`.
- `Papers.arxiv_2504_02432.abs_inner_sketchMatrix_le`,
  `Papers.arxiv_2504_02432.abs_inner_sketchMatrix_le_div_kappa`.
- `Papers.arxiv_2504_02432.rowNorm_sketchMatrix_sq_bounds_unrescaled`,
  `Papers.arxiv_2504_02432.rowNorm_sketchMatrix_sq_bounds_three_halves`,
  `Papers.arxiv_2504_02432.lem_row_concentration_rescaled`,
  `Papers.arxiv_2504_02432.crossTermConst_le_two`.
- `Papers.arxiv_2504_02432.measureReal_not_isCleanRowJLDistortion_le`,
  `Papers.arxiv_2504_02432.lem_row_concentration_gaussian_prob`,
  `Papers.arxiv_2504_02432.algSketchDim_pos`,
  `Papers.arxiv_2504_02432.lem_row_concentration_gaussian_prob_of_algSketchDim`.
- `Papers.arxiv_2504_02432.lem_row_concentration_counterexample`,
  `Papers.arxiv_2504_02432.lem_row_concentration_gaussian_prob_refuted`,
  `Papers.arxiv_2504_02432.lem_row_concentration_nonvacuous`.

## Source correspondence

- `main.tex` (`arXiv:2504.02432v1`):
  - Section 3 (`\label{sec:row_concentration}`, Lemma 3.1 `\label{lem:row_concentration}`,
    `main.tex:148–259`).
  - Appendix A.1 (`\label{app:lemma3.1}`, Lemma A.1 Restated, `main.tex:982–1011`).

## Formalization Notes

In the statement of Lemma 3.1 (`main.tex:152`), the signal-to-noise ratio hypothesis is written as
$\|B_{i,:}\|_2 \ge \kappa \delta$ for some $\kappa > 1$, whereas the proof of Lemma 3.1
(`main.tex:236`) and Appendix A.1 (`main.tex:998–1006`) explicitly require
$\kappa \ge 4(1 + \varepsilon_0)/\varepsilon_0$ (with $\varepsilon_0 = 2\varepsilon/3$, i.e.
$\kappa \ge (6 + 4\varepsilon)/\varepsilon$) so that the negative cross-term
$-2(1+\varepsilon_0)/\kappa \cdot \|B_{i,:}\|_2^2$ is bounded in magnitude by
$(\varepsilon_0 / 2)\|B_{i,:}\|_2^2$. When $\kappa > 1$ is allowed to be smaller than this
threshold (e.g. $\kappa = 2, \varepsilon = 1/10, N_{i,:} = -\frac{1}{2} B_{i,:}$), the literal
lower bound $(1 - \varepsilon)\|B_{i,:}\|_2^2 \le \|(A\Psi)_{i,:}\|_2^2$ fails for every JL
projection matrix (`lem_row_concentration_counterexample`), while the proof's quantitative
threshold holds unconditionally (`lem_row_concentration_rescaled`,
`lem_row_concentration_gaussian_prob`). See `README.md#formalization-notes`.
-/

public section

open MeasureTheory Set
open scoped BigOperators Matrix RealInnerProductSpace

namespace Papers.arxiv_2504_02432

/-! ### 1. Deterministic JL row-distortion predicate and signal-noise-cross expansion -/

section DeterministicExpansion

variable {m n s : ℕ}

/-- The deterministic Johnson–Lindenstrauss clean-row distortion event from the proof of Lemma 3.1
(`main.tex:169–184`): for every clean row $i \in S_{\mathrm{clean}}$, the projected signal row
$(B\Psi)_{i,:}$ has squared norm within $(1 \pm \varepsilon)\|B_{i,:}\|_2^2$ and the projected
noise row $(N\Psi)_{i,:}$ has squared norm at most $(1 + \varepsilon)\|N_{i,:}\|_2^2$. -/
def IsCleanRowJLDistortion (B N : Matrix (Fin m) (Fin n) ℝ) (Ψ : Matrix (Fin n) (Fin s) ℝ)
    (S_clean : Finset (Fin m)) (ε : ℝ) : Prop :=
  ∀ i ∈ S_clean,
    ((1 - ε) * rowNorm B i ^ 2 ≤ rowNorm (sketchMatrix B Ψ) i ^ 2 ∧
      rowNorm (sketchMatrix B Ψ) i ^ 2 ≤ (1 + ε) * rowNorm B i ^ 2) ∧
    rowNorm (sketchMatrix N Ψ) i ^ 2 ≤ (1 + ε) * rowNorm N i ^ 2

lemma isCleanRowJLDistortion_def (B N : Matrix (Fin m) (Fin n) ℝ) (Ψ : Matrix (Fin n) (Fin s) ℝ)
    (S_clean : Finset (Fin m)) (ε : ℝ) :
    IsCleanRowJLDistortion B N Ψ S_clean ε =
      ∀ i ∈ S_clean,
        ((1 - ε) * rowNorm B i ^ 2 ≤ rowNorm (sketchMatrix B Ψ) i ^ 2 ∧
          rowNorm (sketchMatrix B Ψ) i ^ 2 ≤ (1 + ε) * rowNorm B i ^ 2) ∧
        rowNorm (sketchMatrix N Ψ) i ^ 2 ≤ (1 + ε) * rowNorm N i ^ 2 := by rfl

@[simp, grind =]
lemma isCleanRowJLDistortion_iff {B N : Matrix (Fin m) (Fin n) ℝ} {Ψ : Matrix (Fin n) (Fin s) ℝ}
    {S_clean : Finset (Fin m)} {ε : ℝ} :
    IsCleanRowJLDistortion B N Ψ S_clean ε ↔
      ∀ i ∈ S_clean,
        ((1 - ε) * rowNorm B i ^ 2 ≤ rowNorm (sketchMatrix B Ψ) i ^ 2 ∧
          rowNorm (sketchMatrix B Ψ) i ^ 2 ≤ (1 + ε) * rowNorm B i ^ 2) ∧
        rowNorm (sketchMatrix N Ψ) i ^ 2 ≤ (1 + ε) * rowNorm N i ^ 2 :=
  Iff.rfl

/-- Projected noise row upper bound (`main.tex:179–184`): if $\|N_{i,:}\,\Psi\|_2^2 \le
(1 + \varepsilon)\|N_{i,:}\|_2^2$ and $\|N_{i,:}\|_2 \le \delta$, then
$\|N_{i,:}\,\Psi\|_2^2 \le (1 + \varepsilon)\delta^2$. -/
theorem sketchMatrix_N_rowNorm_sq_le {B N : Matrix (Fin m) (Fin n) ℝ}
    {Ψ : Matrix (Fin n) (Fin s) ℝ} {S_clean : Finset (Fin m)} {ε δ : ℝ}
    (hJL : IsCleanRowJLDistortion B N Ψ S_clean ε) (hε : 0 ≤ 1 + ε)
    {i : Fin m} (hi : i ∈ S_clean) (hNi : rowNorm N i ≤ δ) :
    rowNorm (sketchMatrix N Ψ) i ^ 2 ≤ (1 + ε) * δ ^ 2 := by
  have hN_jl : rowNorm (sketchMatrix N Ψ) i ^ 2 ≤ (1 + ε) * rowNorm N i ^ 2 := (hJL i hi).2
  have hsq : rowNorm N i ^ 2 ≤ δ ^ 2 :=
    sq_le_sq.mpr ((abs_of_nonneg (rowNorm_nonneg N i)).symm ▸
      hNi.trans (le_abs_self δ))
  exact hN_jl.trans (mul_le_mul_of_nonneg_left hsq hε)

/-- Row-wise linearity of matrix sketching (`main.tex:186`):
$((B + N)\Psi)_{i,:} = (B\Psi)_{i,:} + (N\Psi)_{i,:}$. -/
theorem rowVec_sketchMatrix_add (B N : Matrix (Fin m) (Fin n) ℝ)
    (Ψ : Matrix (Fin n) (Fin s) ℝ) (i : Fin m) :
    rowVec (sketchMatrix (B + N) Ψ) i =
      rowVec (sketchMatrix B Ψ) i + rowVec (sketchMatrix N Ψ) i := by
  rw [sketchMatrix_add_left, rowVec_add]

/-- Signal + noise + cross-term expansion of the projected squared row norm (`main.tex:188–194`):
for $A = B + N$,
$$\|(A\Psi)_{i,:}\|_2^2 = \|(B\Psi)_{i,:}\|_2^2 + \|(N\Psi)_{i,:}\|_2^2 +
  2\,\langle (B\Psi)_{i,:},\,(N\Psi)_{i,:}\rangle.$$ -/
theorem rowNorm_sketchMatrix_sq_add_expansion {A B N : Matrix (Fin m) (Fin n) ℝ}
    (Ψ : Matrix (Fin n) (Fin s) ℝ) (hA : A = B + N) (i : Fin m) :
    rowNorm (sketchMatrix A Ψ) i ^ 2 =
      rowNorm (sketchMatrix B Ψ) i ^ 2 + rowNorm (sketchMatrix N Ψ) i ^ 2 +
        2 * ⟪rowVec (sketchMatrix B Ψ) i, rowVec (sketchMatrix N Ψ) i⟫ := by
  subst hA
  simp only [rowNorm_def, rowVec_sketchMatrix_add, norm_add_sq_real]
  ring

end DeterministicExpansion

/-! ### 2. Cauchy–Schwarz and SNR cross-term bounds -/

section CrossTermBounds

variable {m n s : ℕ}

/-- Cauchy–Schwarz bound on the projected signal-noise inner product (`main.tex:198–200`):
$|\langle (B\Psi)_{i,:},\,(N\Psi)_{i,:}\rangle| \le \|(B\Psi)_{i,:}\|_2\,\|(N\Psi)_{i,:}\|_2$. -/
theorem abs_inner_sketchMatrix_le_mul_rowNorm (B N : Matrix (Fin m) (Fin n) ℝ)
    (Ψ : Matrix (Fin n) (Fin s) ℝ) (i : Fin m) :
    |⟪rowVec (sketchMatrix B Ψ) i, rowVec (sketchMatrix N Ψ) i⟫| ≤
      rowNorm (sketchMatrix B Ψ) i * rowNorm (sketchMatrix N Ψ) i := by
  simpa only [rowNorm_def] using
    abs_real_inner_le_norm (rowVec (sketchMatrix B Ψ) i) (rowVec (sketchMatrix N Ψ) i)

/-- Square-root form of a JL upper bound (`main.tex:204–210`): if
$\|(M\Psi)_{i,:}\|_2^2 \le (1 + \varepsilon) c^2$ with $c \ge 0$ and $1 + \varepsilon \ge 0$, then
$\|(M\Psi)_{i,:}\|_2 \le \sqrt{1 + \varepsilon}\,c$. -/
theorem rowNorm_sketchMatrix_le_sqrt_mul {M : Matrix (Fin m) (Fin n) ℝ}
    {Ψ : Matrix (Fin n) (Fin s) ℝ} {i : Fin m} {ε c : ℝ}
    (h_sq : rowNorm (sketchMatrix M Ψ) i ^ 2 ≤ (1 + ε) * c ^ 2)
    (hc : 0 ≤ c) (hε : 0 ≤ 1 + ε) :
    rowNorm (sketchMatrix M Ψ) i ≤ √(1 + ε) * c := by
  rw [← Real.sqrt_sq (rowNorm_nonneg (sketchMatrix M Ψ) i), ← Real.sqrt_sq hc,
    ← Real.sqrt_mul hε]
  exact Real.sqrt_le_sqrt h_sq

/-- First cross-term upper bound (`main.tex:202–216`): under the JL distortion bounds on
$(B\Psi)_{i,:}$ and $(N\Psi)_{i,:}$ and $\|N_{i,:}\|_2 \le \delta$,
$|\langle (B\Psi)_{i,:},\,(N\Psi)_{i,:}\rangle| \le (1 + \varepsilon)\|B_{i,:}\|_2\,\delta$. -/
theorem abs_inner_sketchMatrix_le {B N : Matrix (Fin m) (Fin n) ℝ}
    {Ψ : Matrix (Fin n) (Fin s) ℝ} {i : Fin m} {ε δ : ℝ}
    (hB_jl : rowNorm (sketchMatrix B Ψ) i ^ 2 ≤ (1 + ε) * rowNorm B i ^ 2)
    (hN_jl : rowNorm (sketchMatrix N Ψ) i ^ 2 ≤ (1 + ε) * rowNorm N i ^ 2)
    (hN_le : rowNorm N i ≤ δ) (hδ : 0 ≤ δ) (hε : 0 ≤ 1 + ε) :
    |⟪rowVec (sketchMatrix B Ψ) i, rowVec (sketchMatrix N Ψ) i⟫| ≤
      (1 + ε) * rowNorm B i * δ := by
  have hN_sq : rowNorm (sketchMatrix N Ψ) i ^ 2 ≤ (1 + ε) * δ ^ 2 :=
    hN_jl.trans (mul_le_mul_of_nonneg_left
      (sq_le_sq.mpr ((abs_of_nonneg (rowNorm_nonneg N i)).symm ▸
        (abs_of_nonneg hδ).symm ▸ hN_le)) hε)
  have hB_sqrt := rowNorm_sketchMatrix_le_sqrt_mul hB_jl (rowNorm_nonneg B i) hε
  have hN_sqrt := rowNorm_sketchMatrix_le_sqrt_mul hN_sq hδ hε
  calc |⟪rowVec (sketchMatrix B Ψ) i, rowVec (sketchMatrix N Ψ) i⟫|
      ≤ rowNorm (sketchMatrix B Ψ) i * rowNorm (sketchMatrix N Ψ) i :=
        abs_inner_sketchMatrix_le_mul_rowNorm B N Ψ i
    _ ≤ (√(1 + ε) * rowNorm B i) * (√(1 + ε) * δ) :=
        mul_le_mul hB_sqrt hN_sqrt (rowNorm_nonneg _ _)
          (mul_nonneg (Real.sqrt_nonneg _) (rowNorm_nonneg B i))
    _ = (√(1 + ε) * √(1 + ε)) * rowNorm B i * δ := by ring
    _ = (1 + ε) * rowNorm B i * δ := by rw [Real.mul_self_sqrt hε]

/-- Signal-to-noise ratio substitution (`main.tex:218`): if $\|B_{i,:}\|_2 \ge \kappa \delta$ and
$\kappa > 0$, then $\delta \le \|B_{i,:}\|_2 / \kappa$. -/
theorem delta_le_rowNorm_div_kappa {B : Matrix (Fin m) (Fin n) ℝ} {i : Fin m} {κ δ : ℝ}
    (hB_snr : κ * δ ≤ rowNorm B i) (hκ : 0 < κ) :
    δ ≤ rowNorm B i / κ :=
  (le_div_iff₀ hκ).mpr (by linarith)

/-- SNR-normalized cross-term bound (`main.tex:218–223`): under the JL bounds,
$\|N_{i,:}\|_2 \le \delta$, and $\|B_{i,:}\|_2 \ge \kappa \delta$ with $\kappa > 0$,
$$|\langle (B\Psi)_{i,:},\,(N\Psi)_{i,:}\rangle| \le
  \frac{1 + \varepsilon}{\kappa}\,\|B_{i,:}\|_2^2.$$ -/
theorem abs_inner_sketchMatrix_le_div_kappa {B N : Matrix (Fin m) (Fin n) ℝ}
    {Ψ : Matrix (Fin n) (Fin s) ℝ} {i : Fin m} {ε δ κ : ℝ}
    (hB_jl : rowNorm (sketchMatrix B Ψ) i ^ 2 ≤ (1 + ε) * rowNorm B i ^ 2)
    (hN_jl : rowNorm (sketchMatrix N Ψ) i ^ 2 ≤ (1 + ε) * rowNorm N i ^ 2)
    (hN_le : rowNorm N i ≤ δ) (hB_snr : κ * δ ≤ rowNorm B i)
    (hδ : 0 ≤ δ) (hε : 0 ≤ 1 + ε) (hκ : 0 < κ) :
    |⟪rowVec (sketchMatrix B Ψ) i, rowVec (sketchMatrix N Ψ) i⟫| ≤
      ((1 + ε) / κ) * rowNorm B i ^ 2 := by
  have h1 := abs_inner_sketchMatrix_le hB_jl hN_jl hN_le hδ hε
  have h2 : δ ≤ rowNorm B i / κ := delta_le_rowNorm_div_kappa hB_snr hκ
  calc |⟪rowVec (sketchMatrix B Ψ) i, rowVec (sketchMatrix N Ψ) i⟫|
      ≤ (1 + ε) * rowNorm B i * δ := h1
    _ ≤ (1 + ε) * rowNorm B i * (rowNorm B i / κ) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hε (rowNorm_nonneg B i))
    _ = ((1 + ε) / κ) * rowNorm B i ^ 2 := by ring

end CrossTermBounds

/-! ### 3. Unrescaled two-sided row concentration inequality -/

section UnrescaledConcentration

variable {m n s : ℕ}

/-- Unrescaled two-sided row concentration bound (`main.tex:224–235, 995–997`): for $A = B + N$
and every clean row $i \in S_{\mathrm{clean}}$, under `IsCleanRowJLDistortion B N Ψ S_clean ε`,
$\|N_{i,:}\|_2 \le \delta$, and $\|B_{i,:}\|_2 \ge \kappa \delta$,
$$\Bigl(1 - \varepsilon - \frac{2(1+\varepsilon)}{\kappa}\Bigr)\|B_{i,:}\|_2^2 \le
  \|(A\Psi)_{i,:}\|_2^2 \le
  \Bigl(1 + \varepsilon + \frac{2(1+\varepsilon)}{\kappa}\Bigr)\|B_{i,:}\|_2^2 +
  (1 + \varepsilon)\delta^2.$$ -/
theorem rowNorm_sketchMatrix_sq_bounds_unrescaled {A B N : Matrix (Fin m) (Fin n) ℝ}
    {Ψ : Matrix (Fin n) (Fin s) ℝ} {S_clean : Finset (Fin m)} {ε δ κ : ℝ}
    (hA : A = B + N) (hJL : IsCleanRowJLDistortion B N Ψ S_clean ε)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hκ : 0 < κ)
    (hN : ∀ i ∈ S_clean, rowNorm N i ≤ δ) (hB : ∀ i ∈ S_clean, κ * δ ≤ rowNorm B i)
    {i : Fin m} (hi : i ∈ S_clean) :
    (1 - ε - 2 * (1 + ε) / κ) * rowNorm B i ^ 2 ≤ rowNorm (sketchMatrix A Ψ) i ^ 2 ∧
      rowNorm (sketchMatrix A Ψ) i ^ 2 ≤
        (1 + ε + 2 * (1 + ε) / κ) * rowNorm B i ^ 2 + (1 + ε) * δ ^ 2 := by
  have h1ε : 0 ≤ 1 + ε := by linarith
  obtain ⟨⟨hB_lo, hB_hi⟩, hN_hi⟩ := hJL i hi
  have hN_delta := sketchMatrix_N_rowNorm_sq_le hJL h1ε hi (hN i hi)
  have hN_nonneg : 0 ≤ rowNorm (sketchMatrix N Ψ) i ^ 2 := sq_nonneg _
  have hcross := abs_le.mp
    (abs_inner_sketchMatrix_le_div_kappa hB_hi hN_hi (hN i hi) (hB i hi) hδ h1ε hκ)
  have hexp := rowNorm_sketchMatrix_sq_add_expansion Ψ hA i
  constructor
  · have : (1 - ε - 2 * (1 + ε) / κ) * rowNorm B i ^ 2 =
        (1 - ε) * rowNorm B i ^ 2 - 2 * (((1 + ε) / κ) * rowNorm B i ^ 2) := by ring
    linarith [hcross.1]
  · have : (1 + ε + 2 * (1 + ε) / κ) * rowNorm B i ^ 2 =
        (1 + ε) * rowNorm B i ^ 2 + 2 * (((1 + ε) / κ) * rowNorm B i ^ 2) := by ring
    linarith [hcross.2]

end UnrescaledConcentration

/-! ### 4. Cross-term absorption and Rescaled Lemma 3.1 & Appendix A.1 -/

section RescaledConcentration

variable {m n s : ℕ}

/-- Cross-term control condition (`main.tex:236, 998–1001`): if $\varepsilon_0 > 0$ and
$\kappa \ge 4(1 + \varepsilon_0) / \varepsilon_0$, then
$2(1 + \varepsilon_0) / \kappa \le \varepsilon_0 / 2$. -/
theorem two_mul_one_add_div_le_half {ε₀ κ : ℝ} (hε₀ : 0 < ε₀)
    (hκ : 4 * (1 + ε₀) / ε₀ ≤ κ) :
    2 * (1 + ε₀) / κ ≤ ε₀ / 2 := by
  have hnum_pos : 0 < 4 * (1 + ε₀) := by linarith
  have hthresh_pos : 0 < 4 * (1 + ε₀) / ε₀ := div_pos hnum_pos hε₀
  have hκ_pos : 0 < κ := hthresh_pos.trans_le hκ
  rw [div_le_div_iff₀ hκ_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 : 4 * (1 + ε₀) ≤ κ * ε₀ := (div_le_iff₀ hε₀).mp hκ
  linarith

/-- Pre-rescaled $(1 \pm \frac{3}{2}\varepsilon_0)$ row concentration inequality
(`main.tex:237–243, 1003–1005`): under `IsCleanRowJLDistortion B N Ψ S_clean ε₀` and
$\kappa \ge 4(1 + \varepsilon_0)/\varepsilon_0$,
$$(1 - \tfrac{3}{2}\varepsilon_0)\|B_{i,:}\|_2^2 \le \|(A\Psi)_{i,:}\|_2^2 \le
  (1 + \tfrac{3}{2}\varepsilon_0)\|B_{i,:}\|_2^2 + (1 + \varepsilon_0)\delta^2.$$ -/
theorem rowNorm_sketchMatrix_sq_bounds_three_halves {A B N : Matrix (Fin m) (Fin n) ℝ}
    {Ψ : Matrix (Fin n) (Fin s) ℝ} {S_clean : Finset (Fin m)} {ε₀ δ κ : ℝ}
    (hA : A = B + N) (hJL : IsCleanRowJLDistortion B N Ψ S_clean ε₀)
    (hε₀ : 0 < ε₀) (hκ : 4 * (1 + ε₀) / ε₀ ≤ κ) (hδ : 0 ≤ δ)
    (hN : ∀ i ∈ S_clean, rowNorm N i ≤ δ) (hB : ∀ i ∈ S_clean, κ * δ ≤ rowNorm B i)
    {i : Fin m} (hi : i ∈ S_clean) :
    (1 - 3 * ε₀ / 2) * rowNorm B i ^ 2 ≤ rowNorm (sketchMatrix A Ψ) i ^ 2 ∧
      rowNorm (sketchMatrix A Ψ) i ^ 2 ≤
        (1 + 3 * ε₀ / 2) * rowNorm B i ^ 2 + (1 + ε₀) * δ ^ 2 := by
  have hκ_pos : 0 < κ := (div_pos (by linarith) hε₀).trans_le hκ
  obtain ⟨hlo, hhi⟩ :=
    rowNorm_sketchMatrix_sq_bounds_unrescaled hA hJL hε₀.le hδ hκ_pos hN hB hi
  have hhalf : 2 * (1 + ε₀) / κ ≤ ε₀ / 2 := two_mul_one_add_div_le_half hε₀ hκ
  have hB_sq : 0 ≤ rowNorm B i ^ 2 := sq_nonneg _
  refine ⟨(mul_le_mul_of_nonneg_right (by linarith) hB_sq).trans hlo, ?_⟩
  have hmul : (1 + ε₀ + 2 * (1 + ε₀) / κ) * rowNorm B i ^ 2 ≤
      (1 + 3 * ε₀ / 2) * rowNorm B i ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hB_sq
  linarith

/-- Algebraic simplification of the rescaled SNR threshold (`main.tex:1006`): substituting
$\varepsilon_0 = 2\varepsilon / 3$ yields
$4(1 + 2\varepsilon / 3) / (2\varepsilon / 3) = (6 + 4\varepsilon) / \varepsilon$. -/
theorem rescaled_kappa_threshold_eq {ε : ℝ} (hε : ε ≠ 0) :
    4 * (1 + 2 * ε / 3) / (2 * ε / 3) = (6 + 4 * ε) / ε := by
  field_simp [hε]
  ring

/-- **Deterministic Rescaled Lemma 3.1 and Lemma A.1 Restated** (`main.tex:151–166, 985–1011`):
after rescaling the JL parameter to $\varepsilon_0 = 2\varepsilon / 3$, if
$\kappa \ge (6 + 4\varepsilon)/\varepsilon$ (equivalently
$\kappa \ge 4(1 + \varepsilon_0)/\varepsilon_0$) and
`IsCleanRowJLDistortion B N Ψ S_clean (2 * ε / 3)` holds, then every clean row
$i \in S_{\mathrm{clean}}$ satisfies
$$(1 - \varepsilon)\|B_{i,:}\|_2^2 \le \|(A\Psi)_{i,:}\|_2^2 \le
  (1 + \varepsilon)\|B_{i,:}\|_2^2 + C\,\delta^2$$
with $C = \mathrm{crossTermConst}(\varepsilon) = 1 + \varepsilon$. -/
theorem lem_row_concentration_rescaled {A B N : Matrix (Fin m) (Fin n) ℝ}
    {Ψ : Matrix (Fin n) (Fin s) ℝ} {S_clean : Finset (Fin m)} {ε δ κ : ℝ}
    (hA : A = B + N) (hJL : IsCleanRowJLDistortion B N Ψ S_clean (2 * ε / 3))
    (hε : 0 < ε) (hκ : (6 + 4 * ε) / ε ≤ κ) (hδ : 0 ≤ δ)
    (hN : ∀ i ∈ S_clean, rowNorm N i ≤ δ) (hB : ∀ i ∈ S_clean, κ * δ ≤ rowNorm B i)
    {i : Fin m} (hi : i ∈ S_clean) :
    (1 - ε) * rowNorm B i ^ 2 ≤ rowNorm (sketchMatrix A Ψ) i ^ 2 ∧
      rowNorm (sketchMatrix A Ψ) i ^ 2 ≤
        (1 + ε) * rowNorm B i ^ 2 + crossTermConst ε * δ ^ 2 := by
  have hε₀ : 0 < 2 * ε / 3 := by linarith
  have hκ₀ : 4 * (1 + 2 * ε / 3) / (2 * ε / 3) ≤ κ := by rwa [rescaled_kappa_threshold_eq hε.ne']
  obtain ⟨hlo, hhi⟩ :=
    rowNorm_sketchMatrix_sq_bounds_three_halves hA hJL hε₀ hκ₀ hδ hN hB hi
  rw [show 3 * (2 * ε / 3) / 2 = ε by ring] at hlo hhi
  refine ⟨hlo, ?_⟩
  rw [crossTermConst_def]
  have hnoise : (1 + 2 * ε / 3) * δ ^ 2 ≤ (1 + ε) * δ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg δ)
  linarith

/-- For $\varepsilon \le 1$, the cross-term constant $C = 1 + \varepsilon$ is bounded above by $2$
(`main.tex:165, 258`). -/
theorem crossTermConst_le_two {ε : ℝ} (hε : ε ≤ 1) :
    crossTermConst ε ≤ 2 := by
  rw [crossTermConst_def]
  linarith

end RescaledConcentration

/-! ### 5. Gaussian JL high-probability theorems -/

section ProbabilisticConcentration

variable {m n s : ℕ}

/-- Union-bound failure probability of `IsCleanRowJLDistortion` under the canonical Gaussian
Johnson–Lindenstrauss matrix distribution `ProbabilityTheory.jlGaussianMatrixMeasure s n`
(`main.tex:169–184, 248–257`): for $s \ge 1$ and $0 \le \varepsilon_0 < 1$, the probability that
some clean row $i \in S_{\mathrm{clean}}$ violates the two-sided signal distortion or upper noise
distortion is at most
$4 |S_{\mathrm{clean}}| \exp(-s(\varepsilon_0^2 / 2 - \varepsilon_0^3 / 3) / 2)$. -/
theorem measureReal_not_isCleanRowJLDistortion_le (B N : Matrix (Fin m) (Fin n) ℝ)
    (S_clean : Finset (Fin m)) (hs : 1 ≤ s) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (hε₁ : ε₀ < 1) :
    (ProbabilityTheory.jlGaussianMatrixMeasure s n).real
        {G | ¬ IsCleanRowJLDistortion B N (gaussianJLMatrix G) S_clean ε₀} ≤
      4 * (S_clean.card : ℝ) *
        Real.exp (-(s : ℝ) * (ε₀ ^ 2 / 2 - ε₀ ^ 3 / 3) / 2) := by
  let μ := ProbabilityTheory.jlGaussianMatrixMeasure s n
  let badB : Fin m → Set (Fin s → Fin n → ℝ) := fun i ↦
    {G | ‖ProbabilityTheory.gaussianProjectionLinearMap G (rowVec B i)‖ ^ 2 <
        (1 - ε₀) * ‖rowVec B i‖ ^ 2 ∨
      (1 + ε₀) * ‖rowVec B i‖ ^ 2 <
        ‖ProbabilityTheory.gaussianProjectionLinearMap G (rowVec B i)‖ ^ 2}
  let badN : Fin m → Set (Fin s → Fin n → ℝ) := fun i ↦
    {G | ‖ProbabilityTheory.gaussianProjectionLinearMap G (rowVec N i)‖ ^ 2 <
        (1 - ε₀) * ‖rowVec N i‖ ^ 2 ∨
      (1 + ε₀) * ‖rowVec N i‖ ^ 2 <
        ‖ProbabilityTheory.gaussianProjectionLinearMap G (rowVec N i)‖ ^ 2}
  let badRow : Fin m → Set (Fin s → Fin n → ℝ) := fun i ↦ badB i ∪ badN i
  have hsub :
      {G : Fin s → Fin n → ℝ |
        ¬ IsCleanRowJLDistortion B N (gaussianJLMatrix G) S_clean ε₀} ⊆
      ⋃ i ∈ S_clean, badRow i := by
    intro G hG
    simp only [Set.mem_ofPred_eq, isCleanRowJLDistortion_iff] at hG
    push Not at hG
    rcases hG with ⟨i, hi, hGi⟩
    refine Set.mem_iUnion₂.mpr ⟨i, hi, ?_⟩
    simp only [badRow, badB, badN, Set.mem_union, Set.mem_ofPred_eq,
      ← rowNorm_def, ← rowNorm_sketchMatrix_gaussianJLMatrix]
    by_cases hB1 :
        (1 - ε₀) * rowNorm B i ^ 2 ≤ rowNorm (sketchMatrix B (gaussianJLMatrix G)) i ^ 2
    · by_cases hB2 :
          rowNorm (sketchMatrix B (gaussianJLMatrix G)) i ^ 2 ≤ (1 + ε₀) * rowNorm B i ^ 2
      · exact Or.inr (Or.inr (hGi ⟨hB1, hB2⟩))
      · exact Or.inl (Or.inr (lt_of_not_ge hB2))
    · exact Or.inl (Or.inl (lt_of_not_ge hB1))
  have hrow_le : ∀ i ∈ S_clean,
      μ.real (badRow i) ≤ 4 * Real.exp (-(s : ℝ) * (ε₀ ^ 2 / 2 - ε₀ ^ 3 / 3) / 2) := fun i _ ↦ by
    have hB_le := ProbabilityTheory.measureReal_norm_sq_gaussianProjectionLinearMap_two_sided_le
      hs hε₀ hε₁ (rowVec B i)
    have hN_le := ProbabilityTheory.measureReal_norm_sq_gaussianProjectionLinearMap_two_sided_le
      hs hε₀ hε₁ (rowVec N i)
    have hU := measureReal_union_le (μ := μ) (badB i) (badN i)
    linarith
  calc μ.real {G | ¬ IsCleanRowJLDistortion B N (gaussianJLMatrix G) S_clean ε₀}
      ≤ μ.real (⋃ i ∈ S_clean, badRow i) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ i ∈ S_clean, μ.real (badRow i) := measureReal_biUnion_finset_le S_clean badRow
    _ ≤ ∑ _i ∈ S_clean, (4 * Real.exp (-(s : ℝ) * (ε₀ ^ 2 / 2 - ε₀ ^ 3 / 3) / 2)) :=
        Finset.sum_le_sum hrow_le
    _ = 4 * (S_clean.card : ℝ) * Real.exp (-(s : ℝ) * (ε₀ ^ 2 / 2 - ε₀ ^ 3 / 3) / 2) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- **Probabilistic Lemma 3.1 and Lemma A.1** (`\label{lem:row_concentration}`,
`main.tex:151–166, 248–257, 985–1011`): for $A = B + N$, under the proof's quantitative
signal-to-noise ratio hypothesis $\kappa \ge (6 + 4\varepsilon)/\varepsilon$, if the sketch
dimension $s \ge 1$ makes the Gaussian JL union-bound failure probability at scale
$\varepsilon_0 = 2\varepsilon / 3$ at most $\delta'$, then with probability at least $1 - \delta'$
under `ProbabilityTheory.jlGaussianMatrixMeasure s n`, every clean row $i \in S_{\mathrm{clean}}$
satisfies
$$(1 - \varepsilon)\|B_{i,:}\|_2^2 \le \|(A\Psi)_{i,:}\|_2^2 \le
  (1 + \varepsilon)\|B_{i,:}\|_2^2 + C\,\delta^2$$
where $\Psi = \mathrm{gaussianJLMatrix}(G)$ and
$C = \mathrm{crossTermConst}(\varepsilon) = 1 + \varepsilon$. -/
theorem lem_row_concentration_gaussian_prob {A B N : Matrix (Fin m) (Fin n) ℝ}
    {S_clean : Finset (Fin m)} {ε δ δ' κ : ℝ}
    (hs : 1 ≤ s) (hε₀ : 0 < ε) (hε₁ : ε < 1) (hκ : (6 + 4 * ε) / ε ≤ κ) (hδ : 0 ≤ δ)
    (hA : A = B + N)
    (hN : ∀ i ∈ S_clean, rowNorm N i ≤ δ) (hB : ∀ i ∈ S_clean, κ * δ ≤ rowNorm B i)
    (hfail :
      4 * (S_clean.card : ℝ) *
        Real.exp (-(s : ℝ) * ((2 * ε / 3) ^ 2 / 2 - (2 * ε / 3) ^ 3 / 3) / 2) ≤ δ') :
    1 - δ' ≤
      (ProbabilityTheory.jlGaussianMatrixMeasure s n).real
        {G | ∀ i ∈ S_clean,
          (1 - ε) * rowNorm B i ^ 2 ≤
              rowNorm (sketchMatrix A (gaussianJLMatrix G)) i ^ 2 ∧
            rowNorm (sketchMatrix A (gaussianJLMatrix G)) i ^ 2 ≤
              (1 + ε) * rowNorm B i ^ 2 + crossTermConst ε * δ ^ 2} := by
  let μ := ProbabilityTheory.jlGaussianMatrixMeasure s n
  let E : Set (Fin s → Fin n → ℝ) :=
    {G | ∀ i ∈ S_clean,
      (1 - ε) * rowNorm B i ^ 2 ≤ rowNorm (sketchMatrix A (gaussianJLMatrix G)) i ^ 2 ∧
        rowNorm (sketchMatrix A (gaussianJLMatrix G)) i ^ 2 ≤
          (1 + ε) * rowNorm B i ^ 2 + crossTermConst ε * δ ^ 2}
  have hcompl :
      Eᶜ ⊆ {G | ¬ IsCleanRowJLDistortion B N (gaussianJLMatrix G) S_clean (2 * ε / 3)} :=
    fun _ hG hJL ↦ hG fun _ hi ↦ lem_row_concentration_rescaled hA hJL hε₀ hκ hδ hN hB hi
  have hEc_le : μ.real Eᶜ ≤ δ' :=
    (measureReal_mono hcompl (measure_ne_top _ _)).trans
      ((measureReal_not_isCleanRowJLDistortion_le B N S_clean hs (by linarith)
        (by linarith)).trans hfail)
  have huniv : (1 : ℝ) ≤ μ.real E + μ.real Eᶜ := by
    have h1 : μ.real Set.univ = 1 := probReal_univ
    rw [← h1, ← Set.union_compl_self E]
    exact measureReal_union_le E Eᶜ
  linarith

/-- Positivity of the Algorithm 1 target sketch dimension `algSketchDim m α ε δ'`
(`Defs.lean`, `main.tex:291`) whenever `ε > 0`, `δ' > 0`, and `δ' < (1 - α) * m`. -/
theorem algSketchDim_pos {m : ℕ} {α ε δ' : ℝ} (hε : 0 < ε) (hδ' : 0 < δ')
    (hlog : δ' < (1 - α) * (m : ℝ)) : 0 < algSketchDim m α ε δ' := by
  rw [algSketchDim_def, Nat.ceil_pos]
  exact mul_pos (by positivity) (Real.log_pos ((one_lt_div hδ').mpr hlog))

/-- **Algorithm 1 Gaussian JL Row Concentration** (`main.tex:154, 254, 291`): choosing sketch
dimension `s ≥ 3 * algSketchDim m α ε (δ' / 8)` under `1 ≤ m`, `α < 1 / 2`, `0 < ε < 1`,
`0 < δ' ≤ 1`, and `κ ≥ (6 + 4 * ε) / ε` ensures the union-bound failure probability hypothesis of
`lem_row_concentration_gaussian_prob`, yielding clean-row concentration with probability at least
`1 - δ'`. -/
theorem lem_row_concentration_gaussian_prob_of_algSketchDim
    {A B N : Matrix (Fin m) (Fin n) ℝ} {S_clean : Finset (Fin m)} {α ε δ δ' κ : ℝ}
    (hm : 1 ≤ m) (hα1 : α < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hκ : (6 + 4 * ε) / ε ≤ κ) (hδ : 0 ≤ δ) (hδ'_pos : 0 < δ') (hδ'_le : δ' ≤ 1)
    (hs : 3 * algSketchDim m α ε (δ' / 8) ≤ s) (hA : A = B + N)
    (hN : ∀ i ∈ S_clean, rowNorm N i ≤ δ) (hB : ∀ i ∈ S_clean, κ * δ ≤ rowNorm B i) :
    1 - δ' ≤
      (ProbabilityTheory.jlGaussianMatrixMeasure s n).real
        {G | ∀ i ∈ S_clean,
          (1 - ε) * rowNorm B i ^ 2 ≤
              rowNorm (sketchMatrix A (gaussianJLMatrix G)) i ^ 2 ∧
            rowNorm (sketchMatrix A (gaussianJLMatrix G)) i ^ 2 ≤
              (1 + ε) * rowNorm B i ^ 2 + crossTermConst ε * δ ^ 2} := by
  have h1α : 0 < 1 - α := by linarith
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog_lt : δ' / 8 < (1 - α) * (m : ℝ) := by nlinarith
  have hs1 : 1 ≤ s := by have := algSketchDim_pos hε0 (by positivity) hlog_lt; omega
  let L : ℝ := Real.log (((1 - α) * (m : ℝ)) / (δ' / 8))
  have harg_gt : 1 < ((1 - α) * (m : ℝ)) / (δ' / 8) :=
    (one_lt_div (by positivity)).mpr hlog_lt
  have hL_le : L ≤ (s : ℝ) * ((2 * ε / 3) ^ 2 / 2 - (2 * ε / 3) ^ 3 / 3) / 2 := by
    have halg_le : 8 * (1 / ε ^ 2) * L ≤ (algSketchDim m α ε (δ' / 8) : ℝ) := by
      rw [algSketchDim_def]; exact Nat.le_ceil _
    have hs_real : (3 : ℝ) * (algSketchDim m α ε (δ' / 8) : ℝ) ≤ (s : ℝ) := by
      exact_mod_cast hs
    have h24 : 24 * (1 / ε ^ 2) * L ≤ (s : ℝ) := by linarith
    have hL_pos : 0 < L := Real.log_pos harg_gt
    have hsq : 0 ≤ ε ^ 2 := sq_nonneg ε
    have hcubic : (10 / 81 : ℝ) * ε ^ 2 ≤ (2 * ε / 3) ^ 2 / 2 - (2 * ε / 3) ^ 3 / 3 := by
      nlinarith
    have h2 : (24 * (1 / ε ^ 2) * L) * ((10 / 81 : ℝ) * ε ^ 2) / 2 = (40 / 27 : ℝ) * L := by
      field_simp [hε0.ne']; ring
    have h1 : (40 / 27 : ℝ) * L ≤ (s : ℝ) * ((10 / 81 : ℝ) * ε ^ 2) / 2 := by
      have : 0 ≤ ((10 / 81 : ℝ) * ε ^ 2) / 2 := by positivity
      nlinarith
    have h3 : (s : ℝ) * ((10 / 81 : ℝ) * ε ^ 2) / 2 ≤
        (s : ℝ) * ((2 * ε / 3) ^ 2 / 2 - (2 * ε / 3) ^ 3 / 3) / 2 := by
      have : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      nlinarith
    linarith
  have hexp_le :
      Real.exp (-(s : ℝ) * ((2 * ε / 3) ^ 2 / 2 - (2 * ε / 3) ^ 3 / 3) / 2) ≤
        δ' / (8 * (1 - α) * (m : ℝ)) := by
    have hexp :
        Real.exp (-(s : ℝ) * ((2 * ε / 3) ^ 2 / 2 - (2 * ε / 3) ^ 3 / 3) / 2) ≤ Real.exp (-L) :=
      Real.exp_le_exp.mpr (by linarith)
    refine hexp.trans_eq ?_
    rw [Real.exp_neg, Real.exp_log (zero_lt_one.trans harg_gt)]
    field_simp
  have hcard_le : (S_clean.card : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (by simpa [Fintype.card_fin] using Finset.card_le_univ S_clean)
  have h4_le : 4 * (S_clean.card : ℝ) ≤ 8 * (1 - α) * (m : ℝ) := by nlinarith
  have hfail :
      4 * (S_clean.card : ℝ) *
        Real.exp (-(s : ℝ) * ((2 * ε / 3) ^ 2 / 2 - (2 * ε / 3) ^ 3 / 3) / 2) ≤ δ' := by
    calc 4 * (S_clean.card : ℝ) *
          Real.exp (-(s : ℝ) * ((2 * ε / 3) ^ 2 / 2 - (2 * ε / 3) ^ 3 / 3) / 2)
        ≤ (8 * (1 - α) * (m : ℝ)) * (δ' / (8 * (1 - α) * (m : ℝ))) :=
          mul_le_mul h4_le hexp_le (by positivity) (by positivity)
      _ = δ' := mul_div_cancel₀ δ' (by positivity)
  exact lem_row_concentration_gaussian_prob hs1 hε0 hε1 hκ hδ hA hN hB hfail

end ProbabilisticConcentration

/-! ### 6. Counterexample to literal Lemma 3.1 under $\kappa > 1$ alone and non-vacuity witness -/

section CounterexampleAndNonvacuity

private lemma isCleanRowJLDistortion_one {m n : ℕ} (B N : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset (Fin m)) {ε : ℝ} (hε : 0 ≤ ε) :
    IsCleanRowJLDistortion B N (1 : Matrix (Fin n) (Fin n) ℝ) S ε := by
  rw [isCleanRowJLDistortion_iff]
  intro i _
  have hB1 : sketchMatrix B (1 : Matrix (Fin n) (Fin n) ℝ) = B := by
    rw [sketchMatrix_def, Matrix.mul_one]
  have hN1 : sketchMatrix N (1 : Matrix (Fin n) (Fin n) ℝ) = N := by
    rw [sketchMatrix_def, Matrix.mul_one]
  rw [hB1, hN1]
  have hB_sq : 0 ≤ rowNorm B i ^ 2 := sq_nonneg _
  have hN_sq : 0 ≤ rowNorm N i ^ 2 := sq_nonneg _
  exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith⟩

private def ceCleanFin3 : Finset (Fin 3) := {0, 1}

private def ceB : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i ∈ ceCleanFin3 then 2 else 0

private def ceN : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i ∈ ceCleanFin3 then -1 else 12

private def ceA : Matrix (Fin 3) (Fin 1) ℝ := ceB + ceN

private def embedCol0RC {m n : ℕ} (M : Matrix (Fin m) (Fin 1) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  M * Matrix.of fun _ (j : Fin n) ↦ if (j : ℕ) = 0 then (1 : ℝ) else 0

private lemma embedCol0RC_apply {m n : ℕ} (M : Matrix (Fin m) (Fin 1) ℝ) (i : Fin m) (j : Fin n) :
    embedCol0RC M i j = if (j : ℕ) = 0 then M i 0 else 0 := by
  simp [embedCol0RC, Matrix.mul_apply]

private lemma embedCol0RC_add {m n : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin 1) ℝ) :
    embedCol0RC (n := n) (M₁ + M₂) = embedCol0RC M₁ + embedCol0RC M₂ :=
  Matrix.add_mul M₁ M₂ _

private lemma rowNorm_embedCol0RC {m n : ℕ} (hn : 1 ≤ n) (M : Matrix (Fin m) (Fin 1) ℝ)
    (i : Fin m) :
    rowNorm (embedCol0RC (n := n) M) i = rowNorm M i := by
  have hsq : rowNorm (embedCol0RC (n := n) M) i ^ 2 = rowNorm M i ^ 2 := by
    rw [rowNorm_sq_eq_sum, rowNorm_sq_eq_sum, Fin.sum_univ_one]
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp [embedCol0RC_apply]
    · intro j _ hj
      have hj0 : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
      simp [embedCol0RC_apply, hj0]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  exact (sq_eq_sq₀ (rowNorm_nonneg _ i) (rowNorm_nonneg M i)).mp hsq

private lemma maxCleanRowNorm_embedCol0RC {m n : ℕ} (hn : 1 ≤ n)
    (M : Matrix (Fin m) (Fin 1) ℝ) {S : Finset (Fin m)} (hS : S.Nonempty) :
    maxCleanRowNorm (embedCol0RC (n := n) M) S = maxCleanRowNorm M S := by
  rw [maxCleanRowNorm_eq_sup' _ hS, maxCleanRowNorm_eq_sup' _ hS]
  exact Finset.sup'_congr hS rfl fun i _ ↦ rowNorm_embedCol0RC hn M i

private lemma rank_embedCol0RC_eq_one {m n : ℕ} (hn : 1 ≤ n) (B : Matrix (Fin m) (Fin 1) ℝ)
    (hB0 : ∃ i : Fin m, B i 0 ≠ 0) :
    (embedCol0RC (n := n) B).rank = 1 := by
  have hle : (embedCol0RC (n := n) B).rank ≤ 1 :=
    (Matrix.rank_mul_le_left _ _).trans (by simpa using B.rank_le_card_width)
  have hpos : 0 < (embedCol0RC (n := n) B).rank := by
    rw [Matrix.rank, Module.finrank_pos_iff]
    rcases hB0 with ⟨i, hi⟩
    let x : Fin n → ℝ := Pi.single ⟨0, hn⟩ (1 : ℝ)
    refine ⟨⟨⟨(embedCol0RC (n := n) B).mulVecLin x, LinearMap.mem_range.mpr ⟨x, rfl⟩⟩, 0, ?_⟩⟩
    intro hzero
    have heval := congrArg (fun v ↦ v.1 i) hzero
    have hmul : (embedCol0RC (n := n) B).mulVecLin x i = B i 0 := by
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp [x, embedCol0RC_apply]
      · intro j _ hj
        simp [x, hj]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply] at heval
    exact hi (hmul.symm.trans heval)
  omega

private lemma ce_hypotheses {n : ℕ} (hn : 1 ≤ n) :
    embedCol0RC (n := n) ceA = embedCol0RC ceB + embedCol0RC ceN ∧
    (embedCol0RC (n := n) ceB).rank = 1 ∧
    (0 : ℝ) < 1 / 3 ∧ (1 / 3 : ℝ) < 1 / 2 ∧
    ((advRows ceCleanFin3).card : ℝ) = (1 / 3 : ℝ) * (3 : ℝ) ∧ ceCleanFin3.Nonempty ∧
    (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ (0 : ℝ) < 10 ∧ (0 : ℝ) < 1 / 10 ∧ (1 / 10 : ℝ) < 1 ∧
    (∀ i ∈ ceCleanFin3, rowNorm (embedCol0RC (n := n) ceN) i ≤ 1) ∧
    (∀ i ∈ ceCleanFin3, (2 : ℝ) * 1 ≤ rowNorm (embedCol0RC (n := n) ceB) i) ∧
    (∀ j ∈ advRows ceCleanFin3,
      maxCleanRowNorm (embedCol0RC (n := n) ceB) ceCleanFin3 + 10 ≤
        rowNorm (embedCol0RC (n := n) ceA) j) := by
  have hne : ceCleanFin3.Nonempty := ⟨0, by decide⟩
  have hB : ∀ i ∈ ceCleanFin3, rowNorm ceB i = 2 := fun i hi ↦ by
    have hsq : rowNorm ceB i ^ 2 = 4 := by
      rw [rowNorm_sq_eq_sum, Fin.sum_univ_one]; simp [ceB, hi]; norm_num
    nlinarith [rowNorm_nonneg ceB i]
  have hrank : (embedCol0RC (n := n) ceB).rank = 1 :=
    rank_embedCol0RC_eq_one hn ceB ⟨0, by simp [ceB, ceCleanFin3]⟩
  refine ⟨embedCol0RC_add ceB ceN, hrank, by norm_num, by norm_num,
    ?_, hne, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · have hcard : (advRows ceCleanFin3).card = 1 := by rw [advRows_def]; decide
    rw [hcard]; norm_num
  · intro i hi
    rw [rowNorm_embedCol0RC hn]
    have hsq : rowNorm ceN i ^ 2 = 1 := by
      rw [rowNorm_sq_eq_sum, Fin.sum_univ_one]; simp [ceN, hi]
    nlinarith [rowNorm_nonneg ceN i]
  · intro i hi
    rw [rowNorm_embedCol0RC hn, hB i hi]
    norm_num
  · intro j hj
    have hj_not : j ∉ ceCleanFin3 := mem_advRows.mp hj
    have hAsq : rowNorm ceA j ^ 2 = 144 := by
      rw [rowNorm_sq_eq_sum, Fin.sum_univ_one]; simp [ceA, ceB, ceN, hj_not]; norm_num
    have hAj : rowNorm ceA j = 12 := by nlinarith [rowNorm_nonneg ceA j]
    have hmax : maxCleanRowNorm ceB ceCleanFin3 ≤ 2 :=
      (maxCleanRowNorm_le_iff ceB hne).mpr fun i hi ↦ (hB i hi).le
    rw [maxCleanRowNorm_embedCol0RC hn ceB hne, rowNorm_embedCol0RC hn ceA]
    linarith

private lemma ce_row0_lt {n s : ℕ} (hn : 1 ≤ n) (Ψ : Matrix (Fin n) (Fin s) ℝ)
    (hJL : IsCleanRowJLDistortion (embedCol0RC (n := n) ceB) (embedCol0RC ceN) Ψ
      ceCleanFin3 (1 / 10)) :
    rowNorm (sketchMatrix (embedCol0RC (n := n) ceA) Ψ) 0 ^ 2 <
      (1 - 1 / 10 : ℝ) * rowNorm (embedCol0RC (n := n) ceB) 0 ^ 2 := by
  have h0_mem : (0 : Fin 3) ∈ ceCleanFin3 := by decide
  have hB0_sq : rowNorm (embedCol0RC (n := n) ceB) 0 ^ 2 = 4 := by
    rw [rowNorm_embedCol0RC hn, rowNorm_sq_eq_sum, Fin.sum_univ_one]; simp [ceB, h0_mem]; norm_num
  have hA0_vec : rowVec (sketchMatrix (embedCol0RC (n := n) ceA) Ψ) 0 =
      (1 / 2 : ℝ) • rowVec (sketchMatrix (embedCol0RC (n := n) ceB) Ψ) 0 := by
    ext l
    simp only [rowVec_apply, PiLp.smul_apply, smul_eq_mul, sketchMatrix_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [embedCol0RC_apply]
    split_ifs
    · simp [ceA, ceB, ceN, h0_mem]; ring
    · simp
  have hA0_sq : rowNorm (sketchMatrix (embedCol0RC (n := n) ceA) Ψ) 0 ^ 2 =
      (1 / 4 : ℝ) * rowNorm (sketchMatrix (embedCol0RC (n := n) ceB) Ψ) 0 ^ 2 := by
    rw [rowNorm_def, hA0_vec, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_pow, ← rowNorm_def]; ring
  have hJL0_hi : rowNorm (sketchMatrix (embedCol0RC (n := n) ceB) Ψ) 0 ^ 2 ≤
      (1 + 1 / 10 : ℝ) * rowNorm (embedCol0RC (n := n) ceB) 0 ^ 2 :=
    (hJL 0 h0_mem).1.2
  linarith

/-- **Counterexample to the literal statement of Lemma 3.1 under $\kappa > 1$ without the proof's
threshold $\kappa \ge 4(1+\varepsilon)/\varepsilon$** (`main.tex:152–165` vs `main.tex:236, 998`):
for **every** column dimension $n \ge 1$, there exist $m = 3$, $k = 1$, clean/noise/corrupted
matrices $B, N, A \in \mathbb{R}^{3 \times n}$ with $A = B + N$ and $\mathrm{rank}(B) = 1$,
clean row set $S_{\mathrm{clean}} = \{0, 1\}$, outlier fraction $\alpha = 1/3 \in (0, 1/2)$ with
$|S_{\mathrm{adv}}| = \alpha m = 1$, noise bound $\delta = 1 > 0$, signal-to-noise parameter
$\kappa = 2 > 1$, outlier separation $\Delta = 10 > 0$, and distortion $\varepsilon = 1/10 \in
(0, 1)$ satisfying every standing and local hypothesis of Lemma 3.1 (and admitting JL projection
matrices $\Psi_0 \in \mathbb{R}^{n \times n}$ satisfying `IsCleanRowJLDistortion`), yet for
**every** sketch dimension $s$ and **every** projection matrix $\Psi \in \mathbb{R}^{n \times s}$
satisfying the JL distortion bound on $S_{\mathrm{clean}}$, the literal lower bound
$(1 - \varepsilon)\|B_{i,:}\|_2^2 \le \|(A\Psi)_{i,:}\|_2^2$ fails on $S_{\mathrm{clean}}$. -/
theorem lem_row_concentration_counterexample {n : ℕ} (hn : 1 ≤ n) :
    ∃ (B N A : Matrix (Fin 3) (Fin n) ℝ) (S_clean : Finset (Fin 3))
      (α δ κ Δ ε : ℝ),
      A = B + N ∧
      B.rank = 1 ∧
      0 < α ∧ α < 1 / 2 ∧
      ((advRows S_clean).card : ℝ) = α * (3 : ℝ) ∧
      S_clean.Nonempty ∧
      0 < δ ∧ 1 < κ ∧ 0 < Δ ∧ 0 < ε ∧ ε < 1 ∧
      (∀ i ∈ S_clean, rowNorm N i ≤ δ) ∧
      (∀ i ∈ S_clean, κ * δ ≤ rowNorm B i) ∧
      (∀ j ∈ advRows S_clean, maxCleanRowNorm B S_clean + Δ ≤ rowNorm A j) ∧
      (∃ Ψ₀ : Matrix (Fin n) (Fin n) ℝ, IsCleanRowJLDistortion B N Ψ₀ S_clean ε) ∧
      (∀ (s : ℕ) (Ψ : Matrix (Fin n) (Fin s) ℝ),
        IsCleanRowJLDistortion B N Ψ S_clean ε →
        ∃ i ∈ S_clean,
          rowNorm (sketchMatrix A Ψ) i ^ 2 < (1 - ε) * rowNorm B i ^ 2) := by
  rcases ce_hypotheses hn with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  exact ⟨embedCol0RC ceB, embedCol0RC ceN, embedCol0RC ceA, ceCleanFin3, 1 / 3, 1, 2, 10, 1 / 10,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    ⟨1, isCleanRowJLDistortion_one _ _ ceCleanFin3 (by norm_num)⟩,
    fun _ Ψ hJL ↦ ⟨0, by decide, ce_row0_lt hn Ψ hJL⟩⟩

/-- **Probabilistic Refutation of Literal Lemma 3.1 under $\kappa > 1$ alone**
(`main.tex:152–165, 248–257`): for **every** column dimension $n \ge 1$, on the same rank-$1$
instance in $\mathbb{R}^{3 \times n}$ with $\alpha = 1/3$, $\delta = 1$, $\kappa = 2$,
$\Delta = 10$, and $\varepsilon = 1/10$, the Gaussian JL sketch-dimension and union-bound hypotheses
of Lemma 3.1 are non-vacuously satisfied at $s_0 = 2400$ ($1 \le s_0 \le 2400$, giving genuine
dimensionality reduction $s_0 < n$ for $n > 2400$) and $\delta_0' = 1/4$, yet for **every**
$s \ge 1$ and $\delta' < 1/2$ satisfying the Gaussian JL union bound, the Lemma 3.1 concentration
event holds with probability strictly less than $1 - \delta'$. -/
theorem lem_row_concentration_gaussian_prob_refuted {n : ℕ} (hn : 1 ≤ n) :
    ∃ (B N A : Matrix (Fin 3) (Fin n) ℝ) (S_clean : Finset (Fin 3))
      (α δ κ Δ ε : ℝ),
      A = B + N ∧
      B.rank = 1 ∧
      0 < α ∧ α < 1 / 2 ∧
      ((advRows S_clean).card : ℝ) = α * (3 : ℝ) ∧
      S_clean.Nonempty ∧
      0 < δ ∧ 1 < κ ∧ 0 < Δ ∧ 0 < ε ∧ ε < 1 ∧
      (∀ i ∈ S_clean, rowNorm N i ≤ δ) ∧
      (∀ i ∈ S_clean, κ * δ ≤ rowNorm B i) ∧
      (∀ j ∈ advRows S_clean, maxCleanRowNorm B S_clean + Δ ≤ rowNorm A j) ∧
      (∃ (s₀ : ℕ) (δ₀' : ℝ),
        1 ≤ s₀ ∧ s₀ ≤ 2400 ∧ 0 < δ₀' ∧ δ₀' < 1 / 2 ∧
        algSketchDim 3 α ε δ₀' ≤ s₀ ∧
        4 * (S_clean.card : ℝ) *
          Real.exp (-(s₀ : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) ≤ δ₀') ∧
      (∀ (s : ℕ) (δ' : ℝ), 1 ≤ s → δ' < 1 / 2 →
        4 * (S_clean.card : ℝ) *
          Real.exp (-(s : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) ≤ δ' →
        (ProbabilityTheory.jlGaussianMatrixMeasure s n).real
          {G | ∀ i ∈ S_clean,
            (1 - ε) * rowNorm B i ^ 2 ≤
                rowNorm (sketchMatrix A (gaussianJLMatrix G)) i ^ 2 ∧
              rowNorm (sketchMatrix A (gaussianJLMatrix G)) i ^ 2 ≤
                (1 + ε) * rowNorm B i ^ 2 + crossTermConst ε * δ ^ 2} < 1 - δ') := by
  rcases ce_hypotheses hn with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  refine ⟨embedCol0RC ceB, embedCol0RC ceN, embedCol0RC ceA, ceCleanFin3,
    1 / 3, 1, 2, 10, 1 / 10, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, ?_, ?_⟩
  · refine ⟨2400, 1 / 4, by omega, le_rfl, by norm_num, by norm_num, ?_, ?_⟩
    · rw [algSketchDim_def, Nat.ceil_le]
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h8_le : (8 : ℝ) ≤ Real.exp 3 := by
        calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
          _ ≤ Real.exp 1 ^ (3 : ℕ) := by gcongr
          _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      have hlog8 : Real.log 8 ≤ 3 := (Real.log_le_iff_le_exp (by norm_num)).mpr h8_le
      push_cast
      rw [show (1 - 1 / 3 : ℝ) * 3 / (1 / 4) = 8 by norm_num]
      linarith
    · have hexp_base : (12 / 5 : ℝ) ≤ Real.exp (7 / 5 : ℝ) := by
        linarith [Real.add_one_le_exp (7 / 5 : ℝ)]
      have hexp_pow : (32 : ℝ) ≤ Real.exp (28 / 5 : ℝ) := by
        calc (32 : ℝ) ≤ (12 / 5 : ℝ) ^ (4 : ℕ) := by norm_num
          _ ≤ Real.exp (7 / 5 : ℝ) ^ (4 : ℕ) := by gcongr
          _ = Real.exp (28 / 5 : ℝ) := by rw [← Real.exp_nat_mul]; norm_num
      have hneg : Real.exp (-(28 / 5 : ℝ)) ≤ 1 / 32 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) hexp_pow
      have hcard : ceCleanFin3.card = 2 := by decide
      rw [hcard]
      push_cast
      rw [show -(2400 : ℝ) * ((1 / 10 : ℝ) ^ 2 / 2 - (1 / 10 : ℝ) ^ 3 / 3) / 2 =
          -(28 / 5 : ℝ) by norm_num]
      linarith
  · intro s δ' hs hδ'_lt hprob
    let E : Set (Fin s → Fin n → ℝ) :=
      {G | ∀ i ∈ ceCleanFin3,
        (1 - (1 / 10 : ℝ)) * rowNorm (embedCol0RC (n := n) ceB) i ^ 2 ≤
            rowNorm (sketchMatrix (embedCol0RC (n := n) ceA) (gaussianJLMatrix G)) i ^ 2 ∧
          rowNorm (sketchMatrix (embedCol0RC (n := n) ceA) (gaussianJLMatrix G)) i ^ 2 ≤
            (1 + (1 / 10 : ℝ)) * rowNorm (embedCol0RC (n := n) ceB) i ^ 2 +
              crossTermConst (1 / 10) * (1 : ℝ) ^ 2}
    have hsub : E ⊆
        {G | ¬ IsCleanRowJLDistortion (embedCol0RC (n := n) ceB) (embedCol0RC ceN)
          (gaussianJLMatrix G) ceCleanFin3 (1 / 10)} :=
      fun _ hG hJL ↦ not_lt_of_ge (hG 0 (by decide)).1 (ce_row0_lt hn (gaussianJLMatrix _) hJL)
    have hmeas_le : (ProbabilityTheory.jlGaussianMatrixMeasure s n).real E ≤ δ' :=
      (measureReal_mono hsub (measure_ne_top _ _)).trans
        ((measureReal_not_isCleanRowJLDistortion_le (embedCol0RC (n := n) ceB) (embedCol0RC ceN)
          ceCleanFin3 hs (by norm_num) (by norm_num)).trans hprob)
    exact hmeas_le.trans_lt (by linarith)

/-- **Non-vacuity witness for the repaired Lemma 3.1 (`lem_row_concentration_rescaled`)**:
for every column dimension $n \ge 1$, the hypotheses of `lem_row_concentration_rescaled` are
jointly satisfiable on a rank-$1$ $3 \times n$ clean/noise/corrupted matrix decomposition with
nonempty clean set $S_{\mathrm{clean}}$, positive noise bound $\delta = 1$, distortion
$\varepsilon = 1/2$, and $\kappa = 16 = (6 + 4\varepsilon)/\varepsilon$. -/
theorem lem_row_concentration_nonvacuous {n : ℕ} (hn : 1 ≤ n) :
    ∃ (B N A : Matrix (Fin 3) (Fin n) ℝ) (Ψ : Matrix (Fin n) (Fin n) ℝ)
      (S_clean : Finset (Fin 3)) (ε δ κ : ℝ),
      A = B + N ∧
      B.rank = 1 ∧
      S_clean.Nonempty ∧
      0 < ε ∧ ε < 1 ∧ 0 < δ ∧
      (6 + 4 * ε) / ε ≤ κ ∧
      IsCleanRowJLDistortion B N Ψ S_clean (2 * ε / 3) ∧
      (∀ i ∈ S_clean, rowNorm N i ≤ δ) ∧
      (∀ i ∈ S_clean, κ * δ ≤ rowNorm B i) ∧
      (∀ i ∈ S_clean,
        (1 - ε) * rowNorm B i ^ 2 ≤ rowNorm (sketchMatrix A Ψ) i ^ 2 ∧
          rowNorm (sketchMatrix A Ψ) i ^ 2 ≤
            (1 + ε) * rowNorm B i ^ 2 + crossTermConst ε * δ ^ 2) := by
  let B₀ : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 16
  let N₀ : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let B : Matrix (Fin 3) (Fin n) ℝ := embedCol0RC B₀
  let N : Matrix (Fin 3) (Fin n) ℝ := embedCol0RC N₀
  let Ψ : Matrix (Fin n) (Fin n) ℝ := 1
  have hrank : B.rank = 1 := rank_embedCol0RC_eq_one hn B₀ ⟨0, by simp [B₀]⟩
  have hJL : IsCleanRowJLDistortion B N Ψ ceCleanFin3 (2 * (1 / 2 : ℝ) / 3) :=
    isCleanRowJLDistortion_one B N ceCleanFin3 (by norm_num)
  have hN : ∀ i ∈ ceCleanFin3, rowNorm N i ≤ 1 := fun i _ ↦ by
    rw [rowNorm_embedCol0RC hn]
    have hsq : rowNorm N₀ i ^ 2 = 1 := by rw [rowNorm_sq_eq_sum, Fin.sum_univ_one]; simp [N₀]
    nlinarith [rowNorm_nonneg N₀ i]
  have hB : ∀ i ∈ ceCleanFin3, (16 : ℝ) * 1 ≤ rowNorm B i := fun i _ ↦ by
    rw [rowNorm_embedCol0RC hn]
    have hsq : rowNorm B₀ i ^ 2 = 256 := by
      rw [rowNorm_sq_eq_sum, Fin.sum_univ_one]; simp [B₀]; norm_num
    nlinarith [rowNorm_nonneg B₀ i]
  refine ⟨B, N, B + N, Ψ, ceCleanFin3, 1 / 2, 1, 16, rfl, hrank, ⟨0, by decide⟩,
    by norm_num, by norm_num, by norm_num, by norm_num, hJL, hN, hB, fun i hi ↦ ?_⟩
  exact lem_row_concentration_rescaled rfl hJL (by norm_num) (by norm_num) (by norm_num) hN hB hi

end CounterexampleAndNonvacuity

end Papers.arxiv_2504_02432
