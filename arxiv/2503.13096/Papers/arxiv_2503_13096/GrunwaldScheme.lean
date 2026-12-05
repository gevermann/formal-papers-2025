module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Cypres Verbeeck and Nikolaos Sfakianakis,
"Beyond Classical Diffusion: Fractional Derivatives in Transport and Stochastic Systems",
arXiv:2503.13096 (v1), https://arxiv.org/abs/2503.13096. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv-2503.13096/README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2503_13096.WSGDErrorBounds

/-!
# Shifted Grünwald–Letnikov Periodic Scheme and Discrete Mass Dissipation

Formalizes the spatial discretization, explicit periodic scheme, midpoint weight repair,
row-circulant representation, and exact discrete mass dissipation of Section 4.2
(`\eqref{LRLGrun}`–`\eqref{numschememac}`, `ex_article.tex`, lines 1178–1447) of Cypres Verbeeck
and Nikolaos Sfakianakis, *"Beyond Classical Diffusion: Fractional Derivatives in Transport and
Stochastic Systems"* (`arXiv:2503.13096v1`), under standard Lean axioms:

1. **Shifted Grünwald stencil and combined $\mathcal{O}(h^2)$ Riesz grid approximation**:
   `shiftedGrunwaldWeight`, `shiftedGrunwaldWeight_one`, `shiftedGrunwaldWeight_pos_of_three_le`,
   `hasSum_shiftedGrunwaldWeight_zero`, `leftWSGDOp_one_zero_grid_eq_sum`,
   `rightWSGDOp_one_zero_grid_eq_sum`, and `exists_uniform_bound_rieszIntervalRL_grid_of_support`.
2. **Bounded-domain explicit step and midpoint weight repair**: `rieszSchemeRatio`,
   `rieszSchemeRatio_neg_of_mem_Ioo`, `boundedSchemeStep`, `boundedSchemeStep_eq_reindexed`,
   `midpointWeightVec`, `midpointWeightVec_rev`, `boundedSchemeStep_midpoint_eq_dotProduct`, and
   `boundedSchemeStep_midpoint_ne_printed_w0`.
3. **Periodic shift permutation matrices, row-circulant equivalence, and mass dissipation**:
   `periodicShiftMatrix`, `periodicShiftMatrix_midpoint`, `periodicShiftMatrix_eq_permMatrix`,
   `periodicShiftMatrix_mul_transpose`, `periodicSchemeStep`,
   `periodicSchemeStep_midpoint_eq_boundedSchemeStep`,
   `periodicSchemeStep_eq_rowCirculant_mulVec`, `sum_periodicSchemeStep`, `sum_midpointWeightVec`,
   `sum_midpointWeightVec_lt_one`, and `tendsto_sum_midpointWeightVec_one`.

## Source correspondence

* `\eqref{LRLGrun}`, `\eqref{RRLGrun}` (`ex_article.tex`, lines 1204–1232):
  `shiftedGrunwaldWeight`, `shiftedGrunwaldWeight_one`, `shiftedGrunwaldWeight_pos_of_three_le`,
  `hasSum_shiftedGrunwaldWeight_zero`, `leftWSGDOp_one_zero_grid_eq_sum`,
  `rightWSGDOp_one_zero_grid_eq_sum`.
* `\eqref{secondorder}` (`ex_article.tex`, lines 1237–1242):
  `exists_uniform_bound_rieszIntervalRL_grid_of_support`.
* `\eqref{schemeeq}`–`\eqref{numschememac}` (`ex_article.tex`, lines 1261–1447):
  `rieszSchemeRatio`, `boundedSchemeStep`, `boundedSchemeStep_eq_reindexed`, `midpointWeightVec`,
  `midpointWeightVec_rev`, `boundedSchemeStep_midpoint_eq_dotProduct`,
  `boundedSchemeStep_midpoint_ne_printed_w0`, `periodicShiftMatrix`,
  `periodicShiftMatrix_midpoint`, `periodicShiftMatrix_eq_permMatrix`,
  `periodicShiftMatrix_mul_transpose`, `periodicSchemeStep`,
  `periodicSchemeStep_midpoint_eq_boundedSchemeStep`,
  `periodicSchemeStep_eq_rowCirculant_mulVec`, `sum_periodicSchemeStep`, `sum_midpointWeightVec`,
  `sum_midpointWeightVec_lt_one`, `tendsto_sum_midpointWeightVec_one`.

## Formalization notes

* In `ex_article.tex`, lines 1310 and 1339 (`arXiv:2503.13096v1`), the middle entry of
  $\overrightarrow{w}$ in `\eqref{explschemeM2}` is $1 - 2 r w_1^{(\alpha)}$
  (`boundedSchemeStep_midpoint_eq_dotProduct`) rather than the printed $1 - 2 r w_0^{(\alpha)}$
  (`boundedSchemeStep_midpoint_ne_printed_w0`).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_13096

open Complex Filter MeasureTheory NumericalAnalysis Set
open scoped ContDiff Matrix Topology

/-! ### 1. Shifted Grünwald Stencil and Combined $\mathcal{O}(h^2)$ Riesz Grid Bound -/

/-- Combined $(p, q) = (1, 0)$ shifted Grünwald stencil weights $w_j^{(\alpha)}$. -/
def shiftedGrunwaldWeight (α : ℝ) : ℕ → ℝ
  | 0 => α / 2 * grunwaldCoeff α 0
  | j + 1 => α / 2 * grunwaldCoeff α (j + 1) + (2 - α) / 2 * grunwaldCoeff α j

@[simp] theorem shiftedGrunwaldWeight_zero (α : ℝ) : shiftedGrunwaldWeight α 0 = α / 2 := by
  simp [shiftedGrunwaldWeight]

@[simp] theorem shiftedGrunwaldWeight_succ (α : ℝ) (j : ℕ) :
    shiftedGrunwaldWeight α (j + 1) =
      α / 2 * grunwaldCoeff α (j + 1) + (2 - α) / 2 * grunwaldCoeff α j := by rfl

/-- Explicit value $w_1^{(\alpha)} = \frac{2 - \alpha - \alpha^2}{2}$. -/
theorem shiftedGrunwaldWeight_one (α : ℝ) :
    shiftedGrunwaldWeight α 1 = (2 - α - α ^ 2) / 2 := by
  rw [shiftedGrunwaldWeight_succ α 0, grunwaldCoeff_one, grunwaldCoeff_zero]; ring

/-- For $\alpha \in (1, 2)$ and $j \ge 3$, $w_j^{(\alpha)} > 0$. -/
theorem shiftedGrunwaldWeight_pos_of_three_le {α : ℝ} (hα : α ∈ Ioo 1 2) {j : ℕ} (hj : 3 ≤ j) :
    0 < shiftedGrunwaldWeight α j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [shiftedGrunwaldWeight_succ]
  have hk1 := grunwaldCoeff_pos_of_two_le hα (j := k + 1) (by omega)
  have hk0 := grunwaldCoeff_pos_of_two_le hα (j := k) (by omega)
  have h1 : 0 < α / 2 := by linarith [hα.1]
  have h2 : 0 < (2 - α) / 2 := by linarith [hα.2]
  positivity

/-- For $\alpha \in (1, 2)$, $\sum_{j=0}^\infty w_j^{(\alpha)} = 0$. -/
theorem hasSum_shiftedGrunwaldWeight_zero {α : ℝ} (hα : α ∈ Ioo 1 2) :
    HasSum (shiftedGrunwaldWeight α) 0 := by
  have hC := hasSum_grunwaldCoeff_closedUnitDisk hα (ζ := 1) (by simp)
  simp only [one_pow, mul_one, sub_self,
    Complex.zero_cpow (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hα.1).ne')] at hC
  have hg : HasSum (grunwaldCoeff α) 0 := by simpa using Complex.reCLM.hasSum hC
  let g_s : ℕ → ℝ := fun j ↦ match j with | 0 => 0 | k + 1 => grunwaldCoeff α k
  have hg_s : HasSum g_s 0 := by rw [← hasSum_nat_add_iff' 1]; simpa [g_s] using hg
  have hc := (hg.mul_left (α / 2)).add (hg_s.mul_left ((2 - α) / 2))
  simp only [mul_zero, add_zero] at hc
  exact hc.congr_fun fun j ↦ by rcases j with _ | k <;> simp [g_s, shiftedGrunwaldWeight]

/-- Bounded-grid finite-sum reduction of the left WSGD operator for $(p, q) = (1, 0)$. -/
theorem leftWSGDOp_one_zero_grid_eq_sum (α a : ℝ) {h : ℝ} (hh : 0 < h) (i : ℕ) {u : ℝ → ℝ}
    (hsupp : ∀ y < a, u y = 0) :
    leftWSGDOp α h 1 0 u (a + (i : ℝ) * h) =
      (h ^ α)⁻¹ * ∑ j ∈ Finset.range (i + 2),
        shiftedGrunwaldWeight α j * u (a + (((i + 1 - j : ℕ) : ℝ) * h)) := by
  rw [leftWSGDOp_def, wsgdLambda1_one_zero, wsgdLambda2_one_zero]
  have hs1 : (∑' j : ℕ, grunwaldCoeff α j * u (a + (i : ℝ) * h - ((j : ℝ) - (1 : ℤ)) * h)) =
      ∑ j ∈ Finset.range (i + 2), grunwaldCoeff α j * u (a + (((i + 1 - j : ℕ) : ℝ) * h)) := by
    rw [tsum_eq_sum (s := Finset.range (i + 2)) fun j hj ↦ by
      have hj_n : i + 2 ≤ j := Nat.not_lt.mp (Finset.mem_range.not.mp hj)
      have hj_r : (i : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast hj_n
      rw [hsupp _ (by push_cast; nlinarith), mul_zero]]
    exact Finset.sum_congr rfl fun j hj ↦ by
      congr 2; rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]; push_cast; ring
  have hs2 : (∑' j : ℕ, grunwaldCoeff α j * u (a + (i : ℝ) * h - ((j : ℝ) - (0 : ℤ)) * h)) =
      ∑ j ∈ Finset.range (i + 1), grunwaldCoeff α j * u (a + (((i - j : ℕ) : ℝ) * h)) := by
    rw [tsum_eq_sum (s := Finset.range (i + 1)) fun j hj ↦ by
      have hj_n : i + 1 ≤ j := Nat.not_lt.mp (Finset.mem_range.not.mp hj)
      have hj_r : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj_n
      rw [hsupp _ (by push_cast; nlinarith), mul_zero]]
    exact Finset.sum_congr rfl fun j hj ↦ by
      congr 2; rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]; push_cast; ring
  rw [hs1, hs2, Finset.sum_range_succ' _ (i + 1), Finset.sum_range_succ' _ (i + 1)]
  simp only [Nat.add_sub_add_right, Nat.sub_zero, grunwaldCoeff_zero, shiftedGrunwaldWeight_zero,
    shiftedGrunwaldWeight_succ, mul_add, Finset.mul_sum, add_mul, div_eq_mul_inv]
  rw [add_right_comm, ← Finset.sum_add_distrib]
  congr 1; · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · ring

/-- Bounded-grid finite-sum reduction of the right WSGD operator for $(p, q) = (1, 0)$. -/
theorem rightWSGDOp_one_zero_grid_eq_sum (α a : ℝ) {h : ℝ} (hh : 0 < h) {M i : ℕ} (hi1 : 1 ≤ i)
    (hiM : i ≤ M) {u : ℝ → ℝ} (hsupp : ∀ y > a + (M : ℝ) * h, u y = 0) :
    rightWSGDOp α h 1 0 u (a + (i : ℝ) * h) =
      (h ^ α)⁻¹ * ∑ j ∈ Finset.range (M - i + 2),
        shiftedGrunwaldWeight α j * u (a + (((i + j - 1 : ℕ) : ℝ) * h)) := by
  rw [rightWSGDOp_def, wsgdLambda1_one_zero, wsgdLambda2_one_zero]
  have hs1 : (∑' j : ℕ, grunwaldCoeff α j * u (a + (i : ℝ) * h + ((j : ℝ) - (1 : ℤ)) * h)) =
      ∑ j ∈ Finset.range (M - i + 2),
        grunwaldCoeff α j * u (a + (((i + j - 1 : ℕ) : ℝ) * h)) := by
    rw [tsum_eq_sum (s := Finset.range (M - i + 2)) fun j hj ↦ by
      have hj_n : M - i + 2 ≤ j := Nat.not_lt.mp (Finset.mem_range.not.mp hj)
      have hj_r : (M : ℝ) - (i : ℝ) + 2 ≤ (j : ℝ) := by
        rw [← Nat.cast_sub hiM]; exact_mod_cast hj_n
      rw [hsupp _ (by push_cast; nlinarith), mul_zero]]
    exact Finset.sum_congr rfl fun j _ ↦ by
      congr 2; rw [Nat.cast_sub (by omega : 1 ≤ i + j)]; push_cast; ring
  have hs2 : (∑' j : ℕ, grunwaldCoeff α j * u (a + (i : ℝ) * h + ((j : ℝ) - (0 : ℤ)) * h)) =
      ∑ j ∈ Finset.range (M - i + 1),
        grunwaldCoeff α j * u (a + (((i + j : ℕ) : ℝ) * h)) := by
    rw [tsum_eq_sum (s := Finset.range (M - i + 1)) fun j hj ↦ by
      have hj_n : M - i + 1 ≤ j := Nat.not_lt.mp (Finset.mem_range.not.mp hj)
      have hj_r : (M : ℝ) - (i : ℝ) + 1 ≤ (j : ℝ) := by
        rw [← Nat.cast_sub hiM]; exact_mod_cast hj_n
      rw [hsupp _ (by push_cast; nlinarith), mul_zero]]
    exact Finset.sum_congr rfl fun j _ ↦ by congr 2; push_cast; ring
  rw [hs1, hs2, Finset.sum_range_succ' _ (M - i + 1), Finset.sum_range_succ' _ (M - i + 1)]
  simp only [Nat.add_zero, grunwaldCoeff_zero, shiftedGrunwaldWeight_zero,
    shiftedGrunwaldWeight_succ, mul_add, Finset.mul_sum, add_mul, div_eq_mul_inv]
  rw [add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [show i + (x + 1) - 1 = i + x by omega]; ring
  · ring

/-- **Combined second-order discrete Riesz grid approximation**: for $\alpha \in (1, 2)$ and
compactly supported $u$ vanishing outside $(a, b)$ with integrable whole-line Weyl derivatives of
orders $\alpha$ and $\alpha + 2$ (and integrable Fourier transform of the latter), the discrete
shifted Grünwald stencil approximates `rieszIntervalRL α a b u (a + i * h)` uniformly to
$\mathcal{O}(h^2)$ at all interior grid nodes $x_i = a + i h$ ($1 \le i < M$, $a + M h = b$). -/
theorem exists_uniform_bound_rieszIntervalRL_grid_of_support {α a b : ℝ} (hα : α ∈ Ioo 1 2)
    {u : ℝ → ℝ} (hsupp_L : ∀ y ≤ a, u y = 0) (hsupp_R : ∀ y ≥ b, u y = 0)
    (hu_cont : Continuous u) (hu_int : Integrable u volume)
    (hcd_Lα : ContDiff ℝ (⌊α⌋₊ + 1)
      (weylComplexIntegral ((α : ℂ) - ((⌊α⌋₊ + 1 : ℕ) : ℂ)) (fun y ↦ (u y : ℂ))))
    (hint_Lα : Integrable (weylLeftDeriv α (fun y ↦ (u y : ℂ))) volume)
    (hcd_Lα2 : ContDiff ℝ (⌊α + 2⌋₊ + 1)
      (weylComplexIntegral (((α + 2 : ℝ) : ℂ) - ((⌊α + 2⌋₊ + 1 : ℕ) : ℂ)) (fun y ↦ (u y : ℂ))))
    (hint_Lα2 : Integrable (weylLeftDeriv (α + 2) (fun y ↦ (u y : ℂ))) volume)
    (hF_Lα2 : Integrable (angularFourier (weylLeftDeriv (α + 2) (fun y ↦ (u y : ℂ)))) volume)
    (hcd_Rα : ContDiff ℝ (⌊α⌋₊ + 1)
      (weylComplexIntegral ((α : ℂ) - ((⌊α⌋₊ + 1 : ℕ) : ℂ)) (fun y ↦ (u (-y) : ℂ))))
    (hint_Rα : Integrable (weylRightDeriv α (fun y ↦ (u y : ℂ))) volume)
    (hcd_Rα2 : ContDiff ℝ (⌊α + 2⌋₊ + 1)
      (weylComplexIntegral (((α + 2 : ℝ) : ℂ) - ((⌊α + 2⌋₊ + 1 : ℕ) : ℂ))
        (fun y ↦ (u (-y) : ℂ))))
    (hint_Rα2 : Integrable (weylRightDeriv (α + 2) (fun y ↦ (u y : ℂ))) volume)
    (hF_Rα2 : Integrable (angularFourier (weylRightDeriv (α + 2) (fun y ↦ (u y : ℂ)))) volume) :
    ∃ C ≥ 0, ∀ ⦃h : ℝ⦄, 0 < h → ∀ ⦃M i : ℕ⦄, 1 ≤ i → i < M → a + (M : ℝ) * h = b →
      |rieszIntervalRL α a b u (a + (i : ℝ) * h) -
        (-(rieszRLCoeff α / h ^ α) *
          ((∑ j ∈ Finset.range (i + 2),
              shiftedGrunwaldWeight α j * u (a + (((i + 1 - j : ℕ) : ℝ) * h))) +
            (∑ j ∈ Finset.range (M - i + 2),
              shiftedGrunwaldWeight α j * u (a + (((i + j - 1 : ℕ) : ℝ) * h)))))| ≤
        C * h ^ 2 := by
  have hfloor : ⌊α⌋₊ + 1 = 2 := by
    have hf : ⌊α⌋₊ = 1 := (Nat.floor_eq_iff (by linarith [hα.1])).mpr
      ⟨by norm_num; exact hα.1.le, by norm_num; exact hα.2⟩
    omega
  obtain ⟨M₀, hM₀, hbd⟩ := exists_uniform_bound_wsgd_intervalRL_of_support hα (p := 1) (q := 0)
    (by decide) hsupp_L hsupp_R hu_cont hu_int hcd_Lα hint_Lα hcd_Lα2 hint_Lα2 hF_Lα2 hcd_Rα
    hint_Rα hcd_Rα2 hint_Rα2 hF_Rα2
  refine ⟨2 * |rieszRLCoeff α| * M₀, by positivity, fun h hh M i hi1 hiM hMb ↦ ?_⟩
  have hx : a + (i : ℝ) * h ∈ Ioo a b := by
    have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
    have hi_lt : (i : ℝ) < (M : ℝ) := by exact_mod_cast hiM
    exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨hL, hR⟩ := hbd hh (a + (i : ℝ) * h) hx
  have hL_sum := leftWSGDOp_one_zero_grid_eq_sum α a hh i fun y hy ↦ hsupp_L y hy.le
  have hR_sum := rightWSGDOp_one_zero_grid_eq_sum α a hh hi1 hiM.le fun y hy ↦
    hsupp_R y (hMb ▸ hy.le)
  have hdiff :
      rieszIntervalRL α a b u (a + (i : ℝ) * h) -
        (-(rieszRLCoeff α / h ^ α) *
          ((∑ j ∈ Finset.range (i + 2),
              shiftedGrunwaldWeight α j * u (a + (((i + 1 - j : ℕ) : ℝ) * h))) +
            (∑ j ∈ Finset.range (M - i + 2),
              shiftedGrunwaldWeight α j * u (a + (((i + j - 1 : ℕ) : ℝ) * h))))) =
        rieszRLCoeff α *
          ((leftWSGDOp α h 1 0 u (a + (i : ℝ) * h) -
              riemannLiouvilleDerivOrder 2 α a u (a + (i : ℝ) * h)) +
            (rightWSGDOp α h 1 0 u (a + (i : ℝ) * h) -
              riemannLiouvilleDerivRightOrder 2 α b u (a + (i : ℝ) * h))) := by
    rw [rieszIntervalRL_def, hfloor, hL_sum, hR_sum, div_eq_mul_inv]
    ring
  rw [hdiff, abs_mul]
  calc |rieszRLCoeff α| *
        |(leftWSGDOp α h 1 0 u (a + (i : ℝ) * h) -
            riemannLiouvilleDerivOrder 2 α a u (a + (i : ℝ) * h)) +
          (rightWSGDOp α h 1 0 u (a + (i : ℝ) * h) -
            riemannLiouvilleDerivRightOrder 2 α b u (a + (i : ℝ) * h))|
      ≤ |rieszRLCoeff α| *
          (|leftWSGDOp α h 1 0 u (a + (i : ℝ) * h) -
              riemannLiouvilleDerivOrder 2 α a u (a + (i : ℝ) * h)| +
            |rightWSGDOp α h 1 0 u (a + (i : ℝ) * h) -
              riemannLiouvilleDerivRightOrder 2 α b u (a + (i : ℝ) * h)|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
    _ ≤ |rieszRLCoeff α| * (M₀ * h ^ 2 + M₀ * h ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hL hR) (abs_nonneg _)
    _ = (2 * |rieszRLCoeff α| * M₀) * h ^ 2 := by ring

/-! ### 2. Bounded-Domain Explicit Step and Midpoint Weight Repair -/

/-- Dimensionless scheme ratio $r = \frac{D \tau c_\alpha}{h^\alpha}$. -/
def rieszSchemeRatio (D τ α h : ℝ) : ℝ := D * τ * rieszRLCoeff α / h ^ α

lemma rieszSchemeRatio_def (D τ α h : ℝ) :
    rieszSchemeRatio D τ α h = D * τ * rieszRLCoeff α / h ^ α := by rfl

/-- For $\alpha \in (1, 2)$ and $D, \tau, h > 0$, `rieszSchemeRatio D τ α h < 0`. -/
theorem rieszSchemeRatio_neg_of_mem_Ioo {D τ α h : ℝ} (hα : α ∈ Ioo 1 2) (hD : 0 < D)
    (hτ : 0 < τ) (hh : 0 < h) : rieszSchemeRatio D τ α h < 0 :=
  div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos hD hτ) (rieszRLCoeff_neg_of_mem_Ioo hα))
    (Real.rpow_pos_of_pos hh α)

/-- Interior bounded-domain forward-Euler WSGD update step on `Fin (M + 1)`. -/
def boundedSchemeStep (r α : ℝ) (M : ℕ) (U : Fin (M + 1) → ℝ) (i : Fin (M + 1)) : ℝ :=
  if hi : 1 ≤ (i : ℕ) ∧ (i : ℕ) + 1 ≤ M then
    U i -
      r * (∑ j ∈ (Finset.range ((i : ℕ) + 2)).attach,
        shiftedGrunwaldWeight α j.1 *
          U ⟨(i : ℕ) + 1 - j.1, by have := Finset.mem_range.mp j.2; omega⟩) -
      r * (∑ j ∈ (Finset.range (M - (i : ℕ) + 2)).attach,
        shiftedGrunwaldWeight α j.1 *
          U ⟨(i : ℕ) + j.1 - 1, by have := Finset.mem_range.mp j.2; omega⟩)
  else U i

lemma boundedSchemeStep_def (r α : ℝ) (M : ℕ) (U : Fin (M + 1) → ℝ) (i : Fin (M + 1)) :
    boundedSchemeStep r α M U i =
      if hi : 1 ≤ (i : ℕ) ∧ (i : ℕ) + 1 ≤ M then
        U i -
          r * (∑ j ∈ (Finset.range ((i : ℕ) + 2)).attach,
            shiftedGrunwaldWeight α j.1 *
              U ⟨(i : ℕ) + 1 - j.1, by have := Finset.mem_range.mp j.2; omega⟩) -
          r * (∑ j ∈ (Finset.range (M - (i : ℕ) + 2)).attach,
            shiftedGrunwaldWeight α j.1 *
              U ⟨(i : ℕ) + j.1 - 1, by have := Finset.mem_range.mp j.2; omega⟩)
      else U i := by rfl

/-- Reindexed interior bounded-domain scheme update ($k = i - j + 1$, $l = i + j - 1$). -/
theorem boundedSchemeStep_eq_reindexed (r α : ℝ) {M : ℕ} (U : Fin (M + 1) → ℝ) {i : Fin (M + 1)}
    (hi₁ : 1 ≤ (i : ℕ)) (hi₂ : (i : ℕ) + 1 ≤ M) :
    boundedSchemeStep r α M U i =
      U i -
        r * (∑ k ∈ Finset.univ.filter (fun k : Fin (M + 1) ↦ (k : ℕ) ≤ (i : ℕ) + 1),
          shiftedGrunwaldWeight α ((i : ℕ) + 1 - (k : ℕ)) * U k) -
        r * (∑ l ∈ Finset.univ.filter (fun l : Fin (M + 1) ↦ (i : ℕ) - 1 ≤ (l : ℕ)),
          shiftedGrunwaldWeight α ((l : ℕ) + 1 - (i : ℕ)) * U l) := by
  rw [boundedSchemeStep_def]
  split_ifs with h
  swap
  · exact (h ⟨hi₁, hi₂⟩).elim
  have hsum1 : (∑ j ∈ (Finset.range ((i : ℕ) + 2)).attach,
        shiftedGrunwaldWeight α j.1 *
          U ⟨(i : ℕ) + 1 - j.1, by have := Finset.mem_range.mp j.2; omega⟩) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (M + 1) ↦ (k : ℕ) ≤ (i : ℕ) + 1),
        shiftedGrunwaldWeight α ((i : ℕ) + 1 - (k : ℕ)) * U k := by
    refine Finset.sum_bij
      (fun (j : {x // x ∈ Finset.range ((i : ℕ) + 2)}) _ ↦
        (⟨(i : ℕ) + 1 - j.1, by have := Finset.mem_range.mp j.2; omega⟩ : Fin (M + 1)))
      (fun _ _ ↦ by simp) (fun j₁ _ j₂ _ h ↦ ?_) (fun k hk ↦ ?_) (fun j _ ↦ ?_)
    · apply Subtype.ext; have h1 := congr_arg Fin.val h
      have := Finset.mem_range.mp j₁.2; have := Finset.mem_range.mp j₂.2; dsimp at h1; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact ⟨⟨(i : ℕ) + 1 - (k : ℕ), Finset.mem_range.mpr (by omega)⟩, Finset.mem_attach _ _,
        Fin.ext (by dsimp; omega)⟩
    · have := Finset.mem_range.mp j.2; dsimp
      rw [show (i : ℕ) + 1 - ((i : ℕ) + 1 - j.1) = j.1 by omega]
  have hsum2 : (∑ j ∈ (Finset.range (M - (i : ℕ) + 2)).attach,
        shiftedGrunwaldWeight α j.1 *
          U ⟨(i : ℕ) + j.1 - 1, by have := Finset.mem_range.mp j.2; omega⟩) =
      ∑ l ∈ Finset.univ.filter (fun l : Fin (M + 1) ↦ (i : ℕ) - 1 ≤ (l : ℕ)),
        shiftedGrunwaldWeight α ((l : ℕ) + 1 - (i : ℕ)) * U l := by
    refine Finset.sum_bij
      (fun (j : {x // x ∈ Finset.range (M - (i : ℕ) + 2)}) _ ↦
        (⟨(i : ℕ) + j.1 - 1, by have := Finset.mem_range.mp j.2; omega⟩ : Fin (M + 1)))
      (fun _ _ ↦ by simp; omega) (fun j₁ _ j₂ _ h ↦ ?_) (fun l hl ↦ ?_) (fun j _ ↦ ?_)
    · apply Subtype.ext; have h1 := congr_arg Fin.val h
      have := Finset.mem_range.mp j₁.2; have := Finset.mem_range.mp j₂.2; dsimp at h1; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      exact ⟨⟨(l : ℕ) + 1 - (i : ℕ), Finset.mem_range.mpr (by omega)⟩, Finset.mem_attach _ _,
        Fin.ext (by dsimp; omega)⟩
    · have := Finset.mem_range.mp j.2; dsimp
      rw [show (i : ℕ) + j.1 - 1 + 1 - (i : ℕ) = j.1 by omega]
  rw [hsum1, hsum2]

/-- Repaired symmetric midpoint weight vector $\overrightarrow{w} \in \mathbb{R}^{2 M_2 + 1}$ with
middle entry $1 - 2 r w_1^{(\alpha)}$. -/
def midpointWeightVec (r α : ℝ) (M₂ : ℕ) (k : Fin (2 * M₂ + 1)) : ℝ :=
  if (k : ℕ) = M₂ then 1 - 2 * r * shiftedGrunwaldWeight α 1
  else if (k : ℕ) + 1 = M₂ ∨ (k : ℕ) = M₂ + 1 then
    -r * shiftedGrunwaldWeight α 0 - r * shiftedGrunwaldWeight α 2
  else -r * shiftedGrunwaldWeight α ((if (k : ℕ) < M₂ then M₂ - (k : ℕ) else (k : ℕ) - M₂) + 1)

lemma midpointWeightVec_def (r α : ℝ) (M₂ : ℕ) (k : Fin (2 * M₂ + 1)) :
    midpointWeightVec r α M₂ k =
      if (k : ℕ) = M₂ then 1 - 2 * r * shiftedGrunwaldWeight α 1
      else if (k : ℕ) + 1 = M₂ ∨ (k : ℕ) = M₂ + 1 then
        -r * shiftedGrunwaldWeight α 0 - r * shiftedGrunwaldWeight α 2
      else -r * shiftedGrunwaldWeight α
        ((if (k : ℕ) < M₂ then M₂ - (k : ℕ) else (k : ℕ) - M₂) + 1) := by rfl

/-- Reflection symmetry of `midpointWeightVec` around the middle index $M_2$. -/
theorem midpointWeightVec_rev (r α : ℝ) (M₂ : ℕ) (k : Fin (2 * M₂ + 1)) :
    midpointWeightVec r α M₂ (Fin.rev k) = midpointWeightVec r α M₂ k := by
  have hk := k.isLt
  simp only [midpointWeightVec_def, show ((Fin.rev k : Fin (2 * M₂ + 1)) : ℕ) = 2 * M₂ - (k : ℕ) by
    rw [Fin.val_rev]; omega]
  split_ifs <;> first | rfl | omega | (congr 2; omega)

/-- **Midpoint inner-product representation** (with repaired middle weight
$1 - 2 r w_1^{(\alpha)}$): for $M_2 \ge 1$ and $U \in \mathbb{R}^{2 M_2 + 1}$,
`boundedSchemeStep r α (2 * M₂) U ⟨M₂, _⟩ = dotProduct (midpointWeightVec r α M₂) U`. -/
theorem boundedSchemeStep_midpoint_eq_dotProduct (r α : ℝ) {M₂ : ℕ} (hM₂ : 1 ≤ M₂)
    (U : Fin (2 * M₂ + 1) → ℝ) :
    boundedSchemeStep r α (2 * M₂) U ⟨M₂, by omega⟩ =
      dotProduct (midpointWeightVec r α M₂) U := by
  let m : Fin (2 * M₂ + 1) := ⟨M₂, by omega⟩
  rw [boundedSchemeStep_eq_reindexed r α U (by dsimp [m]; omega) (by dsimp [m]; omega),
    dotProduct, show U m = ∑ k : Fin (2 * M₂ + 1), (if k = m then (1 : ℝ) else 0) * U k by
      simp [Finset.sum_ite_eq'],
    Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk := k.isLt
  have hkm : (k = m) ↔ ((k : ℕ) = M₂) := ⟨fun h ↦ by subst h; rfl, fun h ↦ Fin.ext h⟩
  simp only [hkm, midpointWeightVec_def]
  by_cases h0 : (k : ℕ) = M₂
  · simp [h0]; ring
  · by_cases h1 : (k : ℕ) + 1 = M₂
    · simp only [h0, h1, ↓reduceIte, true_or, show (k : ℕ) ≤ M₂ + 1 by omega,
        show M₂ - 1 ≤ (k : ℕ) by omega, show M₂ + 1 - (k : ℕ) = 2 by omega, Nat.sub_self]
      ring
    · by_cases h2 : (k : ℕ) = M₂ + 1
      · simp only [h2, show M₂ + 1 ≠ M₂ by omega, ↓reduceIte, or_true, Nat.le_refl,
          show M₂ - 1 ≤ M₂ + 1 by omega, Nat.sub_self, show M₂ + 1 + 1 - M₂ = 2 by omega]
        ring
      · rcases lt_or_gt_of_ne h0 with hlt | hgt
        · simp only [h0, h1, h2, hlt, ↓reduceIte, or_self, show (k : ℕ) ≤ M₂ + 1 by omega,
            show ¬ (M₂ - 1 ≤ (k : ℕ)) by omega,
            show M₂ + 1 - (k : ℕ) = M₂ - (k : ℕ) + 1 by omega]
          ring
        · simp only [h0, h1, h2, ↓reduceIte, or_self, show ¬ ((k : ℕ) < M₂) by omega,
            show ¬ ((k : ℕ) ≤ M₂ + 1) by omega, show M₂ - 1 ≤ (k : ℕ) by omega,
            show (k : ℕ) + 1 - M₂ = (k : ℕ) - M₂ + 1 by omega]
          ring

/-- **Counterexample to the printed middle weight $1 - 2 r w_0^{(\alpha)}$**: for
$\alpha \in (1, 2)$ and $r \ne 0$, at $M_2 = 1$ and $U = e_1 \in \mathbb{R}^3$,
`boundedSchemeStep r α 2 U 1` strictly disagrees with the dot product using
$1 - 2 r w_0^{(\alpha)}$ at the middle coordinate. -/
theorem boundedSchemeStep_midpoint_ne_printed_w0 {α r : ℝ} (hα : α ∈ Ioo 1 2) (hr : r ≠ 0) :
    let U : Fin 3 → ℝ := Pi.single ⟨1, by omega⟩ 1
    let w_printed : Fin 3 → ℝ := Function.update (midpointWeightVec r α 1) ⟨1, by omega⟩
      (1 - 2 * r * shiftedGrunwaldWeight α 0)
    boundedSchemeStep r α 2 U ⟨1, by omega⟩ ≠ dotProduct w_printed U := by
  intro U w_printed h_eq
  rw [boundedSchemeStep_midpoint_eq_dotProduct r α (M₂ := 1) le_rfl U] at h_eq
  let idx : Fin 3 := ⟨1, by omega⟩
  have hd : ∀ v : Fin 3 → ℝ, dotProduct v U = v idx := fun v ↦ by
    rw [dotProduct, Finset.sum_eq_single idx]
    · simp [U, idx]
    · intro k _ hk; simp only [U]; rw [Pi.single_eq_of_ne hk, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hd, hd] at h_eq
  simp only [w_printed, Function.update_self, midpointWeightVec_def, idx, ↓reduceIte] at h_eq
  have hw_eq : shiftedGrunwaldWeight α 1 = shiftedGrunwaldWeight α 0 := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hr)
    linarith
  rw [shiftedGrunwaldWeight_one, shiftedGrunwaldWeight_zero] at hw_eq
  nlinarith [hα.1, hα.2]

/-! ### 3. Periodic Shift Permutation Matrices, Row-Circulant Form, and Mass Dissipation -/

/-- Periodic shift permutation matrix $P_{i, M} \in \mathbb{R}^{(M + 1) \times (M + 1)}$ defined by
the 3-branch row formula ($k = r + 1 \in \{1, \dots, M + 1\}$). -/
def periodicShiftMatrix (M M₂ : ℕ) (i : Fin (M + 1)) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.of fun r c ↦
    let k : ℕ := (r : ℕ) + 1
    if (i : ℕ) < M₂ then
      if k ≤ M₂ - (i : ℕ) then if (c : ℕ) = M - (M₂ - (i : ℕ)) + k then 1 else 0
      else if (c : ℕ) = k - (M₂ - (i : ℕ) + 1) then 1 else 0
    else if (i : ℕ) = M₂ then if r = c then 1 else 0
    else
      if k ≤ M - (i : ℕ) + M₂ + 1 then if (c : ℕ) = ((i : ℕ) - M₂) + k - 1 then 1 else 0
      else if (c : ℕ) = k - (M - (i : ℕ) + M₂ + 2) then 1 else 0

lemma periodicShiftMatrix_def (M M₂ : ℕ) (i r c : Fin (M + 1)) :
    periodicShiftMatrix M M₂ i r c =
      let k : ℕ := (r : ℕ) + 1
      if (i : ℕ) < M₂ then
        if k ≤ M₂ - (i : ℕ) then if (c : ℕ) = M - (M₂ - (i : ℕ)) + k then 1 else 0
        else if (c : ℕ) = k - (M₂ - (i : ℕ) + 1) then 1 else 0
      else if (i : ℕ) = M₂ then if r = c then 1 else 0
      else
        if k ≤ M - (i : ℕ) + M₂ + 1 then if (c : ℕ) = ((i : ℕ) - M₂) + k - 1 then 1 else 0
        else if (c : ℕ) = k - (M - (i : ℕ) + M₂ + 2) then 1 else 0 := by rfl

/-- At the middle index $i = M_2$, $P_{M_2, M} = I_{M + 1}$. -/
@[simp] theorem periodicShiftMatrix_midpoint (M M₂ : ℕ) (h : M₂ < M + 1) :
    periodicShiftMatrix M M₂ ⟨M₂, h⟩ = 1 := by
  ext r c; simp [periodicShiftMatrix_def, Matrix.one_apply]

/-- For $M = 2 M_2$, `periodicShiftMatrix (2 * M₂) M₂ i` equals the permutation matrix
`(Equiv.addRight (i - ⟨M₂, _⟩)).permMatrix ℝ` of the cyclic shift on `Fin (2 * M₂ + 1)`. -/
theorem periodicShiftMatrix_eq_permMatrix (M₂ : ℕ) (i : Fin (2 * M₂ + 1)) :
    periodicShiftMatrix (2 * M₂) M₂ i =
      (Equiv.addRight (i - ⟨M₂, by omega⟩)).permMatrix ℝ := by
  let m : Fin (2 * M₂ + 1) := ⟨M₂, by omega⟩
  ext r c; have hr := r.isLt; have hc := c.isLt; have hi := i.isLt
  have hperm : ((Equiv.addRight (i - m)).permMatrix ℝ) r c =
      if r + (i - m) = c then (1 : ℝ) else 0 := by
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  have him_val : ((i - m : Fin (2 * M₂ + 1)) : ℕ) =
      if M₂ ≤ (i : ℕ) then (i : ℕ) - M₂ else 2 * M₂ + 1 + (i : ℕ) - M₂ := by
    rw [Fin.sub_def]; dsimp [m]; split_ifs with hle
    · rw [show 2 * M₂ + 1 - M₂ + (i : ℕ) = ((i : ℕ) - M₂) + (2 * M₂ + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [show 2 * M₂ + 1 - M₂ + (i : ℕ) = 2 * M₂ + 1 + (i : ℕ) - M₂ by omega,
        Nat.mod_eq_of_lt (by omega)]
  have hadd_val : ∀ a b : Fin (2 * M₂ + 1), ((a + b : Fin (2 * M₂ + 1)) : ℕ) =
      if (a : ℕ) + (b : ℕ) < 2 * M₂ + 1 then (a : ℕ) + (b : ℕ)
      else (a : ℕ) + (b : ℕ) - (2 * M₂ + 1) := fun a b ↦ by
    have ha := a.isLt; have hb := b.isLt; rw [Fin.val_add]; split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hperm, periodicShiftMatrix_def]; dsimp only
  split_ifs <;> try rfl
  all_goals exfalso; rw [Fin.ext_iff, hadd_val r (i - m), him_val] at *; split_ifs at * <;> omega

/-- Each periodic shift matrix $P_{i, 2 M_2}$ is orthogonal. -/
theorem periodicShiftMatrix_mul_transpose (M₂ : ℕ) (i : Fin (2 * M₂ + 1)) :
    periodicShiftMatrix (2 * M₂) M₂ i * (periodicShiftMatrix (2 * M₂) M₂ i)ᵀ = 1 ∧
      (periodicShiftMatrix (2 * M₂) M₂ i)ᵀ * periodicShiftMatrix (2 * M₂) M₂ i = 1 := by
  rw [periodicShiftMatrix_eq_permMatrix, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul,
    ← Matrix.permMatrix_mul, inv_mul_cancel, mul_inv_cancel, Matrix.permMatrix_one]
  exact ⟨rfl, rfl⟩

/-- Periodic macroscopic scheme update
$U_i^n = \langle \overrightarrow{w}, P_{i, M} U^{n-1} \rangle$. -/
def periodicSchemeStep (r α : ℝ) (M₂ : ℕ) (U : Fin (2 * M₂ + 1) → ℝ) (i : Fin (2 * M₂ + 1)) : ℝ :=
  dotProduct (midpointWeightVec r α M₂) (periodicShiftMatrix (2 * M₂) M₂ i *ᵥ U)

lemma periodicSchemeStep_def (r α : ℝ) (M₂ : ℕ) (U : Fin (2 * M₂ + 1) → ℝ)
    (i : Fin (2 * M₂ + 1)) :
    periodicSchemeStep r α M₂ U i =
      dotProduct (midpointWeightVec r α M₂) (periodicShiftMatrix (2 * M₂) M₂ i *ᵥ U) := by rfl

/-- At the middle grid point $i = M_2$ ($M_2 \ge 1$), `periodicSchemeStep` coincides with
`boundedSchemeStep`. -/
theorem periodicSchemeStep_midpoint_eq_boundedSchemeStep (r α : ℝ) {M₂ : ℕ} (hM₂ : 1 ≤ M₂)
    (U : Fin (2 * M₂ + 1) → ℝ) :
    periodicSchemeStep r α M₂ U ⟨M₂, by omega⟩ =
      boundedSchemeStep r α (2 * M₂) U ⟨M₂, by omega⟩ := by
  rw [periodicSchemeStep_def, periodicShiftMatrix_midpoint, Matrix.one_mulVec,
    boundedSchemeStep_midpoint_eq_dotProduct r α hM₂ U]

/-- **Row-circulant equivalence**: `periodicSchemeStep r α M₂ U` equals
`Matrix.rowCirculant (fun d ↦ midpointWeightVec r α M₂ (d + ⟨M₂, _⟩)) *ᵥ U`. -/
theorem periodicSchemeStep_eq_rowCirculant_mulVec (r α : ℝ) (M₂ : ℕ) (U : Fin (2 * M₂ + 1) → ℝ) :
    periodicSchemeStep r α M₂ U =
      Matrix.rowCirculant (fun d : Fin (2 * M₂ + 1) ↦
        midpointWeightVec r α M₂ (d + ⟨M₂, by omega⟩)) *ᵥ U := by
  let m : Fin (2 * M₂ + 1) := ⟨M₂, by omega⟩
  ext i; rw [periodicSchemeStep_def, periodicShiftMatrix_eq_permMatrix, Matrix.permMatrix_mulVec,
    dotProduct, Matrix.mulVec, dotProduct]
  refine Fintype.sum_equiv (Equiv.addRight (i - m)) _ _ fun k ↦ ?_
  simp only [Function.comp_apply, Equiv.coe_addRight, Matrix.rowCirculant_apply]; congr 2; abel

/-- **Discrete mass evolution identity**: summing `periodicSchemeStep r α M₂ U i` over all grid
nodes multiplies total discrete mass $\sum_i U_i$ by $\sum_k \overrightarrow{w}_k$. -/
theorem sum_periodicSchemeStep (r α : ℝ) (M₂ : ℕ) (U : Fin (2 * M₂ + 1) → ℝ) :
    (∑ i : Fin (2 * M₂ + 1), periodicSchemeStep r α M₂ U i) =
      (∑ k : Fin (2 * M₂ + 1), midpointWeightVec r α M₂ k) * ∑ i : Fin (2 * M₂ + 1), U i := by
  let m : Fin (2 * M₂ + 1) := ⟨M₂, by omega⟩
  have hexp : ∀ i : Fin (2 * M₂ + 1), periodicSchemeStep r α M₂ U i =
      ∑ k : Fin (2 * M₂ + 1), midpointWeightVec r α M₂ k * U (i + (k - m)) := fun i ↦ by
    rw [periodicSchemeStep_def, periodicShiftMatrix_eq_permMatrix, Matrix.permMatrix_mulVec,
      dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [Function.comp_apply, Equiv.coe_addRight]; congr 2; abel
  simp_rw [hexp]; rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum]; congr 1; exact Equiv.sum_comp (Equiv.addRight (k - m)) U

/-- Exact partial-sum formula: for $M_2 \ge 1$,
$\sum_k \overrightarrow{w}_k = 1 - 2 r \sum_{j=0}^{M_2 + 1} w_j^{(\alpha)}$. -/
theorem sum_midpointWeightVec (r α : ℝ) {M₂ : ℕ} (hM₂ : 1 ≤ M₂) :
    (∑ k : Fin (2 * M₂ + 1), midpointWeightVec r α M₂ k) =
      1 - 2 * r * ∑ j ∈ Finset.range (M₂ + 2), shiftedGrunwaldWeight α j := by
  have h := boundedSchemeStep_midpoint_eq_dotProduct r α hM₂ (fun _ : Fin (2 * M₂ + 1) ↦ (1 : ℝ))
  simp only [dotProduct, mul_one] at h
  have hcond : 1 ≤ ((⟨M₂, by omega⟩ : Fin (2 * M₂ + 1)) : ℕ) ∧
      ((⟨M₂, by omega⟩ : Fin (2 * M₂ + 1)) : ℕ) + 1 ≤ 2 * M₂ := ⟨hM₂, by dsimp; omega⟩
  rw [← h, boundedSchemeStep_def]
  split_ifs with hc
  swap
  · exact (hc hcond).elim
  simp only [mul_one, Finset.sum_attach, show 2 * M₂ - M₂ + 2 = M₂ + 2 by omega]; ring

/-- **Strict per-step discrete mass dissipation for every finite grid $M_2 \ge 1$**: for
$\alpha \in (1, 2)$, $D, \tau, h > 0$, and $r = \frac{D \tau c_\alpha}{h^\alpha}$,
$\sum_k \overrightarrow{w}_k < 1$. -/
theorem sum_midpointWeightVec_lt_one {D τ α h : ℝ} (hα : α ∈ Ioo 1 2) (hD : 0 < D) (hτ : 0 < τ)
    (hh : 0 < h) {M₂ : ℕ} (hM₂ : 1 ≤ M₂) :
    (∑ k : Fin (2 * M₂ + 1), midpointWeightVec (rieszSchemeRatio D τ α h) α M₂ k) < 1 := by
  have hr := rieszSchemeRatio_neg_of_mem_Ioo hα hD hτ hh
  rw [sum_midpointWeightVec _ α hM₂]
  have hhas := (hasSum_nat_add_iff' (M₂ + 2)).mpr (hasSum_shiftedGrunwaldWeight_zero hα)
  have htail : 0 < ∑' m : ℕ, shiftedGrunwaldWeight α (m + (M₂ + 2)) :=
    hhas.summable.tsum_pos (fun m ↦ (shiftedGrunwaldWeight_pos_of_three_le hα (by omega)).le) 0
      (shiftedGrunwaldWeight_pos_of_three_le hα (by omega))
  have hsum_neg : ∑ j ∈ Finset.range (M₂ + 2), shiftedGrunwaldWeight α j < 0 := by
    linarith [hhas.tsum_eq]
  nlinarith

/-- **Asymptotic mass conservation in the large-domain limit $M_2 \to \infty$**: for
$\alpha \in (1, 2)$ and any $r \in \mathbb{R}$,
$\lim_{M_2 \to \infty} \sum_k \overrightarrow{w}_k = 1$. -/
theorem tendsto_sum_midpointWeightVec_one (r : ℝ) {α : ℝ} (hα : α ∈ Ioo 1 2) :
    Tendsto (fun M₂ : ℕ ↦ ∑ k : Fin (2 * M₂ + 1), midpointWeightVec r α M₂ k) atTop (𝓝 1) := by
  have h0 := (hasSum_shiftedGrunwaldWeight_zero hα).tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)
  have hp : Tendsto (fun M₂ : ℕ ↦
      1 - 2 * r * ∑ j ∈ Finset.range (M₂ + 2), shiftedGrunwaldWeight α j) atTop (𝓝 1) := by
    simpa [Function.comp_def] using tendsto_const_nhds.sub (h0.const_mul (2 * r))
  refine hp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M₂ hM₂ using (sum_midpointWeightVec r α hM₂).symm

end Papers.arxiv_2503_13096
