module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan R. Pearse, Howard Bondell,
   "Power-divergence copulas: A new class of Archimedean copulas, with an insurance
   application", arXiv:2510.06177 (v1), https://arxiv.org/abs/2510.06177. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06177.Generator
public import PaperLib.Statistics.Dependence.Copula.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Zero Sets, Negative Parameter Ordering, and Fréchet–Hoeffding Limits of PD Copulas

This module formalizes the structural and asymptotic properties of bivariate power-divergence (PD)
copulas $C_\lambda$ across the parameter line $\lambda \in \mathbb{R}$:

1. **Zero sets and zero curves**: for $\lambda \le -1$, the zero set $\mathcal{Z}(C_\lambda)$
   consists solely of the two coordinate axes $\{(u_1, 0), (0, u_2) : u_1, u_2 \in [0, 1]\}$
   (of planar Lebesgue measure zero), whereas for $\lambda > -1$ it has strictly positive planar
   Lebesgue measure and converges in symmetric-difference measure as $\lambda \to \infty$ to the
   Fréchet–Hoeffding lower-bound triangle $\{(u_1, u_2) \in [0, 1]^2 : u_1 + u_2 \le 1\}$.
2. **Negative ordering**: for $\lambda_1 < \lambda_2$, the derivative ratio
   $\phi_{\lambda_2}' / \phi_{\lambda_1}'$ is nondecreasing on $(0, 1)$, implying subadditivity
   of $\phi_{\lambda_2} \circ \phi_{\lambda_1}^{[-1]}$ on $[0, \infty)$ and the concordance
   antitonicity $C_{\lambda_2} \le C_{\lambda_1}$.
3. **Limiting Fréchet–Hoeffding cases**: pointwise convergence
   $\lim_{\lambda \to \infty} C_\lambda(u_1, u_2) = W(u_1, u_2) = \max(u_1 + u_2 - 1, 0)$ and
   $\lim_{\lambda \to -\infty} C_\lambda(u_1, u_2) = M(u_1, u_2) = \min(u_1, u_2)$ on $[0, 1]^2$.

## Main declarations

* `Papers.«arxiv-2510.06177».copulaZeroSetUnit`, `Papers.«arxiv-2510.06177».copulaZeroSet`,
  `Papers.«arxiv-2510.06177».unitAxesUnit`, `Papers.«arxiv-2510.06177».unitAxesReal`,
  `Papers.«arxiv-2510.06177».pdZeroCurve`, `Papers.«arxiv-2510.06177».fhlbTriangle`:
  copula zero sets on `unitInterval × unitInterval` and `ℝ × ℝ`, coordinate axes, PD zero curve,
  and the Fréchet–Hoeffding lower-bound triangle.
* `Papers.«arxiv-2510.06177».pdZeroSetUnit_of_le`,
  `Papers.«arxiv-2510.06177».copulaZeroSet_pdCopula_of_le`,
  `Papers.«arxiv-2510.06177».volume_copulaZeroSet_pdCopula_of_le`,
  `Papers.«arxiv-2510.06177».mem_copulaZeroSet_pdCopula_of_lt_iff`,
  `Papers.«arxiv-2510.06177».volume_copulaZeroSet_pdCopula_pos`,
  `Papers.«arxiv-2510.06177».eventually_mem_copulaZeroSet_of_add_lt_one`,
  `Papers.«arxiv-2510.06177».eventually_notMem_copulaZeroSet_of_one_lt_add`,
  `Papers.«arxiv-2510.06177».tendsto_zeroCurve_boundary_atTop`,
  `Papers.«arxiv-2510.06177».tendsto_volume_symmDiff_copulaZeroSet_atTop`,
  `Papers.«arxiv-2510.06177».thm_zero_set`:
  complete characterization and $\lambda \to \infty$ convergence of PD copula zero sets.
* `Papers.«arxiv-2510.06177».monotoneOn_pdGenDeriv_div`,
  `Papers.«arxiv-2510.06177».thm_ordering`,
  `Papers.«arxiv-2510.06177».pdCopula_antitone`:
  monotonicity of $\phi_{\lambda_2}' / \phi_{\lambda_1}'$ on $(0, 1)$ and negative concordance
  ordering (`Antitone pdCopula`) of `pdCopula`.
* `Papers.«arxiv-2510.06177».tendsto_pdCopula_atTop`,
  `Papers.«arxiv-2510.06177».tendsto_pdCopula_atBot`,
  `Papers.«arxiv-2510.06177».prop_FHLB_and_FHUB`:
  pointwise convergence of `pdCopula` to `Copula.frechetLower` as $\lambda \to \infty$ and to
  `Copula.frechetUpper` as $\lambda \to -\infty$.

## Source correspondence

* Section 3.3 (`\label{sec:zero_sets}`, `\label{thm:zero_set}`) in
  `PearseBondell_ArchCopula_Arxiv.tex`: zero sets, zero curve,
  positivity of planar measure for $\lambda > -1$, and $\lambda \to \infty$ convergence to the
  lower-bound triangle.
* Section 3.5 (`\label{sec:ordering}`, `\label{thm:ordering}`): monotonicity of
  $\phi_{\lambda_2}' / \phi_{\lambda_1}'$ and negative ordering of PD copulas.
* Section 3.6 (`\label{sec:limiting_cases}`, `\label{prop:FHLB_and_FHUB}`): Fréchet–Hoeffding
  lower and upper bound limits.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Topology

namespace Papers.arxiv_2510_06177

/-! ### 1. Zero Set and Zero Curve (Section 3.3) -/

/-- The zero set of a bivariate copula `C` on `[0, 1]²` (`unitInterval × unitInterval`). -/
def copulaZeroSetUnit (C : Copula) : Set (unitInterval × unitInterval) :=
  {p | C p.1 p.2 = 0}

/-- Definitional unfolding of `copulaZeroSetUnit`. -/
theorem copulaZeroSetUnit_def (C : Copula) :
    copulaZeroSetUnit C = {p | C p.1 p.2 = 0} := (rfl)

/-- The zero set of a bivariate copula `C` embedded in `ℝ × ℝ`. -/
def copulaZeroSet (C : Copula) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 1 ∧ C.cdf p.1 p.2 = 0}

/-- Definitional unfolding of `copulaZeroSet`. -/
theorem copulaZeroSet_def (C : Copula) :
    copulaZeroSet C = {p | p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 1 ∧ C.cdf p.1 p.2 = 0} := (rfl)

/-- The lower and left boundary axes `{(u₁, 0), (0, u₂) : u₁, u₂ ∈ [0, 1]}` in
`unitInterval × unitInterval`. -/
def unitAxesUnit : Set (unitInterval × unitInterval) :=
  {p | (p.1 : ℝ) = 0 ∨ (p.2 : ℝ) = 0}

/-- Definitional unfolding of `unitAxesUnit`. -/
theorem unitAxesUnit_def :
    unitAxesUnit = {p : unitInterval × unitInterval | (p.1 : ℝ) = 0 ∨ (p.2 : ℝ) = 0} := (rfl)

/-- The lower and left boundary axes `{(u₁, 0), (0, u₂) : u₁, u₂ ∈ [0, 1]}` in `ℝ × ℝ`. -/
def unitAxesReal : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 1 ∧ (p.1 = 0 ∨ p.2 = 0)}

/-- Definitional unfolding of `unitAxesReal`. -/
theorem unitAxesReal_def :
    unitAxesReal =
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 1 ∧ (p.1 = 0 ∨ p.2 = 0)} := (rfl)

/-- The zero curve of the power-divergence copula `pdCopula lam` in `[0, 1]²`:
the locus $\phi_\lambda(u_1) + \phi_\lambda(u_2) = \phi_\lambda(0)$, which equals the coordinate
axes when $\lambda \le -1$ and $\phi_\lambda(u_1) + \phi_\lambda(u_2) = 1 / (\lambda + 1)$ when
$\lambda > -1$. -/
def pdZeroCurve (lam : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 1 ∧
    if -1 < lam then pdGen lam p.1 + pdGen lam p.2 = 1 / (lam + 1)
    else p.1 = 0 ∨ p.2 = 0}

/-- Definitional unfolding of `pdZeroCurve`. -/
theorem pdZeroCurve_def (lam : ℝ) :
    pdZeroCurve lam =
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 1 ∧
        if -1 < lam then pdGen lam p.1 + pdGen lam p.2 = 1 / (lam + 1)
        else p.1 = 0 ∨ p.2 = 0} := (rfl)

/-- The triangular zero set `{(u₁, u₂) ∈ [0, 1]² : u₁ + u₂ ≤ 1}` of the Fréchet–Hoeffding lower
bound copula. -/
def fhlbTriangle : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 1 ∧ p.1 + p.2 ≤ 1}

/-- Definitional unfolding of `fhlbTriangle`. -/
theorem fhlbTriangle_def :
    fhlbTriangle = {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 1 ∧ p.1 + p.2 ≤ 1} := (rfl)

private theorem pdGen_nonneg_of_gt_neg_one {lam x : ℝ} (hlam : -1 < lam) (hx : 0 ≤ x) :
    0 ≤ pdGen lam x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [pdGen_zero_eq hlam]
    exact one_div_nonneg.mpr (by linarith)
  · exact pdGen_nonneg lam hx_pos

private theorem mul_pdGen_sub_one_sub {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    (lam + 1) * pdGen lam x - (1 - x) = (x ^ (lam + 1) - x) / lam := by
  have h0 : lam ≠ 0 := hlam.ne'
  have h1 : lam ≠ -1 := by linarith
  have h1' : lam + 1 ≠ 0 := by linarith
  rw [pdGen_of_ne h0 h1]
  field_simp [h0, h1']
  ring

private theorem abs_mul_pdGen_sub_le {lam : ℝ} (hlam : 0 < lam) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(lam + 1) * pdGen lam x - (1 - x)| ≤ 1 / lam := by
  rw [mul_pdGen_sub_one_sub hlam, abs_div, abs_of_pos hlam]
  refine div_le_div_of_nonneg_right ?_ hlam.le
  have hrpow_nn : 0 ≤ x ^ (lam + 1) := Real.rpow_nonneg hx.1 _
  have hrpow_le : x ^ (lam + 1) ≤ 1 := by
    simpa using Real.rpow_le_rpow hx.1 hx.2 (by linarith : (0 : ℝ) ≤ lam + 1)
  exact abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩

private theorem mul_pdGen_le_one_sub {lam : ℝ} (hlam : 0 < lam) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (lam + 1) * pdGen lam x ≤ 1 - x := by
  have hsub := mul_pdGen_sub_one_sub hlam x
  have hrpow_le : x ^ (lam + 1) ≤ x := by
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · rw [Real.zero_rpow (by linarith : lam + 1 ≠ 0)]
    · simpa using Real.rpow_le_rpow_of_exponent_ge hx_pos hx.2 (by linarith : (1 : ℝ) ≤ lam + 1)
  have hdiv_nonpos : (x ^ (lam + 1) - x) / lam ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hrpow_le) hlam.le
  linarith

/-- For $\lambda \le -1$, the zero set of `pdCopula lam` on `unitInterval × unitInterval` equals
the union of the two coordinate axes `unitAxesUnit`. -/
theorem pdZeroSetUnit_of_le {lam : ℝ} (hlam : lam ≤ -1) :
    copulaZeroSetUnit (pdCopula lam) = unitAxesUnit := by
  ext ⟨u₁, u₂⟩
  rw [copulaZeroSetUnit_def, unitAxesUnit_def, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  refine ⟨fun hzero ↦ ?_, fun hax ↦ ?_⟩
  · by_contra hno
    push Not at hno
    have hu₁ : 0 < (u₁ : ℝ) := lt_of_le_of_ne u₁.2.1 (Ne.symm hno.1)
    have hu₂ : 0 < (u₂ : ℝ) := lt_of_le_of_ne u₂.2.1 (Ne.symm hno.2)
    rw [pdCopula_apply_of_pos lam hu₁ hu₂] at hzero
    have ht_nn : 0 ≤ pdGen lam u₁ + pdGen lam u₂ :=
      add_nonneg (pdGen_nonneg lam hu₁) (pdGen_nonneg lam hu₂)
    have ht_lt : ((pdGen lam u₁ + pdGen lam u₂ : ℝ) : EReal) < pdGenZero lam := by
      rw [pdGenZero_of_le hlam]
      exact EReal.coe_lt_top _
    have hpos := (pdPseudoInv_mem_Ioc ht_nn ht_lt).1
    linarith
  · rcases hax with hu₁ | hu₂
    · have hu₁' : u₁ = 0 := Subtype.ext hu₁
      subst hu₁'
      exact (pdCopula lam).zero_left u₂
    · have hu₂' : u₂ = 0 := Subtype.ext hu₂
      subst hu₂'
      exact (pdCopula lam).zero_right u₁

/-- For $\lambda \le -1$, the zero set of `pdCopula lam` in `ℝ × ℝ` equals `unitAxesReal`. -/
theorem copulaZeroSet_pdCopula_of_le {lam : ℝ} (hlam : lam ≤ -1) :
    copulaZeroSet (pdCopula lam) = unitAxesReal := by
  ext ⟨x, y⟩
  rw [copulaZeroSet_def, unitAxesReal_def, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hx, hy, hcdf⟩ ↦ ⟨hx, hy, ?_⟩, fun ⟨hx, hy, hax⟩ ↦ ⟨hx, hy, ?_⟩⟩
  · rw [(pdCopula lam).cdf_of_mem_Icc hx hy] at hcdf
    have hmem : (⟨⟨x, hx⟩, ⟨y, hy⟩⟩ : unitInterval × unitInterval) ∈
        copulaZeroSetUnit (pdCopula lam) := hcdf
    rwa [pdZeroSetUnit_of_le hlam, unitAxesUnit_def, Set.mem_ofPred_eq] at hmem
  · rw [(pdCopula lam).cdf_of_mem_Icc hx hy]
    have hmem : (⟨⟨x, hx⟩, ⟨y, hy⟩⟩ : unitInterval × unitInterval) ∈ unitAxesUnit := hax
    rwa [← pdZeroSetUnit_of_le hlam, copulaZeroSetUnit_def, Set.mem_ofPred_eq] at hmem

/-- For $\lambda \le -1$, the zero set of `pdCopula lam` has planar Lebesgue measure zero. -/
theorem volume_copulaZeroSet_pdCopula_of_le {lam : ℝ} (hlam : lam ≤ -1) :
    volume (copulaZeroSet (pdCopula lam)) = 0 := by
  rw [copulaZeroSet_pdCopula_of_le hlam]
  have hsub : unitAxesReal ⊆
      (Set.Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}) ∪ ({(0 : ℝ)} ×ˢ Set.Icc (0 : ℝ) 1) := by
    rintro ⟨x, y⟩ ⟨hx, hy, rfl | rfl⟩
    · exact Or.inr ⟨rfl, hy⟩
    · exact Or.inl ⟨hx, rfl⟩
  have h1 : volume (Set.Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have h2 : volume ({(0 : ℝ)} ×ˢ Set.Icc (0 : ℝ) 1) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hle : volume unitAxesReal ≤ 0 := by
    calc volume unitAxesReal
        ≤ volume ((Set.Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}) ∪ ({(0 : ℝ)} ×ˢ Set.Icc (0 : ℝ) 1)) :=
          measure_mono hsub
      _ ≤ volume (Set.Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}) + volume ({(0 : ℝ)} ×ˢ Set.Icc (0 : ℝ) 1) :=
          measure_union_le _ _
      _ = 0 := by rw [h1, h2, add_zero]
  exact le_antisymm hle bot_le

/-- Membership characterization of `copulaZeroSet (pdCopula lam)` for $\lambda > -1$:
$(u_1, u_2) \in [0, 1]^2$ lies in the zero set if and only if
$1 / (\lambda + 1) \le \phi_\lambda(u_1) + \phi_\lambda(u_2)$. -/
theorem mem_copulaZeroSet_pdCopula_of_lt_iff {lam : ℝ} (hlam : -1 < lam) {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Set.Icc (0 : ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0 : ℝ) 1) :
    (u₁, u₂) ∈ copulaZeroSet (pdCopula lam) ↔ 1 / (lam + 1) ≤ pdGen lam u₁ + pdGen lam u₂ := by
  rw [copulaZeroSet_def, Set.mem_ofPred_eq]
  simp only [hu₁, hu₂, true_and]
  rw [(pdCopula lam).cdf_of_mem_Icc hu₁ hu₂, pdCopula_apply_of_lt hlam]
  set t : ℝ := pdGen lam u₁ + pdGen lam u₂
  have ht_nn : 0 ≤ t :=
    add_nonneg (pdGen_nonneg_of_gt_neg_one hlam hu₁.1) (pdGen_nonneg_of_gt_neg_one hlam hu₂.1)
  refine ⟨fun hzero ↦ ?_, fun hge ↦ pdPseudoInv_eq_zero_of_ge hlam hge⟩
  by_contra hlt
  push Not at hlt
  have hlt_ereal : (t : EReal) < pdGenZero lam := by
    rw [pdGenZero_of_lt hlam, EReal.coe_lt_coe_iff]
    exact hlt
  have hpos := (pdPseudoInv_mem_Ioc ht_nn hlt_ereal).1
  linarith

/-- For $\lambda > -1$, the zero curve `pdZeroCurve lam` is contained in
`copulaZeroSet (pdCopula lam)`. -/
theorem pdZeroCurve_subset_copulaZeroSet (lam : ℝ) :
    pdZeroCurve lam ⊆ copulaZeroSet (pdCopula lam) := by
  rintro ⟨u₁, u₂⟩ ⟨hu₁, hu₂, hcond⟩
  dsimp only at hcond
  split_ifs at hcond with hlt
  · exact (mem_copulaZeroSet_pdCopula_of_lt_iff hlt hu₁ hu₂).mpr hcond.ge
  · push Not at hlt
    rw [copulaZeroSet_pdCopula_of_le hlt, unitAxesReal_def]
    exact ⟨hu₁, hu₂, hcond⟩

/-- For every $\lambda > -1$, the zero set of `pdCopula lam` has strictly positive planar Lebesgue
measure. -/
theorem volume_copulaZeroSet_pdCopula_pos {lam : ℝ} (hlam : -1 < lam) :
    0 < volume (copulaZeroSet (pdCopula lam)) := by
  have hlt_lim : 1 / (2 * (lam + 1)) < 1 / (lam + 1) := by
    rw [one_div_lt_one_div (by linarith) (by linarith)]
    linarith
  have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), 1 / (2 * (lam + 1)) < pdGen lam u :=
    (tendsto_pdGen_nhdsGT_zero_of_lt hlam).eventually (Ioi_mem_nhds hlt_lim)
  obtain ⟨δ', hδ'_pos, hδ'_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  set δ : ℝ := min δ' 1
  have hδ_pos : 0 < δ := lt_min hδ'_pos zero_lt_one
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hsub : Set.Ioo (0 : ℝ) δ ×ˢ Set.Ioo (0 : ℝ) δ ⊆ copulaZeroSet (pdCopula lam) := by
    rintro ⟨u₁, u₂⟩ ⟨hu₁, hu₂⟩
    have hu₁_Icc : u₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hu₁.1.le, hu₁.2.le.trans hδ_le1⟩
    have hu₂_Icc : u₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hu₂.1.le, hu₂.2.le.trans hδ_le1⟩
    rw [mem_copulaZeroSet_pdCopula_of_lt_iff hlam hu₁_Icc hu₂_Icc]
    have hg₁ : 1 / (2 * (lam + 1)) < pdGen lam u₁ :=
      hδ'_sub ⟨hu₁.1, hu₁.2.trans_le (min_le_left _ _)⟩
    have hg₂ : 1 / (2 * (lam + 1)) < pdGen lam u₂ :=
      hδ'_sub ⟨hu₂.1, hu₂.2.trans_le (min_le_left _ _)⟩
    have hsum : 1 / (2 * (lam + 1)) + 1 / (2 * (lam + 1)) = 1 / (lam + 1) := by
      field_simp
      ring
    linarith
  have hsq_pos : 0 < volume (Set.Ioo (0 : ℝ) δ ×ˢ Set.Ioo (0 : ℝ) δ) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, sub_zero]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ_pos).ne'
      (ENNReal.ofReal_pos.mpr hδ_pos).ne'
  exact hsq_pos.trans_le (measure_mono hsub)

/-- Any point $(u_1, u_2) \in [0, 1]^2$ with $u_1 + u_2 < 1$ eventually belongs to
`copulaZeroSet (pdCopula lam)` as $\lambda \to \infty$. -/
theorem eventually_mem_copulaZeroSet_of_add_lt_one {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Set.Icc (0 : ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0 : ℝ) 1) (hadd : u₁ + u₂ < 1) :
    ∀ᶠ lam : ℝ in atTop, (u₁, u₂) ∈ copulaZeroSet (pdCopula lam) := by
  set δ : ℝ := 1 - (u₁ + u₂)
  have hδ_pos : 0 < δ := sub_pos.mpr hadd
  refine eventually_atTop.mpr ⟨max 1 (2 / δ), fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := zero_lt_one.trans_le ((le_max_left 1 (2 / δ)).trans hlam)
  have hlam_gt : -1 < lam := by linarith
  rw [mem_copulaZeroSet_pdCopula_of_lt_iff hlam_gt hu₁ hu₂]
  have hb₁ := (abs_le.mp (abs_mul_pdGen_sub_le hlam_pos hu₁)).1
  have hb₂ := (abs_le.mp (abs_mul_pdGen_sub_le hlam_pos hu₂)).1
  have hdiv_le : 2 / lam ≤ δ := by
    have h2_le : 2 / δ ≤ lam := (le_max_right 1 (2 / δ)).trans hlam
    have hmul := (div_le_iff₀ hδ_pos).mp h2_le
    exact (div_le_iff₀ hlam_pos).mpr (by linarith)
  have hmul_ge : 1 ≤ (pdGen lam u₁ + pdGen lam u₂) * (lam + 1) := by
    calc (1 : ℝ) = 2 - (u₁ + u₂) - δ := by dsimp [δ]; ring
      _ ≤ 2 - (u₁ + u₂) - 2 / lam := by linarith
      _ = (1 - u₁ - 1 / lam) + (1 - u₂ - 1 / lam) := by ring
      _ ≤ (lam + 1) * pdGen lam u₁ + (lam + 1) * pdGen lam u₂ := by linarith
      _ = (pdGen lam u₁ + pdGen lam u₂) * (lam + 1) := by ring
  exact (div_le_iff₀ (by linarith : (0 : ℝ) < lam + 1)).mpr hmul_ge

/-- Any point $(u_1, u_2) \in [0, 1]^2$ with $u_1 + u_2 > 1$ eventually lies outside
`copulaZeroSet (pdCopula lam)` as $\lambda \to \infty$ (in fact, for all $\lambda > 0$). -/
theorem eventually_notMem_copulaZeroSet_of_one_lt_add {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Set.Icc (0 : ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0 : ℝ) 1) (hadd : 1 < u₁ + u₂) :
    ∀ᶠ lam : ℝ in atTop, (u₁, u₂) ∉ copulaZeroSet (pdCopula lam) := by
  refine eventually_atTop.mpr ⟨1, fun lam hlam hmem ↦ ?_⟩
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  have hlam_gt : -1 < lam := by linarith
  rw [mem_copulaZeroSet_pdCopula_of_lt_iff hlam_gt hu₁ hu₂] at hmem
  have hmul_ge : 1 ≤ (pdGen lam u₁ + pdGen lam u₂) * (lam + 1) :=
    (div_le_iff₀ (by linarith : (0 : ℝ) < lam + 1)).mp hmem
  have h1 := mul_pdGen_le_one_sub hlam_pos hu₁
  have h2 := mul_pdGen_le_one_sub hlam_pos hu₂
  linarith

/-- Pointwise limit of the zero-curve boundary expression as $\lambda \to \infty$ for
$u_1, u_2 \in [0, 1]$:
$\lim_{\lambda \to \infty} ((u_1^{\lambda + 1} - u_1 + u_2^{\lambda + 1} - u_2) / \lambda +
2 - u_1 - u_2) = 2 - u_1 - u_2$. -/
theorem tendsto_zeroCurve_boundary_atTop {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Set.Icc (0 : ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun lam : ℝ ↦ (u₁ ^ (lam + 1) - u₁ + u₂ ^ (lam + 1) - u₂) / lam + 2 - u₁ - u₂)
      atTop (𝓝 (2 - u₁ - u₂)) := by
  have hzero : Tendsto (fun lam : ℝ ↦ (u₁ ^ (lam + 1) - u₁ + u₂ ^ (lam + 1) - u₂) / lam)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun lam : ℝ ↦ (2 : ℝ) / lam) atTop (𝓝 0))
    refine eventually_atTop.mpr ⟨1, fun lam hlam ↦ ?_⟩
    dsimp only [Function.comp_apply]
    have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
    have h1 : |u₁ ^ (lam + 1) - u₁| ≤ 1 := by
      have hp1 : 0 ≤ u₁ ^ (lam + 1) := Real.rpow_nonneg hu₁.1 _
      have hp2 : u₁ ^ (lam + 1) ≤ 1 := by
        simpa using Real.rpow_le_rpow hu₁.1 hu₁.2 (by linarith : (0 : ℝ) ≤ lam + 1)
      exact abs_le.mpr ⟨by linarith [hu₁.2], by linarith [hu₁.1]⟩
    have h2 : |u₂ ^ (lam + 1) - u₂| ≤ 1 := by
      have hp1 : 0 ≤ u₂ ^ (lam + 1) := Real.rpow_nonneg hu₂.1 _
      have hp2 : u₂ ^ (lam + 1) ≤ 1 := by
        simpa using Real.rpow_le_rpow hu₂.1 hu₂.2 (by linarith : (0 : ℝ) ≤ lam + 1)
      exact abs_le.mpr ⟨by linarith [hu₂.2], by linarith [hu₂.1]⟩
    rw [abs_div, abs_of_pos hlam_pos]
    refine div_le_div_of_nonneg_right ?_ hlam_pos.le
    calc |u₁ ^ (lam + 1) - u₁ + u₂ ^ (lam + 1) - u₂|
        = |(u₁ ^ (lam + 1) - u₁) + (u₂ ^ (lam + 1) - u₂)| := by ring_nf
      _ ≤ |u₁ ^ (lam + 1) - u₁| + |u₂ ^ (lam + 1) - u₂| := abs_add_le _ _
      _ ≤ 1 + 1 := add_le_add h1 h2
      _ = 2 := by norm_num
  simpa [add_sub_assoc] using hzero.add_const (2 - u₁ - u₂)

private theorem measurableSet_copulaZeroSet (C : Copula) :
    MeasurableSet (copulaZeroSet C) := by
  have heq : copulaZeroSet C =
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∩ (Function.uncurry C.cdf) ⁻¹' {(0 : ℝ)} := by
    ext ⟨x, y⟩
    simp only [copulaZeroSet_def, mem_inter_iff, mem_prod, mem_preimage, mem_singleton_iff,
      Function.uncurry_apply_pair, Set.mem_ofPred_eq]
    tauto
  rw [heq]
  exact (measurableSet_Icc.prod measurableSet_Icc).inter
    (isClosed_singleton.preimage C.continuous_uncurry_cdf).measurableSet

private theorem measurableSet_fhlbTriangle : MeasurableSet fhlbTriangle := by
  have heq : fhlbTriangle =
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∩ {p : ℝ × ℝ | p.1 + p.2 ≤ 1} := by
    ext ⟨x, y⟩
    simp only [fhlbTriangle_def, mem_inter_iff, mem_prod, Set.mem_ofPred_eq]
    tauto
  rw [heq]
  exact (measurableSet_Icc.prod measurableSet_Icc).inter
    (isClosed_le (continuous_fst.add continuous_snd) continuous_const).measurableSet

private theorem volume_add_eq_one_eq_zero :
    volume {p : ℝ × ℝ | p.1 + p.2 = 1} = 0 := by
  have hclosed : IsClosed {p : ℝ × ℝ | p.1 + p.2 = 1} :=
    isClosed_eq (continuous_fst.add continuous_snd) continuous_const
  rw [Measure.volume_eq_prod, Measure.prod_apply hclosed.measurableSet]
  have hfiber : ∀ x : ℝ, volume {y : ℝ | x + y = 1} = 0 := by
    intro x
    have hpre : {y : ℝ | x + y = 1} = {(1 - x : ℝ)} := by
      ext y
      simp only [Set.mem_ofPred_eq, mem_singleton_iff]
      constructor <;> intro h <;> linarith
    rw [hpre, Real.volume_singleton]
  simp [hfiber]

/-- Convergence in planar Lebesgue measure of the symmetric difference between
`copulaZeroSet (pdCopula lam)` and `fhlbTriangle` as $\lambda \to \infty$. -/
theorem tendsto_volume_symmDiff_copulaZeroSet_atTop :
    Tendsto (fun lam : ℝ ↦ volume (symmDiff (copulaZeroSet (pdCopula lam)) fhlbTriangle))
      atTop (𝓝 0) := by
  rw [Filter.tendsto_iff_seq_tendsto]
  intro u hu
  let S : ℝ → Set (ℝ × ℝ) := fun lam ↦ symmDiff (copulaZeroSet (pdCopula lam)) fhlbTriangle
  let F : ℕ → ℝ × ℝ → ℝ≥0∞ := fun n ↦ (S (u n)).indicator (fun _ ↦ 1)
  let bound : ℝ × ℝ → ℝ≥0∞ :=
    (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ 1)
  have hS_meas : ∀ lam : ℝ, MeasurableSet (S lam) :=
    fun lam ↦ (measurableSet_copulaZeroSet (pdCopula lam)).symmDiff measurableSet_fhlbTriangle
  have hF_meas : ∀ n : ℕ, Measurable (F n) :=
    fun n ↦ measurable_const.indicator (hS_meas (u n))
  have h_bound : ∀ n : ℕ, F n ≤ᵐ[volume] bound := by
    intro n
    refine Eventually.of_forall fun p ↦ ?_
    by_cases hp : p ∈ S (u n)
    · have hp_sq : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
        rcases hp with ⟨hmem, _⟩ | ⟨hmem, _⟩
        · exact ⟨hmem.1, hmem.2.1⟩
        · exact ⟨hmem.1, hmem.2.1⟩
      simp only [F, bound, indicator_of_mem hp, indicator_of_mem hp_sq, le_rfl]
    · simp only [F, indicator_of_notMem hp, zero_le]
  have h_fin : ∫⁻ p, bound p ∂volume ≠ ⊤ := by
    dsimp only [bound]
    rw [lintegral_indicator (measurableSet_Icc.prod measurableSet_Icc), setLIntegral_one,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    norm_num
  have hae_not_diag : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 + p.2 ≠ 1 := by
    rw [ae_iff]
    simpa [not_not] using volume_add_eq_one_eq_zero
  have h_lim : ∀ᵐ p : ℝ × ℝ ∂volume, Tendsto (fun n ↦ F n p) atTop (𝓝 0) := by
    filter_upwards [hae_not_diag] with p hp_diag
    by_cases hp_sq : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    · rcases lt_trichotomy (p.1 + p.2) 1 with hlt | heq | hgt
      · have hp_tri : p ∈ fhlbTriangle := ⟨hp_sq.1, hp_sq.2, hlt.le⟩
        have hev_mem : ∀ᶠ n in atTop, p ∈ copulaZeroSet (pdCopula (u n)) :=
          hu.eventually (eventually_mem_copulaZeroSet_of_add_lt_one hp_sq.1 hp_sq.2 hlt)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev_mem] with n hn
        have hnot_symm : p ∉ S (u n) := fun h ↦ by
          rcases h with ⟨_, hno⟩ | ⟨_, hno⟩
          · exact hno hp_tri
          · exact hno hn
        simp [F, hnot_symm]
      · exact absurd heq hp_diag
      · have hp_not_tri : p ∉ fhlbTriangle := fun h ↦ by linarith [h.2.2]
        have hev_not : ∀ᶠ n in atTop, p ∉ copulaZeroSet (pdCopula (u n)) :=
          hu.eventually (eventually_notMem_copulaZeroSet_of_one_lt_add hp_sq.1 hp_sq.2 hgt)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev_not] with n hn
        have hnot_symm : p ∉ S (u n) := fun h ↦ by
          rcases h with ⟨hmem, _⟩ | ⟨hmem, _⟩
          · exact hn hmem
          · exact hp_not_tri hmem
        simp [F, hnot_symm]
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
      have hnot_symm : p ∉ S (u n) := fun h ↦ by
        rcases h with ⟨hmem, _⟩ | ⟨hmem, _⟩
        · exact hp_sq ⟨hmem.1, hmem.2.1⟩
        · exact hp_sq ⟨hmem.1, hmem.2.1⟩
      simp [F, hnot_symm]
  have hlim_int := tendsto_lintegral_of_dominated_convergence bound hF_meas h_bound h_fin h_lim
  simp only [lintegral_zero] at hlim_int
  refine hlim_int.congr fun n ↦ ?_
  rw [lintegral_indicator (hS_meas (u n)), setLIntegral_one]
  rfl

/-- Complete zero-set characterization for power-divergence copulas:
for $\lambda \le -1$, `copulaZeroSet (pdCopula lam) = unitAxesReal`;
for $\lambda > -1$, `copulaZeroSet (pdCopula lam)` has strictly positive planar Lebesgue measure;
and as $\lambda \to \infty$, `copulaZeroSet (pdCopula lam)` converges in planar Lebesgue measure
to `fhlbTriangle`. -/
theorem thm_zero_set :
    (∀ lam : ℝ, lam ≤ -1 → copulaZeroSet (pdCopula lam) = unitAxesReal) ∧
    (∀ lam : ℝ, -1 < lam → 0 < volume (copulaZeroSet (pdCopula lam))) ∧
    Tendsto (fun lam : ℝ ↦ volume (symmDiff (copulaZeroSet (pdCopula lam)) fhlbTriangle))
      atTop (𝓝 0) :=
  ⟨fun _ hlam ↦ copulaZeroSet_pdCopula_of_le hlam,
   fun _ hlam ↦ volume_copulaZeroSet_pdCopula_pos hlam,
   tendsto_volume_symmDiff_copulaZeroSet_atTop⟩

/-! ### 2. Negative Ordering of PD Copulas (Section 3.5) -/

private theorem pdGenDeriv_quot_num_nonneg {lam₁ lam₂ x : ℝ} (hlam : lam₁ < lam₂)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ pdGenSecondDeriv lam₂ x * pdGenDeriv lam₁ x -
      pdGenDeriv lam₂ x * pdGenSecondDeriv lam₁ x := by
  have hx_pos : 0 < x := hx.1
  have hx_ne : x ≠ 0 := hx_pos.ne'
  by_cases h1_neg1 : lam₁ = -1
  · subst h1_neg1
    by_cases h2_0 : lam₂ = 0
    · subst h2_0
      rw [pdGenSecondDeriv_zero_param, pdGenDeriv_neg_one_param,
        pdGenDeriv_zero_param, pdGenSecondDeriv_neg_one_param]
      have hid : x⁻¹ * (1 - x⁻¹) - Real.log x * x⁻¹ ^ 2 = x⁻¹ ^ 2 * pdGen (-1) x := by
        rw [pdGen_neg_one_param]
        field_simp [hx_ne]
      rw [hid]
      exact mul_nonneg (sq_nonneg _) (pdGen_nonneg (-1) hx_pos)
    · have h2_neg1 : lam₂ ≠ -1 := hlam.ne'
      have h2_1 : lam₂ + 1 ≠ 0 := by linarith
      have h2_1' : 1 + lam₂ ≠ 0 := by linarith
      rw [pdGenSecondDeriv_of_ne h2_0 h2_neg1, pdGenDeriv_neg_one_param,
        pdGenDeriv_of_ne h2_0 h2_neg1, pdGenSecondDeriv_neg_one_param]
      set mu : ℝ := lam₂⁻¹
      set y : ℝ := x ^ lam₂
      have hmu_0 : mu ≠ 0 := inv_ne_zero h2_0
      have hmu_neg1 : mu ≠ -1 := by
        intro heq
        have hmul1 : lam₂ * mu = 1 := mul_inv_cancel₀ h2_0
        rw [heq] at hmul1
        linarith
      have hmu_1 : mu + 1 ≠ 0 := fun h ↦ hmu_neg1 (eq_neg_of_add_eq_zero_left h)
      have hy_pos : 0 < y := Real.rpow_pos_of_pos hx_pos lam₂
      have hy_pow : y ^ (mu + 1) = x ^ (lam₂ + 1) := by
        dsimp [y, mu]
        rw [← Real.rpow_mul hx_pos.le, mul_add, mul_one, mul_inv_cancel₀ h2_0, add_comm]
      have hx_sub : x ^ (lam₂ - 1) = x ^ lam₂ * x⁻¹ := by
        rw [sub_eq_add_neg, Real.rpow_add hx_pos, Real.rpow_neg_one]
      have hx_add : x ^ (lam₂ + 1) = x ^ lam₂ * x := by
        rw [Real.rpow_add hx_pos, Real.rpow_one]
      have hid : x ^ (lam₂ - 1) * (1 - x⁻¹) - ((x ^ lam₂ - 1) / lam₂) * x⁻¹ ^ 2 =
          x⁻¹ ^ 2 * (mu * (mu + 1) * pdGen mu y) := by
        rw [pdGen_of_ne hmu_0 hmu_neg1, hy_pow, hx_add, hx_sub]
        dsimp [y, mu]
        field_simp [hx_ne, h2_0, h2_1, h2_1', hmu_0, hmu_1]
        ring
      rw [hid]
      have hcoef_nn : 0 ≤ mu * (mu + 1) := by
        have heq : mu * (mu + 1) = (lam₂ + 1) / lam₂ ^ 2 := by
          dsimp [mu]
          field_simp [h2_0]
          ring
        rw [heq]
        exact div_nonneg (by linarith) (sq_nonneg _)
      exact mul_nonneg (sq_nonneg _) (mul_nonneg hcoef_nn (pdGen_nonneg mu hy_pos))
  · by_cases h1_0 : lam₁ = 0
    · subst h1_0
      have h2_0 : lam₂ ≠ 0 := hlam.ne'
      have h2_neg1 : lam₂ ≠ -1 := by linarith
      rw [pdGenSecondDeriv_of_ne h2_0 h2_neg1, pdGenDeriv_zero_param,
        pdGenDeriv_of_ne h2_0 h2_neg1, pdGenSecondDeriv_zero_param]
      set y : ℝ := x ^ lam₂
      have hy_pos : 0 < y := Real.rpow_pos_of_pos hx_pos lam₂
      have hlog : Real.log y = lam₂ * Real.log x := Real.log_rpow hx_pos lam₂
      have hx_sub : x ^ (lam₂ - 1) = x ^ lam₂ * x⁻¹ := by
        rw [sub_eq_add_neg, Real.rpow_add hx_pos, Real.rpow_neg_one]
      have hid : x ^ (lam₂ - 1) * Real.log x - ((x ^ lam₂ - 1) / lam₂) * x⁻¹ =
          (lam₂ * x)⁻¹ * pdGen 0 y := by
        rw [pdGen_zero_param, hlog, hx_sub]
        dsimp [y]
        field_simp [hx_ne, h2_0]
        ring
      rw [hid]
      exact mul_nonneg (inv_nonneg.mpr (mul_nonneg hlam.le hx_pos.le)) (pdGen_nonneg 0 hy_pos)
    · by_cases h2_neg1 : lam₂ = -1
      · subst h2_neg1
        have h1_1 : lam₁ + 1 ≠ 0 := by linarith
        have h1_1' : 1 + lam₁ ≠ 0 := by linarith
        rw [pdGenSecondDeriv_neg_one_param, pdGenDeriv_of_ne h1_0 h1_neg1,
          pdGenDeriv_neg_one_param, pdGenSecondDeriv_of_ne h1_0 h1_neg1]
        set mu : ℝ := lam₁⁻¹
        set y : ℝ := x ^ lam₁
        have hmu_0 : mu ≠ 0 := inv_ne_zero h1_0
        have hmu_neg1 : mu ≠ -1 := by
          intro heq
          have hmul1 : lam₁ * mu = 1 := mul_inv_cancel₀ h1_0
          rw [heq] at hmul1
          linarith
        have hmu_1 : mu + 1 ≠ 0 := fun h ↦ hmu_neg1 (eq_neg_of_add_eq_zero_left h)
        have hy_pos : 0 < y := Real.rpow_pos_of_pos hx_pos lam₁
        have hy_pow : y ^ (mu + 1) = x ^ (lam₁ + 1) := by
          dsimp [y, mu]
          rw [← Real.rpow_mul hx_pos.le, mul_add, mul_one, mul_inv_cancel₀ h1_0, add_comm]
        have hx_sub : x ^ (lam₁ - 1) = x ^ lam₁ * x⁻¹ := by
          rw [sub_eq_add_neg, Real.rpow_add hx_pos, Real.rpow_neg_one]
        have hx_add : x ^ (lam₁ + 1) = x ^ lam₁ * x := by
          rw [Real.rpow_add hx_pos, Real.rpow_one]
        have hid : x⁻¹ ^ 2 * ((x ^ lam₁ - 1) / lam₁) - (1 - x⁻¹) * x ^ (lam₁ - 1) =
            x⁻¹ ^ 2 * (-(mu * (mu + 1)) * pdGen mu y) := by
          rw [pdGen_of_ne hmu_0 hmu_neg1, hy_pow, hx_add, hx_sub]
          dsimp [y, mu]
          field_simp [hx_ne, h1_0, h1_1, h1_1', hmu_0, hmu_1]
          ring
        rw [hid]
        have hcoef_nn : 0 ≤ -(mu * (mu + 1)) := by
          have heq : -(mu * (mu + 1)) = -(lam₁ + 1) / lam₁ ^ 2 := by
            dsimp [mu]
            field_simp [h1_0]
            ring
          rw [heq]
          exact div_nonneg (by linarith) (sq_nonneg _)
        exact mul_nonneg (sq_nonneg _) (mul_nonneg hcoef_nn (pdGen_nonneg mu hy_pos))
      · by_cases h2_0 : lam₂ = 0
        · subst h2_0
          rw [pdGenSecondDeriv_zero_param, pdGenDeriv_of_ne h1_0 h1_neg1,
            pdGenDeriv_zero_param, pdGenSecondDeriv_of_ne h1_0 h1_neg1]
          set y : ℝ := x ^ lam₁
          have hy_pos : 0 < y := Real.rpow_pos_of_pos hx_pos lam₁
          have hlog : Real.log y = lam₁ * Real.log x := Real.log_rpow hx_pos lam₁
          have hx_sub : x ^ (lam₁ - 1) = x ^ lam₁ * x⁻¹ := by
            rw [sub_eq_add_neg, Real.rpow_add hx_pos, Real.rpow_neg_one]
          have hid : x⁻¹ * ((x ^ lam₁ - 1) / lam₁) - Real.log x * x ^ (lam₁ - 1) =
              (-lam₁⁻¹ * x⁻¹) * pdGen 0 y := by
            rw [pdGen_zero_param, hlog, hx_sub]
            dsimp [y]
            field_simp [hx_ne, h1_0]
            ring
          rw [hid]
          exact mul_nonneg (mul_nonneg (neg_nonneg.mpr (inv_nonpos.mpr hlam.le))
            (inv_nonneg.mpr hx_pos.le)) (pdGen_nonneg 0 hy_pos)
        · have hsub_ne : lam₂ - lam₁ ≠ 0 := sub_ne_zero.mpr hlam.ne'
          rw [pdGenSecondDeriv_of_ne h2_0 h2_neg1, pdGenDeriv_of_ne h1_0 h1_neg1,
            pdGenDeriv_of_ne h2_0 h2_neg1, pdGenSecondDeriv_of_ne h1_0 h1_neg1]
          set mu : ℝ := -lam₁ / lam₂
          set y : ℝ := x ^ lam₂
          have hmu_0 : mu ≠ 0 := div_ne_zero (neg_ne_zero.mpr h1_0) h2_0
          have hmu_neg1 : mu ≠ -1 := by
            intro heq
            have hmul : mu * lam₂ = -lam₂ := by rw [heq]; ring
            dsimp [mu] at hmul
            rw [div_mul_cancel₀ _ h2_0] at hmul
            linarith
          have hmu_1 : mu + 1 ≠ 0 := fun h ↦ hmu_neg1 (eq_neg_of_add_eq_zero_left h)
          have hy_pos : 0 < y := Real.rpow_pos_of_pos hx_pos lam₂
          have hy_pow : y ^ (mu + 1) = x ^ (lam₂ - lam₁) := by
            dsimp [y, mu]
            rw [← Real.rpow_mul hx_pos.le]
            congr 1
            field_simp [h2_0]
            ring
          have hpow1 : x ^ (lam₁ - 1) * x ^ (lam₂ - lam₁) = x ^ (lam₂ - 1) := by
            rw [← Real.rpow_add hx_pos]
            congr 1
            ring
          have hpow2 : x ^ (lam₁ - 1) * x ^ lam₂ = x ^ (lam₂ - 1) * x ^ lam₁ := by
            rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
            congr 1
            ring
          have hid : x ^ (lam₂ - 1) * ((x ^ lam₁ - 1) / lam₁) -
              ((x ^ lam₂ - 1) / lam₂) * x ^ (lam₁ - 1) =
              ((lam₂ - lam₁) / lam₂ ^ 2) * x ^ (lam₁ - 1) * pdGen mu y := by
            rw [pdGen_of_ne hmu_0 hmu_neg1, hy_pow]
            have hmu_prod : mu * (mu + 1) = -lam₁ * (lam₂ - lam₁) / lam₂ ^ 2 := by
              dsimp [mu]
              field_simp [h2_0]
              ring
            have h1' : ((lam₂ - lam₁) / lam₂ ^ 2) * x ^ (lam₁ - 1) *
                ((x ^ (lam₂ - lam₁) - y + mu * (1 - y)) / (mu * (mu + 1))) =
                (-lam₁⁻¹ * x ^ (lam₁ - 1)) * (x ^ (lam₂ - lam₁) - y + mu * (1 - y)) := by
              rw [hmu_prod]
              field_simp [h1_0, h2_0, hsub_ne]
            rw [h1']
            have h2' : (-lam₁⁻¹ * x ^ (lam₁ - 1)) * (x ^ (lam₂ - lam₁) - y + mu * (1 - y)) =
                -lam₁⁻¹ * (x ^ (lam₁ - 1) * x ^ (lam₂ - lam₁)) -
                  (-lam₁⁻¹ + lam₂⁻¹) * (x ^ (lam₁ - 1) * x ^ lam₂) +
                  lam₂⁻¹ * x ^ (lam₁ - 1) := by
              dsimp [y, mu]
              field_simp [h1_0, h2_0]
              ring
            rw [h2', hpow1, hpow2]
            have hpow2' : ((x ^ lam₂ - 1) / lam₂) * x ^ (lam₁ - 1) =
                (x ^ (lam₁ - 1) * x ^ lam₂ - x ^ (lam₁ - 1)) / lam₂ := by ring
            rw [hpow2', hpow2]
            ring
          rw [hid]
          exact mul_nonneg (mul_nonneg (div_nonneg (by linarith) (sq_nonneg _))
            (Real.rpow_pos_of_pos hx_pos _).le) (pdGen_nonneg mu hy_pos)

/-- For $\lambda_1 < \lambda_2$, the first-derivative ratio
$x \mapsto \phi_{\lambda_2}'(x) / \phi_{\lambda_1}'(x)$ is monotone nondecreasing on $(0, 1)$. -/
theorem monotoneOn_pdGenDeriv_div {lam₁ lam₂ : ℝ} (hlam : lam₁ < lam₂) :
    MonotoneOn (fun x ↦ pdGenDeriv lam₂ x / pdGenDeriv lam₁ x) (Set.Ioo 0 1) := by
  have hhas : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun y ↦ pdGenDeriv lam₂ y / pdGenDeriv lam₁ y)
        ((pdGenSecondDeriv lam₂ x * pdGenDeriv lam₁ x -
          pdGenDeriv lam₂ x * pdGenSecondDeriv lam₁ x) / pdGenDeriv lam₁ x ^ 2) x :=
    fun x hx ↦ (hasDerivAt_pdGenDeriv lam₂ hx.1).div (hasDerivAt_pdGenDeriv lam₁ hx.1)
      (pdGenDeriv_neg_of_mem_Ioo lam₁ hx).ne
  refine monotoneOn_of_deriv_nonneg (convex_Ioo (0 : ℝ) 1) ?_ ?_ ?_
  · exact fun x hx ↦ (hhas x hx).continuousAt.continuousWithinAt
  · exact fun x hx ↦ (hhas x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hhas x hx).deriv]
    exact div_nonneg (pdGenDeriv_quot_num_nonneg hlam hx) (sq_nonneg _)

private theorem hasDerivAt_pdPseudoInv (lam : ℝ) {u : ℝ} (hu : 0 < u)
    (hlt : (u : EReal) < pdGenZero lam) :
    HasDerivAt (pdPseudoInv lam) (pdGenDeriv lam (pdPseudoInv lam u))⁻¹ u := by
  have hx_mem : pdPseudoInv lam u ∈ Set.Ioc (0 : ℝ) 1 := pdPseudoInv_mem_Ioc hu.le hlt
  have hx_ne1 : pdPseudoInv lam u ≠ 1 := by
    intro hx1
    have hgen := pdGen_pdPseudoInv hu.le hlt
    rw [hx1, pdGen_one] at hgen
    linarith
  set x : ℝ := pdPseudoInv lam u
  have hx_Ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx_mem.1, lt_of_le_of_ne hx_mem.2 hx_ne1⟩
  have hφ : HasDerivAt (pdGen lam) (pdGenDeriv lam x) x := hasDerivAt_pdGen lam hx_Ioo.1
  have hφ'_ne : pdGenDeriv lam x ≠ 0 := (pdGenDeriv_neg_of_mem_Ioo lam hx_Ioo).ne
  have hslope_φ : Tendsto (slope (pdGen lam) x) (𝓝[≠] x) (𝓝 (pdGenDeriv lam x)) :=
    hasDerivAt_iff_tendsto_slope.mp hφ
  set S : Set ℝ := {v : ℝ | 0 < v ∧ (v : EReal) < pdGenZero lam}
  have hS_nhds : S ∈ 𝓝 u := by
    rcases lt_or_ge (-1) lam with hlt1 | hle1
    · have hS_eq : S = Set.Ioo (0 : ℝ) (1 / (lam + 1)) := by
        ext v
        simp [S, pdGenZero_of_lt hlt1]
      rw [hS_eq]
      rw [pdGenZero_of_lt hlt1, EReal.coe_lt_coe_iff] at hlt
      exact Ioo_mem_nhds hu hlt
    · have hS_eq : S = Set.Ioi (0 : ℝ) := by
        ext v
        simp [S, pdGenZero_of_le hle1]
      rw [hS_eq]
      exact Ioi_mem_nhds hu
  have hcont_u : ContinuousAt (pdPseudoInv lam) u :=
    (continuousOn_pdPseudoInv lam u hu.le).continuousAt (Ici_mem_nhds hu)
  have htend_x : Tendsto (pdPseudoInv lam) (𝓝[≠] u) (𝓝[≠] x) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hcont_u.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hS_nhds, self_mem_nhdsWithin] with v hv hv_ne heq
    exact hv_ne ((strictAntiOn_pdPseudoInv lam).injOn ⟨hv.1.le, hv.2.le⟩ ⟨hu.le, hlt.le⟩ heq)
  have hcomp : Tendsto (fun v ↦ (slope (pdGen lam) x (pdPseudoInv lam v))⁻¹)
      (𝓝[≠] u) (𝓝 (pdGenDeriv lam x)⁻¹) :=
    (hslope_φ.comp htend_x).inv₀ hφ'_ne
  rw [hasDerivAt_iff_tendsto_slope]
  refine hcomp.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hS_nhds, self_mem_nhdsWithin] with v hv hv_ne
  have hv_ne' : pdPseudoInv lam v ≠ x := fun heq ↦
    hv_ne ((strictAntiOn_pdPseudoInv lam).injOn ⟨hv.1.le, hv.2.le⟩ ⟨hu.le, hlt.le⟩ heq)
  rw [slope_def_field, slope_def_field, pdGen_pdPseudoInv hv.1.le hv.2,
    pdGen_pdPseudoInv hu.le hlt, inv_div]

private theorem hasDerivAt_pdGen_comp_pdPseudoInv (lam₁ lam₂ : ℝ) {u : ℝ} (hu : 0 < u)
    (hlt : (u : EReal) < pdGenZero lam₁) :
    HasDerivAt (fun t ↦ pdGen lam₂ (pdPseudoInv lam₁ t))
      (pdGenDeriv lam₂ (pdPseudoInv lam₁ u) / pdGenDeriv lam₁ (pdPseudoInv lam₁ u)) u := by
  have hx_pos : 0 < pdPseudoInv lam₁ u := (pdPseudoInv_mem_Ioc hu.le hlt).1
  rw [div_eq_mul_inv]
  exact (hasDerivAt_pdGen lam₂ hx_pos).comp u (hasDerivAt_pdPseudoInv lam₁ hu hlt)

private theorem continuousOn_pdGen_Ioi (lam : ℝ) : ContinuousOn (pdGen lam) (Set.Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_pdGen lam hx).continuousAt.continuousWithinAt

private theorem continuousOn_pdGen_comp_pdPseudoInv (lam₁ lam₂ : ℝ) {b : ℝ}
    (hlt : (b : EReal) < pdGenZero lam₁) :
    ContinuousOn (fun t ↦ pdGen lam₂ (pdPseudoInv lam₁ t)) (Set.Icc 0 b) := by
  refine (continuousOn_pdGen_Ioi lam₂).comp
    ((continuousOn_pdPseudoInv lam₁).mono Icc_subset_Ici_self) fun t ht ↦ ?_
  have ht_lt : (t : EReal) < pdGenZero lam₁ := lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht.2) hlt
  exact (pdPseudoInv_mem_Ioc ht.1 ht_lt).1

private theorem pdGen_comp_pdPseudoInv_subadditive_of_lt {lam₁ lam₂ : ℝ} (hlam : lam₁ < lam₂)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (hlt : ((t₁ + t₂ : ℝ) : EReal) < pdGenZero lam₁) :
    pdGen lam₂ (pdPseudoInv lam₁ (t₁ + t₂)) ≤
      pdGen lam₂ (pdPseudoInv lam₁ t₁) + pdGen lam₂ (pdPseudoInv lam₁ t₂) := by
  rcases eq_or_lt_of_le ht₁ with rfl | _
  · simp
  rcases eq_or_lt_of_le ht₂ with rfl | _
  · simp
  let F : ℝ → ℝ := fun t ↦ pdGen lam₂ (pdPseudoInv lam₁ t)
  let g : ℝ → ℝ := (fun y ↦ F (t₁ + y)) - F
  have hF_cont : ContinuousOn F (Set.Icc 0 (t₁ + t₂)) :=
    continuousOn_pdGen_comp_pdPseudoInv lam₁ lam₂ hlt
  have hg_cont : ContinuousOn g (Set.Icc 0 t₂) := by
    have h1 : ContinuousOn (fun s ↦ F (t₁ + s)) (Set.Icc 0 t₂) :=
      hF_cont.comp (continuous_const.add continuous_id).continuousOn fun s hs ↦
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h2 : ContinuousOn F (Set.Icc 0 t₂) :=
      hF_cont.mono fun s hs ↦ ⟨hs.1, by linarith [hs.2]⟩
    exact h1.sub h2
  have hg_has : ∀ s ∈ interior (Set.Icc (0 : ℝ) t₂),
      HasDerivAt g
        (pdGenDeriv lam₂ (pdPseudoInv lam₁ (t₁ + s)) /
          pdGenDeriv lam₁ (pdPseudoInv lam₁ (t₁ + s)) -
          pdGenDeriv lam₂ (pdPseudoInv lam₁ s) / pdGenDeriv lam₁ (pdPseudoInv lam₁ s)) s := by
    intro s hs
    rw [interior_Icc] at hs
    have hs_lt : (s : EReal) < pdGenZero lam₁ :=
      lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by linarith [hs.2])) hlt
    have hts_pos : 0 < t₁ + s := by linarith [hs.1]
    have hts_lt : ((t₁ + s : ℝ) : EReal) < pdGenZero lam₁ :=
      lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by linarith [hs.2])) hlt
    have hd1 : HasDerivAt (fun y ↦ F (t₁ + y))
        (pdGenDeriv lam₂ (pdPseudoInv lam₁ (t₁ + s)) /
          pdGenDeriv lam₁ (pdPseudoInv lam₁ (t₁ + s))) s := by
      simpa [Function.comp_def] using
        (hasDerivAt_pdGen_comp_pdPseudoInv lam₁ lam₂ hts_pos hts_lt).comp s
          ((hasDerivAt_id s).const_add t₁)
    have hd2 : HasDerivAt F
        (pdGenDeriv lam₂ (pdPseudoInv lam₁ s) / pdGenDeriv lam₁ (pdPseudoInv lam₁ s)) s :=
      hasDerivAt_pdGen_comp_pdPseudoInv lam₁ lam₂ hs.1 hs_lt
    exact hd1.sub hd2
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc (0 : ℝ) t₂)) :=
    fun s hs ↦ (hg_has s hs).differentiableAt.differentiableWithinAt
  have hg_deriv : ∀ s ∈ interior (Set.Icc (0 : ℝ) t₂), deriv g s ≤ 0 := by
    intro s hs
    rw [(hg_has s hs).deriv, sub_nonpos]
    rw [interior_Icc] at hs
    have hs_lt : (s : EReal) < pdGenZero lam₁ :=
      lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by linarith [hs.2])) hlt
    have hts_pos : 0 < t₁ + s := by linarith [hs.1]
    have hts_lt : ((t₁ + s : ℝ) : EReal) < pdGenZero lam₁ :=
      lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by linarith [hs.2])) hlt
    have hx₁_mem : pdPseudoInv lam₁ s ∈ Set.Ioo (0 : ℝ) 1 := by
      have hm := pdPseudoInv_mem_Ioc hs.1.le hs_lt
      refine ⟨hm.1, lt_of_le_of_ne hm.2 fun h1 ↦ ?_⟩
      have hgen := pdGen_pdPseudoInv hs.1.le hs_lt
      rw [h1, pdGen_one] at hgen
      linarith [hs.1]
    have hx₂_mem : pdPseudoInv lam₁ (t₁ + s) ∈ Set.Ioo (0 : ℝ) 1 := by
      have hm := pdPseudoInv_mem_Ioc hts_pos.le hts_lt
      refine ⟨hm.1, lt_of_le_of_ne hm.2 fun h1 ↦ ?_⟩
      have hgen := pdGen_pdPseudoInv hts_pos.le hts_lt
      rw [h1, pdGen_one] at hgen
      linarith
    have hx_le : pdPseudoInv lam₁ (t₁ + s) ≤ pdPseudoInv lam₁ s :=
      antitoneOn_pdPseudoInv lam₁ hs.1.le hts_pos.le (by linarith)
    exact monotoneOn_pdGenDeriv_div hlam hx₂_mem hx₁_mem hx_le
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 t₂) hg_cont hg_diff hg_deriv
  have hle := hanti ⟨le_rfl, ht₂⟩ ⟨ht₂, le_rfl⟩ ht₂
  have hg0 : g 0 = F t₁ := by
    dsimp [g, F]
    simp
  rw [hg0] at hle
  dsimp [g, F] at hle ⊢
  linarith

private theorem pdGen_comp_pdPseudoInv_monotone {lam₁ lam₂ : ℝ} (hlam : lam₁ < lam₂) :
    MonotoneOn (fun t ↦ pdGen lam₂ (pdPseudoInv lam₁ t)) (Set.Ici 0) := by
  intro a ha b hb hab
  have hpi_le : pdPseudoInv lam₁ b ≤ pdPseudoInv lam₁ a := antitoneOn_pdPseudoInv lam₁ ha hb hab
  have ha_mem := pdPseudoInv_mem_Icc (lam := lam₁) ha
  have hb_mem := pdPseudoInv_mem_Icc (lam := lam₁) hb
  rcases lt_or_ge (-1) lam₂ with hlt2 | hle2
  · exact (strictAntiOn_pdGen_Icc hlt2).antitoneOn hb_mem ha_mem hpi_le
  · have hle1 : lam₁ ≤ -1 := hlam.le.trans hle2
    have ha_ioc : pdPseudoInv lam₁ a ∈ Set.Ioc (0 : ℝ) 1 :=
      pdPseudoInv_mem_Ioc ha (by rw [pdGenZero_of_le hle1]; exact EReal.coe_lt_top _)
    have hb_ioc : pdPseudoInv lam₁ b ∈ Set.Ioc (0 : ℝ) 1 :=
      pdPseudoInv_mem_Ioc hb (by rw [pdGenZero_of_le hle1]; exact EReal.coe_lt_top _)
    exact (strictAntiOn_pdGen_Ioc lam₂).antitoneOn hb_ioc ha_ioc hpi_le

private theorem pdGen_comp_pdPseudoInv_subadditive {lam₁ lam₂ : ℝ} (hlam : lam₁ < lam₂)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    pdGen lam₂ (pdPseudoInv lam₁ (t₁ + t₂)) ≤
      pdGen lam₂ (pdPseudoInv lam₁ t₁) + pdGen lam₂ (pdPseudoInv lam₁ t₂) := by
  by_cases hlt : ((t₁ + t₂ : ℝ) : EReal) < pdGenZero lam₁
  · exact pdGen_comp_pdPseudoInv_subadditive_of_lt hlam ht₁ ht₂ hlt
  · push Not at hlt
    have hlam₁ : -1 < lam₁ := by
      by_contra hle1
      push Not at hle1
      rw [pdGenZero_of_le hle1] at hlt
      exact EReal.coe_ne_top _ (top_le_iff.mp hlt)
    have hlam₂ : -1 < lam₂ := hlam₁.trans hlam
    rw [pdGenZero_of_lt hlam₁, EReal.coe_le_coe_iff] at hlt
    let F : ℝ → ℝ := fun t ↦ pdGen lam₂ (pdPseudoInv lam₁ t)
    have hF_mono : MonotoneOn F (Set.Ici 0) := pdGen_comp_pdPseudoInv_monotone hlam
    have hF_nn : ∀ t ≥ 0, 0 ≤ F t := fun t ht ↦ by
      have h0 : F 0 = 0 := by simp [F]
      rw [← h0]
      exact hF_mono le_rfl ht ht
    have hF_top : F (t₁ + t₂) = 1 / (lam₂ + 1) := by
      dsimp [F]
      rw [pdPseudoInv_eq_zero_of_ge hlam₁ hlt, pdGen_zero_eq hlam₂]
    have hF_bd : F (1 / (lam₁ + 1)) = 1 / (lam₂ + 1) := by
      dsimp [F]
      rw [pdPseudoInv_eq_zero_of_ge hlam₁ le_rfl, pdGen_zero_eq hlam₂]
    change F (t₁ + t₂) ≤ F t₁ + F t₂
    rw [hF_top]
    have hbd_pos : 0 < 1 / (lam₁ + 1) := one_div_pos.mpr (by linarith)
    rcases le_or_gt (1 / (lam₁ + 1)) t₁ with ht₁_ge | ht₁_lt
    · calc 1 / (lam₂ + 1) = F (1 / (lam₁ + 1)) := hF_bd.symm
        _ ≤ F t₁ := hF_mono hbd_pos.le ht₁ ht₁_ge
        _ ≤ F t₁ + F t₂ := le_add_of_nonneg_right (hF_nn t₂ ht₂)
    · rcases le_or_gt (1 / (lam₁ + 1)) t₂ with ht₂_ge | _
      · calc 1 / (lam₂ + 1) = F (1 / (lam₁ + 1)) := hF_bd.symm
          _ ≤ F t₂ := hF_mono hbd_pos.le ht₂ ht₂_ge
          _ ≤ F t₁ + F t₂ := le_add_of_nonneg_left (hF_nn t₁ ht₁)
      · have hev : ∀ᶠ s in 𝓝[<] (1 / (lam₁ + 1)), F s ≤ F t₁ + F t₂ := by
          filter_upwards [Ioo_mem_nhdsLT ht₁_lt] with s hs
          have hs_sub_nn : 0 ≤ s - t₁ := sub_nonneg.mpr hs.1.le
          have hs_lt : ((t₁ + (s - t₁) : ℝ) : EReal) < pdGenZero lam₁ := by
            rw [add_sub_cancel, pdGenZero_of_lt hlam₁, EReal.coe_lt_coe_iff]
            exact hs.2
          have hsub := pdGen_comp_pdPseudoInv_subadditive_of_lt hlam ht₁ hs_sub_nn hs_lt
          rw [add_sub_cancel] at hsub
          have hs_le : F (s - t₁) ≤ F t₂ :=
            hF_mono hs_sub_nn ht₂ (by linarith [hs.2])
          linarith
        have hF_cont : ContinuousOn F (Set.Ici 0) := by
          refine ContinuousOn.comp (t := Set.Ici (0 : ℝ)) ?_
            (continuousOn_pdPseudoInv lam₁) fun t ht ↦ pdPseudoInv_mem_Icc (lam := lam₁) ht |>.1
          intro x hx
          rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos
          · have hins : insert (0 : ℝ) (Set.Ioi 0) = Set.Ici 0 := by
              ext y
              simp [le_iff_eq_or_lt, eq_comm]
            rw [ContinuousWithinAt, ← hins, nhdsWithin_insert, tendsto_sup]
            refine ⟨tendsto_pure_left.mpr ?_, ?_⟩
            · rw [pdGen_zero_eq hlam₂]
              exact pure_le_nhds _
            · rw [pdGen_zero_eq hlam₂]
              exact tendsto_pdGen_nhdsGT_zero_of_lt hlam₂
          · exact ((continuousOn_pdGen_Ioi lam₂ x hx_pos).continuousAt
              (Ioi_mem_nhds hx_pos)).continuousWithinAt
        have htend : Tendsto F (𝓝[<] (1 / (lam₁ + 1))) (𝓝 (1 / (lam₂ + 1))) := by
          rw [← hF_bd]
          exact ((hF_cont (1 / (lam₁ + 1)) hbd_pos.le).continuousAt
            (Ici_mem_nhds hbd_pos)).tendsto.mono_left nhdsWithin_le_nhds
        exact le_of_tendsto htend hev

/-- Negative concordance ordering of the power-divergence copula family:
for $\lambda_1 < \lambda_2$, $C_{\lambda_2} \le C_{\lambda_1}$ pointwise on
`unitInterval × unitInterval`. -/
theorem thm_ordering :
    ∀ ⦃lam₁ lam₂ : ℝ⦄, lam₁ < lam₂ → pdCopula lam₂ ≤ pdCopula lam₁ := by
  intro lam₁ lam₂ hlam u₁ u₂
  rcases eq_or_lt_of_le (unitInterval.nonneg u₁) with hu₁0 | hu₁_pos
  · have hu₁' : u₁ = 0 := Subtype.ext hu₁0.symm
    subst hu₁'
    simp
  rcases eq_or_lt_of_le (unitInterval.nonneg u₂) with hu₂0 | hu₂_pos
  · have hu₂' : u₂ = 0 := Subtype.ext hu₂0.symm
    subst hu₂'
    simp
  rw [pdCopula_apply_of_pos lam₂ hu₁_pos hu₂_pos, pdCopula_apply_of_pos lam₁ hu₁_pos hu₂_pos]
  set t₁ : ℝ := pdGen lam₁ u₁
  set t₂ : ℝ := pdGen lam₁ u₂
  have ht₁ : 0 ≤ t₁ := pdGen_nonneg lam₁ hu₁_pos
  have ht₂ : 0 ≤ t₂ := pdGen_nonneg lam₁ hu₂_pos
  have hpi₁ : pdPseudoInv lam₁ t₁ = u₁ := pdPseudoInv_pdGen ⟨hu₁_pos, u₁.2.2⟩
  have hpi₂ : pdPseudoInv lam₁ t₂ = u₂ := pdPseudoInv_pdGen ⟨hu₂_pos, u₂.2.2⟩
  have hsub := pdGen_comp_pdPseudoInv_subadditive hlam ht₁ ht₂
  rw [hpi₁, hpi₂] at hsub
  set x : ℝ := pdPseudoInv lam₁ (t₁ + t₂)
  have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := pdPseudoInv_mem_Icc (add_nonneg ht₁ ht₂)
  have hsum₂_nn : 0 ≤ pdGen lam₂ u₁ + pdGen lam₂ u₂ :=
    add_nonneg (pdGen_nonneg lam₂ hu₁_pos) (pdGen_nonneg lam₂ hu₂_pos)
  rcases lt_or_ge (-1) lam₂ with hlam₂ | hlam₂
  · have hx_nn : 0 ≤ pdGen lam₂ x := pdGen_nonneg_of_gt_neg_one hlam₂ hx_Icc.1
    have hanti := antitoneOn_pdPseudoInv lam₂ hx_nn hsum₂_nn hsub
    rwa [pdPseudoInv_pdGen_of_lt hlam₂ hx_Icc] at hanti
  · have hlam₁ : lam₁ ≤ -1 := hlam.le.trans hlam₂
    have hx_ioc : x ∈ Set.Ioc (0 : ℝ) 1 :=
      pdPseudoInv_mem_Ioc (add_nonneg ht₁ ht₂)
        (by rw [pdGenZero_of_le hlam₁]; exact EReal.coe_lt_top _)
    have hx_nn : 0 ≤ pdGen lam₂ x := pdGen_nonneg lam₂ hx_ioc.1
    have hanti := antitoneOn_pdPseudoInv lam₂ hx_nn hsum₂_nn hsub
    rwa [pdPseudoInv_pdGen hx_ioc] at hanti

/-- Non-strict antitonicity `Antitone pdCopula` on $\mathbb{R}$: for all $\lambda_1 \le \lambda_2$,
`pdCopula lam₂ ≤ pdCopula lam₁`. -/
theorem pdCopula_antitone : Antitone pdCopula := fun _ _ hle ↦ by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact thm_ordering hlt

/-! ### 3. Limiting Fréchet–Hoeffding Cases (Section 3.6) -/

/-- Pointwise convergence of the power-divergence copula `pdCopula lam` to the Fréchet–Hoeffding
lower bound `Copula.frechetLower` as $\lambda \to \infty$. -/
theorem tendsto_pdCopula_atTop (u₁ u₂ : unitInterval) :
    Tendsto (fun lam : ℝ ↦ pdCopula lam u₁ u₂) atTop (𝓝 (Copula.frechetLower u₁ u₂)) := by
  rw [Copula.frechetLower_apply, Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 1 (6 / ε), fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := zero_lt_one.trans_le ((le_max_left 1 (6 / ε)).trans hlam)
  have hlam_gt : -1 < lam := by linarith
  have hw_le : max ((u₁ : ℝ) + u₂ - 1) 0 ≤ pdCopula lam u₁ u₂ :=
    (pdCopula lam).frechetLower_le u₁ u₂
  have hupper : pdCopula lam u₁ u₂ ≤ max ((u₁ : ℝ) + u₂ - 1) 0 + ε / 2 := by
    by_cases hw_ge : 1 ≤ max ((u₁ : ℝ) + u₂ - 1) 0 + ε / 2
    · exact ((pdCopula lam).le_one u₁ u₂).trans hw_ge
    · push Not at hw_ge
      have hw_nn : 0 ≤ max ((u₁ : ℝ) + u₂ - 1) 0 := le_max_right _ _
      have hy_mem : max ((u₁ : ℝ) + u₂ - 1) 0 + ε / 2 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith, hw_ge.le⟩
      rw [pdCopula_eq_archimedeanOp hlam_gt, archimedeanOp_def]
      have hpre := (isFiniteArchimedeanGenerator_pdGen hlam_gt).isFiniteArchimedeanPreGenerator
      have hsum_nn : 0 ≤ pdGen lam u₁ + pdGen lam u₂ :=
        add_nonneg (hpre.apply_nonneg u₁.2) (hpre.apply_nonneg u₂.2)
      rw [archimedeanPseudoInv_le_iff hpre hsum_nn hy_mem]
      have hb_y := (abs_le.mp (abs_mul_pdGen_sub_le hlam_pos hy_mem)).2
      have hb_1 := (abs_le.mp (abs_mul_pdGen_sub_le hlam_pos u₁.2)).1
      have hb_2 := (abs_le.mp (abs_mul_pdGen_sub_le hlam_pos u₂.2)).1
      have hw_add : (u₁ : ℝ) + u₂ - 1 ≤ max ((u₁ : ℝ) + u₂ - 1) 0 := le_max_left _ _
      have hdiv_le : 3 * (1 / lam) ≤ ε / 2 := by
        have h6_le : 6 / ε ≤ lam := (le_max_right 1 (6 / ε)).trans hlam
        have hmul := (div_le_iff₀ hε).mp h6_le
        rw [mul_one_div, div_le_div_iff₀ hlam_pos zero_lt_two]
        linarith
      have hmul_le : (lam + 1) * pdGen lam (max ((u₁ : ℝ) + u₂ - 1) 0 + ε / 2) ≤
          (lam + 1) * (pdGen lam u₁ + pdGen lam u₂) := by
        calc (lam + 1) * pdGen lam (max ((u₁ : ℝ) + u₂ - 1) 0 + ε / 2)
            ≤ 1 - (max ((u₁ : ℝ) + u₂ - 1) 0 + ε / 2) + 1 / lam := by linarith
          _ ≤ 2 - (u₁ : ℝ) - u₂ - ε / 2 + 1 / lam := by linarith
          _ ≤ 2 - (u₁ : ℝ) - u₂ - 3 * (1 / lam) + 1 / lam := by linarith
          _ = (1 - (u₁ : ℝ) - 1 / lam) + (1 - (u₂ : ℝ) - 1 / lam) := by ring
          _ ≤ (lam + 1) * pdGen lam u₁ + (lam + 1) * pdGen lam u₂ := by linarith
          _ = (lam + 1) * (pdGen lam u₁ + pdGen lam u₂) := by ring
      exact le_of_mul_le_mul_left hmul_le (by linarith)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hw_le)]
  linarith

private theorem pdCopula_symm (lam : ℝ) (u₁ u₂ : unitInterval) :
    pdCopula lam u₁ u₂ = pdCopula lam u₂ u₁ := by
  simp only [pdCopula_apply, or_comm, add_comm]

private theorem rpow_ge_quad_of_one_lt {r s : ℝ} (hr : 1 < r) (hs : 2 ≤ s) :
    ((r - 1) ^ 2 / 16) * s ^ 2 ≤ r ^ s := by
  set δ : ℝ := r - 1
  have hδ_pos : 0 < δ := sub_pos.mpr hr
  set k : ℕ := Nat.floor (s / 2)
  have hk_ge1 : 1 ≤ k := Nat.le_floor (by linarith)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_ge1
  have hk_le : (2 * k : ℝ) ≤ s := by
    have hfl := Nat.floor_le (by linarith : 0 ≤ s / 2)
    linarith
  have hk_ge_quarter : s / 4 ≤ (k : ℝ) := by
    have hlt := Nat.lt_floor_add_one (s / 2)
    have h1_le : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
    linarith
  have hpow_nat : r ^ (2 * k) ≤ r ^ s := by
    rw [← Real.rpow_natCast r (2 * k), Nat.cast_mul, Nat.cast_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le hr.le hk_le
  have hbern : 1 + (k : ℝ) * δ ≤ r ^ k := by
    have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) k
    rwa [show 1 + δ = r by dsimp [δ]; ring] at h
  have hsq : ((k : ℝ) * δ) ^ 2 ≤ r ^ (2 * k) := by
    rw [pow_mul']
    have h0 : 0 ≤ (k : ℝ) * δ := mul_nonneg hk_pos.le hδ_pos.le
    exact pow_le_pow_left₀ h0 (by linarith) 2
  have hq : ((r - 1) ^ 2 / 16) * s ^ 2 ≤ ((k : ℝ) * δ) ^ 2 := by
    have heq : ((r - 1) ^ 2 / 16) * s ^ 2 = ((s / 4) * δ) ^ 2 := by
      dsimp [δ]
      ring
    rw [heq]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) hδ_pos.le)
      (mul_le_mul_of_nonneg_right hk_ge_quarter hδ_pos.le) 2
  exact hq.trans (hsq.trans hpow_nat)

/-- Pointwise convergence of the power-divergence copula `pdCopula lam` to the Fréchet–Hoeffding
upper bound `Copula.frechetUpper` as $\lambda \to -\infty$. -/
theorem tendsto_pdCopula_atBot (u₁ u₂ : unitInterval) :
    Tendsto (fun lam : ℝ ↦ pdCopula lam u₁ u₂) atBot (𝓝 (Copula.frechetUpper u₁ u₂)) := by
  wlog hu : (u₁ : ℝ) ≤ u₂ generalizing u₁ u₂
  · push Not at hu
    have hfun : (fun lam : ℝ ↦ pdCopula lam u₁ u₂) = fun lam : ℝ ↦ pdCopula lam u₂ u₁ :=
      funext fun lam ↦ pdCopula_symm lam u₁ u₂
    have hmin : Copula.frechetUpper u₁ u₂ = Copula.frechetUpper u₂ u₁ := by
      simp only [Copula.frechetUpper_apply, min_comm]
    rw [hfun, hmin]
    exact this u₂ u₁ hu.le
  rcases eq_or_lt_of_le (unitInterval.nonneg u₁) with hu₁0 | hu₁_pos
  · have hu₁' : u₁ = 0 := Subtype.ext hu₁0.symm
    subst hu₁'
    simp
  have hu₂_pos : 0 < (u₂ : ℝ) := hu₁_pos.trans_le hu
  rw [Copula.frechetUpper_apply, min_eq_left hu, Filter.tendsto_iff_forall_eventually_mem]
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  set ε' : ℝ := min (ε / 2) ((u₁ : ℝ) / 2)
  have hε'_pos : 0 < ε' := lt_min (half_pos hε) (half_pos hu₁_pos)
  have hε'_lt : ε' < u₁ := (min_le_right _ _).trans_lt (half_lt_self hu₁_pos)
  have hε'_le : ε' ≤ ε / 2 := min_le_left _ _
  set w : ℝ := (u₁ : ℝ) - ε'
  have hw_pos : 0 < w := sub_pos.mpr hε'_lt
  have hw_lt : w < u₁ := sub_lt_self _ hε'_pos
  have hw_Ioc : w ∈ Set.Ioc (0 : ℝ) 1 := ⟨hw_pos, hw_lt.le.trans u₁.2.2⟩
  set r : ℝ := (u₁ : ℝ) / w
  have hr_gt1 : 1 < r := (one_lt_div hw_pos).mpr hw_lt
  set δ : ℝ := r - 1
  have hδ_pos : 0 < δ := sub_pos.mpr hr_gt1
  set S₀ : ℝ := max 2 (max (6 / δ) (48 / δ ^ 2))
  refine eventually_atBot.mpr ⟨-1 - S₀, fun lam hlam ↦ hball (Metric.mem_ball.mpr ?_)⟩
  have hS₀_ge2 : 2 ≤ S₀ := le_max_left _ _
  set s : ℝ := -(lam + 1)
  have hs_ge : S₀ ≤ s := by
    dsimp [s]
    linarith
  have hs_ge2 : 2 ≤ s := hS₀_ge2.trans hs_ge
  have hlam_lt : lam < -1 := by linarith
  have hlam_0 : lam ≠ 0 := by linarith
  have hlam_neg1 : lam ≠ -1 := hlam_lt.ne
  have hlam_1 : lam + 1 ≠ 0 := by linarith
  have hlam_eq : lam = -1 - s := by
    dsimp [s]
    ring
  have hquad : (δ ^ 2 / 16) * s ^ 2 ≤ r ^ s := rpow_ge_quad_of_one_lt hr_gt1 hs_ge2
  have hquad_lin : 3 * s ≤ (δ ^ 2 / 16) * s ^ 2 := by
    have hs_48 : 48 / δ ^ 2 ≤ s :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hs_ge
    have h48 : 48 ≤ s * δ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hδ_pos)).mp hs_48
    nlinarith
  have hu₁_ge1 : 1 ≤ (u₁ : ℝ) ^ (lam + 1) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu₁_pos u₁.2.2 (by linarith)
  have hu₂_le : (u₂ : ℝ) ^ (lam + 1) ≤ (u₁ : ℝ) ^ (lam + 1) :=
    Real.rpow_le_rpow_of_nonpos hu₁_pos hu (by linarith)
  have hw_pow : w ^ (lam + 1) = (u₁ : ℝ) ^ (lam + 1) * r ^ s := by
    have hw_eq : w = (u₁ : ℝ) * r⁻¹ := by
      dsimp [r]
      field_simp [hw_pos.ne']
    rw [hw_eq, Real.mul_rpow hu₁_pos.le (inv_nonneg.mpr (by linarith : 0 ≤ r)),
      Real.inv_rpow (by linarith : 0 ≤ r), ← Real.rpow_neg (by linarith : 0 ≤ r),
      show -(lam + 1) = s from rfl]
  have hpow_diff : (δ ^ 2 / 16) * s ^ 2 - 2 ≤
      w ^ (lam + 1) - (u₁ : ℝ) ^ (lam + 1) - (u₂ : ℝ) ^ (lam + 1) := by
    have hr_sub : 0 ≤ r ^ s - 2 := by
      have hs_6 : 6 / δ ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs_ge
      have h6 : 6 ≤ s * δ := (div_le_iff₀ hδ_pos).mp hs_6
      have hsq : 36 ≤ s ^ 2 * δ ^ 2 := by nlinarith
      linarith
    calc (δ ^ 2 / 16) * s ^ 2 - 2
        ≤ r ^ s - 2 := sub_le_sub_right hquad 2
      _ = 1 * (r ^ s - 2) := by ring
      _ ≤ (u₁ : ℝ) ^ (lam + 1) * (r ^ s - 2) :=
          mul_le_mul_of_nonneg_right hu₁_ge1 hr_sub
      _ = (u₁ : ℝ) ^ (lam + 1) * r ^ s - 2 * (u₁ : ℝ) ^ (lam + 1) := by ring
      _ ≤ w ^ (lam + 1) - (u₁ : ℝ) ^ (lam + 1) - (u₂ : ℝ) ^ (lam + 1) := by
          rw [hw_pow]
          linarith
  have hmul_pos : 0 < lam * (lam + 1) :=
    mul_pos_of_neg_of_neg (by linarith : lam < 0) (by linarith : lam + 1 < 0)
  have hgen_diff : lam * (lam + 1) * (pdGen lam w - (pdGen lam u₁ + pdGen lam u₂)) =
      (w ^ (lam + 1) - (u₁ : ℝ) ^ (lam + 1) - (u₂ : ℝ) ^ (lam + 1)) +
        1 - ((u₁ : ℝ) + u₂ - w - 1) * s := by
    rw [pdGen_of_ne hlam_0 hlam_neg1 w, pdGen_of_ne hlam_0 hlam_neg1 u₁,
      pdGen_of_ne hlam_0 hlam_neg1 u₂]
    have hcancel : lam * (lam + 1) *
        ((w ^ (lam + 1) - w + lam * (1 - w)) / (lam * (lam + 1)) -
          (((u₁ : ℝ) ^ (lam + 1) - u₁ + lam * (1 - u₁)) / (lam * (lam + 1)) +
            ((u₂ : ℝ) ^ (lam + 1) - u₂ + lam * (1 - u₂)) / (lam * (lam + 1)))) =
        w ^ (lam + 1) - (u₁ : ℝ) ^ (lam + 1) - (u₂ : ℝ) ^ (lam + 1) +
          ((u₁ : ℝ) + u₂ - w) + lam * ((u₁ : ℝ) + u₂ - w - 1) := by
      field_simp [hlam_0, hlam_1]
      ring
    rw [hcancel, hlam_eq]
    ring
  have hA_le : ((u₁ : ℝ) + u₂ - w - 1) * s ≤ 2 * s := by
    have hA : (u₁ : ℝ) + u₂ - w - 1 ≤ 2 := by
      linarith [u₁.2.2, u₂.2.2]
    exact mul_le_mul_of_nonneg_right hA (by linarith)
  have hgen_le : pdGen lam u₁ + pdGen lam u₂ ≤ pdGen lam w := by
    have hprod_nn : 0 ≤ lam * (lam + 1) * (pdGen lam w - (pdGen lam u₁ + pdGen lam u₂)) := by
      rw [hgen_diff]
      have h1 : (δ ^ 2 / 16) * s ^ 2 - 2 + 1 - 2 * s ≤
          (w ^ (lam + 1) - (u₁ : ℝ) ^ (lam + 1) - (u₂ : ℝ) ^ (lam + 1)) +
            1 - ((u₁ : ℝ) + u₂ - w - 1) * s := by linarith [hpow_diff, hA_le]
      linarith [hquad_lin, h1]
    have hdiff_nn : 0 ≤ pdGen lam w - (pdGen lam u₁ + pdGen lam u₂) :=
      nonneg_of_mul_nonneg_right hprod_nn hmul_pos
    linarith
  have hlower : w ≤ pdCopula lam u₁ u₂ := by
    rw [pdCopula_apply_of_pos lam hu₁_pos hu₂_pos, ← pdPseudoInv_pdGen hw_Ioc]
    exact antitoneOn_pdPseudoInv lam
      (add_nonneg (pdGen_nonneg lam hu₁_pos) (pdGen_nonneg lam hu₂_pos))
      (pdGen_nonneg lam hw_pos) hgen_le
  have hle : (pdCopula lam u₁ u₂ : ℝ) ≤ u₁ :=
    ((pdCopula lam).le_frechetUpper u₁ u₂).trans (min_le_left _ _)
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
  dsimp [w] at hlower
  linarith

/-- Limiting Fréchet–Hoeffding bounds for power-divergence copulas:
pointwise convergence to `Copula.frechetLower` as $\lambda \to \infty$ and to
`Copula.frechetUpper` as $\lambda \to -\infty$. -/
theorem prop_FHLB_and_FHUB :
    (∀ u₁ u₂ : unitInterval,
      Tendsto (fun lam : ℝ ↦ pdCopula lam u₁ u₂) atTop (𝓝 (Copula.frechetLower u₁ u₂))) ∧
    (∀ u₁ u₂ : unitInterval,
      Tendsto (fun lam : ℝ ↦ pdCopula lam u₁ u₂) atBot (𝓝 (Copula.frechetUpper u₁ u₂))) :=
  ⟨tendsto_pdCopula_atTop, tendsto_pdCopula_atBot⟩

end Papers.arxiv_2510_06177
