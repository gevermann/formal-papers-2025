module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yu. Sachkov, "Families of Lorentzian problems on the Heisenberg group", arXiv:2511.19140
(2025-11-24), https://arxiv.org/abs/2511.19140. Original paper copyright (c) 2025 the author(s),
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2511_19140/README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2511_19140.FirstAttainable
public import Papers.arxiv_2511_19140.FirstExtremals

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Zero-Epsilon Limit of the First Lorentzian Family to the Sub-Lorentzian Problem

Formalization of Section 2.10 ("Convergence of the problem as `ε → 0`") of Yu. Sachkov,
*Families of Lorentzian problems on the Heisenberg group* (`arXiv:2511.19140`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Sub-Lorentzian limit system `P₀` and future cones**: `subLorentzControlSet`,
  `firstFutureCone`, `subLorentzFutureCone`, pointwise convergence of the control field
  `tendsto_heisControlField_zero`, and **Proposition 5** (`firstFutureCone_mono`,
  `subLorentzFutureCone_subset_firstFutureCone`, `tendsto_indicator_firstFutureCone`).
- **Attainable-set monotonicity and indicator limit**: `subLorentzBoundaryProfile`,
  `subLorentzAttainableSet`, **Lemma 2 (`lem:Ae1e2`)** (`firstInvariantDomain_mono`,
  `firstAttainableSet_mono`), and **Theorem 10 (`lim`)**
  (`tendsto_indicator_firstInvariantDomain`, `tendsto_indicator_firstAttainableSet`).
- **Exponential map convergence**: `subLorentzExp`, coordinate transfer `(transferTheta,
  transferPhi)`, and **Theorem 11 (`th:Expe`)** (`tendsto_firstExp_transfer`).
- **Kuratowski lower semicontinuity of spheres**: `firstExpSphere`, `subLorentzSphere`,
  `kuratowskiLiminf`, `IsKuratowskiLowerSemicontinuous`, and **Theorem 12 (`th:Se`)**
  (`tendsto_firstExp_sphere`, `kuratowskiLowerSemicontinuous_firstExpSphere`).

## Main declarations

- `Papers.arxiv_2511_19140.firstFutureCone_mono`,
  `Papers.arxiv_2511_19140.tendsto_indicator_firstFutureCone`: Proposition 5.
- `Papers.arxiv_2511_19140.firstInvariantDomain_mono`,
  `Papers.arxiv_2511_19140.firstAttainableSet_mono`: Lemma 2 (`lem:Ae1e2`).
- `Papers.arxiv_2511_19140.tendsto_indicator_firstInvariantDomain`,
  `Papers.arxiv_2511_19140.tendsto_indicator_firstAttainableSet`: Theorem 10 (`lim`).
- `Papers.arxiv_2511_19140.subLorentzExp`, `Papers.arxiv_2511_19140.transferTheta`,
  `Papers.arxiv_2511_19140.transferPhi`, `Papers.arxiv_2511_19140.tendsto_firstExp_transfer`:
  Theorem 11 (`th:Expe`).
- `Papers.arxiv_2511_19140.firstExpSphere`, `Papers.arxiv_2511_19140.subLorentzSphere`,
  `Papers.arxiv_2511_19140.kuratowskiLiminf`,
  `Papers.arxiv_2511_19140.IsKuratowskiLowerSemicontinuous`,
  `Papers.arxiv_2511_19140.tendsto_firstExp_sphere`,
  `Papers.arxiv_2511_19140.kuratowskiLowerSemicontinuous_firstSphere`: Theorem 12 (`th:Se`).

## Source correspondence

- `lor_heis2.tex` (`arXiv:2511.19140`, Section 2.10):
  Proposition 5, Lemma 2, Theorem 10, Theorem 11, and Theorem 12.

## Formalization Notes

- In `lor_heis2.tex` line 743, the third coordinate of `Exp_0` in the curved case `c ≠ 0` is
  printed with a typographical `=` sign as `z = (\sinh ct = ct)/(2 c^2)` instead of
  `z = (\sinh ct - ct)/(2 c^2)`; `subLorentzExp` uses the true formula.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace Papers.arxiv_2511_19140

/-! ### 1. Control System and Future Cones (`Proposition 5`, Section 2.10.1) -/

/-- Control set `U₀ = {(u₁, u₂, 0) | |u₂| ≤ u₁}` of the sub-Lorentzian limit problem `P₀`. -/
def subLorentzControlSet : Set HeisVec :=
  {u | |u.2.1| ≤ u.1 ∧ u.2.2 = 0}

lemma subLorentzControlSet_def :
    subLorentzControlSet = {u | |u.2.1| ≤ u.1 ∧ u.2.2 = 0} := by
  unfold subLorentzControlSet; rfl

@[simp] lemma mem_subLorentzControlSet_iff {u : HeisVec} :
    u ∈ subLorentzControlSet ↔ |u.2.1| ≤ u.1 ∧ u.2.2 = 0 := by
  unfold subLorentzControlSet; rfl

/-- Future tangent cone `C_ε = {v ∈ T_{q₀}M | v₂² + v₃² / ε² ≤ v₁², 0 ≤ v₁}` (`ε > 0`) of
problem `P_ε`. -/
def firstFutureCone (ε : ℝ) : Set HeisVec :=
  {v | v.2.1 ^ 2 + v.2.2 ^ 2 / ε ^ 2 ≤ v.1 ^ 2 ∧ 0 ≤ v.1}

lemma firstFutureCone_def (ε : ℝ) :
    firstFutureCone ε = {v | v.2.1 ^ 2 + v.2.2 ^ 2 / ε ^ 2 ≤ v.1 ^ 2 ∧ 0 ≤ v.1} := by
  unfold firstFutureCone; rfl

@[simp] lemma mem_firstFutureCone_iff {ε : ℝ} {v : HeisVec} :
    v ∈ firstFutureCone ε ↔ v.2.1 ^ 2 + v.2.2 ^ 2 / ε ^ 2 ≤ v.1 ^ 2 ∧ 0 ≤ v.1 := by
  unfold firstFutureCone; rfl

/-- Future tangent cone `C₀ = {v ∈ T_{q₀}M | v₂² ≤ v₁², 0 ≤ v₁, v₃ = 0}` of the limit
sub-Lorentzian problem `P₀`. -/
def subLorentzFutureCone : Set HeisVec :=
  {v | v.2.1 ^ 2 ≤ v.1 ^ 2 ∧ 0 ≤ v.1 ∧ v.2.2 = 0}

lemma subLorentzFutureCone_def :
    subLorentzFutureCone = {v | v.2.1 ^ 2 ≤ v.1 ^ 2 ∧ 0 ≤ v.1 ∧ v.2.2 = 0} := by
  unfold subLorentzFutureCone; rfl

@[simp] lemma mem_subLorentzFutureCone_iff {v : HeisVec} :
    v ∈ subLorentzFutureCone ↔ v.2.1 ^ 2 ≤ v.1 ^ 2 ∧ 0 ≤ v.1 ∧ v.2.2 = 0 := by
  unfold subLorentzFutureCone; rfl

/-- Pointwise convergence of the control vector field as `ε → 0` (`lor_heis2.tex`, line 648). -/
theorem tendsto_heisControlField_zero (q u : HeisVec) :
    Tendsto (fun ε ↦ heisControlField ε q u) (𝓝 0)
      (𝓝 (u.1 • heisX₁ q + u.2.1 • heisX₂ q)) := by
  have h1 : Tendsto (fun ε : ℝ ↦ (u.1, u.2.1, -(q.2.1 / 2) * u.1 + q.1 / 2 * u.2.1 + ε * u.2.2))
      (𝓝 0) (𝓝 (u.1, u.2.1, -(q.2.1 / 2) * u.1 + q.1 / 2 * u.2.1 + 0 * u.2.2)) :=
    (by fun_prop : Continuous fun ε : ℝ ↦
      (u.1, u.2.1, -(q.2.1 / 2) * u.1 + q.1 / 2 * u.2.1 + ε * u.2.2)).tendsto 0
  have heq : (fun ε : ℝ ↦ heisControlField ε q u) =
      fun ε : ℝ ↦ (u.1, u.2.1, -(q.2.1 / 2) * u.1 + q.1 / 2 * u.2.1 + ε * u.2.2) := by
    funext ε; rw [heisControlField_eq]
  rw [heq]
  convert h1 using 2
  ext
  · simp [heisX₁_apply, heisX₂_apply]
  · simp [heisX₁_apply, heisX₂_apply]
  · simp [heisX₁_apply, heisX₂_apply]; ring

/-- **Proposition 5(1)** (`lor_heis2.tex`, line 662): monotonicity `C_{ε₁} ⊆ C_{ε₂}` for
`0 < ε₁ ≤ ε₂`. -/
theorem firstFutureCone_mono {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (h : ε₁ ≤ ε₂) :
    firstFutureCone ε₁ ⊆ firstFutureCone ε₂ := by
  intro v hv
  rw [mem_firstFutureCone_iff] at hv ⊢
  refine ⟨?_, hv.2⟩
  have hsq : ε₁ ^ 2 ≤ ε₂ ^ 2 := sq_le_sq.mpr (by
    rw [abs_of_pos hε₁, abs_of_pos (hε₁.trans_le h)]; exact h)
  have hdiv : v.2.2 ^ 2 / ε₂ ^ 2 ≤ v.2.2 ^ 2 / ε₁ ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hε₁) hsq
  linarith

/-- Inclusion `C₀ ⊆ C_ε` for every `ε > 0`. -/
theorem subLorentzFutureCone_subset_firstFutureCone {ε : ℝ} (_hε : 0 < ε) :
    subLorentzFutureCone ⊆ firstFutureCone ε := by
  intro v hv
  rw [mem_subLorentzFutureCone_iff] at hv
  rw [mem_firstFutureCone_iff]
  rcases hv with ⟨hsq, hv1, hv3⟩
  rw [hv3]; norm_num; exact ⟨hsq, hv1⟩

/-- **Proposition 5(2)** (`lor_heis2.tex`, line 664): pointwise convergence of characteristic
functions `lim_{ε → 0⁺} χ_{C_ε}(v) = χ_{C₀}(v)`. -/
theorem tendsto_indicator_firstFutureCone (v : HeisVec) :
    Tendsto (fun ε ↦ Set.indicator (firstFutureCone ε) (fun _ ↦ (1 : ℝ)) v) (𝓝[>] 0)
      (𝓝 (Set.indicator subLorentzFutureCone (fun _ ↦ (1 : ℝ)) v)) := by
  by_cases hv : v ∈ subLorentzFutureCone
  · rw [Set.indicator_of_mem hv]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (Set.indicator_of_mem (subLorentzFutureCone_subset_firstFutureCone hε hv)
      (fun _ ↦ (1 : ℝ))).symm
  · rw [Set.indicator_of_notMem hv]
    by_cases hv3 : v.2.2 = 0
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε _
      symm
      refine Set.indicator_of_notMem (fun hmem ↦ hv ?_) _
      rw [mem_firstFutureCone_iff, hv3] at hmem
      norm_num at hmem
      exact mem_subLorentzFutureCone_iff.mpr ⟨hmem.1, hmem.2, hv3⟩
    · let ε₁ : ℝ := |v.2.2| / (|v.1| + 1)
      have hε₁ : 0 < ε₁ := div_pos (abs_pos.mpr hv3) (by positivity)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hε₁] with ε hε
      symm
      refine Set.indicator_of_notMem (fun hmem ↦ ?_) _
      rw [mem_firstFutureCone_iff] at hmem
      have hlt1 : ε * (|v.1| + 1) < |v.2.2| := (lt_div_iff₀ (by positivity)).mp hε.2
      have hv1_lt : |v.1| < |v.2.2| / ε := by
        rw [lt_div_iff₀ hε.1]
        have hposε : 0 < ε := hε.1
        nlinarith [abs_nonneg v.1]
      have hsq_lt : v.1 ^ 2 < v.2.2 ^ 2 / ε ^ 2 := by
        rw [← sq_abs v.1, ← sq_abs v.2.2, ← div_pow]
        exact sq_lt_sq.mpr (by
          rw [abs_of_nonneg (abs_nonneg _), abs_of_pos (div_pos (abs_pos.mpr hv3) hε.1)]
          exact hv1_lt)
      linarith [sq_nonneg v.2.1]

/-! ### 2. Attainable-Set Monotonicity and Indicator Convergence (`Lemma 2`, `Theorem 10`) -/

/-- Boundary height profile `φ₀(x, y) = (x² - y²) / 4` of the sub-Lorentzian limit problem `P₀`
(`lor_heis2.tex`, eq. line 697). -/
def subLorentzBoundaryProfile (x y : ℝ) : ℝ :=
  (x ^ 2 - y ^ 2) / 4

lemma subLorentzBoundaryProfile_def (x y : ℝ) :
    subLorentzBoundaryProfile x y = (x ^ 2 - y ^ 2) / 4 := by
  unfold subLorentzBoundaryProfile; rfl

@[simp] lemma subLorentzBoundaryProfile_apply (x y : ℝ) :
    subLorentzBoundaryProfile x y = (x ^ 2 - y ^ 2) / 4 := by
  unfold subLorentzBoundaryProfile; rfl

/-- Attainable set `𝒜₀ = {(x, y, z) ∈ M | |y| ≤ x ∧ |z| ≤ (x² - y²) / 4}` of the sub-Lorentzian
limit problem `P₀` (`lor_heis2.tex`, eq. line 687 / line 701). -/
def subLorentzAttainableSet : Set HeisVec :=
  {q | |q.2.1| ≤ q.1 ∧ |q.2.2| ≤ subLorentzBoundaryProfile q.1 q.2.1}

lemma subLorentzAttainableSet_def :
    subLorentzAttainableSet =
      {q | |q.2.1| ≤ q.1 ∧ |q.2.2| ≤ subLorentzBoundaryProfile q.1 q.2.1} := by
  unfold subLorentzAttainableSet; rfl

@[simp] lemma mem_subLorentzAttainableSet_iff {q : HeisVec} :
    q ∈ subLorentzAttainableSet ↔
      |q.2.1| ≤ q.1 ∧ |q.2.2| ≤ subLorentzBoundaryProfile q.1 q.2.1 := by
  unfold subLorentzAttainableSet; rfl

private lemma sinh_add_self_gt_cosh_sub_one {r : ℝ} (hr : 0 < r) :
    Real.cosh r - 1 < Real.sinh r + r := by
  let g : ℝ → ℝ := fun x ↦ (Real.sinh x + x) - (Real.cosh x - 1)
  have hg : StrictMonoOn g (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (by dsimp [g]; fun_prop) fun x _ ↦ by
      have hd : HasDerivAt g ((Real.cosh x + 1) - Real.sinh x) x :=
        ((Real.hasDerivAt_sinh x).add (hasDerivAt_id x)).sub
          ((Real.hasDerivAt_cosh x).sub_const 1)
      rw [hd.deriv, Real.cosh_eq, Real.sinh_eq]
      have := Real.exp_pos (-x); linarith
  have hg0 : g 0 = 0 := by simp [g]
  have hlt := hg (by simp : (0 : ℝ) ∈ Ici 0) hr.le hr
  dsimp [g] at hlt; linarith

private lemma sinh_add_self_div_cosh_sub_one_strictAnti :
    StrictAntiOn (fun r ↦ (Real.sinh r + r) / (Real.cosh r - 1)) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ fun r hr ↦ ?_
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦ ?_
    rw [mem_Ioi] at hr
    exact sub_ne_zero.mpr (Real.one_lt_cosh.mpr (ne_of_gt hr)).ne'
  · rw [interior_Ioi, mem_Ioi] at hr
    have hden_pos : 0 < Real.cosh r - 1 := sub_pos.mpr (Real.one_lt_cosh.mpr (ne_of_gt hr))
    have hd : HasDerivAt (fun x ↦ (Real.sinh x + x) / (Real.cosh x - 1))
        (((Real.cosh r + 1) * (Real.cosh r - 1) - (Real.sinh r + r) * Real.sinh r) /
          (Real.cosh r - 1) ^ 2) r :=
      (((Real.hasDerivAt_sinh r).add (hasDerivAt_id r)).div
        ((Real.hasDerivAt_cosh r).sub_const 1) hden_pos.ne')
    rw [hd.deriv]
    refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hden_pos)
    have hch := Real.cosh_sq_sub_sinh_sq r
    have hpos : 0 < r * Real.sinh r := mul_pos hr (Real.sinh_pos_iff.mpr hr)
    linarith [show (Real.cosh r + 1) * (Real.cosh r - 1) - (Real.sinh r + r) * Real.sinh r =
      (Real.cosh r ^ 2 - Real.sinh r ^ 2 - 1) - r * Real.sinh r by ring]

private lemma tendsto_sinh_add_self_div_cosh_sub_one_atTop :
    Tendsto (fun r ↦ (Real.sinh r + r) / (Real.cosh r - 1)) atTop (𝓝 1) := by
  have heq : (fun r ↦ (Real.sinh r + r) / (Real.cosh r - 1)) =
      fun r ↦ (1 - Real.exp (-2 * r) + 2 * r * Real.exp (-r)) /
        (1 + Real.exp (-2 * r) - 2 * Real.exp (-r)) := by
    funext r
    rw [Real.sinh_eq, Real.cosh_eq]
    have hexp_ne : Real.exp r ≠ 0 := Real.exp_ne_zero r
    have h1 : Real.exp (-r) = (Real.exp r)⁻¹ := Real.exp_neg r
    have h2 : Real.exp (-2 * r) = (Real.exp r)⁻¹ ^ 2 := by
      rw [show -2 * r = -(r + r) by ring, Real.exp_neg, Real.exp_add]; ring
    rw [h1, h2]; field_simp [hexp_ne]
  rw [heq]
  have h_e2 : Tendsto (fun r : ℝ ↦ Real.exp (-2 * r)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have h_e1 : Tendsto (fun r : ℝ ↦ Real.exp (-r)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have h_re : Tendsto (fun r : ℝ ↦ r * Real.exp (-r)) atTop (𝓝 0) := by
    simpa [mul_comm] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hnum : Tendsto (fun r : ℝ ↦ 1 - Real.exp (-2 * r) + 2 * r * Real.exp (-r))
      atTop (𝓝 (1 - 0 + 2 * 0)) := by
    simpa [mul_assoc] using (tendsto_const_nhds.sub h_e2).add (h_re.const_mul 2)
  have hden : Tendsto (fun r : ℝ ↦ 1 + Real.exp (-2 * r) - 2 * Real.exp (-r))
      atTop (𝓝 (1 + 0 - 2 * 0)) :=
    (tendsto_const_nhds.add h_e2).sub (h_e1.const_mul 2)
  convert hnum.div hden (by norm_num) using 1
  norm_num

private lemma firstBoundaryProfile_eq_half_mul_ratio {ε x y : ℝ} (hε : 0 < ε) (hxy : |y| < x) :
    firstBoundaryProfile ε x y =
      subLorentzBoundaryProfile x y *
        (let r := Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1)
         (Real.sinh r + r) / (Real.cosh r - 1)) := by
  have harc_ge : 1 ≤ (x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1 := one_le_radialArg (ε := ε) hxy.le
  have harc_gt : 1 < (x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1 :=
    (one_lt_radialArg_iff hε hxy.le).mpr hxy
  have hch : Real.cosh (Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1)) =
      (x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1 := Real.cosh_arcosh harc_ge
  have hden_ne : Real.cosh (Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1)) - 1 ≠ 0 :=
    sub_ne_zero.mpr (Real.one_lt_cosh.mpr (Real.arcosh_pos harc_gt).ne').ne'
  rw [firstBoundaryProfile_def, subLorentzBoundaryProfile_def]
  dsimp only
  rw [hch]
  have hsub : (x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1 - 1 = (x ^ 2 - y ^ 2) / (2 * ε ^ 2) := by ring
  rw [hsub]
  have hnum_ne : x ^ 2 - y ^ 2 ≠ 0 := by
    rw [← sq_abs y]
    have h1 : 0 < x - |y| := sub_pos.mpr hxy
    have h2 : 0 < x + |y| := by linarith [abs_nonneg y]
    nlinarith
  field_simp [hε.ne', hnum_ne]; ring

/-- Strict profile dominance `φ₀(x, y) < φ_ε(x, y)` for `|y| < x` and `ε > 0`
(`lor_heis2.tex`, line 703). -/
theorem subLorentzBoundaryProfile_lt_firstBoundaryProfile {ε x y : ℝ} (hε : 0 < ε) (hxy : |y| < x) :
    subLorentzBoundaryProfile x y < firstBoundaryProfile ε x y := by
  have harc_gt : 1 < (x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1 :=
    (one_lt_radialArg_iff hε hxy.le).mpr hxy
  have hr_pos : 0 < Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1) := Real.arcosh_pos harc_gt
  have hden_pos : 0 < Real.cosh (Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1)) - 1 :=
    sub_pos.mpr (Real.one_lt_cosh.mpr hr_pos.ne')
  have hrat_gt : 1 <
      (let r := Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1)
       (Real.sinh r + r) / (Real.cosh r - 1)) := by
    dsimp only; rw [one_lt_div hden_pos]; exact sinh_add_self_gt_cosh_sub_one hr_pos
  have h0_pos : 0 < subLorentzBoundaryProfile x y := by
    rw [subLorentzBoundaryProfile_def, ← sq_abs y]
    have h1 : 0 < x - |y| := sub_pos.mpr hxy
    have h2 : 0 < x + |y| := by linarith [abs_nonneg y]
    nlinarith
  rw [firstBoundaryProfile_eq_half_mul_ratio hε hxy]
  nlinarith

/-- Strict profile monotonicity `φ_{ε₁}(x, y) < φ_{ε₂}(x, y)` for `|y| < x` and `0 < ε₁ < ε₂`
(`lor_heis2.tex`, line 705). -/
theorem firstBoundaryProfile_strictMono_eps {ε₁ ε₂ x y : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ < ε₂)
    (hxy : |y| < x) :
    firstBoundaryProfile ε₁ x y < firstBoundaryProfile ε₂ x y := by
  have hε₂ : 0 < ε₂ := hε₁.trans hε
  have harc₂_gt : 1 < (x ^ 2 - y ^ 2) / (2 * ε₂ ^ 2) + 1 :=
    (one_lt_radialArg_iff hε₂ hxy.le).mpr hxy
  have hnum_pos : 0 < x ^ 2 - y ^ 2 := by
    rw [← sq_abs y]; have h1 : 0 < x - |y| := sub_pos.mpr hxy
    have h2 : 0 < x + |y| := by linarith [abs_nonneg y]
    nlinarith
  have harg_lt : (x ^ 2 - y ^ 2) / (2 * ε₂ ^ 2) + 1 < (x ^ 2 - y ^ 2) / (2 * ε₁ ^ 2) + 1 := by
    gcongr
  have hr₂_pos : 0 < Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε₂ ^ 2) + 1) := Real.arcosh_pos harc₂_gt
  have hr_lt : Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε₂ ^ 2) + 1) <
      Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε₁ ^ 2) + 1) :=
    Real.strictMonoOn_arcosh (by positivity : (0 : ℝ) < _) (by positivity : (0 : ℝ) < _) harg_lt
  have hrat_lt := sinh_add_self_div_cosh_sub_one_strictAnti hr₂_pos (hr₂_pos.trans hr_lt) hr_lt
  have h0_pos : 0 < subLorentzBoundaryProfile x y := by
    rw [subLorentzBoundaryProfile_def]; linarith
  rw [firstBoundaryProfile_eq_half_mul_ratio hε₁ hxy,
    firstBoundaryProfile_eq_half_mul_ratio hε₂ hxy]
  exact mul_lt_mul_of_pos_left hrat_lt h0_pos

/-- Pointwise convergence `lim_{ε → 0⁺} φ_ε(x, y) = φ₀(x, y)` for `|y| ≤ x`
(`lor_heis2.tex`, line 725). -/
theorem tendsto_firstBoundaryProfile_zero {x y : ℝ} (hxy : |y| ≤ x) :
    Tendsto (fun ε ↦ firstBoundaryProfile ε x y) (𝓝[>] 0)
      (𝓝 (subLorentzBoundaryProfile x y)) := by
  rcases hxy.eq_or_lt with heq | hlt
  · have h0 : ∀ ε : ℝ, firstBoundaryProfile ε x y = 0 := fun ε ↦ by
      rw [← heq]; exact firstBoundaryProfile_self_eq_zero ε y
    have h0' : subLorentzBoundaryProfile x y = 0 := by
      rw [← heq, subLorentzBoundaryProfile_def, sq_abs]; ring
    simp_rw [h0, h0']; exact tendsto_const_nhds
  · have hnum_pos : 0 < x ^ 2 - y ^ 2 := by
      rw [← sq_abs y]; have h1 : 0 < x - |y| := sub_pos.mpr hlt
      have h2 : 0 < x + |y| := by linarith [abs_nonneg y]
      nlinarith
    have h_div_top : Tendsto (fun ε : ℝ ↦ (x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1) (𝓝[>] 0) atTop := by
      have h_eps2 : Tendsto (fun ε : ℝ ↦ 2 * ε ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have h0 : Tendsto (fun ε : ℝ ↦ 2 * ε ^ 2) (𝓝[>] 0) (𝓝 (2 * 0 ^ 2)) :=
            (by fun_prop : Continuous fun ε : ℝ ↦ 2 * ε ^ 2).tendsto 0 |>.mono_left
              (nhdsWithin_le_nhds)
          simpa using h0
        · filter_upwards [self_mem_nhdsWithin] with ε hε; exact mul_pos two_pos (sq_pos_of_pos hε)
      have h_inv : Tendsto (fun ε : ℝ ↦ (x ^ 2 - y ^ 2) * (2 * ε ^ 2)⁻¹) (𝓝[>] 0) atTop :=
        Tendsto.const_mul_atTop hnum_pos (tendsto_inv_nhdsGT_zero.comp h_eps2)
      have h_div : Tendsto (fun ε : ℝ ↦ (x ^ 2 - y ^ 2) / (2 * ε ^ 2)) (𝓝[>] 0) atTop := by
        simpa only [div_eq_mul_inv] using h_inv
      exact h_div.atTop_add tendsto_const_nhds
    have h_r_top : Tendsto (fun ε : ℝ ↦ Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1))
        (𝓝[>] 0) atTop :=
      Real.tendsto_arcosh_atTop.comp h_div_top
    have h_rat : Tendsto (fun ε : ℝ ↦
        (let r := Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1)
         (Real.sinh r + r) / (Real.cosh r - 1))) (𝓝[>] 0) (𝓝 1) :=
      tendsto_sinh_add_self_div_cosh_sub_one_atTop.comp h_r_top
    have h_mul : Tendsto (fun ε : ℝ ↦ subLorentzBoundaryProfile x y *
        (let r := Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1)
         (Real.sinh r + r) / (Real.cosh r - 1))) (𝓝[>] 0)
        (𝓝 (subLorentzBoundaryProfile x y * 1)) :=
      h_rat.const_mul _
    rw [mul_one] at h_mul
    refine h_mul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (firstBoundaryProfile_eq_half_mul_ratio hε hlt).symm

/-- Inclusion `𝒜₀ ⊆ D_ε` for every `ε > 0` (`lor_heis2.tex`, line 703). -/
theorem subLorentzAttainableSet_subset_firstInvariantDomain {ε : ℝ} (hε : 0 < ε) :
    subLorentzAttainableSet ⊆ firstInvariantDomain ε := by
  intro q hq
  rw [mem_subLorentzAttainableSet_iff] at hq
  rw [mem_firstInvariantDomain_iff]
  refine ⟨hq.1, ?_⟩
  rcases hq.1.eq_or_lt with heq | hlt
  · rw [← heq, subLorentzBoundaryProfile_def, sq_abs] at hq
    rw [← heq, firstBoundaryProfile_self_eq_zero]
    linarith [hq.2]
  · exact hq.2.trans (subLorentzBoundaryProfile_lt_firstBoundaryProfile hε hlt).le

/-- Monotonicity `D_{ε₁} ⊆ D_{ε₂}` for `0 < ε₁ ≤ ε₂` (`Lemma 2`, `lor_heis2.tex`, line 705). -/
theorem firstInvariantDomain_mono {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (h : ε₁ ≤ ε₂) :
    firstInvariantDomain ε₁ ⊆ firstInvariantDomain ε₂ := by
  rcases h.eq_or_lt with rfl | hlt
  · exact Subset.rfl
  · intro q hq
    rw [mem_firstInvariantDomain_iff] at hq ⊢
    refine ⟨hq.1, ?_⟩
    rcases hq.1.eq_or_lt with heq | hxy
    · rw [← heq, firstBoundaryProfile_self_eq_zero] at hq ⊢; exact hq.2
    · exact hq.2.trans (firstBoundaryProfile_strictMono_eps hε₁ hlt hxy).le

/-- **Lemma 2 (`lem:Ae1e2`)**: monotonicity `𝒜_{ε₁} ⊆ 𝒜_{ε₂}` for `0 < ε₁ ≤ ε₂`. -/
theorem firstAttainableSet_mono {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (h : ε₁ ≤ ε₂) :
    firstAttainableSet ε₁ ⊆ firstAttainableSet ε₂ := by
  rw [firstAttainableSet_eq_domain hε₁, firstAttainableSet_eq_domain (hε₁.trans_le h)]
  exact firstInvariantDomain_mono hε₁ h

/-- Pointwise convergence of characteristic functions `lim_{ε → 0⁺} χ_{D_ε}(q) = χ_{𝒜₀}(q)`
(`Theorem 10`, `lor_heis2.tex`, line 717). -/
theorem tendsto_indicator_firstInvariantDomain (q : HeisVec) :
    Tendsto (fun ε ↦ Set.indicator (firstInvariantDomain ε) (fun _ ↦ (1 : ℝ)) q) (𝓝[>] 0)
      (𝓝 (Set.indicator subLorentzAttainableSet (fun _ ↦ (1 : ℝ)) q)) := by
  by_cases hq : q ∈ subLorentzAttainableSet
  · rw [Set.indicator_of_mem hq]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (Set.indicator_of_mem (subLorentzAttainableSet_subset_firstInvariantDomain hε hq)
      (fun _ ↦ (1 : ℝ))).symm
  · rw [Set.indicator_of_notMem hq]
    by_cases hxy : |q.2.1| ≤ q.1
    · have hgt : subLorentzBoundaryProfile q.1 q.2.1 < |q.2.2| := by
        by_contra hle; exact hq (mem_subLorentzAttainableSet_iff.mpr ⟨hxy, not_lt.mp hle⟩)
      have ht := tendsto_firstBoundaryProfile_zero hxy
      have hev_lt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), firstBoundaryProfile ε q.1 q.2.1 < |q.2.2| :=
        ht.eventually (gt_mem_nhds hgt)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev_lt] with ε hε
      symm
      exact Set.indicator_of_notMem (fun hmem ↦
        not_le_of_gt hε (mem_firstInvariantDomain_iff.mp hmem).2) _
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε _
      symm
      exact Set.indicator_of_notMem (fun hmem ↦
        hxy (mem_firstInvariantDomain_iff.mp hmem).1) _

/-- **Theorem 10 (`lim`)**: pointwise convergence `lim_{ε → 0⁺} χ_{𝒜_ε}(q) = χ_{𝒜₀}(q)`. -/
theorem tendsto_indicator_firstAttainableSet (q : HeisVec) :
    Tendsto (fun ε ↦ Set.indicator (firstAttainableSet ε) (fun _ ↦ (1 : ℝ)) q) (𝓝[>] 0)
      (𝓝 (Set.indicator subLorentzAttainableSet (fun _ ↦ (1 : ℝ)) q)) := by
  refine (tendsto_indicator_firstInvariantDomain q).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [firstAttainableSet_eq_domain hε]

/-! ### 3. Exponential Mapping Convergence (`Theorem 11`, Section 2.10.3) -/

/-- Exponential mapping `Exp₀(ψ, c, t)` of the sub-Lorentzian limit problem `P₀`
(`lor_heis2.tex`, lines 738–744). -/
def subLorentzExp (ψ c t : ℝ) : HeisVec :=
  if c = 0 then
    (t * Real.cosh ψ, t * Real.sinh ψ, 0)
  else
    ((Real.sinh (ψ + c * t) - Real.sinh ψ) / c,
     (Real.cosh (ψ + c * t) - Real.cosh ψ) / c,
     (Real.sinh (c * t) - c * t) / (2 * c ^ 2))

lemma subLorentzExp_def (ψ c t : ℝ) :
    subLorentzExp ψ c t =
      if c = 0 then
        (t * Real.cosh ψ, t * Real.sinh ψ, 0)
      else
        ((Real.sinh (ψ + c * t) - Real.sinh ψ) / c,
         (Real.cosh (ψ + c * t) - Real.cosh ψ) / c,
         (Real.sinh (c * t) - c * t) / (2 * c ^ 2)) := by
  unfold subLorentzExp; rfl

@[simp] lemma subLorentzExp_zero_right (ψ t : ℝ) :
    subLorentzExp ψ 0 t = (t * Real.cosh ψ, t * Real.sinh ψ, 0) := by
  rw [subLorentzExp_def]; simp

lemma subLorentzExp_of_ne_zero {ψ c t : ℝ} (hc : c ≠ 0) :
    subLorentzExp ψ c t =
      ((Real.sinh (ψ + c * t) - Real.sinh ψ) / c,
       (Real.cosh (ψ + c * t) - Real.cosh ψ) / c,
       (Real.sinh (c * t) - c * t) / (2 * c ^ 2)) := by
  rw [subLorentzExp_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hc

/-- Coordinate transfer `θ_ε(ψ, c) = arsinh √(sinh² ψ + (ε c)²)` (`lor_heis2.tex`, line 753). -/
def transferTheta (ε ψ c : ℝ) : ℝ :=
  Real.arsinh √(Real.sinh ψ ^ 2 + (ε * c) ^ 2)

/-- Coordinate transfer `φ_ε(ψ, c) = arg(sinh ψ + i ε c)` (`lor_heis2.tex`, line 753). -/
noncomputable def transferPhi (ε ψ c : ℝ) : ℝ :=
  Complex.arg ((Real.sinh ψ : ℂ) + (ε * c : ℂ) * Complex.I)

lemma transferTheta_def (ε ψ c : ℝ) :
    transferTheta ε ψ c = Real.arsinh √(Real.sinh ψ ^ 2 + (ε * c) ^ 2) := by
  unfold transferTheta; rfl

lemma transferPhi_def (ε ψ c : ℝ) :
    transferPhi ε ψ c = Complex.arg ((Real.sinh ψ : ℂ) + (ε * c : ℂ) * Complex.I) := by
  unfold transferPhi; rfl

private lemma norm_transferComplex (ε ψ c : ℝ) :
    ‖(Real.sinh ψ : ℂ) + (ε * c : ℂ) * Complex.I‖ = √(Real.sinh ψ ^ 2 + (ε * c) ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, add_zero, Complex.add_im, Complex.mul_im,
    zero_add]
  ring_nf

private lemma sinh_transferTheta_mul_cos_transferPhi (ε ψ c : ℝ) :
    Real.sinh (transferTheta ε ψ c) * Real.cos (transferPhi ε ψ c) = Real.sinh ψ := by
  rw [transferTheta_def, transferPhi_def, Real.sinh_arsinh, ← norm_transferComplex,
    Complex.norm_mul_cos_arg]
  simp [Complex.add_re, Complex.mul_re, -Complex.ofReal_sinh]

private lemma sinh_transferTheta_mul_sin_transferPhi (ε ψ c : ℝ) :
    Real.sinh (transferTheta ε ψ c) * Real.sin (transferPhi ε ψ c) = ε * c := by
  rw [transferTheta_def, transferPhi_def, Real.sinh_arsinh, ← norm_transferComplex,
    Complex.norm_mul_sin_arg]
  simp [Complex.add_im, Complex.mul_im]

private lemma cosh_transferTheta_eq (ε ψ c : ℝ) :
    Real.cosh (transferTheta ε ψ c) = √(Real.cosh ψ ^ 2 + (ε * c) ^ 2) := by
  have hsq : Real.cosh (transferTheta ε ψ c) ^ 2 = Real.cosh ψ ^ 2 + (ε * c) ^ 2 := by
    have h1 := Real.cosh_sq_sub_sinh_sq (transferTheta ε ψ c)
    have h2 : Real.sinh (transferTheta ε ψ c) ^ 2 = Real.sinh ψ ^ 2 + (ε * c) ^ 2 := by
      rw [transferTheta_def, Real.sinh_arsinh]
      exact Real.sq_sqrt (by positivity)
    have h3 := Real.cosh_sq_sub_sinh_sq ψ
    linarith
  have hpos : 0 ≤ Real.cosh (transferTheta ε ψ c) := (Real.cosh_pos _).le
  rw [← Real.sqrt_sq hpos, hsq]

/-- **Theorem 11 (`th:Expe`)**: convergence of normal extremal parametrizations
`lim_{ε → 0} Exp_ε(θ_ε(ψ, c), φ_ε(ψ, c), t) = Exp₀(ψ, c, t)`. -/
theorem tendsto_firstExp_transfer (ψ c t : ℝ) :
    Tendsto (fun ε ↦ firstExp ε (transferTheta ε ψ c) (transferPhi ε ψ c) t) (𝓝[≠] 0)
      (𝓝 (subLorentzExp ψ c t)) := by
  by_cases hc : c = 0
  · subst hc
    have heq : ∀ ε : ℝ, firstExp ε (transferTheta ε ψ 0) (transferPhi ε ψ 0) t =
        subLorentzExp ψ 0 t := by
      intro ε
      have hb : Real.sinh (transferTheta ε ψ 0) * Real.sin (transferPhi ε ψ 0) = 0 := by
        rw [sinh_transferTheta_mul_sin_transferPhi]; ring
      rw [firstExp_of_mul_eq_zero hb, firstFlatExtremal_def, subLorentzExp_zero_right,
        sinh_transferTheta_mul_cos_transferPhi, cosh_transferTheta_eq]
      simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        Real.sqrt_sq (Real.cosh_pos ψ).le, neg_neg]
      ext <;> simp <;> ring
    simp_rw [heq]; exact tendsto_const_nhds
  · have heq : ∀ ε ∈ ({(0 : ℝ)}ᶜ : Set ℝ),
        firstExp ε (transferTheta ε ψ c) (transferPhi ε ψ c) t =
          ((√(Real.cosh ψ ^ 2 + (ε * c) ^ 2) * Real.sinh (c * t) +
              Real.sinh ψ * (Real.cosh (c * t) - 1)) / c,
           (Real.sinh ψ * Real.sinh (c * t) +
              √(Real.cosh ψ ^ 2 + (ε * c) ^ 2) * (Real.cosh (c * t) - 1)) / c,
           (Real.sinh (c * t) - c * t) / (2 * c ^ 2) +
             (ε ^ 2 / 2) * (Real.sinh (c * t) + c * t)) := by
      intro ε hε
      rw [mem_compl_iff, mem_singleton_iff] at hε
      have hb : Real.sinh (transferTheta ε ψ c) * Real.sin (transferPhi ε ψ c) ≠ 0 := by
        rw [sinh_transferTheta_mul_sin_transferPhi]; exact mul_ne_zero hε hc
      have hh3 : Real.sinh (transferTheta ε ψ c) * Real.sin (transferPhi ε ψ c) / ε = c := by
        rw [sinh_transferTheta_mul_sin_transferPhi]; exact mul_div_cancel_left₀ c hε
      rw [firstExp_of_mul_ne_zero hb, firstCurvedExtremal_def, hh3,
        sinh_transferTheta_mul_cos_transferPhi, cosh_transferTheta_eq]
      ext <;> dsimp only <;> ring
    have hcont : Continuous (fun ε : ℝ ↦
        ((√(Real.cosh ψ ^ 2 + (ε * c) ^ 2) * Real.sinh (c * t) +
            Real.sinh ψ * (Real.cosh (c * t) - 1)) / c,
         (Real.sinh ψ * Real.sinh (c * t) +
            √(Real.cosh ψ ^ 2 + (ε * c) ^ 2) * (Real.cosh (c * t) - 1)) / c,
         (Real.sinh (c * t) - c * t) / (2 * c ^ 2) +
           (ε ^ 2 / 2) * (Real.sinh (c * t) + c * t))) := by
      fun_prop
    have ht0 : Tendsto (fun ε : ℝ ↦
        ((√(Real.cosh ψ ^ 2 + (ε * c) ^ 2) * Real.sinh (c * t) +
            Real.sinh ψ * (Real.cosh (c * t) - 1)) / c,
         (Real.sinh ψ * Real.sinh (c * t) +
            √(Real.cosh ψ ^ 2 + (ε * c) ^ 2) * (Real.cosh (c * t) - 1)) / c,
         (Real.sinh (c * t) - c * t) / (2 * c ^ 2) +
           (ε ^ 2 / 2) * (Real.sinh (c * t) + c * t))) (𝓝[≠] 0)
        (𝓝 (subLorentzExp ψ c t)) := by
      have hval :
          ((√(Real.cosh ψ ^ 2 + (0 * c) ^ 2) * Real.sinh (c * t) +
              Real.sinh ψ * (Real.cosh (c * t) - 1)) / c,
           (Real.sinh ψ * Real.sinh (c * t) +
              √(Real.cosh ψ ^ 2 + (0 * c) ^ 2) * (Real.cosh (c * t) - 1)) / c,
           (Real.sinh (c * t) - c * t) / (2 * c ^ 2) +
             (0 ^ 2 / 2) * (Real.sinh (c * t) + c * t)) = subLorentzExp ψ c t := by
        rw [subLorentzExp_of_ne_zero hc]
        simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
          Real.sqrt_sq (Real.cosh_pos ψ).le, zero_div]
        ext <;> dsimp only
        · rw [Real.sinh_add]; ring
        · rw [Real.cosh_add]; ring
      rw [← hval]
      exact hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    refine ht0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (heq ε hε).symm

/-! ### 4. Kuratowski Lower Semicontinuity of Spheres (`Theorem 12`, Section 2.10.4) -/

/-- Image `S_ε(r) = {Exp_ε(θ, φ, r) | θ, φ ∈ ℝ}` of the exponential mapping at radius `r`
(`lor_heis2.tex`, line 772). -/
def firstExpSphere (ε r : ℝ) : Set HeisVec :=
  {q | ∃ θ φ : ℝ, q = firstExp ε θ φ r}

lemma firstExpSphere_def (ε r : ℝ) :
    firstExpSphere ε r = {q | ∃ θ φ : ℝ, q = firstExp ε θ φ r} := by
  unfold firstExpSphere; rfl

@[simp] lemma mem_firstExpSphere_iff {ε r : ℝ} {q : HeisVec} :
    q ∈ firstExpSphere ε r ↔ ∃ θ φ : ℝ, q = firstExp ε θ φ r := by
  unfold firstExpSphere; rfl

/-- Sub-Lorentzian sphere `S₀(r) = {Exp₀(ψ, c, r) | ψ, c ∈ ℝ}` of radius `r`
(`lor_heis2.tex`, line 773). -/
def subLorentzSphere (r : ℝ) : Set HeisVec :=
  {q | ∃ ψ c : ℝ, q = subLorentzExp ψ c r}

lemma subLorentzSphere_def (r : ℝ) :
    subLorentzSphere r = {q | ∃ ψ c : ℝ, q = subLorentzExp ψ c r} := by
  unfold subLorentzSphere; rfl

@[simp] lemma mem_subLorentzSphere_iff {r : ℝ} {q : HeisVec} :
    q ∈ subLorentzSphere r ↔ ∃ ψ c : ℝ, q = subLorentzExp ψ c r := by
  unfold subLorentzSphere; rfl

/-- Kuratowski lower limit `liminf_{ε → 0⁺} A_ε = {q | lim_{ε → 0⁺} dist(q, A_ε) = 0}`
(`lor_heis2.tex`, line 779). -/
def kuratowskiLiminf (A : ℝ → Set HeisVec) : Set HeisVec :=
  {q | Tendsto (fun ε ↦ Metric.infDist q (A ε)) (𝓝[>] 0) (𝓝 0)}

lemma kuratowskiLiminf_def (A : ℝ → Set HeisVec) :
    kuratowskiLiminf A = {q | Tendsto (fun ε ↦ Metric.infDist q (A ε)) (𝓝[>] 0) (𝓝 0)} := by
  unfold kuratowskiLiminf; rfl

@[simp] lemma mem_kuratowskiLiminf_iff {A : ℝ → Set HeisVec} {q : HeisVec} :
    q ∈ kuratowskiLiminf A ↔ Tendsto (fun ε ↦ Metric.infDist q (A ε)) (𝓝[>] 0) (𝓝 0) := by
  unfold kuratowskiLiminf; rfl

/-- Kuratowski lower semicontinuity `A₀ ⊆ liminf_{ε → 0⁺} A_ε` (`lor_heis2.tex`, line 785). -/
def IsKuratowskiLowerSemicontinuous (A₀ : Set HeisVec) (A : ℝ → Set HeisVec) : Prop :=
  A₀ ⊆ kuratowskiLiminf A

lemma isKuratowskiLowerSemicontinuous_def (A₀ : Set HeisVec) (A : ℝ → Set HeisVec) :
    IsKuratowskiLowerSemicontinuous A₀ A ↔ A₀ ⊆ kuratowskiLiminf A := by
  unfold IsKuratowskiLowerSemicontinuous; rfl

/-- **Theorem 12(1) (`th:Se`)**: convergence of sphere parametrizations
`lim_{ε → 0⁺} Exp_ε(θ_ε(ψ, c), φ_ε(ψ, c), r) = Exp₀(ψ, c, r)`. -/
theorem tendsto_firstExp_sphere (ψ c r : ℝ) :
    Tendsto (fun ε ↦ firstExp ε (transferTheta ε ψ c) (transferPhi ε ψ c) r) (𝓝[>] 0)
      (𝓝 (subLorentzExp ψ c r)) :=
  (tendsto_firstExp_transfer ψ c r).mono_left
    (nhdsWithin_mono 0 fun _ hε ↦ ne_of_gt hε)

/-- **Theorem 12(2) (`th:Se`)**: for every `r : ℝ` (in particular `r > 0`), the family of
exponential spheres `S_ε(r)` is Kuratowski lower semicontinuous at `S₀(r)` as `ε → 0⁺`. -/
theorem kuratowskiLowerSemicontinuous_firstExpSphere (r : ℝ) :
    IsKuratowskiLowerSemicontinuous (subLorentzSphere r) (fun ε ↦ firstExpSphere ε r) := by
  intro q hq
  rw [mem_subLorentzSphere_iff] at hq
  rcases hq with ⟨ψ, c, rfl⟩
  rw [mem_kuratowskiLiminf_iff]
  have h_tendsto_dist : Tendsto
      (fun ε ↦ dist (subLorentzExp ψ c r)
        (firstExp ε (transferTheta ε ψ c) (transferPhi ε ψ c) r)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [dist_comm] using tendsto_iff_dist_tendsto_zero.mp (tendsto_firstExp_sphere ψ c r)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_tendsto_dist
    (fun _ ↦ Metric.infDist_nonneg) (fun ε ↦ ?_)
  exact Metric.infDist_le_dist_of_mem
    (mem_firstExpSphere_iff.mpr ⟨transferTheta ε ψ c, transferPhi ε ψ c, rfl⟩)

end Papers.arxiv_2511_19140
