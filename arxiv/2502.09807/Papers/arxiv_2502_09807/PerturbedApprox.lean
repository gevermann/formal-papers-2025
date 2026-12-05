module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Benjamin Ward, "A note on
   limsup sets of annuli", arXiv:2502.09807, https://arxiv.org/abs/2502.09807v1, DOI:
   https://doi.org/10.1112/mtk.70023. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09807.Defs
public import Papers.arxiv_2502_09807.ShiftedBalls

import PaperLib.MeasureTheory.Geometric.WeightedJarnikDim
import Mathlib.Analysis.PSeries
import Papers.arxiv_2502_09807.RationalUbiquity

/-!
# Perturbed Diophantine Approximation and Two-Norm Quasi-Annuli

This module formalizes Section 2 and Subsection 1.1 of Mumtaz Hussain and Benjamin Ward,
*A note on limsup sets of annuli* (`arXiv:2502.09807`, *Mathematika*, DOI `10.1112/mtk.70023`):

1. **Hausdorff $f$-measure zero-full law for perturbed approximation**
   (`\label{perturbed statement}`, `main.tex:224-236`):
   - Convergence case (`gaugeHausdorffMeasure_perturbedApproxSet_eq_zero_of_summable`):
     $\mathcal{H}^f(W_n^{\boldsymbol{\gamma}}(\psi)) = 0$ when
     $\sum_{q=1}^\infty q^n f(\psi(q)/q) < \infty$.
   - Divergence case (`gaugeHausdorffMeasure_ball_inter_perturbedApproxSet_eq_of_not_summable` and
     `gaugeHausdorffMeasure_perturbedApproxSet_eq_of_not_summable`):
     $\mathcal{H}^f(B \cap W_n^{\boldsymbol{\gamma}}(\psi)) = \mathcal{H}^f(B)$ for every open ball
     $B \subseteq [0, 1]^n$ and
     $\mathcal{H}^f(W_n^{\boldsymbol{\gamma}}(\psi)) = \mathcal{H}^f([0, 1]^n)$
     when $\sum_{q=1}^\infty q^n f(\psi(q)/q) = \infty$ and the kick-size condition holds.
2. **Jarník–Besicovitch dimension for perturbed approximation** (`\label{perturbed corollary}`,
   `main.tex:239-245`): `dimH_perturbedApproxSet_rpow`.
3. **Hausdorff dimension for two-norm quasi-annuli** (`\label{eucildean norm}`, `main.tex:118-123`,
   proof `255-274`): `dimH_normAnnulusApproxSet_rpow` for $2 \le n$ and $0 < \rho < \infty$.

## Main declarations

- `Papers.arxiv_2502_09807.gaugeHausdorffMeasure_perturbedApproxSet_eq_zero_of_summable`
- `Papers.arxiv_2502_09807.gaugeHausdorffMeasure_ball_inter_perturbedApproxSet_eq_of_not_summable`
- `Papers.arxiv_2502_09807.gaugeHausdorffMeasure_perturbedApproxSet_eq_of_not_summable`
- `Papers.arxiv_2502_09807.dimH_perturbedApproxSet_rpow`
- `Papers.arxiv_2502_09807.dimH_normAnnulusApproxSet_rpow`

## Source correspondence

- `main.tex` (`arXiv:2502.09807`):
  - Section 2, Theorem `\label{perturbed statement}` (lines 224–236, proof lines 378–393):
    `gaugeHausdorffMeasure_perturbedApproxSet_eq_zero_of_summable`,
    `gaugeHausdorffMeasure_ball_inter_perturbedApproxSet_eq_of_not_summable`,
    `gaugeHausdorffMeasure_perturbedApproxSet_eq_of_not_summable`.
  - Section 2, Corollary `\label{perturbed corollary}` (lines 239–245):
    `dimH_perturbedApproxSet_rpow`.
  - Subsection 1.1, Theorem `\label{eucildean norm}` (lines 118–123, proof lines 255–274):
    `dimH_normAnnulusApproxSet_rpow`.

## Formalization Notes

- In Subsection 1.1 (`\label{eucildean norm}`, lines 118–123) and Section 2 (line 259), `n = 1` and
  `ρ = ∞` yield empty sets (`dimH = 0`), and the displayed shifted-ball offset on line 259 must use
  `1` in place of `n^{1/ρ}` (see `Papers.arxiv_2502_09807.ball_shifted_subset_normQuasiAnnulus`,
  `Papers.arxiv_2502_09807.dimH_normAnnulusApproxSet_dim_one_counterexample`,
  `Papers.arxiv_2502_09807.dimH_normAnnulusApproxSet_top`, and
  `Papers.arxiv_2502_09807.not_subset_normQuasiAnnulus_paper_offset` in
  `Papers.arxiv_2502_09807.Defs`).
- In Theorem `\label{perturbed statement}` (line 233), `[0, 1]` stands for `[0, 1]^n`
  (`Set.Icc (0 : Fin n → ℝ) 1`, matching line 390).
-/

@[expose] public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2502_09807

/-! ### Helper Lemmas for Covering and Cube Boundary Gauge Measure -/

section Helpers

private lemma ediam_ball_pi_le {n : ℕ} (c : Fin n → ℝ) {r : ℝ} (_hr : 0 < r) :
    Metric.ediam (Metric.ball c r) ≤ ENNReal.ofReal (2 * r) := by
  refine Metric.ediam_le_of_forall_dist_le fun x hx y hy ↦ ?_
  rw [Metric.mem_ball] at hx hy
  linarith [dist_triangle x c y, dist_comm c y]

private lemma ball_pi_subset_biUnion_half {n : ℕ} (c : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    Metric.ball c r ⊆
      ⋃ σ : Fin n → Fin 3,
        Metric.ball
          (fun i ↦ if σ i = 0 then c i - r / 2 else if σ i = 1 then c i else c i + r / 2)
          (r / 2) := by
  intro x hx
  rw [Metric.mem_ball, dist_pi_lt_iff hr] at hx
  refine mem_iUnion.mpr
    ⟨fun i ↦ if x i ≤ c i - r / 2 then 0 else if x i < c i + r / 2 then 1 else 2, ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff (half_pos hr)]
  intro i
  have hxi : |x i - c i| < r := by simpa [Real.dist_eq] using hx i
  rcases abs_lt.mp hxi with ⟨hxi1, hxi2⟩
  rw [Real.dist_eq, abs_lt]
  dsimp only
  by_cases h1 : x i ≤ c i - r / 2
  · simp [h1]; constructor <;> linarith
  · by_cases h2 : x i < c i + r / 2
    · simp [h1, h2]; constructor <;> linarith
    · simp [h1, h2]; constructor <;> linarith

private lemma gaugeHausdorffMeasure_openCube_eq_Icc {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf : IsDimensionFunction f)
    (hmono : MonotoneOn (fun r : ℝ ↦ f r / r ^ (n : ℝ)) (Set.Ioi 0) ∨
      AntitoneOn (fun r : ℝ ↦ f r / r ^ (n : ℝ)) (Set.Ioi 0)) :
    gaugeHausdorffMeasure f (Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1)) =
      gaugeHausdorffMeasure f (Set.Icc (0 : Fin n → ℝ) 1) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let openCube : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1)
  have hopen_sub : openCube ⊆ Set.Icc (0 : Fin n → ℝ) 1 :=
    fun x hx ↦ ⟨fun i ↦ (hx i trivial).1.le, fun i ↦ (hx i trivial).2.le⟩
  have hIcc_diff : volume (Set.Icc (0 : Fin n → ℝ) 1 \ openCube) = 0 := by
    have hsub_faces : Set.Icc (0 : Fin n → ℝ) 1 \ openCube ⊆
        ⋃ i : Fin n, ({x : Fin n → ℝ | x i = 0} ∪ {x : Fin n → ℝ | x i = 1}) := by
      intro x ⟨hx_icc, hx_not⟩
      simp only [openCube, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ioo,
        not_forall, not_and_or, not_lt] at hx_not
      obtain ⟨i, hi | hi⟩ := hx_not
      · exact mem_iUnion.mpr ⟨i, Or.inl (le_antisymm hi (hx_icc.1 i))⟩
      · exact mem_iUnion.mpr ⟨i, Or.inr (le_antisymm (hx_icc.2 i) hi)⟩
    refine measure_mono_null hsub_faces (measure_iUnion_null fun i ↦ ?_)
    have hcoord_null : ∀ c : ℝ, volume {x : Fin n → ℝ | x i = c} = 0 := fun c ↦ by
      have heq : {x : Fin n → ℝ | x i = c} =
          Set.univ.pi (Function.update (fun _ : Fin n ↦ Set.univ) i ({c} : Set ℝ)) := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left,
          Function.update_apply]
        refine ⟨fun h j ↦ ?_, fun h ↦ by simpa using h i⟩
        split_ifs with hji
        · subst hji; exact h
        · trivial
      rw [heq, MeasureTheory.volume_pi_pi, Finset.prod_eq_zero (Finset.mem_univ i) (by simp)]
    exact measure_union_null (hcoord_null 0) (hcoord_null 1)
  have hμn_diff : μH[(n : ℝ)] (Set.Icc (0 : Fin n → ℝ) 1 \ openCube) = 0 := by
    rw [show (n : ℝ) = ((Fintype.card (Fin n) : ℕ) : ℝ) by simp, hausdorffMeasure_pi_real]
    exact hIcc_diff
  have hμn_open : μH[(n : ℝ)] openCube = 1 := by
    rw [show (n : ℝ) = ((Fintype.card (Fin n) : ℕ) : ℝ) by simp, hausdorffMeasure_pi_real]
    dsimp [openCube]
    rw [Real.volume_pi_Ioo]
    simp
  have hgn : IsDimensionFunction (fun r : ℝ ↦ r ^ (n : ℝ)) :=
    isDimensionFunction_rpow (by positivity)
  have hgn_eq : gaugeHausdorffMeasure (fun r : ℝ ↦ r ^ (n : ℝ)) =
      (μH[(n : ℝ)] : Measure (Fin n → ℝ)) :=
    gaugeHausdorffMeasure_rpow (by positivity)
  rcases hmono with hinc | hdec
  · refine le_antisymm (measure_mono hopen_sub) ?_
    have hdiff0 : gaugeHausdorffMeasure f (Set.Icc (0 : Fin n → ℝ) 1 \ openCube) = 0 :=
      gaugeHausdorffMeasure_eq_zero_of_measure_eq_zero_of_monotoneOn_div hf hgn hinc
        (by rw [hgn_eq]; exact hμn_diff)
    have hcov : Set.Icc (0 : Fin n → ℝ) 1 ⊆
        openCube ∪ (Set.Icc (0 : Fin n → ℝ) 1 \ openCube) :=
      fun x hx ↦ by
        by_cases hxo : x ∈ openCube <;> [exact Or.inl hxo; exact Or.inr ⟨hx, hxo⟩]
    exact (measure_mono hcov).trans ((measure_union_le _ _).trans (by rw [hdiff0, add_zero]))
  · by_cases hbdd : ∃ L : ℝ, ∀ r ∈ Set.Ioi (0 : ℝ), f r / r ^ (n : ℝ) ≤ L
    · obtain ⟨L, hL⟩ := hbdd
      have hL_pos : 0 < L :=
        (div_pos (hf.pos zero_lt_one) (Real.rpow_pos_of_pos zero_lt_one _)).trans_le
          (hL 1 zero_lt_one)
      have hle_L : ∀ᶠ r in 𝓝[>] (0 : ℝ), f r ≤ L * r ^ (n : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with r hr
        exact (div_le_iff₀ (Real.rpow_pos_of_pos hr _)).mp (hL r hr)
      have hdiff0 : gaugeHausdorffMeasure f (Set.Icc (0 : Fin n → ℝ) 1 \ openCube) = 0 := by
        refine le_antisymm ?_ zero_le
        have hb := Measure.le_iff'.mp
          (gaugeHausdorffMeasure_le_smul_of_eventually_le (X := Fin n → ℝ) hL_pos hle_L)
          (Set.Icc (0 : Fin n → ℝ) 1 \ openCube)
        rw [smul_apply, smul_eq_mul, hgn_eq, hμn_diff, mul_zero] at hb
        exact hb
      refine le_antisymm (measure_mono hopen_sub) ?_
      have hcov : Set.Icc (0 : Fin n → ℝ) 1 ⊆
          openCube ∪ (Set.Icc (0 : Fin n → ℝ) 1 \ openCube) :=
        fun x hx ↦ by
          by_cases hxo : x ∈ openCube
          · exact Or.inl hxo
          · exact Or.inr ⟨hx, hxo⟩
      exact (measure_mono hcov).trans ((measure_union_le _ _).trans (by rw [hdiff0, add_zero]))
    · push Not at hbdd
      have hopen_top : gaugeHausdorffMeasure f openCube = ⊤ := by
        refine ENNReal.eq_top_of_forall_nnreal_le fun M ↦ ?_
        let M' : ℝ := (M : ℝ) + 1
        have hM'_pos : 0 < M' := by positivity
        obtain ⟨r₀, hr₀_pos, hr₀_gt⟩ := hbdd M'
        have hle_inv : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ^ (n : ℝ) ≤ M'⁻¹ * f r := by
          filter_upwards [Ioo_mem_nhdsGT hr₀_pos] with r hr
          have hge : M' ≤ f r / r ^ (n : ℝ) := hr₀_gt.le.trans (hdec hr.1 hr₀_pos hr.2.le)
          have hmul : M' * r ^ (n : ℝ) ≤ f r :=
            (le_div_iff₀ (Real.rpow_pos_of_pos hr.1 _)).mp hge
          calc r ^ (n : ℝ) = M'⁻¹ * (M' * r ^ (n : ℝ)) := by field_simp [hM'_pos.ne']
            _ ≤ M'⁻¹ * f r := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hM'_pos.le)
        have hgb := Measure.le_iff'.mp
          (gaugeHausdorffMeasure_le_smul_of_eventually_le (X := Fin n → ℝ)
            (inv_pos.mpr hM'_pos) hle_inv) openCube
        rw [smul_apply, smul_eq_mul, hgn_eq, hμn_open,
          ENNReal.ofReal_inv_of_pos hM'_pos] at hgb
        have hmul_M' : ENNReal.ofReal M' ≤ gaugeHausdorffMeasure f openCube := by
          have h1 := mul_le_mul_of_nonneg_left hgb (zero_le (a := ENNReal.ofReal M'))
          rwa [mul_one, ← mul_assoc,
            ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hM'_pos).ne' ENNReal.ofReal_ne_top,
            one_mul] at h1
        calc (M : ℝ≥0∞) = ENNReal.ofReal (M : ℝ) := ENNReal.ofReal_coe_nnreal.symm
          _ ≤ ENNReal.ofReal M' := ENNReal.ofReal_le_ofReal (by dsimp [M']; linarith)
          _ ≤ gaugeHausdorffMeasure f openCube := hmul_M'
      exact le_antisymm (measure_mono hopen_sub) (hopen_top ▸ le_top)

end Helpers

/-! ### Theorem 2.1: Hausdorff $f$-Measure Dichotomy for Perturbed Approximation -/

section PerturbedMeasure

/-- **Theorem 2.1 (`\label{perturbed statement}`, convergence case)**: if `f` is a dimension
function, `γ(p, q) ∈ [-1/2, 1/2]^n`, `ψ(q) > 0` tends to `0`, and `∑ q^n f(ψ(q)/q) < ∞`, then
`gaugeHausdorffMeasure f (perturbedApproxSet n ψ γ) = 0`. -/
theorem gaugeHausdorffMeasure_perturbedApproxSet_eq_zero_of_summable {n : ℕ} (hn : 1 ≤ n)
    {ψ : ℕ → ℝ} (hψ_pos : ∀ q, 1 ≤ q → 0 < ψ q)
    (hψ_tend : Filter.Tendsto ψ Filter.atTop (𝓝 0))
    {γ : (Fin n → ℤ) → ℕ → Fin n → ℝ}
    (hγ_box : ∀ p q i, γ p q i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2))
    {f : ℝ → ℝ} (hf : IsDimensionFunction f)
    (hsum : Summable (fun q : ℕ ↦ (q : ℝ) ^ n * f (ψ q / (q : ℝ)))) :
    gaugeHausdorffMeasure f (perturbedApproxSet n ψ γ) = 0 := by
  have hψ_div_tend : Filter.Tendsto (fun q : ℕ ↦ ψ q / (q : ℝ)) Filter.atTop (𝓝 0) := by
    refine (Filter.tendsto_add_atTop_iff_nat 1).mp ?_
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) ((Filter.tendsto_add_atTop_iff_nat 1).mpr hψ_tend))
    have hk1 : 1 ≤ k + 1 := by omega
    have hkR : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hk1
    rw [Real.norm_of_nonneg (div_nonneg (hψ_pos (k + 1) hk1).le (by positivity))]
    exact div_le_self (hψ_pos (k + 1) hk1).le hkR
  obtain ⟨Q₀, hQ₀⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop 1).and
      (hψ_div_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))))
  let CovIdx := (Fin n → ℤ) × (Fin n → Fin 3)
  let I_box : ℕ → Finset (Fin n → ℤ) := fun q ↦
    Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))
  let I : ℕ → Finset CovIdx := fun q ↦
    if Q₀ ≤ q then (I_box q).product Finset.univ else ∅
  let U : ℕ → CovIdx → Set (Fin n → ℝ) := fun q idx ↦
    let r := ψ q / (q : ℝ)
    let c := ratPoint idx.1 q - (q : ℝ)⁻¹ • γ idx.1 q
    Metric.ball
      (fun i ↦ if idx.2 i = 0 then c i - r / 2 else if idx.2 i = 1 then c i else c i + r / 2)
      (r / 2)
  let rad : ℕ → CovIdx → ℝ := fun q _ ↦ ψ q / (q : ℝ)
  have hsub_limsup : perturbedApproxSet n ψ γ ⊆
      Filter.limsup (fun q ↦ ⋃ idx ∈ I q, U q idx) Filter.atTop := by
    intro x ⟨hxIcc, hfreq⟩
    rw [Filter.mem_limsup_iff_frequently_mem]
    refine (hfreq.and_eventually (Filter.eventually_ge_atTop Q₀)).mono
      fun q ⟨⟨hq1, p, hball⟩, hqQ⟩ ↦ ?_
    have hqR : (0 : ℝ) < (q : ℝ) := by positivity
    have hr_pos : 0 < ψ q / (q : ℝ) := div_pos (hψ_pos q hq1) hqR
    have hr_half : ψ q / (q : ℝ) < 1 / 2 := (hQ₀ q hqQ).2
    rw [norm_smul_sub_add_lt_iff_mem_ball hq1 x p γ ψ] at hball
    have hp_mem : p ∈ I_box q := by
      rw [Fintype.mem_piFinset]; intro i
      rw [Finset.mem_Icc]
      have hxi : |x i - (ratPoint p q i - (q : ℝ)⁻¹ * γ p q i)| < ψ q / (q : ℝ) := by
        have hi := (dist_pi_lt_iff hr_pos).mp (Metric.mem_ball.mp hball) i
        simpa only [Real.dist_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hi
      have hxi_bnd := abs_lt.mp hxi
      have hx0 : 0 ≤ x i := hxIcc.1 i
      have hx1 : x i ≤ 1 := hxIcc.2 i
      have hγ_lo : (-1 / 2 : ℝ) ≤ γ p q i := (hγ_box p q i).1
      have hγ_hi : γ p q i ≤ (1 / 2 : ℝ) := (hγ_box p q i).2
      have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      have hγ_div_lo : (-1 / 2 : ℝ) ≤ (q : ℝ)⁻¹ * γ p q i := by
        nlinarith [inv_nonneg.mpr hqR.le, inv_le_one_of_one_le₀ hq_ge1]
      have hγ_div_hi : (q : ℝ)⁻¹ * γ p q i ≤ (1 / 2 : ℝ) := by
        nlinarith [inv_nonneg.mpr hqR.le, inv_le_one_of_one_le₀ hq_ge1]
      have hrat_lo : (-1 : ℝ) < (p i : ℝ) / (q : ℝ) := by
        simp only [ratPoint_apply] at hxi_bnd; linarith
      have hrat_hi : (p i : ℝ) / (q : ℝ) < 2 := by
        simp only [ratPoint_apply] at hxi_bnd; linarith
      rw [lt_div_iff₀ hqR] at hrat_lo
      rw [div_lt_iff₀ hqR] at hrat_hi
      have hp_lo : -(q : ℤ) ≤ p i := by
        have : (-(q : ℤ) : ℝ) < (p i : ℝ) := by push_cast; linarith
        exact le_of_lt (by exact_mod_cast this)
      have hp_hi : p i ≤ 2 * (q : ℤ) := by
        have : (p i : ℝ) < ((2 * (q : ℤ) : ℤ) : ℝ) := by push_cast; linarith
        exact le_of_lt (by exact_mod_cast this)
      exact ⟨hp_lo, hp_hi⟩
    obtain ⟨σ, hσ⟩ := mem_iUnion.mp (ball_pi_subset_biUnion_half
      (ratPoint p q - (q : ℝ)⁻¹ • γ p q) hr_pos hball)
    refine mem_iUnion₂.mpr ⟨(p, σ), ?_, hσ⟩
    dsimp [I]; rw [ite_eq_left hqQ, Finset.mem_product]
    exact ⟨hp_mem, Finset.mem_univ _⟩
  refine measure_mono_null hsub_limsup ?_
  refine gaugeHausdorffMeasure_limsup_eq_zero_of_summable hf.monotoneOn (fun _ ht ↦ hf.pos ht)
    I U rad (fun q idx hidx ↦ ?_) (fun q idx hidx ↦ ?_) ?_
  · dsimp [I] at hidx; split_ifs at hidx with hqQ
    · have hqR : (0 : ℝ) < (q : ℝ) := by have := (hQ₀ q hqQ).1; positivity
      exact div_pos (hψ_pos q ((hQ₀ q hqQ).1)) hqR
    · simp at hidx
  · dsimp [I] at hidx; split_ifs at hidx with hqQ
    · have hqR : (0 : ℝ) < (q : ℝ) := by have := (hQ₀ q hqQ).1; positivity
      have hr_pos : 0 < ψ q / (q : ℝ) := div_pos (hψ_pos q ((hQ₀ q hqQ).1)) hqR
      refine (ediam_ball_pi_le _ (half_pos hr_pos)).trans (ENNReal.ofReal_le_ofReal ?_)
      dsimp [rad]; linarith
    · simp at hidx
  · refine Summable.of_nonneg_of_le (fun q ↦ Finset.sum_nonneg fun idx hidx ↦ ?_) (fun q ↦ ?_)
      (hsum.mul_left ((12 : ℝ) ^ n))
    · dsimp [I] at hidx; split_ifs at hidx with hqQ
      · have hqR : (0 : ℝ) < (q : ℝ) := by have := (hQ₀ q hqQ).1; positivity
        exact (hf.pos (div_pos (hψ_pos q ((hQ₀ q hqQ).1)) hqR)).le
      · simp at hidx
    · dsimp [I]; split_ifs with hqQ
      · have hq1 : 1 ≤ q := (hQ₀ q hqQ).1
        have hqR : (0 : ℝ) < (q : ℝ) := by positivity
        have hr_pos : 0 < ψ q / (q : ℝ) := div_pos (hψ_pos q hq1) hqR
        simp only [rad, Finset.sum_const, nsmul_eq_mul, I_box]
        rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_fin,
          Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_fin]
        have hcard_Icc : (Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).card = 3 * q + 1 := by
          rw [Int.card_Icc]; omega
        rw [hcard_Icc, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
        have hcard_le : (((3 * q + 1 : ℕ) : ℝ) ^ n * (3 : ℝ) ^ n) ≤ (12 : ℝ) ^ n * (q : ℝ) ^ n := by
          rw [← mul_pow, show (12 : ℝ) ^ n * (q : ℝ) ^ n = (12 * (q : ℝ)) ^ n by rw [mul_pow]]
          refine pow_le_pow_left₀ (by positivity) ?_ n
          have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
          push_cast; linarith
        calc (((3 * q + 1 : ℕ) : ℝ) ^ n * (3 : ℝ) ^ n) * f (ψ q / (q : ℝ))
            ≤ ((12 : ℝ) ^ n * (q : ℝ) ^ n) * f (ψ q / (q : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard_le (hf.pos hr_pos).le
          _ = (12 : ℝ) ^ n * ((q : ℝ) ^ n * f (ψ q / (q : ℝ))) := by ring
      · simp only [Finset.sum_empty]
        by_cases hq0 : q = 0
        · subst hq0; rw [Nat.cast_zero, zero_pow (Nat.ne_of_gt hn), zero_mul, mul_zero]
        · exact mul_nonneg (by positivity)
            (mul_nonneg (by positivity) (hf.pos (div_pos (hψ_pos q (by omega)) (by positivity))).le)

/-- **Theorem 2.1 (`\label{perturbed statement}`, local ball divergence form)**: when `1 ≤ n`,
`ψ : ℕ → ℝ₊` is antitone on `[1, ∞)` tending to `0`, `γ(p, q) ∈ [-1/2, 1/2]^n`, `f` is a dimension
function with `r ↦ f(r)/r^n` monotone or antitone on `(0, ∞)`, the kick-size ratio is bounded, and
`∑ q^n f(ψ(q)/q) = ∞`, every open ball `Metric.ball z ρ ⊆ [0, 1]^n` satisfies
`gaugeHausdorffMeasure f (Metric.ball z ρ ∩ perturbedApproxSet n ψ γ) =`
`gaugeHausdorffMeasure f (Metric.ball z ρ)`. -/
theorem gaugeHausdorffMeasure_ball_inter_perturbedApproxSet_eq_of_not_summable {n : ℕ} (hn : 1 ≤ n)
    {ψ : ℕ → ℝ} (hψ_pos : ∀ q, 1 ≤ q → 0 < ψ q)
    (hψ_anti : ∀ ⦃q₁ q₂ : ℕ⦄, 1 ≤ q₁ → q₁ ≤ q₂ → ψ q₂ ≤ ψ q₁)
    (hψ_tend : Filter.Tendsto ψ Filter.atTop (𝓝 0))
    {γ : (Fin n → ℤ) → ℕ → Fin n → ℝ}
    (hγ_box : ∀ p q i, γ p q i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2))
    {f : ℝ → ℝ} (hf : IsDimensionFunction f)
    (hmono : MonotoneOn (fun r : ℝ ↦ f r / r ^ (n : ℝ)) (Set.Ioi 0) ∨
      AntitoneOn (fun r : ℝ ↦ f r / r ^ (n : ℝ)) (Set.Ioi 0))
    (hkick : ∃ C : ℝ, ∀ᶠ q : ℕ in Filter.atTop,
      ∀ p : Fin n → ℤ, (∀ i, |p i| ≤ (q : ℤ)) → (∃ i, p i ≠ 0) →
        ‖γ p q‖ ≤ C * ((q : ℝ) * (f (ψ q / (q : ℝ))) ^ (1 / (n : ℝ))))
    (hdiv : ¬ Summable (fun q : ℕ ↦ (q : ℝ) ^ n * f (ψ q / (q : ℝ))))
    {z : Fin n → ℝ} {ρ : ℝ} (hB_sub : Metric.ball z ρ ⊆ Set.Icc (0 : Fin n → ℝ) 1) :
    gaugeHausdorffMeasure f (Metric.ball z ρ ∩ perturbedApproxSet n ψ γ) =
      gaugeHausdorffMeasure f (Metric.ball z ρ) := by
  by_cases hρ_pos : 0 < ρ
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    have hnR_pos : (0 : ℝ) < (n : ℝ) := by positivity
    let θ : ℕ → ℝ := fun q ↦ (f (ψ q / (q : ℝ))) ^ (1 / (n : ℝ))
    have hθ_pos : ∀ q, 1 ≤ q → 0 < θ q := fun q hq ↦
      Real.rpow_pos_of_pos (hf.pos (div_pos (hψ_pos q hq) (by positivity))) _
    have hθ_anti : ∀ ⦃q₁ q₂ : ℕ⦄, 1 ≤ q₁ → q₁ ≤ q₂ → θ q₂ ≤ θ q₁ := fun q₁ q₂ h1 h12 ↦ by
      have h2 : 1 ≤ q₂ := h1.trans h12
      have hq₁R : (0 : ℝ) < (q₁ : ℝ) := by positivity
      have hdiv_le : ψ q₂ / (q₂ : ℝ) ≤ ψ q₁ / (q₁ : ℝ) :=
        div_le_div₀ (hψ_pos q₁ h1).le (hψ_anti h1 h12) hq₁R (by exact_mod_cast h12)
      have hf_le := hf.monotoneOn (div_pos (hψ_pos q₂ h2) (by positivity))
        (div_pos (hψ_pos q₁ h1) hq₁R) hdiv_le
      exact Real.rpow_le_rpow (hf.pos (div_pos (hψ_pos q₂ h2) (by positivity))).le
        hf_le (by positivity)
    have hθ_div : ¬ Summable (fun q : ℕ ↦ (q : ℝ) ^ n * (θ q) ^ n) := by
      refine fun hs ↦ hdiv ((summable_nat_add_iff 1).mp ?_)
      refine ((summable_nat_add_iff 1).mpr hs).congr fun k ↦ ?_
      have hk1 : 1 ≤ k + 1 := by omega
      have hkR : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hf_pos := hf.pos (div_pos (hψ_pos (k + 1) hk1) hkR)
      dsimp [θ]
      rw [← Real.rpow_natCast ((f (ψ (k + 1) / ((k + 1 : ℕ) : ℝ))) ^ (1 / (n : ℝ))) n,
        ← Real.rpow_mul hf_pos.le, one_div_mul_cancel hnR_pos.ne', Real.rpow_one]
    let QType := Σ q : {q : ℕ // 2 ≤ q}, {p : Fin n → ℤ // ∀ i, 1 ≤ p i ∧ p i ≤ (q.1 : ℤ) - 1}
    have hQ_inf : Infinite QType := by
      refine Infinite.of_injective
        (fun m : ℕ ↦
          (⟨⟨m + 2, by omega⟩, ⟨fun _ ↦ 1, fun _ ↦ ⟨le_rfl, by dsimp; omega⟩⟩⟩ : QType)) ?_
      intro m₁ m₂ h
      have h1 := congrArg (fun w : QType ↦ w.1.1) h
      dsimp at h1; omega
    let e_idx : ℕ ≃ QType := (Classical.choice (nonempty_denumerable QType)).eqv.symm
    let q_seq : ℕ → ℕ := fun k ↦ (e_idx k).1.1
    let p_seq : ℕ → Fin n → ℤ := fun k ↦ (e_idx k).2.1
    let x_seq : ℕ → Fin n → ℝ := fun k ↦ ratPoint (p_seq k) (q_seq k)
    let r_seq : ℕ → ℝ := fun k ↦ ψ (q_seq k) / (q_seq k : ℝ)
    let γ_seq : ℕ → Fin n → ℝ := fun k ↦ -(((q_seq k : ℝ))⁻¹ • γ (p_seq k) (q_seq k))
    have hq_ge2 : ∀ k, 2 ≤ q_seq k := fun k ↦ (e_idx k).1.2
    have hp_bounds : ∀ k i, 1 ≤ p_seq k i ∧ p_seq k i ≤ (q_seq k : ℤ) - 1 :=
      fun k i ↦ (e_idx k).2.2 i
    have hx_mem : ∀ k, x_seq k ∈ prodSet (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) := fun k ↦ by
      rw [prodSet_unitInterval_eq]
      have hqR : (0 : ℝ) < (q_seq k : ℝ) := by have := hq_ge2 k; positivity
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · have hp1 : (1 : ℝ) ≤ (p_seq k i : ℝ) := by exact_mod_cast (hp_bounds k i).1
        dsimp [x_seq]; exact div_nonneg (by linarith) hqR.le
      · have hpq : (p_seq k i : ℝ) ≤ (q_seq k : ℝ) := by
          have := (hp_bounds k i).2
          exact_mod_cast (by omega : p_seq k i ≤ (q_seq k : ℤ))
        dsimp [x_seq]; exact (div_le_one hqR).mpr hpq
    have hxγ_mem : ∀ k,
        x_seq k + γ_seq k ∈ prodSet (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) := fun k ↦ by
      rw [prodSet_unitInterval_eq]
      have hqR : (0 : ℝ) < (q_seq k : ℝ) := by have := hq_ge2 k; positivity
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · have hp1 : (1 : ℝ) ≤ (p_seq k i : ℝ) := by exact_mod_cast (hp_bounds k i).1
        have hγ_hi : γ (p_seq k) (q_seq k) i ≤ 1 / 2 := (hγ_box _ _ i).2
        dsimp only [x_seq, γ_seq, Pi.add_apply, Pi.neg_apply, Pi.smul_apply]
        rw [ratPoint_apply, smul_eq_mul, inv_mul_eq_div, ← sub_eq_add_neg, ← sub_div]
        exact div_nonneg (by linarith) hqR.le
      · have hpq1 : (p_seq k i : ℝ) ≤ (q_seq k : ℝ) - 1 := by
          have := (hp_bounds k i).2; exact_mod_cast this
        have hγ_lo : -1 / 2 ≤ γ (p_seq k) (q_seq k) i := (hγ_box _ _ i).1
        dsimp only [x_seq, γ_seq, Pi.add_apply, Pi.neg_apply, Pi.smul_apply]
        rw [ratPoint_apply, smul_eq_mul, inv_mul_eq_div, ← sub_eq_add_neg,
          ← sub_div, div_le_iff₀ hqR]
        simp only [Pi.one_apply, one_mul]
        linarith
    have hq_tend : Tendsto q_seq Filter.atTop Filter.atTop := by
      rw [tendsto_atTop_atTop]; intro M
      let S_fin : Set QType := {w : QType | w.1.1 < M}
      have hS_fin : S_fin.Finite := by
        let f_emb : S_fin → Fin M × (Fin n → Fin M) := fun w ↦
          (⟨w.1.1.1, w.2⟩, fun i ↦ ⟨(w.1.2.1 i).toNat, by
            have hb := w.1.2.2 i; have hw2 : w.1.1.1 < M := w.2; omega⟩)
        refine Finite.of_injective f_emb fun w₁ w₂ heq ↦ ?_
        have hq_eq : w₁.1.1.1 = w₂.1.1.1 := congrArg (fun u ↦ u.1.1) heq
        have hp_eq : ∀ i, w₁.1.2.1 i = w₂.1.2.1 i := fun i ↦ by
          have hi : (w₁.1.2.1 i).toNat = (w₂.1.2.1 i).toNat := congrArg (fun u ↦ (u.2 i).1) heq
          have hb1 := (w₁.1.2.2 i).1; have hb2 := (w₂.1.2.2 i).1; omega
        apply Subtype.ext
        rcases w₁ with ⟨⟨⟨q₁, hq₁⟩, ⟨p₁, hp₁⟩⟩, hw₁⟩
        rcases w₂ with ⟨⟨⟨q₂, hq₂⟩, ⟨p₂, hp₂⟩⟩, hw₂⟩
        dsimp at hq_eq hp_eq; subst hq_eq
        have hp_fun : p₁ = p₂ := funext hp_eq; subst hp_fun; rfl
      obtain ⟨K, hK⟩ := (hS_fin.preimage e_idx.injective.injOn).bddAbove
      refine ⟨K + 1, fun k hk ↦ ?_⟩
      by_contra hlt; push Not at hlt
      have := hK (show k ∈ e_idx ⁻¹' S_fin from hlt)
      omega
    have hr_pos : ∀ k, 0 < r_seq k := fun k ↦
      div_pos (hψ_pos (q_seq k) (by have := hq_ge2 k; omega)) (by have := hq_ge2 k; positivity)
    have hr_tend : Tendsto r_seq Filter.atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ ?_) (hψ_tend.comp hq_tend))
      have hq1 : (1 : ℝ) ≤ (q_seq k : ℝ) := by
        have := hq_ge2 k; exact_mod_cast (by omega : 1 ≤ q_seq k)
      rw [Real.norm_of_nonneg (hr_pos k).le]
      exact div_le_self (hψ_pos (q_seq k) (by have := hq_ge2 k; omega)).le hq1
    obtain ⟨C, hC_kick⟩ := hkick
    let C' : ℝ := max C 1
    have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    have hshift_ev : ∀ᶠ k : ℕ in Filter.atTop,
        dist (0 : Fin n → ℝ) (γ_seq k) /
          (f (r_seq k)) ^ (1 / ∑ _ : Fin n, (1 : ℝ)) ≤ C' := by
      filter_upwards [hq_tend.eventually hC_kick] with k hk
      have hq2 := hq_ge2 k
      have hqR : (0 : ℝ) < (q_seq k : ℝ) := by positivity
      have hp_abs : ∀ i, |p_seq k i| ≤ (q_seq k : ℤ) := fun i ↦
        abs_le.mpr ⟨by have := (hp_bounds k i).1; omega,
          by have := (hp_bounds k i).2; omega⟩
      have hp_ne : ∃ i, p_seq k i ≠ 0 := by
        obtain ⟨i₀⟩ := ‹Nonempty (Fin n)›
        exact ⟨i₀, by have := (hp_bounds k i₀).1; omega⟩
      have hγ_bd := hk (p_seq k) hp_abs hp_ne
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hf_pow_pos : 0 < (f (r_seq k)) ^ (1 / (n : ℝ)) :=
        Real.rpow_pos_of_pos (hf.pos (hr_pos k)) _
      rw [div_le_iff₀ hf_pow_pos, dist_zero_left]
      dsimp [γ_seq, r_seq]
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hqR, inv_mul_le_iff₀ hqR]
      calc ‖γ (p_seq k) (q_seq k)‖
          ≤ C * ((q_seq k : ℝ) * (f (ψ (q_seq k) / (q_seq k : ℝ))) ^ (1 / (n : ℝ))) := hγ_bd
        _ ≤ C' * ((q_seq k : ℝ) * (f (ψ (q_seq k) / (q_seq k : ℝ))) ^ (1 / (n : ℝ))) :=
            mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)
        _ = (q_seq k : ℝ) * (C' * (f (ψ (q_seq k) / (q_seq k : ℝ))) ^ (1 / (n : ℝ))) := by ring
    have hlim_unshifted :
        Filter.limsup (fun k ↦ Metric.ball (x_seq k)
          ((f (r_seq k)) ^ (1 / ∑ _ : Fin n, (1 : ℝ)))) Filter.atTop =
        interiorBallLimsup n θ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      ext y
      rw [Filter.mem_limsup_iff_frequently_mem, mem_interiorBallLimsup_iff]
      constructor
      · intro hfreq
        rw [Filter.frequently_atTop] at hfreq ⊢
        intro N
        let S_fin : Set QType := {w : QType | w.1.1 < N}
        have hS_fin : S_fin.Finite := by
          let f_emb : S_fin → Fin N × (Fin n → Fin N) := fun w ↦
            (⟨w.1.1.1, w.2⟩, fun i ↦ ⟨(w.1.2.1 i).toNat, by
              have hb := w.1.2.2 i; have hw2 : w.1.1.1 < N := w.2; omega⟩)
          refine Finite.of_injective f_emb fun w₁ w₂ heq ↦ ?_
          have hq_eq : w₁.1.1.1 = w₂.1.1.1 := congrArg (fun u ↦ u.1.1) heq
          have hp_eq : ∀ i, w₁.1.2.1 i = w₂.1.2.1 i := fun i ↦ by
            have hi : (w₁.1.2.1 i).toNat = (w₂.1.2.1 i).toNat := congrArg (fun u ↦ (u.2 i).1) heq
            have hb1 := (w₁.1.2.2 i).1; have hb2 := (w₂.1.2.2 i).1; omega
          apply Subtype.ext
          rcases w₁ with ⟨⟨⟨q₁, hq₁⟩, ⟨p₁, hp₁⟩⟩, hw₁⟩
          rcases w₂ with ⟨⟨⟨q₂, hq₂⟩, ⟨p₂, hp₂⟩⟩, hw₂⟩
          dsimp at hq_eq hp_eq; subst hq_eq
          have hp_fun : p₁ = p₂ := funext hp_eq; subst hp_fun; rfl
        obtain ⟨K, hK⟩ := (hS_fin.preimage e_idx.injective.injOn).bddAbove
        obtain ⟨k, hkK, hyk⟩ := hfreq (K + 1)
        refine ⟨q_seq k, ?_, p_seq k, hp_bounds k, hyk⟩
        by_contra hlt; push Not at hlt
        have := hK (show k ∈ e_idx ⁻¹' S_fin from hlt)
        omega
      · intro hfreq
        rw [Filter.frequently_atTop] at hfreq ⊢
        intro K
        let M : ℕ := (Finset.Icc 0 K).sup q_seq + 2
        obtain ⟨q, hqM, p, hp, hyq⟩ := hfreq M
        have hq2 : 2 ≤ q := by omega
        let w : QType := ⟨⟨q, hq2⟩, ⟨p, hp⟩⟩
        have hq_eq : q_seq (e_idx.symm w) = q := by
          change (e_idx (e_idx.symm w)).1.1 = q
          rw [e_idx.apply_symm_apply]
        have hp_eq : p_seq (e_idx.symm w) = p := by
          change (e_idx (e_idx.symm w)).2.1 = p
          rw [e_idx.apply_symm_apply]
        have hx_eq : x_seq (e_idx.symm w) = ratPoint p q := by
          dsimp only [x_seq]; rw [hp_eq, hq_eq]
        have hr_eq : (f (r_seq (e_idx.symm w))) ^ (1 / (n : ℝ)) = θ q := by
          dsimp only [r_seq, θ]; rw [hq_eq]
        refine ⟨e_idx.symm w, ?_, ?_⟩
        · by_contra hle; push Not at hle
          have hmem : e_idx.symm w ∈ Finset.Icc 0 K := Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
          have hq_le : q_seq (e_idx.symm w) ≤ (Finset.Icc 0 K).sup q_seq := Finset.le_sup hmem
          omega
        · rw [hx_eq, hr_eq]
          exact hyq
    have hfull_unshifted : ∀ z' ∈ prodSet (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
        ∀ ρ' : ℝ, 0 < ρ' →
        prodMeasure (fun _ : Fin n ↦ (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
          (Metric.ball z' ρ' ∩
            Filter.limsup (fun k ↦ Metric.ball (x_seq k)
              ((f (r_seq k)) ^ (1 / ∑ _ : Fin n, (1 : ℝ)))) Filter.atTop) =
        prodMeasure (fun _ : Fin n ↦ (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
          (Metric.ball z' ρ') := by
      intro z' _ ρ' _
      rw [prodMeasure_unitInterval_eq, hlim_unshifted]
      exact volume_restrict_ball_inter_interiorBallLimsup_eq hn
        (fun q hq ↦ (hθ_pos q hq).le) hθ_anti hθ_div z' ρ'
    have hmono' : MonotoneOn (fun t : ℝ ↦ f t / t ^ ∑ _ : Fin n, (1 : ℝ)) (Set.Ioi 0) ∨
        AntitoneOn (fun t : ℝ ↦ f t / t ^ ∑ _ : Fin n, (1 : ℝ)) (Set.Ioi 0) := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        using hmono
    have hz_mem : z ∈ prodSet (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) := by
      rw [prodSet_unitInterval_eq]
      exact hB_sub (Metric.mem_ball_self hρ_pos)
    have hmtp_shift := gaugeHausdorffMeasure_ball_inter_prodSet_limsup_shift_eq hn
      (fun _ : Fin n ↦ isAhlforsProbFactor_unitInterval) hf hmono' hx_mem hxγ_mem hr_pos hr_tend
      ⟨C', hshift_ev⟩ hfull_unshifted hz_mem hρ_pos
    rw [prodSet_unitInterval_eq, Set.inter_eq_left.mpr hB_sub] at hmtp_shift
    have hsub_pert :
        Metric.ball z ρ ∩
          Filter.limsup (fun k ↦ Metric.ball (x_seq k + γ_seq k) (r_seq k)) Filter.atTop ⊆
        Metric.ball z ρ ∩ perturbedApproxSet n ψ γ := by
      intro x ⟨hxB, hfreq⟩
      refine ⟨hxB, hB_sub hxB, ?_⟩
      rw [Filter.mem_limsup_iff_frequently_mem] at hfreq
      rw [Filter.frequently_atTop] at hfreq ⊢
      intro N
      let S_fin : Set QType := {w : QType | w.1.1 < N}
      have hS_fin : S_fin.Finite := by
        let f_emb : S_fin → Fin N × (Fin n → Fin N) := fun w ↦
          (⟨w.1.1.1, w.2⟩, fun i ↦ ⟨(w.1.2.1 i).toNat, by
            have hb := w.1.2.2 i; have hw2 : w.1.1.1 < N := w.2; omega⟩)
        refine Finite.of_injective f_emb fun w₁ w₂ heq ↦ ?_
        have hq_eq : w₁.1.1.1 = w₂.1.1.1 := congrArg (fun u ↦ u.1.1) heq
        have hp_eq : ∀ i, w₁.1.2.1 i = w₂.1.2.1 i := fun i ↦ by
          have hi : (w₁.1.2.1 i).toNat = (w₂.1.2.1 i).toNat := congrArg (fun u ↦ (u.2 i).1) heq
          have hb1 := (w₁.1.2.2 i).1; have hb2 := (w₂.1.2.2 i).1; omega
        apply Subtype.ext
        rcases w₁ with ⟨⟨⟨q₁, hq₁⟩, ⟨p₁, hp₁⟩⟩, hw₁⟩
        rcases w₂ with ⟨⟨⟨q₂, hq₂⟩, ⟨p₂, hp₂⟩⟩, hw₂⟩
        dsimp at hq_eq hp_eq; subst hq_eq
        have hp_fun : p₁ = p₂ := funext hp_eq; subst hp_fun; rfl
      obtain ⟨K, hK⟩ := (hS_fin.preimage e_idx.injective.injOn).bddAbove
      obtain ⟨k, hkK, hxk⟩ := hfreq (K + 1)
      have hqN : N ≤ q_seq k := by
        by_contra hlt; push Not at hlt
        have := hK (show k ∈ e_idx ⁻¹' S_fin from hlt)
        omega
      have hq1 : 1 ≤ q_seq k := by have := hq_ge2 k; omega
      refine ⟨q_seq k, hqN, hq1, p_seq k, ?_⟩
      rw [norm_smul_sub_add_lt_iff_mem_ball hq1 x (p_seq k) γ ψ]
      simpa [x_seq, γ_seq, r_seq, sub_eq_add_neg] using hxk
    exact le_antisymm (measure_mono Set.inter_subset_left)
      (hmtp_shift.symm.trans_le (measure_mono hsub_pert))
  · push Not at hρ_pos
    rw [Metric.ball_eq_empty.mpr hρ_pos, Set.empty_inter, measure_empty]

/-- **Theorem 2.1 (`\label{perturbed statement}`, full-cube divergence form)**: under the
hypotheses of `gaugeHausdorffMeasure_ball_inter_perturbedApproxSet_eq_of_not_summable`,
`gaugeHausdorffMeasure f (perturbedApproxSet n ψ γ) = gaugeHausdorffMeasure f (Set.Icc 0 1)`. -/
theorem gaugeHausdorffMeasure_perturbedApproxSet_eq_of_not_summable {n : ℕ} (hn : 1 ≤ n)
    {ψ : ℕ → ℝ} (hψ_pos : ∀ q, 1 ≤ q → 0 < ψ q)
    (hψ_anti : ∀ ⦃q₁ q₂ : ℕ⦄, 1 ≤ q₁ → q₁ ≤ q₂ → ψ q₂ ≤ ψ q₁)
    (hψ_tend : Filter.Tendsto ψ Filter.atTop (𝓝 0))
    {γ : (Fin n → ℤ) → ℕ → Fin n → ℝ}
    (hγ_box : ∀ p q i, γ p q i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2))
    {f : ℝ → ℝ} (hf : IsDimensionFunction f)
    (hmono : MonotoneOn (fun r : ℝ ↦ f r / r ^ (n : ℝ)) (Set.Ioi 0) ∨
      AntitoneOn (fun r : ℝ ↦ f r / r ^ (n : ℝ)) (Set.Ioi 0))
    (hkick : ∃ C : ℝ, ∀ᶠ q : ℕ in Filter.atTop,
      ∀ p : Fin n → ℤ, (∀ i, |p i| ≤ (q : ℤ)) → (∃ i, p i ≠ 0) →
        ‖γ p q‖ ≤ C * ((q : ℝ) * (f (ψ q / (q : ℝ))) ^ (1 / (n : ℝ))))
    (hdiv : ¬ Summable (fun q : ℕ ↦ (q : ℝ) ^ n * f (ψ q / (q : ℝ)))) :
    gaugeHausdorffMeasure f (perturbedApproxSet n ψ γ) =
      gaugeHausdorffMeasure f (Set.Icc (0 : Fin n → ℝ) 1) := by
  have hball_open : Metric.ball (fun _ : Fin n ↦ (1 / 2 : ℝ)) (1 / 2) =
      Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1) := by
    ext x
    simp only [Metric.mem_ball, dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 2), Real.dist_eq,
      abs_lt, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ioo]
    exact forall_congr' fun _ ↦
      ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hball_sub : Metric.ball (fun _ : Fin n ↦ (1 / 2 : ℝ)) (1 / 2) ⊆
      Set.Icc (0 : Fin n → ℝ) 1 := by
    rw [hball_open]
    exact fun x hx ↦ ⟨fun i ↦ (hx i trivial).1.le, fun i ↦ (hx i trivial).2.le⟩
  have hloc := gaugeHausdorffMeasure_ball_inter_perturbedApproxSet_eq_of_not_summable
    hn hψ_pos hψ_anti hψ_tend hγ_box hf hmono hkick hdiv hball_sub
  rw [hball_open] at hloc
  refine le_antisymm ?_ ?_
  · exact measure_mono fun _ hx ↦ hx.1
  · rw [← gaugeHausdorffMeasure_openCube_eq_Icc hn hf hmono]
    exact hloc.symm.trans_le (measure_mono Set.inter_subset_right)

end PerturbedMeasure

/-! ### Corollary 2.2: Hausdorff Dimension for Perturbed Approximation -/

section PerturbedDimension

/-- **Corollary 2.2 (`\label{perturbed corollary}`, `main.tex:239-245`)**: for `1 ≤ n`,
`τ_ψ ≥ 1 / n`, and `γ(p, q) ∈ [-1/2, 1/2]^n` with `‖γ(p, q)‖ = O(q ^ (-1 / n))` for
`1 ≤ ‖p‖ ≤ q`, `dimH (perturbedApproxSet n (fun q ↦ q ^ (-τ_ψ)) γ) = (n + 1) / (1 + τ_ψ)`. -/
theorem dimH_perturbedApproxSet_rpow {n : ℕ} (hn : 1 ≤ n) {τ_ψ : ℝ} (hτ : 1 / (n : ℝ) ≤ τ_ψ)
    {γ : (Fin n → ℤ) → ℕ → Fin n → ℝ}
    (hγ_box : ∀ p q i, γ p q i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2))
    (hγ_kick : ∃ C : ℝ, ∀ᶠ q : ℕ in Filter.atTop,
      ∀ p : Fin n → ℤ, (∀ i, |p i| ≤ (q : ℤ)) → (∃ i, p i ≠ 0) →
        ‖γ p q‖ ≤ C * (q : ℝ) ^ (-(1 / (n : ℝ)))) :
    dimH (perturbedApproxSet n (fun q : ℕ ↦ (q : ℝ) ^ (-τ_ψ)) γ) =
      ENNReal.ofReal (((n : ℝ) + 1) / (1 + τ_ψ)) := by
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hτ_pos : 0 < τ_ψ := lt_of_lt_of_le (one_div_pos.mpr hnR_pos) hτ
  let s : ℝ := ((n : ℝ) + 1) / (1 + τ_ψ)
  have hs_pos : 0 < s := by positivity
  have hs_le_n : s ≤ (n : ℝ) := by
    dsimp [s]; rw [div_le_iff₀ (by positivity)]
    have hmul : 1 ≤ (n : ℝ) * τ_ψ := (div_le_iff₀ hnR_pos).mp hτ |>.trans_eq (mul_comm _ _)
    linarith
  let ψ : ℕ → ℝ := fun q ↦ (q : ℝ) ^ (-τ_ψ)
  have hψ_pos : ∀ q, 1 ≤ q → 0 < ψ q := fun q hq ↦ Real.rpow_pos_of_pos (by positivity) _
  have hψ_anti : ∀ ⦃q₁ q₂ : ℕ⦄, 1 ≤ q₁ → q₁ ≤ q₂ → ψ q₂ ≤ ψ q₁ := fun q₁ q₂ h1 h12 ↦
    Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast h12) (by linarith)
  have hψ_tend : Filter.Tendsto ψ Filter.atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hτ_pos).comp tendsto_natCast_atTop_atTop
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun u hu ↦ ?_
    obtain ⟨t, -, hst, htu⟩ := ENNReal.lt_iff_exists_real_btwn.mp hu
    have hst' : s < t := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs_pos.le).mp hst
    have ht_pos : 0 < t := hs_pos.trans hst'
    refine le_trans ?_ htu.le
    refine dimH_le_of_hausdorffMeasure_ne_top ?_
    have hzero : gaugeHausdorffMeasure (fun r : ℝ ↦ r ^ t)
        (perturbedApproxSet n (fun q : ℕ ↦ (q : ℝ) ^ (-τ_ψ)) γ) = 0 := by
      refine gaugeHausdorffMeasure_perturbedApproxSet_eq_zero_of_summable hn hψ_pos hψ_tend
        hγ_box (isDimensionFunction_rpow ht_pos) ?_
      refine ((summable_nat_add_iff 1).mp ?_)
      have hgt1 : 1 < (1 + τ_ψ) * t - (n : ℝ) := by
        have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < 1 + τ_ψ)).mp hst'
        linarith
      refine ((Real.summable_nat_rpow_inv.mpr hgt1).comp_injective
        (add_right_injective 1)).congr fun k ↦ ?_
      have hkR : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      dsimp [ψ]
      rw [div_eq_mul_inv (((k + 1 : ℕ) : ℝ) ^ (-τ_ψ)) ((k + 1 : ℕ) : ℝ),
        ← Real.rpow_natCast ((k + 1 : ℕ) : ℝ) n, ← Real.rpow_neg_one ((k + 1 : ℕ) : ℝ),
        ← Real.rpow_add hkR, ← Real.rpow_mul hkR.le, ← Real.rpow_add hkR,
        Nat.add_comm 1 k, ← Real.rpow_neg hkR.le]
      congr 1; ring
    have hmeq : μH[t] (perturbedApproxSet n (fun q : ℕ ↦ (q : ℝ) ^ (-τ_ψ)) γ) = 0 := by
      rw [← gaugeHausdorffMeasure_rpow ht_pos]; exact hzero
    have ht_nn : (↑t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht_pos.le
    rw [ht_nn, hmeq]; exact ENNReal.zero_ne_top
  · let f : ℝ → ℝ := fun r ↦ r ^ s
    have hf : IsDimensionFunction f := isDimensionFunction_rpow hs_pos
    have hanti_div : AntitoneOn (fun r : ℝ ↦ f r / r ^ (n : ℝ)) (Set.Ioi 0) := by
      intro a ha b hb hab
      dsimp [f]
      rw [← Real.rpow_sub ha, ← Real.rpow_sub hb]
      exact Real.rpow_le_rpow_of_nonpos ha hab (by linarith)
    have hdiv_series : ¬ Summable (fun q : ℕ ↦ (q : ℝ) ^ n * f (ψ q / (q : ℝ))) := by
      intro hs_sum
      refine Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp ?_)
      refine ((summable_nat_add_iff 1).mpr hs_sum).congr fun k ↦ ?_
      have hkR : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      dsimp [f, ψ]
      rw [div_eq_mul_inv (((k + 1 : ℕ) : ℝ) ^ (-τ_ψ)) ((k + 1 : ℕ) : ℝ),
        ← Real.rpow_natCast ((k + 1 : ℕ) : ℝ) n, ← Real.rpow_neg_one ((k + 1 : ℕ) : ℝ),
        ← Real.rpow_add hkR, ← Real.rpow_mul hkR.le, ← Real.rpow_add hkR]
      congr 1
      have h1τ : (1 + τ_ψ) ≠ 0 := by positivity
      dsimp [s]; field_simp [h1τ]; ring
    obtain ⟨C, hC⟩ := hγ_kick
    have hkick_f : ∃ C : ℝ, ∀ᶠ q : ℕ in Filter.atTop,
        ∀ p : Fin n → ℤ, (∀ i, |p i| ≤ (q : ℤ)) → (∃ i, p i ≠ 0) →
          ‖γ p q‖ ≤ C * ((q : ℝ) * (f (ψ q / (q : ℝ))) ^ (1 / (n : ℝ))) := by
      refine ⟨C, ?_⟩
      filter_upwards [hC, Filter.eventually_ge_atTop 1] with q hq hq1 p hp1 hp2
      have hqR : (0 : ℝ) < (q : ℝ) := by positivity
      have hpow_eq : (q : ℝ) * (f (ψ q / (q : ℝ))) ^ (1 / (n : ℝ)) =
          (q : ℝ) ^ (-(1 / (n : ℝ))) := by
        dsimp [f, ψ]
        rw [div_eq_mul_inv ((q : ℝ) ^ (-τ_ψ)) (q : ℝ),
          ← Real.rpow_neg_one (q : ℝ), ← Real.rpow_add hqR, ← Real.rpow_mul hqR.le,
          ← Real.rpow_mul hqR.le,
          show (q : ℝ) * (q : ℝ) ^ ((-τ_ψ + -1) * s * (1 / (n : ℝ))) =
            (q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ ((-τ_ψ + -1) * s * (1 / (n : ℝ))) by
              rw [Real.rpow_one],
          ← Real.rpow_add hqR]
        congr 1
        have h1τ : (1 + τ_ψ) ≠ 0 := by positivity
        dsimp [s]; field_simp [h1τ, hnR_pos.ne']; ring
      rw [hpow_eq]; exact hq p hp1 hp2
    have hm_eq := gaugeHausdorffMeasure_perturbedApproxSet_eq_of_not_summable hn hψ_pos hψ_anti
      hψ_tend hγ_box hf (Or.inr hanti_div) hkick_f hdiv_series
    rw [gaugeHausdorffMeasure_rpow hs_pos] at hm_eq
    have hμs_pos : 0 < μH[s] (Set.Icc (0 : Fin n → ℝ) 1) := by
      have hμn_eq1 : μH[(n : ℝ)] (Set.Icc (0 : Fin n → ℝ) 1) = 1 := by
        rw [show (n : ℝ) = ((Fintype.card (Fin n) : ℕ) : ℝ) by simp, hausdorffMeasure_pi_real,
          show Set.Icc (0 : Fin n → ℝ) 1 = Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) by
            ext x; simp [Pi.le_def],
          MeasureTheory.volume_pi_pi]
        simp
      have hmono_meas := MeasureTheory.Measure.hausdorffMeasure_mono (X := Fin n → ℝ) hs_le_n
        (Set.Icc (0 : Fin n → ℝ) 1)
      rw [hμn_eq1] at hmono_meas
      exact zero_lt_one.trans_le hmono_meas
    rw [← hm_eq] at hμs_pos
    let s_nn : ℝ≥0 := ⟨s, hs_pos.le⟩
    rw [show ENNReal.ofReal s = (s_nn : ℝ≥0∞) from by rw [← ENNReal.ofReal_coe_nnreal]; rfl]
    exact le_dimH_of_hausdorffMeasure_ne_zero hμs_pos.ne'

end PerturbedDimension

/-! ### Theorem 1.2: Hausdorff Dimension for Two-Norm Quasi-Annuli -/

section TwoNormQuasiAnnuli

/-- **Theorem 1.2 (`\label{eucildean norm}`, `main.tex:118-123`, proof `255-274`)**: for `2 ≤ n`,
`0 < ρ < ⊤`, and `τ_ψ ≥ 1 / n`,
`dimH (normAnnulusApproxSet n (fun q ↦ q ^ (-τ_ψ)) ρ) = (n + 1) / (1 + τ_ψ)`. -/
theorem dimH_normAnnulusApproxSet_rpow {n : ℕ} (hn : 2 ≤ n) {ρ : ℝ≥0∞}
    (hρ_pos : 0 < ρ) (hρ_lt_top : ρ < ⊤) {τ_ψ : ℝ} (hτ : 1 / (n : ℝ) ≤ τ_ψ) :
    dimH (normAnnulusApproxSet n (fun q : ℕ ↦ (q : ℝ) ^ (-τ_ψ)) ρ) =
      ENNReal.ofReal (((n : ℝ) + 1) / (1 + τ_ψ)) := by
  have hn1 : 1 ≤ n := by omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnR_gt1 : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr hn
  have hρ_real : 0 < ρ.toReal := ENNReal.toReal_pos hρ_pos.ne' hρ_lt_top.ne
  have hτ_pos : 0 < τ_ψ := lt_of_lt_of_le (one_div_pos.mpr hnR_pos) hτ
  let ψ : ℕ → ℝ := fun q ↦ (q : ℝ) ^ (-τ_ψ)
  refine le_antisymm ?_ ?_
  · have hsub_psi : normAnnulusApproxSet n ψ ρ ⊆ psiApproxSet n ψ := fun x ⟨hxIcc, hfreq⟩ ↦
      ⟨hxIcc, hfreq.mono fun q ⟨hq1, p, hlt, _⟩ ↦ ⟨hq1, p, hlt⟩⟩
    rw [← perturbedApproxSet_zero n ψ] at hsub_psi
    refine (dimH_mono hsub_psi).trans_eq ?_
    refine dimH_perturbedApproxSet_rpow hn1 hτ
      (fun _ _ _ ↦ by simp only [Pi.zero_apply, Set.mem_Icc]; constructor <;> norm_num) ⟨1, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with q hq1 _ _ _
    simp only [Pi.zero_apply, norm_zero, one_mul]
    exact (Real.rpow_pos_of_pos (by positivity) _).le
  · let α : ℝ := (n : ℝ) ^ (-(1 / ρ.toReal))
    have hα_pos : 0 < α := Real.rpow_pos_of_pos hnR_pos _
    have hα_lt1 : α < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hnR_gt1 (neg_neg_of_pos (one_div_pos.mpr hρ_real))
    let a : ℝ := (1 + α) / 2
    let b : ℝ := (1 - α) / 2
    have ha_pos : 0 < a := by dsimp [a]; linarith
    have ha_lt1 : a < 1 := by dsimp [a]; linarith
    have hb_pos : 0 < b := by dsimp [b]; linarith
    let σ : (Fin n → ℤ) → Fin n → ℝ := fun p i ↦ if p i ≤ 0 then 1 else -1
    have hσ_sign : ∀ p i, σ p i = 1 ∨ σ p i = -1 := fun p i ↦ by
      dsimp [σ]; split_ifs <;> simp
    obtain ⟨Q₀, hQ₀⟩ := Filter.eventually_atTop.mp
      ((Filter.eventually_ge_atTop 2).and
        ((((tendsto_rpow_neg_atTop hτ_pos).comp tendsto_natCast_atTop_atTop).eventually
          (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le))
    let γ : (Fin n → ℤ) → ℕ → Fin n → ℝ :=
      fun p q i ↦ if q < Q₀ then 0 else -(ψ q * a * σ p i)
    let ψ_in : ℕ → ℝ := fun q ↦ b * ψ q
    have hγ_box : ∀ p q i, γ p q i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := fun p q i ↦ by
      dsimp [γ]
      split_ifs with hqQ
      · simp only [Set.mem_Icc]; constructor <;> norm_num
      · push Not at hqQ
        have hψ_le_half : ψ q ≤ 1 / 2 := (hQ₀ q hqQ).2
        have hψ_nn : 0 ≤ ψ q := Real.rpow_nonneg (Nat.cast_nonneg _) _
        have habs_γ : |-(ψ q * a * σ p i)| ≤ 1 / 2 := by
          rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hψ_nn, abs_of_pos ha_pos]
          have hσ_abs : |σ p i| = 1 := by rcases hσ_sign p i with h | h <;> simp [h]
          rw [hσ_abs, mul_one]
          nlinarith
        have hbounds := abs_le.mp habs_γ
        exact ⟨by linarith [hbounds.1], hbounds.2⟩
    have hγ_kick : ∃ C : ℝ, ∀ᶠ q : ℕ in Filter.atTop,
        ∀ p : Fin n → ℤ, (∀ i, |p i| ≤ (q : ℤ)) → (∃ i, p i ≠ 0) →
          ‖γ p q‖ ≤ C * (q : ℝ) ^ (-(1 / (n : ℝ))) := by
      refine ⟨a, ?_⟩
      filter_upwards [Filter.eventually_ge_atTop 1] with q hq1 p _ _
      have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      have hψ_nn : 0 ≤ ψ q := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hψ_le : ψ q ≤ (q : ℝ) ^ (-(1 / (n : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le hqR (by linarith)
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
      dsimp [γ]
      split_ifs with hqQ
      · rw [abs_zero]
        exact mul_nonneg ha_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      · rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hψ_nn, abs_of_pos ha_pos]
        have hσ_abs : |σ p i| = 1 := by rcases hσ_sign p i with h | h <;> simp [h]
        rw [hσ_abs, mul_one, mul_comm]
        exact mul_le_mul_of_nonneg_left hψ_le ha_pos.le
    have hsub_ann : perturbedApproxSet n ψ_in γ ⊆ normAnnulusApproxSet n ψ ρ := by
      intro x ⟨hxIcc, hfreq⟩
      refine ⟨hxIcc, ?_⟩
      refine (hfreq.and_eventually (Filter.eventually_ge_atTop (max 1 Q₀))).mono
        fun q ⟨⟨hq1, p, hball⟩, hq_max⟩ ↦ ?_
      have hq_not_lt : ¬ q < Q₀ := not_lt.mpr ((le_max_right 1 Q₀).trans hq_max)
      have hqR : (0 : ℝ) < (q : ℝ) := by positivity
      have hψq_pos : 0 < ψ q := Real.rpow_pos_of_pos hqR _
      have hr_pos : 0 < ψ q / (q : ℝ) := div_pos hψq_pos hqR
      rw [norm_smul_sub_add_lt_iff_mem_ball hq1 x p γ ψ_in] at hball
      obtain ⟨_, hball_sub⟩ :=
        ball_shifted_subset_normQuasiAnnulus hn hρ_pos hρ_lt_top hr_pos (ratPoint p q) (hσ_sign p)
      have hcenter_eq : (ratPoint p q - (q : ℝ)⁻¹ • γ p q) =
          fun i ↦ ratPoint p q i + σ p i * ((ψ q / (q : ℝ)) * (1 + α) / 2) := by
        ext i
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, γ, hq_not_lt, ite_false, a]
        field_simp [hqR.ne']; ring
      have hrad_eq : ψ_in q / (q : ℝ) = (ψ q / (q : ℝ)) * (1 - α) / 2 := by
        dsimp [ψ_in, b]; ring
      rw [hcenter_eq, hrad_eq] at hball
      have hx_ann := mem_normQuasiAnnulus.mp (hball_sub hball)
      rw [lpQuasiNorm_top] at hx_ann
      exact ⟨hq1, p, hx_ann.1, hx_ann.2⟩
    refine le_trans ?_ (dimH_mono hsub_ann)
    let s : ℝ := ((n : ℝ) + 1) / (1 + τ_ψ)
    have hs_pos : 0 < s := by positivity
    have hs_le_n : s ≤ (n : ℝ) := by
      dsimp [s]; rw [div_le_iff₀ (by positivity)]
      have hmul : 1 ≤ (n : ℝ) * τ_ψ := (div_le_iff₀ hnR_pos).mp hτ |>.trans_eq (mul_comm _ _)
      linarith
    let f : ℝ → ℝ := fun r ↦ r ^ s
    have hf : IsDimensionFunction f := isDimensionFunction_rpow hs_pos
    have hanti_div : AntitoneOn (fun r : ℝ ↦ f r / r ^ (n : ℝ)) (Set.Ioi 0) := by
      intro u hu v hv huv
      dsimp [f]
      rw [← Real.rpow_sub hu, ← Real.rpow_sub hv]
      exact Real.rpow_le_rpow_of_nonpos hu huv (by linarith)
    have hψ_in_pos : ∀ q, 1 ≤ q → 0 < ψ_in q := fun q hq ↦
      mul_pos hb_pos (Real.rpow_pos_of_pos (by positivity) _)
    have hψ_in_anti : ∀ ⦃q₁ q₂ : ℕ⦄, 1 ≤ q₁ → q₁ ≤ q₂ → ψ_in q₂ ≤ ψ_in q₁ := fun q₁ q₂ h1 h12 ↦
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast h12) (by linarith))
        hb_pos.le
    have hψ_in_tend : Filter.Tendsto ψ_in Filter.atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hτ_pos).comp tendsto_natCast_atTop_atTop).const_mul b
    have hdiv_series : ¬ Summable (fun q : ℕ ↦ (q : ℝ) ^ n * f (ψ_in q / (q : ℝ))) := by
      intro hs_sum
      refine Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp ?_)
      have hbs_pos : 0 < b ^ s := Real.rpow_pos_of_pos hb_pos s
      refine (((summable_nat_add_iff 1).mpr hs_sum).mul_left (b ^ s)⁻¹).congr fun k ↦ ?_
      have hkR : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      dsimp [f, ψ_in, ψ]
      rw [show b * ((k + 1 : ℕ) : ℝ) ^ (-τ_ψ) / ((k + 1 : ℕ) : ℝ) =
            b * (((k + 1 : ℕ) : ℝ) ^ (-τ_ψ) * ((k + 1 : ℕ) : ℝ)⁻¹) by ring,
        Real.mul_rpow hb_pos.le (by positivity),
        ← Real.rpow_natCast ((k + 1 : ℕ) : ℝ) n, ← Real.rpow_neg_one ((k + 1 : ℕ) : ℝ),
        ← Real.rpow_add hkR, ← Real.rpow_mul hkR.le]
      have hcancel : (b ^ s)⁻¹ * (((k + 1 : ℕ) : ℝ) ^ (n : ℝ) *
          (b ^ s * ((k + 1 : ℕ) : ℝ) ^ ((-τ_ψ + -1) * s))) =
          ((k + 1 : ℕ) : ℝ) ^ ((n : ℝ) + (-τ_ψ + -1) * s) := by
        rw [show (b ^ s)⁻¹ * (((k + 1 : ℕ) : ℝ) ^ (n : ℝ) *
              (b ^ s * ((k + 1 : ℕ) : ℝ) ^ ((-τ_ψ + -1) * s))) =
            ((k + 1 : ℕ) : ℝ) ^ (n : ℝ) * ((k + 1 : ℕ) : ℝ) ^ ((-τ_ψ + -1) * s) by
              field_simp [hbs_pos.ne'],
          ← Real.rpow_add hkR]
      rw [hcancel]; congr 1
      have h1τ : (1 + τ_ψ) ≠ 0 := by positivity
      dsimp [s]; field_simp [h1τ]; ring
    obtain ⟨C, hC⟩ := hγ_kick
    have hkick_f : ∃ C : ℝ, ∀ᶠ q : ℕ in Filter.atTop,
        ∀ p : Fin n → ℤ, (∀ i, |p i| ≤ (q : ℤ)) → (∃ i, p i ≠ 0) →
          ‖γ p q‖ ≤ C * ((q : ℝ) * (f (ψ_in q / (q : ℝ))) ^ (1 / (n : ℝ))) := by
      have hbs_pos : 0 < (b ^ s) ^ (1 / (n : ℝ)) :=
        Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hb_pos s) _
      refine ⟨C * ((b ^ s) ^ (1 / (n : ℝ)))⁻¹, ?_⟩
      filter_upwards [hC, Filter.eventually_ge_atTop 1] with q hq hq1 p hp1 hp2
      have hqR : (0 : ℝ) < (q : ℝ) := by positivity
      have hpow_eq : (q : ℝ) * (f (ψ_in q / (q : ℝ))) ^ (1 / (n : ℝ)) =
          (b ^ s) ^ (1 / (n : ℝ)) * (q : ℝ) ^ (-(1 / (n : ℝ))) := by
        dsimp [f, ψ_in, ψ]
        rw [show b * (q : ℝ) ^ (-τ_ψ) / (q : ℝ) = b * ((q : ℝ) ^ (-τ_ψ) * (q : ℝ)⁻¹) by ring,
          Real.mul_rpow hb_pos.le (by positivity),
          Real.mul_rpow (Real.rpow_nonneg hb_pos.le s) (Real.rpow_nonneg (by positivity) s),
          ← Real.rpow_neg_one (q : ℝ), ← Real.rpow_add hqR, ← Real.rpow_mul hqR.le,
          ← Real.rpow_mul hqR.le,
          show (q : ℝ) * ((b ^ s) ^ (1 / (n : ℝ)) *
              (q : ℝ) ^ ((-τ_ψ + -1) * s * (1 / (n : ℝ)))) =
            (b ^ s) ^ (1 / (n : ℝ)) *
              ((q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ ((-τ_ψ + -1) * s * (1 / (n : ℝ)))) by
                rw [Real.rpow_one]; ring,
          ← Real.rpow_add hqR]
        congr 2
        have h1τ : (1 + τ_ψ) ≠ 0 := by positivity
        dsimp [s]; field_simp [h1τ, hnR_pos.ne']; ring
      calc ‖γ p q‖
          ≤ C * (q : ℝ) ^ (-(1 / (n : ℝ))) := hq p hp1 hp2
        _ = C * ((b ^ s) ^ (1 / (n : ℝ)))⁻¹ *
              ((q : ℝ) * (f (ψ_in q / (q : ℝ))) ^ (1 / (n : ℝ))) := by
            rw [hpow_eq]; field_simp [hbs_pos.ne']
    have hm_eq := gaugeHausdorffMeasure_perturbedApproxSet_eq_of_not_summable hn1 hψ_in_pos
      hψ_in_anti hψ_in_tend hγ_box hf (Or.inr hanti_div) hkick_f hdiv_series
    rw [gaugeHausdorffMeasure_rpow hs_pos] at hm_eq
    have hμs_pos : 0 < μH[s] (Set.Icc (0 : Fin n → ℝ) 1) := by
      have hμn_eq1 : μH[(n : ℝ)] (Set.Icc (0 : Fin n → ℝ) 1) = 1 := by
        rw [show (n : ℝ) = ((Fintype.card (Fin n) : ℕ) : ℝ) by simp, hausdorffMeasure_pi_real,
          show Set.Icc (0 : Fin n → ℝ) 1 = Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) by
            ext x; simp [Pi.le_def],
          MeasureTheory.volume_pi_pi]
        simp
      have hmono_meas := MeasureTheory.Measure.hausdorffMeasure_mono (X := Fin n → ℝ) hs_le_n
        (Set.Icc (0 : Fin n → ℝ) 1)
      rw [hμn_eq1] at hmono_meas
      exact zero_lt_one.trans_le hmono_meas
    rw [← hm_eq] at hμs_pos
    let s_nn : ℝ≥0 := ⟨s, hs_pos.le⟩
    rw [show ENNReal.ofReal s = (s_nn : ℝ≥0∞) from by rw [← ENNReal.ofReal_coe_nnreal]; rfl]
    exact le_dimH_of_hausdorffMeasure_ne_zero hμs_pos.ne'

end TwoNormQuasiAnnuli

end Papers.arxiv_2502_09807
