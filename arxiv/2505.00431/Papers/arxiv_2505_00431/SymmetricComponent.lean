module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián López-Gómez, Eduardo
   Muñoz-Hernández, Fabio Zanolin, "Global multiplicity results in a Moore–Nehari type problem
   with a spectral parameter", arXiv:2505.00431, https://arxiv.org/abs/2505.00431, DOI:
   https://doi.org/10.1016/j.jde.2025.113628. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00431.Components
public import Papers.arxiv_2505_00431.SymmetricCurve

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Connected.Basic
import TauCeti.Topology.ContinuousMap.Ascoli
import TauCeti.Topology.Order.ProjIcc

/-!
# Global Continuity and Connected Component Structure of Symmetric Positive Solutions

Establishes the global continuity of the symmetric positive solution curve
$\lambda \mapsto u_\lambda$ in $\mathcal{C}^1([0, 1]; \mathbb{R})$ and $\mathcal{C}([0, 1];
\mathbb{R})$, the bifurcation
norm-vanishing equivalence at $\lambda = \pi^2$, the exact parameterization of the symmetric
positive connected component $\mathscr{C}_{h,s}^+$, its inclusion in $\mathscr{C}_h^+$, and the
spectral projection identities $\mathcal{P}_\lambda(\mathscr{C}_{h,s}^+) =
\mathcal{P}_\lambda(\mathscr{C}_h^+) = (-\infty, \pi^2]$ under standard Lean axioms.

## Main declarations

* **Global continuity**: `continuous_symmPosSolC1`, `continuousOn_symmPosSolC1_Iic`,
  `continuous_symmPosSol`, `continuousOn_symmPosSol_Iic`.
* **Bifurcation norm-vanishing characterization**: `tendsto_norm_symmPosSol_nhdsLT_zero_iff`,
  `tendsto_norm_symmPosSol_nhdsWithin_Iic_zero_iff`.
* **Connected component parameterization and subcomponent inclusion**:
  `symmPosSolClosure_eq_image_Iic`, `symmPosSolComponent_eq_image_Iic`,
  `pi_sq_zero_mem_symmPosSolComponent`, `fst_image_symmPosSolComponent`,
  `mem_symmPosSolComponent_iff`, `symmPosSolComponent_subset_posSolComponent`,
  `pi_sq_zero_mem_posSolComponent`, `fst_image_posSolComponent`,
  `finding_F1_symmetric_curve`, `exists_symmPosSolComponent_witness`.

## Source correspondence

Source: `LGMHZ_25.tex` (`arXiv:2505.00431`):
- `\label{sec1}` (`\mathcal{P}_\lambda(\mathscr{C}_h^+) = (-\infty, \pi^2]`):
  `pi_sq_zero_mem_posSolComponent`, `fst_image_posSolComponent`.
- Finding `(F1)`: `finding_F1_symmetric_curve`.
- `\label{ii.26}`: `pi_sq_zero_mem_symmPosSolComponent`, `fst_image_symmPosSolComponent`.
- `\label{th2.2}` (parts (a), (b), (d), and subcomponent inclusion) and `\label{ii.27}`:
  `mem_symmPosSolComponent_iff`, `tendsto_norm_symmPosSol_nhdsLT_zero_iff`,
  `tendsto_norm_symmPosSol_nhdsWithin_Iic_zero_iff`, `continuous_symmPosSolC1`,
  `continuous_symmPosSol`, `symmPosSolComponent_eq_image_Iic`,
  `symmPosSolComponent_subset_posSolComponent`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_2505_00431

/-! ### 1. Global Continuity of `λ ↦ symmPosSolC1 p lam h` and `λ ↦ symmPosSol p lam h` -/

private lemma continuousAt_symmPosSolC1_of_lt_pi_sq {p h μ : ℝ} (hp : 1 < p)
    (hh : h ∈ Set.Ico (0 : ℝ) 1) (hμ : μ < Real.pi ^ 2) :
    ContinuousAt (fun lam ↦ symmPosSolC1 p lam h) μ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  by_contra hnot
  let δ₀ : ℝ := min 1 ((Real.pi ^ 2 - μ) / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min one_pos (half_pos (sub_pos.mpr hμ))
  have hex : ∀ n : ℕ, ∃ lam : ℝ, |lam - μ| < min δ₀ (1 / ((n : ℝ) + 1)) ∧
      ε ≤ dist (symmPosSolC1 p lam h) (symmPosSolC1 p μ h) := by
    intro n
    by_contra hn
    push Not at hn
    exact hnot ⟨min δ₀ (1 / ((n : ℝ) + 1)), lt_min hδ₀_pos (by positivity),
      fun {lam} hlam ↦ hn lam (by simpa [Real.dist_eq] using hlam)⟩
  choose lam hlam_near hdist_ge using hex
  have hlam_mem : ∀ n, lam n ∈ Set.Ico (μ - 1) (Real.pi ^ 2) := fun n ↦ by
    have hlt_δ₀ : |lam n - μ| < δ₀ := (hlam_near n).trans_le (min_le_left _ _)
    have hle1 : δ₀ ≤ 1 := min_le_left _ _
    have hle2 : δ₀ ≤ (Real.pi ^ 2 - μ) / 2 := min_le_right _ _
    rw [abs_lt] at hlt_δ₀
    exact ⟨by linarith, by linarith⟩
  have hlam_lt : ∀ n, lam n < Real.pi ^ 2 := fun n ↦ (hlam_mem n).2
  have hlam_tend : Tendsto lam atTop (𝓝 μ) := by
    rw [Metric.tendsto_atTop]
    intro r hr
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hinv_lt : 1 / ((n : ℝ) + 1) < r := by
      rw [div_lt_iff₀ hn_pos, mul_comm, ← div_lt_iff₀ hr]
      exact hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
    rw [Real.dist_eq]
    exact ((hlam_near n).trans_le (min_le_right _ _)).trans hinv_lt
  obtain ⟨⟨M₀, hM₀_raw⟩, ⟨M₁, hM₁_raw⟩⟩ :=
    isBounded_c1UnitInterval_iff.mp (isBounded_image_symmPosSolC1_Ico hp hh (μ - 1))
  let M : ℝ := max (max M₀ M₁) 0
  have hM_nn : 0 ≤ M := le_max_right _ 0
  let u : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ) := fun n ↦ symmPosSol p (lam n) h
  let uext : ℕ → ℝ → ℝ := fun n x ↦ u n (Set.projIcc (0 : ℝ) 1 zero_le_one x)
  have hu_symm : ∀ n, IsSymmPosMooreNehariSol p (lam n) h (uext n) := fun n ↦
    isSymmPosMooreNehariSolC0_symmPosSol hp hh (hlam_lt n)
  have hu_c1 : ∀ n, ContDiffOn ℝ 1 (uext n) (Set.Icc 0 1) := fun n ↦
    (hu_symm n).1.isSol.contDiffOn
  have hu_mem_S : ∀ n,
      symmPosSolC1 p (lam n) h ∈
        (fun l ↦ symmPosSolC1 p l h) '' Set.Ico (μ - 1) (Real.pi ^ 2) :=
    fun n ↦ ⟨lam n, hlam_mem n, rfl⟩
  have hu_val_le : ∀ n, ∀ x ∈ Set.Icc (0 : ℝ) 1, |uext n x| ≤ M := fun n x hx ↦ by
    have hb := hM₀_raw _ (hu_mem_S n) ⟨x, hx⟩
    rw [symmPosSolC1_of_lt_pi_sq hp hh (hlam_lt n), toC1UnitInterval_fst_apply,
      Set.projIcc_of_mem zero_le_one hx] at hb
    dsimp [uext]
    rw [Set.projIcc_of_mem zero_le_one hx]
    exact hb.trans ((le_max_left M₀ M₁).trans (le_max_left _ 0))
  have hu_der_le : ∀ n, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |derivWithin (uext n) (Set.Icc 0 1) x| ≤ M := fun n x hx ↦ by
    have hb := hM₁_raw _ (hu_mem_S n) ⟨x, hx⟩
    rw [symmPosSolC1_of_lt_pi_sq hp hh (hlam_lt n), toC1UnitInterval_snd_apply] at hb
    exact hb.trans ((le_max_right M₀ M₁).trans (le_max_left _ 0))
  have hequi : Equicontinuous (fun n ↦ ⇑(u n)) := fun x₀ ↦
    Metric.equicontinuousAt_iff_right.mpr fun η hη ↦ Metric.eventually_nhds_iff.mpr
      ⟨η / (M + 1), div_pos hη (by positivity), fun {y} hy n ↦ by
        have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := uext n) (f' := derivWithin (uext n) (Set.Icc 0 1)) (C := M)
          (fun z hz ↦ ((hu_c1 n).differentiableOn one_ne_zero z hz).hasDerivWithinAt)
          (fun z hz ↦ by simpa [Real.norm_eq_abs] using hu_der_le n z hz)
          (convex_Icc (0 : ℝ) 1) y.2 x₀.2
        have hd : dist (u n x₀) (u n y) ≤ M * dist x₀ y := by
          rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
          simpa [uext, u, Set.projIcc_of_mem zero_le_one x₀.2,
            Set.projIcc_of_mem zero_le_one y.2, Real.norm_eq_abs] using hmv
        rw [dist_comm] at hy
        exact (hd.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)).trans_lt
          ((mul_lt_mul_of_pos_left hy (by positivity)).trans_eq
            (mul_div_cancel₀ η (by positivity)))⟩
  have hKc : IsCompact (closure (range u)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi
      fun x ↦ ⟨Metric.closedBall 0 M, isCompact_closedBall 0 M, fun n ↦
        mem_closedBall_zero_iff.mpr (by
          simpa [uext, u, Set.projIcc_of_mem zero_le_one x.2, Real.norm_eq_abs] using
            hu_val_le n x.1 x.2)⟩
  obtain ⟨φ, -, σ, hσ, hlim⟩ := hKc.tendsto_subseq fun n ↦ subset_closure (mem_range_self n)
  have hφ_ne_zero : φ ≠ 0 := fun hφ0 ↦
    not_tendsto_zero_symmPosSol_of_lt_pi_sq hp hh hμ
      (hlam_tend.comp hσ.tendsto_atTop) (fun k ↦ hlam_lt (σ k)) (hφ0 ▸ hlim)
  let φext : ℝ → ℝ := fun x ↦ φ (Set.projIcc (0 : ℝ) 1 zero_le_one x)
  have hφ_cont : Continuous φext :=
    φ.continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one))
  have hunif :
      TendstoUniformly (fun k (x : Set.Icc (0 : ℝ) 1) ↦ uext (σ k) x.1) (fun x ↦ φ x) atTop := by
    have heq : (fun k (x : Set.Icc (0 : ℝ) 1) ↦ uext (σ k) x.1) = fun k x ↦ u (σ k) x := by
      ext k x; simp [uext, Set.projIcc_of_mem zero_le_one x.2]
    rw [heq]; exact ContinuousMap.tendsto_iff_tendstoUniformly.mp hlim
  have hφ_le_M : ∀ x ∈ Set.Icc (0 : ℝ) 1, |φext x| ≤ M := fun x hx ↦ by
    have hev : φext x = φ ⟨x, hx⟩ := by simp [φext, Set.projIcc_of_mem zero_le_one hx]
    rw [hev]
    exact le_of_tendsto (continuous_abs.tendsto _ |>.comp (hunif.tendsto_at ⟨x, hx⟩))
      (Eventually.of_forall fun k ↦ hu_val_le (σ k) x hx)
  have hφ_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φext x := fun x hx ↦ by
    have hev : φext x = φ ⟨x, hx⟩ := by simp [φext, Set.projIcc_of_mem zero_le_one hx]
    exact hev ▸ ge_of_tendsto' (hunif.tendsto_at ⟨x, hx⟩)
      fun k ↦ (hu_symm (σ k)).1.nonneg hx
  have hφ_pos : ∃ x ∈ Set.Icc (0 : ℝ) 1, 0 < φext x := by
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Set.Icc (0 : ℝ) 1, φ x₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hφ_ne_zero (ContinuousMap.ext hall)
    have hev : φext x₀.1 = φ x₀ := by simp [φext, Set.projIcc_of_mem zero_le_one x₀.2]
    exact ⟨x₀.1, x₀.2, lt_of_le_of_ne (hφ_nn x₀.1 x₀.2) (hev ▸ hx₀.symm)⟩
  have hφ_sym : IsSymmetricIcc01 φext := by
    rw [isSymmetricIcc01_iff]
    intro x hx
    have h1x : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hev1 : φext (1 - x) = φ ⟨1 - x, h1x⟩ := by
      simp [φext, Set.projIcc_of_mem zero_le_one h1x]
    have hev2 : φext x = φ ⟨x, hx⟩ := by simp [φext, Set.projIcc_of_mem zero_le_one hx]
    rw [hev1, hev2]
    exact tendsto_nhds_unique (hunif.tendsto_at ⟨1 - x, h1x⟩)
      ((hunif.tendsto_at ⟨x, hx⟩).congr fun k ↦ ((hu_symm (σ k)).2 x hx).symm)
  let rhs : ℕ → ℝ → ℝ := fun k y ↦
    lam (σ k) * uext (σ k) y + mooreNehariWeight h y * superlinearPow p (uext (σ k) y)
  let rhsLim : ℝ → ℝ := fun y ↦
    μ * φext y + mooreNehariWeight h y * superlinearPow p (φext y)
  have hrhs_int : ∀ k, IntervalIntegrable (rhs k) volume 0 1 := fun k ↦
    IsMooreNehariSol.intervalIntegrable_rhs hp.le (hu_c1 (σ k)).continuousOn
  have hrhsLim_int : IntervalIntegrable rhsLim volume 0 1 :=
    IsMooreNehariSol.intervalIntegrable_rhs hp.le hφ_cont.continuousOn
  have hrhs_diff : TendstoUniformlyOn (fun k y ↦ rhs k y - rhsLim y) 0 atTop (Set.Icc 0 1) := by
    have huc_pow : UniformContinuousOn (superlinearPow p) (Set.Icc (-M) M) :=
      isCompact_Icc.uniformContinuousOn_of_continuous (continuous_superlinearPow hp.le).continuousOn
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    obtain ⟨δp, hδp_pos, hδp⟩ := Metric.uniformContinuousOn_iff.mp huc_pow (η / 3) (by positivity)
    let c₁ : ℝ := M + 1
    let c₂ : ℝ := |μ| + 1
    have h1 : ∀ᶠ k in atTop, |lam (σ k) - μ| < η / (3 * c₁) := by
      simpa [Real.dist_eq] using Metric.tendsto_nhds.mp (hlam_tend.comp hσ.tendsto_atTop)
        (η / (3 * c₁)) (by positivity)
    have h2 : ∀ᶠ k in atTop, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        |uext (σ k) y - φext y| < min (η / (3 * c₂)) δp := by
      filter_upwards [Metric.tendstoUniformly_iff.mp hunif
        (min (η / (3 * c₂)) δp) (lt_min (by positivity) hδp_pos)] with k hk y hy
      have hky := hk ⟨y, hy⟩
      rw [dist_comm, Real.dist_eq] at hky
      simpa [φext, Set.projIcc_of_mem zero_le_one hy] using hky
    filter_upwards [h1, h2] with k hk1 hk2 y hy
    rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs]
    have hsplit : rhs k y - rhsLim y =
        (lam (σ k) - μ) * uext (σ k) y + μ * (uext (σ k) y - φext y) +
          mooreNehariWeight h y * (superlinearPow p (uext (σ k) y) - superlinearPow p (φext y)) :=
      by dsimp only [rhs, rhsLim]; ring
    have hb1 : |(lam (σ k) - μ) * uext (σ k) y| ≤ η / 3 := by
      rw [abs_mul]
      calc |lam (σ k) - μ| * |uext (σ k) y|
          ≤ (η / (3 * c₁)) * c₁ := mul_le_mul hk1.le
              ((hu_val_le (σ k) y hy).trans (by dsimp [c₁]; linarith))
              (abs_nonneg _) (by positivity)
        _ = η / 3 := by field_simp [show c₁ ≠ 0 by positivity]
    have hb2 : |μ * (uext (σ k) y - φext y)| ≤ η / 3 := by
      rw [abs_mul]
      calc |μ| * |uext (σ k) y - φext y|
          ≤ c₂ * (η / (3 * c₂)) := mul_le_mul (by dsimp [c₂]; linarith)
              ((hk2 y hy).le.trans (min_le_left _ _)) (abs_nonneg _) (by positivity)
        _ = η / 3 := by field_simp [show c₂ ≠ 0 by positivity]
    have hb3 : |mooreNehariWeight h y *
        (superlinearPow p (uext (σ k) y) - superlinearPow p (φext y))| < η / 3 := by
      have hp_lt : |superlinearPow p (uext (σ k) y) - superlinearPow p (φext y)| < η / 3 := by
        simpa [Real.dist_eq] using hδp (uext (σ k) y) (abs_le.mp (hu_val_le (σ k) y hy))
          (φext y) (abs_le.mp (hφ_le_M y hy))
          (by simpa [Real.dist_eq] using (hk2 y hy).trans_le (min_le_right _ _))
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_mooreNehariWeight_le_one h y)).trans_lt hp_lt
    rw [hsplit]
    linarith [abs_add_three ((lam (σ k) - μ) * uext (σ k) y)
      (μ * (uext (σ k) y - φext y))
      (mooreNehariWeight h y * (superlinearPow p (uext (σ k) y) - superlinearPow p (φext y)))]
  have hu_green : ∀ k, EqOn (uext (σ k)) (dirichletGreen01 (rhs k)) (Set.Icc 0 1) := fun k x hx ↦
    ((isMooreNehariSol_iff_dirichletGreen01 hp.le).mp (hu_symm (σ k)).1.isSol).2 x hx
  have hgreen_unif : TendstoUniformlyOn (fun k x ↦ dirichletGreen01 (rhs k) x)
      (dirichletGreen01 rhsLim) atTop (Set.Icc 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hrhs_diff (η / 2) (half_pos hη)]
      with k hk x hx
    rw [dist_comm, Real.dist_eq, ← dirichletGreen01_sub (hrhs_int k) hrhsLim_int hx]
    have hbnd : ∀ y ∈ Set.Icc (0 : ℝ) 1, |rhs k y - rhsLim y| ≤ η / 2 := fun y hy ↦ by
      have hy' := hk y hy
      rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs] at hy'
      exact hy'.le
    exact (abs_dirichletGreen01_le ((hrhs_int k).sub hrhsLim_int) hbnd hx).trans_lt
      (half_lt_self hη)
  have hφ_green : EqOn φext (dirichletGreen01 rhsLim) (Set.Icc 0 1) := fun x hx ↦ by
    have hev : φext x = φ ⟨x, hx⟩ := by simp [φext, Set.projIcc_of_mem zero_le_one hx]
    exact tendsto_nhds_unique (hev ▸ hunif.tendsto_at ⟨x, hx⟩)
      ((hgreen_unif.tendsto_at hx).congr fun k ↦ (hu_green k hx).symm)
  have hφ_sol : IsSymmPosMooreNehariSolC0 p μ h φ := by
    rw [isSymmPosMooreNehariSolC0_def]
    exact ⟨⟨(isMooreNehariSol_iff_dirichletGreen01 hp.le).mpr ⟨hφ_cont.continuousOn, hφ_green⟩,
      hφ_nn, hφ_pos⟩, hφ_sym⟩
  have hφ_eq_symm : φ = symmPosSol p μ h := eq_symmPosSol_of_isSymmPosMooreNehariSolC0 hp hh hφ_sol
  let uμ : ℝ → ℝ := fun x ↦ symmPosSol p μ h (Set.projIcc (0 : ℝ) 1 zero_le_one x)
  have huμ_c1 : ContDiffOn ℝ 1 uμ (Set.Icc 0 1) :=
    (isPosMooreNehariSolC0_symmPosSol hp hh hμ).isSol.contDiffOn
  have huμ_eq_φext : uμ = φext := by
    ext x; simp [uμ, φext, hφ_eq_symm]
  have hder_unif : TendstoUniformlyOn (fun k ↦ derivWithin (uext (σ k)) (Set.Icc 0 1))
      (derivWithin uμ (Set.Icc 0 1)) atTop (Set.Icc 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hrhs_diff (η / 3) (by positivity)]
      with k hk x hx
    rw [dist_comm, Real.dist_eq,
      derivWithin_congr (hu_green k) (hu_green k hx),
      huμ_eq_φext, derivWithin_congr hφ_green (hφ_green hx)]
    have hdiff_der : derivWithin (dirichletGreen01 (rhs k)) (Set.Icc 0 1) x -
        derivWithin (dirichletGreen01 rhsLim) (Set.Icc 0 1) x =
        derivWithin (dirichletGreen01 (fun y ↦ rhs k y - rhsLim y)) (Set.Icc 0 1) x := by
      have hd1 := hasDerivWithinAt_dirichletGreen01 (hrhs_int k) hx
      have hd2 := hasDerivWithinAt_dirichletGreen01 hrhsLim_int hx
      have hd_sub := HasDerivWithinAt.congr (HasDerivWithinAt.sub hd1 hd2)
        (fun z hz ↦ dirichletGreen01_sub (hrhs_int k) hrhsLim_int hz)
        (dirichletGreen01_sub (hrhs_int k) hrhsLim_int hx)
      have hud := uniqueDiffOn_Icc zero_lt_one x hx
      rw [hd1.derivWithin hud, hd2.derivWithin hud]
      exact (hd_sub.derivWithin hud).symm
    rw [hdiff_der]
    have hbnd : ∀ y ∈ Set.Icc (0 : ℝ) 1, |rhs k y - rhsLim y| ≤ η / 3 := fun y hy ↦ by
      have hy' := hk y hy
      rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs] at hy'
      exact hy'.le
    exact (abs_derivWithin_dirichletGreen01_le ((hrhs_int k).sub hrhsLim_int) hbnd hx).trans_lt
      (by linarith)
  have hu_unif : TendstoUniformlyOn (fun k ↦ uext (σ k)) uμ atTop (Set.Icc 0 1) := by
    have heq_f : uμ ∘ Subtype.val = fun x : Set.Icc (0 : ℝ) 1 ↦ φ x := by
      ext x; simp [uμ, Set.projIcc_of_mem zero_le_one x.2, hφ_eq_symm]
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe, heq_f]
    exact hunif
  have hc1_tend : Tendsto (fun k ↦ symmPosSolC1 p (lam (σ k)) h) atTop
      (𝓝 (symmPosSolC1 p μ h)) := by
    have heq_seq : (fun k ↦ symmPosSolC1 p (lam (σ k)) h) =
        fun k ↦ toC1UnitInterval (uext (σ k)) (hu_c1 (σ k)) :=
      funext fun k ↦ symmPosSolC1_of_lt_pi_sq hp hh (hlam_lt (σ k))
    rw [heq_seq, symmPosSolC1_of_lt_pi_sq hp hh hμ,
      tendsto_toC1UnitInterval_iff (fun k ↦ hu_c1 (σ k)) huμ_c1]
    exact ⟨hu_unif, hder_unif⟩
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hc1_tend ε hε)
  exact lt_irrefl _ ((hdist_ge (σ K)).trans_lt (hK K le_rfl))

/-- Global continuity of the symmetric positive solution map `λ ↦ symmPosSolC1 p lam h` in
`C1UnitInterval` across the entire real line. -/
theorem continuous_symmPosSolC1 (p h : ℝ) :
    Continuous (fun lam ↦ symmPosSolC1 p lam h) := by
  by_cases hdom : 1 < p ∧ h ∈ Set.Ico (0 : ℝ) 1
  · rcases hdom with ⟨hp, hh⟩
    rw [continuous_iff_continuousAt]
    intro μ
    rcases lt_trichotomy μ (Real.pi ^ 2) with hlt | rfl | hgt
    · exact continuousAt_symmPosSolC1_of_lt_pi_sq hp hh hlt
    · rw [Metric.continuousAt_iff]
      intro ε hε
      have hleft := Metric.tendsto_nhdsWithin_nhds.mp
        (tendsto_symmPosSolC1_nhdsLT_pi_sq hp hh) ε hε
      rcases hleft with ⟨δ, hδ_pos, hδ⟩
      refine ⟨δ, hδ_pos, fun {lam} hlam_dist ↦ ?_⟩
      rw [symmPosSolC1_of_ge_pi_sq le_rfl]
      rcases lt_or_ge lam (Real.pi ^ 2) with hlam_lt | hlam_ge
      · exact hδ hlam_lt hlam_dist
      · simpa [symmPosSolC1_of_ge_pi_sq hlam_ge] using hε
    · refine (continuousAt_const (y := (0 : C1UnitInterval))).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with lam hlam
      exact symmPosSolC1_of_ge_pi_sq hlam.le
  · have hzero : (fun lam ↦ symmPosSolC1 p lam h) = fun _ ↦ 0 := funext fun lam ↦ by
      by_cases hp : 1 < p
      · exact symmPosSolC1_of_notMem_Ico fun hh ↦ hdom ⟨hp, hh⟩
      · exact symmPosSolC1_of_le_one (not_lt.mp hp)
    rw [hzero]
    exact continuous_const

/-- Continuity of `λ ↦ symmPosSolC1 p lam h` on `(-∞, π²]`. -/
theorem continuousOn_symmPosSolC1_Iic (p h : ℝ) :
    ContinuousOn (fun lam ↦ symmPosSolC1 p lam h) (Set.Iic (Real.pi ^ 2)) :=
  (continuous_symmPosSolC1 p h).continuousOn

/-- Global continuity of the symmetric positive solution map `λ ↦ symmPosSol p lam h` in
`C([0, 1], ℝ)` across the entire real line. -/
theorem continuous_symmPosSol (p h : ℝ) :
    Continuous (fun lam ↦ symmPosSol p lam h) := by
  have heq : (fun lam ↦ symmPosSol p lam h) = fun lam ↦ toC0CLM (symmPosSolC1 p lam h) :=
    funext fun lam ↦ (toC0CLM_symmPosSolC1 p lam h).symm
  rw [heq]
  exact toC0CLM.continuous.comp (continuous_symmPosSolC1 p h)

/-- Continuity of `λ ↦ symmPosSol p lam h` on `(-∞, π²]`. -/
theorem continuousOn_symmPosSol_Iic (p h : ℝ) :
    ContinuousOn (fun lam ↦ symmPosSol p lam h) (Set.Iic (Real.pi ^ 2)) :=
  (continuous_symmPosSol p h).continuousOn

/-! ### 2. Bifurcation Norm-Vanishing Characterization at `λ = π²` -/

/-- Left-limit bifurcation norm-vanishing equivalence: for `1 < p`, `h ∈ [0, 1)`, and `σ ≤ π²`,
`lim_{λ → σ⁻} ‖symmPosSol p lam h‖ = 0` holds if and only if `σ = π²`. -/
theorem tendsto_norm_symmPosSol_nhdsLT_zero_iff {p h σ : ℝ} (hp : 1 < p)
    (hh : h ∈ Set.Ico (0 : ℝ) 1) (hσ : σ ≤ Real.pi ^ 2) :
    Tendsto (fun lam ↦ ‖symmPosSol p lam h‖) (𝓝[<] σ) (𝓝 0) ↔ σ = Real.pi ^ 2 := by
  constructor
  · intro ht
    rcases hσ.eq_or_lt with rfl | hlt
    · rfl
    · have hseq : Tendsto (fun n : ℕ ↦ σ - 1 / ((n : ℝ) + 1)) atTop (𝓝[<] σ) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun n ↦ sub_lt_self σ (by positivity))
        have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
          simpa [one_div, Function.comp_def] using
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub hinv
      have hc : Tendsto (fun lam ↦ ‖symmPosSol p lam h‖) (𝓝[<] σ) (𝓝 ‖symmPosSol p σ h‖) :=
        (((continuous_symmPosSol p h).norm).tendsto σ).mono_left nhdsWithin_le_nhds
      have hnorm0 : ‖symmPosSol p σ h‖ = 0 :=
        tendsto_nhds_unique (hc.comp hseq) (ht.comp hseq)
      exact False.elim ((norm_symmPosSol_pos hp hh hlt).ne' hnorm0)
  · rintro rfl
    have hc := (((continuous_symmPosSol p h).norm).tendsto (Real.pi ^ 2)).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio (Real.pi ^ 2)))
    rwa [symmPosSol_of_ge_pi_sq le_rfl, norm_zero] at hc

/-- Within-`(-∞, π²]` bifurcation norm-vanishing equivalence: for `1 < p`, `h ∈ [0, 1)`, and
`σ ≤ π²`, `lim_{λ → σ, λ ≤ π²} ‖symmPosSol p lam h‖ = 0` holds if and only if `σ = π²`. -/
theorem tendsto_norm_symmPosSol_nhdsWithin_Iic_zero_iff {p h σ : ℝ} (hp : 1 < p)
    (hh : h ∈ Set.Ico (0 : ℝ) 1) (hσ : σ ≤ Real.pi ^ 2) :
    Tendsto (fun lam ↦ ‖symmPosSol p lam h‖) (𝓝[Set.Iic (Real.pi ^ 2)] σ) (𝓝 0) ↔
      σ = Real.pi ^ 2 := by
  constructor
  · intro ht
    exact (tendsto_norm_symmPosSol_nhdsLT_zero_iff hp hh hσ).mp
      (ht.mono_left (nhdsWithin_mono σ fun _ hx ↦ le_trans (le_of_lt hx) hσ))
  · rintro rfl
    have hc := (((continuous_symmPosSol p h).norm).tendsto (Real.pi ^ 2)).mono_left
      (nhdsWithin_le_nhds (s := Set.Iic (Real.pi ^ 2)))
    rwa [symmPosSol_of_ge_pi_sq le_rfl, norm_zero] at hc

/-! ### 3. Connected Component Parameterization, Subcomponent Inclusion, and Finding `(F1)` -/

/-- Definitional unfolding of `posSolClosure`. -/
theorem posSolClosure_def (p h : ℝ) :
    posSolClosure p h =
      closure { q : ℝ × C(Set.Icc (0 : ℝ) 1, ℝ) | IsPosMooreNehariSolC0 p q.1 h q.2 } := rfl

/-- Definitional unfolding of `symmPosSolClosure`. -/
theorem symmPosSolClosure_def (p h : ℝ) :
    symmPosSolClosure p h =
      closure { q : ℝ × C(Set.Icc (0 : ℝ) 1, ℝ) | IsSymmPosMooreNehariSolC0 p q.1 h q.2 } := rfl

/-- Definitional unfolding of `posSolComponent`. -/
theorem posSolComponent_def (p h : ℝ) :
    posSolComponent p h = connectedComponentIn (posSolClosure p h) (Real.pi ^ 2, 0) := rfl

/-- Definitional unfolding of `symmPosSolComponent`. -/
theorem symmPosSolComponent_def (p h : ℝ) :
    symmPosSolComponent p h = connectedComponentIn (symmPosSolClosure p h) (Real.pi ^ 2, 0) := rfl

/-- For `1 < p` and `h ∈ [0, 1)`, the symmetric positive solution closure `symmPosSolClosure p h`
coincides with the graph curve `{(λ, symmPosSol p λ h) : λ ∈ (-∞, π²]}`. -/
theorem symmPosSolClosure_eq_image_Iic {p h : ℝ} (hp : 1 < p) (hh : h ∈ Set.Ico (0 : ℝ) 1) :
    symmPosSolClosure p h =
      (fun lam ↦ (lam, symmPosSol p lam h)) '' Set.Iic (Real.pi ^ 2) := by
  rw [symmPosSolClosure_def]
  let G : Set (ℝ × C(Set.Icc (0 : ℝ) 1, ℝ)) :=
    { q | q.1 ≤ Real.pi ^ 2 ∧ q.2 = symmPosSol p q.1 h }
  have hG_eq : (fun lam ↦ (lam, symmPosSol p lam h)) '' Set.Iic (Real.pi ^ 2) = G := by
    ext ⟨lam, u⟩
    simp only [Set.mem_image, Set.mem_Iic, Prod.mk.injEq, G, Set.mem_ofPred]
    exact ⟨fun ⟨l, hl, hl_eq, hu_eq⟩ ↦ ⟨hl_eq ▸ hl, by rw [← hl_eq, ← hu_eq]⟩,
      fun ⟨hl, hu⟩ ↦ ⟨lam, hl, rfl, hu.symm⟩⟩
  rw [hG_eq]
  have hG_closed : IsClosed G :=
    (isClosed_le continuous_fst continuous_const).inter
      (isClosed_eq continuous_snd ((continuous_symmPosSol p h).comp continuous_fst))
  refine Subset.antisymm (closure_minimal ?_ hG_closed) ?_
  · intro q hq
    exact ⟨(lt_pi_sq_of_isPosMooreNehariSol hp hh hq.1).le,
      eq_symmPosSol_of_isSymmPosMooreNehariSolC0 hp hh hq⟩
  · rintro ⟨lam, u⟩ hq
    obtain ⟨hlam_le, rfl⟩ : lam ≤ Real.pi ^ 2 ∧ u = symmPosSol p lam h := hq
    rcases hlam_le.eq_or_lt with rfl | hlt
    · let lseq : ℕ → ℝ := fun n ↦ Real.pi ^ 2 - 1 / ((n : ℝ) + 1)
      have hl_lt : ∀ n, lseq n < Real.pi ^ 2 := fun n ↦ sub_lt_self _ (by positivity)
      have hl_tend : Tendsto lseq atTop (𝓝 (Real.pi ^ 2)) := by
        have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
          simpa [one_div, Function.comp_def] using
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [lseq] using tendsto_const_nhds.sub hinv
      exact mem_closure_of_tendsto
        (hl_tend.prodMk_nhds ((continuous_symmPosSol p h).tendsto (Real.pi ^ 2) |>.comp hl_tend))
        (Eventually.of_forall fun n ↦ isSymmPosMooreNehariSolC0_symmPosSol hp hh (hl_lt n))
    · exact subset_closure (isSymmPosMooreNehariSolC0_symmPosSol hp hh hlt)

/-- For `1 < p` and `h ∈ [0, 1)`, the connected component `symmPosSolComponent p h` equals the
continuous curve `{(λ, symmPosSol p λ h) : λ ∈ (-∞, π²]}`. -/
theorem symmPosSolComponent_eq_image_Iic {p h : ℝ} (hp : 1 < p) (hh : h ∈ Set.Ico (0 : ℝ) 1) :
    symmPosSolComponent p h =
      (fun lam ↦ (lam, symmPosSol p lam h)) '' Set.Iic (Real.pi ^ 2) := by
  rw [symmPosSolComponent_def, symmPosSolClosure_eq_image_Iic hp hh]
  let S := (fun lam ↦ (lam, symmPosSol p lam h)) '' Set.Iic (Real.pi ^ 2)
  have hpt : ((Real.pi ^ 2 : ℝ), (0 : C(Set.Icc (0 : ℝ) 1, ℝ))) ∈ S :=
    ⟨Real.pi ^ 2, le_rfl, Prod.ext rfl (symmPosSol_of_ge_pi_sq le_rfl)⟩
  have hpre : IsPreconnected S :=
    isPreconnected_Iic.image _ (continuous_id.prodMk (continuous_symmPosSol p h)).continuousOn
  exact Subset.antisymm (connectedComponentIn_subset _ _)
    (hpre.subset_connectedComponentIn hpt Subset.rfl)

/-- The trivial bifurcation point `(π², 0)` belongs to `symmPosSolComponent p h` for `1 < p` and
`h ∈ [0, 1)`. -/
theorem pi_sq_zero_mem_symmPosSolComponent {p h : ℝ} (hp : 1 < p)
    (hh : h ∈ Set.Ico (0 : ℝ) 1) :
    (Real.pi ^ 2, 0) ∈ symmPosSolComponent p h := by
  rw [symmPosSolComponent_eq_image_Iic hp hh]
  exact ⟨Real.pi ^ 2, le_rfl, Prod.ext rfl (symmPosSol_of_ge_pi_sq le_rfl)⟩

/-- Spectral projection identity `𝒫_λ(𝒞_{h, s}^+) = (-∞, π²]` for the symmetric positive
component. -/
theorem fst_image_symmPosSolComponent {p h : ℝ} (hp : 1 < p) (hh : h ∈ Set.Ico (0 : ℝ) 1) :
    Prod.fst '' symmPosSolComponent p h = Set.Iic (Real.pi ^ 2) := by
  rw [symmPosSolComponent_eq_image_Iic hp hh, ← Set.image_comp]
  simp

/-- Pointwise membership characterization of `symmPosSolComponent p h`: every element `(λ, u)` is
either the trivial bifurcation point `(π², 0)` or satisfies `λ < π²` with `u` equal to the unique
symmetric positive solution `symmPosSol p λ h`. -/
theorem mem_symmPosSolComponent_iff {p h : ℝ} (hp : 1 < p) (hh : h ∈ Set.Ico (0 : ℝ) 1)
    {q : ℝ × C(Set.Icc (0 : ℝ) 1, ℝ)} :
    q ∈ symmPosSolComponent p h ↔
      (q.1 = Real.pi ^ 2 ∧ q.2 = 0) ∨
        (q.1 < Real.pi ^ 2 ∧ q.2 = symmPosSol p q.1 h ∧
          IsSymmPosMooreNehariSolC0 p q.1 h q.2) := by
  rw [symmPosSolComponent_eq_image_Iic hp hh]
  constructor
  · rintro ⟨lam, hlam_le, rfl⟩
    rcases hlam_le.eq_or_lt with rfl | hlt
    · exact Or.inl ⟨rfl, symmPosSol_of_ge_pi_sq le_rfl⟩
    · exact Or.inr ⟨hlt, rfl, isSymmPosMooreNehariSolC0_symmPosSol hp hh hlt⟩
  · rintro (⟨hq1, hq2⟩ | ⟨hlt, hq2, _⟩)
    · exact ⟨Real.pi ^ 2, le_rfl,
        Prod.ext hq1.symm ((symmPosSol_of_ge_pi_sq le_rfl).trans hq2.symm)⟩
    · exact ⟨q.1, hlt.le, Prod.ext rfl hq2.symm⟩

/-- Inclusion `symmPosSolClosure p h ⊆ posSolClosure p h` of solution closures. -/
theorem symmPosSolClosure_subset_posSolClosure (p h : ℝ) :
    symmPosSolClosure p h ⊆ posSolClosure p h := by
  rw [symmPosSolClosure_def, posSolClosure_def]
  exact closure_mono fun _ hq ↦ hq.1

/-- Subcomponent inclusion `𝒞_{h, s}^+ ⊆ 𝒞_h^+`: the symmetric positive component is a
subcomponent of the positive solution component bifurcating from `(π², 0)`. -/
theorem symmPosSolComponent_subset_posSolComponent {p h : ℝ} (hp : 1 < p)
    (hh : h ∈ Set.Ico (0 : ℝ) 1) :
    symmPosSolComponent p h ⊆ posSolComponent p h := by
  rw [posSolComponent_def]
  have hpre : IsPreconnected (symmPosSolComponent p h) := by
    rw [symmPosSolComponent_eq_image_Iic hp hh]
    exact isPreconnected_Iic.image _ (continuous_id.prodMk (continuous_symmPosSol p h)).continuousOn
  exact hpre.subset_connectedComponentIn (pi_sq_zero_mem_symmPosSolComponent hp hh)
    (by rw [symmPosSolComponent_def]
        exact (connectedComponentIn_subset _ _).trans (symmPosSolClosure_subset_posSolClosure p h))

/-- The trivial bifurcation point `(π², 0)` belongs to `posSolComponent p h` for `1 < p` and
`h ∈ [0, 1)`. -/
theorem pi_sq_zero_mem_posSolComponent {p h : ℝ} (hp : 1 < p) (hh : h ∈ Set.Ico (0 : ℝ) 1) :
    (Real.pi ^ 2, 0) ∈ posSolComponent p h :=
  symmPosSolComponent_subset_posSolComponent hp hh (pi_sq_zero_mem_symmPosSolComponent hp hh)

/-- Spectral projection identity `𝒫_λ(𝒞_h^+) = (-∞, π²]` for the positive solution component. -/
theorem fst_image_posSolComponent {p h : ℝ} (hp : 1 < p) (hh : h ∈ Set.Ico (0 : ℝ) 1) :
    Prod.fst '' posSolComponent p h = Set.Iic (Real.pi ^ 2) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨q, hq, rfl⟩
    rw [posSolComponent_def] at hq
    have hq_cl : q ∈ posSolClosure p h := connectedComponentIn_subset _ _ hq
    have hsub : posSolClosure p h ⊆ { r : ℝ × C(Set.Icc (0 : ℝ) 1, ℝ) | r.1 ≤ Real.pi ^ 2 } := by
      rw [posSolClosure_def]
      exact closure_minimal (fun r hr ↦ (lt_pi_sq_of_isPosMooreNehariSol hp hh hr).le)
        (isClosed_le continuous_fst continuous_const)
    exact hsub hq_cl
  · rw [← fst_image_symmPosSolComponent hp hh]
    exact Set.image_mono (symmPosSolComponent_subset_posSolComponent hp hh)

/-- Summary of the symmetric positive curve structure: unique symmetric positive solution below
`π²`, continuity on `(-∞, π²]`, exact curve parameterization of `symmPosSolComponent p h`, and
subcomponent inclusion in `posSolComponent p h`. -/
theorem finding_F1_symmetric_curve {p h : ℝ} (hp : 1 < p) (hh : h ∈ Set.Ico (0 : ℝ) 1) :
    (∀ lam < Real.pi ^ 2, ∃! u : C(Set.Icc (0 : ℝ) 1, ℝ),
      IsSymmPosMooreNehariSolC0 p lam h u) ∧
      ContinuousOn (fun lam ↦ symmPosSol p lam h) (Set.Iic (Real.pi ^ 2)) ∧
      symmPosSolComponent p h =
        (fun lam ↦ (lam, symmPosSol p lam h)) '' Set.Iic (Real.pi ^ 2) ∧
      symmPosSolComponent p h ⊆ posSolComponent p h :=
  ⟨fun _ hlam ↦ existsUnique_isSymmPosMooreNehariSolC0 hp hh hlam,
    continuousOn_symmPosSol_Iic p h,
    symmPosSolComponent_eq_image_Iic hp hh,
    symmPosSolComponent_subset_posSolComponent hp hh⟩

/-- Concrete non-vacuity witness for `symmPosSolComponent` and `posSolComponent` at
`p = 3` and `h = 1 / 2`. -/
theorem exists_symmPosSolComponent_witness :
    ((0 : ℝ), symmPosSol 3 0 (1 / 2)) ∈ symmPosSolComponent 3 (1 / 2) ∧
      symmPosSol 3 0 (1 / 2) ≠ 0 ∧
      ((Real.pi ^ 2 : ℝ), (0 : C(Set.Icc (0 : ℝ) 1, ℝ))) ∈ symmPosSolComponent 3 (1 / 2) ∧
      symmPosSolComponent 3 (1 / 2) ⊆ posSolComponent 3 (1 / 2) := by
  have hp : (1 : ℝ) < 3 := by norm_num
  have hh : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h0_lt : (0 : ℝ) < Real.pi ^ 2 := by positivity
  refine ⟨?_, ?_, pi_sq_zero_mem_symmPosSolComponent hp hh,
    symmPosSolComponent_subset_posSolComponent hp hh⟩
  · rw [symmPosSolComponent_eq_image_Iic hp hh]
    exact ⟨0, h0_lt.le, rfl⟩
  · intro hzero
    have hpos := norm_symmPosSol_pos hp hh h0_lt
    rw [hzero, norm_zero] at hpos
    exact lt_irrefl 0 hpos

end Papers.arxiv_2505_00431

end
