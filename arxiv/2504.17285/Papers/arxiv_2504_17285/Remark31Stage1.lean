module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yanyan Dong and Zhibing Zhang, "Some remarks on
Liouville type theorems for the 3D steady tropical climate model", arXiv:2504.17285 (v1),
https://arxiv.org/abs/2504.17285. Original paper copyright (c) 2025 Yanyan Dong and Zhibing Zhang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2504_17285.EnergyInequality
public import Papers.arxiv_2504_17285.EnergyLimits
public import Papers.arxiv_2504_17285.Iteration

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stage-1 Energy Boundedness Helpers for Remark 3.1

In Lean with standard axioms, this module provides the Poincaré–Sobolev shell bound for
`annularZBar`, `liminf`/`limsup` sequence extraction, and unified Stage-1 radial absorption
estimates used by Remark 3.1 (`\label{Rem3.1}`, lines 746–769 of `main.tex`) of Dong–Zhang
(`arXiv:2504.17285v1`).

## Main declarations

* `Papers.«arxiv-2504.17285».annularZBar_le_poincareSobolev_annularZPrime`:
  Poincaré–Sobolev shell bound converting `annularZPrime γ λ R θ` to `annularZBar γ r R θ`
  with `r = 3λ / (3 - λ)`.
* `Papers.«arxiv-2504.17285».exists_seq_of_liminf_zero_and_limsup_lt_top`: sequence extraction
  `R_j → +∞` from `liminf f = 0` and `limsup g < ⊤`.
* `Papers.«arxiv-2504.17285».r31_energyBall_bdd`: uniform `energyBall` boundedness valid for all
  `3 / 2 < p ≤ 9 / 2`.

## Source correspondence

* `main.tex` (`arXiv:2504.17285v1`), Section 2, Lemma 2.2
  (`\label{Lem2.2}`), and Section 3, Remark 3.1 (`\label{Rem3.1}`, lines 746–769).

## Formalization notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_17285

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient NNReal

private abbrev Euc3 := EuclideanSpace ℝ (Fin 3)

/-! ## 1. Poincaré–Sobolev Shell Bound and Sequence Extraction Helpers -/

/-- Shell Poincaré–Sobolev bound converting `Z'_{γ,λ,R}(θ)` to `\overline{Z}_{γ,r,R}(θ)` for
`r = 3λ / (3 - λ)` (`1 ≤ λ ≤ 2`, `R > 0`). -/
lemma annularZBar_le_poincareSobolev_annularZPrime {lam γ R : ℝ}
    {θ : EuclideanSpace ℝ (Fin 3) → ℝ} (hlam1 : 1 ≤ lam) (hlam2 : lam ≤ 2) (hR : 0 < R)
    (hθ : ContDiff ℝ 1 θ) :
    annularZBar γ (3 * lam / (3 - lam)) R θ ≤
      poincareSobolevShell3Const lam * annularZPrime γ lam R θ := by
  have hlam3 : lam < 3 := by linarith
  have hps := lpNorm_sub_setAverage_le_poincareSobolevShell3Const hlam1 hlam3 hR hθ
  rw [annularZBar_def, annularZPrime_def]
  have hps' : MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean R θ)
        (ENNReal.ofReal (3 * lam / (3 - lam))) (volume.restrict (annulusSet R (2 * R))) ≤
      poincareSobolevShell3Const lam *
        MeasureTheory.lpNorm (gradient θ) (ENNReal.ofReal lam)
          (volume.restrict (annulusSet R (2 * R))) := by
    simpa only [← annulusSet_def, ← thetaMean_def] using hps
  calc R ^ (-γ) * MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean R θ)
        (ENNReal.ofReal (3 * lam / (3 - lam))) (volume.restrict (annulusSet R (2 * R)))
      ≤ R ^ (-γ) * (poincareSobolevShell3Const lam *
          MeasureTheory.lpNorm (gradient θ) (ENNReal.ofReal lam)
            (volume.restrict (annulusSet R (2 * R)))) :=
        mul_le_mul_of_nonneg_left hps' (Real.rpow_nonneg hR.le _)
    _ = poincareSobolevShell3Const lam * (R ^ (-γ) *
          MeasureTheory.lpNorm (gradient θ) (ENNReal.ofReal lam)
            (volume.restrict (annulusSet R (2 * R)))) := by ring

/-- From `liminf_{R → ∞} f R = 0` and `limsup_{R → ∞} g R < ∞` on `(0, ∞)`, extract a strictly
increasing sequence `R_j → +∞` along which `f (R_j) → 0` and `g (R_j) ≤ M`. -/
lemma exists_seq_of_liminf_zero_and_limsup_lt_top {f g : ℝ → ℝ}
    (hf_nn : ∀ R, 0 < R → 0 ≤ f R) (_hg_nn : ∀ R, 0 < R → 0 ≤ g R)
    (hf_lim : Filter.liminf (fun R : ℝ ↦ ENNReal.ofReal (f R)) Filter.atTop = 0)
    (hg_sup : Filter.limsup (fun R : ℝ ↦ ENNReal.ofReal (g R)) Filter.atTop < ⊤) :
    ∃ (R : ℕ → ℝ) (M : ℝ),
      (∀ j, 0 < R j) ∧ StrictMono R ∧ Filter.Tendsto R Filter.atTop Filter.atTop ∧
      0 < M ∧ Filter.Tendsto (fun j ↦ f (R j)) Filter.atTop (nhds 0) ∧
      (∀ j, g (R j) ≤ M) := by
  set L : ℝ≥0∞ := Filter.limsup (fun R : ℝ ↦ ENNReal.ofReal (g R)) Filter.atTop
  let M : ℝ := L.toReal + 1
  have hM_pos : 0 < M := by dsimp [M]; linarith [ENNReal.toReal_nonneg (a := L)]
  have hL_lt : L < ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal hg_sup.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2 (by dsimp [M]; linarith)
  have hev_g : ∀ᶠ R : ℝ in Filter.atTop, g R < M := by
    filter_upwards [Filter.eventually_lt_of_limsup_lt hL_lt (by isBoundedDefault),
      Filter.eventually_gt_atTop (0 : ℝ)] with R hRg _
    exact (ENNReal.ofReal_lt_ofReal_iff hM_pos).1 hRg
  obtain ⟨R_g, hR_g⟩ := Filter.eventually_atTop.1 hev_g
  have hstep : ∀ (j : ℕ) (r₀ : ℝ), ∃ R : ℝ, max (max r₀ R_g) ((j : ℝ) + 1) < R ∧
      f R < (1 : ℝ) / ((j : ℝ) + 1) ∧ g R ≤ M := by
    intro j r₀
    have heps : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 : ℝ) / ((j : ℝ) + 1)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    have hlt : Filter.liminf (fun R : ℝ ↦ ENNReal.ofReal (f R)) Filter.atTop <
        ENNReal.ofReal ((1 : ℝ) / ((j : ℝ) + 1)) := by
      simpa [hf_lim] using heps
    obtain ⟨R, hR_gt, hRf⟩ := Filter.frequently_atTop'.1
      (Filter.frequently_lt_of_liminf_lt (hu := by isBoundedDefault) hlt)
      (max (max r₀ R_g) ((j : ℝ) + 1))
    refine ⟨R, hR_gt, (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hRf, ?_⟩
    exact (hR_g R ((le_max_right r₀ R_g).trans (le_max_left _ _ |>.trans hR_gt.le))).le
  choose next hnext_gt hnext_f hnext_g using hstep
  let R : ℕ → ℝ := Nat.rec (next 0 0) (fun j rj ↦ next (j + 1) rj)
  have hR_pos : ∀ j, 0 < R j := fun j ↦ by
    cases j with
    | zero => exact lt_of_le_of_lt (by positivity) (hnext_gt 0 0)
    | succ j => exact lt_of_le_of_lt (by positivity) (hnext_gt (j + 1) (R j))
  have hR_mono : StrictMono R := strictMono_nat_of_lt_succ fun j ↦
    lt_of_le_of_lt ((le_max_left (R j) R_g).trans (le_max_left _ _)) (hnext_gt (j + 1) (R j))
  have hR_top : Filter.Tendsto R Filter.atTop Filter.atTop := by
    refine tendsto_atTop_mono (f := fun j : ℕ ↦ (j : ℝ)) (fun j ↦ ?_) tendsto_natCast_atTop_atTop
    cases j with
    | zero => push_cast; exact (hR_pos 0).le
    | succ j =>
      have h := hnext_gt (j + 1) (R j)
      have hle : ((j + 1 : ℕ) : ℝ) ≤ max (max (R j) R_g) (((j + 1 : ℕ) : ℝ) + 1) := by
        push_cast; linarith [le_max_right (max (R j) R_g) ((j : ℝ) + 1 + 1)]
      exact hle.trans h.le
  have hf_lim_seq : Filter.Tendsto (fun j ↦ f (R j)) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat) (fun j ↦ hf_nn (R j) (hR_pos j)) fun j ↦ ?_
    cases j with
    | zero =>
      have h0 : R 0 = next 0 0 := rfl
      have hlt : f (R 0) < (1 : ℝ) / ((0 : ℕ) + (1 : ℝ)) := by
        rw [h0]; simpa using hnext_f 0 0
      simpa using hlt.le
    | succ j =>
      have hs : R (j + 1) = next (j + 1) (R j) := rfl
      have hlt : f (R (j + 1)) < (1 : ℝ) / ((j + 1 : ℕ) + (1 : ℝ)) := by
        rw [hs]; simpa using hnext_f (j + 1) (R j)
      exact hlt.le
  have hg_le : ∀ j, g (R j) ≤ M := fun j ↦ by
    cases j with
    | zero => exact hnext_g 0 0
    | succ j => exact hnext_g (j + 1) (R j)
  exact ⟨R, M, hR_pos, hR_mono, hR_top, hM_pos, hf_lim_seq, hg_le⟩

/-! ## 2. Unified Stage-1 Energy Boundedness (Valid for All $3/2 < p \le 9/2$) -/

private lemma r31_stage1_J12_step
    {u v : Euc3 → Euc3} {θ : Euc3 → ℝ} (hu : Continuous u) (hv : Continuous v) (hθ : Continuous θ)
    {p q r α β γ δ : ℝ} (hp1 : 3 / 2 < p) (hp2 : p ≤ 9 / 2)
    (hq : q ∈ Set.Icc (1 : ℝ) 6) (hr : r ∈ Set.Icc (1 : ℝ) 6)
    (hδ : 0 < δ) {R : ℕ → ℝ} (hR_pos : ∀ j, 0 < R j)
    (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    {M_X M_Y M_Z : ℝ} (hMX : 0 ≤ M_X) (_hMY : 0 ≤ M_Y) (_hMZ : 0 ≤ M_Z)
    (hX_bdd : ∀ j, annularX α p (R j) u ≤ M_X)
    (hY_bdd : ∀ j, annularY β q (R j) v ≤ M_Y)
    (hZ_bdd : ∀ j, annularZBar γ r (R j) θ ≤ M_Z)
    (hα1 : α ≤ 3 / p - 1 / 2) (hα2 : 3 ≤ p → α ≤ 3 / p - 2 / 3)
    (hα3 : p < 3 → α ≤ 2 / p - 1 / 3)
    (hβ : β ≤ 3 / q - 1 / 2) (hγ : γ ≤ 3 / r - 1 / 2) :
    ∃ (e : Fin 7 → ℝ) (M₁ : ℝ) (A : ℕ → Fin 7 → ℝ),
      (∀ i, 0 ≤ e i) ∧ 0 ≤ M₁ ∧ (∀ j i, 0 ≤ A j i) ∧
      (∀ j i, A j i * 2 ^ e i * R j ^ (-e i) ≤ M₁) ∧
      ∀ (j : ℕ) {s t : ℝ}, 3 * R j / 2 ≤ s → s < t → t ≤ 2 * R j →
        termJ1 (R j) s t u v θ + termJ2 (R j) s t u ≤
          (2 * δ) * lpNorm u 6 (volume.restrict (annulusSet (R j) t)) ^ 2 +
          δ * lpNorm v 6 (volume.restrict (annulusSet (R j) t)) ^ 2 +
          δ * lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
            (volume.restrict (annulusSet (R j) t)) ^ 2 +
          ∑ i : Fin 7, A j i / (t - s) ^ e i := by
  have hp_ge1 : 1 ≤ p := by linarith
  obtain ⟨C_u1, C_v1, C_θ1, C_1, hCu1, hCv1, hCθ1, hC1, hJ1⟩ :=
    exists_termJ1_le_young hp_ge1 hq.1 hr.1 hδ hδ hδ
  have hexp_u : -(6 / p - 1) + 2 * α ≤ 0 := by linarith [show 2 * (3 / p) = 6 / p by ring]
  have hexp_v : -(6 / q - 1) + 2 * β ≤ 0 := by linarith [show 2 * (3 / q) = 6 / q by ring]
  have hexp_θ : -(6 / r - 1) + 2 * γ ≤ 0 := by linarith [show 2 * (3 / r) = 6 / r by ring]
  obtain ⟨CRu, hCRu_pos, hCRu⟩ := exists_rpow_le_const_of_nonpos hR_top hexp_u
  obtain ⟨CRv, hCRv_pos, hCRv⟩ := exists_rpow_le_const_of_nonpos hR_top hexp_v
  obtain ⟨CRθ, hCRθ_pos, hCRθ⟩ := exists_rpow_le_const_of_nonpos hR_top hexp_θ
  have h6p_nn : 0 ≤ 6 / p - 1 := by
    have : 1 ≤ 6 / p := (one_le_div (by linarith)).2 (by linarith)
    linarith
  have h6q_nn : 0 ≤ 6 / q - 1 := by
    have : 1 ≤ 6 / q := (one_le_div (by linarith [hq.1])).2 hq.2
    linarith
  have h6r_nn : 0 ≤ 6 / r - 1 := by
    have : 1 ≤ 6 / r := (one_le_div (by linarith [hr.1])).2 hr.2
    linarith
  have hJ2_branch :
      ∃ (e2 M2 : ℝ) (A2 : ℕ → ℝ),
        0 ≤ e2 ∧ 0 ≤ M2 ∧ (∀ j, 0 ≤ A2 j) ∧
        (∀ j, A2 j * 2 ^ e2 * R j ^ (-e2) ≤ M2) ∧
        ∀ (j : ℕ) {s t : ℝ}, 3 * R j / 2 ≤ s → s < t → t ≤ 2 * R j →
          termJ2 (R j) s t u ≤
            δ * lpNorm u 6 (volume.restrict (annulusSet (R j) t)) ^ 2 +
            A2 j / (t - s) ^ e2 := by
    rcases le_or_gt 3 p with hp3 | hp3
    · obtain ⟨C₂, hC2, hJ2⟩ := exists_termJ2_le_of_three_le hp3
      have hexp2 : 2 - 9 / p + 3 * α ≤ 0 := by
        have := hα2 hp3
        linarith [show 3 * (3 / p - 2 / 3) = 9 / p - 2 by ring]
      obtain ⟨CR2, hCR2_pos, hCR2⟩ := exists_rpow_le_const_of_nonpos hR_top hexp2
      let A2 : ℕ → ℝ := fun j ↦
        C₂ * R j ^ (3 - 9 / p) * lpNorm u (ENNReal.ofReal p)
          (volume.restrict (annulusSet (R j) (2 * R j))) ^ 3
      refine ⟨1, C₂ * 2 * CR2 * M_X ^ 3, A2, zero_le_one, by positivity,
        fun j ↦ mul_nonneg (mul_nonneg hC2.le (Real.rpow_nonneg (hR_pos j).le _))
          (pow_nonneg lpNorm_nonneg 3),
        fun j ↦ ?_, fun j {s t} hs hst ht ↦ ?_⟩
      · have hRj := hR_pos j
        have hrew : A2 j * (2 : ℝ) ^ (1 : ℝ) * R j ^ (-(1 : ℝ)) =
            (C₂ * 2) * R j ^ (2 - 9 / p + 3 * α) * annularX α p (R j) u ^ 3 := by
          dsimp [A2]
          rw [lpNorm_u_eq_rpow_annularX (α := α) hRj u, mul_pow,
            ← Real.rpow_natCast (R j ^ α) 3, ← Real.rpow_mul hRj.le, Real.rpow_one]
          calc C₂ * R j ^ (3 - 9 / p) * (R j ^ (α * (3 : ℕ)) * annularX α p (R j) u ^ 3) *
                2 * R j ^ (-(1 : ℝ))
              = (C₂ * 2) * (R j ^ (3 - 9 / p) * R j ^ (α * (3 : ℕ)) * R j ^ (-(1 : ℝ))) *
                  annularX α p (R j) u ^ 3 := by ring
            _ = (C₂ * 2) * R j ^ (2 - 9 / p + 3 * α) * annularX α p (R j) u ^ 3 := by
                rw [rpow_three_mul hRj]; congr 3; push_cast; ring
        rw [hrew]
        have hX3 : annularX α p (R j) u ^ 3 ≤ M_X ^ 3 :=
          pow_le_pow_left₀ (annularX_nonneg hRj.le u) (hX_bdd j) 3
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hCR2 j) (by positivity)) hX3
          (pow_nonneg (annularX_nonneg hRj.le u) 3) (by positivity)
      · have hbase := hJ2 (hR_pos j) hs hst ht hu
        have hnn : 0 ≤ δ * lpNorm u 6 (volume.restrict (annulusSet (R j) t)) ^ 2 := by positivity
        rw [Real.rpow_one]
        dsimp [A2]
        calc termJ2 (R j) s t u
            ≤ C₂ / (t - s) * R j ^ (3 - 9 / p) * lpNorm u (ENNReal.ofReal p)
                (volume.restrict (annulusSet (R j) (2 * R j))) ^ 3 := hbase
          _ = 0 + (C₂ * R j ^ (3 - 9 / p) * lpNorm u (ENNReal.ofReal p)
                (volume.restrict (annulusSet (R j) (2 * R j))) ^ 3) / (t - s) := by ring
          _ ≤ δ * lpNorm u 6 (volume.restrict (annulusSet (R j) t)) ^ 2 +
              (C₂ * R j ^ (3 - 9 / p) * lpNorm u (ENNReal.ofReal p)
                (volume.restrict (annulusSet (R j) (2 * R j))) ^ 3) / (t - s) :=
              add_le_add hnn le_rfl
    · obtain ⟨C_ε2, hCε2, hJ2⟩ := exists_termJ2_le_young_of_lt_three hp1 hp3 hδ
      have hp0 : 0 < p := by linarith
      have h2p3 : 0 < 2 * p - 3 := by linarith
      have h6p : 0 < 6 - p := by linarith
      let e2 : ℝ := (6 - p) / (2 * p - 3)
      have he2_nn : 0 ≤ e2 := by dsimp [e2]; positivity
      have hexp2 : -e2 + (3 * p / (2 * p - 3)) * α ≤ 0 := by
        have hmul : 3 * p * α ≤ 6 - p := by
          have h1 := mul_le_mul_of_nonneg_left (hα3 hp3) (by positivity : 0 ≤ 3 * p)
          have h2 : 3 * p * (2 / p - 1 / 3) = 6 - p := by field_simp [hp0.ne']; ring
          linarith
        dsimp [e2]
        calc -((6 - p) / (2 * p - 3)) + (3 * p / (2 * p - 3)) * α
            = (3 * p * α - (6 - p)) / (2 * p - 3) := by ring
          _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h2p3.le
      obtain ⟨CR2, hCR2_pos, hCR2⟩ := exists_rpow_le_const_of_nonpos hR_top hexp2
      let A2 : ℕ → ℝ := fun j ↦
        C_ε2 * lpNorm u (ENNReal.ofReal p)
          (volume.restrict (annulusSet (R j) (2 * R j))) ^ (3 * p / (2 * p - 3))
      refine ⟨e2, C_ε2 * 2 ^ e2 * CR2 * M_X ^ (3 * p / (2 * p - 3)), A2,
        he2_nn, by positivity,
        fun j ↦ mul_nonneg hCε2.le (Real.rpow_nonneg lpNorm_nonneg _),
        fun j ↦ ?_, fun j {s t} hs hst ht ↦ ?_⟩
      · have hRj := hR_pos j
        have hrew : A2 j * 2 ^ e2 * R j ^ (-e2) =
            (C_ε2 * 2 ^ e2) * R j ^ (-e2 + (3 * p / (2 * p - 3)) * α) *
              annularX α p (R j) u ^ (3 * p / (2 * p - 3)) := by
          dsimp [A2]
          rw [lpNorm_u_rpow_eq (α := α) hRj u]
          calc C_ε2 * (R j ^ (α * (3 * p / (2 * p - 3))) *
                  annularX α p (R j) u ^ (3 * p / (2 * p - 3))) * 2 ^ e2 * R j ^ (-e2)
              = (C_ε2 * 2 ^ e2) * (R j ^ (-e2) * R j ^ (α * (3 * p / (2 * p - 3)))) *
                  annularX α p (R j) u ^ (3 * p / (2 * p - 3)) := by ring
            _ = (C_ε2 * 2 ^ e2) * R j ^ (-e2 + (3 * p / (2 * p - 3)) * α) *
                  annularX α p (R j) u ^ (3 * p / (2 * p - 3)) := by
                rw [← Real.rpow_add hRj]; congr 3; ring
        rw [hrew]
        have hXp : annularX α p (R j) u ^ (3 * p / (2 * p - 3)) ≤
            M_X ^ (3 * p / (2 * p - 3)) :=
          Real.rpow_le_rpow (annularX_nonneg hRj.le u) (hX_bdd j) (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hCR2 j) (by positivity)) hXp
          (Real.rpow_nonneg (annularX_nonneg hRj.le u) _) (by positivity)
      · have hbase := hJ2 (hR_pos j) hs hst ht hu
        dsimp [A2, e2]
        simpa only [div_mul_eq_mul_div] using hbase
  obtain ⟨e2, M2, A2, he2_nn, hM2_nn, hA2_nn, hA2_bdd, hJ2_step⟩ := hJ2_branch
  let e : Fin 7 → ℝ := ![6 / p - 1, 2, 6 / q - 1, 2, 6 / r - 1, 2, e2]
  let A : ℕ → Fin 7 → ℝ := fun j ↦ ![
    C_u1 * lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2,
    C_1 * R j ^ (3 - 6 / p) *
      lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2,
    C_v1 * lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2,
    C_1 * R j ^ (3 - 6 / q) *
      lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2,
    C_θ1 * lpNorm (fun x ↦ θ x - thetaMean (R j) θ) (ENNReal.ofReal r)
      (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2,
    C_1 * R j ^ (3 - 6 / r) *
      lpNorm (fun x ↦ θ x - thetaMean (R j) θ) (ENNReal.ofReal r)
        (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2,
    A2 j
  ]
  let M₁ : ℝ :=
    C_u1 * 2 ^ (6 / p - 1) * CRu * M_X ^ 2 + C_1 * 2 ^ (2 : ℝ) * CRu * M_X ^ 2 +
    C_v1 * 2 ^ (6 / q - 1) * CRv * M_Y ^ 2 + C_1 * 2 ^ (2 : ℝ) * CRv * M_Y ^ 2 +
    C_θ1 * 2 ^ (6 / r - 1) * CRθ * M_Z ^ 2 + C_1 * 2 ^ (2 : ℝ) * CRθ * M_Z ^ 2 + M2
  refine ⟨e, M₁, A, ?_, by positivity, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> dsimp [e]
    · exact h6p_nn
    · norm_num
    · exact h6q_nn
    · norm_num
    · exact h6r_nn
    · norm_num
    · exact he2_nn
  · intro j i
    have hRj := hR_pos j
    fin_cases i <;> dsimp [A]
    · positivity
    · exact mul_nonneg (mul_nonneg hC1.le (Real.rpow_nonneg hRj.le _)) (sq_nonneg _)
    · positivity
    · exact mul_nonneg (mul_nonneg hC1.le (Real.rpow_nonneg hRj.le _)) (sq_nonneg _)
    · positivity
    · exact mul_nonneg (mul_nonneg hC1.le (Real.rpow_nonneg hRj.le _)) (sq_nonneg _)
    · exact hA2_nn j
  · intro j i
    have hRj := hR_pos j
    fin_cases i <;> dsimp [A, e]
    · have hX2 : annularX α p (R j) u ^ 2 ≤ M_X ^ 2 :=
        pow_le_pow_left₀ (annularX_nonneg hRj.le u) (hX_bdd j) 2
      have hrew : C_u1 * lpNorm u (ENNReal.ofReal p)
            (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 *
          2 ^ (6 / p - 1) * R j ^ (-(6 / p - 1)) =
          (C_u1 * 2 ^ (6 / p - 1)) * R j ^ (-(6 / p - 1) + 2 * α) *
            annularX α p (R j) u ^ 2 := by
        rw [lpNorm_u_sq_eq (α := α) hRj u]
        calc C_u1 * (R j ^ (α * 2) * annularX α p (R j) u ^ 2) *
              2 ^ (6 / p - 1) * R j ^ (-(6 / p - 1))
            = (C_u1 * 2 ^ (6 / p - 1)) * (R j ^ (α * 2) * R j ^ (-(6 / p - 1))) *
                annularX α p (R j) u ^ 2 := by ring
          _ = (C_u1 * 2 ^ (6 / p - 1)) * R j ^ (-(6 / p - 1) + 2 * α) *
                annularX α p (R j) u ^ 2 := by
              rw [← Real.rpow_add hRj]; congr 3; ring
      rw [hrew]
      have h1 : (C_u1 * 2 ^ (6 / p - 1)) * R j ^ (-(6 / p - 1) + 2 * α) ≤
          C_u1 * 2 ^ (6 / p - 1) * CRu := by
        calc (C_u1 * 2 ^ (6 / p - 1)) * R j ^ (-(6 / p - 1) + 2 * α)
            ≤ (C_u1 * 2 ^ (6 / p - 1)) * CRu := mul_le_mul_of_nonneg_left (hCRu j) (by positivity)
          _ = C_u1 * 2 ^ (6 / p - 1) * CRu := by ring
      have hbd := mul_le_mul h1 hX2 (sq_nonneg _) (by positivity)
      dsimp [M₁]; linarith [show 0 ≤ C_1 * 2 ^ (2 : ℝ) * CRu * M_X ^ 2 +
        C_v1 * 2 ^ (6 / q - 1) * CRv * M_Y ^ 2 + C_1 * 2 ^ (2 : ℝ) * CRv * M_Y ^ 2 +
        C_θ1 * 2 ^ (6 / r - 1) * CRθ * M_Z ^ 2 + C_1 * 2 ^ (2 : ℝ) * CRθ * M_Z ^ 2 + M2
        by positivity]
    · have hX2 : annularX α p (R j) u ^ 2 ≤ M_X ^ 2 :=
        pow_le_pow_left₀ (annularX_nonneg hRj.le u) (hX_bdd j) 2
      have hrew : C_1 * R j ^ (3 - 6 / p) * lpNorm u (ENNReal.ofReal p)
            (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 *
          (2 : ℝ) ^ (2 : ℝ) * R j ^ (-(2 : ℝ)) =
          (C_1 * 2 ^ (2 : ℝ)) * R j ^ (-(6 / p - 1) + 2 * α) *
            annularX α p (R j) u ^ 2 := by
        rw [lpNorm_u_sq_eq (α := α) hRj u]
        calc C_1 * R j ^ (3 - 6 / p) * (R j ^ (α * 2) * annularX α p (R j) u ^ 2) *
              (2 : ℝ) ^ (2 : ℝ) * R j ^ (-(2 : ℝ))
            = (C_1 * 2 ^ (2 : ℝ)) *
                (R j ^ (3 - 6 / p) * R j ^ (α * 2) * R j ^ (-(2 : ℝ))) *
                annularX α p (R j) u ^ 2 := by ring
          _ = (C_1 * 2 ^ (2 : ℝ)) * R j ^ (-(6 / p - 1) + 2 * α) *
                annularX α p (R j) u ^ 2 := by
              rw [rpow_three_mul hRj]; congr 3; ring
      rw [hrew]
      have h1 : (C_1 * 2 ^ (2 : ℝ)) * R j ^ (-(6 / p - 1) + 2 * α) ≤
          C_1 * 2 ^ (2 : ℝ) * CRu := by
        calc (C_1 * 2 ^ (2 : ℝ)) * R j ^ (-(6 / p - 1) + 2 * α)
            ≤ (C_1 * 2 ^ (2 : ℝ)) * CRu := mul_le_mul_of_nonneg_left (hCRu j) (by positivity)
          _ = C_1 * 2 ^ (2 : ℝ) * CRu := by ring
      have hbd := mul_le_mul h1 hX2 (sq_nonneg _) (by positivity)
      dsimp [M₁]; linarith [show 0 ≤ C_u1 * 2 ^ (6 / p - 1) * CRu * M_X ^ 2 +
        C_v1 * 2 ^ (6 / q - 1) * CRv * M_Y ^ 2 + C_1 * 2 ^ (2 : ℝ) * CRv * M_Y ^ 2 +
        C_θ1 * 2 ^ (6 / r - 1) * CRθ * M_Z ^ 2 + C_1 * 2 ^ (2 : ℝ) * CRθ * M_Z ^ 2 + M2
        by positivity]
    · have hY2 : annularY β q (R j) v ^ 2 ≤ M_Y ^ 2 :=
        pow_le_pow_left₀ (annularY_nonneg hRj.le v) (hY_bdd j) 2
      have hrew : C_v1 * lpNorm v (ENNReal.ofReal q)
            (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 *
          2 ^ (6 / q - 1) * R j ^ (-(6 / q - 1)) =
          (C_v1 * 2 ^ (6 / q - 1)) * R j ^ (-(6 / q - 1) + 2 * β) *
            annularY β q (R j) v ^ 2 := by
        rw [lpNorm_v_sq_eq (β := β) hRj v]
        calc C_v1 * (R j ^ (β * 2) * annularY β q (R j) v ^ 2) *
              2 ^ (6 / q - 1) * R j ^ (-(6 / q - 1))
            = (C_v1 * 2 ^ (6 / q - 1)) * (R j ^ (β * 2) * R j ^ (-(6 / q - 1))) *
                annularY β q (R j) v ^ 2 := by ring
          _ = (C_v1 * 2 ^ (6 / q - 1)) * R j ^ (-(6 / q - 1) + 2 * β) *
                annularY β q (R j) v ^ 2 := by
              rw [← Real.rpow_add hRj]; congr 3; ring
      rw [hrew]
      have h1 : (C_v1 * 2 ^ (6 / q - 1)) * R j ^ (-(6 / q - 1) + 2 * β) ≤
          C_v1 * 2 ^ (6 / q - 1) * CRv := by
        calc (C_v1 * 2 ^ (6 / q - 1)) * R j ^ (-(6 / q - 1) + 2 * β)
            ≤ (C_v1 * 2 ^ (6 / q - 1)) * CRv := mul_le_mul_of_nonneg_left (hCRv j) (by positivity)
          _ = C_v1 * 2 ^ (6 / q - 1) * CRv := by ring
      have hbd := mul_le_mul h1 hY2 (sq_nonneg _) (by positivity)
      dsimp [M₁]; linarith [show 0 ≤ C_u1 * 2 ^ (6 / p - 1) * CRu * M_X ^ 2 +
        C_1 * 2 ^ (2 : ℝ) * CRu * M_X ^ 2 + C_1 * 2 ^ (2 : ℝ) * CRv * M_Y ^ 2 +
        C_θ1 * 2 ^ (6 / r - 1) * CRθ * M_Z ^ 2 + C_1 * 2 ^ (2 : ℝ) * CRθ * M_Z ^ 2 + M2
        by positivity]
    · have hY2 : annularY β q (R j) v ^ 2 ≤ M_Y ^ 2 :=
        pow_le_pow_left₀ (annularY_nonneg hRj.le v) (hY_bdd j) 2
      have hrew : C_1 * R j ^ (3 - 6 / q) * lpNorm v (ENNReal.ofReal q)
            (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 *
          (2 : ℝ) ^ (2 : ℝ) * R j ^ (-(2 : ℝ)) =
          (C_1 * 2 ^ (2 : ℝ)) * R j ^ (-(6 / q - 1) + 2 * β) *
            annularY β q (R j) v ^ 2 := by
        rw [lpNorm_v_sq_eq (β := β) hRj v]
        calc C_1 * R j ^ (3 - 6 / q) * (R j ^ (β * 2) * annularY β q (R j) v ^ 2) *
              (2 : ℝ) ^ (2 : ℝ) * R j ^ (-(2 : ℝ))
            = (C_1 * 2 ^ (2 : ℝ)) *
                (R j ^ (3 - 6 / q) * R j ^ (β * 2) * R j ^ (-(2 : ℝ))) *
                annularY β q (R j) v ^ 2 := by ring
          _ = (C_1 * 2 ^ (2 : ℝ)) * R j ^ (-(6 / q - 1) + 2 * β) *
                annularY β q (R j) v ^ 2 := by
              rw [rpow_three_mul hRj]; congr 3; ring
      rw [hrew]
      have h1 : (C_1 * 2 ^ (2 : ℝ)) * R j ^ (-(6 / q - 1) + 2 * β) ≤
          C_1 * 2 ^ (2 : ℝ) * CRv := by
        calc (C_1 * 2 ^ (2 : ℝ)) * R j ^ (-(6 / q - 1) + 2 * β)
            ≤ (C_1 * 2 ^ (2 : ℝ)) * CRv := mul_le_mul_of_nonneg_left (hCRv j) (by positivity)
          _ = C_1 * 2 ^ (2 : ℝ) * CRv := by ring
      have hbd := mul_le_mul h1 hY2 (sq_nonneg _) (by positivity)
      dsimp [M₁]; linarith [show 0 ≤ C_u1 * 2 ^ (6 / p - 1) * CRu * M_X ^ 2 +
        C_1 * 2 ^ (2 : ℝ) * CRu * M_X ^ 2 + C_v1 * 2 ^ (6 / q - 1) * CRv * M_Y ^ 2 +
        C_θ1 * 2 ^ (6 / r - 1) * CRθ * M_Z ^ 2 + C_1 * 2 ^ (2 : ℝ) * CRθ * M_Z ^ 2 + M2
        by positivity]
    · have hZ2 : annularZBar γ r (R j) θ ^ 2 ≤ M_Z ^ 2 :=
        pow_le_pow_left₀ (annularZBar_nonneg hRj.le θ) (hZ_bdd j) 2
      have hrew : C_θ1 * lpNorm (fun x ↦ θ x - thetaMean (R j) θ) (ENNReal.ofReal r)
            (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 *
          2 ^ (6 / r - 1) * R j ^ (-(6 / r - 1)) =
          (C_θ1 * 2 ^ (6 / r - 1)) * R j ^ (-(6 / r - 1) + 2 * γ) *
            annularZBar γ r (R j) θ ^ 2 := by
        rw [lpNorm_theta_sub_sq_eq (γ := γ) hRj θ]
        calc C_θ1 * (R j ^ (γ * 2) * annularZBar γ r (R j) θ ^ 2) *
              2 ^ (6 / r - 1) * R j ^ (-(6 / r - 1))
            = (C_θ1 * 2 ^ (6 / r - 1)) * (R j ^ (γ * 2) * R j ^ (-(6 / r - 1))) *
                annularZBar γ r (R j) θ ^ 2 := by ring
          _ = (C_θ1 * 2 ^ (6 / r - 1)) * R j ^ (-(6 / r - 1) + 2 * γ) *
                annularZBar γ r (R j) θ ^ 2 := by
              rw [← Real.rpow_add hRj]; congr 3; ring
      rw [hrew]
      have h1 : (C_θ1 * 2 ^ (6 / r - 1)) * R j ^ (-(6 / r - 1) + 2 * γ) ≤
          C_θ1 * 2 ^ (6 / r - 1) * CRθ := by
        calc (C_θ1 * 2 ^ (6 / r - 1)) * R j ^ (-(6 / r - 1) + 2 * γ)
            ≤ (C_θ1 * 2 ^ (6 / r - 1)) * CRθ := mul_le_mul_of_nonneg_left (hCRθ j) (by positivity)
          _ = C_θ1 * 2 ^ (6 / r - 1) * CRθ := by ring
      have hbd := mul_le_mul h1 hZ2 (sq_nonneg _) (by positivity)
      dsimp [M₁]; linarith [show 0 ≤ C_u1 * 2 ^ (6 / p - 1) * CRu * M_X ^ 2 +
        C_1 * 2 ^ (2 : ℝ) * CRu * M_X ^ 2 + C_v1 * 2 ^ (6 / q - 1) * CRv * M_Y ^ 2 +
        C_1 * 2 ^ (2 : ℝ) * CRv * M_Y ^ 2 + C_1 * 2 ^ (2 : ℝ) * CRθ * M_Z ^ 2 + M2
        by positivity]
    · have hZ2 : annularZBar γ r (R j) θ ^ 2 ≤ M_Z ^ 2 :=
        pow_le_pow_left₀ (annularZBar_nonneg hRj.le θ) (hZ_bdd j) 2
      have hrew : C_1 * R j ^ (3 - 6 / r) *
            lpNorm (fun x ↦ θ x - thetaMean (R j) θ) (ENNReal.ofReal r)
              (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 *
          (2 : ℝ) ^ (2 : ℝ) * R j ^ (-(2 : ℝ)) =
          (C_1 * 2 ^ (2 : ℝ)) * R j ^ (-(6 / r - 1) + 2 * γ) *
            annularZBar γ r (R j) θ ^ 2 := by
        rw [lpNorm_theta_sub_sq_eq (γ := γ) hRj θ]
        calc C_1 * R j ^ (3 - 6 / r) * (R j ^ (γ * 2) * annularZBar γ r (R j) θ ^ 2) *
              (2 : ℝ) ^ (2 : ℝ) * R j ^ (-(2 : ℝ))
            = (C_1 * 2 ^ (2 : ℝ)) *
                (R j ^ (3 - 6 / r) * R j ^ (γ * 2) * R j ^ (-(2 : ℝ))) *
                annularZBar γ r (R j) θ ^ 2 := by ring
          _ = (C_1 * 2 ^ (2 : ℝ)) * R j ^ (-(6 / r - 1) + 2 * γ) *
                annularZBar γ r (R j) θ ^ 2 := by
              rw [rpow_three_mul hRj]; congr 3; ring
      rw [hrew]
      have h1 : (C_1 * 2 ^ (2 : ℝ)) * R j ^ (-(6 / r - 1) + 2 * γ) ≤
          C_1 * 2 ^ (2 : ℝ) * CRθ := by
        calc (C_1 * 2 ^ (2 : ℝ)) * R j ^ (-(6 / r - 1) + 2 * γ)
            ≤ (C_1 * 2 ^ (2 : ℝ)) * CRθ := mul_le_mul_of_nonneg_left (hCRθ j) (by positivity)
          _ = C_1 * 2 ^ (2 : ℝ) * CRθ := by ring
      have hbd := mul_le_mul h1 hZ2 (sq_nonneg _) (by positivity)
      dsimp [M₁]; linarith [show 0 ≤ C_u1 * 2 ^ (6 / p - 1) * CRu * M_X ^ 2 +
        C_1 * 2 ^ (2 : ℝ) * CRu * M_X ^ 2 + C_v1 * 2 ^ (6 / q - 1) * CRv * M_Y ^ 2 +
        C_1 * 2 ^ (2 : ℝ) * CRv * M_Y ^ 2 + C_θ1 * 2 ^ (6 / r - 1) * CRθ * M_Z ^ 2 + M2
        by positivity]
    · have hbd := hA2_bdd j
      dsimp [M₁]; linarith [show 0 ≤ C_u1 * 2 ^ (6 / p - 1) * CRu * M_X ^ 2 +
        C_1 * 2 ^ (2 : ℝ) * CRu * M_X ^ 2 + C_v1 * 2 ^ (6 / q - 1) * CRv * M_Y ^ 2 +
        C_1 * 2 ^ (2 : ℝ) * CRv * M_Y ^ 2 + C_θ1 * 2 ^ (6 / r - 1) * CRθ * M_Z ^ 2 +
        C_1 * 2 ^ (2 : ℝ) * CRθ * M_Z ^ 2 by positivity]
  · intro j s t hs hst ht
    have h1 := hJ1 (hR_pos j) hs hst ht hu hv hθ
    have h2 := hJ2_step j hs hst ht
    rw [Fin.sum_univ_seven]
    dsimp [A, e]
    simp only [Real.rpow_two, div_mul_eq_mul_div] at h1 ⊢
    linarith

private lemma r31_stage1_J3_step
    {u v : Euc3 → Euc3} (hu : Continuous u) (hv : Continuous v)
    {p q α β C_bog δ : ℝ}
    (hp1 : 3 / 2 < p) (hp2 : p ≤ 9 / 2) (hq : q ∈ Set.Icc (1 : ℝ) 6)
    (hCbog : 0 < C_bog) (hδ : 0 < δ)
    {R : ℕ → ℝ} (hR_pos : ∀ j, 0 < R j)
    (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    {M_X M_Y : ℝ} (hMX_nn : 0 ≤ M_X) (_hMY_nn : 0 ≤ M_Y)
    (hX_bdd : ∀ j, annularX α p (R j) u ≤ M_X)
    (hY_bdd : ∀ j, annularY β q (R j) v ≤ M_Y)
    (hq_branch :
      (q < 2 * conjExp p ∧ α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1) ∨
      (2 * conjExp p ≤ q ∧ α + 2 * β ≤ 3 / p + 6 / q - 2)) :
    ∃ (e₃ M₃ : ℝ), 0 ≤ e₃ ∧ 0 ≤ M₃ ∧
      ∃ A₃ : ℕ → ℝ, (∀ j, 0 ≤ A₃ j) ∧ (∀ j, A₃ j * 2 ^ e₃ * R j ^ (-e₃) ≤ M₃) ∧
        ∀ (j : ℕ) {s t : ℝ} {w : Euc3 → Euc3},
          3 * R j / 2 ≤ s → s < t → t ≤ 2 * R j → ContDiff ℝ 1 w →
          lpNorm (fderiv ℝ w) (ENNReal.ofReal p)
              (volume.restrict (annulusSet (2 * t / 3) t)) ≤
            (C_bog / (t - s)) *
              lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet s t)) →
          termJ3 s t u v w ≤
            δ * lpNorm v 6 (volume.restrict (annulusSet (R j) t)) ^ 2 +
            A₃ j / (t - s) ^ e₃ := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have h2p3_pos : 0 < 2 * p - 3 := by linarith
  have hq_pos : 0 < q := by linarith [hq.1]
  rcases hq_branch with ⟨hq_lt, hcond⟩ | ⟨hq_ge, hcond⟩
  · have h3p'_eq : 3 - conjExp p = (2 * p - 3) / (p - 1) := by
      rw [conjExp_def]; field_simp; ring
    have h3p' : 0 < 3 - conjExp p := by rw [h3p'_eq]; positivity
    have h6q_pos : 0 < 6 - q := by
      have hp'3 : conjExp p < 3 := by
        rw [conjExp_def, div_lt_iff₀ hp1_pos]; linarith
      linarith
    obtain ⟨C_δ, hC_δ, hJ3⟩ := exists_termJ3_le_young hp1 hp2 hq.1 hq_lt hCbog hδ
    let a : ℝ := (6 - q) * conjExp p / ((3 - conjExp p) * q)
    have ha_pos : 0 < a := by
      dsimp [a]; have hp'0 : 0 < conjExp p := by rw [conjExp_def]; positivity
      positivity
    have ha_val : a = (6 - q) * p / ((2 * p - 3) * q) := by
      dsimp [a]; rw [h3p'_eq, conjExp_def]; field_simp
    have h2a : 2 / a = (4 * p - 6) * q / ((6 - q) * p) := by
      rw [ha_val]; field_simp; ring
    have hexp_eq : -a + a * α + 2 * β =
        a * (-1 + α + ((4 * p - 6) * q / ((6 - q) * p)) * β) := by
      rw [← h2a]; field_simp [ha_pos.ne']
    have hexp_le : -a + a * α + 2 * β ≤ 0 := by
      rw [hexp_eq]; exact mul_nonpos_of_nonneg_of_nonpos ha_pos.le (by linarith)
    obtain ⟨C_R, hCR_pos, hCR⟩ := exists_rpow_le_const_of_nonpos hR_top hexp_le
    let A₃ : ℕ → ℝ := fun j ↦
      C_δ * lpNorm u (ENNReal.ofReal p)
        (volume.restrict (annulusSet (R j) (2 * R j))) ^ a *
      lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2
    refine ⟨a, C_δ * 2 ^ a * C_R * M_X ^ a * M_Y ^ 2, ha_pos.le, by positivity, A₃,
      fun j ↦ mul_nonneg (mul_nonneg hC_δ.le (Real.rpow_nonneg lpNorm_nonneg _)) (sq_nonneg _),
      fun j ↦ ?_, fun j {s t w} hs hst ht hw_cd hw_bd ↦ ?_⟩
    · have hRj := hR_pos j
      have hrew : A₃ j * 2 ^ a * R j ^ (-a) =
          (C_δ * 2 ^ a) * R j ^ (-a + a * α + 2 * β) *
            annularX α p (R j) u ^ a * annularY β q (R j) v ^ 2 := by
        dsimp [A₃]
        rw [lpNorm_u_rpow_eq (α := α) hRj, lpNorm_v_sq_eq (β := β) hRj]
        calc C_δ * (R j ^ (α * a) * annularX α p (R j) u ^ a) *
              (R j ^ (β * 2) * annularY β q (R j) v ^ 2) * 2 ^ a * R j ^ (-a)
            = (C_δ * 2 ^ a) * (R j ^ (-a) * R j ^ (α * a) * R j ^ (β * 2)) *
                annularX α p (R j) u ^ a * annularY β q (R j) v ^ 2 := by ring
          _ = (C_δ * 2 ^ a) * R j ^ (-a + a * α + 2 * β) *
                annularX α p (R j) u ^ a * annularY β q (R j) v ^ 2 := by
              rw [rpow_three_mul hRj]; congr 4; ring
      rw [hrew]
      exact mul_four_le_of_nonneg (by positivity) (Real.rpow_nonneg hRj.le _)
        (Real.rpow_nonneg (annularX_nonneg hRj.le u) _) (sq_nonneg _) le_rfl (hCR j)
        (Real.rpow_le_rpow (annularX_nonneg hRj.le u) (hX_bdd j) ha_pos.le)
        (pow_le_pow_left₀ (annularY_nonneg hRj.le v) (hY_bdd j) 2)
    · have hbase := hJ3 (hR_pos j) hs hst ht hu hv hw_cd hw_bd
      simp only [div_mul_eq_mul_div] at hbase
      dsimp [A₃, a]; linarith
  · obtain ⟨C_ge, hC_ge, hJ3⟩ := exists_termJ3_le_of_ge_two_conjExp hp1 hp2 hq_ge hCbog
    have hexp_le : 2 - 3 / p - 6 / q + α + 2 * β ≤ 0 := by linarith
    obtain ⟨C_R, hCR_pos, hCR⟩ := exists_rpow_le_const_of_nonpos hR_top hexp_le
    let A₃ : ℕ → ℝ := fun j ↦
      C_ge * R j ^ (3 - 3 / p - 6 / q) *
        lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 *
        lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet (R j) (2 * R j)))
    refine ⟨1, C_ge * 2 * C_R * M_X * M_Y ^ 2, zero_le_one, by positivity, A₃,
      fun j ↦ mul_nonneg (mul_nonneg (mul_nonneg hC_ge.le (Real.rpow_nonneg (hR_pos j).le _))
        (sq_nonneg _)) lpNorm_nonneg,
      fun j ↦ ?_, fun j {s t w} hs hst ht hw_cd hw_bd ↦ ?_⟩
    · have hRj := hR_pos j
      have hrew : A₃ j * (2 : ℝ) ^ (1 : ℝ) * R j ^ (-(1 : ℝ)) =
          (C_ge * 2) * R j ^ (2 - 3 / p - 6 / q + α + 2 * β) *
            annularX α p (R j) u * annularY β q (R j) v ^ 2 := by
        dsimp [A₃]
        rw [lpNorm_u_eq_rpow_annularX (α := α) hRj u, lpNorm_v_sq_eq (β := β) hRj, Real.rpow_one]
        calc C_ge * R j ^ (3 - 3 / p - 6 / q) * (R j ^ (β * 2) * annularY β q (R j) v ^ 2) *
              (R j ^ α * annularX α p (R j) u) * 2 * R j ^ (-(1 : ℝ))
            = (C_ge * 2) *
                (R j ^ (3 - 3 / p - 6 / q) * R j ^ (β * 2) * R j ^ α * R j ^ (-(1 : ℝ))) *
                annularX α p (R j) u * annularY β q (R j) v ^ 2 := by ring
          _ = (C_ge * 2) * R j ^ (2 - 3 / p - 6 / q + α + 2 * β) *
                annularX α p (R j) u * annularY β q (R j) v ^ 2 := by
              rw [rpow_four_mul hRj]; congr 4; ring
      rw [hrew]
      exact mul_four_le_of_nonneg (by positivity) (Real.rpow_nonneg hRj.le _)
        (annularX_nonneg hRj.le u) (sq_nonneg _) le_rfl (hCR j) (hX_bdd j)
        (pow_le_pow_left₀ (annularY_nonneg hRj.le v) (hY_bdd j) 2)
    · have hbase := hJ3 (hR_pos j) hs hst ht hu hv hw_cd hw_bd
      rw [Real.rpow_one]
      have hnonneg : 0 ≤ δ * lpNorm v 6 (volume.restrict (annulusSet (R j) t)) ^ 2 := by positivity
      simp only [div_mul_eq_mul_div] at hbase
      dsimp [A₃]; linarith

private lemma r31_stage1_J4_step
    {u : Euc3 → Euc3} {θ : Euc3 → ℝ} (hu : Continuous u) (hθ : Continuous θ)
    {p r α γ δ : ℝ}
    (hp1 : 3 / 2 < p) (hp2 : p ≤ 9 / 2) (hr : r ∈ Set.Icc (1 : ℝ) 6) (hδ : 0 < δ)
    {R : ℕ → ℝ} (hR_pos : ∀ j, 0 < R j)
    (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    {M_X M_Z : ℝ} (hMX_nn : 0 ≤ M_X) (_hMZ_nn : 0 ≤ M_Z)
    (hX_bdd : ∀ j, annularX α p (R j) u ≤ M_X)
    (hZ_bdd : ∀ j, annularZBar γ r (R j) θ ≤ M_Z)
    (hr_branch :
      (r < 2 * conjExp p ∧ α + ((4 * p - 6) * r / ((6 - r) * p)) * γ ≤ 1) ∨
      (2 * conjExp p ≤ r ∧ α + 2 * γ ≤ 3 / p + 6 / r - 2)) :
    ∃ (e₄ M₄ : ℝ), 0 ≤ e₄ ∧ 0 ≤ M₄ ∧
      ∃ A₄ : ℕ → ℝ, (∀ j, 0 ≤ A₄ j) ∧ (∀ j, A₄ j * 2 ^ e₄ * R j ^ (-e₄) ≤ M₄) ∧
        ∀ (j : ℕ) {s t : ℝ}, 3 * R j / 2 ≤ s → s < t → t ≤ 2 * R j →
          termJ4 (R j) s t u θ ≤
            δ * lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
              (volume.restrict (annulusSet (R j) t)) ^ 2 +
            A₄ j / (t - s) ^ e₄ := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have h2p3_pos : 0 < 2 * p - 3 := by linarith
  have hr_pos : 0 < r := by linarith [hr.1]
  rcases hr_branch with ⟨hr_lt, hcond⟩ | ⟨hr_ge, hcond⟩
  · have h3p'_eq : 3 - conjExp p = (2 * p - 3) / (p - 1) := by
      rw [conjExp_def]; field_simp; ring
    have h3p' : 0 < 3 - conjExp p := by rw [h3p'_eq]; positivity
    have h6r_pos : 0 < 6 - r := by
      have hp'3 : conjExp p < 3 := by
        rw [conjExp_def, div_lt_iff₀ hp1_pos]; linarith
      linarith
    obtain ⟨C_δ, hC_δ, hJ4⟩ := exists_termJ4_le_young hp1 hp2 hr.1 hr_lt hδ
    let b : ℝ := (6 - r) * conjExp p / ((3 - conjExp p) * r)
    have hb_pos : 0 < b := by
      dsimp [b]; have hp'0 : 0 < conjExp p := by rw [conjExp_def]; positivity
      positivity
    have hb_val : b = (6 - r) * p / ((2 * p - 3) * r) := by
      dsimp [b]; rw [h3p'_eq, conjExp_def]; field_simp
    have h2b : 2 / b = (4 * p - 6) * r / ((6 - r) * p) := by
      rw [hb_val]; field_simp; ring
    have hexp_eq : -b + b * α + 2 * γ =
        b * (-1 + α + ((4 * p - 6) * r / ((6 - r) * p)) * γ) := by
      rw [← h2b]; field_simp [hb_pos.ne']
    have hexp_le : -b + b * α + 2 * γ ≤ 0 := by
      rw [hexp_eq]; exact mul_nonpos_of_nonneg_of_nonpos hb_pos.le (by linarith)
    obtain ⟨C_R, hCR_pos, hCR⟩ := exists_rpow_le_const_of_nonpos hR_top hexp_le
    let A₄ : ℕ → ℝ := fun j ↦
      C_δ * lpNorm u (ENNReal.ofReal p)
        (volume.restrict (annulusSet (R j) (2 * R j))) ^ b *
      lpNorm (fun x ↦ θ x - thetaMean (R j) θ) (ENNReal.ofReal r)
        (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2
    refine ⟨b, C_δ * 2 ^ b * C_R * M_X ^ b * M_Z ^ 2, hb_pos.le, by positivity, A₄,
      fun j ↦ mul_nonneg (mul_nonneg hC_δ.le (Real.rpow_nonneg lpNorm_nonneg _)) (sq_nonneg _),
      fun j ↦ ?_, fun j {s t} hs hst ht ↦ ?_⟩
    · have hRj := hR_pos j
      have hrew : A₄ j * 2 ^ b * R j ^ (-b) =
          (C_δ * 2 ^ b) * R j ^ (-b + b * α + 2 * γ) *
            annularX α p (R j) u ^ b * annularZBar γ r (R j) θ ^ 2 := by
        dsimp [A₄]
        rw [lpNorm_u_rpow_eq (α := α) hRj, lpNorm_theta_sub_sq_eq (γ := γ) hRj]
        calc C_δ * (R j ^ (α * b) * annularX α p (R j) u ^ b) *
              (R j ^ (γ * 2) * annularZBar γ r (R j) θ ^ 2) * 2 ^ b * R j ^ (-b)
            = (C_δ * 2 ^ b) * (R j ^ (-b) * R j ^ (α * b) * R j ^ (γ * 2)) *
                annularX α p (R j) u ^ b * annularZBar γ r (R j) θ ^ 2 := by ring
          _ = (C_δ * 2 ^ b) * R j ^ (-b + b * α + 2 * γ) *
                annularX α p (R j) u ^ b * annularZBar γ r (R j) θ ^ 2 := by
              rw [rpow_three_mul hRj]; congr 4; ring
      rw [hrew]
      exact mul_four_le_of_nonneg (by positivity) (Real.rpow_nonneg hRj.le _)
        (Real.rpow_nonneg (annularX_nonneg hRj.le u) _) (sq_nonneg _) le_rfl (hCR j)
        (Real.rpow_le_rpow (annularX_nonneg hRj.le u) (hX_bdd j) hb_pos.le)
        (pow_le_pow_left₀ (annularZBar_nonneg hRj.le θ) (hZ_bdd j) 2)
    · have hbase := hJ4 (hR_pos j) hs hst ht hu hθ
      simp only [div_mul_eq_mul_div] at hbase
      dsimp [A₄, b]; linarith
  · obtain ⟨C_ge, hC_ge, hJ4⟩ := exists_termJ4_le_of_ge_two_conjExp hp1 hp2 hr_ge
    have hexp_le : 2 - 3 / p - 6 / r + α + 2 * γ ≤ 0 := by linarith
    obtain ⟨C_R, hCR_pos, hCR⟩ := exists_rpow_le_const_of_nonpos hR_top hexp_le
    let A₄ : ℕ → ℝ := fun j ↦
      C_ge * R j ^ (3 - 3 / p - 6 / r) *
        lpNorm (fun x ↦ θ x - thetaMean (R j) θ) (ENNReal.ofReal r)
          (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 *
        lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet (R j) (2 * R j)))
    refine ⟨1, C_ge * 2 * C_R * M_X * M_Z ^ 2, zero_le_one, by positivity, A₄,
      fun j ↦ mul_nonneg (mul_nonneg (mul_nonneg hC_ge.le (Real.rpow_nonneg (hR_pos j).le _))
        (sq_nonneg _)) lpNorm_nonneg,
      fun j ↦ ?_, fun j {s t} hs hst ht ↦ ?_⟩
    · have hRj := hR_pos j
      have hrew : A₄ j * (2 : ℝ) ^ (1 : ℝ) * R j ^ (-(1 : ℝ)) =
          (C_ge * 2) * R j ^ (2 - 3 / p - 6 / r + α + 2 * γ) *
            annularX α p (R j) u * annularZBar γ r (R j) θ ^ 2 := by
        dsimp [A₄]
        rw [lpNorm_u_eq_rpow_annularX (α := α) hRj u, lpNorm_theta_sub_sq_eq (γ := γ) hRj,
          Real.rpow_one]
        calc C_ge * R j ^ (3 - 3 / p - 6 / r) *
              (R j ^ (γ * 2) * annularZBar γ r (R j) θ ^ 2) *
              (R j ^ α * annularX α p (R j) u) * 2 * R j ^ (-(1 : ℝ))
            = (C_ge * 2) *
                (R j ^ (3 - 3 / p - 6 / r) * R j ^ (γ * 2) * R j ^ α * R j ^ (-(1 : ℝ))) *
                annularX α p (R j) u * annularZBar γ r (R j) θ ^ 2 := by ring
          _ = (C_ge * 2) * R j ^ (2 - 3 / p - 6 / r + α + 2 * γ) *
                annularX α p (R j) u * annularZBar γ r (R j) θ ^ 2 := by
              rw [rpow_four_mul hRj]; congr 4; ring
      rw [hrew]
      exact mul_four_le_of_nonneg (by positivity) (Real.rpow_nonneg hRj.le _)
        (annularX_nonneg hRj.le u) (sq_nonneg _) le_rfl (hCR j) (hX_bdd j)
        (pow_le_pow_left₀ (annularZBar_nonneg hRj.le θ) (hZ_bdd j) 2)
    · have hbase := hJ4 (hR_pos j) hs hst ht hu hθ
      rw [Real.rpow_one]
      have hnonneg : 0 ≤ δ * lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
          (volume.restrict (annulusSet (R j) t)) ^ 2 := by positivity
      simp only [div_mul_eq_mul_div] at hbase
      dsimp [A₄]; linarith

/-- Uniform Stage-1 `energyBall` bound along `R_j → +∞`, valid across all `3 / 2 < p ≤ 9 / 2`. -/
lemma r31_energyBall_bdd
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {pr : EuclideanSpace ℝ (Fin 3) → ℝ}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsSteadyTropicalClimateSolution u pr v θ)
    {p q r α β γ M_X M_Y M_Z : ℝ}
    (hp1 : 3 / 2 < p) (hp2 : p ≤ 9 / 2)
    (hq : q ∈ Set.Icc (1 : ℝ) 6) (hr : r ∈ Set.Icc (1 : ℝ) 6)
    (hα1 : α ≤ 3 / p - 1 / 2) (hα2 : 3 ≤ p → α ≤ 3 / p - 2 / 3)
    (hα3 : p < 3 → α ≤ 2 / p - 1 / 3)
    (hβ : β ≤ 3 / q - 1 / 2) (hγ : γ ≤ 3 / r - 1 / 2)
    {R : ℕ → ℝ} (hR_pos : ∀ j, 0 < R j)
    (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    (hMX : 0 ≤ M_X) (hMY : 0 ≤ M_Y) (hMZ : 0 ≤ M_Z)
    (hX_bdd : ∀ j, annularX α p (R j) u ≤ M_X)
    (hY_bdd : ∀ j, annularY β q (R j) v ≤ M_Y)
    (hZ_bdd : ∀ j, annularZBar γ r (R j) θ ≤ M_Z)
    (hq_branch :
      (q < 2 * conjExp p ∧ α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1) ∨
      (2 * conjExp p ≤ q ∧ α + 2 * β ≤ 3 / p + 6 / q - 2))
    (hr_branch :
      (r < 2 * conjExp p ∧ α + ((4 * p - 6) * r / ((6 - r) * p)) * γ ≤ 1) ∨
      (2 * conjExp p ≤ r ∧ α + 2 * γ ≤ 3 / p + 6 / r - 2))
    (hqr_branch :
      (q < 2 ∧ r < 2 ∧ (2 * q / (6 - q)) * β + (2 * r / (6 - r)) * γ ≤ 1) ∨
      (q < 2 ∧ 2 ≤ r ∧ (2 * q / (6 - q)) * β + γ ≤ (6 - r) / (2 * r)) ∨
      (2 ≤ q ∧ r < 2 ∧ β + (2 * r / (6 - r)) * γ ≤ (6 - q) / (2 * q)) ∨
      (2 ≤ q ∧ 2 ≤ r ∧ β + γ ≤ 3 / q + 3 / r - 2)) :
    ∃ M_E : ℝ, ∀ j : ℕ, energyBall (R j) (R j) u v θ ≤ M_E := by
  have hu1 : ContDiff ℝ 1 u := hsol.1.of_le (by simp)
  have hv1 : ContDiff ℝ 1 v := hsol.2.2.1.of_le (by simp)
  have hθ1 : ContDiff ℝ 1 θ := hsol.2.2.2.1.of_le (by simp)
  obtain ⟨C, C_bog, hC_pos, hCbog_pos, hstep⟩ := exists_energyBall_step_bound
  have hp_gt1 : 1 < p := by linarith
  have hCbog_p : 0 < C_bog p := hCbog_pos hp_gt1
  let δ : ℝ := 1 / (16 * C)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨e12, M₁, A12, he12_nn, hM1_nn, hA12_nn, hA12_bdd, hJ12⟩ :=
    r31_stage1_J12_step hu1.continuous hv1.continuous hθ1.continuous hp1 hp2 hq hr hδ_pos hR_pos
      hR_top hMX hMY hMZ hX_bdd hY_bdd hZ_bdd hα1 hα2 hα3 hβ hγ
  obtain ⟨e₃, M₃, he₃_nn, hM₃_nn, A₃, hA₃_nn, hA₃_bdd, hJ3⟩ :=
    r31_stage1_J3_step hu1.continuous hv1.continuous hp1 hp2 hq hCbog_p hδ_pos hR_pos hR_top
      hMX hMY hX_bdd hY_bdd hq_branch
  obtain ⟨e₄, M₄, he₄_nn, hM₄_nn, A₄, hA₄_nn, hA₄_bdd, hJ4⟩ :=
    r31_stage1_J4_step hu1.continuous hθ1.continuous hp1 hp2 hr hδ_pos hR_pos hR_top
      hMX hMZ hX_bdd hZ_bdd hr_branch
  obtain ⟨e₅, M₅, he₅_nn, hM₅_nn, A₅, hA₅_nn, hA₅_bdd, hJ5⟩ :=
    stage1_J5_step hv1.continuous hθ1.continuous hq hr hδ_pos hR_pos hR_top
      hMY hMZ hY_bdd hZ_bdd hqr_branch
  let α_vec : Fin 10 → ℝ := ![e12 0, e12 1, e12 2, e12 3, e12 4, e12 5, e12 6, e₃, e₄, e₅]
  let A_vec : ℕ → Fin 10 → ℝ := fun j ↦
    ![C * A12 j 0, C * A12 j 1, C * A12 j 2, C * A12 j 3, C * A12 j 4, C * A12 j 5, C * A12 j 6,
      C * A₃ j, C * A₄ j, C * A₅ j]
  have hα_vec_nn : ∀ i : Fin 10, 0 ≤ α_vec i := fun i ↦ by
    fin_cases i <;> first | exact he12_nn _ | exact he₃_nn | exact he₄_nn | exact he₅_nn
  have hA_vec_nn : ∀ (j : ℕ) (i : Fin 10), 0 ≤ A_vec j i := fun j i ↦ by
    fin_cases i <;> exact mul_nonneg hC_pos.le
      (by first | exact hA12_nn j _ | exact hA₃_nn j | exact hA₄_nn j | exact hA₅_nn j)
  have hstep_iter : ∀ (j : ℕ) (s t : ℝ),
      3 * R j / 2 ≤ s → s < t → t ≤ 2 * R j →
      energyBall (R j) s u v θ ≤
        (1 / 2 : ℝ) * energyBall (R j) t u v θ + ∑ i : Fin 10, A_vec j i / (t - s) ^ α_vec i := by
    intro j s t hs hst ht
    have hRj := hR_pos j
    obtain ⟨w, hw_cd, hw_bd, hraw⟩ := hstep hsol hRj hs hst ht
    have hw1 : ContDiff ℝ 1 w := hw_cd.of_le (by simp)
    have b12 := hJ12 j hs hst ht
    have b3 := hJ3 j hs hst ht hw1 (hw_bd hp_gt1)
    have b4 := hJ4 j hs hst ht
    have b5 := hJ5 j hs hst ht
    have hsum_terms :
        C * (termJ1 (R j) s t u v θ + termJ2 (R j) s t u + termJ3 s t u v w +
          termJ4 (R j) s t u θ + termJ5 (R j) s t v θ) ≤
        (2 * (C * δ)) * lpNorm u 6 (volume.restrict (annulusSet (R j) t)) ^ 2 +
        (3 * (C * δ)) * lpNorm v 6 (volume.restrict (annulusSet (R j) t)) ^ 2 +
        (3 * (C * δ)) * lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
          (volume.restrict (annulusSet (R j) t)) ^ 2 +
        ∑ i : Fin 10, A_vec j i / (t - s) ^ α_vec i := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, A_vec, α_vec,
        Matrix.cons_val_zero, Matrix.cons_val_succ]
      have hmul := mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (add_le_add b12 b3) b4) b5) hC_pos.le
      rw [Fin.sum_univ_seven] at hmul
      simp only [mul_div_assoc] at hmul ⊢
      linarith
    have hCδ : C * δ = 1 / 16 := by dsimp [δ]; field_simp
    have habs_energy :
        (1 / 2 : ℝ) * lpNorm (fderiv ℝ u) 2 (volume.restrict (annulusSet (R j) t)) ^ 2 +
        (2 * (C * δ)) * lpNorm u 6 (volume.restrict (annulusSet (R j) t)) ^ 2 +
        (3 * (C * δ)) * lpNorm v 6 (volume.restrict (annulusSet (R j) t)) ^ 2 +
        (3 * (C * δ)) * lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
          (volume.restrict (annulusSet (R j) t)) ^ 2 ≤
        (1 / 2 : ℝ) * energyBall (R j) t u v θ := by
      rw [hCδ, energyBall_def]
      have hRt : R j ≤ t := by linarith
      linarith [lpNorm_sq_annulusSet_le_ball hu1.continuous 6 hRt,
        lpNorm_sq_annulusSet_le_ball hv1.continuous 6 hRt,
        lpNorm_sq_annulusSet_le_ball (f := fun x ↦ θ x - thetaMean (R j) θ)
          (hθ1.continuous.sub (continuous_const (y := thetaMean (R j) θ))) 6 hRt,
        lpNorm_sq_annulusSet_le_ball (contDiff_one_iff_fderiv.mp hu1).2 2 hRt,
        sq_nonneg (lpNorm u 6 (volume.restrict (annulusSet (R j) t))),
        sq_nonneg (lpNorm v 6 (volume.restrict (annulusSet (R j) t))),
        sq_nonneg (lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
          (volume.restrict (annulusSet (R j) t))),
        sq_nonneg (lpNorm (fderiv ℝ v) 2 (volume.restrict (Metric.ball 0 t))),
        sq_nonneg (lpNorm (gradient θ) 2 (volume.restrict (Metric.ball 0 t)))]
    linarith
  refine ⟨iterationConst α_vec (1 / 2 : ℝ) * (C * (7 * M₁ + M₃ + M₄ + M₅)), fun j ↦ ?_⟩
  have hiter := le_of_monotoneOn_iteration_three_halves_two_zero (hR_pos j) hα_vec_nn
    (by norm_num) (by norm_num) (hA_vec_nn j) (monotoneOn_energyBall (hR_pos j) hu1 hv1 hθ1)
    (hstep_iter j)
  refine hiter.trans (mul_le_mul_of_nonneg_left ?_
    (iterationConst_nonneg hα_vec_nn (by norm_num) (by norm_num)))
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, A_vec, α_vec,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  have b0 := hA12_bdd j 0
  have b1 := hA12_bdd j 1
  have b2 := hA12_bdd j 2
  have b3 := hA12_bdd j 3
  have b4 := hA12_bdd j 4
  have b5 := hA12_bdd j 5
  have b6 := hA12_bdd j 6
  have b7 := hA₃_bdd j
  have b8 := hA₄_bdd j
  have b9 := hA₅_bdd j
  have hsum : ∑ i : Fin 10, A_vec j i * 2 ^ α_vec i * R j ^ (-α_vec i) ≤
      C * (7 * M₁ + M₃ + M₄ + M₅) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, A_vec, α_vec,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    have hs : A12 j 0 * 2 ^ e12 0 * R j ^ (-e12 0) +
        A12 j 1 * 2 ^ e12 1 * R j ^ (-e12 1) +
        A12 j 2 * 2 ^ e12 2 * R j ^ (-e12 2) +
        A12 j 3 * 2 ^ e12 3 * R j ^ (-e12 3) +
        A12 j 4 * 2 ^ e12 4 * R j ^ (-e12 4) +
        A12 j 5 * 2 ^ e12 5 * R j ^ (-e12 5) +
        A12 j 6 * 2 ^ e12 6 * R j ^ (-e12 6) +
        A₃ j * 2 ^ e₃ * R j ^ (-e₃) + A₄ j * 2 ^ e₄ * R j ^ (-e₄) +
        A₅ j * 2 ^ e₅ * R j ^ (-e₅) ≤ 7 * M₁ + M₃ + M₄ + M₅ := by linarith
    have hm := mul_le_mul_of_nonneg_left hs hC_pos.le
    linarith
  simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, A_vec, α_vec,
    Matrix.cons_val_zero, Matrix.cons_val_succ] using hsum

end Papers.arxiv_2504_17285

end
end
