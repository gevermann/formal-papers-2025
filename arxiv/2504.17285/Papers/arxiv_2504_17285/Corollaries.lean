module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yanyan Dong and Zhibing Zhang, "Some remarks on
Liouville type theorems for the 3D steady tropical climate model", arXiv:2504.17285 (v1),
https://arxiv.org/abs/2504.17285. Original paper copyright (c) 2025 Yanyan Dong and Zhibing Zhang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2504_17285.MainTheorem1
public import Papers.arxiv_2504_17285.MainTheorem2
public import Papers.arxiv_2504_17285.Remark31

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Corollaries 1.3, 1.4, and 1.5 for the 3D Steady Tropical Climate Model

In Lean with standard axioms, this module formalizes Corollaries 1.3, 1.4, and 1.5
(`\label{Cor1.3}`, `\label{Cor1.4}`, `\label{Cor1.5}`, lines 223–242 of `main.tex`) of
Dong–Zhang (`arXiv:2504.17285v1`):

1. **`corollary_1_3`** (`\label{Cor1.3}`): Poincaré–Sobolev reduction of `(A1)'`–`(A9)'`
   (`3 ≤ p ≤ 9 / 2`) to Theorem 1.1 (`liouville_theorem_main1`), passing to a convergent
   subsequence of bounded `\overline{Z}_{γ, r, R_j}(θ)`.
2. **`corollary_1_4`** (`\label{Cor1.4}`): Poincaré–Sobolev reduction of `(A10)'`–`(A17)'`
   (`3 / 2 < p < 3`) to Theorem 1.2 (`liouville_theorem_main2`).
3. **`corollary_1_5`** (`\label{Cor1.5}`): Global `L^p(ℝ³)`–`L^q(ℝ³)`–`L^λ(ℝ³)` Liouville theorem
   across all ten regimes `(B1)'`–`(B10)'`, combining Corollaries 1.3–1.4 with Remark 3.1
   (`liouville_remark_3_1_i`, `liouville_remark_3_1_iv`) at `1 / q + 1 / λ = 1`.

## Main declarations

* `Papers.«arxiv-2504.17285».corollary_1_3`: Corollary 1.3 (`\label{Cor1.3}`).
* `Papers.«arxiv-2504.17285».corollary_1_4`: Corollary 1.4 (`\label{Cor1.4}`).
* `Papers.«arxiv-2504.17285».corollary_1_5`: Corollary 1.5 (`\label{Cor1.5}`).

## Source correspondence

* `main.tex` (`arXiv:2504.17285v1`), Section 1, Corollaries 1.3–1.5
  (`\label{Cor1.3}`–`\label{Cor1.5}`, lines 223–242), Section 2, assumptions `(A1)'`–`(A17)'` and
  `(B1)'`–`(B10)'` (lines 303–353), and Section 3, Remark 3.1 (`\label{Rem3.1}`, lines 746–769).
-/

public section

noncomputable section

namespace Papers.arxiv_2504_17285

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient NNReal

private abbrev Euc3 := EuclideanSpace ℝ (Fin 3)

/-! ## 1. Auxiliary Helpers for Corollaries 1.3, 1.4, and 1.5 -/

private lemma cor14_liminf_ofReal_mul_le {f g : ℝ → ℝ} {c : ℝ} (hc_pos : 0 < c)
    (hle : ∀ R, 0 < R → g R ≤ c * f R)
    (hf_lim : Filter.liminf (fun R : ℝ ↦ ENNReal.ofReal (f R)) Filter.atTop < ⊤) :
    Filter.liminf (fun R : ℝ ↦ ENNReal.ofReal (g R)) Filter.atTop < ⊤ := by
  set L : ℝ≥0∞ := Filter.liminf (fun R : ℝ ↦ ENNReal.ofReal (f R)) Filter.atTop
  let M : ℝ := L.toReal + 1
  have hM_pos : 0 < M := by dsimp [M]; linarith [ENNReal.toReal_nonneg (a := L)]
  have hL_lt : L < ENNReal.ofReal M := by
    have hL_eq : L = ENNReal.ofReal L.toReal := (ENNReal.ofReal_toReal hf_lim.ne).symm
    calc L = ENNReal.ofReal L.toReal := hL_eq
      _ < ENNReal.ofReal M :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2 (by dsimp [M]; linarith)
  have hfreq : ∃ᶠ R : ℝ in Filter.atTop, ENNReal.ofReal (g R) ≤ ENNReal.ofReal (c * M) := by
    have h1 := Filter.frequently_lt_of_liminf_lt (hu := by isBoundedDefault) hL_lt
    have hev : ∀ᶠ R : ℝ in Filter.atTop, 0 < R := Filter.eventually_gt_atTop 0
    refine (h1.and_eventually hev).mono fun R ⟨hRlt, hRpos⟩ ↦ ?_
    have hf_le : f R ≤ M := ((ENNReal.ofReal_lt_ofReal_iff hM_pos).1 hRlt).le
    have hg_le : g R ≤ c * M := (hle R hRpos).trans (mul_le_mul_of_nonneg_left hf_le hc_pos.le)
    exact ENNReal.ofReal_le_ofReal hg_le
  exact (Filter.liminf_le_of_frequently_le' hfreq).trans_lt ENNReal.ofReal_lt_top

private lemma annularX_zero_tendsto_of_memLp {u : Euc3 → Euc3} {p : ℝ} (hp : 1 ≤ p)
    (hu : MeasureTheory.MemLp u (ENNReal.ofReal p) volume) :
    Filter.Tendsto (fun R : ℝ ↦ annularX 0 p R u) Filter.atTop (nhds 0) := by
  have h0 : ∀ R : ℝ, 0 < R → annularX 0 p R u =
      MeasureTheory.lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) := by
    intro R hR
    rw [annularX_def, neg_zero, Real.rpow_zero, one_mul]
  exact (tendsto_lpNorm_annulusSet_atTop hp hu).congr'
    (by filter_upwards [Filter.eventually_gt_atTop 0] with R hR; exact (h0 R hR).symm)

private lemma annularY_zero_tendsto_of_memLp {v : Euc3 → Euc3} {q : ℝ} (hq : 1 ≤ q)
    (hv : MeasureTheory.MemLp v (ENNReal.ofReal q) volume) :
    Filter.Tendsto (fun R : ℝ ↦ annularY 0 q R v) Filter.atTop (nhds 0) := by
  have h0 : ∀ R : ℝ, 0 < R → annularY 0 q R v =
      MeasureTheory.lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R))) := by
    intro R hR
    rw [annularY_def, neg_zero, Real.rpow_zero, one_mul]
  exact (tendsto_lpNorm_annulusSet_atTop hq hv).congr'
    (by filter_upwards [Filter.eventually_gt_atTop 0] with R hR; exact (h0 R hR).symm)

private lemma annularZPrime_zero_tendsto_of_memLp {θ : Euc3 → ℝ} {lam : ℝ} (hlam : 1 ≤ lam)
    (hθ : MeasureTheory.MemLp (gradient θ) (ENNReal.ofReal lam) volume) :
    Filter.Tendsto (fun R : ℝ ↦ annularZPrime 0 lam R θ) Filter.atTop (nhds 0) := by
  have h0 : ∀ R : ℝ, 0 < R → annularZPrime 0 lam R θ =
      MeasureTheory.lpNorm (gradient θ) (ENNReal.ofReal lam)
        (volume.restrict (annulusSet R (2 * R))) := by
    intro R hR
    rw [annularZPrime_def, neg_zero, Real.rpow_zero, one_mul]
  exact (tendsto_lpNorm_annulusSet_atTop hlam hθ).congr'
    (by filter_upwards [Filter.eventually_gt_atTop 0] with R hR; exact (h0 R hR).symm)

private lemma liminf_ofReal_eq_zero_of_tendsto_zero {f : ℝ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop (nhds 0)) :
    Filter.liminf (fun R : ℝ ↦ ENNReal.ofReal (f R)) Filter.atTop = 0 := by
  have hcomp : Filter.Tendsto (fun R : ℝ ↦ ENNReal.ofReal (f R)) Filter.atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hf
  exact hcomp.liminf_eq

private lemma limsup_ofReal_add_lt_top_of_tendsto_zero {f g : ℝ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop (nhds 0))
    (hg : Filter.Tendsto g Filter.atTop (nhds 0)) :
    Filter.limsup (fun R : ℝ ↦ ENNReal.ofReal (f R + g R)) Filter.atTop < ⊤ := by
  have hadd : Filter.Tendsto (fun R : ℝ ↦ ENNReal.ofReal (f R + g R)) Filter.atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp (by simpa only [add_zero] using hf.add hg)
  rw [hadd.limsup_eq]
  exact ENNReal.zero_lt_top

private lemma liminf_ofReal_three_add_lt_top_of_tendsto_zero {f g h : ℝ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop (nhds 0))
    (hg : Filter.Tendsto g Filter.atTop (nhds 0))
    (hh : Filter.Tendsto h Filter.atTop (nhds 0)) :
    Filter.liminf (fun R : ℝ ↦ ENNReal.ofReal (f R + g R + h R)) Filter.atTop < ⊤ := by
  have hsum :
      Filter.Tendsto (fun R : ℝ ↦ ENNReal.ofReal (f R + g R + h R)) Filter.atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp
      (by simpa only [add_zero] using (hf.add hg).add hh)
  rw [hsum.liminf_eq]
  exact ENNReal.zero_lt_top

private lemma nat_seq_radius_tendsto_zero {f : ℝ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun j : ℕ ↦ f ((j : ℝ) + 1)) Filter.atTop (nhds 0) :=
  hf.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma nat_seq_strictMono_pos :
    (∀ j : ℕ, 0 < ((j : ℝ) + 1)) ∧ StrictMono (fun j : ℕ ↦ (j : ℝ) + 1) ∧
      Filter.Tendsto (fun j : ℕ ↦ (j : ℝ) + 1) Filter.atTop Filter.atTop :=
  ⟨fun j ↦ by positivity, fun _ _ h ↦ by linarith [Nat.cast_lt (α := ℝ).mpr h],
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds⟩

private lemma zero_mem_Icc_of_ge_one {x : ℝ} (hx : 1 ≤ x) (hx6 : x ≤ 6) :
    (0 : ℝ) ∈ Set.Icc (0 : ℝ) (3 / x - 1 / 2) := by
  refine ⟨le_rfl, ?_⟩
  have hx0 : 0 < x := by linarith
  have h1 : (1 : ℝ) / 2 ≤ 3 / x := (le_div_iff₀ hx0).2 (by linarith)
  linarith

private lemma zero_mem_Icc_p_high {p : ℝ} (hp1 : 3 ≤ p) (hp2 : p ≤ 9 / 2) :
    (0 : ℝ) ∈ Set.Icc (0 : ℝ) (3 / p - 2 / 3) := by
  refine ⟨le_rfl, ?_⟩
  have hp0 : 0 < p := by linarith
  have h1 : (2 : ℝ) / 3 ≤ 3 / p := (le_div_iff₀ hp0).2 (by linarith)
  linarith

private lemma zero_mem_Icc_p_low {p : ℝ} (hp1 : 3 / 2 < p) (hp2 : p < 3) :
    (0 : ℝ) ∈ Set.Icc (0 : ℝ) (2 / p - 1 / 3) := by
  refine ⟨le_rfl, ?_⟩
  have hp0 : 0 < p := by linarith
  have h1 : (1 : ℝ) / 3 ≤ 2 / p := (le_div_iff₀ hp0).2 (by linarith)
  linarith

private lemma zero_mem_Icc_lam {lam : ℝ} (hlam1 : 1 ≤ lam) (hlam2 : lam ≤ 2) :
    (0 : ℝ) ∈ Set.Icc (0 : ℝ) (3 / lam - 3 / 2) := by
  refine ⟨le_rfl, ?_⟩
  have hlam0 : 0 < lam := by linarith
  have h1 : (3 : ℝ) / 2 ≤ 3 / lam := (le_div_iff₀ hlam0).2 (by linarith)
  linarith

private lemma one_le_six_mul_div_five_sub_three {p : ℝ} (hp : 3 / 2 < p) :
    1 ≤ 6 * p / (5 * p - 3) := by
  have hp5 : 0 < 5 * p - 3 := by linarith
  exact (one_le_div hp5).2 (by linarith)

private lemma six_mul_div_five_sub_three_le_two {p : ℝ} (hp : 3 ≤ p) :
    6 * p / (5 * p - 3) ≤ 2 := by
  have hp5 : 0 < 5 * p - 3 := by linarith
  exact (div_le_iff₀ hp5).2 (by linarith)

private lemma six_fifths_lt_six_mul_div_five_sub_three {p : ℝ} (hp : 3 / 2 < p) (_hp9 : p ≤ 9 / 2) :
    6 / 5 < 6 * p / (5 * p - 3) := by
  have hp5 : 0 < 5 * p - 3 := by linarith
  rw [lt_div_iff₀ hp5]
  linarith

private lemma two_le_two_mul_conjExp_cor {p : ℝ} (hp : 3 / 2 < p) : 2 ≤ 2 * conjExp p := by
  rw [conjExp_def]
  have hp1 : 0 < p - 1 := by linarith
  have h1 : 1 ≤ p / (p - 1) := (one_le_div hp1).2 (by linarith)
  linarith

private lemma two_mul_conjExp_le_six_cor {p : ℝ} (hp1 : 3 / 2 < p) : 2 * conjExp p ≤ 6 := by
  rw [conjExp_def]
  have hp_sub : 0 < p - 1 := by linarith
  have h1 : p / (p - 1) ≤ 3 := (div_le_iff₀ hp_sub).2 (by linarith)
  linarith

private lemma sobolev_lam_lt_two_of_p_gt_cor {p lam : ℝ} (hp : 3 / 2 < p)
    (hlam : lam < 6 * p / (5 * p - 3)) : lam < 2 := by
  have hp5 : 0 < 5 * p - 3 := by linarith
  have hlt : lam * (5 * p - 3) < 6 * p := (lt_div_iff₀ hp5).1 hlam
  by_contra hge; push Not at hge
  have : 2 * (5 * p - 3) ≤ lam * (5 * p - 3) := mul_le_mul_of_nonneg_right hge hp5.le
  linarith

private lemma three_div_q_add_three_div_lam_sub_three {q lam : ℝ} (_hq : 0 < q)
    (_hlam : 0 < lam) :
    0 < 3 / q + 3 / lam - 3 ↔ 1 < 1 / q + 1 / lam := by
  have h : 3 / q + 3 / lam - 3 = 3 * (1 / q + 1 / lam - 1) := by ring
  rw [h]; constructor <;> intro hh <;> linarith

private lemma eq_three_div_q_add_three_div_lam_sub_three {q lam : ℝ} (_hq : 0 < q)
    (_hlam : 0 < lam) (heq : 1 / q + 1 / lam = 1) :
    (0 : ℝ) = 3 / q + 3 / lam - 3 := by
  have h : 3 / q + 3 / lam - 3 = 3 * (1 / q + 1 / lam - 1) := by ring
  rw [h, heq]; ring

/-! ## 2. Main Corollaries (`Corollaries 1.3, 1.4, and 1.5`) -/

/-- **Corollary 1.3 (`\label{Cor1.3}`, lines 223–230 of `main.tex`):** if `(u, pr, v, θ)` is a
smooth solution of the 3D steady tropical climate system, `(p, q, λ, α, β, γ)` satisfies one of
the nine assumptions `(A1)'`–`(A9)'` with `p ∈ [3, 9/2]`, `q ∈ [1, 6]`, `λ ∈ [1, 2]`,
`α ∈ [0, 3/p - 2/3]`, `β ∈ [0, 3/q - 1/2]`, `γ ∈ [0, 3/λ - 3/2]`, and along a sequence
`R_j ↗ +∞` we have `X_{α,p,R_j}(u) → 0`, `lim_j Y_{β,q,R_j}(v) < +∞`, and
`lim_j Z'_{γ,λ,R_j}(θ) < +∞`, then `u = 0`, `v = 0`, and `θ` is constant. -/
theorem corollary_1_3
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {pr : EuclideanSpace ℝ (Fin 3) → ℝ}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsSteadyTropicalClimateSolution u pr v θ)
    {p q lam α β γ : ℝ}
    (hp : p ∈ Set.Icc (3 : ℝ) (9 / 2))
    (hq : q ∈ Set.Icc (1 : ℝ) 6)
    (hlam : lam ∈ Set.Icc (1 : ℝ) 2)
    (hα : α ∈ Set.Icc (0 : ℝ) (3 / p - 2 / 3))
    (hβ : β ∈ Set.Icc (0 : ℝ) (3 / q - 1 / 2))
    (hγ : γ ∈ Set.Icc (0 : ℝ) (3 / lam - 3 / 2))
    {R : ℕ → ℝ} (hR_pos : ∀ j, 0 < R j) (hR_mono : StrictMono R)
    (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    (hX : Filter.Tendsto (fun j ↦ annularX α p (R j) u) Filter.atTop (nhds 0))
    (hY : ∃ L_y : ℝ, Filter.Tendsto (fun j ↦ annularY β q (R j) v) Filter.atTop (nhds L_y))
    (hZ' : ∃ L_z : ℝ, Filter.Tendsto (fun j ↦ annularZPrime γ lam (R j) θ) Filter.atTop (nhds L_z))
    (hA : IsRegimeAPrime1To9 p q lam α β γ) :
    u = 0 ∧ v = 0 ∧ ∃ c : ℝ, θ = fun _ ↦ c := by
  let r : ℝ := 3 * lam / (3 - lam)
  obtain ⟨hr_mem, hγ_r, hAr⟩ := hA.to_isRegimeA1To9 hα hβ hγ
  have hθ1 : ContDiff ℝ 1 θ := hsol.2.2.2.1.of_le (by simp)
  obtain ⟨L_y, hY_lim⟩ := hY
  obtain ⟨L_z, hZ'_lim⟩ := hZ'
  obtain ⟨M_Z', hMZ'_nn, hZ'_bdd⟩ := exists_nonneg_bound_of_tendsto hZ'_lim
  let C_PS : ℝ := poincareSobolevShell3Const lam
  have hPS_pos : 0 < C_PS := poincareSobolevShell3Const_pos lam
  have hZ_mem : ∀ j : ℕ, annularZBar γ r (R j) θ ∈ Set.Icc (0 : ℝ) (C_PS * M_Z') := fun j ↦
    ⟨annularZBar_nonneg (hR_pos j).le θ,
      (annularZBar_le_poincareSobolev_annularZPrime hlam.1 hlam.2 (hR_pos j) hθ1).trans
        (mul_le_mul_of_nonneg_left (hZ'_bdd j) hPS_pos.le)⟩
  obtain ⟨L_z', _, φ, hφ_mono, hZ_sub⟩ := isCompact_Icc.tendsto_subseq hZ_mem
  exact liouville_theorem_main1 hsol hp hq hr_mem hα hβ hγ_r
    (fun j ↦ hR_pos (φ j)) (hR_mono.comp hφ_mono) (hR_top.comp hφ_mono.tendsto_atTop)
    (hX.comp hφ_mono.tendsto_atTop) ⟨L_y, hY_lim.comp hφ_mono.tendsto_atTop⟩ ⟨L_z', hZ_sub⟩ hAr

/-- **Corollary 1.4 (`\label{Cor1.4}`, lines 232–237 of `main.tex`):** if `(u, pr, v, θ)` is a
smooth solution of the 3D steady tropical climate system, `(p, q, λ, α, β, γ)` satisfies one of
the eight assumptions `(A10)'`–`(A17)'` with `p ∈ (3/2, 3)`, `q ∈ [1, 6]`, `λ ∈ [1, 2]`,
`α ∈ [0, 2/p - 1/3]`, `β ∈ [0, 3/q - 1/2]`, `γ ∈ [0, 3/λ - 3/2]`, and
`liminf_{R → +∞} (X_{α,p,R}(u) + Y_{β,q,R}(v) + Z'_{γ,λ,R}(θ)) < +∞`, then `u = 0`, `v = 0`,
and `θ` is constant. -/
theorem corollary_1_4
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {pr : EuclideanSpace ℝ (Fin 3) → ℝ}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsSteadyTropicalClimateSolution u pr v θ)
    {p q lam α β γ : ℝ}
    (hp : p ∈ Set.Ioo (3 / 2 : ℝ) 3)
    (hq : q ∈ Set.Icc (1 : ℝ) 6)
    (hlam : lam ∈ Set.Icc (1 : ℝ) 2)
    (hα : α ∈ Set.Icc (0 : ℝ) (2 / p - 1 / 3))
    (hβ : β ∈ Set.Icc (0 : ℝ) (3 / q - 1 / 2))
    (hγ : γ ∈ Set.Icc (0 : ℝ) (3 / lam - 3 / 2))
    (hliminf : Filter.liminf
      (fun R : ℝ ↦ ENNReal.ofReal (annularX α p R u + annularY β q R v + annularZPrime γ lam R θ))
      Filter.atTop < ⊤)
    (hA : IsRegimeAPrime10To17 p q lam α β γ) :
    u = 0 ∧ v = 0 ∧ ∃ c : ℝ, θ = fun _ ↦ c := by
  let r : ℝ := 3 * lam / (3 - lam)
  obtain ⟨hr_mem, hγ_r, hAr⟩ := hA.to_isRegimeA10To17 hα hβ hγ
  have hθ1 : ContDiff ℝ 1 θ := hsol.2.2.2.1.of_le (by simp)
  let C_PS : ℝ := poincareSobolevShell3Const lam
  have hPS_pos : 0 < C_PS := poincareSobolevShell3Const_pos lam
  let c : ℝ := max 1 C_PS
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left 1 C_PS)
  have hlim_bar : Filter.liminf
      (fun R : ℝ ↦ ENNReal.ofReal (annularX α p R u + annularY β q R v + annularZBar γ r R θ))
      Filter.atTop < ⊤ := by
    refine cor14_liminf_ofReal_mul_le hc_pos (fun R hR ↦ ?_) hliminf
    have hX_nn := annularX_nonneg (α := α) (p := p) hR.le u
    have hY_nn := annularY_nonneg (β := β) (q := q) hR.le v
    have hZ'_nn := annularZPrime_nonneg (γ := γ) (lam := lam) hR.le θ
    have hZ_le :=
      annularZBar_le_poincareSobolev_annularZPrime (γ := γ) hlam.1 hlam.2 hR hθ1
    have hc1 : 1 ≤ c := le_max_left 1 C_PS
    have hcPS : C_PS ≤ c := le_max_right 1 C_PS
    have h1 : annularX α p R u ≤ c * annularX α p R u := le_mul_of_one_le_left hX_nn hc1
    have h2 : annularY β q R v ≤ c * annularY β q R v := le_mul_of_one_le_left hY_nn hc1
    have h3 : annularZBar γ r R θ ≤ c * annularZPrime γ lam R θ :=
      hZ_le.trans (mul_le_mul_of_nonneg_right hcPS hZ'_nn)
    linarith
  exact liouville_theorem_main2 hsol hp hq hr_mem hα hβ hγ_r hlim_bar hAr

/-- **Corollary 1.5 (`\label{Cor1.5}`, lines 240–242 of `main.tex`):** if `(u, pr, v, θ)` is a
smooth solution of the 3D steady tropical climate system with `u ∈ L^p(ℝ³)`, `v ∈ L^q(ℝ³)`, and
`∇θ ∈ L^λ(ℝ³)`, where `(p, q, λ)` satisfies one of the ten assumptions `(B1)'`–`(B10)'`, then
`u = 0`, `v = 0`, and `θ` is constant. -/
theorem corollary_1_5
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {pr : EuclideanSpace ℝ (Fin 3) → ℝ}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsSteadyTropicalClimateSolution u pr v θ)
    {p q lam : ℝ}
    (hu : MeasureTheory.MemLp u (ENNReal.ofReal p) MeasureTheory.volume)
    (hv : MeasureTheory.MemLp v (ENNReal.ofReal q) MeasureTheory.volume)
    (hθ : MeasureTheory.MemLp (gradient θ) (ENNReal.ofReal lam) MeasureTheory.volume)
    (hB : IsRegimeBPrime p q lam) :
    u = 0 ∧ v = 0 ∧ ∃ c : ℝ, θ = fun _ ↦ c := by
  let R : ℕ → ℝ := fun j ↦ (j : ℝ) + 1
  obtain ⟨hR_pos, hR_mono, hR_top⟩ := nat_seq_strictMono_pos
  rcases hB with hB1 | hB2 | hB3 | hB4 | hB5 | hB6 | hB7 | hB8 | hB9 | hB10
  · rcases hB1 with ⟨hp, hq, hlam⟩
    have hp1 : 3 / 2 < p := by linarith [hp.1]
    have hp0 : 0 < p := by linarith
    have hq_mem : q ∈ Set.Icc (1 : ℝ) 6 :=
      ⟨hq.1, hq.2.le.trans (two_mul_conjExp_le_six_cor hp1)⟩
    have hlam_mem : lam ∈ Set.Icc (1 : ℝ) 2 :=
      ⟨hlam.1, (sobolev_lam_lt_two_of_p_gt_cor hp1 hlam.2).le⟩
    have hX := nat_seq_radius_tendsto_zero (annularX_zero_tendsto_of_memLp (by linarith [hp.1]) hu)
    have hY := nat_seq_radius_tendsto_zero (annularY_zero_tendsto_of_memLp hq.1 hv)
    have hZ' := nat_seq_radius_tendsto_zero (annularZPrime_zero_tendsto_of_memLp hlam.1 hθ)
    have hα := zero_mem_Icc_p_high hp.1 hp.2
    have hβ := zero_mem_Icc_of_ge_one hq.1 hq_mem.2
    have hγ := zero_mem_Icc_lam hlam.1 hlam_mem.2
    rcases lt_or_ge q 2 with hq2 | hq2 <;> rcases lt_or_ge lam (6 / 5) with hlam65 | hlam65
    · refine corollary_1_3 hsol hp hq_mem hlam_mem hα hβ hγ hR_pos hR_mono hR_top
        hX ⟨0, hY⟩ ⟨0, hZ'⟩ (Or.inl ⟨hp, ⟨hq.1, hq2⟩, ⟨hlam.1, hlam65⟩, ?_⟩)
      norm_num
    · refine corollary_1_3 hsol hp hq_mem hlam_mem hα hβ hγ hR_pos hR_mono hR_top
        hX ⟨0, hY⟩ ⟨0, hZ'⟩ (Or.inr (Or.inl ⟨hp, ⟨hq.1, hq2⟩, ⟨hlam65, hlam.2⟩, ?_⟩))
      have hlam_pos : 0 < lam := by linarith [hlam65]
      have hden : 0 < 6 - 3 * lam := by linarith [sobolev_lam_lt_two_of_p_gt_cor hp1 hlam.2]
      norm_num; exact div_nonneg hden.le (by positivity)
    · refine corollary_1_3 hsol hp hq_mem hlam_mem hα hβ hγ hR_pos hR_mono hR_top
        hX ⟨0, hY⟩ ⟨0, hZ'⟩
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, ⟨hq2, hq.2⟩, ⟨hlam.1, hlam65⟩, ?_⟩))))
      have hq_pos : 0 < q := by linarith
      have hq6 : 0 ≤ 6 - q := by linarith [hq_mem.2]
      norm_num; exact div_nonneg hq6 (by positivity)
    · have hq0 : 0 < q := by linarith
      have hlam0 : 0 < lam := by linarith [hlam65]
      have hq_inv : 1 / (2 * conjExp p) < 1 / q :=
        div_lt_div_of_pos_left one_pos hq0 hq.2
      have hlam_inv : (5 * p - 3) / (6 * p) < 1 / lam := by
        have hp5 : 0 < 5 * p - 3 := by linarith
        have h1 : lam * (5 * p - 3) < 6 * p := (lt_div_iff₀ hp5).1 hlam.2
        rw [div_lt_div_iff₀ (by positivity) hlam0]
        linarith
      have hconj_id : 1 / (2 * conjExp p) + (5 * p - 3) / (6 * p) = 4 / 3 - 1 / p := by
        rw [conjExp_def]; field_simp [hp0.ne', (by linarith : p - 1 ≠ 0)]; ring
      have hp3_nonneg : 1 ≤ 4 / 3 - 1 / p := by
        have : 1 / p ≤ 1 / 3 := div_le_div_of_nonneg_left one_pos.le (by norm_num) hp.1
        linarith
      have hsum_gt : 1 < 1 / q + 1 / lam := by linarith
      have hpos3 : 0 < 3 / q + 3 / lam - 3 :=
        (three_div_q_add_three_div_lam_sub_three hq0 hlam0).2 hsum_gt
      refine corollary_1_3 hsol hp hq_mem hlam_mem hα hβ hγ hR_pos hR_mono hR_top
        hX ⟨0, hY⟩ ⟨0, hZ'⟩ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hp, ⟨hq2, hq.2⟩, ⟨hlam65, hlam.2⟩, ?_⟩)))))
      simp only [add_zero, mul_zero]; exact ⟨by norm_num, by norm_num, hpos3⟩
  · rcases hB2 with ⟨hp, hq, hlam⟩
    have hq_mem : q ∈ Set.Icc (1 : ℝ) 6 := ⟨hq.1, by linarith [hq.2]⟩
    have hX := annularX_zero_tendsto_of_memLp (by linarith [hp.1]) hu
    have hY := annularY_zero_tendsto_of_memLp hq.1 hv
    have hZ' := annularZPrime_zero_tendsto_of_memLp hlam.1 hθ
    have hlim := liminf_ofReal_three_add_lt_top_of_tendsto_zero hX hY hZ'
    have hα := zero_mem_Icc_p_low hp.1 hp.2
    have hβ := zero_mem_Icc_of_ge_one hq.1 hq_mem.2
    have hγ := zero_mem_Icc_lam hlam.1 hlam.2
    have hp1 : 3 / 2 < p := hp.1
    rcases lt_or_ge lam (6 / 5) with hlam65 | hlam65
    · refine corollary_1_4 hsol hp hq_mem hlam hα hβ hγ hlim
        (Or.inl ⟨hp, hq, ⟨hlam.1, hlam65⟩, by norm_num⟩)
    · rcases lt_or_ge lam (6 * p / (5 * p - 3)) with hlamp | hlamp
      · refine corollary_1_4 hsol hp hq_mem hlam hα hβ hγ hlim
          (Or.inr (Or.inl ⟨hp, hq, ⟨hlam65, hlamp⟩, ?_⟩))
        have hlam0 : 0 < lam := by linarith [hlam65]
        have hden : 0 < 6 - 3 * lam := by linarith [sobolev_lam_lt_two_of_p_gt_cor hp1 hlamp]
        norm_num; exact div_nonneg hden.le (by positivity)
      · have hp0 : 0 < p := by linarith
        have hlam0 : 0 < lam := by linarith [hlam.1]
        have h3p : 1 < 3 / p := (one_lt_div hp0).2 hp.2
        have h6l : 3 ≤ 6 / lam := (le_div_iff₀ hlam0).2 (by linarith [hlam.2])
        have hstrict : (0 : ℝ) < 3 / p + 6 / lam - 4 := by linarith
        have hnonneg : 0 ≤ (6 - 3 * lam) / (2 * lam) :=
          div_nonneg (by linarith [hlam.2]) (by positivity)
        refine corollary_1_4 hsol hp hq_mem hlam hα hβ hγ hlim
          (Or.inr (Or.inr (Or.inl ⟨hp, hq, ⟨hlamp, hlam.2⟩, ?_⟩)))
        simp only [add_zero, mul_zero]
        exact ⟨by norm_num, hstrict, hnonneg⟩
  · rcases hB3 with ⟨hp, hq, hlam⟩
    have hlam_mem : lam ∈ Set.Icc (1 : ℝ) 2 := ⟨hlam.1, by linarith [hlam.2]⟩
    have hX := annularX_zero_tendsto_of_memLp (by linarith [hp.1]) hu
    have hY := annularY_zero_tendsto_of_memLp hq.1 hv
    have hZ' := annularZPrime_zero_tendsto_of_memLp hlam.1 hθ
    have hlim := liminf_ofReal_three_add_lt_top_of_tendsto_zero hX hY hZ'
    have hα := zero_mem_Icc_p_low hp.1 hp.2
    have hβ := zero_mem_Icc_of_ge_one hq.1 hq.2
    have hγ := zero_mem_Icc_lam hlam.1 hlam_mem.2
    rcases lt_or_ge q 2 with hq2 | hq2
    · exact corollary_1_4 hsol hp hq hlam_mem hα hβ hγ hlim
        (Or.inl ⟨hp, ⟨hq.1, hq2⟩, hlam, by norm_num⟩)
    · rcases lt_or_ge q (2 * conjExp p) with hqp | hqp
      · refine corollary_1_4 hsol hp hq hlam_mem hα hβ hγ hlim
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, ⟨hq2, hqp⟩, hlam, ?_⟩))))
        have hq0 : 0 < q := by linarith
        norm_num; exact div_nonneg (by linarith [hq.2]) (by positivity)
      · have hp0 : 0 < p := by linarith [hp.1]
        have hq0 : 0 < q := by linarith [hq.1]
        have h3p : 1 < 3 / p := (one_lt_div hp0).2 hp.2
        have h6q : 1 ≤ 6 / q := (one_le_div hq0).2 hq.2
        have hstrict : (0 : ℝ) < 3 / p + 6 / q - 2 := by linarith
        have hnonneg : 0 ≤ (6 - q) / (2 * q) := div_nonneg (by linarith [hq.2]) (by positivity)
        refine corollary_1_4 hsol hp hq hlam_mem hα hβ hγ hlim
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, ⟨hqp, hq.2⟩, hlam, ?_⟩)))))))
        simp only [add_zero, mul_zero]
        exact ⟨hstrict, by norm_num, hnonneg⟩
  · rcases hB4 with ⟨hp, hq, hlam, hineq⟩
    have hq_mem : q ∈ Set.Icc (1 : ℝ) 6 := ⟨hq.1, by linarith [hq.2]⟩
    have hlam1 : 1 ≤ lam := (one_le_six_mul_div_five_sub_three (by linarith [hp.1])).trans hlam.1
    have hlam_mem : lam ∈ Set.Icc (1 : ℝ) 2 := ⟨hlam1, hlam.2⟩
    have hX := nat_seq_radius_tendsto_zero (annularX_zero_tendsto_of_memLp (by linarith [hp.1]) hu)
    have hY := nat_seq_radius_tendsto_zero (annularY_zero_tendsto_of_memLp hq.1 hv)
    have hZ' := nat_seq_radius_tendsto_zero (annularZPrime_zero_tendsto_of_memLp hlam1 hθ)
    have hα := zero_mem_Icc_p_high hp.1 hp.2
    have hβ := zero_mem_Icc_of_ge_one hq.1 hq_mem.2
    have hγ := zero_mem_Icc_lam hlam1 hlam.2
    have hnonneg1 : 0 ≤ 3 / p + 6 / lam - 4 := by
      have h' : 3 / p + 6 / lam - 4 = 3 * (1 / p + 2 / lam - 4 / 3) := by ring
      rw [h']; linarith
    have hnonneg2 : 0 ≤ (6 - 3 * lam) / (2 * lam) :=
      div_nonneg (by linarith [hlam.2]) (by positivity)
    refine corollary_1_3 hsol hp hq_mem hlam_mem hα hβ hγ hR_pos hR_mono hR_top
      hX ⟨0, hY⟩ ⟨0, hZ'⟩ (Or.inr (Or.inr (Or.inl ⟨hp, hq, hlam, ?_⟩)))
    simp only [add_zero, mul_zero]
    exact ⟨by norm_num, hnonneg1, hnonneg2⟩
  · rcases hB5 with ⟨hp, hq, hlam, hineq⟩
    have hp1 : 3 / 2 < p := by linarith [hp.1]
    have hq1 : 1 ≤ q :=
      (by norm_num : (1 : ℝ) ≤ 2).trans ((two_le_two_mul_conjExp_cor hp1).trans hq.1)
    have hq_mem : q ∈ Set.Icc (1 : ℝ) 6 := ⟨hq1, hq.2⟩
    have hlam_mem : lam ∈ Set.Icc (1 : ℝ) 2 := ⟨hlam.1, by linarith [hlam.2]⟩
    have hX := nat_seq_radius_tendsto_zero (annularX_zero_tendsto_of_memLp (by linarith [hp.1]) hu)
    have hY := nat_seq_radius_tendsto_zero (annularY_zero_tendsto_of_memLp hq1 hv)
    have hZ' := nat_seq_radius_tendsto_zero (annularZPrime_zero_tendsto_of_memLp hlam.1 hθ)
    have hα := zero_mem_Icc_p_high hp.1 hp.2
    have hβ := zero_mem_Icc_of_ge_one hq1 hq.2
    have hγ := zero_mem_Icc_lam hlam.1 hlam_mem.2
    have hnonneg1 : 0 ≤ 3 / p + 6 / q - 2 := by
      have h' : 3 / p + 6 / q - 2 = 3 * (1 / p + 2 / q - 2 / 3) := by ring
      rw [h']; linarith
    have hnonneg2 : 0 ≤ (6 - q) / (2 * q) := div_nonneg (by linarith [hq.2]) (by positivity)
    refine corollary_1_3 hsol hp hq_mem hlam_mem hα hβ hγ hR_pos hR_mono hR_top
      hX ⟨0, hY⟩ ⟨0, hZ'⟩ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hp, hq, hlam, ?_⟩)))))))
    simp only [add_zero, mul_zero]
    exact ⟨hnonneg1, by norm_num, hnonneg2⟩
  · rcases hB6 with ⟨hp, hq, hlam, hineq1, hineq2⟩
    have hp1 : 3 / 2 < p := by linarith [hp.1]
    have hq1 : 1 ≤ q := by linarith [hq.1]
    have hq_mem : q ∈ Set.Icc (1 : ℝ) 6 := ⟨hq1, hq.2.le.trans (two_mul_conjExp_le_six_cor hp1)⟩
    have hlam1 : 1 ≤ lam := (one_le_six_mul_div_five_sub_three hp1).trans hlam.1
    have hlam_mem : lam ∈ Set.Icc (1 : ℝ) 2 := ⟨hlam1, hlam.2⟩
    have hX := nat_seq_radius_tendsto_zero (annularX_zero_tendsto_of_memLp (by linarith [hp.1]) hu)
    have hY := nat_seq_radius_tendsto_zero (annularY_zero_tendsto_of_memLp hq1 hv)
    have hZ' := nat_seq_radius_tendsto_zero (annularZPrime_zero_tendsto_of_memLp hlam1 hθ)
    have hα := zero_mem_Icc_p_high hp.1 hp.2
    have hβ := zero_mem_Icc_of_ge_one hq1 hq_mem.2
    have hγ := zero_mem_Icc_lam hlam1 hlam.2
    have hnonneg1 : 0 ≤ 3 / p + 6 / lam - 4 := by
      have h' : 3 / p + 6 / lam - 4 = 3 * (1 / p + 2 / lam - 4 / 3) := by ring
      rw [h']; linarith
    rcases lt_or_eq_of_le hineq2 with hgt | heq
    · have hpos : 0 < 3 / q + 3 / lam - 3 :=
        (three_div_q_add_three_div_lam_sub_three (by linarith) (by linarith)).2 hgt
      refine corollary_1_3 hsol hp hq_mem hlam_mem hα hβ hγ hR_pos hR_mono hR_top
        hX ⟨0, hY⟩ ⟨0, hZ'⟩ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hp, hq, hlam, ?_⟩))))))
      simp only [add_zero, mul_zero]
      exact ⟨by norm_num, hnonneg1, hpos⟩
    · have heq0 : (0 : ℝ) = 3 / q + 3 / lam - 3 :=
        eq_three_div_q_add_three_div_lam_sub_three (by linarith) (by linarith) heq.symm
      exact liouville_remark_3_1_i hsol hp hq_mem hlam_mem hα hβ hγ hR_pos hR_mono hR_top
        hX ⟨0, hY⟩ ⟨0, hZ'⟩
        ⟨hp, by linarith [heq0], Or.inr (Or.inl ⟨hq, hlam, by norm_num, by linarith⟩)⟩
        (Or.inl hY)
  · rcases hB7 with ⟨hp, hq, hlam, hineq1, hineq2⟩
    have hp1 : 3 / 2 < p := by linarith [hp.1]
    have hq1 : 1 ≤ q :=
      (by norm_num : (1 : ℝ) ≤ 2).trans ((two_le_two_mul_conjExp_cor hp1).trans hq.1)
    have hq_mem : q ∈ Set.Icc (1 : ℝ) 6 := ⟨hq1, hq.2⟩
    have hlam1 : 1 ≤ lam := by linarith [hlam.1]
    have hlam_mem : lam ∈ Set.Icc (1 : ℝ) 2 :=
      ⟨hlam1, (sobolev_lam_lt_two_of_p_gt_cor hp1 hlam.2).le⟩
    have hX := nat_seq_radius_tendsto_zero (annularX_zero_tendsto_of_memLp (by linarith [hp.1]) hu)
    have hY := nat_seq_radius_tendsto_zero (annularY_zero_tendsto_of_memLp hq1 hv)
    have hZ' := nat_seq_radius_tendsto_zero (annularZPrime_zero_tendsto_of_memLp hlam1 hθ)
    have hα := zero_mem_Icc_p_high hp.1 hp.2
    have hβ := zero_mem_Icc_of_ge_one hq1 hq.2
    have hγ := zero_mem_Icc_lam hlam1 hlam_mem.2
    have hnonneg1 : 0 ≤ 3 / p + 6 / q - 2 := by
      have h' : 3 / p + 6 / q - 2 = 3 * (1 / p + 2 / q - 2 / 3) := by ring
      rw [h']; linarith
    rcases lt_or_eq_of_le hineq2 with hgt | heq
    · have hpos : 0 < 3 / q + 3 / lam - 3 :=
        (three_div_q_add_three_div_lam_sub_three (by linarith) (by linarith)).2 hgt
      refine corollary_1_3 hsol hp hq_mem hlam_mem hα hβ hγ hR_pos hR_mono hR_top
        hX ⟨0, hY⟩ ⟨0, hZ'⟩ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hp, hq, hlam, ?_⟩))))))))
      simp only [add_zero, mul_zero]
      exact ⟨hnonneg1, by norm_num, hpos⟩
    · have heq0 : (0 : ℝ) = 3 / q + 3 / lam - 3 :=
        eq_three_div_q_add_three_div_lam_sub_three (by linarith) (by linarith) heq.symm
      exact liouville_remark_3_1_i hsol hp hq_mem hlam_mem hα hβ hγ hR_pos hR_mono hR_top
        hX ⟨0, hY⟩ ⟨0, hZ'⟩
        ⟨hp, by linarith [heq0], Or.inr (Or.inr (Or.inl ⟨hq, hlam, by linarith, by norm_num⟩))⟩
        (Or.inl hY)
  · rcases hB8 with ⟨hp, hq, hlam, hineq1, hineq2, hineq3⟩
    have hp1 : 3 / 2 < p := by linarith [hp.1]
    have hq1 : 1 ≤ q :=
      (by norm_num : (1 : ℝ) ≤ 2).trans ((two_le_two_mul_conjExp_cor hp1).trans hq.1)
    have hq_mem : q ∈ Set.Icc (1 : ℝ) 6 := ⟨hq1, hq.2⟩
    have hlam1 : 1 ≤ lam := (one_le_six_mul_div_five_sub_three hp1).trans hlam.1
    have hlam_mem : lam ∈ Set.Icc (1 : ℝ) 2 := ⟨hlam1, hlam.2⟩
    have hX := nat_seq_radius_tendsto_zero (annularX_zero_tendsto_of_memLp (by linarith [hp.1]) hu)
    have hY := nat_seq_radius_tendsto_zero (annularY_zero_tendsto_of_memLp hq1 hv)
    have hZ' := nat_seq_radius_tendsto_zero (annularZPrime_zero_tendsto_of_memLp hlam1 hθ)
    have hα := zero_mem_Icc_p_high hp.1 hp.2
    have hβ := zero_mem_Icc_of_ge_one hq1 hq.2
    have hγ := zero_mem_Icc_lam hlam1 hlam.2
    have hnonneg1 : 0 ≤ 3 / p + 6 / q - 2 := by
      have h' : 3 / p + 6 / q - 2 = 3 * (1 / p + 2 / q - 2 / 3) := by ring
      rw [h']; linarith
    have hnonneg2 : 0 ≤ 3 / p + 6 / lam - 4 := by
      have h' : 3 / p + 6 / lam - 4 = 3 * (1 / p + 2 / lam - 4 / 3) := by ring
      rw [h']; linarith
    rcases lt_or_eq_of_le hineq3 with hgt | heq
    · have hpos : 0 < 3 / q + 3 / lam - 3 :=
        (three_div_q_add_three_div_lam_sub_three (by linarith) (by linarith)).2 hgt
      refine corollary_1_3 hsol hp hq_mem hlam_mem hα hβ hγ hR_pos hR_mono hR_top
        hX ⟨0, hY⟩ ⟨0, hZ'⟩ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨hp, hq, hlam, ?_⟩))))))))
      simp only [add_zero, mul_zero]
      exact ⟨hnonneg1, hnonneg2, hpos⟩
    · have heq0 : (0 : ℝ) = 3 / q + 3 / lam - 3 :=
        eq_three_div_q_add_three_div_lam_sub_three (by linarith) (by linarith) heq.symm
      exact liouville_remark_3_1_i hsol hp hq_mem hlam_mem hα hβ hγ hR_pos hR_mono hR_top
        hX ⟨0, hY⟩ ⟨0, hZ'⟩
        ⟨hp, by linarith [heq0], Or.inr (Or.inr (Or.inr ⟨hq, hlam, by linarith, by linarith⟩))⟩
        (Or.inl hY)
  · rcases hB9 with ⟨hp, hq, hlam, hineq⟩
    have hp1 : 3 / 2 < p := hp.1
    have hp0 : 0 < p := by linarith
    have hq1 : 1 ≤ q := by linarith [hq.1]
    have hq_mem : q ∈ Set.Icc (1 : ℝ) 6 := ⟨hq1, hq.2.le.trans (two_mul_conjExp_le_six_cor hp1)⟩
    have hlam1 : 1 ≤ lam := by linarith [hlam.1]
    have hlam_mem : lam ∈ Set.Icc (1 : ℝ) 2 := ⟨hlam1, hlam.2⟩
    have hX := annularX_zero_tendsto_of_memLp (by linarith [hp.1]) hu
    have hY := annularY_zero_tendsto_of_memLp hq1 hv
    have hZ' := annularZPrime_zero_tendsto_of_memLp hlam1 hθ
    have hlim := liminf_ofReal_three_add_lt_top_of_tendsto_zero hX hY hZ'
    have hα := zero_mem_Icc_p_low hp.1 hp.2
    have hβ := zero_mem_Icc_of_ge_one hq1 hq_mem.2
    have hγ := zero_mem_Icc_lam hlam1 hlam.2
    have h_alt : (Filter.liminf (fun R : ℝ ↦ ENNReal.ofReal (annularY 0 q R v)) Filter.atTop = 0 ∧
        Filter.limsup (fun R : ℝ ↦ ENNReal.ofReal (annularX 0 p R u + annularZPrime 0 lam R θ))
          Filter.atTop < ⊤) ∨
        (Filter.limsup (fun R : ℝ ↦ ENNReal.ofReal (annularX 0 p R u + annularY 0 q R v))
          Filter.atTop < ⊤ ∧
        Filter.liminf (fun R : ℝ ↦ ENNReal.ofReal (annularZPrime 0 lam R θ)) Filter.atTop = 0) :=
      Or.inl ⟨liminf_ofReal_eq_zero_of_tendsto_zero hY,
        limsup_ofReal_add_lt_top_of_tendsto_zero hX hZ'⟩
    rcases lt_or_ge lam (6 * p / (5 * p - 3)) with hlamp | hlamp
    · rcases lt_or_eq_of_le hineq with hgt | heq
      · have hpos : 0 < 3 / q + 3 / lam - 3 :=
          (three_div_q_add_three_div_lam_sub_three (by linarith) (by linarith)).2 hgt
        refine corollary_1_4 hsol hp hq_mem hlam_mem hα hβ hγ hlim
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, hq, ⟨hlam.1, hlamp⟩, ?_⟩)))))
        simp only [add_zero, mul_zero]
        exact ⟨by norm_num, by norm_num, hpos⟩
      · have heq0 : (0 : ℝ) = 3 / q + 3 / lam - 3 :=
          eq_three_div_q_add_three_div_lam_sub_three (by linarith) (by linarith) heq.symm
        exact liouville_remark_3_1_iv hsol hp hq_mem hlam_mem hα hβ hγ
          ⟨hp, by linarith [heq0], Or.inl ⟨hq, ⟨hlam.1, hlamp⟩, by norm_num, by norm_num⟩⟩ h_alt
    · have hlam0 : 0 < lam := by linarith
      have h3p : 1 < 3 / p := (one_lt_div hp0).2 hp.2
      have h6l : 3 ≤ 6 / lam := (le_div_iff₀ hlam0).2 (by linarith [hlam.2])
      have hstrict : (0 : ℝ) < 3 / p + 6 / lam - 4 := by linarith
      rcases lt_or_eq_of_le hineq with hgt | heq
      · have hpos : 0 < 3 / q + 3 / lam - 3 :=
          (three_div_q_add_three_div_lam_sub_three (by linarith) (by linarith)).2 hgt
        refine corollary_1_4 hsol hp hq_mem hlam_mem hα hβ hγ hlim
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, hq, ⟨hlamp, hlam.2⟩, ?_⟩))))))
        simp only [add_zero, mul_zero]
        exact ⟨by norm_num, hstrict, hpos⟩
      · have heq0 : (0 : ℝ) = 3 / q + 3 / lam - 3 :=
          eq_three_div_q_add_three_div_lam_sub_three (by linarith) (by linarith) heq.symm
        exact liouville_remark_3_1_iv hsol hp hq_mem hlam_mem hα hβ hγ
          ⟨hp, by linarith [heq0],
            Or.inr (Or.inl ⟨hq, ⟨hlamp, hlam.2⟩, by norm_num, by linarith⟩)⟩ h_alt
  · rcases hB10 with ⟨hp, hq, hlam, hineq⟩
    have hp1 : 3 / 2 < p := hp.1
    have hp0 : 0 < p := by linarith
    have hq1 : 1 ≤ q := by linarith [hq.1]
    have hq_mem : q ∈ Set.Icc (1 : ℝ) 6 := ⟨hq1, hq.2⟩
    have hlam1 : 1 ≤ lam := by linarith [hlam.1]
    have hlam_mem : lam ∈ Set.Icc (1 : ℝ) 2 :=
      ⟨hlam1, (sobolev_lam_lt_two_of_p_gt_cor hp1 hlam.2).le⟩
    have hX := annularX_zero_tendsto_of_memLp (by linarith [hp.1]) hu
    have hY := annularY_zero_tendsto_of_memLp hq1 hv
    have hZ' := annularZPrime_zero_tendsto_of_memLp hlam1 hθ
    have hlim := liminf_ofReal_three_add_lt_top_of_tendsto_zero hX hY hZ'
    have hα := zero_mem_Icc_p_low hp.1 hp.2
    have hβ := zero_mem_Icc_of_ge_one hq1 hq.2
    have hγ := zero_mem_Icc_lam hlam1 hlam_mem.2
    have h_alt : (Filter.liminf (fun R : ℝ ↦ ENNReal.ofReal (annularY 0 q R v)) Filter.atTop = 0 ∧
        Filter.limsup (fun R : ℝ ↦ ENNReal.ofReal (annularX 0 p R u + annularZPrime 0 lam R θ))
          Filter.atTop < ⊤) ∨
        (Filter.limsup (fun R : ℝ ↦ ENNReal.ofReal (annularX 0 p R u + annularY 0 q R v))
          Filter.atTop < ⊤ ∧
        Filter.liminf (fun R : ℝ ↦ ENNReal.ofReal (annularZPrime 0 lam R θ)) Filter.atTop = 0) :=
      Or.inl ⟨liminf_ofReal_eq_zero_of_tendsto_zero hY,
        limsup_ofReal_add_lt_top_of_tendsto_zero hX hZ'⟩
    rcases lt_or_ge q (2 * conjExp p) with hqp | hqp
    · rcases lt_or_eq_of_le hineq with hgt | heq
      · have hpos : 0 < 3 / q + 3 / lam - 3 :=
          (three_div_q_add_three_div_lam_sub_three (by linarith) (by linarith)).2 hgt
        refine corollary_1_4 hsol hp hq_mem hlam_mem hα hβ hγ hlim
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, ⟨hq.1, hqp⟩, hlam, ?_⟩)))))
        simp only [add_zero, mul_zero]
        exact ⟨by norm_num, by norm_num, hpos⟩
      · have heq0 : (0 : ℝ) = 3 / q + 3 / lam - 3 :=
          eq_three_div_q_add_three_div_lam_sub_three (by linarith) (by linarith) heq.symm
        exact liouville_remark_3_1_iv hsol hp hq_mem hlam_mem hα hβ hγ
          ⟨hp, by linarith [heq0], Or.inl ⟨⟨hq.1, hqp⟩, hlam, by norm_num, by norm_num⟩⟩ h_alt
    · have hq0 : 0 < q := by linarith
      have h3p : 1 < 3 / p := (one_lt_div hp0).2 hp.2
      have h6q : 1 ≤ 6 / q := (one_le_div hq0).2 hq.2
      have hstrict : (0 : ℝ) < 3 / p + 6 / q - 2 := by linarith
      rcases lt_or_eq_of_le hineq with hgt | heq
      · have hpos : 0 < 3 / q + 3 / lam - 3 :=
          (three_div_q_add_three_div_lam_sub_three (by linarith) (by linarith)).2 hgt
        refine corollary_1_4 hsol hp hq_mem hlam_mem hα hβ hγ hlim
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨hp, ⟨hqp, hq.2⟩, hlam, ?_⟩)))))))
        simp only [add_zero, mul_zero]
        exact ⟨hstrict, by norm_num, hpos⟩
      · have heq0 : (0 : ℝ) = 3 / q + 3 / lam - 3 :=
          eq_three_div_q_add_three_div_lam_sub_three (by linarith) (by linarith) heq.symm
        exact liouville_remark_3_1_iv hsol hp hq_mem hlam_mem hα hβ hγ
          ⟨hp, by linarith [heq0], Or.inr (Or.inr ⟨⟨hqp, hq.2⟩, hlam, by linarith, by norm_num⟩)⟩
          h_alt

end Papers.arxiv_2504_17285

end
end
