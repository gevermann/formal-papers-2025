module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josefa Caballero, Hanna
   Okrasińska-Płociniczak, Łukasz Płociniczak, Kishin Sadarangani, "Functional equation arising
   in behavioral sciences: solvability and collocation scheme in Hölder spaces",
   arXiv:2502.15324, https://arxiv.org/abs/2502.15324, DOI:
   https://doi.org/10.1016/j.apnum.2025.02.010. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2502_15324.CounterexampleSeries

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Counterexamples for Source Statement Discrepancies

Constructs explicit counterexamples on genuine interval Hölder and collocation carriers
(`HolderInterval`, `vanishingSubspace`, `boundarySet`, `C1HolderInterval`, `collocationApprox`)
for the compiled statement discrepancies in *Functional equation arising in behavioral sciences:
solvability and collocation scheme in Hölder spaces*:

1. **Anchored Hölder product inequality**: `nota1_counterexample` shows that
   omitting the anchor product term `|f(0) g(0)|` fails on `f = g = const 1`.
2. **Boundary contraction constant** (`\label{teo1}`(iv)): `one_le_teo1_iv_printed_const` and
   `not_teo1_iv_printed_lt_one` show that the unvanishing norm-bound constant printed as the
   contraction hypothesis is always `≥ 1` under the theorem's own boundary hypotheses.
3. **Collocation right-endpoint condition** (`\eqref{eqn:Collocation}`):
   `one_le_supNorm_sub_of_boundary_one` and `not_tendsto_of_printed_collocation_bc` show that
   imposing `f_h(1) = 1` while approximating `f ∈ H_0^γ[0, 1]` forces `‖f - f_h‖_∞ ≥ 1`.
4. **Uniform collocation convergence without logarithmic factor**:
   on the valid `γ = 1 / 2` equation (`cePhi`, `cePhi1`, `cePhi2`, `ceContraction`), the lacunary
   oscillatory series `counterExFunK0` (`k = 0`) and `counterExFunK1` (`k = 1`) refute the
   log-free uniform bounds `O(N ^ (-1 / 2))` and `O(N ^ (-3 / 2))`
   (`thm_convergence_k0_counterexample`, `thm_convergence_k1_counterexample`).
5. **Section 5 parameter interval**: `section5_printed_alpha_counterexample` exhibits `γ = 1 / 2`,
   `α = 1 / 4` inside `(0, (2 ^ (2 - γ) * (1 + 2 ^ (1 - γ))) ^ (-γ))` whose collocation
   contraction constant equals `√2 > (1 + √2)⁻¹`.

## Main declarations

* `Papers.arxiv_2502_15324.nota1_counterexample`: counterexample to the unanchored product
  inequality.
* `Papers.arxiv_2502_15324.one_le_teo1_iv_printed_const`,
  `Papers.arxiv_2502_15324.not_teo1_iv_printed_lt_one`: universal `≥ 1` lower bound for the
  printed fixed-point constant.
* `Papers.arxiv_2502_15324.one_le_supNorm_sub_of_boundary_one`,
  `Papers.arxiv_2502_15324.not_tendsto_of_printed_collocation_bc`: uniform error obstruction from
  `f_h(1) = 1` on `vanishingSubspace`.
* `Papers.arxiv_2502_15324.not_exists_supNorm_sub_collocationApprox_le_k0`,
  `Papers.arxiv_2502_15324.thm_convergence_k0_counterexample`,
  `Papers.arxiv_2502_15324.not_exists_supNorm_sub_collocationApprox_le_k1`,
  `Papers.arxiv_2502_15324.thm_convergence_k1_counterexample`: refutation of log-free
  `O(h^{k + γ})` uniform collocation bounds for both `k = 0` and `k = 1`.
* `Papers.arxiv_2502_15324.section5_printed_alpha_counterexample`: counterexample to the printed
  Section 5 parameter exponent `-\gamma`.

## Source correspondence

Corresponds to the statement discrepancy analysis for `\label{nota1}`, `\label{teo1}`(iv),
`\eqref{eqn:Collocation}`, and Section 5 of
`collocationHolder.tex`.

## Formalization Notes

Documents and formalizes counterexamples on genuine carriers for the five compiled statement
discrepancies listed above; the corresponding repaired theorems are proved in
`HolderInterval`, `FunctionalEquation`, and `Collocation`.
-/

@[expose] public section

noncomputable section
namespace Papers.arxiv_2502_15324

open Filter Metric Set Topology
open scoped NNReal

/-! ### 1. Discrepancies in `\label{nota1}`, `\label{teo1}`(iv), and `\eqref{eqn:Collocation}` -/

section ElementaryCounterexamples

/-- Counterexample to the unanchored product estimate printed in `\label{nota1}`: taking
`f = g = HolderInterval.const 1` gives `‖f * g‖ = 1` while the printed right-hand side is `0`. -/
theorem nota1_counterexample {γ : ℝ≥0} :
    ∃ f g : HolderInterval γ 0 1,
      ¬ (‖f * g‖ ≤ f.supNorm * (‖g‖ - |g ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩|) +
        g.supNorm * (‖f‖ - |f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩|)) := by
  refine ⟨HolderInterval.const 1, HolderInterval.const 1, ?_⟩
  rw [← HolderInterval.const_mul, one_mul, HolderInterval.norm_const zero_le_one 1,
    HolderInterval.const_apply, abs_one, sub_self, mul_zero, add_zero]
  norm_num

/-- Under the standing hypotheses `φ ∈ boundarySet γ 0 1 zero_le_one`, `φ₁ : [0, 1] → [0, 1]`,
and `φ₁(1) = 1`, the unvanishing norm-bound constant printed in `\label{teo1}`(iv) is always at
least `1`. -/
theorem one_le_teo1_iv_printed_const {γ : ℝ≥0} {φ : HolderInterval γ 0 1}
    {φ₁ φ₂ : HolderInterval 1 0 1} (hφ : φ ∈ boundarySet γ 0 1 zero_le_one)
    (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1)
    (hφ₁_one : φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1) :
    1 ≤ ‖φ‖ * (2 * ‖φ₂‖ ^ (γ : ℝ) +
      (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ) + ‖φ₁‖ ^ (γ : ℝ)) := by
  rw [mem_boundarySet_iff] at hφ
  have hφ_norm : 1 ≤ ‖φ‖ := by
    have hd := φ.holderWith.dist_le
      ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
    rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq, hφ.2, hφ.1, sub_zero, abs_one,
      Real.one_rpow, mul_one, ← HolderInterval.seminorm_def] at hd
    exact hd.trans (φ.seminorm_le_norm zero_le_one)
  have hφ₁_norm : 1 ≤ ‖φ₁‖ := by
    have h1 := φ₁.abs_apply_le_norm ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
    rwa [hφ₁_one, abs_one] at h1
  have hφ₁_pow : 1 ≤ ‖φ₁‖ ^ (γ : ℝ) := Real.one_le_rpow hφ₁_norm γ.coe_nonneg
  have hφ₁_sub : 0 ≤ ‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ := by
    rw [HolderInterval.norm_eq_abs_left_add_seminorm zero_le_one,
      abs_of_nonneg (hφ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩).1, add_sub_cancel_left]
    exact φ₁.seminorm_nonneg
  have h1 : 0 ≤ 2 * ‖φ₂‖ ^ (γ : ℝ) := by positivity
  have h2 : 0 ≤ (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ) :=
    Real.rpow_nonneg hφ₁_sub _
  exact one_le_mul_of_one_le_of_one_le hφ_norm (by linarith)

/-- Under the standing hypotheses of `\label{teo1}`(iv), the printed strict inequality `< 1` is
unsatisfiable. -/
theorem not_teo1_iv_printed_lt_one {γ : ℝ≥0} {φ : HolderInterval γ 0 1}
    {φ₁ φ₂ : HolderInterval 1 0 1} (hφ : φ ∈ boundarySet γ 0 1 zero_le_one)
    (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1)
    (hφ₁_one : φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1) :
    ¬ (‖φ‖ * (2 * ‖φ₂‖ ^ (γ : ℝ) +
      (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ) + ‖φ₁‖ ^ (γ : ℝ)) < 1) :=
  not_lt_of_ge (one_le_teo1_iv_printed_const hφ hφ₁ hφ₁_one)

/-- Any candidate approximation `f_h` satisfying the printed boundary condition `f_h(1) = 1` has
uniform distance at least `1` from every homogeneous solution `f ∈ H_0^γ[0, 1]`. -/
theorem one_le_supNorm_sub_of_boundary_one {γ : ℝ≥0}
    (f : vanishingSubspace γ 0 1 zero_le_one) (f_h : HolderInterval γ 0 1)
    (hf_h : f_h ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1) :
    1 ≤ (f.1 - f_h).supNorm := by
  have hf1 : f.1 ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 0 :=
    (mem_vanishingSubspace_iff.mp f.2).2
  have hpt := (f.1 - f_h).abs_apply_le_supNorm ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
  rwa [HolderInterval.sub_apply, hf1, hf_h, zero_sub, abs_neg, abs_one] at hpt

/-- No sequence `f_h : ℕ → HolderInterval γ 0 1` satisfying the printed right-endpoint condition
`f_h N 1 = 1` can converge uniformly (`supNorm → 0`) to an element `f ∈ H_0^γ[0, 1]`. -/
theorem not_tendsto_of_printed_collocation_bc {γ : ℝ≥0}
    (f : vanishingSubspace γ 0 1 zero_le_one) (f_h : ℕ → HolderInterval γ 0 1)
    (hf_h : ∀ N, f_h N ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1) :
    ¬ Tendsto (fun N ↦ (f.1 - f_h N).supNorm) atTop (𝓝 0) := by
  intro ht
  obtain ⟨N, hN⟩ := (ht.eventually (Iio_mem_nhds zero_lt_one)).exists
  exact (not_lt_of_ge (one_le_supNorm_sub_of_boundary_one f (f_h N) (hf_h N))) hN

end ElementaryCounterexamples

/-! ### 2. Refutation of Log-Free Uniform Convergence (`\label{thm:Convergence}`, `k = 0, 1`) -/

section UniformConvergenceCounterexamples

private def sinSqVan (N : ℕ) : vanishingSubspace (1 / 2) 0 1 zero_le_one :=
  ⟨sinSqInterval N, sinSqInterval_mem_vanishingSubspace N⟩

private def ceModeErr (r s : ℕ) : vanishingSubspace (1 / 2) 0 1 zero_le_one :=
  collocationErrorOp ceGammaLe (ceGrid r) (ceGrid_pos r) cePhi1Mem cePhi2Mem cePhiBoundary
    cePhi1One cePhi2Zero ceContraction (sinSqVan (ceGrid s))

private lemma projOp_sinSqInterval_eq_zero {N K : ℕ} (hN : 0 < N) (hdvd : N ∣ K) :
    projOp zero_lt_one N hN ceGammaLe (sinSqInterval K) = 0 := by
  obtain ⟨q, rfl⟩ := hdvd
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine (projOp_congr_pts zero_lt_one N hN ceGammaLe (g := 0) fun j ↦ ?_).trans (map_zero _)
  rw [sinSqInterval_apply, HolderInterval.zero_apply, Subtype.coe_mk,
    IntervalSubdivision.uniform_pts]
  have harg : Real.pi * ↑(N * q) * (0 + (j : ℝ) * ((1 - 0) / (N : ℝ))) =
      ((q * j.1 : ℕ) : ℝ) * Real.pi := by
    push_cast; field_simp; ring
  rw [harg, Real.sin_nat_mul_pi, zero_pow two_ne_zero]

private lemma nonneg_of_eq_add_projOp_nonlocalOp {N : ℕ} (hN : 0 < N)
    (e : vanishingSubspace (1 / 2) 0 1 zero_le_one) (r : HolderInterval (1 / 2) 0 1)
    (hr : ∀ t, 0 ≤ r t)
    (he : e.1 = r + projOp zero_lt_one N hN ceGammaLe
      (nonlocalOp cePhi cePhi1 cePhi2 cePhi1Mem cePhi2Mem e.1))
    (t : Set.Icc (0 : ℝ) 1) : 0 ≤ e.1 t := by
  obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty e.1.continuous.continuousOn
  refine le_trans ?_ (ht₀ (Set.mem_univ t))
  by_contra! hneg
  let P := IntervalSubdivision.uniform (zero_le_one' ℝ) N hN
  have hnode : ∀ j : Fin (N + 1),
      e.1 t₀ < nonlocalOp cePhi cePhi1 cePhi2 cePhi1Mem cePhi2Mem e.1 ⟨P.pts j, P.pts_mem_Icc j⟩ :=
    fun j ↦ by
      let pj : Set.Icc (0 : ℝ) 1 := ⟨P.pts j, P.pts_mem_Icc j⟩
      rw [nonlocalOp_ce_vanishing_apply e pj]
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · have hpj0 : (pj : ℝ) = 0 := by
          dsimp only [pj, P]
          rw [IntervalSubdivision.uniform_pts, show (j : ℝ) = 0 by exact_mod_cast hj0]; ring
        have harg0 : (⟨(1 / 26 : ℝ) * pj, by rw [← cePhi2_apply]; exact cePhi2Mem pj⟩ :
            Set.Icc (0 : ℝ) 1) = ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ :=
          Subtype.ext (by rw [Subtype.coe_mk, hpj0, mul_zero])
        rw [harg0, (mem_vanishingSubspace_iff.mp e.2).1, mul_zero]; exact hneg
      · have hpj_pos : 0 < (pj : ℝ) := by
          dsimp only [pj, P]; rw [IntervalSubdivision.uniform_pts, zero_add, sub_zero]
          have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hjpos; positivity
        have hem : e.1 t₀ ≤
            e.1 ⟨(1 / 26 : ℝ) * pj, by rw [← cePhi2_apply]; exact cePhi2Mem pj⟩ :=
          ht₀ (Set.mem_univ _)
        have hmul : (1 - (pj : ℝ)) *
            e.1 ⟨(1 / 26 : ℝ) * pj, by rw [← cePhi2_apply]; exact cePhi2Mem pj⟩ ≥
            (1 - (pj : ℝ)) * e.1 t₀ :=
          mul_le_mul_of_nonneg_left hem (sub_nonneg.mpr pj.2.2)
        nlinarith [pj.2.2]
  obtain ⟨i, hti⟩ := P.exists_mem_Icc t₀.2
  have hP := projOp_apply_ge_min_nodes zero_lt_one N hN ceGammaLe
    (nonlocalOp cePhi cePhi1 cePhi2 cePhi1Mem cePhi2Mem e.1) i t₀ hti
  have hmin := (lt_min (hnode i.castSucc) (hnode i.succ)).trans_le hP
  have het₀ := DFunLike.congr_fun he t₀; rw [HolderInterval.add_apply] at het₀; linarith [hr t₀]

private def ceA : ℕ → ℕ
  | 0 => 13
  | m + 1 => 26 * ceA m + 13

private lemma ceA_add_one_lt_pow (m : ℕ) : ceA m + 1 < 26 ^ (m + 1) := by
  have hid : 25 * ceA m + 13 = 13 * 26 ^ (m + 1) := by
    induction m with
    | zero => rfl
    | succ m ih => change 25 * (26 * ceA m + 13) + 13 = 13 * (26 ^ (m + 1) * 26); omega
  have hp : 1 ≤ 26 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num); omega

private lemma half_le_sinSqInterval_of_cell {N m : ℕ} (hN : 0 < N) (z : Set.Icc (0 : ℝ) 1)
    (hz1 : ((ceA m : ℝ) + 1 / 2) / N ≤ z) (hz2 : (z : ℝ) ≤ ((ceA m : ℝ) + 1 / 2 + 1 / 25) / N) :
    (1 / 2 : ℝ) ≤ sinSqInterval N z := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set θ : ℝ := (N : ℝ) * z - ((ceA m : ℝ) + 1 / 2)
  have hθ0 : 0 ≤ θ := by have h := (div_le_iff₀ hNpos).mp hz1; dsimp only [θ]; linarith
  have hθ1 : θ ≤ 1 / 25 := by have h := (le_div_iff₀ hNpos).mp hz2; dsimp only [θ]; linarith
  have harg : Real.pi * N * z = (Real.pi * θ + Real.pi / 2) + (ceA m : ℝ) * Real.pi := by
    dsimp only [θ]; ring
  have hsin_sq : (Real.sin (Real.pi * N * z)) ^ 2 = (Real.cos (Real.pi * θ)) ^ 2 := by
    rw [harg, Real.sin_add, Real.sin_nat_mul_pi (ceA m), Real.cos_nat_mul_pi (ceA m), mul_zero,
      add_zero, Real.sin_add_pi_div_two, mul_pow, ← pow_mul, mul_comm (ceA m) 2, pow_mul]; norm_num
  have hcos : Real.sqrt 2 / 2 ≤ Real.cos (Real.pi * θ) := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
  rw [sinSqInterval_apply, hsin_sq]
  have hsq : (Real.sqrt 2 / 2) ^ 2 ≤ (Real.cos (Real.pi * θ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hcos 2
  have hval : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  linarith

private lemma prod_one_sub_inv26_ge_half (a b : ℕ) :
    (1 / 2 : ℝ) ≤ ∏ i ∈ Finset.Ico a b, (1 - (1 / 26 : ℝ) ^ (i + 1)) := by
  classical
  have hone : ∀ s : Finset ℕ,
      1 - ∑ i ∈ s, (1 / 26 : ℝ) ^ (i + 1) ≤ ∏ i ∈ s, (1 - (1 / 26 : ℝ) ^ (i + 1)) := by
    intro s; refine Finset.induction_on s (by simp) fun k t hkt ih ↦ ?_
    rw [Finset.sum_insert hkt, Finset.prod_insert hkt]
    have hk0 : 0 ≤ (1 / 26 : ℝ) ^ (k + 1) := by positivity
    have hk1 : (1 / 26 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hsum0 : 0 ≤ ∑ i ∈ t, (1 / 26 : ℝ) ^ (i + 1) := Finset.sum_nonneg fun i _ ↦ by positivity
    nlinarith [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hk1)]
  have hsub : ∑ i ∈ Finset.Ico a b, (1 / 26 : ℝ) ^ (i + 1) ≤
      ∑ i ∈ Finset.range b, (1 / 26 : ℝ) ^ (i + 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2) fun _ _ _ ↦ by positivity
  have hgeom : ∑ i ∈ Finset.range b, (1 / 26 : ℝ) ^ (i + 1) ≤ 1 / 25 := by
    rw [show ∑ i ∈ Finset.range b, (1 / 26 : ℝ) ^ (i + 1) =
        (1 / 26 : ℝ) * ∑ i ∈ Finset.range b, (1 / 26 : ℝ) ^ i by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ pow_succ' _ _]
    rw [geom_sum_eq (by norm_num : (1 / 26 : ℝ) ≠ 1),
      show (1 / 26 : ℝ) * (((1 / 26 : ℝ) ^ b - 1) / (1 / 26 - 1)) =
        (1 / 25 : ℝ) * (1 - (1 / 26 : ℝ) ^ b) by ring]
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 26) b]
  linarith [hone (Finset.Ico a b)]

private lemma ceModeErr_diag_eq_add (r : ℕ) :
    (ceModeErr r r).1 = sinSqInterval (ceGrid r) +
      projOp zero_lt_one (ceGrid r) (ceGrid_pos r) ceGammaLe
        (nonlocalOp cePhi cePhi1 cePhi2 cePhi1Mem cePhi2Mem (ceModeErr r r).1) := by
  have heq := collocationErrorOp_eq_add ceGammaLe (ceGrid r) (ceGrid_pos r) cePhi1Mem cePhi2Mem
    cePhiBoundary cePhi1One cePhi2Zero ceContraction (sinSqVan (ceGrid r))
  have hsub : (ceModeErr r r).1 = (sinSqInterval (ceGrid r) -
      projOp zero_lt_one (ceGrid r) (ceGrid_pos r) ceGammaLe (sinSqInterval (ceGrid r))) +
      projOp zero_lt_one (ceGrid r) (ceGrid_pos r) ceGammaLe
        (nonlocalOp cePhi cePhi1 cePhi2 cePhi1Mem cePhi2Mem (ceModeErr r r).1) := heq
  rwa [projOp_sinSqInterval_eq_zero (ceGrid_pos r) dvd_rfl, sub_zero] at hsub

private lemma ceModeErr_diag_cell_lower (r : ℕ) :
    ∀ m d : ℕ, m + d + 2 = ceExp r → ∀ z : Set.Icc (0 : ℝ) 1,
      ((ceA m : ℝ) + 1 / 2) / ceGrid r ≤ z →
      (z : ℝ) ≤ ((ceA m : ℝ) + 1 / 2 + 1 / 25) / ceGrid r →
      (1 / 2 : ℝ) * ((m : ℝ) + 1) *
        (∏ i ∈ Finset.Ico d (m + d), (1 - (1 / 26 : ℝ) ^ (i + 1))) ≤ (ceModeErr r r).1 z := by
  intro m; induction m with
  | zero =>
    intro d _ z hz1 hz2
    simp only [CharP.cast_eq_zero, zero_add, mul_one, Finset.Ico_self, Finset.prod_empty]
    have hdecomp := ceModeErr_diag_eq_add r
    have he_nn : ∀ t, 0 ≤ (ceModeErr r r).1 t := nonneg_of_eq_add_projOp_nonlocalOp (ceGrid_pos r)
      (ceModeErr r r) (sinSqInterval (ceGrid r))
      (fun t ↦ by rw [sinSqInterval_apply]; exact sq_nonneg _) hdecomp
    have hP_nn : 0 ≤ projOp zero_lt_one (ceGrid r) (ceGrid_pos r) ceGammaLe
        (nonlocalOp cePhi cePhi1 cePhi2 cePhi1Mem cePhi2Mem (ceModeErr r r).1) z :=
      projOp_nonneg_of_nodes zero_lt_one (ceGrid r) (ceGrid_pos r) ceGammaLe (fun j ↦ by
        rw [nonlocalOp_ce_vanishing_apply]
        exact mul_nonneg (sub_nonneg.mpr ((IntervalSubdivision.uniform zero_le_one
          (ceGrid r) (ceGrid_pos r)).pts_mem_Icc j).2) (he_nn _)) z
    have hpt := DFunLike.congr_fun hdecomp z; rw [HolderInterval.add_apply] at hpt
    linarith [half_le_sinSqInterval_of_cell (ceGrid_pos r) z hz1 hz2]
  | succ m ih =>
    intro d hmd z hz1 hz2
    let N := ceGrid r; have hN : 0 < N := ceGrid_pos r
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    let P := IntervalSubdivision.uniform (zero_le_one' ℝ) N hN
    have hA_lt_pow : ceA (m + 1) + 1 < 26 ^ (m + 2) := ceA_add_one_lt_pow (m + 1)
    have hpow_le : 26 ^ (m + 2) ≤ N := by
      rw [show N = 26 ^ ceExp r from rfl, ← hmd]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    let idx : Fin N := ⟨ceA (m + 1), by omega⟩
    have hpts0 : P.pts idx.castSucc = (ceA (m + 1) : ℝ) / N := by
      dsimp only [P, idx]; rw [IntervalSubdivision.uniform_pts, Fin.val_castSucc]; ring
    have hpts1 : P.pts idx.succ = ((ceA (m + 1) : ℝ) + 1) / N := by
      dsimp only [P, idx]
      rw [IntervalSubdivision.uniform_pts, Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
    have hzi : (z : ℝ) ∈ Set.Icc (P.pts idx.castSucc) (P.pts idx.succ) := by
      rw [Set.mem_Icc, hpts0, hpts1]
      exact ⟨(div_le_div_of_nonneg_right (by linarith) hNpos.le).trans hz1,
        hz2.trans (div_le_div_of_nonneg_right (by linarith) hNpos.le)⟩
    have hnode : ∀ c : ℝ, (hc0 : 0 ≤ c) → (hc1 : c ≤ 1) →
        (1 / 2 : ℝ) * ((m : ℝ) + 1) *
            (∏ i ∈ Finset.Ico d (m + 1 + d), (1 - (1 / 26 : ℝ) ^ (i + 1))) ≤
          nonlocalOp cePhi cePhi1 cePhi2 cePhi1Mem cePhi2Mem (ceModeErr r r).1
            ⟨((ceA (m + 1) : ℝ) + c) / N, ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) hc0) hNpos.le,
              (div_le_one hNpos).mpr (by
                have hAN : (ceA (m + 1) : ℝ) + 1 ≤ N := by
                  exact_mod_cast (hA_lt_pow.trans_le hpow_le).le
                linarith)⟩⟩ := by
      intro c hc0 hc1
      let p : Set.Icc (0 : ℝ) 1 := ⟨((ceA (m + 1) : ℝ) + c) / N, ⟨
        div_nonneg (add_nonneg (Nat.cast_nonneg _) hc0) hNpos.le,
        (div_le_one hNpos).mpr (by
          have hAN : (ceA (m + 1) : ℝ) + 1 ≤ N := by exact_mod_cast (hA_lt_pow.trans_le hpow_le).le
          linarith)⟩⟩
      change _ ≤ nonlocalOp cePhi cePhi1 cePhi2 cePhi1Mem cePhi2Mem (ceModeErr r r).1 p
      rw [nonlocalOp_ce_vanishing_apply]
      set q : Set.Icc (0 : ℝ) 1 := ⟨(1 / 26 : ℝ) * p, by rw [← cePhi2_apply]; exact cePhi2Mem p⟩
      have hq_val : (q : ℝ) = ((ceA m : ℝ) + 1 / 2 + c / 26) / N := by
        have hm1 : (ceA (m + 1) : ℝ) = 26 * (ceA m : ℝ) + 13 := by
          change ((26 * ceA m + 13 : ℕ) : ℝ) = _; push_cast; ring
        have hq' : (q : ℝ) = (1 / 26 : ℝ) * (((ceA (m + 1) : ℝ) + c) / N) := rfl
        rw [hq', hm1]; ring
      have hih := ih (d + 1) (by omega) q
        (by rw [hq_val]; exact div_le_div_of_nonneg_right (by linarith) hNpos.le)
        (by rw [hq_val]; exact div_le_div_of_nonneg_right (by linarith) hNpos.le)
      have hp_ub : (p : ℝ) ≤ (1 / 26 : ℝ) ^ (d + 1) := by
        have hnum : (ceA (m + 1) : ℝ) + c ≤ (26 : ℝ) ^ (m + 2) := by
          have hlt : (ceA (m + 1) : ℝ) + 1 ≤ (26 : ℝ) ^ (m + 2) := by exact_mod_cast hA_lt_pow.le
          linarith
        have hN_eq : (N : ℝ) = (26 : ℝ) ^ (m + 2) * (26 : ℝ) ^ (d + 1) := by
          have hexp : ceExp r = (m + 2) + (d + 1) := by omega
          change ((26 ^ ceExp r : ℕ) : ℝ) = _; rw [hexp, pow_add]; push_cast; rfl
        have hp' : (p : ℝ) = ((ceA (m + 1) : ℝ) + c) / N := rfl
        rw [hp', hN_eq]
        calc ((ceA (m + 1) : ℝ) + c) / ((26 : ℝ) ^ (m + 2) * (26 : ℝ) ^ (d + 1))
            ≤ (26 : ℝ) ^ (m + 2) / ((26 : ℝ) ^ (m + 2) * (26 : ℝ) ^ (d + 1)) := by gcongr
          _ = (1 / 26 : ℝ) ^ (d + 1) := by
              rw [div_mul_cancel_left₀ (by positivity : (26 : ℝ) ^ (m + 2) ≠ 0), one_div, inv_pow]
      have hprod0 : 0 ≤ (1 / 2 : ℝ) * ((m : ℝ) + 1) *
          ∏ i ∈ Finset.Ico (d + 1) (m + (d + 1)), (1 - (1 / 26 : ℝ) ^ (i + 1)) :=
        mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦
          sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))
      have hmul := mul_le_mul (by linarith : 1 - (1 / 26 : ℝ) ^ (d + 1) ≤ 1 - (p : ℝ)) hih
        hprod0 (sub_nonneg.mpr p.2.2)
      have hico : (1 - (1 / 26 : ℝ) ^ (d + 1)) *
          (∏ i ∈ Finset.Ico (d + 1) (m + (d + 1)), (1 - (1 / 26 : ℝ) ^ (i + 1))) =
          ∏ i ∈ Finset.Ico d (m + 1 + d), (1 - (1 / 26 : ℝ) ^ (i + 1)) := by
        rw [show m + (d + 1) = m + 1 + d by omega,
          Finset.prod_eq_prod_Ico_succ_bot (by omega : d < m + 1 + d)]
      calc (1 / 2 : ℝ) * ((m : ℝ) + 1) *
              (∏ i ∈ Finset.Ico d (m + 1 + d), (1 - (1 / 26 : ℝ) ^ (i + 1)))
          = (1 - (1 / 26 : ℝ) ^ (d + 1)) * ((1 / 2 : ℝ) * ((m : ℝ) + 1) *
              ∏ i ∈ Finset.Ico (d + 1) (m + (d + 1)), (1 - (1 / 26 : ℝ) ^ (i + 1))) := by
            rw [← hico]; ring
        _ ≤ (1 - (p : ℝ)) * (ceModeErr r r).1 q := hmul
    have hn0 : (⟨P.pts idx.castSucc, P.pts_mem_Icc idx.castSucc⟩ : Set.Icc (0 : ℝ) 1) =
        ⟨((ceA (m + 1) : ℝ) + 0) / N, by rw [add_zero, ← hpts0]; exact P.pts_mem_Icc _⟩ :=
      Subtype.ext (by rw [Subtype.coe_mk, Subtype.coe_mk, add_zero, hpts0])
    have hn1 : (⟨P.pts idx.succ, P.pts_mem_Icc idx.succ⟩ : Set.Icc (0 : ℝ) 1) =
        ⟨((ceA (m + 1) : ℝ) + 1) / N, by rw [← hpts1]; exact P.pts_mem_Icc _⟩ :=
      Subtype.ext (by rw [Subtype.coe_mk, Subtype.coe_mk, hpts1])
    have hP_ge := projOp_apply_ge_min_nodes zero_lt_one N hN ceGammaLe
      (nonlocalOp cePhi cePhi1 cePhi2 cePhi1Mem cePhi2Mem (ceModeErr r r).1) idx z hzi
    rw [hn0, hn1] at hP_ge
    have hP_lb := (le_min (hnode 0 le_rfl zero_le_one) (hnode 1 zero_le_one le_rfl)).trans hP_ge
    have hprod_le1 : ∏ i ∈ Finset.Ico d (m + 1 + d), (1 - (1 / 26 : ℝ) ^ (i + 1)) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ ↦ sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))
        fun i _ ↦ sub_le_self 1 (by positivity)
    have hsin_lb := half_le_sinSqInterval_of_cell hN z hz1 hz2
    have hpt := DFunLike.congr_fun (ceModeErr_diag_eq_add r) z
    rw [HolderInterval.add_apply] at hpt; push_cast; nlinarith

private lemma ceModeErr_diag_exists_lower (r : ℕ) :
    ∃ z : Set.Icc (0 : ℝ) 1,
      (3 / 8 : ℝ) * (2 : ℝ) ^ r ≤ (2 : ℝ)⁻¹ ^ (r + 1) * (ceModeErr r r).1 z := by
  have hM4 : 4 ≤ ceExp r := by
    rw [ceExp_def]
    simpa using Nat.pow_le_pow_right (by norm_num : 0 < 4) (Nat.succ_le_succ (Nat.zero_le r))
  let m := ceExp r - 2; have hm_eq : m + 0 + 2 = ceExp r := by omega
  have hA_lt : ceA m + 1 < ceGrid r :=
    (ceA_add_one_lt_pow m).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hNpos : (0 : ℝ) < ceGrid r := Nat.cast_pos.mpr (ceGrid_pos r)
  let z : Set.Icc (0 : ℝ) 1 := ⟨((ceA m : ℝ) + 1 / 2) / ceGrid r, ⟨
    by have : (0 : ℝ) ≤ ceA m := Nat.cast_nonneg _; positivity,
    (div_le_one hNpos).mpr (by
      have : (ceA m : ℝ) + 1 ≤ ceGrid r := by exact_mod_cast hA_lt.le
      linarith)⟩⟩
  have hcell := ceModeErr_diag_cell_lower r m 0 hm_eq z le_rfl
    (div_le_div_of_nonneg_right (by norm_num) hNpos.le)
  have hprod := prod_one_sub_inv26_ge_half 0 (m + 0)
  have hm_lb : 3 * (4 : ℝ) ^ r ≤ (m : ℝ) + 1 := by
    have hcast : (ceExp r : ℝ) = 4 * (4 : ℝ) ^ r := by rw [ceExp_def, pow_succ']; push_cast; rfl
    have hm_nat : (m : ℝ) + 2 = ceExp r := by exact_mod_cast hm_eq
    have h4r : 1 ≤ (4 : ℝ) ^ r := one_le_pow₀ (by norm_num); linarith
  have hz_lb : (3 / 4 : ℝ) * (4 : ℝ) ^ r ≤ (ceModeErr r r).1 z := by
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) r]
  refine ⟨z, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hz_lb (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (r + 1))
  have halg : (2 : ℝ)⁻¹ ^ (r + 1) * ((3 / 4 : ℝ) * (4 : ℝ) ^ r) = (3 / 8 : ℝ) * (2 : ℝ) ^ r := by
    rw [pow_succ', show (4 : ℝ) ^ r = ((2 : ℝ) * 2) ^ r by norm_num, mul_pow]
    have h2 : (2 : ℝ)⁻¹ ^ r * (2 : ℝ) ^ r = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
    calc (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ r * ((3 / 4 : ℝ) * ((2 : ℝ) ^ r * (2 : ℝ) ^ r))
        = (3 / 8 : ℝ) * ((2 : ℝ)⁻¹ ^ r * (2 : ℝ) ^ r) * (2 : ℝ) ^ r := by ring
      _ = (3 / 8 : ℝ) * (2 : ℝ) ^ r := by rw [h2, mul_one]
  linarith

private noncomputable def ceEnv0 : ℝ :=
  1 + 4 * ‖cePhi‖ * (2 - Real.exp (3 / 5))⁻¹ * (Real.log (8 / 3))⁻¹

private noncomputable def ceEnv1 : ℝ :=
  4 * ‖cePhi‖ * (2 - Real.exp (3 / 5))⁻¹ * (2 : ℝ) ^ ((1 / 2 : ℝ≥0) : ℝ)

private noncomputable def ceSolvBd : ℝ :=
  (1 - (1 + (2 : ℝ) ^ (1 - ((1 / 2 : ℝ≥0) : ℝ))) * (2 * ‖cePhi‖ *
    (‖cePhi2‖ ^ ((1 / 2 : ℝ≥0) : ℝ) +
      (‖cePhi1‖ - cePhi1 ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ ((1 / 2 : ℝ≥0) : ℝ))))⁻¹

private lemma ceEnv_pos : 0 < ceEnv0 ∧ 0 < ceEnv1 ∧ 0 < ceSolvBd := by
  have hexp : Real.exp (3 / 5) < 2 := by
    have hpow : (Real.exp (3 / 5)) ^ 5 < (2 : ℝ) ^ 5 := by
      have h1 : (Real.exp (3 / 5)) ^ 5 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
      have h2 : (Real.exp 1) ^ 3 < (3 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ (Real.exp_one_lt_d9.trans (by norm_num)) (Real.exp_pos 1).le (by decide)
      rw [h1]; linarith
    exact lt_of_pow_lt_pow_left₀ 5 (by positivity) hpow
  have hexp_pos : 0 < 2 - Real.exp (3 / 5) := sub_pos.mpr hexp
  have hlog_pos : 0 < Real.log (8 / 3) := Real.log_pos (by norm_num)
  have hφ_pos : 0 < ‖cePhi‖ := by
    rw [cePhi_def, norm_idInterval (1 / 2) ceGammaPos ceGammaLe]; norm_num
  have hprod : (1 + (2 : ℝ) ^ (1 - ((1 / 2 : ℝ≥0) : ℝ))) * (2 * ‖cePhi‖ *
      (‖cePhi2‖ ^ ((1 / 2 : ℝ≥0) : ℝ) +
        (‖cePhi1‖ - cePhi1 ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ ((1 / 2 : ℝ≥0) : ℝ))) < 1 := by
    have hp : (0 : ℝ) < 1 + (2 : ℝ) ^ (1 - ((1 / 2 : ℝ≥0) : ℝ)) := by positivity
    simpa only [mul_inv_cancel₀ hp.ne'] using mul_lt_mul_of_pos_left ceContraction hp
  dsimp only [ceEnv0, ceEnv1, ceSolvBd]
  exact ⟨by positivity, by positivity, inv_pos.mpr (sub_pos.mpr hprod)⟩

private lemma ceModeErr_supNorm_envelope (r s : ℕ) :
    (ceModeErr r s).1.supNorm ≤
      ceEnv0 * (1 + Real.log (ceGrid r : ℝ)) * (sinSqInterval (ceGrid s) -
          projOp zero_lt_one (ceGrid r) (ceGrid_pos r) ceGammaLe
            (sinSqInterval (ceGrid s))).supNorm +
      ceEnv1 * (ceSolvBd * ‖projOp zero_lt_one (ceGrid r) (ceGrid_pos r) ceGammaLe
          (sinSqInterval (ceGrid s)) - sinSqInterval (ceGrid s)‖) *
        (1 / (ceGrid r : ℝ)) ^ (1 / 2 : ℝ) := by
  obtain ⟨_, hE1, _⟩ := ceEnv_pos
  have hlog := supNorm_le_log_of_eq_add_projOp_nonlocalOp ceGammaPos ceGammaLt cePhi1Mem cePhi2Mem
    cePhiBoundary cePhi1One cePhi2Zero ceContraction (ceGrid r) (ceGrid_pos r) (ceModeErr r s)
    (sinSqInterval (ceGrid s) - projOp zero_lt_one (ceGrid r) (ceGrid_pos r) ceGammaLe
      (sinSqInterval (ceGrid s)))
    (collocationErrorOp_eq_add ceGammaLe (ceGrid r) (ceGrid_pos r) cePhi1Mem cePhi2Mem
      cePhiBoundary cePhi1One cePhi2Zero ceContraction (sinSqVan (ceGrid s)))
  let S := collocationSolver ceGammaLe (ceGrid r) (ceGrid_pos r) cePhi1Mem cePhi2Mem cePhiBoundary
    cePhi1One cePhi2Zero ceContraction
  have herr_norm : ‖(ceModeErr r s).1‖ ≤ ceSolvBd *
      ‖projOp zero_lt_one (ceGrid r) (ceGrid_pos r) ceGammaLe (sinSqInterval (ceGrid s)) -
        sinSqInterval (ceGrid s)‖ := by
    have h1 : ‖(ceModeErr r s).1‖ = ‖S (sinSqVan (ceGrid s) - projOpVanishing zero_lt_one
        (ceGrid r) (ceGrid_pos r) ceGammaLe (sinSqVan (ceGrid s)))‖ := rfl
    have h2 : ‖sinSqVan (ceGrid s) - projOpVanishing zero_lt_one (ceGrid r) (ceGrid_pos r)
        ceGammaLe (sinSqVan (ceGrid s))‖ = ‖projOp zero_lt_one (ceGrid r) (ceGrid_pos r)
        ceGammaLe (sinSqInterval (ceGrid s)) - sinSqInterval (ceGrid s)‖ := norm_sub_rev _ _
    have hS : ‖S‖ ≤ ceSolvBd := norm_collocationSolver_le ceGammaLe (ceGrid r) (ceGrid_pos r)
      cePhi1Mem cePhi2Mem cePhiBoundary cePhi1One cePhi2Zero ceContraction
    rw [h1]
    exact (S.le_opNorm _).trans (by rw [h2]; exact mul_le_mul_of_nonneg_right hS (norm_nonneg _))
  rw [show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num] at hlog
  dsimp only [ceEnv0, ceEnv1]; rw [show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num]
  exact hlog.trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left herr_norm hE1.le) (by positivity)) _)

private lemma ceModeErr_offDiag_high {p : ℝ} (hp1 : 1 / 2 ≤ p) {r s : ℕ} (hrs : r < s) :
    (ceGrid r : ℝ) ^ p * (ceGrid s : ℝ) ^ (-p) * (ceModeErr r s).1.supNorm ≤
      ceEnv0 + ceEnv1 * ceSolvBd * Real.sqrt Real.pi := by
  obtain ⟨hE0, hE1, hS0⟩ := ceEnv_pos
  have hdvd : ceGrid r ∣ ceGrid s :=
    pow_dvd_pow 26 (Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_right hrs.le 1))
  have hP0 := projOp_sinSqInterval_eq_zero (ceGrid_pos r) hdvd
  have henv := ceModeErr_supNorm_envelope r s; rw [hP0, sub_zero, zero_sub, norm_neg] at henv
  have hsup1 : (sinSqInterval (ceGrid s)).supNorm ≤ 1 :=
    (sinSqInterval (ceGrid s)).supNorm_le zero_le_one fun t ↦ by
      rw [sinSqInterval_apply, abs_of_nonneg (sq_nonneg _)]; exact Real.sin_sq_le_one _
  have hnorm_s := norm_sinSqInterval_le (ceGrid s)
  have hNr_pos : (0 : ℝ) < ceGrid r := Nat.cast_pos.mpr (ceGrid_pos r)
  have hNs_pos : (0 : ℝ) < ceGrid s := Nat.cast_pos.mpr (ceGrid_pos s)
  have hpow3 : (ceGrid r : ℝ) ^ 3 ≤ ceGrid s := by
    have hexp : 3 * ceExp r ≤ ceExp s := by
      have h4 : 4 * ceExp r ≤ ceExp s := by
        rw [ceExp_def, ceExp_def]; calc 4 * 4 ^ (r + 1) = 4 ^ (r + 2) := (pow_succ' 4 (r + 1)).symm
          _ ≤ 4 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hnat : ceGrid r ^ 3 ≤ ceGrid s := by
      rw [ceGrid_def, ceGrid_def, ← pow_mul, mul_comm]
      exact Nat.pow_le_pow_right (by norm_num) hexp
    exact_mod_cast hnat
  have hratio_le1 : (ceGrid r : ℝ) / ceGrid s ≤ 1 := by
    have h1 : 1 ≤ (ceGrid r : ℝ) := Nat.one_le_cast.mpr (ceGrid_pos r)
    exact (div_le_one hNs_pos).mpr ((by nlinarith [sq_nonneg (ceGrid r : ℝ)] :
      (ceGrid r : ℝ) ≤ (ceGrid r : ℝ) ^ 3).trans hpow3)
  have hratio_sq : (ceGrid r : ℝ) / ceGrid s ≤ ((ceGrid r : ℝ) ^ (2 : ℝ))⁻¹ := by
    rw [Real.rpow_two, div_le_iff₀ hNs_pos, inv_mul_eq_div, le_div_iff₀ (by positivity)]; nlinarith
  have hrp : (ceGrid r : ℝ) ^ p * (ceGrid s : ℝ) ^ (-p) = ((ceGrid r : ℝ) / ceGrid s) ^ p := by
    rw [div_eq_mul_inv, Real.mul_rpow hNr_pos.le (inv_nonneg.mpr hNs_pos.le),
      Real.inv_rpow hNs_pos.le, Real.rpow_neg hNs_pos.le]
  have hterm1 : ((ceGrid r : ℝ) / ceGrid s) ^ p * (1 + Real.log (ceGrid r : ℝ)) ≤ 1 := by
    have hp_half : ((ceGrid r : ℝ) / ceGrid s) ^ p ≤ ((ceGrid r : ℝ) / ceGrid s) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by positivity) hratio_le1 hp1
    have hhalf_inv : ((ceGrid r : ℝ) / ceGrid s) ^ (1 / 2 : ℝ) ≤ (ceGrid r : ℝ)⁻¹ :=
      (Real.rpow_le_rpow (by positivity) hratio_sq (by norm_num)).trans_eq
        (by rw [Real.inv_rpow (by positivity), ← Real.rpow_mul hNr_pos.le]; norm_num)
    calc ((ceGrid r : ℝ) / ceGrid s) ^ p * (1 + Real.log (ceGrid r : ℝ))
        ≤ (ceGrid r : ℝ)⁻¹ * (ceGrid r : ℝ) := mul_le_mul (hp_half.trans hhalf_inv)
            (by linarith [Real.log_le_sub_one_of_pos hNr_pos])
            (add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr (ceGrid_pos r))))
            (by positivity)
      _ = 1 := inv_mul_cancel₀ hNr_pos.ne'
  have hterm2 : ((ceGrid r : ℝ) / ceGrid s) ^ p *
      ((ceGrid s : ℝ) ^ (1 / 2 : ℝ) * (1 / (ceGrid r : ℝ)) ^ (1 / 2 : ℝ)) ≤ 1 := by
    have hinv_half : (ceGrid s : ℝ) ^ (1 / 2 : ℝ) * (1 / (ceGrid r : ℝ)) ^ (1 / 2 : ℝ) =
        (((ceGrid r : ℝ) / ceGrid s) ^ (1 / 2 : ℝ))⁻¹ := by
      have hrp1 : (1 / (ceGrid r : ℝ)) ^ (1 / 2 : ℝ) = ((ceGrid r : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
        rw [one_div, Real.inv_rpow hNr_pos.le]
      rw [hrp1, Real.div_rpow hNr_pos.le hNs_pos.le, inv_div]; ring
    rw [hinv_half, ← Real.rpow_neg (by positivity), ← Real.rpow_add (by positivity)]
    exact Real.rpow_le_one (by positivity) hratio_le1 (by linarith)
  have hlog_nn : 0 ≤ 1 + Real.log (ceGrid r : ℝ) :=
    add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr (ceGrid_pos r)))
  have hbd_s : (ceModeErr r s).1.supNorm ≤
      ceEnv0 * (1 + Real.log (ceGrid r : ℝ)) +
        ceEnv1 * ceSolvBd * Real.sqrt Real.pi *
          ((ceGrid s : ℝ) ^ (1 / 2 : ℝ) * (1 / (ceGrid r : ℝ)) ^ (1 / 2 : ℝ)) := by
    have ha : ceEnv0 * (1 + Real.log (ceGrid r : ℝ)) * (sinSqInterval (ceGrid s)).supNorm ≤
        ceEnv0 * (1 + Real.log (ceGrid r : ℝ)) * 1 := by gcongr
    have hb : ceEnv1 * (ceSolvBd * ‖sinSqInterval (ceGrid s)‖) *
        (1 / (ceGrid r : ℝ)) ^ (1 / 2 : ℝ) ≤
        ceEnv1 * (ceSolvBd * (Real.sqrt Real.pi * (ceGrid s : ℝ) ^ (1 / 2 : ℝ))) *
          (1 / (ceGrid r : ℝ)) ^ (1 / 2 : ℝ) := by gcongr
    linarith
  rw [hrp]
  calc ((ceGrid r : ℝ) / ceGrid s) ^ p * (ceModeErr r s).1.supNorm
      ≤ ((ceGrid r : ℝ) / ceGrid s) ^ p * (ceEnv0 * (1 + Real.log (ceGrid r : ℝ)) +
          ceEnv1 * ceSolvBd * Real.sqrt Real.pi *
            ((ceGrid s : ℝ) ^ (1 / 2 : ℝ) * (1 / (ceGrid r : ℝ)) ^ (1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hbd_s (by positivity)
    _ = ceEnv0 * (((ceGrid r : ℝ) / ceGrid s) ^ p * (1 + Real.log (ceGrid r : ℝ))) +
          (ceEnv1 * ceSolvBd * Real.sqrt Real.pi) * (((ceGrid r : ℝ) / ceGrid s) ^ p *
            ((ceGrid s : ℝ) ^ (1 / 2 : ℝ) * (1 / (ceGrid r : ℝ)) ^ (1 / 2 : ℝ))) := by ring
    _ ≤ ceEnv0 * 1 + (ceEnv1 * ceSolvBd * Real.sqrt Real.pi) * 1 := by gcongr
    _ = ceEnv0 + ceEnv1 * ceSolvBd * Real.sqrt Real.pi := by ring

private lemma ceModeErr_offDiag_low_res (r s : ℕ) :
    (sinSqInterval (ceGrid s) -
      projOp zero_lt_one (ceGrid r) (ceGrid_pos r) ceGammaLe (sinSqInterval (ceGrid s))).supNorm ≤
      (1 / 2 : ℝ) * Real.pi ^ 2 * ((ceGrid s : ℝ) ^ 2 * (1 / (ceGrid r : ℝ)) ^ 2) ∧
    ‖projOp zero_lt_one (ceGrid r) (ceGrid_pos r) ceGammaLe (sinSqInterval (ceGrid s)) -
      sinSqInterval (ceGrid s)‖ ≤
      4 * Real.pi ^ 2 * ((ceGrid s : ℝ) ^ 2 * (1 / (ceGrid r : ℝ)) ^ (3 / 2 : ℝ)) := by
  let Nr := ceGrid r; let Ns := ceGrid s
  have hcongr : (sinSqInterval Ns -
      projOp zero_lt_one Nr (ceGrid_pos r) ceGammaLe (sinSqInterval Ns)).supNorm =
      (projOp zero_lt_one Nr (ceGrid_pos r) le_rfl (sinSqC1Lip Ns).toFun -
        (sinSqC1Lip Ns).toFun).supNorm := by
    rw [HolderInterval.supNorm_def, HolderInterval.supNorm_def]; refine iSup_congr fun t ↦ ?_
    have hp1 := projOp_apply_eq_piecewiseLinear zero_lt_one Nr (ceGrid_pos r) ceGammaLe
      (sinSqInterval Ns) (u := fun x : ℝ ↦ (Real.sin (Real.pi * Ns * x)) ^ 2)
      (fun x hx ↦ (sinSqInterval_apply Ns ⟨x, hx⟩).symm) t
    have hp2' := projOp_apply_eq_piecewiseLinear zero_lt_one Nr (ceGrid_pos r) le_rfl
      (sinSqC1Lip Ns).toFun (u := fun x : ℝ ↦ (Real.sin (Real.pi * Ns * x)) ^ 2)
      (fun x hx ↦ (sinSqC1Lip_toFun_apply Ns ⟨x, hx⟩).symm) t
    have hval : (sinSqC1Lip Ns).toFun t = sinSqInterval Ns t := by
      rw [sinSqInterval_apply, sinSqC1Lip_toFun_apply]
    rw [HolderInterval.sub_apply, HolderInterval.sub_apply, hp1, hp2', hval, abs_sub_comm]
  have hnorm := norm_sinSqC1Lip_le Ns
  have h1 : (sinSqInterval Ns -
      projOp zero_lt_one Nr (ceGrid_pos r) ceGammaLe (sinSqInterval Ns)).supNorm ≤
      (1 / 2 : ℝ) * Real.pi ^ 2 * ((Ns : ℝ) ^ 2 * (1 / (Nr : ℝ)) ^ 2) := by
    rw [hcongr]
    have hbd := supNorm_projOp_sub_le_k1 one_pos le_rfl Nr (ceGrid_pos r) (sinSqC1Lip Ns)
    rw [NNReal.coe_one, show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast,
      show (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 by norm_num] at hbd
    exact (hbd.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))).trans_eq (by ring)
  have h2 : ‖projOp zero_lt_one Nr (ceGrid_pos r) ceGammaLe (sinSqInterval Ns) -
      sinSqInterval Ns‖ ≤ 4 * Real.pi ^ 2 * ((Ns : ℝ) ^ 2 * (1 / (Nr : ℝ)) ^ (3 / 2 : ℝ)) := by
    have hbd := norm_projOp_sub_le_k1 one_pos ceGammaPos ceGammaLe Nr (ceGrid_pos r) (sinSqC1Lip Ns)
    rw [sinSqC1Lip_toHolderInterval, NNReal.coe_one, show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (1 : ℝ) + 1 - 1 / 2 = 3 / 2 by norm_num] at hbd
    have hs2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    exact (hbd.trans (mul_le_mul (mul_le_mul_of_nonneg_right hs2 (by positivity)) hnorm
      (norm_nonneg _) (by positivity))).trans_eq (by ring)
  exact ⟨h1, h2⟩

private lemma ceModeErr_offDiag_low_scale {p : ℝ} (hp2 : p ≤ 3 / 2) {r s : ℕ} (hsr : s < r) :
    (ceGrid r : ℝ) ^ p * (ceGrid s : ℝ) ^ (-p) *
        ((ceGrid s : ℝ) ^ 2 * (1 / (ceGrid r : ℝ)) ^ 2) ≤ (ceGrid r : ℝ) ^ (-3 / 8 : ℝ) ∧
      (1 + Real.log (ceGrid r : ℝ)) * (ceGrid r : ℝ) ^ (-3 / 8 : ℝ) ≤ 4 := by
  let Nr := ceGrid r; let Ns := ceGrid s
  have hNr_pos : (0 : ℝ) < Nr := Nat.cast_pos.mpr (ceGrid_pos r)
  have hNs_pos : (0 : ℝ) < Ns := Nat.cast_pos.mpr (ceGrid_pos s)
  have hpow4 : (Ns : ℝ) ≤ (Nr : ℝ) ^ (1 / 4 : ℝ) := by
    have hexp : 4 * ceExp s ≤ ceExp r := by
      rw [ceExp_def, ceExp_def, ← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hnat : Ns ^ 4 ≤ Nr := by
      dsimp only [Ns, Nr]; rw [ceGrid_def, ceGrid_def, ← pow_mul, mul_comm]
      exact Nat.pow_le_pow_right (by norm_num) hexp
    have hcast : (Ns : ℝ) ^ (4 : ℝ) ≤ Nr := by
      rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; exact_mod_cast hnat
    exact (by rw [← Real.rpow_mul hNs_pos.le]; norm_num :
        (Ns : ℝ) = ((Ns : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ)) ▸
      Real.rpow_le_rpow (by positivity) hcast (by norm_num)
  have hscale : (Nr : ℝ) ^ p * (Ns : ℝ) ^ (-p) * ((Ns : ℝ) ^ 2 * (1 / (Nr : ℝ)) ^ 2) ≤
      (Nr : ℝ) ^ (-3 / 8 : ℝ) := by
    have hs : (Ns : ℝ) ^ (-p) * (Ns : ℝ) ^ 2 = (Ns : ℝ) ^ (2 - p) := by
      rw [show (Ns : ℝ) ^ 2 = (Ns : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add hNs_pos]; ring_nf
    have hr : (Nr : ℝ) ^ p * (1 / (Nr : ℝ)) ^ 2 = (Nr : ℝ) ^ (p - 2) := by
      rw [one_div, inv_pow, show ((Nr : ℝ) ^ 2)⁻¹ = (Nr : ℝ) ^ (-2 : ℝ) by
        rw [← Real.rpow_natCast, ← Real.rpow_neg hNr_pos.le]; norm_num, ← Real.rpow_add hNr_pos,
        sub_eq_add_neg]
    have hrew : (Nr : ℝ) ^ p * (Ns : ℝ) ^ (-p) * ((Ns : ℝ) ^ 2 * (1 / (Nr : ℝ)) ^ 2) =
        (Ns : ℝ) ^ (2 - p) * (Nr : ℝ) ^ (p - 2) := by
      calc (Nr : ℝ) ^ p * (Ns : ℝ) ^ (-p) * ((Ns : ℝ) ^ 2 * (1 / (Nr : ℝ)) ^ 2)
          = ((Ns : ℝ) ^ (-p) * (Ns : ℝ) ^ 2) * ((Nr : ℝ) ^ p * (1 / (Nr : ℝ)) ^ 2) := by ring
        _ = (Ns : ℝ) ^ (2 - p) * (Nr : ℝ) ^ (p - 2) := by rw [hs, hr]
    have hns_pow : (Ns : ℝ) ^ (2 - p) ≤ (Nr : ℝ) ^ ((2 - p) / 4) :=
      (Real.rpow_le_rpow hNs_pos.le hpow4 (by linarith)).trans_eq
        (by rw [← Real.rpow_mul hNr_pos.le]; ring_nf)
    rw [hrew]
    calc (Ns : ℝ) ^ (2 - p) * (Nr : ℝ) ^ (p - 2)
        ≤ (Nr : ℝ) ^ ((2 - p) / 4) * (Nr : ℝ) ^ (p - 2) :=
          mul_le_mul_of_nonneg_right hns_pow (by positivity)
      _ = (Nr : ℝ) ^ (((2 - p) / 4) + (p - 2)) := (Real.rpow_add hNr_pos _ _).symm
      _ ≤ (Nr : ℝ) ^ (-3 / 8 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (ceGrid_pos r)) (by linarith)
  have hlog_kill : (1 + Real.log (Nr : ℝ)) * (Nr : ℝ) ^ (-3 / 8 : ℝ) ≤ 4 := by
    have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNr_pos (3 / 8 : ℝ))
    rw [Real.log_rpow hNr_pos] at hlog
    have h1 : 1 ≤ (Nr : ℝ) ^ (3 / 8 : ℝ) :=
      Real.one_le_rpow (Nat.one_le_cast.mpr (ceGrid_pos r)) (by norm_num)
    calc (1 + Real.log (Nr : ℝ)) * (Nr : ℝ) ^ (-3 / 8 : ℝ)
        ≤ (4 * (Nr : ℝ) ^ (3 / 8 : ℝ)) * (Nr : ℝ) ^ (-3 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 4 := by
          rw [mul_assoc, ← Real.rpow_add hNr_pos, show (3 / 8 : ℝ) + (-3 / 8) = 0 by norm_num,
            Real.rpow_zero, mul_one]
  exact ⟨hscale, hlog_kill⟩

private lemma ceModeErr_offDiag_low {p : ℝ} (hp2 : p ≤ 3 / 2) {r s : ℕ} (hsr : s < r) :
    (ceGrid r : ℝ) ^ p * (ceGrid s : ℝ) ^ (-p) * (ceModeErr r s).1.supNorm ≤
      2 * Real.pi ^ 2 * ceEnv0 + 4 * Real.pi ^ 2 * ceEnv1 * ceSolvBd := by
  obtain ⟨hE0, hE1, hS0⟩ := ceEnv_pos; let Nr := ceGrid r; let Ns := ceGrid s
  have hNr_pos : (0 : ℝ) < Nr := Nat.cast_pos.mpr (ceGrid_pos r)
  obtain ⟨hres_sup, hres_norm⟩ := ceModeErr_offDiag_low_res r s
  obtain ⟨hscale, hlog_kill⟩ := ceModeErr_offDiag_low_scale hp2 hsr
  have hrpow_le1 : (Nr : ℝ) ^ (-3 / 8 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr (ceGrid_pos r)) (by norm_num)
  have h1Nr_mul :
      (1 / (Nr : ℝ)) ^ (3 / 2 : ℝ) * (1 / (Nr : ℝ)) ^ (1 / 2 : ℝ) = (1 / (Nr : ℝ)) ^ 2 := by
    rw [← Real.rpow_add (by positivity), show (3 / 2 : ℝ) + 1 / 2 = (2 : ℕ) by norm_num,
      Real.rpow_natCast]
  have hlog_nn : 0 ≤ 1 + Real.log (Nr : ℝ) :=
    add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr (ceGrid_pos r)))
  have hbd_s : (ceModeErr r s).1.supNorm ≤
      ((1 / 2 : ℝ) * Real.pi ^ 2 * ceEnv0 * (1 + Real.log (Nr : ℝ)) +
        4 * Real.pi ^ 2 * ceEnv1 * ceSolvBd) * ((Ns : ℝ) ^ 2 * (1 / (Nr : ℝ)) ^ 2) := by
    have henv := ceModeErr_supNorm_envelope r s
    have ha : ceEnv0 * (1 + Real.log (Nr : ℝ)) * (sinSqInterval Ns - projOp zero_lt_one Nr
        (ceGrid_pos r) ceGammaLe (sinSqInterval Ns)).supNorm ≤
        ceEnv0 * (1 + Real.log (Nr : ℝ)) *
          ((1 / 2 : ℝ) * Real.pi ^ 2 * ((Ns : ℝ) ^ 2 * (1 / (Nr : ℝ)) ^ 2)) := by gcongr
    have hb : ceEnv1 * (ceSolvBd * ‖projOp zero_lt_one Nr (ceGrid_pos r) ceGammaLe
        (sinSqInterval Ns) - sinSqInterval Ns‖) * (1 / (Nr : ℝ)) ^ (1 / 2 : ℝ) ≤
        ceEnv1 * (ceSolvBd * (4 * Real.pi ^ 2 * ((Ns : ℝ) ^ 2 * (1 / (Nr : ℝ)) ^ (3 / 2 : ℝ)))) *
          (1 / (Nr : ℝ)) ^ (1 / 2 : ℝ) := by gcongr
    have hb' : ceEnv1 * (ceSolvBd * (4 * Real.pi ^ 2 * ((Ns : ℝ) ^ 2 *
        (1 / (Nr : ℝ)) ^ (3 / 2 : ℝ)))) * (1 / (Nr : ℝ)) ^ (1 / 2 : ℝ) =
        4 * Real.pi ^ 2 * ceEnv1 * ceSolvBd * ((Ns : ℝ) ^ 2 * (1 / (Nr : ℝ)) ^ 2) := by
      calc _ = 4 * Real.pi ^ 2 * ceEnv1 * ceSolvBd * ((Ns : ℝ) ^ 2 *
              ((1 / (Nr : ℝ)) ^ (3 / 2 : ℝ) * (1 / (Nr : ℝ)) ^ (1 / 2 : ℝ))) := by ring
        _ = _ := by rw [h1Nr_mul]
    dsimp only [Nr, Ns] at ha hb ⊢; linarith
  have hmul := mul_le_mul_of_nonneg_left hbd_s (by positivity : 0 ≤ (Nr : ℝ) ^ p * (Ns : ℝ) ^ (-p))
  have hstep2 : (Nr : ℝ) ^ p * (Ns : ℝ) ^ (-p) * (((1 / 2 : ℝ) * Real.pi ^ 2 * ceEnv0 *
      (1 + Real.log (Nr : ℝ)) + 4 * Real.pi ^ 2 * ceEnv1 * ceSolvBd) *
      ((Ns : ℝ) ^ 2 * (1 / (Nr : ℝ)) ^ 2)) ≤
      ((1 / 2 : ℝ) * Real.pi ^ 2 * ceEnv0 * (1 + Real.log (Nr : ℝ)) +
        4 * Real.pi ^ 2 * ceEnv1 * ceSolvBd) * (Nr : ℝ) ^ (-3 / 8 : ℝ) := by
    calc _ = ((1 / 2 : ℝ) * Real.pi ^ 2 * ceEnv0 * (1 + Real.log (Nr : ℝ)) +
            4 * Real.pi ^ 2 * ceEnv1 * ceSolvBd) *
            ((Nr : ℝ) ^ p * (Ns : ℝ) ^ (-p) * ((Ns : ℝ) ^ 2 * (1 / (Nr : ℝ)) ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hscale (by positivity)
  have hfin1 := mul_le_mul_of_nonneg_left hlog_kill
    (by positivity : 0 ≤ (1 / 2 : ℝ) * Real.pi ^ 2 * ceEnv0)
  have hfin2 := mul_le_mul_of_nonneg_left hrpow_le1
    (by positivity : 0 ≤ 4 * Real.pi ^ 2 * ceEnv1 * ceSolvBd)
  dsimp only [Nr, Ns] at hmul hstep2 hfin1 hfin2; linarith

private lemma tsum_ceWeight_le_one : ∑' s : ℕ, (2 : ℝ)⁻¹ ^ (s + 1) ≤ 1 := by
  have h : (fun s : ℕ ↦ (2 : ℝ)⁻¹ ^ (s + 1)) = fun s : ℕ ↦ (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ s :=
    funext fun s ↦ pow_succ' _ _
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

private lemma ceSeries_summable {p : ℝ} (hp1 : 1 / 2 ≤ p) :
    Summable (fun s : ℕ ↦ ((2 : ℝ)⁻¹ ^ (s + 1) * (ceGrid s : ℝ) ^ (-p)) • sinSqVan (ceGrid s)) :=
  Summable.of_norm_bounded (summable_ceWeight.mul_right (Real.sqrt Real.pi)) fun s ↦ by
    change ‖((2 : ℝ)⁻¹ ^ (s + 1) * (ceGrid s : ℝ) ^ (-p)) • sinSqInterval (ceGrid s)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_sinSqMode_rpow_le hp1 s) (by positivity)

private lemma not_exists_supNorm_ceSeries_le {p : ℝ} (hp1 : 1 / 2 ≤ p) (hp2 : p ≤ 3 / 2)
    (f : vanishingSubspace (1 / 2) 0 1 zero_le_one)
    (hf : f = ∑' s : ℕ, ((2 : ℝ)⁻¹ ^ (s + 1) * (ceGrid s : ℝ) ^ (-p)) • sinSqVan (ceGrid s)) :
    ¬ ∃ C : ℝ, ∀ (N : ℕ) (hN : 0 < N),
      (collocationErrorOp ceGammaLe N hN cePhi1Mem cePhi2Mem cePhiBoundary
        cePhi1One cePhi2Zero ceContraction f).1.supNorm ≤ C * (1 / (N : ℝ)) ^ p := by
  obtain ⟨hE0, hE1, hS0⟩ := ceEnv_pos
  set Coff : ℝ := max (ceEnv0 + ceEnv1 * ceSolvBd * Real.sqrt Real.pi)
    (2 * Real.pi ^ 2 * ceEnv0 + 4 * Real.pi ^ 2 * ceEnv1 * ceSolvBd)
  have hCoff0 : 0 ≤ Coff := le_max_of_le_left (by positivity)
  have hsum_f := ceSeries_summable hp1
  rintro ⟨C, hC⟩
  let r : ℕ := Nat.ceil ((8 / 3 : ℝ) * (max C 0 + Coff)) + 1
  have hr_gt : (8 / 3 : ℝ) * (max C 0 + Coff) < (2 : ℝ) ^ r :=
    (show (8 / 3 : ℝ) * (max C 0 + Coff) < r by
      dsimp only [r]; push_cast; linarith [Nat.le_ceil ((8 / 3 : ℝ) * (max C 0 + Coff))]).trans
      (by exact_mod_cast r.lt_two_pow_self)
  obtain ⟨z, hz_diag⟩ := ceModeErr_diag_exists_lower r
  let Err_r := collocationErrorOp ceGammaLe (ceGrid r) (ceGrid_pos r) cePhi1Mem cePhi2Mem
    cePhiBoundary cePhi1One cePhi2Zero ceContraction
  let ev_z : vanishingSubspace (1 / 2) 0 1 zero_le_one →L[ℝ] ℝ :=
    (HolderInterval.evalCLM (γ := 1 / 2) z).comp
      (vanishingSubspace (1 / 2) 0 1 zero_le_one).subtypeL
  let a : ℕ → ℝ := fun s ↦ (2 : ℝ)⁻¹ ^ (s + 1) * (ceGrid s : ℝ) ^ (-p) * (ceModeErr r s).1 z
  have hterm_eq : ∀ s : ℕ, (ev_z.comp Err_r)
      (((2 : ℝ)⁻¹ ^ (s + 1) * (ceGrid s : ℝ) ^ (-p)) • sinSqVan (ceGrid s)) = a s := fun s ↦ by
    change (HolderInterval.evalCLM z) (Err_r (((2 : ℝ)⁻¹ ^ (s + 1) * (ceGrid s : ℝ) ^ (-p)) •
      sinSqVan (ceGrid s))).1 = a s
    rw [map_smul, Submodule.coe_smul, HolderInterval.evalCLM_apply, HolderInterval.smul_apply]; rfl
  have hsum_a : Summable a := ((ev_z.comp Err_r).summable hsum_f).congr hterm_eq
  have heval : (Err_r f).1 z = ∑' s : ℕ, a s := by
    have hm := (ev_z.comp Err_r).map_tsum hsum_f; rw [← hf] at hm
    change (HolderInterval.evalCLM z) (Err_r f).1 = _ at hm
    rw [HolderInterval.evalCLM_apply] at hm; rw [hm]; exact tsum_congr hterm_eq
  have hNr_pos : (0 : ℝ) < ceGrid r := Nat.cast_pos.mpr (ceGrid_pos r)
  have hoff_term : ∀ s : ℕ,
      (if s = r then (0 : ℝ) else |a s|) ≤ (ceGrid r : ℝ) ^ (-p) * Coff * (2 : ℝ)⁻¹ ^ (s + 1) :=
    fun s ↦ by
      split_ifs with hsr_eq
      · positivity
      · have hsup_bd :
            (ceGrid r : ℝ) ^ p * (ceGrid s : ℝ) ^ (-p) * (ceModeErr r s).1.supNorm ≤ Coff := by
          rcases lt_or_gt_of_ne hsr_eq with hlt | hgt
          · exact (ceModeErr_offDiag_low hp2 hlt).trans (le_max_right _ _)
          · exact (ceModeErr_offDiag_high hp1 hgt).trans (le_max_left _ _)
        have hdiv :
            (ceGrid s : ℝ) ^ (-p) * |(ceModeErr r s).1 z| ≤ (ceGrid r : ℝ) ^ (-p) * Coff := by
          have hm := mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left ((ceModeErr r s).1.abs_apply_le_supNorm z)
              (by positivity)).trans hsup_bd) (by positivity : 0 ≤ (ceGrid r : ℝ) ^ (-p))
          rwa [show (ceGrid r : ℝ) ^ (-p) * ((ceGrid r : ℝ) ^ p * (ceGrid s : ℝ) ^ (-p) *
              |(ceModeErr r s).1 z|) = (ceGrid s : ℝ) ^ (-p) * |(ceModeErr r s).1 z| by
            rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hNr_pos, neg_add_cancel, Real.rpow_zero,
              one_mul]] at hm
        dsimp only [a]
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        calc (2 : ℝ)⁻¹ ^ (s + 1) * (ceGrid s : ℝ) ^ (-p) * |(ceModeErr r s).1 z|
            ≤ (2 : ℝ)⁻¹ ^ (s + 1) * ((ceGrid r : ℝ) ^ (-p) * Coff) := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ = (ceGrid r : ℝ) ^ (-p) * Coff * (2 : ℝ)⁻¹ ^ (s + 1) := by ring
  have hsum_ite : Summable (fun s : ℕ ↦ if s = r then (0 : ℝ) else a s) :=
    Summable.of_norm_bounded (summable_ceWeight.mul_left ((ceGrid r : ℝ) ^ (-p) * Coff)) fun s ↦ by
      rw [Real.norm_eq_abs]; simpa only [apply_ite abs, abs_zero] using hoff_term s
  have htail_abs : |∑' s : ℕ, if s = r then (0 : ℝ) else a s| ≤ (ceGrid r : ℝ) ^ (-p) * Coff := by
    have h1 : |∑' s : ℕ, if s = r then (0 : ℝ) else a s| ≤
        ∑' s : ℕ, (if s = r then (0 : ℝ) else |a s|) := by
      simpa only [Real.norm_eq_abs, apply_ite abs, abs_zero] using
        norm_tsum_le_tsum_norm hsum_ite.norm
    have h2 := (hsum_ite.norm.congr fun s ↦ by
        rw [Real.norm_eq_abs]; simp only [apply_ite abs, abs_zero]).tsum_le_tsum hoff_term
      (summable_ceWeight.mul_left ((ceGrid r : ℝ) ^ (-p) * Coff))
    rw [tsum_mul_left] at h2
    exact h1.trans (h2.trans (mul_le_of_le_one_right (by positivity) tsum_ceWeight_le_one))
  have hpt_lower : a r - (ceGrid r : ℝ) ^ (-p) * Coff ≤ |(Err_r f).1 z| := by
    rw [heval, hsum_a.tsum_eq_add_tsum_ite r]
    have htri := abs_add_le (a r + ∑' s : ℕ, if s = r then (0 : ℝ) else a s)
      (-(∑' s : ℕ, if s = r then (0 : ℝ) else a s))
    rw [add_neg_cancel_right, abs_neg] at htri
    have har_le := (le_abs_self (a r)).trans htri; linarith
  have hsup_upper : (Err_r f).1.supNorm ≤ max C 0 * (ceGrid r : ℝ) ^ (-p) := by
    have hCr : (Err_r f).1.supNorm ≤ C * (1 / (ceGrid r : ℝ)) ^ p := hC (ceGrid r) (ceGrid_pos r)
    have h1N : (1 / (ceGrid r : ℝ)) ^ p = (ceGrid r : ℝ) ^ (-p) := by
      rw [one_div, Real.inv_rpow hNr_pos.le, Real.rpow_neg hNr_pos.le]
    exact hCr.trans (by
      rw [h1N]; exact mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
  have hcomb := mul_le_mul_of_nonneg_left
    ((hpt_lower.trans ((Err_r f).1.abs_apply_le_supNorm z)).trans hsup_upper)
    (by positivity : 0 ≤ (ceGrid r : ℝ) ^ p)
  have hmul_p_neg : (ceGrid r : ℝ) ^ p * (ceGrid r : ℝ) ^ (-p) = 1 := by
    rw [← Real.rpow_add hNr_pos, add_neg_cancel, Real.rpow_zero]
  have har_mul : (ceGrid r : ℝ) ^ p * a r = (2 : ℝ)⁻¹ ^ (r + 1) * (ceModeErr r r).1 z := by
    calc (ceGrid r : ℝ) ^ p * a r = ((ceGrid r : ℝ) ^ p * (ceGrid r : ℝ) ^ (-p)) *
          ((2 : ℝ)⁻¹ ^ (r + 1) * (ceModeErr r r).1 z) := by dsimp only [a]; ring
      _ = (2 : ℝ)⁻¹ ^ (r + 1) * (ceModeErr r r).1 z := by rw [hmul_p_neg, one_mul]
  rw [mul_sub, har_mul, show (ceGrid r : ℝ) ^ p * ((ceGrid r : ℝ) ^ (-p) * Coff) = Coff by
      rw [← mul_assoc, hmul_p_neg, one_mul],
    show (ceGrid r : ℝ) ^ p * (max C 0 * (ceGrid r : ℝ) ^ (-p)) = max C 0 by
      rw [mul_left_comm, hmul_p_neg, mul_one]] at hcomb
  linarith

/-- Refutation of the log-free `O(N ^ (-1 / 2))` uniform bound in `\label{thm:Convergence}`
(`k = 0`) for the single fixed solution `counterExFunK0 ∈ H_0^{1/2}[0, 1]`. -/
theorem not_exists_supNorm_sub_collocationApprox_le_k0 :
    ¬ ∃ C : ℝ, ∀ (N : ℕ) (hN : 0 < N),
      (counterExFunK0.1 -
        (collocationApprox ceGammaLe N hN cePhi1Mem cePhi2Mem cePhiBoundary
          cePhi1One cePhi2Zero ceContraction counterExRhsK0).1).supNorm ≤
        C * (1 / (N : ℝ)) ^ (1 / 2 : ℝ) := by
  have hf : counterExFunK0 =
      ∑' s : ℕ, ((2 : ℝ)⁻¹ ^ (s + 1) * (ceGrid s : ℝ) ^ (-(1 / 2 : ℝ))) • sinSqVan (ceGrid s) := by
    rw [counterExFunK0_def]
    exact tsum_congr fun s ↦ by rw [modeK0_def, smul_smul, show -(1 / 2 : ℝ) = -1 / 2 by ring]; rfl
  have href := not_exists_supNorm_ceSeries_le le_rfl (by norm_num) counterExFunK0 hf
  rintro ⟨C, hC⟩; refine href ⟨C, fun N hN ↦ ?_⟩
  have herr := congrArg Subtype.val
    (sub_collocationApprox_eq_collocationErrorOp ceGammaLe N hN cePhi1Mem cePhi2Mem cePhiBoundary
      cePhi1One cePhi2Zero ceContraction counterExRhsK0)
  rw [nonhomogeneousSolver_counterExRhsK0, Submodule.coe_sub] at herr; rw [← herr]; exact hC N hN

/-- Counterexample to `\label{thm:Convergence}` (`k = 0`) in operator-norm-scaled form: no constant
`C` satisfies `‖f - f_h‖_∞ ≤ C * (1 / N) ^ (1 / 2) * ‖f‖` for `f = counterExFunK0`. -/
theorem thm_convergence_k0_counterexample :
    ¬ ∃ C : ℝ, ∀ (N : ℕ) (hN : 0 < N),
      (counterExFunK0.1 -
        (collocationApprox ceGammaLe N hN cePhi1Mem cePhi2Mem cePhiBoundary
          cePhi1One cePhi2Zero ceContraction counterExRhsK0).1).supNorm ≤
        C * (1 / (N : ℝ)) ^ (1 / 2 : ℝ) * ‖counterExFunK0.1‖ := by
  rintro ⟨C, hC⟩
  exact not_exists_supNorm_sub_collocationApprox_le_k0
    ⟨C * ‖counterExFunK0.1‖, fun N hN ↦ (hC N hN).trans_eq (by ring)⟩

/-- Refutation of the log-free `O(N ^ (-3 / 2))` uniform bound in `\label{thm:Convergence}`
(`k = 1`) for the single fixed solution `counterExFunK1 ∈ H_0^{1, 1/2}[0, 1]`. -/
theorem not_exists_supNorm_sub_collocationApprox_le_k1 :
    ¬ ∃ C : ℝ, ∀ (N : ℕ) (hN : 0 < N),
      (counterExFunK1.toFun -
        (collocationApprox ceGammaLe N hN cePhi1Mem cePhi2Mem cePhiBoundary
          cePhi1One cePhi2Zero ceContraction counterExRhsK1).1).supNorm ≤
        C * (1 / (N : ℝ)) ^ (1 + 1 / 2 : ℝ) := by
  let f1_van : vanishingSubspace (1 / 2) 0 1 zero_le_one :=
    ⟨counterExFunK1.toFun, counterExFunK1_toFun_mem_vanishingSubspace⟩
  have hf : f1_van =
      ∑' s : ℕ, ((2 : ℝ)⁻¹ ^ (s + 1) * (ceGrid s : ℝ) ^ (-(1 + 1 / 2 : ℝ))) •
        sinSqVan (ceGrid s) := by
    apply Subtype.ext
    have hsum1 := ceSeries_summable (by norm_num : (1 / 2 : ℝ) ≤ 1 + 1 / 2)
    have hm := (vanishingSubspace (1 / 2) 0 1 zero_le_one).subtypeL.map_tsum hsum1
    rw [Submodule.subtypeL_apply] at hm; change counterExFunK1.toFun = _
    rw [hm, counterExFunK1_toFun]
    exact tsum_congr fun s ↦ by
      rw [Submodule.subtypeL_apply, Submodule.coe_smul, modeK1_toFun, smul_smul,
        show -(1 + 1 / 2 : ℝ) = -3 / 2 by ring]; rfl
  have href := not_exists_supNorm_ceSeries_le (by norm_num) (by norm_num) f1_van hf
  rintro ⟨C, hC⟩; refine href ⟨C, fun N hN ↦ ?_⟩
  have hsol : nonhomogeneousSolver cePhi1Mem cePhi2Mem cePhiBoundary cePhi1One cePhi2Zero
      (contraction_lt_one_of_collocation ceContraction) counterExRhsK1 = f1_van :=
    Subtype.ext nonhomogeneousSolver_counterExRhsK1
  have herr := congrArg Subtype.val
    (sub_collocationApprox_eq_collocationErrorOp ceGammaLe N hN cePhi1Mem cePhi2Mem cePhiBoundary
      cePhi1One cePhi2Zero ceContraction counterExRhsK1)
  rw [hsol, Submodule.coe_sub] at herr; rw [← herr]; exact hC N hN

/-- Counterexample to `\label{thm:Convergence}` (`k = 1`) in `C1HolderInterval`-norm-scaled form:
no constant `C` satisfies `‖f - f_h‖_∞ ≤ C * (1 / N) ^ (1 + 1 / 2) * ‖f‖_{1, 1/2}` for
`f = counterExFunK1`. -/
theorem thm_convergence_k1_counterexample :
    ¬ ∃ C : ℝ, ∀ (N : ℕ) (hN : 0 < N),
      (counterExFunK1.toFun -
        (collocationApprox ceGammaLe N hN cePhi1Mem cePhi2Mem cePhiBoundary
          cePhi1One cePhi2Zero ceContraction counterExRhsK1).1).supNorm ≤
        C * (1 / (N : ℝ)) ^ (1 + 1 / 2 : ℝ) * ‖counterExFunK1‖ := by
  rintro ⟨C, hC⟩
  exact not_exists_supNorm_sub_collocationApprox_le_k1
    ⟨C * ‖counterExFunK1‖, fun N hN ↦ (hC N hN).trans_eq (by ring)⟩

end UniformConvergenceCounterexamples

/-! ### 3. Section 5 Printed Parameter Range Counterexample -/

section Section5Counterexample

/-- Counterexample to the parameter range printed in Section 5 (`α ∈ (0, (2^(2-γ)(1+2^(1-γ)))^(-γ))`
instead of exponent `-1 / γ`): for `γ = 1 / 2` and `α = 1 / 4`, `α` lies strictly inside the
printed interval, yet the collocation contraction quantity equals `√2` and violates
`< (1 + 2 ^ (1 - γ))⁻¹`. -/
theorem section5_printed_alpha_counterexample :
    let γ : ℝ≥0 := 1 / 2
    let hγ0 : 0 < γ := by norm_num
    let hγ1 : γ ≤ 1 := by norm_num
    let α : ℝ := 1 / 4
    let φ : HolderInterval γ 0 1 := idInterval γ hγ0 hγ1
    let φ₁ : HolderInterval 1 0 1 := affineInterval (α / 2) (1 - α / 2)
    let φ₂ : HolderInterval 1 0 1 := affineInterval (α / 2) 0
    0 < α ∧
      α < ((2 : ℝ) ^ (2 - (γ : ℝ)) * (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))) ^ (-(γ : ℝ)) ∧
      2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
        (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) = Real.sqrt 2 ∧
      ¬ (2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
        (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) <
        (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))⁻¹) := by
  intro γ hγ0 hγ1 α φ φ₁ φ₂
  have hcoe : (γ : ℝ) = 1 / 2 := by norm_num [γ]
  have hbase_lt : (2 : ℝ) ^ (2 - (γ : ℝ)) * (1 + (2 : ℝ) ^ (1 - (γ : ℝ))) < 16 := by
    rw [hcoe, show (2 : ℝ) - 1 / 2 = 1 + 1 / 2 by norm_num,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    have hsq : (Real.sqrt 2) ^ 2 < (3 / 2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    have hs2_lt : Real.sqrt 2 < 3 / 2 := by nlinarith [Real.sqrt_nonneg 2]
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num); nlinarith
  have hα_lt : α < ((2 : ℝ) ^ (2 - (γ : ℝ)) * (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))) ^ (-(γ : ℝ)) := by
    have h16 : (16 : ℝ) ^ (-(γ : ℝ)) = 1 / 4 := by
      rw [hcoe, show (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
        show (2 : ℝ) * -(1 / 2) = -1 by norm_num, Real.rpow_neg_one]; norm_num
    dsimp only [α]; rw [← h16]
    exact Real.rpow_lt_rpow_of_neg (by positivity) hbase_lt (by rw [hcoe]; norm_num)
  have hlhs : 2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
      (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) = Real.sqrt 2 := by
    dsimp only [φ, φ₁, φ₂, α]
    rw [norm_idInterval γ hγ0 hγ1, norm_affineInterval_left (by norm_num),
      norm_affineInterval_right (by norm_num) (by norm_num), affineInterval_apply,
      Subtype.coe_mk, mul_zero, zero_add, show (1 : ℝ) - (1 - (1 / 4 : ℝ) / 2) = 1 / 8 by ring,
      show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num, hcoe, ← Real.sqrt_eq_rpow,
      show (1 / 8 : ℝ) = (Real.sqrt 2 / 4) ^ 2 by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num,
      Real.sqrt_sq (by positivity)]; ring
  have hnot_lt : ¬ (2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
      (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) <
      (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))⁻¹) := by
    rw [hlhs]
    have hinv_le : (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
    have h1_lt : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith
  exact ⟨by norm_num [α], hα_lt, hlhs, hnot_lt⟩

end Section5Counterexample

end Papers.arxiv_2502_15324
