module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mootta Prangprakhon, Nimit Nimana,
   "Subgradient Splitting Methods for Nonsmooth Fractional Programming with Fixed-Point
   Constraints", arXiv:2509.01151, https://arxiv.org/abs/2509.01151, DOI:
   https://doi.org/10.1007/s10915-026-03367-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01151.SubgradientSplittingRates

import Mathlib.Analysis.PSeries

/-!
# Nonsmooth Fractional Subgradient Splitting: Subsequential Convergence and Projections

Subsequential iterate convergence, projected-composition boundedness, and a 2D nonsmooth
alternating-projection witness for Section 3.1 of *Subgradient Splitting Methods for Nonsmooth
Fractional Programming with Fixed-Point Constraints* (`arXiv:2509.01151`,
`PN_FSSM_submitted.tex`, lines 546–650):

1. **Subsequential convergence to the fractional solution set**:
   `exists_subseq_tendsto_fractionalSolSet_of_isFSSMSeq`, proving that every bounded FSSM trajectory
   on a finite-dimensional real inner product space with $g \ge m_g > 0$ on $\mathrm{im}(T)$,
   $\sum_n \eta_n = \infty$, $\sum_n \eta_n^2 < \infty$, and $\rho$-strongly quasi-nonexpansive
   ($\rho > 0$) demiclosed $T$ with $\mathrm{Fix}(T) \ne \emptyset$ admits a subsequence converging
   to a global solution in `fractionalSolSet` (without requiring $x_0 \in \mathrm{im}(T)$,
   boundedness of $\mathrm{Fix}(T)$, or prior nonemptiness of `fractionalSolSet`).
2. **Projected-composition boundedness and convergence**:
   `isBounded_and_denom_bounds_of_comp_metricProj` and
   `exists_subseq_tendsto_fractionalSolSet_of_comp_metricProj` for operators $T = P_C \circ S$ on a
   nonempty, bounded, closed, convex set $C$ (without requiring $x_0 \in \mathrm{im}(P_C \circ S)$).
3. **2D nonsmooth alternating-projection witness**:
   `exists_nonsmooth_alternatingProj_isFSSMSeq_witness` on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2509.01151»`:

- **Subsequential iterate convergence**: `exists_subseq_tendsto_fractionalSolSet_of_isFSSMSeq`.
- **Projected-composition specialization**: `isBounded_and_denom_bounds_of_comp_metricProj`,
  `exists_subseq_tendsto_fractionalSolSet_of_comp_metricProj`.
- **2D nonsmooth witness**: `exists_nonsmooth_alternatingProj_isFSSMSeq_witness`.

## Source correspondence

Anchored to `PN_FSSM_submitted.tex` (`arXiv:2509.01151`):

- Section 3.1, subsequential convergence (`\label{main-thm-bdd}`, lines 546–645):
  `exists_subseq_tendsto_fractionalSolSet_of_isFSSMSeq`.
- Section 3.1, projected-operator remark (`\label{remark-algor1}`, lines 648–650):
  `isBounded_and_denom_bounds_of_comp_metricProj`,
  `exists_subseq_tendsto_fractionalSolSet_of_comp_metricProj`,
  `exists_nonsmooth_alternatingProj_isFSSMSeq_witness`.

## Formalization notes

1. **Uniform positive denominator lower bound**: As shown in
   `Papers.«arxiv-2509.01151».SubgradientSplittingErrata`, subsequential convergence in general uses
   a uniform positive lower bound $g \ge m_g > 0$ on $\mathrm{im}(T)$ (without requiring
   $x_0 \in \mathrm{im}(T)$, via one-step trajectory shifting `IsFSSMSeq.shift_one`); both iterate
   boundedness ($\mathrm{im}(x) \subseteq \{x_0\} \cup C$) and uniform positive bounds
   $0 < m_g \le g \le M$ on $\mathrm{im}(T)$ hold automatically when $T = P_C \circ S$ for a compact
   convex set $C$ with $g > 0$ pointwise on $C$ (`isBounded_and_denom_bounds_of_comp_metricProj`).
2. **Formalization note on subsequential extraction (`\label{main-thm-bdd}`, lines 606 and 641–643,
   Eq. `\label{eq8}`)**: Eq. `\label{eq8}` holds for the fixed reference point $z \in
   \mathrm{Fix}(T)$ at $\nu(n) + 1$ rather than an arbitrary cluster point $x^*$ at $\nu(n)$.
   Extracting a strictly increasing subsequence directly from $\nu(n) \to \infty$ yields a genuine
   subsequence of $\{x_n\}$ converging to $w_z \in \mathrm{Fix}(T)$ with
   $f(w_z)/g(w_z) \le f(z)/g(z)$, and diagonalizing over a minimizing sequence in $\mathrm{Fix}(T)$
   yields a subsequence converging to `fractionalSolSet T f g` even when $\mathrm{Fix}(T)$ is
   unbounded.
-/

public section

namespace Papers.arxiv_2509_01151

open Filter Optimization Set Topology
open scoped BigOperators InnerProductSpace NNReal

/-! ### 1. Subsequential Convergence to `fractionalSolSet` -/

section SubsequentialHelpers

private lemma tendsto_norm_zero_of_sq {E : Type*} [SeminormedAddCommGroup E] {u : ℕ → E}
    (h : Tendsto (fun k ↦ ‖u k‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ‖u k‖) atTop (𝓝 0) := by
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

private lemma tendsto_one_div_nat_add_one :
    Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma exists_strictMono_comp_of_tendsto_atTop {ν : ℕ → ℕ} (n₀ : ℕ)
    (hν : Tendsto ν atTop atTop) :
    ∃ ψ : ℕ → ℕ, (∀ k, n₀ ≤ ψ k) ∧ StrictMono ψ ∧ StrictMono (ν ∘ ψ) := by
  have hex : ∀ M N : ℕ, ∃ k ≥ N, M < ν k := fun M N ↦ by
    obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp hν (M + 1)
    exact ⟨max N K, le_max_left N K, Nat.lt_of_succ_le (hK _ (le_max_right N K))⟩
  let ψ : ℕ → ℕ := fun k ↦ Nat.rec n₀ (fun _ prev ↦ (hex (ν prev) (prev + 1)).choose) k
  have hψ_step : ∀ k, ψ k + 1 ≤ ψ (k + 1) ∧ ν (ψ k) < ν (ψ (k + 1)) := fun k ↦
    (hex (ν (ψ k)) (ψ k + 1)).choose_spec
  refine ⟨ψ, fun k ↦ ?_, strictMono_nat_of_lt_succ fun k ↦ (hψ_step k).1,
    strictMono_nat_of_lt_succ fun k ↦ (hψ_step k).2⟩
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (Nat.le_of_lt (hψ_step k).1)

private lemma mem_fixedPoints_of_subseq_tendsto_and_aux_res_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H → H} {f g : H → ℝ}
    {η : ℕ → ℝ} {x df dh : ℕ → H}
    (hT_demi : MonotoneOperator.IsDemiclosedAtZero T)
    (haux_diff : Tendsto (fun n ↦ x n - fssmAux f g (η n) (x n) (df n) (dh n)) atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {w : H}
    (hx_lim : Tendsto (x ∘ φ) atTop (𝓝 w))
    (hres : Tendsto (fun j ↦ ‖T (fssmAux f g (η (φ j)) (x (φ j)) (df (φ j)) (dh (φ j))) -
        fssmAux f g (η (φ j)) (x (φ j)) (df (φ j)) (dh (φ j))‖) atTop (𝓝 0)) :
    w ∈ Function.fixedPoints T := by
  let y : ℕ → H := fun j ↦ fssmAux f g (η (φ j)) (x (φ j)) (df (φ j)) (dh (φ j))
  have hy_lim : Tendsto y atTop (𝓝 w) := by
    have h := hx_lim.sub (haux_diff.comp hφ.tendsto_atTop)
    rw [sub_zero] at h
    exact h.congr fun j ↦ sub_sub_cancel (x (φ j)) (y j)
  exact MonotoneOperator.isDemiclosedAtZero_iff.mp hT_demi y w hy_lim
    (tendsto_zero_iff_norm_tendsto_zero.mpr hres)

end SubsequentialHelpers

section SubsequentialConvergence
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma tendsto_eta_and_aux_diff_zero {T : H → H} {f g : H → ℝ} {η : ℕ → ℝ}
    {x df dh : ℕ → H} {mg : ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hg : ConcaveOn ℝ Set.univ g)
    (hmg : 0 < mg) (hg_lb : ∀ w ∈ Set.range T, mg ≤ g w)
    (hseq : IsFSSMSeq T f g η x df dh)
    (hx_bdd : Bornology.IsBounded (Set.range x))
    (hη_sq : Summable (fun n ↦ (η n) ^ 2)) :
    Tendsto η atTop (𝓝 0) ∧
      Tendsto (fun n ↦ x n - fssmAux f g (η n) (x n) (df n) (dh n)) atTop (𝓝 0) := by
  have hη_lim : Tendsto η atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hη_sq.tendsto_atTop_zero
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ Real.sqrt_sq (hseq.eta_pos n).le
  refine ⟨hη_lim, ?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbdd := hseq.bddAbove_range_fssmGradSq hf hg hx_bdd hmg hg_lb
  set B : ℝ := fssmGradSqSup f g x df dh
  refine squeeze_zero (g := fun n ↦ η n * Real.sqrt B) (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
  · rw [norm_self_sub_fssmAux f g (hseq.eta_pos n).le]
    have hsq_le := norm_add_fractionalRatio_smul_sq_le_fssmGradSqSup hbdd n
    have hnorm_le : ‖df n + fractionalRatio f g (x n) • dh n‖ ≤ Real.sqrt B := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hsq_le
    exact mul_le_mul_of_nonneg_left hnorm_le (hseq.eta_pos n).le
  · simpa only [zero_mul] using hη_lim.mul_const (Real.sqrt B)

private lemma continuousAt_fractionalRatio_of_mem_fixedPoints {T : H → H} {f g : H → ℝ} {mg : ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hg : ConcaveOn ℝ Set.univ g)
    (hmg : 0 < mg) (hg_lb : ∀ w ∈ Set.range T, mg ≤ g w)
    {w : H} (hw : w ∈ Function.fixedPoints T) :
    ContinuousAt (fractionalRatio f g) w :=
  continuousAt_fractionalRatio (ConvexOn.continuous_of_univ hf).continuousAt
    (ConcaveOn.continuous_of_univ hg).continuousAt
    (hmg.trans_le (hg_lb w ⟨w, Function.mem_fixedPoints_iff.mp hw⟩)).ne'

private lemma exists_fixedPoint_subseq_le_of_mem_fixedPoints {T : H → H} {f g : H → ℝ}
    {η : ℕ → ℝ} {x df dh : ℕ → H} {ρ mg : ℝ} {z : H}
    (hT_sqne : MonotoneOperator.IsStronglyQuasiNonexpansive ρ T) (hρ : 0 < ρ)
    (hT_demi : MonotoneOperator.IsDemiclosedAtZero T)
    (hf : ConvexOn ℝ Set.univ f) (hf_nonneg : ∀ w ∈ Set.range T, 0 ≤ f w)
    (hg : ConcaveOn ℝ Set.univ g) (hmg : 0 < mg) (hg_lb : ∀ w ∈ Set.range T, mg ≤ g w)
    (hseq : IsFSSMSeq T f g η x df dh) (hx₀ : x 0 ∈ Set.range T)
    (hx_bdd : Bornology.IsBounded (Set.range x))
    (hη_div : ¬ Summable η) (hη_sq : Summable (fun n ↦ (η n) ^ 2))
    (hz : z ∈ Function.fixedPoints T) :
    ∃ w ∈ Function.fixedPoints T, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 w) ∧
        fractionalRatio f g w ≤ fractionalRatio f g z := by
  obtain ⟨hη_zero, haux_diff⟩ :=
    tendsto_eta_and_aux_diff_zero hf hg hmg hg_lb hseq hx_bdd hη_sq
  have hgz_pos : 0 < g z := hmg.trans_le (hg_lb z ⟨z, Function.mem_fixedPoints_iff.mp hz⟩)
  set y : ℕ → H := fun n ↦ fssmAux f g (η n) (x n) (df n) (dh n)
  set B : ℝ := fssmGradSqSup f g x df dh
  set a : ℕ → ℝ := fun n ↦ ‖x n - z‖ ^ 2
  set Mz : ℝ := max (fractionalRatio f g z) 0
  have hstep_res : ∀ n : ℕ,
      ‖T (y n) - y n‖ ^ 2 ≤
        ((a n - a (n + 1)) + 2 * g z * Mz * η n + B * (η n) ^ 2) / ρ := by
    intro n
    have hstep := norm_sub_sq_le_of_isFSSMSeq hT_sqne hz hf hf_nonneg hg hmg hg_lb hseq hx₀
      hx_bdd n
    have hθ_nn : 0 ≤ fractionalRatio f g (x n) :=
      fractionalRatio_nonneg (hf_nonneg _ (hseq.mem_range hx₀ n))
        (hmg.trans_le (hg_lb _ (hseq.mem_range hx₀ n))).le
    have hsub_le : fractionalRatio f g z - fractionalRatio f g (x n) ≤ Mz := by
      have : fractionalRatio f g z ≤ Mz := le_max_left _ _
      linarith
    have hlin : 2 * g z * η n * (fractionalRatio f g z - fractionalRatio f g (x n)) ≤
        2 * g z * Mz * η n := by
      have hpos : 0 ≤ 2 * g z * η n := mul_nonneg (by positivity) (hseq.eta_pos n).le
      nlinarith [mul_le_mul_of_nonneg_left hsub_le hpos]
    rw [le_div_iff₀ hρ]
    dsimp only [a, y, B] at hstep ⊢
    linarith
  rcases antitoneOn_Ici_or_exists_maingeIndex a with ⟨n₀, hant⟩ |
      ⟨n₀, -, -, -, hν_top, hν_bounds⟩
  · have hant_shift : Antitone (fun k : ℕ ↦ a (n₀ + k)) := fun i j hij ↦
      hant (Set.mem_Ici.mpr (Nat.le_add_right n₀ i))
        (Set.mem_Ici.mpr (Nat.le_add_right n₀ j)) (Nat.add_le_add_left hij n₀)
    have ha_shift_lim := tendsto_atTop_ciInf hant_shift ⟨0, by rintro _ ⟨k, rfl⟩; exact sq_nonneg _⟩
    set La : ℝ := ⨅ k : ℕ, a (n₀ + k)
    have ha_lim : Tendsto a atTop (𝓝 La) :=
      (tendsto_add_atTop_iff_nat n₀).mp (ha_shift_lim.congr fun k ↦ congrArg a (Nat.add_comm n₀ k))
    have ha_diff_zero : Tendsto (fun n ↦ a n - a (n + 1)) atTop (𝓝 0) := by
      simpa only [sub_self] using ha_lim.sub ((tendsto_add_atTop_iff_nat 1).mpr ha_lim)
    have hres_sq_zero : Tendsto (fun n ↦ ‖T (y n) - y n‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) hstep_res ?_
      have h1 : Tendsto (fun n ↦ (a n - a (n + 1)) + 2 * g z * Mz * η n + B * (η n) ^ 2)
          atTop (𝓝 0) := by
        simpa using (ha_diff_zero.add (hη_zero.const_mul (2 * g z * Mz))).add
          (hη_sq.tendsto_atTop_zero.const_mul B)
      simpa only [zero_div] using h1.div_const ρ
    have hres_zero := tendsto_norm_zero_of_sq hres_sq_zero
    obtain ⟨hcb, -, hliminf⟩ := liminf_fractionalRatio_le_of_isFSSMSeq hT_sqne hρ.le hz hf
      hf_nonneg hg hmg hg_lb hseq hx_bdd hη_div hη_sq
    have hfreq : ∀ k N : ℕ, ∃ m ≥ N,
        fractionalRatio f g (x m) < fractionalRatio f g z + 1 / ((k : ℝ) + 1) := fun k N ↦
      Filter.frequently_atTop.mp (frequently_lt_of_liminf_lt hcb
        (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])) N
    let ψ : ℕ → ℕ := fun k ↦
      Nat.rec (hfreq 0 0).choose (fun k prev ↦ (hfreq (k + 1) (prev + 1)).choose) k
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
      (hfreq (k + 1) (ψ k + 1)).choose_spec.1
    have hψ_le : ∀ k : ℕ,
        fractionalRatio f g (x (ψ k)) ≤ fractionalRatio f g z + 1 / ((k : ℝ) + 1) := by
      rintro (_ | k)
      · exact (hfreq 0 0).choose_spec.2.le
      · exact (hfreq (k + 1) (ψ k + 1)).choose_spec.2.le
    obtain ⟨w, -, ξ, hξ_mono, hξ_lim⟩ :=
      hx_bdd.isCompact_closure.tendsto_subseq fun k ↦ subset_closure ⟨ψ k, rfl⟩
    let φ : ℕ → ℕ := ψ ∘ ξ
    have hφ_mono : StrictMono φ := hψ_mono.comp hξ_mono
    have hw_fix : w ∈ Function.fixedPoints T :=
      mem_fixedPoints_of_subseq_tendsto_and_aux_res_zero hT_demi haux_diff hφ_mono hξ_lim
        (hres_zero.comp hφ_mono.tendsto_atTop)
    have hθ_lhs : Tendsto (fun j ↦ fractionalRatio f g (x (φ j))) atTop
        (𝓝 (fractionalRatio f g w)) :=
      (continuousAt_fractionalRatio_of_mem_fixedPoints hf hg hmg hg_lb hw_fix).tendsto.comp hξ_lim
    have hθ_rhs : Tendsto (fun j ↦ fractionalRatio f g z + 1 / ((ξ j : ℝ) + 1)) atTop
        (𝓝 (fractionalRatio f g z)) := by
      have h := (tendsto_const_nhds (x := fractionalRatio f g z)).add
        (tendsto_one_div_nat_add_one.comp hξ_mono.tendsto_atTop)
      rwa [add_zero] at h
    exact ⟨w, hw_fix, φ, hφ_mono, hξ_lim,
      le_of_tendsto_of_tendsto hθ_lhs hθ_rhs (Eventually.of_forall fun j ↦ hψ_le (ξ j))⟩
  · set ν : ℕ → ℕ := MonotoneOperator.maingeIndex a n₀
    obtain ⟨ψ, hψ_ge, -, hνψ_mono⟩ := exists_strictMono_comp_of_tendsto_atTop n₀ hν_top
    let τ : ℕ → ℕ := ν ∘ ψ
    have hτ_res_sq : Tendsto (fun k ↦ ‖T (y (τ k)) - y (τ k)‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero
        (g := fun k ↦ (2 * g z * Mz * η (τ k) + B * (η (τ k)) ^ 2) / ρ)
        (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) ?_
      · have hup : a (τ k) ≤ a (τ k + 1) := (hν_bounds (ψ k) (hψ_ge k)).2.1
        exact (hstep_res (τ k)).trans (div_le_div_of_nonneg_right (by linarith) hρ.le)
      · have hη_τ : Tendsto (fun k ↦ η (τ k)) atTop (𝓝 0) := hη_zero.comp hνψ_mono.tendsto_atTop
        have hsq_τ : Tendsto (fun k ↦ (η (τ k)) ^ 2) atTop (𝓝 0) :=
          hη_sq.tendsto_atTop_zero.comp hνψ_mono.tendsto_atTop
        have hsum : Tendsto (fun k ↦ 2 * g z * Mz * η (τ k) + B * (η (τ k)) ^ 2) atTop (𝓝 0) := by
          simpa using (hη_τ.const_mul (2 * g z * Mz)).add (hsq_τ.const_mul B)
        simpa only [zero_div] using hsum.div_const ρ
    have hτ_res := tendsto_norm_zero_of_sq hτ_res_sq
    have hτ_obj : ∀ k : ℕ,
        fractionalRatio f g (x (τ k)) ≤ fractionalRatio f g z + (B / (2 * g z)) * η (τ k) := by
      intro k
      have hup : ‖x (τ k) - z‖ ^ 2 ≤ ‖x (τ k + 1) - z‖ ^ 2 := (hν_bounds (ψ k) (hψ_ge k)).2.1
      have hstep := norm_sub_sq_le_of_isFSSMSeq hT_sqne hz hf hf_nonneg hg hmg hg_lb hseq hx₀
        hx_bdd (τ k)
      have hpen_nn : 0 ≤ ρ * ‖T (fssmAux f g (η (τ k)) (x (τ k)) (df (τ k)) (dh (τ k))) -
          fssmAux f g (η (τ k)) (x (τ k)) (df (τ k)) (dh (τ k))‖ ^ 2 :=
        mul_nonneg hρ.le (sq_nonneg _)
      have hηk_pos : 0 < η (τ k) := hseq.eta_pos (τ k)
      have hmul : (fractionalRatio f g (x (τ k)) - fractionalRatio f g z) *
          (2 * g z * η (τ k)) ≤ B * (η (τ k)) ^ 2 := by dsimp only [B]; linarith
      rw [← le_div_iff₀ (mul_pos (by positivity) hηk_pos)] at hmul
      have hsimp : B * (η (τ k)) ^ 2 / (2 * g z * η (τ k)) = (B / (2 * g z)) * η (τ k) := by
        field_simp [hgz_pos.ne', hηk_pos.ne']
      linarith
    obtain ⟨w, -, ξ, hξ_mono, hξ_lim⟩ :=
      hx_bdd.isCompact_closure.tendsto_subseq fun k ↦ subset_closure ⟨τ k, rfl⟩
    let φ : ℕ → ℕ := τ ∘ ξ
    have hφ_mono : StrictMono φ := hνψ_mono.comp hξ_mono
    have hw_fix : w ∈ Function.fixedPoints T :=
      mem_fixedPoints_of_subseq_tendsto_and_aux_res_zero hT_demi haux_diff hφ_mono hξ_lim
        (hτ_res.comp hξ_mono.tendsto_atTop)
    have hθ_lhs : Tendsto (fun j ↦ fractionalRatio f g (x (φ j))) atTop
        (𝓝 (fractionalRatio f g w)) :=
      (continuousAt_fractionalRatio_of_mem_fixedPoints hf hg hmg hg_lb hw_fix).tendsto.comp hξ_lim
    have hθ_rhs : Tendsto (fun j ↦ fractionalRatio f g z + (B / (2 * g z)) * η (φ j)) atTop
        (𝓝 (fractionalRatio f g z)) := by
      have h := (tendsto_const_nhds (x := fractionalRatio f g z)).add
        ((hη_zero.comp hφ_mono.tendsto_atTop).const_mul (B / (2 * g z)))
      rwa [mul_zero, add_zero] at h
    exact ⟨w, hw_fix, φ, hφ_mono, hξ_lim,
      le_of_tendsto_of_tendsto hθ_lhs hθ_rhs (Eventually.of_forall fun j ↦ hτ_obj (ξ j))⟩

private lemma exists_subseq_tendsto_fractionalSolSet_of_isFSSMSeq_of_mem_range
    {T : H → H} {f g : H → ℝ} {η : ℕ → ℝ} {x df dh : ℕ → H} {ρ mg : ℝ}
    (hfix : (Function.fixedPoints T).Nonempty)
    (hT_sqne : MonotoneOperator.IsStronglyQuasiNonexpansive ρ T) (hρ : 0 < ρ)
    (hT_demi : MonotoneOperator.IsDemiclosedAtZero T)
    (hf : ConvexOn ℝ Set.univ f) (hf_nonneg : ∀ w ∈ Set.range T, 0 ≤ f w)
    (hg : ConcaveOn ℝ Set.univ g) (hmg : 0 < mg) (hg_lb : ∀ w ∈ Set.range T, mg ≤ g w)
    (hseq : IsFSSMSeq T f g η x df dh) (hx₀ : x 0 ∈ Set.range T)
    (hx_bdd : Bornology.IsBounded (Set.range x))
    (hη_div : ¬ Summable η) (hη_sq : Summable (fun n ↦ (η n) ^ 2)) :
    ∃ xStar ∈ fractionalSolSet T f g, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 xStar) := by
  have hbdd_val : BddBelow (fractionalRatio f g '' Function.fixedPoints T) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz_mem : z ∈ Set.range T := ⟨z, Function.mem_fixedPoints_iff.mp hz⟩
    exact fractionalRatio_nonneg (hf_nonneg z hz_mem) (hmg.trans_le (hg_lb z hz_mem)).le
  have hmin_seq : ∀ k : ℕ, ∃ z ∈ Function.fixedPoints T,
      fractionalRatio f g z < fractionalOptVal T f g + 1 / ((k : ℝ) + 1) := by
    intro k
    have hlt_inf : sInf (fractionalRatio f g '' Function.fixedPoints T) <
        fractionalOptVal T f g + 1 / ((k : ℝ) + 1) := by
      rw [← fractionalOptVal_def]
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    obtain ⟨_, ⟨z, hz, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt (hfix.image (fractionalRatio f g)) hlt_inf
    exact ⟨z, hz, hlt⟩
  let zSeq : ℕ → H := fun k ↦ (hmin_seq k).choose
  have hcluster : ∀ k : ℕ, ∃ w ∈ Function.fixedPoints T, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 w) ∧
        fractionalRatio f g w ≤ fractionalRatio f g (zSeq k) := fun k ↦
    exists_fixedPoint_subseq_le_of_mem_fixedPoints hT_sqne hρ hT_demi hf hf_nonneg hg hmg hg_lb
      hseq hx₀ hx_bdd hη_div hη_sq (hmin_seq k).choose_spec.1
  let wSeq : ℕ → H := fun k ↦ (hcluster k).choose
  let φSeq : ℕ → ℕ → ℕ := fun k ↦ (hcluster k).choose_spec.2.choose
  have hwSeq_fix : ∀ k, wSeq k ∈ Function.fixedPoints T := fun k ↦ (hcluster k).choose_spec.1
  have hφSeq_mono : ∀ k, StrictMono (φSeq k) := fun k ↦ (hcluster k).choose_spec.2.choose_spec.1
  have hφSeq_lim : ∀ k, Tendsto (x ∘ φSeq k) atTop (𝓝 (wSeq k)) :=
    fun k ↦ (hcluster k).choose_spec.2.choose_spec.2.1
  have hwSeq_le : ∀ k, fractionalRatio f g (wSeq k) ≤
      fractionalOptVal T f g + 1 / ((k : ℝ) + 1) := fun k ↦
    ((hcluster k).choose_spec.2.choose_spec.2.2).trans (hmin_seq k).choose_spec.2.le
  obtain ⟨xStar, -, ψ, hψ_mono, hxStar_lim⟩ :=
    hx_bdd.isCompact_closure.tendsto_subseq fun k ↦
      isClosed_closure.mem_of_tendsto (hφSeq_lim k)
        (Eventually.of_forall fun i ↦ subset_closure ⟨φSeq k i, rfl⟩)
  have hxStar_fix : xStar ∈ Function.fixedPoints T :=
    hT_demi.isClosed_fixedPoints.mem_of_tendsto hxStar_lim
      (Eventually.of_forall fun j ↦ hwSeq_fix (ψ j))
  have hxStar_opt : fractionalRatio f g xStar ≤ fractionalOptVal T f g := by
    have hlhs :=
      (continuousAt_fractionalRatio_of_mem_fixedPoints hf hg hmg hg_lb hxStar_fix).tendsto.comp
        hxStar_lim
    have hrhs : Tendsto (fun j ↦ fractionalOptVal T f g + 1 / ((ψ j : ℝ) + 1)) atTop
        (𝓝 (fractionalOptVal T f g)) := by
      have h := (tendsto_const_nhds (x := fractionalOptVal T f g)).add
        (tendsto_one_div_nat_add_one.comp hψ_mono.tendsto_atTop)
      rwa [add_zero] at h
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun j ↦ hwSeq_le (ψ j))
  have hxStar_sol : xStar ∈ fractionalSolSet T f g :=
    ⟨hxStar_fix, fun _ hu ↦ hxStar_opt.trans (fractionalOptVal_le_of_mem_fixedPoints hbdd_val hu)⟩
  have hdiag : ∀ j M : ℕ, ∃ m ≥ M, ‖x m - wSeq (ψ j)‖ < 1 / ((j : ℝ) + 1) := by
    intro j M
    have hlim_norm := tendsto_iff_norm_sub_tendsto_zero.mp (hφSeq_lim (ψ j))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hlim_norm.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / ((j : ℝ) + 1))))
    exact ⟨φSeq (ψ j) (max M N), (le_max_left M N).trans ((hφSeq_mono (ψ j)).id_le _),
      hN _ (le_max_right M N)⟩
  let φ : ℕ → ℕ := fun j ↦
    Nat.rec (hdiag 0 0).choose (fun j prev ↦ (hdiag (j + 1) (prev + 1)).choose) j
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦
    (hdiag (j + 1) (φ j + 1)).choose_spec.1
  have hφ_dist : ∀ j : ℕ, ‖x (φ j) - wSeq (ψ j)‖ ≤ 1 / ((j : ℝ) + 1) := by
    rintro (_ | j)
    · exact (hdiag 0 0).choose_spec.2.le
    · exact (hdiag (j + 1) (φ j + 1)).choose_spec.2.le
  have hφ_lim : Tendsto (x ∘ φ) atTop (𝓝 xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun j : ℕ ↦ 1 / ((j : ℝ) + 1) + ‖wSeq (ψ j) - xStar‖)
      (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) ?_
    · dsimp only [Function.comp_apply]
      have htri := norm_add_le (x (φ j) - wSeq (ψ j)) (wSeq (ψ j) - xStar)
      rw [sub_add_sub_cancel] at htri
      linarith [hφ_dist j]
    · rw [← add_zero (0 : ℝ)]
      exact tendsto_one_div_nat_add_one.add (tendsto_iff_norm_sub_tendsto_zero.mp hxStar_lim)
  exact ⟨xStar, hxStar_sol, φ, hφ_mono, hφ_lim⟩

/-- Subsequential convergence theorem for FSSM (without $x_0 \in \mathrm{im}(T)$): on a
finite-dimensional real inner product space, if $\mathrm{Fix}(T) \ne \emptyset$, $T$ is
$\rho$-strongly quasi-nonexpansive ($\rho > 0$) and demiclosed at zero, $f$ is globally convex with
$f \ge 0$ on $\mathrm{im}(T)$, $g$ is globally concave with $g \ge m_g > 0$ on $\mathrm{im}(T)$,
`IsFSSMSeq T f g η x df dh`, `Set.range x` is bounded, $\sum_n \eta_n = \infty$, and
$\sum_n \eta_n^2 < \infty$, then $\{x_n\}$ admits a strictly increasing subsequence converging to a
global solution in `fractionalSolSet T f g`. -/
theorem exists_subseq_tendsto_fractionalSolSet_of_isFSSMSeq
    {T : H → H} {f g : H → ℝ} {η : ℕ → ℝ} {x df dh : ℕ → H} {ρ mg : ℝ}
    (hfix : (Function.fixedPoints T).Nonempty)
    (hT_sqne : MonotoneOperator.IsStronglyQuasiNonexpansive ρ T) (hρ : 0 < ρ)
    (hT_demi : MonotoneOperator.IsDemiclosedAtZero T)
    (hf : ConvexOn ℝ Set.univ f) (hf_nonneg : ∀ w ∈ Set.range T, 0 ≤ f w)
    (hg : ConcaveOn ℝ Set.univ g) (hmg : 0 < mg) (hg_lb : ∀ w ∈ Set.range T, mg ≤ g w)
    (hseq : IsFSSMSeq T f g η x df dh)
    (hx_bdd : Bornology.IsBounded (Set.range x))
    (hη_div : ¬ Summable η) (hη_sq : Summable (fun n ↦ (η n) ^ 2)) :
    ∃ xStar ∈ fractionalSolSet T f g, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 xStar) := by
  obtain ⟨hseq', hx₀'⟩ := hseq.shift_one fun w hw ↦ hmg.trans_le (hg_lb w hw)
  have hx_bdd' : Bornology.IsBounded (Set.range fun n ↦ x (n + 1)) :=
    hx_bdd.subset (by rintro _ ⟨n, rfl⟩; exact ⟨n + 1, rfl⟩)
  have hη_div' : ¬ Summable (fun n ↦ η (n + 1)) :=
    fun h ↦ hη_div ((summable_nat_add_iff 1).mp h)
  have hη_sq' : Summable (fun n ↦ (η (n + 1)) ^ 2) := (summable_nat_add_iff 1).mpr hη_sq
  obtain ⟨xStar, hxStar, φ, hφ_mono, hφ_lim⟩ :=
    exists_subseq_tendsto_fractionalSolSet_of_isFSSMSeq_of_mem_range hfix hT_sqne hρ hT_demi hf
      hf_nonneg hg hmg hg_lb hseq' hx₀' hx_bdd' hη_div' hη_sq'
  exact ⟨xStar, hxStar, fun k ↦ φ k + 1, fun _ _ hij ↦ Nat.add_lt_add_right (hφ_mono hij) 1,
    hφ_lim⟩

end SubsequentialConvergence

/-! ### 2. Projected-Composition Boundedness and 2D Nonsmooth Alternating-Projection Witness -/

section ProjectedComposition
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Automatic iterate boundedness and uniform positive denominator bounds when the fixed-point
operator has the projected-composition form $T = P_C \circ S$ for a nonempty, bounded, closed,
convex subset $C \subseteq H$ and a $\rho_S$-strongly quasi-nonexpansive ($\rho_S > 0$),
$1$-Lipschitz operator $S$ with $C \cap \mathrm{Fix}(S) \ne \emptyset$: $T$ is
$(\rho_S / (\rho_S + 1))$-strongly quasi-nonexpansive and demiclosed at zero with
$\mathrm{Fix}(T) = \mathrm{Fix}(S) \cap C$, every FSSM trajectory has bounded range contained in
$\{x_0\} \cup C$, and any globally concave $g$ satisfying $g > 0$ pointwise on $C$ attains uniform
bounds $0 < m_g \le g \le M$ on $\mathrm{im}(T)$. -/
theorem isBounded_and_denom_bounds_of_comp_metricProj {C : Set H} {S : H → H} {f g : H → ℝ}
    {η : ℕ → ℝ} {x df dh : ℕ → H} {ρS : ℝ}
    (hC_ne : C.Nonempty) (hC_bdd : Bornology.IsBounded C)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hS_sqne : MonotoneOperator.IsStronglyQuasiNonexpansive ρS S) (hρS : 0 < ρS)
    (hS_lip : LipschitzWith 1 S)
    (hinter : (C ∩ Function.fixedPoints S).Nonempty)
    (hg : ConcaveOn ℝ Set.univ g) (hg_pos : ∀ w ∈ C, 0 < g w)
    (hseq : IsFSSMSeq (metricProj C ∘ S) f g η x df dh) :
    MonotoneOperator.IsStronglyQuasiNonexpansive (ρS / (ρS + 1)) (metricProj C ∘ S) ∧
      MonotoneOperator.IsDemiclosedAtZero (metricProj C ∘ S) ∧
      Function.fixedPoints (metricProj C ∘ S) = Function.fixedPoints S ∩ C ∧
      Set.range (metricProj C ∘ S) ⊆ C ∧
      Bornology.IsBounded (Set.range x) ∧
      (∃ mg > 0, ∀ w ∈ Set.range (metricProj C ∘ S), mg ≤ g w) ∧
      (∃ M > 0, ∀ w ∈ Set.range (metricProj C ∘ S), g w ≤ M) := by
  have hfp_P : Function.fixedPoints (metricProj C) = C :=
    MonotoneOperator.fixedPoints_metricProj_eq hC_ne hC_closed hC_conv
  have hfix_inter : (Function.fixedPoints S ∩ Function.fixedPoints (metricProj C)).Nonempty := by
    rw [hfp_P, Set.inter_comm]
    exact hinter
  have hT_sqne :
      MonotoneOperator.IsStronglyQuasiNonexpansive (ρS / (ρS + 1)) (metricProj C ∘ S) := by
    simpa only [mul_one] using
      (MonotoneOperator.isStronglyQuasiNonexpansive_one_metricProj C).comp hS_sqne hρS zero_lt_one
        hfix_inter
  have hT_lip : LipschitzWith 1 (metricProj C ∘ S) := by
    simpa only [one_mul] using (lipschitzWith_one_metricProj C).comp hS_lip
  have hT_fp : Function.fixedPoints (metricProj C ∘ S) = Function.fixedPoints S ∩ C := by
    rw [MonotoneOperator.fixedPoints_comp_of_isStronglyQuasiNonexpansive hS_sqne
      (MonotoneOperator.isStronglyQuasiNonexpansive_one_metricProj C) hρS zero_lt_one hfix_inter,
      hfp_P]
  have hT_range : Set.range (metricProj C ∘ S) ⊆ C := by
    rintro _ ⟨u, rfl⟩
    exact metricProj_mem hC_ne hC_closed hC_conv (S u)
  have hx_sub : Set.range x ⊆ insert (x 0) C := by
    rintro _ ⟨n, rfl⟩
    cases n with
    | zero => exact Set.mem_insert (x 0) C
    | succ k => exact Set.mem_insert_of_mem (x 0) (hT_range (hseq.mem_range_succ k))
  have hC_compact : IsCompact C := Metric.isCompact_of_isClosed_isBounded hC_closed hC_bdd
  have hg_cont : ContinuousOn g C := (ConcaveOn.continuous_of_univ hg).continuousOn
  obtain ⟨wMin, hwMin_C, hwMin⟩ := hC_compact.exists_isMinOn hC_ne hg_cont
  obtain ⟨wMax, hwMax_C, hwMax⟩ := hC_compact.exists_isMaxOn hC_ne hg_cont
  exact ⟨hT_sqne, hT_lip.isDemiclosedAtZero, hT_fp, hT_range,
    (hC_bdd.insert (x 0)).subset hx_sub,
    ⟨g wMin, hg_pos wMin hwMin_C, fun w hw ↦ hwMin (hT_range hw)⟩,
    ⟨g wMax, hg_pos wMax hwMax_C, fun w hw ↦ hwMax (hT_range hw)⟩⟩

/-- Subsequential convergence of FSSM for projected compositions $T = P_C \circ S$ on a nonempty,
bounded, closed, convex set $C \subseteq H$ (without $x_0 \in \mathrm{im}(P_C \circ S)$): neither
boundedness of `Set.range x` nor a separate uniform positive lower bound on $g$ need be assumed once
$g > 0$ pointwise on $C$. -/
theorem exists_subseq_tendsto_fractionalSolSet_of_comp_metricProj {C : Set H} {S : H → H}
    {f g : H → ℝ} {η : ℕ → ℝ} {x df dh : ℕ → H} {ρS : ℝ}
    (hC_ne : C.Nonempty) (hC_bdd : Bornology.IsBounded C)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hS_sqne : MonotoneOperator.IsStronglyQuasiNonexpansive ρS S) (hρS : 0 < ρS)
    (hS_lip : LipschitzWith 1 S)
    (hinter : (C ∩ Function.fixedPoints S).Nonempty)
    (hf : ConvexOn ℝ Set.univ f) (hf_nonneg : ∀ w ∈ C, 0 ≤ f w)
    (hg : ConcaveOn ℝ Set.univ g) (hg_pos : ∀ w ∈ C, 0 < g w)
    (hseq : IsFSSMSeq (metricProj C ∘ S) f g η x df dh)
    (hη_div : ¬ Summable η) (hη_sq : Summable (fun n ↦ (η n) ^ 2)) :
    ∃ xStar ∈ fractionalSolSet (metricProj C ∘ S) f g, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 xStar) := by
  obtain ⟨hT_sqne, hT_demi, hT_fp, hT_range, hx_bdd, ⟨mg, hmg, hg_lb⟩, -⟩ :=
    isBounded_and_denom_bounds_of_comp_metricProj hC_ne hC_bdd hC_closed hC_conv hS_sqne hρS
      hS_lip hinter hg hg_pos hseq
  have hfix_T : (Function.fixedPoints (metricProj C ∘ S)).Nonempty := by
    rw [hT_fp, Set.inter_comm]
    exact hinter
  exact exists_subseq_tendsto_fractionalSolSet_of_isFSSMSeq hfix_T hT_sqne
    (div_pos hρS (by linarith)) hT_demi hf (fun w hw ↦ hf_nonneg w (hT_range hw)) hg hmg hg_lb
    hseq hx_bdd hη_div hη_sq

end ProjectedComposition

section NonsmoothAlternatingProjWitness

private lemma e2_inner_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private lemma e2_norm_sq_eq (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, e2_inner_eq, sq, sq]

private lemma convexOn_e2_l1_shift :
    ConvexOn ℝ Set.univ
      (fun v : EuclideanSpace ℝ (Fin 2) ↦ |v.ofLp 0 - 1 / 2| + |v.ofLp 1|) := by
  refine ⟨convex_univ, fun v₁ _ v₂ _ a b ha hb hab ↦ ?_⟩
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hlin : a * v₁.ofLp 0 + b * v₂.ofLp 0 - 1 / 2 =
      a * (v₁.ofLp 0 - 1 / 2) + b * (v₂.ofLp 0 - 1 / 2) := by
    calc a * v₁.ofLp 0 + b * v₂.ofLp 0 - 1 / 2
        = a * v₁.ofLp 0 + b * v₂.ofLp 0 - (a + b) * (1 / 2) := by rw [hab, one_mul]
      _ = a * (v₁.ofLp 0 - 1 / 2) + b * (v₂.ofLp 0 - 1 / 2) := by ring
  have h0 := abs_add_le (a * (v₁.ofLp 0 - 1 / 2)) (b * (v₂.ofLp 0 - 1 / 2))
  have h1 := abs_add_le (a * v₁.ofLp 1) (b * v₂.ofLp 1)
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h0 h1
  rw [hlin]
  linarith

private lemma concaveOn_e2_four_sub_norm_sq :
    ConcaveOn ℝ Set.univ
      (fun v : EuclideanSpace ℝ (Fin 2) ↦ 4 - (v.ofLp 0) ^ 2 - (v.ofLp 1) ^ 2) := by
  refine ⟨convex_univ, fun v₁ _ v₂ _ a b ha hb hab ↦ ?_⟩
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hb_eq : b = 1 - a := by linarith
  rw [hb_eq] at hb ⊢
  have hdiff :
      4 - (a * v₁.ofLp 0 + (1 - a) * v₂.ofLp 0) ^ 2 -
          (a * v₁.ofLp 1 + (1 - a) * v₂.ofLp 1) ^ 2 -
        (a * (4 - (v₁.ofLp 0) ^ 2 - (v₁.ofLp 1) ^ 2) +
          (1 - a) * (4 - (v₂.ofLp 0) ^ 2 - (v₂.ofLp 1) ^ 2)) =
      a * (1 - a) * ((v₁.ofLp 0 - v₂.ofLp 0) ^ 2 + (v₁.ofLp 1 - v₂.ofLp 1) ^ 2) := by ring
  have hnn : 0 ≤ (v₁.ofLp 0 - v₂.ofLp 0) ^ 2 + (v₁.ofLp 1 - v₂.ofLp 1) ^ 2 := by positivity
  nlinarith [mul_nonneg ha hb]

/-- Genuine 2D nonsmooth FSSM joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: with
distinct nonempty bounded closed convex sets $C_1 \ne C_2$, alternating-projection operator
$T = P_{C_2} \circ P_{C_1}$, nonsmooth $\ell_1$-type numerator
$f(v) = |v_0 - 1/2| + |v_1|$, nonlinear strictly concave denominator
$g(v) = 4 - v_0^2 - v_1^2$, polynomial step sizes $\eta_n = 1 / (n + 2)^{3/4}$, and initial point
$x_0 \in \mathrm{im}(T) \setminus \mathrm{Fix}(T)$, all repaired hypotheses and conclusions of
single-step descent, $\liminf$ objective optimality, $O(1 / K^{1/4})$ rate, and subsequential
convergence to `fractionalSolSet T f g` hold simultaneously. -/
theorem exists_nonsmooth_alternatingProj_isFSSMSeq_witness :
    ∃ (C₁ C₂ : Set (EuclideanSpace ℝ (Fin 2)))
      (f g : EuclideanSpace ℝ (Fin 2) → ℝ) (η : ℕ → ℝ)
      (x df dh : ℕ → EuclideanSpace ℝ (Fin 2)),
      let T := metricProj C₂ ∘ metricProj C₁
      C₁ ≠ C₂ ∧ C₁.Nonempty ∧ C₂.Nonempty ∧
      Bornology.IsBounded C₁ ∧ Bornology.IsBounded C₂ ∧
      IsClosed C₁ ∧ IsClosed C₂ ∧ Convex ℝ C₁ ∧ Convex ℝ C₂ ∧
      (Function.fixedPoints T).Nonempty ∧
      MonotoneOperator.IsStronglyQuasiNonexpansive (1 / 2) T ∧
      MonotoneOperator.IsDemiclosedAtZero T ∧
      (∀ v, f v = |v.ofLp 0 - 1 / 2| + |v.ofLp 1|) ∧
      ConvexOn ℝ Set.univ f ∧ (∀ w ∈ Set.range T, 0 ≤ f w) ∧
      ConcaveOn ℝ Set.univ g ∧ (∀ w ∈ Set.range T, 3 ≤ g w ∧ g w ≤ 4) ∧
      (∀ n : ℕ, η n = 1 / ((n : ℝ) + 2) ^ (3 / 4 : ℝ)) ∧
      ¬ Summable η ∧ Summable (fun n ↦ (η n) ^ 2) ∧
      IsFSSMSeq T f g η x df dh ∧
      x 0 ∈ Set.range T ∧ x 0 ∉ Function.fixedPoints T ∧
      Bornology.IsBounded (Set.range x) ∧
      Asymptotics.IsBigO atTop
        (fun K : ℕ ↦ max 0
          (if hK : 0 < K then
            (Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne')
              (fun n ↦ fractionalRatio f g (x n)) - fractionalRatio f g 0
          else 0))
        (fun K : ℕ ↦ 1 / (K : ℝ) ^ (1 - (3 / 4 : ℝ))) ∧
      ∃ xStar ∈ fractionalSolSet T f g, ∃ φ : ℕ → ℕ,
        StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 xStar) := by
  let C₁ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {v | v.ofLp 0 ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ v.ofLp 1 = v.ofLp 0}
  let C₂ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {v | v.ofLp 0 ∈ Set.Icc (0 : ℝ) 1 ∧ v.ofLp 1 = 0}
  let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := metricProj C₂ ∘ metricProj C₁
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ |v.ofLp 0 - 1 / 2| + |v.ofLp 1|
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ 4 - (v.ofLp 0) ^ 2 - (v.ofLp 1) ^ 2
  let η : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2) ^ (3 / 4 : ℝ)
  have h0_C₁ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ C₁ := ⟨⟨le_rfl, by norm_num⟩, rfl⟩
  have h0_C₂ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ C₂ := ⟨⟨le_rfl, zero_le_one⟩, rfl⟩
  have hC₁_ne : C₁.Nonempty := ⟨0, h0_C₁⟩
  have hC₂_ne : C₂.Nonempty := ⟨0, h0_C₂⟩
  have hproj0 : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
  have hproj1 : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) :=
    (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
  have hC₁_closed : IsClosed C₁ :=
    (isClosed_Icc.preimage hproj0).inter (isClosed_eq hproj1 hproj0)
  have hC₂_closed : IsClosed C₂ :=
    (isClosed_Icc.preimage hproj0).inter (isClosed_eq hproj1 continuous_const)
  have hC₁_conv : Convex ℝ C₁ := by
    rintro x ⟨⟨hx0, hx1⟩, hxeq⟩ y ⟨⟨hy0, hy1⟩, hyeq⟩ a b ha hb _
    simp only [C₁, Set.mem_ofPred, Set.mem_Icc, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    exact ⟨⟨by nlinarith, by nlinarith⟩, by rw [hxeq, hyeq]⟩
  have hC₂_conv : Convex ℝ C₂ := by
    rintro x ⟨⟨hx0, hx1⟩, hxeq⟩ y ⟨⟨hy0, hy1⟩, hyeq⟩ a b ha hb _
    simp only [C₂, Set.mem_ofPred, Set.mem_Icc, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    exact ⟨⟨by nlinarith, by nlinarith⟩, by simp [hxeq, hyeq]⟩
  have hball_of_sq : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ 2 ≤ 1 ^ 2 →
      v ∈ Metric.closedBall 0 1 := fun v hsq ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg v), abs_of_nonneg zero_le_one] at habs
  have hC₁_bdd : Bornology.IsBounded C₁ :=
    (Metric.isBounded_closedBall (x := 0) (r := 1)).subset fun v ⟨⟨hv0, hv1⟩, hveq⟩ ↦
      hball_of_sq v (by rw [e2_norm_sq_eq, hveq]; nlinarith)
  have hC₂_bdd : Bornology.IsBounded C₂ :=
    (Metric.isBounded_closedBall (x := 0) (r := 1)).subset fun v ⟨⟨hv0, hv1⟩, hveq⟩ ↦
      hball_of_sq v (by rw [e2_norm_sq_eq, hveq]; nlinarith)
  have hinter_eq : C₁ ∩ C₂ = {0} := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨_, hv1⟩, ⟨_, hv2⟩⟩ ↦ ?_, fun hv ↦ hv ▸ ⟨h0_C₁, h0_C₂⟩⟩
    ext i; fin_cases i
    · simp [hv1.symm.trans hv2]
    · simp [hv2]
  have hinter : (C₁ ∩ C₂).Nonempty := ⟨0, by rw [hinter_eq]; rfl⟩
  have hT_fp : Function.fixedPoints T = {0} := by
    rw [MonotoneOperator.fixedPoints_comp_metricProj_eq hC₁_ne hC₁_closed hC₁_conv hC₂_ne
      hC₂_closed hC₂_conv hinter, hinter_eq]
  have hT_sqne : MonotoneOperator.IsStronglyQuasiNonexpansive (1 / 2) T :=
    MonotoneOperator.isStronglyQuasiNonexpansive_half_comp_metricProj hC₁_ne hC₁_closed hC₁_conv
      hC₂_ne hC₂_closed hC₂_conv hinter
  have hC₁_ne_C₂ : C₁ ≠ C₂ := by
    intro hbad
    have hmem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ C₂ := by
      simp [C₂, EuclideanSpace.single]
    rw [← hbad] at hmem
    have h := hmem.2
    simp [EuclideanSpace.single] at h
  let u : EuclideanSpace ℝ (Fin 2) :=
    EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ) +
      EuclideanSpace.single (1 : Fin 2) (1 / 2 : ℝ)
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)
  have hu_C₁ : u ∈ C₁ := by
    simp only [C₁, u, Set.mem_ofPred, Set.mem_Icc, WithLp.ofLp_add, Pi.add_apply,
      EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
    norm_num
  have hx₀_C₂ : x₀ ∈ C₂ := by
    simp only [C₂, x₀, Set.mem_ofPred, Set.mem_Icc, EuclideanSpace.single, PiLp.ofLp_single,
      Pi.single_apply]
    norm_num
  have hT_u : T u = x₀ := by
    dsimp only [T, Function.comp_apply]
    rw [metricProj_eq_self hu_C₁]; symm
    rw [eq_metricProj_iff hC₂_ne hC₂_closed hC₂_conv]
    refine ⟨hx₀_C₂, fun y hy ↦ ?_⟩
    rw [e2_inner_eq]
    simp only [u, x₀, WithLp.ofLp_sub, WithLp.ofLp_add, Pi.sub_apply, Pi.add_apply, hy.2,
      EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
    norm_num
  have hx₀_range : x₀ ∈ Set.range T := ⟨u, hT_u⟩
  have hx₀_not_fix : x₀ ∉ Function.fixedPoints T := by
    rw [hT_fp, Set.mem_singleton_iff]
    intro hbad
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hbad
    simp only [x₀, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply,
      ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply] at h0
    norm_num at h0
  have hf_conv : ConvexOn ℝ Set.univ f := convexOn_e2_l1_shift
  have hg_conc : ConcaveOn ℝ Set.univ g := concaveOn_e2_four_sub_norm_sq
  have hg_range : ∀ w ∈ Set.range T, 3 ≤ g w ∧ g w ≤ 4 := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨⟨hw0, hw1⟩, hw_eq⟩ := metricProj_mem hC₂_ne hC₂_closed hC₂_conv (metricProj C₁ v)
    simp only [T, Function.comp_apply, g, hw_eq]
    constructor <;> nlinarith
  have hη_pos : ∀ n : ℕ, 0 < η n := fun _ ↦
    one_div_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)
  have hη_div : ¬ Summable η := by
    intro hsum
    have hshift : Summable (fun n : ℕ ↦ 1 / ((n + 2 : ℕ) : ℝ) ^ (3 / 4 : ℝ)) :=
      hsum.congr fun n ↦ by simp [η]
    have hp := Real.summable_one_div_nat_rpow.mp
      ((summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ (3 / 4 : ℝ)) 2).mp hshift)
    linarith
  have hη_sq : Summable (fun n ↦ (η n) ^ 2) := by
    have hbase : Summable (fun n : ℕ ↦ 1 / ((n + 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) :=
      (summable_nat_add_iff 2).mpr
        (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2))
    refine hbase.congr fun n ↦ ?_
    dsimp only [η]
    rw [div_pow, one_pow, ← Real.rpow_natCast (((n : ℝ) + 2) ^ (3 / 4 : ℝ)) 2,
      ← Real.rpow_mul (by positivity)]
    norm_num
  have hg₀ : 0 < g x₀ := by linarith [(hg_range x₀ hx₀_range).1]
  obtain ⟨x, df, dh, hx0_eq, hseq⟩ := exists_isFSSMSeq T hf_conv hg_conc hη_pos hg₀
  obtain ⟨-, hT_demi, -, -, hx_bdd, -, -⟩ :=
    isBounded_and_denom_bounds_of_comp_metricProj hC₂_ne hC₂_bdd hC₂_closed hC₂_conv
      (MonotoneOperator.isStronglyQuasiNonexpansive_one_metricProj C₁) zero_lt_one
      (lipschitzWith_one_metricProj C₁)
      (by
        rw [MonotoneOperator.fixedPoints_metricProj_eq hC₁_ne hC₁_closed hC₁_conv, Set.inter_comm]
        exact hinter)
      hg_conc (fun w ⟨⟨hw0, hw1⟩, hweq⟩ ↦ by simp only [g, hweq]; nlinarith) hseq
  have h0_fix : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Function.fixedPoints T := by rw [hT_fp]; rfl
  have hbigO := isBigO_inf_fractionalRatio_sub_of_rpow_stepsize hT_sqne (by norm_num) h0_fix
    hf_conv (fun w _ ↦ by dsimp only [f]; positivity) hg_conc (mg := 3) (by norm_num)
    (fun w hw ↦ (hg_range w hw).1) hseq hx_bdd (fun _ ↦ rfl) (by norm_num)
  have hconv_subseq := exists_subseq_tendsto_fractionalSolSet_of_isFSSMSeq ⟨0, h0_fix⟩ hT_sqne
    (by norm_num) hT_demi hf_conv (fun w _ ↦ by dsimp only [f]; positivity) hg_conc (mg := 3)
    (by norm_num) (fun w hw ↦ (hg_range w hw).1) hseq hx_bdd hη_div hη_sq
  exact ⟨C₁, C₂, f, g, η, x, df, dh, hC₁_ne_C₂, hC₁_ne, hC₂_ne, hC₁_bdd, hC₂_bdd, hC₁_closed,
    hC₂_closed, hC₁_conv, hC₂_conv, ⟨0, h0_fix⟩, hT_sqne, hT_demi, fun _ ↦ rfl, hf_conv,
    fun _ _ ↦ by dsimp only [f]; positivity, hg_conc, hg_range, fun _ ↦ rfl, hη_div, hη_sq, hseq,
    hx0_eq ▸ hx₀_range, hx0_eq ▸ hx₀_not_fix, hx_bdd, hbigO, hconv_subseq⟩

end NonsmoothAlternatingProjWitness

end Papers.arxiv_2509_01151
