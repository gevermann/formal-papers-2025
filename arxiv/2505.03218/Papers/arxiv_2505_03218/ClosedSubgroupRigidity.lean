

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karlheinz Gröchenig, Irina Shafkulovska, "A
   Characterization of Metaplectic Time-Frequency Representations", arXiv:2505.03218,
   https://arxiv.org/abs/2505.03218. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.MeasureTheory.Group.SteinhausWeil
import TauCeti.Algebra.Module.ZLattice.DenseSubgroup

/-!
# Closed-Subgroup Quotient Rigidity and Automatic Linearity on Phase Space

Given a finite-dimensional real vector space `E` and a closed additive subgroup `H ≤ E`, suppose a
measurable (or Haar-null-measurable) map `Φ : E → E` satisfies:
1. `Φ (x + y) - Φ x - Φ y ∈ H` for all `x, y : E`, so `π := QuotientAddGroup.mk' H ∘ Φ` is an
   additive group homomorphism `E →+ (E ⧸ H)`; and
2. `QuotientAddGroup.mk' H ∘ Φ` is injective (equivalently, `Φ x - Φ y ∈ H → x = y`).

Then `H = ⊥` and `Φ` is a continuous real-linear automorphism `E ≃L[ℝ] E` (and, on
`EuclideanSpace ℝ α`, is given by an invertible matrix `A : Matrix α α ℝ` via
`Matrix.toEuclideanLin A`). Moreover, for any continuous injective additive homomorphism
`π : E →+ (E ⧸ H)` on a finite-dimensional real normed space `E` with `H` closed, `H = ⊥` holds
purely topologically without any measurability machinery.

## Proof architecture

1. **Weil–Mackey automatic continuity**: `E` is locally compact and second countable, so its open
   quotient `E ⧸ H` is a Lindelöf topological additive group. Any Haar-null-measurable (or Borel
   measurable) map `Φ : E → E` that is additive modulo `H` induces a continuous homomorphism
   `π = QuotientAddGroup.mk' H ∘ Φ : E →+ (E ⧸ H)` by
   `MeasureTheory.continuous_addMonoidHom_of_nullMeasurableSet_preimage_of_sigmaFinite`.
2. **Closed-subgroup linear/discrete splitting**: Let `V = {v : E | ∀ t : ℝ, t • v ∈ H}` be the
   maximal real linear subspace contained in `H`, choose a linear complement `W` (`IsCompl V W`),
   and set `Γ = H.comap W.subtype.toAddMonoidHom`. Because `H` is closed and `Γ` contains no real
   line, `Γ` carries the discrete topology in `W`
   (`AddSubgroup.discreteTopology_of_isClosed_of_forall_smul_mem`), and the linear projection onto
   `W` induces a continuous additive equivalence `(E ⧸ H) ≃+ (W ⧸ Γ)`.
3. **Elementary universal-cover lifting**: Because `Γ` is discrete in `W`, the quotient map
   `q_Γ : W →+ W ⧸ Γ` is injective on a small ball around `0` and open everywhere. Pulling back
   `ψ : E →+ W ⧸ Γ` on a neighborhood of `0 ∈ E` produces a continuous locally additive germ that
   extends uniquely by dyadic/integer rescaling to a global continuous `ℝ`-linear map
   `L : E →L[ℝ] W` satisfying `q_Γ ∘ L = ψ`.
4. **Dimension count and monodromy vanishing**: Injectivity of `ψ = q_Γ ∘ L` forces `L : E →ₗ[ℝ] W`
   to be injective, hence `finrank ℝ E ≤ finrank ℝ W ≤ finrank ℝ E`. Therefore `W = ⊤`, `V = ⊥`,
   and `L` is surjective. For any `γ ∈ Γ`, choosing `x : E` with `L x = γ` yields
   `ψ x = q_Γ γ = 0 = ψ 0`, hence `x = 0` and `γ = L 0 = 0`. Thus `Γ = ⊥` and `H = ⊥`, making `Φ`
   a continuous injective additive endomorphism of `E` and hence a continuous linear equivalence
   `E ≃L[ℝ] E`.

## Main declarations

- `Papers.arxiv_2505_03218.eq_bot_of_continuous_injective_addMonoidHom_quotient`: pure
  topological-algebraic rigidity `H = ⊥` whenever `E` is a finite-dimensional real normed space,
  `H : AddSubgroup E` is closed, and there exists a continuous injective `π : E →+ (E ⧸ H)`.
- `eq_bot_and_exists_continuousLinearEquiv_of_continuous_quotient_injective`:
  if `H` is closed, `QuotientAddGroup.mk' H ∘ Φ` is continuous and injective, and
  `Φ (x + y) - Φ x - Φ y ∈ H`, then `H = ⊥` and `Φ` comes from a unique `A : E ≃L[ℝ] E`.
- `Papers.arxiv_2505_03218.eq_bot_and_exists_continuousLinearEquiv_of_haar_nullMeasurable`,
  `eq_bot_and_exists_continuousLinearEquiv_of_nullMeasurable_quotient_injective`:
  Haar-null-measurable rigidity on any finite-dimensional real normed Borel space equipped with an
  additive Haar measure `μ` (and its `volume` specialization on inner product spaces).
- `eq_bot_and_exists_continuousLinearEquiv_of_measurable_quotient_injective` /
  `Papers.arxiv_2505_03218.eq_bot_and_exists_continuousLinearEquiv_of_measurable`: Borel-measurable
  rigidity on finite-dimensional real inner product spaces.
- `Papers.arxiv_2505_03218.eq_bot_and_exists_isUnit_matrix_of_nullMeasurable`,
  `Papers.arxiv_2505_03218.eq_bot_and_exists_isUnit_matrix_of_measurable`: Euclidean matrix
  specializations producing `A : Matrix α α ℝ` with `IsUnit A` and
  `∀ x, Φ x = Matrix.toEuclideanLin A x`.
- `Papers.arxiv_2505_03218.exists_measurable_witness_euclideanFinTwo`,
  `Papers.arxiv_2505_03218.exists_closed_ne_bot_of_not_injective_quotient`: `[Nontrivial]`
  non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

- `meta_TF_covariance.tex`:
  - `\label{prop:Phi_linear}` (lines 652–697):
    `Papers.arxiv_2505_03218.eq_bot_and_exists_continuousLinearEquiv_of_haar_nullMeasurable`,
    `eq_bot_and_exists_continuousLinearEquiv_of_nullMeasurable_quotient_injective`,
    `eq_bot_and_exists_continuousLinearEquiv_of_measurable_quotient_injective`,
    `Papers.arxiv_2505_03218.eq_bot_and_exists_continuousLinearEquiv_of_measurable`,
    `Papers.arxiv_2505_03218.eq_bot_and_exists_isUnit_matrix_of_nullMeasurable`,
    `Papers.arxiv_2505_03218.eq_bot_and_exists_isUnit_matrix_of_measurable`.
  - Closing remark on injective homomorphisms `G → G / H` (lines 766–770):
    `Papers.arxiv_2505_03218.eq_bot_of_continuous_injective_addMonoidHom_quotient`.
-/

public section

open Filter Function MeasureTheory Metric Module Set Submodule Topology

namespace Papers.arxiv_2505_03218

/-! ### Step 1: Universal-Cover Lifting from Normed Spaces Across Discrete Subgroups -/

section DiscreteQuotientLift

/-- If `Γ : AddSubgroup F` has the discrete subtype topology, there exists `r > 0` such that
`Metric.ball 0 (3 * r) ∩ Γ = {0}`. -/
private lemma exists_ball_three_mul_inter_eq_singleton_zero {F : Type*} [NormedAddCommGroup F]
    (Γ : AddSubgroup F) [DiscreteTopology Γ] :
    ∃ r > (0 : ℝ), ∀ γ ∈ Γ, ‖γ‖ < 3 * r → γ = 0 := by
  have hopen : IsOpen ({(0 : Γ)} : Set Γ) := isOpen_discrete _
  rw [Metric.isOpen_singleton_iff] at hopen
  obtain ⟨δ, hδ, hball⟩ := hopen
  refine ⟨δ / 3, by positivity, fun γ hγ hnorm ↦ ?_⟩
  have hdist : dist (⟨γ, hγ⟩ : Γ) 0 < δ := by
    simpa [Subtype.dist_eq, dist_zero_right] using
      hnorm.trans_eq (by ring : 3 * (δ / 3) = δ)
  exact congrArg Subtype.val (hball ⟨γ, hγ⟩ hdist)

/-- Archimedean scaling helper: for any `ε > 0` and `r : ℝ`, there exists `n > 0` in `ℕ` with
`r < n * ε`. -/
private lemma exists_pos_nat_lt_mul {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    ∃ n : ℕ, 0 < n ∧ r < (n : ℝ) * ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (r / ε)
  refine ⟨k + 1, Nat.succ_pos k, (div_lt_iff₀ hε).mp ?_⟩
  exact hk.trans (by exact_mod_cast Nat.lt_succ_self k)

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Local ball section across a discrete subgroup: for any continuous additive homomorphism
`ψ : E →+ F ⧸ Γ` with `Γ` discrete in `F`, there exist `ε > 0` and a germ `f₀ : E → F` tending
to `0` at `0` that is additive on `Metric.ball 0 ε` and lifts `ψ` on `Metric.ball 0 ε`. -/
private lemma exists_local_ball_lift_of_discrete {Γ : AddSubgroup F} [DiscreteTopology Γ]
    (ψ : E →+ F ⧸ Γ) (hψ : Continuous ψ) :
    ∃ (ε : ℝ) (f₀ : E → F), 0 < ε ∧ Tendsto f₀ (𝓝 0) (𝓝 0) ∧
      (∀ x y : E, ‖x‖ < ε → ‖y‖ < ε → f₀ (x + y) = f₀ x + f₀ y) ∧
      (∀ x : E, ‖x‖ < ε → QuotientAddGroup.mk' Γ (f₀ x) = ψ x) := by
  obtain ⟨r, hr, hΓ_zero⟩ := exists_ball_three_mul_inter_eq_singleton_zero Γ
  let q : F →+ F ⧸ Γ := QuotientAddGroup.mk' Γ
  have hq_open : IsOpenMap q := QuotientAddGroup.isOpenMap_coe
  let B₁ : Set F := Metric.ball 0 r
  let U : Set (F ⧸ Γ) := q '' B₁
  have hU_open : IsOpen U := hq_open B₁ Metric.isOpen_ball
  have h0U : (0 : F ⧸ Γ) ∈ U := ⟨0, Metric.mem_ball_self hr, map_zero q⟩
  -- Pull back `U` along the continuous map `ψ` to obtain a ball `ball 0 (2 * ε)` in `E`.
  have hpre_nhds : ψ ⁻¹' U ∈ 𝓝 (0 : E) :=
    (hU_open.preimage hψ).mem_nhds (by simpa only [mem_preimage, map_zero] using h0U)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hpre_nhds
  let ε : ℝ := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hψ_mem : ∀ x : E, ‖x‖ < 2 * ε → ψ x ∈ U := fun x hx ↦ by
    apply hδ_sub
    simpa [ε, dist_zero_right] using hx.trans_eq (by ring : 2 * (δ / 2) = δ)
  -- Local inverse `g : F ⧸ Γ → F` sending `u ∈ U` to its unique preimage in `B₁ = ball 0 r`.
  classical
  let g : F ⧸ Γ → F := fun u ↦ if hu : u ∈ U then hu.choose else 0
  have hg_mem : ∀ {u : F ⧸ Γ}, u ∈ U → g u ∈ B₁ := fun {u} hu ↦ by
    dsimp only [g]
    rw [dite_eq_left_of_eq_true (eq_true hu)]
    exact hu.choose_spec.1
  have hg_proj : ∀ {u : F ⧸ Γ}, u ∈ U → q (g u) = u := fun {u} hu ↦ by
    dsimp only [g]
    rw [dite_eq_left_of_eq_true (eq_true hu)]
    exact hu.choose_spec.2
  have hg_eq_of_ball : ∀ {w : F}, ‖w‖ < 2 * r → ∀ {u : F ⧸ Γ}, u ∈ U → q w = u → w = g u := by
    intro w hw u hu hqw
    have hgm : ‖g u‖ < r := by simpa [B₁, dist_zero_right] using hg_mem hu
    have hsub_mem : w - g u ∈ Γ := by
      rw [← QuotientAddGroup.eq_iff_sub_mem]
      exact hqw.trans (hg_proj hu).symm
    have hsub_norm : ‖w - g u‖ < 3 * r :=
      (norm_sub_le w (g u)).trans_lt (by linarith)
    exact sub_eq_zero.mp (hΓ_zero (w - g u) hsub_mem hsub_norm)
  -- Local germ `f₀ : E → F` on `ball 0 (2 * ε)`.
  let f₀ : E → F := fun x ↦ g (ψ x)
  have hf₀_proj : ∀ {x : E}, ‖x‖ < 2 * ε → q (f₀ x) = ψ x := fun {x} hx ↦
    hg_proj (hψ_mem x hx)
  have hf₀_norm : ∀ {x : E}, ‖x‖ < 2 * ε → ‖f₀ x‖ < r := fun {x} hx ↦ by
    simpa [B₁, dist_zero_right] using hg_mem (hψ_mem x hx)
  -- Local additivity on `ball 0 ε`: if `‖x‖ < ε` and `‖y‖ < ε`, then `f₀ (x + y) = f₀ x + f₀ y`.
  have hf₀_add : ∀ x y : E, ‖x‖ < ε → ‖y‖ < ε → f₀ (x + y) = f₀ x + f₀ y := by
    intro x y hx hy
    have hxy : ‖x + y‖ < 2 * ε := (norm_add_le x y).trans_lt (by linarith)
    have hsum_norm : ‖f₀ x + f₀ y‖ < 2 * r :=
      (norm_add_le (f₀ x) (f₀ y)).trans_lt
        (by linarith [hf₀_norm (hx.trans (by linarith)), hf₀_norm (hy.trans (by linarith))])
    symm
    refine hg_eq_of_ball hsum_norm (hψ_mem (x + y) hxy) ?_
    rw [map_add, hf₀_proj (hx.trans (by linarith)), hf₀_proj (hy.trans (by linarith)), ← map_add]
  -- Continuity of `f₀` at `0 : E`.
  have hf₀_tendsto : Tendsto f₀ (𝓝 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    let r' : ℝ := min r η
    have hr' : 0 < r' := lt_min hr hη
    have hV_open : IsOpen (q '' Metric.ball 0 r') := hq_open _ Metric.isOpen_ball
    have h0V : (0 : F ⧸ Γ) ∈ q '' Metric.ball 0 r' := ⟨0, Metric.mem_ball_self hr', map_zero q⟩
    have hpreV : ψ ⁻¹' (q '' Metric.ball 0 r') ∈ 𝓝 (0 : E) :=
      (hV_open.preimage hψ).mem_nhds (by simpa using h0V)
    have hballE : Metric.ball (0 : E) (2 * ε) ∈ 𝓝 (0 : E) :=
      Metric.ball_mem_nhds 0 (by positivity)
    filter_upwards [hpreV, hballE] with x hxV hxB
    rcases hxV with ⟨w, hw, hqw⟩
    have hwnorm : ‖w‖ < r' := by simpa [dist_zero_right] using hw
    have hweq : w = f₀ x := hg_eq_of_ball (hwnorm.trans_le ((min_le_left r η).trans (by linarith)))
      (hψ_mem x (by simpa [dist_zero_right] using hxB)) hqw
    simpa [dist_zero_right, ← hweq] using hwnorm.trans_le (min_le_right r η)
  exact ⟨ε, f₀, hε, hf₀_tendsto, hf₀_add, fun x hx ↦ hf₀_proj (hx.trans (by linarith))⟩

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

private lemma norm_inv_natCast_smul_lt {x : E} {n : ℕ} {ε : ℝ} (hn : 0 < n)
    (hx : ‖x‖ < (n : ℝ) * ε) : ‖(n : ℝ)⁻¹ • x‖ < ε := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact (inv_mul_lt_iff₀ hnR).mpr hx

/-- Archimedean homogenization: any map `f₀ : E → F` between real normed spaces that tends to `0`
at `0` and satisfies `f₀ (x + y) = f₀ x + f₀ y` on `Metric.ball 0 ε` (`ε > 0`) extends to a
continuous real-linear map `L : E →L[ℝ] F` agreeing with `f₀` on `Metric.ball 0 ε`. -/
private lemma exists_continuousLinearMap_of_local_additive {ε : ℝ} (hε : 0 < ε) {f₀ : E → F}
    (hf₀_tendsto : Tendsto f₀ (𝓝 0) (𝓝 0))
    (hf₀_add : ∀ x y : E, ‖x‖ < ε → ‖y‖ < ε → f₀ (x + y) = f₀ x + f₀ y) :
    ∃ L : E →L[ℝ] F, ∀ x : E, ‖x‖ < ε → L x = f₀ x := by
  have hf₀_zero : f₀ 0 = 0 := by
    have h0 : f₀ (0 + 0) = f₀ 0 + f₀ 0 := hf₀_add 0 0 (by simpa using hε) (by simpa using hε)
    simpa using h0.symm
  -- Induction for `nsmul` inside `ball 0 ε`.
  have hf₀_nsmul : ∀ (n : ℕ) {z : E}, (n : ℝ) * ‖z‖ < ε → f₀ (n • z) = n • f₀ z := by
    intro n
    induction n with
    | zero => simp [hf₀_zero]
    | succ k ih =>
      intro z hz
      have hkz_mul : (k : ℝ) * ‖z‖ < ε := by
        have hnonneg : 0 ≤ ‖z‖ := norm_nonneg z
        push_cast at hz
        linarith
      have hkz_norm : ‖k • z‖ < ε := by
        rw [← Nat.cast_smul_eq_nsmul ℝ k z, norm_smul, Real.norm_natCast]
        exact hkz_mul
      have hz_norm : ‖z‖ < ε := by
        push_cast at hz
        have hk0 : 0 ≤ (k : ℝ) * ‖z‖ := by positivity
        linarith
      rw [succ_nsmul, hf₀_add (k • z) z hkz_norm hz_norm, ih hkz_mul, succ_nsmul]
  -- Refinement invariance under multiplying the scaling factor `a > 0` by `b > 0`.
  have hscale_mul : ∀ {x : E} {a b : ℕ}, 0 < a → 0 < b → ‖x‖ < (a : ℝ) * ε →
      a • f₀ ((a : ℝ)⁻¹ • x) = (a * b) • f₀ (((a * b : ℕ) : ℝ)⁻¹ • x) := by
    intro x a b ha hb hxa
    have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
    let z : E := ((a * b : ℕ) : ℝ)⁻¹ • x
    have hbz_eq : b • z = (a : ℝ)⁻¹ • x := by
      rw [← Nat.cast_smul_eq_nsmul ℝ b z]
      dsimp [z]
      rw [smul_smul]
      congr 1
      push_cast
      field_simp [hbR.ne']
    have hbz_bound : (b : ℝ) * ‖z‖ < ε := by
      dsimp [z]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hsc : (b : ℝ) * (((a * b : ℕ) : ℝ)⁻¹ * ‖x‖) = (a : ℝ)⁻¹ * ‖x‖ := by
        push_cast
        field_simp [hbR.ne']
      rw [hsc]
      exact (inv_mul_lt_iff₀ (Nat.cast_pos.mpr ha)).mpr hxa
    rw [← hbz_eq, hf₀_nsmul b hbz_bound, ← mul_nsmul']
  -- Rescaling independence across any `n, m > 0` with `‖x‖ < n * ε` and `‖x‖ < m * ε`.
  have hscale_indep : ∀ {x : E} {n m : ℕ}, 0 < n → 0 < m →
      ‖x‖ < (n : ℝ) * ε → ‖x‖ < (m : ℝ) * ε →
      n • f₀ ((n : ℝ)⁻¹ • x) = m • f₀ ((m : ℝ)⁻¹ • x) := by
    intro x n m hn hm hxn hxm
    rw [hscale_mul hn hm hxn, hscale_mul hm hn hxm, mul_comm]
  -- Choose a scaling integer `N x ≥ 1` with `‖x‖ < N x * ε` for each `x : E`.
  let N : E → ℕ := fun x ↦ (exists_pos_nat_lt_mul hε ‖x‖).choose
  have hN_pos : ∀ x : E, 0 < N x := fun x ↦ (exists_pos_nat_lt_mul hε ‖x‖).choose_spec.1
  have hN_bound : ∀ x : E, ‖x‖ < (N x : ℝ) * ε :=
    fun x ↦ (exists_pos_nat_lt_mul hε ‖x‖).choose_spec.2
  let Lfun : E → F := fun x ↦ N x • f₀ ((N x : ℝ)⁻¹ • x)
  have hLfun_eq : ∀ (x : E) {n : ℕ}, 0 < n → ‖x‖ < (n : ℝ) * ε →
      Lfun x = n • f₀ ((n : ℝ)⁻¹ • x) := fun x {n} hn hxn ↦
    hscale_indep (hN_pos x) hn (hN_bound x) hxn
  have hLfun_ball : ∀ x : E, ‖x‖ < ε → Lfun x = f₀ x := fun x hx ↦ by
    simpa using hLfun_eq x Nat.one_pos (by simpa using hx)
  -- Global additivity of `Lfun`.
  have hLfun_add : ∀ x y : E, Lfun (x + y) = Lfun x + Lfun y := by
    intro x y
    obtain ⟨m, hm, hsum_lt⟩ := exists_pos_nat_lt_mul hε (‖x‖ + ‖y‖)
    have hx_lt : ‖x‖ < (m : ℝ) * ε :=
      lt_of_le_of_lt (le_add_of_nonneg_right (norm_nonneg y)) hsum_lt
    have hy_lt : ‖y‖ < (m : ℝ) * ε :=
      lt_of_le_of_lt (le_add_of_nonneg_left (norm_nonneg x)) hsum_lt
    have hxy_lt : ‖x + y‖ < (m : ℝ) * ε := (norm_add_le x y).trans_lt hsum_lt
    rw [hLfun_eq (x + y) hm hxy_lt, hLfun_eq x hm hx_lt, hLfun_eq y hm hy_lt, smul_add,
      hf₀_add _ _ (norm_inv_natCast_smul_lt hm hx_lt) (norm_inv_natCast_smul_lt hm hy_lt), smul_add]
  let Ladd : E →+ F := AddMonoidHom.mk' Lfun hLfun_add
  have hLadd_cont : Continuous Ladd := by
    refine continuous_of_continuousAt_zero Ladd ?_
    rw [ContinuousAt, map_zero]
    refine hf₀_tendsto.congr' ?_
    filter_upwards [Metric.ball_mem_nhds (0 : E) hε] with x hx
    exact (hLfun_ball x (by simpa [dist_zero_right] using hx)).symm
  exact ⟨Ladd.toRealLinearMap hLadd_cont, hLfun_ball⟩

/-- Local lifting lemma: any continuous additive homomorphism `ψ : E →+ (F ⧸ Γ)` into the quotient
by a discrete additive subgroup `Γ ≤ F` lifts globally to a continuous real-linear map
`L : E →L[ℝ] F` satisfying `(QuotientAddGroup.mk' Γ).comp L.toAddMonoidHom = ψ`. -/
private theorem exists_continuousLinearMap_lift_of_discrete {Γ : AddSubgroup F}
    [DiscreteTopology Γ] (ψ : E →+ F ⧸ Γ) (hψ : Continuous ψ) :
    ∃ L : E →L[ℝ] F, ∀ x : E, QuotientAddGroup.mk' Γ (L x) = ψ x := by
  obtain ⟨ε, f₀, hε, hf₀_tendsto, hf₀_add, hf₀_proj⟩ := exists_local_ball_lift_of_discrete ψ hψ
  obtain ⟨L, hL⟩ := exists_continuousLinearMap_of_local_additive hε hf₀_tendsto hf₀_add
  refine ⟨L, fun x ↦ ?_⟩
  obtain ⟨m, hm, hxm⟩ := exists_pos_nat_lt_mul hε ‖x‖
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let z : E := (m : ℝ)⁻¹ • x
  have hz : ‖z‖ < ε := norm_inv_natCast_smul_lt hm hxm
  have hmz : m • z = x := by
    dsimp [z]
    rw [← Nat.cast_smul_eq_nsmul ℝ m, smul_smul, mul_inv_cancel₀ hmR.ne', one_smul]
  calc QuotientAddGroup.mk' Γ (L x)
      = QuotientAddGroup.mk' Γ (L (m • z)) := by rw [hmz]
    _ = m • QuotientAddGroup.mk' Γ (L z) := by rw [map_nsmul, map_nsmul]
    _ = m • QuotientAddGroup.mk' Γ (f₀ z) := by rw [hL z hz]
    _ = m • ψ z := by rw [hf₀_proj z hz]
    _ = ψ (m • z) := (map_nsmul ψ m z).symm
    _ = ψ x := by rw [hmz]

end DiscreteQuotientLift

/-! ### Step 2: Closed-Subgroup Rigidity on Finite-Dimensional Real Normed Spaces -/

section NormedRigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Topological closed-subgroup quotient rigidity**: if `H` is a closed additive subgroup of a
finite-dimensional real normed space `E` and there exists a continuous injective additive group
homomorphism `π : E →+ E ⧸ H`, then `H = ⊥`. -/
theorem eq_bot_of_continuous_injective_addMonoidHom_quotient {H : AddSubgroup E}
    (hH : IsClosed (H : Set E)) {π : E →+ E ⧸ H} (hπ_cont : Continuous π)
    (hπ_inj : Injective π) : H = ⊥ := by
  -- Maximal real linear subspace `V ≤ E` contained in `H`, and a complementary subspace `W`.
  let V : Submodule ℝ E :=
    { carrier := {v : E | ∀ t : ℝ, t • v ∈ H}
      add_mem' := fun hv hw t ↦ by simpa [smul_add] using H.add_mem (hv t) (hw t)
      zero_mem' := fun t ↦ by simp
      smul_mem' := fun c v hv t ↦ by simpa [smul_smul] using hv (t * c) }
  have hVH : ∀ v ∈ V, v ∈ H := fun v hv ↦ by simpa using hv 1
  obtain ⟨W, hVW⟩ := V.exists_isCompl
  let pW : E →ₗ[ℝ] W := W.projectionOnto V hVW.symm
  have hpW_cont : Continuous pW := LinearMap.continuous_of_finiteDimensional pW
  -- Trace `Γ := H ∩ W` as an additive subgroup of `W`.
  let Γ : AddSubgroup W := H.comap W.subtype.toAddMonoidHom
  have hΓ_closed : IsClosed (Γ : Set W) := hH.preimage continuous_subtype_val
  have hΓ_disc : DiscreteTopology Γ := by
    refine AddSubgroup.discreteTopology_of_isClosed_of_forall_smul_mem hΓ_closed fun w hw ↦ ?_
    have hwV : (w : E) ∈ V := fun t ↦ hw t
    exact Subtype.ext ((Submodule.disjoint_def.mp hVW.disjoint) (w : E) hwV w.2)
  -- Show `x ∈ H ↔ pW x ∈ Γ` for all `x : E`.
  have hpW_sub_mem_V : ∀ x : E, x - (pW x : E) ∈ V := fun x ↦ by
    rw [← projectionOnto_apply_eq_zero_iff hVW.symm, map_sub,
      projectionOnto_apply_left hVW.symm, sub_self]
  have hmem_iff : ∀ x : E, x ∈ H ↔ pW x ∈ Γ := fun x ↦ by
    constructor
    · intro hxH
      change (pW x : E) ∈ H
      have hdiff : x - (pW x : E) ∈ H := hVH _ (hpW_sub_mem_V x)
      have heq : (pW x : E) = x - (x - (pW x : E)) := by abel
      rw [heq]
      exact H.sub_mem hxH hdiff
    · intro hxΓ
      have hxW : (pW x : E) ∈ H := hxΓ
      have hdiff : x - (pW x : E) ∈ H := hVH _ (hpW_sub_mem_V x)
      have heq : x = (x - (pW x : E)) + (pW x : E) := by abel
      rw [heq]
      exact H.add_mem hdiff hxW
  -- Descend `x ↦ mk' Γ (pW x)` to a continuous injective additive equivalence `(E ⧸ H) ≃+ (W ⧸ Γ)`.
  let toWQuot : E →+ W ⧸ Γ := (QuotientAddGroup.mk' Γ).comp pW.toAddMonoidHom
  have htoWQuot_ker : ∀ x ∈ H, toWQuot x = 0 := fun x hx ↦ by
    simpa [toWQuot, QuotientAddGroup.eq_zero_iff] using (hmem_iff x).mp hx
  let desc : E ⧸ H →+ W ⧸ Γ := QuotientAddGroup.lift H toWQuot htoWQuot_ker
  have hdesc_cont : Continuous desc := by
    refine (QuotientAddGroup.isQuotientMap_mk H).continuous_iff.mpr ?_
    exact QuotientAddGroup.continuous_mk.comp hpW_cont
  have hdesc_inj : Injective desc := by
    rw [injective_iff_map_eq_zero]
    intro qx hqx
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective qx
    change QuotientAddGroup.mk' Γ (pW x) = 0 at hqx
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, ← hmem_iff] at hqx
    exact (QuotientAddGroup.eq_zero_iff x).mpr hqx
  -- Lift `ψ := desc.comp π : E →+ W ⧸ Γ` to a continuous linear map `L : E →L[ℝ] W`.
  let ψ : E →+ W ⧸ Γ := desc.comp π
  have hψ_cont : Continuous ψ := hdesc_cont.comp hπ_cont
  have hψ_inj : Injective ψ := hdesc_inj.comp hπ_inj
  obtain ⟨L, hL⟩ := exists_continuousLinearMap_lift_of_discrete ψ hψ_cont
  -- Injectivity of `ψ = mk' Γ ∘ L` forces `L` injective, hence `W = ⊤`, `V = ⊥`, and `L` onto.
  have hL_inj : Injective L.toLinearMap := fun x y hxy ↦
    hψ_inj (by rw [← hL x, ← hL y]; exact congrArg (QuotientAddGroup.mk' Γ) hxy)
  have hfinrank_le : finrank ℝ E ≤ finrank ℝ W :=
    LinearMap.finrank_le_finrank_of_injective hL_inj
  have hfinrank_eq : finrank ℝ W = finrank ℝ E := le_antisymm (Submodule.finrank_le W) hfinrank_le
  have hW_top : W = ⊤ := Submodule.eq_top_of_finrank_eq hfinrank_eq
  have hV_bot : V = ⊥ := by
    have hcodisj := hVW.disjoint
    rw [hW_top, disjoint_top] at hcodisj
    exact hcodisj
  have hL_surj : Surjective L.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank_eq.symm).mp hL_inj
  -- Prove `Γ = ⊥`: every `γ ∈ Γ` lies in the range of `L` and maps to `0` under `ψ`, so `γ = 0`.
  have hΓ_bot : ∀ w : W, w ∈ Γ → w = 0 := by
    intro w hw
    obtain ⟨x, hx⟩ := hL_surj w
    have hψx : ψ x = 0 := by
      rw [← hL x]
      change QuotientAddGroup.mk' Γ (L.toLinearMap x) = 0
      rw [hx, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      exact hw
    have hx0 : x = 0 := hψ_inj (hψx.trans (map_zero ψ).symm)
    rw [← hx, hx0, map_zero]
  -- Combine `V = ⊥` and `Γ = ⊥` to conclude `H = ⊥`.
  rw [eq_bot_iff]
  intro h hh
  have hpW0 : pW h = 0 := hΓ_bot (pW h) ((hmem_iff h).mp hh)
  have hhV : h ∈ V := by simpa [hpW0] using hpW_sub_mem_V h
  rwa [hV_bot, Submodule.mem_bot] at hhV

/-- Bundle `QuotientAddGroup.mk' H ∘ Φ` as an additive group homomorphism `G →+ G ⧸ H` whenever
`Φ (x + y) - Φ x - Φ y ∈ H` for all `x, y`. -/
private def quotientAddMonoidHomOfSubMem {G : Type*} [AddCommGroup G] (H : AddSubgroup G)
    (Φ : G → G) (hΦ_add : ∀ x y : G, Φ (x + y) - Φ x - Φ y ∈ H) : G →+ G ⧸ H where
  toFun := QuotientAddGroup.mk' H ∘ Φ
  map_zero' := by
    have h0 : Φ 0 - Φ 0 - Φ 0 ∈ H := by simpa using hΦ_add 0 0
    have hΦ0 : -Φ 0 ∈ H := by simpa [sub_self, zero_sub] using h0
    change QuotientAddGroup.mk' H (Φ 0) = 0
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    exact H.neg_mem_iff.mp hΦ0
  map_add' x y := by
    change QuotientAddGroup.mk' H (Φ (x + y)) =
      QuotientAddGroup.mk' H (Φ x) + QuotientAddGroup.mk' H (Φ y)
    rw [← map_add, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_iff_sub_mem]
    simpa [sub_sub] using hΦ_add x y

/-- If `H` is a closed additive subgroup of a finite-dimensional real normed space `E` and
`Φ : E → E` satisfies `Φ (x + y) - Φ x - Φ y ∈ H` with `QuotientAddGroup.mk' H ∘ Φ` continuous and
injective, then `H = ⊥` and `Φ` is given by a continuous linear equivalence `A : E ≃L[ℝ] E`. -/
theorem eq_bot_and_exists_continuousLinearEquiv_of_continuous_quotient_injective
    {H : AddSubgroup E} (hH : IsClosed (H : Set E)) {Φ : E → E}
    (hΦ_add : ∀ x y : E, Φ (x + y) - Φ x - Φ y ∈ H)
    (hπ_cont : Continuous (QuotientAddGroup.mk' H ∘ Φ))
    (hπ_inj : Injective (QuotientAddGroup.mk' H ∘ Φ)) :
    H = ⊥ ∧ ∃ A : E ≃L[ℝ] E, ∀ x : E, Φ x = A x := by
  let π : E →+ E ⧸ H := quotientAddMonoidHomOfSubMem H Φ hΦ_add
  have hH_bot : H = ⊥ :=
    eq_bot_of_continuous_injective_addMonoidHom_quotient (π := π) hH hπ_cont hπ_inj
  refine ⟨hH_bot, ?_⟩
  subst hH_bot
  -- When `H = ⊥`, `q = QuotientAddGroup.mk' ⊥` is a topological group isomorphism `E ≃ₜ+ E ⧸ ⊥`.
  have hΦ_exact : ∀ x y : E, Φ (x + y) = Φ x + Φ y := fun x y ↦ by
    have hmem : Φ (x + y) - (Φ x + Φ y) = 0 := by
      simpa [AddSubgroup.mem_bot, sub_sub] using hΦ_add x y
    exact sub_eq_zero.mp hmem
  let Φadd : E →+ E := AddMonoidHom.mk' Φ hΦ_exact
  -- `q : E → E ⧸ ⊥` is open and injective, so `Φ = q⁻¹ ∘ (q ∘ Φ)` is continuous.
  have hq_inj : Injective (QuotientAddGroup.mk' (⊥ : AddSubgroup E)) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    simpa [QuotientAddGroup.eq_zero_iff] using hx
  have hΦ_cont : Continuous Φadd := by
    rw [continuous_def]
    intro O hO
    have hqO : IsOpen (QuotientAddGroup.mk' (⊥ : AddSubgroup E) '' O) :=
      QuotientAddGroup.isOpenMap_coe O hO
    have hpre : Φadd ⁻¹' O =
        (QuotientAddGroup.mk' (⊥ : AddSubgroup E) ∘ Φ) ⁻¹'
          (QuotientAddGroup.mk' (⊥ : AddSubgroup E) '' O) := by
      ext x
      constructor
      · intro hx
        exact ⟨Φ x, hx, rfl⟩
      · rintro ⟨y, hy, hyx⟩
        have hy_eq : y = Φ x := hq_inj hyx
        simpa [Φadd, hy_eq] using hy
    rw [hpre]
    exact hqO.preimage hπ_cont
  let Φlin : E →L[ℝ] E := Φadd.toRealLinearMap hΦ_cont
  have hΦ_inj : Injective Φlin.toLinearMap := fun x y hxy ↦
    hπ_inj (congrArg (QuotientAddGroup.mk' (⊥ : AddSubgroup E)) hxy)
  let Aequiv : E ≃ₗ[ℝ] E := LinearEquiv.ofInjectiveEndo Φlin.toLinearMap hΦ_inj
  exact ⟨Aequiv.toContinuousLinearEquiv, fun _ ↦ rfl⟩

end NormedRigidity

/-! ### Step 3: Measurable and Haar-Null-Measurable Rigidity via Steinhaus–Weil -/

section MeasurableRigidity

/-- **Haar-null-measurable closed-subgroup quotient rigidity**: let `E` be a finite-dimensional real
normed space equipped with its Borel `σ`-algebra and a left additive Haar measure `μ`, let
`H : AddSubgroup E` be closed, and let `Φ : E → E` be `μ`-null-measurable (`NullMeasurable Φ μ`)
such that `Φ (x + y) - Φ x - Φ y ∈ H` for all `x, y : E` and `QuotientAddGroup.mk' H ∘ Φ` is
injective. Then `H = ⊥` and `Φ` is given by a continuous linear equivalence `A : E ≃L[ℝ] E`. -/
theorem eq_bot_and_exists_continuousLinearEquiv_of_haar_nullMeasurable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {H : AddSubgroup E} (hH : IsClosed (H : Set E)) {Φ : E → E}
    (hΦ_meas : NullMeasurable Φ μ)
    (hΦ_add : ∀ x y : E, Φ (x + y) - Φ x - Φ y ∈ H)
    (hπ_inj : Injective (QuotientAddGroup.mk' H ∘ Φ)) :
    H = ⊥ ∧ ∃ A : E ≃L[ℝ] E, ∀ x : E, Φ x = A x := by
  let π : E →+ E ⧸ H := quotientAddMonoidHomOfSubMem H Φ hΦ_add
  have hπ_cont : Continuous π := by
    refine MeasureTheory.continuous_addMonoidHom_of_nullMeasurableSet_preimage μ fun U hU ↦ ?_
    have hqU : IsOpen (QuotientAddGroup.mk' H ⁻¹' U) := hU.preimage QuotientAddGroup.continuous_mk
    exact hΦ_meas hqU.measurableSet
  exact eq_bot_and_exists_continuousLinearEquiv_of_continuous_quotient_injective
    hH hΦ_add hπ_cont hπ_inj

/-- **Volume-null-measurable closed-subgroup quotient rigidity on real inner product spaces**: if
`E` is a finite-dimensional real inner product space equipped with its Borel `σ`-algebra, `H ≤ E`
is closed, and `Φ : E → E` is Lebesgue-null-measurable (`NullMeasurable Φ volume`), additive modulo
`H`, and injective modulo `H`, then `H = ⊥` and `Φ` is a continuous linear automorphism
`E ≃L[ℝ] E`. -/
theorem eq_bot_and_exists_continuousLinearEquiv_of_nullMeasurable_quotient_injective
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {H : AddSubgroup E} (hH : IsClosed (H : Set E))
    {Φ : E → E} (hΦ_meas : NullMeasurable Φ volume)
    (hΦ_add : ∀ x y : E, Φ (x + y) - Φ x - Φ y ∈ H)
    (hπ_inj : Injective (QuotientAddGroup.mk' H ∘ Φ)) :
    H = ⊥ ∧ ∃ A : E ≃L[ℝ] E, ∀ x : E, Φ x = A x :=
  eq_bot_and_exists_continuousLinearEquiv_of_haar_nullMeasurable
    volume hH hΦ_meas hΦ_add hπ_inj

/-- **Borel-measurable closed-subgroup quotient rigidity on real inner product spaces**: if `E` is a
finite-dimensional real inner product space equipped with its Borel `σ`-algebra, `H ≤ E` is closed,
and `Φ : E → E` is Borel measurable (`Measurable Φ`), additive modulo `H`, and injective modulo `H`,
then `H = ⊥` and `Φ` is a continuous linear automorphism `E ≃L[ℝ] E`. -/
theorem eq_bot_and_exists_continuousLinearEquiv_of_measurable_quotient_injective
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {H : AddSubgroup E} (hH : IsClosed (H : Set E))
    {Φ : E → E} (hΦ_meas : Measurable Φ)
    (hΦ_add : ∀ x y : E, Φ (x + y) - Φ x - Φ y ∈ H)
    (hπ_inj : Injective (QuotientAddGroup.mk' H ∘ Φ)) :
    H = ⊥ ∧ ∃ A : E ≃L[ℝ] E, ∀ x : E, Φ x = A x :=
  eq_bot_and_exists_continuousLinearEquiv_of_nullMeasurable_quotient_injective
    hH hΦ_meas.nullMeasurable hΦ_add hπ_inj

/-- **Difference-kernel form of Borel-measurable closed-subgroup rigidity**: if `H` is a closed
additive subgroup of a finite-dimensional real inner product space `E`, `Φ : E → E` is Borel
measurable, `Φ (x + y) - Φ x - Φ y ∈ H` for all `x, y`, and `Φ x - Φ y ∈ H → x = y` for all `x, y`,
then `H = ⊥` and `Φ` is given by a continuous linear equivalence `A : E ≃L[ℝ] E`. -/
theorem eq_bot_and_exists_continuousLinearEquiv_of_measurable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {H : AddSubgroup E} (hH : IsClosed (H : Set E))
    {Φ : E → E} (hΦ_meas : Measurable Φ)
    (hΦ_add : ∀ x y : E, Φ (x + y) - Φ x - Φ y ∈ H)
    (hΦ_inj : ∀ x y : E, Φ x - Φ y ∈ H → x = y) :
    H = ⊥ ∧ ∃ A : E ≃L[ℝ] E, ∀ x : E, Φ x = A x := by
  refine eq_bot_and_exists_continuousLinearEquiv_of_measurable_quotient_injective
    hH hΦ_meas hΦ_add fun x y hxy ↦ hΦ_inj x y ?_
  have hxy' : QuotientAddGroup.mk' H (Φ x) = QuotientAddGroup.mk' H (Φ y) := hxy
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_iff_sub_mem]
    at hxy'
  exact hxy'

end MeasurableRigidity

/-! ### Step 4: Euclidean Matrix Specializations (`GL(α, ℝ)`) -/

section EuclideanMatrix

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Null-measurable Euclidean matrix rigidity**: on `EuclideanSpace ℝ α`, if `H` is a closed
additive subgroup and `Φ : EuclideanSpace ℝ α → EuclideanSpace ℝ α` is Lebesgue-null-measurable,
additive modulo `H`, and injective modulo `H`, then `H = ⊥` and there exists an invertible matrix
`A : Matrix α α ℝ` (`IsUnit A`) such that `Φ x = Matrix.toEuclideanLin A x` for all `x`. -/
theorem eq_bot_and_exists_isUnit_matrix_of_nullMeasurable
    {H : AddSubgroup (EuclideanSpace ℝ α)} (hH : IsClosed (H : Set (EuclideanSpace ℝ α)))
    {Φ : EuclideanSpace ℝ α → EuclideanSpace ℝ α} (hΦ_meas : NullMeasurable Φ volume)
    (hΦ_add : ∀ x y : EuclideanSpace ℝ α, Φ (x + y) - Φ x - Φ y ∈ H)
    (hπ_inj : Injective (QuotientAddGroup.mk' H ∘ Φ)) :
    H = ⊥ ∧ ∃ A : Matrix α α ℝ, IsUnit A ∧
      ∀ x : EuclideanSpace ℝ α, Φ x = Matrix.toEuclideanLin A x := by
  obtain ⟨hH_bot, L, hL⟩ :=
    eq_bot_and_exists_continuousLinearEquiv_of_nullMeasurable_quotient_injective
      hH hΦ_meas hΦ_add hπ_inj
  let A : Matrix α α ℝ := Matrix.toEuclideanLin.symm L.toLinearMap
  let B : Matrix α α ℝ := Matrix.toEuclideanLin.symm L.symm.toLinearMap
  have hAB : A * B = 1 := by
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Matrix.toLin_mul (EuclideanSpace.basisFun α ℝ).toBasis
        (EuclideanSpace.basisFun α ℝ).toBasis (EuclideanSpace.basisFun α ℝ).toBasis,
      Matrix.toLin_one, ← Matrix.toEuclideanLin_eq_toLin_orthonormal]
    simp only [A, B, LinearEquiv.apply_symm_apply]
    exact LinearMap.ext fun x ↦ L.apply_symm_apply x
  have hBA : B * A = 1 := by
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Matrix.toLin_mul (EuclideanSpace.basisFun α ℝ).toBasis
        (EuclideanSpace.basisFun α ℝ).toBasis (EuclideanSpace.basisFun α ℝ).toBasis,
      Matrix.toLin_one, ← Matrix.toEuclideanLin_eq_toLin_orthonormal]
    simp only [A, B, LinearEquiv.apply_symm_apply]
    exact LinearMap.ext fun x ↦ L.symm_apply_apply x
  refine ⟨hH_bot, A, ⟨⟨A, B, hAB, hBA⟩, rfl⟩, fun x ↦ ?_⟩
  rw [hL x]
  change L.toLinearMap x = Matrix.toEuclideanLin A x
  simp [A]

/-- **Borel-measurable Euclidean matrix rigidity**: on `EuclideanSpace ℝ α`, if `H` is a closed
additive subgroup and `Φ : EuclideanSpace ℝ α → EuclideanSpace ℝ α` is Borel measurable, additive
modulo `H`, and injective modulo `H`, then `H = ⊥` and there exists an invertible matrix
`A : Matrix α α ℝ` (`IsUnit A`) such that `Φ x = Matrix.toEuclideanLin A x` for all `x`. -/
theorem eq_bot_and_exists_isUnit_matrix_of_measurable
    {H : AddSubgroup (EuclideanSpace ℝ α)} (hH : IsClosed (H : Set (EuclideanSpace ℝ α)))
    {Φ : EuclideanSpace ℝ α → EuclideanSpace ℝ α} (hΦ_meas : Measurable Φ)
    (hΦ_add : ∀ x y : EuclideanSpace ℝ α, Φ (x + y) - Φ x - Φ y ∈ H)
    (hπ_inj : Injective (QuotientAddGroup.mk' H ∘ Φ)) :
    H = ⊥ ∧ ∃ A : Matrix α α ℝ, IsUnit A ∧
      ∀ x : EuclideanSpace ℝ α, Φ x = Matrix.toEuclideanLin A x :=
  eq_bot_and_exists_isUnit_matrix_of_nullMeasurable hH hΦ_meas.nullMeasurable hΦ_add hπ_inj

end EuclideanMatrix

/-! ### Step 5: Non-Vacuity and Sharpness Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Non-vacuity witness on the nontrivial carrier `EuclideanSpace ℝ (Fin 2)`: the dilation
`Φ x = (2 : ℝ) • x` and trivial closed subgroup `H = ⊥` satisfy all hypotheses of
`eq_bot_and_exists_isUnit_matrix_of_measurable`, yielding an invertible `2 × 2` matrix `A`. -/
theorem exists_measurable_witness_euclideanFinTwo :
    ∃ (H : AddSubgroup (EuclideanSpace ℝ (Fin 2)))
      (Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      IsClosed (H : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Measurable Φ ∧
      Φ ≠ id ∧
      (∀ x y, Φ (x + y) - Φ x - Φ y ∈ H) ∧
      Injective (QuotientAddGroup.mk' H ∘ Φ) ∧
      ∃ A : Matrix (Fin 2) (Fin 2) ℝ, IsUnit A ∧
        ∀ x, Φ x = Matrix.toEuclideanLin A x := by
  let H : AddSubgroup (EuclideanSpace ℝ (Fin 2)) := ⊥
  let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (2 : ℝ) • x
  have hH : IsClosed (H : Set (EuclideanSpace ℝ (Fin 2))) := isClosed_singleton
  have hΦ_meas : Measurable Φ := (continuous_const_smul (2 : ℝ)).measurable
  have hΦ_ne : Φ ≠ id := by
    intro h
    have h1 := congrFun h (EuclideanSpace.single 0 1)
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h1
    simp [Φ] at hcoord
  have hΦ_add : ∀ x y : EuclideanSpace ℝ (Fin 2), Φ (x + y) - Φ x - Φ y ∈ H := fun x y ↦ by
    simp only [H, AddSubgroup.mem_bot, Φ, smul_add]
    abel
  have hπ_inj : Injective (QuotientAddGroup.mk' H ∘ Φ) := by
    intro x y hxy
    have hdiff : Φ x - Φ y = 0 := by
      have hmem : Φ x - Φ y ∈ H :=
        (QuotientAddGroup.eq_iff_sub_mem (N := H)).mp hxy
      simpa [H] using hmem
    have hsmul : (2 : ℝ) • (x - y) = 0 := by simpa [Φ, smul_sub] using hdiff
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_left two_ne_zero)
  obtain ⟨_, A, hA, hΦA⟩ :=
    eq_bot_and_exists_isUnit_matrix_of_measurable hH hΦ_meas hΦ_add hπ_inj
  exact ⟨H, Φ, hH, hΦ_meas, hΦ_ne, hΦ_add, hπ_inj, A, hA, hΦA⟩

/-- Sharpness witness for the injectivity hypothesis `Injective (QuotientAddGroup.mk' H ∘ Φ)` on
`EuclideanSpace ℝ (Fin 2)`: taking `H = ℤ • e₀` and `Φ = id` satisfies closedness of `H`,
measurability of `Φ`, and `Φ (x + y) - Φ x - Φ y ∈ H`, yet `H ≠ ⊥` because `QuotientAddGroup.mk' H`
fails to be injective. -/
theorem exists_closed_ne_bot_of_not_injective_quotient :
    ∃ (H : AddSubgroup (EuclideanSpace ℝ (Fin 2)))
      (Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      IsClosed (H : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Measurable Φ ∧
      (∀ x y, Φ (x + y) - Φ x - Φ y ∈ H) ∧
      ¬ Injective (QuotientAddGroup.mk' H ∘ Φ) ∧
      H ≠ ⊥ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let H : AddSubgroup (EuclideanSpace ℝ (Fin 2)) := AddSubgroup.zmultiples e₀
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [e₀] at h0
  -- Show `H = {v | v 0 ∈ Set.range Int.cast ∧ v 1 = 0}`, which is closed as an intersection of
  -- preimages of closed sets under continuous coordinate functionals.
  have hH_eq : (H : Set (EuclideanSpace ℝ (Fin 2))) =
      {v : EuclideanSpace ℝ (Fin 2) | v 0 ∈ Set.range ((↑) : ℤ → ℝ) ∧ v 1 = 0} := by
    ext v
    simp only [H, SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨⟨k, ?_⟩, ?_⟩
      · rw [← Int.cast_smul_eq_zsmul ℝ k e₀]
        simp [e₀]
      · rw [← Int.cast_smul_eq_zsmul ℝ k e₀]
        simp [e₀]
    · rintro ⟨⟨k, hk0⟩, hk1⟩
      refine ⟨k, ?_⟩
      rw [← Int.cast_smul_eq_zsmul ℝ k e₀]
      ext i
      fin_cases i
      · simp [e₀, hk0]
      · simp [e₀, hk1]
  have hH_closed : IsClosed (H : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [hH_eq]
    exact (Real.isClosed_range_intCast.preimage (EuclideanSpace.proj 0).continuous).inter
      (isClosed_singleton.preimage (EuclideanSpace.proj 1).continuous)
  have hnot_inj : ¬ Injective (QuotientAddGroup.mk' H ∘ (id : EuclideanSpace ℝ (Fin 2) → _)) := by
    intro hinj
    have hmem : e₀ ∈ H := AddSubgroup.mem_zmultiples e₀
    have heq : QuotientAddGroup.mk' H e₀ = QuotientAddGroup.mk' H 0 := by
      rw [map_zero, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      exact hmem
    exact he₀_ne (hinj heq)
  have hH_ne : H ≠ ⊥ := by
    intro hbot
    have hmem : e₀ ∈ H := AddSubgroup.mem_zmultiples e₀
    rw [hbot, AddSubgroup.mem_bot] at hmem
    exact he₀_ne hmem
  refine ⟨H, id, hH_closed, measurable_id, fun x y ↦ ?_, hnot_inj, hH_ne⟩
  simp only [id_eq, sub_sub, sub_self, H.zero_mem]

end Witnesses

end Papers.arxiv_2505_03218
