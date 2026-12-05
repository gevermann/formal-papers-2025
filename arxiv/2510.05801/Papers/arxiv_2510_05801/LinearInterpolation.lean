module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Josefa Caballero, Łukasz Płociniczak, and Kishin Sadarangani, "Generalized capillary-rise models:
existence and fast solvers in integral Hölder spaces", arXiv:2510.05801 (v1),
https://arxiv.org/abs/2510.05801. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2510_05801/README.md. -/

public import PaperLib.Analysis.Holder.Integral.Spaces
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Papers.arxiv_2510_05801.DyadicBound

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Uniform-Grid Hat Basis, Linear Interpolation in `J_{α, β}[0, 1]`, and Basepoint Counterexamples

Uniform grid nodes, continuous piecewise linear hat basis functions, the piecewise linear
interpolation projection `linearInterp` on `C(unitInterval, ℝ)`, sharp supremum-norm interpolation
error estimates in subcritical (`0 < α < β`), boundary (`α = β`), and limiting (`β = ∞`)
integral-Hölder regimes, explicit `O((1 / N) ^ γ)` error constants for `γ`-Hölder functions
(`0 < α < γ`), and nonzero-basepoint counterexamples for the dyadic supremum estimates under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_05801.uniformNode`, `Papers.arxiv_2510_05801.uniformNodeIcc`,
  `Papers.arxiv_2510_05801.hatBasis`, `Papers.arxiv_2510_05801.sum_hatBasis_eq_one`,
  `Papers.arxiv_2510_05801.linearInterp`, `Papers.arxiv_2510_05801.linearInterp_idem`:
  uniform grid nodes, hat basis partition of unity, and piecewise linear interpolation projection.
* `Papers.arxiv_2510_05801.norm_sub_linearInterp_le`,
  `Papers.arxiv_2510_05801.norm_sub_linearInterp_le_delta_one`,
  `Papers.arxiv_2510_05801.norm_sub_linearInterp_le_holderInfty`,
  `Papers.arxiv_2510_05801.norm_sub_linearInterp_integralHolderSpace_le`,
  `Papers.arxiv_2510_05801.norm_sub_linearInterp_integralHolderSpace_eq_le`,
  `Papers.arxiv_2510_05801.norm_sub_linearInterp_le_of_holder`: sharp piecewise linear
  interpolation error bounds (`0 < α < β`, `α = β`, `β = ∞`) and explicit `γ`-Hölder rate.
* `Papers.arxiv_2510_05801.norm_sub_const_zero_le_holderDyadic`,
  `Papers.arxiv_2510_05801.norm_toContinuousMap_le_add_holderDyadic`,
  `Papers.arxiv_2510_05801.norm_le_holderDyadic_of_apply_zero`: dyadic `L∞` bounds on
  `IntegralHolder.IntegralHolderSpace α β` (`0 < α < β`).
* `Papers.arxiv_2510_05801.counterexample_lem2_nonzero_basepoint`,
  `Papers.arxiv_2510_05801.counterexample_cor1_nonzero_basepoint`: nonzero-basepoint witnesses
  showing why `x(a) = 0` (or adding `|x(a)|` outside the `T ^ α` prefactor) is required in both the
  finite-`β` and `β = ∞` dyadic supremum bounds.

## Source correspondence

* `main.tex` (`arXiv:2510.05801v1`):
  * `\eqref{eqn:UniGrid}`, `\eqref{eqn:LinearInterpolation}`,
    `\eqref{eqn:LinearInterpolationConstant}`–`\eqref{eqn:LagrangeExpansion}`:
    `Papers.arxiv_2510_05801.uniformNode`, `Papers.arxiv_2510_05801.hatBasis`,
    `Papers.arxiv_2510_05801.sum_hatBasis_eq_one`, `Papers.arxiv_2510_05801.linearInterp`.
  * Lemma 2 (`\eqref{eqn:FundamentalEstimate}`, lines 399–409) and Corollary 1
    (`\label{cor:LInftyJBound}`, `\eqref{eqn:LInftyJBound}`, `\eqref{eqn:LInftyJBoundInfty}`):
    `Papers.arxiv_2510_05801.norm_sub_const_zero_le_holderDyadic`,
    `Papers.arxiv_2510_05801.norm_toContinuousMap_le_add_holderDyadic`,
    `Papers.arxiv_2510_05801.norm_le_holderDyadic_of_apply_zero`,
    `Papers.arxiv_2510_05801.counterexample_lem2_nonzero_basepoint`,
    `Papers.arxiv_2510_05801.counterexample_cor1_nonzero_basepoint`.
  * `\label{prop:LInftyJInterpolation}` (lines 476–500) and the Section 3.1 Hölder example
    (lines 502–510):
    `Papers.arxiv_2510_05801.norm_sub_linearInterp_le`,
    `Papers.arxiv_2510_05801.norm_sub_linearInterp_le_delta_one`,
    `Papers.arxiv_2510_05801.norm_sub_linearInterp_le_holderInfty`,
    `Papers.arxiv_2510_05801.norm_sub_linearInterp_integralHolderSpace_le`,
    `Papers.arxiv_2510_05801.norm_sub_linearInterp_integralHolderSpace_eq_le`,
    `Papers.arxiv_2510_05801.norm_sub_linearInterp_le_of_holder`.

## Formalization Notes

* In `arXiv:2510.05801v1`, Lemma 2 (`\eqref{eqn:FundamentalEstimate}`) omits `x(a) = 0` (and writes
  `∫_a^b` rather than `∫_0^{b - a}`), and Corollary 1 (`\eqref{eqn:LInftyJBound}`,
  `\eqref{eqn:LInftyJBoundInfty}`) omits `x(0) = 0` while allowing `α = β`;
  `counterexample_lem2_nonzero_basepoint` and `counterexample_cor1_nonzero_basepoint` exhibit
  constant-function counterexamples (`x ≡ 1`, refuting both `\eqref{eqn:LInftyJBound}` and
  `\eqref{eqn:LInftyJBoundInfty}`), while `norm_sub_const_zero_le_holderDyadic`,
  `norm_toContinuousMap_le_add_holderDyadic`, and `norm_le_holderDyadic_of_apply_zero` formalize
  the basepoint-adjusted bounds for `0 < α < β`.
-/

public section

namespace Papers.arxiv_2510_05801

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-! ### Uniform-Grid Hat Basis and Piecewise Linear Interpolation -/

section HatBasisAndProjection

/-- Uniform grid node `n / N` in `ℝ` for `n : Fin (N + 1)`. -/
noncomputable def uniformNode (N : ℕ) (n : Fin (N + 1)) : ℝ := (n.1 : ℝ) / (N : ℝ)

/-- Definitional expansion of `uniformNode`. -/
theorem uniformNode_def (N : ℕ) (n : Fin (N + 1)) : uniformNode N n = (n.1 : ℝ) / (N : ℝ) := by rfl

/-- The initial uniform node `0` is `0`. -/
@[simp, grind =]
theorem uniformNode_zero (N : ℕ) : uniformNode N 0 = 0 := by simp [uniformNode_def]

/-- For `0 < N`, the terminal uniform node `Fin.last N` is `1`. -/
@[simp, grind =]
theorem uniformNode_last {N : ℕ} (hN : 0 < N) : uniformNode N (Fin.last N) = 1 := by
  simp [uniformNode_def, (Nat.cast_pos.mpr hN).ne']

/-- Every uniform grid node lies in `unitInterval`. -/
theorem uniformNode_mem_unitInterval (N : ℕ) (n : Fin (N + 1)) : uniformNode N n ∈ unitInterval :=
  unitInterval.div_mem (Nat.cast_nonneg n.1) (Nat.cast_nonneg N)
    (Nat.cast_le.mpr (Nat.lt_succ_iff.mp n.2))

/-- Uniform grid node `n / N` bundled in `unitInterval` for `0 < N`. -/
noncomputable def uniformNodeIcc (N : ℕ) (hN : 0 < N) (n : Fin (N + 1)) : unitInterval :=
  ⟨(n.1 : ℝ) / (N : ℝ), unitInterval.div_mem (Nat.cast_nonneg n.1) (Nat.cast_pos.mpr hN).le
    (Nat.cast_le.mpr (Nat.lt_succ_iff.mp n.2))⟩

/-- Real coercion of `uniformNodeIcc`. -/
@[simp, grind =]
theorem coe_uniformNodeIcc {N : ℕ} {hN : 0 < N} (n : Fin (N + 1)) :
    ((uniformNodeIcc N hN n : unitInterval) : ℝ) = (n.1 : ℝ) / (N : ℝ) := by rfl

/-- The `0`-th bundled uniform node equals `0 : unitInterval`. -/
@[simp, grind =]
theorem uniformNodeIcc_zero {N : ℕ} {hN : 0 < N} : uniformNodeIcc N hN 0 = 0 := by ext; simp

/-- The `N`-th bundled uniform node equals `1 : unitInterval`. -/
@[simp, grind =]
theorem uniformNodeIcc_last {N : ℕ} {hN : 0 < N} : uniformNodeIcc N hN (Fin.last N) = 1 := by
  ext; simp [(Nat.cast_pos.mpr hN).ne']

/-- Continuous piecewise linear hat basis function `max 0 (1 - |t - n / N| * N)` on `ℝ`. -/
noncomputable def hatBasis (N : ℕ) (n : Fin (N + 1)) (t : ℝ) : ℝ :=
  max 0 (1 - |t - (n.1 : ℝ) / (N : ℝ)| * (N : ℝ))

/-- Definitional expansion of `hatBasis`. -/
theorem hatBasis_def (N : ℕ) (n : Fin (N + 1)) (t : ℝ) :
    hatBasis N n t = max 0 (1 - |t - (n.1 : ℝ) / (N : ℝ)| * (N : ℝ)) := by rfl

/-- Nonnegativity of the hat basis function `hatBasis N n t`. -/
theorem hatBasis_nonneg (N : ℕ) (n : Fin (N + 1)) (t : ℝ) : 0 ≤ hatBasis N n t := le_max_left 0 _

/-- Continuity of `hatBasis N n : ℝ → ℝ`. -/
@[continuity, fun_prop]
theorem continuous_hatBasis (N : ℕ) (n : Fin (N + 1)) : Continuous (hatBasis N n) :=
  continuous_const.max
    (continuous_const.sub ((continuous_id.sub continuous_const).abs.mul continuous_const))

/-- Kronecker-delta evaluation of `hatBasis` at uniform grid nodes for `0 < N`. -/
@[simp, grind =]
theorem hatBasis_apply_node {N : ℕ} (hN : 0 < N) (n k : Fin (N + 1)) :
    hatBasis N n ((k.1 : ℝ) / (N : ℝ)) = if n = k then 1 else 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; rw [hatBasis_def]
  by_cases hnk : n = k
  · subst hnk; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnk]; refine max_eq_left (sub_nonpos.mpr ?_)
    rw [← sub_div, abs_div, abs_of_pos hNpos, div_mul_cancel₀ _ hNpos.ne']
    rcases lt_or_gt_of_ne (fun h ↦ hnk (Fin.ext h)) with hlt | hgt
    · have h1 : (n.1 : ℝ) + 1 ≤ k.1 := by exact_mod_cast hlt
      rw [abs_of_pos (by linarith)]; linarith
    · have h1 : (k.1 : ℝ) + 1 ≤ n.1 := by exact_mod_cast hgt
      rw [abs_of_neg (by linarith)]; linarith

/-- Vanishing of `hatBasis N n t` outside the open support `((n - 1) / N, (n + 1) / N)`. -/
theorem hatBasis_eq_zero_of_notMem {N : ℕ} (hN : 0 < N) (n : Fin (N + 1)) {t : ℝ}
    (ht : t ∉ Set.Ioo (((n.1 : ℝ) - 1) / (N : ℝ)) (((n.1 : ℝ) + 1) / (N : ℝ))) :
    hatBasis N n t = 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; rw [hatBasis_def]
  refine max_eq_left (sub_nonpos.mpr ?_); rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at ht
  rcases ht with hle | hge
  · have hdiff : t - (n.1 : ℝ) / N ≤ -(1 / (N : ℝ)) := by rw [sub_div] at hle; linarith
    rw [abs_of_nonpos (hdiff.trans (neg_nonpos.mpr (one_div_nonneg.mpr hNpos.le)))]
    calc (1 : ℝ) = (1 / (N : ℝ)) * N := (one_div_mul_cancel hNpos.ne').symm
      _ ≤ -(t - (n.1 : ℝ) / N) * N := mul_le_mul_of_nonneg_right (by linarith) hNpos.le
  · have hdiff : 1 / (N : ℝ) ≤ t - (n.1 : ℝ) / N := by rw [add_div] at hge; linarith
    rw [abs_of_nonneg ((one_div_nonneg.mpr hNpos.le).trans hdiff)]
    calc (1 : ℝ) = (1 / (N : ℝ)) * N := (one_div_mul_cancel hNpos.ne').symm
      _ ≤ (t - (n.1 : ℝ) / N) * N := mul_le_mul_of_nonneg_right hdiff hNpos.le

private lemma exists_subinterval_uniformNode {N : ℕ} (hN : 0 < N) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ k : Fin N, (k.1 : ℝ) / (N : ℝ) ≤ t ∧ t ≤ ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · refine ⟨⟨N - 1, Nat.sub_lt hN zero_lt_one⟩,
      div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.sub_le N 1)) hNpos.le, ?_⟩
    have hN1 : ((N - 1 + 1 : ℕ) : ℝ) = N := by exact_mod_cast Nat.sub_add_cancel hN
    dsimp; rw [hN1, div_self hNpos.ne']
  · have hm : ⌊t * (N : ℝ)⌋₊ < N := (Nat.floor_lt (mul_nonneg ht.1 hNpos.le)).mpr (by nlinarith)
    refine ⟨⟨⌊t * (N : ℝ)⌋₊, hm⟩, (div_le_iff₀ hNpos).mpr (Nat.floor_le (mul_nonneg ht.1 hNpos.le)),
      by rw [le_div_iff₀ hNpos, Nat.cast_add, Nat.cast_one]
         exact (Nat.lt_floor_add_one (t * (N : ℝ))).le⟩

private lemma hatBasis_subinterval_eval {N : ℕ} (hN : 0 < N) (k : Fin N) {t : ℝ}
    (ht₀ : (k.1 : ℝ) / (N : ℝ) ≤ t) (ht₁ : t ≤ ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ)) :
    hatBasis N k.castSucc t = (N : ℝ) * (((k.1 + 1 : ℕ) : ℝ) / (N : ℝ) - t) ∧
      hatBasis N k.succ t = (N : ℝ) * (t - (k.1 : ℝ) / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 : 1 - |t - (k.1 : ℝ) / N| * N = (N : ℝ) * (((k.1 + 1 : ℕ) : ℝ) / N - t) := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht₀)]; push_cast; field_simp; ring
  have h2 : 1 - |t - ((k.1 + 1 : ℕ) : ℝ) / N| * N = (N : ℝ) * (t - (k.1 : ℝ) / N) := by
    rw [abs_of_nonpos (sub_nonpos.mpr ht₁), neg_sub]; push_cast; field_simp; ring
  rw [hatBasis_def, Fin.val_castSucc, h1, max_eq_right (mul_nonneg hNpos.le (sub_nonneg.mpr ht₁)),
    hatBasis_def, Fin.val_succ, h2, max_eq_right (mul_nonneg hNpos.le (sub_nonneg.mpr ht₀))]
  exact ⟨rfl, rfl⟩

private lemma hatBasis_eq_zero_of_ne_cell_endpoints {N : ℕ} (hN : 0 < N) (k : Fin N)
    {t : ℝ} (ht₀ : (k.1 : ℝ) / (N : ℝ) ≤ t) (ht₁ : t ≤ ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ))
    {n : Fin (N + 1)} (hn₀ : n ≠ k.castSucc) (hn₁ : n ≠ k.succ) : hatBasis N n t = 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; refine hatBasis_eq_zero_of_notMem hN n ?_
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt]
  rcases lt_or_gt_of_ne (fun h ↦ hn₀ (Fin.ext (by simpa using h))) with hlt | hgt
  · right; have hle : (n.1 : ℝ) + 1 ≤ k.1 := by exact_mod_cast hlt
    exact (div_le_div_of_nonneg_right hle hNpos.le).trans ht₀
  · left
    have hlt' : k.1 + 1 < n.1 :=
      lt_of_le_of_ne hgt (Ne.symm fun h ↦ hn₁ (Fin.ext (by simpa using h)))
    have h2 : ((k.1 + 2 : ℕ) : ℝ) ≤ n.1 := by exact_mod_cast hlt'
    have hle : ((k.1 + 1 : ℕ) : ℝ) ≤ (n.1 : ℝ) - 1 := by push_cast at h2 ⊢; linarith
    exact ht₁.trans (div_le_div_of_nonneg_right hle hNpos.le)

private lemma sum_fin_succ_eq_cell {N : ℕ} (k : Fin N) (f : Fin (N + 1) → ℝ)
    (hf : ∀ n, n ≠ k.castSucc → n ≠ k.succ → f n = 0) :
    ∑ n : Fin (N + 1), f n = f k.castSucc + f k.succ := by
  have hne : k.castSucc ≠ k.succ := fun h ↦ by have := congrArg Fin.val h; simp at this
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k.castSucc),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k.succ⟩)]
  have hzero : ∑ n ∈ (Finset.univ.erase k.castSucc).erase k.succ, f n = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hn; exact hf n hn.2.1 hn.1
  linarith

/-- Partition of unity: for `0 < N` and `t ∈ [0, 1]`, the hat basis functions sum to `1`. -/
theorem sum_hatBasis_eq_one {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∑ n : Fin (N + 1), hatBasis N n t = 1 := by
  obtain ⟨k, ht₀, ht₁⟩ := exists_subinterval_uniformNode hN ht
  obtain ⟨he1, he2⟩ := hatBasis_subinterval_eval hN k ht₀ ht₁
  rw [sum_fin_succ_eq_cell k _ fun _ h0 h1 ↦
    hatBasis_eq_zero_of_ne_cell_endpoints hN k ht₀ ht₁ h0 h1, he1, he2]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; push_cast; field_simp; ring

/-- Piecewise linear interpolation operator `I_h` on `C(unitInterval, ℝ)` associated with the
uniform grid of `N > 0` subintervals. -/
noncomputable def linearInterp (N : ℕ) (hN : 0 < N) (x : C(unitInterval, ℝ)) :
    C(unitInterval, ℝ) :=
  ⟨fun t ↦ ∑ n : Fin (N + 1), x (uniformNodeIcc N hN n) * hatBasis N n t.1,
    continuous_finsetSum _ fun n _ ↦
      continuous_const.mul ((continuous_hatBasis N n).comp continuous_subtype_val)⟩

/-- Definitional pointwise evaluation of `linearInterp`. -/
theorem linearInterp_apply (N : ℕ) (hN : 0 < N) (x : C(unitInterval, ℝ)) (t : unitInterval) :
    linearInterp N hN x t = ∑ n : Fin (N + 1), x (uniformNodeIcc N hN n) * hatBasis N n t.1 := by
  rfl

/-- Interpolation exactness at grid nodes. -/
@[simp, grind =]
theorem linearInterp_apply_node {N : ℕ} {hN : 0 < N} (x : C(unitInterval, ℝ)) (k : Fin (N + 1)) :
    linearInterp N hN x (uniformNodeIcc N hN k) = x (uniformNodeIcc N hN k) := by
  rw [linearInterp_apply, coe_uniformNodeIcc]; simp [hatBasis_apply_node hN]

/-- Explicit affine formula for `linearInterp N hN x` on each subinterval `[k / N, (k + 1) / N]`. -/
theorem linearInterp_eq_on_subinterval (N : ℕ) (hN : 0 < N) (x : C(unitInterval, ℝ)) (k : Fin N)
    {t : unitInterval} (ht₀ : (k.1 : ℝ) / (N : ℝ) ≤ t.1)
    (ht₁ : t.1 ≤ ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ)) : linearInterp N hN x t = (N : ℝ) *
      (x (uniformNodeIcc N hN k.succ) * (t.1 - (k.1 : ℝ) / (N : ℝ)) +
        x (uniformNodeIcc N hN k.castSucc) * (((k.1 + 1 : ℕ) : ℝ) / (N : ℝ) - t.1)) := by
  obtain ⟨he1, he2⟩ := hatBasis_subinterval_eval hN k ht₀ ht₁
  rw [linearInterp_apply, sum_fin_succ_eq_cell k _ fun n h0 h1 ↦ by
    rw [hatBasis_eq_zero_of_ne_cell_endpoints hN k ht₀ ht₁ h0 h1, mul_zero], he1, he2]; ring

/-- `linearInterp N hN` preserves `0`. -/
@[simp, grind =]
theorem linearInterp_zero {N : ℕ} {hN : 0 < N} : linearInterp N hN 0 = 0 := by
  ext t; simp [linearInterp_apply]

/-- Additivity of `linearInterp N hN`. -/
@[simp, grind =]
theorem linearInterp_add {N : ℕ} {hN : 0 < N} (x y : C(unitInterval, ℝ)) :
    linearInterp N hN (x + y) = linearInterp N hN x + linearInterp N hN y := by
  ext t; simp [linearInterp_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `linearInterp N hN`. -/
@[simp, grind =]
theorem linearInterp_smul {N : ℕ} {hN : 0 < N} (c : ℝ) (x : C(unitInterval, ℝ)) :
    linearInterp N hN (c • x) = c • linearInterp N hN x := by
  ext t; simp [linearInterp_apply, mul_assoc, Finset.mul_sum]

/-- Subtractivity of `linearInterp N hN`. -/
@[simp, grind =]
theorem linearInterp_sub {N : ℕ} {hN : 0 < N} (x y : C(unitInterval, ℝ)) :
    linearInterp N hN (x - y) = linearInterp N hN x - linearInterp N hN y := by
  ext t; simp [linearInterp_apply, sub_mul, Finset.sum_sub_distrib]

/-- Constant functions are fixed by `linearInterp N hN`. -/
@[simp, grind =]
theorem linearInterp_const {N : ℕ} {hN : 0 < N} (c : ℝ) : linearInterp N hN
    (ContinuousMap.const unitInterval c) = ContinuousMap.const unitInterval c := by
  ext t; simp only [linearInterp_apply, ContinuousMap.const_apply, ← Finset.mul_sum]
  rw [sum_hatBasis_eq_one hN t.2, mul_one]

/-- Linearity of `linearInterp N hN` as a bundled `IsLinearMap ℝ` predicate. -/
theorem linearInterp_linear (N : ℕ) (hN : 0 < N) : IsLinearMap ℝ (linearInterp N hN) :=
  { map_add := fun x y ↦ linearInterp_add x y, map_smul := fun c x ↦ linearInterp_smul c x }

/-- Reproduction of piecewise affine functions: if `y : C(unitInterval, ℝ)` is affine on each
uniform cell `[k / N, (k + 1) / N]`, then `linearInterp N hN y = y`. -/
theorem linearInterp_eq_self_of_piecewiseAffine (N : ℕ) (hN : 0 < N) (y : C(unitInterval, ℝ))
    (hy : ∀ k : Fin N, ∃ a b : ℝ, ∀ t : unitInterval,
      (k.1 : ℝ) / (N : ℝ) ≤ t.1 → t.1 ≤ ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ) → y t = a * t.1 + b) :
    linearInterp N hN y = y := by
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'; ext t
  obtain ⟨k, ht₀, ht₁⟩ := exists_subinterval_uniformNode hN t.2; obtain ⟨a, b, hab⟩ := hy k
  have hy0 := hab (uniformNodeIcc N hN k.castSucc) (by simp)
    (by simp only [coe_uniformNodeIcc, Fin.val_castSucc]; gcongr; linarith)
  have hy1 := hab (uniformNodeIcc N hN k.succ)
    (by simp only [coe_uniformNodeIcc, Fin.val_succ]; gcongr; linarith) (by simp)
  rw [linearInterp_eq_on_subinterval N hN y k ht₀ ht₁, hy0, hy1, hab t ht₀ ht₁]
  simp only [coe_uniformNodeIcc, Fin.val_castSucc, Fin.val_succ]; push_cast; field_simp; ring

/-- Idempotence of the piecewise linear interpolation projection. -/
@[simp, grind =]
theorem linearInterp_idem {N : ℕ} {hN : 0 < N} (x : C(unitInterval, ℝ)) :
    linearInterp N hN (linearInterp N hN x) = linearInterp N hN x := by
  refine linearInterp_eq_self_of_piecewiseAffine N hN (linearInterp N hN x) fun k ↦ ?_
  let c0 := x (uniformNodeIcc N hN k.castSucc); let c1 := x (uniformNodeIcc N hN k.succ)
  refine ⟨(N : ℝ) * (c1 - c0), c0 * ((k.1 : ℝ) + 1) - c1 * (k.1 : ℝ), fun t ht₀ ht₁ ↦ ?_⟩
  rw [linearInterp_eq_on_subinterval N hN x k ht₀ ht₁]
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'; push_cast; field_simp; ring

private lemma norm_sub_linearInterp_le_of_osc {N : ℕ} (hN : 0 < N) (x : C(unitInterval, ℝ))
    {B : ℝ} (hB : 0 ≤ B)
    (hosc : ∀ t s : unitInterval, |t.1 - s.1| ≤ 1 / (N : ℝ) → |x t - x s| ≤ B) :
    ‖x - linearInterp N hN x‖ ≤ B := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine (ContinuousMap.norm_le (x - linearInterp N hN x) hB).mpr fun t ↦ ?_
  obtain ⟨k, ht₀, ht₁⟩ := exists_subinterval_uniformNode hN t.2
  let tk := uniformNodeIcc N hN k.castSucc; let tk1 := uniformNodeIcc N hN k.succ
  have h_w1 : 0 ≤ (N : ℝ) * (t.1 - tk.1) :=
    mul_nonneg hNpos.le (sub_nonneg.mpr (by simpa [tk] using ht₀))
  have h_w2 : 0 ≤ (N : ℝ) * (tk1.1 - t.1) :=
    mul_nonneg hNpos.le (sub_nonneg.mpr (by simpa [tk1] using ht₁))
  have h_wsum : (N : ℝ) * (t.1 - tk.1) + (N : ℝ) * (tk1.1 - t.1) = 1 := by
    simp only [tk, tk1, coe_uniformNodeIcc, Fin.val_castSucc, Fin.val_succ]
    push_cast; field_simp; ring
  have h_diff : x t - linearInterp N hN x t =
      (N : ℝ) * (t.1 - tk.1) * (x t - x tk1) + (N : ℝ) * (tk1.1 - t.1) * (x t - x tk) := by
    have hx : x t = ((N : ℝ) * (t.1 - tk.1) + (N : ℝ) * (tk1.1 - t.1)) * x t := by
      rw [h_wsum, one_mul]
    rw [linearInterp_eq_on_subinterval N hN x k ht₀ ht₁]; nth_rw 1 [hx]; dsimp [tk, tk1]
    simp only [coe_uniformNodeIcc, Fin.val_castSucc, Fin.val_succ]; ring
  have hdtk : |t.1 - tk.1| ≤ 1 / (N : ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (by simpa [tk] using ht₀))]
    simp only [tk, coe_uniformNodeIcc, Fin.val_castSucc]; push_cast at ht₁
    linarith [show ((k.1 : ℝ) + 1) / N = (k.1 : ℝ) / N + 1 / N by ring]
  have hdtk1 : |t.1 - tk1.1| ≤ 1 / (N : ℝ) := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by simpa [tk1] using ht₁))]
    simp only [tk1, coe_uniformNodeIcc, Fin.val_succ]; push_cast
    linarith [show ((k.1 : ℝ) + 1) / N - (k.1 : ℝ) / N = 1 / N by ring]
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs, h_diff]; refine (abs_add_le _ _).trans ?_
  rw [abs_mul ((N : ℝ) * (t.1 - tk.1)), abs_mul ((N : ℝ) * (tk1.1 - t.1)),
    abs_of_nonneg h_w1, abs_of_nonneg h_w2]
  calc (N : ℝ) * (t.1 - tk.1) * |x t - x tk1| + (N : ℝ) * (tk1.1 - t.1) * |x t - x tk|
      ≤ (N : ℝ) * (t.1 - tk.1) * B + (N : ℝ) * (tk1.1 - t.1) * B := add_le_add
        (mul_le_mul_of_nonneg_left (hosc t tk1 hdtk1) h_w1)
        (mul_le_mul_of_nonneg_left (hosc t tk hdtk) h_w2)
    _ = B := by rw [← add_mul, h_wsum, one_mul]

/-- Sharp piecewise linear interpolation error estimate in integral-Hölder spaces on `[0, 1]`:
for `0 < α < β`, `N > 0`, and `h = 1 / N`,
`‖x - linearInterp N hN x‖ ≤ holderDyadicConst α β * h ^ α * I_h^{α / β}`. -/
theorem norm_sub_linearInterp_le {α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    {N : ℕ} (hN : 0 < N) (x : C(unitInterval, ℝ))
    (hfin : ∫⁻ σ in Set.Ioc 0 (1 / (N : ℝ)),
      ENNReal.ofReal (σ ^ (-(β + 1)) * (x.modulusOfContinuity σ) ^ (β / α)) ≠ ⊤) :
    ‖x - linearInterp N hN x‖ ≤ holderDyadicConst α β * (1 / (N : ℝ)) ^ α *
      (∫⁻ σ in Set.Ioc 0 (1 / (N : ℝ)),
        ENNReal.ofReal (σ ^ (-(β + 1)) * (x.modulusOfContinuity σ) ^ (β / α))).toReal ^
          (α / β) := by
  let h : ℝ := 1 / (N : ℝ)
  have hB : 0 ≤ holderDyadicConst α β * h ^ α * (∫⁻ σ in Set.Ioc 0 h,
      ENNReal.ofReal (σ ^ (-(β + 1)) * (x.modulusOfContinuity σ) ^ (β / α))).toReal ^ (α / β) :=
    mul_nonneg (mul_nonneg (holderDyadicConst_pos hα hαβ).le
      (Real.rpow_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg N)) α))
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  refine norm_sub_linearInterp_le_of_osc hN x hB fun t s hts ↦ ?_
  have hbound := abs_sub_le_dyadicConst_mul_of_le x (by linarith : 1 < β + 1)
    ((one_lt_div hα).mpr hαβ) hts hfin
  have hβne : β ≠ 0 := (hα.trans hαβ).ne'
  rwa [dyadicConst_eq_holderDyadicConst hα hαβ,
    show (β + 1 - 1) / (β / α) = α by field_simp; ring,
    show 1 / (β / α) = α / β by field_simp] at hbound

/-- Boundary `α = β` (`δ = 1`) piecewise linear interpolation error estimate on `[0, 1]`:
for `0 < α`, `N > 0`, and `h = 1 / N`, `‖x - linearInterp N hN x‖` is bounded by
`(α / (2 ^ α - 1)) * h ^ α` times the integral of `σ ^ (-(α + 1)) * x.modulusOfContinuity σ`
over `(0, h]`. -/
theorem norm_sub_linearInterp_le_delta_one {α : ℝ} (hα : 0 < α)
    {N : ℕ} (hN : 0 < N) (x : C(unitInterval, ℝ))
    (hfin : ∫⁻ σ in Set.Ioc 0 (1 / (N : ℝ)),
      ENNReal.ofReal (σ ^ (-(α + 1)) * x.modulusOfContinuity σ) ≠ ⊤) :
    ‖x - linearInterp N hN x‖ ≤ (α / ((2 : ℝ) ^ α - 1)) * (1 / (N : ℝ)) ^ α *
      (∫⁻ σ in Set.Ioc 0 (1 / (N : ℝ)),
        ENNReal.ofReal (σ ^ (-(α + 1)) * x.modulusOfContinuity σ)).toReal := by
  let h : ℝ := 1 / (N : ℝ)
  have h2α : 0 < (2 : ℝ) ^ α - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hα)
  have hC : 0 ≤ α / ((2 : ℝ) ^ α - 1) := div_nonneg hα.le h2α.le
  have hh_nn : 0 ≤ h := one_div_nonneg.mpr (Nat.cast_nonneg N)
  have hB : 0 ≤ (α / ((2 : ℝ) ^ α - 1)) * h ^ α *
      (∫⁻ σ in Set.Ioc 0 h, ENNReal.ofReal (σ ^ (-(α + 1)) * x.modulusOfContinuity σ)).toReal :=
    mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hh_nn α)) ENNReal.toReal_nonneg
  refine norm_sub_linearInterp_le_of_osc hN x hB fun t s hts ↦ ?_
  have hI_le : ∫⁻ σ in Set.Ioc 0 |t.1 - s.1|,
      ENNReal.ofReal (σ ^ (-(α + 1)) * x.modulusOfContinuity σ) ≤
      ∫⁻ σ in Set.Ioc 0 h, ENNReal.ofReal (σ ^ (-(α + 1)) * x.modulusOfContinuity σ) :=
    lintegral_mono_set (Set.Ioc_subset_Ioc_right hts)
  have hbound := abs_sub_le_dyadic_delta_one x (by linarith : 1 < α + 1) t s
    (hI_le.trans_lt (lt_top_iff_ne_top.mpr hfin)).ne
  simp only [add_sub_cancel_right] at hbound
  exact hbound.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hts hα.le) hC)
    (ENNReal.toReal_mono hfin hI_le) ENNReal.toReal_nonneg
    (mul_nonneg hC (Real.rpow_nonneg hh_nn α)))

/-- Limiting `β → ∞` Hölder piecewise linear interpolation error estimate on `[0, 1]`:
for `α > 0`, `N > 0`, and `h = 1 / N`, `‖x - linearInterp N hN x‖` is at most
`(h ^ α / (2 ^ α - 1)) * sSup {x.modulusOfContinuity σ / σ ^ α : 0 < σ ≤ h}`. -/
theorem norm_sub_linearInterp_le_holderInfty {α : ℝ} (hα : 0 < α)
    {N : ℕ} (hN : 0 < N) (x : C(unitInterval, ℝ))
    (hbdd : BddAbove ((fun σ ↦ x.modulusOfContinuity σ / σ ^ α) '' Set.Ioc 0 (1 / (N : ℝ)))) :
    ‖x - linearInterp N hN x‖ ≤ ((1 / (N : ℝ)) ^ α / ((2 : ℝ) ^ α - 1)) *
      sSup ((fun σ ↦ x.modulusOfContinuity σ / σ ^ α) '' Set.Ioc 0 (1 / (N : ℝ))) := by
  let h : ℝ := 1 / (N : ℝ); have hh_pos : 0 < h := one_div_pos.mpr (Nat.cast_pos.mpr hN)
  let M : ℝ := sSup ((fun σ ↦ x.modulusOfContinuity σ / σ ^ α) '' Set.Ioc 0 h)
  have hM_nn : 0 ≤ M := (div_nonneg (x.modulusOfContinuity_nonneg h)
    (Real.rpow_pos_of_pos hh_pos α).le).trans (le_csSup hbdd ⟨h, ⟨hh_pos, le_rfl⟩, rfl⟩)
  have h2α : 0 < (2 : ℝ) ^ α - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hα)
  refine norm_sub_linearInterp_le_of_osc hN x
    (mul_nonneg (div_nonneg (Real.rpow_nonneg hh_pos.le α) h2α.le) hM_nn) fun t s hts ↦ ?_
  refine (abs_sub_le_holderInfty_mul x hα M t s
    fun σ hσ ↦ le_csSup hbdd ⟨σ, Set.Ioc_subset_Ioc_right hts hσ, rfl⟩).trans ?_
  gcongr

end HatBasisAndProjection

/-! ### Specializations to `J_{α, β}[0, 1]` and Nonzero-Basepoint Counterexamples -/

section LinearInterpolationJ

private lemma modulusOfContinuity_sub_const {X : Type*} [PseudoMetricSpace X]
    (x : C(X, ℝ)) (c σ : ℝ) :
    (x - ContinuousMap.const X c).modulusOfContinuity σ = x.modulusOfContinuity σ := by
  simp only [ContinuousMap.modulusOfContinuity_def, ContinuousMap.sub_apply,
    ContinuousMap.const_apply, dist_sub_right]

/-- Basepoint-subtracted dyadic supremum bound on `IntegralHolder.IntegralHolderSpace α β`: for
`0 < α < β` (`[IntegralHolder.IsIntegralHolderExponent α β]`),
`‖x - x(0)‖_∞ ≤ holderDyadicConst α β * integralHolderSemiNorm α β x`. -/
theorem norm_sub_const_zero_le_holderDyadic {α β : ℝ}
    [IntegralHolder.IsIntegralHolderExponent α β] (hαβ : α < β)
    (x : IntegralHolder.IntegralHolderSpace α β) :
    ‖x.toContinuousMap - ContinuousMap.const unitInterval (x 0)‖ ≤
      holderDyadicConst α β *
        IntegralHolder.integralHolderSemiNorm α β x.toContinuousMap := by
  have hα : 0 < α := IntegralHolder.IsIntegralHolderExponent.alpha_pos (α := α) (β := β)
  let y : C(unitInterval, ℝ) := x.toContinuousMap - ContinuousMap.const unitInterval (x 0)
  have hy0 : y ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0 := by
    change x.toContinuousMap 0 - x 0 = 0; simp
  have hfunc : ∫⁻ σ in Set.Ioc (0 : ℝ) 1,
      ENNReal.ofReal (σ ^ (-(β + 1)) * (y.modulusOfContinuity σ) ^ (β / α)) =
        IntegralHolder.integralHolderFunctional α β x.toContinuousMap 1 := by
    rw [IntegralHolder.integralHolderFunctional_def, IntegralHolder.integralHolderFunctionalOn_def]
    dsimp only [y]
    simp_rw [modulusOfContinuity_sub_const x.toContinuousMap (x 0)]
  have hfin : ∫⁻ σ in Set.Ioc (0 : ℝ) 1,
      ENNReal.ofReal (σ ^ (-(β + 1)) * (y.modulusOfContinuity σ) ^ (β / α)) ≠ ⊤ := by
    rw [hfunc]; exact (IntegralHolder.memIntegralHolder_iff α β _).mp x.mem
  have hb := norm_le_holderDyadic_of_eval_zero zero_lt_one y hα hαβ hy0 hfin
  rwa [Real.one_rpow, mul_one, hfunc, ← IntegralHolder.integralHolderSemiNorm_def] at hb

/-- Basepoint-adjusted dyadic `L∞` embedding bound on `IntegralHolder.IntegralHolderSpace α β`
(`0 < α < β`): `‖x‖_∞ ≤ |x 0| + holderDyadicConst α β * integralHolderSemiNorm α β x`. -/
theorem norm_toContinuousMap_le_add_holderDyadic {α β : ℝ}
    [IntegralHolder.IsIntegralHolderExponent α β] (hαβ : α < β)
    (x : IntegralHolder.IntegralHolderSpace α β) :
    ‖x.toContinuousMap‖ ≤
      |x 0| + holderDyadicConst α β *
        IntegralHolder.integralHolderSemiNorm α β x.toContinuousMap := by
  have htri : ‖x.toContinuousMap‖ ≤ ‖ContinuousMap.const unitInterval (x 0)‖ +
      ‖x.toContinuousMap - ContinuousMap.const unitInterval (x 0)‖ := by
    simpa only [add_sub_cancel] using norm_add_le (ContinuousMap.const unitInterval (x 0))
      (x.toContinuousMap - ContinuousMap.const unitInterval (x 0))
  have hconst : ‖ContinuousMap.const unitInterval (x 0)‖ ≤ |x 0| :=
    (ContinuousMap.norm_le _ (abs_nonneg _)).mpr fun _ ↦ by simp
  exact htri.trans (add_le_add hconst (norm_sub_const_zero_le_holderDyadic hαβ x))

/-- Dyadic `L∞` bound on `IntegralHolder.IntegralHolderSpace α β` (`0 < α < β`) for functions
vanishing at `0`: `‖x.toContinuousMap‖ ≤ holderDyadicConst α β * ‖x‖`. -/
theorem norm_le_holderDyadic_of_apply_zero {α β : ℝ}
    [IntegralHolder.IsIntegralHolderExponent α β] (hαβ : α < β)
    (x : IntegralHolder.IntegralHolderSpace α β) (hx0 : x 0 = 0) :
    ‖x.toContinuousMap‖ ≤ holderDyadicConst α β * ‖x‖ := by
  rw [IntegralHolder.IntegralHolderSpace.norm_def, hx0, abs_zero, zero_add]
  simpa only [hx0, abs_zero, zero_add] using norm_toContinuousMap_le_add_holderDyadic hαβ x

/-- Subcritical (`0 < α < β`) uniform-grid piecewise linear interpolation error bound on
`IntegralHolder.IntegralHolderSpace α β` (`0 < N`), controlled by
`holderDyadicConst α β * (1 / N) ^ α` times the `(α / β)`-power of `j_{α, β}(x, [0, 1 / N])`. -/
theorem norm_sub_linearInterp_integralHolderSpace_le {α β : ℝ}
    [IntegralHolder.IsIntegralHolderExponent α β] (hαβ : α < β) {N : ℕ} (hN : 0 < N)
    (x : IntegralHolder.IntegralHolderSpace α β) :
    ‖x.toContinuousMap - linearInterp N hN x.toContinuousMap‖ ≤
      holderDyadicConst α β * (1 / (N : ℝ)) ^ α *
        ((IntegralHolder.integralHolderFunctional α β x.toContinuousMap
          (1 / (N : ℝ))).toReal) ^ (α / β) := by
  have hα : 0 < α := IntegralHolder.IsIntegralHolderExponent.alpha_pos (α := α) (β := β)
  have hh_le : 1 / (N : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hN : (1 : ℝ) ≤ N) (Nat.cast_nonneg N)
  have hmono := IntegralHolder.integralHolderFunctional_mono α β x.toContinuousMap hh_le
  have hfin : IntegralHolder.integralHolderFunctional α β x.toContinuousMap (1 / (N : ℝ)) ≠ ⊤ :=
    (hmono.trans_lt ((IntegralHolder.memIntegralHolder_iff α β _).mp x.mem).lt_top).ne
  rw [IntegralHolder.integralHolderFunctional_def,
    IntegralHolder.integralHolderFunctionalOn_def] at hfin ⊢
  exact norm_sub_linearInterp_le hα hαβ hN x.toContinuousMap hfin

/-- Boundary (`α = β`, `0 < α`) uniform-grid piecewise linear interpolation error bound on
`IntegralHolder.IntegralHolderSpace α α` (`0 < N`), controlled by
`(α / (2 ^ α - 1)) * (1 / N) ^ α` times `j_{α, α}(x, [0, 1 / N])`. -/
theorem norm_sub_linearInterp_integralHolderSpace_eq_le {α : ℝ} (hα : 0 < α)
    {N : ℕ} (hN : 0 < N) (x : IntegralHolder.IntegralHolderSpace α α) :
    ‖x.toContinuousMap - linearInterp N hN x.toContinuousMap‖ ≤
      (α / ((2 : ℝ) ^ α - 1)) * (1 / (N : ℝ)) ^ α *
        (IntegralHolder.integralHolderFunctional α α x.toContinuousMap (1 / (N : ℝ))).toReal := by
  have hh_le : 1 / (N : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hN : (1 : ℝ) ≤ N) (Nat.cast_nonneg N)
  have hmono := IntegralHolder.integralHolderFunctional_mono α α x.toContinuousMap hh_le
  have hfin : IntegralHolder.integralHolderFunctional α α x.toContinuousMap (1 / (N : ℝ)) ≠ ⊤ :=
    (hmono.trans_lt ((IntegralHolder.memIntegralHolder_iff α α _).mp x.mem).lt_top).ne
  have hcongr : ∫⁻ σ in Set.Ioc 0 (1 / (N : ℝ)),
      ENNReal.ofReal (σ ^ (-(α + 1)) * (x.toContinuousMap.modulusOfContinuity σ) ^ (α / α)) =
      ∫⁻ σ in Set.Ioc 0 (1 / (N : ℝ)),
        ENNReal.ofReal (σ ^ (-(α + 1)) * x.toContinuousMap.modulusOfContinuity σ) := by
    simp_rw [div_self hα.ne', Real.rpow_one]
  rw [IntegralHolder.integralHolderFunctional_def,
    IntegralHolder.integralHolderFunctionalOn_def, hcongr] at hfin ⊢
  exact norm_sub_linearInterp_le_delta_one hα hN x.toContinuousMap hfin

/-- Explicit `O((1 / N) ^ γ)` piecewise linear interpolation error bound via `J_{α, β}[0, 1]` for a
`γ`-Hölder continuous function `x : C(unitInterval, ℝ)` when `0 < α < γ` and `α < β`. -/
theorem norm_sub_linearInterp_le_of_holder {α β γ L : ℝ} (hα : 0 < α) (hαγ : α < γ)
    (hαβ : α < β) (hL : 0 ≤ L) {N : ℕ} (hN : 0 < N) (x : C(unitInterval, ℝ))
    (hx : ∀ σ ∈ Set.Ioc (0 : ℝ) 1, x.modulusOfContinuity σ ≤ L * σ ^ γ) :
    ‖x - linearInterp N hN x‖ ≤
      L * ((2 : ℝ) ^ β - 1) ^ (-(α / β)) *
        (1 - (2 : ℝ) ^ (-(β / (β / α - 1)))) ^ (-((β - α) / β)) *
        (γ / α - 1) ^ (-(α / β)) * (1 / (N : ℝ)) ^ γ := by
  have hβ : 0 < β := hα.trans hαβ; have hβα : 0 < β / α := div_pos hβ hα
  let h : ℝ := 1 / (N : ℝ); have hh_pos : 0 < h := one_div_pos.mpr (Nat.cast_pos.mpr hN)
  have hh_le : h ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hN : (1 : ℝ) ≤ N) (Nat.cast_nonneg N)
  let d : ℝ := γ / α - 1; have hd_pos : 0 < d := sub_pos.mpr ((one_lt_div hα).mpr hαγ)
  let q : ℝ := β * d; have hq_pos : 0 < q := mul_pos hβ hd_pos
  have hr_gt : -1 < q - 1 := by linarith
  have hdom : ∫⁻ σ in Set.Ioc 0 h,
      ENNReal.ofReal (σ ^ (-(β + 1)) * (x.modulusOfContinuity σ) ^ (β / α)) ≤
        ENNReal.ofReal (L ^ (β / α) * (h ^ q / q)) := by
    have hint_eq : ∫⁻ σ in Set.Ioc 0 h, ENNReal.ofReal (L ^ (β / α) * σ ^ (q - 1)) =
        ENNReal.ofReal (L ^ (β / α) * (h ^ q / q)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hh_pos.le).mp
          ((intervalIntegral.intervalIntegrable_rpow' hr_gt).const_mul _))
        ((ae_restrict_mem measurableSet_Ioc).mono fun σ hσ ↦
          mul_nonneg (Real.rpow_nonneg hL _) (Real.rpow_nonneg hσ.1.le _)),
        ← intervalIntegral.integral_of_le hh_pos.le, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl hr_gt), show q - 1 + 1 = q by ring, Real.zero_rpow hq_pos.ne',
        sub_zero]
    rw [← hint_eq]
    refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun σ hσ ↦
      ENNReal.ofReal_le_ofReal ?_)
    have hpow : (x.modulusOfContinuity σ) ^ (β / α) ≤ L ^ (β / α) * σ ^ (γ * (β / α)) :=
      (Real.rpow_le_rpow (x.modulusOfContinuity_nonneg σ) (hx σ ⟨hσ.1, hσ.2.trans hh_le⟩)
        hβα.le).trans_eq (by rw [Real.mul_rpow hL (Real.rpow_nonneg hσ.1.le _),
          ← Real.rpow_mul hσ.1.le])
    refine (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hσ.1.le _)).trans_eq ?_
    rw [← mul_assoc, mul_comm (σ ^ (-(β + 1))), mul_assoc, ← Real.rpow_add hσ.1]
    congr 2; dsimp only [q, d]; field_simp [hα.ne']; ring
  have hfin : ∫⁻ σ in Set.Ioc 0 h,
      ENNReal.ofReal (σ ^ (-(β + 1)) * (x.modulusOfContinuity σ) ^ (β / α)) ≠ ⊤ :=
    (hdom.trans_lt ENNReal.ofReal_lt_top).ne
  have htoReal : (∫⁻ σ in Set.Ioc 0 h,
      ENNReal.ofReal (σ ^ (-(β + 1)) * (x.modulusOfContinuity σ) ^ (β / α))).toReal ≤
        L ^ (β / α) * (h ^ q / q) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hdom).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hL _)
        (div_nonneg (Real.rpow_nonneg hh_pos.le _) hq_pos.le)))
  have hrpow := Real.rpow_le_rpow ENNReal.toReal_nonneg htoReal (div_pos hα hβ).le
  have hpref_nn : 0 ≤ holderDyadicConst α β * h ^ α :=
    mul_nonneg (holderDyadicConst_pos hα hαβ).le (Real.rpow_nonneg hh_pos.le α)
  refine ((norm_sub_linearInterp_le hα hαβ hN x hfin).trans
    (mul_le_mul_of_nonneg_left hrpow hpref_nn)).trans_eq ?_
  have h2β_pos : 0 < (2 : ℝ) ^ β - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hβ)
  have hL_pow : (L ^ (β / α)) ^ (α / β) = L := by
    rw [← Real.rpow_mul hL, show (β / α) * (α / β) = 1 by field_simp [hα.ne', hβ.ne'],
      Real.rpow_one]
  have hh_pow : h ^ α * (h ^ q) ^ (α / β) = h ^ γ := by
    rw [← Real.rpow_mul hh_pos.le, ← Real.rpow_add hh_pos]
    congr 1; dsimp only [q, d]; field_simp [hα.ne', hβ.ne']; ring
  have hdiv_pow : (β / ((2 : ℝ) ^ β - 1)) ^ (α / β) * (q⁻¹) ^ (α / β) =
      ((2 : ℝ) ^ β - 1) ^ (-(α / β)) * d ^ (-(α / β)) := by
    rw [div_eq_mul_inv, Real.mul_rpow hβ.le (inv_nonneg.mpr h2β_pos.le),
      Real.inv_rpow h2β_pos.le, ← Real.rpow_neg h2β_pos.le,
      Real.inv_rpow hq_pos.le, ← Real.rpow_neg hq_pos.le,
      show q ^ (-(α / β)) = β ^ (-(α / β)) * d ^ (-(α / β)) from Real.mul_rpow hβ.le hd_pos.le,
      mul_comm (β ^ (α / β)), mul_assoc, ← mul_assoc (β ^ (α / β)),
      ← Real.rpow_add hβ, add_neg_cancel, Real.rpow_zero, one_mul]
  rw [Real.mul_rpow (Real.rpow_nonneg hL _) (div_nonneg (Real.rpow_nonneg hh_pos.le _) hq_pos.le),
    hL_pow, div_eq_mul_inv (h ^ q) q,
    Real.mul_rpow (Real.rpow_nonneg hh_pos.le _) (inv_nonneg.mpr hq_pos.le), holderDyadicConst_def]
  calc (β / ((2 : ℝ) ^ β - 1)) ^ (α / β) *
        (1 - (2 : ℝ) ^ (-(β / (β / α - 1)))) ^ (-((β - α) / β)) * h ^ α *
          (L * ((h ^ q) ^ (α / β) * (q⁻¹) ^ (α / β)))
      = L * ((β / ((2 : ℝ) ^ β - 1)) ^ (α / β) * (q⁻¹) ^ (α / β)) *
          (1 - (2 : ℝ) ^ (-(β / (β / α - 1)))) ^ (-((β - α) / β)) *
          (h ^ α * (h ^ q) ^ (α / β)) := by ring
    _ = L * ((2 : ℝ) ^ β - 1) ^ (-(α / β)) *
          (1 - (2 : ℝ) ^ (-(β / (β / α - 1)))) ^ (-((β - α) / β)) *
          d ^ (-(α / β)) * h ^ γ := by rw [hdiv_pow, hh_pow]; ring

/-- Nonzero-basepoint counterexample for the dyadic oscillation bound on `[0, 1]`: `x ≡ 1` has
`‖x‖ = 1` and `x.modulusOfContinuity ≡ 0`, while `dyadicConst γ δ > 0` for `γ, δ > 1`, so the
unshifted right-hand side vanishes under both `(0, 1]` and `0..1` integration. -/
theorem counterexample_lem2_nonzero_basepoint {γ δ : ℝ} (hγ : 1 < γ) (hδ : 1 < δ) :
    let x : C(Set.Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const (Set.Icc (0 : ℝ) 1) 1
    ‖x‖ = 1 ∧
      0 < dyadicConst γ δ ∧
      (∀ σ : ℝ, x.modulusOfContinuity σ = 0) ∧
      ¬ (‖x‖ ≤ dyadicConst γ δ * ((1 : ℝ) - 0) ^ ((γ - 1) / δ) *
        (∫⁻ σ in Set.Ioc (0 : ℝ) (1 - 0),
          ENNReal.ofReal (σ ^ (-γ) * (x.modulusOfContinuity σ) ^ δ)).toReal ^ (1 / δ)) ∧
      ¬ (‖x‖ ≤ dyadicConst γ δ * ((1 : ℝ) - 0) ^ ((γ - 1) / δ) *
        (∫ σ in (0 : ℝ)..1, σ ^ (-γ) * (x.modulusOfContinuity σ) ^ δ) ^ (1 / δ)) := by
  intro x
  have hδ0 : 0 < δ := zero_lt_one.trans hδ
  have hx_norm : ‖x‖ = 1 :=
    le_antisymm ((x.norm_le zero_le_one).mpr fun _ ↦ by simp [x])
      (by simpa only [x, ContinuousMap.const_apply, Real.norm_eq_abs, abs_one] using
        x.norm_coe_le_norm ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩)
  have hx_mod : ∀ σ : ℝ, x.modulusOfContinuity σ = 0 :=
    ContinuousMap.modulusOfContinuity_const (T := Set.Icc (0 : ℝ) 1) (1 : ℝ)
  refine ⟨hx_norm, dyadicConst_pos hγ hδ, hx_mod, ?_, ?_⟩ <;>
    rw [hx_norm] <;> simp_rw [hx_mod] <;>
    simp [Real.zero_rpow hδ0.ne', Real.zero_rpow (inv_ne_zero hδ0.ne')]

/-- Nonzero-basepoint counterexample on `[0, 1 / 4]` (`T = 1 / 4`, `α = 1 / 2`, `β = 1`): for the
constant function `x ≡ 1`, `‖x‖ = 1` while `holderDyadicConst (1 / 2) 1 * (1 / 4) ^ (1 / 2) < 1`,
refuting both the finite-`β` bound `‖x‖ ≤ holderDyadicConst α β * T ^ α * ‖x‖_{α, β}` (whether
`‖x‖_{α, β}` is the seminorm or includes `|x(0)|`) and the `β = ∞` bound
`‖x‖ ≤ (T ^ α / (2 ^ α - 1)) * sSup {x.modulusOfContinuity σ / σ ^ α : 0 < σ ≤ T}`. -/
theorem counterexample_cor1_nonzero_basepoint :
    let T : ℝ := 1 / 4; let α : ℝ := 1 / 2; let β : ℝ := 1
    let x : C(Set.Icc (0 : ℝ) T, ℝ) := ContinuousMap.const (Set.Icc (0 : ℝ) T) 1
    let semi : ℝ := (IntegralHolder.integralHolderFunctionalOn α β x T).toReal ^ (α / β)
    let semiInfty : ℝ := sSup ((fun σ ↦ x.modulusOfContinuity σ / σ ^ α) '' Set.Ioc 0 T)
    ‖x‖ = 1 ∧ semi = 0 ∧ semiInfty = 0 ∧
      ¬ (‖x‖ ≤ holderDyadicConst α β * T ^ α * semi) ∧
      ¬ (‖x‖ ≤ holderDyadicConst α β * T ^ α *
        (|x ⟨0, Set.left_mem_Icc.mpr (by norm_num)⟩| + semi)) ∧
      ¬ (‖x‖ ≤ (T ^ α / ((2 : ℝ) ^ α - 1)) * semiInfty) := by
  dsimp only
  let x : C(Set.Icc (0 : ℝ) (1 / 4), ℝ) := ContinuousMap.const (Set.Icc (0 : ℝ) (1 / 4)) 1
  have hx_norm : ‖x‖ = 1 := le_antisymm ((x.norm_le zero_le_one).mpr fun _ ↦ by simp [x])
    (by simpa only [x, ContinuousMap.const_apply, Real.norm_eq_abs, abs_one] using
      x.norm_coe_le_norm ⟨0, Set.left_mem_Icc.mpr (by norm_num)⟩)
  have hx_mod : ∀ σ : ℝ, x.modulusOfContinuity σ = 0 :=
    ContinuousMap.modulusOfContinuity_const (T := Set.Icc (0 : ℝ) (1 / 4)) (1 : ℝ)
  have hsemi : (IntegralHolder.integralHolderFunctionalOn (1 / 2) 1 x (1 / 4)).toReal ^
      ((1 / 2 : ℝ) / 1) = 0 := by
    rw [IntegralHolder.integralHolderFunctionalOn_def]; simp_rw [hx_mod]; simp
  have hsemiInfty :
      sSup ((fun σ ↦ x.modulusOfContinuity σ / σ ^ (1 / 2 : ℝ)) '' Set.Ioc 0 (1 / 4)) = 0 := by
    have himg : ((fun σ ↦ x.modulusOfContinuity σ / σ ^ (1 / 2 : ℝ)) '' Set.Ioc 0 (1 / 4)) =
        {(0 : ℝ)} := by
      ext y; simp only [Set.mem_image, hx_mod, zero_div, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨1 / 4, ⟨by norm_num, le_rfl⟩, hy.symm⟩⟩
    rw [himg, csSup_singleton]
  have hconst_lt : holderDyadicConst (1 / 2) 1 * (1 / 4 : ℝ) ^ (1 / 2 : ℝ) < 1 := by
    rw [holderDyadicConst_def]
    have h1 : ((1 : ℝ) / ((2 : ℝ) ^ (1 : ℝ) - 1)) ^ ((1 / 2 : ℝ) / 1) = 1 := by norm_num
    have h2 : (1 - (2 : ℝ) ^ (-((1 : ℝ) / ((1 : ℝ) / (1 / 2 : ℝ) - 1)))) ^
        (-(((1 : ℝ) - 1 / 2) / 1)) = (2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show -((1 : ℝ) / ((1 : ℝ) / (1 / 2 : ℝ) - 1)) = -1 by norm_num,
        show -(((1 : ℝ) - 1 / 2) / 1) = -(1 / 2 : ℝ) by norm_num,
        show 1 - (2 : ℝ) ^ (-1 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
        Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg]
    have h3 : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by
      rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℝ))⁻¹ by norm_num, Real.inv_rpow (by positivity),
        ← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two]; norm_num
    rw [h1, one_mul, h2, h3, ← Real.rpow_add zero_lt_two,
      show (1 / 2 : ℝ) + -1 = -(1 / 2 : ℝ) by norm_num]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  refine ⟨hx_norm, hsemi, hsemiInfty, by rw [hx_norm, hsemi, mul_zero]; norm_num, ?_,
    by rw [hx_norm, hsemiInfty, mul_zero]; norm_num⟩
  have hx0 : |x ⟨0, Set.left_mem_Icc.mpr (by norm_num)⟩| = 1 := by simp [x]
  rw [hx_norm, hsemi, add_zero, hx0, mul_one]; exact not_le.mpr hconst_lt

end LinearInterpolationJ

end Papers.arxiv_2510_05801
