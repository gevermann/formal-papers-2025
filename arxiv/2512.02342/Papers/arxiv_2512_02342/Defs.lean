module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Oikonomou and Nicolas Loizou,
   "Safeguarded Stochastic Polyak Step Sizes for Non-smooth Optimization: Robust Performance
   Without Small (Sub)Gradients", arXiv:2512.02342v3 (2026-06-02 revision),
   https://arxiv.org/abs/2512.02342. Original paper copyright (c) 2025-2026 Dimitris Oikonomou
   and Nicolas Loizou, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Safeguarded Stochastic Polyak Step Sizes: Definitions and Algebraic Identities

This module formalizes the core optimization problem, variance quantities, step-size rules,
algorithmic recursions, clipping equivalence, heavy-ball momentum equivalence, and exponential
moving-average safeguard smoothing from Dimitris Oikonomou and Nicolas Loizou,
*"Safeguarded Stochastic Polyak Step Sizes for Non-smooth Optimization: Robust Performance
Without Small (Sub)Gradients"*, `arXiv:2512.02342v3` (2026-06-02 revision).

Reusing `Optimization.hilbertSubdiff` and `Optimization.subgradBregmanDiv` from
`PaperLib.Optimization.FirstOrder.BregmanIteration`, we formalize:

1. **Empirical risk, average subgradients, and Cesàro averages**: finite-sum objective
   `empiricalRisk`, uniform subgradient average `avgSubgrad`, iterate Cesàro average `iterateAvg`,
   Jensen inequality for `iterateAvg`, global subgradient norm bounds under Lipschitz continuity,
   and measurable/global subgradient selection on `EuclideanSpace ℝ (Fin d)`.
2. **SPS variance measures**: root-mean-square optimal residual `spsVariance` and mean optimal
   residual `classicalSpsVariance`, together with Jensen comparison and interpolation vanishing
   characterization.
3. **Safeguarded SPS and Clipped SSM**: `spsSafeStepsize`, `spsSafeStep`, pathwise and stochastic
   recursions `spsSafePathIter` and `spsSafeIter`, gradient clipping `gradClip`, `clippedSsmStep`,
   `clippedSpsStepsize`, `clippedSpsPathIter`, `clippedSpsIter`, and the algebraic equivalence
   between safeguarded SPS with `M = c ^ 2` and adaptive clipped SSM.
4. **Safeguarded Iterate Moving Average (IMA) and Stochastic Heavy Ball (SHB)**:
   `imaSpsSafeStepsize`, `imaPathX`, `imaPathXPrev`, `imaPathZ`, `imaIterX`, `imaIterXPrev`,
   `imaIterZ`, the two-sequence invariant `z^t = x^t + λ_t (x^t - x^{t-1})`, reduction to
   safeguarded SSM when `λ = 0`, the repaired SHB momentum identity, and a concrete counterexample
   to the transposed momentum-factor relation printed in Section 1.
5. **Exponential moving-average safeguard smoothing**: coupled iterate-and-safeguard sequences
   `spsSmoothSafePathIter`, `smoothSafeguard`, `spsSmoothSafeIter`, and `smoothSafeguardIter`,
   together with nonnegativity and `G ^ 2` upper bounds.

## Main declarations

- **Empirical risk & subgradients**: `Papers.arxiv_2512_02342.empiricalRisk`,
  `Papers.arxiv_2512_02342.avgSubgrad`, `Papers.arxiv_2512_02342.iterateAvg`,
  `Papers.arxiv_2512_02342.convexOn_empiricalRisk`,
  `Papers.arxiv_2512_02342.convexOn_univ_empiricalRisk`,
  `Papers.arxiv_2512_02342.empiricalRisk_iterateAvg_le`,
  `Papers.arxiv_2512_02342.abs_empiricalRisk_sub_le`,
  `Papers.arxiv_2512_02342.avgSubgrad_mem_hilbertSubdiff`,
  `Papers.arxiv_2512_02342.avg_subgradBregmanDiv_eq`,
  `Papers.arxiv_2512_02342.norm_sq_le_of_mem_hilbertSubdiff_of_lip`,
  `Papers.arxiv_2512_02342.norm_le_of_mem_hilbertSubdiff_of_lip`,
  `Papers.arxiv_2512_02342.exists_hilbertSubdiff_selection`.
- **Variance measures**: `Papers.arxiv_2512_02342.spsVariance`,
  `Papers.arxiv_2512_02342.classicalSpsVariance`,
  `Papers.arxiv_2512_02342.spsVariance_nonneg`,
  `Papers.arxiv_2512_02342.sq_spsVariance`,
  `Papers.arxiv_2512_02342.classicalSpsVariance_le_spsVariance`,
  `Papers.arxiv_2512_02342.spsVariance_eq_zero_iff`.
- **Safeguarded SPS & Clipped SSM**: `Papers.arxiv_2512_02342.spsSafeStepsize`,
  `Papers.arxiv_2512_02342.spsSafeStepsize_zero_M`,
  `Papers.arxiv_2512_02342.spsSafeStepsize_nonneg`,
  `Papers.arxiv_2512_02342.spsSafeStepsize_pos_iff`,
  `Papers.arxiv_2512_02342.strictMono_spsSafeStepsize_of_pos`,
  `Papers.arxiv_2512_02342.spsSafeStep`, `Papers.arxiv_2512_02342.spsSafePathIter`,
  `Papers.arxiv_2512_02342.spsSafePathIter_congr`,
  `Papers.arxiv_2512_02342.spsSafeIter`, `Papers.arxiv_2512_02342.gradClip`,
  `Papers.arxiv_2512_02342.gradClip_of_norm_le`,
  `Papers.arxiv_2512_02342.gradClip_of_lt_norm`,
  `Papers.arxiv_2512_02342.norm_gradClip_eq_of_lt_norm`,
  `Papers.arxiv_2512_02342.norm_gradClip_le`,
  `Papers.arxiv_2512_02342.clippedSsmStep`,
  `Papers.arxiv_2512_02342.clippedSpsStepsize`,
  `Papers.arxiv_2512_02342.clippedSpsPathIter`,
  `Papers.arxiv_2512_02342.clippedSpsIter`,
  `Papers.arxiv_2512_02342.spsSafeStep_eq_clippedSsmStep`,
  `Papers.arxiv_2512_02342.spsSafePathIter_eq_clippedSpsPathIter`,
  `Papers.arxiv_2512_02342.spsSafeIter_eq_clippedSpsIter`.
- **Safeguarded IMA & SHB equivalence**: `Papers.arxiv_2512_02342.imaSpsSafeStepsize`,
  `Papers.arxiv_2512_02342.imaSpsSafeStepsize_zero_M`,
  `Papers.arxiv_2512_02342.imaSpsSafeStepsize_nonneg`,
  `Papers.arxiv_2512_02342.imaSpsSafeStepsize_zero_lam`,
  `Papers.arxiv_2512_02342.imaPathX`, `Papers.arxiv_2512_02342.imaPathXPrev`,
  `Papers.arxiv_2512_02342.imaPathZ`, `Papers.arxiv_2512_02342.imaIterX`,
  `Papers.arxiv_2512_02342.imaIterXPrev`, `Papers.arxiv_2512_02342.imaIterZ`,
  `Papers.arxiv_2512_02342.imaPathZ_eq_add_smul_sub`,
  `Papers.arxiv_2512_02342.imaIterZ_eq_add_smul_sub`,
  `Papers.arxiv_2512_02342.imaPathX_zero_lam_eq`,
  `Papers.arxiv_2512_02342.imaPathZ_zero_lam_eq`,
  `Papers.arxiv_2512_02342.imaIterX_zero_lam_eq`,
  `Papers.arxiv_2512_02342.imaPathX_succ_eq_shb`,
  `Papers.arxiv_2512_02342.imaIterX_succ_eq_shb`,
  `Papers.arxiv_2512_02342.not_ima_shb_printed_beta_rel`.
- **Smoothed safeguard**: `Papers.arxiv_2512_02342.spsSmoothSafePathIter`,
  `Papers.arxiv_2512_02342.smoothSafeguard`,
  `Papers.arxiv_2512_02342.spsSmoothSafeIter`,
  `Papers.arxiv_2512_02342.smoothSafeguardIter`,
  `Papers.arxiv_2512_02342.smoothSafeguard_nonneg`,
  `Papers.arxiv_2512_02342.smoothSafeguard_le_sq`.

## Source correspondence

- `\label{eq:main-problem}` (Section 1, lines 107–112): `empiricalRisk`, `avgSubgrad`, `iterateAvg`,
  `convexOn_empiricalRisk`, `empiricalRisk_iterateAvg_le`, `abs_empiricalRisk_sub_le`,
  `avgSubgrad_mem_hilbertSubdiff`, `avg_subgradBregmanDiv_eq`,
  `norm_sq_le_of_mem_hilbertSubdiff_of_lip`, `exists_hilbertSubdiff_selection`.
- `\label{eq:ssm}`, `\label{eq:sgd-sps-M}` (Sections 1 & 2, lines 116–121, 200–205, 271, 323):
  `spsSafeStepsize`, `spsSafeStepsize_zero_M`, `strictMono_spsSafeStepsize_of_pos`, `spsSafeStep`,
  `spsSafePathIter`, `spsSafeIter`.
- `\label{eq:ima}`, `\label{eq:ima-sps-M}` (Sections 1 & 2, lines 123–129, 210–216):
  `imaSpsSafeStepsize`, `imaPathX`, `imaPathXPrev`, `imaPathZ`, `imaIterX`, `imaIterXPrev`,
  `imaIterZ`, `imaPathZ_eq_add_smul_sub`, `imaIterZ_eq_add_smul_sub`, `imaPathX_zero_lam_eq`,
  `imaPathZ_zero_lam_eq`, `imaIterX_zero_lam_eq`, `imaPathX_succ_eq_shb`, `imaIterX_succ_eq_shb`.
- `\label{eq:clipped-ssm}`, `\label{prop:clip-equiv}` (Section 2.3 & Appendix B.1, lines 274–292,
  536–566): `gradClip`, `clippedSsmStep`, `clippedSpsStepsize`, `clippedSpsPathIter`,
  `clippedSpsIter`, `spsSafeStep_eq_clippedSsmStep`, `spsSafePathIter_eq_clippedSpsPathIter`,
  `spsSafeIter_eq_clippedSpsIter`.
- `\label{eq:variance}` (Section 3, lines 302–308): `spsVariance`, `classicalSpsVariance`,
  `classicalSpsVariance_le_spsVariance`, `spsVariance_eq_zero_iff`.
- `\label{sec:smoothing_trick}` (Appendix E, lines 995–1005): `spsSmoothSafePathIter`,
  `smoothSafeguard`, `smoothSafeguard_nonneg`, `smoothSafeguard_le_sq`.

## Formalization notes

- **Section 1, line 129 vs. Section 4.1, lines 447 & 450 (IMA–SHB momentum relation)**:
  In `arXiv:2512.02342v3` (2026-06-02 revision), line 129 writes the equivalence between `(IMA)`
  and Stochastic Heavy Ball `x^{t+1} = x^t - γ̂_t g_i^t + β_t (x^t - x^{t-1})` with the factor
  relation `1 + λ_{t+1} = λ_t β_t` and `η_t = (1 + λ_{t+1}) γ̂_t`. Eliminating
  `z^t = x^t + λ_t (x^t - x^{t-1})` from `(IMA)` yields the transposed relation
  `λ_t = (1 + λ_{t+1}) β_t`, i.e. `β_t = λ_t / (1 + λ_{t+1})` (`imaPathX_succ_eq_shb`), which
  matches Section 4.1 (lines 447 & 450) where `λ_t = 9` corresponds to `β = 0.9 = 9 / (1 + 9)`.
  Under the printed relation `1 + λ_{t+1} = λ_t β_t`, `λ_t = 9` instead forces `β_t = 10 / 9` and
  fails to match the `(IMA)` iterate (`not_ima_shb_printed_beta_rel`).
-/

public section

namespace Papers.arxiv_2512_02342

open Optimization
open scoped InnerProductSpace

/-! ### Empirical risk, average subgradients, and Cesàro averages -/

section EmpiricalRiskDefs

/-- Finite-sum empirical risk `f(x) = (∑ i : Fin n, f i x) / n` of `n` component functions
`f : Fin n → H → ℝ`. -/
noncomputable def empiricalRisk {H : Type*} {n : ℕ} (f : Fin n → H → ℝ) (x : H) : ℝ :=
  (∑ i : Fin n, f i x) / n

theorem empiricalRisk_def {H : Type*} {n : ℕ} (f : Fin n → H → ℝ) (x : H) :
    empiricalRisk f x = (∑ i : Fin n, f i x) / n := by rfl

@[simp, grind =]
theorem empiricalRisk_zero {H : Type*} (f : Fin 0 → H → ℝ) (x : H) :
    empiricalRisk f x = 0 := by
  simp [empiricalRisk_def]

end EmpiricalRiskDefs

section ModuleOps

variable {H : Type*} [AddCommMonoid H] [Module ℝ H]

/-- Uniform average `(n : ℝ)⁻¹ • ∑ i : Fin n, g i x` of component vector selections
`g : Fin n → H → H` at `x : H`. -/
noncomputable def avgSubgrad {n : ℕ} (g : Fin n → H → H) (x : H) : H :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, g i x

theorem avgSubgrad_def {n : ℕ} (g : Fin n → H → H) (x : H) :
    avgSubgrad g x = (n : ℝ)⁻¹ • ∑ i : Fin n, g i x := by rfl

@[simp, grind =]
theorem avgSubgrad_zero (g : Fin 0 → H → H) (x : H) : avgSubgrad g x = 0 := by
  simp [avgSubgrad_def]

/-- Cesàro average `(T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, x t` of the first `T` iterates of `x`. -/
noncomputable def iterateAvg (x : ℕ → H) (T : ℕ) : H :=
  (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, x t

theorem iterateAvg_def (x : ℕ → H) (T : ℕ) :
    iterateAvg x T = (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, x t := by rfl

@[simp, grind =]
theorem iterateAvg_zero (x : ℕ → H) : iterateAvg x 0 = 0 := by
  simp [iterateAvg_def]

@[simp, grind =]
theorem iterateAvg_one (x : ℕ → H) : iterateAvg x 1 = x 0 := by
  simp [iterateAvg_def]

private lemma convexOn_finset_sum {ι : Type*} {s : Set H} (t : Finset ι) {f : ι → H → ℝ}
    (hs : Convex ℝ s) (hf : ∀ i ∈ t, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s (fun x ↦ ∑ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) hs
  | @insert a u ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a u, f i x) = fun x ↦ f a x + ∑ i ∈ u, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a u)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- If `s` is convex and every component `f i` is convex on `s`, then `empiricalRisk f` is convex
on `s`. -/
theorem convexOn_empiricalRisk {s : Set H} {n : ℕ} {f : Fin n → H → ℝ} (hs : Convex ℝ s)
    (hf : ∀ i, ConvexOn ℝ s (f i)) : ConvexOn ℝ s (empiricalRisk f) := by
  have heq : empiricalRisk f = (n : ℝ)⁻¹ • fun x ↦ ∑ i : Fin n, f i x := by
    ext x; simp [empiricalRisk_def, div_eq_inv_mul]
  rw [heq]
  exact (convexOn_finset_sum Finset.univ hs fun i _ ↦ hf i).smul
    (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- If every component `f i` is globally convex on `Set.univ`, then `empiricalRisk f` is globally
convex on `Set.univ`. -/
theorem convexOn_univ_empiricalRisk {n : ℕ} {f : Fin n → H → ℝ}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) : ConvexOn ℝ Set.univ (empiricalRisk f) :=
  convexOn_empiricalRisk convex_univ hf

private lemma convexOn_univ_iterateAvg_le {F : H → ℝ} (hF : ConvexOn ℝ Set.univ F) (x : ℕ → H) :
    ∀ {T : ℕ}, 0 < T → F (iterateAvg x T) ≤ (∑ t ∈ Finset.range T, F (x t)) / T
  | 0, hT => absurd hT (Nat.lt_irrefl 0)
  | 1, _ => by simp
  | t + 2, _ => by
    set m := t + 1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_pos t)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hcoeff : ((m : ℝ) / ((m : ℝ) + 1)) * (m : ℝ)⁻¹ = ((m + 1 : ℕ) : ℝ)⁻¹ := by
      push_cast; field_simp [hm_pos.ne', hm1_pos.ne']
    have hsplit : iterateAvg x (m + 1) =
        ((m : ℝ) / ((m : ℝ) + 1)) • iterateAvg x m + (1 / ((m : ℝ) + 1)) • x m := by
      rw [iterateAvg_def, iterateAvg_def, Finset.sum_range_succ (n := m), smul_add, smul_smul,
        hcoeff, Nat.cast_add, Nat.cast_one, one_div]
    have hcomb := hF.2 (Set.mem_univ (iterateAvg x m)) (Set.mem_univ (x m))
      (div_nonneg hm_pos.le hm1_pos.le) (div_nonneg zero_le_one hm1_pos.le)
      (by field_simp [hm1_pos.ne'])
    rw [← hsplit, smul_eq_mul, smul_eq_mul] at hcomb
    have ih : F (iterateAvg x m) ≤ (∑ s ∈ Finset.range m, F (x s)) / m :=
      convexOn_univ_iterateAvg_le hF x (Nat.succ_pos t)
    have hstep := mul_le_mul_of_nonneg_left ih (div_nonneg hm_pos.le hm1_pos.le)
    calc F (iterateAvg x (m + 1))
        ≤ ((m : ℝ) / ((m : ℝ) + 1)) * F (iterateAvg x m) + (1 / ((m : ℝ) + 1)) * F (x m) := hcomb
      _ ≤ ((m : ℝ) / ((m : ℝ) + 1)) * ((∑ s ∈ Finset.range m, F (x s)) / m) +
            (1 / ((m : ℝ) + 1)) * F (x m) := by linarith
      _ = (∑ s ∈ Finset.range (m + 1), F (x s)) / (m + 1 : ℕ) := by
          rw [Finset.sum_range_succ (n := m), Nat.cast_add m 1, Nat.cast_one]
          field_simp [hm_pos.ne', hm1_pos.ne']

/-- Jensen's inequality for the Cesàro iterate average `iterateAvg x T` under `empiricalRisk f`. -/
theorem empiricalRisk_iterateAvg_le {n : ℕ} {f : Fin n → H → ℝ}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) (x : ℕ → H) {T : ℕ} (hT : 0 < T) :
    empiricalRisk f (iterateAvg x T) ≤ (∑ t ∈ Finset.range T, empiricalRisk f (x t)) / T :=
  convexOn_univ_iterateAvg_le (convexOn_univ_empiricalRisk hf) x hT

end ModuleOps

section SeminormedRisk

/-- If each component `f i` is `G`-Lipschitz on a seminormed group `H` and `n ≠ 0`, then
`empiricalRisk f` is `G`-Lipschitz. -/
theorem abs_empiricalRisk_sub_le {H : Type*} [SeminormedAddCommGroup H] {n : ℕ} [NeZero n]
    {f : Fin n → H → ℝ} {G : ℝ} (hf : ∀ i x y, |f i x - f i y| ≤ G * ‖x - y‖) (x y : H) :
    |empiricalRisk f x - empiricalRisk f y| ≤ G * ‖x - y‖ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsub : empiricalRisk f x - empiricalRisk f y = (∑ i : Fin n, (f i x - f i y)) / n := by
    simp only [empiricalRisk_def, ← sub_div, Finset.sum_sub_distrib]
  rw [hsub, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
  calc |∑ i : Fin n, (f i x - f i y)|
      ≤ ∑ i : Fin n, |f i x - f i y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, G * ‖x - y‖ := Finset.sum_le_sum fun i _ ↦ hf i x y
    _ = G * ‖x - y‖ * n := by simp [mul_comm]

end SeminormedRisk

section HilbertSubdiffRisk

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `g i x ∈ hilbertSubdiff (f i) x` for every component `i`, then the uniform average
`avgSubgrad g x` belongs to `hilbertSubdiff (empiricalRisk f) x`. -/
theorem avgSubgrad_mem_hilbertSubdiff {n : ℕ} [NeZero n] {f : Fin n → H → ℝ} {g : Fin n → H → H}
    {x : H} (hg : ∀ i, g i x ∈ hilbertSubdiff (f i) x) :
    avgSubgrad g x ∈ hilbertSubdiff (empiricalRisk f) x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [mem_hilbertSubdiff_iff]
  intro y
  rw [empiricalRisk_def, empiricalRisk_def, avgSubgrad_def, real_inner_smul_left, sum_inner,
    ← div_eq_inv_mul, ← add_div, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ ↦ mem_hilbertSubdiff_iff.mp (hg i) y) hn_pos.le

/-- Averaging the component subgradient Bregman divergences over `i : Fin n` yields the Bregman
divergence of `empiricalRisk f` with anchor subgradient `avgSubgrad g v`. -/
theorem avg_subgradBregmanDiv_eq {n : ℕ} [NeZero n] (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (u v : H) :
    (∑ i : Fin n, subgradBregmanDiv (f i) (g i v) u v) / n =
      subgradBregmanDiv (empiricalRisk f) (avgSubgrad g v) u v := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [subgradBregmanDiv_def, empiricalRisk_def, avgSubgrad_def, real_inner_smul_left,
    sum_inner, Finset.sum_sub_distrib]
  field_simp [hn_ne]

/-- Every subgradient `p ∈ hilbertSubdiff f x` of a `G`-Lipschitz function satisfies
`‖p‖ ^ 2 ≤ G ^ 2` (without requiring `0 ≤ G`). -/
theorem norm_sq_le_of_mem_hilbertSubdiff_of_lip {f : H → ℝ} {G : ℝ} {x p : H}
    (hf_lip : ∀ u v, |f u - f v| ≤ G * ‖u - v‖) (hp : p ∈ hilbertSubdiff f x) :
    ‖p‖ ^ 2 ≤ G ^ 2 := by
  rcases (norm_nonneg p).eq_or_lt with hp0 | hp_pos
  · rw [← hp0, zero_pow two_ne_zero]
    exact sq_nonneg G
  · have hsub := mem_hilbertSubdiff_iff.mp hp (x + p)
    rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at hsub
    have hlip := hf_lip (x + p) x
    rw [add_sub_cancel_left] at hlip
    have hbound : ‖p‖ ^ 2 ≤ G * ‖p‖ := by
      linarith [le_abs_self (f (x + p) - f x)]
    have hp_le_G : ‖p‖ ≤ G := by
      nlinarith
    nlinarith

/-- Every subgradient `p ∈ hilbertSubdiff f x` of a `G`-Lipschitz function with `0 ≤ G` satisfies
`‖p‖ ≤ G`. -/
theorem norm_le_of_mem_hilbertSubdiff_of_lip {f : H → ℝ} {G : ℝ} {x p : H}
    (hf_lip : ∀ u v, |f u - f v| ≤ G * ‖u - v‖) (hG : 0 ≤ G) (hp : p ∈ hilbertSubdiff f x) :
    ‖p‖ ≤ G :=
  (abs_le_of_sq_le_sq' (norm_sq_le_of_mem_hilbertSubdiff_of_lip hf_lip hp) hG).2

end HilbertSubdiffRisk

section EuclideanSubdiffSelection

/-- Every finite family of globally convex functions `f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ`
admits a global subgradient selection `g` with `g i x ∈ hilbertSubdiff (f i) x` for all `i, x`. -/
theorem exists_hilbertSubdiff_selection {d n : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) :
    ∃ g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      ∀ i x, g i x ∈ hilbertSubdiff (f i) x := by
  have hex : ∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin d)),
      ∃ p : EuclideanSpace ℝ (Fin d), p ∈ hilbertSubdiff (f i) x := by
    intro i x
    obtain ⟨p, hp⟩ := (hf i).exists_forall_add_inner_le isOpen_univ (Set.mem_univ x)
    refine ⟨p, mem_hilbertSubdiff_iff.mpr fun y ↦ ?_⟩
    rw [real_inner_comm]
    exact hp y (Set.mem_univ y)
  choose g hg using hex
  exact ⟨g, hg⟩

end EuclideanSubdiffSelection

/-! ### Variance measures -/

section Variance

/-- Root-mean-square optimal function-value residual
`√((∑ i : Fin n, (f i xStar - ℓ i) ^ 2) / n)` at `xStar` relative to component lower bounds `ℓ`
(denoted `σ²` in `arXiv:2512.02342`). -/
noncomputable def spsVariance {H : Type*} {n : ℕ} (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (xStar : H) : ℝ :=
  Real.sqrt ((∑ i : Fin n, (f i xStar - ℓ i) ^ 2) / n)

theorem spsVariance_def {H : Type*} {n : ℕ} (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ) (xStar : H) :
    spsVariance f ℓ xStar = Real.sqrt ((∑ i : Fin n, (f i xStar - ℓ i) ^ 2) / n) := by rfl

/-- Classical SPS variance `(∑ i : Fin n, (f i xStar - ℓ i)) / n` at `xStar` relative to component
lower bounds `ℓ` (denoted `σ̂²` in `arXiv:2512.02342`). -/
noncomputable def classicalSpsVariance {H : Type*} {n : ℕ} (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (xStar : H) : ℝ :=
  (∑ i : Fin n, (f i xStar - ℓ i)) / n

theorem classicalSpsVariance_def {H : Type*} {n : ℕ} (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (xStar : H) :
    classicalSpsVariance f ℓ xStar = (∑ i : Fin n, (f i xStar - ℓ i)) / n := by rfl

/-- `spsVariance f ℓ xStar` is always nonnegative. -/
theorem spsVariance_nonneg {H : Type*} {n : ℕ} (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ) (xStar : H) :
    0 ≤ spsVariance f ℓ xStar :=
  Real.sqrt_nonneg _

/-- Squaring `spsVariance f ℓ xStar` recovers the mean squared residual
`(∑ i : Fin n, (f i xStar - ℓ i) ^ 2) / n`. -/
theorem sq_spsVariance {H : Type*} {n : ℕ} (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ) (xStar : H) :
    spsVariance f ℓ xStar ^ 2 = (∑ i : Fin n, (f i xStar - ℓ i) ^ 2) / n :=
  Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg n))

/-- By Jensen's inequality (Cauchy–Schwarz), `classicalSpsVariance f ℓ xStar` never exceeds
`spsVariance f ℓ xStar`. -/
theorem classicalSpsVariance_le_spsVariance {H : Type*} {n : ℕ} (f : Fin n → H → ℝ)
    (ℓ : Fin n → ℝ) (xStar : H) :
    classicalSpsVariance f ℓ xStar ≤ spsVariance f ℓ xStar := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [classicalSpsVariance_def, spsVariance_def]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsum_eq : ∑ i : Fin n, (f i xStar - ℓ i) = n * classicalSpsVariance f ℓ xStar := by
      rw [classicalSpsVariance_def]
      exact (mul_div_cancel₀ _ hn_pos.ne').symm
    set μ := classicalSpsVariance f ℓ xStar
    have hvar_nonneg : 0 ≤ ∑ i : Fin n, (f i xStar - ℓ i - μ) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexpand : ∑ i : Fin n, (f i xStar - ℓ i - μ) ^ 2 =
        (∑ i : Fin n, (f i xStar - ℓ i) ^ 2) - n * μ ^ 2 := by
      have hterm : ∀ i : Fin n, (f i xStar - ℓ i - μ) ^ 2 =
          (f i xStar - ℓ i) ^ 2 - 2 * μ * (f i xStar - ℓ i) + μ ^ 2 := fun _ ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_eq,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hsq : μ ^ 2 ≤ spsVariance f ℓ xStar ^ 2 := by
      rw [sq_spsVariance, le_div_iff₀ hn_pos]
      linarith
    exact (abs_le_of_sq_le_sq' hsq (spsVariance_nonneg f ℓ xStar)).2

/-- For `n ≠ 0`, `spsVariance f ℓ xStar = 0` if and only if `f i xStar = ℓ i` for every `i`
(the interpolation condition when `ℓ i = inf_x f i x`). -/
theorem spsVariance_eq_zero_iff {H : Type*} {n : ℕ} [NeZero n] {f : Fin n → H → ℝ}
    {ℓ : Fin n → ℝ} {xStar : H} :
    spsVariance f ℓ xStar = 0 ↔ ∀ i, f i xStar = ℓ i := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, (f i xStar - ℓ i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [spsVariance_def, Real.sqrt_eq_zero (div_nonneg hsum_nonneg (Nat.cast_nonneg n)),
    div_eq_zero_iff, or_iff_left hn_ne,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [sub_eq_zero]

end Variance

/-! ### Safeguarded Stochastic Polyak Step Size and Clipped SSM -/

section SpsSafeStepsize

variable {H : Type*} [SeminormedAddCommGroup H]

/-- Safeguarded Polyak step size `(f x - ℓ_star) / max (‖g‖ ^ 2) M` with safeguard parameter `M`
and loss lower bound `ℓ_star`. -/
noncomputable def spsSafeStepsize (M ℓ_star : ℝ) (f : H → ℝ) (g x : H) : ℝ :=
  (f x - ℓ_star) / max (‖g‖ ^ 2) M

theorem spsSafeStepsize_def (M ℓ_star : ℝ) (f : H → ℝ) (g x : H) :
    spsSafeStepsize M ℓ_star f g x = (f x - ℓ_star) / max (‖g‖ ^ 2) M := by rfl

@[simp, grind =]
theorem spsSafeStepsize_zero_grad (M ℓ_star : ℝ) (f : H → ℝ) (x : H) :
    spsSafeStepsize M ℓ_star f (0 : H) x = (f x - ℓ_star) / max 0 M := by
  simp [spsSafeStepsize_def]

/-- When `M = 0`, `spsSafeStepsize` reduces to the uncapped Polyak step size
`(f x - ℓ_star) / ‖g‖ ^ 2`. -/
@[simp, grind =]
theorem spsSafeStepsize_zero_M (ℓ_star : ℝ) (f : H → ℝ) (g x : H) :
    spsSafeStepsize 0 ℓ_star f g x = (f x - ℓ_star) / ‖g‖ ^ 2 := by
  rw [spsSafeStepsize_def, max_eq_left (sq_nonneg ‖g‖)]

/-- When `0 < M` and `ℓ_star ≤ f x`, the safeguarded Polyak step size is nonnegative. -/
theorem spsSafeStepsize_nonneg {M ℓ_star : ℝ} {f : H → ℝ} {g x : H} (hM : 0 < M)
    (hℓ : ℓ_star ≤ f x) : 0 ≤ spsSafeStepsize M ℓ_star f g x :=
  div_nonneg (sub_nonneg.mpr hℓ) (le_trans hM.le (le_max_right _ _))

/-- When `0 < M`, `spsSafeStepsize M ℓ_star f g x` is strictly positive if and only if
`ℓ_star < f x`. -/
theorem spsSafeStepsize_pos_iff {M ℓ_star : ℝ} {f : H → ℝ} {g x : H} (hM : 0 < M) :
    0 < spsSafeStepsize M ℓ_star f g x ↔ ℓ_star < f x := by
  rw [spsSafeStepsize_def, div_pos_iff_of_pos_right (lt_of_lt_of_le hM (le_max_right _ _)),
    sub_pos]

/-- Non-saturation (adaptivity) of `spsSafeStepsize`: for fixed subgradient `g` and safeguard
`M > 0`, the step size is strictly increasing in the objective value `v = f x`. -/
theorem strictMono_spsSafeStepsize_of_pos {M : ℝ} (hM : 0 < M) (ℓ_star : ℝ) (g x : H) :
    StrictMono (fun v : ℝ ↦ spsSafeStepsize M ℓ_star (fun _ ↦ v) g x) := by
  intro v₁ v₂ hv
  simp only [spsSafeStepsize_def]
  exact div_lt_div_of_pos_right (sub_lt_sub_right hv ℓ_star)
    (lt_of_lt_of_le hM (le_max_right _ _))

/-- Adaptive step size `(f x - ℓ_star) / (c * max c ‖g‖)` for clipped SSM corresponding to
safeguarded SPS with `M = c ^ 2`. -/
noncomputable def clippedSpsStepsize (c ℓ_star : ℝ) (f : H → ℝ) (g x : H) : ℝ :=
  (f x - ℓ_star) / (c * max c ‖g‖)

theorem clippedSpsStepsize_def (c ℓ_star : ℝ) (f : H → ℝ) (g x : H) :
    clippedSpsStepsize c ℓ_star f g x = (f x - ℓ_star) / (c * max c ‖g‖) := by rfl

end SpsSafeStepsize

section SpsSafeAndClipNormedSpace

variable {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]

/-- Single safeguarded SPS subgradient step `x - spsSafeStepsize M ℓ_star f g x • g`. -/
noncomputable def spsSafeStep (M ℓ_star : ℝ) (f : H → ℝ) (g x : H) : H :=
  x - spsSafeStepsize M ℓ_star f g x • g

theorem spsSafeStep_def (M ℓ_star : ℝ) (f : H → ℝ) (g x : H) :
    spsSafeStep M ℓ_star f g x = x - spsSafeStepsize M ℓ_star f g x • g := by rfl

@[simp, grind =]
theorem spsSafeStep_zero_grad (M ℓ_star : ℝ) (f : H → ℝ) (x : H) :
    spsSafeStep M ℓ_star f 0 x = x := by
  simp [spsSafeStep_def]

/-- Pathwise safeguarded SPS iterate sequence driven by deterministic sample indices
`idx : ℕ → Fin n` from initial point `x₀`. -/
noncomputable def spsSafePathIter {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) : ℕ → H :=
  Nat.rec x₀ fun t x ↦ spsSafeStep M (ℓ (idx t)) (f (idx t)) (g (idx t) x) x

theorem spsSafePathIter_def {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) :
    spsSafePathIter M f ℓ g idx x₀ =
      Nat.rec x₀ fun t x ↦ spsSafeStep M (ℓ (idx t)) (f (idx t)) (g (idx t) x) x := by rfl

@[simp, grind =]
theorem spsSafePathIter_zero {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) :
    spsSafePathIter M f ℓ g idx x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem spsSafePathIter_succ {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) (t : ℕ) :
    spsSafePathIter M f ℓ g idx x₀ (t + 1) =
      spsSafeStep M (ℓ (idx t)) (f (idx t)) (g (idx t) (spsSafePathIter M f ℓ g idx x₀ t))
        (spsSafePathIter M f ℓ g idx x₀ t) := by rfl

/-- `spsSafePathIter` at step `t` depends on the sample sequence `idx` only at times `s < t`. -/
theorem spsSafePathIter_congr {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) {idx₁ idx₂ : ℕ → Fin n} (x₀ : H) {t : ℕ}
    (h : ∀ s < t, idx₁ s = idx₂ s) :
    spsSafePathIter M f ℓ g idx₁ x₀ t = spsSafePathIter M f ℓ g idx₂ x₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have heq := ih fun s hs ↦ h s (Nat.lt_succ_of_lt hs)
    have hidx := h t (Nat.lt_succ_self t)
    simp only [spsSafePathIter_succ, heq, hidx]

/-- Stochastic safeguarded SPS iterate process driven by random indices `ξ : ℕ → Ω → Fin n`. -/
noncomputable def spsSafeIter {Ω : Type*} {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) : H :=
  spsSafePathIter M f ℓ g (fun s ↦ ξ s ω) x₀ t

theorem spsSafeIter_def {Ω : Type*} {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) :
    spsSafeIter M f ℓ g ξ x₀ t ω = spsSafePathIter M f ℓ g (fun s ↦ ξ s ω) x₀ t := by rfl

@[simp, grind =]
theorem spsSafeIter_zero {Ω : Type*} {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H) (ω : Ω) :
    spsSafeIter M f ℓ g ξ x₀ 0 ω = x₀ := by rfl

@[simp, grind =]
theorem spsSafeIter_succ {Ω : Type*} {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) :
    spsSafeIter M f ℓ g ξ x₀ (t + 1) ω =
      spsSafeStep M (ℓ (ξ t ω)) (f (ξ t ω)) (g (ξ t ω) (spsSafeIter M f ℓ g ξ x₀ t ω))
        (spsSafeIter M f ℓ g ξ x₀ t ω) := by rfl

/-- Norm-clipping operator `clip_c(g) = min 1 (c / ‖g‖) • g` at threshold `c`. -/
noncomputable def gradClip (c : ℝ) (g : H) : H :=
  min 1 (c / ‖g‖) • g

theorem gradClip_def (c : ℝ) (g : H) : gradClip c g = min 1 (c / ‖g‖) • g := by rfl

@[simp, grind =]
theorem gradClip_zero (c : ℝ) : gradClip c (0 : H) = 0 := by
  simp [gradClip_def]

/-- Above the clipping threshold (`0 ≤ c < ‖g‖`), `gradClip c g` rescales `g` by `c / ‖g‖`. -/
theorem gradClip_of_lt_norm {c : ℝ} {g : H} (hc : 0 ≤ c) (hg : c < ‖g‖) :
    gradClip c g = (c / ‖g‖) • g := by
  have hg_pos : 0 < ‖g‖ := lt_of_le_of_lt hc hg
  rw [gradClip_def, min_eq_right (div_le_one_of_le₀ hg.le hg_pos.le)]

/-- Above the clipping threshold (`0 ≤ c < ‖g‖`), `gradClip c g` has norm exactly `c`. -/
theorem norm_gradClip_eq_of_lt_norm {c : ℝ} {g : H} (hc : 0 ≤ c) (hg : c < ‖g‖) :
    ‖gradClip c g‖ = c := by
  have hg_pos : 0 < ‖g‖ := lt_of_le_of_lt hc hg
  rw [gradClip_of_lt_norm hc hg, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hc hg_pos.le), div_mul_cancel₀ c hg_pos.ne']

/-- For `0 ≤ c`, the clipped vector `gradClip c g` always satisfies `‖gradClip c g‖ ≤ c`. -/
theorem norm_gradClip_le {c : ℝ} (hc : 0 ≤ c) (g : H) : ‖gradClip c g‖ ≤ c := by
  rw [gradClip_def, norm_smul, Real.norm_eq_abs]
  rcases (norm_nonneg g).eq_or_lt with hg0 | hg_pos
  · rw [← hg0, mul_zero]; exact hc
  · have hmin_nonneg : 0 ≤ min 1 (c / ‖g‖) := le_min zero_le_one (div_nonneg hc hg_pos.le)
    rw [abs_of_nonneg hmin_nonneg]
    calc min 1 (c / ‖g‖) * ‖g‖
        ≤ (c / ‖g‖) * ‖g‖ :=
          mul_le_mul_of_nonneg_right (min_le_right 1 (c / ‖g‖)) hg_pos.le
      _ = c := div_mul_cancel₀ c hg_pos.ne'

/-- Single clipped stochastic subgradient step `x - γ_tilde • gradClip c g`. -/
noncomputable def clippedSsmStep (γ_tilde c : ℝ) (g x : H) : H :=
  x - γ_tilde • gradClip c g

theorem clippedSsmStep_def (γ_tilde c : ℝ) (g x : H) :
    clippedSsmStep γ_tilde c g x = x - γ_tilde • gradClip c g := by rfl

/-- Pathwise adaptive clipped SSM iterate sequence driven by sample indices `idx : ℕ → Fin n`. -/
noncomputable def clippedSpsPathIter {n : ℕ} (c : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) : ℕ → H :=
  Nat.rec x₀ fun t x ↦
    clippedSsmStep (clippedSpsStepsize c (ℓ (idx t)) (f (idx t)) (g (idx t) x) x) c (g (idx t) x) x

theorem clippedSpsPathIter_def {n : ℕ} (c : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) :
    clippedSpsPathIter c f ℓ g idx x₀ =
      Nat.rec x₀ fun t x ↦
        clippedSsmStep (clippedSpsStepsize c (ℓ (idx t)) (f (idx t)) (g (idx t) x) x)
          c (g (idx t) x) x := by rfl

@[simp, grind =]
theorem clippedSpsPathIter_zero {n : ℕ} (c : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) :
    clippedSpsPathIter c f ℓ g idx x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem clippedSpsPathIter_succ {n : ℕ} (c : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) (t : ℕ) :
    clippedSpsPathIter c f ℓ g idx x₀ (t + 1) =
      clippedSsmStep
        (clippedSpsStepsize c (ℓ (idx t)) (f (idx t))
          (g (idx t) (clippedSpsPathIter c f ℓ g idx x₀ t))
          (clippedSpsPathIter c f ℓ g idx x₀ t))
        c (g (idx t) (clippedSpsPathIter c f ℓ g idx x₀ t))
        (clippedSpsPathIter c f ℓ g idx x₀ t) := by rfl

/-- `clippedSpsPathIter` at step `t` depends on `idx` only at times `s < t`. -/
theorem clippedSpsPathIter_congr {n : ℕ} (c : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) {idx₁ idx₂ : ℕ → Fin n} (x₀ : H) {t : ℕ}
    (h : ∀ s < t, idx₁ s = idx₂ s) :
    clippedSpsPathIter c f ℓ g idx₁ x₀ t = clippedSpsPathIter c f ℓ g idx₂ x₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have heq := ih fun s hs ↦ h s (Nat.lt_succ_of_lt hs)
    have hidx := h t (Nat.lt_succ_self t)
    simp only [clippedSpsPathIter_succ, heq, hidx]

/-- Stochastic adaptive clipped SSM iterate process driven by random indices `ξ : ℕ → Ω → Fin n`. -/
noncomputable def clippedSpsIter {Ω : Type*} {n : ℕ} (c : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) : H :=
  clippedSpsPathIter c f ℓ g (fun s ↦ ξ s ω) x₀ t

theorem clippedSpsIter_def {Ω : Type*} {n : ℕ} (c : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) :
    clippedSpsIter c f ℓ g ξ x₀ t ω = clippedSpsPathIter c f ℓ g (fun s ↦ ξ s ω) x₀ t := by rfl

@[simp, grind =]
theorem clippedSpsIter_zero {Ω : Type*} {n : ℕ} (c : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H) (ω : Ω) :
    clippedSpsIter c f ℓ g ξ x₀ 0 ω = x₀ := by rfl

@[simp, grind =]
theorem clippedSpsIter_succ {Ω : Type*} {n : ℕ} (c : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) :
    clippedSpsIter c f ℓ g ξ x₀ (t + 1) ω =
      clippedSsmStep
        (clippedSpsStepsize c (ℓ (ξ t ω)) (f (ξ t ω))
          (g (ξ t ω) (clippedSpsIter c f ℓ g ξ x₀ t ω))
          (clippedSpsIter c f ℓ g ξ x₀ t ω))
        c (g (ξ t ω) (clippedSpsIter c f ℓ g ξ x₀ t ω))
        (clippedSpsIter c f ℓ g ξ x₀ t ω) := by rfl

end SpsSafeAndClipNormedSpace

section ClipEquiv

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Within the clipping threshold (`0 < c` and `‖g‖ ≤ c`), `gradClip c g` leaves `g` unchanged. -/
theorem gradClip_of_norm_le {c : ℝ} {g : H} (hc : 0 < c) (hg : ‖g‖ ≤ c) :
    gradClip c g = g := by
  rcases hg.eq_or_lt with hgc | hlt
  · rw [gradClip_def, ← hgc, div_self (hgc ▸ hc.ne'), min_self, one_smul]
  · rcases eq_or_ne g 0 with rfl | hg0
    · exact gradClip_zero c
    · rw [gradClip_def, min_eq_left ((one_le_div (norm_pos_iff.mpr hg0)).mpr hlt.le), one_smul]

/-- **Algebraic equivalence of safeguarded SPS and adaptive clipped SSM**: for `0 < c`, one step
of safeguarded SPS with safeguard `M = c ^ 2` equals one step of clipped SSM with threshold `c`
and adaptive step size `clippedSpsStepsize c ℓ_star f g x`. -/
theorem spsSafeStep_eq_clippedSsmStep {c : ℝ} (hc : 0 < c) (ℓ_star : ℝ) (f : H → ℝ) (g x : H) :
    spsSafeStep (c ^ 2) ℓ_star f g x =
      clippedSsmStep (clippedSpsStepsize c ℓ_star f g x) c g x := by
  rcases eq_or_ne g 0 with rfl | hg0
  · simp [clippedSsmStep_def]
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    rw [spsSafeStep_def, clippedSsmStep_def, gradClip_def, smul_smul]
    congr 1; congr 1
    rw [spsSafeStepsize_def, clippedSpsStepsize_def]
    rcases le_or_gt ‖g‖ c with hle | hgt
    · have hsq : ‖g‖ ^ 2 ≤ c ^ 2 := sq_le_sq' (by linarith [norm_nonneg g]) hle
      rw [max_eq_right hsq, max_eq_left hle, min_eq_left ((one_le_div hg_pos).mpr hle), mul_one, sq]
    · have hsq : c ^ 2 ≤ ‖g‖ ^ 2 := sq_le_sq' (by linarith) hgt.le
      rw [max_eq_left hsq, max_eq_right hgt.le, min_eq_right (div_le_one_of_le₀ hgt.le hg_pos.le)]
      field_simp [hc.ne', hg_pos.ne']

/-- Pathwise equivalence of safeguarded SPS (`M = c ^ 2`) and adaptive clipped SSM (`c > 0`)
at every iteration `t`. -/
theorem spsSafePathIter_eq_clippedSpsPathIter {n : ℕ} {c : ℝ} (hc : 0 < c) (f : Fin n → H → ℝ)
    (ℓ : Fin n → ℝ) (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) (t : ℕ) :
    spsSafePathIter (c ^ 2) f ℓ g idx x₀ t = clippedSpsPathIter c f ℓ g idx x₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [spsSafePathIter_succ, clippedSpsPathIter_succ, ih,
      spsSafeStep_eq_clippedSsmStep hc]

/-- Stochastic process equivalence of safeguarded SPS (`M = c ^ 2`) and adaptive clipped SSM
(`c > 0`) for every time `t` and sample outcome `ω`. -/
theorem spsSafeIter_eq_clippedSpsIter {Ω : Type*} {n : ℕ} {c : ℝ} (hc : 0 < c)
    (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ) (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H)
    (t : ℕ) (ω : Ω) :
    spsSafeIter (c ^ 2) f ℓ g ξ x₀ t ω = clippedSpsIter c f ℓ g ξ x₀ t ω :=
  spsSafePathIter_eq_clippedSpsPathIter hc f ℓ g (fun s ↦ ξ s ω) x₀ t

end ClipEquiv

/-! ### Safeguarded Iterate Moving Average (IMA) and Heavy-Ball Equivalence -/

section ImaSpsSafe

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Safeguarded IMA Polyak step size
`max (f x - ℓ_star + lam * ⟪g, x - xPrev⟫_ℝ) 0 / max (‖g‖ ^ 2) M`. -/
noncomputable def imaSpsSafeStepsize (M ℓ_star lam : ℝ) (f : H → ℝ) (g x xPrev : H) : ℝ :=
  max (f x - ℓ_star + lam * ⟪g, x - xPrev⟫_ℝ) 0 / max (‖g‖ ^ 2) M

theorem imaSpsSafeStepsize_def (M ℓ_star lam : ℝ) (f : H → ℝ) (g x xPrev : H) :
    imaSpsSafeStepsize M ℓ_star lam f g x xPrev =
      max (f x - ℓ_star + lam * ⟪g, x - xPrev⟫_ℝ) 0 / max (‖g‖ ^ 2) M := by rfl

/-- When `M = 0`, `imaSpsSafeStepsize` reduces to the uncapped IMA Polyak step size
`max (f x - ℓ_star + lam * ⟪g, x - xPrev⟫_ℝ) 0 / ‖g‖ ^ 2`. -/
@[simp, grind =]
theorem imaSpsSafeStepsize_zero_M (ℓ_star lam : ℝ) (f : H → ℝ) (g x xPrev : H) :
    imaSpsSafeStepsize 0 ℓ_star lam f g x xPrev =
      max (f x - ℓ_star + lam * ⟪g, x - xPrev⟫_ℝ) 0 / ‖g‖ ^ 2 := by
  rw [imaSpsSafeStepsize_def, max_eq_left (sq_nonneg ‖g‖)]

/-- When `0 < M`, `imaSpsSafeStepsize` is nonnegative. -/
theorem imaSpsSafeStepsize_nonneg {M : ℝ} (hM : 0 < M) (ℓ_star lam : ℝ) (f : H → ℝ)
    (g x xPrev : H) : 0 ≤ imaSpsSafeStepsize M ℓ_star lam f g x xPrev :=
  div_nonneg (le_max_right _ _) (le_trans hM.le (le_max_right _ _))

/-- At `lam = 0` with `ℓ_star ≤ f x`, `imaSpsSafeStepsize` reduces to `spsSafeStepsize`. -/
theorem imaSpsSafeStepsize_zero_lam (M ℓ_star : ℝ) {f : H → ℝ} (g : H) {x : H} (xPrev : H)
    (hℓ : ℓ_star ≤ f x) :
    imaSpsSafeStepsize M ℓ_star 0 f g x xPrev = spsSafeStepsize M ℓ_star f g x := by
  rw [imaSpsSafeStepsize_def, spsSafeStepsize_def, zero_mul, add_zero,
    max_eq_left (sub_nonneg.mpr hℓ)]

private noncomputable def imaPathTriple {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (lam : ℕ → ℝ) (idx : ℕ → Fin n) (x₀ : H) : ℕ → H × H × H
  | 0 => (x₀, x₀, x₀)
  | t + 1 =>
    let state := imaPathTriple M f ℓ g lam idx x₀ t
    let x := state.1
    let xPrev := state.2.1
    let z := state.2.2
    let i := idx t
    let gt := g i x
    let η := imaSpsSafeStepsize M (ℓ i) (lam t) (f i) gt x xPrev
    let zNext := z - η • gt
    let xNext := (lam (t + 1) / (lam (t + 1) + 1)) • x + (1 / (lam (t + 1) + 1)) • zNext
    (xNext, x, zNext)

private lemma imaPathTriple_congr {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (lam : ℕ → ℝ) {idx₁ idx₂ : ℕ → Fin n} (x₀ : H) {t : ℕ}
    (h : ∀ s < t, idx₁ s = idx₂ s) :
    imaPathTriple M f ℓ g lam idx₁ x₀ t = imaPathTriple M f ℓ g lam idx₂ x₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have heq := ih fun s hs ↦ h s (Nat.lt_succ_of_lt hs)
    have hidx := h t (Nat.lt_succ_self t)
    simp only [imaPathTriple, heq, hidx]

/-- Primary iterate sequence `x^t` of safeguarded IMA along sample path `idx`, initialized with
`x^0 = x₀`, `x^{-1} = x₀`, and `z^0 = x₀`. -/
noncomputable def imaPathX {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (lam : ℕ → ℝ) (idx : ℕ → Fin n) (x₀ : H) (t : ℕ) : H :=
  (imaPathTriple M f ℓ g lam idx x₀ t).1

/-- Lagged iterate sequence `x^{t-1}` (with `x^{-1} = x₀` at `t = 0`) of safeguarded IMA along
sample path `idx`. -/
noncomputable def imaPathXPrev {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (lam : ℕ → ℝ) (idx : ℕ → Fin n) (x₀ : H) (t : ℕ) : H :=
  (imaPathTriple M f ℓ g lam idx x₀ t).2.1

/-- Auxiliary dual/mirror iterate sequence `z^t` of safeguarded IMA along sample path `idx`,
initialized with `z^0 = x₀`. -/
noncomputable def imaPathZ {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (lam : ℕ → ℝ) (idx : ℕ → Fin n) (x₀ : H) (t : ℕ) : H :=
  (imaPathTriple M f ℓ g lam idx x₀ t).2.2

@[simp, grind =]
theorem imaPathX_zero {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (lam : ℕ → ℝ) (idx : ℕ → Fin n) (x₀ : H) :
    imaPathX M f ℓ g lam idx x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem imaPathXPrev_zero {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (lam : ℕ → ℝ) (idx : ℕ → Fin n) (x₀ : H) :
    imaPathXPrev M f ℓ g lam idx x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem imaPathZ_zero {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (lam : ℕ → ℝ) (idx : ℕ → Fin n) (x₀ : H) :
    imaPathZ M f ℓ g lam idx x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem imaPathXPrev_succ {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (lam : ℕ → ℝ) (idx : ℕ → Fin n) (x₀ : H) (t : ℕ) :
    imaPathXPrev M f ℓ g lam idx x₀ (t + 1) = imaPathX M f ℓ g lam idx x₀ t := by rfl

/-- Step recurrence for the auxiliary safeguarded IMA sequence `z^{t+1} = z^t - η_t • g_t`. -/
theorem imaPathZ_succ {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (lam : ℕ → ℝ) (idx : ℕ → Fin n) (x₀ : H) (t : ℕ) :
    imaPathZ M f ℓ g lam idx x₀ (t + 1) =
      imaPathZ M f ℓ g lam idx x₀ t -
        imaSpsSafeStepsize M (ℓ (idx t)) (lam t) (f (idx t))
          (g (idx t) (imaPathX M f ℓ g lam idx x₀ t))
          (imaPathX M f ℓ g lam idx x₀ t)
          (imaPathXPrev M f ℓ g lam idx x₀ t) •
          g (idx t) (imaPathX M f ℓ g lam idx x₀ t) := by rfl

/-- Step recurrence for the primary safeguarded IMA sequence
`x^{t+1} = (λ_{t+1} / (λ_{t+1} + 1)) • x^t + (1 / (λ_{t+1} + 1)) • z^{t+1}`. -/
theorem imaPathX_succ {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (lam : ℕ → ℝ) (idx : ℕ → Fin n) (x₀ : H) (t : ℕ) :
    imaPathX M f ℓ g lam idx x₀ (t + 1) =
      (lam (t + 1) / (lam (t + 1) + 1)) • imaPathX M f ℓ g lam idx x₀ t +
        (1 / (lam (t + 1) + 1)) • imaPathZ M f ℓ g lam idx x₀ (t + 1) := by rfl

theorem imaPathXPrev_def {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (lam : ℕ → ℝ) (idx : ℕ → Fin n) (x₀ : H) (t : ℕ) :
    imaPathXPrev M f ℓ g lam idx x₀ t =
      match t with
      | 0 => x₀
      | s + 1 => imaPathX M f ℓ g lam idx x₀ s := by
  cases t <;> rfl

theorem imaPathZ_def {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (lam : ℕ → ℝ) (idx : ℕ → Fin n) (x₀ : H) (t : ℕ) :
    imaPathZ M f ℓ g lam idx x₀ t =
      match t with
      | 0 => x₀
      | s + 1 =>
        imaPathZ M f ℓ g lam idx x₀ s -
          imaSpsSafeStepsize M (ℓ (idx s)) (lam s) (f (idx s))
            (g (idx s) (imaPathX M f ℓ g lam idx x₀ s))
            (imaPathX M f ℓ g lam idx x₀ s)
            (imaPathXPrev M f ℓ g lam idx x₀ s) •
            g (idx s) (imaPathX M f ℓ g lam idx x₀ s) := by
  cases t <;> rfl

theorem imaPathX_def {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (lam : ℕ → ℝ) (idx : ℕ → Fin n) (x₀ : H) (t : ℕ) :
    imaPathX M f ℓ g lam idx x₀ t =
      match t with
      | 0 => x₀
      | s + 1 =>
        (lam (s + 1) / (lam (s + 1) + 1)) • imaPathX M f ℓ g lam idx x₀ s +
          (1 / (lam (s + 1) + 1)) • imaPathZ M f ℓ g lam idx x₀ (s + 1) := by
  cases t <;> rfl

/-- `imaPathX` at step `t` depends on `idx` only at times `s < t`. -/
theorem imaPathX_congr {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (lam : ℕ → ℝ) {idx₁ idx₂ : ℕ → Fin n} (x₀ : H) {t : ℕ}
    (h : ∀ s < t, idx₁ s = idx₂ s) :
    imaPathX M f ℓ g lam idx₁ x₀ t = imaPathX M f ℓ g lam idx₂ x₀ t :=
  congrArg Prod.fst (imaPathTriple_congr M f ℓ g lam x₀ h)

/-- `imaPathXPrev` at step `t` depends on `idx` only at times `s < t`. -/
theorem imaPathXPrev_congr {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (lam : ℕ → ℝ) {idx₁ idx₂ : ℕ → Fin n} (x₀ : H) {t : ℕ}
    (h : ∀ s < t, idx₁ s = idx₂ s) :
    imaPathXPrev M f ℓ g lam idx₁ x₀ t = imaPathXPrev M f ℓ g lam idx₂ x₀ t :=
  congrArg (Prod.fst ∘ Prod.snd) (imaPathTriple_congr M f ℓ g lam x₀ h)

/-- `imaPathZ` at step `t` depends on `idx` only at times `s < t`. -/
theorem imaPathZ_congr {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (lam : ℕ → ℝ) {idx₁ idx₂ : ℕ → Fin n} (x₀ : H) {t : ℕ}
    (h : ∀ s < t, idx₁ s = idx₂ s) :
    imaPathZ M f ℓ g lam idx₁ x₀ t = imaPathZ M f ℓ g lam idx₂ x₀ t :=
  congrArg (Prod.snd ∘ Prod.snd) (imaPathTriple_congr M f ℓ g lam x₀ h)

/-- Stochastic safeguarded IMA primary iterate process `x^t(ω)` driven by `ξ : ℕ → Ω → Fin n`. -/
noncomputable def imaIterX {Ω : Type*} {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (lam : ℕ → ℝ) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) : H :=
  imaPathX M f ℓ g lam (fun s ↦ ξ s ω) x₀ t

/-- Stochastic safeguarded IMA lagged iterate process `x^{t-1}(ω)` driven by
`ξ : ℕ → Ω → Fin n`. -/
noncomputable def imaIterXPrev {Ω : Type*} {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (lam : ℕ → ℝ) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) : H :=
  imaPathXPrev M f ℓ g lam (fun s ↦ ξ s ω) x₀ t

/-- Stochastic safeguarded IMA auxiliary iterate process `z^t(ω)` driven by
`ξ : ℕ → Ω → Fin n`. -/
noncomputable def imaIterZ {Ω : Type*} {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (lam : ℕ → ℝ) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) : H :=
  imaPathZ M f ℓ g lam (fun s ↦ ξ s ω) x₀ t

theorem imaIterX_def {Ω : Type*} {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (lam : ℕ → ℝ) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) :
    imaIterX M f ℓ g lam ξ x₀ t ω = imaPathX M f ℓ g lam (fun s ↦ ξ s ω) x₀ t := by rfl

theorem imaIterXPrev_def {Ω : Type*} {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (lam : ℕ → ℝ) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) :
    imaIterXPrev M f ℓ g lam ξ x₀ t ω = imaPathXPrev M f ℓ g lam (fun s ↦ ξ s ω) x₀ t := by rfl

theorem imaIterZ_def {Ω : Type*} {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (lam : ℕ → ℝ) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) :
    imaIterZ M f ℓ g lam ξ x₀ t ω = imaPathZ M f ℓ g lam (fun s ↦ ξ s ω) x₀ t := by rfl

@[simp, grind =]
theorem imaIterX_zero {Ω : Type*} {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (lam : ℕ → ℝ) (ξ : ℕ → Ω → Fin n) (x₀ : H) (ω : Ω) :
    imaIterX M f ℓ g lam ξ x₀ 0 ω = x₀ := by rfl

@[simp, grind =]
theorem imaIterXPrev_zero {Ω : Type*} {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (lam : ℕ → ℝ) (ξ : ℕ → Ω → Fin n) (x₀ : H) (ω : Ω) :
    imaIterXPrev M f ℓ g lam ξ x₀ 0 ω = x₀ := by rfl

@[simp, grind =]
theorem imaIterZ_zero {Ω : Type*} {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (lam : ℕ → ℝ) (ξ : ℕ → Ω → Fin n) (x₀ : H) (ω : Ω) :
    imaIterZ M f ℓ g lam ξ x₀ 0 ω = x₀ := by rfl

@[simp, grind =]
theorem imaIterXPrev_succ {Ω : Type*} {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (lam : ℕ → ℝ) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) :
    imaIterXPrev M f ℓ g lam ξ x₀ (t + 1) ω = imaIterX M f ℓ g lam ξ x₀ t ω := by rfl

/-- Step recurrence for the stochastic IMA sequence `imaIterZ`. -/
theorem imaIterZ_succ {Ω : Type*} {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (lam : ℕ → ℝ) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) :
    imaIterZ M f ℓ g lam ξ x₀ (t + 1) ω =
      imaIterZ M f ℓ g lam ξ x₀ t ω -
        imaSpsSafeStepsize M (ℓ (ξ t ω)) (lam t) (f (ξ t ω))
          (g (ξ t ω) (imaIterX M f ℓ g lam ξ x₀ t ω))
          (imaIterX M f ℓ g lam ξ x₀ t ω)
          (imaIterXPrev M f ℓ g lam ξ x₀ t ω) •
          g (ξ t ω) (imaIterX M f ℓ g lam ξ x₀ t ω) := by rfl

/-- Step recurrence for the stochastic IMA sequence `imaIterX`. -/
theorem imaIterX_succ {Ω : Type*} {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (lam : ℕ → ℝ) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) :
    imaIterX M f ℓ g lam ξ x₀ (t + 1) ω =
      (lam (t + 1) / (lam (t + 1) + 1)) • imaIterX M f ℓ g lam ξ x₀ t ω +
        (1 / (lam (t + 1) + 1)) • imaIterZ M f ℓ g lam ξ x₀ (t + 1) ω := by rfl

/-- **Fundamental IMA invariant**: whenever `-1 < lam (k + 1)` for all `k`, the auxiliary iterate
satisfies `z^t = x^t + λ_t • (x^t - x^{t-1})` for every `t`. -/
theorem imaPathZ_eq_add_smul_sub {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) {lam : ℕ → ℝ} (hlam : ∀ t, -1 < lam (t + 1)) (idx : ℕ → Fin n)
    (x₀ : H) (t : ℕ) :
    imaPathZ M f ℓ g lam idx x₀ t =
      imaPathX M f ℓ g lam idx x₀ t +
        lam t • (imaPathX M f ℓ g lam idx x₀ t - imaPathXPrev M f ℓ g lam idx x₀ t) := by
  cases t with
  | zero => simp
  | succ k =>
    have hden : lam (k + 1) + 1 ≠ 0 := by linarith [hlam k]
    rw [imaPathXPrev_succ, imaPathX_succ]
    set xk := imaPathX M f ℓ g lam idx x₀ k
    set zk1 := imaPathZ M f ℓ g lam idx x₀ (k + 1)
    have hc1 : lam (k + 1) / (lam (k + 1) + 1) +
        lam (k + 1) * (lam (k + 1) / (lam (k + 1) + 1) - 1) = 0 := by
      field_simp [hden]; ring
    have hc2 : 1 / (lam (k + 1) + 1) + lam (k + 1) * (1 / (lam (k + 1) + 1)) = 1 := by
      field_simp [hden]; ring
    symm
    calc (lam (k + 1) / (lam (k + 1) + 1)) • xk + (1 / (lam (k + 1) + 1)) • zk1 +
          lam (k + 1) • (((lam (k + 1) / (lam (k + 1) + 1)) • xk +
            (1 / (lam (k + 1) + 1)) • zk1) - xk)
        = (lam (k + 1) / (lam (k + 1) + 1) +
            lam (k + 1) * (lam (k + 1) / (lam (k + 1) + 1) - 1)) • xk +
          (1 / (lam (k + 1) + 1) + lam (k + 1) * (1 / (lam (k + 1) + 1))) • zk1 := by
          module
      _ = zk1 := by rw [hc1, hc2, zero_smul, zero_add, one_smul]

/-- Stochastic version of the IMA invariant `z^t(ω) = x^t(ω) + λ_t • (x^t(ω) - x^{t-1}(ω))`. -/
theorem imaIterZ_eq_add_smul_sub {Ω : Type*} {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) {lam : ℕ → ℝ} (hlam : ∀ t, -1 < lam (t + 1)) (ξ : ℕ → Ω → Fin n)
    (x₀ : H) (t : ℕ) (ω : Ω) :
    imaIterZ M f ℓ g lam ξ x₀ t ω =
      imaIterX M f ℓ g lam ξ x₀ t ω +
        lam t • (imaIterX M f ℓ g lam ξ x₀ t ω - imaIterXPrev M f ℓ g lam ξ x₀ t ω) :=
  imaPathZ_eq_add_smul_sub M f ℓ g hlam (fun s ↦ ξ s ω) x₀ t

private lemma imaPathXZ_zero_lam_eq {n : ℕ} (M : ℝ) {f : Fin n → H → ℝ} {ℓ : Fin n → ℝ}
    (g : Fin n → H → H) {lam : ℕ → ℝ} (hlam : ∀ t, lam t = 0) (hℓ : ∀ i x, ℓ i ≤ f i x)
    (idx : ℕ → Fin n) (x₀ : H) (t : ℕ) :
    imaPathX M f ℓ g lam idx x₀ t = spsSafePathIter M f ℓ g idx x₀ t ∧
      imaPathZ M f ℓ g lam idx x₀ t = spsSafePathIter M f ℓ g idx x₀ t := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    rcases ih with ⟨hx, hz⟩
    have hz_next : imaPathZ M f ℓ g lam idx x₀ (t + 1) =
        spsSafePathIter M f ℓ g idx x₀ (t + 1) := by
      rw [imaPathZ_succ, spsSafePathIter_succ, spsSafeStep_def, hx, hz, hlam t,
        imaSpsSafeStepsize_zero_lam M _ _ _ (hℓ (idx t) _)]
    refine ⟨?_, hz_next⟩
    rw [imaPathX_succ, hlam (t + 1), hz_next]
    simp

/-- When `lam t = 0` for all `t` and `ℓ i ≤ f i x` for all `i, x`, the primary IMA sequence
`imaPathX` coincides with `spsSafePathIter`. -/
theorem imaPathX_zero_lam_eq {n : ℕ} (M : ℝ) {f : Fin n → H → ℝ} {ℓ : Fin n → ℝ}
    (g : Fin n → H → H) {lam : ℕ → ℝ} (hlam : ∀ t, lam t = 0) (hℓ : ∀ i x, ℓ i ≤ f i x)
    (idx : ℕ → Fin n) (x₀ : H) (t : ℕ) :
    imaPathX M f ℓ g lam idx x₀ t = spsSafePathIter M f ℓ g idx x₀ t :=
  (imaPathXZ_zero_lam_eq M g hlam hℓ idx x₀ t).1

/-- When `lam t = 0` for all `t` and `ℓ i ≤ f i x` for all `i, x`, the auxiliary IMA sequence
`imaPathZ` coincides with `spsSafePathIter`. -/
theorem imaPathZ_zero_lam_eq {n : ℕ} (M : ℝ) {f : Fin n → H → ℝ} {ℓ : Fin n → ℝ}
    (g : Fin n → H → H) {lam : ℕ → ℝ} (hlam : ∀ t, lam t = 0) (hℓ : ∀ i x, ℓ i ≤ f i x)
    (idx : ℕ → Fin n) (x₀ : H) (t : ℕ) :
    imaPathZ M f ℓ g lam idx x₀ t = spsSafePathIter M f ℓ g idx x₀ t :=
  (imaPathXZ_zero_lam_eq M g hlam hℓ idx x₀ t).2

/-- Stochastic version of `imaPathX_zero_lam_eq`: when `lam t = 0` for all `t` and
`ℓ i ≤ f i x` for all `i, x`, `imaIterX` coincides with `spsSafeIter`. -/
theorem imaIterX_zero_lam_eq {Ω : Type*} {n : ℕ} (M : ℝ) {f : Fin n → H → ℝ} {ℓ : Fin n → ℝ}
    (g : Fin n → H → H) {lam : ℕ → ℝ} (hlam : ∀ t, lam t = 0) (hℓ : ∀ i x, ℓ i ≤ f i x)
    (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) :
    imaIterX M f ℓ g lam ξ x₀ t ω = spsSafeIter M f ℓ g ξ x₀ t ω :=
  imaPathX_zero_lam_eq M g hlam hℓ (fun s ↦ ξ s ω) x₀ t

/-- **IMA–Stochastic Heavy Ball algebraic equivalence** (with the repaired momentum relation
`λ_t = (1 + λ_{t+1}) * β_t`, i.e. `β_t = λ_t / (1 + λ_{t+1})` and `γ̂_t = η_t / (1 + λ_{t+1})`):
when `-1 < lam (k + 1)` for all `k`, eliminating `z^t` rewrites `x^{t+1}` as a Heavy Ball step. -/
theorem imaPathX_succ_eq_shb {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) {lam : ℕ → ℝ} (hlam : ∀ k, -1 < lam (k + 1)) (idx : ℕ → Fin n)
    (x₀ : H) (t : ℕ) :
    imaPathX M f ℓ g lam idx x₀ (t + 1) =
      imaPathX M f ℓ g lam idx x₀ t -
        (imaSpsSafeStepsize M (ℓ (idx t)) (lam t) (f (idx t))
            (g (idx t) (imaPathX M f ℓ g lam idx x₀ t))
            (imaPathX M f ℓ g lam idx x₀ t)
            (imaPathXPrev M f ℓ g lam idx x₀ t) /
          (1 + lam (t + 1))) •
          g (idx t) (imaPathX M f ℓ g lam idx x₀ t) +
        (lam t / (1 + lam (t + 1))) •
          (imaPathX M f ℓ g lam idx x₀ t - imaPathXPrev M f ℓ g lam idx x₀ t) := by
  have hden : 1 + lam (t + 1) ≠ 0 := by linarith [hlam t]
  have hden' : lam (t + 1) + 1 ≠ 0 := by linarith [hlam t]
  rw [imaPathX_succ, imaPathZ_succ, imaPathZ_eq_add_smul_sub M f ℓ g hlam idx x₀ t]
  set xt := imaPathX M f ℓ g lam idx x₀ t
  set xPrev := imaPathXPrev M f ℓ g lam idx x₀ t
  set gt := g (idx t) xt
  set ηt := imaSpsSafeStepsize M (ℓ (idx t)) (lam t) (f (idx t)) gt xt xPrev
  have hc_x : lam (t + 1) / (lam (t + 1) + 1) + 1 / (lam (t + 1) + 1) = 1 := by
    field_simp [hden']
  have hc_lam : (1 / (lam (t + 1) + 1)) * lam t = lam t / (1 + lam (t + 1)) := by
    field_simp [hden, hden']; ring
  have hc_η : (1 / (lam (t + 1) + 1)) * ηt = ηt / (1 + lam (t + 1)) := by
    field_simp [hden, hden']; ring
  calc (lam (t + 1) / (lam (t + 1) + 1)) • xt +
        (1 / (lam (t + 1) + 1)) • (xt + lam t • (xt - xPrev) - ηt • gt)
      = (lam (t + 1) / (lam (t + 1) + 1) + 1 / (lam (t + 1) + 1)) • xt -
          ((1 / (lam (t + 1) + 1)) * ηt) • gt +
          ((1 / (lam (t + 1) + 1)) * lam t) • (xt - xPrev) := by module
    _ = xt - (ηt / (1 + lam (t + 1))) • gt + (lam t / (1 + lam (t + 1))) • (xt - xPrev) := by
        rw [hc_x, hc_η, hc_lam, one_smul]

/-- Stochastic version of `imaPathX_succ_eq_shb`: when `-1 < lam (k + 1)` for all `k`,
eliminating `z^t(ω)` rewrites `x^{t+1}(ω)` as a Stochastic Heavy Ball step. -/
theorem imaIterX_succ_eq_shb {Ω : Type*} {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) {lam : ℕ → ℝ} (hlam : ∀ k, -1 < lam (k + 1)) (ξ : ℕ → Ω → Fin n)
    (x₀ : H) (t : ℕ) (ω : Ω) :
    imaIterX M f ℓ g lam ξ x₀ (t + 1) ω =
      imaIterX M f ℓ g lam ξ x₀ t ω -
        (imaSpsSafeStepsize M (ℓ (ξ t ω)) (lam t) (f (ξ t ω))
            (g (ξ t ω) (imaIterX M f ℓ g lam ξ x₀ t ω))
            (imaIterX M f ℓ g lam ξ x₀ t ω)
            (imaIterXPrev M f ℓ g lam ξ x₀ t ω) /
          (1 + lam (t + 1))) •
          g (ξ t ω) (imaIterX M f ℓ g lam ξ x₀ t ω) +
        (lam t / (1 + lam (t + 1))) •
          (imaIterX M f ℓ g lam ξ x₀ t ω - imaIterXPrev M f ℓ g lam ξ x₀ t ω) :=
  imaPathX_succ_eq_shb M f ℓ g hlam (fun s ↦ ξ s ω) x₀ t

end ImaSpsSafe

section ImaShbCounterexample

private noncomputable def unitVec1 : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 1

private lemma norm_unitVec1 : ‖unitVec1‖ = 1 := by
  simp [unitVec1]

private lemma inner_unitVec1_self : ⟪unitVec1, unitVec1⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_unitVec1, one_pow]

private noncomputable def normSubgrad1 (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  if x = 0 then 0 else ‖x‖⁻¹ • x

private lemma normSubgrad1_mem_hilbertSubdiff (x : EuclideanSpace ℝ (Fin 1)) :
    normSubgrad1 x ∈ hilbertSubdiff (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖) x := by
  rw [mem_hilbertSubdiff_iff]
  intro y
  unfold normSubgrad1
  split_ifs with hx
  · subst hx; simp [norm_nonneg]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [inner_sub_right, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hxy : ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
    have hself : ‖x‖⁻¹ * ‖x‖ ^ 2 = ‖x‖ := by field_simp [hx_pos.ne']
    have hle : ‖x‖⁻¹ * ⟪x, y⟫_ℝ ≤ ‖y‖ := by
      calc ‖x‖⁻¹ * ⟪x, y⟫_ℝ ≤ ‖x‖⁻¹ * (‖x‖ * ‖y‖) :=
            mul_le_mul_of_nonneg_left hxy (inv_nonneg.mpr hx_pos.le)
        _ = ‖y‖ := inv_mul_cancel_left₀ hx_pos.ne' ‖y‖
    linarith

private lemma normSubgrad1_pos_smul {c : ℝ} (hc : 0 < c) :
    normSubgrad1 (c • unitVec1) = unitVec1 := by
  have hne : c • unitVec1 ≠ 0 := by
    rw [smul_ne_zero_iff]
    refine ⟨hc.ne', ?_⟩
    intro h0
    have hn := norm_unitVec1
    rw [h0, norm_zero] at hn
    norm_num at hn
  unfold normSubgrad1
  split_ifs with h0
  · exact absurd h0 hne
  · rw [norm_smul, norm_unitVec1, mul_one, Real.norm_eq_abs, abs_of_pos hc,
      smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

/-- **Counterexample to the printed IMA–SHB momentum relation (`1 + λ_{t+1} = λ_t * β_t`)**:
on `EuclideanSpace ℝ (Fin 1)` with `M = 1`, convex `1`-Lipschitz non-differentiable lower-bounded
objective `f 0 x = ‖x‖` (`ℓ 0 = 0`, global minimizer `0`), valid subgradient selection `g`, and
constant momentum schedule `lam = fun _ ↦ 9` (for which the repaired formula gives `β = 9 / 10`),
the printed relation `1 + lam 2 = lam 1 * β` forces `β = 10 / 9` and fails to reproduce the
`(IMA)` iterate `x^2` at step `t = 1`. -/
theorem not_ima_shb_printed_beta_rel :
    ∃ (f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (ℓ : Fin 1 → ℝ)
      (g : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (idx : ℕ → Fin 1)
      (x₀ : EuclideanSpace ℝ (Fin 1)),
      (∀ i, ConvexOn ℝ Set.univ (f i)) ∧
      (∀ i u v, |f i u - f i v| ≤ 1 * ‖u - v‖) ∧
      (∀ i, ¬ Differentiable ℝ (f i)) ∧
      (∀ i x, ℓ i ≤ f i x) ∧
      (∃ xStar, ∀ x, empiricalRisk f xStar ≤ empiricalRisk f x) ∧
      (∀ i x, g i x ∈ hilbertSubdiff (f i) x) ∧
      let lam : ℕ → ℝ := fun _ ↦ 9
      let x₁ := imaPathX 1 f ℓ g lam idx x₀ 1
      let x₀' := imaPathXPrev 1 f ℓ g lam idx x₀ 1
      let x₂ := imaPathX 1 f ℓ g lam idx x₀ 2
      let g₁ := g (idx 1) x₁
      let η₁ := imaSpsSafeStepsize 1 (ℓ (idx 1)) (lam 1) (f (idx 1)) g₁ x₁ x₀'
      ¬ ∃ (β γHat : ℝ),
        1 + lam 2 = lam 1 * β ∧
        η₁ = (1 + lam 2) * γHat ∧
        x₂ = x₁ - γHat • g₁ + β • (x₁ - x₀') := by
  refine ⟨fun _ x ↦ ‖x‖, fun _ ↦ 0, fun _ ↦ normSubgrad1, fun _ ↦ 0, (10 : ℝ) • unitVec1,
    fun _ ↦ convexOn_univ_norm,
    fun _ u v ↦ by simpa using abs_norm_sub_norm_le u v,
    fun _ hd ↦ not_differentiableAt_norm_zero (EuclideanSpace ℝ (Fin 1)) (hd 0),
    fun _ x ↦ norm_nonneg x,
    ⟨0, fun x ↦ by simp [empiricalRisk_def, norm_nonneg]⟩,
    fun _ x ↦ normSubgrad1_mem_hilbertSubdiff x, ?_⟩
  dsimp only
  set f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ ‖x‖
  set ℓ : Fin 1 → ℝ := fun _ ↦ 0
  set g : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ normSubgrad1
  set lam : ℕ → ℝ := fun _ ↦ 9
  set idx : ℕ → Fin 1 := fun _ ↦ 0
  set x₀ : EuclideanSpace ℝ (Fin 1) := (10 : ℝ) • unitVec1
  have hg0 : g (idx 0) x₀ = unitVec1 := normSubgrad1_pos_smul (by norm_num : (0 : ℝ) < 10)
  have hη0 : imaSpsSafeStepsize 1 (ℓ (idx 0)) (lam 0) (f (idx 0)) (g (idx 0) x₀) x₀ x₀ = 10 := by
    rw [imaSpsSafeStepsize_def, hg0]
    simp [f, ℓ, x₀, norm_smul, norm_unitVec1]
  have hz1 : imaPathZ 1 f ℓ g lam idx x₀ 1 = 0 := by
    rw [imaPathZ_succ, imaPathZ_zero, imaPathX_zero, imaPathXPrev_zero, hη0, hg0]
    exact sub_self x₀
  have hx1 : imaPathX 1 f ℓ g lam idx x₀ 1 = (9 : ℝ) • unitVec1 := by
    rw [imaPathX_succ, imaPathX_zero, hz1]
    simp only [lam, smul_zero, add_zero, x₀, smul_smul]
    congr 1; norm_num
  have hg1 : g (idx 1) (imaPathX 1 f ℓ g lam idx x₀ 1) = unitVec1 := by
    rw [hx1]; exact normSubgrad1_pos_smul (by norm_num : (0 : ℝ) < 9)
  have hinner1 : ⟪unitVec1, (9 : ℝ) • unitVec1 - (10 : ℝ) • unitVec1⟫_ℝ = -1 := by
    have hsub : (9 : ℝ) • unitVec1 - (10 : ℝ) • unitVec1 = (-1 : ℝ) • unitVec1 := by module
    rw [hsub, real_inner_smul_right, inner_unitVec1_self]; norm_num
  have hη1 : imaSpsSafeStepsize 1 (ℓ (idx 1)) (lam 1) (f (idx 1))
      (g (idx 1) (imaPathX 1 f ℓ g lam idx x₀ 1))
      (imaPathX 1 f ℓ g lam idx x₀ 1)
      (imaPathXPrev 1 f ℓ g lam idx x₀ 1) = 0 := by
    rw [imaSpsSafeStepsize_def, hg1, imaPathXPrev_succ, imaPathX_zero, hx1]
    simp only [f, ℓ, lam, x₀, hinner1, norm_smul, norm_unitVec1, Real.norm_eq_abs]
    norm_num
  have hz2 : imaPathZ 1 f ℓ g lam idx x₀ 2 = 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, imaPathZ_succ, hz1, hη1, zero_smul, sub_zero]
  have hx2 : imaPathX 1 f ℓ g lam idx x₀ 2 = (81 / 10 : ℝ) • unitVec1 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, imaPathX_succ, hx1, hz2]
    simp only [lam, smul_zero, add_zero, smul_smul]
    congr 1; norm_num
  rintro ⟨β, γHat, hβ, hγ, heq⟩
  rw [hη1] at hγ
  have hβ_val : β = 10 / 9 := by linarith
  have hγ_val : γHat = 0 := by linarith
  rw [hx2, hx1, imaPathXPrev_succ, imaPathX_zero, hγ_val, hβ_val, zero_smul] at heq
  have hdiff : ((81 / 10 : ℝ) - (9 - 10 / 9)) • unitVec1 = 0 := by
    have h1 : (9 : ℝ) • unitVec1 - 0 +
        (10 / 9 : ℝ) • ((9 : ℝ) • unitVec1 - x₀) = (9 - 10 / 9 : ℝ) • unitVec1 := by
      simp only [x₀]; module
    rw [h1] at heq
    rw [sub_smul, heq, sub_self]
  rcases smul_eq_zero.mp hdiff with hscalar | hvec
  · norm_num at hscalar
  · have hn := norm_unitVec1
    rw [hvec, norm_zero] at hn
    norm_num at hn

end ImaShbCounterexample

/-! ### Exponential Moving-Average Safeguard Smoothing (Appendix E) -/

section SmoothSafeguard

variable {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]

private noncomputable def spsSmoothSafePair {n : ℕ} (β : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) : ℕ → H × ℝ
  | 0 => (x₀, ‖g (idx 0) x₀‖ ^ 2)
  | t + 1 =>
    let state := spsSmoothSafePair β f ℓ g idx x₀ t
    let x := state.1
    let M := state.2
    let xNext := spsSafeStep M (ℓ (idx t)) (f (idx t)) (g (idx t) x) x
    let MNext := β * M + (1 - β) * ‖g (idx (t + 1)) xNext‖ ^ 2
    (xNext, MNext)

/-- Pathwise safeguarded SPS iterate sequence `x^t` coupled with the exponential moving-average
safeguard `M_t = β * M_{t-1} + (1 - β) * ‖g_{i_t}(x^t)‖ ^ 2` initialized at
`M_0 = ‖g_{i_0}(x^0)‖ ^ 2`. -/
noncomputable def spsSmoothSafePathIter {n : ℕ} (β : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) (t : ℕ) : H :=
  (spsSmoothSafePair β f ℓ g idx x₀ t).1

/-- Exponential moving-average safeguard sequence `M_t` coupled with `spsSmoothSafePathIter`,
satisfying `M_0 = ‖g (idx 0) x₀‖ ^ 2` and
`M_{t+1} = β * M_t + (1 - β) * ‖g (idx (t + 1)) x_{t+1}‖ ^ 2`. -/
noncomputable def smoothSafeguard {n : ℕ} (β : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) (t : ℕ) : ℝ :=
  (spsSmoothSafePair β f ℓ g idx x₀ t).2

@[simp, grind =]
theorem spsSmoothSafePathIter_zero {n : ℕ} (β : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) :
    spsSmoothSafePathIter β f ℓ g idx x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem smoothSafeguard_zero {n : ℕ} (β : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) :
    smoothSafeguard β f ℓ g idx x₀ 0 = ‖g (idx 0) x₀‖ ^ 2 := by rfl

@[simp, grind =]
theorem spsSmoothSafePathIter_succ {n : ℕ} (β : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) (t : ℕ) :
    spsSmoothSafePathIter β f ℓ g idx x₀ (t + 1) =
      spsSafeStep (smoothSafeguard β f ℓ g idx x₀ t) (ℓ (idx t)) (f (idx t))
        (g (idx t) (spsSmoothSafePathIter β f ℓ g idx x₀ t))
        (spsSmoothSafePathIter β f ℓ g idx x₀ t) := by rfl

@[simp, grind =]
theorem smoothSafeguard_succ {n : ℕ} (β : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) (t : ℕ) :
    smoothSafeguard β f ℓ g idx x₀ (t + 1) =
      β * smoothSafeguard β f ℓ g idx x₀ t +
        (1 - β) * ‖g (idx (t + 1)) (spsSmoothSafePathIter β f ℓ g idx x₀ (t + 1))‖ ^ 2 := by rfl

theorem spsSmoothSafePathIter_def {n : ℕ} (β : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) (t : ℕ) :
    spsSmoothSafePathIter β f ℓ g idx x₀ t =
      match t with
      | 0 => x₀
      | s + 1 =>
        spsSafeStep (smoothSafeguard β f ℓ g idx x₀ s) (ℓ (idx s)) (f (idx s))
          (g (idx s) (spsSmoothSafePathIter β f ℓ g idx x₀ s))
          (spsSmoothSafePathIter β f ℓ g idx x₀ s) := by
  cases t <;> rfl

theorem smoothSafeguard_def {n : ℕ} (β : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) (t : ℕ) :
    smoothSafeguard β f ℓ g idx x₀ t =
      match t with
      | 0 => ‖g (idx 0) x₀‖ ^ 2
      | s + 1 =>
        β * smoothSafeguard β f ℓ g idx x₀ s +
          (1 - β) * ‖g (idx (s + 1)) (spsSmoothSafePathIter β f ℓ g idx x₀ (s + 1))‖ ^ 2 := by
  cases t <;> rfl

/-- Stochastic smoothed-safeguard SPS iterate process driven by `ξ : ℕ → Ω → Fin n`. -/
noncomputable def spsSmoothSafeIter {Ω : Type*} {n : ℕ} (β : ℝ) (f : Fin n → H → ℝ)
    (ℓ : Fin n → ℝ) (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) : H :=
  spsSmoothSafePathIter β f ℓ g (fun s ↦ ξ s ω) x₀ t

/-- Stochastic exponential moving-average safeguard process `M_t(ω)` driven by
`ξ : ℕ → Ω → Fin n`. -/
noncomputable def smoothSafeguardIter {Ω : Type*} {n : ℕ} (β : ℝ) (f : Fin n → H → ℝ)
    (ℓ : Fin n → ℝ) (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) : ℝ :=
  smoothSafeguard β f ℓ g (fun s ↦ ξ s ω) x₀ t

theorem spsSmoothSafeIter_def {Ω : Type*} {n : ℕ} (β : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) :
    spsSmoothSafeIter β f ℓ g ξ x₀ t ω =
      spsSmoothSafePathIter β f ℓ g (fun s ↦ ξ s ω) x₀ t := by rfl

theorem smoothSafeguardIter_def {Ω : Type*} {n : ℕ} (β : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) :
    smoothSafeguardIter β f ℓ g ξ x₀ t ω =
      smoothSafeguard β f ℓ g (fun s ↦ ξ s ω) x₀ t := by rfl

@[simp, grind =]
theorem spsSmoothSafeIter_zero {Ω : Type*} {n : ℕ} (β : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H) (ω : Ω) :
    spsSmoothSafeIter β f ℓ g ξ x₀ 0 ω = x₀ := by rfl

@[simp, grind =]
theorem smoothSafeguardIter_zero {Ω : Type*} {n : ℕ} (β : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H) (ω : Ω) :
    smoothSafeguardIter β f ℓ g ξ x₀ 0 ω = ‖g (ξ 0 ω) x₀‖ ^ 2 := by rfl

@[simp, grind =]
theorem spsSmoothSafeIter_succ {Ω : Type*} {n : ℕ} (β : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) :
    spsSmoothSafeIter β f ℓ g ξ x₀ (t + 1) ω =
      spsSafeStep (smoothSafeguardIter β f ℓ g ξ x₀ t ω) (ℓ (ξ t ω)) (f (ξ t ω))
        (g (ξ t ω) (spsSmoothSafeIter β f ℓ g ξ x₀ t ω))
        (spsSmoothSafeIter β f ℓ g ξ x₀ t ω) := by rfl

@[simp, grind =]
theorem smoothSafeguardIter_succ {Ω : Type*} {n : ℕ} (β : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) :
    smoothSafeguardIter β f ℓ g ξ x₀ (t + 1) ω =
      β * smoothSafeguardIter β f ℓ g ξ x₀ t ω +
        (1 - β) * ‖g (ξ (t + 1) ω) (spsSmoothSafeIter β f ℓ g ξ x₀ (t + 1) ω)‖ ^ 2 := by rfl

/-- For smoothing weight `β ∈ [0, 1]`, the exponential moving-average safeguard `smoothSafeguard`
is nonnegative at every iteration `t`. -/
theorem smoothSafeguard_nonneg {n : ℕ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (f : Fin n → H → ℝ)
    (ℓ : Fin n → ℝ) (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) (t : ℕ) :
    0 ≤ smoothSafeguard β f ℓ g idx x₀ t := by
  induction t with
  | zero => exact sq_nonneg _
  | succ t ih =>
    rw [smoothSafeguard_succ]
    exact add_nonneg (mul_nonneg hβ0 ih) (mul_nonneg (sub_nonneg.mpr hβ1) (sq_nonneg _))

/-- For smoothing weight `β ∈ [0, 1]`, if every squared subgradient norm satisfies
`‖g i x‖ ^ 2 ≤ G ^ 2`, then `smoothSafeguard β f ℓ g idx x₀ t ≤ G ^ 2` for all `t`. -/
theorem smoothSafeguard_le_sq {n : ℕ} {β G : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ) {g : Fin n → H → H}
    (hg : ∀ i x, ‖g i x‖ ^ 2 ≤ G ^ 2) (idx : ℕ → Fin n) (x₀ : H) (t : ℕ) :
    smoothSafeguard β f ℓ g idx x₀ t ≤ G ^ 2 := by
  induction t with
  | zero => exact hg (idx 0) x₀
  | succ t ih =>
    rw [smoothSafeguard_succ]
    have hnext := hg (idx (t + 1)) (spsSmoothSafePathIter β f ℓ g idx x₀ (t + 1))
    calc β * smoothSafeguard β f ℓ g idx x₀ t +
          (1 - β) * ‖g (idx (t + 1)) (spsSmoothSafePathIter β f ℓ g idx x₀ (t + 1))‖ ^ 2
        ≤ β * G ^ 2 + (1 - β) * G ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left ih hβ0)
            (mul_le_mul_of_nonneg_left hnext (sub_nonneg.mpr hβ1))
      _ = G ^ 2 := by ring

end SmoothSafeguard

end Papers.arxiv_2512_02342
