module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Bonomi, Francesco Banelli, Antonio
   Terpin, "Particle Image Velocimetry Refinement via Consensus ADMM for Active Fluid Control",
   arXiv:2512.11695 (v3), https://arxiv.org/abs/2512.11695. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11695.ProximalData
public import Papers.arxiv_2512_11695.ConfidenceWeights

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Errata Counterexamples for Consensus ADMM PIV Refinement

Concrete counterexamples on scalar proximal subproblems and genuine flow-field and image-plane
carriers demonstrating four mathematical discrepancies in *Particle Image Velocimetry Refinement
via Consensus ADMM for Active Fluid Control* (`arXiv:2512.11695v3`).

## Main declarations

- `Papers.arxiv_2512_11695.erratum_v3_l2_closedform_witness`: counterexample to the v3 appendix
  squared-`ℓ₂` closed-form update (`eq:l2:closedform`), which scales `w_{i,ℓ}` linearly instead of
  quadratically as `w_{i,ℓ} ^ 2` under the inner-weighted data term (`eq:distributed_data_term`).
- `Papers.arxiv_2512_11695.erratum_v3_huber_closedform_witness`: counterexample to the v3
  appendix Huber closed-form update (`appendix:other-losses`), which evaluates
  `prox_{(1 / ρ) φ_δ}(w_{i,ℓ} r)` without `w_{i,ℓ} ^ 2` inside the proximal step or `w_{i,ℓ}⁻¹`
  outside, failing both for `w = 2` and at `w = 0`.
- `Papers.arxiv_2512_11695.erratum_inverse_compositional_proof_witness`: counterexample showing
  that the inverse-compositional identity, the shifted brightness error difference, and the
  origin-centered Taylor quadratic remainder bound in the v3 `prop:upper-bound-pe` proof all fail
  for a `[0, 255]`-bounded `C^∞` sinusoidal image with nonzero ground-truth displacement.
- `Papers.arxiv_2512_11695.erratum_unregularized_huber_pe_vs_gradAdjustedPE_witness`:
  counterexample to the unregularized (`λ_• = 0`) equivalence claim (`appendix:adjusted-uniform`)
  between `peWeights` and `gradAdjustedPEWeights` for the inner-weighted Huber loss (`δ = 1`),
  constructed on `[0, 255]`-bounded `C^∞` sinusoidal images with `∇ I₀ ≠ 0` and `0 < PE`.

## Source correspondence

Anchored to `sections/appendix.tex` (`arXiv:2512.11695v3`):

- `sections/appendix.tex` (`eq:l2:closedform`, L18): `erratum_v3_l2_closedform_witness`.
- `sections/appendix.tex` (`appendix:other-losses`, L24--36): `erratum_v3_huber_closedform_witness`.
- `sections/appendix.tex` (`prop:upper-bound-pe` proof, L90--103):
  `erratum_inverse_compositional_proof_witness`.
- `sections/appendix.tex` (`appendix:adjusted-uniform`, L150--153):
  `erratum_unregularized_huber_pe_vs_gradAdjustedPE_witness`.

## Formalization notes

1. `sections/appendix.tex` (`eq:l2:closedform`, L18) writes `(2 * w * a + ρ * c) / (2 * w + ρ)`,
   using `w` linearly instead of `w ^ 2` for the inner-weighted squared-`ℓ₂` proximal objective
   `sqLoss (w * (t - a)) + (ρ / 2) * (t - c) ^ 2`. At `ρ = 1`, `w = 2`, `a = 0`, `c = 5`, the
   literal formula yields `1` (objective `12`), whereas `l2ProxScalar 2 1 0 5 = 5 / 9` achieves the
   global minimum `100 / 9 < 12`.
2. `sections/appendix.tex` (`appendix:other-losses`, L24--36) evaluates the Huber local update as
   `a + prox_{(1 / ρ) φ_δ}(w * (c - a))`, omitting the `w ^ 2` scaling in `λ` and the outer `w⁻¹`
   rescaling (`huberProxScalar_eq_add_div_proximalMap`). At `ρ = 1`, `δ = 1`, `a = 0`, `c = 3`, this
   gives `5` (`23 / 2 > 7 / 2`) for `w = 2` vs. `huberProxScalar 2 1 1 0 3 = 1`, and `0`
   (`9 / 2 > 0`) for `w = 0` vs. `huberProxScalar 0 1 1 0 3 = 3`.
3. `sections/appendix.tex` (proof of `prop:upper-bound-pe`, L90--103) asserts
   `I₀(q - uHat) - I₁(q) = e`, `I₀(q - uStar) - I₀(q - uHat) = -e`, and a quadratic Taylor bound
   around `q` for `I₀(q - uStar) - I₀(q - uHat)`, all of which fail when `uStar ≠ 0`.
4. `sections/appendix.tex` (`appendix:adjusted-uniform`, L150--153) states that when `λ_• = 0`,
   `peWeights` and `gradAdjustedPEWeights` yield the same consensus variables. For the
   inner-weighted Huber loss (`Optimization.huber 1`), scaling the inner residual by `‖∇ I₀‖ = 10`
   shifts the quadratic-to-linear transition threshold and strictly alters the global minimizer.
-/

public section

open scoped InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2512_11695

/-! ### Appendix closed-form proximal errata (`appendix.tex`) -/

section AppendixClosedForms

/-- Counterexample to the `arXiv:2512.11695v3` appendix squared-`ℓ₂` closed-form update
(`sections/appendix.tex`, `eq:l2:closedform`, L18), which uses the linear weight `2 * w` instead
of `2 * w ^ 2` for the inner-weighted data term `sqLoss (w * (t - a))`. For `ρ = 1`, `w = 2`,
`a = 0`, and `c = 5`, the literal formula evaluates to `1` with objective `12`, whereas the true
global minimizer `l2ProxScalar 2 1 0 5 = 5 / 9` achieves `100 / 9 < 12`. -/
theorem erratum_v3_l2_closedform_witness :
    let ρ : ℝ := 1
    let w : ℝ := 2
    let a : ℝ := 0
    let c : ℝ := 5
    let tSource : ℝ := (2 * w * a + ρ * c) / (2 * w + ρ)
    0 < ρ ∧ 0 < w ∧
      l2ProxScalar w ρ a c = 5 / 9 ∧
      tSource = 1 ∧
      tSource ≠ l2ProxScalar w ρ a c ∧
      sqLoss (w * (l2ProxScalar w ρ a c - a)) + (ρ / 2) * (l2ProxScalar w ρ a c - c) ^ 2 =
        100 / 9 ∧
      sqLoss (w * (tSource - a)) + (ρ / 2) * (tSource - c) ^ 2 = 12 ∧
      sqLoss (w * (l2ProxScalar w ρ a c - a)) + (ρ / 2) * (l2ProxScalar w ρ a c - c) ^ 2 <
        sqLoss (w * (tSource - a)) + (ρ / 2) * (tSource - c) ^ 2 ∧
      (∀ s : ℝ,
        sqLoss (w * (l2ProxScalar w ρ a c - a)) + (ρ / 2) * (l2ProxScalar w ρ a c - c) ^ 2 ≤
          sqLoss (w * (s - a)) + (ρ / 2) * (s - c) ^ 2) := by
  intro ρ w a c tSource
  have htrue : l2ProxScalar w ρ a c = 5 / 9 := by
    rw [l2ProxScalar_def]
    norm_num [w, ρ, a, c]
  have hsrc : tSource = 1 := by
    dsimp only [tSource, w, ρ, a, c]
    norm_num
  have hobj_true :
      sqLoss (w * (l2ProxScalar w ρ a c - a)) + (ρ / 2) * (l2ProxScalar w ρ a c - c) ^ 2 =
        100 / 9 := by
    rw [htrue, sqLoss_def]
    norm_num [w, ρ, a, c]
  have hobj_src : sqLoss (w * (tSource - a)) + (ρ / 2) * (tSource - c) ^ 2 = 12 := by
    rw [hsrc, sqLoss_def]
    norm_num [w, ρ, a, c]
  have hmin : ∀ s : ℝ,
      sqLoss (w * (l2ProxScalar w ρ a c - a)) + (ρ / 2) * (l2ProxScalar w ρ a c - c) ^ 2 ≤
        sqLoss (w * (s - a)) + (ρ / 2) * (s - c) ^ 2 :=
    (isMin_l2ProxScalar_iff (by norm_num : 0 ≤ w) (by norm_num : 0 < ρ) a c
      (l2ProxScalar w ρ a c)).mpr rfl
  refine ⟨by norm_num, by norm_num, htrue, hsrc, ?_, hobj_true, hobj_src, ?_, hmin⟩
  · rw [htrue, hsrc]
    norm_num
  · rw [hobj_true, hobj_src]
    norm_num

/-- Counterexample to the `arXiv:2512.11695v3` appendix Huber closed-form update
(`sections/appendix.tex`, `appendix:other-losses`, L24--36), which uses `λ = 1 / ρ` and
`v = w * (c - a)` in `a + prox_{λ φ_δ}(v)` without `w ^ 2` inside `λ` or outer `w⁻¹` rescaling.
For `ρ = 1`, `δ = 1`, `a = 0`, and `c = 3`:
1. at `w = 2`, the source update yields `5` (objective `23 / 2`) vs. the true global minimizer
   `huberProxScalar 2 1 1 0 3 = 1` (objective `7 / 2`); and
2. at `w = 0`, the source update collapses to `0` (objective `9 / 2`) vs. the true global minimizer
   `huberProxScalar 0 1 1 0 3 = 3` (objective `0`). -/
theorem erratum_v3_huber_closedform_witness :
    let ρ : ℝ := 1
    let δ : ℝ := 1
    let a : ℝ := 0
    let c : ℝ := 3
    let lam : ℝ≥0 := ⟨1 / ρ, by norm_num [ρ]⟩
    let wPos : ℝ := 2
    let tSourcePos : ℝ :=
      a + TauCeti.proximalMap (fun s : ℝ ↦ (Optimization.huber δ s : EReal)) lam
        (wPos * (c - a))
    let tSourceZero : ℝ :=
      a + TauCeti.proximalMap (fun s : ℝ ↦ (Optimization.huber δ s : EReal)) lam
        ((0 : ℝ) * (c - a))
    0 < ρ ∧ 0 ≤ δ ∧ 0 < wPos ∧
      huberProxScalar wPos ρ δ a c = 1 ∧
      tSourcePos = 5 ∧
      tSourcePos ≠ huberProxScalar wPos ρ δ a c ∧
      Optimization.huber δ (wPos * (huberProxScalar wPos ρ δ a c - a)) +
          (ρ / 2) * (huberProxScalar wPos ρ δ a c - c) ^ 2 = 7 / 2 ∧
      Optimization.huber δ (wPos * (tSourcePos - a)) + (ρ / 2) * (tSourcePos - c) ^ 2 = 23 / 2 ∧
      Optimization.huber δ (wPos * (huberProxScalar wPos ρ δ a c - a)) +
          (ρ / 2) * (huberProxScalar wPos ρ δ a c - c) ^ 2 <
        Optimization.huber δ (wPos * (tSourcePos - a)) + (ρ / 2) * (tSourcePos - c) ^ 2 ∧
      (∀ s : ℝ,
        Optimization.huber δ (wPos * (huberProxScalar wPos ρ δ a c - a)) +
            (ρ / 2) * (huberProxScalar wPos ρ δ a c - c) ^ 2 ≤
          Optimization.huber δ (wPos * (s - a)) + (ρ / 2) * (s - c) ^ 2) ∧
      (huberProxScalar 0 ρ δ a c = 3 ∧
        tSourceZero = 0 ∧
        tSourceZero ≠ huberProxScalar 0 ρ δ a c ∧
        Optimization.huber δ ((0 : ℝ) * (huberProxScalar 0 ρ δ a c - a)) +
            (ρ / 2) * (huberProxScalar 0 ρ δ a c - c) ^ 2 = 0 ∧
        Optimization.huber δ ((0 : ℝ) * (tSourceZero - a)) +
            (ρ / 2) * (tSourceZero - c) ^ 2 = 9 / 2 ∧
        Optimization.huber δ ((0 : ℝ) * (huberProxScalar 0 ρ δ a c - a)) +
            (ρ / 2) * (huberProxScalar 0 ρ δ a c - c) ^ 2 <
          Optimization.huber δ ((0 : ℝ) * (tSourceZero - a)) +
            (ρ / 2) * (tSourceZero - c) ^ 2 ∧
        ∀ s : ℝ,
          Optimization.huber δ ((0 : ℝ) * (huberProxScalar 0 ρ δ a c - a)) +
              (ρ / 2) * (huberProxScalar 0 ρ δ a c - c) ^ 2 ≤
            Optimization.huber δ ((0 : ℝ) * (s - a)) + (ρ / 2) * (s - c) ^ 2) := by
  intro ρ δ a c lam wPos tSourcePos tSourceZero
  have hlam_pos : (0 : ℝ≥0) < lam := by
    change (0 : ℝ) < 1 / ρ
    norm_num [ρ]
  have hlam_coe : (lam : ℝ) = 1 := by
    change 1 / ρ = 1
    norm_num [ρ]
  have htrue_pos : huberProxScalar wPos ρ δ a c = 1 := by
    rw [huberProxScalar_def]
    dsimp only [wPos, ρ, δ, a, c]
    norm_num
  have hsrc_pos : tSourcePos = 5 := by
    dsimp only [tSourcePos]
    rw [proximalMap_huber_eq (by norm_num [δ]) hlam_pos, hlam_coe]
    dsimp only [wPos, δ, a, c]
    norm_num
  have hobj_true_pos :
      Optimization.huber δ (wPos * (huberProxScalar wPos ρ δ a c - a)) +
          (ρ / 2) * (huberProxScalar wPos ρ δ a c - c) ^ 2 = 7 / 2 := by
    rw [htrue_pos, huber_eq_piecewise]
    dsimp only [wPos, ρ, δ, a, c]
    norm_num
  have hobj_src_pos :
      Optimization.huber δ (wPos * (tSourcePos - a)) + (ρ / 2) * (tSourcePos - c) ^ 2 = 23 / 2 := by
    rw [hsrc_pos, huber_eq_piecewise]
    dsimp only [wPos, ρ, δ, a, c]
    norm_num
  have hmin_pos : ∀ s : ℝ,
      Optimization.huber δ (wPos * (huberProxScalar wPos ρ δ a c - a)) +
          (ρ / 2) * (huberProxScalar wPos ρ δ a c - c) ^ 2 ≤
        Optimization.huber δ (wPos * (s - a)) + (ρ / 2) * (s - c) ^ 2 :=
    (isMin_huberProxScalar_iff (by norm_num [wPos]) (by norm_num [ρ]) (by norm_num [δ]) a c
      (huberProxScalar wPos ρ δ a c)).mpr rfl
  have htrue_zero : huberProxScalar 0 ρ δ a c = 3 :=
    huberProxScalar_zero_weight (by norm_num [ρ]) δ a c
  have hsrc_zero : tSourceZero = 0 := by
    dsimp only [tSourceZero]
    rw [proximalMap_huber_eq (by norm_num [δ]) hlam_pos, hlam_coe]
    dsimp only [δ, a, c]
    norm_num
  have hobj_true_zero :
      Optimization.huber δ ((0 : ℝ) * (huberProxScalar 0 ρ δ a c - a)) +
          (ρ / 2) * (huberProxScalar 0 ρ δ a c - c) ^ 2 = 0 := by
    rw [htrue_zero, huber_eq_piecewise]
    dsimp only [ρ, δ, a, c]
    norm_num
  have hobj_src_zero :
      Optimization.huber δ ((0 : ℝ) * (tSourceZero - a)) + (ρ / 2) * (tSourceZero - c) ^ 2 =
        9 / 2 := by
    rw [hsrc_zero, huber_eq_piecewise]
    dsimp only [ρ, δ, a, c]
    norm_num
  have hmin_zero : ∀ s : ℝ,
      Optimization.huber δ ((0 : ℝ) * (huberProxScalar 0 ρ δ a c - a)) +
          (ρ / 2) * (huberProxScalar 0 ρ δ a c - c) ^ 2 ≤
        Optimization.huber δ ((0 : ℝ) * (s - a)) + (ρ / 2) * (s - c) ^ 2 :=
    (isMin_huberProxScalar_iff le_rfl (by norm_num [ρ]) (by norm_num [δ]) a c
      (huberProxScalar 0 ρ δ a c)).mpr rfl
  refine ⟨by norm_num, by norm_num, by norm_num, htrue_pos, hsrc_pos, ?_, hobj_true_pos,
    hobj_src_pos, ?_, hmin_pos, htrue_zero, hsrc_zero, ?_, hobj_true_zero, hobj_src_zero, ?_,
    hmin_zero⟩
  · rw [htrue_pos, hsrc_pos]
    norm_num
  · rw [hobj_true_pos, hobj_src_pos]
    norm_num
  · rw [htrue_zero, hsrc_zero]
    norm_num
  · rw [hobj_true_zero, hobj_src_zero]
    norm_num

end AppendixClosedForms

/-! ### Inverse-compositional variance-bound proof erratum (`appendix.tex`) -/

section InverseCompositionalProof

private lemma hasLipschitzGrad_sin_first_coord (c a : ℝ) :
    TauCeti.HasLipschitzGrad |a|
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ c + a * Real.sin (p 0))
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ (a * Real.cos (p 0)) • WithLp.toLp 2 ![1, 0]) := by
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hv_sq : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      rw [show v 0 = 1 from rfl, show v 1 = 0 from rfl]
      norm_num
    nlinarith [norm_nonneg v]
  have hinner : ∀ p : EuclideanSpace ℝ (Fin 2), ⟪v, p⟫ = p 0 := fun p ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
    rw [show v 0 = 1 from rfl, show v 1 = 0 from rfl]
    ring
  refine ⟨abs_nonneg a, fun p ↦ ?_, fun x y ↦ ?_⟩
  · have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪v, z⟫) (innerSL ℝ v) p :=
      (innerSL ℝ v).hasFDerivAt
    have hsin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.sin ⟪v, z⟫)
        (Real.cos ⟪v, p⟫ • innerSL ℝ v) p :=
      (Real.hasDerivAt_sin ⟪v, p⟫).comp_hasFDerivAt p hlin
    have hmul := (hsin.const_mul a).const_add c
    have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ c + a * Real.sin ⟪v, z⟫) =
        fun z ↦ c + a * Real.sin (z 0) := by
      ext z
      rw [hinner z]
    rw [heq] at hmul
    refine hmul.congr_fderiv ?_
    ext w
    simp [v, hinner p, mul_assoc]
  · have hsub : (a * Real.cos (x 0)) • v - (a * Real.cos (y 0)) • v =
        (a * (Real.cos (x 0) - Real.cos (y 0))) • v := by
      rw [← sub_smul]
      congr 1
      ring
    rw [hsub, norm_smul, hv_sq, mul_one, Real.norm_eq_abs, abs_mul]
    have hcos : |Real.cos (x 0) - Real.cos (y 0)| ≤ |x 0 - y 0| := by
      simpa [Real.dist_eq, NNReal.coe_one, one_mul] using
        Real.lipschitzWith_cos.dist_le_mul (x 0) (y 0)
    have hcs : |x 0 - y 0| ≤ ‖x - y‖ := by
      rw [← PiLp.sub_apply, ← hinner (x - y)]
      simpa [hv_sq] using abs_real_inner_le_norm v (x - y)
    exact mul_le_mul_of_nonneg_left (hcos.trans hcs) (abs_nonneg a)

/-- Counterexample showing that three intermediate steps in the `arXiv:2512.11695v3` proof of
`prop:upper-bound-pe` (`sections/appendix.tex`, L90--103) fail even for a `[0, 255]`-bounded
`C^∞` image `I₀(p) = 128 + 50 sin(p₀)` with Lipschitz gradient constant `50` (Taylor remainder
constant `C = 25`) satisfying exact spatial brightness constancy at `uStar = (π / 2, 0)` and
`q = 0`:
1. the inverse-compositional residual identity `I₀(q - uHat) - I₁(q) = e` (L93) fails at `(π, 0)`;
2. the shifted difference `I₀(q - uStar) - I₀(q - uHat) = -e` (L98--101) fails at `(π, 0)`; and
3. the quadratic Taylor remainder inequality around `q` for `I₀(q - uStar) - I₀(q - uHat)`
   (L102--103) fails at `(π / 2 + 1 / 10, 0)`, where
   `(50 / 2) * ‖uHat₂ - uStar‖ ^ 2 = 1 / 4 < 5`. -/
theorem erratum_inverse_compositional_proof_witness :
    let I₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ 128 + 50 * Real.sin (p 0)
    let gradI₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ (50 * Real.cos (p 0)) • WithLp.toLp 2 ![1, 0]
    let uStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 2, 0]
    let I₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ I₀ (p - uStar)
    let q : EuclideanSpace ℝ (Fin 2) := 0
    let uHat₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi, 0]
    let uHat₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 2 + 1 / 10, 0]
    let e₁ : ℝ := I₀ q - I₁ (q + uHat₁)
    (∀ p, 0 ≤ I₀ p ∧ I₀ p ≤ 255) ∧
      (∀ p, 0 ≤ I₁ p ∧ I₁ p ≤ 255) ∧
      ContDiff ℝ ⊤ I₀ ∧
      TauCeti.HasLipschitzGrad 50 I₀ gradI₀ ∧
      IsSpatialBrightnessConstancy I₀ I₁ uStar ∧
      I₀ (q - uHat₁) - I₁ q = 50 ∧
      e₁ = -50 ∧
      I₀ (q - uHat₁) - I₁ q ≠ e₁ ∧
      I₀ (q - uStar) - I₀ (q - uHat₁) = -50 ∧
      -e₁ = 50 ∧
      I₀ (q - uStar) - I₀ (q - uHat₁) ≠ -e₁ ∧
      (50 / 2 : ℝ) * ‖uHat₂ - uStar‖ ^ 2 = 1 / 4 ∧
      5 < |I₀ (q - uStar) - I₀ (q - uHat₂) - ⟪gradI₀ q, uHat₂ - uStar⟫_ℝ| ∧
      (50 / 2 : ℝ) * ‖uHat₂ - uStar‖ ^ 2 <
        |I₀ (q - uStar) - I₀ (q - uHat₂) - ⟪gradI₀ q, uHat₂ - uStar⟫_ℝ| := by
  intro I₀ gradI₀ uStar I₁ q uHat₁ uHat₂ e₁
  have hbd₀ : ∀ p : EuclideanSpace ℝ (Fin 2), 0 ≤ I₀ p ∧ I₀ p ≤ 255 := fun p ↦ by
    have hsin : -1 ≤ Real.sin (p 0) ∧ Real.sin (p 0) ≤ 1 :=
      ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
    dsimp only [I₀]
    constructor <;> linarith
  have hbd₁ : ∀ p : EuclideanSpace ℝ (Fin 2), 0 ≤ I₁ p ∧ I₁ p ≤ 255 := fun p ↦ hbd₀ (p - uStar)
  have hsmooth : ContDiff ℝ ⊤ I₀ := by
    have hcoord : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
    exact contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp hcoord))
  have hlip : TauCeti.HasLipschitzGrad 50 I₀ gradI₀ := by
    have h := hasLipschitzGrad_sin_first_coord 128 50
    rwa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 50)] at h
  have hbc : IsSpatialBrightnessConstancy I₀ I₁ uStar := fun p ↦ by
    simp [I₁]
  have hq0 : q 0 = 0 := rfl
  have hI₀q : I₀ q = 128 := by
    simp [I₀, hq0]
  have hI₀_uStar : I₀ (q - uStar) = 78 := by
    have harg : (q - uStar) 0 = -(Real.pi / 2) := by
      simp [q, uStar]
    dsimp only [I₀]
    rw [harg, Real.sin_neg, Real.sin_pi_div_two]
    norm_num
  have hI₁q : I₁ q = 78 := by
    simpa [I₁] using hI₀_uStar
  have hI₀_uHat₁ : I₀ (q - uHat₁) = 128 := by
    have harg : (q - uHat₁) 0 = -Real.pi := by
      simp [q, uHat₁]
    dsimp only [I₀]
    rw [harg, Real.sin_neg, Real.sin_pi]
    norm_num
  have he₁_val : e₁ = -50 := by
    have harg : (q + uHat₁ - uStar) 0 = Real.pi / 2 := by
      simp [q, uHat₁, uStar]
      ring
    dsimp only [e₁, I₁]
    rw [hI₀q]
    dsimp only [I₀]
    rw [harg, Real.sin_pi_div_two]
    norm_num
  have hinv_eq : I₀ (q - uHat₁) - I₁ q = 50 := by
    rw [hI₀_uHat₁, hI₁q]
    norm_num
  have hinv_ne : I₀ (q - uHat₁) - I₁ q ≠ e₁ := by
    rw [hinv_eq, he₁_val]
    norm_num
  have hgt_eq : I₀ (q - uStar) - I₀ (q - uHat₁) = -50 := by
    rw [hI₀_uStar, hI₀_uHat₁]
    norm_num
  have hneg_e₁ : -e₁ = 50 := by
    rw [he₁_val]
    norm_num
  have hgt_ne : I₀ (q - uStar) - I₀ (q - uHat₁) ≠ -e₁ := by
    rw [hgt_eq, hneg_e₁]
    norm_num
  have hdiff_sq : ‖uHat₂ - uStar‖ ^ 2 = (1 / 10 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 : (uHat₂ - uStar) 0 = 1 / 10 := by
      simp [uHat₂, uStar]
    have h1 : (uHat₂ - uStar) 1 = 0 := by
      simp [uHat₂, uStar]
    simp only [Real.norm_eq_abs, sq_abs, h0, h1]
    norm_num
  have hquad_rhs : (50 / 2 : ℝ) * ‖uHat₂ - uStar‖ ^ 2 = 1 / 4 := by
    rw [hdiff_sq]
    norm_num
  have hinner_val : ⟪gradI₀ q, uHat₂ - uStar⟫_ℝ = 5 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
    have hg0 : gradI₀ q 0 = 50 := by
      simp [gradI₀, hq0]
    have hg1 : gradI₀ q 1 = 0 := by
      simp [gradI₀]
    have hd0 : (uHat₂ - uStar) 0 = 1 / 10 := by
      simp [uHat₂, uStar]
    have hd1 : (uHat₂ - uStar) 1 = 0 := by
      simp [uHat₂, uStar]
    rw [hg0, hg1, hd0, hd1]
    norm_num
  have hrem_eq :
      I₀ (q - uStar) - I₀ (q - uHat₂) - ⟪gradI₀ q, uHat₂ - uStar⟫_ℝ =
        -(55 - 50 * Real.cos (1 / 10)) := by
    have harg : (q - uHat₂) 0 = -(Real.pi / 2 + 1 / 10) := by
      simp [q, uHat₂]
    have hI₀_uHat₂ : I₀ (q - uHat₂) = 128 - 50 * Real.cos (1 / 10) := by
      dsimp only [I₀]
      rw [harg, Real.sin_neg, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]
      ring
    rw [hI₀_uStar, hI₀_uHat₂, hinner_val]
    ring
  have hcos_le : Real.cos (1 / 10) ≤ 1 := Real.cos_le_one _
  have hfive_le : 5 ≤ |I₀ (q - uStar) - I₀ (q - uHat₂) - ⟪gradI₀ q, uHat₂ - uStar⟫_ℝ| := by
    rw [hrem_eq, abs_neg, abs_of_nonneg (by linarith)]
    linarith
  have hrhs_lt :
      (50 / 2 : ℝ) * ‖uHat₂ - uStar‖ ^ 2 <
        |I₀ (q - uStar) - I₀ (q - uHat₂) - ⟪gradI₀ q, uHat₂ - uStar⟫_ℝ| := by
    rw [hquad_rhs]
    linarith
  have hcos_lt : Real.cos (1 / 10) < 1 := by
    have hlt := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩)
      (Set.mem_Icc.mpr ⟨by norm_num, by linarith [Real.two_le_pi]⟩)
      (by norm_num : (0 : ℝ) < 1 / 10)
    simpa [Real.cos_zero] using hlt
  have hfive_lt : 5 < |I₀ (q - uStar) - I₀ (q - uHat₂) - ⟪gradI₀ q, uHat₂ - uStar⟫_ℝ| := by
    rw [hrem_eq, abs_neg, abs_of_nonneg (by linarith)]
    linarith
  exact ⟨hbd₀, hbd₁, hsmooth, hlip, hbc, hinv_eq, he₁_val, hinv_ne, hgt_eq, hneg_e₁, hgt_ne,
    hquad_rhs, hfive_lt, hrhs_lt⟩

end InverseCompositionalProof

/-! ### Unregularized Huber PE vs. gradient-adjusted PE counterexample (`appendix.tex`) -/

section UnregularizedHuberCounterexample

private lemma isMin_two_huber_weighted {w₀ w₁ : ℝ} (a₀ a₁ tStar : ℝ)
    (hstat : w₀ * Optimization.huberDeriv 1 (w₀ * (tStar - a₀)) +
      w₁ * Optimization.huberDeriv 1 (w₁ * (tStar - a₁)) = 0) (t : ℝ) :
    Optimization.huber 1 (w₀ * (tStar - a₀)) + Optimization.huber 1 (w₁ * (tStar - a₁)) ≤
      Optimization.huber 1 (w₀ * (t - a₀)) + Optimization.huber 1 (w₁ * (t - a₁)) := by
  have htan₀ := (Optimization.convexOn_huber zero_le_one).add_inner_le_of_hasFDerivAt
    ((Optimization.hasLipschitzGrad_huber zero_le_one).hasFDerivAt (w₀ * (tStar - a₀)))
    (w₀ * (t - a₀))
  have htan₁ := (Optimization.convexOn_huber zero_le_one).add_inner_le_of_hasFDerivAt
    ((Optimization.hasLipschitzGrad_huber zero_le_one).hasFDerivAt (w₁ * (tStar - a₁)))
    (w₁ * (t - a₁))
  simp only [RCLike.inner_apply, conj_trivial] at htan₀ htan₁
  have hdiff₀ : w₀ * (t - a₀) - w₀ * (tStar - a₀) = w₀ * (t - tStar) := by ring
  have hdiff₁ : w₁ * (t - a₁) - w₁ * (tStar - a₁) = w₁ * (t - tStar) := by ring
  rw [hdiff₀] at htan₀
  rw [hdiff₁] at htan₁
  have hzero :
      (w₀ * Optimization.huberDeriv 1 (w₀ * (tStar - a₀)) +
        w₁ * Optimization.huberDeriv 1 (w₁ * (tStar - a₁))) * (t - tStar) = 0 := by
    rw [hstat, zero_mul]
  linarith

/-- Counterexample to the `arXiv:2512.11695v3` claim in `sections/appendix.tex`
(`appendix:adjusted-uniform`, L150--153) that when `λ_• = 0`, `peWeights` and
`gradAdjustedPEWeights` yield the same consensus variables given the same initial estimates. While
this holds for positively homogeneous losses (`ℓ₁`, squared `ℓ₂`), it fails for the inner-weighted
Huber loss `Optimization.huber 1`: on `[0, 255]`-bounded `C^∞` images with `∇ I₀(0) ≠ 0` and
`0 < photometricError`, the `peWeights` global minimizer `zPE = (7 / 4, 0)` is strictly suboptimal
for `gradAdjustedPEWeights`, whose global minimizer is `zAdj = (79 / 40, 0)`. -/
theorem erratum_unregularized_huber_pe_vs_gradAdjustedPE_witness :
    let Ω := Unit
    let coord : Ω → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let patch : Ω → Finset Ω := fun _ ↦ Finset.univ
    let I₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ 128 + 10 * Real.sin (p 0)
    let I₁ : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun q ↦ 127 + (1 / 2) * Real.sin ((Real.pi / 4) * q 0)
    let uHat : Fin 2 → FlowField Ω :=
      fun i ↦ if i = 0 then 0 else constFlowField (WithLp.toLp 2 ![2, 0])
    let F_PE : FlowField Ω → ℝ := fun z ↦
      ∑ i : Fin 2,
        dataTerm (peWeights I₀ I₁ coord patch (uHat i)) (Optimization.huber 1) (uHat i) z
    let F_adj : FlowField Ω → ℝ := fun z ↦
      ∑ i : Fin 2,
        dataTerm (gradAdjustedPEWeights I₀ I₁ coord patch (uHat i))
          (Optimization.huber 1) (uHat i) z
    let zPE : FlowField Ω := constFlowField (WithLp.toLp 2 ![7 / 4, 0])
    let zAdj : FlowField Ω := constFlowField (WithLp.toLp 2 ![79 / 40, 0])
    (∀ p, 0 ≤ I₀ p ∧ I₀ p ≤ 255) ∧
      (∀ q, 0 ≤ I₁ q ∧ I₁ q ≤ 255) ∧
      ContDiff ℝ ⊤ I₀ ∧
      ContDiff ℝ ⊤ I₁ ∧
      gradient I₀ 0 ≠ 0 ∧
      (∀ i : Fin 2, 0 < photometricError I₀ I₁ coord patch (uHat i) ()) ∧
      IsMinOn F_PE Set.univ zPE ∧
      F_adj zAdj < F_adj zPE ∧
      ¬ IsMinOn F_adj Set.univ zPE ∧
      IsMinOn F_adj Set.univ zAdj ∧
      zPE ≠ zAdj := by
  intro Ω coord patch I₀ I₁ uHat F_PE F_adj zPE zAdj
  have hbd₀ : ∀ p : EuclideanSpace ℝ (Fin 2), 0 ≤ I₀ p ∧ I₀ p ≤ 255 := fun p ↦ by
    have hsin : -1 ≤ Real.sin (p 0) ∧ Real.sin (p 0) ≤ 1 :=
      ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
    dsimp only [I₀]
    constructor <;> linarith
  have hbd₁ : ∀ q : EuclideanSpace ℝ (Fin 2), 0 ≤ I₁ q ∧ I₁ q ≤ 255 := fun q ↦ by
    have hsin : -1 ≤ Real.sin ((Real.pi / 4) * q 0) ∧ Real.sin ((Real.pi / 4) * q 0) ≤ 1 :=
      ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
    dsimp only [I₁]
    constructor <;> linarith
  have hcoord : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have hsmooth₀ : ContDiff ℝ ⊤ I₀ :=
    contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp hcoord))
  have hsmooth₁ : ContDiff ℝ ⊤ I₁ :=
    contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul hcoord)))
  have hlip₀ :
      TauCeti.HasLipschitzGrad 10 I₀
        (fun p ↦ (10 * Real.cos (p 0)) • WithLp.toLp 2 ![1, 0]) := by
    have h := hasLipschitzGrad_sin_first_coord 128 10
    rwa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)] at h
  have hgrad_eq : gradient I₀ 0 = (10 : ℝ) • WithLp.toLp 2 ![1, 0] := by
    rw [gradient_eq_of_hasLipschitzGrad hlip₀ 0]
    simp
  have he₀_norm : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    have hsq : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))]
  have hgrad_norm : ‖gradient I₀ 0‖ = 10 := by
    rw [hgrad_eq, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by norm_num)]
  have hgrad_ne : gradient I₀ 0 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hgrad_norm
    norm_num at hgrad_norm
  have hI₀_0 : I₀ 0 = 128 := by simp [I₀]
  have hsum_unit : ∀ g : Ω → ℝ, (∑ p : Ω, g p) = g () := fun g ↦ Fintype.sum_unique g
  have hpe₀ : photometricError I₀ I₁ coord patch (uHat 0) () = 1 := by
    rw [photometricError_def]
    have hcard : ((patch ()).card : ℝ) = 1 := by
      simp [patch]
    have hsum :
        (∑ p ∈ patch (), (I₀ (coord p) - I₁ (coord p + pixelVec (uHat 0) p)) ^ 2) = 1 := by
      dsimp only [patch]
      rw [hsum_unit]
      have harg : (coord () + pixelVec (uHat 0) ()) = 0 := by
        simp [coord, uHat]
      rw [show coord () = 0 from rfl, harg, hI₀_0]
      simp [I₁]
      norm_num
    rw [hcard, hsum]
    norm_num
  have hpe₁ : photometricError I₀ I₁ coord patch (uHat 1) () = 1 / 4 := by
    rw [photometricError_def]
    have hcard : ((patch ()).card : ℝ) = 1 := by
      simp [patch]
    have hsum :
        (∑ p ∈ patch (), (I₀ (coord p) - I₁ (coord p + pixelVec (uHat 1) p)) ^ 2) = 1 / 4 := by
      dsimp only [patch]
      rw [hsum_unit]
      have harg : (coord () + pixelVec (uHat 1) ()) 0 = 2 := by
        simp [coord, uHat]
      rw [show coord () = 0 from rfl, hI₀_0]
      dsimp only [I₁]
      rw [harg, show (Real.pi / 4) * 2 = Real.pi / 2 by ring, Real.sin_pi_div_two]
      norm_num
    rw [hcard, hsum]
    norm_num
  have hpe_pos : ∀ i : Fin 2, 0 < photometricError I₀ I₁ coord patch (uHat i) () := by
    intro i
    match i with
    | 0 => rw [hpe₀]; norm_num
    | 1 => rw [hpe₁]; norm_num
  have hwPE₀ : ∀ ℓ : Fin 2 × Ω, peWeights I₀ I₁ coord patch (uHat 0) ℓ = 1 := fun ℓ ↦ by
    rw [peWeights_def, show ℓ.2 = () from rfl, hpe₀]
    norm_num
  have hwPE₁ : ∀ ℓ : Fin 2 × Ω, peWeights I₀ I₁ coord patch (uHat 1) ℓ = 2 := fun ℓ ↦ by
    rw [peWeights_def, show ℓ.2 = () from rfl, hpe₁]
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hwAdj₀ : ∀ ℓ : Fin 2 × Ω,
      gradAdjustedPEWeights I₀ I₁ coord patch (uHat 0) ℓ = 10 := fun ℓ ↦ by
    rw [gradAdjustedPEWeights_eq_norm_mul_peWeights, show coord ℓ.2 = 0 from rfl, hgrad_norm,
      hwPE₀ ℓ]
    norm_num
  have hwAdj₁ : ∀ ℓ : Fin 2 × Ω,
      gradAdjustedPEWeights I₀ I₁ coord patch (uHat 1) ℓ = 20 := fun ℓ ↦ by
    rw [gradAdjustedPEWeights_eq_norm_mul_peWeights, show coord ℓ.2 = 0 from rfl, hgrad_norm,
      hwPE₁ ℓ]
    norm_num
  have hu00 : uHat 0 (0, ()) = 0 := by simp [uHat]
  have hu01 : uHat 0 (1, ()) = 0 := by simp [uHat]
  have hu10 : uHat 1 (0, ()) = 2 := by simp [uHat]
  have hu11 : uHat 1 (1, ()) = 0 := by simp [uHat]
  have hF_PE : ∀ z : FlowField Ω,
      F_PE z =
        (Optimization.huber 1 (1 * (z (0, ()) - 0)) +
          Optimization.huber 1 (2 * (z (0, ()) - 2))) +
        (Optimization.huber 1 (1 * (z (1, ()) - 0)) +
          Optimization.huber 1 (2 * (z (1, ()) - 0))) := fun z ↦ by
    dsimp only [F_PE]
    rw [Fin.sum_univ_two, dataTerm_def, dataTerm_def, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, hsum_unit, hsum_unit, hsum_unit,
      hsum_unit, hwPE₀, hwPE₀, hwPE₁, hwPE₁, hu00, hu01, hu10, hu11]
    ring
  have hF_adj : ∀ z : FlowField Ω,
      F_adj z =
        (Optimization.huber 1 (10 * (z (0, ()) - 0)) +
          Optimization.huber 1 (20 * (z (0, ()) - 2))) +
        (Optimization.huber 1 (10 * (z (1, ()) - 0)) +
          Optimization.huber 1 (20 * (z (1, ()) - 0))) := fun z ↦ by
    dsimp only [F_adj]
    rw [Fin.sum_univ_two, dataTerm_def, dataTerm_def, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, hsum_unit, hsum_unit, hsum_unit,
      hsum_unit, hwAdj₀, hwAdj₀, hwAdj₁, hwAdj₁, hu00, hu01, hu10, hu11]
    ring
  have hzPE_0 : zPE (0, ()) = 7 / 4 := by simp [zPE]
  have hzPE_1 : zPE (1, ()) = 0 := by simp [zPE]
  have hzAdj_0 : zAdj (0, ()) = 79 / 40 := by simp [zAdj]
  have hzAdj_1 : zAdj (1, ()) = 0 := by simp [zAdj]
  have hzPE_min : IsMinOn F_PE Set.univ zPE := by
    rw [isMinOn_iff]
    intro z _
    rw [hF_PE zPE, hF_PE z]
    have h0 :
        Optimization.huber 1 (1 * (zPE (0, ()) - 0)) +
            Optimization.huber 1 (2 * (zPE (0, ()) - 2)) ≤
          Optimization.huber 1 (1 * (z (0, ()) - 0)) +
            Optimization.huber 1 (2 * (z (0, ()) - 2)) := by
      refine isMin_two_huber_weighted 0 2 (zPE (0, ())) ?_ (z (0, ()))
      rw [hzPE_0, Optimization.huberDeriv_of_le zero_le_one (by norm_num),
        Optimization.huberDeriv_of_abs_le (by norm_num)]
      norm_num
    have h1 :
        Optimization.huber 1 (1 * (zPE (1, ()) - 0)) +
            Optimization.huber 1 (2 * (zPE (1, ()) - 0)) ≤
          Optimization.huber 1 (1 * (z (1, ()) - 0)) +
            Optimization.huber 1 (2 * (z (1, ()) - 0)) := by
      rw [hzPE_1]
      simp only [sub_self, mul_zero, Optimization.huber_zero zero_le_one, add_zero]
      exact add_nonneg (Optimization.huber_nonneg zero_le_one _)
        (Optimization.huber_nonneg zero_le_one _)
    exact add_le_add h0 h1
  have hF_adj_zPE : F_adj zPE = 43 / 2 := by
    rw [hF_adj zPE, hzPE_0, hzPE_1]
    simp only [sub_self, mul_zero, Optimization.huber_zero zero_le_one, add_zero]
    rw [huber_eq_piecewise, huber_eq_piecewise]
    norm_num
  have hF_adj_zAdj : F_adj zAdj = 155 / 8 := by
    rw [hF_adj zAdj, hzAdj_0, hzAdj_1]
    simp only [sub_self, mul_zero, Optimization.huber_zero zero_le_one, add_zero]
    rw [huber_eq_piecewise, huber_eq_piecewise]
    norm_num
  have hlt : F_adj zAdj < F_adj zPE := by
    rw [hF_adj_zAdj, hF_adj_zPE]
    norm_num
  have hnot_min : ¬ IsMinOn F_adj Set.univ zPE := fun hmin ↦
    absurd (hmin (Set.mem_univ zAdj)) (not_le_of_gt hlt)
  have hzAdj_min : IsMinOn F_adj Set.univ zAdj := by
    rw [isMinOn_iff]
    intro z _
    rw [hF_adj zAdj, hF_adj z]
    have h0 :
        Optimization.huber 1 (10 * (zAdj (0, ()) - 0)) +
            Optimization.huber 1 (20 * (zAdj (0, ()) - 2)) ≤
          Optimization.huber 1 (10 * (z (0, ()) - 0)) +
            Optimization.huber 1 (20 * (z (0, ()) - 2)) := by
      refine isMin_two_huber_weighted 0 2 (zAdj (0, ())) ?_ (z (0, ()))
      rw [hzAdj_0, Optimization.huberDeriv_of_le zero_le_one (by norm_num),
        Optimization.huberDeriv_of_abs_le (by norm_num)]
      norm_num
    have h1 :
        Optimization.huber 1 (10 * (zAdj (1, ()) - 0)) +
            Optimization.huber 1 (20 * (zAdj (1, ()) - 0)) ≤
          Optimization.huber 1 (10 * (z (1, ()) - 0)) +
            Optimization.huber 1 (20 * (z (1, ()) - 0)) := by
      rw [hzAdj_1]
      simp only [sub_self, mul_zero, Optimization.huber_zero zero_le_one, add_zero]
      exact add_nonneg (Optimization.huber_nonneg zero_le_one _)
        (Optimization.huber_nonneg zero_le_one _)
    exact add_le_add h0 h1
  have hne : zPE ≠ zAdj := by
    intro heq
    have h0 := congr_arg (fun f : FlowField Ω ↦ f (0, ())) heq
    rw [hzPE_0, hzAdj_0] at h0
    norm_num at h0
  exact ⟨hbd₀, hbd₁, hsmooth₀, hsmooth₁, hgrad_ne, hpe_pos, hzPE_min, hlt, hnot_min, hzAdj_min,
    hne⟩

end UnregularizedHuberCounterexample

end Papers.arxiv_2512_11695
