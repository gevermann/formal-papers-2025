module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Ketz, Adam McCloskey, Jan Scherer,
   "Numerical Analysis of Test Optimality", arXiv:2512.19843 (v1),
   https://arxiv.org/abs/2512.19843v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_19843.Algorithms
public import Papers.arxiv_2512_19843.LinearIVDist
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Probability.Moments.Covariance

/-!
# Verified Counterexamples and Sharp Repairs (`arXiv:2512.19843v1`)

This module formalizes concrete counterexamples on genuine probability models for four discrepancies
in `TestOpt.tex` (`arXiv:2512.19843v1`), together with proofs that
the repaired formulations hold:

1. **Inner-loop normalization (`TestOpt.tex:538`)**: literal componentwise normalization
   $\tau_i / \lVert \tau_i \rVert_2$ (`literalInnerDualNextStep`) cycles between $(1, 1/2)$ and
   $(3/2, 0)$ with constant dual gap $3/8 > \widetilde\Gamma_4$
   (`erratum1_literal_inner_loop_fails`), whereas vector normalization `innerDualNextStep`
   satisfies Theorem 3 (`erratum1_repaired_inner_loop_holds`).
2. **Outer-loop normalization (`TestOpt.tex:584`)**: literal componentwise normalization
   $\gamma_i / \lVert \gamma_i \rVert_2$ (`literalOuterWeightNextStep`) remains fixed at
   $(1/2, 1/2)$ with constant outer-loop gap $1/5 > \Gamma_{31}$ on a non-singleton null model
   $\Theta_0 = \{0, 3\} \subset \mathrm{Fin}\, 4$ with $\varphi_{ah} \in \Phi_\alpha$
   (`erratum2_literal_outer_loop_fails`), whereas vector normalization `outerWeightNextStep`
   satisfies Theorem 4 (`erratum2_repaired_outer_loop_holds`).
3. **Lemma 4(1) supremum equality (`TestOpt.tex:1363`)**: at $M_0 = 2$ (distinct null densities)
   and $\alpha = 1/2$, the true supremum equals $\sqrt{2}/2$, strictly below
   $\sqrt{M_0 \max\{1-\alpha,\alpha\}} = 1$ (`erratum3_eq1363_counterexample`), and in general
   equals $\max\{1-\alpha,\alpha\}\sqrt{M_0} \le \sqrt{M_0 \max\{1-\alpha,\alpha\}}$
   (`sSup_norm_dualSubgrad_eq_and_le_sqrt`).
4. **Linear IV $T$ normalization (`TestOpt.tex:761`)**: literal normalization by
   $(a_0' \Omega a_0)^{-1/2}$ (`literalIvStatT`) yields $\mathrm{Cov}(T) = \frac{4}{3} I_5 \ne I_5$
   at the Section 6.1.1 benchmark (`erratum4_literal_ivStatT_cov_fails`), whereas the repaired
   $(a_0' \Omega^{-1} a_0)^{-1/2}$ normalization `ivStatT` satisfies $\mathrm{Cov}(T) = I_5$
   (`erratum4_repaired_ivStatT_cov_holds`).

## Main declarations

- `Papers.arxiv_2512_19843.literalInnerDualNextStep`,
  `Papers.arxiv_2512_19843.erratum1_literal_inner_loop_fails`,
  `Papers.arxiv_2512_19843.erratum1_repaired_inner_loop_holds`
- `Papers.arxiv_2512_19843.literalOuterWeightNextStep`,
  `Papers.arxiv_2512_19843.erratum2_literal_outer_loop_fails`,
  `Papers.arxiv_2512_19843.erratum2_repaired_outer_loop_holds`
- `Papers.arxiv_2512_19843.sSup_norm_dualSubgrad_eq_and_le_sqrt`,
  `Papers.arxiv_2512_19843.erratum3_eq1363_counterexample`
- `Papers.arxiv_2512_19843.literalIvStatT`, `Papers.arxiv_2512_19843.err4Omega`,
  `Papers.arxiv_2512_19843.erratum4_literal_ivStatT_cov_fails`,
  `Papers.arxiv_2512_19843.erratum4_repaired_ivStatT_cov_holds`
-/

public noncomputable section

open MeasureTheory Set
open scoped BigOperators MatrixOrder

namespace Papers.arxiv_2512_19843

/-! ### Erratum 1 (`TestOpt.tex:538`): Componentwise Normalization in the Inner Loop -/

/-- Literal inner-loop update from `TestOpt.tex:538`, dividing each coordinate $\tau_i$ by
$|\tau_i|$ (with $0/0 = 0$) instead of the Euclidean norm $\lVert \tau \rVert_2$. -/
def literalInnerDualNextStep {Y Θ : Type*} [MeasurableSpace Y] {M₀ : ℕ} (ν : Measure Y)
    (f : Θ → Y → ℝ) (θ₀ : Fin M₀ → Θ) (g : Y → ℝ) (α h : ℝ)
    (x : EuclideanSpace ℝ (Fin M₀)) : EuclideanSpace ℝ (Fin M₀) :=
  WithLp.toLp 2 fun i ↦ max (x i + h *
    (let τ := innerTau ν f θ₀ α (kktInnerTest f θ₀ g (WithLp.ofLp x)) i
     if τ = 0 then 0 else τ / |τ|)) 0

theorem literalInnerDualNextStep_def {Y Θ : Type*} [MeasurableSpace Y] {M₀ : ℕ} (ν : Measure Y)
    (f : Θ → Y → ℝ) (θ₀ : Fin M₀ → Θ) (g : Y → ℝ) (α h : ℝ)
    (x : EuclideanSpace ℝ (Fin M₀)) :
    literalInnerDualNextStep ν f θ₀ g α h x = WithLp.toLp 2 fun i ↦ max (x i + h *
      (let τ := innerTau ν f θ₀ α (kktInnerTest f θ₀ g (WithLp.ofLp x)) i
       if τ = 0 then 0 else τ / |τ|)) 0 := by rfl

@[simp, grind =] theorem literalInnerDualNextStep_apply {Y Θ : Type*} [MeasurableSpace Y] {M₀ : ℕ}
    (ν : Measure Y) (f : Θ → Y → ℝ) (θ₀ : Fin M₀ → Θ) (g : Y → ℝ) (α h : ℝ)
    (x : EuclideanSpace ℝ (Fin M₀)) (i : Fin M₀) :
    literalInnerDualNextStep ν f θ₀ g α h x i = max (x i + h *
      (let τ := innerTau ν f θ₀ α (kktInnerTest f θ₀ g (WithLp.ofLp x)) i
       if τ = 0 then 0 else τ / |τ|)) 0 := by rfl

/-- Two-point probability densities on `Bool` for the inner-loop counterexample. -/
def err1Dens (i : Fin 2) (b : Bool) : ℝ :=
  if i = 0 then (if b then 0 else 1) else (if b then 1 else 0)
theorem err1Dens_def (i : Fin 2) (b : Bool) :
    err1Dens i b = if i = 0 then (if b then 0 else 1) else (if b then 1 else 0) := by rfl

/-- Alternative density on `Bool` equal to `err1Dens 0` for the inner-loop counterexample. -/
def err1G (b : Bool) : ℝ := if b then 0 else 1
theorem err1G_def (b : Bool) : err1G b = if b then 0 else 1 := by rfl

/-- Initial dual iterate $(1, 1/2) \in \mathbb{R}^2_+$ for Erratum 1. -/
def err1Lam0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then 1 else 1 / 2
theorem err1Lam0_apply (i : Fin 2) : err1Lam0 i = if i = 0 then 1 else 1 / 2 := by rfl

/-- Alternating dual iterate $(3/2, 0) \in \mathbb{R}^2_+$ for Erratum 1. -/
def err1Lam1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then 3 / 2 else 0
theorem err1Lam1_apply (i : Fin 2) : err1Lam1 i = if i = 0 then 3 / 2 else 0 := by rfl

/-- Optimal dual solution $(1, 0) \in \mathbb{R}^2_+$ for the Erratum 1 model. -/
def err1LamStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then 1 else 0
theorem err1LamStar_apply (i : Fin 2) : err1LamStar i = if i = 0 then 1 else 0 := by rfl

/-- Periodic trajectory alternating `err1Lam0` and `err1Lam1` under `literalInnerDualNextStep`. -/
def err1LiteralSeq (n : ℕ) : EuclideanSpace ℝ (Fin 2) := if Even n then err1Lam0 else err1Lam1
theorem err1LiteralSeq_def (n : ℕ) :
    err1LiteralSeq n = if Even n then err1Lam0 else err1Lam1 := by rfl

private lemma err1_dens_nonneg (i : Fin 2) : ∀ᵐ b ∂Measure.count, 0 ≤ err1Dens i b :=
  Filter.Eventually.of_forall fun b ↦ by fin_cases i <;> cases b <;> simp [err1Dens_def]

private lemma err1_dens_integral_one (i : Fin 2) :
    ∫ b, err1Dens i b ∂Measure.count = 1 := by
  rw [MeasureTheory.integral_count, Fintype.sum_bool]
  fin_cases i <;> simp [err1Dens_def]

private lemma err1_rejectionProb (φ : Bool → ℝ) (i : Fin 2) :
    rejectionProb Measure.count err1Dens φ i = if i = 0 then φ false else φ true := by
  rw [rejectionProb_def, MeasureTheory.integral_count, Fintype.sum_bool]
  fin_cases i <;> simp [err1Dens_def]

private lemma err1_dualObj_eq (lam : Fin 2 → ℝ) :
    dualObj Measure.count err1Dens id err1G (3 / 4) lam =
      max (1 - lam 0) 0 + (3 / 4) * lam 0 + max (-lam 1) 0 + (3 / 4) * lam 1 := by
  rw [dualObj_def, innerLagrangian_def, Fin.sum_univ_two, MeasureTheory.integral_count,
    Fintype.sum_bool, err1_rejectionProb, err1_rejectionProb]
  simp only [id_eq, err1G_def, kktInnerTest_apply, Fin.sum_univ_two, err1Dens_def,
    ↓reduceIte, Fin.isValue]
  norm_num
  simp only [max_def]; split_ifs <;> linarith

private lemma err1_lamStar_mem : err1LamStar ∈ ProperCone.nonnegOrthant (Fin 2) := by
  rw [ProperCone.mem_nonnegOrthant_iff]
  intro i
  fin_cases i <;> simp [err1LamStar_apply]

private lemma err1_lamStar_min :
    IsMinOn (fun x ↦ dualObj Measure.count err1Dens id err1G (3 / 4) (WithLp.ofLp x))
      (ProperCone.nonnegOrthant (Fin 2) : Set (EuclideanSpace ℝ (Fin 2))) err1LamStar := by
  intro x hx
  have hx0 : 0 ≤ x 0 := (ProperCone.mem_nonnegOrthant_iff.mp hx) 0
  have hx1 : 0 ≤ x 1 := (ProperCone.mem_nonnegOrthant_iff.mp hx) 1
  change dualObj Measure.count err1Dens id err1G (3 / 4) (WithLp.ofLp err1LamStar) ≤
    dualObj Measure.count err1Dens id err1G (3 / 4) (WithLp.ofLp x)
  rw [err1_dualObj_eq, err1_dualObj_eq]
  have h0 : (WithLp.ofLp err1LamStar) 0 = 1 := by simp [err1LamStar_apply]
  have h1 : (WithLp.ofLp err1LamStar) 1 = 0 := by simp [err1LamStar_apply]
  rw [h0, h1, show max (1 - (1 : ℝ)) 0 = 0 by norm_num, show max (-(0 : ℝ)) 0 = 0 by norm_num]
  linarith [le_max_left (1 - x 0) 0, le_max_right (1 - x 0) 0, le_max_right (-x 1) 0]

private lemma err1_step01 :
    literalInnerDualNextStep Measure.count err1Dens id err1G (3 / 4) (1 / 2) err1Lam0 =
      err1Lam1 := by
  ext i; rw [literalInnerDualNextStep_apply, innerTau_def, err1_rejectionProb]
  fin_cases i
  · simp [err1Lam0_apply, err1Lam1_apply, kktInnerTest_apply, err1Dens_def, err1G_def]; norm_num
  · simp [err1Lam0_apply, err1Lam1_apply, kktInnerTest_apply, err1Dens_def, err1G_def]; norm_num

private lemma err1_step10 :
    literalInnerDualNextStep Measure.count err1Dens id err1G (3 / 4) (1 / 2) err1Lam1 =
      err1Lam0 := by
  ext i; rw [literalInnerDualNextStep_apply, innerTau_def, err1_rejectionProb]
  fin_cases i
  · simp [err1Lam0_apply, err1Lam1_apply, kktInnerTest_apply, err1Dens_def, err1G_def]; norm_num
  · simp [err1Lam0_apply, err1Lam1_apply, kktInnerTest_apply, err1Dens_def, err1G_def]; norm_num

private lemma err1_dualObj_literalSeq (n : ℕ) :
    dualObj Measure.count err1Dens id err1G (3 / 4) (WithLp.ofLp (err1LiteralSeq n)) = 9 / 8 := by
  rw [err1LiteralSeq_def]
  split_ifs <;> rw [err1_dualObj_eq]
  · change max (1 - err1Lam0 0) 0 + (3 / 4) * err1Lam0 0 +
      max (-err1Lam0 1) 0 + (3 / 4) * err1Lam0 1 = 9 / 8
    simp [err1Lam0_apply]; norm_num
  · change max (1 - err1Lam1 0) 0 + (3 / 4) * err1Lam1 0 +
      max (-err1Lam1 1) 0 + (3 / 4) * err1Lam1 1 = 9 / 8
    simp [err1Lam1_apply]; norm_num

/-- **Erratum 1 counterexample (`TestOpt.tex:538`)**: literal componentwise normalization fails
the Theorem 3 bound at $k = 4$ with constant step $\tilde h_i = 1/2$, staying at constant dual gap
$3/8 > \widetilde\Gamma_4$. -/
theorem erratum1_literal_inner_loop_fails :
    err1LiteralSeq 0 ∈ ProperCone.nonnegOrthant (Fin 2) ∧
      (∀ i, err1LiteralSeq (i + 1) =
        literalInnerDualNextStep Measure.count err1Dens id err1G (3 / 4) (1 / 2)
          (err1LiteralSeq i)) ∧
      Real.sqrt (2 * max (1 - (3 / 4 : ℝ)) (3 / 4)) *
          (‖err1LiteralSeq 0 - err1LamStar‖ ^ 2 + ∑ _i ∈ Finset.range 5, (1 / 2 : ℝ) ^ 2) /
        (2 * ∑ _i ∈ Finset.range 5, (1 / 2 : ℝ)) <
      (Finset.range 5).inf' Finset.nonempty_range_add_one
          (fun i ↦ dualObj Measure.count err1Dens id err1G (3 / 4)
            (WithLp.ofLp (err1LiteralSeq i))) -
        dualObj Measure.count err1Dens id err1G (3 / 4) (WithLp.ofLp err1LamStar) := by
  have h0mem : err1LiteralSeq 0 ∈ ProperCone.nonnegOrthant (Fin 2) := by
    rw [ProperCone.mem_nonnegOrthant_iff]
    intro i
    fin_cases i <;> simp [err1LiteralSeq_def, err1Lam0_apply]
  refine ⟨h0mem, fun i ↦ ?_, ?_⟩
  · simp only [err1LiteralSeq_def, Nat.even_add_one]
    by_cases he : Even i
    · simp [he, err1_step01.symm]
    · simp [he, err1_step10.symm]
  · have hinf : (Finset.range 5).inf' Finset.nonempty_range_add_one
        (fun i ↦ dualObj Measure.count err1Dens id err1G (3 / 4)
          (WithLp.ofLp (err1LiteralSeq i))) = 9 / 8 :=
      le_antisymm ((Finset.inf'_le _ (Finset.mem_range.mpr (by decide : 0 < 5))).trans
        (err1_dualObj_literalSeq 0).le)
        (Finset.le_inf' _ _ fun i _ ↦ (err1_dualObj_literalSeq i).ge)
    have hstar : dualObj Measure.count err1Dens id err1G (3 / 4) (WithLp.ofLp err1LamStar) =
        3 / 4 := by
      rw [err1_dualObj_eq]; change max (1 - err1LamStar 0) 0 + (3 / 4) * err1LamStar 0 +
        max (-err1LamStar 1) 0 + (3 / 4) * err1LamStar 1 = 3 / 4
      simp [err1LamStar_apply]
    have hdist : ‖err1LiteralSeq 0 - err1LamStar‖ ^ 2 = 1 / 4 := by
      simp only [err1LiteralSeq_def, show Even 0 by decide, ↓reduceIte]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [err1Lam0_apply, err1LamStar_apply]; norm_num
    rw [hinf, hstar, hdist, Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      nsmul_eq_mul]
    have hmax : max (1 - (3 / 4 : ℝ)) (3 / 4) = 3 / 4 := by norm_num
    rw [hmax]
    have hsq : (Real.sqrt (2 * (3 / 4 : ℝ)) * ((1 / 4 : ℝ) + 5 * (1 / 2) ^ 2) /
        (2 * (5 * (1 / 2 : ℝ)))) ^ 2 < (9 / 8 - 3 / 4 : ℝ) ^ 2 := by
      have hs : Real.sqrt (2 * (3 / 4 : ℝ)) ^ 2 = 2 * (3 / 4) := Real.sq_sqrt (by norm_num)
      calc (Real.sqrt (2 * (3 / 4 : ℝ)) * ((1 / 4 : ℝ) + 5 * (1 / 2) ^ 2) /
              (2 * (5 * (1 / 2 : ℝ)))) ^ 2
          = Real.sqrt (2 * (3 / 4 : ℝ)) ^ 2 *
              (((1 / 4 : ℝ) + 5 * (1 / 2) ^ 2) / (2 * (5 * (1 / 2 : ℝ)))) ^ 2 := by ring
        _ = (2 * (3 / 4 : ℝ)) *
              (((1 / 4 : ℝ) + 5 * (1 / 2) ^ 2) / (2 * (5 * (1 / 2 : ℝ)))) ^ 2 := by rw [hs]
        _ < (9 / 8 - 3 / 4 : ℝ) ^ 2 := by norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq

/-- **Repaired Erratum 1 verification**: vector-normalized `innerDualNextStep` satisfies Theorem 3
(`emw_inner_loop_convergence`) on the exact same model. -/
theorem erratum1_repaired_inner_loop_holds {Λ : ℕ → EuclideanSpace ℝ (Fin 2)} {htilde : ℕ → ℝ}
    {k : ℕ} (hΛ0 : Λ 0 ∈ ProperCone.nonnegOrthant (Fin 2))
    (hstep : ∀ i < k,
      Λ (i + 1) = innerDualNextStep Measure.count err1Dens id err1G (3 / 4) (htilde i) (Λ i))
    (hh_nonneg : ∀ i ≤ k, 0 ≤ htilde i) (hh_sum : 0 < ∑ i ∈ Finset.range (k + 1), htilde i) :
    (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
        (fun i ↦ dualObj Measure.count err1Dens id err1G (3 / 4) (WithLp.ofLp (Λ i))) -
        dualObj Measure.count err1Dens id err1G (3 / 4) (WithLp.ofLp err1LamStar) ≤
      Real.sqrt ((2 : ℕ) * max (1 - (3 / 4 : ℝ)) (3 / 4)) *
          (‖Λ 0 - err1LamStar‖ ^ 2 + ∑ i ∈ Finset.range (k + 1), (htilde i) ^ 2) /
        (2 * ∑ i ∈ Finset.range (k + 1), htilde i) :=
  emw_inner_loop_convergence ⟨by norm_num, by norm_num⟩ Measurable.of_discrete
    Integrable.of_finite (fun _ ↦ Measurable.of_discrete) err1_dens_nonneg
    (fun _ ↦ Integrable.of_finite) err1_dens_integral_one hΛ0 hstep hh_nonneg hh_sum
    err1_lamStar_mem err1_lamStar_min

/-! ### Erratum 2 (`TestOpt.tex:584`): Componentwise Normalization in the Outer Loop -/

/-- Literal outer-loop update from `TestOpt.tex:584`, dividing each coordinate $\gamma_i$ by
$|\gamma_i|$ (with $0/0 = 0$) instead of the Euclidean norm $\lVert \gamma \rVert_2$. -/
def literalOuterWeightNextStep {M₁ : ℕ} (h : ℝ) (γ ω : EuclideanSpace ℝ (Fin M₁)) :
    EuclideanSpace ℝ (Fin M₁) :=
  Optimization.projSimplex (WithLp.toLp 2 fun i ↦ ω i - h * (if γ i = 0 then 0 else γ i / |γ i|))

theorem literalOuterWeightNextStep_def {M₁ : ℕ} (h : ℝ) (γ ω : EuclideanSpace ℝ (Fin M₁)) :
    literalOuterWeightNextStep h γ ω = Optimization.projSimplex
      (WithLp.toLp 2 fun i ↦ ω i - h * (if γ i = 0 then 0 else γ i / |γ i|)) := by rfl

/-- Four probability densities on `Fin 3` (`0, 3` null; `1, 2` alternatives) for Erratum 2. -/
def err2Dens (θ : Fin 4) (y : Fin 3) : ℝ :=
  if θ = 0 then ![1 / 2, 1 / 2, 0] y else
  if θ = 1 then ![2 / 5, 3 / 5, 0] y else
  if θ = 2 then ![1 / 5, 2 / 5, 2 / 5] y else ![1 / 2, 1 / 4, 1 / 4] y

theorem err2Dens_def (θ : Fin 4) (y : Fin 3) : err2Dens θ y =
    if θ = 0 then ![1 / 2, 1 / 2, 0] y else
    if θ = 1 then ![2 / 5, 3 / 5, 0] y else
    if θ = 2 then ![1 / 5, 2 / 5, 2 / 5] y else ![1 / 2, 1 / 4, 1 / 4] y := by rfl

/-- Reference ad hoc test $\varphi_{ah} = (1, 0, 0)$ (level $1/2$ on $\{0, 3\}$) for Erratum 2. -/
def err2PhiAh : Fin 3 → ℝ := ![1, 0, 0]
theorem err2PhiAh_def : err2PhiAh = ![1, 0, 0] := by rfl

/-- Universally optimal level-$1/2$ test $\varphi^* = (0, 1, 1)$ for Erratum 2. -/
def err2PhiStar : Fin 3 → ℝ := ![0, 1, 1]
theorem err2PhiStar_def : err2PhiStar = ![0, 1, 1] := by rfl

/-- Alternative parameter map $\theta_1 = (1, 2) : \mathrm{Fin}\, 2 \to \mathrm{Fin}\, 4$. -/
def err2Theta1 (j : Fin 2) : Fin 4 := if j = 0 then 1 else 2
theorem err2Theta1_def (j : Fin 2) : err2Theta1 j = if j = 0 then 1 else 2 := by rfl

/-- Equal-weight initial vector $(1/2, 1/2) \in \Delta_2$ for Erratum 2. -/
def err2Omega0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ 1 / 2
theorem err2Omega0_apply (j : Fin 2) : err2Omega0 j = 1 / 2 := by rfl

/-- Minimax optimal weight vector $(1, 0) \in \Delta_2$ for Erratum 2. -/
def err2OmegaStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun j ↦ if j = 0 then 1 else 0
theorem err2OmegaStar_apply (j : Fin 2) : err2OmegaStar j = if j = 0 then 1 else 0 := by rfl

private lemma err2_dens_nonneg (θ : Fin 4) : ∀ᵐ y ∂Measure.count, 0 ≤ err2Dens θ y :=
  Filter.Eventually.of_forall fun y ↦ by
    fin_cases θ <;> fin_cases y <;> simp [err2Dens_def] <;> norm_num

private lemma err2_dens_integral_one (θ : Fin 4) : ∫ y, err2Dens θ y ∂Measure.count = 1 := by
  rw [MeasureTheory.integral_count, Fin.sum_univ_three]
  fin_cases θ <;> simp [err2Dens_def] <;> norm_num

private lemma err2_phiAh_mem :
    err2PhiAh ∈ levelTestSet Measure.count err2Dens {0, 3} (1 / 2) := by
  rw [mem_levelTestSet_iff, mem_testSet_iff]
  refine ⟨⟨Measurable.of_discrete, fun y ↦ by fin_cases y <;> simp [err2PhiAh_def]⟩, ?_⟩
  rintro θ hθ
  rw [rejectionProb_def, MeasureTheory.integral_count, Fin.sum_univ_three]
  rcases hθ with rfl | rfl
  · simp [err2PhiAh_def, err2Dens_def]
  · simp [err2PhiAh_def, err2Dens_def]

private lemma err2_phiStar_mem :
    err2PhiStar ∈ levelTestSet Measure.count err2Dens {0, 3} (1 / 2) := by
  rw [mem_levelTestSet_iff, mem_testSet_iff]
  refine ⟨⟨Measurable.of_discrete, fun y ↦ by fin_cases y <;> simp [err2PhiStar_def]⟩, ?_⟩
  rintro θ hθ
  rw [rejectionProb_def, MeasureTheory.integral_count, Fin.sum_univ_three]
  rcases hθ with rfl | rfl
  · simp [err2PhiStar_def, err2Dens_def]
  · simp [err2PhiStar_def, err2Dens_def]
    norm_num

private lemma err2_powerDiff_eq (φ : Fin 3 → ℝ) (j : Fin 2) :
    powerDiff Measure.count err2Dens err2PhiAh φ (err2Theta1 j) =
      if j = 0 then (2 / 5 * φ 0 + 3 / 5 * φ 1) - 2 / 5
      else (1 / 5 * φ 0 + 2 / 5 * φ 1 + 2 / 5 * φ 2) - 1 / 5 := by
  rw [powerDiff_def, MeasureTheory.integral_count, Fin.sum_univ_three]
  fin_cases j <;> simp [err2Theta1_def, err2Dens_def, err2PhiAh_def] <;> ring

private lemma err2_phiStar_max (ω : EuclideanSpace ℝ (Fin 2)) (hω : ∀ j, 0 ≤ ω j) :
    IsMaxOn (discreteWapDiff Measure.count err2Dens err2Theta1 err2PhiAh (WithLp.ofLp ω))
      (levelTestSet Measure.count err2Dens {0, 3} (1 / 2)) err2PhiStar := by
  intro φ hφ
  have hφ' := mem_levelTestSet_iff.mp hφ
  have hφ_1 := mem_Icc_of_mem_testSet hφ'.1 1
  have hφ_2 := mem_Icc_of_mem_testSet hφ'.1 2
  have hsz0 : φ 0 * (1 / 2) + φ 1 * (1 / 2) ≤ 1 / 2 := by
    simpa [rejectionProb_def, MeasureTheory.integral_count, Fin.sum_univ_three, err2Dens_def]
      using hφ'.2 0 (by simp)
  have hsz3 : φ 0 * (1 / 2) + φ 1 * (1 / 4) + φ 2 * (1 / 4) ≤ 1 / 2 := by
    simpa [rejectionProb_def, MeasureTheory.integral_count, Fin.sum_univ_three, err2Dens_def]
      using hφ'.2 3 (by simp)
  have h0 : powerDiff Measure.count err2Dens err2PhiAh φ (err2Theta1 0) ≤
      powerDiff Measure.count err2Dens err2PhiAh err2PhiStar (err2Theta1 0) := by
    rw [err2_powerDiff_eq, err2_powerDiff_eq]
    simp [err2PhiStar_def]
    linarith [hsz0, hφ_1.2]
  have h1 : powerDiff Measure.count err2Dens err2PhiAh φ (err2Theta1 1) ≤
      powerDiff Measure.count err2Dens err2PhiAh err2PhiStar (err2Theta1 1) := by
    rw [err2_powerDiff_eq, err2_powerDiff_eq]
    simp [err2PhiStar_def]
    linarith [hsz3, hφ_1.2, hφ_2.2]
  change discreteWapDiff Measure.count err2Dens err2Theta1 err2PhiAh (WithLp.ofLp ω) φ ≤
    discreteWapDiff Measure.count err2Dens err2Theta1 err2PhiAh (WithLp.ofLp ω) err2PhiStar
  rw [discreteWapDiff_def, discreteWapDiff_def, Fin.sum_univ_two, Fin.sum_univ_two]
  exact add_le_add (mul_le_mul_of_nonneg_left h0 (hω 0)) (mul_le_mul_of_nonneg_left h1 (hω 1))

private lemma err2_outerObj_eq (ω : EuclideanSpace ℝ (Fin 2)) (hω : ∀ j, 0 ≤ ω j) :
    outerObj Measure.count err2Dens {0, 3} (1 / 2) err2Theta1 err2PhiAh (WithLp.ofLp ω) =
      (1 / 5) * ω 0 + (3 / 5) * ω 1 := by
  rw [outerObj_eq_discreteWapDiff_of_isMaxOn err2_phiStar_mem (err2_phiStar_max ω hω),
    discreteWapDiff_def, Fin.sum_univ_two, err2_powerDiff_eq, err2_powerDiff_eq]
  simp [err2PhiStar_def]; ring

private lemma err2_omegaStar_mem : err2OmegaStar ∈ Optimization.stdSimplex (Fin 2) := by
  rw [Optimization.mem_stdSimplex_iff]
  refine ⟨fun j ↦ by fin_cases j <;> simp [err2OmegaStar_apply], ?_⟩
  rw [Fin.sum_univ_two]; simp [err2OmegaStar_apply]

private lemma err2_omegaStar_min :
    IsMinOn (fun x ↦ outerObj Measure.count err2Dens {0, 3} (1 / 2) err2Theta1 err2PhiAh
      (WithLp.ofLp x)) (Optimization.stdSimplex (Fin 2)) err2OmegaStar := by
  intro ω hω
  have hω' := Optimization.mem_stdSimplex_iff.mp hω
  change outerObj Measure.count err2Dens {0, 3} (1 / 2) err2Theta1 err2PhiAh
      (WithLp.ofLp err2OmegaStar) ≤
    outerObj Measure.count err2Dens {0, 3} (1 / 2) err2Theta1 err2PhiAh (WithLp.ofLp ω)
  rw [err2_outerObj_eq err2OmegaStar err2_omegaStar_mem.1, err2_outerObj_eq ω hω'.1]
  have hsum : ω 0 + ω 1 = 1 := by simpa [Fin.sum_univ_two] using hω'.2
  have h0 : err2OmegaStar 0 = 1 := by simp [err2OmegaStar_apply]
  have h1 : err2OmegaStar 1 = 0 := by simp [err2OmegaStar_apply]
  rw [h0, h1]; linarith [hω'.1 1]

private lemma err2_literal_fixed (h : ℝ) :
    literalOuterWeightNextStep h
      (outerSubgrad Measure.count err2Dens err2Theta1 err2PhiAh err2PhiStar) err2Omega0 =
      err2Omega0 := by
  rw [literalOuterWeightNextStep_def]; symm
  refine Optimization.eq_projSimplex_of_eq_max (lam := -h) (fun i ↦ ?_) ?_
  · let γ := outerSubgrad Measure.count err2Dens err2Theta1 err2PhiAh err2PhiStar
    have hγ : ∀ j : Fin 2, γ j = if j = 0 then 1 / 5 else 3 / 5 := fun j ↦ by
      change outerSubgrad Measure.count err2Dens err2Theta1 err2PhiAh err2PhiStar j = _
      rw [outerSubgrad_apply, err2_powerDiff_eq]
      fin_cases j <;> (simp [err2PhiStar_def]; norm_num)
    change err2Omega0 i = max 0 (err2Omega0 i - h * (if γ i = 0 then 0 else γ i / |γ i|) - (-h))
    rw [hγ i]; fin_cases i <;> simp [err2Omega0_apply]; norm_num
  · rw [Fin.sum_univ_two]; simp [err2Omega0_apply]; norm_num

/-- **Erratum 2 counterexample (`TestOpt.tex:584`)**: on a genuine model satisfying all standing
assumptions (`Θ₀ = {0, 3}` non-singleton, disjoint from `range err2Theta1`, distinct null
densities, `err2PhiAh ∈ levelTestSet`), literal componentwise normalization leaves $(1/2, 1/2)$
fixed with constant step $h_i = 1/8$, maintaining gap $1/5 > \Gamma_{31}$ and failing the Theorem 4
bound. -/
theorem erratum2_literal_outer_loop_fails :
    let ω : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ err2Omega0
    let h : ℕ → ℝ := fun _ ↦ 1 / 8
    let φStar : ℕ → Fin 3 → ℝ := fun _ ↦ err2PhiStar
    ¬ ({0, 3} : Set (Fin 4)).Subsingleton ∧
      Disjoint ({0, 3} : Set (Fin 4)) (Set.range err2Theta1) ∧
      err2Dens 0 ≠ err2Dens 3 ∧
      err2PhiAh ∈ levelTestSet Measure.count err2Dens {0, 3} (1 / 2) ∧
      ω 0 ∈ Optimization.stdSimplex (Fin 2) ∧
      (∀ i ≤ 31, φStar i ∈ levelTestSet Measure.count err2Dens {0, 3} (1 / 2) ∧
        IsMaxOn (discreteWapDiff Measure.count err2Dens err2Theta1 err2PhiAh (WithLp.ofLp (ω i)))
          (levelTestSet Measure.count err2Dens {0, 3} (1 / 2)) (φStar i)) ∧
      (∀ i < 31, ω (i + 1) = literalOuterWeightNextStep (h i)
        (outerSubgrad Measure.count err2Dens err2Theta1 err2PhiAh (φStar i)) (ω i)) ∧
      Real.sqrt 2 * (‖ω 0 - err2OmegaStar‖ ^ 2 + ∑ i ∈ Finset.range 32, (h i) ^ 2) /
          (2 * ∑ i ∈ Finset.range 32, h i) <
        (Finset.range 32).inf' Finset.nonempty_range_add_one
            (fun i ↦ outerObj Measure.count err2Dens {0, 3} (1 / 2) err2Theta1 err2PhiAh
              (WithLp.ofLp (ω i))) -
          outerObj Measure.count err2Dens {0, 3} (1 / 2) err2Theta1 err2PhiAh
            (WithLp.ofLp err2OmegaStar) := by
  intro ω h φStar
  have hnonsing : ¬ ({0, 3} : Set (Fin 4)).Subsingleton := fun hsub ↦ by
    have : (0 : Fin 4) = 3 := hsub (by simp) (by simp)
    exact absurd this (by decide)
  have hdisj : Disjoint ({0, 3} : Set (Fin 4)) (Set.range err2Theta1) := by
    rw [Set.disjoint_left]
    rintro θ hθ ⟨j, rfl⟩
    fin_cases j <;> simp [err2Theta1_def] at hθ
  have hneq : err2Dens 0 ≠ err2Dens 3 := fun heq ↦ by
    have h1 := congr_fun heq 1
    simp [err2Dens_def] at h1
  have hω0 : err2Omega0 ∈ Optimization.stdSimplex (Fin 2) := by
    rw [Optimization.mem_stdSimplex_iff]
    refine ⟨fun j ↦ by simp [err2Omega0_apply], ?_⟩
    rw [Fin.sum_univ_two]; simp [err2Omega0_apply]; norm_num
  refine ⟨hnonsing, hdisj, hneq, err2_phiAh_mem, hω0,
    fun i _ ↦ ⟨err2_phiStar_mem, err2_phiStar_max err2Omega0 hω0.1⟩,
    fun i _ ↦ (err2_literal_fixed (h i)).symm, ?_⟩
  have hval : ∀ i, outerObj Measure.count err2Dens {0, 3} (1 / 2) err2Theta1 err2PhiAh
      (WithLp.ofLp (ω i)) = 2 / 5 := fun i ↦ by
    change outerObj Measure.count err2Dens {0, 3} (1 / 2) err2Theta1 err2PhiAh
      (WithLp.ofLp err2Omega0) = 2 / 5
    rw [err2_outerObj_eq err2Omega0 hω0.1]; simp [err2Omega0_apply]; norm_num
  have hinf : (Finset.range 32).inf' Finset.nonempty_range_add_one
      (fun i ↦ outerObj Measure.count err2Dens {0, 3} (1 / 2) err2Theta1 err2PhiAh
        (WithLp.ofLp (ω i))) = 2 / 5 :=
    le_antisymm ((Finset.inf'_le _ (Finset.mem_range.mpr (by decide : 0 < 32))).trans
      (hval 0).le) (Finset.le_inf' _ _ fun i _ ↦ (hval i).ge)
  have hstar : outerObj Measure.count err2Dens {0, 3} (1 / 2) err2Theta1 err2PhiAh
      (WithLp.ofLp err2OmegaStar) = 1 / 5 := by
    rw [err2_outerObj_eq err2OmegaStar err2_omegaStar_mem.1]
    simp [err2OmegaStar_apply]
  have hdist : ‖ω 0 - err2OmegaStar‖ ^ 2 = 1 / 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [ω, Real.norm_eq_abs, sq_abs, err2Omega0_apply, err2OmegaStar_apply]; norm_num
  rw [hinf, hstar, hdist]
  simp only [h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsq : (Real.sqrt 2 * (1 / 2 + (32 : ℝ) * (1 / 8 : ℝ) ^ 2) /
      (2 * ((32 : ℝ) * (1 / 8 : ℝ)))) ^ 2 < (2 / 5 - 1 / 5 : ℝ) ^ 2 := by
    calc (Real.sqrt 2 * (1 / 2 + (32 : ℝ) * (1 / 8 : ℝ) ^ 2) /
            (2 * ((32 : ℝ) * (1 / 8 : ℝ)))) ^ 2
        = Real.sqrt 2 ^ 2 * ((1 / 2 + (32 : ℝ) * (1 / 8 : ℝ) ^ 2) /
            (2 * ((32 : ℝ) * (1 / 8 : ℝ)))) ^ 2 := by ring
      _ = 2 * ((1 / 2 + (32 : ℝ) * (1 / 8 : ℝ) ^ 2) /
            (2 * ((32 : ℝ) * (1 / 8 : ℝ)))) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
      _ < (2 / 5 - 1 / 5 : ℝ) ^ 2 := by norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq

/-- **Repaired Erratum 2 verification**: vector-normalized `outerWeightNextStep` satisfies
Theorem 4 (`outer_loop_convergence`) on the exact same model. -/
theorem erratum2_repaired_outer_loop_holds {ω : ℕ → EuclideanSpace ℝ (Fin 2)} {h : ℕ → ℝ}
    {φStar : ℕ → Fin 3 → ℝ} {k : ℕ} (hω0 : ω 0 ∈ Optimization.stdSimplex (Fin 2))
    (hφStar_mem : ∀ i ≤ k, φStar i ∈ levelTestSet Measure.count err2Dens {0, 3} (1 / 2))
    (hφStar_max : ∀ i ≤ k,
      IsMaxOn (discreteWapDiff Measure.count err2Dens err2Theta1 err2PhiAh (WithLp.ofLp (ω i)))
        (levelTestSet Measure.count err2Dens {0, 3} (1 / 2)) (φStar i))
    (hstep : ∀ i < k, ω (i + 1) = outerWeightNextStep (h i)
      (outerSubgrad Measure.count err2Dens err2Theta1 err2PhiAh (φStar i)) (ω i))
    (hh_nonneg : ∀ i ≤ k, 0 ≤ h i) (hh_sum : 0 < ∑ i ∈ Finset.range (k + 1), h i) :
    (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
        (fun i ↦ outerObj Measure.count err2Dens {0, 3} (1 / 2) err2Theta1 err2PhiAh
          (WithLp.ofLp (ω i))) -
        outerObj Measure.count err2Dens {0, 3} (1 / 2) err2Theta1 err2PhiAh
          (WithLp.ofLp err2OmegaStar) ≤
      Real.sqrt (2 : ℕ) * (‖ω 0 - err2OmegaStar‖ ^ 2 + ∑ i ∈ Finset.range (k + 1), (h i) ^ 2) /
        (2 * ∑ i ∈ Finset.range (k + 1), h i) :=
  outer_loop_convergence (by norm_num) err2Theta1 (mem_levelTestSet_iff.mp err2_phiAh_mem).1
    (fun j ↦ err2_dens_nonneg (err2Theta1 j)) (fun _ ↦ Integrable.of_finite)
    (fun j ↦ err2_dens_integral_one (err2Theta1 j)) hω0 hφStar_mem hφStar_max hstep hh_nonneg
    hh_sum err2_omegaStar_mem err2_omegaStar_min

/-! ### Erratum 3 (`TestOpt.tex:1363`): Missing Square in Proof of Lemma 4(1) -/

private lemma norm_dualSubgrad_eq_sqrt_sum {Y Θ : Type*} [MeasurableSpace Y] {M₀ : ℕ}
    (ν : Measure Y) (f : Θ → Y → ℝ) (θ₀ : Fin M₀ → Θ) (α : ℝ) (φ : Y → ℝ) :
    ‖dualSubgrad ν f θ₀ α φ‖ =
      Real.sqrt (∑ i : Fin M₀, (rejectionProb ν f φ (θ₀ i) - α) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [dualSubgrad_apply, innerTau_def, Real.norm_eq_abs, sq_abs, neg_sq]

/-- **Repaired Erratum 3 (`TestOpt.tex:1363`)**: exact supremum formula
$\max\{1-\alpha, \alpha\}\sqrt{M_0}$ (attained at $\varphi = 1$ or $\varphi = 0$) together with its
upper bound $\sqrt{M_0 \max\{1-\alpha, \alpha\}}$. -/
theorem sSup_norm_dualSubgrad_eq_and_le_sqrt {Y Θ : Type*} [MeasurableSpace Y] {M₀ : ℕ}
    {ν : Measure Y} {f : Θ → Y → ℝ} {θ₀ : Fin M₀ → Θ} {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hf_nonneg : ∀ i, ∀ᵐ y ∂ν, 0 ≤ f (θ₀ i) y)
    (hf_int : ∀ i, Integrable (f (θ₀ i)) ν) (hf_one : ∀ i, ∫ y, f (θ₀ i) y ∂ν = 1) :
    sSup {x | ∃ φ ∈ testSet Y,
        x = Real.sqrt (∑ i : Fin M₀, (rejectionProb ν f φ (θ₀ i) - α) ^ 2)} =
      max (1 - α) α * Real.sqrt M₀ ∧
      max (1 - α) α * Real.sqrt M₀ ≤ Real.sqrt (M₀ * max (1 - α) α) := by
  set S : Set ℝ := {x | ∃ φ ∈ testSet Y,
    x = Real.sqrt (∑ i : Fin M₀, (rejectionProb ν f φ (θ₀ i) - α) ^ 2)}
  have hup : ∀ x ∈ S, x ≤ max (1 - α) α * Real.sqrt M₀ := by
    rintro _ ⟨φ, hφ, rfl⟩
    rw [← norm_dualSubgrad_eq_sqrt_sum]
    exact dualSubgrad_norm_le hα hφ hf_nonneg hf_int hf_one
  have hbdd : BddAbove S := ⟨_, hup⟩
  have hsup : sSup S = max (1 - α) α * Real.sqrt M₀ := by
    refine le_antisymm (csSup_le ⟨_, 0, zero_mem_testSet Y, rfl⟩ hup) ?_
    rcases le_total α (1 - α) with hle | hle
    · have hval : Real.sqrt (∑ i : Fin M₀, (rejectionProb ν f 1 (θ₀ i) - α) ^ 2) =
          max (1 - α) α * Real.sqrt M₀ := by
        simp only [rejectionProb_one, hf_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg M₀), Real.sqrt_sq (sub_nonneg.mpr hα.2), max_eq_left hle,
          mul_comm]
      exact hval ▸ le_csSup hbdd ⟨1, one_mem_testSet Y, rfl⟩
    · have hval : Real.sqrt (∑ i : Fin M₀, (rejectionProb ν f 0 (θ₀ i) - α) ^ 2) =
          max (1 - α) α * Real.sqrt M₀ := by
        simp only [rejectionProb_zero, zero_sub, neg_sq, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg M₀), Real.sqrt_sq hα.1, max_eq_right hle,
          mul_comm]
      exact hval ▸ le_csSup hbdd ⟨0, zero_mem_testSet Y, rfl⟩
  refine ⟨hsup, Real.le_sqrt_of_sq_le ?_⟩
  have hp0 : 0 ≤ max (1 - α) α := hα.1.trans (le_max_right (1 - α) α)
  have hp1 : max (1 - α) α ≤ 1 := max_le (by linarith [hα.1]) hα.2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M₀), mul_comm]
  exact mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_of_le_one_right hp0 hp1)
    (Nat.cast_nonneg M₀)

/-- **Erratum 3 counterexample (`TestOpt.tex:1363`)**: at $M_0 = 2$ (distinct null densities)
and $\alpha = 1/2$, the supremum in equation `(1363)` equals $\sqrt{2}/2$, strictly smaller than
$\sqrt{M_0 \max\{1-\alpha,\alpha\}} = 1$. -/
theorem erratum3_eq1363_counterexample :
    let f : Fin 2 → Bool → ℝ :=
      fun i b ↦ if i = 0 then (if b then 0 else 1) else (if b then 1 else 0)
    f 0 ≠ f 1 ∧
      sSup {x | ∃ φ ∈ testSet Bool,
          x = Real.sqrt (∑ i : Fin 2, (rejectionProb Measure.count f φ i - 1 / 2) ^ 2)} =
        Real.sqrt 2 / 2 ∧
      Real.sqrt 2 / 2 < Real.sqrt ((2 : ℕ) * max (1 - (1 / 2 : ℝ)) (1 / 2)) := by
  intro f
  have hne : f 0 ≠ f 1 := fun heq ↦ by
    have hfalse := congr_fun heq false
    simp [f] at hfalse
  have hf_nn : ∀ i : Fin 2, ∀ᵐ b ∂Measure.count, 0 ≤ f i b := fun i ↦
    Filter.Eventually.of_forall fun b ↦ by fin_cases i <;> cases b <;> simp [f]
  have hf_one : ∀ i : Fin 2, ∫ b, f i b ∂Measure.count = 1 := fun i ↦ by
    rw [MeasureTheory.integral_count, Fintype.sum_bool]
    fin_cases i <;> simp [f]
  have hmain := (sSup_norm_dualSubgrad_eq_and_le_sqrt (α := 1 / 2) (θ₀ := id) (f := f)
    ⟨by norm_num, by norm_num⟩ hf_nn (fun _ ↦ Integrable.of_finite) hf_one).1
  have hrhs : max (1 - (1 / 2 : ℝ)) (1 / 2) * Real.sqrt (2 : ℕ) = Real.sqrt 2 / 2 := by
    simp only [Nat.cast_ofNat]
    norm_num
    ring
  refine ⟨hne, hmain.trans hrhs, ?_⟩
  have hsq : (Real.sqrt 2 / 2) ^ 2 < Real.sqrt ((2 : ℕ) * max (1 - (1 / 2 : ℝ)) (1 / 2)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hsq

/-! ### Erratum 4 (`TestOpt.tex:761`): Uninverted $\Omega$ in Normalization of $T$ -/

/-- Literal transformation $T$ printed in `TestOpt.tex:761`, normalizing by
$(a_0' \Omega a_0)^{-1/2}$ instead of $(a_0' \Omega^{-1} a_0)^{-1/2}$. -/
def literalIvStatT {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (Y : Matrix (Fin n) (Fin 2) ℝ)
    (Ω : Matrix (Fin 2) (Fin 2) ℝ) (β₀ : ℝ) : Fin k → ℝ :=
  let a₀ := ivVecA β₀
  (Real.sqrt (dotProduct a₀ (Ω.mulVec a₀)))⁻¹ •
    ((CFC.sqrt (Z.transpose * Z))⁻¹.mulVec (Z.transpose.mulVec (Y.mulVec (Ω⁻¹.mulVec a₀))))

theorem literalIvStatT_def {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ)
    (Y : Matrix (Fin n) (Fin 2) ℝ) (Ω : Matrix (Fin 2) (Fin 2) ℝ) (β₀ : ℝ) :
    literalIvStatT Z Y Ω β₀ =
      (Real.sqrt (dotProduct (ivVecA β₀) (Ω.mulVec (ivVecA β₀))))⁻¹ •
        ((CFC.sqrt (Z.transpose * Z))⁻¹.mulVec
          (Z.transpose.mulVec (Y.mulVec (Ω⁻¹.mulVec (ivVecA β₀))))) := by rfl

/-- Section 6.1.1 benchmark reduced-form error covariance
$\Omega = \begin{pmatrix} 1 & 1/2 \\ 1/2 & 1 \end{pmatrix}$ (`TestOpt.tex:791, 806`). -/
def err4Omega : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 2; 1 / 2, 1]

theorem err4Omega_def : err4Omega = !![(1 : ℝ), 1 / 2; 1 / 2, 1] := by rfl

/-- Positive definiteness of `err4Omega`. -/
theorem err4Omega_posDef : err4Omega.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [err4Omega_def]
  · have hquad : star x ⬝ᵥ err4Omega.mulVec x = (x 0 + x 1 / 2) ^ 2 + (3 / 4) * x 1 ^ 2 := by
      simp [err4Omega_def, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    by_cases h1 : x 1 = 0
    · have h0 : x 0 ≠ 0 := fun h ↦ hx (by ext i; fin_cases i <;> simp [h, h1])
      rw [hquad, h1]
      have hsq : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      linarith
    · rw [hquad]
      have hpos : (0 : ℝ) < (3 / 4) * x 1 ^ 2 := by positivity
      linarith [sq_nonneg (x 0 + x 1 / 2)]

private lemma err4Omega_inv :
    err4Omega⁻¹ = !![(4 / 3 : ℝ), -(2 / 3); -(2 / 3), 4 / 3] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [err4Omega_def, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma err4_null_law_repaired :
    let P : Measure (Fin 5 → EuclideanSpace ℝ (Fin 2)) :=
      Measure.pi fun _ ↦ ProbabilityTheory.multivariateGaussian 0 err4Omega
    let V : (Fin 5 → EuclideanSpace ℝ (Fin 2)) → Matrix (Fin 5) (Fin 2) ℝ := fun v r j ↦ v r j
    ProbabilityTheory.HasLaw
      (fun v ↦ WithLp.toLp 2 (ivStatT (1 : Matrix (Fin 5) (Fin 5) ℝ) (V v) err4Omega 0))
      (ProbabilityTheory.multivariateGaussian 0 1) P := by
  intro P V
  have hZZ : ((1 : Matrix (Fin 5) (Fin 5) ℝ).transpose * 1).PosDef := by
    simpa only [Matrix.transpose_one, Matrix.one_mul] using
      (Matrix.PosDef.one : (1 : Matrix (Fin 5) (Fin 5) ℝ).PosDef)
  have hV_indep : ProbabilityTheory.iIndepFun
      (fun r (v : Fin 5 → EuclideanSpace ℝ (Fin 2)) ↦ WithLp.toLp 2 (V v r)) P := by
    have hfun : (fun r (v : Fin 5 → EuclideanSpace ℝ (Fin 2)) ↦ WithLp.toLp 2 (V v r)) =
        fun r v ↦ v r := by
      ext r v i; rfl
    rw [hfun]
    exact ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
  have hV_law : ∀ r : Fin 5, ProbabilityTheory.HasLaw
      (fun v : Fin 5 → EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 (V v r))
      (ProbabilityTheory.multivariateGaussian 0 err4Omega) P := fun r ↦
    { aemeasurable := (measurable_pi_apply r).aemeasurable
      map_eq := (MeasureTheory.measurePreserving_eval
        (fun _ : Fin 5 ↦ ProbabilityTheory.multivariateGaussian 0 err4Omega) r).map_eq }
  have hT := hasLaw_ivStatT_null (β₀ := 0) (π := 0) hZZ err4Omega_posDef hV_indep hV_law
  have hsig : ivSignalMatrix (1 : Matrix (Fin 5) (Fin 5) ℝ) 0 (ivVecA 0) = 0 := by
    ext i j; simp [ivSignalMatrix_def]
  have hmean : ivStatTNullMean (1 : Matrix (Fin 5) (Fin 5) ℝ) err4Omega 0 0 = 0 := by
    ext i; simp [ivStatTNullMean_def]
  simpa only [hsig, zero_add, hmean] using hT

/-- **Repaired Erratum 4 verification (`TestOpt.tex:761, 791`)**: under the Section 6.1.1
benchmark ($\beta_0 = 0$, $\pi = 0$, $k = 5$, $\Omega_{12} = 1/2$), the repaired `ivStatT` has
exact identity covariance matrix `TauCeti.covMatrix ... = 1`. -/
theorem erratum4_repaired_ivStatT_cov_holds :
    let P : Measure (Fin 5 → EuclideanSpace ℝ (Fin 2)) :=
      Measure.pi fun _ ↦ ProbabilityTheory.multivariateGaussian 0 err4Omega
    let V : (Fin 5 → EuclideanSpace ℝ (Fin 2)) → Matrix (Fin 5) (Fin 2) ℝ := fun v r j ↦ v r j
    TauCeti.covMatrix (P.map fun v ↦
      WithLp.toLp 2 (ivStatT (1 : Matrix (Fin 5) (Fin 5) ℝ) (V v) err4Omega 0)) = 1 := by
  intro P V
  rw [err4_null_law_repaired.map_eq]
  exact TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one

/-- **Erratum 4 counterexample (`TestOpt.tex:761, 791`)**: at the paper's benchmark ($\beta_0 = 0$,
$\pi = 0$, $k = 5$, $\Omega_{12} = 1/2$), $a_0' \Omega a_0 = 1$ whereas
$a_0' \Omega^{-1} a_0 = 4/3$, so the literal printed `literalIvStatT` has variance $4/3 \ne 1$ and
fails $\mathrm{Cov}(T) = I_k$. -/
theorem erratum4_literal_ivStatT_cov_fails :
    let P : Measure (Fin 5 → EuclideanSpace ℝ (Fin 2)) :=
      Measure.pi fun _ ↦ ProbabilityTheory.multivariateGaussian 0 err4Omega
    let V : (Fin 5 → EuclideanSpace ℝ (Fin 2)) → Matrix (Fin 5) (Fin 2) ℝ := fun v r j ↦ v r j
    let μLit := P.map fun v ↦
      WithLp.toLp 2 (literalIvStatT (1 : Matrix (Fin 5) (Fin 5) ℝ) (V v) err4Omega 0)
    TauCeti.covMatrix μLit 0 0 = 4 / 3 ∧ TauCeti.covMatrix μLit ≠ 1 := by
  intro P V μLit
  let T_rep : (Fin 5 → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 5) :=
    fun v ↦ WithLp.toLp 2 (ivStatT (1 : Matrix (Fin 5) (Fin 5) ℝ) (V v) err4Omega 0)
  have hT_law : ProbabilityTheory.HasLaw T_rep (ProbabilityTheory.multivariateGaussian 0 1) P :=
    err4_null_law_repaired
  have haΩ : dotProduct (ivVecA 0) (err4Omega.mulVec (ivVecA 0)) = 1 := by
    simp [err4Omega_def, ivVecA_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have haΩ_inv : dotProduct (ivVecA 0) (err4Omega⁻¹.mulVec (ivVecA 0)) = 4 / 3 := by
    rw [err4Omega_inv]
    simp [ivVecA_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hscale : (fun v ↦ WithLp.toLp 2
      (literalIvStatT (1 : Matrix (Fin 5) (Fin 5) ℝ) (V v) err4Omega 0)) =
      fun v ↦ Real.sqrt (4 / 3) • T_rep v := by
    ext v i
    simp only [T_rep, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, literalIvStatT_def,
      ivStatT_def, haΩ, haΩ_inv, Real.sqrt_one, inv_one, one_mul]
    rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)), one_mul]
  have hf_meas : Measurable (fun z : EuclideanSpace ℝ (Fin 5) ↦ z 0) :=
    (PiLp.continuous_apply 2 _ 0).measurable
  have hLit_law : ProbabilityTheory.HasLaw
      (fun v ↦ Real.sqrt (4 / 3) • T_rep v) μLit P :=
    { aemeasurable := (continuous_const_smul (Real.sqrt (4 / 3))).measurable.comp_aemeasurable
        hT_law.aemeasurable
      map_eq := congrArg (fun fn ↦ Measure.map fn P) hscale.symm }
  have h00 : TauCeti.covMatrix μLit 0 0 = 4 / 3 := by
    rw [TauCeti.covMatrix_apply]
    have hc1 := (hLit_law.covariance_fun_comp hf_meas.aemeasurable hf_meas.aemeasurable).symm
    have hsmul : (fun v ↦ (Real.sqrt (4 / 3) • T_rep v) 0) =
        fun v ↦ Real.sqrt (4 / 3) * T_rep v 0 := funext fun _ ↦ rfl
    rw [hc1, hsmul, ProbabilityTheory.covariance_const_mul_left,
      ProbabilityTheory.covariance_const_mul_right]
    have hc2 := hT_law.covariance_fun_comp hf_meas.aemeasurable hf_meas.aemeasurable
    have hG : ProbabilityTheory.covariance (fun z : EuclideanSpace ℝ (Fin 5) ↦ z 0)
        (fun z : EuclideanSpace ℝ (Fin 5) ↦ z 0)
        (ProbabilityTheory.multivariateGaussian 0 1) = 1 := by
      rw [← TauCeti.covMatrix_apply,
        TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one]
      simp
    have hvar1 : ProbabilityTheory.covariance (fun v ↦ T_rep v 0) (fun v ↦ T_rep v 0) P = 1 :=
      hc2.trans hG
    rw [hvar1, mul_one, ← sq, Real.sq_sqrt (by norm_num)]
  refine ⟨h00, fun heq ↦ ?_⟩
  have h1 : TauCeti.covMatrix μLit 0 0 = (1 : Matrix (Fin 5) (Fin 5) ℝ) 0 0 :=
    congrFun (congrFun heq 0) 0
  rw [h00, Matrix.one_apply_eq] at h1
  norm_num at h1

end Papers.arxiv_2512_19843
