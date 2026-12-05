module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaokai Chang, Junfeng Yang, Jianchao Bai,
   Jianxiong Cao, "A primal-dual splitting algorithm with convex combination and larger step
   sizes for composite monotone inclusion problems", arXiv:2510.00437,
   https://arxiv.org/abs/2510.00437. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00437.LimitingCase
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Sections 5.2, 5.3, and 6.1: Modified PDSA, Adaptive Heuristics, Sharpness, and Non-Vacuity

Formalizes Sections 5.2, 5.3, and 6.1 of Chang–Yang–Bai–Cao (`arXiv:2510.00437`) under standard
Lean axioms:
- Section 5.2 (Algorithm 5.1, `alg-os-imp`): equivalence of the modified PDSA with the
  fixed-point iteration $T_P$ for the nondiagonal block operator $P$ and weak convergence on
  $\widehat{\Theta}$.
- Section 5.3: adaptive update rule for $(\theta, \eta)$ preserving membership in $\Theta$.
- Section 6.1 (`sec:he`, Equation `he_example`): He–Yuan sharpness example showing one-step
  convergence of Algorithm 3.1 when $\theta = \eta = \tau = \gamma = 1$, whereas at $P = \Phi_K$
  with $\gamma \in (0, 4)$, $T_P$ has unit-modulus eigenvalues, preserves the $M$-norm, has unique
  fixed point $0$, fails to converge from any nonzero point, and has Cesàro means converging to $0$.
- Joint non-vacuity witness verifying simultaneous satisfiability of the hypotheses across all
  main theorems.
-/

public section

open Filter Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2510_00437

/-! ### Section 5.2: Modified PDSA with Nondiagonal $P$ (Algorithm 5.1) -/

section ModifiedPDSA

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- One step of Algorithm 5.1 (`modPdsaStep`) coincides with the fixed-point operator $T_P$ for
the nondiagonal block operator $P = \begin{pmatrix} \theta I & \gamma K^* \\ \gamma K &
\eta\gamma I \end{pmatrix}$ with $\gamma = \tau\sigma$. -/
theorem modPdsaStep_eq_pdsaOp (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G)
    (θ η τ σ : ℝ) (z : WithLp 2 (H × G)) :
    modPdsaStep A B K θ η τ σ z = pdsaOp A B K τ σ (nondiagP K θ η (τ * σ)) z := by
  apply WithLp.ofLp_injective
  rw [modPdsaStep_def, pdsaOp_def, nondiagP_apply]
  ext
  · change z.ofLp.1 + θ • (pdsaX A K τ σ z - z.ofLp.1) +
        (τ * σ) • K.adjoint (pdsaW A B K τ σ z - K (pdsaX A K τ σ z)) =
      z.ofLp.1 + (θ • (pdsaX A K τ σ z - z.ofLp.1) +
        (τ * σ) • K.adjoint (pdsaW A B K τ σ z - K (pdsaX A K τ σ z)))
    exact add_assoc _ _ _
  · change z.ofLp.2 + (τ * σ) • K (pdsaX A K τ σ z - z.ofLp.1) +
        (η * (τ * σ)) • (pdsaW A B K τ σ z - K (pdsaX A K τ σ z)) =
      z.ofLp.2 + ((τ * σ) • K (pdsaX A K τ σ z - z.ofLp.1) +
        (η * (τ * σ)) • (pdsaW A B K τ σ z - K (pdsaX A K τ σ z)))
    exact add_assoc _ _ _

/-- The $n$-th iterate of Algorithm 5.1 (`modPdsaIter`) equals the $n$-th iterate of $T_P$
with nondiagonal $P$ starting from $(v_0, u_0)$. -/
theorem modPdsaIter_eq_iterate_pdsaOp (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G)
    (θ η τ σ : ℝ) (v₀ : H) (u₀ : G) (n : ℕ) :
    modPdsaIter A B K θ η τ σ v₀ u₀ n =
      (pdsaOp A B K τ σ (nondiagP K θ η (τ * σ)))^[n] (WithLp.toLp 2 (v₀, u₀)) := by
  induction n with
  | zero => exact modPdsaIter_zero A B K θ η τ σ v₀ u₀
  | succ n ih =>
    rw [modPdsaIter_succ, Function.iterate_succ_apply', ← ih, modPdsaStep_eq_pdsaOp]

/-- **Section 5.2 convergence of Algorithm 5.1 (`alg-os-imp`)**: for $(\theta, \eta, \tau\sigma)
\in \widehat{\Theta}$ and nonempty primal-dual solution set $\Omega$, the iterates
$\mathbf{z}_n = (v_n, u_n)$ of Algorithm 5.1 converge weakly to a fixed point
$\mathbf{z}^\star \in \mathrm{Fix}\,T_P$, with $v^\star \in \mathrm{zer}(A + K^* B K)$ and
$v_n \rightharpoonup v^\star$ weakly in $\mathcal{H}$. -/
theorem theorem_modPdsa_weak_convergence {A : H → Set H} {B : G → Set G}
    (hA : MonotoneOperator.IsMaximalMonotone A) (hB : MonotoneOperator.IsMaximalMonotone B)
    (K : H →L[ℝ] G) {θ η τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hparam : (θ, η, τ * σ) ∈ paramSetHat K)
    (hΩ : (primalDualSolutions A B K).Nonempty) (v₀ : H) (u₀ : G) :
    ∃ zStar ∈ Function.fixedPoints (pdsaOp A B K τ σ (nondiagP K θ η (τ * σ))),
      Tendsto (fun n ↦ toWeakSpace ℝ (WithLp 2 (H × G)) (modPdsaIter A B K θ η τ σ v₀ u₀ n))
        atTop (𝓝 (toWeakSpace ℝ (WithLp 2 (H × G)) zStar)) ∧
      zStar.ofLp.1 ∈ primalSolutions A B K ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (modPdsaIter A B K θ η τ σ v₀ u₀ n).ofLp.1)
        atTop (𝓝 (toWeakSpace ℝ H zStar.ofLp.1)) := by
  obtain ⟨lP, uP, hP⟩ := exists_isMetricOperator_nondiagP hparam
  have hDiff := isMetricOperator_phiK_sub_nondiagP hparam
  have hFix : (Function.fixedPoints (pdsaOp A B K τ σ (nondiagP K θ η (τ * σ)))).Nonempty :=
    (fixedPoints_pdsaOp_nonempty_iff hA hB K hτ hσ hP).mpr hΩ
  obtain ⟨zStar, hzStar_fix, hzStar_weak, hvStar_mem, hv_weak⟩ :=
    theorem_pdsaOp_weak_convergence hA hB K hτ hσ hP hDiff hFix (WithLp.toLp 2 (v₀, u₀))
  refine ⟨zStar, hzStar_fix, ?_, hvStar_mem, ?_⟩
  · exact hzStar_weak.congr fun n ↦ by rw [modPdsaIter_eq_iterate_pdsaOp]
  · exact hv_weak.congr fun n ↦ by rw [modPdsaIter_eq_iterate_pdsaOp]

end ModifiedPDSA

/-! ### Section 5.3: Adaptive Adjustment Heuristic for $\theta$ and $\eta$ -/

section AdaptiveHeuristic

section

variable {H G : Type*} [NormedAddCommGroup H] [NormedAddCommGroup G]

/-- Variable residual ratio $r_n := \|v_n - v_{n-1}\| / \|u_n - u_{n-1}\|$ from
Section 5.3 (`.tex:1120`). -/
noncomputable def adaptiveResidualRatio (zPrev zCurr : WithLp 2 (H × G)) : ℝ :=
  ‖zCurr.ofLp.1 - zPrev.ofLp.1‖ / ‖zCurr.ofLp.2 - zPrev.ofLp.2‖

/-- Definitional equality for `adaptiveResidualRatio`. -/
theorem adaptiveResidualRatio_def (zPrev zCurr : WithLp 2 (H × G)) :
    adaptiveResidualRatio zPrev zCurr =
      ‖zCurr.ofLp.1 - zPrev.ofLp.1‖ / ‖zCurr.ofLp.2 - zPrev.ofLp.2‖ := by
  rfl

/-- Evaluation simp lemma for `adaptiveResidualRatio`. -/
@[simp]
theorem adaptiveResidualRatio_apply (zPrev zCurr : WithLp 2 (H × G)) :
    adaptiveResidualRatio zPrev zCurr =
      ‖zCurr.ofLp.1 - zPrev.ofLp.1‖ / ‖zCurr.ofLp.2 - zPrev.ofLp.2‖ := by
  rfl

end

section

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Adaptive update rule for $(\theta_n, \eta_n)$ from Section 5.3 (`.tex:1122–1125`):
- if $r \le 4/5$, $\theta' = \min(5\theta/4, \overline{\theta})$ and
  $\eta' = \varepsilon(2 - \gamma \|K\|^2 / (2 - \theta'))$;
- if $r \ge 5/4$, $\eta' = \min(5\eta/4, \overline{\eta})$ and
  $\theta' = \varepsilon(2 - \gamma \|K\|^2 / (2 - \eta'))$;
- otherwise $(\theta', \eta') = (\theta, \eta)$. -/
noncomputable def adaptiveThetaEta (K : H →L[ℝ] G)
    (θBar ηBar ε γ θ η r : ℝ) : ℝ × ℝ :=
  if r ≤ 4 / 5 then
    let θ' := min (5 * θ / 4) θBar
    (θ', ε * (2 - γ * ‖K‖ ^ 2 / (2 - θ')))
  else if 5 / 4 ≤ r then
    let η' := min (5 * η / 4) ηBar
    (ε * (2 - γ * ‖K‖ ^ 2 / (2 - η')), η')
  else
    (θ, η)

/-- Definitional equality for `adaptiveThetaEta`. -/
theorem adaptiveThetaEta_def (K : H →L[ℝ] G) (θBar ηBar ε γ θ η r : ℝ) :
    adaptiveThetaEta K θBar ηBar ε γ θ η r =
      if r ≤ 4 / 5 then
        let θ' := min (5 * θ / 4) θBar
        (θ', ε * (2 - γ * ‖K‖ ^ 2 / (2 - θ')))
      else if 5 / 4 ≤ r then
        let η' := min (5 * η / 4) ηBar
        (ε * (2 - γ * ‖K‖ ^ 2 / (2 - η')), η')
      else
        (θ, η) := by
  rfl

/-- Parameter-set invariance of the Section 5.3 adaptive rule: whenever
$(\theta, \eta, \gamma) \in \Theta$, $\varepsilon \in (0, 1)$, $\overline{\theta},
\overline{\eta} > 0$, $\gamma \|K\|^2 < 2(2 - \overline{\theta})$, and
$\gamma \|K\|^2 < 2(2 - \overline{\eta})$, the updated triple $(\theta', \eta', \gamma)$
belongs to $\Theta$ for every ratio $r \in \mathbb{R}$. -/
theorem adaptiveThetaEta_mem_paramSet (K : H →L[ℝ] G)
    {θBar ηBar ε γ θ η : ℝ} (hprev : (θ, η, γ) ∈ paramSet K)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hθBar_pos : 0 < θBar) (hηBar_pos : 0 < ηBar)
    (hθBar : γ * ‖K‖ ^ 2 < 2 * (2 - θBar))
    (hηBar : γ * ‖K‖ ^ 2 < 2 * (2 - ηBar)) (r : ℝ) :
    let p := adaptiveThetaEta K θBar ηBar ε γ θ η r
    (p.1, p.2, γ) ∈ paramSet K := by
  intro p
  dsimp only [p, adaptiveThetaEta]
  obtain ⟨⟨hθ0, hθ2⟩, ⟨hη0, hη2⟩, hγ, hcond⟩ := mem_paramSet_iff.mp hprev
  have hK_nn : 0 ≤ γ * ‖K‖ ^ 2 := mul_nonneg hγ.le (sq_nonneg _)
  have hθBar2 : θBar < 2 := by linarith
  have hηBar2 : ηBar < 2 := by linarith
  split_ifs with h1 h2
  · set θ' := min (5 * θ / 4) θBar
    have hθ'0 : 0 < θ' := lt_min (by positivity) hθBar_pos
    have hθ'le : θ' ≤ θBar := min_le_right _ _
    have hθ'2 : θ' < 2 := hθ'le.trans_lt hθBar2
    have hden_pos : 0 < 2 - θ' := sub_pos.mpr hθ'2
    have hnum_lt : γ * ‖K‖ ^ 2 < 2 * (2 - θ') := by linarith
    have hratio_lt : γ * ‖K‖ ^ 2 / (2 - θ') < 2 := (div_lt_iff₀ hden_pos).mpr hnum_lt
    have hratio_nn : 0 ≤ γ * ‖K‖ ^ 2 / (2 - θ') := div_nonneg hK_nn hden_pos.le
    have hη'0 : 0 < ε * (2 - γ * ‖K‖ ^ 2 / (2 - θ')) :=
      mul_pos hε.1 (sub_pos.mpr hratio_lt)
    have hη'2 : ε * (2 - γ * ‖K‖ ^ 2 / (2 - θ')) < 2 := by
      have hle2 : 2 - γ * ‖K‖ ^ 2 / (2 - θ') ≤ 2 := by linarith
      nlinarith [hε.1, hε.2]
    have hgap : γ * ‖K‖ ^ 2 <
        (2 - θ') * (2 - ε * (2 - γ * ‖K‖ ^ 2 / (2 - θ'))) := by
      have hid : (2 - θ') * (2 - ε * (2 - γ * ‖K‖ ^ 2 / (2 - θ'))) - γ * ‖K‖ ^ 2 =
          (1 - ε) * (2 * (2 - θ') - γ * ‖K‖ ^ 2) := by
        field_simp [hden_pos.ne']
        ring
      have hpos : 0 < (1 - ε) * (2 * (2 - θ') - γ * ‖K‖ ^ 2) :=
        mul_pos (sub_pos.mpr hε.2) (sub_pos.mpr hnum_lt)
      linarith
    exact mem_paramSet_iff.mpr ⟨⟨hθ'0, hθ'2⟩, ⟨hη'0, hη'2⟩, hγ, hgap⟩
  · set η' := min (5 * η / 4) ηBar
    have hη'0 : 0 < η' := lt_min (by positivity) hηBar_pos
    have hη'le : η' ≤ ηBar := min_le_right _ _
    have hη'2 : η' < 2 := hη'le.trans_lt hηBar2
    have hden_pos : 0 < 2 - η' := sub_pos.mpr hη'2
    have hnum_lt : γ * ‖K‖ ^ 2 < 2 * (2 - η') := by linarith
    have hratio_lt : γ * ‖K‖ ^ 2 / (2 - η') < 2 := (div_lt_iff₀ hden_pos).mpr hnum_lt
    have hratio_nn : 0 ≤ γ * ‖K‖ ^ 2 / (2 - η') := div_nonneg hK_nn hden_pos.le
    have hθ'0 : 0 < ε * (2 - γ * ‖K‖ ^ 2 / (2 - η')) :=
      mul_pos hε.1 (sub_pos.mpr hratio_lt)
    have hθ'2 : ε * (2 - γ * ‖K‖ ^ 2 / (2 - η')) < 2 := by
      have hle2 : 2 - γ * ‖K‖ ^ 2 / (2 - η') ≤ 2 := by linarith
      nlinarith [hε.1, hε.2]
    have hgap : γ * ‖K‖ ^ 2 <
        (2 - ε * (2 - γ * ‖K‖ ^ 2 / (2 - η'))) * (2 - η') := by
      have hid : (2 - ε * (2 - γ * ‖K‖ ^ 2 / (2 - η'))) * (2 - η') - γ * ‖K‖ ^ 2 =
          (1 - ε) * (2 * (2 - η') - γ * ‖K‖ ^ 2) := by
        field_simp [hden_pos.ne']
        ring
      have hpos : 0 < (1 - ε) * (2 * (2 - η') - γ * ‖K‖ ^ 2) :=
        mul_pos (sub_pos.mpr hε.2) (sub_pos.mpr hnum_lt)
      linarith
    exact mem_paramSet_iff.mpr ⟨⟨hθ'0, hθ'2⟩, ⟨hη'0, hη'2⟩, hγ, hgap⟩
  · exact mem_paramSet_iff.mpr ⟨⟨hθ0, hθ2⟩, ⟨hη0, hη2⟩, hγ, hcond⟩

end

end AdaptiveHeuristic

/-! ### Section 6.1: He–Yuan Sharpness Example (`sec:he`, Equation `he_example`) -/

section HeYuanExample

/-- The zero operator $A = \partial g$ with $g \equiv 0$ on $\mathbb{R}$ for the He–Yuan
example $\min_{x \in \mathbb{R}} \max_{y \in \mathbb{R}} x y$. -/
def heYuanA : ℝ → Set ℝ :=
  MonotoneOperator.ofFun (fun _ ↦ 0)

/-- Definitional equality for `heYuanA`. -/
theorem heYuanA_def : heYuanA = MonotoneOperator.ofFun (fun _ ↦ 0) := by
  rfl

/-- Evaluation simp lemma for `heYuanA`. -/
@[simp]
theorem heYuanA_apply (x : ℝ) : heYuanA x = {0} := by
  rfl

/-- The normal cone operator $B = \partial \iota_{\{0\}}$ on $\mathbb{R}$ (dual to $f^* \equiv 0$)
for the He–Yuan example $\min_{x \in \mathbb{R}} \max_{y \in \mathbb{R}} x y$. -/
noncomputable def heYuanB : ℝ → Set ℝ :=
  fun w ↦ if w = 0 then Set.univ else ∅

/-- Definitional equality for `heYuanB`. -/
theorem heYuanB_def : heYuanB = fun w ↦ if w = 0 then Set.univ else ∅ := by
  rfl

/-- Evaluation simp lemma for `heYuanB`. -/
@[simp]
theorem heYuanB_apply (w : ℝ) : heYuanB w = if w = 0 then Set.univ else ∅ := by
  rfl

/-- `heYuanA` is maximally monotone on $\mathbb{R}$. -/
theorem isMaximalMonotone_heYuanA : MonotoneOperator.IsMaximalMonotone heYuanA :=
  MonotoneOperator.isMaximalMonotone_zero

/-- `heYuanB` is maximally monotone on $\mathbb{R}$. -/
theorem isMaximalMonotone_heYuanB : MonotoneOperator.IsMaximalMonotone heYuanB := by
  rw [MonotoneOperator.isMaximalMonotone_iff_surjective_id_add]
  refine ⟨?_, fun y ↦ ⟨0, by simp⟩⟩
  intro x y u v hu hv
  simp only [heYuanB_apply] at hu hv
  split_ifs at hu with hx
  · split_ifs at hv with hy
    · simp [hx, hy]
    · exact hv.elim
  · exact hu.elim

/-- The resolvent of `heYuanA` is the identity map on $\mathbb{R}$. -/
theorem resolvent_heYuanA {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    MonotoneOperator.resolvent heYuanA τ x = x := by
  symm
  rw [isMaximalMonotone_heYuanA.eq_resolvent_iff_mem hτ, heYuanA_apply]
  simp

/-- The resolvent of `heYuanB` is identically $0$ on $\mathbb{R}$. -/
theorem resolvent_heYuanB {τ : ℝ} (hτ : 0 < τ) (w : ℝ) :
    MonotoneOperator.resolvent heYuanB τ w = 0 := by
  symm
  rw [isMaximalMonotone_heYuanB.eq_resolvent_iff_mem hτ, heYuanB_apply]
  simp

/-- Section 6.1 (`.tex:1164–1165`): when $\theta = \eta = \tau = \gamma = 1$ (so $\sigma = 1$)
and $(x_0, y_0) = (1, 1)$, Algorithm 3.1 applied to the He–Yuan problem attains the unique saddle
point $(x_1, y_1) = (0, 0)$ after one step, matching CP-PDHG. -/
theorem heYuan_alg31_first_step :
    let s₁ := pdsaAlgIter heYuanA heYuanB (ContinuousLinearMap.id ℝ ℝ) 1 1 1 1 1 1 1
    s₁.x = 0 ∧ s₁.y = 0 := by
  intro s₁
  have hs₁ :
      s₁ = pdsaAlgStep heYuanA heYuanB (ContinuousLinearMap.id ℝ ℝ) 1 1 1 1 ⟨1, 1, 1, 1⟩ := by
    dsimp only [s₁]
    rw [pdsaAlgIter_succ, pdsaAlgIter_zero]
  have hx : s₁.x = 0 := by
    rw [hs₁, pdsaAlgStep_def]
    dsimp only
    rw [resolvent_heYuanA zero_lt_one]
    simp [ContinuousLinearMap.adjoint_id]
  have hy : s₁.y = 0 := by
    rw [hs₁, pdsaAlgStep_def]
    dsimp only
    rw [resolvent_heYuanA zero_lt_one, resolvent_heYuanB (inv_pos.mpr zero_lt_one)]
    simp [ContinuousLinearMap.adjoint_id]
  exact ⟨hx, hy⟩

/-- Closed-form $2 \times 2$ linear matrix representation of $T_{\Phi_K}$ for the He–Yuan example
(Section 6.1):
$T_{\Phi_K}(v, u) = ((\gamma^2 - 3\gamma + 1) v + (2 - \gamma) u,\,
(\gamma^2 - 2\gamma) v + (1 - \gamma) u)$ with $\gamma = \tau\sigma$. -/
theorem heYuan_pdsaOp_eq {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (z : WithLp 2 (ℝ × ℝ)) :
    let γ := τ * σ
    pdsaOp heYuanA heYuanB (ContinuousLinearMap.id ℝ ℝ) τ σ
        (phiK (ContinuousLinearMap.id ℝ ℝ) γ) z =
      WithLp.toLp 2
        ((γ ^ 2 - 3 * γ + 1) * z.ofLp.1 + (2 - γ) * z.ofLp.2,
         (γ ^ 2 - 2 * γ) * z.ofLp.1 + (1 - γ) * z.ofLp.2) := by
  intro γ
  have hx : pdsaX heYuanA (ContinuousLinearMap.id ℝ ℝ) τ σ z =
      (1 - γ) * z.ofLp.1 + z.ofLp.2 := by
    rw [pdsaX_def, resolvent_heYuanA hτ, ContinuousLinearMap.adjoint_id]
    change z.ofLp.1 - τ * (σ * z.ofLp.1 - τ⁻¹ * z.ofLp.2) = (1 - γ) * z.ofLp.1 + z.ofLp.2
    dsimp only [γ]
    field_simp [hτ.ne']
    ring
  have hw : pdsaW heYuanA heYuanB (ContinuousLinearMap.id ℝ ℝ) τ σ z = 0 := by
    rw [pdsaW_def, resolvent_heYuanB (inv_pos.mpr hσ)]
  apply WithLp.ofLp_injective
  rw [pdsaOp_def, phiK_apply, hx, hw, ContinuousLinearMap.adjoint_id]
  ext
  · change z.ofLp.1 + (2 * (((1 - γ) * z.ofLp.1 + z.ofLp.2) - z.ofLp.1) +
        γ * (0 - ((1 - γ) * z.ofLp.1 + z.ofLp.2))) = _
    ring
  · change z.ofLp.2 + (γ * (((1 - γ) * z.ofLp.1 + z.ofLp.2) - z.ofLp.1) +
        (2 * γ) * (0 - ((1 - γ) * z.ofLp.1 + z.ofLp.2))) = _
    ring

/-- For $\gamma \in (0, 4)$, the operator $\Phi_I = \begin{pmatrix} 2 & \gamma \\ \gamma &
2\gamma \end{pmatrix}$ on $\mathbb{R}^2$ is a metric operator (self-adjoint and strongly
positive definite). -/
theorem heYuan_isMetricOperator_phiK {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 4) :
    ∃ lMin lMax : ℝ,
      MonotoneOperator.IsMetricOperator (phiK (ContinuousLinearMap.id ℝ ℝ) γ) lMin lMax := by
  set lMin := γ * (4 - γ) / (4 + 4 * γ)
  have hden : 0 < 4 + 4 * γ := by linarith [hγ.1]
  have hlpos : 0 < lMin := div_pos (mul_pos hγ.1 (sub_pos.mpr hγ.2)) hden
  have h2ml : 0 < 2 - lMin := by
    have hlt : lMin < 2 := (div_lt_iff₀ hden).mpr (by nlinarith [hγ.1, hγ.2])
    linarith
  have hdisc : 0 < (2 - lMin) * (2 * γ - lMin) - γ ^ 2 := by
    have hlin : (2 + 2 * γ) * lMin = γ * (4 - γ) / 2 := by
      dsimp only [lMin]
      have hne : 2 + 2 * γ ≠ 0 := by linarith [hγ.1]
      rw [show 4 + 4 * γ = 2 * (2 + 2 * γ) by ring, ← div_div, mul_div_cancel₀ _ hne]
    have hprod : (2 - lMin) * (2 * γ - lMin) - γ ^ 2 =
        lMin ^ 2 - (2 + 2 * γ) * lMin + γ * (4 - γ) := by ring
    rw [hprod, hlin]
    nlinarith [sq_nonneg lMin, mul_pos hγ.1 (sub_pos.mpr hγ.2)]
  refine ⟨lMin, 2 + 3 * γ, isSymmetric_phiK (ContinuousLinearMap.id ℝ ℝ) γ, hlpos,
    fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [← quadForm_apply, quadForm_phiK, WithLp.prod_norm_sq_eq_of_L2]
    change lMin * (‖z.ofLp.1‖ ^ 2 + ‖z.ofLp.2‖ ^ 2) ≤
      2 * ‖z.ofLp.1‖ ^ 2 + 2 * γ * ⟪z.ofLp.2, z.ofLp.1⟫_ℝ + 2 * γ * ‖z.ofLp.2‖ ^ 2
    have hv : ‖z.ofLp.1‖ ^ 2 = z.ofLp.1 ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    have hu : ‖z.ofLp.2‖ ^ 2 = z.ofLp.2 ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    have hi : ⟪z.ofLp.2, z.ofLp.1⟫_ℝ = z.ofLp.1 * z.ofLp.2 := by
      rw [RCLike.inner_apply, conj_trivial]
    rw [hv, hu, hi]
    have hsq : 0 ≤ ((2 - lMin) * z.ofLp.1 + γ * z.ofLp.2) ^ 2 +
        ((2 - lMin) * (2 * γ - lMin) - γ ^ 2) * z.ofLp.2 ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg hdisc.le (sq_nonneg _))
    have hmul : (2 - lMin) * ((2 - lMin) * z.ofLp.1 ^ 2 + 2 * γ * (z.ofLp.1 * z.ofLp.2) +
        (2 * γ - lMin) * z.ofLp.2 ^ 2) =
        ((2 - lMin) * z.ofLp.1 + γ * z.ofLp.2) ^ 2 +
          ((2 - lMin) * (2 * γ - lMin) - γ ^ 2) * z.ofLp.2 ^ 2 := by ring
    have hnn : 0 ≤ (2 - lMin) * z.ofLp.1 ^ 2 + 2 * γ * (z.ofLp.1 * z.ofLp.2) +
        (2 * γ - lMin) * z.ofLp.2 ^ 2 := nonneg_of_mul_nonneg_right (hmul ▸ hsq) h2ml
    linarith
  · rw [← quadForm_apply, quadForm_phiK, WithLp.prod_norm_sq_eq_of_L2]
    change 2 * ‖z.ofLp.1‖ ^ 2 + 2 * γ * ⟪z.ofLp.2, z.ofLp.1⟫_ℝ + 2 * γ * ‖z.ofLp.2‖ ^ 2 ≤
      (2 + 3 * γ) * (‖z.ofLp.1‖ ^ 2 + ‖z.ofLp.2‖ ^ 2)
    have hv : ‖z.ofLp.1‖ ^ 2 = z.ofLp.1 ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    have hu : ‖z.ofLp.2‖ ^ 2 = z.ofLp.2 ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    have hi : ⟪z.ofLp.2, z.ofLp.1⟫_ℝ = z.ofLp.1 * z.ofLp.2 := by
      rw [RCLike.inner_apply, conj_trivial]
    rw [hv, hu, hi]
    nlinarith [sq_nonneg (z.ofLp.1 - z.ofLp.2), hγ.1]

/-- The $2 \times 2$ iteration matrix representing $T_{\Phi_K}$ for the He–Yuan example
(Section 6.1): $\begin{pmatrix} \gamma^2 - 3\gamma + 1 & 2 - \gamma \\
\gamma^2 - 2\gamma & 1 - \gamma \end{pmatrix}$. -/
noncomputable def heYuanMatrix (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![γ ^ 2 - 3 * γ + 1, 2 - γ; γ ^ 2 - 2 * γ, 1 - γ]

/-- Definitional equality for `heYuanMatrix`. -/
theorem heYuanMatrix_def (γ : ℝ) :
    heYuanMatrix γ = !![γ ^ 2 - 3 * γ + 1, 2 - γ; γ ^ 2 - 2 * γ, 1 - γ] := by
  rfl

/-- Matrix-vector representation of `pdsaOp` on the He–Yuan example: applying $T_{\Phi_I}$ to
$(v, u)$ equals multiplying the vector `![v, u]` on the left by `heYuanMatrix (τ * σ)`. -/
theorem heYuan_pdsaOp_mulVec {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (z : WithLp 2 (ℝ × ℝ)) :
    let T := pdsaOp heYuanA heYuanB (ContinuousLinearMap.id ℝ ℝ) τ σ
      (phiK (ContinuousLinearMap.id ℝ ℝ) (τ * σ))
    ![(T z).ofLp.1, (T z).ofLp.2] =
      (heYuanMatrix (τ * σ)).mulVec ![z.ofLp.1, z.ofLp.2] := by
  intro T
  have hT := heYuan_pdsaOp_eq hτ hσ z
  have h1 : (T z).ofLp.1 =
      ((τ * σ) ^ 2 - 3 * (τ * σ) + 1) * z.ofLp.1 + (2 - (τ * σ)) * z.ofLp.2 :=
    congrArg (fun q : WithLp 2 (ℝ × ℝ) ↦ q.ofLp.1) hT
  have h2 : (T z).ofLp.2 =
      ((τ * σ) ^ 2 - 2 * (τ * σ)) * z.ofLp.1 + (1 - (τ * σ)) * z.ofLp.2 :=
    congrArg (fun q : WithLp 2 (ℝ × ℝ) ↦ q.ofLp.2) hT
  ext i
  fin_cases i
  · dsimp only
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, heYuanMatrix_def] using h1
  · dsimp only
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, heYuanMatrix_def] using h2

/-- Characteristic polynomial of `heYuanMatrix γ`:
$\det(\lambda I - M_\gamma) = \lambda^2 - (\gamma^2 - 4\gamma + 2)\lambda + 1$. -/
theorem heYuanMatrix_charpoly (γ : ℝ) :
    (heYuanMatrix γ).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (γ ^ 2 - 4 * γ + 2) * Polynomial.X + 1 := by
  rw [Matrix.charpoly, Matrix.det_fin_two,
    Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne (heYuanMatrix γ) 0 1 (by decide),
    Matrix.charmatrix_apply_ne (heYuanMatrix γ) 1 0 (by decide)]
  simp only [heYuanMatrix_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  ring

private lemma heYuan_eigenvector_of_root (γ : ℝ) {lam : ℂ}
    (hroot : lam ^ 2 - ((γ ^ 2 - 4 * γ + 2 : ℝ) : ℂ) * lam + 1 = 0) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ((heYuanMatrix γ).map Complex.ofReal).mulVec v = lam • v := by
  by_cases hγ2 : γ = 2
  · refine ⟨![1, 0], fun h ↦ by simpa using congrFun h 0, ?_⟩
    have hlam : lam = -1 := by
      have hsq : (lam + 1) ^ 2 = 0 := by
        calc (lam + 1) ^ 2 = lam ^ 2 - ((-2 : ℝ) : ℂ) * lam + 1 := by push_cast; ring
          _ = lam ^ 2 - ((γ ^ 2 - 4 * γ + 2 : ℝ) : ℂ) * lam + 1 := by
              rw [hγ2]; norm_num
          _ = 0 := hroot
      rw [sq, mul_self_eq_zero] at hsq
      exact add_eq_zero_iff_eq_neg.mp hsq
    ext i
    fin_cases i <;>
      simp [heYuanMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hγ2, hlam] <;>
      norm_num
  · refine ⟨![((2 - γ : ℝ) : ℂ), lam - ((γ ^ 2 - 3 * γ + 1 : ℝ) : ℂ)], ?_, ?_⟩
    · intro hv
      have hv0 := congrFun hv 0
      simp only [Matrix.cons_val_zero, Pi.zero_apply, Complex.ofReal_eq_zero] at hv0
      exact hγ2 (by linarith)
    · ext i
      fin_cases i
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
          heYuanMatrix_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul]
        push_cast
        ring
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
          heYuanMatrix_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul]
        calc ((γ ^ 2 - 2 * γ : ℝ) : ℂ) * ((2 - γ : ℝ) : ℂ) +
              ((1 - γ : ℝ) : ℂ) * (lam - ((γ ^ 2 - 3 * γ + 1 : ℝ) : ℂ))
            = lam * (lam - ((γ ^ 2 - 3 * γ + 1 : ℝ) : ℂ)) -
                (lam ^ 2 - ((γ ^ 2 - 4 * γ + 2 : ℝ) : ℂ) * lam + 1) := by
              push_cast; ring
          _ = lam * (lam - ((γ ^ 2 - 3 * γ + 1 : ℝ) : ℂ)) := by
              rw [hroot, sub_zero]

/-- For $\gamma \in (0, 4)$, the two complex numbers $\lambda_1, \lambda_2$ are roots of the
characteristic polynomial of `heYuanMatrix γ`, genuine complex eigenvalues of `heYuanMatrix γ`
with nonzero complex eigenvectors, and have modulus $1$ (Section 6.1). -/
theorem heYuan_eigenvalues_norm_one {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 4) :
    let lam₁ : ℂ := ((γ ^ 2 / 2 - 2 * γ + 1 : ℝ) : ℂ) +
      (((γ / 2 - 1) * Real.sqrt (γ * (4 - γ)) : ℝ) : ℂ) * Complex.I
    let lam₂ : ℂ := ((γ ^ 2 / 2 - 2 * γ + 1 : ℝ) : ℂ) -
      (((γ / 2 - 1) * Real.sqrt (γ * (4 - γ)) : ℝ) : ℂ) * Complex.I
    let MC : Matrix (Fin 2) (Fin 2) ℂ := (heYuanMatrix γ).map Complex.ofReal
    (Polynomial.aeval lam₁ (heYuanMatrix γ).charpoly = 0 ∧
      (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ MC.mulVec v = lam₁ • v) ∧ ‖lam₁‖ = 1) ∧
    (Polynomial.aeval lam₂ (heYuanMatrix γ).charpoly = 0 ∧
      (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ MC.mulVec v = lam₂ • v) ∧ ‖lam₂‖ = 1) := by
  intro lam₁ lam₂ MC
  set a : ℝ := γ ^ 2 / 2 - 2 * γ + 1
  set b : ℝ := (γ / 2 - 1) * Real.sqrt (γ * (4 - γ))
  have hprod_nn : 0 ≤ γ * (4 - γ) := mul_nonneg hγ.1.le (sub_pos.mpr hγ.2).le
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have hb2 : b ^ 2 = (γ / 2 - 1) ^ 2 * (γ * (4 - γ)) := by
      dsimp only [b]; rw [mul_pow, Real.sq_sqrt hprod_nn]
    rw [hb2]; dsimp only [a]; ring
  have hnorm1 : ‖lam₁‖ = 1 := by
    have hns : Complex.normSq lam₁ = 1 := by
      rw [Complex.normSq_apply]
      have hre : lam₁.re = a := by change ((a : ℂ) + (b : ℂ) * Complex.I).re = a; simp
      have him : lam₁.im = b := by change ((a : ℂ) + (b : ℂ) * Complex.I).im = b; simp
      rw [hre, him]
      nlinarith [hab]
    rw [Complex.norm_def, hns, Real.sqrt_one]
  have hnorm2 : ‖lam₂‖ = 1 := by
    have hns : Complex.normSq lam₂ = 1 := by
      rw [Complex.normSq_apply]
      have hre : lam₂.re = a := by change ((a : ℂ) - (b : ℂ) * Complex.I).re = a; simp
      have him : lam₂.im = -b := by change ((a : ℂ) - (b : ℂ) * Complex.I).im = -b; simp
      rw [hre, him]
      nlinarith [hab]
    rw [Complex.norm_def, hns, Real.sqrt_one]
  have habC : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hab
  have h2aC : ((γ ^ 2 - 4 * γ + 2 : ℝ) : ℂ) = 2 * (a : ℂ) := by
    have h2a : γ ^ 2 - 4 * γ + 2 = 2 * a := by dsimp only [a]; ring
    exact_mod_cast h2a
  have hchar1 : lam₁ ^ 2 - ((γ ^ 2 - 4 * γ + 2 : ℝ) : ℂ) * lam₁ + 1 = 0 := by
    change ((a : ℂ) + (b : ℂ) * Complex.I) ^ 2 -
        ((γ ^ 2 - 4 * γ + 2 : ℝ) : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I) + 1 = 0
    rw [h2aC]
    calc ((a : ℂ) + (b : ℂ) * Complex.I) ^ 2 -
          2 * (a : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I) + 1
        = 1 - ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) +
            (b : ℂ) ^ 2 * (Complex.I ^ 2 + 1) := by ring
      _ = 0 := by rw [habC, Complex.I_sq]; ring
  have hchar2 : lam₂ ^ 2 - ((γ ^ 2 - 4 * γ + 2 : ℝ) : ℂ) * lam₂ + 1 = 0 := by
    change ((a : ℂ) - (b : ℂ) * Complex.I) ^ 2 -
        ((γ ^ 2 - 4 * γ + 2 : ℝ) : ℂ) * ((a : ℂ) - (b : ℂ) * Complex.I) + 1 = 0
    rw [h2aC]
    calc ((a : ℂ) - (b : ℂ) * Complex.I) ^ 2 -
          2 * (a : ℂ) * ((a : ℂ) - (b : ℂ) * Complex.I) + 1
        = 1 - ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) +
            (b : ℂ) ^ 2 * (Complex.I ^ 2 + 1) := by ring
      _ = 0 := by rw [habC, Complex.I_sq]; ring
  have hpoly1 : Polynomial.aeval lam₁ (heYuanMatrix γ).charpoly = 0 := by
    rw [heYuanMatrix_charpoly]
    simpa [map_add, map_sub, map_mul, map_pow, map_one] using hchar1
  have hpoly2 : Polynomial.aeval lam₂ (heYuanMatrix γ).charpoly = 0 := by
    rw [heYuanMatrix_charpoly]
    simpa [map_add, map_sub, map_mul, map_pow, map_one] using hchar2
  exact ⟨⟨hpoly1, heYuan_eigenvector_of_root γ hchar1, hnorm1⟩,
    ⟨hpoly2, heYuan_eigenvector_of_root γ hchar2, hnorm2⟩⟩

/-- **Sharpness of $0 \prec P \prec \Phi_K$ (Section 6.1, He–Yuan example)**: when $P = \Phi_I$
with $\gamma = \tau\sigma \in (0, 4)$ and $M = P^{-1}$, the fixed-point operator $T_{\Phi_I}$ has
unique fixed point $0$, is an $M$-norm isometry along every orbit, and its fixed-point iteration
fails to converge from every nonzero initial point $\mathbf{z}_0 \ne 0$. -/
theorem heYuan_pdsaOp_nonconvergence {τ σ lP uP : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hγ4 : τ * σ < 4)
    (hP : MonotoneOperator.IsMetricOperator (phiK (ContinuousLinearMap.id ℝ ℝ) (τ * σ)) lP uP) :
    let P := phiK (ContinuousLinearMap.id ℝ ℝ) (τ * σ)
    let T := pdsaOp heYuanA heYuanB (ContinuousLinearMap.id ℝ ℝ) τ σ P
    let M := MonotoneOperator.metricInv hP
    Function.fixedPoints T = {0} ∧
    (∀ z : WithLp 2 (ℝ × ℝ), ∀ n : ℕ,
      MonotoneOperator.metricNorm M (T^[n] z) = MonotoneOperator.metricNorm M z) ∧
    (∀ z₀ : WithLp 2 (ℝ × ℝ), z₀ ≠ 0 →
      ¬ ∃ L : WithLp 2 (ℝ × ℝ), Tendsto (fun n ↦ T^[n] z₀) atTop (𝓝 L)) := by
  intro P T M
  set γ := τ * σ
  have hγ : 0 < γ := mul_pos hτ hσ
  have hdet : 4 * γ - γ ^ 2 ≠ 0 := by nlinarith
  obtain ⟨lM, uM, hM⟩ := exists_isMetricOperator_metricInv hP
  have hM_apply : ∀ w : WithLp 2 (ℝ × ℝ),
      M w = WithLp.toLp 2
        ((4 * γ - γ ^ 2)⁻¹ * (2 * γ * w.ofLp.1 - γ * w.ofLp.2),
         (4 * γ - γ ^ 2)⁻¹ * (-γ * w.ofLp.1 + 2 * w.ofLp.2)) := by
    intro w
    set u : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2
      ((4 * γ - γ ^ 2)⁻¹ * (2 * γ * w.ofLp.1 - γ * w.ofLp.2),
       (4 * γ - γ ^ 2)⁻¹ * (-γ * w.ofLp.1 + 2 * w.ofLp.2))
    have hPu : P u = w := by
      apply WithLp.ofLp_injective
      change (phiK (ContinuousLinearMap.id ℝ ℝ) γ u).ofLp = w.ofLp
      rw [phiK_apply, ContinuousLinearMap.adjoint_id]
      ext
      · change 2 * ((4 * γ - γ ^ 2)⁻¹ * (2 * γ * w.ofLp.1 - γ * w.ofLp.2)) +
            γ * ((4 * γ - γ ^ 2)⁻¹ * (-γ * w.ofLp.1 + 2 * w.ofLp.2)) = w.ofLp.1
        field_simp [hdet]; ring
      · change γ * ((4 * γ - γ ^ 2)⁻¹ * (2 * γ * w.ofLp.1 - γ * w.ofLp.2)) +
            (2 * γ) * ((4 * γ - γ ^ 2)⁻¹ * (-γ * w.ofLp.1 + 2 * w.ofLp.2)) = w.ofLp.2
        field_simp [hdet]; ring
    calc M w = M (P u) := by rw [hPu]
      _ = u := MonotoneOperator.metricInv_apply_metric hP u
  have hM_quad : ∀ w : WithLp 2 (ℝ × ℝ),
      quadForm M w = (4 * γ - γ ^ 2)⁻¹ *
        (2 * γ * w.ofLp.1 ^ 2 - 2 * γ * w.ofLp.1 * w.ofLp.2 + 2 * w.ofLp.2 ^ 2) := by
    intro w
    rw [quadForm_apply, hM_apply w, WithLp.prod_inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hT_norm : ∀ z : WithLp 2 (ℝ × ℝ),
      MonotoneOperator.metricNorm M (T z) = MonotoneOperator.metricNorm M z := by
    intro z
    have hsq : MonotoneOperator.metricNorm M (T z) ^ 2 = MonotoneOperator.metricNorm M z ^ 2 := by
      rw [← quadForm_eq_metricNorm_sq hM, ← quadForm_eq_metricNorm_sq hM, hM_quad, hM_quad]
      have hTz := heYuan_pdsaOp_eq hτ hσ z
      change (4 * γ - γ ^ 2)⁻¹ * (2 * γ * (T z).ofLp.1 ^ 2 -
          2 * γ * (T z).ofLp.1 * (T z).ofLp.2 + 2 * (T z).ofLp.2 ^ 2) = _
      rw [show (T z).ofLp.1 = (γ ^ 2 - 3 * γ + 1) * z.ofLp.1 + (2 - γ) * z.ofLp.2 from
          congrArg (fun q : WithLp 2 (ℝ × ℝ) ↦ q.ofLp.1) hTz,
        show (T z).ofLp.2 = (γ ^ 2 - 2 * γ) * z.ofLp.1 + (1 - γ) * z.ofLp.2 from
          congrArg (fun q : WithLp 2 (ℝ × ℝ) ↦ q.ofLp.2) hTz]
      congr 1
      ring
    nlinarith [MonotoneOperator.metricNorm_nonneg M (T z), MonotoneOperator.metricNorm_nonneg M z]
  have hT_iter_norm : ∀ z : WithLp 2 (ℝ × ℝ), ∀ n : ℕ,
      MonotoneOperator.metricNorm M (T^[n] z) = MonotoneOperator.metricNorm M z := by
    intro z n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', hT_norm, ih]
  have hFix_eq : Function.fixedPoints T = {0} := by
    ext z
    simp only [Function.mem_fixedPoints, mem_singleton_iff]
    constructor
    · intro hz
      have hTz := heYuan_pdsaOp_eq hτ hσ z
      have h1 : (γ ^ 2 - 3 * γ + 1) * z.ofLp.1 + (2 - γ) * z.ofLp.2 = z.ofLp.1 :=
        congrArg (fun q : WithLp 2 (ℝ × ℝ) ↦ q.ofLp.1) (hTz.symm.trans hz)
      have h2 : (γ ^ 2 - 2 * γ) * z.ofLp.1 + (1 - γ) * z.ofLp.2 = z.ofLp.2 :=
        congrArg (fun q : WithLp 2 (ℝ × ℝ) ↦ q.ofLp.2) (hTz.symm.trans hz)
      have hu : z.ofLp.2 = (γ - 2) * z.ofLp.1 := by
        have : γ * (z.ofLp.2 - (γ - 2) * z.ofLp.1) = 0 := by linarith
        rcases mul_eq_zero.mp this with hγ0 | h0
        · exact absurd hγ0 hγ.ne'
        · linarith
      have hv : z.ofLp.1 = 0 := by
        have : (γ - 4) * z.ofLp.1 = 0 := by rw [hu] at h1; linarith
        rcases mul_eq_zero.mp this with h4 | h0
        · linarith
        · exact h0
      apply WithLp.ofLp_injective
      ext
      · exact hv
      · rw [hu, hv, mul_zero]; rfl
    · intro hz
      rw [hz]
      have hT0 := heYuan_pdsaOp_eq hτ hσ 0
      apply WithLp.ofLp_injective
      rw [show T 0 = _ from hT0]
      ext <;> simp
  have hT_cont : Continuous T := by
    have hfun : T = fun z : WithLp 2 (ℝ × ℝ) ↦
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
          ((γ ^ 2 - 3 * γ + 1) * z.ofLp.1 + (2 - γ) * z.ofLp.2,
           (γ ^ 2 - 2 * γ) * z.ofLp.1 + (1 - γ) * z.ofLp.2) := by
      ext z : 1
      exact heYuan_pdsaOp_eq hτ hσ z
    rw [hfun]
    have hfst : Continuous (fun z : WithLp 2 (ℝ × ℝ) ↦ z.ofLp.1) :=
      continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous
    have hsnd : Continuous (fun z : WithLp 2 (ℝ × ℝ) ↦ z.ofLp.2) :=
      continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous
    refine (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous.comp ?_
    exact Continuous.prodMk ((continuous_const.mul hfst).add (continuous_const.mul hsnd))
      ((continuous_const.mul hfst).add (continuous_const.mul hsnd))
  refine ⟨hFix_eq, hT_iter_norm, fun z₀ hz₀ ⟨L, hL⟩ ↦ ?_⟩
  have hTL : T L = L := by
    have h1 : Tendsto (fun n ↦ T (T^[n] z₀)) atTop (𝓝 (T L)) :=
      (hT_cont.tendsto L).comp hL
    have h2 : Tendsto (fun n ↦ T^[n + 1] z₀) atTop (𝓝 L) :=
      (tendsto_add_atTop_iff_nat 1).mpr hL
    have h1' : Tendsto (fun n ↦ T^[n + 1] z₀) atTop (𝓝 (T L)) :=
      h1.congr fun n ↦ (Function.iterate_succ_apply' T n z₀).symm
    exact tendsto_nhds_unique h1' h2
  have hL0 : L = 0 := by
    have hmem : L ∈ Function.fixedPoints T := hTL
    rw [hFix_eq, mem_singleton_iff] at hmem
    exact hmem
  have hnorm_lim : Tendsto (fun n ↦ MonotoneOperator.metricNorm M (T^[n] z₀)) atTop
      (𝓝 (MonotoneOperator.metricNorm M 0)) :=
    (MonotoneOperator.continuous_metricNorm M).continuousAt.tendsto.comp (hL0 ▸ hL)
  rw [MonotoneOperator.metricNorm_zero] at hnorm_lim
  have hconst : Tendsto (fun n ↦ MonotoneOperator.metricNorm M (T^[n] z₀)) atTop
      (𝓝 (MonotoneOperator.metricNorm M z₀)) :=
    tendsto_const_nhds.congr fun n ↦ (hT_iter_norm z₀ n).symm
  have hnorm0 : MonotoneOperator.metricNorm M z₀ = 0 := tendsto_nhds_unique hconst hnorm_lim
  exact hz₀ ((MonotoneOperator.metricNorm_eq_zero_iff hM).mp hnorm0)

/-- Section 6.1 (`.tex:1195–1197`): for $P = \Phi_I$ with $\gamma = \tau\sigma \in (0, 4)$,
although $\{T_{\Phi_I}^n(\mathbf{z}_0)\}$ fails to converge whenever $\mathbf{z}_0 \ne 0$, its
Cesàro mean converges (weakly, and hence strongly on $\mathbb{R}^2$) to the unique fixed point
$0 = (0, 0)$. -/
theorem heYuan_baillon_ergodic {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hγ4 : τ * σ < 4)
    (z₀ : WithLp 2 (ℝ × ℝ)) :
    let P := phiK (ContinuousLinearMap.id ℝ ℝ) (τ * σ)
    let T := pdsaOp heYuanA heYuanB (ContinuousLinearMap.id ℝ ℝ) τ σ P
    Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹) • ∑ k ∈ Finset.range N, T^[k] z₀) atTop (𝓝 0) := by
  intro P T
  obtain ⟨lP, uP, hP⟩ := heYuan_isMetricOperator_phiK ⟨mul_pos hτ hσ, hγ4⟩
  have hFix_eq := (heYuan_pdsaOp_nonconvergence hτ hσ hγ4 hP).1
  have hFix : (Function.fixedPoints T).Nonempty := ⟨0, by rw [hFix_eq]; exact mem_singleton 0⟩
  obtain ⟨zStar, hzStar_mem, hzStar_weak⟩ := theorem_pdsaOp_baillon_ergodic
    isMaximalMonotone_heYuanA isMaximalMonotone_heYuanB
    (ContinuousLinearMap.id ℝ ℝ) hτ hσ hP hFix z₀
  have hzStar0 : zStar = 0 := by rwa [hFix_eq, mem_singleton_iff] at hzStar_mem
  rw [hzStar0] at hzStar_weak
  set C : ℕ → WithLp 2 (ℝ × ℝ) :=
    fun N ↦ ((N : ℝ)⁻¹) • ∑ k ∈ Finset.range N, T^[k] z₀
  let f₁ : StrongDual ℝ (WithLp 2 (ℝ × ℝ)) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap
  let f₂ : StrongDual ℝ (WithLp 2 (ℝ × ℝ)) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap
  have hf1 : Tendsto (fun N ↦ (C N).ofLp.1) atTop (𝓝 0) := by
    have h := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hzStar_weak) f₁
    rw [map_zero] at h
    exact h.congr fun N ↦ by
      simp only [f₁, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        WithLp.prodContinuousLinearEquiv_apply, ContinuousLinearMap.coe_fst']
      rfl
  have hf2 : Tendsto (fun N ↦ (C N).ofLp.2) atTop (𝓝 0) := by
    have h := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hzStar_weak) f₂
    rw [map_zero] at h
    exact h.congr fun N ↦ by
      simp only [f₂, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        WithLp.prodContinuousLinearEquiv_apply, ContinuousLinearMap.coe_snd']
      rfl
  have hnorm : Tendsto (fun N ↦ ‖C N‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun N ↦ ‖C N‖ ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N ↦ ‖(C N).ofLp.1‖ ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hf1).pow 2
      have h2 : Tendsto (fun N ↦ ‖(C N).ofLp.2‖ ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hf2).pow 2
      simpa only [add_zero] using (h1.add h2).congr fun N ↦
        (WithLp.prod_norm_sq_eq_of_L2 (C N)).symm
    have hrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    rw [Real.sqrt_zero] at hrt
    exact hrt.congr fun N ↦ Real.sqrt_sq (norm_nonneg _)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

end HeYuanExample

/-! ### Joint Non-Vacuity Witness on Infinite-Dimensional Hilbert Spaces -/

section NonVacuity

private lemma subdifferential_half_norm_sq_sub_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c x u : E) :
    u ∈ TauCeti.subdifferential (innerₗ E)
        (fun z ↦ ((‖z‖ ^ 2 / 2 - ⟪c, z⟫_ℝ : ℝ) : EReal)) x ↔
      u = x - c := by
  rw [TauCeti.mem_subdifferential_iff]
  simp only [ne_eq, EReal.coe_ne_bot, not_false_eq_true, EReal.coe_ne_top, true_and]
  constructor
  · intro h
    have htest := h (c + u)
    change (((‖x‖ ^ 2 / 2 - ⟪c, x⟫_ℝ : ℝ) : EReal) +
        ((⟪c + u - x, u⟫_ℝ : ℝ) : EReal)) ≤
      ((‖c + u‖ ^ 2 / 2 - ⟪c, c + u⟫_ℝ : ℝ) : EReal) at htest
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at htest
    have hnorm : ‖x - c - u‖ ^ 2 ≤ 0 := by
      set d : E := x - c - u
      have hid : ‖c + u‖ ^ 2 / 2 - ⟪c, c + u⟫_ℝ -
          (‖x‖ ^ 2 / 2 - ⟪c, x⟫_ℝ + ⟪c + u - x, u⟫_ℝ) = -‖d‖ ^ 2 / 2 := by
        have h1 : c + u = x - d := by dsimp only [d]; abel
        have h2 : c + u - x = -d := by dsimp only [d]; abel
        have hnorm_sq : ‖x - d‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, d⟫_ℝ + ‖d‖ ^ 2 := norm_sub_sq_real x d
        have hcx : ⟪c, x - d⟫_ℝ = ⟪c, x⟫_ℝ - ⟪c, d⟫_ℝ := inner_sub_right c x d
        have hneg_in : ⟪-d, u⟫_ℝ = -⟪d, u⟫_ℝ := inner_neg_left d u
        rw [h2, h1, hnorm_sq, hcx, hneg_in]
        have h4 : ‖d‖ ^ 2 = ⟪x, d⟫_ℝ - ⟪c, d⟫_ℝ - ⟪d, u⟫_ℝ := by
          rw [← real_inner_self_eq_norm_sq]
          calc ⟪d, d⟫_ℝ = ⟪x - c - u, d⟫_ℝ := rfl
            _ = ⟪x, d⟫_ℝ - ⟪c, d⟫_ℝ - ⟪u, d⟫_ℝ := by rw [inner_sub_left, inner_sub_left]
            _ = ⟪x, d⟫_ℝ - ⟪c, d⟫_ℝ - ⟪d, u⟫_ℝ := by rw [real_inner_comm u d]
        linarith
      linarith
    have hzero : x - c - u = 0 :=
      norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (x - c - u)]) (norm_nonneg _))
    exact (sub_eq_zero.mp hzero).symm
  · rintro rfl y
    change (((‖x‖ ^ 2 / 2 - ⟪c, x⟫_ℝ : ℝ) : EReal) +
        ((⟪y - x, x - c⟫_ℝ : ℝ) : EReal)) ≤
      ((‖y‖ ^ 2 / 2 - ⟪c, y⟫_ℝ : ℝ) : EReal)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    set d : E := y - x
    have hy : y = x + d := by dsimp only [d]; abel
    have hsc : ⟪d, x - c⟫_ℝ = ⟪x, d⟫_ℝ - ⟪c, d⟫_ℝ := by
      rw [inner_sub_right, real_inner_comm d x, real_inner_comm d c]
    have hid : ‖y‖ ^ 2 / 2 - ⟪c, y⟫_ℝ -
        (‖x‖ ^ 2 / 2 - ⟪c, x⟫_ℝ + ⟪d, x - c⟫_ℝ) = ‖d‖ ^ 2 / 2 := by
      rw [hy, norm_add_sq_real, inner_add_right, hsc]
      ring
    linarith [sq_nonneg ‖d‖]

private lemma convex_epigraph_half_norm_sq_sub_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : E) :
    Convex ℝ {p : E × ℝ | ((‖p.1‖ ^ 2 / 2 - ⟪c, p.1⟫_ℝ : ℝ) : EReal) ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  change ((‖a • p₁.1 + b • p₂.1‖ ^ 2 / 2 - ⟪c, a • p₁.1 + b • p₂.1⟫_ℝ : ℝ) : EReal) ≤
    ((a * p₁.2 + b * p₂.2 : ℝ) : EReal)
  rw [EReal.coe_le_coe_iff]
  change ((‖p₁.1‖ ^ 2 / 2 - ⟪c, p₁.1⟫_ℝ : ℝ) : EReal) ≤ (p₁.2 : EReal) at hp₁
  change ((‖p₂.1‖ ^ 2 / 2 - ⟪c, p₂.1⟫_ℝ : ℝ) : EReal) ≤ (p₂.2 : EReal) at hp₂
  rw [EReal.coe_le_coe_iff] at hp₁ hp₂
  have hnorm : ‖a • p₁.1 + b • p₂.1‖ ^ 2 ≤ a * ‖p₁.1‖ ^ 2 + b * ‖p₂.1‖ ^ 2 := by
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
    have hcombo : (1 - b) * ‖p₁.1‖ ^ 2 + b * ‖p₂.1‖ ^ 2 -
        (((1 - b) * ‖p₁.1‖) ^ 2 + 2 * ((1 - b) * (b * ⟪p₁.1, p₂.1⟫_ℝ)) + (b * ‖p₂.1‖) ^ 2) =
        b * (1 - b) * (‖p₁.1‖ ^ 2 - 2 * ⟪p₁.1, p₂.1⟫_ℝ + ‖p₂.1‖ ^ 2) := by ring
    have hsq : 0 ≤ b * (1 - b) * (‖p₁.1‖ ^ 2 - 2 * ⟪p₁.1, p₂.1⟫_ℝ + ‖p₂.1‖ ^ 2) := by
      rw [← norm_sub_sq_real]
      exact mul_nonneg (mul_nonneg hb (by linarith)) (sq_nonneg _)
    linarith
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  nlinarith

/-- Joint non-vacuity witness: on the infinite-dimensional Hilbert spaces
$\mathcal{H} = \ell^2(\mathbb{N})$ and $\mathcal{G} = \ell^2(\mathbb{N}) \times_2
\ell^2(\mathbb{N})$ with $K(x) = (\frac{1}{2}x, 0)$, $g(x) = \frac{1}{2}\|x\|^2 - \langle e_0,
x\rangle$, $f(w) = \frac{1}{2}\|w\|^2$, $A = \partial g$, $B = \partial f$, and $\phi(t) = t^2$,
all hypotheses of Theorems 4.1, 4.2, 4.3, Corollary 4.1, Theorem 5.1 (limiting case), Section 5.2
(Algorithm 5.1), and Section 5.3 (adaptive heuristic) are jointly satisfied at a nonzero primal-dual
solution $(x^\star, w^\star, y^\star) = (\frac{4}{5}e_0, K x^\star, K x^\star)$. -/
theorem nonvacuity_pdsa_hypotheses :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let G := WithLp 2 (H × H)
    let e₀ : H := lp.single 2 0 (1 : ℝ)
    let K : H →L[ℝ] G :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap.comp
        (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ H).prod 0)
    let g : H → EReal := fun x ↦ ((‖x‖ ^ 2 / 2 - ⟪e₀, x⟫_ℝ : ℝ) : EReal)
    let f : G → EReal := fun w ↦ ((‖w‖ ^ 2 / 2 : ℝ) : EReal)
    let A : H → Set H := TauCeti.subdifferential (innerₗ H) g
    let B : G → Set G := TauCeti.subdifferential (innerₗ G) f
    let φ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ 2)
    let xStar : H := (4 / 5 : ℝ) • e₀
    let wStar : G := K xStar
    let yStar : G := K xStar
    xStar ≠ 0 ∧ wStar ≠ 0 ∧ yStar ≠ 0 ∧
    (∀ m n : ℕ, m ≠ n →
      ⟪lp.single (E := fun _ : ℕ ↦ ℝ) 2 m (1 : ℝ),
          lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)⟫_ℝ = 0 ∧
        ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 m (1 : ℝ)‖ = 1) ∧
    MonotoneOperator.IsMaximalMonotone A ∧
    MonotoneOperator.IsMaximalMonotone B ∧
    VariationalAnalysis.IsProperPotential g ∧
    Convex ℝ {p : H × ℝ | g p.1 ≤ p.2} ∧
    LowerSemicontinuous g ∧
    VariationalAnalysis.IsProperPotential f ∧
    Convex ℝ {q : G × ℝ | f q.1 ≤ q.2} ∧
    LowerSemicontinuous f ∧
    (∃ x₀ : H, g x₀ ≠ ⊤ ∧ f (K x₀) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 (K x₀), f w ≤ (M : EReal)) ∧
    IsMinOn (fun x ↦ g x + f (K x)) Set.univ xStar ∧
    VariationalAnalysis.IsIncreasingModulus φ ∧
    VariationalAnalysis.IsMonotoneWithModulus φ A ∧
    (xStar, yStar) ∈ primalDualSolutions A B K ∧
    (xStar, wStar, yStar) ∈ saddleSet K g f ∧
    ((1 : ℝ), (1 : ℝ), (1 : ℝ) * (1 : ℝ)) ∈ paramSet K ∧
    ((1 : ℝ), (1 : ℝ), (1 : ℝ) * (1 : ℝ)) ∈ paramSetHat K ∧
    (Function.fixedPoints (pdsaOp A B K 1 1 (diagP 1 1 (1 * 1)))).Nonempty ∧
    (Function.fixedPoints (pdsaOp A B K 1 1 (nondiagP K 1 1 (1 * 1)))).Nonempty ∧
    (∀ w : WithLp 2 (H × G),
      0 ≤ quadForm (phiK K ((1 : ℝ) * (1 : ℝ)) - (2 : ℝ) • diagP (1 / 2) (1 / 2) (1 * 1)) w) ∧
    (∀ w : WithLp 2 (H × G),
      0 ≤ quadForm (phiK K (1 : ℝ) - ContinuousLinearMap.id ℝ (WithLp 2 (H × G))) w) ∧
    ((1 : ℝ) ∈ Ioo (0 : ℝ) 2 ∧ ((2 : ℝ) * (2 : ℝ)) * ‖K‖ ^ 2 = (2 - 1) * (2 - 1) ∧
      (Function.fixedPoints (pdsaOp A B K 2 2 (diagP 1 1 (2 * 2)))).Nonempty) ∧
    ((1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ (1 : ℝ) * ‖K‖ ^ 2 < 2 * (2 - 1)) := by
  intro H G e₀ K g f A B φ xStar wStar yStar
  have he₀_norm : ‖e₀‖ = 1 :=
    (lp.norm_single (E := fun _ : ℕ ↦ ℝ) (by norm_num : (0 : ℝ≥0∞) < 2) 0 (1 : ℝ)).trans norm_one
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have := congrArg norm h
    simp [he₀_norm] at this
  have hxStar_ne : xStar ≠ 0 := smul_ne_zero (by norm_num) he₀_ne
  have hK_apply : ∀ x : H, K x = WithLp.toLp 2 ((1 / 2 : ℝ) • x, (0 : H)) := fun _ ↦ rfl
  have hK_norm_apply : ∀ x : H, ‖K x‖ = (1 / 2 : ℝ) * ‖x‖ := by
    intro x
    have hsq : ‖K x‖ ^ 2 = ((1 / 2 : ℝ) * ‖x‖) ^ 2 := by
      rw [hK_apply, WithLp.prod_norm_sq_eq_of_L2]
      change ‖(1 / 2 : ℝ) • x‖ ^ 2 + ‖(0 : H)‖ ^ 2 = _
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_zero, zero_pow two_ne_zero, add_zero,
        mul_pow]
    nlinarith [norm_nonneg (K x), norm_nonneg x]
  have hK_norm : ‖K‖ = 1 / 2 := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound K (by norm_num) fun x ↦ by
        rw [hK_norm_apply]) ?_
    have hle := K.le_opNorm e₀
    rw [hK_norm_apply, he₀_norm, mul_one, mul_one] at hle
    exact hle
  have hK_adj : ∀ y : G, K.adjoint y = (1 / 2 : ℝ) • y.ofLp.1 := by
    intro y
    refine ext_inner_right ℝ fun x ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, hK_apply, WithLp.prod_inner_apply]
    change ⟪y.ofLp.1, (1 / 2 : ℝ) • x⟫_ℝ + ⟪y.ofLp.2, (0 : H)⟫_ℝ = ⟪(1 / 2 : ℝ) • y.ofLp.1, x⟫_ℝ
    rw [inner_zero_right, add_zero, real_inner_smul_right, real_inner_smul_left]
  have hwStar_ne : wStar ≠ 0 := by
    intro h
    have h1 := congrArg norm h
    rw [show wStar = K xStar from rfl, hK_norm_apply, norm_zero] at h1
    have hx0 : ‖xStar‖ = 0 := by linarith
    exact hxStar_ne (norm_eq_zero.mp hx0)
  have hyStar_ne : yStar ≠ 0 := hwStar_ne
  have hortho : ∀ m n : ℕ, m ≠ n →
      ⟪lp.single (E := fun _ : ℕ ↦ ℝ) 2 m (1 : ℝ),
          lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)⟫_ℝ = 0 ∧
        ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 m (1 : ℝ)‖ = 1 := by
    intro m n hmn
    refine ⟨?_, ?_⟩
    · rw [lp.inner_single_left]
      have hzero : (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)) m = 0 :=
        lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) hmn
      rw [hzero, inner_zero_right]
    · simp
  have hg_prop : VariationalAnalysis.IsProperPotential g :=
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hf_prop : VariationalAnalysis.IsProperPotential f :=
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2} :=
    convex_epigraph_half_norm_sq_sub_inner e₀
  have hf_conv : Convex ℝ {q : G × ℝ | f q.1 ≤ q.2} := by
    simpa [f, sub_zero] using convex_epigraph_half_norm_sq_sub_inner (0 : G)
  have hg_lsc : LowerSemicontinuous g :=
    (EReal.continuous_coe_iff.mpr
      (((continuous_norm.pow 2).div_const 2).sub
        (continuous_const.inner continuous_id))).lowerSemicontinuous
  have hf_lsc : LowerSemicontinuous f :=
    (EReal.continuous_coe_iff.mpr ((continuous_norm.pow 2).div_const 2)).lowerSemicontinuous
  have hMaxA : MonotoneOperator.IsMaximalMonotone A :=
    MonotoneOperator.isMaximalMonotone_subdifferential hg_prop hg_conv hg_lsc
  have hMaxB : MonotoneOperator.IsMaximalMonotone B :=
    MonotoneOperator.isMaximalMonotone_subdifferential hf_prop hf_conv hf_lsc
  have hqual : ∃ x₀ : H, g x₀ ≠ ⊤ ∧ f (K x₀) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 (K x₀), f w ≤ (M : EReal) := by
    refine ⟨0, EReal.coe_ne_top _, EReal.coe_ne_top _, 1, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (K 0) zero_lt_one] with w hw
    rw [Metric.mem_ball, map_zero, dist_zero_right] at hw
    change ((‖w‖ ^ 2 / 2 : ℝ) : EReal) ≤ ((1 : ℝ) : EReal)
    rw [EReal.coe_le_coe_iff]
    nlinarith [norm_nonneg w]
  have hmin : IsMinOn (fun x ↦ g x + f (K x)) Set.univ xStar := by
    intro x _
    change ((‖xStar‖ ^ 2 / 2 - ⟪e₀, xStar⟫_ℝ : ℝ) : EReal) +
        ((‖K xStar‖ ^ 2 / 2 : ℝ) : EReal) ≤
      ((‖x‖ ^ 2 / 2 - ⟪e₀, x⟫_ℝ : ℝ) : EReal) + ((‖K x‖ ^ 2 / 2 : ℝ) : EReal)
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hKsq : ∀ z : H, ‖K z‖ ^ 2 = ‖z‖ ^ 2 / 4 := fun z ↦ by
      rw [hK_norm_apply]; ring
    have he₀_sq : ⟪e₀, e₀⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
    have hxStar_sq : ‖xStar‖ ^ 2 = 16 / 25 := by
      dsimp only [xStar]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one]
      norm_num
    have hxStar_in : ⟪e₀, xStar⟫_ℝ = 4 / 5 := by
      dsimp only [xStar]
      rw [real_inner_smul_right, he₀_sq]
      norm_num
    have hdiff_sq : 0 ≤ (5 / 8 : ℝ) * ‖x - xStar‖ ^ 2 := by positivity
    have hnorm_diff : ‖x - xStar‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, xStar⟫_ℝ + ‖xStar‖ ^ 2 :=
      norm_sub_sq_real x xStar
    have hcross : ⟪x, xStar⟫_ℝ = (4 / 5 : ℝ) * ⟪e₀, x⟫_ℝ := by
      dsimp only [xStar]
      rw [real_inner_smul_right, real_inner_comm x e₀]
    rw [hKsq xStar, hKsq x, hxStar_sq, hxStar_in]
    rw [hnorm_diff, hxStar_sq, hcross] at hdiff_sq
    linarith
  have hInc : VariationalAnalysis.IsIncreasingModulus φ :=
    VariationalAnalysis.isIncreasingModulus_sq
  have hMod : VariationalAnalysis.IsMonotoneWithModulus φ A := by
    rw [VariationalAnalysis.isMonotoneWithModulus_iff]
    intro x y u v hu hv
    rw [subdifferential_half_norm_sq_sub_inner e₀ x u] at hu
    rw [subdifferential_half_norm_sq_sub_inner e₀ y v] at hv
    rw [hu, hv, show (x - e₀) - (y - e₀) = x - y by abel, real_inner_self_eq_norm_sq,
      EReal.coe_ennreal_ofReal, max_eq_left (sq_nonneg _)]
  have hPD : (xStar, yStar) ∈ primalDualSolutions A B K := by
    rw [mem_primalDualSolutions_iff]
    refine ⟨?_, ?_⟩
    · rw [subdifferential_half_norm_sq_sub_inner e₀ xStar (-K.adjoint yStar)]
      dsimp only [yStar, xStar]
      rw [hK_adj, hK_apply]
      module
    · have hsub : B = TauCeti.subdifferential (innerₗ G)
          (fun w ↦ ((‖w‖ ^ 2 / 2 - ⟪(0 : G), w⟫_ℝ : ℝ) : EReal)) := by
        simp [B, f]
      dsimp only
      rw [hsub, subdifferential_half_norm_sq_sub_inner (0 : G) (K xStar) yStar]
      exact (sub_zero (K xStar)).symm
  have hSaddle : (xStar, wStar, yStar) ∈ saddleSet K g f := by
    rw [mem_saddleSet_iff]
    obtain ⟨hxA, hyB⟩ := mem_primalDualSolutions_iff.mp hPD
    exact ⟨hxA, hyB, rfl⟩
  have hparam : ((1 : ℝ), (1 : ℝ), (1 : ℝ) * (1 : ℝ)) ∈ paramSet K := by
    rw [mem_paramSet_iff, hK_norm]; norm_num
  have hparamHat : ((1 : ℝ), (1 : ℝ), (1 : ℝ) * (1 : ℝ)) ∈ paramSetHat K := by
    rw [mem_paramSetHat_iff, hK_norm]; norm_num
  have hFixDiag :
      (Function.fixedPoints (pdsaOp A B K 1 1 (diagP 1 1 (1 * 1)))).Nonempty :=
    ⟨_, (mem_fixedPoints_pdsaOp_of_mem_primalDualSolutions hMaxA hMaxB K
      zero_lt_one zero_lt_one (diagP 1 1 (1 * 1)) hPD).1⟩
  have hFixNondiag :
      (Function.fixedPoints (pdsaOp A B K 1 1 (nondiagP K 1 1 (1 * 1)))).Nonempty :=
    ⟨_, (mem_fixedPoints_pdsaOp_of_mem_primalDualSolutions hMaxA hMaxB K
      zero_lt_one zero_lt_one (nondiagP K 1 1 (1 * 1)) hPD).1⟩
  have hFixLim :
      (Function.fixedPoints (pdsaOp A B K 2 2 (diagP 1 1 (2 * 2)))).Nonempty :=
    ⟨_, (mem_fixedPoints_pdsaOp_of_mem_primalDualSolutions hMaxA hMaxB K
      two_pos two_pos (diagP 1 1 (2 * 2)) hPD).1⟩
  have hHalf : ∀ w : WithLp 2 (H × G),
      0 ≤ quadForm (phiK K ((1 : ℝ) * (1 : ℝ)) - (2 : ℝ) • diagP (1 / 2) (1 / 2) (1 * 1)) w := by
    intro w
    have heq : (2 : ℝ) • diagP (H := H) (G := G) (1 / 2) (1 / 2) 1 = diagP 1 1 1 := by
      ext z : 1
      apply WithLp.ofLp_injective
      simp only [smul_apply, diagP_apply, WithLp.ofLp_smul]
      ext <;> simp [smul_smul]
    rw [one_mul, heq]
    exact quadForm_phiK_sub_diagP_nonneg (by norm_num) (by norm_num) zero_lt_one
      (by rw [hK_norm]; norm_num) w
  have hIdPhi : ∀ w : WithLp 2 (H × G),
      0 ≤ quadForm (phiK K (1 : ℝ) - ContinuousLinearMap.id ℝ (WithLp 2 (H × G))) w := by
    have : Nontrivial G := ⟨⟨wStar, 0, hwStar_ne⟩⟩
    exact (id_le_phiK_iff K zero_lt_one).mpr (by rw [hK_norm]; norm_num)
  refine ⟨hxStar_ne, hwStar_ne, hyStar_ne, hortho, hMaxA, hMaxB, hg_prop, hg_conv, hg_lsc,
    hf_prop, hf_conv, hf_lsc, hqual, hmin, hInc, hMod, hPD, hSaddle, hparam, hparamHat,
    hFixDiag, hFixNondiag, hHalf, hIdPhi, ⟨by norm_num, by rw [hK_norm]; norm_num, hFixLim⟩,
    by norm_num, by rw [hK_norm]; norm_num⟩

end NonVacuity

end Papers.arxiv_2510_00437
