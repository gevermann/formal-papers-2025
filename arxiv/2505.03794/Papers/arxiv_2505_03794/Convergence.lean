module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: İrfan Işik, Ibrahim Karahan, Okan Erkaymaz,
   "A Double Inertial Forward-Backward Splitting Algorithm With Applications to Regression and
   Classification Problems", arXiv:2505.03794 (v1), https://arxiv.org/abs/2505.03794. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03794.Boundedness
public import TauCeti.Topology.Algebra.Module.WeakSpace

import PaperLib.Optimization.MonotoneOperator.Perturbation
import PaperLib.Optimization.MonotoneOperator.QuasiNonexpansive
import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Weak Convergence of Algorithm 1* (Theorem 3.1), Witnesses, and Counterexamples

Formalizes Theorem 3.1 of `arXiv:2505.03794v1` proving weak convergence of the
double-inertial forward-backward splitting sequence $\{p_k\}$ to a solution of
$0 \in (A + B)(z)$ in a real Hilbert space, together with finite-dimensional strong convergence,
intended-domain non-vacuity witnesses, and compiling counterexamples for the errata documented in
`README.md#formalization-notes`.

## Main declarations

- Core Lyapunov limit & weak cluster analysis: `lyapunovCore`, `lyapunovCore_succ_succ`,
  `exists_tendsto_lyapunovCore`, `mem_zeroSet_of_subseq_tendsto_toWeakSpace`,
  `two_inner_combo_sub_eq`, `eq_of_two_subseq_tendsto_toWeakSpace`.
- Main convergence theorems:
  `existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_alg1StarSeq`,
  `tendsto_toWeakSpace_alg1StarSeq`,
  `existsUnique_mem_zeroSet_and_tendsto_alg1StarSeq`.
- Intended-domain non-vacuity witnesses: `exists_nondegenerate_assumptionB`,
  `exists_nontrivial_alg1StarSeq_weak_convergence`.
- Errata counterexamples: `counterexample_assumptionB_first_two_only`,
  `counterexample_theorem3_1_without_assumptionB`.

## Source correspondence

- `manuscript_220325.tex` (`arXiv:2505.03794v1`), Section 3:
  Theorem 3.1 and equations `\label{3.17}`–`\label{3.19}`.

## Formalization Notes

- Theorem 3.1 (`manuscript_220325.tex`, line 711) omits Assumption B from its statement while
  invoking Lemma 3.1 and Assumption B in its proof; `counterexample_theorem3_1_without_assumptionB`
  exhibits divergence when Assumption B is dropped.
- `counterexample_assumptionB_first_two_only` exhibits non-convergence to $(A + B)^{-1}(0)$ when
  Assumption B(i) is enforced only for $1 \le k \le 2$ as printed in line 310.
  See `README.md#formalization-notes`.
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2505_03794

/-! ### Core Lyapunov Limit and Weak Cluster-Point Analysis -/

section LyapunovCoreDef

variable {H : Type*} [NormedAddCommGroup H]

/-- Three-term quadratic expression
$\|p_k - p^*\|^2 - \vartheta\|p_{k-1} - p^*\|^2 - \delta\|p_{k-2} - p^*\|^2$ appearing in
Theorem 3.1 of `arXiv:2505.03794v1`. -/
noncomputable def lyapunovCore (ϑ δ : ℝ) (p : ℕ → H) (pNegOne pStar : H) (k : ℕ) : ℝ :=
  let pPrev := match k with
    | 0 => pNegOne
    | m + 1 => p m
  let pPrev2 := match k with
    | 0 => pNegOne
    | 1 => pNegOne
    | m + 2 => p m
  ‖p k - pStar‖ ^ 2 - ϑ * ‖pPrev - pStar‖ ^ 2 - δ * ‖pPrev2 - pStar‖ ^ 2

/-- Evaluation of `lyapunovCore` at $k + 2$ ($k \ge 0$). -/
theorem lyapunovCore_succ_succ (ϑ δ : ℝ) (p : ℕ → H) (pNegOne pStar : H) (k : ℕ) :
    lyapunovCore ϑ δ p pNegOne pStar (k + 2) =
      ‖p (k + 2) - pStar‖ ^ 2 - ϑ * ‖p (k + 1) - pStar‖ ^ 2 - δ * ‖p k - pStar‖ ^ 2 :=
  rfl

end LyapunovCoreDef

section InnerIdentity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Algebraic inner-product identity combining equations (3.17), (3.18), and (3.19) of
`arXiv:2505.03794v1`:
$2\langle u - \vartheta u_{-1} - \delta u_{-2}, p^* - v^* \rangle =
(\|u - v^*\|^2 - \vartheta\|u_{-1} - v^*\|^2 - \delta\|u_{-2} - v^*\|^2) -
(\|u - p^*\|^2 - \vartheta\|u_{-1} - p^*\|^2 - \delta\|u_{-2} - p^*\|^2) +
(1 - \vartheta - \delta)(\|p^*\|^2 - \|v^*\|^2)$. -/
theorem two_inner_combo_sub_eq (ϑ δ : ℝ) (u uPrev uPrev2 pStar vStar : H) :
    2 * ⟪u - ϑ • uPrev - δ • uPrev2, pStar - vStar⟫_ℝ =
      (‖u - vStar‖ ^ 2 - ϑ * ‖uPrev - vStar‖ ^ 2 - δ * ‖uPrev2 - vStar‖ ^ 2) -
        (‖u - pStar‖ ^ 2 - ϑ * ‖uPrev - pStar‖ ^ 2 - δ * ‖uPrev2 - pStar‖ ^ 2) +
        (1 - ϑ - δ) * (‖pStar‖ ^ 2 - ‖vStar‖ ^ 2) := by
  have id1 : 2 * ⟪u, pStar - vStar⟫_ℝ =
      ‖u - vStar‖ ^ 2 - ‖u - pStar‖ ^ 2 - ‖vStar‖ ^ 2 + ‖pStar‖ ^ 2 := by
    have h1 := norm_sub_sq_real u vStar
    have h2 := norm_sub_sq_real u pStar
    rw [inner_sub_right]
    linarith
  have id2 : 2 * ⟪uPrev, pStar - vStar⟫_ℝ =
      ‖uPrev - vStar‖ ^ 2 - ‖uPrev - pStar‖ ^ 2 - ‖vStar‖ ^ 2 + ‖pStar‖ ^ 2 := by
    have h1 := norm_sub_sq_real uPrev vStar
    have h2 := norm_sub_sq_real uPrev pStar
    rw [inner_sub_right]
    linarith
  have id3 : 2 * ⟪uPrev2, pStar - vStar⟫_ℝ =
      ‖uPrev2 - vStar‖ ^ 2 - ‖uPrev2 - pStar‖ ^ 2 - ‖vStar‖ ^ 2 + ‖pStar‖ ^ 2 := by
    have h1 := norm_sub_sq_real uPrev2 vStar
    have h2 := norm_sub_sq_real uPrev2 pStar
    rw [inner_sub_right]
    linarith
  rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  linear_combination id1 - ϑ * id2 - δ * id3

end InnerIdentity

section WeakConvergenceHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Existence of the limit
$\lim_{k \to \infty} \bigl(\|p_k - p^*\|^2 - \vartheta\|p_{k-1} - p^*\|^2 -
\delta\|p_{k-2} - p^*\|^2\bigr)$ for every $p^* \in (A + B)^{-1}(0)$ under Assumptions A and B.
-/
theorem exists_tendsto_lyapunovCore {A : H → H} {B : H → Set H}
    {α lam ϑ δ εMin εMax : ℝ} {ε : ℕ → ℝ}
    (hA : AssumptionA A B α) (hB : AssumptionB α lam ϑ δ εMin εMax ε)
    (pNegOne p₀ p₁ : H) {pStar : H}
    (hpStar :
      pStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd (MonotoneOperator.ofFun A) B)) :
    ∃ l : ℝ, Tendsto (lyapunovCore ϑ δ (alg1StarSeq A B lam ϑ δ ε pNegOne p₀ p₁) pNegOne pStar)
      atTop (𝓝 l) := by
  set p := alg1StarSeq A B lam ϑ δ ε pNegOne p₀ p₁
  obtain ⟨L, -, hΓ⟩ := exists_tendsto_lyapunovGamma hA hB pNegOne p₀ p₁ hpStar
  have hdiff_sq : Tendsto (fun k ↦ ‖p (k + 2) - p (k + 1)‖ ^ 2) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr
      (summable_norm_alg1StarSeq_succ_sub_sq hA hB pNegOne p₀ p₁).tendsto_atTop_zero
  set c : ℝ := εMin * ((1 - kappaParam α lam) / kappaParam α lam) * (1 - |δ| - ϑ)
  have hsucc : Tendsto (fun k ↦ lyapunovCore ϑ δ p pNegOne pStar (k + 2)) atTop (𝓝 L) := by
    have hsub := ((tendsto_add_atTop_iff_nat 2).mpr hΓ).sub (hdiff_sq.const_mul c)
    rw [mul_zero, sub_zero] at hsub
    exact hsub.congr fun k ↦ by
      rw [lyapunovGamma_succ_succ, lyapunovCore_succ_succ]
      dsimp only [c]
      ring
  exact ⟨L, (tendsto_add_atTop_iff_nat 2).mp hsucc⟩

private lemma tendsto_toWeakSpace_of_sub_norm_tendsto_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : ℕ → E} {z : E}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E z)))
    (hdiff : Tendsto (fun n ↦ ‖v n - u n‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ toWeakSpace ℝ E (v n)) atTop (𝓝 (toWeakSpace ℝ E z)) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu ⊢
  intro f
  have hsub_zero : Tendsto (fun n ↦ f (v n) - f (u n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n ↦ ‖f‖ * ‖v n - u n‖) (fun n ↦ ?_)
      (by simpa using hdiff.const_mul ‖f‖)
    rw [← map_sub]
    exact f.le_opNorm (v n - u n)
  have hadd := hsub_zero.add (hu f)
  rw [zero_add] at hadd
  exact hadd.congr fun n ↦ sub_add_cancel (f (v n)) (f (u n))

/-- Every weak cluster point $v^*$ of the Algorithm 1* sequence $\{p_k\}$ belongs to
$(A + B)^{-1}(0)$. -/
theorem mem_zeroSet_of_subseq_tendsto_toWeakSpace {A : H → H} {B : H → Set H}
    {α lam ϑ δ εMin εMax : ℝ} {ε : ℕ → ℝ}
    (hA : AssumptionA A B α) (hB : AssumptionB α lam ϑ δ εMin εMax ε)
    (pNegOne p₀ p₁ : H) {φ : ℕ → ℕ} (hφ : StrictMono φ) {vStar : H}
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ H (alg1StarSeq A B lam ϑ δ ε pNegOne p₀ p₁ (φ n)))
      atTop (𝓝 (toWeakSpace ℝ H vStar))) :
    vStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd (MonotoneOperator.ofFun A) B) := by
  set p := alg1StarSeq A B lam ϑ δ ε pNegOne p₀ p₁
  set w := alg1StarW A B lam ϑ δ ε pNegOne p₀ p₁
  set T := fbOperator A B lam
  have hwp_zero : Tendsto (fun k ↦ ‖w k - p k‖) atTop (𝓝 0) :=
    tendsto_norm_alg1StarW_sub_p_zero hA hB pNegOne p₀ p₁
  have hw_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (w (φ n))) atTop (𝓝 (toWeakSpace ℝ H vStar)) :=
    tendsto_toWeakSpace_of_sub_norm_tendsto_zero hlim (hwp_zero.comp hφ.tendsto_atTop)
  have hwT_norm : Tendsto (fun n ↦ ‖w (φ n) - T (w (φ n))‖) atTop (𝓝 0) :=
    (tendsto_norm_alg1StarW_sub_fb_zero hA hB pNegOne p₀ p₁).comp hφ.tendsto_atTop
  have hwT_zero : Tendsto (fun n ↦ w (φ n) - T (w (φ n))) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hwT_norm
  have hT_avg : IsAveraged (kappaParam α lam) T :=
    isAveraged_fbOperator hA.cocoercive_A hA.maximalMonotone_B hA.alpha_pos hB.lam_pos
      hB.lam_lt_two_mul_alpha
  have hfix : vStar ∈ Function.fixedPoints T :=
    (IsAveraged.isWeaklyDemiclosedAtZero hT_avg) (fun n ↦ w (φ n)) vStar hw_weak hwT_zero
  rwa [fixedPoints_fbOperator_eq_zeroSet hA.maximalMonotone_B hB.lam_pos] at hfix

/-- Uniqueness of weak cluster points of $\{p_k\}$ under Assumptions A and B. -/
theorem eq_of_two_subseq_tendsto_toWeakSpace {A : H → H} {B : H → Set H}
    {α lam ϑ δ εMin εMax : ℝ} {ε : ℕ → ℝ}
    (hA : AssumptionA A B α) (hB : AssumptionB α lam ϑ δ εMin εMax ε)
    (pNegOne p₀ p₁ : H) {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hψ : StrictMono ψ)
    {vStar pStar : H}
    (hlim₁ : Tendsto (fun n ↦ toWeakSpace ℝ H (alg1StarSeq A B lam ϑ δ ε pNegOne p₀ p₁ (φ n)))
      atTop (𝓝 (toWeakSpace ℝ H vStar)))
    (hlim₂ : Tendsto (fun j ↦ toWeakSpace ℝ H (alg1StarSeq A B lam ϑ δ ε pNegOne p₀ p₁ (ψ j)))
      atTop (𝓝 (toWeakSpace ℝ H pStar))) :
    pStar = vStar := by
  set p := alg1StarSeq A B lam ϑ δ ε pNegOne p₀ p₁
  have hv_mem := mem_zeroSet_of_subseq_tendsto_toWeakSpace hA hB pNegOne p₀ p₁ hφ hlim₁
  have hp_mem := mem_zeroSet_of_subseq_tendsto_toWeakSpace hA hB pNegOne p₀ p₁ hψ hlim₂
  obtain ⟨lv, hlv⟩ := exists_tendsto_lyapunovCore hA hB pNegOne p₀ p₁ hv_mem
  obtain ⟨lp, hlp⟩ := exists_tendsto_lyapunovCore hA hB pNegOne p₀ p₁ hp_mem
  let q : ℕ → H := fun k ↦ p (k + 2) - ϑ • p (k + 1) - δ • p k
  let c : ℝ := ((lv - lp) + (1 - ϑ - δ) * (‖pStar‖ ^ 2 - ‖vStar‖ ^ 2)) / 2
  have hinner_lim : Tendsto (fun k ↦ ⟪q k, pStar - vStar⟫_ℝ) atTop (𝓝 c) := by
    have hcomb := (((tendsto_add_atTop_iff_nat 2).mpr hlv).sub
      ((tendsto_add_atTop_iff_nat 2).mpr hlp)).add
      (tendsto_const_nhds (x := (1 - ϑ - δ) * (‖pStar‖ ^ 2 - ‖vStar‖ ^ 2)))
    have hdiv := hcomb.div_const (2 : ℝ)
    refine hdiv.congr fun k ↦ ?_
    have hid := two_inner_combo_sub_eq ϑ δ (p (k + 2)) (p (k + 1)) (p k) pStar vStar
    rw [← lyapunovCore_succ_succ ϑ δ p pNegOne vStar k,
      ← lyapunovCore_succ_succ ϑ δ p pNegOne pStar k] at hid
    dsimp only [q]
    linarith
  have hdiff_zero := tendsto_norm_alg1StarSeq_succ_sub_zero hA hB pNegOne p₀ p₁
  have hq_subseq : ∀ {σ : ℕ → ℕ} {z : H}, StrictMono σ →
      Tendsto (fun n ↦ toWeakSpace ℝ H (p (σ n))) atTop (𝓝 (toWeakSpace ℝ H z)) →
      c = (1 - ϑ - δ) * ⟪z, pStar - vStar⟫_ℝ := by
    intro σ z hσ hlim_σ
    let m : ℕ → ℕ := fun n ↦ σ (n + 2) - 2
    have hm_eq : ∀ n, m n + 2 = σ (n + 2) := fun n ↦
      Nat.sub_add_cancel ((Nat.le_add_left 2 n).trans (hσ.id_le (n + 2)))
    have hm_atTop : Tendsto m atTop atTop :=
      tendsto_atTop_mono (fun n ↦ Nat.le_sub_of_add_le (hσ.id_le (n + 2))) tendsto_id
    have h0 : Tendsto (fun n ↦ toWeakSpace ℝ H (p (m n + 2))) atTop (𝓝 (toWeakSpace ℝ H z)) := by
      simpa only [hm_eq] using (tendsto_add_atTop_iff_nat 2).mpr hlim_σ
    have h1 : Tendsto (fun n ↦ toWeakSpace ℝ H (p (m n + 1))) atTop (𝓝 (toWeakSpace ℝ H z)) := by
      refine tendsto_toWeakSpace_of_sub_norm_tendsto_zero h0 ?_
      have hnorm : Tendsto (fun n ↦ ‖p (m n + 2) - p (m n + 1)‖) atTop (𝓝 0) :=
        ((tendsto_add_atTop_iff_nat 1).mpr hdiff_zero).comp hm_atTop
      exact hnorm.congr fun n ↦ norm_sub_rev _ _
    have h2 : Tendsto (fun n ↦ toWeakSpace ℝ H (p (m n))) atTop (𝓝 (toWeakSpace ℝ H z)) := by
      refine tendsto_toWeakSpace_of_sub_norm_tendsto_zero h1 ?_
      have hnorm : Tendsto (fun n ↦ ‖p (m n + 1) - p (m n)‖) atTop (𝓝 0) :=
        hdiff_zero.comp hm_atTop
      exact hnorm.congr fun n ↦ norm_sub_rev _ _
    let f : StrongDual ℝ H := innerSL ℝ (pStar - vStar)
    have hf0 := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp h0) f
    have hf1 := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp h1) f
    have hf2 := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp h2) f
    have hq_lim : Tendsto (fun n ↦ ⟪q (m n), pStar - vStar⟫_ℝ) atTop
        (𝓝 ((1 - ϑ - δ) * ⟪z, pStar - vStar⟫_ℝ)) := by
      have hlin := (hf0.sub (hf1.const_mul ϑ)).sub (hf2.const_mul δ)
      have hlim_eq : f z - ϑ * f z - δ * f z = (1 - ϑ - δ) * ⟪z, pStar - vStar⟫_ℝ := by
        dsimp only [f]
        simp only [innerSL_apply_apply, real_inner_comm]
        ring
      rw [hlim_eq] at hlin
      refine hlin.congr' (Eventually.of_forall fun n ↦ ?_)
      change f (p (m n + 2)) - ϑ * f (p (m n + 1)) - δ * f (p (m n)) =
        ⟪q (m n), pStar - vStar⟫_ℝ
      dsimp only [f, q]
      simp only [innerSL_apply_apply]
      rw [real_inner_comm (pStar - vStar) (p (m n + 2) - ϑ • p (m n + 1) - δ • p (m n)),
        inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    exact tendsto_nhds_unique (hinner_lim.comp hm_atTop) hq_lim
  have hc1 := hq_subseq hφ hlim₁
  have hc2 := hq_subseq hψ hlim₂
  have hsub_inner : (1 - ϑ - δ) * ⟪pStar - vStar, pStar - vStar⟫_ℝ = 0 := by
    rw [inner_sub_left]
    linarith
  have hpos : 0 < 1 - ϑ - δ := by linarith [hB.theta_lt_one_third, hB.delta_nonpos]
  have hself : ⟪pStar - vStar, pStar - vStar⟫_ℝ = 0 :=
    (mul_eq_zero.mp hsub_inner).resolve_left hpos.ne'
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

/-- **Theorem 3.1** (`\label{The3.1}` of `arXiv:2505.03794v1`, unique limit form): under
Assumptions A and B, there exists a unique $p^* \in (A + B)^{-1}(0)$ such that the sequence
$\{p_k\}$ generated by Algorithm 1* converges weakly to $p^*$. -/
theorem existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_alg1StarSeq {A : H → H} {B : H → Set H}
    {α lam ϑ δ εMin εMax : ℝ} {ε : ℕ → ℝ}
    (hA : AssumptionA A B α) (hB : AssumptionB α lam ϑ δ εMin εMax ε)
    (pNegOne p₀ p₁ : H) :
    ∃! pStar : H,
      pStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd (MonotoneOperator.ofFun A) B) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (alg1StarSeq A B lam ϑ δ ε pNegOne p₀ p₁ k))
          atTop (𝓝 (toWeakSpace ℝ H pStar)) := by
  set p := alg1StarSeq A B lam ϑ δ ε pNegOne p₀ p₁
  have hbdd : Bornology.IsBounded (Set.range p) :=
    isBounded_range_alg1StarSeq hA hB pNegOne p₀ p₁
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' Set.range p)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd
  obtain ⟨pStar, φ₀, hφ₀, hlim₀⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ mem_range_self n
  have hpStar_mem :
      pStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd (MonotoneOperator.ofFun A) B) :=
    mem_zeroSet_of_subseq_tendsto_toWeakSpace hA hB pNegOne p₀ p₁ hφ₀ hlim₀
  have hfull : Tendsto (fun k ↦ toWeakSpace ℝ H (p k)) atTop (𝓝 (toWeakSpace ℝ H pStar)) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨z, τ, hτ, hlim_z⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
        (u := fun k ↦ p (ν (σ k))) fun _ ↦ mem_range_self _
    have hψ : StrictMono (fun k ↦ ν (σ (τ k))) := hνσ.comp hτ
    have hz_eq : z = pStar :=
      eq_of_two_subseq_tendsto_toWeakSpace hA hB pNegOne p₀ p₁ hφ₀ hψ hlim₀ hlim_z
    exact ⟨fun k ↦ σ (τ k), hz_eq ▸ hlim_z⟩
  refine ⟨pStar, ⟨hpStar_mem, hfull⟩, ?_⟩
  rintro y ⟨-, hy_lim⟩
  exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hy_lim hfull)

/-- **Theorem 3.1** (`\label{The3.1}` of `arXiv:2505.03794v1`): under Assumptions A and B, the
sequence $\{p_k\}$ generated by Algorithm 1* converges weakly to an element of
$(A + B)^{-1}(0)$. -/
theorem tendsto_toWeakSpace_alg1StarSeq {A : H → H} {B : H → Set H}
    {α lam ϑ δ εMin εMax : ℝ} {ε : ℕ → ℝ}
    (hA : AssumptionA A B α) (hB : AssumptionB α lam ϑ δ εMin εMax ε)
    (pNegOne p₀ p₁ : H) :
    ∃ pStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd (MonotoneOperator.ofFun A) B),
      Tendsto (fun k ↦ toWeakSpace ℝ H (alg1StarSeq A B lam ϑ δ ε pNegOne p₀ p₁ k))
        atTop (𝓝 (toWeakSpace ℝ H pStar)) := by
  obtain ⟨pStar, hspec, -⟩ :=
    existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_alg1StarSeq hA hB pNegOne p₀ p₁
  exact ⟨pStar, hspec⟩

end WeakConvergenceHilbert

section FiniteDimensionalCorollary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Finite-dimensional strong convergence corollary of Theorem 3.1: when $H$ is
finite-dimensional, $\{p_k\}$ converges strongly to the unique limit $p^* \in (A + B)^{-1}(0)$.
-/
theorem existsUnique_mem_zeroSet_and_tendsto_alg1StarSeq [FiniteDimensional ℝ H]
    {A : H → H} {B : H → Set H} {α lam ϑ δ εMin εMax : ℝ} {ε : ℕ → ℝ}
    (hA : AssumptionA A B α) (hB : AssumptionB α lam ϑ δ εMin εMax ε)
    (pNegOne p₀ p₁ : H) :
    ∃! pStar : H,
      pStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd (MonotoneOperator.ofFun A) B) ∧
        Tendsto (alg1StarSeq A B lam ϑ δ ε pNegOne p₀ p₁) atTop (𝓝 pStar) := by
  obtain ⟨pStar, ⟨hp_mem, hp_weak⟩, _⟩ :=
    existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_alg1StarSeq hA hB pNegOne p₀ p₁
  have hp_strong : Tendsto (alg1StarSeq A B lam ϑ δ ε pNegOne p₀ p₁) atTop (𝓝 pStar) :=
    MonotoneOperator.tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hp_weak
  exact ⟨pStar, ⟨hp_mem, hp_strong⟩, fun y ⟨_, hy⟩ ↦ tendsto_nhds_unique hy hp_strong⟩

end FiniteDimensionalCorollary

/-! ### Intended-Domain Non-Vacuity Witnesses and Errata Counterexamples -/

section NonVacuityAndErrata

/-- Non-vacuity of `AssumptionB`: explicit rational parameters
$\alpha = 1$, $\lambda = 1$, $\vartheta = 1/16 > 0$, $\delta = -1/32 < 0$,
$\varepsilon_{\min} = 1/2$, $\varepsilon_{\max} = 3/4$, and $\mathcal{E}_k = 5/8$ satisfy all
inequalities of `AssumptionB` with genuinely nonzero double-inertial extrapolation. -/
theorem exists_nondegenerate_assumptionB :
    ∃ (lam ϑ δ εMin εMax : ℝ) (ε : ℕ → ℝ),
      0 < ϑ ∧ δ < 0 ∧ AssumptionB 1 lam ϑ δ εMin εMax ε := by
  refine ⟨1, 1 / 16, -(1 / 32), 1 / 2, 3 / 4, fun _ ↦ 5 / 8,
    by norm_num, by norm_num, ?_⟩
  refine
    { lam_pos := by norm_num
      lam_lt_two_mul_alpha := by norm_num
      epsMin_pos := by norm_num
      epsMin_lt_epsMax := by norm_num
      epsMax_lt_one := by norm_num
      eps_mem := fun _ _ ↦ ⟨by norm_num, by norm_num⟩
      theta_nonneg := by norm_num
      theta_lt_one_third := by norm_num
      theta_lt_ratio := by rw [kappaParam_def]; norm_num
      delta_nonpos := by norm_num
      delta_gt_first := by rw [kappaParam_def]; norm_num
      delta_gt_second := by rw [kappaParam_def]; norm_num
      delta_quad_ineq := by rw [kappaParam_def]; norm_num }

/-- Intended-domain instantiation of Theorem 3.1 on any nontrivial real Hilbert space $H$ with
$A = \mathrm{id}$ ($1$-cocoercive), $B = \widehat{0}$, nonzero double-inertial parameters
$\vartheta = 1/16$, $\delta = -1/32$, and non-equilibrium initial points
$p_{-1} = p_0 = p_1 = v \neq 0$. -/
theorem exists_nontrivial_alg1StarSeq_weak_convergence
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (A : H → H) (B : H → Set H) (α lam ϑ δ εMin εMax : ℝ) (ε : ℕ → ℝ)
      (pNegOne p₀ p₁ : H),
      0 < ϑ ∧ δ < 0 ∧ p₀ ≠ 0 ∧
      AssumptionA A B α ∧ AssumptionB α lam ϑ δ εMin εMax ε ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (alg1StarSeq A B lam ϑ δ ε pNegOne p₀ p₁ k))
        atTop (𝓝 (toWeakSpace ℝ H (0 : H))) := by
  obtain ⟨lam, ϑ, δ, εMin, εMax, ε, hϑ, hδ, hB⟩ := exists_nondegenerate_assumptionB
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hA : AssumptionA (id : H → H) (MonotoneOperator.ofFun (0 : H → H)) 1 :=
    { alpha_pos := zero_lt_one
      cocoercive_A := fun x y ↦ by simp
      maximalMonotone_B := MonotoneOperator.isMaximalMonotone_zero
      zeroSet_nonempty := ⟨0, by simp⟩ }
  obtain ⟨pStar, ⟨hpStar_mem, hpStar_lim⟩, _⟩ :=
    existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_alg1StarSeq hA hB v v v
  have hpStar_zero : pStar = 0 := by
    simp only [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff,
      MonotoneOperator.mem_ofFun_iff, Pi.zero_apply, id_eq, exists_eq_left] at hpStar_mem
    simpa using hpStar_mem
  exact ⟨id, MonotoneOperator.ofFun 0, 1, lam, ϑ, δ, εMin, εMax, ε, v, v, v,
    hϑ, hδ, hv, hA, hB, hpStar_zero ▸ hpStar_lim⟩

private lemma fbOperator_id_zero_one (x : ℝ) :
    fbOperator (id : ℝ → ℝ) (MonotoneOperator.ofFun (0 : ℝ → ℝ)) 1 x = 0 := by
  rw [fbOperator_apply, id_eq, one_smul, sub_self, MonotoneOperator.resolvent_ofFun_zero]

/-- **Errata Counterexample 1** (`README.md#formalization-notes`): in `manuscript_220325.tex`
line 310, Assumption B(i) prints the uniform bounds on $\mathcal{E}_k$ only for $1 \le k \le 2$.
With $H = \mathbb{R}$, $A = \mathrm{id}$, $B = \widehat{0}$, $\lambda = 1$, $\vartheta = 0$,
$\delta = 0$, $p_{-1} = p_0 = p_1 = 1$, and $\mathcal{E}_k = (1/2)^{k+1}$, we have
$1/16 < \mathcal{E}_k < 1/2$ for $1 \le k \le 2$, yet $p_k \ge 1/2$ for all $k \in \mathbb{N}$
and $\{p_k\}$ fails to converge to $0 \in (A + B)^{-1}(0)$. -/
theorem counterexample_assumptionB_first_two_only :
    let A : ℝ → ℝ := id
    let B : ℝ → Set ℝ := MonotoneOperator.ofFun 0
    let ε : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
    let p : ℕ → ℝ := alg1StarSeq A B 1 0 0 ε 1 1 1
    AssumptionA A B 1 ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 2 → 1 / 16 < ε k ∧ ε k < 1 / 2) ∧
      (∀ k : ℕ, 1 / 2 ≤ p k) ∧
      ¬ Tendsto p atTop (𝓝 0) := by
  dsimp only
  have hA : AssumptionA (id : ℝ → ℝ) (MonotoneOperator.ofFun (0 : ℝ → ℝ)) 1 :=
    { alpha_pos := zero_lt_one
      cocoercive_A := fun x y ↦ by simp
      maximalMonotone_B := MonotoneOperator.isMaximalMonotone_zero
      zeroSet_nonempty := ⟨0, by simp⟩ }
  have h12 : ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      1 / 16 < (1 / 2 : ℝ) ^ (k + 1) ∧ (1 / 2 : ℝ) ^ (k + 1) < 1 / 2 := by
    intro k hk1 hk2
    rcases k with _ | _ | _ | k
    · omega
    · norm_num
    · norm_num
    · omega
  have hlower : ∀ k : ℕ,
      1 / 2 + (1 / 2 : ℝ) ^ (k + 1) ≤
        alg1StarSeq (id : ℝ → ℝ) (MonotoneOperator.ofFun (0 : ℝ → ℝ)) 1 0 0
          (fun j ↦ (1 / 2 : ℝ) ^ (j + 1)) 1 1 1 (k + 1) := by
    intro k
    induction k with
    | zero =>
        rw [alg1StarSeq_one]
        norm_num
    | succ k ih =>
        set p := alg1StarSeq (id : ℝ → ℝ) (MonotoneOperator.ofFun (0 : ℝ → ℝ)) 1 0 0
          (fun j ↦ (1 / 2 : ℝ) ^ (j + 1)) 1 1 1
        have hstep : p (k + 2) = (1 - (1 / 2 : ℝ) ^ (k + 2)) * p (k + 1) := by
          have h1 := alg1StarSeq_succ_of_one_le (id : ℝ → ℝ) (MonotoneOperator.ofFun (0 : ℝ → ℝ))
            1 0 0 (fun j ↦ (1 / 2 : ℝ) ^ (j + 1)) 1 1 1 (k := k + 1) (by omega)
          change p (k + 2) = _ at h1
          have hw : alg1StarW (id : ℝ → ℝ) (MonotoneOperator.ofFun (0 : ℝ → ℝ)) 1 0 0
              (fun j ↦ (1 / 2 : ℝ) ^ (j + 1)) 1 1 1 (k + 1) = p (k + 1) := by
            cases k with
            | zero => simp [alg1StarW_one, p]
            | succ k => simp [alg1StarW_succ_succ, p]
          rw [h1, hw, fbOperator_id_zero_one]
          simp [smul_eq_mul]
        rw [hstep, show k + 1 + 1 = k + 2 by omega]
        have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2) := by positivity
        have hpow_le : (1 / 2 : ℝ) ^ (k + 2) ≤ 1 / 4 := by
          have h2 : ((1 / 2 : ℝ) ^ 2) = 1 / 4 := by norm_num
          rw [← h2]
          exact pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (m := 2) (n := k + 2)
            (by norm_num) (by norm_num) (by omega)
        have hpow_twice : (1 / 2 : ℝ) ^ (k + 1) = 2 * (1 / 2 : ℝ) ^ (k + 2) := by
          rw [pow_succ']
          ring
        have h1_sub : 0 ≤ 1 - (1 / 2 : ℝ) ^ (k + 2) := by linarith
        have hrem : 0 ≤ (1 / 2 : ℝ) ^ (k + 2) * (1 / 4 - (1 / 2 : ℝ) ^ (k + 2)) :=
          mul_nonneg hpow_pos.le (by linarith)
        calc 1 / 2 + (1 / 2 : ℝ) ^ (k + 2)
            ≤ (1 - (1 / 2 : ℝ) ^ (k + 2)) * (1 / 2 + 2 * (1 / 2 : ℝ) ^ (k + 2)) := by
              nlinarith
          _ ≤ (1 - (1 / 2 : ℝ) ^ (k + 2)) * p (k + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) h1_sub
  have hge : ∀ k : ℕ, 1 / 2 ≤
      alg1StarSeq (id : ℝ → ℝ) (MonotoneOperator.ofFun (0 : ℝ → ℝ)) 1 0 0
        (fun j ↦ (1 / 2 : ℝ) ^ (j + 1)) 1 1 1 k := by
    intro k
    cases k with
    | zero => rw [alg1StarSeq_zero]; norm_num
    | succ k => linarith [hlower k, (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1))]
  have hnot_lim : ¬ Tendsto
      (alg1StarSeq (id : ℝ → ℝ) (MonotoneOperator.ofFun (0 : ℝ → ℝ)) 1 0 0
        (fun j ↦ (1 / 2 : ℝ) ^ (j + 1)) 1 1 1) atTop (𝓝 0) := by
    intro hlim
    have hge0 : (1 / 2 : ℝ) ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall hge)
    linarith
  exact ⟨hA, h12, hge, hnot_lim⟩

private lemma fbOperator_id_zero_19_10 (x : ℝ) :
    fbOperator (id : ℝ → ℝ) (MonotoneOperator.ofFun (0 : ℝ → ℝ)) (19 / 10) x = -(9 / 10) * x := by
  rw [fbOperator_apply, id_eq, MonotoneOperator.resolvent_ofFun_zero, smul_eq_mul]
  ring

/-- **Errata Counterexample 2** (`README.md#formalization-notes`): in `manuscript_220325.tex`
line 711, Theorem 3.1 states weak convergence of $\{p_k\}$ assuming only Assumption A, omitting
Assumption B. With $H = \mathbb{R}$, $A = \mathrm{id}$, $B = \widehat{0}$,
$\lambda = 19/10 \in (0, 2)$, $\mathcal{E}_k = 9/10 \in (0, 1)$, $\vartheta = 9/10 \in [0, 1)$,
$\delta = 0$, and $p_{-1} = p_0 = p_1 = 1$, Assumption A and Algorithm 1* Step 1 hold, yet
$(-1)^{m+1} p_{m+2} \ge \frac{71}{100}(5/4)^m$ grows without bound, so $\{p_k\}$ is unbounded and
does not converge. -/
theorem counterexample_theorem3_1_without_assumptionB :
    let A : ℝ → ℝ := id
    let B : ℝ → Set ℝ := MonotoneOperator.ofFun 0
    let ε : ℕ → ℝ := fun _ ↦ 9 / 10
    let p : ℕ → ℝ := alg1StarSeq A B (19 / 10) (9 / 10) 0 ε 1 1 1
    AssumptionA A B 1 ∧
      ¬ Bornology.IsBounded (Set.range p) := by
  dsimp only
  have hA : AssumptionA (id : ℝ → ℝ) (MonotoneOperator.ofFun (0 : ℝ → ℝ)) 1 :=
    { alpha_pos := zero_lt_one
      cocoercive_A := fun x y ↦ by simp
      maximalMonotone_B := MonotoneOperator.isMaximalMonotone_zero
      zeroSet_nonempty := ⟨0, by simp⟩ }
  set p := alg1StarSeq (id : ℝ → ℝ) (MonotoneOperator.ofFun (0 : ℝ → ℝ)) (19 / 10) (9 / 10) 0
    (fun _ ↦ 9 / 10) 1 1 1
  have hp1 : p 1 = 1 := alg1StarSeq_one _ _ _ _ _ _ _ _ _
  have hp2 : p 2 = -(71 / 100) := by
    have hstep := alg1StarSeq_succ_of_one_le (id : ℝ → ℝ) (MonotoneOperator.ofFun (0 : ℝ → ℝ))
      (19 / 10) (9 / 10) 0 (fun _ ↦ 9 / 10) 1 1 1 (k := 1) le_rfl
    change p 2 = _ at hstep
    rw [hstep, alg1StarW_one, fbOperator_id_zero_19_10]
    simp [smul_eq_mul]
    norm_num
  have hp_rec : ∀ k : ℕ,
      p (k + 3) = -(71 / 100 : ℝ) * ((19 / 10 : ℝ) * p (k + 2) - (9 / 10 : ℝ) * p (k + 1)) := by
    intro k
    have hstep := alg1StarSeq_succ_of_one_le (id : ℝ → ℝ) (MonotoneOperator.ofFun (0 : ℝ → ℝ))
      (19 / 10) (9 / 10) 0 (fun _ ↦ 9 / 10) 1 1 1 (k := k + 2) (by omega)
    change p (k + 3) = _ at hstep
    rw [hstep, alg1StarW_succ_succ, fbOperator_id_zero_19_10]
    simp [smul_eq_mul]
    ring
  have hgrow : ∀ m : ℕ,
      (71 / 100 : ℝ) * (5 / 4 : ℝ) ^ m ≤ (-1 : ℝ) ^ (m + 1) * p (m + 2) ∧
        0 ≤ (-1 : ℝ) ^ m * p (m + 1) := by
    intro m
    induction m with
    | zero =>
        rw [hp2, hp1]
        norm_num
    | succ m ih =>
        obtain ⟨ih1, ih2⟩ := ih
        refine ⟨?_, ?_⟩
        · rw [hp_rec m, pow_succ (-1 : ℝ) (m + 1)]
          have hsign1 : (-1 : ℝ) ^ (m + 1) * (-1) *
              (-(71 / 100 : ℝ) * ((19 / 10 : ℝ) * p (m + 2) - (9 / 10 : ℝ) * p (m + 1))) =
              (71 / 100 : ℝ) * ((19 / 10 : ℝ) * ((-1 : ℝ) ^ (m + 1) * p (m + 2)) +
                (9 / 10 : ℝ) * ((-1 : ℝ) ^ m * p (m + 1))) := by
            rw [pow_succ (-1 : ℝ) m]
            ring
          rw [hsign1, pow_succ]
          have h1 := mul_le_mul_of_nonneg_left ih1 (by norm_num : (0 : ℝ) ≤ 71 / 100 * (19 / 10))
          have h2 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 71 / 100 * (9 / 10)) ih2
          have h3 : 0 ≤ (5 / 4 : ℝ) ^ m := pow_nonneg (by norm_num) m
          linarith
        · have hpos : (0 : ℝ) < (71 / 100 : ℝ) * (5 / 4 : ℝ) ^ m := by positivity
          linarith
  have hnot_bdd : ¬ Bornology.IsBounded (Set.range p) := by
    rw [isBounded_iff_forall_norm_le]
    push Not
    intro C
    obtain ⟨m, hm⟩ := exists_nat_gt ((max C 0 * (100 / 71) - 1) * 4)
    refine ⟨p (m + 2), mem_range_self (m + 2), ?_⟩
    have hbern : 1 + (m : ℝ) * (1 / 4 : ℝ) ≤ (5 / 4 : ℝ) ^ m := by
      have h1 : (5 / 4 : ℝ) = 1 + (1 / 4 : ℝ) := by norm_num
      rw [h1]
      exact one_add_mul_le_pow (by norm_num) m
    have hmul := (hgrow m).1
    have habs_sign : |(-1 : ℝ) ^ (m + 1) * p (m + 2)| = ‖p (m + 2)‖ := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Real.norm_eq_abs]
    have hnorm_ge : (71 / 100 : ℝ) * (5 / 4 : ℝ) ^ m ≤ ‖p (m + 2)‖ := by
      rw [← habs_sign]
      exact hmul.trans (le_abs_self _)
    have hC_le : C ≤ max C 0 := le_max_left C 0
    nlinarith
  exact ⟨hA, hnot_bdd⟩

end NonVacuityAndErrata

end Papers.arxiv_2505_03794
