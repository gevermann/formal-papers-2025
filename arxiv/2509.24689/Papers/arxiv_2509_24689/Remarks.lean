module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Assalé Adjé, "$\mathcal{KL}$ and Lyapunov
   Approaches for Discrete-time Peak Computation Problems", arXiv:2509.24689,
   https://arxiv.org/abs/2509.24689. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24689.RunningExampleTheory
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Conjugacy, Remarks, and $\beta^*$ Root Analysis (`arXiv:2509.24689`)

Formalization of the remaining analytical remarks and threshold characterization from Assalé Adjé,
*"$\mathcal{KL}$ and Lyapunov Approaches for Discrete-time Peak Computation Problems"*
(`arXiv:2509.24689`), under standard Lean axioms:

1. **Section 2.2 (Conjugacy to linear dynamics)**:
   - `iterate_conj_equiv`, `iterate_conj_matrix`: if $T = B^{-1} \circ A \circ B$ with matrix
     $A$, then $T^{[k]} = B^{-1} \circ A^k \circ B$ for all $k \in \mathbb{N}$.
2. **Section 5.1 (Footnote 2 and Example 2 threshold $\beta^*$)**:
   - `isLocalLyapunov_of_translate_fixedPoint`: shifting a Lyapunov function to a nonzero
     equilibrium $F(e) = e$.
   - `runningAuxG_lt_one_thirtytwo_Ioo`: on $(0, 2)$, $\mathfrak{g}(s) < 1/32 = \mathfrak{g}(0) =
     \mathfrak{g}(2)$.
   - `runningV_posDefRatioOp_rhoUnder`: $N_{\mathsf{H}}^{\underline{\rho}}(\mathsf{V}) = e^{-1}$
     and $N_{\mathsf{H}}^r(\mathsf{V}) \le e^{-1}$ for $0 < r \le \underline{\rho}$.
   - `runningAuxF_unique_root_rhoUnder`: unique root $\beta^* \in (\underline{\rho},
     \overline{\rho})$ of $\mathfrak{f}(s) = \underline{\rho}$, nonemptiness of $S_r$, and the
     plateau $N_{\mathsf{H}}^r(\mathsf{V}) = e^{-1}$ on $(\underline{\rho}, \beta^*]$.
3. **Section 5.2 (Remark 2)**:
   - `barrierKDom`: the comparison function $\alpha(s) = (c - s)^{-1} - c^{-1}$ on $[0, c)$.
   - `closed_norm_lt_sup_lt` and `openBall_norm_sup_eq_endpoint`: contrasting closed stable sets
     (where compactness forces $\sup_{x \in X} \|x\| < c$) against the non-closed open ball
     $Y = B(0, c)$ (where $\sup_{y \in Y} \|y\| = c$ leaves the barrier domain $[0, c)$).
-/

public section

open Filter Metric Set
open scoped ENNReal Topology

namespace Papers.arxiv_2509_24689

/-! ## 1. Section 2.2: Conjugacy of Discrete-Time Dynamics to Linear Maps -/

section Conjugacy

/-- Conjugacy identity for iterates under a general bijection `B : α ≃ β` (`lyapunovworkarxiv.tex`,
line 335): if `T x = B.symm (A (B x))`, then `T^[k] x = B.symm (A^[k] (B x))`. -/
theorem iterate_conj_equiv {α β : Type*} (B : α ≃ β) (T : α → α) (A : β → β)
    (hconj : ∀ x : α, T x = B.symm (A (B x))) (k : ℕ) (x : α) :
    T^[k] x = B.symm (A^[k] (B x)) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hconj x, ih (B.symm (A (B x)))]
    simp

private lemma matrix_mulVec_euclid_iterate {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (fun y : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (M.mulVec y.ofLp))^[k] x =
      WithLp.toLp 2 ((M ^ k).mulVec x.ofLp) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, Matrix.one_mulVec]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ']
    ext i
    simp [Matrix.mulVec_mulVec]

/-- Matrix-conjugacy iterate formula (`lyapunovworkarxiv.tex`, line 335): if
`T x = B.symm (WithLp.toLp 2 (M.mulVec (B x).ofLp))` for a bijection `B` on
`EuclideanSpace ℝ (Fin d)` and matrix `M`, then
`T^[k] x = B.symm (WithLp.toLp 2 ((M ^ k).mulVec (B x).ofLp))`. -/
theorem iterate_conj_matrix {d : ℕ} (B : EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (M : Matrix (Fin d) (Fin d) ℝ)
    (hconj : ∀ x : EuclideanSpace ℝ (Fin d),
      T x = B.symm (WithLp.toLp 2 (M.mulVec (B x).ofLp)))
    (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    T^[k] x = B.symm (WithLp.toLp 2 ((M ^ k).mulVec (B x).ofLp)) := by
  rw [iterate_conj_equiv B T (fun y ↦ WithLp.toLp 2 (M.mulVec y.ofLp)) hconj k x,
    matrix_mulVec_euclid_iterate]

end Conjugacy

/-! ## 2. Section 5.1: Nonzero Equilibrium Shift and Example 2 $\beta^*$ Analysis -/

section Example2Threshold

/-- Shifting a local Lyapunov function to a nonzero equilibrium `e` (`F e = e`, Section 5.1,
Footnote 2): if the translated system `x ↦ F (x + e) - e` admits `x ↦ V (x + e)` as a local
Lyapunov function on `(fun x ↦ x - e) '' X`, then `X` is closed, `F`-invariant, satisfies
`e ∈ X ≠ {e}`, `α₁ ‖x - e‖ ≤ V x ≤ α₂ ‖x - e‖` on `X`, and `V (F x) ≤ lam * V x` on `X`. -/
theorem isLocalLyapunov_of_translate_fixedPoint {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {X : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {e : EuclideanSpace ℝ (Fin d)}
    (hlyap : IsLocalLyapunov (fun x ↦ F (x + e) - e) ((fun x ↦ x - e) '' X)
      (fun x ↦ V (x + e))) :
    IsClosed X ∧ e ∈ X ∧ X ≠ {e} ∧ Set.MapsTo F X X ∧
      (∃ a₁ a₂ : EReal, ∃ α₁ α₂ : ℝ → ℝ,
        ODE.IsClassKOn α₁ a₁ ∧ ODE.IsClassKOn α₂ a₂ ∧
        ∀ x ∈ X, (‖x - e‖ : EReal) < a₁ ∧ (‖x - e‖ : EReal) < a₂ ∧
          α₁ ‖x - e‖ ≤ V x ∧ V x ≤ α₂ ‖x - e‖) ∧
      (∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ X, V (F x) ≤ lam * V x) := by
  obtain ⟨hstab, ⟨a₁, a₂, α₁, α₂, hα₁, hα₂, hsand⟩, ⟨lam, hlam, hdec⟩⟩ :=
    isLocalLyapunov_iff.mp hlyap
  obtain ⟨hclosed_shift, h0_shift, hne_shift, hmaps_shift⟩ := mem_stableSets_iff.mp hstab
  have heX : e ∈ X := by
    rw [Set.mem_image] at h0_shift
    obtain ⟨x, hx, hxe⟩ := h0_shift
    have hxeq : x = e := sub_eq_zero.mp hxe
    rwa [← hxeq]
  have hclosedX : IsClosed X := by
    have hpre : IsClosed ((fun x : EuclideanSpace ℝ (Fin d) ↦ x - e) ⁻¹'
        ((fun y : EuclideanSpace ℝ (Fin d) ↦ y - e) '' X)) :=
      hclosed_shift.preimage (continuous_id.sub continuous_const)
    have hinv : (fun x : EuclideanSpace ℝ (Fin d) ↦ x - e) ⁻¹'
        ((fun y : EuclideanSpace ℝ (Fin d) ↦ y - e) '' X) = X := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, sub_left_inj, exists_eq_right]
    rwa [hinv] at hpre
  have hneX : X ≠ {e} := fun heq ↦ by
    apply hne_shift
    rw [heq, Set.image_singleton, sub_self]
  have hmapsX : Set.MapsTo F X X := fun x hx ↦ by
    have h1 := hmaps_shift ⟨x, hx, rfl⟩
    dsimp only at h1
    rw [sub_add_cancel] at h1
    rcases h1 with ⟨y, hy, hy_eq⟩
    have hy_sub : y - e = F x - e := hy_eq
    have heq : y = F x := by
      calc y = (y - e) + e := (sub_add_cancel y e).symm
        _ = (F x - e) + e := by rw [hy_sub]
        _ = F x := sub_add_cancel _ _
    rwa [← heq]
  refine ⟨hclosedX, heX, hneX, hmapsX, ⟨a₁, a₂, α₁, α₂, hα₁, hα₂, fun x hx ↦ ?_⟩,
    ⟨lam, hlam, fun x hx ↦ ?_⟩⟩
  · have h := hsand (x - e) ⟨x, hx, rfl⟩
    simpa [sub_add_cancel] using h
  · have h := hdec (x - e) ⟨x, hx, rfl⟩
    simpa [sub_add_cancel] using h

/-- Example 2 helper (`lyapunovworkarxiv.tex`, line 986): for `s ∈ (0, 2)`,
`runningAuxG s < 1 / 32 = runningAuxG 0 = runningAuxG 2`. -/
theorem runningAuxG_lt_one_thirtytwo_Ioo {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    runningAuxG s < 1 / 32 ∧ (1 / 32 : ℝ) = runningAuxG 0 ∧ (1 / 32 : ℝ) = runningAuxG 2 := by
  rw [runningAuxG_eq hs0.le, runningAuxG_zero, runningAuxG_two]
  refine ⟨?_, rfl, rfl⟩
  rw [← sub_neg, show (1 + (s - 1) ^ 2) / 64 - 1 / 32 = s * (s - 2) / 64 by ring]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hs0 (sub_neg.mpr hs2)) (by norm_num)

/-- Example 2 endpoint evaluation (`lyapunovworkarxiv.tex`, line 992):
`N_H^{ρ̲}(V) = g(ρ̲) = e⁻¹`, and `N_H^r(V) ≤ e⁻¹` for all `r ∈ (0, ρ̲]`. -/
theorem runningV_posDefRatioOp_rhoUnder :
    posDefRatioOp runningH (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2))
      (Real.sqrt runningRhoUnder)) runningV = ENNReal.ofReal (Real.exp (-1)) ∧
      (∀ r ∈ Set.Ioc (0 : ℝ) runningRhoUnder,
        posDefRatioOp runningH (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt r))
          runningV ≤ ENNReal.ofReal (Real.exp (-1))) := by
  have h2_lt : 2 < runningRhoUnder := by linarith [runningRhoUnder_bounds]
  have hr_bar : runningRhoUnder < runningRhoBar := runningRhoUnder_lt_runningRhoBar
  refine ⟨?_, fun r hr ↦ ?_⟩
  · rw [runningV_posDefRatioOp_eq_branch2 h2_lt le_rfl, runningAuxG_runningRhoUnder]
  · rw [runningV_posDefRatioOp_eq hr.1 (hr.2.trans_lt hr_bar)]
    split_ifs with h2 hu
    · rw [show (1 / 32 : ℝ≥0∞) = ENNReal.ofReal (1 / 32 : ℝ) by
        norm_num [ENNReal.ofReal_div_of_pos]]
      exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_neg_one_gt_d9])
    · rw [← runningAuxG_eq hr.1.le, ← runningAuxG_runningRhoUnder]
      exact ENNReal.ofReal_le_ofReal (runningAuxG_strictMonoOn.monotoneOn
        (show (1 : ℝ) ≤ r by linarith [not_le.mp h2])
        (show (1 : ℝ) ≤ runningRhoUnder by linarith [runningRhoUnder_bounds]) hr.2)
    · exact absurd hr.2 hu
    · exact absurd hr.2 hu

/-- Example 2 $\beta^*$ root theorem (`lyapunovworkarxiv.tex`, lines 1015–1026):
1. There exists a unique real $\beta^*$ solving $\mathfrak{f}(\beta^*) = \underline{\rho}$,
   and $\beta^* \in (\underline{\rho}, \overline{\rho})$.
2. For all $r \in \mathbb{R}$, $\mathfrak{f}(r) \le \underline{\rho} \iff r \le \beta^*$ and
   $S_r$ is nonempty $\iff \underline{\rho} < r \wedge \beta^* < r$.
3. On the plateau $r \in (\underline{\rho}, \beta^*]$, $N_{\mathsf{H}}^r(\mathsf{V}) = e^{-1}$. -/
theorem runningAuxF_unique_root_rhoUnder :
    (∃! β_star : ℝ, runningAuxF β_star = runningRhoUnder) ∧
      ∀ β_star : ℝ, runningAuxF β_star = runningRhoUnder →
        β_star ∈ Set.Ioo runningRhoUnder runningRhoBar ∧
        (∀ r : ℝ, runningAuxF r ≤ runningRhoUnder ↔ r ≤ β_star) ∧
        (∀ r : ℝ, (runningSrSet r).Nonempty ↔ runningRhoUnder < r ∧ β_star < r) ∧
        (∀ r ∈ Set.Ioc runningRhoUnder β_star,
          posDefRatioOp runningH (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt r))
            runningV = ENNReal.ofReal (Real.exp (-1))) := by
  have hcont : Continuous runningAuxF := by
    rw [show runningAuxF = fun s : ℝ ↦ s * (1 + (s - 1) ^ 2) / 64 from funext runningAuxF_def]
    fun_prop
  have hlo : runningAuxF runningRhoUnder < runningRhoUnder := runningAuxF_runningRhoUnder_mem.2.2
  have hhi : runningRhoUnder < runningAuxF runningRhoBar := by
    rw [runningAuxF_runningRhoBar]
    exact runningRhoUnder_lt_runningRhoBar
  have hmem : runningRhoUnder ∈ Set.Ioo (runningAuxF runningRhoUnder) (runningAuxF runningRhoBar) :=
    ⟨hlo, hhi⟩
  obtain ⟨β₀, hβ₀_mem, hβ₀_eq⟩ := intermediate_value_Ioo
    runningRhoUnder_lt_runningRhoBar.le hcont.continuousOn hmem
  have huniq : ∃! β_star : ℝ, runningAuxF β_star = runningRhoUnder :=
    ⟨β₀, hβ₀_eq, fun y hy ↦ runningAuxF_strictMono.injective (hy.trans hβ₀_eq.symm)⟩
  refine ⟨huniq, fun β_star hβ ↦ ?_⟩
  have hβ_eq : β_star = β₀ := runningAuxF_strictMono.injective (hβ.trans hβ₀_eq.symm)
  have hβ_mem : β_star ∈ Set.Ioo runningRhoUnder runningRhoBar := hβ_eq ▸ hβ₀_mem
  have hle_iff : ∀ r : ℝ, runningAuxF r ≤ runningRhoUnder ↔ r ≤ β_star := fun r ↦ by
    rw [← hβ]
    exact runningAuxF_strictMono.le_iff_le
  have hsr_iff : ∀ r : ℝ, (runningSrSet r).Nonempty ↔ runningRhoUnder < r ∧ β_star < r := fun r ↦ by
    rw [runningSrSet_nonempty_iff, ← hβ, runningAuxF_strictMono.lt_iff_lt]
  refine ⟨hβ_mem, hle_iff, hsr_iff, fun r hr ↦ ?_⟩
  rw [runningV_posDefRatioOp_eq_gt_rhoUnder hr.1 (hr.2.trans_lt hβ_mem.2)]
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd ((hle_iff r).mpr hr.2) hnot

end Example2Threshold

/-! ## 3. Section 5.2: Remark 2 (`\label{finitelyap}` Closedness Justification) -/

section Remark2Closedness

/-- Example comparison function $\alpha(s) = (c - s)^{-1} - c^{-1}$ on $[0, c)$ from Remark 2
(`lyapunovworkarxiv.tex`, line 1052). -/
noncomputable def barrierKDom (c s : ℝ) : ℝ :=
  (c - s)⁻¹ - c⁻¹

theorem barrierKDom_def (c s : ℝ) : barrierKDom c s = (c - s)⁻¹ - c⁻¹ := by
  rfl

/-- For `0 < c`, `barrierKDom c` belongs to `ODE.IsClassKOn _ (c : EReal)`. -/
theorem barrierKDom_isClassKOn {c : ℝ} (hc : 0 < c) :
    ODE.IsClassKOn (barrierKDom c) (c : EReal) := by
  refine ODE.isClassKOn_iff.mpr ⟨EReal.coe_pos.mpr hc, ?_, ?_, ?_⟩
  · have hcont :
        ContinuousOn (fun s : ℝ ↦ (c - s)⁻¹ - c⁻¹) (ODE.classKInterval (c : EReal)) :=
      ((continuousOn_const.sub continuousOn_id).inv₀ fun s hs ↦
        sub_ne_zero.mpr
          (EReal.coe_lt_coe_iff.mp (ODE.mem_classKInterval_iff.mp hs).2).ne').sub
        continuousOn_const
    exact hcont.congr fun s _ ↦ barrierKDom_def c s
  · simp [barrierKDom_def]
  · intro s₁ hs₁ s₂ hs₂ hlt
    have hs₁_lt : s₁ < c := EReal.coe_lt_coe_iff.mp (ODE.mem_classKInterval_iff.mp hs₁).2
    have hs₂_lt : s₂ < c := EReal.coe_lt_coe_iff.mp (ODE.mem_classKInterval_iff.mp hs₂).2
    rw [barrierKDom_def, barrierKDom_def, sub_lt_sub_iff_right]
    exact (inv_lt_inv₀ (sub_pos.mpr hs₁_lt) (sub_pos.mpr hs₂_lt)).mpr (by linarith)

/-- First part of Remark 2 (`lyapunovworkarxiv.tex`, line 1052): if $X \subseteq \mathbb{R}^d$ is
closed and nonempty and every $x \in X$ lies strictly inside the open ball $B(0, c)$ (the domain
of $\alpha \in \mathcal{K}$ on $[0, c)$), then $X$ is compact and attains $\sup_{x \in X} \|x\| <
c$ at some $\overline{x} \in X$. -/
theorem closed_norm_lt_sup_lt {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : IsClosed X) (hne : X.Nonempty) {c : ℝ}
    (hlt : ∀ x ∈ X, (‖x‖ : EReal) < (c : EReal)) :
    IsCompact X ∧
      ∃ x_bar ∈ X, (∀ x ∈ X, ‖x‖ ≤ ‖x_bar‖) ∧
        stateSupOn (fun x ↦ ‖x‖) X = ‖x_bar‖ ∧ ‖x_bar‖ < c := by
  have hX_cpt : IsCompact X :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) c).of_isClosed_subset hclosed fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (EReal.coe_lt_coe_iff.mp (hlt x hx)).le
  obtain ⟨x_bar, hx_bar_mem, hx_bar_max⟩ :=
    hX_cpt.exists_isMaxOn hne continuous_norm.continuousOn
  have hsup : stateSupOn (fun x ↦ ‖x‖) X = ‖x_bar‖ := by
    rw [stateSupOn_apply]
    refine le_antisymm (csSup_le (hne.image _) fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hx_bar_max hx) ?_
    exact le_csSup ⟨‖x_bar‖, fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hx_bar_max hx⟩ ⟨x_bar, hx_bar_mem, rfl⟩
  exact ⟨hX_cpt, x_bar, hx_bar_mem, hx_bar_max, hsup,
    EReal.coe_lt_coe_iff.mp (hlt x_bar hx_bar_mem)⟩

private lemma norm_euclid_single_zero {d : ℕ} [NeZero d] :
    ‖(WithLp.toLp 2 (fun i : Fin d ↦
        if i = (⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ : Fin d) then (1 : ℝ) else 0) :
      EuclideanSpace ℝ (Fin d))‖ = 1 := by
  let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  let e₀ : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i : Fin d ↦ if i = i₀ then (1 : ℝ) else 0)
  have hsq : ‖e₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsum : ∑ i : Fin d, (e₀ i) ^ 2 = (e₀ i₀) ^ 2 := by
      refine Finset.sum_eq_single i₀ (fun b _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i₀) h)
      simp [e₀, hne]
    rw [hsum]
    simp [e₀]
  nlinarith [norm_nonneg e₀]

/-- Second part of Remark 2 (`lyapunovworkarxiv.tex`, line 1052): on the non-closed open ball
$Y = \{y \in \mathbb{R}^d \mid \|y\| < c\}$ (`d ≥ 1`, `c > 0`), `barrierKDom c` is defined on all
$\{\|y\| \mid y \in Y\}$, yet `Y` is not closed (`Y ∉ stableSets F` for any `F`) and
$\sup_{y \in Y} \|y\| = c$ lies outside the domain $[0, c)$ of `barrierKDom c`. -/
theorem openBall_norm_sup_eq_endpoint {d : ℕ} [NeZero d] {c : ℝ} (hc : 0 < c)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    let Y : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 c
    ODE.IsClassKOn (barrierKDom c) (c : EReal) ∧
      (∀ y ∈ Y, (‖y‖ : EReal) < (c : EReal)) ∧
      ¬ IsClosed Y ∧
      Y ∉ stableSets F ∧
      stateSupOn (fun y ↦ ‖y‖) Y = c ∧
      ¬ ((stateSupOn (fun y ↦ ‖y‖) Y : EReal) < (c : EReal)) := by
  intro Y
  let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  let e₀ : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i : Fin d ↦ if i = i₀ then (1 : ℝ) else 0)
  have he₀ : ‖e₀‖ = 1 := norm_euclid_single_zero
  have hnotclosed : ¬ IsClosed Y := by
    intro hcl
    let seq : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦ (c * (1 - 1 / ((n : ℝ) + 2))) • e₀
    have hmem : ∀ n : ℕ, seq n ∈ Y := fun n ↦ by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg, he₀, mul_one]
      · have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hlt : 1 - 1 / ((n : ℝ) + 2) < 1 := by linarith [one_div_pos.mpr hpos]
        exact (mul_lt_iff_lt_one_right hc).mpr hlt
      · refine mul_nonneg hc.le (sub_nonneg.mpr ?_)
        exact div_le_one_of_le₀ (by linarith) (by positivity)
    have htend : Filter.Tendsto seq Filter.atTop (𝓝 (c • e₀)) := by
      have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hsub : Filter.Tendsto (fun n : ℕ ↦ c * (1 - 1 / ((n : ℝ) + 2))) Filter.atTop (𝓝 c) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub hinv).const_mul c
      simpa only [seq] using hsub.smul (tendsto_const_nhds (x := e₀))
    have hlim : c • e₀ ∈ Y := hcl.mem_of_tendsto htend (Filter.Eventually.of_forall hmem)
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hc.le, he₀,
      mul_one] at hlim
    exact lt_irrefl c hlim
  have hsup : stateSupOn (fun y ↦ ‖y‖) Y = c := by
    have hneY : Y.Nonempty := ⟨0, Metric.mem_ball_self hc⟩
    have hbdd : BddAbove ((fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) '' Y) := by
      refine ⟨c, fun _ ⟨y, hy, hy_eq⟩ ↦ ?_⟩
      rw [Metric.mem_ball, dist_zero_right] at hy
      exact hy_eq ▸ hy.le
    rw [stateSupOn_apply]
    refine le_antisymm ?_ ?_
    · refine csSup_le (hneY.image _) fun _ ⟨y, hy, hy_eq⟩ ↦ ?_
      rw [Metric.mem_ball, dist_zero_right] at hy
      exact hy_eq ▸ hy.le
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      rcases lt_or_ge c ε with hce | hce
      · have h0_mem : (0 : ℝ) ∈ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) '' Y :=
          ⟨0, Metric.mem_ball_self hc, norm_zero⟩
        have h0_le : (0 : ℝ) ≤ sSup ((fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) '' Y) :=
          le_csSup hbdd h0_mem
        linarith
      · let r : ℝ := c - ε / 2
        have hr_pos : 0 < r := by dsimp [r]; linarith
        have hr_lt : r < c := by dsimp [r]; linarith
        let yr : EuclideanSpace ℝ (Fin d) := r • e₀
        have hyr_norm : ‖yr‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hr_pos.le, he₀, mul_one]
        have hyr_mem : yr ∈ Y := by
          rw [Metric.mem_ball, dist_zero_right, hyr_norm]; exact hr_lt
        have hle : r ≤ sSup ((fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) '' Y) :=
          hyr_norm ▸ le_csSup hbdd ⟨yr, hyr_mem, rfl⟩
        dsimp only [r] at hle
        linarith
  refine ⟨barrierKDom_isClassKOn hc, fun y hy ↦ ?_, hnotclosed, fun hs ↦ ?_, hsup, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right] at hy
    exact EReal.coe_lt_coe_iff.mpr hy
  · exact hnotclosed (mem_stableSets_iff.mp hs).1
  · rw [hsup, EReal.coe_lt_coe_iff]
    exact lt_irrefl c

end Remark2Closedness

end Papers.arxiv_2509_24689
