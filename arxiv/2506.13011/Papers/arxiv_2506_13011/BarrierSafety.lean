module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erfan Shakhesi, Alexander Katriniok, W. P.
   M. H. Heemels, "Counterexample-Guided Synthesis of Robust Discrete-Time Control Barrier
   Functions", arXiv:2506.13011 (v1), https://arxiv.org/abs/2506.13011, DOI:
   https://doi.org/10.1109/LCSYS.2025.3578971. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13011.Defs

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.OrderClosed

/-!
# Sufficient R-DTCBF Safety, Online Control Synthesis, and Synthesis Problem

This module formalizes the foundational safety and controller synthesis guarantees for robust
discrete-time control barrier functions (R-DTCBFs):
1. **Sufficient R-DTCBF condition** (`rdtcbf_of_lipschitzOn_fattening`,
   `rdtcbf_of_lipschitzWith`, `sufficient_rdtcbf_safety`): if $h$ is $L_h$-Lipschitz on the
   $w_{\max}$-fattening of its zero-superlevel set $\mathcal{C}$ and satisfies
   $\mathcal{H}(x, u) \ge L_h w_{\max}$ on $\mathcal{C}$, then $(h, \gamma)$ is an R-DTCBF pair,
   $\mathcal{C}$ is robust controlled invariant, and the system is $(\mathcal{S}, \mathcal{C})$-safe
   whenever $\mathcal{C} \subseteq \mathcal{S}$.
2. **Online safe controller synthesis** (`safeOnlineControl_feasible_nonempty`,
   `safeOnlineControl_exists`, `safeOnlineControl_guarantees_invariance`,
   `onlineControl_policy_robustlySafe`): feasibility, existence of an optimal safe control input
   over compact admissible sets $\mathbb{U}$, single-step invariance, and closed-loop trajectory
   safety.
3. **Synthesis problem soundness** (`validSynthesisSolution_isRDTCBF`,
   `validSynthesisSolution_isRobustlySafe`): any valid solution to the R-DTCBF synthesis problem
   certifies $(\mathcal{S}, \mathcal{C})$-robust safety.

## Source correspondence
- `Sections/Definition-DTCBFs.tex:47-73` (`lemma:sufficient-RDTCBF`, `eq:DTCBF-constraint`,
  `eq:DTCBF-proof-1`): nominal R-DTCBF margin sufficiency, robust controlled invariance of
  $\mathcal{C}$, and $(\mathcal{S}, \mathcal{C})$-safety (with Lipschitz domain
  `fattening (zeroSuperlevelSet h) w_max`, which is sharp without continuity outside
  $\mathcal{C}$, whereas for continuous $h$ with $L_h w_{\max} > 0$ Lipschitzness on
  $\mathcal{C}$ alone suffices via an intermediate-value argument).
- `Sections/Definition-DTCBFs.tex:75-81` (`eq:online-optimization`,
  `eq:online-optimization-const`): minimum-deviation online safe controller synthesis and
  closed-loop safety.
- `Sections/Definition-DTCBFs.tex:86-94` (`problem:synthesis`, `condition:DCBF-constraint`,
  `condition:safety`): synthesis problem specification and safety implication.
-/

public section

namespace Papers.arxiv_2506_13011

open Filter Set
open scoped NNReal

/-! ### Sufficient R-DTCBF Conditions and Robust Safety -/

/-- If $\gamma \in \mathcal{K}_\infty^{\le \mathrm{id}}$, $L_h, w_{\max} \ge 0$,
$x \in \mathcal{C}$, and $\mathcal{H}(x, u) \ge L_h w_{\max}$, then $h(x) - \gamma(h(x)) \ge 0$
and the nominal next state $f(x, u)$ lies in $\mathcal{C}$. -/
theorem nextState_mem_zeroSuperlevelSet_of_operator {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {γ : ℝ → ℝ}
    {L_h w_max : ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin m)}
    (hγ : IsClassKInftyLeId γ)
    (hL : 0 ≤ L_h)
    (hw_max : 0 ≤ w_max)
    (hx : x ∈ zeroSuperlevelSet h)
    (hop : L_h * w_max ≤ rdtcbfOperator f h γ x u) :
    0 ≤ h x - γ (h x) ∧ f (x, u) ∈ zeroSuperlevelSet h := by
  have hhx : 0 ≤ h x := mem_zeroSuperlevelSet.mp hx
  have hγ_le : γ (h x) ≤ h x := hγ.le_self hhx
  have hdiff : 0 ≤ h x - γ (h x) := sub_nonneg.mpr hγ_le
  have hmargin : 0 ≤ L_h * w_max := mul_nonneg hL hw_max
  rw [rdtcbfOperator_def] at hop
  refine ⟨hdiff, mem_zeroSuperlevelSet.mpr ?_⟩
  linarith

/-- Any R-DTCBF pair $(h, \gamma)$ makes the zero-superlevel set $\mathcal{C}$ robust controlled
invariant. -/
theorem robustControlledInvariant_of_rdtcbfFor {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {W : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {γ : ℝ → ℝ}
    (hbf : IsRDTCBFFor f U W h γ) :
    IsRobustControlledInvariant f U W (zeroSuperlevelSet h) := by
  rcases hbf with ⟨hγ, hcond⟩
  intro x hx
  have hhx : 0 ≤ h x := mem_zeroSuperlevelSet.mp hx
  have hγ_le : γ (h x) ≤ h x := hγ.le_self hhx
  rcases hcond x hx with ⟨u, huU, huW⟩
  refine ⟨u, huU, fun w hw ↦ mem_zeroSuperlevelSet.mpr ?_⟩
  have hstep := huW w hw
  linarith

/-- If $h$ is an R-DTCBF, its zero-superlevel set $\mathcal{C}$ is robust controlled invariant. -/
theorem robustControlledInvariant_of_rdtcbf {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {W : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hbf : IsRDTCBF f U W h) :
    IsRobustControlledInvariant f U W (zeroSuperlevelSet h) := by
  rcases hbf with ⟨γ, hγ⟩
  exact robustControlledInvariant_of_rdtcbfFor hγ

/-- Sufficient R-DTCBF condition (repaired version of Lemma 1, using the $w_{\max}$-fattening
domain, which is sharp without continuity outside $\mathcal{C}$, whereas for continuous $h$ with
$L_h w_{\max} > 0$ Lipschitzness on $\mathcal{C}$ alone suffices via an intermediate-value
argument): if $\mathbb{W}$ is bounded by $w_{\max}$, $\gamma \in \mathcal{K}_\infty^{\le
\mathrm{id}}$,
$h$ is $L_h$-Lipschitz on the $w_{\max}$-fattening of $\mathcal{C}$, and for every
$x \in \mathcal{C}$ there exists $u \in \mathbb{U}$ with $\mathcal{H}(x, u) \ge L_h w_{\max}$,
then $(h, \gamma)$ is an R-DTCBF pair and $\mathcal{C}$ is robust controlled invariant. -/
theorem rdtcbf_of_lipschitzOn_fattening {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {W : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {γ : ℝ → ℝ}
    {L_h w_max : ℝ}
    (hW : IsBoundedDisturbanceSet W w_max)
    (hγ : IsClassKInftyLeId γ)
    (hlip : IsLipschitzOnReal L_h h (fattening (zeroSuperlevelSet h) w_max))
    (hop : ∀ x ∈ zeroSuperlevelSet h, ∃ u ∈ U, L_h * w_max ≤ rdtcbfOperator f h γ x u) :
    IsRDTCBFFor f U W h γ ∧ IsRobustControlledInvariant f U W (zeroSuperlevelSet h) := by
  rcases (isBoundedDisturbanceSet_def W w_max).mp hW with ⟨hw_max, hw_norm⟩
  rcases (isLipschitzOnReal_iff_lipschitzOnWith L_h h _).mp hlip with ⟨hL, hlipW⟩
  have hrdtcbf : IsRDTCBFFor f U W h γ := by
    refine ⟨hγ, fun x hx ↦ ?_⟩
    rcases hop x hx with ⟨u, huU, hxu⟩
    have ⟨_, hfu_mem⟩ := nextState_mem_zeroSuperlevelSet_of_operator hγ hL hw_max hx hxu
    have hfu_fat : f (x, u) ∈ fattening (zeroSuperlevelSet h) w_max :=
      subset_fattening hw_max hfu_mem
    refine ⟨u, huU, fun w hw ↦ ?_⟩
    have hfuw_fat : f (x, u) + w ∈ fattening (zeroSuperlevelSet h) w_max :=
      mem_fattening.mpr ⟨f (x, u), hfu_mem, by simpa using hw_norm w hw⟩
    have hdist := lipschitzOnWith_iff_dist_le_mul.mp hlipW _ hfu_fat _ hfuw_fat
    rw [Real.dist_eq, dist_eq_norm] at hdist
    have hsub_norm : ‖f (x, u) - (f (x, u) + w)‖ = ‖w‖ := by
      rw [sub_add_cancel_left, norm_neg]
    rw [hsub_norm] at hdist
    have hmul_le : L_h * ‖w‖ ≤ L_h * w_max := mul_le_mul_of_nonneg_left (hw_norm w hw) hL
    have habs_le : h (f (x, u)) - h (f (x, u) + w) ≤ L_h * w_max :=
      (le_abs_self _).trans (hdist.trans hmul_le)
    rw [rdtcbfOperator_def] at hxu
    linarith
  exact ⟨hrdtcbf, robustControlledInvariant_of_rdtcbfFor hrdtcbf⟩

/-- Global Lipschitz corollary of the sufficient R-DTCBF condition: if $h$ is globally
$K$-Lipschitz on $\mathbb{R}^n$ and $\mathcal{H}(x, u) \ge K w_{\max}$ holds on $\mathcal{C}$,
then $(h, \gamma)$ is an R-DTCBF pair and $\mathcal{C}$ is robust controlled invariant. -/
theorem rdtcbf_of_lipschitzWith {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {W : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {γ : ℝ → ℝ}
    {K : ℝ≥0}
    {w_max : ℝ}
    (hW : IsBoundedDisturbanceSet W w_max)
    (hγ : IsClassKInftyLeId γ)
    (hlip : LipschitzWith K h)
    (hop : ∀ x ∈ zeroSuperlevelSet h, ∃ u ∈ U, (K : ℝ) * w_max ≤ rdtcbfOperator f h γ x u) :
    IsRDTCBFFor f U W h γ ∧ IsRobustControlledInvariant f U W (zeroSuperlevelSet h) := by
  have hlip_fat : IsLipschitzOnReal (K : ℝ) h (fattening (zeroSuperlevelSet h) w_max) :=
    (isLipschitzOnReal_iff_lipschitzOnWith (K : ℝ) h _).mpr ⟨K.coe_nonneg, hlip.lipschitzOnWith⟩
  exact rdtcbf_of_lipschitzOn_fattening hW hγ hlip_fat hop

/-- Any robust controlled invariant subset $\mathcal{C} \subseteq \mathcal{S}$ yields
$(\mathcal{S}, \mathcal{C})$-robust safety when $\mathbb{U}$ is nonempty. -/
theorem robustlySafe_of_robustControlledInvariant {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {W : Set (EuclideanSpace ℝ (Fin n))}
    {S C : Set (EuclideanSpace ℝ (Fin n))}
    (hU : U.Nonempty)
    (hinv : IsRobustControlledInvariant f U W C)
    (hsub : C ⊆ S) :
    IsRobustlySafe f U W S C := by
  classical
  let μ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
    fun x ↦ if hx : x ∈ C then (hinv x hx).choose else hU.some
  refine ⟨μ, fun x hxS ↦ ?_, fun x₀ w hx₀ hw t ↦ ?_⟩
  · by_cases hxC : x ∈ C
    · simp only [μ, hxC, ↓reduceDIte]
      exact (hinv x hxC).choose_spec.1
    · simp only [μ, hxC, ↓reduceDIte]
      exact hU.some_mem
  · have htrajC : ∀ k : ℕ, closedLoopTraj f μ x₀ w k ∈ C := by
      intro k
      induction k with
      | zero => exact hx₀
      | succ k ih =>
        rw [closedLoopTraj_succ]
        have hstep := (hinv (closedLoopTraj f μ x₀ w k) ih).choose_spec.2 (w k) (hw k)
        simpa only [μ, ih, ↓reduceDIte] using hstep
    exact hsub (htrajC t)

/-- Full conclusion of Lemma 1 (`lemma:sufficient-RDTCBF`): under Lipschitz continuity of $h$ on
the $w_{\max}$-fattening of $\mathcal{C}$ and the nominal margin condition
$\mathcal{H}(x, u) \ge L_h w_{\max}$, $(h, \gamma)$ is an R-DTCBF pair, $\mathcal{C}$ is robust
controlled invariant, and $\mathcal{C} \subseteq \mathcal{S}$ implies
$(\mathcal{S}, \mathcal{C})$-safety. -/
theorem sufficient_rdtcbf_safety {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {W : Set (EuclideanSpace ℝ (Fin n))}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {γ : ℝ → ℝ}
    {L_h w_max : ℝ}
    (hU : U.Nonempty)
    (hW : IsBoundedDisturbanceSet W w_max)
    (hγ : IsClassKInftyLeId γ)
    (hlip : IsLipschitzOnReal L_h h (fattening (zeroSuperlevelSet h) w_max))
    (hop : ∀ x ∈ zeroSuperlevelSet h, ∃ u ∈ U, L_h * w_max ≤ rdtcbfOperator f h γ x u) :
    IsRDTCBFFor f U W h γ ∧
      IsRobustControlledInvariant f U W (zeroSuperlevelSet h) ∧
      (zeroSuperlevelSet h ⊆ S → IsRobustlySafe f U W S (zeroSuperlevelSet h)) := by
  rcases rdtcbf_of_lipschitzOn_fattening hW hγ hlip hop with ⟨hrdtcbf, hinv⟩
  exact ⟨hrdtcbf, hinv, fun hsub ↦ robustlySafe_of_robustControlledInvariant hU hinv hsub⟩

/-! ### Online Safe Controller Synthesis -/

/-- Nonemptiness of the feasible control set $\{u \in \mathbb{U} \mid \mathcal{H}(x, u) \ge
L_h w_{\max}\}$ at $x \in \mathcal{C}$. -/
theorem safeOnlineControl_feasible_nonempty {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {γ : ℝ → ℝ}
    {L_h w_max : ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (_hx : x ∈ zeroSuperlevelSet h)
    (hfeas : ∃ u ∈ U, L_h * w_max ≤ rdtcbfOperator f h γ x u) :
    {u ∈ U | L_h * w_max ≤ rdtcbfOperator f h γ x u}.Nonempty := by
  rcases hfeas with ⟨u, huU, hop⟩
  exact ⟨u, huU, hop⟩

/-- Existence of an optimal solution to the online safe controller synthesis problem whenever
$\mathbb{U}$ is compact, $u \mapsto h(f(x, u))$ is continuous on $\mathbb{U}$, and the feasible
set is nonempty. -/
theorem safeOnlineControl_exists {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {γ : ℝ → ℝ}
    {L_h w_max : ℝ}
    (π_nom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n))
    (hU_comp : IsCompact U)
    (hcont : ContinuousOn (fun u ↦ h (f (x, u))) U)
    (hfeas : {u ∈ U | L_h * w_max ≤ rdtcbfOperator f h γ x u}.Nonempty) :
    ∃ u, IsSafeOnlineControl f h γ L_h w_max U π_nom x u := by
  let F : Set (EuclideanSpace ℝ (Fin m)) :=
    {u ∈ U | L_h * w_max ≤ rdtcbfOperator f h γ x u}
  have hop_cont : ContinuousOn (fun u ↦ rdtcbfOperator f h γ x u) U := by
    have heq : (fun u ↦ rdtcbfOperator f h γ x u) = fun u ↦ h (f (x, u)) - h x + γ (h x) := by
      funext u
      exact rdtcbfOperator_def f h γ x u
    rw [heq]
    exact (hcont.sub continuousOn_const).add continuousOn_const
  have hF_closed : IsClosed F := by
    have heq : F = U ∩ (fun u ↦ rdtcbfOperator f h γ x u) ⁻¹' Ici (L_h * w_max) := by
      ext u
      simp [F]
    rw [heq]
    exact hop_cont.preimage_isClosed_of_isClosed hU_comp.isClosed isClosed_Ici
  have hF_comp : IsCompact F :=
    hU_comp.of_isClosed_subset hF_closed fun _ hu ↦ hu.1
  have hobj_cont : ContinuousOn (fun u ↦ ‖u - π_nom x‖ ^ 2) F :=
    ((continuous_id.sub continuous_const).norm.pow 2).continuousOn
  rcases hF_comp.exists_isMinOn hfeas hobj_cont with ⟨u, huF, hmin⟩
  refine ⟨u, huF.1, huF.2, fun v hvU hvop ↦ ?_⟩
  exact hmin ⟨hvU, hvop⟩

/-- Any control input $u$ solving the online safe controller optimization at $x \in \mathcal{C}$ is
admissible ($u \in \mathbb{U}$) and keeps $f(x, u) + w \in \mathcal{C}$ for every disturbance
$w \in \mathbb{W}$. -/
theorem safeOnlineControl_guarantees_invariance {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {W : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {γ : ℝ → ℝ}
    {L_h w_max : ℝ}
    {π_nom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin m)}
    (hW : IsBoundedDisturbanceSet W w_max)
    (hγ : IsClassKInftyLeId γ)
    (hlip : IsLipschitzOnReal L_h h (fattening (zeroSuperlevelSet h) w_max))
    (hx : x ∈ zeroSuperlevelSet h)
    (hctrl : IsSafeOnlineControl f h γ L_h w_max U π_nom x u) :
    u ∈ U ∧ ∀ w ∈ W, f (x, u) + w ∈ zeroSuperlevelSet h := by
  rcases hctrl with ⟨huU, hop, _⟩
  rcases (isBoundedDisturbanceSet_def W w_max).mp hW with ⟨hw_max, hw_norm⟩
  rcases (isLipschitzOnReal_iff_lipschitzOnWith L_h h _).mp hlip with ⟨hL, hlipW⟩
  have ⟨hdiff, hfu_mem⟩ := nextState_mem_zeroSuperlevelSet_of_operator hγ hL hw_max hx hop
  have hfu_fat : f (x, u) ∈ fattening (zeroSuperlevelSet h) w_max :=
    subset_fattening hw_max hfu_mem
  refine ⟨huU, fun w hw ↦ mem_zeroSuperlevelSet.mpr ?_⟩
  have hfuw_fat : f (x, u) + w ∈ fattening (zeroSuperlevelSet h) w_max :=
    mem_fattening.mpr ⟨f (x, u), hfu_mem, by simpa using hw_norm w hw⟩
  have hdist := lipschitzOnWith_iff_dist_le_mul.mp hlipW _ hfu_fat _ hfuw_fat
  rw [Real.dist_eq, dist_eq_norm] at hdist
  have hsub_norm : ‖f (x, u) - (f (x, u) + w)‖ = ‖w‖ := by
    rw [sub_add_cancel_left, norm_neg]
  rw [hsub_norm] at hdist
  have hmul_le : L_h * ‖w‖ ≤ L_h * w_max := mul_le_mul_of_nonneg_left (hw_norm w hw) hL
  have habs_le : h (f (x, u)) - h (f (x, u) + w) ≤ L_h * w_max :=
    (le_abs_self _).trans (hdist.trans hmul_le)
  rw [rdtcbfOperator_def] at hop
  linarith

/-- Any feedback policy $\pi$ selecting a safe online control on $\mathcal{C}$ keeps all
closed-loop trajectories initialized in $\mathcal{C}$ inside $\mathcal{C}$ (and hence inside
$\mathcal{S}$ whenever $\mathcal{C} \subseteq \mathcal{S}$). -/
theorem onlineControl_policy_robustlySafe {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {W : Set (EuclideanSpace ℝ (Fin n))}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {γ : ℝ → ℝ}
    {L_h w_max : ℝ}
    {π_nom π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hW : IsBoundedDisturbanceSet W w_max)
    (hγ : IsClassKInftyLeId γ)
    (hlip : IsLipschitzOnReal L_h h (fattening (zeroSuperlevelSet h) w_max))
    (hπ : ∀ x ∈ zeroSuperlevelSet h, IsSafeOnlineControl f h γ L_h w_max U π_nom x (π x))
    (hsub : zeroSuperlevelSet h ⊆ S) :
    (∀ x ∈ zeroSuperlevelSet h, π x ∈ U) ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (w : ℕ → EuclideanSpace ℝ (Fin n)),
        x₀ ∈ zeroSuperlevelSet h → (∀ t : ℕ, w t ∈ W) →
          ∀ t : ℕ, closedLoopTraj f π x₀ w t ∈ S := by
  refine ⟨fun x hx ↦ (hπ x hx).1, fun x₀ w hx₀ hw t ↦ ?_⟩
  have htrajC : ∀ k : ℕ, closedLoopTraj f π x₀ w k ∈ zeroSuperlevelSet h := by
    intro k
    induction k with
    | zero => exact hx₀
    | succ k ih =>
      rw [closedLoopTraj_succ]
      exact (safeOnlineControl_guarantees_invariance hW hγ hlip ih
        (hπ (closedLoopTraj f π x₀ w k) ih)).2 (w k) (hw k)
  exact hsub (htrajC t)

/-! ### R-DTCBF Synthesis Problem Soundness -/

/-- Any valid solution $(h, \gamma)$ to the synthesis problem (`problem:synthesis`) is an R-DTCBF
pair for $(f, \mathbb{U}, \mathbb{W})$. -/
theorem validSynthesisSolution_isRDTCBF {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {W : Set (EuclideanSpace ℝ (Fin n))}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {γ : ℝ → ℝ}
    {L_h w_max : ℝ}
    (hW : IsBoundedDisturbanceSet W w_max)
    (hsol : IsValidSynthesisSolution f U w_max S h γ L_h) :
    IsRDTCBFFor f U W h γ := by
  rcases hsol with ⟨hγ, hlip, hop, _⟩
  exact (rdtcbf_of_lipschitzOn_fattening hW hγ hlip hop).1

/-- Any valid solution $(h, \gamma)$ to the synthesis problem (`problem:synthesis`) renders the
system $(\mathcal{S}, \mathcal{C})$-robustly safe when $\mathbb{U}$ is nonempty. -/
theorem validSynthesisSolution_isRobustlySafe {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {W : Set (EuclideanSpace ℝ (Fin n))}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {γ : ℝ → ℝ}
    {L_h w_max : ℝ}
    (hU : U.Nonempty)
    (hW : IsBoundedDisturbanceSet W w_max)
    (hsol : IsValidSynthesisSolution f U w_max S h γ L_h) :
    IsRobustlySafe f U W S (zeroSuperlevelSet h) := by
  rcases hsol with ⟨hγ, hlip, hop, hsub⟩
  exact (sufficient_rdtcbf_safety hU hW hγ hlip hop).2.2 hsub

end Papers.arxiv_2506_13011
