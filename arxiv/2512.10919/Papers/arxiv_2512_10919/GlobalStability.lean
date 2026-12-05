module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexandra Rodkina, "Global
   stabilization of the planar Ricker system with noisy PBC", arXiv:2512.10919,
   https://arxiv.org/abs/2512.10919. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2512_10919.Defs
public import Papers.arxiv_2512_10919.InvariantSet
public import Papers.arxiv_2512_10919.Lyapunov

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.Compact

/-!
# Global Asymptotic Stability of the Controlled Planar Ricker System

Global convergence to the positive coexistence equilibrium $K = (p, q)$ under variable
prediction-based control (PBC) intensities $\alpha_n \in (\underline\alpha, \bar\alpha)$ and
$\beta_n \in (\underline\beta, \bar\beta)$ above the thresholds $\eta_1 = \max\{\tilde\alpha,
\rho_1\}$ and $\eta_2 = \max\{\tilde\beta, \rho_2\}$ for Braverman and Rodkina's study *Global
stabilization of the planar Ricker system with noisy PBC* (`arXiv:2512.10919v1`), proved under
standard Lean axioms.

## Main declarations

* `RickerParams.eta1`, `RickerParams.eta2`: global-stability lower control thresholds
  $\eta_1 = \max\{\tilde\alpha, \rho_1\}$ and $\eta_2 = \max\{\tilde\beta, \rho_2\}$.
* `RickerParams.expBox`, `RickerParams.barM`: compact bounding box
  $[0, e^{r-1}] \times [0, e^{s-1}]$ containing $D_{\alpha,\beta}$ and $D_{\alpha,\beta}(h)$,
  together with the uniform Lyapunov bound $\bar M = \max_{[0, e^{r-1}] \times [0, e^{s-1}]} |V|$.
* `RickerParams.varTrajectory_add`, `RickerParams.stepsBoundDh`, `RickerParams.stepsBound`:
  trajectory semigroup property and explicit uniform step bound $S$ outside $B(K, \delta_0)$.
* `RickerParams.lem_stepsconsta_a`, `RickerParams.lem_stepsconsta_b`,
  `RickerParams.lem_stepsconsta_c` (plus `Dh` and closed-interval `Icc` generalizations):
  finite-time entry into $B(K, \delta_0)$, uniform cardinality bound $< S$ on visits outside
  $B(K, \delta_0)$, and convergence on $D_{\underline\alpha, \underline\beta}$ and
  $D_{\underline\alpha, \underline\beta}(h)$.
* `RickerParams.thm_glstab`, `RickerParams.thm_glstab_Icc`: global asymptotic stability of $K$
  for every strictly positive initial state $u_0 \in (0, \infty)^2$.
* `Papers.arxiv_2512_10919.exists_thm_glstab_witness`: concrete joint non-vacuity witness.

## Source correspondence

Corresponds to Section 4.2.2 and Appendix Section 8.8 of
`Pl_Rick_Dec_9_2025_0213_R1_clean.tex`:
* `\label{def:globeta}`: `RickerParams.eta1`, `RickerParams.eta2`, `RickerParams.expBox`,
  `RickerParams.barM`.
* `\label{def:barunder}`, `\label{def:steps}`:
  `RickerParams.stepsBoundDh`, `RickerParams.stepsBound`.
* `\label{lem:stepsconsta}` (Appendix `\label{subsec:stepsconsta}`):
  `RickerParams.lem_stepsconsta_a`, `RickerParams.lem_stepsconsta_b`,
  `RickerParams.lem_stepsconsta_c`, together with `lem_stepsconsta_Dh_*` and `*_Icc` variants.
* `\label{thm:glstab}`: `RickerParams.thm_glstab`, `RickerParams.thm_glstab_Icc`.
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2512_10919

namespace RickerParams

section ThresholdsAndBox

variable (P : RickerParams)

/-- Combined lower threshold $\eta_1 = \max\{\tilde\alpha, \rho_1\}$ ensuring both positive
invariance of $D_{\underline\alpha, \underline\beta}$ and Lyapunov dissipation in the first
coordinate. -/
noncomputable def eta1 : ℝ := max P.tildeAlpha P.rho1

/-- Definitional equation for `RickerParams.eta1`. -/
theorem eta1_def : P.eta1 = max P.tildeAlpha P.rho1 := by rfl

/-- Lower bound $\tilde\alpha \le \eta_1$. -/
theorem tildeAlpha_le_eta1 : P.tildeAlpha ≤ P.eta1 := le_max_left _ _

/-- Lower bound $\rho_1 \le \eta_1$. -/
theorem rho1_le_eta1 : P.rho1 ≤ P.eta1 := le_max_right _ _

/-- Non-negativity $\eta_1 \ge 0$. -/
theorem eta1_nonneg : 0 ≤ P.eta1 := by
  rw [eta1_def, tildeAlpha_def]
  exact le_trans (le_max_right _ _) (le_max_left _ _)

/-- Sub-unit bound $\eta_1 < 1$ whenever $r > 2$. -/
theorem eta1_lt_one (hr : 2 < P.r) : P.eta1 < 1 :=
  max_lt (P.tildeAlpha_lt_one hr) P.rho1_lt_one

/-- Combined lower threshold $\eta_2 = \max\{\tilde\beta, \rho_2\}$ ensuring both positive
invariance of $D_{\underline\alpha, \underline\beta}$ and Lyapunov dissipation in the second
coordinate. -/
noncomputable def eta2 : ℝ := max P.tildeBeta P.rho2

/-- Definitional equation for `RickerParams.eta2`. -/
theorem eta2_def : P.eta2 = max P.tildeBeta P.rho2 := by rfl

/-- Lower bound $\tilde\beta \le \eta_2$. -/
theorem tildeBeta_le_eta2 : P.tildeBeta ≤ P.eta2 := le_max_left _ _

/-- Lower bound $\rho_2 \le \eta_2$. -/
theorem rho2_le_eta2 : P.rho2 ≤ P.eta2 := le_max_right _ _

/-- Non-negativity $\eta_2 \ge 0$. -/
theorem eta2_nonneg : 0 ≤ P.eta2 := by
  rw [eta2_def, tildeBeta_def]
  exact le_trans (le_max_right _ _) (le_max_left _ _)

/-- Sub-unit bound $\eta_2 < 1$ whenever $s > 2$. -/
theorem eta2_lt_one (hs : 2 < P.s) : P.eta2 < 1 :=
  max_lt (P.tildeBeta_lt_one hs) P.rho2_lt_one

/-- Compact exponential bounding box $[0, e^{r-1}] \times [0, e^{s-1}]$ in `Fin 2 → ℝ`. -/
noncomputable def expBox : Set (Fin 2 → ℝ) :=
  {u | u 0 ∈ Set.Icc 0 (Real.exp (P.r - 1)) ∧ u 1 ∈ Set.Icc 0 (Real.exp (P.s - 1))}

/-- Definitional equation for `RickerParams.expBox`. -/
theorem expBox_def :
    P.expBox =
      {u | u 0 ∈ Set.Icc 0 (Real.exp (P.r - 1)) ∧ u 1 ∈ Set.Icc 0 (Real.exp (P.s - 1))} := by
  rfl

/-- Membership characterization for `RickerParams.expBox`. -/
@[simp]
theorem mem_expBox_iff {u : Fin 2 → ℝ} :
    u ∈ P.expBox ↔
      u 0 ∈ Set.Icc 0 (Real.exp (P.r - 1)) ∧ u 1 ∈ Set.Icc 0 (Real.exp (P.s - 1)) := by
  rfl

/-- Compactness of `RickerParams.expBox`. -/
theorem isCompact_expBox : IsCompact P.expBox := by
  have hpi : P.expBox = Set.pi Set.univ fun i : Fin 2 ↦
      if i = 0 then Set.Icc 0 (Real.exp (P.r - 1)) else Set.Icc 0 (Real.exp (P.s - 1)) := by
    ext u
    simp [Fin.forall_fin_two]
  rw [hpi]
  exact isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc

/-- Nonemptiness of `RickerParams.expBox`. -/
theorem nonempty_expBox : P.expBox.Nonempty :=
  ⟨0, by simp [(Real.exp_pos _).le]⟩

/-- Inclusion $D_{\alpha,\beta}(h) \subseteq [0, e^{r-1}] \times [0, e^{s-1}]$ for
$\alpha \in (\tilde\alpha, 1)$, $\beta \in (\tilde\beta, 1)$, and
$h \in [0, \min\{\underline c_1(\alpha,\beta), \underline c_2(\alpha,\beta)\})$. -/
theorem Dh_subset_expBox_of_mem_Ico (hr : 2 < P.r) (hs : 2 < P.s) {α β h : ℝ}
    (hα : α ∈ Set.Ioo P.tildeAlpha 1) (hβ : β ∈ Set.Ioo P.tildeBeta 1)
    (hh : h ∈ Set.Ico 0 (min (P.underlineC1 α β) (P.underlineC2 α β))) :
    P.Dh α β h ⊆ P.expBox := by
  have hh_lt := lt_min_iff.mp hh.2
  have hα_pos : 0 < α := lt_of_le_of_lt (P.tildeAlpha_mem_Ico hr).1 hα.1
  have hβ_pos : 0 < β := lt_of_le_of_lt (P.tildeBeta_mem_Ico hs).1 hβ.1
  have hH1_lt : P.curlyH1 α < Real.exp (P.r - 1) := by
    rw [curlyH1_apply]
    exact max_lt (P.H1_lt_exp hr ⟨hα_pos, hα.2⟩) (P.r_lt_exp_r_sub_one hr)
  have hH2_lt : P.curlyH2 β < Real.exp (P.s - 1) := by
    rw [curlyH2_apply]
    exact max_lt (P.H2_lt_exp hs ⟨hβ_pos, hβ.2⟩) (P.s_lt_exp_s_sub_one hs)
  intro u hu
  rw [mem_Dh_iff] at hu
  rw [mem_expBox_iff]
  exact ⟨⟨by linarith [hu.1.1, hh_lt.1], le_trans hu.1.2 hH1_lt.le⟩,
    ⟨by linarith [hu.2.1, hh_lt.2], le_trans hu.2.2 hH2_lt.le⟩⟩

/-- Inclusion $D_{\alpha,\beta}(h) \subseteq [0, e^{r-1}] \times [0, e^{s-1}]$ for
$\alpha \in (\tilde\alpha, 1)$, $\beta \in (\tilde\beta, 1)$, and
$h \in (0, \min\{\underline c_1(\alpha,\beta), \underline c_2(\alpha,\beta)\})$. -/
theorem Dh_subset_expBox (hr : 2 < P.r) (hs : 2 < P.s) {α β h : ℝ}
    (hα : α ∈ Set.Ioo P.tildeAlpha 1) (hβ : β ∈ Set.Ioo P.tildeBeta 1)
    (hh : h ∈ Set.Ioo 0 (min (P.underlineC1 α β) (P.underlineC2 α β))) :
    P.Dh α β h ⊆ P.expBox :=
  P.Dh_subset_expBox_of_mem_Ico hr hs hα hβ ⟨hh.1.le, hh.2⟩

/-- Inclusion $D_{\alpha,\beta} \subseteq [0, e^{r-1}] \times [0, e^{s-1}]$ for
$\alpha \in (\tilde\alpha, 1)$ and $\beta \in (\tilde\beta, 1)$. -/
theorem D_subset_expBox (hr : 2 < P.r) (hs : 2 < P.s) {α β : ℝ}
    (hα : α ∈ Set.Ioo P.tildeAlpha 1) (hβ : β ∈ Set.Ioo P.tildeBeta 1) :
    P.D α β ⊆ P.expBox := by
  rw [← P.Dh_zero α β]
  exact P.Dh_subset_expBox_of_mem_Ico hr hs hα hβ
    ⟨le_rfl, lt_min (P.underlineC1_pos hr hs hα hβ) (P.underlineC2_pos hr hs hα hβ)⟩

/-- Uniform Lyapunov magnitude bound $\bar M = \max\{|V(u)| : u \in [0, e^{r-1}] \times
[0, e^{s-1}]\}$. -/
noncomputable def barM : ℝ :=
  sSup ((fun u : Fin 2 → ℝ ↦ |P.lyapV u|) '' P.expBox)

/-- Definitional equation for `RickerParams.barM`. -/
theorem barM_def :
    P.barM = sSup ((fun u : Fin 2 → ℝ ↦ |P.lyapV u|) '' P.expBox) := by rfl

/-- Pointwise bound $|V(u)| \le \bar M$ on `RickerParams.expBox`. -/
theorem abs_lyapV_le_barM {u : Fin 2 → ℝ} (hu : u ∈ P.expBox) : |P.lyapV u| ≤ P.barM := by
  rw [barM_def]
  have hcont : Continuous fun v : Fin 2 → ℝ ↦ |P.lyapV v| := P.lyapV_continuous.abs
  exact le_csSup (P.isCompact_expBox.image hcont).bddAbove ⟨u, hu, rfl⟩

/-- Strict positivity $\bar M > 0$, witnessed at $(r, 0) \in [0, e^{r-1}] \times [0, e^{s-1}]$
where $|V(r, 0)| = b r^2 > 0$. -/
theorem barM_pos : 0 < P.barM := by
  have hr_exp : P.r ≤ Real.exp (P.r - 1) := by linarith [Real.add_one_le_exp (P.r - 1)]
  have hmem : (![P.r, 0] : Fin 2 → ℝ) ∈ P.expBox := by
    rw [mem_expBox_iff]
    exact ⟨⟨P.r_pos.le, hr_exp⟩, ⟨le_rfl, (Real.exp_pos _).le⟩⟩
  have hval : |P.lyapV ![P.r, 0]| = P.b * P.r ^ 2 := by
    rw [lyapV_def]
    have hx : (![P.r, 0] : Fin 2 → ℝ) 0 = P.r := rfl
    have hy : (![P.r, 0] : Fin 2 → ℝ) 1 = 0 := rfl
    rw [hx, hy]
    have hcalc : P.b * P.r ^ 2 + P.a * 0 ^ 2 + 2 * P.a * P.b * P.r * 0 -
        2 * P.r * P.b * P.r - 2 * P.s * P.a * 0 = -(P.b * P.r ^ 2) := by ring
    rw [hcalc, abs_neg, abs_of_pos (mul_pos P.b_pos (sq_pos_of_pos P.r_pos))]
  have hpos : 0 < |P.lyapV ![P.r, 0]| := by
    rw [hval]
    exact mul_pos P.b_pos (sq_pos_of_pos P.r_pos)
  exact lt_of_lt_of_le hpos (P.abs_lyapV_le_barM hmem)

end ThresholdsAndBox

section StepBoundsAndStepsLemma

variable (P : RickerParams)

/-- Semigroup / time-shift identity for non-autonomous variable-control trajectories. -/
theorem varTrajectory_add (α β : ℕ → ℝ) (u₀ : Fin 2 → ℝ) (m n : ℕ) :
    P.varTrajectory α β u₀ (m + n) =
      P.varTrajectory (fun k ↦ α (m + k)) (fun k ↦ β (m + k)) (P.varTrajectory α β u₀ m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, varTrajectory_succ, varTrajectory_succ, ih, Nat.add_assoc]

/-- Step-count upper bound $S$ for exiting the complement of $B(K, \delta_0)$ from
$D_{\underline\alpha, \underline\beta}(h)$. -/
noncomputable def stepsBoundDh (δ₀ α_under β_under α_bar β_bar h : ℝ) : ℕ :=
  let c := min (P.underlineC1 α_under β_under) (P.underlineC2 α_under β_under) - h
  let ψ₀ := P.underlinePsi α_bar β_bar (P.rho0 δ₀ / 2)
  Nat.floor (2 * P.barM / (min P.b P.a * c * ψ₀)) + 1

/-- Definitional equation for `RickerParams.stepsBoundDh`. -/
theorem stepsBoundDh_def (δ₀ α_under β_under α_bar β_bar h : ℝ) :
    P.stepsBoundDh δ₀ α_under β_under α_bar β_bar h =
      Nat.floor (2 * P.barM /
        (min P.b P.a *
          (min (P.underlineC1 α_under β_under) (P.underlineC2 α_under β_under) - h) *
          P.underlinePsi α_bar β_bar (P.rho0 δ₀ / 2))) + 1 := by rfl

/-- Strict positivity of `RickerParams.stepsBoundDh`. -/
theorem stepsBoundDh_pos (δ₀ α_under β_under α_bar β_bar h : ℝ) :
    0 < P.stepsBoundDh δ₀ α_under β_under α_bar β_bar h :=
  Nat.succ_pos _

/-- Step-count upper bound $S$ for exiting the complement of $B(K, \delta_0)$ from
$D_{\underline\alpha, \underline\beta}$. -/
noncomputable def stepsBound (δ₀ α_under β_under α_bar β_bar : ℝ) : ℕ :=
  P.stepsBoundDh δ₀ α_under β_under α_bar β_bar 0

/-- Definitional equation for `RickerParams.stepsBound` in terms of `stepsBoundDh`. -/
theorem stepsBound_def (δ₀ α_under β_under α_bar β_bar : ℝ) :
    P.stepsBound δ₀ α_under β_under α_bar β_bar =
      P.stepsBoundDh δ₀ α_under β_under α_bar β_bar 0 := by rfl

/-- Explicit floor formula for `RickerParams.stepsBound`. -/
theorem stepsBound_eq (δ₀ α_under β_under α_bar β_bar : ℝ) :
    P.stepsBound δ₀ α_under β_under α_bar β_bar =
      Nat.floor (2 * P.barM /
        (min P.b P.a *
          min (P.underlineC1 α_under β_under) (P.underlineC2 α_under β_under) *
          P.underlinePsi α_bar β_bar (P.rho0 δ₀ / 2))) + 1 := by
  rw [stepsBound_def, stepsBoundDh_def, sub_zero]

/-- Strict positivity of `RickerParams.stepsBound`. -/
theorem stepsBound_pos (δ₀ α_under β_under α_bar β_bar : ℝ) :
    0 < P.stepsBound δ₀ α_under β_under α_bar β_bar :=
  Nat.succ_pos _

private theorem pbcMap_mem_Dh_of_Ico (hr : 2 < P.r) (hs : 2 < P.s)
    {α_under β_under α_bar β_bar h α' β' : ℝ}
    (hα_u : α_under ∈ Set.Ioo P.tildeAlpha 1) (hβ_u : β_under ∈ Set.Ioo P.tildeBeta 1)
    (hα_b : α_bar < 1) (hβ_b : β_bar < 1)
    (hh : h ∈ Set.Ico 0 (min (P.underlineC1 α_under β_under) (P.underlineC2 α_under β_under)))
    (hα' : α' ∈ Set.Icc α_under α_bar) (hβ' : β' ∈ Set.Icc β_under β_bar)
    {u : Fin 2 → ℝ} (hu : u ∈ P.Dh α_under β_under h) :
    P.pbcMap α' β' u ∈ P.Dh α_under β_under h := by
  have hmaps := P.lem_alphainvar_b hr hs hα_u.1 hα'.1 (lt_of_le_of_lt hα'.2 hα_b)
    hβ_u.1 hβ'.1 (lt_of_le_of_lt hβ'.2 hβ_b)
  rcases eq_or_lt_of_le hh.1 with rfl | hh_pos
  · rw [Dh_zero] at hu ⊢
    exact hmaps.1 hu
  · exact hmaps.2 ⟨hh_pos, hh.2⟩ hu

private theorem varTrajectory_mem_Dh_fin (hr : 2 < P.r) (hs : 2 < P.s)
    {α_under β_under α_bar β_bar h : ℝ}
    (hα_u : α_under ∈ Set.Ioo P.tildeAlpha 1) (hβ_u : β_under ∈ Set.Ioo P.tildeBeta 1)
    (hα_b : α_bar < 1) (hβ_b : β_bar < 1)
    (hh : h ∈ Set.Ico 0 (min (P.underlineC1 α_under β_under) (P.underlineC2 α_under β_under)))
    {N : ℕ} {α β : ℕ → ℝ}
    (hα : ∀ n < N, α (n + 1) ∈ Set.Icc α_under α_bar)
    (hβ : ∀ n < N, β (n + 1) ∈ Set.Icc β_under β_bar)
    {u₀ : Fin 2 → ℝ} (hu₀ : u₀ ∈ P.Dh α_under β_under h) :
    ∀ n ≤ N, P.varTrajectory α β u₀ n ∈ P.Dh α_under β_under h := by
  intro n hn
  induction n with
  | zero => exact hu₀
  | succ n ih =>
    rw [varTrajectory_succ]
    exact P.pbcMap_mem_Dh_of_Ico hr hs hα_u hβ_u hα_b hβ_b hh
      (hα n hn) (hβ n hn) (ih (Nat.le_of_succ_le hn))

private theorem deltaLyapV_le_neg_step
    {δ₀ α_under β_under α_bar β_bar h α' β' : ℝ}
    (hα_bar : α_bar ∈ Set.Ioo P.eta1 1) (hβ_bar : β_bar ∈ Set.Ioo P.eta2 1)
    (hα_under : α_under ∈ Set.Ioo P.eta1 α_bar) (hβ_under : β_under ∈ Set.Ioo P.eta2 β_bar)
    (hh : h ∈ Set.Ico 0 (min (P.underlineC1 α_under β_under) (P.underlineC2 α_under β_under)))
    (hδ₀ : 0 < δ₀)
    (hα' : α' ∈ Set.Icc α_under α_bar) (hβ' : β' ∈ Set.Icc β_under β_bar)
    {u : Fin 2 → ℝ} (hu : u ∈ P.Dh α_under β_under h)
    (hdist : δ₀ ≤ ‖WithLp.toLp 2 (u - P.equilibrium)‖) :
    P.deltaLyapV α' β' u ≤
      -(min P.b P.a *
        (min (P.underlineC1 α_under β_under) (P.underlineC2 α_under β_under) - h) *
        P.underlinePsi α_bar β_bar (P.rho0 δ₀ / 2)) := by
  let c := min (P.underlineC1 α_under β_under) (P.underlineC2 α_under β_under) - h
  let ψ₀ := P.underlinePsi α_bar β_bar (P.rho0 δ₀ / 2)
  have hc_pos : 0 < c := sub_pos.mpr hh.2
  have hρ0_pos : 0 < P.rho0 δ₀ / 2 := half_pos (P.rho0_pos hδ₀)
  have hα_bar_rho : α_bar ∈ Set.Ioo P.rho1 1 :=
    ⟨lt_of_le_of_lt P.rho1_le_eta1 hα_bar.1, hα_bar.2⟩
  have hβ_bar_rho : β_bar ∈ Set.Ioo P.rho2 1 :=
    ⟨lt_of_le_of_lt P.rho2_le_eta2 hβ_bar.1, hβ_bar.2⟩
  have hψ₀_pos : 0 < ψ₀ := P.underlinePsi_pos hα_bar_rho hβ_bar_rho hρ0_pos
  have hα'_Icc : α' ∈ Set.Icc P.rho1 α_bar :=
    ⟨le_trans P.rho1_le_eta1 (le_trans hα_under.1.le hα'.1), hα'.2⟩
  have hβ'_Icc : β' ∈ Set.Icc P.rho2 β_bar :=
    ⟨le_trans P.rho2_le_eta2 (le_trans hβ_under.1.le hβ'.1), hβ'.2⟩
  have hα'_Ico : α' ∈ Set.Ico P.rho1 1 := ⟨hα'_Icc.1, lt_of_le_of_lt hα'.2 hα_bar.2⟩
  have hβ'_Ico : β' ∈ Set.Ico P.rho2 1 := ⟨hβ'_Icc.1, lt_of_le_of_lt hβ'.2 hβ_bar.2⟩
  rw [mem_Dh_iff] at hu
  have hu0_c : c ≤ u 0 := by
    have hmin : c ≤ P.underlineC1 α_under β_under - h :=
      sub_le_sub_right (min_le_left _ _) h
    exact le_trans hmin hu.1.1
  have hu1_c : c ≤ u 1 := by
    have hmin : c ≤ P.underlineC2 α_under β_under - h :=
      sub_le_sub_right (min_le_right _ _) h
    exact le_trans hmin hu.2.1
  have hu0_pos : 0 < u 0 := lt_of_lt_of_le hc_pos hu0_c
  have hu1_pos : 0 < u 1 := lt_of_lt_of_le hc_pos hu1_c
  have hdec := (P.deltaLyapV_le_of_mem_Ico hα'_Ico hβ'_Ico hu0_pos.le hu1_pos.le).1
  have hpsi_r_nn : 0 ≤ P.b * u 0 * psiFunc α' (P.X (u 0) (u 1)) P.r :=
    mul_nonneg (mul_nonneg P.b_pos.le hu0_pos.le)
      (psiFunc_nonneg (by simpa [rho1_def] using hα'_Ico.1) hα'_Ico.2 _)
  have hpsi_s_nn : 0 ≤ P.a * u 1 * psiFunc β' (P.Y (u 0) (u 1)) P.s :=
    mul_nonneg (mul_nonneg P.a_pos.le hu1_pos.le)
      (psiFunc_nonneg (by simpa [rho2_def] using hβ'_Ico.1) hβ'_Ico.2 _)
  have hXY := (P.lem_XYxy_a_euclidean hδ₀ hdist).2
  rcases le_max_iff.mp hXY with hX | hY
  · have hψ_le : ψ₀ ≤ psiFunc α' (P.X (u 0) (u 1)) P.r :=
      P.underlinePsi_le_psiFunc_r hα_bar_rho hα'_Icc hρ0_pos hX
    have hba : min P.b P.a * c ≤ P.b * u 0 :=
      mul_le_mul (min_le_left _ _) hu0_c hc_pos.le P.b_pos.le
    have hterm : min P.b P.a * c * ψ₀ ≤ P.b * u 0 * psiFunc α' (P.X (u 0) (u 1)) P.r :=
      mul_le_mul hba hψ_le hψ₀_pos.le (mul_nonneg P.b_pos.le hu0_pos.le)
    change P.deltaLyapV α' β' u ≤ -(min P.b P.a * c * ψ₀)
    linarith
  · have hψ_le : ψ₀ ≤ psiFunc β' (P.Y (u 0) (u 1)) P.s :=
      P.underlinePsi_le_psiFunc_s hβ_bar_rho hβ'_Icc hρ0_pos hY
    have hba : min P.b P.a * c ≤ P.a * u 1 :=
      mul_le_mul (min_le_right _ _) hu1_c hc_pos.le P.a_pos.le
    have hterm : min P.b P.a * c * ψ₀ ≤ P.a * u 1 * psiFunc β' (P.Y (u 0) (u 1)) P.s :=
      mul_le_mul hba hψ_le hψ₀_pos.le (mul_nonneg P.a_pos.le hu1_pos.le)
    change P.deltaLyapV α' β' u ≤ -(min P.b P.a * c * ψ₀)
    linarith

private theorem lyapV_varTrajectory_sub (α β : ℕ → ℝ) (u₀ : Fin 2 → ℝ) (N : ℕ) :
    P.lyapV (P.varTrajectory α β u₀ N) - P.lyapV u₀ =
      ∑ i ∈ Finset.range N,
        P.deltaLyapV (α (i + 1)) (β (i + 1)) (P.varTrajectory α β u₀ i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih, ← P.lyapV_varTrajectory_succ_sub]
    ring

private theorem step_delta_pos
    {δ₀ α_under β_under α_bar β_bar h : ℝ}
    (hα_bar : α_bar ∈ Set.Ioo P.eta1 1) (hβ_bar : β_bar ∈ Set.Ioo P.eta2 1)
    (hh : h ∈ Set.Ico 0 (min (P.underlineC1 α_under β_under) (P.underlineC2 α_under β_under)))
    (hδ₀ : 0 < δ₀) :
    0 < min P.b P.a *
      (min (P.underlineC1 α_under β_under) (P.underlineC2 α_under β_under) - h) *
      P.underlinePsi α_bar β_bar (P.rho0 δ₀ / 2) := by
  have hba : 0 < min P.b P.a := lt_min P.b_pos P.a_pos
  have hc : 0 < min (P.underlineC1 α_under β_under) (P.underlineC2 α_under β_under) - h :=
    sub_pos.mpr hh.2
  have hα_bar_rho : α_bar ∈ Set.Ioo P.rho1 1 :=
    ⟨lt_of_le_of_lt P.rho1_le_eta1 hα_bar.1, hα_bar.2⟩
  have hβ_bar_rho : β_bar ∈ Set.Ioo P.rho2 1 :=
    ⟨lt_of_le_of_lt P.rho2_le_eta2 hβ_bar.1, hβ_bar.2⟩
  have hψ : 0 < P.underlinePsi α_bar β_bar (P.rho0 δ₀ / 2) :=
    P.underlinePsi_pos hα_bar_rho hβ_bar_rho (half_pos (P.rho0_pos hδ₀))
  exact mul_pos (mul_pos hba hc) hψ

private theorem two_mul_barM_lt_stepsBoundDh_mul
    {δ₀ α_under β_under α_bar β_bar h : ℝ}
    (hα_bar : α_bar ∈ Set.Ioo P.eta1 1) (hβ_bar : β_bar ∈ Set.Ioo P.eta2 1)
    (hh : h ∈ Set.Ico 0 (min (P.underlineC1 α_under β_under) (P.underlineC2 α_under β_under)))
    (hδ₀ : 0 < δ₀) :
    2 * P.barM < (P.stepsBoundDh δ₀ α_under β_under α_bar β_bar h : ℝ) *
      (min P.b P.a *
        (min (P.underlineC1 α_under β_under) (P.underlineC2 α_under β_under) - h) *
        P.underlinePsi α_bar β_bar (P.rho0 δ₀ / 2)) := by
  have hΔ_pos := P.step_delta_pos hα_bar hβ_bar hh hδ₀
  rw [← div_lt_iff₀ hΔ_pos, stepsBoundDh_def]
  push_cast
  exact Nat.lt_floor_add_one _

/-- Finite-horizon closed-interval entry into $B(K, \delta_0)$ from
$D_{\underline\alpha, \underline\beta}(h)$: requires controls in
$[\underline\alpha, \bar\alpha] \times [\underline\beta, \bar\beta]$ only on steps
$n < S$. -/
theorem lem_stepsconsta_Dh_a_Icc_fin (hr : 2 < P.r) (hs : 2 < P.s)
    {δ₀ α_under β_under α_bar β_bar h : ℝ}
    (hα_bar : α_bar ∈ Set.Ioo P.eta1 1) (hβ_bar : β_bar ∈ Set.Ioo P.eta2 1)
    (hα_under : α_under ∈ Set.Ioo P.eta1 α_bar) (hβ_under : β_under ∈ Set.Ioo P.eta2 β_bar)
    (hh : h ∈ Set.Ico 0 (min (P.underlineC1 α_under β_under) (P.underlineC2 α_under β_under)))
    (hδ₀ : 0 < δ₀)
    {α β : ℕ → ℝ}
    (hα : ∀ n < P.stepsBoundDh δ₀ α_under β_under α_bar β_bar h,
      α (n + 1) ∈ Set.Icc α_under α_bar)
    (hβ : ∀ n < P.stepsBoundDh δ₀ α_under β_under α_bar β_bar h,
      β (n + 1) ∈ Set.Icc β_under β_bar)
    {u₀ : Fin 2 → ℝ} (hu₀ : u₀ ∈ P.Dh α_under β_under h) :
    ∃ n < P.stepsBoundDh δ₀ α_under β_under α_bar β_bar h,
      ‖WithLp.toLp 2 (P.varTrajectory α β u₀ n - P.equilibrium)‖ < δ₀ := by
  let S := P.stepsBoundDh δ₀ α_under β_under α_bar β_bar h
  let c := min (P.underlineC1 α_under β_under) (P.underlineC2 α_under β_under) - h
  let ψ₀ := P.underlinePsi α_bar β_bar (P.rho0 δ₀ / 2)
  let Δ := min P.b P.a * c * ψ₀
  have hα_u : α_under ∈ Set.Ioo P.tildeAlpha 1 :=
    ⟨lt_of_le_of_lt P.tildeAlpha_le_eta1 hα_under.1, lt_trans hα_under.2 hα_bar.2⟩
  have hβ_u : β_under ∈ Set.Ioo P.tildeBeta 1 :=
    ⟨lt_of_le_of_lt P.tildeBeta_le_eta2 hβ_under.1, lt_trans hβ_under.2 hβ_bar.2⟩
  have hDh := P.varTrajectory_mem_Dh_fin hr hs hα_u hβ_u hα_bar.2 hβ_bar.2 hh hα hβ hu₀
  have hsub := P.Dh_subset_expBox_of_mem_Ico hr hs hα_u hβ_u hh
  by_contra hnone
  push Not at hnone
  have hstep : ∀ i ∈ Finset.range S,
      P.deltaLyapV (α (i + 1)) (β (i + 1)) (P.varTrajectory α β u₀ i) ≤ -Δ := by
    intro i hi
    rw [Finset.mem_range] at hi
    exact P.deltaLyapV_le_neg_step hα_bar hβ_bar hα_under hβ_under hh hδ₀
      (hα i hi) (hβ i hi) (hDh i hi.le) (hnone i hi)
  have hsum_le : P.lyapV (P.varTrajectory α β u₀ S) - P.lyapV u₀ ≤ -(S : ℝ) * Δ := by
    rw [P.lyapV_varTrajectory_sub]
    calc
      ∑ i ∈ Finset.range S, P.deltaLyapV (α (i + 1)) (β (i + 1)) (P.varTrajectory α β u₀ i)
        ≤ ∑ _i ∈ Finset.range S, (-Δ) := Finset.sum_le_sum hstep
      _ = -(S : ℝ) * Δ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hM0 : |P.lyapV u₀| ≤ P.barM := P.abs_lyapV_le_barM (hsub hu₀)
  have hMS : |P.lyapV (P.varTrajectory α β u₀ S)| ≤ P.barM :=
    P.abs_lyapV_le_barM (hsub (hDh S le_rfl))
  have hdiff_ge : -2 * P.barM ≤ P.lyapV (P.varTrajectory α β u₀ S) - P.lyapV u₀ := by
    linarith [(abs_le.mp hM0).2, (abs_le.mp hMS).1]
  have hmul_gt : 2 * P.barM < (S : ℝ) * Δ :=
    P.two_mul_barM_lt_stepsBoundDh_mul hα_bar hβ_bar hh hδ₀
  linarith

/-- Finite-time entry into $B(K, \delta_0)$ from $D_{\underline\alpha, \underline\beta}(h)$
under closed-interval variable controls $[\underline\alpha, \bar\alpha] \times
[\underline\beta, \bar\beta]$. -/
theorem lem_stepsconsta_Dh_a_Icc (hr : 2 < P.r) (hs : 2 < P.s)
    {δ₀ α_under β_under α_bar β_bar h : ℝ}
    (hα_bar : α_bar ∈ Set.Ioo P.eta1 1) (hβ_bar : β_bar ∈ Set.Ioo P.eta2 1)
    (hα_under : α_under ∈ Set.Ioo P.eta1 α_bar) (hβ_under : β_under ∈ Set.Ioo P.eta2 β_bar)
    (hh : h ∈ Set.Ico 0 (min (P.underlineC1 α_under β_under) (P.underlineC2 α_under β_under)))
    (hδ₀ : 0 < δ₀)
    {α β : ℕ → ℝ}
    (hα : ∀ n, α (n + 1) ∈ Set.Icc α_under α_bar)
    (hβ : ∀ n, β (n + 1) ∈ Set.Icc β_under β_bar)
    {u₀ : Fin 2 → ℝ} (hu₀ : u₀ ∈ P.Dh α_under β_under h) :
    ∃ n < P.stepsBoundDh δ₀ α_under β_under α_bar β_bar h,
      ‖WithLp.toLp 2 (P.varTrajectory α β u₀ n - P.equilibrium)‖ < δ₀ :=
  P.lem_stepsconsta_Dh_a_Icc_fin hr hs hα_bar hβ_bar hα_under hβ_under hh hδ₀
    (fun n _ ↦ hα n) (fun n _ ↦ hβ n) hu₀

/-- Uniform bound $< S$ on the total number of steps outside $B(K, \delta_0)$ from
$D_{\underline\alpha, \underline\beta}(h)$ under closed-interval variable controls. -/
theorem lem_stepsconsta_Dh_b_Icc (hr : 2 < P.r) (hs : 2 < P.s)
    {δ₀ α_under β_under α_bar β_bar h : ℝ}
    (hα_bar : α_bar ∈ Set.Ioo P.eta1 1) (hβ_bar : β_bar ∈ Set.Ioo P.eta2 1)
    (hα_under : α_under ∈ Set.Ioo P.eta1 α_bar) (hβ_under : β_under ∈ Set.Ioo P.eta2 β_bar)
    (hh : h ∈ Set.Ico 0 (min (P.underlineC1 α_under β_under) (P.underlineC2 α_under β_under)))
    (hδ₀ : 0 < δ₀)
    {α β : ℕ → ℝ}
    (hα : ∀ n, α (n + 1) ∈ Set.Icc α_under α_bar)
    (hβ : ∀ n, β (n + 1) ∈ Set.Icc β_under β_bar)
    {u₀ : Fin 2 → ℝ} (hu₀ : u₀ ∈ P.Dh α_under β_under h) :
    {n : ℕ | δ₀ ≤ ‖WithLp.toLp 2 (P.varTrajectory α β u₀ n - P.equilibrium)‖}.Finite ∧
      {n : ℕ | δ₀ ≤ ‖WithLp.toLp 2 (P.varTrajectory α β u₀ n - P.equilibrium)‖}.ncard <
        P.stepsBoundDh δ₀ α_under β_under α_bar β_bar h := by
  let S := P.stepsBoundDh δ₀ α_under β_under α_bar β_bar h
  let c := min (P.underlineC1 α_under β_under) (P.underlineC2 α_under β_under) - h
  let ψ₀ := P.underlinePsi α_bar β_bar (P.rho0 δ₀ / 2)
  let Δ := min P.b P.a * c * ψ₀
  let A : Set ℕ := {n : ℕ | δ₀ ≤ ‖WithLp.toLp 2 (P.varTrajectory α β u₀ n - P.equilibrium)‖}
  have hΔ_pos : 0 < Δ := P.step_delta_pos hα_bar hβ_bar hh hδ₀
  have hα_u : α_under ∈ Set.Ioo P.tildeAlpha 1 :=
    ⟨lt_of_le_of_lt P.tildeAlpha_le_eta1 hα_under.1, lt_trans hα_under.2 hα_bar.2⟩
  have hβ_u : β_under ∈ Set.Ioo P.tildeBeta 1 :=
    ⟨lt_of_le_of_lt P.tildeBeta_le_eta2 hβ_under.1, lt_trans hβ_under.2 hβ_bar.2⟩
  have hsub := P.Dh_subset_expBox_of_mem_Ico hr hs hα_u hβ_u hh
  have hDh_all : ∀ n, P.varTrajectory α β u₀ n ∈ P.Dh α_under β_under h :=
    fun n ↦ P.varTrajectory_mem_Dh_fin hr hs hα_u hβ_u hα_bar.2 hβ_bar.2 hh
      (fun k _ ↦ hα k) (fun k _ ↦ hβ k) hu₀ n le_rfl
  have hcard_lt : ∀ s : Finset ℕ, (s : Set ℕ) ⊆ A → s.card < S := by
    intro s hs_sub
    let N := s.sup id + 1
    have hs_range : s ⊆ Finset.range N := fun n hn ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
    have hstep_ite : ∀ i ∈ Finset.range N,
        P.deltaLyapV (α (i + 1)) (β (i + 1)) (P.varTrajectory α β u₀ i) ≤
          if i ∈ s then -Δ else 0 := by
      intro i _
      split_ifs with hi
      · exact P.deltaLyapV_le_neg_step hα_bar hβ_bar hα_under hβ_under hh hδ₀
          (hα i) (hβ i) (hDh_all i) (hs_sub hi)
      · have hmem := hDh_all i
        rw [mem_Dh_iff] at hmem
        have hc_pos : 0 < c := sub_pos.mpr hh.2
        have hu0_nn : 0 ≤ P.varTrajectory α β u₀ i 0 := by
          have : c ≤ P.underlineC1 α_under β_under - h :=
            sub_le_sub_right (min_le_left _ _) h
          linarith [hmem.1.1]
        have hu1_nn : 0 ≤ P.varTrajectory α β u₀ i 1 := by
          have : c ≤ P.underlineC2 α_under β_under - h :=
            sub_le_sub_right (min_le_right _ _) h
          linarith [hmem.2.1]
        have hαi : α (i + 1) ∈ Set.Ico P.rho1 1 :=
          ⟨le_trans P.rho1_le_eta1 (le_trans hα_under.1.le (hα i).1),
            lt_of_le_of_lt (hα i).2 hα_bar.2⟩
        have hβi : β (i + 1) ∈ Set.Ico P.rho2 1 :=
          ⟨le_trans P.rho2_le_eta2 (le_trans hβ_under.1.le (hβ i).1),
            lt_of_le_of_lt (hβ i).2 hβ_bar.2⟩
        have hle := P.deltaLyapV_le_of_mem_Ico hαi hβi hu0_nn hu1_nn
        linarith [hle.1, hle.2]
    have hsum_ite : ∑ i ∈ Finset.range N, (if i ∈ s then -Δ else 0) = -(s.card : ℝ) * Δ := by
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range N).filter (· ∈ s) = s := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h ↦ h.2, fun hi ↦ ⟨Finset.mem_range.mp (hs_range hi), hi⟩⟩
      rw [hfilt, Finset.sum_const, nsmul_eq_mul]
      ring
    have hsum_le : P.lyapV (P.varTrajectory α β u₀ N) - P.lyapV u₀ ≤ -(s.card : ℝ) * Δ := by
      rw [P.lyapV_varTrajectory_sub, ← hsum_ite]
      exact Finset.sum_le_sum hstep_ite
    have hM0 : |P.lyapV u₀| ≤ P.barM := P.abs_lyapV_le_barM (hsub hu₀)
    have hMN : |P.lyapV (P.varTrajectory α β u₀ N)| ≤ P.barM :=
      P.abs_lyapV_le_barM (hsub (hDh_all N))
    have hdiff_ge : -2 * P.barM ≤ P.lyapV (P.varTrajectory α β u₀ N) - P.lyapV u₀ := by
      linarith [(abs_le.mp hM0).2, (abs_le.mp hMN).1]
    have hmul_gt : 2 * P.barM < (S : ℝ) * Δ :=
      P.two_mul_barM_lt_stepsBoundDh_mul hα_bar hβ_bar hh hδ₀
    have hcard_mul : (s.card : ℝ) * Δ < (S : ℝ) * Δ := by linarith
    exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right hcard_mul hΔ_pos.le)
  have hfin : A.Finite := by
    by_contra hinf
    rcases Set.Infinite.exists_subset_card_eq hinf S with ⟨s, hs_sub, hs_card⟩
    exact (hcard_lt s hs_sub).ne hs_card
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card A hfin]
  exact hcard_lt hfin.toFinset (fun n hn ↦ (Set.Finite.mem_toFinset hfin).mp hn)

private theorem norm_le_norm_toLp_two (w : Fin 2 → ℝ) :
    ‖w‖ ≤ ‖WithLp.toLp 2 w‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg (WithLp.toLp 2 w))).2 fun i ↦ ?_
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hsq : ‖w i‖ ^ 2 ≤ ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 := by
    fin_cases i
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  calc
    ‖w i‖ = Real.sqrt (‖w i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2) := Real.sqrt_le_sqrt hsq

/-- Convergence to $K$ along trajectories starting in
$D_{\underline\alpha, \underline\beta}(h)$ under closed-interval variable controls. -/
theorem lem_stepsconsta_Dh_c_Icc (hr : 2 < P.r) (hs : 2 < P.s)
    {α_under β_under α_bar β_bar h : ℝ}
    (hα_bar : α_bar ∈ Set.Ioo P.eta1 1) (hβ_bar : β_bar ∈ Set.Ioo P.eta2 1)
    (hα_under : α_under ∈ Set.Ioo P.eta1 α_bar) (hβ_under : β_under ∈ Set.Ioo P.eta2 β_bar)
    (hh : h ∈ Set.Ico 0 (min (P.underlineC1 α_under β_under) (P.underlineC2 α_under β_under)))
    {α β : ℕ → ℝ}
    (hα : ∀ n, α (n + 1) ∈ Set.Icc α_under α_bar)
    (hβ : ∀ n, β (n + 1) ∈ Set.Icc β_under β_bar)
    {u₀ : Fin 2 → ℝ} (hu₀ : u₀ ∈ P.Dh α_under β_under h) :
    Tendsto (fun n ↦ P.varTrajectory α β u₀ n) atTop (𝓝 P.equilibrium) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hfin := (P.lem_stepsconsta_Dh_b_Icc hr hs hα_bar hβ_bar hα_under hβ_under hh hε
    hα hβ hu₀).1
  rcases hfin.bddAbove with ⟨N, hN⟩
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  have hnot : ¬ (ε ≤ ‖WithLp.toLp 2 (P.varTrajectory α β u₀ n - P.equilibrium)‖) := by
    intro hle
    exact absurd (hN hle) (by omega)
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (norm_le_norm_toLp_two _) (not_le.mp hnot)

/-- Finite-time entry into $B(K, \delta_0)$ from $D_{\underline\alpha, \underline\beta}(h)$
under open-interval variable controls $(\underline\alpha, \bar\alpha) \times
(\underline\beta, \bar\beta)$. -/
theorem lem_stepsconsta_Dh_a (hr : 2 < P.r) (hs : 2 < P.s)
    {δ₀ α_under β_under α_bar β_bar h : ℝ}
    (hα_bar : α_bar ∈ Set.Ioo P.eta1 1) (hβ_bar : β_bar ∈ Set.Ioo P.eta2 1)
    (hα_under : α_under ∈ Set.Ioo P.eta1 α_bar) (hβ_under : β_under ∈ Set.Ioo P.eta2 β_bar)
    (hh : h ∈ Set.Ico 0 (min (P.underlineC1 α_under β_under) (P.underlineC2 α_under β_under)))
    (hδ₀ : 0 < δ₀)
    {α β : ℕ → ℝ}
    (hα : ∀ n, α (n + 1) ∈ Set.Ioo α_under α_bar)
    (hβ : ∀ n, β (n + 1) ∈ Set.Ioo β_under β_bar)
    {u₀ : Fin 2 → ℝ} (hu₀ : u₀ ∈ P.Dh α_under β_under h) :
    ∃ n < P.stepsBoundDh δ₀ α_under β_under α_bar β_bar h,
      ‖WithLp.toLp 2 (P.varTrajectory α β u₀ n - P.equilibrium)‖ < δ₀ :=
  P.lem_stepsconsta_Dh_a_Icc hr hs hα_bar hβ_bar hα_under hβ_under hh hδ₀
    (fun n ↦ Set.Ioo_subset_Icc_self (hα n))
    (fun n ↦ Set.Ioo_subset_Icc_self (hβ n)) hu₀

/-- Uniform bound $< S$ on the total number of steps outside $B(K, \delta_0)$ from
$D_{\underline\alpha, \underline\beta}(h)$ under open-interval variable controls. -/
theorem lem_stepsconsta_Dh_b (hr : 2 < P.r) (hs : 2 < P.s)
    {δ₀ α_under β_under α_bar β_bar h : ℝ}
    (hα_bar : α_bar ∈ Set.Ioo P.eta1 1) (hβ_bar : β_bar ∈ Set.Ioo P.eta2 1)
    (hα_under : α_under ∈ Set.Ioo P.eta1 α_bar) (hβ_under : β_under ∈ Set.Ioo P.eta2 β_bar)
    (hh : h ∈ Set.Ico 0 (min (P.underlineC1 α_under β_under) (P.underlineC2 α_under β_under)))
    (hδ₀ : 0 < δ₀)
    {α β : ℕ → ℝ}
    (hα : ∀ n, α (n + 1) ∈ Set.Ioo α_under α_bar)
    (hβ : ∀ n, β (n + 1) ∈ Set.Ioo β_under β_bar)
    {u₀ : Fin 2 → ℝ} (hu₀ : u₀ ∈ P.Dh α_under β_under h) :
    {n : ℕ | δ₀ ≤ ‖WithLp.toLp 2 (P.varTrajectory α β u₀ n - P.equilibrium)‖}.Finite ∧
      {n : ℕ | δ₀ ≤ ‖WithLp.toLp 2 (P.varTrajectory α β u₀ n - P.equilibrium)‖}.ncard <
        P.stepsBoundDh δ₀ α_under β_under α_bar β_bar h :=
  P.lem_stepsconsta_Dh_b_Icc hr hs hα_bar hβ_bar hα_under hβ_under hh hδ₀
    (fun n ↦ Set.Ioo_subset_Icc_self (hα n))
    (fun n ↦ Set.Ioo_subset_Icc_self (hβ n)) hu₀

/-- Convergence to $K$ along trajectories starting in
$D_{\underline\alpha, \underline\beta}(h)$ under open-interval variable controls. -/
theorem lem_stepsconsta_Dh_c (hr : 2 < P.r) (hs : 2 < P.s)
    {α_under β_under α_bar β_bar h : ℝ}
    (hα_bar : α_bar ∈ Set.Ioo P.eta1 1) (hβ_bar : β_bar ∈ Set.Ioo P.eta2 1)
    (hα_under : α_under ∈ Set.Ioo P.eta1 α_bar) (hβ_under : β_under ∈ Set.Ioo P.eta2 β_bar)
    (hh : h ∈ Set.Ico 0 (min (P.underlineC1 α_under β_under) (P.underlineC2 α_under β_under)))
    {α β : ℕ → ℝ}
    (hα : ∀ n, α (n + 1) ∈ Set.Ioo α_under α_bar)
    (hβ : ∀ n, β (n + 1) ∈ Set.Ioo β_under β_bar)
    {u₀ : Fin 2 → ℝ} (hu₀ : u₀ ∈ P.Dh α_under β_under h) :
    Tendsto (fun n ↦ P.varTrajectory α β u₀ n) atTop (𝓝 P.equilibrium) :=
  P.lem_stepsconsta_Dh_c_Icc hr hs hα_bar hβ_bar hα_under hβ_under hh
    (fun n ↦ Set.Ioo_subset_Icc_self (hα n))
    (fun n ↦ Set.Ioo_subset_Icc_self (hβ n)) hu₀

private theorem zero_mem_Ico_min_underlineC (hr : 2 < P.r) (hs : 2 < P.s)
    {α_under β_under α_bar β_bar : ℝ}
    (hα_bar : α_bar ∈ Set.Ioo P.eta1 1) (hβ_bar : β_bar ∈ Set.Ioo P.eta2 1)
    (hα_under : α_under ∈ Set.Ioo P.eta1 α_bar) (hβ_under : β_under ∈ Set.Ioo P.eta2 β_bar) :
    (0 : ℝ) ∈ Set.Ico 0 (min (P.underlineC1 α_under β_under) (P.underlineC2 α_under β_under)) := by
  have hα_u : α_under ∈ Set.Ioo P.tildeAlpha 1 :=
    ⟨lt_of_le_of_lt P.tildeAlpha_le_eta1 hα_under.1, lt_trans hα_under.2 hα_bar.2⟩
  have hβ_u : β_under ∈ Set.Ioo P.tildeBeta 1 :=
    ⟨lt_of_le_of_lt P.tildeBeta_le_eta2 hβ_under.1, lt_trans hβ_under.2 hβ_bar.2⟩
  exact ⟨le_rfl, lt_min (P.underlineC1_pos hr hs hα_u hβ_u) (P.underlineC2_pos hr hs hα_u hβ_u)⟩

/-- Finite-time entry into $B(K, \delta_0)$ from $D_{\underline\alpha, \underline\beta}$
under closed-interval variable controls $[\underline\alpha, \bar\alpha] \times
[\underline\beta, \bar\beta]$. -/
theorem lem_stepsconsta_a_Icc (hr : 2 < P.r) (hs : 2 < P.s)
    {δ₀ α_under β_under α_bar β_bar : ℝ}
    (hα_bar : α_bar ∈ Set.Ioo P.eta1 1) (hβ_bar : β_bar ∈ Set.Ioo P.eta2 1)
    (hα_under : α_under ∈ Set.Ioo P.eta1 α_bar) (hβ_under : β_under ∈ Set.Ioo P.eta2 β_bar)
    (hδ₀ : 0 < δ₀)
    {α β : ℕ → ℝ}
    (hα : ∀ n, α (n + 1) ∈ Set.Icc α_under α_bar)
    (hβ : ∀ n, β (n + 1) ∈ Set.Icc β_under β_bar)
    {u₀ : Fin 2 → ℝ} (hu₀ : u₀ ∈ P.D α_under β_under) :
    ∃ n < P.stepsBound δ₀ α_under β_under α_bar β_bar,
      ‖WithLp.toLp 2 (P.varTrajectory α β u₀ n - P.equilibrium)‖ < δ₀ :=
  P.lem_stepsconsta_Dh_a_Icc hr hs hα_bar hβ_bar hα_under hβ_under
    (P.zero_mem_Ico_min_underlineC hr hs hα_bar hβ_bar hα_under hβ_under) hδ₀ hα hβ
    (by simpa only [Dh_zero] using hu₀)

/-- Uniform bound $< S$ on the total number of steps outside $B(K, \delta_0)$ from
$D_{\underline\alpha, \underline\beta}$ under closed-interval variable controls. -/
theorem lem_stepsconsta_b_Icc (hr : 2 < P.r) (hs : 2 < P.s)
    {δ₀ α_under β_under α_bar β_bar : ℝ}
    (hα_bar : α_bar ∈ Set.Ioo P.eta1 1) (hβ_bar : β_bar ∈ Set.Ioo P.eta2 1)
    (hα_under : α_under ∈ Set.Ioo P.eta1 α_bar) (hβ_under : β_under ∈ Set.Ioo P.eta2 β_bar)
    (hδ₀ : 0 < δ₀)
    {α β : ℕ → ℝ}
    (hα : ∀ n, α (n + 1) ∈ Set.Icc α_under α_bar)
    (hβ : ∀ n, β (n + 1) ∈ Set.Icc β_under β_bar)
    {u₀ : Fin 2 → ℝ} (hu₀ : u₀ ∈ P.D α_under β_under) :
    {n : ℕ | δ₀ ≤ ‖WithLp.toLp 2 (P.varTrajectory α β u₀ n - P.equilibrium)‖}.Finite ∧
      {n : ℕ | δ₀ ≤ ‖WithLp.toLp 2 (P.varTrajectory α β u₀ n - P.equilibrium)‖}.ncard <
        P.stepsBound δ₀ α_under β_under α_bar β_bar :=
  P.lem_stepsconsta_Dh_b_Icc hr hs hα_bar hβ_bar hα_under hβ_under
    (P.zero_mem_Ico_min_underlineC hr hs hα_bar hβ_bar hα_under hβ_under) hδ₀ hα hβ
    (by simpa only [Dh_zero] using hu₀)

/-- Convergence to $K$ along trajectories starting in $D_{\underline\alpha, \underline\beta}$
under closed-interval variable controls. -/
theorem lem_stepsconsta_c_Icc (hr : 2 < P.r) (hs : 2 < P.s)
    {α_under β_under α_bar β_bar : ℝ}
    (hα_bar : α_bar ∈ Set.Ioo P.eta1 1) (hβ_bar : β_bar ∈ Set.Ioo P.eta2 1)
    (hα_under : α_under ∈ Set.Ioo P.eta1 α_bar) (hβ_under : β_under ∈ Set.Ioo P.eta2 β_bar)
    {α β : ℕ → ℝ}
    (hα : ∀ n, α (n + 1) ∈ Set.Icc α_under α_bar)
    (hβ : ∀ n, β (n + 1) ∈ Set.Icc β_under β_bar)
    {u₀ : Fin 2 → ℝ} (hu₀ : u₀ ∈ P.D α_under β_under) :
    Tendsto (fun n ↦ P.varTrajectory α β u₀ n) atTop (𝓝 P.equilibrium) :=
  P.lem_stepsconsta_Dh_c_Icc hr hs hα_bar hβ_bar hα_under hβ_under
    (P.zero_mem_Ico_min_underlineC hr hs hα_bar hβ_bar hα_under hβ_under) hα hβ
    (by simpa only [Dh_zero] using hu₀)

/-- Finite-time entry into $B(K, \delta_0)$ from $D_{\underline\alpha, \underline\beta}$
under open-interval variable controls $(\underline\alpha, \bar\alpha) \times
(\underline\beta, \bar\beta)$. -/
theorem lem_stepsconsta_a (hr : 2 < P.r) (hs : 2 < P.s)
    {δ₀ α_under β_under α_bar β_bar : ℝ}
    (hα_bar : α_bar ∈ Set.Ioo P.eta1 1) (hβ_bar : β_bar ∈ Set.Ioo P.eta2 1)
    (hα_under : α_under ∈ Set.Ioo P.eta1 α_bar) (hβ_under : β_under ∈ Set.Ioo P.eta2 β_bar)
    (hδ₀ : 0 < δ₀)
    {α β : ℕ → ℝ}
    (hα : ∀ n, α (n + 1) ∈ Set.Ioo α_under α_bar)
    (hβ : ∀ n, β (n + 1) ∈ Set.Ioo β_under β_bar)
    {u₀ : Fin 2 → ℝ} (hu₀ : u₀ ∈ P.D α_under β_under) :
    ∃ n < P.stepsBound δ₀ α_under β_under α_bar β_bar,
      ‖WithLp.toLp 2 (P.varTrajectory α β u₀ n - P.equilibrium)‖ < δ₀ :=
  P.lem_stepsconsta_a_Icc hr hs hα_bar hβ_bar hα_under hβ_under hδ₀
    (fun n ↦ Set.Ioo_subset_Icc_self (hα n))
    (fun n ↦ Set.Ioo_subset_Icc_self (hβ n)) hu₀

/-- Uniform bound $< S$ on the total number of steps outside $B(K, \delta_0)$ from
$D_{\underline\alpha, \underline\beta}$ under open-interval variable controls. -/
theorem lem_stepsconsta_b (hr : 2 < P.r) (hs : 2 < P.s)
    {δ₀ α_under β_under α_bar β_bar : ℝ}
    (hα_bar : α_bar ∈ Set.Ioo P.eta1 1) (hβ_bar : β_bar ∈ Set.Ioo P.eta2 1)
    (hα_under : α_under ∈ Set.Ioo P.eta1 α_bar) (hβ_under : β_under ∈ Set.Ioo P.eta2 β_bar)
    (hδ₀ : 0 < δ₀)
    {α β : ℕ → ℝ}
    (hα : ∀ n, α (n + 1) ∈ Set.Ioo α_under α_bar)
    (hβ : ∀ n, β (n + 1) ∈ Set.Ioo β_under β_bar)
    {u₀ : Fin 2 → ℝ} (hu₀ : u₀ ∈ P.D α_under β_under) :
    {n : ℕ | δ₀ ≤ ‖WithLp.toLp 2 (P.varTrajectory α β u₀ n - P.equilibrium)‖}.Finite ∧
      {n : ℕ | δ₀ ≤ ‖WithLp.toLp 2 (P.varTrajectory α β u₀ n - P.equilibrium)‖}.ncard <
        P.stepsBound δ₀ α_under β_under α_bar β_bar :=
  P.lem_stepsconsta_b_Icc hr hs hα_bar hβ_bar hα_under hβ_under hδ₀
    (fun n ↦ Set.Ioo_subset_Icc_self (hα n))
    (fun n ↦ Set.Ioo_subset_Icc_self (hβ n)) hu₀

/-- Convergence to $K$ along trajectories starting in $D_{\underline\alpha, \underline\beta}$
under open-interval variable controls. -/
theorem lem_stepsconsta_c (hr : 2 < P.r) (hs : 2 < P.s)
    {α_under β_under α_bar β_bar : ℝ}
    (hα_bar : α_bar ∈ Set.Ioo P.eta1 1) (hβ_bar : β_bar ∈ Set.Ioo P.eta2 1)
    (hα_under : α_under ∈ Set.Ioo P.eta1 α_bar) (hβ_under : β_under ∈ Set.Ioo P.eta2 β_bar)
    {α β : ℕ → ℝ}
    (hα : ∀ n, α (n + 1) ∈ Set.Ioo α_under α_bar)
    (hβ : ∀ n, β (n + 1) ∈ Set.Ioo β_under β_bar)
    {u₀ : Fin 2 → ℝ} (hu₀ : u₀ ∈ P.D α_under β_under) :
    Tendsto (fun n ↦ P.varTrajectory α β u₀ n) atTop (𝓝 P.equilibrium) :=
  P.lem_stepsconsta_c_Icc hr hs hα_bar hβ_bar hα_under hβ_under
    (fun n ↦ Set.Ioo_subset_Icc_self (hα n))
    (fun n ↦ Set.Ioo_subset_Icc_self (hβ n)) hu₀

end StepBoundsAndStepsLemma

section GlobalStabilityTheorem

variable (P : RickerParams)

/-- Global asymptotic stability of $K$ for any positive initial state $u_0 \in (0, \infty)^2$
under closed-interval variable controls $[\underline\alpha, \bar\alpha] \times
[\underline\beta, \bar\beta]$ above $(\eta_1, \eta_2)$. -/
theorem thm_glstab_Icc (hr : 2 < P.r) (hs : 2 < P.s)
    {α_under β_under α_bar β_bar : ℝ}
    (hα_bar : α_bar ∈ Set.Ioo P.eta1 1) (hβ_bar : β_bar ∈ Set.Ioo P.eta2 1)
    (hα_under : α_under ∈ Set.Ioo P.eta1 α_bar) (hβ_under : β_under ∈ Set.Ioo P.eta2 β_bar)
    {α β : ℕ → ℝ}
    (hα : ∀ n, α (n + 1) ∈ Set.Icc α_under α_bar)
    (hβ : ∀ n, β (n + 1) ∈ Set.Icc β_under β_bar)
    {u₀ : Fin 2 → ℝ} (hu₀ : ∀ i : Fin 2, 0 < u₀ i) :
    Tendsto (fun n ↦ P.varTrajectory α β u₀ n) atTop (𝓝 P.equilibrium) := by
  have hα_u : α_under ∈ Set.Ioo P.tildeAlpha 1 :=
    ⟨lt_of_le_of_lt P.tildeAlpha_le_eta1 hα_under.1, lt_trans hα_under.2 hα_bar.2⟩
  have hβ_u : β_under ∈ Set.Ioo P.tildeBeta 1 :=
    ⟨lt_of_le_of_lt P.tildeBeta_le_eta2 hβ_under.1, lt_trans hβ_under.2 hβ_bar.2⟩
  let m := min (P.underlineC1 α_under β_under) (P.underlineC2 α_under β_under)
  have hm_pos : 0 < m := lt_min (P.underlineC1_pos hr hs hα_u hβ_u)
    (P.underlineC2_pos hr hs hα_u hβ_u)
  let h := m / 2
  have hh : h ∈ Set.Ioo 0 m := ⟨half_pos hm_pos, half_lt_self hm_pos⟩
  rcases P.lem_Tninvar_c_uniform hr hs hα_u hβ_u ⟨hα_under.2.le, hα_bar.2⟩
      ⟨hβ_under.2.le, hβ_bar.2⟩ hh hu₀ with ⟨S_tilde, hS_tilde⟩
  have huS : P.varTrajectory α β u₀ S_tilde ∈ P.Dh α_under β_under h :=
    hS_tilde α β hα hβ S_tilde le_rfl
  let α' : ℕ → ℝ := fun k ↦ α (S_tilde + k)
  let β' : ℕ → ℝ := fun k ↦ β (S_tilde + k)
  have hα' : ∀ k, α' (k + 1) ∈ Set.Icc α_under α_bar := fun k ↦ by
    simpa only [α', Nat.add_assoc] using hα (S_tilde + k)
  have hβ' : ∀ k, β' (k + 1) ∈ Set.Icc β_under β_bar := fun k ↦ by
    simpa only [β', Nat.add_assoc] using hβ (S_tilde + k)
  have hshift := P.lem_stepsconsta_Dh_c_Icc hr hs hα_bar hβ_bar hα_under hβ_under
    ⟨hh.1.le, hh.2⟩ hα' hβ' huS
  have hfun : (fun k ↦ P.varTrajectory α β u₀ (k + S_tilde)) =
      (fun k ↦ P.varTrajectory α' β' (P.varTrajectory α β u₀ S_tilde) k) := by
    funext k
    rw [Nat.add_comm k S_tilde]
    exact P.varTrajectory_add α β u₀ S_tilde k
  rw [← hfun] at hshift
  exact (tendsto_add_atTop_iff_nat S_tilde).mp hshift

/-- Global asymptotic stability of $K$ for any positive initial state $u_0 \in (0, \infty)^2$
under open-interval variable controls $(\underline\alpha, \bar\alpha) \times
(\underline\beta, \bar\beta)$ above $(\eta_1, \eta_2)$. -/
theorem thm_glstab (hr : 2 < P.r) (hs : 2 < P.s)
    {α_under β_under α_bar β_bar : ℝ}
    (hα_bar : α_bar ∈ Set.Ioo P.eta1 1) (hβ_bar : β_bar ∈ Set.Ioo P.eta2 1)
    (hα_under : α_under ∈ Set.Ioo P.eta1 α_bar) (hβ_under : β_under ∈ Set.Ioo P.eta2 β_bar)
    {α β : ℕ → ℝ}
    (hα : ∀ n, α (n + 1) ∈ Set.Ioo α_under α_bar)
    (hβ : ∀ n, β (n + 1) ∈ Set.Ioo β_under β_bar)
    {u₀ : Fin 2 → ℝ} (hu₀ : ∀ i : Fin 2, 0 < u₀ i) :
    Tendsto (fun n ↦ P.varTrajectory α β u₀ n) atTop (𝓝 P.equilibrium) :=
  P.thm_glstab_Icc hr hs hα_bar hβ_bar hα_under hβ_under
    (fun n ↦ Set.Ioo_subset_Icc_self (hα n))
    (fun n ↦ Set.Ioo_subset_Icc_self (hβ n)) hu₀

end GlobalStabilityTheorem

end RickerParams

/-- Non-vacuity witness for global variable-control stabilization: concrete parameters
$(r, s, a, b) = (3, 5/2, 1/2, 1/2)$, explicit thresholds
$(\underline\alpha, \bar\alpha, \underline\beta, \bar\beta) = (3/5, 4/5, 2/5, 4/5)$ strictly
above $(\eta_1, \eta_2)$, non-constant variable controls, and a strictly positive initial state
$u_0 \neq K$ whose trajectory converges to $K$. -/
theorem exists_thm_glstab_witness :
    ∃ (P : RickerParams) (α_under α_bar β_under β_bar : ℝ) (α β : ℕ → ℝ) (u₀ : Fin 2 → ℝ),
      2 < P.r ∧ 2 < P.s ∧
        α_bar ∈ Set.Ioo P.eta1 1 ∧ β_bar ∈ Set.Ioo P.eta2 1 ∧
        α_under ∈ Set.Ioo P.eta1 α_bar ∧ β_under ∈ Set.Ioo P.eta2 β_bar ∧
        (∀ n, α (n + 1) ∈ Set.Ioo α_under α_bar) ∧
        (∀ n, β (n + 1) ∈ Set.Ioo β_under β_bar) ∧
        (∀ i : Fin 2, 0 < u₀ i) ∧
        u₀ ≠ P.equilibrium ∧
        Tendsto (fun n ↦ P.varTrajectory α β u₀ n) atTop (𝓝 P.equilibrium) := by
  let P : RickerParams :=
    { r := 3, s := 5 / 2, a := 1 / 2, b := 1 / 2,
      a_pos := by norm_num, a_lt_one := by norm_num,
      b_pos := by norm_num, b_lt_one := by norm_num,
      as_lt_r := by norm_num, br_lt_s := by norm_num }
  have hr : 2 < P.r := by change (2 : ℝ) < 3; norm_num
  have hs : 2 < P.s := by change (2 : ℝ) < 5 / 2; norm_num
  have hexp1_gt : 2 < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp1_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp2_eq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have hexp2_gt : 4 < Real.exp 2 := by rw [hexp2_eq]; nlinarith
  have hexp2_lt : Real.exp 2 < 7.5 := by rw [hexp2_eq]; nlinarith
  have hexp_half_sq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have hexp_half_lt : Real.exp (1 / 2) < 2 := by
    nlinarith [Real.exp_pos (1 / 2 : ℝ), hexp_half_sq, hexp1_lt]
  have hexp_32_eq : Real.exp (3 / 2) = Real.exp 1 * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  have hexp_32_gt : 5 / 2 < Real.exp (3 / 2) := by
    linarith [Real.add_one_lt_exp (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  have hexp_32_lt : Real.exp (3 / 2) < 6 := by rw [hexp_32_eq]; nlinarith
  have htildeAlpha_lt : P.tildeAlpha < 3 / 5 := by
    rw [RickerParams.tildeAlpha_def]
    change max ((Real.exp (3 - 1) - (5 / 2) / (1 / 2)) / (Real.exp (3 - 1) - 2)) 0 < 3 / 5
    rw [show (3 : ℝ) - 1 = 2 by norm_num, show (5 / 2 : ℝ) / (1 / 2) = 5 by norm_num]
    exact max_lt ((div_lt_iff₀ (by linarith)).mpr (by linarith)) (by norm_num)
  have hrho1_lt : P.rho1 < 3 / 5 := by
    rw [RickerParams.rho1_def]
    change (Real.exp (3 - 2) - 1) / (1 + Real.exp (3 - 2)) < 3 / 5
    rw [show (3 : ℝ) - 2 = 1 by norm_num]
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have heta1_lt : P.eta1 < 3 / 5 := by
    rw [RickerParams.eta1_def]
    exact max_lt htildeAlpha_lt hrho1_lt
  have htildeBeta_eq : P.tildeBeta = 0 := by
    rw [RickerParams.tildeBeta_def]
    change max ((Real.exp (5 / 2 - 1) - 3 / (1 / 2)) / (Real.exp (5 / 2 - 1) - 2)) 0 = 0
    have hneg : (Real.exp (5 / 2 - 1) - 3 / (1 / 2)) / (Real.exp (5 / 2 - 1) - 2) < 0 := by
      rw [show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num, show (3 : ℝ) / (1 / 2) = 6 by norm_num]
      exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    exact max_eq_right hneg.le
  have hrho2_lt : P.rho2 < 2 / 5 := by
    rw [RickerParams.rho2_def]
    change (Real.exp (5 / 2 - 2) - 1) / (1 + Real.exp (5 / 2 - 2)) < 2 / 5
    rw [show (5 / 2 : ℝ) - 2 = 1 / 2 by norm_num]
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have heta2_lt : P.eta2 < 2 / 5 := by
    rw [RickerParams.eta2_def, htildeBeta_eq]
    exact max_lt (by norm_num) hrho2_lt
  let α : ℕ → ℝ := fun n ↦ if Even n then 7 / 10 else 3 / 4
  let β : ℕ → ℝ := fun n ↦ if Even n then 3 / 5 else 7 / 10
  let u₀ : Fin 2 → ℝ := ![1, 1]
  have hα_bar : (4 / 5 : ℝ) ∈ Set.Ioo P.eta1 1 := ⟨lt_trans heta1_lt (by norm_num), by norm_num⟩
  have hβ_bar : (4 / 5 : ℝ) ∈ Set.Ioo P.eta2 1 := ⟨lt_trans heta2_lt (by norm_num), by norm_num⟩
  have hα_under : (3 / 5 : ℝ) ∈ Set.Ioo P.eta1 (4 / 5) := ⟨heta1_lt, by norm_num⟩
  have hβ_under : (2 / 5 : ℝ) ∈ Set.Ioo P.eta2 (4 / 5) := ⟨heta2_lt, by norm_num⟩
  have hα : ∀ n, α (n + 1) ∈ Set.Ioo (3 / 5 : ℝ) (4 / 5) := fun n ↦ by
    dsimp [α]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  have hβ : ∀ n, β (n + 1) ∈ Set.Ioo (2 / 5 : ℝ) (4 / 5) := fun n ↦ by
    dsimp [β]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  have hu₀_pos : ∀ i : Fin 2, 0 < u₀ i := fun i ↦ by fin_cases i <;> simp [u₀]
  have hu₀_ne : u₀ ≠ P.equilibrium := by
    intro heq
    have h0 : u₀ 0 = P.equilibrium 0 := congrFun heq 0
    rw [RickerParams.equilibrium_zero, RickerParams.p_def] at h0
    change (1 : ℝ) = (3 - (1 / 2) * (5 / 2)) / (1 - (1 / 2) * (1 / 2)) at h0
    norm_num at h0
  exact ⟨P, 3 / 5, 4 / 5, 2 / 5, 4 / 5, α, β, u₀, hr, hs, hα_bar, hβ_bar, hα_under, hβ_under,
    hα, hβ, hu₀_pos, hu₀_ne,
    P.thm_glstab hr hs hα_bar hβ_bar hα_under hβ_under hα hβ hu₀_pos⟩

end Papers.arxiv_2512_10919
