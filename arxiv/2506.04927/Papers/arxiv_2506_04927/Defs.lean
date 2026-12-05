module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petru Jebelean, Jean Mawhin, Calin Serban,
   "Periodic solutions for p(t)-Lienard equations with a singular nonlinearity of attractive
   type", arXiv:2506.04927 (v2), https://arxiv.org/abs/2506.04927v2, DOI:
   https://doi.org/10.1016/j.jde.2026.114620. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.VariablePLaplacian.Continuation
public import PaperLib.Analysis.ODE.VariablePLaplacian.PeriodicC1Space
public import PaperLib.Analysis.ODE.VariablePLaplacian.PhiLaplacian
public import PaperLib.Analysis.ODE.VariablePLaplacian.ZeroMeanSobolev
public import PaperLib.Dynamics.FixedPoints.RealDegree

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact

/-!
# Definitions and Framework for Periodic $p(t)$-Liénard Equations

This module formalizes the core definitions, standing exponent hypotheses, sup-norm utilities,
Carathéodory and classical solution notions, continuation theorem, and lower/upper solution
definitions for periodic $p(t)$-Liénard differential equations with singular attractive
nonlinearities.

## Main declarations

* `Papers.arxiv_2506_04927.IsPeriodicExponent`: standing hypothesis $0 < T$,
  $p \in C([0, T]; (1, \infty))$, and $p(0) = p(T)$, together with extremal exponents
  `pMin` ($p_-$) and `pMax` ($p^+$).
* `Papers.arxiv_2506_04927.supNormIcc`: supremum norm $\|w\|_\infty = \sup_{t \in [0, T]} |w(t)|$
  on $[0, T]$ with compactness attainment and bounds.
* `Papers.arxiv_2506_04927.lienardRhs`, `Papers.arxiv_2506_04927.IsLienardSol`,
  `Papers.arxiv_2506_04927.IsLienardSol.pos_val`,
  `Papers.arxiv_2506_04927.IsLienardSol.integral_g_eq_integral_h`,
  `Papers.arxiv_2506_04927.isLienardSol_of_caratheodoryBvpSol`:
  positive classical $T$-periodic solution of problem `\eqref{pb1}` and integral balance.
* `Papers.arxiv_2506_04927.IsCaratheodoryBvpSol`,
  `Papers.arxiv_2506_04927.isCaratheodoryBvpSol_def`,
  `Papers.arxiv_2506_04927.isClassicalBvpSol_of_continuousOn`,
  `Papers.arxiv_2506_04927.continuationTheorem_hmmt`:
  Carathéodory periodic solution (`Definition \ref{def1}`), classical $C^1$ regularity
  (`Remark \ref{remark1}`), and continuation theorem (`Theorem \ref{thHMMT}`).
* `Papers.arxiv_2506_04927.IsLowerSol`, `Papers.arxiv_2506_04927.isLowerSol_def`,
  `Papers.arxiv_2506_04927.IsUpperSol`, `Papers.arxiv_2506_04927.isUpperSol_def`,
  `Papers.arxiv_2506_04927.IsLowerSol.of_const`,
  `Papers.arxiv_2506_04927.IsUpperSol.of_const`:
  positive lower and upper solutions (`Definition \ref{lusol}`) for `\eqref{pb1}`.

## Source correspondence

* `JeMaSe-arXiv.tex` (`arXiv:2506.04927v2`):
  * Section 1 (`\eqref{pb1}`, lines 78–91): `IsPeriodicExponent`, `lienardRhs`, `IsLienardSol`.
  * Section 2 (`\label{sectiunea2bis}`, lines 149–202): `pMin`, `pMax`, `supNormIcc`,
    `IsCaratheodoryBvpSol` (`\ref{def1}`), `isClassicalBvpSol_of_continuousOn` (`\ref{remark1}`),
    `continuationTheorem_hmmt` (`\ref{thHMMT}`).
  * Section 3 (`\label{sectiunea2}`, lines 416–420): `IsLowerSol`, `IsUpperSol` (`\ref{lusol}`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_04927

open Filter MeasureTheory PaperLib Set Topology

/-! ### 1. Variable Exponent $p(t)$ and Extremal Values $p_-, p^+$ -/

section Exponent

/-- Standing hypothesis on the period $T > 0$ and continuous periodic variable exponent
$p : [0, T] \to (1, \infty)$ with $p(0) = p(T)$. -/
def IsPeriodicExponent (T : ℝ) (p : ℝ → ℝ) : Prop :=
  0 < T ∧ ContinuousOn p (Set.Icc 0 T) ∧ (∀ t ∈ Set.Icc 0 T, 1 < p t) ∧ p 0 = p T

/-- Definitional unfolding of `IsPeriodicExponent`. -/
theorem isPeriodicExponent_def (T : ℝ) (p : ℝ → ℝ) :
    IsPeriodicExponent T p =
      (0 < T ∧ ContinuousOn p (Set.Icc 0 T) ∧ (∀ t ∈ Set.Icc 0 T, 1 < p t) ∧ p 0 = p T) :=
  rfl

/-- Positive period extracted from `IsPeriodicExponent`. -/
lemma IsPeriodicExponent.pos {T : ℝ} {p : ℝ → ℝ} (hp : IsPeriodicExponent T p) : 0 < T :=
  hp.1

/-- Nonnegative period extracted from `IsPeriodicExponent`. -/
lemma IsPeriodicExponent.nonneg {T : ℝ} {p : ℝ → ℝ} (hp : IsPeriodicExponent T p) : 0 ≤ T :=
  hp.1.le

/-- Continuity of `p` on `[0, T]` extracted from `IsPeriodicExponent`. -/
lemma IsPeriodicExponent.continuousOn {T : ℝ} {p : ℝ → ℝ} (hp : IsPeriodicExponent T p) :
    ContinuousOn p (Set.Icc 0 T) :=
  hp.2.1

/-- Strict lower bound `1 < p t` on `[0, T]` extracted from `IsPeriodicExponent`. -/
lemma IsPeriodicExponent.one_lt {T : ℝ} {p : ℝ → ℝ} (hp : IsPeriodicExponent T p) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) : 1 < p t :=
  hp.2.2.1 t ht

/-- Periodic boundary matching `p 0 = p T` extracted from `IsPeriodicExponent`. -/
lemma IsPeriodicExponent.periodic {T : ℝ} {p : ℝ → ℝ} (hp : IsPeriodicExponent T p) :
    p 0 = p T :=
  hp.2.2.2

/-- Minimum exponent $p_- := \min_{t \in [0, T]} p(t)$ on $[0, T]$ (Section 2, line 150). -/
noncomputable def pMin (T : ℝ) (p : ℝ → ℝ) : ℝ :=
  sInf (p '' Set.Icc 0 T)

/-- Maximum exponent $p^+ := \max_{t \in [0, T]} p(t)$ on $[0, T]$ (Section 2, line 150). -/
noncomputable def pMax (T : ℝ) (p : ℝ → ℝ) : ℝ :=
  sSup (p '' Set.Icc 0 T)

/-- Unfolding lemma for `pMin`. -/
theorem pMin_def (T : ℝ) (p : ℝ → ℝ) : pMin T p = sInf (p '' Set.Icc 0 T) := rfl

/-- Unfolding lemma for `pMax`. -/
theorem pMax_def (T : ℝ) (p : ℝ → ℝ) : pMax T p = sSup (p '' Set.Icc 0 T) := rfl

/-- Attainment of `pMin T p` on the compact interval `[0, T]`. -/
theorem exists_eq_pMin {T : ℝ} {p : ℝ → ℝ} (hp : IsPeriodicExponent T p) :
    ∃ t ∈ Set.Icc 0 T, p t = pMin T p := by
  have hne : (Set.Icc (0 : ℝ) T).Nonempty := ⟨0, Set.left_mem_Icc.mpr hp.nonneg⟩
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn hne hp.continuousOn
  refine ⟨t, ht, le_antisymm ?_ (csInf_le ⟨1, ?_⟩ ⟨t, ht, rfl⟩)⟩
  · exact le_csInf (hne.image p) (fun _ ⟨s, hs, hEq⟩ ↦ hEq ▸ hmin hs)
  · rintro _ ⟨s, hs, rfl⟩; exact (hp.one_lt hs).le

/-- Attainment of `pMax T p` on the compact interval `[0, T]`. -/
theorem exists_eq_pMax {T : ℝ} {p : ℝ → ℝ} (hp : IsPeriodicExponent T p) :
    ∃ t ∈ Set.Icc 0 T, p t = pMax T p := by
  have hne : (Set.Icc (0 : ℝ) T).Nonempty := ⟨0, Set.left_mem_Icc.mpr hp.nonneg⟩
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hp.continuousOn
  have hbdd : BddAbove (p '' Set.Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn hp.continuousOn).bddAbove
  refine ⟨t, ht, le_antisymm (le_csSup hbdd ⟨t, ht, rfl⟩) ?_⟩
  exact csSup_le (hne.image p) (fun _ ⟨s, hs, hEq⟩ ↦ hEq ▸ hmax hs)

/-- Lower bound `pMin T p ≤ p t` for every `t ∈ [0, T]`. -/
theorem pMin_le {T : ℝ} {p : ℝ → ℝ} (hp : IsPeriodicExponent T p) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) : pMin T p ≤ p t := by
  refine csInf_le ⟨1, ?_⟩ ⟨t, ht, rfl⟩
  rintro _ ⟨s, hs, rfl⟩; exact (hp.one_lt hs).le

/-- Upper bound `p t ≤ pMax T p` for every `t ∈ [0, T]`. -/
theorem le_pMax {T : ℝ} {p : ℝ → ℝ} (hp : IsPeriodicExponent T p) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) : p t ≤ pMax T p := by
  have hbdd : BddAbove (p '' Set.Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn hp.continuousOn).bddAbove
  exact le_csSup hbdd ⟨t, ht, rfl⟩

/-- Strict lower bound `1 < pMin T p` on `[0, T]`. -/
theorem one_lt_pMin {T : ℝ} {p : ℝ → ℝ} (hp : IsPeriodicExponent T p) : 1 < pMin T p := by
  obtain ⟨t, ht, hEq⟩ := exists_eq_pMin hp
  rw [← hEq]; exact hp.one_lt ht

/-- Ordering `pMin T p ≤ pMax T p` on `[0, T]`. -/
theorem pMin_le_pMax {T : ℝ} {p : ℝ → ℝ} (hp : IsPeriodicExponent T p) : pMin T p ≤ pMax T p :=
  (pMin_le hp (Set.left_mem_Icc.mpr hp.nonneg)).trans (le_pMax hp (Set.left_mem_Icc.mpr hp.nonneg))

/-- Strict lower bound `1 < pMax T p` on `[0, T]`. -/
theorem one_lt_pMax {T : ℝ} {p : ℝ → ℝ} (hp : IsPeriodicExponent T p) : 1 < pMax T p :=
  (one_lt_pMin hp).trans_le (pMin_le_pMax hp)

end Exponent

/-! ### 2. Supremum Norm on $[0, T]$ -/

section SupNorm

/-- Supremum norm $\|w\|_\infty = \sup_{t \in [0, T]} |w(t)|$ of a function $w : \mathbb{R} \to
\mathbb{R}$ on $[0, T]$ (Section 2, line 149). -/
noncomputable def supNormIcc (T : ℝ) (w : ℝ → ℝ) : ℝ :=
  sSup ((fun t ↦ |w t|) '' Set.Icc 0 T)

/-- Unfolding lemma for `supNormIcc`. -/
theorem supNormIcc_def (T : ℝ) (w : ℝ → ℝ) :
    supNormIcc T w = sSup ((fun t ↦ |w t|) '' Set.Icc 0 T) := rfl

/-- Nonnegativity of `supNormIcc T w`. -/
theorem supNormIcc_nonneg (T : ℝ) (w : ℝ → ℝ) : 0 ≤ supNormIcc T w :=
  Real.sSup_nonneg fun _ ⟨t, _, hEq⟩ ↦ hEq ▸ abs_nonneg (w t)

/-- Pointwise bound `|w t| ≤ supNormIcc T w` for `w` continuous on `[0, T]` and `t ∈ [0, T]`. -/
theorem abs_le_supNormIcc {T : ℝ} {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 0 T)) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) : |w t| ≤ supNormIcc T w := by
  have hbdd : BddAbove ((fun s ↦ |w s|) '' Set.Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn hw.abs).bddAbove
  exact le_csSup hbdd ⟨t, ht, rfl⟩

/-- Upper bound on `supNormIcc T w` from a uniform pointwise bound on `[0, T]`. -/
theorem supNormIcc_le_of_forall {T : ℝ} (hT : 0 ≤ T) {w : ℝ → ℝ} {C : ℝ}
    (hC : ∀ t ∈ Set.Icc 0 T, |w t| ≤ C) : supNormIcc T w ≤ C := by
  have hne : ((fun s ↦ |w s|) '' Set.Icc 0 T).Nonempty :=
    ⟨|w 0|, 0, Set.left_mem_Icc.mpr hT, rfl⟩
  exact csSup_le hne fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ hC t ht

/-- Attainment of `supNormIcc T w` on `[0, T]` for continuous `w`. -/
theorem exists_eq_supNormIcc {T : ℝ} (hT : 0 ≤ T) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 T)) :
    ∃ t ∈ Set.Icc 0 T, |w t| = supNormIcc T w := by
  have hne : (Set.Icc (0 : ℝ) T).Nonempty := ⟨0, Set.left_mem_Icc.mpr hT⟩
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hw.abs
  refine ⟨t, ht, le_antisymm (abs_le_supNormIcc hw ht) ?_⟩
  exact supNormIcc_le_of_forall hT fun s hs ↦ hmax hs

/-- For `u : ODE.PeriodicC1 T` (`0 ≤ T`),
`‖u‖ = supNormIcc T (u.val hT) + supNormIcc T (u.derivVal hT)`. -/
theorem norm_periodicC1_eq_supNormIcc {T : ℝ} (hT : 0 ≤ T) (u : ODE.PeriodicC1 T) :
    ‖u‖ = supNormIcc T (u.val hT) + supNormIcc T (u.derivVal hT) := by
  rw [ODE.PeriodicC1.norm_eq]
  congr 1
  · refine le_antisymm ?_ ?_
    · rw [ContinuousMap.norm_le _ (supNormIcc_nonneg T _)]
      intro t
      rw [Real.norm_eq_abs, ← ODE.PeriodicC1.val_of_mem_Icc u hT t.2]
      exact abs_le_supNormIcc (u.continuous_val hT).continuousOn t.2
    · refine supNormIcc_le_of_forall hT fun t ht ↦ ?_
      rw [ODE.PeriodicC1.val_of_mem_Icc u hT ht]
      simpa [Real.norm_eq_abs] using u.toFun.norm_coe_le_norm ⟨t, ht⟩
  · refine le_antisymm ?_ ?_
    · rw [ContinuousMap.norm_le _ (supNormIcc_nonneg T _)]
      intro t
      rw [Real.norm_eq_abs, ← ODE.PeriodicC1.derivVal_of_mem_Icc u hT t.2]
      exact abs_le_supNormIcc (u.continuous_derivVal hT).continuousOn t.2
    · refine supNormIcc_le_of_forall hT fun t ht ↦ ?_
      rw [ODE.PeriodicC1.derivVal_of_mem_Icc u hT ht]
      simpa [Real.norm_eq_abs] using u.derivFun.norm_coe_le_norm ⟨t, ht⟩

end SupNorm

/-! ### 3. Problem Statements, Classical Regularity, and Continuation Theorem -/

section ProblemDefinitions

/-- Right-hand side $\ell(t, x, y) = h(t) - f(x) y - g(x)$ of the $p(t)$-Liénard equation
rewritten in the form $(\phi_{p(t)}(u'))' = \ell(t, u, u')$. -/
def lienardRhs (f g h : ℝ → ℝ) (t x y : ℝ) : ℝ :=
  h t - f x * y - g x

/-- Definitional unfolding of `lienardRhs`. -/
theorem lienardRhs_def (f g h : ℝ → ℝ) (t x y : ℝ) :
    lienardRhs f g h t x y = h t - f x * y - g x := rfl

/-- Evaluation formula for `lienardRhs`. -/
@[simp, grind =]
theorem lienardRhs_apply (f g h : ℝ → ℝ) (t x y : ℝ) :
    lienardRhs f g h t x y = h t - f x * y - g x := rfl

/-- A positive classical $T$-periodic solution of the $p(t)$-Liénard problem: a function
$u \in C_T^1$ taking values in $(0, \infty)$ on $[0, T]$ such that
$t \mapsto \phi_{p(t)}(u'(t))$ is $C^1$ on $[0, T]$ and satisfies
$(\phi_{p(t)}(u'(t)))' + f(u(t)) u'(t) + g(u(t)) = h(t)$ everywhere on $[0, T]$. -/
def IsLienardSol (T : ℝ) (p f g h : ℝ → ℝ) (u : ODE.PeriodicC1 T) : Prop :=
  ∃ hT : 0 < T,
    (∀ t ∈ Set.Icc 0 T, 0 < u.val hT.le t) ∧
    ContinuousOn
      (fun t ↦ h t - f (u.val hT.le t) * u.derivVal hT.le t - g (u.val hT.le t))
      (Set.Icc 0 T) ∧
    ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s ↦ ODE.phiPower (p s) (u.derivVal hT.le s))
        (h t - f (u.val hT.le t) * u.derivVal hT.le t - g (u.val hT.le t))
        (Set.Icc 0 T) t

/-- Definitional unfolding of `IsLienardSol`. -/
theorem isLienardSol_def (T : ℝ) (p f g h : ℝ → ℝ) (u : ODE.PeriodicC1 T) :
    IsLienardSol T p f g h u =
      (∃ hT : 0 < T,
        (∀ t ∈ Set.Icc 0 T, 0 < u.val hT.le t) ∧
        ContinuousOn
          (fun t ↦ h t - f (u.val hT.le t) * u.derivVal hT.le t - g (u.val hT.le t))
          (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc 0 T,
          HasDerivWithinAt (fun s ↦ ODE.phiPower (p s) (u.derivVal hT.le s))
            (h t - f (u.val hT.le t) * u.derivVal hT.le t - g (u.val hT.le t))
            (Set.Icc 0 T) t) := rfl

/-- Positivity of `u` on `[0, T]` extracted from `IsLienardSol`. -/
lemma IsLienardSol.pos_val {T : ℝ} {p f g h : ℝ → ℝ} {u : ODE.PeriodicC1 T}
    (hsol : IsLienardSol T p f g h u) (hT : 0 ≤ T) :
    ∀ t ∈ Set.Icc 0 T, 0 < u.val hT t :=
  hsol.2.1

/-- Carathéodory periodic solution of $(\phi_{p(t)}(u'))' = \ell(t, u, u')$: $u \in C_T^1$ with
$t \mapsto \phi_{p(t)}(u'(t))$ absolutely continuous on $[0, T]$ and
$(\phi_{p(t)}(u'(t)))' = \ell(t, u(t), u'(t))$ for Lebesgue-a.e. $t \in [0, T]$. -/
abbrev IsCaratheodoryBvpSol (T : ℝ) (p : ℝ → ℝ) (ℓ : ℝ → ℝ → ℝ → ℝ)
    (u : ODE.PeriodicC1 T) : Prop :=
  ODE.IsPeriodicPLaplacianSol T p ℓ u

/-- Definitional unfolding of `IsCaratheodoryBvpSol`. -/
theorem isCaratheodoryBvpSol_def (T : ℝ) (p : ℝ → ℝ) (ℓ : ℝ → ℝ → ℝ → ℝ)
    (u : ODE.PeriodicC1 T) :
    IsCaratheodoryBvpSol T p ℓ u = ODE.IsPeriodicPLaplacianSol T p ℓ u := rfl

/-- Classical regularity for continuous right-hand sides: if
$\ell : [0, T] \times \mathbb{R}^2 \to \mathbb{R}$ is continuous and $u \in C_T^1$ is a
Carathéodory periodic solution of $(\phi_{p(t)}(u'))' = \ell(t, u, u')$, then
$t \mapsto \phi_{p(t)}(u'(t))$ is classically differentiable everywhere on $[0, T]$ with continuous
derivative $\ell(t, u(t), u'(t))$. -/
theorem isClassicalBvpSol_of_continuousOn {T : ℝ} (hT : 0 < T) {p : ℝ → ℝ}
    {ℓ : ℝ → ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ ℓ q.1 q.2.1 q.2.2) (Set.Icc 0 T ×ˢ Set.univ))
    {u : ODE.PeriodicC1 T} (hsol : IsCaratheodoryBvpSol T p ℓ u) :
    ContinuousOn (fun t ↦ ℓ t (u.val hT.le t) (u.derivVal hT.le t)) (Set.Icc 0 T) ∧
      ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun s ↦ ODE.phiPower (p s) (u.derivVal hT.le s))
          (ℓ t (u.val hT.le t) (u.derivVal hT.le t)) (Set.Icc 0 T) t :=
  ⟨hcont.comp (continuousOn_id.prodMk ((u.continuous_val hT.le).continuousOn.prodMk
      (u.continuous_derivVal hT.le).continuousOn)) fun _ ht ↦ ⟨ht, trivial⟩,
   fun _ ht ↦ ODE.hasDerivWithinAt_phiPower_of_continuousOn hT hcont hsol ht⟩

/-- Continuation theorem of García-Huidobro, Manásevich, Mawhin, and Tanaka for the periodic
variable-exponent boundary value problem $(\phi_{p(t)}(u'))' = \ell(t, u, u')$ on a bounded open
subset $\Omega \subset C_T^1$. -/
theorem continuationTheorem_hmmt {T : ℝ} {p : ℝ → ℝ} (hp : IsPeriodicExponent T p)
    {ℓ : ℝ → ℝ → ℝ → ℝ} (hℓ : ODE.IsCaratheodoryOn T ℓ)
    {Ω : Set (ODE.PeriodicC1 T)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hH₁ : ∀ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ u ∈ frontier Ω,
      ¬ IsCaratheodoryBvpSol T p (fun t x y ↦ lam * ℓ t x y) u)
    (hH₂ : ∀ a ∈ (ODE.PeriodicC1.const T) ⁻¹' frontier Ω,
      ODE.intervalMean T (fun t ↦ ℓ t a 0) ≠ 0)
    (hH₃ : Dynamics.brouwerDegree1D (fun a ↦ ODE.intervalMean T (fun t ↦ ℓ t a 0))
      ((ODE.PeriodicC1.const T) ⁻¹' Ω) 0 ≠ 0) :
    ∃ u ∈ closure Ω, IsCaratheodoryBvpSol T p ℓ u :=
  ODE.exists_periodicPLaplacianSol_of_brouwerDegree_ne_zero
    hp.pos hp.continuousOn hp.2.2.1 hp.periodic hℓ hΩ_open hΩ_bdd hH₁ hH₂ hH₃

/-- Construct a positive classical $T$-periodic solution of the $p(t)$-Liénard problem from a
positive Carathéodory periodic solution of an auxiliary continuous problem whose right-hand side
matches `lienardRhs` along `(t, u(t), u'(t))`. -/
theorem isLienardSol_of_caratheodoryBvpSol {T : ℝ} {p f g h : ℝ → ℝ}
    (hp : IsPeriodicExponent T p) {ℓ : ℝ → ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ ℓ q.1 q.2.1 q.2.2) (Set.Icc 0 T ×ˢ Set.univ))
    {u : ODE.PeriodicC1 T} (hsol : IsCaratheodoryBvpSol T p ℓ u)
    (hpos : ∀ t ∈ Set.Icc 0 T, 0 < u.val hp.nonneg t)
    (heq : ∀ t ∈ Set.Icc 0 T,
      ℓ t (u.val hp.nonneg t) (u.derivVal hp.nonneg t) =
        lienardRhs f g h t (u.val hp.nonneg t) (u.derivVal hp.nonneg t)) :
    IsLienardSol T p f g h u := by
  have hclass := isClassicalBvpSol_of_continuousOn hp.pos hcont hsol
  refine ⟨hp.pos, hpos, hclass.1.congr fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact (lienardRhs_apply f g h t (u.val hp.nonneg t) (u.derivVal hp.nonneg t)).symm.trans
      (heq t ht).symm
  · have hd := hclass.2 t ht
    rwa [heq t ht] at hd

/-- Integrating the differential equation of a positive classical $T$-periodic $p(t)$-Liénard
solution over $[0, T]$ yields $\int_0^T g(u(t))\,dt = \int_0^T h(t)\,dt$. -/
theorem IsLienardSol.integral_g_eq_integral_h {T : ℝ} {p f g h : ℝ → ℝ}
    (hp : IsPeriodicExponent T p) (hf : ContinuousOn f (Set.Ici 0))
    (hg : ContinuousOn g (Set.Ioi 0)) (hh : ContinuousOn h (Set.Icc 0 T))
    {u : ODE.PeriodicC1 T} (hsol : IsLienardSol T p f g h u) :
    ∫ t in (0 : ℝ)..T, g (u.val hp.nonneg t) = ∫ t in (0 : ℝ)..T, h t := by
  rcases hsol with ⟨_, hpos, _, hderiv⟩
  have hf_ext : Continuous (fun x : ℝ ↦ f (max x 0)) :=
    hf.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _
  let F : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, f (max s 0)
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (f (max x 0)) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hf_ext.intervalIntegrable 0 x)
      (hf_ext.stronglyMeasurableAtFilter volume (𝓝 x)) hf_ext.continuousAt
  have hFu_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s ↦ F (u.val hp.nonneg s))
        (f (u.val hp.nonneg t) * u.derivVal hp.nonneg t) (Set.Icc 0 T) t := by
    intro t ht
    have hcomp := (hF_deriv (u.val hp.nonneg t)).comp_hasDerivWithinAt t
      (u.hasDerivWithinAt_val hp.pos ht)
    rwa [max_eq_left (hpos t ht).le] at hcomp
  have hFu_int : ∫ t in (0 : ℝ)..T, f (u.val hp.nonneg t) * u.derivVal hp.nonneg t = 0 := by
    have hcont_fu : ContinuousOn (fun t ↦ f (u.val hp.nonneg t) * u.derivVal hp.nonneg t)
        (Set.Icc 0 T) :=
      ((hf_ext.comp (u.continuous_val hp.nonneg)).continuousOn.congr fun t ht ↦ by
        dsimp; rw [max_eq_left (hpos t ht).le]).mul (u.continuous_derivVal hp.nonneg).continuousOn
    have hF_cont : Continuous (fun x : ℝ ↦ F x) :=
      intervalIntegral.continuous_primitive (fun a b ↦ hf_ext.intervalIntegrable a b) 0
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp.nonneg
      (hF_cont.comp (u.continuous_val hp.nonneg)).continuousOn
      (fun s hs ↦ (hFu_deriv s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
      (hcont_fu.intervalIntegrable_of_Icc hp.nonneg)
    dsimp only [Function.comp_apply] at hftc
    rw [u.val_zero_eq_val_T hp.nonneg, sub_self] at hftc
    exact hftc
  have hg_cont : ContinuousOn (fun t ↦ g (u.val hp.nonneg t)) (Set.Icc 0 T) :=
    hg.comp (u.continuous_val hp.nonneg).continuousOn fun t ht ↦ hpos t ht
  have hfu_cont : ContinuousOn (fun t ↦ f (u.val hp.nonneg t) * u.derivVal hp.nonneg t)
      (Set.Icc 0 T) :=
    (hf.comp (u.continuous_val hp.nonneg).continuousOn fun t ht ↦ (hpos t ht).le).mul
      (u.continuous_derivVal hp.nonneg).continuousOn
  have hrhs_int : IntervalIntegrable
      (fun t ↦ h t - f (u.val hp.nonneg t) * u.derivVal hp.nonneg t - g (u.val hp.nonneg t))
      volume 0 T :=
    ((hh.sub hfu_cont).sub hg_cont).intervalIntegrable_of_Icc hp.nonneg
  have hphi_cont : ContinuousOn (fun s ↦ ODE.phiPower (p s) (u.derivVal hp.nonneg s))
      (Set.Icc 0 T) :=
    ODE.continuousOn_phiPower_comp hp.continuousOn hp.2.2.1
      (u.continuous_derivVal hp.nonneg).continuousOn
  have hphi_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp.nonneg hphi_cont
    (fun s hs ↦ (hderiv s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)) hrhs_int
  rw [← hp.periodic, ← u.derivVal_zero_eq_derivVal_T hp.nonneg, sub_self] at hphi_ftc
  have hsub1 := intervalIntegral.integral_sub (μ := volume)
    ((hh.sub hfu_cont).intervalIntegrable_of_Icc hp.nonneg)
    (hg_cont.intervalIntegrable_of_Icc hp.nonneg)
  have hsub2 := intervalIntegral.integral_sub (μ := volume)
    (hh.intervalIntegrable_of_Icc hp.nonneg)
    (hfu_cont.intervalIntegrable_of_Icc hp.nonneg)
  dsimp only [Pi.sub_apply] at hsub1 hsub2
  linarith

end ProblemDefinitions

/-! ### 4. Lower and Upper Solutions -/

section LowerUpperDefinitions

/-- A positive lower solution of the $p(t)$-Liénard periodic boundary value problem: a $C^1$
function $\alpha : [0, T] \to (0, \infty)$ with continuous derivative $\alpha'$ on $[0, T]$,
$t \mapsto \phi_{p(t)}(\alpha'(t))$ in $C^1([0, T])$, $\alpha(0) = \alpha(T)$,
$\alpha'(0) \ge \alpha'(T)$, and
$(\phi_{p(t)}(\alpha'(t)))' + f(\alpha(t))\alpha'(t) + g(\alpha(t)) \ge h(t)$
for all $t \in [0, T]$. -/
def IsLowerSol (T : ℝ) (p f g h : ℝ → ℝ) (α : ℝ → ℝ) : Prop :=
  0 < T ∧
    (∀ t ∈ Set.Icc 0 T, 0 < α t) ∧
    ∃ α' dϕα : ℝ → ℝ,
      ContinuousOn α (Set.Icc 0 T) ∧
      ContinuousOn α' (Set.Icc 0 T) ∧
      ContinuousOn dϕα (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt α (α' t) (Set.Icc 0 T) t) ∧
      (∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun s ↦ ODE.phiPower (p s) (α' s)) (dϕα t) (Set.Icc 0 T) t) ∧
      α 0 = α T ∧
      α' T ≤ α' 0 ∧
      ∀ t ∈ Set.Icc 0 T, h t ≤ dϕα t + f (α t) * α' t + g (α t)

/-- Definitional unfolding of `IsLowerSol`. -/
theorem isLowerSol_def (T : ℝ) (p f g h : ℝ → ℝ) (α : ℝ → ℝ) :
    IsLowerSol T p f g h α =
      (0 < T ∧
        (∀ t ∈ Set.Icc 0 T, 0 < α t) ∧
        ∃ α' dϕα : ℝ → ℝ,
          ContinuousOn α (Set.Icc 0 T) ∧
          ContinuousOn α' (Set.Icc 0 T) ∧
          ContinuousOn dϕα (Set.Icc 0 T) ∧
          (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt α (α' t) (Set.Icc 0 T) t) ∧
          (∀ t ∈ Set.Icc 0 T,
            HasDerivWithinAt (fun s ↦ ODE.phiPower (p s) (α' s)) (dϕα t) (Set.Icc 0 T) t) ∧
          α 0 = α T ∧
          α' T ≤ α' 0 ∧
          ∀ t ∈ Set.Icc 0 T, h t ≤ dϕα t + f (α t) * α' t + g (α t)) := rfl

/-- A positive upper solution of the $p(t)$-Liénard periodic boundary value problem: a $C^1$
function $\beta : [0, T] \to (0, \infty)$ with continuous derivative $\beta'$ on $[0, T]$,
$t \mapsto \phi_{p(t)}(\beta'(t))$ in $C^1([0, T])$, $\beta(0) = \beta(T)$,
$\beta'(0) \le \beta'(T)$, and
$(\phi_{p(t)}(\beta'(t)))' + f(\beta(t))\beta'(t) + g(\beta(t)) \le h(t)$
for all $t \in [0, T]$. -/
def IsUpperSol (T : ℝ) (p f g h : ℝ → ℝ) (β : ℝ → ℝ) : Prop :=
  0 < T ∧
    (∀ t ∈ Set.Icc 0 T, 0 < β t) ∧
    ∃ β' dϕβ : ℝ → ℝ,
      ContinuousOn β (Set.Icc 0 T) ∧
      ContinuousOn β' (Set.Icc 0 T) ∧
      ContinuousOn dϕβ (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt β (β' t) (Set.Icc 0 T) t) ∧
      (∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun s ↦ ODE.phiPower (p s) (β' s)) (dϕβ t) (Set.Icc 0 T) t) ∧
      β 0 = β T ∧
      β' 0 ≤ β' T ∧
      ∀ t ∈ Set.Icc 0 T, dϕβ t + f (β t) * β' t + g (β t) ≤ h t

/-- Definitional unfolding of `IsUpperSol`. -/
theorem isUpperSol_def (T : ℝ) (p f g h : ℝ → ℝ) (β : ℝ → ℝ) :
    IsUpperSol T p f g h β =
      (0 < T ∧
        (∀ t ∈ Set.Icc 0 T, 0 < β t) ∧
        ∃ β' dϕβ : ℝ → ℝ,
          ContinuousOn β (Set.Icc 0 T) ∧
          ContinuousOn β' (Set.Icc 0 T) ∧
          ContinuousOn dϕβ (Set.Icc 0 T) ∧
          (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt β (β' t) (Set.Icc 0 T) t) ∧
          (∀ t ∈ Set.Icc 0 T,
            HasDerivWithinAt (fun s ↦ ODE.phiPower (p s) (β' s)) (dϕβ t) (Set.Icc 0 T) t) ∧
          β 0 = β T ∧
          β' 0 ≤ β' T ∧
          ∀ t ∈ Set.Icc 0 T, dϕβ t + f (β t) * β' t + g (β t) ≤ h t) := rfl

/-- Any positive constant $\alpha > 0$ satisfying $g(\alpha) \ge h(t)$ on $[0, T]$ is a lower
solution of the $p(t)$-Liénard problem. -/
theorem IsLowerSol.of_const {T : ℝ} (hT : 0 < T) {p f g h : ℝ → ℝ} {α : ℝ}
    (hα : 0 < α) (hgα : ∀ t ∈ Set.Icc 0 T, h t ≤ g α) :
    IsLowerSol T p f g h (fun _ ↦ α) := by
  refine ⟨hT, fun _ _ ↦ hα, fun _ ↦ 0, fun _ ↦ 0, continuousOn_const, continuousOn_const,
    continuousOn_const, fun t _ ↦ hasDerivWithinAt_const t _ α, ?_, rfl, le_rfl, ?_⟩
  · intro t _
    have hzero : (fun s ↦ ODE.phiPower (p s) (0 : ℝ)) = fun _ ↦ 0 := funext fun s ↦ by simp
    rw [hzero]
    exact hasDerivWithinAt_const t _ 0
  · intro t ht
    simpa using hgα t ht

/-- Any positive constant $\beta > 0$ satisfying $g(\beta) \le h(t)$ on $[0, T]$ is an upper
solution of the $p(t)$-Liénard problem. -/
theorem IsUpperSol.of_const {T : ℝ} (hT : 0 < T) {p f g h : ℝ → ℝ} {β : ℝ}
    (hβ : 0 < β) (hgβ : ∀ t ∈ Set.Icc 0 T, g β ≤ h t) :
    IsUpperSol T p f g h (fun _ ↦ β) := by
  refine ⟨hT, fun _ _ ↦ hβ, fun _ ↦ 0, fun _ ↦ 0, continuousOn_const, continuousOn_const,
    continuousOn_const, fun t _ ↦ hasDerivWithinAt_const t _ β, ?_, rfl, le_rfl, ?_⟩
  · intro t _
    have hzero : (fun s ↦ ODE.phiPower (p s) (0 : ℝ)) = fun _ ↦ 0 := funext fun s ↦ by simp
    rw [hzero]
    exact hasDerivWithinAt_const t _ 0
  · intro t ht
    simpa using hgβ t ht

end LowerUpperDefinitions

end Papers.arxiv_2506_04927
