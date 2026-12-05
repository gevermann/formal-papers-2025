module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifei Li, Wenjun Ying, Yulin Zhang, "A
   structure-preserving parametric finite element method with optimal energy stability condition
   for anisotropic surface diffusion", arXiv:2501.16660 (v1), https://arxiv.org/abs/2501.16660,
   DOI: https://doi.org/10.1007/s10915-025-02996-w. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Minimal Stabilizing Function for Anisotropic Surface Diffusion (`arXiv:2501.16660v1`)

This module formalizes the analytical construction, existence, and explicit global upper bound of
the minimal stabilizing function $k_0(\theta)$ for structure-preserving parametric finite element
discretizations of two-dimensional anisotropic surface diffusion (`arXiv:2501.16660v1`, Sections
4.1 and 5) with $2\pi$-periodic $C^2$ surface energy density $\gamma : \mathbb{R} \to \mathbb{R}$
under standard Lean axioms.

Given a surface energy density $\gamma$, we introduce the auxiliary trigonometric functions
$$
  P_\alpha(\phi, \theta) = \gamma(\theta) - \gamma'(\theta) \sin(2\phi) + \alpha \sin^2\phi,
  \qquad
  Q(\phi, \theta) = \gamma(\theta - \phi) + \gamma(\theta) \cos\phi - \gamma'(\theta) \sin\phi,
$$
and define the minimal stabilizing function
$$
  k_0(\theta) = \inf\bigl\{\alpha \ge 0 \;\big|\;
    \forall \phi \in \mathbb{R},\; Q(\phi, \theta)^2 \le 4 \gamma(\theta) P_\alpha(\phi, \theta)
  \bigr\}.
$$
Under the optimal local energy stability condition
$3\gamma(\theta) - \gamma(\theta - \pi) \ge 0$, we establish:
1. Automatic pointwise nonnegativity $\gamma(\theta) \ge 0$ for $2\pi$-periodic $\gamma$.
2. A tight quadratic gradient bound $|f'(x) y| \le f(x) + \frac{C}{2} y^2$ for nonnegative $C^2$
   functions whose second derivative is bounded in absolute value by $C$.
3. The sharp coupled bound $|Q(\phi, \theta)| \le |P_{A(\theta)}(\phi, \theta) + \gamma(\theta)|$
   with
   $A(\theta) = \frac{\pi^2}{8}\bigl(5 \sup |\gamma''| + 5|\gamma'(\theta)| + \gamma(\theta)\bigr)$.
4. Nonemptiness and closedness of the stabilizing parameter set when $\gamma(\theta) > 0$,
   attainment of the infimum by $k_0(\theta)$, $2\pi$-periodicity of $k_0$, and the explicit
   upper bound
   $$
     k_0(\theta) \le
       \frac{A(\theta)^2 + 4\gamma(\theta) A(\theta) + 4|\gamma'(\theta)|^2}{4\gamma(\theta)},
   $$
   yielding global boundedness of $k_0$ when $\gamma > 0$ everywhere.
5. Benchmarks and hypothesis sharpness: $k_0 \equiv 0$ in the positive isotropic case
   $\gamma \equiv c > 0$, joint satisfaction of all hypotheses on the strongly anisotropic
   threshold profile $\gamma(\theta) = 1 + \frac{1}{2}\cos(3\theta)$, and emptiness of the
   stabilizing set at $\theta = 0$ for $\gamma(\theta) = \sin^4\theta$, showing that strict
   positivity $\gamma(\theta) > 0$ cannot be dropped.

## Main declarations

* `Papers.arxiv_2501_16660.auxP`: auxiliary function $P_\alpha(\phi, \theta)$.
* `Papers.arxiv_2501_16660.auxQ`: auxiliary function $Q(\phi, \theta)$.
* `Papers.arxiv_2501_16660.secondDerivSup`: global supremum $\sup_{x \in \mathbb{R}} |f''(x)|$.
* `Papers.arxiv_2501_16660.stabilizingBoundAux`: auxiliary quantity $A(\theta)$.
* `Papers.arxiv_2501_16660.stabilizingUpperBound`: explicit upper bound $K(\theta)$ for $k_0$.
* `Papers.arxiv_2501_16660.stabilizingSet`: admissible stabilizing parameters $\alpha \ge 0$.
* `Papers.arxiv_2501_16660.minStabilizingFun`: minimal stabilizing function $k_0(\theta)$.
* `Papers.arxiv_2501_16660.nonneg_of_three_mul_sub_shift_pi_nonneg`: nonnegativity $\gamma \ge 0$
  from periodicity and $3\gamma(\theta) - \gamma(\theta - \pi) \ge 0$.
* `Papers.arxiv_2501_16660.abs_deriv_mul_le_add_half_mul_sq`: tight first-derivative estimate for
  nonnegative $2\pi$-periodic $C^2$ functions.
* `Papers.arxiv_2501_16660.abs_auxQ_le_abs_auxP_add`: coupled sharp bound on $|Q(\phi, \theta)|$.
* `Papers.arxiv_2501_16660.minStabilizingFun_mem_stabilizingSet`: attainment of the stabilizing
  inequality at $\alpha = k_0(\theta)$.
* `Papers.arxiv_2501_16660.minStabilizingFun_le_stabilizingUpperBound`: explicit global upper
  bound $k_0(\theta) \le K(\theta)$.
* `Papers.arxiv_2501_16660.bddAbove_range_minStabilizingFun`: uniform boundedness of $k_0$.
* `Papers.arxiv_2501_16660.minStabilizingFun_const_pos`: $k_0 \equiv 0$ for positive constant
  $\gamma$.
* `Papers.arxiv_2501_16660.stabilizingSet_sin_pow_four_zero`: sharpness of strict positivity
  $\gamma > 0$.

## Source correspondence (`arXiv:2501.16660v1`, `SymPFEM.tex`)

* `\eqref{eqn:auxiliary func}`, `\eqref{eqn:auxiliary func P}`:
  `Papers.arxiv_2501_16660.auxP`
* `\eqref{eqn:auxiliary func Q}`: `Papers.arxiv_2501_16660.auxQ`
* `\eqref{eqn:minimal stab func}`: `Papers.arxiv_2501_16660.stabilizingSet`,
  `Papers.arxiv_2501_16660.minStabilizingFun`
* `\eqref{eqn:A theta}`: `Papers.arxiv_2501_16660.stabilizingBoundAux`
* `\eqref{eqn:upper bound}`, `\label{thm:minimal stab func well-defined}`:
  `Papers.arxiv_2501_16660.stabilizingUpperBound`,
  `Papers.arxiv_2501_16660.minStabilizingFun_mem_stabilizingSet`,
  `Papers.arxiv_2501_16660.minStabilizingFun_le_stabilizingUpperBound`,
  `Papers.arxiv_2501_16660.minStabilizingFun_le_div`,
  `Papers.arxiv_2501_16660.bddAbove_range_minStabilizingFun`
* `\label{lma:tight estimate lemma}`, `\eqref{eqn:sharp estimate lemma}`, `\eqref{eqn:poly of y}`:
  `Papers.arxiv_2501_16660.apply_add_le_add_deriv_mul_add_half_sq`,
  `Papers.arxiv_2501_16660.abs_deriv_mul_le_add_half_mul_sq_of_bound`,
  `Papers.arxiv_2501_16660.abs_deriv_mul_le_add_half_mul_sq`
* `\label{lma:est of Q}`, `\eqref{eqn:case 1}`, `\eqref{eqn:case 2}`:
  `Papers.arxiv_2501_16660.neg_auxP_sub_le_auxQ`,
  `Papers.arxiv_2501_16660.auxQ_le_auxP_add`,
  `Papers.arxiv_2501_16660.abs_auxQ_le_auxP_add`,
  `Papers.arxiv_2501_16660.abs_auxQ_le_abs_auxP_add`
-/

public section

namespace Papers.arxiv_2501_16660

open scoped ContDiff

/-! ### Auxiliary functions, second-derivative supremum, and minimal stabilizing function -/

/-- The auxiliary trigonometric function
`P_α(ϕ, θ) = γ(θ) - γ'(θ) sin(2ϕ) + α sin²(ϕ)` associated with a surface energy density `γ` and
stabilizing parameter `α`. -/
noncomputable def auxP (γ : ℝ → ℝ) (α ϕ θ : ℝ) : ℝ :=
  γ θ - deriv γ θ * Real.sin (2 * ϕ) + α * Real.sin ϕ ^ 2

/-- Definitional expansion of `auxP`. -/
theorem auxP_def (γ : ℝ → ℝ) (α ϕ θ : ℝ) :
    auxP γ α ϕ θ = γ θ - deriv γ θ * Real.sin (2 * ϕ) + α * Real.sin ϕ ^ 2 := by rfl

/-- The auxiliary angular difference function
`Q(ϕ, θ) = γ(θ - ϕ) + γ(θ) cos(ϕ) - γ'(θ) sin(ϕ)` associated with a surface energy density `γ`. -/
noncomputable def auxQ (γ : ℝ → ℝ) (ϕ θ : ℝ) : ℝ :=
  γ (θ - ϕ) + γ θ * Real.cos ϕ - deriv γ θ * Real.sin ϕ

/-- Definitional expansion of `auxQ`. -/
theorem auxQ_def (γ : ℝ → ℝ) (ϕ θ : ℝ) :
    auxQ γ ϕ θ = γ (θ - ϕ) + γ θ * Real.cos ϕ - deriv γ θ * Real.sin ϕ := by rfl

/-- The global supremum `sup_{x ∈ ℝ} |f''(x)|` of the absolute second derivative of `f`. -/
noncomputable def secondDerivSup (f : ℝ → ℝ) : ℝ :=
  sSup (Set.range fun x : ℝ ↦ |iteratedDeriv 2 f x|)

/-- Definitional expansion of `secondDerivSup`. -/
theorem secondDerivSup_def (f : ℝ → ℝ) :
    secondDerivSup f = sSup (Set.range fun x : ℝ ↦ |iteratedDeriv 2 f x|) := by rfl

/-- The auxiliary bound quantity
`A(θ) = (π² / 8) * (5 * sup |γ''| + 5 * |γ'(θ)| + γ(θ))` controlling the quadratic Taylor
estimates of `Q(ϕ, θ)`. -/
noncomputable def stabilizingBoundAux (γ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  Real.pi ^ 2 / 8 * (5 * secondDerivSup γ + 5 * |deriv γ θ| + γ θ)

/-- Definitional expansion of `stabilizingBoundAux`. -/
theorem stabilizingBoundAux_def (γ : ℝ → ℝ) (θ : ℝ) :
    stabilizingBoundAux γ θ =
      Real.pi ^ 2 / 8 * (5 * secondDerivSup γ + 5 * |deriv γ θ| + γ θ) := by rfl

/-- The explicit upper bound
`K(θ) = (A(θ)² + 4 γ(θ) A(θ) + 4 |γ'(θ)|²) / (4 γ(θ))` on the minimal stabilizing function. -/
noncomputable def stabilizingUpperBound (γ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (stabilizingBoundAux γ θ ^ 2 + 4 * γ θ * stabilizingBoundAux γ θ + 4 * |deriv γ θ| ^ 2) /
    (4 * γ θ)

/-- Definitional expansion of `stabilizingUpperBound`. -/
theorem stabilizingUpperBound_def (γ : ℝ → ℝ) (θ : ℝ) :
    stabilizingUpperBound γ θ =
      (stabilizingBoundAux γ θ ^ 2 + 4 * γ θ * stabilizingBoundAux γ θ + 4 * |deriv γ θ| ^ 2) /
        (4 * γ θ) := by rfl

/-- The set of nonnegative stabilizing parameters `α ≥ 0` satisfying
`Q(ϕ, θ)² ≤ 4 γ(θ) P_α(ϕ, θ)` for all angles `ϕ ∈ ℝ`. -/
def stabilizingSet (γ : ℝ → ℝ) (θ : ℝ) : Set ℝ :=
  {α : ℝ | 0 ≤ α ∧ ∀ ϕ : ℝ, auxQ γ ϕ θ ^ 2 ≤ 4 * γ θ * auxP γ α ϕ θ}

/-- Definitional expansion of `stabilizingSet`. -/
theorem stabilizingSet_def (γ : ℝ → ℝ) (θ : ℝ) :
    stabilizingSet γ θ =
      {α : ℝ | 0 ≤ α ∧ ∀ ϕ : ℝ, auxQ γ ϕ θ ^ 2 ≤ 4 * γ θ * auxP γ α ϕ θ} := by rfl

/-- The minimal stabilizing function `k₀(θ) = inf (stabilizingSet γ θ)`. -/
noncomputable def minStabilizingFun (γ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  sInf (stabilizingSet γ θ)

/-- Definitional expansion of `minStabilizingFun`. -/
theorem minStabilizingFun_def (γ : ℝ → ℝ) (θ : ℝ) :
    minStabilizingFun γ θ = sInf (stabilizingSet γ θ) := by rfl

/-! ### Boundedness and evaluation APIs -/

/-- Any continuous periodic function on `ℝ` with positive period has a bounded-above range. -/
private lemma bddAbove_range_of_continuous_of_periodic {f : ℝ → ℝ} {c : ℝ}
    (hcont : Continuous f) (hper : Function.Periodic f c) (hc : 0 < c) :
    BddAbove (Set.range f) := by
  rw [← hper.image_Icc hc 0]
  exact (isCompact_Icc.image hcont).bddAbove

/-- For a `2π`-periodic `C²` function `f : ℝ → ℝ`, the range of `|f''|` is bounded above. -/
theorem bddAbove_range_abs_iteratedDeriv_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hper : Function.Periodic f (2 * Real.pi)) :
    BddAbove (Set.range fun x : ℝ ↦ |iteratedDeriv 2 f x|) :=
  bddAbove_range_of_continuous_of_periodic
    (continuous_abs.comp (hf.continuous_iteratedDeriv 2 le_rfl))
    ((hper.iteratedDeriv 2).comp abs) Real.two_pi_pos

/-- Pointwise bound `|f''(x)| ≤ secondDerivSup f` for any `2π`-periodic `C²` function `f`. -/
theorem abs_iteratedDeriv_two_le_secondDerivSup {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hper : Function.Periodic f (2 * Real.pi)) (x : ℝ) :
    |iteratedDeriv 2 f x| ≤ secondDerivSup f :=
  le_csSup (bddAbove_range_abs_iteratedDeriv_two hf hper) (Set.mem_range_self x)

/-- `secondDerivSup f` is always nonnegative. -/
@[simp]
theorem secondDerivSup_nonneg (f : ℝ → ℝ) : 0 ≤ secondDerivSup f :=
  Real.sSup_nonneg <| by rintro _ ⟨x, rfl⟩; exact abs_nonneg _

/-- Upper bound criterion for `secondDerivSup f` from a uniform pointwise bound on `|f''|`. -/
theorem secondDerivSup_le {f : ℝ → ℝ} {C : ℝ}
    (hC : ∀ x : ℝ, |iteratedDeriv 2 f x| ≤ C) : secondDerivSup f ≤ C :=
  csSup_le (Set.range_nonempty _) <| by rintro _ ⟨x, rfl⟩; exact hC x

/-- Exact characterization `secondDerivSup f ≤ C ↔ ∀ x, |f''(x)| ≤ C` for `2π`-periodic `C²`
functions. -/
theorem secondDerivSup_le_iff {f : ℝ → ℝ} {C : ℝ} (hf : ContDiff ℝ 2 f)
    (hper : Function.Periodic f (2 * Real.pi)) :
    secondDerivSup f ≤ C ↔ ∀ x : ℝ, |iteratedDeriv 2 f x| ≤ C :=
  ⟨fun h x ↦ (abs_iteratedDeriv_two_le_secondDerivSup hf hper x).trans h, secondDerivSup_le⟩

@[simp, grind =]
theorem auxP_zero_left (γ : ℝ → ℝ) (α θ : ℝ) : auxP γ α 0 θ = γ θ := by simp [auxP]

@[simp, grind =]
theorem auxP_pi_left (γ : ℝ → ℝ) (α θ : ℝ) : auxP γ α Real.pi θ = γ θ := by simp [auxP]

@[simp, grind =]
theorem auxQ_zero_left (γ : ℝ → ℝ) (θ : ℝ) : auxQ γ 0 θ = 2 * γ θ := by simp [auxQ]; ring

@[simp, grind =]
theorem auxQ_pi_left (γ : ℝ → ℝ) (θ : ℝ) : auxQ γ Real.pi θ = γ (θ - Real.pi) - γ θ := by
  simp [auxQ]; ring

/-- Decomposition `P_α(ϕ, θ) = P_0(ϕ, θ) + α sin²(ϕ)`. -/
theorem auxP_eq_auxP_zero_add (γ : ℝ → ℝ) (α ϕ θ : ℝ) :
    auxP γ α ϕ θ = auxP γ 0 ϕ θ + α * Real.sin ϕ ^ 2 := by simp [auxP]

/-- Difference identity `P_α(ϕ, θ) - P_β(ϕ, θ) = (α - β) sin²(ϕ)`. -/
theorem auxP_sub_auxP (γ : ℝ → ℝ) (α β ϕ θ : ℝ) :
    auxP γ α ϕ θ - auxP γ β ϕ θ = (α - β) * Real.sin ϕ ^ 2 := by simp only [auxP]; ring

/-- `auxP γ α ϕ θ` is `2π`-periodic in its first angular argument `ϕ`. -/
theorem periodic_auxP_left (γ : ℝ → ℝ) (α θ : ℝ) :
    Function.Periodic (fun ϕ ↦ auxP γ α ϕ θ) (2 * Real.pi) := fun ϕ ↦ by
  have h2 : Real.sin (2 * (ϕ + 2 * Real.pi)) = Real.sin (2 * ϕ) := by
    have heq : 2 * (ϕ + 2 * Real.pi) = 2 * ϕ + 2 * (2 * Real.pi) := by ring
    rw [heq]
    exact Real.sin_periodic.nat_mul 2 (2 * ϕ)
  simp [auxP, h2, Real.sin_add_two_pi]

/-- When `γ` is `2π`-periodic, `auxQ γ ϕ θ` is `2π`-periodic in its first angular argument `ϕ`. -/
theorem periodic_auxQ_left {γ : ℝ → ℝ} (hper : Function.Periodic γ (2 * Real.pi)) (θ : ℝ) :
    Function.Periodic (fun ϕ ↦ auxQ γ ϕ θ) (2 * Real.pi) := fun ϕ ↦ by
  have hsub : θ - (ϕ + 2 * Real.pi) = θ - ϕ - 2 * Real.pi := by ring
  simp [auxQ, hsub, hper.sub_eq, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- When `γ` is `2π`-periodic, `auxP γ α ϕ θ` is `2π`-periodic in `θ`. -/
theorem periodic_auxP_right {γ : ℝ → ℝ} (hper : Function.Periodic γ (2 * Real.pi)) (α ϕ : ℝ) :
    Function.Periodic (auxP γ α ϕ) (2 * Real.pi) := fun θ ↦ by
  simp [auxP, hper θ, hper.deriv θ]

/-- When `γ` is `2π`-periodic, `auxQ γ ϕ θ` is `2π`-periodic in `θ`. -/
theorem periodic_auxQ_right {γ : ℝ → ℝ} (hper : Function.Periodic γ (2 * Real.pi)) (ϕ : ℝ) :
    Function.Periodic (auxQ γ ϕ) (2 * Real.pi) := fun θ ↦ by
  have hsub : θ + 2 * Real.pi - ϕ = θ - ϕ + 2 * Real.pi := by ring
  simp [auxQ, hsub, hper (θ - ϕ), hper θ, hper.deriv θ]

@[simp, grind =]
theorem mem_stabilizingSet_iff {γ : ℝ → ℝ} {θ α : ℝ} :
    α ∈ stabilizingSet γ θ ↔ 0 ≤ α ∧ ∀ ϕ : ℝ, auxQ γ ϕ θ ^ 2 ≤ 4 * γ θ * auxP γ α ϕ θ := by rfl

/-- `stabilizingSet γ θ` is bounded below by `0`. -/
theorem bddBelow_stabilizingSet (γ : ℝ → ℝ) (θ : ℝ) : BddBelow (stabilizingSet γ θ) :=
  ⟨0, fun _ hα ↦ hα.1⟩

/-- `stabilizingSet γ θ` is closed in `ℝ` as an intersection of closed half-lines. -/
theorem isClosed_stabilizingSet (γ : ℝ → ℝ) (θ : ℝ) : IsClosed (stabilizingSet γ θ) := by
  have heq : stabilizingSet γ θ =
      Set.Ici 0 ∩ ⋂ ϕ : ℝ, {α : ℝ | auxQ γ ϕ θ ^ 2 ≤ 4 * γ θ * auxP γ α ϕ θ} := by
    ext α
    simp [stabilizingSet]
  rw [heq]
  refine isClosed_Ici.inter (isClosed_iInter fun ϕ ↦ ?_)
  exact isClosed_le continuous_const (by unfold auxP; fun_prop)

/-- When `γ` is `2π`-periodic, `stabilizingBoundAux γ` is `2π`-periodic. -/
theorem periodic_stabilizingBoundAux {γ : ℝ → ℝ} (hper : Function.Periodic γ (2 * Real.pi)) :
    Function.Periodic (stabilizingBoundAux γ) (2 * Real.pi) := fun θ ↦ by
  simp [stabilizingBoundAux, hper θ, hper.deriv θ]

/-- When `0 ≤ γ θ`, `stabilizingBoundAux γ θ` is nonnegative. -/
theorem stabilizingBoundAux_nonneg {γ : ℝ → ℝ} {θ : ℝ} (hγ0 : 0 ≤ γ θ) :
    0 ≤ stabilizingBoundAux γ θ := by
  rw [stabilizingBoundAux_def]
  have hsup : 0 ≤ secondDerivSup γ := secondDerivSup_nonneg γ
  positivity

/-- When `γ` is `2π`-periodic, `stabilizingUpperBound γ` is `2π`-periodic. -/
theorem periodic_stabilizingUpperBound {γ : ℝ → ℝ} (hper : Function.Periodic γ (2 * Real.pi)) :
    Function.Periodic (stabilizingUpperBound γ) (2 * Real.pi) := fun θ ↦ by
  simp [stabilizingUpperBound, periodic_stabilizingBoundAux hper θ, hper θ, hper.deriv θ]

/-- When `0 ≤ γ θ`, `stabilizingUpperBound γ θ` is nonnegative. -/
theorem stabilizingUpperBound_nonneg {γ : ℝ → ℝ} {θ : ℝ} (hγ0 : 0 ≤ γ θ) :
    0 ≤ stabilizingUpperBound γ θ := by
  rw [stabilizingUpperBound_def]
  have hA : 0 ≤ stabilizingBoundAux γ θ := stabilizingBoundAux_nonneg hγ0
  positivity

/-- When `γ` is `2π`-periodic, `stabilizingSet γ` is `2π`-periodic. -/
theorem periodic_stabilizingSet {γ : ℝ → ℝ} (hper : Function.Periodic γ (2 * Real.pi)) :
    Function.Periodic (stabilizingSet γ) (2 * Real.pi) := fun θ ↦ by
  ext α
  simp [stabilizingSet, periodic_auxQ_right hper _ θ, periodic_auxP_right hper α _ θ, hper θ]

/-- When `γ` is `2π`-periodic, `minStabilizingFun γ` is `2π`-periodic. -/
theorem periodic_minStabilizingFun {γ : ℝ → ℝ} (hper : Function.Periodic γ (2 * Real.pi)) :
    Function.Periodic (minStabilizingFun γ) (2 * Real.pi) := fun θ ↦ by
  simp [minStabilizingFun, periodic_stabilizingSet hper θ]

/-! ### Nonnegativity under the optimal energy stability condition -/

/-- Any `2π`-periodic function `γ : ℝ → ℝ` satisfying `0 ≤ 3 * γ θ - γ (θ - π)` for all `θ` is
pointwise nonnegative. -/
theorem nonneg_of_three_mul_sub_shift_pi_nonneg {γ : ℝ → ℝ}
    (hper : Function.Periodic γ (2 * Real.pi))
    (hstab : ∀ θ : ℝ, 0 ≤ 3 * γ θ - γ (θ - Real.pi)) (θ : ℝ) :
    0 ≤ γ θ := by
  have h1 : 0 ≤ 3 * γ θ - γ (θ - Real.pi) := hstab θ
  have h2 : 0 ≤ 3 * γ (θ - Real.pi) - γ (θ - Real.pi - Real.pi) := hstab (θ - Real.pi)
  have hsub : θ - Real.pi - Real.pi = θ - 2 * Real.pi := by ring
  rw [hsub, hper.sub_eq θ] at h2
  linarith

/-! ### Tight quadratic gradient bound for nonnegative `C²` functions -/

/-- Second-order Taylor upper bound `f (x + y) ≤ f x + f'(x) y + (C / 2) y²` for a `C²` function
`f : ℝ → ℝ` whose second derivative is bounded in absolute value by `C`. -/
theorem apply_add_le_add_deriv_mul_add_half_sq {f : ℝ → ℝ} {C : ℝ} (hf : ContDiff ℝ 2 f)
    (hC : ∀ x : ℝ, |iteratedDeriv 2 f x| ≤ C) (x y : ℝ) :
    f (x + y) ≤ f x + deriv f x * y + C / 2 * y ^ 2 := by
  have hrem := TauCeti.abs_sub_taylorWithinEval_le (f := f) (n := 1) (M := C) (x₀ := x)
    (x := x + y) (fun t _ ↦ hf.contDiffAt) (fun t _ ↦ hC t)
  have htaylor : taylorWithinEval f 1 Set.univ x (x + y) = f x + deriv f x * y := by
    simp [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
      iteratedDeriv_one, smul_eq_mul, mul_comm]
  rw [htaylor] at hrem
  have hsub : |x + y - x| ^ (1 + 1) = y ^ 2 := by
    rw [add_sub_cancel_left, sq_abs]
  rw [hsub] at hrem
  have hfac : ((Nat.factorial (1 + 1) : ℕ) : ℝ) = 2 := by norm_num
  rw [hfac] at hrem
  have hle := (le_abs_self _).trans hrem
  linarith

/-- For a nonnegative `C²` function `f : ℝ → ℝ` satisfying `|f''(x)| ≤ C` everywhere,
`|f'(x) y| ≤ f x + (C / 2) y²` holds for all `x, y ∈ ℝ`. -/
theorem abs_deriv_mul_le_add_half_mul_sq_of_bound {f : ℝ → ℝ} {C : ℝ} (hf : ContDiff ℝ 2 f)
    (hnonneg : ∀ x : ℝ, 0 ≤ f x) (hC : ∀ x : ℝ, |iteratedDeriv 2 f x| ≤ C) (x y : ℝ) :
    |deriv f x * y| ≤ f x + C / 2 * y ^ 2 := by
  have hpos := apply_add_le_add_deriv_mul_add_half_sq hf hC x y
  have hneg := apply_add_le_add_deriv_mul_add_half_sq hf hC x (-y)
  have hf1 : 0 ≤ f (x + y) := hnonneg (x + y)
  have hf2 : 0 ≤ f (x + -y) := hnonneg (x + -y)
  rw [abs_le]
  constructor <;> linarith

/-- Tight first-derivative estimate for nonnegative `2π`-periodic `C²` functions: for every
constant `C ≥ secondDerivSup f` and all `x, y ∈ ℝ`, `|f'(x) y| ≤ f x + (C / 2) y²`. -/
theorem abs_deriv_mul_le_add_half_mul_sq {f : ℝ → ℝ} {C : ℝ} (hf : ContDiff ℝ 2 f)
    (hper : Function.Periodic f (2 * Real.pi)) (hnonneg : ∀ x : ℝ, 0 ≤ f x)
    (hC : secondDerivSup f ≤ C) (x y : ℝ) :
    |deriv f x * y| ≤ f x + C / 2 * y ^ 2 :=
  abs_deriv_mul_le_add_half_mul_sq_of_bound hf hnonneg
    (fun z ↦ (abs_iteratedDeriv_two_le_secondDerivSup hf hper z).trans hC) x y

/-! ### Coupled estimation of `Q(ϕ, θ)` -/

/-- Under `2π`-periodicity, `C²` regularity, and `3 γ(θ) - γ(θ - π) ≥ 0`, `auxQ γ ϕ θ` is bounded
below by `-(auxP γ (stabilizingBoundAux γ θ) ϕ θ + γ θ)`. -/
theorem neg_auxP_sub_le_auxQ {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi))
    (hstab : ∀ θ : ℝ, 0 ≤ 3 * γ θ - γ (θ - Real.pi)) (ϕ θ : ℝ) :
    -(auxP γ (stabilizingBoundAux γ θ) ϕ θ + γ θ) ≤ auxQ γ ϕ θ := by
  have hγ0 : ∀ x : ℝ, 0 ≤ γ x := nonneg_of_three_mul_sub_shift_pi_nonneg hper hstab
  have hcos1 : -1 ≤ Real.cos ϕ := Real.neg_one_le_cos ϕ
  have hcos2 : Real.cos ϕ ≤ 1 := Real.cos_le_one ϕ
  have h12 : |1 + 2 * Real.cos ϕ| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
  have htrig : deriv γ θ * (Real.sin ϕ + Real.sin (2 * ϕ)) ≤
      |deriv γ θ * (3 * Real.sin ϕ)| := by
    have hsin2 : Real.sin ϕ + Real.sin (2 * ϕ) = (1 + 2 * Real.cos ϕ) * Real.sin ϕ := by
      rw [Real.sin_two_mul]
      ring
    rw [hsin2]
    calc
      deriv γ θ * ((1 + 2 * Real.cos ϕ) * Real.sin ϕ)
        ≤ |deriv γ θ * ((1 + 2 * Real.cos ϕ) * Real.sin ϕ)| := le_abs_self _
      _ = |deriv γ θ| * |1 + 2 * Real.cos ϕ| * |Real.sin ϕ| := by
        rw [abs_mul, abs_mul, mul_assoc]
      _ ≤ |deriv γ θ| * 3 * |Real.sin ϕ| := by gcongr
      _ = |deriv γ θ * (3 * Real.sin ϕ)| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        ring
  have hgrad := abs_deriv_mul_le_add_half_mul_sq hγ hper hγ0 le_rfl θ (3 * Real.sin ϕ)
  have hpi : (9 : ℝ) / 2 ≤ Real.pi ^ 2 / 8 * 5 := by
    have hsin := Real.sin_lt (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 6))
    rw [Real.sin_pi_div_six] at hsin
    nlinarith
  have hA : 9 / 2 * secondDerivSup γ ≤ stabilizingBoundAux γ θ := by
    rw [stabilizingBoundAux_def]
    have hsup : 0 ≤ secondDerivSup γ := secondDerivSup_nonneg γ
    have hd : 0 ≤ |deriv γ θ| := abs_nonneg _
    have hg : 0 ≤ γ θ := hγ0 θ
    nlinarith
  have hAsin : 9 / 2 * secondDerivSup γ * Real.sin ϕ ^ 2 ≤
      stabilizingBoundAux γ θ * Real.sin ϕ ^ 2 := by
    gcongr
  have hsum : auxQ γ ϕ θ + auxP γ (stabilizingBoundAux γ θ) ϕ θ + γ θ =
      γ (θ - ϕ) + γ θ * (2 + Real.cos ϕ) - deriv γ θ * (Real.sin ϕ + Real.sin (2 * ϕ)) +
        stabilizingBoundAux γ θ * Real.sin ϕ ^ 2 := by
    simp only [auxQ, auxP]
    ring
  have hg_sub : 0 ≤ γ (θ - ϕ) := hγ0 (θ - ϕ)
  have hg_cos : γ θ ≤ γ θ * (2 + Real.cos ϕ) := by nlinarith [hγ0 θ]
  linarith

/-- Helper: Jordan's inequality squared on `[-π / 2, π / 2]`, giving `x² ≤ (π² / 4) sin²(x)`. -/
private lemma sq_le_pi_sq_div_four_mul_sin_sq {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    x ^ 2 ≤ Real.pi ^ 2 / 4 * Real.sin x ^ 2 := by
  have hj := Real.mul_abs_le_abs_sin hx
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs : |x| ≤ Real.pi / 2 * |Real.sin x| := by
    have hmul := mul_le_mul_of_nonneg_left hj (show (0 : ℝ) ≤ Real.pi / 2 by positivity)
    have hleft : Real.pi / 2 * (2 / Real.pi * |x|) = |x| := by
      field_simp
    rwa [hleft] at hmul
  have hsq : |x| ^ 2 ≤ (Real.pi / 2 * |Real.sin x|) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg x) habs 2
  rw [sq_abs] at hsq
  calc
    x ^ 2 ≤ (Real.pi / 2 * |Real.sin x|) ^ 2 := hsq
    _ = (Real.pi / 2) ^ 2 * |Real.sin x| ^ 2 := by ring
    _ = Real.pi ^ 2 / 4 * Real.sin x ^ 2 := by rw [sq_abs]; ring

/-- Auxiliary difference `F(ϕ) = Q(ϕ, θ) - P_0(ϕ, θ) - γ(θ)` for fixed `θ`. -/
private noncomputable def auxDiffZero (γ : ℝ → ℝ) (θ ϕ : ℝ) : ℝ :=
  auxQ γ ϕ θ - auxP γ 0 ϕ θ - γ θ

private lemma contDiff_auxDiffZero {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ) (θ : ℝ) :
    ContDiff ℝ 2 (auxDiffZero γ θ) := by
  unfold auxDiffZero auxQ auxP
  have hsub : ContDiff ℝ 2 (fun ϕ : ℝ ↦ γ (θ - ϕ)) := hγ.comp (by fun_prop)
  fun_prop

private lemma deriv_auxDiffZero {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ) (θ ϕ : ℝ) :
    deriv (auxDiffZero γ θ) ϕ =
      -deriv γ (θ - ϕ) - γ θ * Real.sin ϕ - deriv γ θ * Real.cos ϕ +
        2 * deriv γ θ * Real.cos (2 * ϕ) := by
  have hd : DifferentiableAt ℝ γ (θ - ϕ) :=
    (hγ.differentiable (by norm_num)).differentiableAt
  have h1 : HasDerivAt (fun x : ℝ ↦ γ (θ - x)) (-deriv γ (θ - ϕ)) ϕ :=
    HasDerivAt.comp_const_sub θ ϕ hd.hasDerivAt
  have h2 : HasDerivAt (fun x : ℝ ↦ γ θ * Real.cos x) (γ θ * -Real.sin ϕ) ϕ :=
    (Real.hasDerivAt_cos ϕ).const_mul (γ θ)
  have h3 : HasDerivAt (fun x : ℝ ↦ deriv γ θ * Real.sin x) (deriv γ θ * Real.cos ϕ) ϕ :=
    (Real.hasDerivAt_sin ϕ).const_mul (deriv γ θ)
  have hsin2 : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * x)) (2 * Real.cos (2 * ϕ)) ϕ := by
    simpa [Function.comp_def, smul_eq_mul] using
      HasDerivAt.scomp (𝕜 := ℝ) ϕ (Real.hasDerivAt_sin (2 * ϕ)) ((hasDerivAt_id' ϕ).const_mul 2)
  have h4 : HasDerivAt (fun x : ℝ ↦ deriv γ θ * Real.sin (2 * x))
      (deriv γ θ * (2 * Real.cos (2 * ϕ))) ϕ :=
    hsin2.const_mul (deriv γ θ)
  have htot := (((h1.add h2).sub h3).sub ((hasDerivAt_const ϕ (γ θ)).sub h4 |>.add
      (hasDerivAt_const ϕ (0 * Real.sin ϕ ^ 2)))).sub (hasDerivAt_const ϕ (γ θ))
  have heq : auxDiffZero γ θ =
      ((((fun x ↦ γ (θ - x)) + fun x ↦ γ θ * Real.cos x) - fun x ↦ deriv γ θ * Real.sin x) -
        (((fun _ ↦ γ θ) - fun x ↦ deriv γ θ * Real.sin (2 * x)) + fun _ ↦ 0 * Real.sin ϕ ^ 2) -
          fun _ ↦ γ θ) := by
    ext x
    simp [auxDiffZero, auxQ, auxP]
  rw [heq]
  exact htot.deriv.trans (by ring)

private lemma iteratedDeriv_two_auxDiffZero {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ) (θ ξ : ℝ) :
    iteratedDeriv 2 (auxDiffZero γ θ) ξ =
      iteratedDeriv 2 γ (θ - ξ) - γ θ * Real.cos ξ + deriv γ θ * Real.sin ξ -
        4 * deriv γ θ * Real.sin (2 * ξ) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfun : deriv (auxDiffZero γ θ) = fun ϕ ↦
      -deriv γ (θ - ϕ) - γ θ * Real.sin ϕ - deriv γ θ * Real.cos ϕ +
        2 * deriv γ θ * Real.cos (2 * ϕ) :=
    funext (deriv_auxDiffZero hγ θ)
  rw [hfun]
  have hd' : Differentiable ℝ (deriv γ) := by
    simpa only [iteratedDeriv_one] using hγ.differentiable_iteratedDeriv 1 (by norm_num)
  have h1 : HasDerivAt (fun x : ℝ ↦ -deriv γ (θ - x)) (iteratedDeriv 2 γ (θ - ξ)) ξ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, ← neg_neg (deriv (deriv γ) (θ - ξ))]
    exact (HasDerivAt.comp_const_sub θ ξ (hd' (θ - ξ)).hasDerivAt).neg
  have h2 : HasDerivAt (fun x : ℝ ↦ γ θ * Real.sin x) (γ θ * Real.cos ξ) ξ :=
    (Real.hasDerivAt_sin ξ).const_mul (γ θ)
  have h3 : HasDerivAt (fun x : ℝ ↦ deriv γ θ * Real.cos x) (deriv γ θ * -Real.sin ξ) ξ :=
    (Real.hasDerivAt_cos ξ).const_mul (deriv γ θ)
  have hcos2 : HasDerivAt (fun x : ℝ ↦ Real.cos (2 * x)) (2 * -Real.sin (2 * ξ)) ξ := by
    simpa [Function.comp_def, smul_eq_mul] using
      HasDerivAt.scomp (𝕜 := ℝ) ξ (Real.hasDerivAt_cos (2 * ξ)) ((hasDerivAt_id' ξ).const_mul 2)
  have h4 : HasDerivAt (fun x : ℝ ↦ 2 * deriv γ θ * Real.cos (2 * x))
      (2 * deriv γ θ * (2 * -Real.sin (2 * ξ))) ξ :=
    hcos2.const_mul (2 * deriv γ θ)
  exact (((h1.sub h2).sub h3).add h4).deriv.trans (by ring)

private lemma abs_iteratedDeriv_two_auxDiffZero_le {γ : ℝ → ℝ} {θ : ℝ} (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hγ0 : 0 ≤ γ θ) (ξ : ℝ) :
    |iteratedDeriv 2 (auxDiffZero γ θ) ξ| ≤ secondDerivSup γ + 5 * |deriv γ θ| + γ θ := by
  rw [iteratedDeriv_two_auxDiffZero hγ θ ξ]
  have h1 : |iteratedDeriv 2 γ (θ - ξ)| ≤ secondDerivSup γ :=
    abs_iteratedDeriv_two_le_secondDerivSup hγ hper (θ - ξ)
  have h2 : |γ θ * Real.cos ξ| ≤ γ θ := by
    rw [abs_mul, abs_of_nonneg hγ0]
    exact mul_le_of_le_one_right hγ0 (Real.abs_cos_le_one ξ)
  have h3 : |deriv γ θ * Real.sin ξ| ≤ |deriv γ θ| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one ξ)
  have h4 : |4 * deriv γ θ * Real.sin (2 * ξ)| ≤ 4 * |deriv γ θ| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one (2 * ξ))
  have htri : |iteratedDeriv 2 γ (θ - ξ) - γ θ * Real.cos ξ + deriv γ θ * Real.sin ξ -
      4 * deriv γ θ * Real.sin (2 * ξ)| ≤
        |iteratedDeriv 2 γ (θ - ξ)| + |γ θ * Real.cos ξ| + |deriv γ θ * Real.sin ξ| +
          |4 * deriv γ θ * Real.sin (2 * ξ)| := by
    calc
      |iteratedDeriv 2 γ (θ - ξ) - γ θ * Real.cos ξ + deriv γ θ * Real.sin ξ -
          4 * deriv γ θ * Real.sin (2 * ξ)|
        ≤ |iteratedDeriv 2 γ (θ - ξ) - γ θ * Real.cos ξ + deriv γ θ * Real.sin ξ| +
            |4 * deriv γ θ * Real.sin (2 * ξ)| := abs_sub _ _
      _ ≤ (|iteratedDeriv 2 γ (θ - ξ) - γ θ * Real.cos ξ| + |deriv γ θ * Real.sin ξ|) +
            |4 * deriv γ θ * Real.sin (2 * ξ)| := by gcongr; exact abs_add_le _ _
      _ ≤ |iteratedDeriv 2 γ (θ - ξ)| + |γ θ * Real.cos ξ| + |deriv γ θ * Real.sin ξ| +
            |4 * deriv γ θ * Real.sin (2 * ξ)| := by gcongr; exact abs_sub _ _
  linarith

/-- Under `2π`-periodicity, `C²` regularity, and `3 γ(θ) - γ(θ - π) ≥ 0`, `auxQ γ ϕ θ` is bounded
above by `auxP γ (stabilizingBoundAux γ θ) ϕ θ + γ θ`. -/
theorem auxQ_le_auxP_add {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi))
    (hstab : ∀ θ : ℝ, 0 ≤ 3 * γ θ - γ (θ - Real.pi)) (ϕ θ : ℝ) :
    auxQ γ ϕ θ ≤ auxP γ (stabilizingBoundAux γ θ) ϕ θ + γ θ := by
  have hγ0 : ∀ x : ℝ, 0 ≤ γ x := nonneg_of_three_mul_sub_shift_pi_nonneg hper hstab
  let M : ℝ := secondDerivSup γ + 5 * |deriv γ θ| + γ θ
  have hM0 : 0 ≤ M := by
    have hsup : 0 ≤ secondDerivSup γ := secondDerivSup_nonneg γ
    have hg : 0 ≤ γ θ := hγ0 θ
    positivity
  have hF_c2 : ContDiff ℝ 2 (auxDiffZero γ θ) := contDiff_auxDiffZero hγ θ
  have hF_d2 : ∀ ξ : ℝ, |iteratedDeriv 2 (auxDiffZero γ θ) ξ| ≤ M :=
    abs_iteratedDeriv_two_auxDiffZero_le hγ hper (hγ0 θ)
  -- Case 1: `|ψ| ≤ π / 2`
  have hcase1 : ∀ ψ : ℝ, |ψ| ≤ Real.pi / 2 →
      auxDiffZero γ θ ψ ≤ stabilizingBoundAux γ θ * Real.sin ψ ^ 2 := fun ψ hψ ↦ by
    have htay := apply_add_le_add_deriv_mul_add_half_sq hF_c2 hF_d2 0 ψ
    have hF0 : auxDiffZero γ θ 0 = 0 := by simp [auxDiffZero]; ring
    have hdF0 : deriv (auxDiffZero γ θ) 0 = 0 := by
      rw [deriv_auxDiffZero hγ θ 0]
      simp
      ring
    rw [zero_add, hF0, hdF0, zero_mul, zero_add, zero_add] at htay
    have hj := sq_le_pi_sq_div_four_mul_sin_sq hψ
    have hsup : 0 ≤ secondDerivSup γ := secondDerivSup_nonneg γ
    calc
      auxDiffZero γ θ ψ ≤ M / 2 * ψ ^ 2 := htay
      _ ≤ M / 2 * (Real.pi ^ 2 / 4 * Real.sin ψ ^ 2) := by gcongr
      _ = Real.pi ^ 2 / 8 * (secondDerivSup γ + 5 * |deriv γ θ| + γ θ) * Real.sin ψ ^ 2 := by
        dsimp [M]; ring
      _ ≤ Real.pi ^ 2 / 8 * (5 * secondDerivSup γ + 5 * |deriv γ θ| + γ θ) * Real.sin ψ ^ 2 := by
        gcongr
        linarith
      _ = stabilizingBoundAux γ θ * Real.sin ψ ^ 2 := by rw [stabilizingBoundAux_def]
  -- Case 2: `|ψ - π| ≤ π / 2`
  have hcase2 : ∀ ψ : ℝ, |ψ - Real.pi| ≤ Real.pi / 2 →
      auxDiffZero γ θ ψ ≤ stabilizingBoundAux γ θ * Real.sin ψ ^ 2 := fun ψ hψ ↦ by
    let g : ℝ → ℝ := fun t ↦ 3 * γ t - γ (t - Real.pi)
    have hg_c2 : ContDiff ℝ 2 g :=
      (contDiff_const.mul hγ).sub (hγ.comp (contDiff_id.sub contDiff_const))
    have hdγ : Differentiable ℝ γ := hγ.differentiable (by norm_num)
    have hg_d1_all : deriv g = fun x ↦ 3 * deriv γ x - deriv γ (x - Real.pi) := funext fun x ↦
      (((hdγ x).hasDerivAt.const_mul 3).sub
        (HasDerivAt.comp_sub_const x Real.pi (hdγ (x - Real.pi)).hasDerivAt)).deriv
    have hg_d1 : deriv g θ = 3 * deriv γ θ - deriv γ (θ - Real.pi) :=
      congr_fun hg_d1_all θ
    have hg_d2 : ∀ t : ℝ, |iteratedDeriv 2 g t| ≤ 4 * secondDerivSup γ := fun t ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hg_d1_all]
      have hdγ' : Differentiable ℝ (deriv γ) := by
        simpa only [iteratedDeriv_one] using hγ.differentiable_iteratedDeriv 1 (by norm_num)
      have hhas2 : HasDerivAt (fun x ↦ 3 * deriv γ x - deriv γ (x - Real.pi))
          (3 * iteratedDeriv 2 γ t - iteratedDeriv 2 γ (t - Real.pi)) t := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact ((hdγ' t).hasDerivAt.const_mul 3).sub
          (HasDerivAt.comp_sub_const t Real.pi (hdγ' (t - Real.pi)).hasDerivAt)
      rw [hhas2.deriv]
      have hb1 := abs_iteratedDeriv_two_le_secondDerivSup hγ hper t
      have hb2 := abs_iteratedDeriv_two_le_secondDerivSup hγ hper (t - Real.pi)
      have htri : |3 * iteratedDeriv 2 γ t - iteratedDeriv 2 γ (t - Real.pi)| ≤
          3 * |iteratedDeriv 2 γ t| + |iteratedDeriv 2 γ (t - Real.pi)| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    have hg_est := abs_deriv_mul_le_add_half_mul_sq_of_bound hg_c2 hstab hg_d2 θ (ψ - Real.pi)
    rw [hg_d1] at hg_est
    have hg_upper : (3 * deriv γ θ - deriv γ (θ - Real.pi)) * (ψ - Real.pi) ≤
        (3 * γ θ - γ (θ - Real.pi)) + 2 * secondDerivSup γ * (ψ - Real.pi) ^ 2 := by
      have hle := (le_abs_self _).trans hg_est
      dsimp [g] at hle
      linarith
    have htay := apply_add_le_add_deriv_mul_add_half_sq hF_c2 hF_d2 Real.pi (ψ - Real.pi)
    rw [add_sub_cancel] at htay
    have hFpi : auxDiffZero γ θ Real.pi = γ (θ - Real.pi) - 3 * γ θ := by
      simp [auxDiffZero]
      ring
    have hdFpi : deriv (auxDiffZero γ θ) Real.pi = 3 * deriv γ θ - deriv γ (θ - Real.pi) := by
      rw [deriv_auxDiffZero hγ θ Real.pi]
      have hcos2pi : Real.cos (2 * Real.pi) = 1 := Real.cos_two_pi
      simp [hcos2pi]
      ring
    rw [hFpi, hdFpi] at htay
    have hcomb : auxDiffZero γ θ ψ ≤
        (5 * secondDerivSup γ + 5 * |deriv γ θ| + γ θ) / 2 * (ψ - Real.pi) ^ 2 := by
      dsimp [M] at htay
      linarith
    have hj := sq_le_pi_sq_div_four_mul_sin_sq hψ
    have hsin_pi : Real.sin (ψ - Real.pi) ^ 2 = Real.sin ψ ^ 2 := by
      rw [Real.sin_sub_pi]
      ring
    rw [hsin_pi] at hj
    have h5pos : 0 ≤ (5 * secondDerivSup γ + 5 * |deriv γ θ| + γ θ) / 2 := by
      have hsup : 0 ≤ secondDerivSup γ := secondDerivSup_nonneg γ
      have hg : 0 ≤ γ θ := hγ0 θ
      positivity
    calc
      auxDiffZero γ θ ψ ≤
          (5 * secondDerivSup γ + 5 * |deriv γ θ| + γ θ) / 2 * (ψ - Real.pi) ^ 2 := hcomb
      _ ≤ (5 * secondDerivSup γ + 5 * |deriv γ θ| + γ θ) / 2 *
            (Real.pi ^ 2 / 4 * Real.sin ψ ^ 2) := by gcongr
      _ = stabilizingBoundAux γ θ * Real.sin ψ ^ 2 := by
        rw [stabilizingBoundAux_def]
        ring
  -- Reduce arbitrary `ϕ ∈ ℝ` to `ψ ∈ [-π / 2, 3π / 2)` by `2π`-periodicity
  let G : ℝ → ℝ := fun x ↦ auxQ γ x θ - (auxP γ (stabilizingBoundAux γ θ) x θ + γ θ)
  have hG_per : Function.Periodic G (2 * Real.pi) := fun x ↦ by
    have hQ : auxQ γ (x + 2 * Real.pi) θ = auxQ γ x θ := periodic_auxQ_left hper θ x
    have hP : auxP γ (stabilizingBoundAux γ θ) (x + 2 * Real.pi) θ =
        auxP γ (stabilizingBoundAux γ θ) x θ :=
      periodic_auxP_left γ (stabilizingBoundAux γ θ) θ x
    dsimp [G]
    rw [hQ, hP]
  obtain ⟨ψ, hψ_mem, hG_eq⟩ := hG_per.exists_mem_Ico Real.two_pi_pos ϕ (-(Real.pi / 2))
  have hGψ : G ψ ≤ 0 := by
    have hG_def : G ψ = auxDiffZero γ θ ψ - stabilizingBoundAux γ θ * Real.sin ψ ^ 2 := by
      dsimp [G, auxDiffZero]
      rw [auxP_eq_auxP_zero_add]
      ring
    rw [hG_def, sub_nonpos]
    rcases le_total ψ (Real.pi / 2) with hle | hge
    · exact hcase1 ψ (abs_le.mpr ⟨hψ_mem.1, hle⟩)
    · refine hcase2 ψ (abs_le.mpr ⟨by linarith, ?_⟩)
      linarith [hψ_mem.2]
  have hGϕ : G ϕ ≤ 0 := hG_eq.trans_le hGψ
  dsimp [G] at hGϕ
  linarith

/-- Under `2π`-periodicity, `C²` regularity, and `3 γ(θ) - γ(θ - π) ≥ 0`, the quantity
`auxP γ (stabilizingBoundAux γ θ) ϕ θ + γ θ` is nonnegative for all `ϕ, θ ∈ ℝ`. -/
theorem auxP_stabilizingBoundAux_add_nonneg {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi))
    (hstab : ∀ θ : ℝ, 0 ≤ 3 * γ θ - γ (θ - Real.pi)) (ϕ θ : ℝ) :
    0 ≤ auxP γ (stabilizingBoundAux γ θ) ϕ θ + γ θ := by
  have h1 := neg_auxP_sub_le_auxQ hγ hper hstab ϕ θ
  have h2 := auxQ_le_auxP_add hγ hper hstab ϕ θ
  linarith

/-- Coupled bound `|Q(ϕ, θ)| ≤ P_{A(θ)}(ϕ, θ) + γ(θ)` under `2π`-periodicity, `C²` regularity,
and `3 γ(θ) - γ(θ - π) ≥ 0`. -/
theorem abs_auxQ_le_auxP_add {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi))
    (hstab : ∀ θ : ℝ, 0 ≤ 3 * γ θ - γ (θ - Real.pi)) (ϕ θ : ℝ) :
    |auxQ γ ϕ θ| ≤ auxP γ (stabilizingBoundAux γ θ) ϕ θ + γ θ :=
  abs_le.mpr ⟨neg_auxP_sub_le_auxQ hγ hper hstab ϕ θ, auxQ_le_auxP_add hγ hper hstab ϕ θ⟩

/-- Sharp coupled bound `|Q(ϕ, θ)| ≤ |P_{A(θ)}(ϕ, θ) + γ(θ)|` under `2π`-periodicity, `C²`
regularity, and `3 γ(θ) - γ(θ - π) ≥ 0`. -/
theorem abs_auxQ_le_abs_auxP_add {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi))
    (hstab : ∀ θ : ℝ, 0 ≤ 3 * γ θ - γ (θ - Real.pi)) (ϕ θ : ℝ) :
    |auxQ γ ϕ θ| ≤ |auxP γ (stabilizingBoundAux γ θ) ϕ θ + γ θ| :=
  (abs_auxQ_le_auxP_add hγ hper hstab ϕ θ).trans (le_abs_self _)

/-! ### Existence and explicit upper bound for the minimal stabilizing function -/

/-- Pointwise version: if `γ` is `2π`-periodic, `C²`, satisfies `3 γ - γ(· - π) ≥ 0`, and
`0 < γ θ` at a given angle `θ`, then every `α ≥ stabilizingUpperBound γ θ` belongs to
`stabilizingSet γ θ`. -/
theorem mem_stabilizingSet_of_stabilizingUpperBound_le_of_pos {γ : ℝ → ℝ} {θ α : ℝ}
    (hγ : ContDiff ℝ 2 γ) (hper : Function.Periodic γ (2 * Real.pi)) (hpos : 0 < γ θ)
    (hstab : ∀ x : ℝ, 0 ≤ 3 * γ x - γ (x - Real.pi))
    (hα : stabilizingUpperBound γ θ ≤ α) :
    α ∈ stabilizingSet γ θ := by
  refine ⟨(stabilizingUpperBound_nonneg hpos.le).trans hα, fun ϕ ↦ ?_⟩
  let A : ℝ := stabilizingBoundAux γ θ
  have hQabs := abs_auxQ_le_auxP_add hγ hper hstab ϕ θ
  have hQsq : auxQ γ ϕ θ ^ 2 ≤ (auxP γ A ϕ θ + γ θ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg (auxQ γ ϕ θ)) hQabs 2
    rwa [sq_abs] at hsq
  have hcs : (-2 * deriv γ θ * Real.cos ϕ + A * Real.sin ϕ) ^ 2 ≤
      A ^ 2 + 4 * |deriv γ θ| ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq ϕ
    have h2 : 0 ≤ (2 * deriv γ θ * Real.sin ϕ + A * Real.cos ϕ) ^ 2 := sq_nonneg _
    rw [sq_abs]
    nlinarith
  have halg : 4 * γ θ * auxP γ α ϕ θ - (auxP γ A ϕ θ + γ θ) ^ 2 =
      (4 * γ θ * (α - A) - (-2 * deriv γ θ * Real.cos ϕ + A * Real.sin ϕ) ^ 2) *
        Real.sin ϕ ^ 2 := by
    dsimp [A]
    simp only [auxP, Real.sin_two_mul]
    ring
  have h4pos : 0 < 4 * γ θ := by positivity
  have hmul : A ^ 2 + 4 * γ θ * A + 4 * |deriv γ θ| ^ 2 ≤ 4 * γ θ * α := by
    rw [stabilizingUpperBound_def] at hα
    have hdiv := (div_le_iff₀ h4pos).mp hα
    dsimp [A]
    linarith
  have hcoef : 0 ≤ 4 * γ θ * (α - A) - (-2 * deriv γ θ * Real.cos ϕ + A * Real.sin ϕ) ^ 2 := by
    linarith
  have hdiff : 0 ≤ 4 * γ θ * auxP γ α ϕ θ - (auxP γ A ϕ θ + γ θ) ^ 2 := by
    rw [halg]
    exact mul_nonneg hcoef (sq_nonneg _)
  linarith

/-- Pointwise version: when `0 < γ θ`, `stabilizingUpperBound γ θ` belongs to
`stabilizingSet γ θ`. -/
theorem stabilizingUpperBound_mem_stabilizingSet_of_pos {γ : ℝ → ℝ} {θ : ℝ} (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hpos : 0 < γ θ)
    (hstab : ∀ x : ℝ, 0 ≤ 3 * γ x - γ (x - Real.pi)) :
    stabilizingUpperBound γ θ ∈ stabilizingSet γ θ :=
  mem_stabilizingSet_of_stabilizingUpperBound_le_of_pos hγ hper hpos hstab le_rfl

/-- Pointwise version: when `0 < γ θ`, `stabilizingSet γ θ` is nonempty. -/
theorem nonempty_stabilizingSet_of_pos {γ : ℝ → ℝ} {θ : ℝ} (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hpos : 0 < γ θ)
    (hstab : ∀ x : ℝ, 0 ≤ 3 * γ x - γ (x - Real.pi)) :
    (stabilizingSet γ θ).Nonempty :=
  ⟨stabilizingUpperBound γ θ, stabilizingUpperBound_mem_stabilizingSet_of_pos hγ hper hpos hstab⟩

/-- Pointwise version: when `0 < γ θ`, the infimum `minStabilizingFun γ θ` belongs to
`stabilizingSet γ θ`. -/
theorem minStabilizingFun_mem_stabilizingSet_of_pos {γ : ℝ → ℝ} {θ : ℝ} (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hpos : 0 < γ θ)
    (hstab : ∀ x : ℝ, 0 ≤ 3 * γ x - γ (x - Real.pi)) :
    minStabilizingFun γ θ ∈ stabilizingSet γ θ :=
  (isClosed_stabilizingSet γ θ).csInf_mem (nonempty_stabilizingSet_of_pos hγ hper hpos hstab)
    (bddBelow_stabilizingSet γ θ)

/-- Pointwise version: when `0 < γ θ`, `α ∈ stabilizingSet γ θ ↔ minStabilizingFun γ θ ≤ α`. -/
theorem mem_stabilizingSet_iff_minStabilizingFun_le_of_pos {γ : ℝ → ℝ} {θ α : ℝ}
    (hγ : ContDiff ℝ 2 γ) (hper : Function.Periodic γ (2 * Real.pi)) (hpos : 0 < γ θ)
    (hstab : ∀ x : ℝ, 0 ≤ 3 * γ x - γ (x - Real.pi)) :
    α ∈ stabilizingSet γ θ ↔ minStabilizingFun γ θ ≤ α := by
  refine ⟨fun hα ↦ csInf_le (bddBelow_stabilizingSet γ θ) hα, fun hle ↦ ?_⟩
  have hmin := minStabilizingFun_mem_stabilizingSet_of_pos hγ hper hpos hstab
  refine ⟨hmin.1.trans hle, fun ϕ ↦ (hmin.2 ϕ).trans ?_⟩
  have hsub : 0 ≤ (α - minStabilizingFun γ θ) * Real.sin ϕ ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg _)
  have heq := auxP_sub_auxP γ α (minStabilizingFun γ θ) ϕ θ
  have hP : auxP γ (minStabilizingFun γ θ) ϕ θ ≤ auxP γ α ϕ θ := by linarith
  exact mul_le_mul_of_nonneg_left hP (by positivity)

/-- Pointwise version: when `0 < γ θ`, `minStabilizingFun γ θ ≤ stabilizingUpperBound γ θ`. -/
theorem minStabilizingFun_le_stabilizingUpperBound_of_pos {γ : ℝ → ℝ} {θ : ℝ}
    (hγ : ContDiff ℝ 2 γ) (hper : Function.Periodic γ (2 * Real.pi)) (hpos : 0 < γ θ)
    (hstab : ∀ x : ℝ, 0 ≤ 3 * γ x - γ (x - Real.pi)) :
    minStabilizingFun γ θ ≤ stabilizingUpperBound γ θ :=
  (mem_stabilizingSet_iff_minStabilizingFun_le_of_pos hγ hper hpos hstab).mp
    (stabilizingUpperBound_mem_stabilizingSet_of_pos hγ hper hpos hstab)

section PositiveSurfaceEnergy

variable {γ : ℝ → ℝ}

/-- Every `α ≥ stabilizingUpperBound γ θ` belongs to `stabilizingSet γ θ` for a positive
`2π`-periodic `C²` surface energy density satisfying `3 γ(θ) - γ(θ - π) ≥ 0`. -/
theorem mem_stabilizingSet_of_stabilizingUpperBound_le {θ α : ℝ} (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hpos : ∀ x : ℝ, 0 < γ x)
    (hstab : ∀ x : ℝ, 0 ≤ 3 * γ x - γ (x - Real.pi)) (hα : stabilizingUpperBound γ θ ≤ α) :
    α ∈ stabilizingSet γ θ :=
  mem_stabilizingSet_of_stabilizingUpperBound_le_of_pos hγ hper (hpos θ) hstab hα

/-- The explicit bound `stabilizingUpperBound γ θ` is an admissible stabilizing parameter in
`stabilizingSet γ θ`. -/
theorem stabilizingUpperBound_mem_stabilizingSet (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hpos : ∀ x : ℝ, 0 < γ x)
    (hstab : ∀ x : ℝ, 0 ≤ 3 * γ x - γ (x - Real.pi)) (θ : ℝ) :
    stabilizingUpperBound γ θ ∈ stabilizingSet γ θ :=
  stabilizingUpperBound_mem_stabilizingSet_of_pos hγ hper (hpos θ) hstab

/-- The set `stabilizingSet γ θ` of admissible stabilizing parameters is nonempty for every `θ`. -/
theorem nonempty_stabilizingSet (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hpos : ∀ x : ℝ, 0 < γ x)
    (hstab : ∀ x : ℝ, 0 ≤ 3 * γ x - γ (x - Real.pi)) (θ : ℝ) :
    (stabilizingSet γ θ).Nonempty :=
  nonempty_stabilizingSet_of_pos hγ hper (hpos θ) hstab

/-- Attainment of the minimal stabilizing parameter: `minStabilizingFun γ θ ∈ stabilizingSet γ θ`
for every `θ`. -/
theorem minStabilizingFun_mem_stabilizingSet (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hpos : ∀ x : ℝ, 0 < γ x)
    (hstab : ∀ x : ℝ, 0 ≤ 3 * γ x - γ (x - Real.pi)) (θ : ℝ) :
    minStabilizingFun γ θ ∈ stabilizingSet γ θ :=
  minStabilizingFun_mem_stabilizingSet_of_pos hγ hper (hpos θ) hstab

/-- `minStabilizingFun γ θ` is nonnegative. -/
theorem minStabilizingFun_nonneg (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hpos : ∀ x : ℝ, 0 < γ x)
    (hstab : ∀ x : ℝ, 0 ≤ 3 * γ x - γ (x - Real.pi)) (θ : ℝ) :
    0 ≤ minStabilizingFun γ θ :=
  (minStabilizingFun_mem_stabilizingSet hγ hper hpos hstab θ).1

/-- `minStabilizingFun γ θ` achieves the defining quadratic inequality
`Q(ϕ, θ)² ≤ 4 γ(θ) P_{k₀(θ)}(ϕ, θ)` for all `ϕ, θ ∈ ℝ`. -/
theorem auxQ_sq_le_four_mul_auxP_minStabilizingFun (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hpos : ∀ x : ℝ, 0 < γ x)
    (hstab : ∀ x : ℝ, 0 ≤ 3 * γ x - γ (x - Real.pi)) (ϕ θ : ℝ) :
    auxQ γ ϕ θ ^ 2 ≤ 4 * γ θ * auxP γ (minStabilizingFun γ θ) ϕ θ :=
  (minStabilizingFun_mem_stabilizingSet hγ hper hpos hstab θ).2 ϕ

/-- Characterization of admissible stabilizing parameters as the closed ray
`[minStabilizingFun γ θ, ∞)`. -/
theorem mem_stabilizingSet_iff_minStabilizingFun_le {θ α : ℝ} (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hpos : ∀ x : ℝ, 0 < γ x)
    (hstab : ∀ x : ℝ, 0 ≤ 3 * γ x - γ (x - Real.pi)) :
    α ∈ stabilizingSet γ θ ↔ minStabilizingFun γ θ ≤ α :=
  mem_stabilizingSet_iff_minStabilizingFun_le_of_pos hγ hper (hpos θ) hstab

/-- Any parameter `α ≥ minStabilizingFun γ θ` satisfies `Q(ϕ, θ)² ≤ 4 γ(θ) P_α(ϕ, θ)` for all
`ϕ ∈ ℝ`. -/
theorem auxQ_sq_le_four_mul_auxP_of_minStabilizingFun_le {θ α : ℝ} (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hpos : ∀ x : ℝ, 0 < γ x)
    (hstab : ∀ x : ℝ, 0 ≤ 3 * γ x - γ (x - Real.pi)) (hα : minStabilizingFun γ θ ≤ α) (ϕ : ℝ) :
    auxQ γ ϕ θ ^ 2 ≤ 4 * γ θ * auxP γ α ϕ θ :=
  ((mem_stabilizingSet_iff_minStabilizingFun_le hγ hper hpos hstab).mpr hα).2 ϕ

/-- Explicit upper bound `k₀(θ) ≤ K(θ)` on the minimal stabilizing function for any positive
`2π`-periodic `C²` surface energy density satisfying `3 γ(θ) - γ(θ - π) ≥ 0`. -/
theorem minStabilizingFun_le_stabilizingUpperBound (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hpos : ∀ x : ℝ, 0 < γ x)
    (hstab : ∀ x : ℝ, 0 ≤ 3 * γ x - γ (x - Real.pi)) (θ : ℝ) :
    minStabilizingFun γ θ ≤ stabilizingUpperBound γ θ :=
  minStabilizingFun_le_stabilizingUpperBound_of_pos hγ hper (hpos θ) hstab

/-- Explicit rational upper bound
`k₀(θ) ≤ (A(θ)² + 4 γ(θ) A(θ) + 4 |γ'(θ)|²) / (4 γ(θ))` on the minimal stabilizing function. -/
theorem minStabilizingFun_le_div (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hpos : ∀ x : ℝ, 0 < γ x)
    (hstab : ∀ x : ℝ, 0 ≤ 3 * γ x - γ (x - Real.pi)) (θ : ℝ) :
    minStabilizingFun γ θ ≤
      (stabilizingBoundAux γ θ ^ 2 + 4 * γ θ * stabilizingBoundAux γ θ + 4 * |deriv γ θ| ^ 2) /
        (4 * γ θ) :=
  minStabilizingFun_le_stabilizingUpperBound hγ hper hpos hstab θ

/-- The upper bound `stabilizingUpperBound γ` is continuous when `γ` is `C²` and strictly
positive. -/
theorem continuous_stabilizingUpperBound (hγ : ContDiff ℝ 2 γ) (hpos : ∀ x : ℝ, 0 < γ x) :
    Continuous (stabilizingUpperBound γ) := by
  have hd : Continuous (deriv γ) := hγ.continuous_deriv (by norm_num)
  have hg : Continuous γ := hγ.continuous
  have hA : Continuous (stabilizingBoundAux γ) := by
    unfold stabilizingBoundAux
    fun_prop
  unfold stabilizingUpperBound
  refine Continuous.div (by fun_prop) (by fun_prop) fun x ↦ ?_
  exact mul_ne_zero (by norm_num) (hpos x).ne'

/-- `stabilizingUpperBound γ` has bounded-above range on `ℝ` when `γ` is `C²`, `2π`-periodic, and
strictly positive. -/
theorem bddAbove_range_stabilizingUpperBound (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hpos : ∀ x : ℝ, 0 < γ x) :
    BddAbove (Set.range (stabilizingUpperBound γ)) :=
  bddAbove_range_of_continuous_of_periodic (continuous_stabilizingUpperBound hγ hpos)
    (periodic_stabilizingUpperBound hper) Real.two_pi_pos

/-- Global uniform boundedness of `minStabilizingFun γ` on `ℝ` for any positive `2π`-periodic `C²`
surface energy density satisfying `3 γ(θ) - γ(θ - π) ≥ 0`. -/
theorem bddAbove_range_minStabilizingFun (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hpos : ∀ x : ℝ, 0 < γ x)
    (hstab : ∀ x : ℝ, 0 ≤ 3 * γ x - γ (x - Real.pi)) :
    BddAbove (Set.range (minStabilizingFun γ)) := by
  obtain ⟨M, hM⟩ := bddAbove_range_stabilizingUpperBound hγ hper hpos
  refine ⟨M, ?_⟩
  rintro _ ⟨θ, rfl⟩
  exact (minStabilizingFun_le_stabilizingUpperBound hγ hper hpos hstab θ).trans
    (hM (Set.mem_range_self θ))

end PositiveSurfaceEnergy

/-! ### Isotropic benchmark, strongly anisotropic witness, and sharpness of positivity -/

/-- For a nonnegative constant density `γ ≡ c`, every `α ≥ 0` is stabilizing:
`stabilizingSet (fun _ ↦ c) θ = [0, ∞)`. -/
theorem stabilizingSet_const_of_nonneg {c : ℝ} (hc : 0 ≤ c) (θ : ℝ) :
    stabilizingSet (fun _ ↦ c) θ = Set.Ici 0 := by
  ext α
  simp only [mem_stabilizingSet_iff, Set.mem_Ici, and_iff_left_iff_imp]
  intro hα ϕ
  simp only [auxQ, auxP, deriv_const, zero_mul, sub_zero]
  have hcos1 : -1 ≤ Real.cos ϕ := Real.neg_one_le_cos ϕ
  have hcos2 : Real.cos ϕ ≤ 1 := Real.cos_le_one ϕ
  have hsq : (c + c * Real.cos ϕ) ^ 2 ≤ 4 * c ^ 2 := by
    have h1 : 0 ≤ 1 + Real.cos ϕ := by linarith
    have h2 : 1 + Real.cos ϕ ≤ 2 := by linarith
    have h3 : (1 + Real.cos ϕ) ^ 2 ≤ 4 := by nlinarith
    have heq : (c + c * Real.cos ϕ) ^ 2 = c ^ 2 * (1 + Real.cos ϕ) ^ 2 := by ring
    rw [heq]
    nlinarith [sq_nonneg c]
  have hterm : 0 ≤ 4 * c * (α * Real.sin ϕ ^ 2) := by positivity
  linarith

/-- For a nonnegative constant density `γ ≡ c`, `minStabilizingFun (fun _ ↦ c) θ = 0`. -/
theorem minStabilizingFun_const_of_nonneg {c : ℝ} (hc : 0 ≤ c) (θ : ℝ) :
    minStabilizingFun (fun _ ↦ c) θ = 0 := by
  rw [minStabilizingFun_def, stabilizingSet_const_of_nonneg hc θ, csInf_Ici]

/-- Isotropic benchmark: for any positive constant surface energy density `γ ≡ c > 0`, the minimal
stabilizing function vanishes identically (`k₀(θ) = 0`). -/
theorem minStabilizingFun_const_pos {c : ℝ} (hc : 0 < c) (θ : ℝ) :
    minStabilizingFun (fun _ ↦ c) θ = 0 :=
  minStabilizingFun_const_of_nonneg hc.le θ

private lemma contDiff_sin_pow_four : ContDiff ℝ 2 (fun θ : ℝ ↦ Real.sin θ ^ 4) := by
  fun_prop

private lemma periodic_sin_pow_four :
    Function.Periodic (fun θ : ℝ ↦ Real.sin θ ^ 4) (2 * Real.pi) :=
  fun θ ↦ by simp [Real.sin_add_two_pi]

private lemma three_mul_sin_pow_four_sub_shift_pi_nonneg (θ : ℝ) :
    0 ≤ 3 * Real.sin θ ^ 4 - Real.sin (θ - Real.pi) ^ 4 := by
  rw [Real.sin_sub_pi]
  have h4 : (-Real.sin θ) ^ 4 = Real.sin θ ^ 4 := by ring
  rw [h4]
  have hpos : 0 ≤ Real.sin θ ^ 4 := by positivity
  linarith

/-- Sharpness of strict positivity `0 < γ θ`: for `γ(θ) = sin(θ) ^ 4`, the stabilizing set at
`θ = 0` is empty. -/
theorem stabilizingSet_sin_pow_four_zero :
    stabilizingSet (fun θ : ℝ ↦ Real.sin θ ^ 4) 0 = ∅ := by
  ext α
  simp only [mem_stabilizingSet_iff, Set.mem_empty_iff_false, iff_false, not_and, not_forall]
  intro _
  refine ⟨Real.pi / 2, ?_⟩
  have hd0 : deriv (fun θ : ℝ ↦ Real.sin θ ^ 4) 0 = 0 := by
    rw [deriv_fun_pow Real.differentiableAt_sin 4]
    simp
  simp [auxQ, auxP, hd0]

/-- Complete positivity-sharpness witness: `γ(θ) = sin(θ) ^ 4` is `C²`, `2π`-periodic, and
satisfies `0 ≤ 3 γ(θ) - γ(θ - π)` everywhere, yet `stabilizingSet γ 0 = ∅`. -/
theorem sin_pow_four_positivity_sharpness :
    let γ : ℝ → ℝ := fun θ ↦ Real.sin θ ^ 4
    ContDiff ℝ 2 γ ∧
      Function.Periodic γ (2 * Real.pi) ∧
      (∀ θ : ℝ, 0 ≤ 3 * γ θ - γ (θ - Real.pi)) ∧
      stabilizingSet γ 0 = ∅ :=
  ⟨contDiff_sin_pow_four, periodic_sin_pow_four, three_mul_sin_pow_four_sub_shift_pi_nonneg,
    stabilizingSet_sin_pow_four_zero⟩

/-- Strongly anisotropic threshold witness `γ(θ) = 1 + (1 / 2) cos(3θ)`: `γ` is `C²`,
`2π`-periodic, strictly positive everywhere, attains equality `3 γ(π / 3) - γ(π / 3 - π) = 0` in
the optimal energy stability condition, and has a well-defined globally bounded minimal stabilizing
function. -/
theorem threefold_threshold_anisotropy_witness :
    let γ : ℝ → ℝ := fun θ ↦ 1 + 1 / 2 * Real.cos (3 * θ)
    ContDiff ℝ 2 γ ∧
      Function.Periodic γ (2 * Real.pi) ∧
      (∀ θ : ℝ, 0 < γ θ) ∧
      (∀ θ : ℝ, 0 ≤ 3 * γ θ - γ (θ - Real.pi)) ∧
      3 * γ (Real.pi / 3) - γ (Real.pi / 3 - Real.pi) = 0 ∧
      BddAbove (Set.range (minStabilizingFun γ)) := by
  intro γ
  have hγ : ContDiff ℝ 2 γ := by dsimp [γ]; fun_prop
  have hper : Function.Periodic γ (2 * Real.pi) := fun θ ↦ by
    dsimp [γ]
    have heq : 3 * (θ + 2 * Real.pi) = 3 * θ + (3 : ℤ) * (2 * Real.pi) := by push_cast; ring
    rw [heq, Real.cos_periodic.int_mul 3 (3 * θ)]
  have hpos : ∀ θ : ℝ, 0 < γ θ := fun θ ↦ by
    dsimp [γ]
    linarith [Real.neg_one_le_cos (3 * θ)]
  have hstab : ∀ θ : ℝ, 0 ≤ 3 * γ θ - γ (θ - Real.pi) := fun θ ↦ by
    dsimp [γ]
    have hcos : Real.cos (3 * (θ - Real.pi)) = -Real.cos (3 * θ) := by
      have heq : 3 * (θ - Real.pi) = 3 * θ - Real.pi - 2 * Real.pi := by ring
      rw [heq, Real.cos_periodic.sub_eq, Real.cos_sub_pi]
    rw [hcos]
    linarith [Real.neg_one_le_cos (3 * θ)]
  have hcrit : 3 * γ (Real.pi / 3) - γ (Real.pi / 3 - Real.pi) = 0 := by
    dsimp [γ]
    have h1 : 3 * (Real.pi / 3) = Real.pi := by ring
    have h2 : 3 * (Real.pi / 3 - Real.pi) = -(2 * Real.pi) := by ring
    have hc2 : Real.cos (-(2 * Real.pi)) = 1 := by
      rw [Real.cos_neg, Real.cos_two_pi]
    rw [h1, h2, Real.cos_pi, hc2]
    norm_num
  exact ⟨hγ, hper, hpos, hstab, hcrit, bddAbove_range_minStabilizingFun hγ hper hpos hstab⟩

end Papers.arxiv_2501_16660
