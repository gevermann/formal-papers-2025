module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Ren, Peyman Mohajerin Esfahani, Angelos
   Georghiou, "Inverse Optimization via Learning Feasible Regions", arXiv:2505.15025 (v1,
   arXiv:2505.15025v1), https://arxiv.org/abs/2505.15025. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.EReal.BigOperators
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Inverse Optimization Loss Functions and Full Characterization

Formalization of Section 2 (`\label{sec:loss}`, `\label{sec:perf}`) and Appendix A
(`\label{app:proof:full}`) of *Inverse Optimization via Learning Feasible Regions*
(`arXiv:2505.15025v1`).

We formalize the forward/hypothesized optimization model on a decision space `X` and signal space
`S` using extended reals (`EReal`) for infimal objective values and losses so that infeasible or
unbounded programs never trigger real `sInf` junk values:

- `Papers.«arxiv-2505.15025».forwardFeasible`, `Papers.«arxiv-2505.15025».forwardOptVal`, and
  `Papers.«arxiv-2505.15025».forwardArgmin`: feasible region, extended-real optimal value, and
  optimal solution set.
- `Papers.«arxiv-2505.15025».suboptimalityFn`: suboptimality gap `J(x, s) = f(x, s) - v*(s)`.
- `Papers.«arxiv-2505.15025».predLoss` and `Papers.«arxiv-2505.15025».suboptLoss`: predictability
  loss (minimum norm adjustment `‖γ‖` to reach optimality) and suboptimality loss (minimum `ℓ^p`
  norm `‖(γ_f, γ_o)‖` of nonnegative feasibility and suboptimality slacks).
- `Papers.«arxiv-2505.15025».suboptLoss_eq_zero_iff`,
  `Papers.«arxiv-2505.15025».predLoss_eq_zero_iff_mem_closure`,
  `Papers.«arxiv-2505.15025».isClosed_forwardArgmin`, and
  `Papers.«arxiv-2505.15025».predLoss_eq_zero_iff`: full characterization (Proposition 2.1).
  Notice that `suboptLoss = 0 ↔ x ∈ argmin` holds unconditionally for `[Fact (1 ≤ p)]`, while
  the infimal predictability loss vanishes precisely on `closure (argmin)`, coinciding with
  `argmin` whenever `argmin` is closed (in particular under lower semicontinuity or continuity).
- `Papers.«arxiv-2505.15025».empiricalRisk`, `Papers.«arxiv-2505.15025».truePredLoss`,
  `Papers.«arxiv-2505.15025».trueSuboptLoss`, and
  `Papers.«arxiv-2505.15025».truePredLoss_eq_recovered_predLoss_of_unique`: empirical training risk
  and out-of-sample true loss metrics.
- Concrete non-vacuity and intended-domain witnesses on `EuclideanSpace ℝ (Fin 2)` (an explicit
  simplex linear program verified at optimal, strictly suboptimal feasible, and infeasible points).

## Main declarations

- `Papers.«arxiv-2505.15025».forwardFeasible`, `Papers.«arxiv-2505.15025».forwardOptVal`,
  `Papers.«arxiv-2505.15025».forwardArgmin`, `Papers.«arxiv-2505.15025».suboptimalityFn`.
- `Papers.«arxiv-2505.15025».predLoss`, `Papers.«arxiv-2505.15025».suboptLoss`.
- `Papers.«arxiv-2505.15025».suboptLoss_eq_zero_iff`,
  `Papers.«arxiv-2505.15025».isClosed_forwardArgmin`,
  `Papers.«arxiv-2505.15025».predLoss_eq_zero_iff`.
- `Papers.«arxiv-2505.15025».empiricalRisk`, `Papers.«arxiv-2505.15025».truePredLoss`,
  `Papers.«arxiv-2505.15025».trueSuboptLoss`,
  `Papers.«arxiv-2505.15025».truePredLoss_eq_recovered_predLoss_of_unique`.
- `Papers.«arxiv-2505.15025».simplexObj`, `Papers.«arxiv-2505.15025».simplexConstraint`.

## Source correspondence

Anchored to `ICML_2025_CameraReady.tex`:
- Equations `(1)` (`\label{forward_problem}`) and `(2)` (`\label{recovered_p}`):
  `forwardFeasible`, `forwardOptVal`, `forwardArgmin`.
- Section 2 (`\label{sec:loss}`), equation `(3)` (`\label{saa_loss}`): `empiricalRisk`.
- Section 2.1, equations `(4)` (`\label{function:suboptimality}`), `(5a)`–`(5b)` (`\label{losses}`):
  `suboptimalityFn`, `predLoss`, `suboptLoss`.
- Proposition 2.1 (`\label{prop:full}`) and Appendix A (`\label{app:proof:full}`):
  `suboptLoss_eq_zero_iff`, `isClosed_forwardArgmin`, `predLoss_eq_zero_iff`,
  `predLoss_eq_zero_iff_of_lsc`.
- Section 2.2 (`\label{sec:perf}`), equations `(6a)`–`(6b)` (`\label{true_losses}`):
  `truePredLoss`, `trueSuboptLoss`, `truePredLoss_eq_recovered_predLoss_of_unique`.
-/

@[expose] public section

namespace Papers.arxiv_2505_15025

open scoped BigOperators ENNReal
open Set

noncomputable section

section ForwardProblem

variable {X S : Type*}

/-- Feasible region `{x | g x s ≤ 0}` of a parametric optimization program at signal `s`. -/
def forwardFeasible (g : X → S → ℝ) (s : S) : Set X :=
  {x | g x s ≤ 0}

theorem forwardFeasible_def (g : X → S → ℝ) (s : S) :
    forwardFeasible g s = {x | g x s ≤ 0} := rfl

@[simp, grind =]
theorem mem_forwardFeasible (g : X → S → ℝ) (s : S) (x : X) :
    x ∈ forwardFeasible g s ↔ g x s ≤ 0 := Iff.rfl

/-- Extended-real optimal value of minimizing `f · s` over `forwardFeasible g s`. Evaluates to
`⊤` when infeasible and `⊥` when unbounded below. -/
def forwardOptVal (f g : X → S → ℝ) (s : S) : EReal :=
  sInf ((fun y ↦ (f y s : EReal)) '' forwardFeasible g s)

theorem forwardOptVal_def (f g : X → S → ℝ) (s : S) :
    forwardOptVal f g s = sInf ((fun y ↦ (f y s : EReal)) '' forwardFeasible g s) := rfl

theorem forwardOptVal_le_of_mem_forwardFeasible {f g : X → S → ℝ} {s : S} {y : X}
    (hy : y ∈ forwardFeasible g s) : forwardOptVal f g s ≤ (f y s : EReal) :=
  sInf_le (mem_image_of_mem _ hy)

theorem le_forwardOptVal_iff {f g : X → S → ℝ} {s : S} {a : EReal} :
    a ≤ forwardOptVal f g s ↔ ∀ y ∈ forwardFeasible g s, a ≤ (f y s : EReal) := by
  simp [forwardOptVal, le_sInf_iff]

@[simp]
theorem forwardOptVal_eq_top_iff {f g : X → S → ℝ} {s : S} :
    forwardOptVal f g s = ⊤ ↔ forwardFeasible g s = ∅ := by
  simp only [forwardOptVal, sInf_eq_top, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, EReal.coe_ne_top, imp_false, eq_empty_iff_forall_notMem]

theorem forwardOptVal_ne_top_iff {f g : X → S → ℝ} {s : S} :
    forwardOptVal f g s ≠ ⊤ ↔ (forwardFeasible g s).Nonempty := by
  simp [nonempty_iff_ne_empty]

/-- Set of optimal solutions minimizing `f · s` subject to `g · s ≤ 0`. -/
def forwardArgmin (f g : X → S → ℝ) (s : S) : Set X :=
  {x ∈ forwardFeasible g s | ∀ y ∈ forwardFeasible g s, f x s ≤ f y s}

theorem forwardArgmin_def (f g : X → S → ℝ) (s : S) :
    forwardArgmin f g s = {x ∈ forwardFeasible g s | ∀ y ∈ forwardFeasible g s, f x s ≤ f y s} :=
  rfl

@[simp, grind =]
theorem mem_forwardArgmin (f g : X → S → ℝ) (s : S) (x : X) :
    x ∈ forwardArgmin f g s ↔ g x s ≤ 0 ∧ ∀ y, g y s ≤ 0 → f x s ≤ f y s := by
  simp [forwardArgmin]

theorem mem_forwardArgmin_iff_mem_forwardFeasible {f g : X → S → ℝ} {s : S} {x : X} :
    x ∈ forwardArgmin f g s ↔ x ∈ forwardFeasible g s ∧ ∀ y ∈ forwardFeasible g s, f x s ≤ f y s :=
  Iff.rfl

theorem forwardArgmin_subset_forwardFeasible (f g : X → S → ℝ) (s : S) :
    forwardArgmin f g s ⊆ forwardFeasible g s :=
  fun _ hx ↦ hx.1

theorem forwardOptVal_eq_of_mem_forwardArgmin {f g : X → S → ℝ} {s : S} {x : X}
    (hx : x ∈ forwardArgmin f g s) : forwardOptVal f g s = (f x s : EReal) :=
  le_antisymm (forwardOptVal_le_of_mem_forwardFeasible hx.1)
    (le_forwardOptVal_iff.mpr fun y hy ↦ EReal.coe_le_coe (hx.2 y hy))

theorem mem_forwardArgmin_iff_coe_le_forwardOptVal {f g : X → S → ℝ} {s : S} {x : X} :
    x ∈ forwardArgmin f g s ↔ x ∈ forwardFeasible g s ∧ (f x s : EReal) ≤ forwardOptVal f g s := by
  refine ⟨fun hx ↦ ⟨hx.1, (forwardOptVal_eq_of_mem_forwardArgmin hx).ge⟩, fun hx ↦ ?_⟩
  refine ⟨hx.1, fun y hy ↦ ?_⟩
  exact EReal.coe_le_coe_iff.mp (hx.2.trans (forwardOptVal_le_of_mem_forwardFeasible hy))

end ForwardProblem

section Suboptimality

variable {X S : Type*}

/-- Suboptimality function `J(x, s) = f(x, s) - v*(s)` in `EReal`, measuring the gap between the
objective value at `x` and the optimal value of the forward program at signal `s`. -/
def suboptimalityFn (f g : X → S → ℝ) (x : X) (s : S) : EReal :=
  (f x s : EReal) - forwardOptVal f g s

theorem suboptimalityFn_def (f g : X → S → ℝ) (x : X) (s : S) :
    suboptimalityFn f g x s = (f x s : EReal) - forwardOptVal f g s := rfl

@[simp, grind =]
theorem suboptimalityFn_le_zero_iff (f g : X → S → ℝ) (x : X) (s : S) :
    suboptimalityFn f g x s ≤ 0 ↔ (f x s : EReal) ≤ forwardOptVal f g s := by
  rw [suboptimalityFn, EReal.sub_nonpos]

theorem suboptimalityFn_nonneg_iff (f g : X → S → ℝ) (x : X) (s : S) :
    0 ≤ suboptimalityFn f g x s ↔ forwardOptVal f g s ≤ (f x s : EReal) :=
  EReal.sub_nonneg (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))

theorem suboptimalityFn_nonneg_of_mem_forwardFeasible {f g : X → S → ℝ} {x : X} {s : S}
    (hx : x ∈ forwardFeasible g s) : 0 ≤ suboptimalityFn f g x s :=
  (suboptimalityFn_nonneg_iff f g x s).mpr (forwardOptVal_le_of_mem_forwardFeasible hx)

theorem notMem_forwardFeasible_of_suboptimalityFn_neg {f g : X → S → ℝ} {x : X} {s : S}
    (h : suboptimalityFn f g x s < 0) : x ∉ forwardFeasible g s :=
  fun hx ↦ (suboptimalityFn_nonneg_of_mem_forwardFeasible hx).not_gt h

theorem suboptimalityFn_eq_zero_of_mem_forwardArgmin {f g : X → S → ℝ} {x : X} {s : S}
    (hx : x ∈ forwardArgmin f g s) : suboptimalityFn f g x s = 0 := by
  rw [suboptimalityFn, forwardOptVal_eq_of_mem_forwardArgmin hx,
    EReal.sub_self (EReal.coe_ne_top _) (EReal.coe_ne_bot _)]

theorem suboptimalityFn_le_zero_iff_of_mem_forwardFeasible {f g : X → S → ℝ} {x : X} {s : S}
    (hx : x ∈ forwardFeasible g s) :
    suboptimalityFn f g x s ≤ 0 ↔ x ∈ forwardArgmin f g s := by
  rw [suboptimalityFn_le_zero_iff, mem_forwardArgmin_iff_coe_le_forwardOptVal]
  exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩

theorem mem_forwardArgmin_iff_suboptimalityFn (f g : X → S → ℝ) (x : X) (s : S) :
    x ∈ forwardArgmin f g s ↔ g x s ≤ 0 ∧ suboptimalityFn f g x s ≤ 0 := by
  rw [mem_forwardArgmin_iff_coe_le_forwardOptVal, mem_forwardFeasible, suboptimalityFn_le_zero_iff]

theorem suboptimalityFn_eq_bot_of_forwardFeasible_eq_empty {f g : X → S → ℝ} {x : X} {s : S}
    (hs : forwardFeasible g s = ∅) : suboptimalityFn f g x s = ⊥ := by
  rw [suboptimalityFn, forwardOptVal_eq_top_iff.mpr hs, EReal.sub_top]

theorem suboptimalityFn_eq_top_of_forwardOptVal_eq_bot {f g : X → S → ℝ} {x : X} {s : S}
    (hs : forwardOptVal f g s = ⊥) : suboptimalityFn f g x s = ⊤ := by
  rw [suboptimalityFn, hs, EReal.coe_sub_bot]

theorem suboptimalityFn_eq_coe_of_ne {f g : X → S → ℝ} {x : X} {s : S}
    (htop : forwardOptVal f g s ≠ ⊤) (hbot : forwardOptVal f g s ≠ ⊥) :
    suboptimalityFn f g x s = ((f x s - (forwardOptVal f g s).toReal : ℝ) : EReal) := by
  rw [suboptimalityFn, EReal.coe_sub, EReal.coe_toReal htop hbot]

end Suboptimality

section LossDefinitions

/-- Predictability loss `ℓᵖ(x, s)`: infimum of `‖γ‖` over shifts `γ : X` making `x + γ` both
feasible and optimal (`g (x + γ) s ≤ 0` and `J(x + γ, s) ≤ 0`). -/
def predLoss {X S : Type*} [NormedAddCommGroup X] (f g : X → S → ℝ) (x : X) (s : S) : EReal :=
  sInf {v : EReal | ∃ γ : X, v = (‖γ‖ : EReal) ∧ g (x + γ) s ≤ 0 ∧
    suboptimalityFn f g (x + γ) s ≤ 0}

theorem predLoss_def {X S : Type*} [NormedAddCommGroup X] (f g : X → S → ℝ) (x : X) (s : S) :
    predLoss f g x s = sInf {v : EReal | ∃ γ : X, v = (‖γ‖ : EReal) ∧ g (x + γ) s ≤ 0 ∧
      suboptimalityFn f g (x + γ) s ≤ 0} := rfl

theorem predLoss_eq_sInf_forwardArgmin {X S : Type*} [NormedAddCommGroup X]
    (f g : X → S → ℝ) (x : X) (s : S) :
    predLoss f g x s =
      sInf {v : EReal | ∃ γ : X, v = (‖γ‖ : EReal) ∧ x + γ ∈ forwardArgmin f g s} := by
  simp only [predLoss, mem_forwardArgmin_iff_suboptimalityFn]

theorem predLoss_eq_sInf_dist {X S : Type*} [NormedAddCommGroup X]
    (f g : X → S → ℝ) (x : X) (s : S) :
    predLoss f g x s = sInf ((fun y ↦ (dist y x : EReal)) '' forwardArgmin f g s) := by
  rw [predLoss_eq_sInf_forwardArgmin]
  congr 1
  ext v
  constructor
  · rintro ⟨γ, rfl, hγ⟩
    refine ⟨x + γ, hγ, ?_⟩
    dsimp only
    rw [dist_eq_norm, add_sub_cancel_left]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y - x, ?_, ?_⟩
    · dsimp only
      rw [dist_eq_norm]
    · rwa [add_sub_cancel]

theorem predLoss_nonneg {X S : Type*} [NormedAddCommGroup X]
    (f g : X → S → ℝ) (x : X) (s : S) : 0 ≤ predLoss f g x s := by
  refine le_sInf fun v hv ↦ ?_
  rcases hv with ⟨γ, rfl, _, _⟩
  exact EReal.coe_nonneg.mpr (norm_nonneg γ)

theorem predLoss_le_norm {X S : Type*} [NormedAddCommGroup X]
    {f g : X → S → ℝ} {x γ : X} {s : S} (hγ : x + γ ∈ forwardArgmin f g s) :
    predLoss f g x s ≤ (‖γ‖ : EReal) := by
  rw [predLoss_eq_sInf_forwardArgmin]
  exact sInf_le ⟨γ, rfl, hγ⟩

theorem predLoss_le_dist {X S : Type*} [NormedAddCommGroup X]
    {f g : X → S → ℝ} {x y : X} {s : S} (hy : y ∈ forwardArgmin f g s) :
    predLoss f g x s ≤ (dist y x : EReal) := by
  rw [predLoss_eq_sInf_dist]
  exact sInf_le (mem_image_of_mem _ hy)

@[simp]
theorem predLoss_eq_top_iff {X S : Type*} [NormedAddCommGroup X]
    (f g : X → S → ℝ) (x : X) (s : S) :
    predLoss f g x s = ⊤ ↔ forwardArgmin f g s = ∅ := by
  rw [predLoss_eq_sInf_dist, sInf_eq_top]
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    EReal.coe_ne_top, imp_false, eq_empty_iff_forall_notMem]

theorem predLoss_lt_top_iff {X S : Type*} [NormedAddCommGroup X]
    (f g : X → S → ℝ) (x : X) (s : S) :
    predLoss f g x s < ⊤ ↔ (forwardArgmin f g s).Nonempty := by
  rw [lt_top_iff_ne_top, ne_eq, predLoss_eq_top_iff, nonempty_iff_ne_empty]

theorem predLoss_eq_norm_of_unique {X S : Type*} [NormedAddCommGroup X]
    {f g : X → S → ℝ} {s : S} {xStar : X} (huniq : forwardArgmin f g s = {xStar}) (x : X) :
    predLoss f g x s = (‖xStar - x‖ : EReal) := by
  rw [predLoss_eq_sInf_dist, huniq, image_singleton, sInf_singleton, dist_eq_norm]

/-- Suboptimality loss `ℓ^sub_p(x, s)`: infimum of `‖(γ_f, γ_o)‖_p` over nonnegative slacks
`γ_f, γ_o ≥ 0` satisfying `g(x, s) ≤ γ_f` and `J(x, s) ≤ γ_o`. -/
def suboptLoss {X S : Type*} (p : ℝ≥0∞) (f g : X → S → ℝ) (x : X) (s : S) : EReal :=
  sInf {v : EReal | ∃ γf γo : ℝ, 0 ≤ γf ∧ 0 ≤ γo ∧
    v = (‖WithLp.toLp p ![γf, γo]‖ : EReal) ∧ g x s ≤ γf ∧ suboptimalityFn f g x s ≤ (γo : EReal)}

theorem suboptLoss_def {X S : Type*} (p : ℝ≥0∞) (f g : X → S → ℝ) (x : X) (s : S) :
    suboptLoss p f g x s = sInf {v : EReal | ∃ γf γo : ℝ, 0 ≤ γf ∧ 0 ≤ γo ∧
      v = (‖WithLp.toLp p ![γf, γo]‖ : EReal) ∧ g x s ≤ γf ∧
      suboptimalityFn f g x s ≤ (γo : EReal)} := rfl

private lemma piLp_two_norm_nonneg (p : ℝ≥0∞) (a b : ℝ) :
    0 ≤ ‖WithLp.toLp p ![a, b]‖ := by
  rcases p.trichotomy with (rfl | rfl | hp)
  · simp [PiLp.norm_eq_card]
  · rw [PiLp.norm_eq_ciSup]
    exact Real.iSup_nonneg fun _ ↦ norm_nonneg _
  · rw [PiLp.norm_eq_sum hp]
    exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

theorem suboptLoss_nonneg {X S : Type*} (p : ℝ≥0∞) (f g : X → S → ℝ) (x : X) (s : S) :
    0 ≤ suboptLoss p f g x s := by
  refine le_sInf fun v hv ↦ ?_
  rcases hv with ⟨γf, γo, _, _, rfl, _, _⟩
  exact EReal.coe_nonneg.mpr (piLp_two_norm_nonneg p γf γo)

theorem suboptLoss_le_norm {X S : Type*} (p : ℝ≥0∞) {f g : X → S → ℝ} {x : X} {s : S}
    {γf γo : ℝ} (hγf0 : 0 ≤ γf) (hγo0 : 0 ≤ γo) (hg : g x s ≤ γf)
    (hJ : suboptimalityFn f g x s ≤ (γo : EReal)) :
    suboptLoss p f g x s ≤ (‖WithLp.toLp p ![γf, γo]‖ : EReal) :=
  sInf_le ⟨γf, γo, hγf0, hγo0, rfl, hg, hJ⟩

private lemma norm_toLp_two_mono {p : ℝ≥0∞} [Fact (1 ≤ p)] {a a' b b' : ℝ}
    (ha : 0 ≤ a) (haa' : a ≤ a') (hb : 0 ≤ b) (hbb' : b ≤ b') :
    ‖WithLp.toLp p ![a, b]‖ ≤ ‖WithLp.toLp p ![a', b']‖ := by
  rcases p.dichotomy with (rfl | hp)
  · rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    refine ciSup_le fun i ↦ ?_
    fin_cases i
    · have h0 : a' ≤ ⨆ j : Fin 2, ‖![a', b'] j‖ := by
        simpa [abs_of_nonneg (ha.trans haa')] using
          le_ciSup (Finite.bddAbove_range fun j : Fin 2 ↦ ‖![a', b'] j‖) 0
      simpa [abs_of_nonneg ha] using haa'.trans h0
    · have h1 : b' ≤ ⨆ j : Fin 2, ‖![a', b'] j‖ := by
        simpa [abs_of_nonneg (hb.trans hbb')] using
          le_ciSup (Finite.bddAbove_range fun j : Fin 2 ↦ ‖![a', b'] j‖) 1
      simpa [abs_of_nonneg hb] using hbb'.trans h1
  · have hp0 : 0 < p.toReal := zero_lt_one.trans_le hp
    rw [PiLp.norm_eq_sum hp0, PiLp.norm_eq_sum hp0]
    gcongr with i
    fin_cases i
    · simp [abs_of_nonneg ha, abs_of_nonneg (ha.trans haa'), haa']
    · simp [abs_of_nonneg hb, abs_of_nonneg (hb.trans hbb'), hbb']

@[simp]
theorem suboptLoss_eq_top_iff {X S : Type*} (p : ℝ≥0∞) (f g : X → S → ℝ) (x : X) (s : S) :
    suboptLoss p f g x s = ⊤ ↔ forwardOptVal f g s = ⊥ := by
  constructor
  · intro h
    by_contra hbot
    have hJ : ∃ γo : ℝ, 0 ≤ γo ∧ suboptimalityFn f g x s ≤ (γo : EReal) := by
      by_cases htop : forwardOptVal f g s = ⊤
      · refine ⟨0, le_rfl, ?_⟩
        rw [suboptimalityFn, htop, EReal.sub_top]
        exact bot_le
      · refine ⟨max (f x s - (forwardOptVal f g s).toReal) 0, le_max_right _ _, ?_⟩
        rw [suboptimalityFn_eq_coe_of_ne htop hbot, EReal.coe_le_coe_iff]
        exact le_max_left _ _
    rcases hJ with ⟨γo, hγo0, hγo⟩
    have hle := suboptLoss_le_norm p (le_max_right (g x s) 0) hγo0 (le_max_left _ _) hγo
    rw [h, top_le_iff] at hle
    exact EReal.coe_ne_top _ hle
  · intro hbot
    rw [suboptLoss, sInf_eq_top]
    rintro v ⟨γf, γo, _, _, rfl, _, hγo⟩
    rw [suboptimalityFn_eq_top_of_forwardOptVal_eq_bot hbot, top_le_iff] at hγo
    exact (EReal.coe_ne_top _ hγo).elim

theorem suboptLoss_lt_top_iff {X S : Type*} (p : ℝ≥0∞) (f g : X → S → ℝ) (x : X) (s : S) :
    suboptLoss p f g x s < ⊤ ↔ ⊥ < forwardOptVal f g s := by
  rw [lt_top_iff_ne_top, bot_lt_iff_ne_bot, ne_eq, ne_eq, suboptLoss_eq_top_iff]

theorem suboptLoss_eq_norm_of_bot_lt {X S : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f g : X → S → ℝ} {x : X} {s : S} (hbot : ⊥ < forwardOptVal f g s) :
    suboptLoss p f g x s =
      (‖WithLp.toLp p ![max (g x s) 0, max ((suboptimalityFn f g x s).toReal) 0]‖ : EReal) := by
  have hJle :
      suboptimalityFn f g x s ≤ ((max ((suboptimalityFn f g x s).toReal) 0 : ℝ) : EReal) := by
    by_cases htop : forwardOptVal f g s = ⊤
    · simp [suboptimalityFn, htop]
    · have hcoe := suboptimalityFn_eq_coe_of_ne (x := x) htop hbot.ne'
      rw [hcoe, EReal.toReal_coe, EReal.coe_le_coe_iff]
      exact le_max_left _ _
  refine le_antisymm
    (suboptLoss_le_norm p (le_max_right _ _) (le_max_right _ _) (le_max_left _ _) hJle) ?_
  refine le_sInf ?_
  rintro v ⟨γf, γo, hγf0, hγo0, rfl, hg, hγo⟩
  refine EReal.coe_le_coe (norm_toLp_two_mono (le_max_right _ _) (max_le hg hγf0)
    (le_max_right _ _) (max_le ?_ hγo0))
  by_cases htop : forwardOptVal f g s = ⊤
  · simp [suboptimalityFn, htop, hγo0]
  · rw [suboptimalityFn_eq_coe_of_ne htop hbot.ne', EReal.toReal_coe]
    rw [suboptimalityFn_eq_coe_of_ne htop hbot.ne', EReal.coe_le_coe_iff] at hγo
    exact hγo

theorem norm_toLp_two_L1 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖WithLp.toLp 1 ![a, b]‖ = a + b := by
  rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
  simp [abs_of_nonneg ha, abs_of_nonneg hb]

theorem norm_toLp_two_L2 {a b : ℝ} :
    ‖WithLp.toLp 2 ![a, b]‖ = √(a ^ 2 + b ^ 2) := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  simp

theorem norm_toLp_two_top {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖WithLp.toLp ⊤ ![a, b]‖ = max a b := by
  rw [PiLp.norm_eq_ciSup]
  refine le_antisymm (ciSup_le fun i ↦ ?_) (max_le ?_ ?_)
  · fin_cases i
    · simp [abs_of_nonneg ha]
    · simp [abs_of_nonneg hb]
  · simpa [abs_of_nonneg ha] using
      le_ciSup (Finite.bddAbove_range fun i : Fin 2 ↦ ‖![a, b] i‖) 0
  · simpa [abs_of_nonneg hb] using
      le_ciSup (Finite.bddAbove_range fun i : Fin 2 ↦ ‖![a, b] i‖) 1

end LossDefinitions

section FullCharacterization

private lemma toLp_two_zero (p : ℝ≥0∞) :
    WithLp.toLp p ![(0 : ℝ), 0] = 0 := by
  ext i
  fin_cases i <;> rfl

theorem suboptLoss_eq_zero_of_mem_forwardArgmin {X S : Type*} (p : ℝ≥0∞)
    {f g : X → S → ℝ} {x : X} {s : S} (hx : x ∈ forwardArgmin f g s) :
    suboptLoss p f g x s = 0 := by
  refine le_antisymm ?_ (suboptLoss_nonneg p f g x s)
  have hmem := (mem_forwardArgmin_iff_suboptimalityFn f g x s).mp hx
  have hle := suboptLoss_le_norm p le_rfl le_rfl hmem.1 (by simpa using hmem.2)
  have hnorm : ‖WithLp.toLp p ![(0 : ℝ), 0]‖ = 0 := by
    rw [toLp_two_zero]
    rcases p.trichotomy with (rfl | rfl | hp)
    · simp [PiLp.norm_eq_card]
    · simp
    · simp [PiLp.norm_eq_sum hp, Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]
  simpa [hnorm] using hle

/-- Full characterization for the suboptimality loss: `ℓ^sub_p(x, s) = 0 ↔ x ∈ argmin`
unconditionally for all `p ≥ 1`. -/
theorem suboptLoss_eq_zero_iff {X S : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f g : X → S → ℝ) (x : X) (s : S) :
    suboptLoss p f g x s = 0 ↔ x ∈ forwardArgmin f g s := by
  refine ⟨fun h0 ↦ (mem_forwardArgmin_iff_suboptimalityFn f g x s).mpr ⟨?_, ?_⟩,
    suboptLoss_eq_zero_of_mem_forwardArgmin p⟩
  · by_contra! hg
    have hle : (g x s : EReal) ≤ suboptLoss p f g x s := by
      refine le_sInf ?_
      rintro v ⟨γf, γo, hγf0, _, rfl, hgx, _⟩
      have hcoord : g x s ≤ ‖WithLp.toLp p ![γf, γo]‖ := by
        calc
          g x s ≤ γf := hgx
          _ = ‖(WithLp.toLp p ![γf, γo] : PiLp p fun _ : Fin 2 ↦ ℝ) 0‖ := by
            simp [abs_of_nonneg hγf0]
          _ ≤ ‖WithLp.toLp p ![γf, γo]‖ := PiLp.norm_apply_le _ 0
      exact EReal.coe_le_coe hcoord
    rw [h0, EReal.coe_nonpos] at hle
    linarith
  · by_contra! hJ
    by_cases htop : suboptimalityFn f g x s = ⊤
    · have hemp : suboptLoss p f g x s = ⊤ := by
        rw [suboptLoss, sInf_eq_top]
        rintro v ⟨γf, γo, _, _, rfl, _, hγo⟩
        rw [htop, top_le_iff] at hγo
        exact (EReal.coe_ne_top _ hγo).elim
      rw [h0] at hemp
      exact EReal.zero_ne_top hemp
    · have hbot : suboptimalityFn f g x s ≠ ⊥ := (bot_le.trans_lt hJ).ne'
      set δ : ℝ := (suboptimalityFn f g x s).toReal
      have hδpos : 0 < δ := EReal.toReal_pos hJ htop
      have hδcoe : (δ : EReal) = suboptimalityFn f g x s := EReal.coe_toReal htop hbot
      have hle : (δ : EReal) ≤ suboptLoss p f g x s := by
        refine le_sInf ?_
        rintro v ⟨γf, γo, _, hγo0, rfl, _, hγo⟩
        rw [← hδcoe, EReal.coe_le_coe_iff] at hγo
        have hcoord : δ ≤ ‖WithLp.toLp p ![γf, γo]‖ := by
          calc
            δ ≤ γo := hγo
            _ = ‖(WithLp.toLp p ![γf, γo] : PiLp p fun _ : Fin 2 ↦ ℝ) 1‖ := by
              simp [abs_of_nonneg hγo0]
            _ ≤ ‖WithLp.toLp p ![γf, γo]‖ := PiLp.norm_apply_le _ 1
        exact EReal.coe_le_coe hcoord
      rw [h0, EReal.coe_nonpos] at hle
      linarith

theorem predLoss_eq_zero_of_mem_forwardArgmin {X S : Type*} [NormedAddCommGroup X]
    {f g : X → S → ℝ} {x : X} {s : S} (hx : x ∈ forwardArgmin f g s) :
    predLoss f g x s = 0 := by
  refine le_antisymm ?_ (predLoss_nonneg f g x s)
  have hle := predLoss_le_norm (x := x) (γ := 0) (by simpa using hx)
  simpa using hle

/-- Unconditional zero-loss characterization for the infimal predictability loss:
`ℓᵖ(x, s) = 0 ↔ x ∈ closure (argmin)`. -/
theorem predLoss_eq_zero_iff_mem_closure {X S : Type*} [NormedAddCommGroup X]
    (f g : X → S → ℝ) (x : X) (s : S) :
    predLoss f g x s = 0 ↔ x ∈ closure (forwardArgmin f g s) := by
  rw [Metric.mem_closure_iff]
  constructor
  · intro h0 ε hε
    have hlt : predLoss f g x s < (ε : EReal) := by
      rw [h0]
      exact EReal.coe_pos.mpr hε
    rw [predLoss_eq_sInf_dist, sInf_lt_iff] at hlt
    rcases hlt with ⟨v, ⟨y, hy, rfl⟩, hvy⟩
    refine ⟨y, hy, ?_⟩
    rw [dist_comm]
    exact EReal.coe_lt_coe_iff.mp hvy
  · intro hx
    refine le_antisymm ?_ (predLoss_nonneg f g x s)
    refine EReal.le_of_forall_lt_iff_le.mp fun ε hε ↦ ?_
    obtain ⟨y, hy, hyd⟩ := hx ε (EReal.coe_pos.mp hε)
    refine (predLoss_le_dist hy).trans (EReal.coe_le_coe ?_)
    rw [dist_comm]
    exact hyd.le

/-- Lower semicontinuity of both `f · s` and `g · s` implies that the optimal solution set
`forwardArgmin f g s` is closed. -/
theorem isClosed_forwardArgmin {X S : Type*} [TopologicalSpace X]
    {f g : X → S → ℝ} {s : S} (hf : LowerSemicontinuous (fun y ↦ f y s))
    (hg : LowerSemicontinuous (fun y ↦ g y s)) :
    IsClosed (forwardArgmin f g s) := by
  have heq : forwardArgmin f g s =
      {y | g y s ≤ 0} ∩ {y | (f y s : EReal) ≤ forwardOptVal f g s} := by
    ext y
    exact mem_forwardArgmin_iff_coe_le_forwardOptVal
  rw [heq]
  refine IsClosed.inter (hg.isClosed_preimage 0) ?_
  cases hopt : forwardOptVal f g s with
  | bot =>
    have hemp : {y : X | (f y s : EReal) ≤ ⊥} = ∅ := by
      ext y
      simp [EReal.coe_ne_bot]
    rw [hemp]
    exact isClosed_empty
  | coe r =>
    have hpre : {y : X | (f y s : EReal) ≤ (r : EReal)} = (fun y ↦ f y s) ⁻¹' Iic r := by
      ext y
      simp [EReal.coe_le_coe_iff]
    rw [hpre]
    exact hf.isClosed_preimage r
  | top =>
    have huniv : {y : X | (f y s : EReal) ≤ ⊤} = univ := by
      ext y
      simp
    rw [huniv]
    exact isClosed_univ

theorem isClosed_forwardArgmin_of_continuous {X S : Type*} [TopologicalSpace X]
    {f g : X → S → ℝ} {s : S} (hf : Continuous (fun y ↦ f y s))
    (hg : Continuous (fun y ↦ g y s)) :
    IsClosed (forwardArgmin f g s) :=
  isClosed_forwardArgmin hf.lowerSemicontinuous hg.lowerSemicontinuous

/-- Full characterization for the predictability loss when the optimal solution set is closed:
`ℓᵖ(x, s) = 0 ↔ x ∈ argmin`. -/
theorem predLoss_eq_zero_iff {X S : Type*} [NormedAddCommGroup X]
    {f g : X → S → ℝ} {x : X} {s : S} (hcl : IsClosed (forwardArgmin f g s)) :
    predLoss f g x s = 0 ↔ x ∈ forwardArgmin f g s := by
  rw [predLoss_eq_zero_iff_mem_closure, hcl.closure_eq]

theorem predLoss_eq_zero_iff_of_lsc {X S : Type*} [NormedAddCommGroup X]
    {f g : X → S → ℝ} {x : X} {s : S} (hf : LowerSemicontinuous (fun y ↦ f y s))
    (hg : LowerSemicontinuous (fun y ↦ g y s)) :
    predLoss f g x s = 0 ↔ x ∈ forwardArgmin f g s :=
  predLoss_eq_zero_iff (isClosed_forwardArgmin hf hg)

theorem predLoss_eq_zero_iff_of_continuous {X S : Type*} [NormedAddCommGroup X]
    {f g : X → S → ℝ} {x : X} {s : S} (hf : Continuous (fun y ↦ f y s))
    (hg : Continuous (fun y ↦ g y s)) :
    predLoss f g x s = 0 ↔ x ∈ forwardArgmin f g s :=
  predLoss_eq_zero_iff (isClosed_forwardArgmin_of_continuous hf hg)

/-- Sharpness of closedness in `predLoss_eq_zero_iff`: when `forwardArgmin` is not closed,
`predLoss` can vanish at a point outside `forwardArgmin`. -/
theorem exists_not_isClosed_forwardArgmin_predLoss_eq_zero :
    ∃ (f g : ℝ → Unit → ℝ) (x : ℝ),
      predLoss f g x () = 0 ∧ x ∉ forwardArgmin f g () := by
  let f : ℝ → Unit → ℝ := fun _ _ ↦ 0
  let g : ℝ → Unit → ℝ := fun y _ ↦ if 0 < y then 0 else 1
  refine ⟨f, g, 0, ?_, ?_⟩
  · rw [predLoss_eq_zero_iff_mem_closure]
    have harg : forwardArgmin f g () = Ioi 0 := by
      ext y
      simp only [mem_forwardArgmin, mem_Ioi, f, g]
      constructor
      · rintro ⟨hy, _⟩
        by_contra! hle
        rw [ite_eq_right hle.not_gt] at hy
        linarith
      · intro hy
        exact ⟨by simp [hy], fun _ _ ↦ le_rfl⟩
    rw [harg, closure_Ioi]
    simp
  · simp [mem_forwardArgmin, g]

end FullCharacterization

section RiskAndOutOfSample

/-- Empirical average training risk `(1 / N) ∑_{i=1}^N loss(x_i, s_i)` in `EReal`, returning `0`
on an empty dataset (`N = 0`). -/
def empiricalRisk {X S : Type*} (loss : X → S → EReal) {N : ℕ} (data : Fin N → X × S) : EReal :=
  if N = 0 then 0 else (∑ i : Fin N, loss (data i).1 (data i).2) / (N : EReal)

theorem empiricalRisk_def {X S : Type*} (loss : X → S → EReal) {N : ℕ} (data : Fin N → X × S) :
    empiricalRisk loss data =
      if N = 0 then 0 else (∑ i : Fin N, loss (data i).1 (data i).2) / (N : EReal) := rfl

@[simp]
theorem empiricalRisk_zero {X S : Type*} (loss : X → S → EReal) (data : Fin 0 → X × S) :
    empiricalRisk loss data = 0 :=
  ite_eq_left rfl

theorem empiricalRisk_of_ne_zero {X S : Type*} (loss : X → S → EReal) {N : ℕ} (hN : N ≠ 0)
    (data : Fin N → X × S) :
    empiricalRisk loss data = (∑ i : Fin N, loss (data i).1 (data i).2) / (N : EReal) :=
  ite_eq_right hN

theorem empiricalRisk_nonneg {X S : Type*} {loss : X → S → EReal} {N : ℕ}
    {data : Fin N → X × S} (hnonneg : ∀ i, 0 ≤ loss (data i).1 (data i).2) :
    0 ≤ empiricalRisk loss data := by
  by_cases hN : N = 0
  · subst hN
    simp
  · rw [empiricalRisk_of_ne_zero _ hN]
    change 0 ≤ (∑ i : Fin N, loss (data i).1 (data i).2) * (N : EReal)⁻¹
    refine EReal.mul_nonneg (Finset.sum_nonneg fun i _ ↦ hnonneg i) ?_
    rw [← EReal.coe_coe_eq_natCast, ← EReal.coe_inv, EReal.coe_nonneg]
    positivity

theorem empiricalRisk_eq_zero_iff {X S : Type*} {loss : X → S → EReal} {N : ℕ} (hN : N ≠ 0)
    {data : Fin N → X × S} (hnonneg : ∀ i, 0 ≤ loss (data i).1 (data i).2) :
    empiricalRisk loss data = 0 ↔ ∀ i, loss (data i).1 (data i).2 = 0 := by
  rw [empiricalRisk_of_ne_zero _ hN]
  change (∑ i : Fin N, loss (data i).1 (data i).2) * (N : EReal)⁻¹ = 0 ↔ _
  have hinv : (N : EReal)⁻¹ ≠ 0 := by
    rw [← EReal.coe_coe_eq_natCast, ← EReal.coe_inv, EReal.coe_ne_zero]
    positivity
  rw [mul_eq_zero, or_iff_left hinv]
  refine ⟨fun hsum i ↦ ?_, fun hall ↦ by simp [hall]⟩
  refine le_antisymm ?_ (hnonneg i)
  calc
    loss (data i).1 (data i).2 ≤ ∑ j : Fin N, loss (data j).1 (data j).2 :=
      Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i)
    _ = 0 := hsum

theorem empiricalRisk_predLoss_eq_zero_iff {X S : Type*} [NormedAddCommGroup X]
    {f g : X → S → ℝ} {N : ℕ} (hN : N ≠ 0) (data : Fin N → X × S)
    (hcl : ∀ i, IsClosed (forwardArgmin f g (data i).2)) :
    empiricalRisk (predLoss f g) data = 0 ↔ ∀ i, (data i).1 ∈ forwardArgmin f g (data i).2 := by
  rw [empiricalRisk_eq_zero_iff hN fun i ↦ predLoss_nonneg f g _ _]
  exact forall_congr' fun i ↦ predLoss_eq_zero_iff (hcl i)

theorem empiricalRisk_suboptLoss_eq_zero_iff {X S : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f g : X → S → ℝ} {N : ℕ} (hN : N ≠ 0) (data : Fin N → X × S) :
    empiricalRisk (suboptLoss p f g) data = 0 ↔
      ∀ i, (data i).1 ∈ forwardArgmin f g (data i).2 := by
  rw [empiricalRisk_eq_zero_iff hN fun i ↦ suboptLoss_nonneg p f g _ _]
  exact forall_congr' fun i ↦ suboptLoss_eq_zero_iff f g _ _

theorem exists_notMem_forwardArgmin_of_empiricalRisk_suboptLoss_pos {X S : Type*} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {f g : X → S → ℝ} {N : ℕ} {data : Fin N → X × S}
    (hpos : 0 < empiricalRisk (suboptLoss p f g) data) :
    ∃ i, (data i).1 ∉ forwardArgmin f g (data i).2 := by
  by_cases hN : N = 0
  · subst hN
    simp at hpos
  · by_contra! hall
    have hzero := (empiricalRisk_suboptLoss_eq_zero_iff (p := p) hN data).mpr hall
    exact hpos.ne' hzero

/-- Out-of-sample true predictability loss `ℓᵖ(x*_θ(s), s)`, evaluating the forward
predictability loss at a recovered optimizer `xStar s`. -/
def truePredLoss {X S : Type*} [NormedAddCommGroup X]
    (f g : X → S → ℝ) (xStar : S → X) (s : S) : EReal :=
  predLoss f g (xStar s) s

theorem truePredLoss_def {X S : Type*} [NormedAddCommGroup X]
    (f g : X → S → ℝ) (xStar : S → X) (s : S) :
    truePredLoss f g xStar s = predLoss f g (xStar s) s := rfl

/-- Out-of-sample true suboptimality loss `ℓ^sub_p(x*_θ(s), s)`, evaluating the forward
suboptimality loss at a recovered optimizer `xStar s`. -/
def trueSuboptLoss {X S : Type*} (p : ℝ≥0∞)
    (f g : X → S → ℝ) (xStar : S → X) (s : S) : EReal :=
  suboptLoss p f g (xStar s) s

theorem trueSuboptLoss_def {X S : Type*} (p : ℝ≥0∞)
    (f g : X → S → ℝ) (xStar : S → X) (s : S) :
    trueSuboptLoss p f g xStar s = suboptLoss p f g (xStar s) s := rfl

theorem truePredLoss_eq_zero_of_mem_forwardArgmin {X S : Type*} [NormedAddCommGroup X]
    {f g : X → S → ℝ} {xStar : S → X} {s : S} (hx : xStar s ∈ forwardArgmin f g s) :
    truePredLoss f g xStar s = 0 :=
  predLoss_eq_zero_of_mem_forwardArgmin hx

theorem truePredLoss_eq_zero_iff {X S : Type*} [NormedAddCommGroup X]
    {f g : X → S → ℝ} {xStar : S → X} {s : S} (hcl : IsClosed (forwardArgmin f g s)) :
    truePredLoss f g xStar s = 0 ↔ xStar s ∈ forwardArgmin f g s :=
  predLoss_eq_zero_iff hcl

theorem trueSuboptLoss_eq_zero_iff {X S : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f g : X → S → ℝ) (xStar : S → X) (s : S) :
    trueSuboptLoss p f g xStar s = 0 ↔ xStar s ∈ forwardArgmin f g s :=
  suboptLoss_eq_zero_iff f g (xStar s) s

/-- When both the true forward problem `(f, g)` and the recovered problem `(fθ, gθ)` have unique
optimal solutions `xTrue` and `xRec` at signal `s`, the true predictability loss at `xRec`
equals the sample-based recovered predictability loss at `xTrue`. -/
theorem truePredLoss_eq_recovered_predLoss_of_unique {X S : Type*} [NormedAddCommGroup X]
    {f g fθ gθ : X → S → ℝ} {s : S} {xTrue : S → X} {xRec : S → X}
    (htrue : forwardArgmin f g s = {xTrue s})
    (hrec : forwardArgmin fθ gθ s = {xRec s}) :
    truePredLoss f g xRec s = predLoss fθ gθ (xTrue s) s := by
  rw [truePredLoss_def, predLoss_eq_norm_of_unique htrue (xRec s),
    predLoss_eq_norm_of_unique hrec (xTrue s), norm_sub_rev]

/-- Out-of-sample true predictability risk `(1 / N) ∑_{i=1}^N ℓᵖ(x*_θ(s_i), s_i)`. -/
def empiricalTruePredLoss {X S : Type*} [NormedAddCommGroup X]
    (f g : X → S → ℝ) (xStar : S → X) {N : ℕ} (signals : Fin N → S) : EReal :=
  empiricalRisk (fun x s ↦ predLoss f g x s) (fun i ↦ (xStar (signals i), signals i))

theorem empiricalTruePredLoss_def {X S : Type*} [NormedAddCommGroup X]
    (f g : X → S → ℝ) (xStar : S → X) {N : ℕ} (signals : Fin N → S) :
    empiricalTruePredLoss f g xStar signals =
      empiricalRisk (fun x s ↦ predLoss f g x s) (fun i ↦ (xStar (signals i), signals i)) := rfl

/-- Out-of-sample true suboptimality risk `(1 / N) ∑_{i=1}^N ℓ^sub_p(x*_θ(s_i), s_i)`. -/
def empiricalTrueSuboptLoss {X S : Type*} (p : ℝ≥0∞)
    (f g : X → S → ℝ) (xStar : S → X) {N : ℕ} (signals : Fin N → S) : EReal :=
  empiricalRisk (fun x s ↦ suboptLoss p f g x s) (fun i ↦ (xStar (signals i), signals i))

theorem empiricalTrueSuboptLoss_def {X S : Type*} (p : ℝ≥0∞)
    (f g : X → S → ℝ) (xStar : S → X) {N : ℕ} (signals : Fin N → S) :
    empiricalTrueSuboptLoss p f g xStar signals =
      empiricalRisk (fun x s ↦ suboptLoss p f g x s) (fun i ↦ (xStar (signals i), signals i)) :=
  rfl

theorem empiricalTruePredLoss_eq_zero_iff {X S : Type*} [NormedAddCommGroup X]
    {f g : X → S → ℝ} {xStar : S → X} {N : ℕ} (hN : N ≠ 0) (signals : Fin N → S)
    (hcl : ∀ i, IsClosed (forwardArgmin f g (signals i))) :
    empiricalTruePredLoss f g xStar signals = 0 ↔
      ∀ i, xStar (signals i) ∈ forwardArgmin f g (signals i) :=
  empiricalRisk_predLoss_eq_zero_iff hN (fun i ↦ (xStar (signals i), signals i)) hcl

theorem empiricalTrueSuboptLoss_eq_zero_iff {X S : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f g : X → S → ℝ} {xStar : S → X} {N : ℕ} (hN : N ≠ 0) (signals : Fin N → S) :
    empiricalTrueSuboptLoss p f g xStar signals = 0 ↔
      ∀ i, xStar (signals i) ∈ forwardArgmin f g (signals i) :=
  empiricalRisk_suboptLoss_eq_zero_iff hN (fun i ↦ (xStar (signals i), signals i))

end RiskAndOutOfSample

section SimplexLPWitness

/-- Objective `s * x₁ + (1 - s) * x₂` on `EuclideanSpace ℝ (Fin 2)` for the simplex linear
program witness. -/
def simplexObj (x : EuclideanSpace ℝ (Fin 2)) (s : ℝ) : ℝ :=
  s * x 0 + (1 - s) * x 1

/-- Constraint encoding the standard 1-simplex `Δ₁ = {x ∈ ℝ² | 0 ≤ x₁, 0 ≤ x₂, x₁ + x₂ = 1}`
as a single scalar inequality `simplexConstraint x s ≤ 0`. -/
def simplexConstraint (x : EuclideanSpace ℝ (Fin 2)) (_s : ℝ) : ℝ :=
  max (max (-x 0) (-x 1)) |x 0 + x 1 - 1|

theorem mem_forwardFeasible_simplex (x : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    x ∈ forwardFeasible simplexConstraint s ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 = 1 := by
  simp only [mem_forwardFeasible, simplexConstraint, max_le_iff, neg_nonpos, abs_nonpos_iff,
    sub_eq_zero, and_assoc]

theorem continuous_simplexObj (s : ℝ) : Continuous (fun x ↦ simplexObj x s) :=
  (continuous_const.mul (PiLp.continuous_apply 2 _ 0)).add
    (continuous_const.mul (PiLp.continuous_apply 2 _ 1))

theorem continuous_simplexConstraint (s : ℝ) : Continuous (fun x ↦ simplexConstraint x s) :=
  (((PiLp.continuous_apply 2 _ 0).neg).max ((PiLp.continuous_apply 2 _ 1).neg)).max
    (((PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1)).sub continuous_const).abs

theorem isClosed_forwardArgmin_simplex (s : ℝ) :
    IsClosed (forwardArgmin simplexObj simplexConstraint s) :=
  isClosed_forwardArgmin_of_continuous (continuous_simplexObj s) (continuous_simplexConstraint s)

theorem forwardOptVal_simplex_quarter :
    forwardOptVal simplexObj simplexConstraint (1 / 4) = ((1 / 4 : ℝ) : EReal) := by
  let xOpt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hxOpt : xOpt ∈ forwardFeasible simplexConstraint (1 / 4) := by
    rw [mem_forwardFeasible_simplex]
    norm_num [xOpt, PiLp.toLp_apply]
  have hval : simplexObj xOpt (1 / 4) = 1 / 4 := by
    simp [simplexObj, xOpt]
  refine le_antisymm ?_ (le_forwardOptVal_iff.mpr fun y hy ↦ EReal.coe_le_coe ?_)
  · have hle := forwardOptVal_le_of_mem_forwardFeasible (f := simplexObj) hxOpt
    rwa [hval] at hle
  · rw [mem_forwardFeasible_simplex] at hy
    dsimp only [simplexObj]
    linarith [hy.1, hy.2.1, hy.2.2]

theorem forwardArgmin_simplex_quarter :
    forwardArgmin simplexObj simplexConstraint (1 / 4) = {WithLp.toLp 2 ![1, 0]} := by
  ext y
  rw [mem_singleton_iff, mem_forwardArgmin_iff_mem_forwardFeasible, mem_forwardFeasible_simplex]
  constructor
  · rintro ⟨⟨hy0, hy1, hsum⟩, hmin⟩
    have hxOpt : WithLp.toLp 2 ![1, 0] ∈ forwardFeasible simplexConstraint (1 / 4) := by
      rw [mem_forwardFeasible_simplex]
      norm_num [PiLp.toLp_apply]
    have hle := hmin _ hxOpt
    simp only [simplexObj, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
    have hy1_zero : y 1 = 0 := by linarith
    have hy0_one : y 0 = 1 := by linarith
    ext i
    fin_cases i <;> simp [hy0_one, hy1_zero]
  · rintro rfl
    refine ⟨by norm_num [PiLp.toLp_apply], fun z hz ↦ ?_⟩
    rw [mem_forwardFeasible_simplex] at hz
    simp only [simplexObj, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [hz.1, hz.2.1, hz.2.2]

theorem predLoss_simplex_quarter_opt :
    predLoss simplexObj simplexConstraint (WithLp.toLp 2 ![1, 0]) (1 / 4) = 0 := by
  rw [predLoss_eq_norm_of_unique forwardArgmin_simplex_quarter, sub_self, norm_zero, EReal.coe_zero]

theorem suboptLoss_simplex_quarter_opt (p : ℝ≥0∞) :
    suboptLoss p simplexObj simplexConstraint (WithLp.toLp 2 ![1, 0]) (1 / 4) = 0 := by
  refine suboptLoss_eq_zero_of_mem_forwardArgmin p ?_
  rw [forwardArgmin_simplex_quarter, mem_singleton_iff]

theorem predLoss_simplex_quarter_sub :
    predLoss simplexObj simplexConstraint (WithLp.toLp 2 ![0, 1]) (1 / 4) =
      (Real.sqrt 2 : EReal) ∧
      0 < predLoss simplexObj simplexConstraint (WithLp.toLp 2 ![0, 1]) (1 / 4) := by
  have hval :
      predLoss simplexObj simplexConstraint (WithLp.toLp 2 ![0, 1]) (1 / 4) =
        (Real.sqrt 2 : EReal) := by
    rw [predLoss_eq_norm_of_unique forwardArgmin_simplex_quarter, EuclideanSpace.norm_eq,
      Fin.sum_univ_two]
    have hnorm : √(‖(WithLp.toLp 2 ![1, 0] - WithLp.toLp 2 ![0, 1] :
        EuclideanSpace ℝ (Fin 2)) 0‖ ^ 2 +
        ‖(WithLp.toLp 2 ![1, 0] - WithLp.toLp 2 ![0, 1] :
        EuclideanSpace ℝ (Fin 2)) 1‖ ^ 2) = √2 := by
      simp [PiLp.sub_apply]
      norm_num
    rw [hnorm]
  refine ⟨hval, ?_⟩
  rw [hval, EReal.coe_pos]
  positivity

theorem suboptLoss_simplex_quarter_sub :
    suboptLoss 2 simplexObj simplexConstraint (WithLp.toLp 2 ![0, 1]) (1 / 4) =
      ((1 / 2 : ℝ) : EReal) ∧
      0 < suboptLoss 2 simplexObj simplexConstraint (WithLp.toLp 2 ![0, 1]) (1 / 4) := by
  have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hbot : ⊥ < forwardOptVal simplexObj simplexConstraint (1 / 4) := by
    rw [forwardOptVal_simplex_quarter]
    exact EReal.bot_lt_coe _
  have hg : simplexConstraint (WithLp.toLp 2 ![0, 1]) (1 / 4) = 0 := by
    simp [simplexConstraint]
  have hJ :
      suboptimalityFn simplexObj simplexConstraint (WithLp.toLp 2 ![0, 1]) (1 / 4) =
        ((1 / 2 : ℝ) : EReal) := by
    rw [suboptimalityFn, forwardOptVal_simplex_quarter, ← EReal.coe_sub]
    simp only [simplexObj, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hval :
      suboptLoss 2 simplexObj simplexConstraint (WithLp.toLp 2 ![0, 1]) (1 / 4) =
        ((1 / 2 : ℝ) : EReal) := by
    rw [suboptLoss_eq_norm_of_bot_lt hbot, hg, hJ, EReal.toReal_coe, max_self]
    rw [show max (1 / 2 : ℝ) 0 = 1 / 2 by norm_num, norm_toLp_two_L2,
      show (0 : ℝ) ^ 2 + (1 / 2) ^ 2 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hval, ?_⟩
  rw [hval, EReal.coe_pos]
  norm_num

theorem predLoss_simplex_quarter_infeasible :
    predLoss simplexObj simplexConstraint (WithLp.toLp 2 ![1, 1]) (1 / 4) = (1 : EReal) ∧
      0 < predLoss simplexObj simplexConstraint (WithLp.toLp 2 ![1, 1]) (1 / 4) := by
  have hval :
      predLoss simplexObj simplexConstraint (WithLp.toLp 2 ![1, 1]) (1 / 4) = (1 : EReal) := by
    rw [predLoss_eq_norm_of_unique forwardArgmin_simplex_quarter, EuclideanSpace.norm_eq,
      Fin.sum_univ_two]
    have hnorm : √(‖(WithLp.toLp 2 ![1, 0] - WithLp.toLp 2 ![1, 1] :
        EuclideanSpace ℝ (Fin 2)) 0‖ ^ 2 +
        ‖(WithLp.toLp 2 ![1, 0] - WithLp.toLp 2 ![1, 1] :
        EuclideanSpace ℝ (Fin 2)) 1‖ ^ 2) = 1 := by
      simp [PiLp.sub_apply]
    rw [hnorm, EReal.coe_one]
  refine ⟨hval, ?_⟩
  rw [hval]
  exact EReal.coe_pos.mpr zero_lt_one

theorem suboptLoss_simplex_quarter_infeasible :
    suboptLoss 2 simplexObj simplexConstraint (WithLp.toLp 2 ![1, 1]) (1 / 4) =
      ((5 / 4 : ℝ) : EReal) ∧
      0 < suboptLoss 2 simplexObj simplexConstraint (WithLp.toLp 2 ![1, 1]) (1 / 4) := by
  have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hbot : ⊥ < forwardOptVal simplexObj simplexConstraint (1 / 4) := by
    rw [forwardOptVal_simplex_quarter]
    exact EReal.bot_lt_coe _
  have hg : simplexConstraint (WithLp.toLp 2 ![1, 1]) (1 / 4) = 1 := by
    simp [simplexConstraint]
  have hJ :
      suboptimalityFn simplexObj simplexConstraint (WithLp.toLp 2 ![1, 1]) (1 / 4) =
        ((3 / 4 : ℝ) : EReal) := by
    rw [suboptimalityFn, forwardOptVal_simplex_quarter, ← EReal.coe_sub]
    simp only [simplexObj, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hval :
      suboptLoss 2 simplexObj simplexConstraint (WithLp.toLp 2 ![1, 1]) (1 / 4) =
        ((5 / 4 : ℝ) : EReal) := by
    rw [suboptLoss_eq_norm_of_bot_lt hbot, hg, hJ, EReal.toReal_coe]
    rw [show max (1 : ℝ) 0 = 1 by norm_num, show max (3 / 4 : ℝ) 0 = 3 / 4 by norm_num,
      norm_toLp_two_L2, show (1 : ℝ) ^ 2 + (3 / 4) ^ 2 = (5 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  refine ⟨hval, ?_⟩
  rw [hval, EReal.coe_pos]
  norm_num

theorem empiricalRisk_simplex_quarter_witness :
    let dataOpt : Fin 2 → EuclideanSpace ℝ (Fin 2) × ℝ :=
      ![(WithLp.toLp 2 ![1, 0], 1 / 4), (WithLp.toLp 2 ![1, 0], 1 / 4)]
    let dataMixed : Fin 2 → EuclideanSpace ℝ (Fin 2) × ℝ :=
      ![(WithLp.toLp 2 ![1, 0], 1 / 4), (WithLp.toLp 2 ![1, 1], 1 / 4)]
    empiricalRisk (suboptLoss 2 simplexObj simplexConstraint) dataOpt = 0 ∧
      empiricalRisk (suboptLoss 2 simplexObj simplexConstraint) dataMixed =
        ((5 / 8 : ℝ) : EReal) := by
  have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  constructor
  · rw [empiricalRisk_suboptLoss_eq_zero_iff (by norm_num)]
    intro i
    fin_cases i <;>
      · change WithLp.toLp 2 ![1, 0] ∈ forwardArgmin simplexObj simplexConstraint (1 / 4)
        rw [forwardArgmin_simplex_quarter, mem_singleton_iff]
  · rw [empiricalRisk_of_ne_zero _ (by norm_num), Fin.sum_univ_two]
    change (suboptLoss 2 simplexObj simplexConstraint (WithLp.toLp 2 ![1, 0]) (1 / 4) +
      suboptLoss 2 simplexObj simplexConstraint (WithLp.toLp 2 ![1, 1]) (1 / 4)) / (2 : EReal) =
      ((5 / 8 : ℝ) : EReal)
    rw [suboptLoss_simplex_quarter_opt, suboptLoss_simplex_quarter_infeasible.1, zero_add]
    change ((5 / 4 : ℝ) : EReal) * ((2 : ℝ) : EReal)⁻¹ = ((5 / 8 : ℝ) : EReal)
    rw [← EReal.coe_inv, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
    norm_num

end SimplexLPWitness

end

end Papers.arxiv_2505_15025
