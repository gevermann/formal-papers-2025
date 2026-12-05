module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: G. V. R. Babu and Alemayehu G. Negash
(G. N. Alemayehu), "A Common Fixed Point Theorem For Weakly Compatible Mappings Satisfying
Property (E. A)", arXiv:2508.00839 (v1), https://arxiv.org/abs/2508.00839 (Applied Mathematics
E-Notes, 10 (2010), 167-174). Original paper copyright (c) 2010, 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Topology.FixedPoint.PropertyEA

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Modified Beg–Abbas Common Fixed Point Theorem

This module formalizes the modified Beg–Abbas common fixed point theorem of Babu and Alemayehu
(`arXiv:2508.00839v1`, Section 2), its Beg–Abbas specialization (Section 1), the supporting
non-monotone non-coercive piecewise control example on $\mathbb{R}_{\ge 0}$, a sharpness witness
for the completeness of $f(X)$, and a counterexample clarifying the conclusion wording of the
cited Beg–Abbas statement.

Let $(X, d)$ be a nonempty metric space and $T, f : X \to X$ be weakly compatible self-maps with
$T(X) \subseteq f(X)$ and $f(X)$ complete in $X$. If $T$ is weakly contractive relative to $f$
for some continuous control function $\varphi : \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$
satisfying $\varphi(0) = 0$ and $\varphi(t) > 0$ for all $t > 0$, then $f$ and $T$ admit a unique
common fixed point in $X$ without assuming monotonicity or coercivity
$\lim_{t \to \infty} \varphi(t) = \infty$.

## Main declarations

- `dist_jungck_succ_le`, `tendsto_dist_jungck_zero`,
  `cauchySeq_jungck_apply`, `isCoincidencePt_of_tendsto_jungck`: step-decay,
  asymptotic regularity, Cauchyness, and coincidence-point limit lemmas for Jungck sequences
  $f(x_{n+1}) = T(x_n)$ under relative weak contractivity.
- `existsUnique_commonFixedPt_of_range_subset_isComplete`: modified Beg–Abbas common fixed
  point theorem removing monotonicity and coercivity of the control function.
- `existsUnique_commonFixedPt_beg_abbas`: Beg–Abbas common fixed point theorem with a
  monotone coercive control function.
- `not_existsUnique_fixedPt_beg_abbas_left`: counterexample on $\mathbb{R}_{\ge 0}$ showing
  that under the hypotheses of the Beg–Abbas theorem, $f$ alone need not have a unique fixed point
  even though $(f, T)$ has a unique common fixed point.
- `nonMonoPiecewiseF`, `nonMonoPiecewiseT`, `nonMonoPiecewisePhi` and
  associated verification theorems: concrete piecewise example on $\mathbb{R}_{\ge 0}$ with unique
  common fixed point $2/3$, non-monotone control $\varphi$, and
  $\lim_{t \to \infty} \varphi(t) = 0$.
- `halfOpenIncompleteT` and `sharpness_isComplete_range`: completeness sharpness
  witness on $(0, 1]$ showing that dropping completeness of $f(X)$ destroys existence of common
  fixed points.

## Source correspondence

- `arXiv:2508.00839v1`, Theorem 1.5 (Beg–Abbas, Theorem 2.5):
  `existsUnique_commonFixedPt_beg_abbas`, `not_existsUnique_fixedPt_beg_abbas_left`.
- `arXiv:2508.00839v1`, Definition 1.6: reused via `Metric.IsWeakControl`,
  `Metric.IsWeaklyContractiveWithRel`, `Metric.IsWeaklyContractiveRel`.
- `arXiv:2508.00839v1`, Theorem 2.1 (and proof eqs. (2)–(15)):
  `dist_jungck_succ_le`, `tendsto_dist_jungck_zero`,
  `cauchySeq_jungck_apply`, `isCoincidencePt_of_tendsto_jungck`,
  `existsUnique_commonFixedPt_of_range_subset_isComplete`.
- `arXiv:2508.00839v1`, Example 2.2: `nonMonoPiecewiseF`, `nonMonoPiecewiseT`,
  `nonMonoPiecewisePhi`, `weaklyCompatible_nonMonoPiecewise`,
  `range_nonMonoPiecewiseT_subset`, `range_nonMonoPiecewiseF_eq`,
  `isComplete_range_nonMonoPiecewiseF`, `isWeakControl_nonMonoPiecewisePhi`,
  `isWeaklyContractiveWithRel_nonMonoPiecewise`,
  `isWeaklyContractiveRel_nonMonoPiecewise`,
  `isCommonFixedPt_nonMonoPiecewise_two_thirds`,
  `eq_two_thirds_of_isCommonFixedPt_nonMonoPiecewise`,
  `not_monotone_nonMonoPiecewisePhi`, `tendsto_nonMonoPiecewisePhi_zero`,
  `not_tendsto_atTop_nonMonoPiecewisePhi`.
- Completeness sharpness companion to Theorem 2.1: `halfOpenIncompleteT`,
  `sharpness_isComplete_range`.

## Formalization Notes

- In `arXiv:2508.00839v1`, Theorem 1.5 (line 124 of `AMEN__090818__Final_version.tex`), the
  conclusion reads "then $f$ and $T$ have a unique fixed point in $X$", omitting the word "common"
  whereas "common fixed points" is stated on line 112 and in the cited Beg–Abbas Theorem 2.5.
  Taking $X = \mathbb{R}_{\ge 0}$, $f = \mathrm{id}$, $T \equiv 0$, and $\varphi(t) = t/2$
  satisfies all hypotheses of Theorem 1.5 and has unique common fixed point $0$, while $f$ fixes
  every point of $\mathbb{R}_{\ge 0}$ (`not_existsUnique_fixedPt_beg_abbas_left`).
-/

@[expose] public section

namespace Papers.arxiv_2508_00839

open Metric

/-! ### 1. Jungck Sequences and the Modified Beg–Abbas Theorem -/

section JungckSequence

open Filter

variable {X : Type*} [PseudoMetricSpace X] {φ : NNReal → NNReal} {T f : X → X}

/-- Consecutive step contraction and monotonicity for a Jungck sequence $f(x_{n+1}) = T(x_n)$
under a relative weak contraction with control $\varphi$: for every $n \in \mathbb{N}$,
$d(f(x_{n+1}), f(x_{n+2})) \le d(f(x_n), f(x_{n+1})) - \varphi(d(f(x_n), f(x_{n+1})))$, and hence
$n \mapsto d(f(x_n), f(x_{n+1}))$ is antitone. -/
theorem dist_jungck_succ_le (hcontr : IsWeaklyContractiveWithRel φ T f) {x : ℕ → X}
    (hx : ∀ n : ℕ, f (x (n + 1)) = T (x n)) :
    (∀ n : ℕ,
      dist (f (x (n + 1))) (f (x (n + 2))) ≤
        dist (f (x n)) (f (x (n + 1))) - (φ (nndist (f (x n)) (f (x (n + 1)))) : ℝ)) ∧
    Antitone (fun n ↦ dist (f (x n)) (f (x (n + 1)))) := by
  have hstep : ∀ n : ℕ,
      dist (f (x (n + 1))) (f (x (n + 2))) ≤
        dist (f (x n)) (f (x (n + 1))) - (φ (nndist (f (x n)) (f (x (n + 1)))) : ℝ) := by
    intro n
    calc
      dist (f (x (n + 1))) (f (x (n + 2))) = dist (T (x n)) (T (x (n + 1))) := by
        rw [hx n, hx (n + 1)]
      _ ≤ dist (f (x n)) (f (x (n + 1))) - (φ (nndist (f (x n)) (f (x (n + 1)))) : ℝ) :=
        (isWeaklyContractiveWithRel_iff.mp hcontr).2 (x n) (x (n + 1))
  refine ⟨hstep, antitone_nat_of_succ_le fun n ↦ ?_⟩
  exact le_trans (hstep n) (sub_le_self _ (NNReal.coe_nonneg _))

/-- Asymptotic regularity for a Jungck sequence $f(x_{n+1}) = T(x_n)$ under a relative weak
contraction with control $\varphi$: $d(f(x_n), f(x_{n+1})) \to 0$ as $n \to \infty$. -/
theorem tendsto_dist_jungck_zero (hcontr : IsWeaklyContractiveWithRel φ T f) {x : ℕ → X}
    (hx : ∀ n : ℕ, f (x (n + 1)) = T (x n)) :
    Tendsto (fun n ↦ dist (f (x n)) (f (x (n + 1)))) atTop (nhds 0) :=
  ((isWeaklyContractiveWithRel_iff.mp hcontr).1.tendsto_dist_succ_zero_of_step_le
    (dist_jungck_succ_le hcontr hx).1).2

/-- Cauchyness of the image sequences $n \mapsto T(x_n)$ and $n \mapsto f(x_{n+1})$ for a Jungck
sequence $f(x_{n+1}) = T(x_n)$ under a relative weak contraction with control $\varphi$. -/
theorem cauchySeq_jungck_apply (hcontr : IsWeaklyContractiveWithRel φ T f) {x : ℕ → X}
    (hx : ∀ n : ℕ, f (x (n + 1)) = T (x n)) :
    CauchySeq (fun n ↦ T (x n)) ∧ CauchySeq (fun n ↦ f (x (n + 1))) := by
  have hφ : IsWeakControl φ := (isWeaklyContractiveWithRel_iff.mp hcontr).1
  have hineq := (isWeaklyContractiveWithRel_iff.mp hcontr).2
  have hcauchy_fx : CauchySeq (fun n ↦ f (x n)) :=
    hφ.cauchySeq_of_dist_succ_le fun m n ↦ by
      rw [hx m, hx n]
      exact hineq (x m) (x n)
  have hcauchy_shift : CauchySeq (fun n ↦ f (x (n + 1))) :=
    hcauchy_fx.comp_tendsto (tendsto_add_atTop_nat 1)
  have heq : (fun n ↦ T (x n)) = (fun n ↦ f (x (n + 1))) := funext fun n ↦ (hx n).symm
  exact ⟨heq ▸ hcauchy_shift, hcauchy_shift⟩

end JungckSequence

section ModifiedBegAbbas

open Filter Set

variable {X : Type*} [MetricSpace X] {φ : NNReal → NNReal} {T f : X → X}

/-- Coincidence limit lemma for a Jungck sequence $f(x_{n+1}) = T(x_n)$ under a relative weak
contraction on a metric space: if $f(x_{n+1}) \to f(u)$, then $u$ is a coincidence point of
$(f, T)$. -/
theorem isCoincidencePt_of_tendsto_jungck (hcontr : IsWeaklyContractiveWithRel φ T f) {x : ℕ → X}
    (hx : ∀ n : ℕ, f (x (n + 1)) = T (x n)) {u : X}
    (htend : Tendsto (fun n ↦ f (x (n + 1))) atTop (nhds (f u))) :
    Function.IsCoincidencePt f T u := by
  have hφ : IsWeakControl φ := (isWeaklyContractiveWithRel_iff.mp hcontr).1
  have hineq := (isWeaklyContractiveWithRel_iff.mp hcontr).2
  have hfx : Tendsto (fun n ↦ f (x n)) atTop (nhds (f u)) :=
    (tendsto_add_atTop_iff_nat 1).mp htend
  have hdist_lhs : Tendsto (fun n ↦ dist (f (x (n + 1))) (T u)) atTop (nhds (dist (f u) (T u))) :=
    htend.dist tendsto_const_nhds
  have hdist_rhs : Tendsto (fun n ↦ dist (f (x n)) (f u)) atTop (nhds 0) := by
    simpa only [dist_self] using hfx.dist (tendsto_const_nhds (x := f u))
  have hnndist_rhs : Tendsto (fun n ↦ nndist (f (x n)) (f u)) atTop (nhds 0) := by
    rw [← NNReal.tendsto_coe]
    simpa only [coe_nndist, NNReal.coe_zero] using hdist_rhs
  have hφ_tend : Tendsto (fun n ↦ (φ (nndist (f (x n)) (f u)) : ℝ)) atTop (nhds 0) := by
    have hcont : Tendsto (fun n ↦ (φ (nndist (f (x n)) (f u)) : ℝ)) atTop (nhds (φ 0 : ℝ)) :=
      NNReal.continuous_coe.continuousAt.tendsto.comp
        (hφ.continuous.continuousAt.tendsto.comp hnndist_rhs)
    simpa only [hφ.map_zero, NNReal.coe_zero] using hcont
  have hsub_tend :
      Tendsto (fun n ↦ dist (f (x n)) (f u) - (φ (nndist (f (x n)) (f u)) : ℝ)) atTop (nhds 0) := by
    simpa only [sub_zero] using hdist_rhs.sub hφ_tend
  have hle : dist (f u) (T u) ≤ 0 :=
    le_of_tendsto_of_tendsto hdist_lhs hsub_tend <| Eventually.of_forall fun n ↦ by
      dsimp only
      rw [hx n]
      exact hineq (x n) u
  exact Function.isCoincidencePt_iff.mpr
    (dist_eq_zero.mp (le_antisymm hle dist_nonneg))

end ModifiedBegAbbas

section ModifiedBegAbbasMain

open Filter Set

/-- Modified Beg–Abbas common fixed point theorem: if $(f, T)$ is a weakly compatible pair of
self-maps on a nonempty metric space such that $T$ is weakly contractive relative to $f$,
$T(X) \subseteq f(X)$, and $f(X)$ is complete, then $f$ and $T$ admit a unique common fixed point
in $X$. -/
theorem existsUnique_commonFixedPt_of_range_subset_isComplete
    {X : Type*} [MetricSpace X] [Nonempty X] {T f : X → X}
    (hwc : Function.WeaklyCompatible f T)
    (hcontr : IsWeaklyContractiveRel T f)
    (hrange : Set.range T ⊆ Set.range f)
    (hcomp : IsComplete (Set.range f)) :
    ∃! z : X, Function.IsCommonFixedPt f T z := by
  obtain ⟨φ, hφ_contr⟩ := isWeaklyContractiveRel_iff.mp hcontr
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hstep_ex : ∀ a : X, ∃ b : X, f b = T a := fun a ↦ hrange ⟨a, rfl⟩
  choose g hg using hstep_ex
  let x : ℕ → X := fun n ↦ g^[n] x₀
  have hx : ∀ n : ℕ, f (x (n + 1)) = T (x n) := fun n ↦ by
    change f (g^[n + 1] x₀) = T (g^[n] x₀)
    rw [Function.iterate_succ_apply']
    exact hg (g^[n] x₀)
  have hcauchy : CauchySeq (fun n ↦ f (x (n + 1))) := (cauchySeq_jungck_apply hφ_contr hx).2
  have hmem : ∀ n : ℕ, f (x (n + 1)) ∈ Set.range f := fun n ↦ ⟨x (n + 1), rfl⟩
  obtain ⟨y, hy_mem, hy_tend⟩ := cauchySeq_tendsto_of_isComplete hcomp hmem hcauchy
  obtain ⟨u, rfl⟩ := hy_mem
  have hcoinc : Function.IsCoincidencePt f T u :=
    isCoincidencePt_of_tendsto_jungck hφ_contr hx hy_tend
  exact hcontr.existsUnique_commonFixedPt_of_exists_isCoincidencePt hwc ⟨u, hcoinc⟩

/-- Beg–Abbas common fixed point theorem: if $(f, T)$ is a weakly compatible pair of self-maps on a
nonempty metric space satisfying $d(T(x), T(y)) \le d(f(x), f(y)) - \varphi(d(f(x), f(y)))$ for a
monotone weak control function $\varphi$ with $\lim_{t \to \infty} \varphi(t) = \infty$,
$T(X) \subseteq f(X)$, and $f(X)$ complete, then $f$ and $T$ admit a unique common fixed point in
$X$. -/
theorem existsUnique_commonFixedPt_beg_abbas
    {X : Type*} [MetricSpace X] [Nonempty X] {T f : X → X}
    (hwc : Function.WeaklyCompatible f T)
    (hcontr : ∃ φ : NNReal → NNReal, IsWeakControl φ ∧ Monotone φ ∧
      Filter.Tendsto φ Filter.atTop Filter.atTop ∧
      ∀ x y : X, dist (T x) (T y) ≤ dist (f x) (f y) - (φ (nndist (f x) (f y)) : ℝ))
    (hrange : Set.range T ⊆ Set.range f)
    (hcomp : IsComplete (Set.range f)) :
    ∃! z : X, Function.IsCommonFixedPt f T z := by
  obtain ⟨φ, hφ, _, _, hineq⟩ := hcontr
  exact existsUnique_commonFixedPt_of_range_subset_isComplete hwc
    (isWeaklyContractiveRel_iff.mpr ⟨φ, isWeaklyContractiveWithRel_iff.mpr ⟨hφ, hineq⟩⟩)
    hrange hcomp

end ModifiedBegAbbasMain

/-! ### 2. Clarification Counterexample for the Beg–Abbas Statement Wording -/

section BegAbbasWordingCounterexample

open Filter Set

/-- On $\mathbb{R}_{\ge 0}$, the pair $f = \mathrm{id}$ and $T \equiv 0$ with linear control
$\varphi(t) = \frac{1}{2} t$ satisfies every hypothesis of `existsUnique_commonFixedPt_beg_abbas`
(including strict monotonicity and coercivity of $\varphi$) and admits $0$ as a common fixed point,
yet $f$ does not have a unique fixed point in $\mathbb{R}_{\ge 0}$ since $f$ fixes every point. -/
theorem not_existsUnique_fixedPt_beg_abbas_left :
    let f : NNReal → NNReal := id
    let T : NNReal → NNReal := fun _ ↦ 0
    let φ : NNReal → NNReal := fun t ↦ (1 / 2 : NNReal) * t
    Function.WeaklyCompatible f T ∧
      IsWeakControl φ ∧
      StrictMono φ ∧
      Monotone φ ∧
      Tendsto φ atTop atTop ∧
      (∀ x y : NNReal, dist (T x) (T y) ≤ dist (f x) (f y) - (φ (nndist (f x) (f y)) : ℝ)) ∧
      Set.range T ⊆ Set.range f ∧
      IsComplete (Set.range f) ∧
      Function.IsCommonFixedPt f T 0 ∧
      ¬ ∃! z : NNReal, Function.IsFixedPt f z := by
  intro f T φ
  have hhalf_pos : (0 : NNReal) < (1 / 2 : NNReal) := by norm_num
  have hφ_ctrl : IsWeakControl φ := isWeakControl_const_mul hhalf_pos
  have hφ_strict : StrictMono φ := fun a b hab ↦ mul_lt_mul_of_pos_left hab hhalf_pos
  have hφ_mono : Monotone φ := hφ_strict.monotone
  have hφ_tend : Tendsto φ atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨2 * b, fun a ha ↦ ?_⟩
    change b ≤ (1 / 2 : NNReal) * a
    calc
      b = (1 / 2 : NNReal) * (2 * b) := by ring
      _ ≤ (1 / 2 : NNReal) * a := mul_le_mul_of_nonneg_left ha zero_le
  have hineq : ∀ x y : NNReal,
      dist (T x) (T y) ≤ dist (f x) (f y) - (φ (nndist (f x) (f y)) : ℝ) := by
    intro x y
    have h0 : dist (T x) (T y) = 0 := dist_self 0
    have hcoe : (φ (nndist (f x) (f y)) : ℝ) = (1 / 2 : ℝ) * dist (f x) (f y) := by
      change (((1 / 2 : NNReal) * nndist x y : NNReal) : ℝ) = (1 / 2 : ℝ) * dist x y
      rw [NNReal.coe_mul, coe_nndist]
      norm_num
    rw [h0, hcoe]
    have hd : (0 : ℝ) ≤ dist (f x) (f y) := dist_nonneg
    linarith
  have hrange : Set.range T ⊆ Set.range f := by
    rintro y ⟨_, rfl⟩
    exact ⟨0, rfl⟩
  have hcomp : IsComplete (Set.range f) := by
    rw [Set.range_id]
    exact isComplete_univ
  have hcfp : Function.IsCommonFixedPt f T 0 := Function.isCommonFixedPt_iff.mpr ⟨rfl, rfl⟩
  have hnot_uniq : ¬ ∃! z : NNReal, Function.IsFixedPt f z := by
    rintro ⟨z, _, huniq⟩
    have h0 : (0 : NNReal) = z := huniq 0 rfl
    have h1 : (1 : NNReal) = z := huniq 1 rfl
    exact zero_ne_one (h0.trans h1.symm)
  exact ⟨Function.weaklyCompatible_id_left T, hφ_ctrl, hφ_strict, hφ_mono, hφ_tend, hineq,
    hrange, hcomp, hcfp, hnot_uniq⟩

end BegAbbasWordingCounterexample

/-! ### 3. Concrete Non-Monotone, Non-Coercive Control Example on $\mathbb{R}_{\ge 0}$ -/

section NonMonoPiecewiseExample

open Filter Set

/-- Piecewise self-map $f : \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$ sending $[0, 2/3)$ to $1/3$,
$2/3$ to $2/3$, and $(2/3, \infty)$ to $5/6$. -/
noncomputable def nonMonoPiecewiseF (x : NNReal) : NNReal :=
  if x < 2 / 3 then 1 / 3 else if x = 2 / 3 then 2 / 3 else 5 / 6

lemma nonMonoPiecewiseF_def (x : NNReal) :
    nonMonoPiecewiseF x = if x < 2 / 3 then 1 / 3 else if x = 2 / 3 then 2 / 3 else 5 / 6 := rfl

/-- Evaluation of `nonMonoPiecewiseF` on $[0, 2/3)$. -/
@[simp, grind =]
theorem nonMonoPiecewiseF_of_lt {x : NNReal} (hx : x < 2 / 3) :
    nonMonoPiecewiseF x = 1 / 3 := by
  rw [nonMonoPiecewiseF_def, ite_eq_left_iff]
  exact fun h ↦ absurd hx h

/-- Value of `nonMonoPiecewiseF` at $2/3$. -/
@[simp, grind =]
theorem nonMonoPiecewiseF_two_thirds :
    nonMonoPiecewiseF (2 / 3 : NNReal) = 2 / 3 := by
  rw [nonMonoPiecewiseF_def, ite_eq_right (lt_irrefl _), ite_eq_left rfl]

/-- Evaluation of `nonMonoPiecewiseF` on $(2/3, \infty)$. -/
@[simp, grind =]
theorem nonMonoPiecewiseF_of_gt {x : NNReal} (hx : 2 / 3 < x) :
    nonMonoPiecewiseF x = 5 / 6 := by
  rw [nonMonoPiecewiseF_def, ite_eq_right (not_lt.mpr (le_of_lt hx)), ite_eq_right hx.ne']

/-- Piecewise self-map $T : \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$ sending $[0, 2/3)$ to $5/6$
and $[2/3, \infty)$ to $2/3$. -/
noncomputable def nonMonoPiecewiseT (x : NNReal) : NNReal :=
  if x < 2 / 3 then 5 / 6 else 2 / 3

lemma nonMonoPiecewiseT_def (x : NNReal) :
    nonMonoPiecewiseT x = if x < 2 / 3 then 5 / 6 else 2 / 3 := rfl

/-- Evaluation of `nonMonoPiecewiseT` on $[0, 2/3)$. -/
@[simp, grind =]
theorem nonMonoPiecewiseT_of_lt {x : NNReal} (hx : x < 2 / 3) :
    nonMonoPiecewiseT x = 5 / 6 := by
  rw [nonMonoPiecewiseT_def, ite_eq_left_iff]
  exact fun h ↦ absurd hx h

/-- Evaluation of `nonMonoPiecewiseT` on $[2/3, \infty)$. -/
@[simp, grind =]
theorem nonMonoPiecewiseT_of_ge {x : NNReal} (hx : 2 / 3 ≤ x) :
    nonMonoPiecewiseT x = 2 / 3 := by
  rw [nonMonoPiecewiseT_def, ite_eq_right_iff]
  exact fun h ↦ absurd h (not_lt.mpr hx)

/-- Piecewise control function $\varphi : \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$ defined by
$\varphi(t) = \frac{3}{2} t^2$ for $t \le 1/3$ and $\varphi(t) = \frac{2}{9(1 + t)}$ for
$t > 1/3$. -/
noncomputable def nonMonoPiecewisePhi (t : NNReal) : NNReal :=
  if t ≤ 1 / 3 then (3 / 2 : NNReal) * t ^ 2 else 2 / (9 * (1 + t))

lemma nonMonoPiecewisePhi_def (t : NNReal) :
    nonMonoPiecewisePhi t = if t ≤ 1 / 3 then (3 / 2 : NNReal) * t ^ 2 else 2 / (9 * (1 + t)) :=
  rfl

/-- Evaluation of `nonMonoPiecewisePhi` on $[0, 1/3]$. -/
@[grind =]
theorem nonMonoPiecewisePhi_of_le {t : NNReal} (ht : t ≤ 1 / 3) :
    nonMonoPiecewisePhi t = (3 / 2 : NNReal) * t ^ 2 := by
  rw [nonMonoPiecewisePhi_def, ite_eq_left_iff]
  exact fun h ↦ absurd ht h

/-- Evaluation of `nonMonoPiecewisePhi` on $[1/3, \infty)$. -/
theorem nonMonoPiecewisePhi_of_ge {t : NNReal} (ht : 1 / 3 ≤ t) :
    nonMonoPiecewisePhi t = 2 / (9 * (1 + t)) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [nonMonoPiecewisePhi_of_le le_rfl]
    norm_num
  · rw [nonMonoPiecewisePhi_def, ite_eq_right_iff]
    exact fun h ↦ absurd h (not_le.mpr hlt)

/-- Evaluation of `nonMonoPiecewisePhi` on $(1/3, \infty)$. -/
@[grind =]
theorem nonMonoPiecewisePhi_of_gt {t : NNReal} (ht : 1 / 3 < t) :
    nonMonoPiecewisePhi t = 2 / (9 * (1 + t)) :=
  nonMonoPiecewisePhi_of_ge (le_of_lt ht)

/-- The pair `(nonMonoPiecewiseF, nonMonoPiecewiseT)` has $2/3$ as its unique coincidence point and
is therefore weakly compatible. -/
theorem weaklyCompatible_nonMonoPiecewise :
    Function.WeaklyCompatible nonMonoPiecewiseF nonMonoPiecewiseT := by
  rw [Function.weaklyCompatible_iff]
  intro x hx
  rcases lt_trichotomy x (2 / 3 : NNReal) with hlt | rfl | hgt
  · rw [nonMonoPiecewiseF_of_lt hlt, nonMonoPiecewiseT_of_lt hlt] at hx
    exfalso
    norm_num at hx
  · simp [nonMonoPiecewiseF_two_thirds]
  · rw [nonMonoPiecewiseF_of_gt hgt, nonMonoPiecewiseT_of_ge (le_of_lt hgt)] at hx
    exfalso
    norm_num at hx

/-- The range of `nonMonoPiecewiseF` is the three-point set $\{1/3, 2/3, 5/6\}$. -/
theorem range_nonMonoPiecewiseF_eq :
    Set.range nonMonoPiecewiseF = ({1 / 3, 2 / 3, 5 / 6} : Set NNReal) := by
  ext y
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl⟩
    rcases lt_trichotomy x (2 / 3 : NNReal) with hlt | rfl | hgt
    · exact Or.inl (nonMonoPiecewiseF_of_lt hlt)
    · exact Or.inr (Or.inl nonMonoPiecewiseF_two_thirds)
    · exact Or.inr (Or.inr (nonMonoPiecewiseF_of_gt hgt))
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, nonMonoPiecewiseF_of_lt (by norm_num)⟩
    · exact ⟨2 / 3, nonMonoPiecewiseF_two_thirds⟩
    · exact ⟨1, nonMonoPiecewiseF_of_gt (by norm_num)⟩

/-- Range inclusion $T(\mathbb{R}_{\ge 0}) \subseteq f(\mathbb{R}_{\ge 0})$ for the piecewise
example. -/
theorem range_nonMonoPiecewiseT_subset :
    Set.range nonMonoPiecewiseT ⊆ Set.range nonMonoPiecewiseF := by
  rw [range_nonMonoPiecewiseF_eq]
  rintro y ⟨x, rfl⟩
  by_cases hx : x < 2 / 3
  · rw [nonMonoPiecewiseT_of_lt hx]
    simp
  · rw [nonMonoPiecewiseT_of_ge (not_lt.mp hx)]
    simp

/-- The range of `nonMonoPiecewiseF` is finite and hence complete in $\mathbb{R}_{\ge 0}$. -/
theorem isComplete_range_nonMonoPiecewiseF :
    IsComplete (Set.range nonMonoPiecewiseF) := by
  rw [range_nonMonoPiecewiseF_eq]
  have hfin : ({1 / 3, 2 / 3, 5 / 6} : Set NNReal).Finite :=
    ((Set.finite_singleton (5 / 6 : NNReal)).insert (2 / 3)).insert (1 / 3)
  exact hfin.isClosed.isComplete

/-- `nonMonoPiecewisePhi` is a weak control function on $\mathbb{R}_{\ge 0}$. -/
theorem isWeakControl_nonMonoPiecewisePhi : IsWeakControl nonMonoPiecewisePhi := by
  rw [isWeakControl_iff]
  refine ⟨?_, ?_, ?_⟩
  · have hcont_left : Continuous (fun t : NNReal ↦ (3 / 2 : NNReal) * t ^ 2) :=
      continuous_const.mul (continuous_pow 2)
    have hcont_right : Continuous (fun t : NNReal ↦ (2 : NNReal) / (9 * (1 + t))) :=
      continuous_const.div (continuous_const.mul (continuous_const.add continuous_id)) fun t ↦ by
        positivity
    have hmatch :
        ∀ t ∈ frontier {t : NNReal | t ≤ 1 / 3},
          (3 / 2 : NNReal) * t ^ 2 = 2 / (9 * (1 + t)) := by
      intro t ht
      have hfront : frontier {t : NNReal | t ≤ (1 / 3 : NNReal)} ⊆ {(1 / 3 : NNReal)} := by
        simpa only [Set.Iic_def] using frontier_Iic_subset (a := (1 / 3 : NNReal))
      have ht_eq : t = 1 / 3 := Set.mem_singleton_iff.mp (hfront ht)
      rw [ht_eq]
      norm_num
    have hpiece : Continuous (fun t : NNReal ↦
        if t ∈ {t : NNReal | t ≤ (1 / 3 : NNReal)} then (3 / 2 : NNReal) * t ^ 2
        else 2 / (9 * (1 + t))) :=
      Continuous.if hmatch hcont_left hcont_right
    have heq : (fun t : NNReal ↦
        if t ∈ {t : NNReal | t ≤ (1 / 3 : NNReal)} then (3 / 2 : NNReal) * t ^ 2
        else 2 / (9 * (1 + t))) = nonMonoPiecewisePhi := by
      funext t
      simp only [Set.mem_ofPred_eq, nonMonoPiecewisePhi_def]
    rwa [heq] at hpiece
  · rw [nonMonoPiecewisePhi_of_le (by norm_num)]
    norm_num
  · intro t ht
    by_cases hle : t ≤ 1 / 3
    · rw [nonMonoPiecewisePhi_of_le hle]
      positivity
    · rw [nonMonoPiecewisePhi_of_gt (not_le.mp hle)]
      positivity

private lemma nonMonoPiecewise_one_third_two_thirds :
    dist (5 / 6 : NNReal) (2 / 3 : NNReal) ≤
      dist (1 / 3 : NNReal) (2 / 3 : NNReal) -
        (nonMonoPiecewisePhi (nndist (1 / 3 : NNReal) (2 / 3 : NNReal)) : ℝ) := by
  have hd_T : dist (5 / 6 : NNReal) (2 / 3 : NNReal) = 1 / 6 := by
    rw [NNReal.dist_eq]; norm_num
  have hd_F : dist (1 / 3 : NNReal) (2 / 3 : NNReal) = 1 / 3 := by
    rw [NNReal.dist_eq]; norm_num
  have hnn_F : nndist (1 / 3 : NNReal) (2 / 3 : NNReal) = 1 / 3 := NNReal.eq <| by
    rw [coe_nndist, hd_F]; norm_num
  rw [hd_T, hd_F, hnn_F, nonMonoPiecewisePhi_of_le le_rfl]
  norm_num

private lemma nonMonoPiecewise_one_third_five_sixths :
    dist (5 / 6 : NNReal) (2 / 3 : NNReal) ≤
      dist (1 / 3 : NNReal) (5 / 6 : NNReal) -
        (nonMonoPiecewisePhi (nndist (1 / 3 : NNReal) (5 / 6 : NNReal)) : ℝ) := by
  have hd_T : dist (5 / 6 : NNReal) (2 / 3 : NNReal) = 1 / 6 := by
    rw [NNReal.dist_eq]; norm_num
  have hd_F : dist (1 / 3 : NNReal) (5 / 6 : NNReal) = 1 / 2 := by
    rw [NNReal.dist_eq]; norm_num
  have hnn_F : nndist (1 / 3 : NNReal) (5 / 6 : NNReal) = 1 / 2 := NNReal.eq <| by
    rw [coe_nndist, hd_F]; norm_num
  have hgt : (1 / 3 : NNReal) < 1 / 2 := by norm_num
  rw [hd_T, hd_F, hnn_F, nonMonoPiecewisePhi_of_gt hgt]
  norm_num

private lemma nonMonoPiecewise_two_thirds_five_sixths :
    (0 : ℝ) ≤ dist (2 / 3 : NNReal) (5 / 6 : NNReal) -
      (nonMonoPiecewisePhi (nndist (2 / 3 : NNReal) (5 / 6 : NNReal)) : ℝ) := by
  have hd_F : dist (2 / 3 : NNReal) (5 / 6 : NNReal) = 1 / 6 := by
    rw [NNReal.dist_eq]; norm_num
  have hnn_F : nndist (2 / 3 : NNReal) (5 / 6 : NNReal) = 1 / 6 := NNReal.eq <| by
    rw [coe_nndist, hd_F]; norm_num
  have hle : (1 / 6 : NNReal) ≤ 1 / 3 := by
    rw [← NNReal.coe_le_coe]
    norm_num
  rw [hd_F, hnn_F, nonMonoPiecewisePhi_of_le hle]
  norm_num

/-- The piecewise map `nonMonoPiecewiseT` is weakly contractive relative to `nonMonoPiecewiseF`
with control `nonMonoPiecewisePhi`. -/
theorem isWeaklyContractiveWithRel_nonMonoPiecewise :
    IsWeaklyContractiveWithRel nonMonoPiecewisePhi nonMonoPiecewiseT nonMonoPiecewiseF := by
  rw [isWeaklyContractiveWithRel_iff]
  refine ⟨isWeakControl_nonMonoPiecewisePhi, fun x y ↦ ?_⟩
  rcases lt_trichotomy x (2 / 3 : NNReal) with hx_lt | rfl | hx_gt <;>
    rcases lt_trichotomy y (2 / 3 : NNReal) with hy_lt | rfl | hy_gt
  · rw [nonMonoPiecewiseT_of_lt hx_lt, nonMonoPiecewiseT_of_lt hy_lt,
      nonMonoPiecewiseF_of_lt hx_lt, nonMonoPiecewiseF_of_lt hy_lt]
    simp [nonMonoPiecewisePhi_of_le]
  · rw [nonMonoPiecewiseT_of_lt hx_lt, nonMonoPiecewiseT_of_ge le_rfl,
      nonMonoPiecewiseF_of_lt hx_lt, nonMonoPiecewiseF_two_thirds]
    exact nonMonoPiecewise_one_third_two_thirds
  · rw [nonMonoPiecewiseT_of_lt hx_lt, nonMonoPiecewiseT_of_ge (le_of_lt hy_gt),
      nonMonoPiecewiseF_of_lt hx_lt, nonMonoPiecewiseF_of_gt hy_gt]
    exact nonMonoPiecewise_one_third_five_sixths
  · rw [nonMonoPiecewiseT_of_ge le_rfl, nonMonoPiecewiseT_of_lt hy_lt,
      nonMonoPiecewiseF_two_thirds, nonMonoPiecewiseF_of_lt hy_lt,
      dist_comm (2 / 3 : NNReal) (5 / 6 : NNReal),
      dist_comm (2 / 3 : NNReal) (1 / 3 : NNReal),
      nndist_comm (2 / 3 : NNReal) (1 / 3 : NNReal)]
    exact nonMonoPiecewise_one_third_two_thirds
  · rw [nonMonoPiecewiseT_of_ge le_rfl, nonMonoPiecewiseF_two_thirds]
    simp [nonMonoPiecewisePhi_of_le]
  · rw [nonMonoPiecewiseT_of_ge le_rfl, nonMonoPiecewiseT_of_ge (le_of_lt hy_gt),
      nonMonoPiecewiseF_two_thirds, nonMonoPiecewiseF_of_gt hy_gt, dist_self]
    exact nonMonoPiecewise_two_thirds_five_sixths
  · rw [nonMonoPiecewiseT_of_ge (le_of_lt hx_gt), nonMonoPiecewiseT_of_lt hy_lt,
      nonMonoPiecewiseF_of_gt hx_gt, nonMonoPiecewiseF_of_lt hy_lt,
      dist_comm (2 / 3 : NNReal) (5 / 6 : NNReal),
      dist_comm (5 / 6 : NNReal) (1 / 3 : NNReal),
      nndist_comm (5 / 6 : NNReal) (1 / 3 : NNReal)]
    exact nonMonoPiecewise_one_third_five_sixths
  · rw [nonMonoPiecewiseT_of_ge (le_of_lt hx_gt), nonMonoPiecewiseT_of_ge le_rfl,
      nonMonoPiecewiseF_of_gt hx_gt, nonMonoPiecewiseF_two_thirds, dist_self,
      dist_comm (5 / 6 : NNReal) (2 / 3 : NNReal),
      nndist_comm (5 / 6 : NNReal) (2 / 3 : NNReal)]
    exact nonMonoPiecewise_two_thirds_five_sixths
  · rw [nonMonoPiecewiseT_of_ge (le_of_lt hx_gt), nonMonoPiecewiseT_of_ge (le_of_lt hy_gt),
      nonMonoPiecewiseF_of_gt hx_gt, nonMonoPiecewiseF_of_gt hy_gt]
    simp [nonMonoPiecewisePhi_of_le]

/-- `nonMonoPiecewiseT` is weakly contractive relative to `nonMonoPiecewiseF`. -/
theorem isWeaklyContractiveRel_nonMonoPiecewise :
    IsWeaklyContractiveRel nonMonoPiecewiseT nonMonoPiecewiseF :=
  isWeaklyContractiveWithRel_nonMonoPiecewise.isWeaklyContractiveRel

/-- $2/3$ is a common fixed point of `(nonMonoPiecewiseF, nonMonoPiecewiseT)`. -/
theorem isCommonFixedPt_nonMonoPiecewise_two_thirds :
    Function.IsCommonFixedPt nonMonoPiecewiseF nonMonoPiecewiseT (2 / 3 : NNReal) :=
  Function.isCommonFixedPt_iff.mpr
    ⟨nonMonoPiecewiseF_two_thirds, nonMonoPiecewiseT_of_ge le_rfl⟩

/-- $2/3$ is the unique common fixed point of `(nonMonoPiecewiseF, nonMonoPiecewiseT)`, matching
the uniqueness guaranteed by `existsUnique_commonFixedPt_of_range_subset_isComplete`. -/
theorem eq_two_thirds_of_isCommonFixedPt_nonMonoPiecewise {z : NNReal}
    (hz : Function.IsCommonFixedPt nonMonoPiecewiseF nonMonoPiecewiseT z) :
    z = 2 / 3 := by
  obtain ⟨w, _, huniq⟩ := existsUnique_commonFixedPt_of_range_subset_isComplete
    weaklyCompatible_nonMonoPiecewise
    isWeaklyContractiveRel_nonMonoPiecewise
    range_nonMonoPiecewiseT_subset
    isComplete_range_nonMonoPiecewiseF
  exact (huniq z hz).trans (huniq (2 / 3) isCommonFixedPt_nonMonoPiecewise_two_thirds).symm

/-- `nonMonoPiecewisePhi` is not monotone on $\mathbb{R}_{\ge 0}$, since
$\varphi(1/3) = 1/6 > 1/9 = \varphi(1)$. -/
theorem not_monotone_nonMonoPiecewisePhi : ¬ Monotone nonMonoPiecewisePhi := by
  intro hmono
  have hle1 : (1 / 3 : NNReal) ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    norm_num
  have hlt1 : (1 / 3 : NNReal) < 1 := by
    rw [← NNReal.coe_lt_coe]
    norm_num
  have hle : nonMonoPiecewisePhi (1 / 3) ≤ nonMonoPiecewisePhi 1 := hmono hle1
  rw [nonMonoPiecewisePhi_of_le le_rfl, nonMonoPiecewisePhi_of_gt hlt1] at hle
  have hreal : ((3 / 2 * (1 / 3 : NNReal) ^ 2 : NNReal) : ℝ) ≤
      ((2 / (9 * (1 + (1 : NNReal))) : NNReal) : ℝ) := hle
  norm_num at hreal

/-- `nonMonoPiecewisePhi` converges to $0$ as $t \to \infty$. -/
theorem tendsto_nonMonoPiecewisePhi_zero :
    Tendsto nonMonoPiecewisePhi atTop (nhds 0) := by
  have htail : ∀ᶠ t : NNReal in atTop, nonMonoPiecewisePhi t = 2 / (9 * (1 + t)) :=
    (eventually_gt_atTop (1 / 3 : NNReal)).mono fun t ht ↦ nonMonoPiecewisePhi_of_gt ht
  refine Tendsto.congr' (htail.mono fun _ h ↦ h.symm) ?_
  rw [← NNReal.tendsto_coe]
  have hreal : Tendsto (fun t : NNReal ↦ (2 : ℝ) / (9 * (1 + (t : ℝ)))) atTop (nhds 0) := by
    have hcoe : Tendsto (fun t : NNReal ↦ (t : ℝ)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨⟨max b 0, le_max_right _ _⟩, fun a ha ↦
        le_trans (le_max_left b 0) ha⟩
    have hadd : Tendsto (fun t : NNReal ↦ (1 : ℝ) + (t : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left atTop (1 : ℝ) hcoe
    have hden : Tendsto (fun t : NNReal ↦ (9 : ℝ) * (1 + (t : ℝ))) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 9) hadd
    exact tendsto_const_nhds.div_atTop hden
  simpa only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one,
    NNReal.coe_ofNat, NNReal.coe_zero] using hreal

/-- `nonMonoPiecewisePhi` does not diverge to $\infty$ as $t \to \infty$. -/
theorem not_tendsto_atTop_nonMonoPiecewisePhi :
    ¬ Tendsto nonMonoPiecewisePhi atTop atTop := by
  intro htop
  have hev_lt : ∀ᶠ t : NNReal in atTop, nonMonoPiecewisePhi t < 1 :=
    tendsto_nonMonoPiecewisePhi_zero.eventually (gt_mem_nhds zero_lt_one)
  have hev_ge : ∀ᶠ t : NNReal in atTop, (1 : NNReal) ≤ nonMonoPiecewisePhi t :=
    htop.eventually (eventually_ge_atTop (1 : NNReal))
  obtain ⟨t, hlt, hge⟩ := (hev_lt.and hev_ge).exists
  exact not_lt_of_ge hge hlt

end NonMonoPiecewiseExample

/-! ### 4. Sharpness of Completeness of $f(X)$ -/

section CompletenessSharpness

open Filter Set

/-- Self-map $x \mapsto x / (1 + x)$ on the half-open unit interval $(0, 1] \subseteq \mathbb{R}$,
providing a completeness sharpness witness for
`existsUnique_commonFixedPt_of_range_subset_isComplete`. -/
noncomputable def halfOpenIncompleteT (x : Set.Ioc (0 : ℝ) 1) : Set.Ioc (0 : ℝ) 1 :=
  ⟨(x : ℝ) / (1 + (x : ℝ)), by
    have hx0 : (0 : ℝ) < (x : ℝ) := x.2.1
    have h1x : (0 : ℝ) < 1 + (x : ℝ) := by linarith
    refine ⟨div_pos hx0 h1x, ?_⟩
    rw [div_le_one h1x]
    linarith⟩

lemma halfOpenIncompleteT_def (x : Set.Ioc (0 : ℝ) 1) :
    ((halfOpenIncompleteT x : Set.Ioc (0 : ℝ) 1) : ℝ) = (x : ℝ) / (1 + (x : ℝ)) := rfl

@[simp, grind =]
theorem coe_halfOpenIncompleteT (x : Set.Ioc (0 : ℝ) 1) :
    ((halfOpenIncompleteT x : Set.Ioc (0 : ℝ) 1) : ℝ) = (x : ℝ) / (1 + (x : ℝ)) := rfl

/-- Completeness sharpness for `existsUnique_commonFixedPt_of_range_subset_isComplete`: on
the incomplete space $X = (0, 1]$, the pair $f = \mathrm{id}$ and
$T(x) = x / (1 + x)$ is weakly compatible, satisfies $T(X) \subseteq f(X)$ and relative weak
contractivity with control $\varphi(t) = t^2 / (1 + t)$, yet $f(X)$ is not complete and $(f, T)$
has no common fixed point. -/
theorem sharpness_isComplete_range :
    let f : Set.Ioc (0 : ℝ) 1 → Set.Ioc (0 : ℝ) 1 := id
    let φ : NNReal → NNReal := fun t ↦ t ^ 2 / (1 + t)
    Function.WeaklyCompatible f halfOpenIncompleteT ∧
      IsWeaklyContractiveWithRel φ halfOpenIncompleteT f ∧
      Set.range halfOpenIncompleteT ⊆ Set.range f ∧
      ¬ IsComplete (Set.range f) ∧
      ¬ ∃ z : Set.Ioc (0 : ℝ) 1, Function.IsCommonFixedPt f halfOpenIncompleteT z := by
  intro f φ
  have hcontr : IsWeaklyContractiveWithRel φ halfOpenIncompleteT f := by
    rw [isWeaklyContractiveWithRel_iff]
    refine ⟨isWeakControl_sq_div_one_add, fun x y ↦ ?_⟩
    have hx_nn : (0 : ℝ) ≤ (x : ℝ) := le_of_lt x.2.1
    have hy_nn : (0 : ℝ) ≤ (y : ℝ) := le_of_lt y.2.1
    let xNN : NNReal := ⟨(x : ℝ), hx_nn⟩
    let yNN : NNReal := ⟨(y : ℝ), hy_nn⟩
    have hdist_xy : dist (f x) (f y) = dist xNN yNN := by
      change dist x y = dist xNN yNN
      rw [Subtype.dist_eq, Real.dist_eq, NNReal.dist_eq]
      rfl
    have hnndist_xy : nndist (f x) (f y) = nndist xNN yNN := NNReal.eq (by
      rw [coe_nndist, coe_nndist, hdist_xy])
    have hdist_T : dist (halfOpenIncompleteT x) (halfOpenIncompleteT y) =
        dist (nnrealFracMap xNN) (nnrealFracMap yNN) := by
      rw [Subtype.dist_eq, Real.dist_eq, NNReal.dist_eq]
      simp only [coe_halfOpenIncompleteT, nnrealFracMap_apply,
        NNReal.coe_div, NNReal.coe_add, NNReal.coe_one]
      rfl
    rw [hdist_T, hdist_xy, hnndist_xy]
    exact (isWeaklyContractiveWith_iff.mp isWeaklyContractiveWith_nnrealFracMap).2 xNN yNN
  have hrange : Set.range halfOpenIncompleteT ⊆ Set.range f := by
    rw [Set.range_id]
    exact Set.subset_univ _
  have hnot_comp : ¬ IsComplete (Set.range f) := by
    intro hcomp
    let seq : ℕ → Set.Ioc (0 : ℝ) 1 := fun n ↦
      ⟨1 / ((n : ℝ) + 1), by
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        refine ⟨div_pos one_pos hpos, ?_⟩
        rw [div_le_one hpos]
        linarith⟩
    have hseq_real : Tendsto (fun n ↦ (seq n : ℝ)) atTop (nhds 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat
    have hcauchy : CauchySeq seq := by
      rw [Metric.cauchySeq_iff]
      have hreal_c : CauchySeq (fun n ↦ (seq n : ℝ)) := hseq_real.cauchySeq
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hreal_c ε hε
      exact ⟨N, fun m hm n hn ↦ by simpa only [Subtype.dist_eq] using hN m hm n hn⟩
    have hmem : ∀ n : ℕ, seq n ∈ Set.range f := fun n ↦ ⟨seq n, rfl⟩
    obtain ⟨z, _, hz_tend⟩ := cauchySeq_tendsto_of_isComplete hcomp hmem hcauchy
    have hz_real : Tendsto (fun n ↦ (seq n : ℝ)) atTop (nhds (z : ℝ)) :=
      (continuous_subtype_val.tendsto z).comp hz_tend
    have hz0 : (z : ℝ) = 0 := tendsto_nhds_unique hz_real hseq_real
    exact ne_of_gt z.2.1 hz0
  have hno_fp : ¬ ∃ z : Set.Ioc (0 : ℝ) 1, Function.IsCommonFixedPt f halfOpenIncompleteT z := by
    rintro ⟨z, hz⟩
    have hT : halfOpenIncompleteT z = z := (Function.isCommonFixedPt_iff.mp hz).2
    have hval : (z : ℝ) / (1 + (z : ℝ)) = (z : ℝ) := by
      simpa only [coe_halfOpenIncompleteT] using congrArg Subtype.val hT
    have hz_pos : (0 : ℝ) < (z : ℝ) := z.2.1
    have h1z_pos : (0 : ℝ) < 1 + (z : ℝ) := by linarith
    have hmul : (z : ℝ) = (z : ℝ) * (1 + (z : ℝ)) := (div_eq_iff h1z_pos.ne').mp hval
    nlinarith
  exact ⟨Function.weaklyCompatible_id_left halfOpenIncompleteT, hcontr, hrange, hnot_comp, hno_fp⟩

end CompletenessSharpness

end Papers.arxiv_2508_00839
