module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ancona, Mohamed Bentaibi, Francesco
   Rossi, "Exponential convergence of multiagent systems with lack of connection",
   arXiv:2510.11334, https://arxiv.org/abs/2510.11334. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11334.Barrier
public import Papers.arxiv_2510_11334.Defs
public import Papers.arxiv_2510_11334.WellPosedness

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Positivity

/-!
# Worst-Case Directed Path Chain Example

This module formalizes Example 1 (`\label{ex-1}`, lines 815–1034) of Section 5 of Ancona,
Bentaibi, and Rossi (`arXiv:2510.11334v1`) under standard Lean axioms.

## Main declarations

* `example1ChainDigraph`, `example1Weights`, `example1Traj`: worst-case directed path digraph
  $0 \leftarrow 1 \leftarrow \dots \leftarrow (N - 1)$, $T$-periodic active-window connection
  weights, and exact closed-form Carathéodory solution on $[0, +\infty)$.
* `example1_connGraph_eq`, `example1_unique_globallyReachable`, `example1_nodeDist`,
  `example1_graphLength`: exact $(T, \mu)$-connectivity graph, unique globally reachable node `0`,
  directed distances, and graph length $d^* = N - 1$.
* `example1Traj_isScalarUnitLinearSol`, `example1Traj_agent_zero`, `example1Traj_agent_one`,
  `example1Traj_agent_two`, `example1Traj_succ_period`, `example1Traj_eq_one_before_delay`,
  `example1Traj_diam_before_delay`, `example1Traj_one_sub_at_delay`: closed-form formulas,
  recurrence `\eqref{e-xjkT}`, zero diameter reduction over the first $d^* - 1$ periods, and
  positivity of $1 - x_{N-1}((N-1)T) = (1 - e^{-\mu T / N})^{N-1}$.
* `example1_paper_window_discrepancy`, `example1_paper_unnormalized_rate_discrepancy`: formal
  witnesses for two typographical discrepancies in Example 1.

## Source correspondence

* `PE1st2ndArxiv.tex` (`arXiv:2510.11334v1`, Section 5):
  * Example `\label{ex-1}` and Figure 1 (lines 815–1034): `example1ChainDigraph`,
    `example1Weights`, `example1_connGraph_eq`, `example1Traj`,
    `example1Traj_isScalarUnitLinearSol`, `example1Traj_agent_zero`, `example1Traj_agent_one`,
    `example1Traj_agent_two`, `example1Traj_succ_period`, `example1Traj_eq_one_before_delay`,
    `example1Traj_diam_before_delay`, `example1Traj_one_sub_at_delay`.

## Formalization notes

* Statement discrepancies in `arXiv:2510.11334v1` (Example `\label{ex-1}`):
  1. In `\eqref{e-Mex}` (line 965), the active interval is printed as
     $[T - i\mu - 1, T - (i-1)\mu]$ instead of $[T - i\mu T, T - (i-1)\mu T]$ (or
     $[T - (i-1)\mu T - \mu T, T - (i-1)\mu T]$, depicted in Figure 1). As written, for $T = 1$,
     $\mu = 1/3$, $i = 2$, the interval $[-2/3, 2/3] \cap [0, 1] = [0, 2/3]$ has average weight
     $2/3 \neq \mu$, formalized in `example1_paper_window_discrepancy`.
  2. In lines 978–1001 and Table `\label{t-dim1}`, the closed-form exponentials omit the $1/N$
     factor from `\eqref{e-ODEmain}` and the period scaling $T$, writing $e^{-\mu}$ instead of
     $e^{-\mu T / N}$; formalized for $N = 3, T = 1, \mu = 1/2$ in
     `example1_paper_unnormalized_rate_discrepancy`.
-/

@[expose] public section

open Filter Function MeasureTheory Relation Set
open scoped NNReal Topology

namespace Papers.arxiv_2510_11334

/-! ### Private algebraic, periodic-integral, and ODE helpers -/

section Helpers

private lemma ex_fract_div_periodic (T s : ℝ) :
    T * Int.fract ((s + T) / T) = T * Int.fract (s / T) := by
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  · have hdiv : (s + T) / T = s / T + 1 := by field_simp [hT]
    rw [hdiv, Int.fract_add_one]

private lemma ex_fract_div_eq_sub {T : ℝ} (hT : 0 < T) (k : ℕ) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτT : τ < T) :
    T * Int.fract (((k : ℝ) * T + τ) / T) = τ := by
  have hdiv : ((k : ℝ) * T + τ) / T = τ / T + (k : ℕ) := by field_simp [hT.ne']; ring
  rw [hdiv, Int.fract_add_natCast,
    Int.fract_eq_self.mpr ⟨div_nonneg hτ0 hT.le, (div_lt_one hT).mpr hτT⟩]
  field_simp [hT.ne']

private lemma ex_intervalIntegral_periodic_indicator_Icc {T a b t : ℝ}
    (hT : 0 < T) (ha0 : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) :
    ∫ s in t..(t + T),
      (Icc a b).indicator (fun _ ↦ (1 : ℝ)) (T * Int.fract (s / T)) = b - a := by
  let g : ℝ → ℝ := fun s ↦ (Icc a b).indicator (fun _ ↦ (1 : ℝ)) (T * Int.fract (s / T))
  have hg_per : Function.Periodic g T := fun s ↦ by simp only [g, ex_fract_div_periodic]
  have hg_meas : Measurable g :=
    (measurable_const.indicator measurableSet_Icc).comp
      (measurable_const.mul (measurable_fract.comp (measurable_id.div_const T)))
  have hg_int : IntervalIntegrable g volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
      (IntegrableOn.of_bound measure_Icc_lt_top hg_meas.aestronglyMeasurable 1
        (Eventually.of_forall fun s ↦ by
          dsimp only [g]; by_cases h : T * Int.fract (s / T) ∈ Icc a b <;> simp [h]))
  rw [hg_per.intervalIntegral_add_eq t 0, zero_add]
  have hae : EqOn g ((Icc a b).indicator (fun _ ↦ (1 : ℝ))) (Ioo 0 T) := fun s hs ↦ by
    dsimp only [g]
    have h0 := ex_fract_div_eq_sub hT 0 hs.1.le hs.2
    rw [Nat.cast_zero, zero_mul, zero_add] at h0; rw [h0]
  have hcongr : ∫ s in (0 : ℝ)..T, g s =
      ∫ s in (0 : ℝ)..T, (Icc a b).indicator (fun _ ↦ (1 : ℝ)) s := by
    rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo hae
  rw [hcongr, intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc,
    setIntegral_indicator measurableSet_Icc,
    inter_eq_self_of_subset_right (Icc_subset_Icc ha0 hbT),
    setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le hab]

private lemma ex_hasDerivAt_exp_affine (r α c x₀ τ : ℝ) :
    HasDerivAt (fun s ↦ α + Real.exp (-r * (s - c)) * (x₀ - α))
      (-r * Real.exp (-r * (τ - c)) * (x₀ - α)) τ := by
  have hd : HasDerivAt (fun s ↦ -r * (s - c)) (-r) τ := by
    simpa using (((hasDerivAt_id τ).sub_const c).const_mul (-r))
  exact (((hd.exp).mul_const (x₀ - α)).const_add α).congr_deriv (by ring)
end Helpers

/-! ### Example 1: worst-case directed path chain -/

section Example1

/-- Directed path chain digraph $0 \leftarrow 1 \leftarrow \dots \leftarrow (N - 1)$ on `Fin N`:
`i` connects to `j` if and only if `j.val + 1 = i.val`. -/
def example1ChainDigraph (N : ℕ) : Digraph (Fin N) where
  Adj i j := j.val + 1 = i.val

/-- Definitional unfolding of `example1ChainDigraph`. -/
theorem example1ChainDigraph_def (N : ℕ) :
    example1ChainDigraph N = { Adj := fun i j ↦ j.val + 1 = i.val } := rfl

/-- Adjacency characterization for `example1ChainDigraph`. -/
@[simp, grind =]
theorem example1ChainDigraph_adj (N : ℕ) (i j : Fin N) :
    (example1ChainDigraph N).Adj i j ↔ j.val + 1 = i.val := Iff.rfl

/-- $T$-periodic connection weights $M_{ij}(t)$ on the directed path chain: along each edge
`j + 1 = i` (with `i ≥ 1`), $M_{ij}(t) = 1$ on `[kT + T - iμT, kT + T - (i-1)μT]` and `0`
elsewhere; all other pairs have weight `0`. -/
noncomputable def example1Weights (N : ℕ) (T μ : ℝ) (i j : Fin N) (t : ℝ) : ℝ :=
  if j.val + 1 = i.val then
    (Icc (T - (i.val : ℝ) * μ * T) (T - ((i.val - 1 : ℕ) : ℝ) * μ * T)).indicator
      (fun _ ↦ (1 : ℝ)) (T * Int.fract (t / T))
  else 0

/-- Definitional unfolding of `example1Weights`. -/
theorem example1Weights_def (N : ℕ) (T μ : ℝ) (i j : Fin N) (t : ℝ) :
    example1Weights N T μ i j t =
      if j.val + 1 = i.val then
        (Icc (T - (i.val : ℝ) * μ * T) (T - ((i.val - 1 : ℕ) : ℝ) * μ * T)).indicator
          (fun _ ↦ (1 : ℝ)) (T * Int.fract (t / T))
      else 0 := rfl

/-- On each period `[kT, (k+1)T)`, `example1Weights` depends only on the offset `τ = t - kT`. -/
theorem example1Weights_period_add {N : ℕ} {T μ : ℝ} (hT : 0 < T) (k : ℕ) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτT : τ < T) (i j : Fin N) :
    example1Weights N T μ i j ((k : ℝ) * T + τ) =
      if j.val + 1 = i.val then
        (Icc (T - (i.val : ℝ) * μ * T) (T - ((i.val - 1 : ℕ) : ℝ) * μ * T)).indicator
          (fun _ ↦ (1 : ℝ)) τ
      else 0 := by
  rw [example1Weights_def]
  split_ifs with hij
  · rw [ex_fract_div_eq_sub hT k hτ0 hτT]
  · rfl

/-- Boundedness and measurability (`IsBoundedWeights`) for `example1Weights`. -/
theorem isBoundedWeights_example1Weights {N : ℕ} {T μ : ℝ} :
    IsBoundedWeights (example1Weights N T μ) := by
  intro i j
  constructor
  · by_cases hij : j.val + 1 = i.val
    · have hfun : example1Weights N T μ i j = fun s ↦
          (Icc (T - (i.val : ℝ) * μ * T) (T - ((i.val - 1 : ℕ) : ℝ) * μ * T)).indicator
            (fun _ ↦ (1 : ℝ)) (T * Int.fract (s / T)) := by
        ext s; simp [example1Weights_def, hij]
      rw [hfun]
      have hm : Measurable (fun s ↦ (Icc (T - (i.val : ℝ) * μ * T)
          (T - ((i.val - 1 : ℕ) : ℝ) * μ * T)).indicator
          (fun _ ↦ (1 : ℝ)) (T * Int.fract (s / T))) :=
        (measurable_const.indicator measurableSet_Icc).comp
          (measurable_const.mul (measurable_fract.comp (measurable_id.div_const T)))
      exact hm.aestronglyMeasurable.restrict
    · have hfun : example1Weights N T μ i j = fun _ ↦ (0 : ℝ) := by
        ext s; simp [example1Weights_def, hij]
      rw [hfun]; exact aestronglyMeasurable_const
  · intro t _
    rw [example1Weights_def]
    split_ifs
    · by_cases hx : T * Int.fract (t / T) ∈
          Icc (T - (i.val : ℝ) * μ * T) (T - ((i.val - 1 : ℕ) : ℝ) * μ * T) <;> simp [hx]
    · exact ⟨le_rfl, zero_le_one⟩

/-- $T$-periodicity of `example1Weights` on $\mathbb{R}$. -/
theorem example1Weights_periodic {N : ℕ} {T μ : ℝ} (i j : Fin N) :
    Function.Periodic (example1Weights N T μ i j) T := fun t ↦ by
  simp only [example1Weights_def, ex_fract_div_periodic]

/-- Exact $(T, \mu)$-connectivity graph of `example1Weights`: for $0 < T$, $0 < \mu$, and
$(N - 1)\mu \le 1$, `connGraph (example1Weights N T μ) T μ t = example1ChainDigraph N` for every
$t \in \mathbb{R}$. -/
theorem example1_connGraph_eq {N : ℕ} {T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ)
    (hNμ : ((N - 1 : ℕ) : ℝ) * μ ≤ 1) (t : ℝ) :
    connGraph (example1Weights N T μ) T μ t = example1ChainDigraph N := by
  ext i j
  rw [connGraph_adj, example1ChainDigraph_adj]
  by_cases hij : j.val + 1 = i.val
  · simp only [hij, iff_true]
    have hi1 : 1 ≤ i.val := by omega
    have hi_le : (i.val : ℝ) * μ ≤ 1 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : i.val ≤ N - 1)) hμ.le).trans hNμ
    have ha0 : 0 ≤ T - (i.val : ℝ) * μ * T := by nlinarith
    have hcast : ((i.val - 1 : ℕ) : ℝ) + 1 = (i.val : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hi1
    have hab : T - (i.val : ℝ) * μ * T ≤ T - ((i.val - 1 : ℕ) : ℝ) * μ * T := by
      rw [← hcast]; nlinarith [mul_pos hμ hT]
    have hbT : T - ((i.val - 1 : ℕ) : ℝ) * μ * T ≤ T := by
      linarith [show 0 ≤ ((i.val - 1 : ℕ) : ℝ) * μ * T by positivity]
    have hfun : example1Weights N T μ i j = fun s ↦
        (Icc (T - (i.val : ℝ) * μ * T) (T - ((i.val - 1 : ℕ) : ℝ) * μ * T)).indicator
          (fun _ ↦ (1 : ℝ)) (T * Int.fract (s / T)) := by
      ext s; simp [example1Weights_def, hij]
    rw [hfun, ex_intervalIntegral_periodic_indicator_Icc hT ha0 hab hbT]
    have hlen : (T - ((i.val - 1 : ℕ) : ℝ) * μ * T) - (T - (i.val : ℝ) * μ * T) = μ * T := by
      rw [← hcast]; ring
    rw [hlen, show (1 / T) * (μ * T) = μ by field_simp [hT.ne']]
  · simp only [hij, iff_false]
    have hfun : example1Weights N T μ i j = fun _ ↦ (0 : ℝ) := by
      ext s; simp [example1Weights_def, hij]
    rw [hfun, intervalIntegral.integral_zero, mul_zero]
    exact not_le_of_gt hμ

private lemma ex1_reflTransGen_imp_le {N : ℕ} {a b : Fin N}
    (h : ReflTransGen (example1ChainDigraph N).Adj a b) : b.val ≤ a.val := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => rw [example1ChainDigraph_adj] at hstep; omega

private lemma ex1_reflTransGen_to_zero {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    ReflTransGen (example1ChainDigraph N).Adj i ⟨0, hN⟩ := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => exact ReflTransGen.refl
  | succ k ih =>
    have hadj : (example1ChainDigraph N).Adj ⟨k + 1, hk⟩ ⟨k, by omega⟩ := by
      simp [example1ChainDigraph_adj]
    exact ReflTransGen.head hadj (ih (by omega))

/-- Node `⟨0, _⟩` is the unique globally reachable vertex of `example1ChainDigraph N` (for
`1 ≤ N`). -/
theorem example1_unique_globallyReachable {N : ℕ} (hN : 1 ≤ N) (I : Fin N) :
    IsGloballyReachable (example1ChainDigraph N) I ↔ I = ⟨0, hN⟩ := by
  constructor
  · intro hI; exact Fin.ext (Nat.le_zero.mp (ex1_reflTransGen_imp_le (hI ⟨0, hN⟩)))
  · rintro rfl i; exact ex1_reflTransGen_to_zero hN i

private lemma ex1_walk_val_le {N : ℕ} {u : Fin N} :
    ∀ {v : Fin N} (p : TauCeti.ArrowWalk (example1ChainDigraph N).AdjHom u v),
      u.val ≤ v.val + p.length
  | _, @Quiver.Path.nil _ .(_) _ => le_rfl
  | c, @Quiver.Path.cons _ .(_) _ b _ q hadj => by
    have ih := ex1_walk_val_le q
    have hadj' : (example1ChainDigraph N).Adj b c := hadj.down
    rw [example1ChainDigraph_adj] at hadj'
    change u.val ≤ c.val + (TauCeti.ArrowWalk.length q + 1)
    omega

private lemma ex1_walk_comp_length {N : ℕ} {a b : Fin N}
    (s : TauCeti.ArrowWalk (example1ChainDigraph N).AdjHom a b) :
    ∀ {c : Fin N} (q : TauCeti.ArrowWalk (example1ChainDigraph N).AdjHom b c),
      (s.comp q).length = s.length + q.length
  | _, @Quiver.Path.nil _ .(_) _ => rfl
  | _, @Quiver.Path.cons _ .(_) _ _ _ q' _ => by
    have ih := ex1_walk_comp_length s q'
    change (s.comp q').length + 1 = s.length + (TauCeti.ArrowWalk.length q' + 1)
    omega

private lemma ex1_walk_to_zero {N : ℕ} (hN : 1 ≤ N) :
    ∀ (k : ℕ) (hk : k < N),
      ∃ p : TauCeti.ArrowWalk (example1ChainDigraph N).AdjHom ⟨k, hk⟩ ⟨0, hN⟩, p.length = k
  | 0, _ => ⟨TauCeti.ArrowWalk.nil (Q := (example1ChainDigraph N).AdjHom) ⟨0, hN⟩, rfl⟩
  | k + 1, hk => by
    obtain ⟨p, hp⟩ := ex1_walk_to_zero hN k (by omega)
    have hadj : (example1ChainDigraph N).Adj ⟨k + 1, hk⟩ ⟨k, by omega⟩ := by
      simp [example1ChainDigraph_adj]
    let e : (example1ChainDigraph N).AdjHom ⟨k + 1, hk⟩ ⟨k, by omega⟩ := ⟨hadj⟩
    let step : TauCeti.ArrowWalk (example1ChainDigraph N).AdjHom ⟨k + 1, hk⟩ ⟨k, by omega⟩ :=
      (TauCeti.ArrowWalk.nil (Q := (example1ChainDigraph N).AdjHom) ⟨k + 1, hk⟩).cons e
    refine ⟨step.comp p, ?_⟩
    have hcomp' := ex1_walk_comp_length step p
    have hstep : step.length = 1 := rfl
    omega

/-- Directed distance from `i` to `⟨0, _⟩` in `example1ChainDigraph N` equals `i.val`. -/
theorem example1_nodeDist {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    nodeDist (example1ChainDigraph N) i ⟨0, hN⟩ = i.val := by
  have hreach := (example1_unique_globallyReachable hN ⟨0, hN⟩).mpr rfl
  refine le_antisymm ?_ ?_
  · rw [nodeDist_def, ← Nat.cast_le (α := ℕ∞),
      natCast_dist_eq_edist_of_isGloballyReachable hreach i]
    obtain ⟨p, hp⟩ := ex1_walk_to_zero hN i.val i.isLt
    exact (Digraph.edist_le_length p).trans (by rw [hp])
  · rw [nodeDist_def]
    obtain ⟨p, -, hp⟩ := Digraph.exists_isPath_length_eq_of_edist_eq_coe
      (natCast_dist_eq_edist_of_isGloballyReachable hreach i).symm
    simpa [hp] using ex1_walk_val_le p

/-- Graph length of `example1ChainDigraph N` to node `⟨0, _⟩` is `N - 1` (for `1 ≤ N`). -/
theorem example1_graphLength {N : ℕ} (hN : 1 ≤ N) :
    graphLength (example1ChainDigraph N) ⟨0, hN⟩ = N - 1 := by
  refine le_antisymm ?_ ?_
  · rw [graphLength_le_iff]; intro i; rw [example1_nodeDist hN i]; omega
  · have hmem := nodeDist_le_graphLength (example1ChainDigraph N) ⟨0, hN⟩ ⟨N - 1, by omega⟩
    rwa [example1_nodeDist hN] at hmem

/-- Recursive period-endpoint sequence `x_j(kT)` (`j : ℕ`, `k : ℕ`) along the directed path
chain, where `μ * T / N` is the exact contraction exponent per active window. -/
noncomputable def example1Grid (N : ℕ) (T μ : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | _ + 1, 0 => 1
  | j + 1, k + 1 =>
      example1Grid N T μ j k +
        Real.exp (-(μ * T / (N : ℝ))) * (example1Grid N T μ (j + 1) k - example1Grid N T μ j k)

/-- Value at agent `0` for `example1Grid`. -/
@[simp]
theorem example1Grid_zero_agent (N : ℕ) (T μ : ℝ) (k : ℕ) :
    example1Grid N T μ 0 k = 0 := by cases k <;> rfl

/-- Initial value at `k = 0` for positive-index agents in `example1Grid`. -/
@[simp]
theorem example1Grid_succ_zero (N : ℕ) (T μ : ℝ) (j : ℕ) :
    example1Grid N T μ (j + 1) 0 = 1 := rfl

/-- Recursive step in `example1Grid`. -/
theorem example1Grid_succ_succ (N : ℕ) (T μ : ℝ) (j k : ℕ) :
    example1Grid N T μ (j + 1) (k + 1) =
      example1Grid N T μ j k +
        Real.exp (-(μ * T / (N : ℝ))) * (example1Grid N T μ (j + 1) k - example1Grid N T μ j k) :=
  rfl

/-- Closed-form trajectory $x_j(t)$ on $\mathbb{R}$ for the directed path chain, defined piecewise
on each period $[kT, (k+1)T)$ using `k = ⌊max t 0 / T⌋₊` and `τ = t - kT`. -/
noncomputable def example1Traj (N : ℕ) (T μ : ℝ) (t : ℝ) (j : Fin N) : ℝ :=
  if j.val = 0 then 0
  else
    let k : ℕ := ⌊max t 0 / T⌋₊
    let τ : ℝ := t - (k : ℝ) * T
    let a : ℝ := T - (j.val : ℝ) * μ * T
    let b : ℝ := T - ((j.val - 1 : ℕ) : ℝ) * μ * T
    if τ ≤ a then example1Grid N T μ j.val k
    else if τ ≤ b then
      example1Grid N T μ (j.val - 1) k +
        Real.exp (-((τ - a) / (N : ℝ))) *
          (example1Grid N T μ j.val k - example1Grid N T μ (j.val - 1) k)
    else example1Grid N T μ j.val (k + 1)

/-- Definitional unfolding of `example1Traj`. -/
theorem example1Traj_def (N : ℕ) (T μ : ℝ) (t : ℝ) (j : Fin N) :
    example1Traj N T μ t j =
      if j.val = 0 then 0
      else
        let k : ℕ := ⌊max t 0 / T⌋₊
        let τ : ℝ := t - (k : ℝ) * T
        let a : ℝ := T - (j.val : ℝ) * μ * T
        let b : ℝ := T - ((j.val - 1 : ℕ) : ℝ) * μ * T
        if τ ≤ a then example1Grid N T μ j.val k
        else if τ ≤ b then
          example1Grid N T μ (j.val - 1) k +
            Real.exp (-((τ - a) / (N : ℝ))) *
              (example1Grid N T μ j.val k - example1Grid N T μ (j.val - 1) k)
        else example1Grid N T μ j.val (k + 1) := rfl

private lemma ex1_floor_div_eq {T : ℝ} (hT : 0 < T) (k : ℕ) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτT : τ < T) :
    ⌊max ((k : ℝ) * T + τ) 0 / T⌋₊ = k := by
  have hnn : 0 ≤ (k : ℝ) * T + τ := by positivity
  rw [max_eq_left hnn]
  exact (Nat.floor_eq_iff (div_nonneg hnn hT.le)).mpr
    ⟨(le_div_iff₀ hT).mpr (by nlinarith),
      (div_lt_iff₀ hT).mpr (by nlinarith [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring])⟩

private lemma ex1_traj_period_Ico {N : ℕ} {T μ : ℝ} (hT : 0 < T) (k : ℕ) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτT : τ < T) (j : Fin N) (hj : 1 ≤ j.val) :
    example1Traj N T μ ((k : ℝ) * T + τ) j =
      if τ ≤ T - (j.val : ℝ) * μ * T then example1Grid N T μ j.val k
      else if τ ≤ T - ((j.val - 1 : ℕ) : ℝ) * μ * T then
        example1Grid N T μ (j.val - 1) k +
          Real.exp (-((τ - (T - (j.val : ℝ) * μ * T)) / (N : ℝ))) *
            (example1Grid N T μ j.val k - example1Grid N T μ (j.val - 1) k)
      else example1Grid N T μ j.val (k + 1) := by
  rw [example1Traj_def]
  have hne0 : j.val ≠ 0 := by omega
  have hfl := ex1_floor_div_eq hT k hτ0 hτT
  simp only [hne0, ↓reduceIte, hfl, add_sub_cancel_left]

private lemma ex1_traj_at_mul_T {N : ℕ} {T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ)
    (hNμ : ((N - 1 : ℕ) : ℝ) * μ ≤ 1) (k : ℕ) (j : Fin N) :
    example1Traj N T μ ((k : ℝ) * T) j = example1Grid N T μ j.val k := by
  by_cases hj : j.val = 0
  · simp [example1Traj_def, hj]
  · have ha0 : 0 ≤ T - (j.val : ℝ) * μ * T := by
      have hjμ : (j.val : ℝ) * μ ≤ 1 :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : j.val ≤ N - 1)) hμ.le).trans hNμ
      nlinarith
    have heq := ex1_traj_period_Ico (μ := μ) hT k le_rfl hT j (by omega)
    rw [add_zero] at heq
    rw [heq]; simp only [ha0, ↓reduceIte]

private lemma ex1_traj_period_Icc {N : ℕ} {T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ)
    (hNμ : ((N - 1 : ℕ) : ℝ) * μ ≤ 1) (k : ℕ) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτT : τ ≤ T)
    (j : Fin N) (hj : 1 ≤ j.val) :
    example1Traj N T μ ((k : ℝ) * T + τ) j =
      if τ ≤ T - (j.val : ℝ) * μ * T then example1Grid N T μ j.val k
      else if τ ≤ T - ((j.val - 1 : ℕ) : ℝ) * μ * T then
        example1Grid N T μ (j.val - 1) k +
          Real.exp (-((τ - (T - (j.val : ℝ) * μ * T)) / (N : ℝ))) *
            (example1Grid N T μ j.val k - example1Grid N T μ (j.val - 1) k)
      else example1Grid N T μ j.val (k + 1) := by
  rcases hτT.eq_or_lt with hτT_eq | hlt
  · have hsum : (k : ℝ) * T + τ = ((k + 1 : ℕ) : ℝ) * T := by rw [hτT_eq]; push_cast; ring
    rw [hsum, ex1_traj_at_mul_T hT hμ hNμ (k + 1) j]
    have haT : T - (j.val : ℝ) * μ * T < τ := by
      rw [hτT_eq]
      have hjpos : (0 : ℝ) < (j.val : ℝ) := Nat.cast_pos.mpr hj
      have hprod : 0 < (j.val : ℝ) * μ * T := mul_pos (mul_pos hjpos hμ) hT
      linarith
    have hna : ¬τ ≤ T - (j.val : ℝ) * μ * T := not_le_of_gt haT
    simp only [hna, ↓reduceIte]
    split_ifs with hb
    · have hsub0 : j.val - 1 = 0 := by
        by_contra hne
        have hpos : (0 : ℝ) < ((j.val - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
        rw [hτT_eq] at hb
        linarith [mul_pos (mul_pos hpos hμ) hT]
      have hj_eq : j.val = 1 := by omega
      rw [hτT_eq, hsub0, hj_eq]
      have hsub : T - (T - (1 : ℕ) * μ * T) = μ * T := by norm_num
      simp only [Nat.cast_one, one_mul, sub_sub_cancel]
      exact (example1Grid_succ_succ N T μ 0 k).symm
    · rfl
  · exact ex1_traj_period_Ico hT k hτ0 hlt j hj

private lemma ex1_period_piece_continuousOn {N : ℕ} {T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ)
    (hNμ : ((N - 1 : ℕ) : ℝ) * μ ≤ 1) (k : ℕ) (j : Fin N) (hj : 1 ≤ j.val) :
    ContinuousOn (fun τ ↦ example1Traj N T μ ((k : ℝ) * T + τ) j) (Icc 0 T) := by
  let a : ℝ := T - (j.val : ℝ) * μ * T
  let b : ℝ := T - ((j.val - 1 : ℕ) : ℝ) * μ * T
  let f₁ : ℝ → ℝ := fun _ ↦ example1Grid N T μ j.val k
  let f₂ : ℝ → ℝ := fun τ ↦ example1Grid N T μ (j.val - 1) k +
    Real.exp (-((τ - a) / (N : ℝ))) *
      (example1Grid N T μ j.val k - example1Grid N T μ (j.val - 1) k)
  let f₃ : ℝ → ℝ := fun _ ↦ example1Grid N T μ j.val (k + 1)
  have hcast : ((j.val - 1 : ℕ) : ℝ) + 1 = (j.val : ℝ) := by exact_mod_cast Nat.sub_add_cancel hj
  have hba : b - a = μ * T := by dsimp only [a, b]; rw [← hcast]; ring
  have hf₂_a : f₂ a = f₁ a := by simp [f₁, f₂]
  have hf₂_b : f₂ b = f₃ b := by
    dsimp only [f₂, f₃]; rw [hba]
    obtain ⟨m, hm⟩ : ∃ m : ℕ, j.val = m + 1 := ⟨j.val - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel, example1Grid_succ_succ]
  have hf₁₂ : Continuous (fun τ ↦ if τ ≤ a then f₁ τ else f₂ τ) := by
    refine Continuous.if_le continuous_const ?_ continuous_id continuous_const fun τ hτ ↦ ?_
    · exact continuous_const.add ((Real.continuous_exp.comp
        (((continuous_id.sub continuous_const).div_const _).neg)).mul continuous_const)
    · rw [hτ, hf₂_a]
  have hg_cont : Continuous (fun τ ↦ if τ ≤ b then (if τ ≤ a then f₁ τ else f₂ τ) else f₃ τ) :=
    Continuous.if_le hf₁₂ continuous_const continuous_id continuous_const fun τ hτ ↦ by
      rw [hτ]
      split_ifs with hab
      · exact (not_le_of_gt (by linarith [mul_pos hμ hT] : a < b) hab).elim
      · exact hf₂_b
  refine hg_cont.continuousOn.congr fun τ hτ ↦ ?_
  rw [ex1_traj_period_Icc hT hμ hNμ k hτ.1 hτ.2 j hj]
  by_cases ha : τ ≤ a <;> by_cases hb : τ ≤ b
  · simp [a, b, ha, hb, f₁]
  · exact (hb (ha.trans (by dsimp only [a, b]; rw [← hcast]; linarith [mul_pos hμ hT]))).elim
  · simp [a, b, ha, hb, f₂]
  · simp [a, b, ha, hb, f₃]

private lemma ex1_period_piece_deriv_ae {N : ℕ} {T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ)
    (k : ℕ) (j : Fin N) (hj : 1 ≤ j.val) :
    ∀ τ ∈ (Ioo 0 T \ {T - (j.val : ℝ) * μ * T, T - ((j.val - 1 : ℕ) : ℝ) * μ * T}),
      HasDerivAt (fun r ↦ example1Traj N T μ ((k : ℝ) * T + r) j)
        ((1 / (N : ℝ)) * ∑ l : Fin N, example1Weights N T μ j l ((k : ℝ) * T + τ) *
          (example1Traj N T μ ((k : ℝ) * T + τ) l - example1Traj N T μ ((k : ℝ) * T + τ) j)) τ := by
  intro τ ⟨hτ0T, hne_ab⟩
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne_ab
  rcases hne_ab with ⟨hne_a, hne_b⟩
  let a : ℝ := T - (j.val : ℝ) * μ * T
  let b : ℝ := T - ((j.val - 1 : ℕ) : ℝ) * μ * T
  have hcast : ((j.val - 1 : ℕ) : ℝ) + 1 = (j.val : ℝ) := by exact_mod_cast Nat.sub_add_cancel hj
  have hab : a < b := by dsimp only [a, b]; rw [← hcast]; linarith [mul_pos hμ hT]
  let prev : Fin N := ⟨j.val - 1, by omega⟩
  have hsum_single :
      (∑ l : Fin N, example1Weights N T μ j l ((k : ℝ) * T + τ) *
        (example1Traj N T μ ((k : ℝ) * T + τ) l - example1Traj N T μ ((k : ℝ) * T + τ) j)) =
      example1Weights N T μ j prev ((k : ℝ) * T + τ) *
        (example1Traj N T μ ((k : ℝ) * T + τ) prev - example1Traj N T μ ((k : ℝ) * T + τ) j) := by
    refine Finset.sum_eq_single prev (fun l _ hlp ↦ ?_) (fun h ↦ (h (Finset.mem_univ prev)).elim)
    have hne_val : l.val + 1 ≠ j.val := by
      intro hl; apply hlp; exact Fin.ext (by simp [prev]; omega)
    rw [example1Weights_period_add hT k hτ0T.1.le hτ0T.2 j l]
    split_ifs with h
    · exact (hne_val h).elim
    · exact zero_mul _
  rw [hsum_single, example1Weights_period_add hT k hτ0T.1.le hτ0T.2 j prev]
  split_ifs with hprev_eq
  · have hf_val : ∀ r ∈ Ioo 0 T,
        example1Traj N T μ ((k : ℝ) * T + r) j =
          if r ≤ a then example1Grid N T μ j.val k
          else if r ≤ b then
            example1Grid N T μ (j.val - 1) k +
              Real.exp (-((r - a) / (N : ℝ))) *
                (example1Grid N T μ j.val k - example1Grid N T μ (j.val - 1) k)
          else example1Grid N T μ j.val (k + 1) :=
      fun r hr ↦ ex1_traj_period_Ico hT k hr.1.le hr.2 j hj
    rcases lt_or_gt_of_ne hne_a with hlt_a | hgt_a
    · rw [Set.indicator_of_notMem (fun h : τ ∈ Icc a b ↦ not_le_of_gt hlt_a h.1),
        zero_mul, mul_zero]
      have hev : (fun r ↦ example1Traj N T μ ((k : ℝ) * T + r) j) =ᶠ[𝓝 τ]
          fun _ ↦ example1Grid N T μ j.val k := by
        filter_upwards [(isOpen_Ioo.inter isOpen_Iio).mem_nhds ⟨hτ0T, hlt_a⟩] with r hr
        have hle : r ≤ a := hr.2.le
        rw [hf_val r hr.1, ite_eq_left_iff.mpr fun hn ↦ (hn hle).elim]
      exact (hasDerivAt_const τ _).congr_of_eventuallyEq hev
    · rcases lt_or_gt_of_ne hne_b with hlt_b | hgt_b
      · rw [Set.indicator_of_mem (⟨hgt_a.le, hlt_b.le⟩ : τ ∈ Icc a b), one_mul]
        have hprev_val : example1Traj N T μ ((k : ℝ) * T + τ) prev =
            example1Grid N T μ (j.val - 1) k := by
          by_cases hp0 : prev.val = 0
          · have hj1 : j.val = 1 := by simp [prev] at hp0; omega
            simp [example1Traj_def, prev, hj1]
          · have hτ_le_ap : τ ≤ T - (prev.val : ℝ) * μ * T := by
              have hpv : (prev.val : ℝ) = ((j.val - 1 : ℕ) : ℝ) := rfl
              rw [hpv]; exact hlt_b.le
            have hpr := ex1_traj_period_Ico (N := N) (μ := μ) hT k hτ0T.1.le hτ0T.2 prev (by omega)
            rw [hpr, ite_eq_left_iff.mpr fun hn ↦ (hn hτ_le_ap).elim]
        have hx_val : example1Traj N T μ ((k : ℝ) * T + τ) j =
            example1Grid N T μ (j.val - 1) k +
              Real.exp (-((τ - a) / (N : ℝ))) *
                (example1Grid N T μ j.val k - example1Grid N T μ (j.val - 1) k) := by
          rw [hf_val τ hτ0T]
          split_ifs with ha' hb'
          · exact (not_le_of_gt hgt_a ha').elim
          · rfl
          · exact (hb' hlt_b.le).elim
        rw [show (1 / (N : ℝ)) * (example1Traj N T μ ((k : ℝ) * T + τ) prev -
            example1Traj N T μ ((k : ℝ) * T + τ) j) =
            -(1 / (N : ℝ)) * Real.exp (-((τ - a) / (N : ℝ))) *
              (example1Grid N T μ j.val k - example1Grid N T μ (j.val - 1) k) by
            rw [hprev_val, hx_val]; ring]
        have hev : (fun r ↦ example1Traj N T μ ((k : ℝ) * T + r) j) =ᶠ[𝓝 τ]
            fun r ↦ example1Grid N T μ (j.val - 1) k +
              Real.exp (-(1 / (N : ℝ)) * (r - a)) *
                (example1Grid N T μ j.val k - example1Grid N T μ (j.val - 1) k) := by
          filter_upwards [(isOpen_Ioo.inter isOpen_Ioo).mem_nhds ⟨hτ0T, ⟨hgt_a, hlt_b⟩⟩] with r hr
          rw [hf_val r hr.1]
          have hna : ¬r ≤ a := not_le_of_gt hr.2.1
          have hlb : r ≤ b := hr.2.2.le
          rw [ite_eq_right_iff.mpr fun hp ↦ (hna hp).elim,
            ite_eq_left_iff.mpr fun hn ↦ (hn hlb).elim]
          congr 2; ring_nf
        have hd := ex_hasDerivAt_exp_affine (1 / (N : ℝ)) (example1Grid N T μ (j.val - 1) k) a
          (example1Grid N T μ j.val k) τ
        exact (hd.congr_deriv (by congr 2; ring_nf)).congr_of_eventuallyEq hev
      · rw [Set.indicator_of_notMem (fun h : τ ∈ Icc a b ↦ not_le_of_gt hgt_b h.2),
          zero_mul, mul_zero]
        have hev : (fun r ↦ example1Traj N T μ ((k : ℝ) * T + r) j) =ᶠ[𝓝 τ]
            fun _ ↦ example1Grid N T μ j.val (k + 1) := by
          filter_upwards [(isOpen_Ioo.inter isOpen_Ioi).mem_nhds ⟨hτ0T, hgt_b⟩] with r hr
          rw [hf_val r hr.1]; split_ifs with ha' hb'
          · exact (not_le_of_gt (hab.trans hr.2) ha').elim
          · exact (not_le_of_gt hr.2 hb').elim
          · rfl
        exact (hasDerivAt_const τ _).congr_of_eventuallyEq hev
  · exact (hprev_eq (by simp [prev]; omega)).elim

private lemma ex1_integral_eq_sub_of_three_pieces {f g : ℝ → ℝ} {a b τ : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hτ0 : 0 ≤ τ)
    (hcont : ContinuousOn f (Icc 0 τ)) (hint : IntervalIntegrable g volume 0 τ)
    (hd : ∀ r ∈ Ioo 0 τ \ {a, b}, HasDerivAt f (g r) r) :
    ∫ s in (0 : ℝ)..τ, g s = f τ - f 0 := by
  have hpart_1 : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ τ →
      (∀ r ∈ Ioo u v, r ≠ a ∧ r ≠ b) → ∫ s in u..v, g s = f v - f u := by
    intro u v hu huv hv hno
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
      (hcont.mono (Icc_subset_Icc hu hv)) (fun r hr ↦ hd r ?_)
      (hint.mono_set (by rw [uIcc_of_le huv, uIcc_of_le hτ0]; exact Icc_subset_Icc hu hv))
    refine ⟨⟨hu.trans_lt hr.1, hr.2.trans_le hv⟩, ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or]; exact hno r hr
  have hsplit_pt : ∀ u m v : ℝ, 0 ≤ u → u ≤ m → m ≤ v → v ≤ τ →
      ∫ s in u..m, g s = f m - f u → ∫ s in m..v, g s = f v - f m →
      ∫ s in u..v, g s = f v - f u := by
    intro u m v hu hum hmv hv h1 h2
    have hi1 : IntervalIntegrable g volume u m :=
      hint.mono_set (by rw [uIcc_of_le hum, uIcc_of_le hτ0]; exact Icc_subset_Icc hu (hmv.trans hv))
    have hi2 : IntervalIntegrable g volume m v :=
      hint.mono_set (by rw [uIcc_of_le hmv, uIcc_of_le hτ0]; exact Icc_subset_Icc (hu.trans hum) hv)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, h1, h2]; ring
  by_cases haτ : τ ≤ a
  · exact hpart_1 0 τ le_rfl hτ0 le_rfl fun r hr ↦
      ⟨(hr.2.trans_le haτ).ne, (hr.2.trans_le (haτ.trans hab)).ne⟩
  · have haτ' : a < τ := lt_of_not_ge haτ
    have h0a := hpart_1 0 a le_rfl ha0 haτ'.le fun r hr ↦ ⟨hr.2.ne, (hr.2.trans_le hab).ne⟩
    by_cases hbτ : τ ≤ b
    · exact hsplit_pt 0 a τ le_rfl ha0 haτ'.le le_rfl h0a
        (hpart_1 a τ ha0 haτ'.le le_rfl fun r hr ↦ ⟨hr.1.ne', (hr.2.trans_le hbτ).ne⟩)
    · have hbτ' : b < τ := lt_of_not_ge hbτ
      have hab_int := hpart_1 a b ha0 hab hbτ'.le fun r hr ↦ ⟨hr.1.ne', hr.2.ne⟩
      have hbτ_int := hpart_1 b τ (ha0.trans hab) hbτ'.le le_rfl fun r hr ↦
        ⟨(hab.trans_lt hr.1).ne', hr.1.ne'⟩
      exact hsplit_pt 0 b τ le_rfl (ha0.trans hab) hbτ'.le le_rfl
        (hsplit_pt 0 a b le_rfl ha0 hab hbτ'.le h0a hab_int) hbτ_int

private lemma ex1_traj_eq_add_intervalIntegral_period {N : ℕ} {T μ : ℝ} (hT : 0 < T)
    (hμ : 0 < μ) (hNμ : ((N - 1 : ℕ) : ℝ) * μ ≤ 1) :
    ∀ k : ℕ, ∀ j : Fin N, ∀ τ ∈ Icc (0 : ℝ) T,
      example1Traj N T μ ((k : ℝ) * T + τ) j = example1Traj N T μ ((k : ℝ) * T) j +
        ∫ s in (0 : ℝ)..τ, (1 / (N : ℝ)) * ∑ l : Fin N,
          example1Weights N T μ j l ((k : ℝ) * T + s) *
            (example1Traj N T μ ((k : ℝ) * T + s) l -
              example1Traj N T μ ((k : ℝ) * T + s) j) := by
  intro k j τ hτ
  by_cases hj : j.val = 0
  · have hzero : ∀ s, (∑ l : Fin N, example1Weights N T μ j l ((k : ℝ) * T + s) *
        (example1Traj N T μ ((k : ℝ) * T + s) l - example1Traj N T μ ((k : ℝ) * T + s) j)) = 0 :=
      fun s ↦ Finset.sum_eq_zero fun l _ ↦ by
        rw [example1Weights_def]; split_ifs with h
        · omega
        · exact zero_mul _
    simp_rw [hzero, mul_zero, intervalIntegral.integral_zero, add_zero]
    simp [example1Traj_def, hj]
  · have hj1 : 1 ≤ j.val := by omega
    let g : ℝ → ℝ := fun s ↦ (1 / (N : ℝ)) * ∑ l : Fin N,
      example1Weights N T μ j l ((k : ℝ) * T + s) *
        (example1Traj N T μ ((k : ℝ) * T + s) l - example1Traj N T μ ((k : ℝ) * T + s) j)
    let f : ℝ → ℝ := fun r ↦ example1Traj N T μ ((k : ℝ) * T + r) j
    have hf_cont : ContinuousOn f (Icc 0 T) := ex1_period_piece_continuousOn hT hμ hNμ k j hj1
    have hcont_all (l : Fin N) : ContinuousOn (fun s ↦ example1Traj N T μ ((k : ℝ) * T + s) l)
        (Icc 0 T) := by
      by_cases hl : l.val = 0
      · simp only [example1Traj_def, hl, ↓reduceIte]; exact continuousOn_const
      · exact ex1_period_piece_continuousOn hT hμ hNμ k l (by omega)
    have hbw : IsBoundedWeights (fun p q s ↦ example1Weights N T μ p q ((k : ℝ) * T + s)) :=
      isBoundedWeights_example1Weights.shift (by positivity)
    have hg_int : IntegrableOn g (Icc 0 T) := by
      have hterm (l : Fin N) : IntegrableOn
          (fun s ↦ example1Weights N T μ j l ((k : ℝ) * T + s) *
            (example1Traj N T μ ((k : ℝ) * T + s) l - example1Traj N T μ ((k : ℝ) * T + s) j))
          (Icc 0 T) := by
        have hc := (hcont_all l).sub (hcont_all j)
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
        refine IntegrableOn.of_bound measure_Icc_lt_top
          ((integrableOn_of_isBoundedWeights hbw j l le_rfl).aestronglyMeasurable.mul
            (hc.aestronglyMeasurable measurableSet_Icc)) (max C 0) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [norm_mul]
        calc ‖example1Weights N T μ j l ((k : ℝ) * T + s)‖ *
              ‖example1Traj N T μ ((k : ℝ) * T + s) l - example1Traj N T μ ((k : ℝ) * T + s) j‖
          _ ≤ 1 * max C 0 := mul_le_mul (hbw.norm_le_one j l hs.1)
              ((hC s hs).trans (le_max_left C 0)) (norm_nonneg _) zero_le_one
          _ = max C 0 := one_mul _
      exact (integrableOn_sum Finset.univ fun l _ ↦ hterm l).const_mul (1 / (N : ℝ))
    have ha0 : 0 ≤ T - (j.val : ℝ) * μ * T := by
      have hjμ : (j.val : ℝ) * μ ≤ 1 :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : j.val ≤ N - 1)) hμ.le).trans hNμ
      nlinarith
    have hcast : ((j.val - 1 : ℕ) : ℝ) + 1 = (j.val : ℝ) := by exact_mod_cast Nat.sub_add_cancel hj1
    have hab : T - (j.val : ℝ) * μ * T ≤ T - ((j.val - 1 : ℕ) : ℝ) * μ * T := by
      rw [← hcast]; linarith [mul_pos hμ hT]
    have hint_τ : IntervalIntegrable g volume 0 τ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
        (hg_int.mono_set (Icc_subset_Icc_right hτ.2))
    have hftc := ex1_integral_eq_sub_of_three_pieces ha0 hab hτ.1
      (hf_cont.mono (Icc_subset_Icc_right hτ.2)) hint_τ fun r hr ↦
        ex1_period_piece_deriv_ae hT hμ k j hj1 r ⟨⟨hr.1.1, hr.1.2.trans_le hτ.2⟩, hr.2⟩
    have hf0 : f 0 = example1Traj N T μ ((k : ℝ) * T) j := by simp [f]
    have hfτ : f τ = example1Traj N T μ ((k : ℝ) * T + τ) j := rfl
    linarith

private lemma ex1_traj_continuousOn_Ici {N : ℕ} {T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ)
    (hNμ : ((N - 1 : ℕ) : ℝ) * μ ≤ 1) (j : Fin N) :
    ContinuousOn (fun t ↦ example1Traj N T μ t j) (Ici 0) := by
  by_cases hj : j.val = 0
  · simp only [example1Traj_def, hj, ↓reduceIte]; exact continuousOn_const
  · have hper (k : ℕ) :
        ContinuousOn (fun t ↦ example1Traj N T μ t j) (Icc ((k : ℝ) * T) ((k + 1 : ℕ) * T)) :=
      ((ex1_period_piece_continuousOn hT hμ hNμ k j (by omega)).comp
        (continuous_id.sub continuous_const).continuousOn
        (fun t (ht : t ∈ Icc ((k : ℝ) * T) ((k + 1 : ℕ) * T)) ↦
          ⟨sub_nonneg.mpr ht.1,
            by have ht2 : t ≤ ((k : ℝ) + 1) * T := by exact_mod_cast ht.2
               change t - (k : ℝ) * T ≤ T; linarith⟩)).congr
        fun t _ ↦ by simp
    have hcover (n : ℕ) :
        ContinuousOn (fun t ↦ example1Traj N T μ t j) (Icc 0 ((n : ℝ) * T)) := by
      induction n with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, Icc_self]
        exact (continuousOn_const (c := example1Traj N T μ 0 j)).congr
          (fun t ht ↦ by simp only [Set.mem_singleton_iff] at ht; rw [ht])
      | succ n ih =>
        have hjoin : Icc (0 : ℝ) ((n + 1 : ℕ) * T) =
            Icc 0 ((n : ℝ) * T) ∪ Icc ((n : ℝ) * T) ((n + 1 : ℕ) * T) := by
          ext t; simp only [mem_Icc, mem_union]
          refine ⟨fun ht ↦ (le_total t ((n : ℝ) * T)).elim
            (fun h ↦ Or.inl ⟨ht.1, h⟩) (fun h ↦ Or.inr ⟨h, ht.2⟩), ?_⟩
          rintro (ht | ht)
          · exact ⟨ht.1, ht.2.trans (by push_cast; linarith)⟩
          · exact ⟨(by positivity : (0 : ℝ) ≤ (n : ℝ) * T).trans ht.1, ht.2⟩
        rw [hjoin]
        exact ih.union_of_isClosed (hper n) isClosed_Icc isClosed_Icc
    intro t ht; rw [mem_Ici] at ht
    let m : ℕ := ⌊t / T⌋₊ + 1
    have htm : t < (m : ℝ) * T :=
      (div_lt_iff₀ hT).mp (by exact_mod_cast Nat.lt_floor_add_one (t / T))
    have hmem : Icc (0 : ℝ) ((m : ℝ) * T) ∈ 𝓝[Ici 0] t :=
      mem_nhdsWithin.mpr ⟨Iio ((m : ℝ) * T), isOpen_Iio, htm, fun _ hs ↦ ⟨hs.2, hs.1.le⟩⟩
    exact ((hcover m) t ⟨ht, htm.le⟩).mono_of_mem_nhdsWithin hmem

/-- `example1Traj` is a global Carathéodory solution (`IsScalarUnitLinearSol`) of the directed
path chain system with weights `example1Weights` on $[0, +\infty)$. -/
theorem example1Traj_isScalarUnitLinearSol {N : ℕ} {T μ : ℝ} (hT : 0 < T)
    (hμ : 0 < μ) (hNμ : ((N - 1 : ℕ) : ℝ) * μ ≤ 1) :
    IsScalarUnitLinearSol (example1Weights N T μ) (example1Traj N T μ) := by
  have hbw := isBoundedWeights_example1Weights (N := N) (T := T) (μ := μ)
  rw [isScalarUnitLinearSol_iff_eq_add_intervalIntegral (fun i j ↦ hbw.aestronglyMeasurable i j)
    (fun i j t ht ↦ (hbw i j).2 t ht)]
  have hcont_Ici (i : Fin N) : ContinuousOn (fun t ↦ example1Traj N T μ t i) (Ici 0) :=
    ex1_traj_continuousOn_Ici hT hμ hNμ i
  refine ⟨fun a b ha hab i ↦ (hcont_Ici i).mono (fun _ ht ↦ ha.trans ht.1), ?_⟩
  let g (j : Fin N) (s : ℝ) : ℝ := (1 / (N : ℝ)) * ∑ l : Fin N,
    example1Weights N T μ j l s * (example1Traj N T μ s l - example1Traj N T μ s j)
  have hg_int (j : Fin N) (b : ℝ) (_ : 0 ≤ b) : IntegrableOn (g j) (Icc 0 b) := by
    have hterm (l : Fin N) : IntegrableOn (fun s ↦ example1Weights N T μ j l s *
        (example1Traj N T μ s l - example1Traj N T μ s j)) (Icc 0 b) := by
      have hc : ContinuousOn (fun s ↦ example1Traj N T μ s l - example1Traj N T μ s j)
          (Icc 0 b) :=
        ((hcont_Ici l).sub (hcont_Ici j)).mono (Icc_subset_Ici_self)
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
      refine IntegrableOn.of_bound measure_Icc_lt_top
        ((integrableOn_of_isBoundedWeights hbw j l le_rfl).aestronglyMeasurable.mul
          (hc.aestronglyMeasurable measurableSet_Icc)) (max C 0) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [norm_mul]
      calc ‖example1Weights N T μ j l s‖ * ‖example1Traj N T μ s l - example1Traj N T μ s j‖
        _ ≤ 1 * max C 0 := mul_le_mul (hbw.norm_le_one j l hs.1)
            ((hC s hs).trans (le_max_left C 0)) (norm_nonneg _) zero_le_one
        _ = max C 0 := one_mul _
    exact (integrableOn_sum Finset.univ fun l _ ↦ hterm l).const_mul (1 / (N : ℝ))
  have hzero_base : ∀ (k : ℕ) (j : Fin N) (τ : ℝ), τ ∈ Icc 0 T →
      example1Traj N T μ ((k : ℝ) * T + τ) j =
        example1Traj N T μ 0 j + ∫ s in (0 : ℝ)..((k : ℝ) * T + τ), g j s := by
    intro k
    induction k with
    | zero =>
      intro j τ hτ
      have h0 := ex1_traj_eq_add_intervalIntegral_period hT hμ hNμ 0 j τ hτ
      simpa [g] using h0
    | succ k ih =>
      intro j τ hτ
      have hk_step := ex1_traj_eq_add_intervalIntegral_period hT hμ hNμ (k + 1) j τ hτ
      have hk_prev := ih j T ⟨hT.le, le_rfl⟩
      have hkt : (k : ℝ) * T + T = ((k + 1 : ℕ) : ℝ) * T := by push_cast; ring
      rw [hkt] at hk_prev
      have hint_1 : IntervalIntegrable (g j) volume 0 (((k + 1 : ℕ) : ℝ) * T) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity)).mpr
          (hg_int j (((k + 1 : ℕ) : ℝ) * T) (by positivity))
      have hint_2 : IntervalIntegrable (g j) volume (((k + 1 : ℕ) : ℝ) * T)
          (((k + 1 : ℕ) : ℝ) * T + τ) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [hτ.1])).mpr
          ((hg_int j (((k + 1 : ℕ) : ℝ) * T + τ)
            (add_nonneg (by positivity) hτ.1)).mono_set (Icc_subset_Icc_left (by positivity)))
      have hcomp : (∫ s in (0 : ℝ)..τ, g j (((k + 1 : ℕ) : ℝ) * T + s)) =
          ∫ s in (((k + 1 : ℕ) : ℝ) * T)..(((k + 1 : ℕ) : ℝ) * T + τ), g j s := by
        simp [intervalIntegral.integral_comp_add_left]
      rw [hk_step, hk_prev]
      dsimp only [g] at hcomp ⊢
      rw [hcomp, add_assoc, intervalIntegral.integral_add_adjacent_intervals hint_1 hint_2]
  have hzero_all : ∀ t ≥ 0, ∀ j : Fin N,
      example1Traj N T μ t j = example1Traj N T μ 0 j + ∫ s in (0 : ℝ)..t, g j s := by
    intro t ht j
    let k : ℕ := ⌊t / T⌋₊
    let τ : ℝ := t - (k : ℝ) * T
    have hτ0 : 0 ≤ τ := by
      have hk_le : (k : ℝ) ≤ t / T := Nat.floor_le (div_nonneg ht hT.le)
      dsimp only [τ]; nlinarith [(le_div_iff₀ hT).mp hk_le]
    have hτT : τ ≤ T := by
      have hlt : t / T < (k : ℝ) + 1 := Nat.lt_floor_add_one (t / T)
      dsimp only [τ]; nlinarith [(div_lt_iff₀ hT).mp hlt]
    simpa [τ] using hzero_base k j τ ⟨hτ0, hτT⟩
  intro a b ha hab i t ht
  have hat := ha.trans ht.1
  have hint_0a : IntervalIntegrable (g i) volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr (hg_int i a ha)
  have hint_at : IntervalIntegrable (g i) volume a t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((hg_int i t hat).mono_set (Icc_subset_Icc_left ha))
  rw [hzero_all t hat i, hzero_all a ha i,
    ← intervalIntegral.integral_add_adjacent_intervals hint_0a hint_at]
  ring

/-- `example1Traj` is also an `IsLinear1DSol` on $[0, +\infty)$, hence uniquely determined by its
initial condition via `eqOn_of_isLinear1DSol`. -/
theorem example1Traj_isLinear1DSol {N : ℕ} {T μ : ℝ} (hT : 0 < T)
    (hμ : 0 < μ) (hNμ : ((N - 1 : ℕ) : ℝ) * μ ≤ 1) :
    IsLinear1DSol (example1Weights N T μ) (example1Traj N T μ) := by
  have hsol := example1Traj_isScalarUnitLinearSol hT hμ hNμ
  rw [isScalarUnitLinearSol_iff] at hsol
  rw [isLinear1DSol_def]; exact ⟨hsol.2.2.1, hsol.2.2.2⟩

/-- Initial configuration of `example1Traj`: `x_0(0) = 0` and `x_j(0) = 1` for `1 ≤ j`. -/
theorem example1Traj_initial {N : ℕ} {T μ : ℝ} (hT : 0 < T)
    (hμ : 0 < μ) (hNμ : ((N - 1 : ℕ) : ℝ) * μ ≤ 1) (j : Fin N) :
    example1Traj N T μ 0 j = if j.val = 0 then 0 else 1 := by
  have heq := ex1_traj_at_mul_T hT hμ hNμ 0 j
  rw [Nat.cast_zero, zero_mul] at heq
  rw [heq]
  cases h : j.val with
  | zero => simp
  | succ m => simp [example1Grid_succ_zero]

/-- Agent `0` (paper's $x_1$) remains identically `0` for all $t$. -/
@[simp]
theorem example1Traj_agent_zero {N : ℕ} (hN : 1 ≤ N) (T μ t : ℝ) :
    example1Traj N T μ t ⟨0, hN⟩ = 0 := by
  simp [example1Traj_def]

/-- Exact period-endpoint formula for agent `1` (paper's $x_2$):
`x_1(kT) = exp (-k * (μ T / N))`. -/
theorem example1Traj_agent_one_period {N : ℕ} (hN : 2 ≤ N) {T μ : ℝ} (hT : 0 < T)
    (hμ : 0 < μ) (hNμ : ((N - 1 : ℕ) : ℝ) * μ ≤ 1) (k : ℕ) :
    example1Traj N T μ ((k : ℝ) * T) ⟨1, by omega⟩ =
      Real.exp (-(k : ℝ) * (μ * T / (N : ℝ))) := by
  rw [ex1_traj_at_mul_T hT hμ hNμ k ⟨1, by omega⟩]
  induction k with
  | zero => simp
  | succ k ih =>
    change example1Grid N T μ 1 (k + 1) = _
    rw [example1Grid_succ_succ, example1Grid_zero_agent, zero_add, sub_zero, ih, ← Real.exp_add]
    congr 1; push_cast; ring

/-- Exact piecewise formula on `[kT, (k+1)T]` for agent `1` (paper's $x_2$). -/
theorem example1Traj_agent_one {N : ℕ} (hN : 2 ≤ N) {T μ : ℝ} (hT : 0 < T)
    (hμ : 0 < μ) (hNμ : ((N - 1 : ℕ) : ℝ) * μ ≤ 1) (k : ℕ) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) :
    example1Traj N T μ ((k : ℝ) * T + τ) ⟨1, by omega⟩ =
      if τ ≤ T - μ * T then Real.exp (-(k : ℝ) * (μ * T / (N : ℝ)))
      else Real.exp (-((τ - (T - μ * T)) / (N : ℝ))) *
        Real.exp (-(k : ℝ) * (μ * T / (N : ℝ))) := by
  have heq := ex1_traj_period_Icc hT hμ hNμ k hτ0 hτT ⟨1, by omega⟩ (by simp)
  have hgrid : example1Grid N T μ 1 k = Real.exp (-(k : ℝ) * (μ * T / (N : ℝ))) := by
    rw [← ex1_traj_at_mul_T hT hμ hNμ k ⟨1, by omega⟩]
    exact example1Traj_agent_one_period hN hT hμ hNμ k
  rw [heq]
  simp only [Nat.cast_one, one_mul, Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero,
    example1Grid_zero_agent, zero_add, hgrid]
  split_ifs with h1
  · rfl
  · rfl

/-- Closed-form period-endpoint formula for agent `2` (paper's $x_3$) when `3 ≤ N` and `1 ≤ k`. -/
theorem example1Traj_agent_two_period {N : ℕ} (hN : 3 ≤ N) {T μ : ℝ} (hT : 0 < T)
    (hμ : 0 < μ) (hNμ : ((N - 1 : ℕ) : ℝ) * μ ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    example1Traj N T μ ((k : ℝ) * T) ⟨2, by omega⟩ =
      (k : ℝ) * Real.exp (-(((k - 1 : ℕ) : ℝ)) * (μ * T / (N : ℝ))) -
        (((k - 1 : ℕ) : ℝ)) * Real.exp (-(k : ℝ) * (μ * T / (N : ℝ))) := by
  rw [ex1_traj_at_mul_T hT hμ hNμ k ⟨2, by omega⟩]
  have hgrid1 (m : ℕ) : example1Grid N T μ 1 m = Real.exp (-(m : ℝ) * (μ * T / (N : ℝ))) := by
    rw [← ex1_traj_at_mul_T hT hμ hNμ m ⟨1, by omega⟩]
    exact example1Traj_agent_one_period (by omega) hT hμ hNμ m
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · change example1Grid N T μ 2 1 = _
      rw [example1Grid_succ_succ, hgrid1 0, example1Grid_succ_zero]
      simp
    · change example1Grid N T μ 2 (k + 1) = _
      rw [example1Grid_succ_succ, hgrid1 k, ih hkpos]
      have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hkpos
      have hexp : Real.exp (-(μ * T / (N : ℝ))) *
          Real.exp (-(((k - 1 : ℕ) : ℝ)) * (μ * T / (N : ℝ))) =
          Real.exp (-(k : ℝ) * (μ * T / (N : ℝ))) := by
        rw [← Real.exp_add]; congr 1; rw [← hcast]; ring
      have hexp2 : Real.exp (-(μ * T / (N : ℝ))) *
          Real.exp (-(k : ℝ) * (μ * T / (N : ℝ))) =
          Real.exp (-((k + 1 : ℕ) : ℝ) * (μ * T / (N : ℝ))) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      simp only [Nat.add_sub_cancel]
      have h1 : Real.exp (-(k : ℝ) * (μ * T / (N : ℝ))) +
          Real.exp (-(μ * T / (N : ℝ))) *
            (((k : ℝ) * Real.exp (-(((k - 1 : ℕ) : ℝ)) * (μ * T / (N : ℝ))) -
              ((k - 1 : ℕ) : ℝ) * Real.exp (-(k : ℝ) * (μ * T / (N : ℝ)))) -
              Real.exp (-(k : ℝ) * (μ * T / (N : ℝ)))) =
          Real.exp (-(k : ℝ) * (μ * T / (N : ℝ))) +
            (k : ℝ) * (Real.exp (-(μ * T / (N : ℝ))) *
              Real.exp (-(((k - 1 : ℕ) : ℝ)) * (μ * T / (N : ℝ)))) -
            (((k - 1 : ℕ) : ℝ) + 1) * (Real.exp (-(μ * T / (N : ℝ))) *
              Real.exp (-(k : ℝ) * (μ * T / (N : ℝ)))) := by ring
      rw [h1, hexp, hexp2, hcast]
      push_cast; ring

/-- Piecewise formula for agent `2` (paper's $x_3$) on `[kT, (k+1)T]` for `3 ≤ N`. -/
theorem example1Traj_agent_two {N : ℕ} (hN : 3 ≤ N) {T μ : ℝ} (hT : 0 < T)
    (hμ : 0 < μ) (hNμ : ((N - 1 : ℕ) : ℝ) * μ ≤ 1) (k : ℕ) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) :
    example1Traj N T μ ((k : ℝ) * T + τ) ⟨2, by omega⟩ =
      if τ ≤ T - 2 * μ * T then example1Traj N T μ ((k : ℝ) * T) ⟨2, by omega⟩
      else if τ ≤ T - μ * T then
        example1Traj N T μ ((k : ℝ) * T) ⟨1, by omega⟩ +
          Real.exp (-((τ - (T - 2 * μ * T)) / (N : ℝ))) *
            (example1Traj N T μ ((k : ℝ) * T) ⟨2, by omega⟩ -
              example1Traj N T μ ((k : ℝ) * T) ⟨1, by omega⟩)
      else example1Traj N T μ (((k + 1 : ℕ) : ℝ) * T) ⟨2, by omega⟩ := by
  have heq := ex1_traj_period_Icc hT hμ hNμ k hτ0 hτT ⟨2, by omega⟩ (by simp)
  rw [heq, ex1_traj_at_mul_T hT hμ hNμ k ⟨2, by omega⟩,
    ex1_traj_at_mul_T hT hμ hNμ k ⟨1, by omega⟩,
    ex1_traj_at_mul_T hT hμ hNμ (k + 1) ⟨2, by omega⟩]
  norm_num

/-- General period-to-period recursive formula for `example1Traj` at any agent `j` with
`1 ≤ j.val`. -/
theorem example1Traj_succ_period {N : ℕ} {T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ)
    (hNμ : ((N - 1 : ℕ) : ℝ) * μ ≤ 1) (k : ℕ) (j : Fin N) (hj : 1 ≤ j.val) :
    example1Traj N T μ (((k + 1 : ℕ) : ℝ) * T) j =
      example1Traj N T μ ((k : ℝ) * T) ⟨j.val - 1, by omega⟩ +
        Real.exp (-(μ * T / (N : ℝ))) *
          (example1Traj N T μ ((k : ℝ) * T) j -
            example1Traj N T μ ((k : ℝ) * T) ⟨j.val - 1, by omega⟩) := by
  rw [ex1_traj_at_mul_T hT hμ hNμ (k + 1) j,
    ex1_traj_at_mul_T hT hμ hNμ k ⟨j.val - 1, by omega⟩,
    ex1_traj_at_mul_T hT hμ hNμ k j]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, j.val = m + 1 := ⟨j.val - 1, by omega⟩
  simp only [hm, Nat.add_sub_cancel]
  exact example1Grid_succ_succ N T μ m k

private lemma ex1_grid_eq_one_of_le (N : ℕ) (T μ : ℝ) :
    ∀ k a : ℕ, k ≤ a → example1Grid N T μ (a + 1) k = 1 := by
  intro k
  induction k with
  | zero => intro a _; rfl
  | succ k ih =>
    intro a hk
    obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
    rw [example1Grid_succ_succ, ih m (by omega), ih (m + 1) (by omega), sub_self, mul_zero,
      add_zero]

/-- Exact constancy before delay: for any `j : Fin N` with `2 ≤ j.val`, `example1Traj N T μ t j = 1`
on the entire interval `[0, (j.val - 1) * T]`. -/
theorem example1Traj_eq_one_before_delay {N : ℕ} {T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ)
    (hNμ : ((N - 1 : ℕ) : ℝ) * μ ≤ 1) (j : Fin N) (hj : 2 ≤ j.val)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ ((j.val - 1 : ℕ) : ℝ) * T) :
    example1Traj N T μ t j = 1 := by
  have hj1 : 1 ≤ j.val := by omega
  rcases ht.eq_or_lt with rfl | hlt
  · rw [ex1_traj_at_mul_T hT hμ hNμ (j.val - 1) j]
    obtain ⟨m, hm⟩ : ∃ m : ℕ, j.val = m + 1 := ⟨j.val - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel]; exact ex1_grid_eq_one_of_le N T μ m m le_rfl
  · let k : ℕ := ⌊t / T⌋₊
    let τ : ℝ := t - (k : ℝ) * T
    have hk_lt : k < j.val - 1 :=
      (Nat.floor_lt (div_nonneg ht0 hT.le)).mpr ((div_lt_iff₀ hT).mpr hlt)
    have hτ0 : 0 ≤ τ := by
      have hk_le : (k : ℝ) ≤ t / T := Nat.floor_le (div_nonneg ht0 hT.le)
      dsimp only [τ]; nlinarith [(le_div_iff₀ hT).mp hk_le]
    have hτT : τ < T := by
      have hdiv_lt : t / T < (k : ℝ) + 1 := Nat.lt_floor_add_one (t / T)
      dsimp only [τ]; nlinarith [(div_lt_iff₀ hT).mp hdiv_lt]
    rw [show t = (k : ℝ) * T + τ by dsimp only [τ]; ring,
      ex1_traj_period_Ico hT k hτ0 hτT j hj1]
    obtain ⟨m, hm⟩ : ∃ m : ℕ, j.val = m + 1 := ⟨j.val - 1, by omega⟩
    obtain ⟨r, hr⟩ : ∃ r : ℕ, m = r + 1 := ⟨m - 1, by omega⟩
    have hgk : example1Grid N T μ j.val k = 1 := by
      rw [hm]; exact ex1_grid_eq_one_of_le N T μ k m (by omega)
    have hgk1 : example1Grid N T μ j.val (k + 1) = 1 := by
      rw [hm]; exact ex1_grid_eq_one_of_le N T μ (k + 1) m (by omega)
    have hgprev : example1Grid N T μ (j.val - 1) k = 1 := by
      rw [hm, Nat.add_sub_cancel, hr]; exact ex1_grid_eq_one_of_le N T μ k r (by omega)
    rw [hgk, hgk1, hgprev, sub_self, mul_zero, add_zero]
    split_ifs <;> rfl

private lemma ex1_traj_mem_Icc {N : ℕ} {T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ)
    (hNμ : ((N - 1 : ℕ) : ℝ) * μ ≤ 1) {t : ℝ} (ht : 0 ≤ t) (j : Fin N) :
    example1Traj N T μ t j ∈ Icc (0 : ℝ) 1 := by
  have hbw : ∀ i, 0 ≤ example1Traj N T μ 0 i := by
    intro i; by_cases hi : i.val = 0
    · simp [example1Traj_def, hi]
    · have heq := ex1_traj_at_mul_T hT hμ hNμ 0 i
      rw [Nat.cast_zero, zero_mul] at heq; rw [heq]
      cases h : i.val with
      | zero => exact (hi h).elim
      | succ m => simp
  have hbw1 : ∀ i, example1Traj N T μ 0 i ≤ 1 := by
    intro i; by_cases hi : i.val = 0
    · simp [example1Traj_def, hi]
    · have heq := ex1_traj_at_mul_T hT hμ hNμ 0 i
      rw [Nat.cast_zero, zero_mul] at heq; rw [heq]
      cases h : i.val with
      | zero => exact (hi h).elim
      | succ m => simp
  rcases lt_or_ge N 2 with hN2 | hN2
  · have hj0 : j.val = 0 := by omega
    simp [example1Traj_def, hj0]
  · have hsol := example1Traj_isScalarUnitLinearSol hT hμ hNμ
    exact ⟨scalar_lower_bound_preserved (by omega) hsol hbw ht j,
      scalar_upper_bound_preserved (by omega) hsol hbw1 ht j⟩

/-- Zero diameter reduction over the first $d^* - 1 = N - 2$ periods: for `3 ≤ N` and all
`t ∈ [0, (N - 2) T]`, the last agent stays at `1` and the oscillation
`max_{i, j} |x_i(t) - x_j(t)| = 1 = max_{i, j} |x_i(0) - x_j(0)|`. -/
theorem example1Traj_diam_before_delay {N : ℕ} (hN : 3 ≤ N) {T μ : ℝ} (hT : 0 < T)
    (hμ : 0 < μ) (hNμ : ((N - 1 : ℕ) : ℝ) * μ ≤ 1) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ ((N - 2 : ℕ) : ℝ) * T) :
    stateDiam (fun i : Fin N ↦ EuclideanSpace.single (0 : Fin 1) (example1Traj N T μ t i)) = 1 ∧
      stateDiam (fun i : Fin N ↦ EuclideanSpace.single (0 : Fin 1) (example1Traj N T μ t i)) =
        stateDiam (fun i : Fin N ↦ EuclideanSpace.single (0 : Fin 1) (example1Traj N T μ 0 i)) := by
  have hdiam_eq : ∀ s ≥ 0, (∃ j : Fin N, example1Traj N T μ s j = 1) →
      stateDiam (fun i : Fin N ↦ EuclideanSpace.single (0 : Fin 1) (example1Traj N T μ s i)) =
        1 := by
    intro s hs ⟨j, hj1⟩
    refine le_antisymm ?_ ?_
    · rw [stateDiam_le_iff (by omega)]
      intro p q
      have hp := ex1_traj_mem_Icc hT hμ hNμ hs p
      have hq := ex1_traj_mem_Icc hT hμ hNμ hs q
      have hnorm : ‖EuclideanSpace.single (0 : Fin 1) (example1Traj N T μ s p) -
          EuclideanSpace.single (0 : Fin 1) (example1Traj N T μ s q)‖ =
          |example1Traj N T μ s p - example1Traj N T μ s q| := by
        rw [← PiLp.single_sub]; simp [PiLp.norm_single, Real.norm_eq_abs]
      rw [hnorm]; exact abs_le.mpr ⟨by linarith [hp.1, hq.2], by linarith [hp.2, hq.1]⟩
    · have hle := norm_sub_le_stateDiam
        (fun i : Fin N ↦ EuclideanSpace.single (0 : Fin 1) (example1Traj N T μ s i))
        j ⟨0, by omega⟩
      have hnorm : ‖EuclideanSpace.single (0 : Fin 1) (example1Traj N T μ s j) -
          EuclideanSpace.single (0 : Fin 1) (example1Traj N T μ s ⟨0, by omega⟩)‖ = 1 := by
        rw [hj1, example1Traj_agent_zero (by omega), ← PiLp.single_sub, sub_zero]
        simp [PiLp.norm_single]
      linarith
  have ht_last : example1Traj N T μ t ⟨N - 1, by omega⟩ = 1 :=
    example1Traj_eq_one_before_delay hT hμ hNμ ⟨N - 1, by omega⟩ (by simp; omega) ht0
      (by simpa [Nat.sub_sub] using ht)
  have h0_last : example1Traj N T μ 0 ⟨N - 1, by omega⟩ = 1 :=
    (example1Traj_initial hT hμ hNμ ⟨N - 1, by omega⟩).trans
      (by simp [show N - 1 ≠ 0 by omega])
  have h1 := hdiam_eq t ht0 ⟨⟨N - 1, by omega⟩, ht_last⟩
  exact ⟨h1, h1.trans (hdiam_eq 0 le_rfl ⟨⟨N - 1, by omega⟩, h0_last⟩).symm⟩

/-- Exact formula and strict positivity of $1 - x_{N-1}((N - 1)T) = (1 - e^{-\mu T / N})^{N - 1}$
at the delay horizon $d^* T = (N - 1) T$. -/
theorem example1Traj_one_sub_at_delay {N : ℕ} (hN : 2 ≤ N) {T μ : ℝ} (hT : 0 < T)
    (hμ : 0 < μ) (hNμ : ((N - 1 : ℕ) : ℝ) * μ ≤ 1) :
    1 - example1Traj N T μ (((N - 1 : ℕ) : ℝ) * T) ⟨N - 1, by omega⟩ =
      (1 - Real.exp (-(μ * T / (N : ℝ)))) ^ (N - 1) ∧
    0 < 1 - example1Traj N T μ (((N - 1 : ℕ) : ℝ) * T) ⟨N - 1, by omega⟩ := by
  have hgrid_delay : ∀ m : ℕ, m < N →
      1 - example1Grid N T μ m m = (1 - Real.exp (-(μ * T / (N : ℝ)))) ^ m := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hconst : example1Grid N T μ (m + 1) m = 1 :=
        ex1_grid_eq_one_of_le N T μ m m le_rfl
      rw [example1Grid_succ_succ, hconst]
      have hexp_eq :
          1 - (example1Grid N T μ m m +
            Real.exp (-(μ * T / (N : ℝ))) * (1 - example1Grid N T μ m m)) =
            (1 - Real.exp (-(μ * T / (N : ℝ)))) * (1 - example1Grid N T μ m m) := by ring
      rw [hexp_eq, ih (by omega), pow_succ']
  have heq : 1 - example1Traj N T μ (((N - 1 : ℕ) : ℝ) * T) ⟨N - 1, by omega⟩ =
      (1 - Real.exp (-(μ * T / (N : ℝ)))) ^ (N - 1) := by
    rw [ex1_traj_at_mul_T hT hμ hNμ (N - 1) ⟨N - 1, by omega⟩]
    exact hgrid_delay (N - 1) (by omega)
  have hpos : 0 < 1 - Real.exp (-(μ * T / (N : ℝ))) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    linarith [Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos (mul_pos hμ hT) hNpos))]
  exact ⟨heq, heq ▸ pow_pos hpos (N - 1)⟩

/-- Active-window scaling witness: for $N = 3, T = 1, \mu = 1/3$, the unscaled interval
$[T - 2\mu - 1, T - \mu] = [-2/3, 2/3]$ restricted to $[0, T] = [0, 1]$ has average weight
$2/3 \neq \mu$. -/
theorem example1_paper_window_discrepancy :
    let T : ℝ := 1
    let μ : ℝ := 1 / 3
    let i : ℕ := 2
    (1 / T) * ∫ s in (0 : ℝ)..T,
      (Icc (T - (i : ℝ) * μ - 1) (T - ((i - 1 : ℕ) : ℝ) * μ)).indicator
        (fun _ ↦ (1 : ℝ)) s ≠ μ := by
  dsimp only
  have hIcc : Icc ((1 : ℝ) - ((2 : ℕ) : ℝ) * (1 / 3) - 1)
      (1 - ((2 - 1 : ℕ) : ℝ) * (1 / 3)) = Icc (-2 / 3 : ℝ) (2 / 3) := by norm_num
  have hsplit : (∫ s in (0 : ℝ)..1,
      (Icc ((1 : ℝ) - ((2 : ℕ) : ℝ) * (1 / 3) - 1)
        (1 - ((2 - 1 : ℕ) : ℝ) * (1 / 3))).indicator (fun _ ↦ (1 : ℝ)) s) = 2 / 3 := by
    rw [hIcc, intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
      setIntegral_indicator measurableSet_Icc]
    have hinter : Icc (0 : ℝ) 1 ∩ Icc (-2 / 3 : ℝ) (2 / 3) = Icc 0 (2 / 3) := by
      ext x; simp only [mem_inter_iff, mem_Icc]
      exact ⟨fun h ↦ ⟨h.1.1, h.2.2⟩, fun h ↦ ⟨⟨h.1, by linarith [h.2]⟩, ⟨by linarith [h.1], h.2⟩⟩⟩
    rw [hinter, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  rw [hsplit]; norm_num

/-- Rate-normalization witness: for $N = 3, T = 1, \mu = 1/2$, the unique `IsScalarUnitLinearSol`
with `example1Weights 3 1 (1/2)` and initial state `(0, 1, 1)` satisfies
`x 1 1 = Real.exp (-1 / 6) ≠ Real.exp (-1 / 2)`. -/
theorem example1_paper_unnormalized_rate_discrepancy :
    ∃ x : ℝ → Fin 3 → ℝ,
      IsScalarUnitLinearSol (example1Weights 3 1 (1 / 2)) x ∧
      x 0 = (![0, 1, 1] : Fin 3 → ℝ) ∧
      x 1 ⟨1, by omega⟩ = Real.exp (-1 / 6) ∧
      x 1 ⟨1, by omega⟩ ≠ Real.exp (-1 / 2) := by
  refine ⟨example1Traj 3 1 (1 / 2),
    example1Traj_isScalarUnitLinearSol (N := 3) (T := 1) (μ := 1 / 2)
      one_pos (by norm_num) (by norm_num),
    ?_, ?_, ?_⟩
  · ext i
    have hinit0 := example1Traj_initial (N := 3) (T := 1) (μ := 1 / 2)
      one_pos (by norm_num) (by norm_num) i
    fin_cases i
    · simpa using hinit0
    · simpa using hinit0
    · simpa using hinit0
  · have h1 := example1Traj_agent_one_period (N := 3) (T := 1) (μ := 1 / 2)
      (by norm_num) one_pos (by norm_num) (by norm_num) 1
    simpa [one_mul, Nat.cast_one] using h1.trans (by congr 1; norm_num)
  · have h1 := example1Traj_agent_one_period (N := 3) (T := 1) (μ := 1 / 2)
      (by norm_num) one_pos (by norm_num) (by norm_num) 1
    have hval : example1Traj 3 1 (1 / 2) 1 ⟨1, by omega⟩ = Real.exp (-1 / 6) := by
      simpa [one_mul, Nat.cast_one] using h1.trans (by congr 1; norm_num)
    rw [hval]; intro heq; have hinj := Real.exp_injective heq; norm_num at hinj

end Example1

end Papers.arxiv_2510_11334

