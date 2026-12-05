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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2510_11334.Barrier
public import Papers.arxiv_2510_11334.Defs
public import Papers.arxiv_2510_11334.Examples
public import Papers.arxiv_2510_11334.Flocking
public import Papers.arxiv_2510_11334.WellPosedness

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity

/-!
# Second-Order Cucker–Smale Line Example

This module formalizes Example 2 (`\label{ex-2}`, lines 1036–1129) of Section 5 of Ancona,
Bentaibi, and Rossi (`arXiv:2510.11334`) under standard Lean axioms.

## Main declarations

* `example2Digraph`, `example2Weights`, `example2_connGraph_eq`,
  `example2_unique_globallyReachable`, `example2_nodeDist`, `example2_graphLength`: second-order
  Cucker–Smale interaction digraph (`example2Digraph`) and $T$-periodic connection weights
  (`example2Weights`), with unique globally reachable node `0` and graph length $d^* = N - 1$.
* `example2_agent_zero_stationary`, `example2_order_preserved`,
  `example2_order_preserved_canonical`: stationarity of agent `0` and preservation of index
  ordering $x_i(t) \le x_j(t)$ and $v_i(t) \le v_j(t)$ for all $t \ge 0$ when $i \le j$.
* `example2_cuckerSmale_alignment`, `example2_cuckerSmale_flocking`: end-to-end alignment
  ($0 \le \beta \le \frac{1}{2(N - 1)}$) and flocking ($0 \le \beta < \frac{1}{2(N - 1)}$) for the
  second-order Cucker–Smale system with `example2Weights`.

## Source correspondence

* `PE1st2ndArxiv.tex` (`arXiv:2510.11334`, Section 5):
  * Example `\label{ex-2}` and Figure `\label{f-CSgraph}` (lines 1036–1129): `example2Digraph`,
    `example2Weights`, `example2_connGraph_eq`, `example2_unique_globallyReachable`,
    `example2_nodeDist`, `example2_graphLength`, `example2_agent_zero_stationary`,
    `example2_order_preserved`, `example2_order_preserved_canonical`,
    `example2_cuckerSmale_alignment`, `example2_cuckerSmale_flocking`.

## Formalization notes

* In Example 2 (line 1043), the text writes $M_{i, i+1}$ where Figure 2, path description
  $N \to \dots \to 1$ (line 1049), and $M_{1j} \equiv 0$ (line 1113) specify the leftward chain
  $M_{i, i-1}$. In Eq. (44) (line 1044), the active interval $[T - i\mu - 1, T - (i-1)\mu]$ omits
  the period scaling $T$ and writes $-1$ instead of $-\mu T$ (cf.
  `example1_paper_window_discrepancy`).
-/

@[expose] public section

open Filter Function MeasureTheory Relation Set
open scoped NNReal Topology

namespace Papers.arxiv_2510_11334

/-! ### Example 2: second-order Cucker–Smale system on the line -/

section Example2

/-- Asymmetric chain-and-forward interaction digraph on `Fin N`: `i → j` holds iff either
`1 ≤ i.val ∧ j.val + 1 = i.val` (leftward chain $N - 1 \to \dots \to 0$) or
`1 ≤ i.val ∧ i.val < j.val` (constant rightward couplings from every node $i \ge 1$ to $j > i$).
Node `0` has no outgoing edges. -/
def example2Digraph (N : ℕ) : Digraph (Fin N) where
  Adj i j := (1 ≤ i.val ∧ j.val + 1 = i.val) ∨ (1 ≤ i.val ∧ i.val < j.val)

/-- Definitional unfolding of `example2Digraph`. -/
theorem example2Digraph_def (N : ℕ) :
    example2Digraph N =
      { Adj := fun i j ↦ (1 ≤ i.val ∧ j.val + 1 = i.val) ∨ (1 ≤ i.val ∧ i.val < j.val) } :=
  rfl

/-- Adjacency characterization for `example2Digraph`. -/
@[simp, grind =]
theorem example2Digraph_adj (N : ℕ) (i j : Fin N) :
    (example2Digraph N).Adj i j ↔
      (1 ≤ i.val ∧ j.val + 1 = i.val) ∨ (1 ≤ i.val ∧ i.val < j.val) :=
  Iff.rfl

/-- $T$-periodic connection weights $M_{ij}(t)$ on `example2Digraph`: constant `1` on rightward
links `1 ≤ i < j`, `example1Weights N T μ i j t` on leftward chain links `j + 1 = i`, and `0`
elsewhere (in particular `M_{0, j} ≡ 0`). -/
noncomputable def example2Weights (N : ℕ) (T μ : ℝ) (i j : Fin N) (t : ℝ) : ℝ :=
  if 1 ≤ i.val ∧ i.val < j.val then 1
  else if 1 ≤ i.val ∧ j.val + 1 = i.val then example1Weights N T μ i j t
  else 0

/-- Definitional unfolding of `example2Weights`. -/
theorem example2Weights_def (N : ℕ) (T μ : ℝ) (i j : Fin N) (t : ℝ) :
    example2Weights N T μ i j t =
      if 1 ≤ i.val ∧ i.val < j.val then 1
      else if 1 ≤ i.val ∧ j.val + 1 = i.val then example1Weights N T μ i j t
      else 0 := rfl

/-- Boundedness and measurability (`IsBoundedWeights`) for `example2Weights`. -/
theorem isBoundedWeights_example2Weights {N : ℕ} {T μ : ℝ} :
    IsBoundedWeights (example2Weights N T μ) := by
  intro i j
  constructor
  · by_cases h1 : 1 ≤ i.val ∧ i.val < j.val
    · have hfun : example2Weights N T μ i j = fun _ ↦ (1 : ℝ) := by
        ext s; simp [example2Weights_def, h1]
      rw [hfun]; exact aestronglyMeasurable_const
    · by_cases h2 : 1 ≤ i.val ∧ j.val + 1 = i.val
      · have hfun : example2Weights N T μ i j = example1Weights N T μ i j := by
          ext s; rw [example2Weights_def]; split_ifs
          · rfl
        rw [hfun]; exact (isBoundedWeights_example1Weights i j).1
      · have hfun : example2Weights N T μ i j = fun _ ↦ (0 : ℝ) := by
          ext s; rw [example2Weights_def]; split_ifs
          · rfl
        rw [hfun]; exact aestronglyMeasurable_const
  · intro t ht
    rw [example2Weights_def]
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact (isBoundedWeights_example1Weights i j).2 t ht
    · exact ⟨le_rfl, zero_le_one⟩

/-- Exact $(T, \mu)$-connectivity graph of `example2Weights`: for $0 < T$, $0 < \mu$, and
$(N - 1)\mu \le 1$, `connGraph (example2Weights N T μ) T μ t = example2Digraph N` for every
$t \in \mathbb{R}$. -/
theorem example2_connGraph_eq {N : ℕ} (hN : 2 ≤ N) {T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ)
    (hNμ : ((N - 1 : ℕ) : ℝ) * μ ≤ 1) (t : ℝ) :
    connGraph (example2Weights N T μ) T μ t = example2Digraph N := by
  have hμ1 : μ ≤ 1 := by
    have hN1 : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N - 1)
    calc μ = 1 * μ := (one_mul μ).symm
      _ ≤ ((N - 1 : ℕ) : ℝ) * μ := mul_le_mul_of_nonneg_right hN1 hμ.le
      _ ≤ 1 := hNμ
  have hconn1 := example1_connGraph_eq (N := N) hT hμ hNμ t
  ext i j
  rw [connGraph_adj, example2Digraph_adj]
  by_cases h1 : 1 ≤ i.val ∧ i.val < j.val
  · have hrhs : ((1 ≤ i.val ∧ j.val + 1 = i.val) ∨ (1 ≤ i.val ∧ i.val < j.val)) ↔ True :=
      iff_true_intro (Or.inr h1)
    rw [hrhs, iff_true]
    have hfun : example2Weights N T μ i j = fun _ ↦ (1 : ℝ) := by
      ext s; simp [example2Weights_def, h1]
    rw [hfun, intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, mul_one,
      show (1 / T) * T = 1 by field_simp [hT.ne']]
    exact hμ1
  · by_cases h2 : 1 ≤ i.val ∧ j.val + 1 = i.val
    · have hrhs : ((1 ≤ i.val ∧ j.val + 1 = i.val) ∨ (1 ≤ i.val ∧ i.val < j.val)) ↔ True :=
        iff_true_intro (Or.inl h2)
      rw [hrhs, iff_true]
      have hfun : example2Weights N T μ i j = example1Weights N T μ i j := by
        ext s; rw [example2Weights_def]; split_ifs
        · rfl
      rw [hfun]
      have hadj1 : (example1ChainDigraph N).Adj i j := h2.2
      rw [← hconn1, connGraph_adj] at hadj1; exact hadj1
    · have hfalse : ¬((1 ≤ i.val ∧ j.val + 1 = i.val) ∨ (1 ≤ i.val ∧ i.val < j.val)) := by
        rintro (h | h) <;> contradiction
      simp only [hfalse, iff_false]
      have hfun : example2Weights N T μ i j = fun _ ↦ (0 : ℝ) := by
        ext s; rw [example2Weights_def]; split_ifs
        · rfl
      rw [hfun, intervalIntegral.integral_zero, mul_zero]; exact not_le_of_gt hμ

private lemma ex2_chain_le_digraph (N : ℕ) :
    example1ChainDigraph N ≤ example2Digraph N := fun _ _ hij ↦ by
  rw [example1ChainDigraph_adj] at hij; rw [example2Digraph_adj]; exact Or.inl ⟨by omega, hij⟩

/-- Node `⟨0, _⟩` is the unique globally reachable vertex of `example2Digraph N` (for `1 ≤ N`). -/
theorem example2_unique_globallyReachable {N : ℕ} (hN : 1 ≤ N) (I : Fin N) :
    IsGloballyReachable (example2Digraph N) I ↔ I = ⟨0, hN⟩ := by
  constructor
  · intro hI
    have hbot : ∀ {b : Fin N}, ReflTransGen (example2Digraph N).Adj ⟨0, hN⟩ b → b = ⟨0, hN⟩ := by
      intro b hb; induction hb with
      | refl => rfl
      | tail _ hstep ih =>
        subst ih; rw [example2Digraph_adj] at hstep
        rcases hstep with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
    exact hbot (hI ⟨0, hN⟩)
  · rintro rfl
    exact ((example1_unique_globallyReachable hN ⟨0, hN⟩).mpr rfl).mono (ex2_chain_le_digraph N)

private lemma ex2_walk_val_le {N : ℕ} {u : Fin N} :
    ∀ {v : Fin N} (p : TauCeti.ArrowWalk (example2Digraph N).AdjHom u v),
      u.val ≤ v.val + p.length
  | _, @Quiver.Path.nil _ .(_) _ => le_rfl
  | c, @Quiver.Path.cons _ .(_) _ b _ q hadj => by
    have ih := ex2_walk_val_le q
    have hadj' : (example2Digraph N).Adj b c := hadj.down
    rw [example2Digraph_adj] at hadj'
    change u.val ≤ c.val + (TauCeti.ArrowWalk.length q + 1)
    rcases hadj' with ⟨_, hleft⟩ | ⟨_, hright⟩ <;> omega

/-- Directed distance from `i` to `⟨0, _⟩` in `example2Digraph N` equals `i.val`. -/
theorem example2_nodeDist {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    nodeDist (example2Digraph N) i ⟨0, hN⟩ = i.val := by
  have hreach1 := (example1_unique_globallyReachable hN ⟨0, hN⟩).mpr rfl
  have hreach2 := (example2_unique_globallyReachable hN ⟨0, hN⟩).mpr rfl
  refine le_antisymm ?_ ?_
  · exact (nodeDist_anti (ex2_chain_le_digraph N) hreach1 i).trans_eq (example1_nodeDist hN i)
  · rw [nodeDist_def]
    obtain ⟨p, -, hp⟩ := Digraph.exists_isPath_length_eq_of_edist_eq_coe
      (natCast_dist_eq_edist_of_isGloballyReachable hreach2 i).symm
    simpa [hp] using ex2_walk_val_le p

/-- Graph length of `example2Digraph N` to node `⟨0, _⟩` is `N - 1` (for `1 ≤ N`). -/
theorem example2_graphLength {N : ℕ} (hN : 1 ≤ N) :
    graphLength (example2Digraph N) ⟨0, hN⟩ = N - 1 := by
  refine le_antisymm ?_ ?_
  · rw [graphLength_le_iff]; intro i; rw [example2_nodeDist hN i]; omega
  · have hmem := nodeDist_le_graphLength (example2Digraph N) ⟨0, hN⟩ ⟨N - 1, by omega⟩
    rwa [example2_nodeDist hN] at hmem

/-- Agent `0` remains stationary at `(0, 0)` under `example2Weights` whenever `x 0 ⟨0, _⟩ = 0`
and `v 0 ⟨0, _⟩ = 0`. -/
theorem example2_agent_zero_stationary {N d : ℕ} (hN : 1 ≤ N) {T μ : ℝ}
    {phi : ℝ → ℝ} (hphi : IsCuckerSmaleKernel phi)
    {x v : ℝ → Fin N → Euc d}
    (hsol : IsSecondOrderSol phi (example2Weights N T μ) x v)
    (hx0 : x 0 ⟨0, hN⟩ = 0) (hv0 : v 0 ⟨0, hN⟩ = 0) :
    ∀ t ≥ 0, x t ⟨0, hN⟩ = 0 ∧ v t ⟨0, hN⟩ = 0 := by
  have hint := (isSecondOrderSol_iff_integral isBoundedWeights_example2Weights
    hphi.continuousOn x v).mp hsol
  intro t ht
  have hv_zero : ∀ s ≥ 0, v s ⟨0, hN⟩ = 0 := by
    intro s hs
    have hveq := (hint.2 s hs ⟨0, hN⟩).2
    have hzero_rhs (τ : ℝ) :
        secondOrderVelRHS phi (example2Weights N T μ) τ (x τ) (v τ) ⟨0, hN⟩ = 0 := by
      rw [secondOrderVelRHS_def]
      have hsum0 : (∑ j : Fin N, (example2Weights N T μ ⟨0, hN⟩ j τ *
          phi ‖x τ ⟨0, hN⟩ - x τ j‖) • (v τ j - v τ ⟨0, hN⟩)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [show example2Weights N T μ ⟨0, hN⟩ j τ = 0 by simp [example2Weights_def],
            zero_mul, zero_smul]
      rw [hsum0, smul_zero]
    simpa [hzero_rhs, hv0] using hveq
  refine ⟨?_, hv_zero t ht⟩
  have hxeq := (hint.2 t ht ⟨0, hN⟩).1
  have hint0 : (∫ s in (0 : ℝ)..t, v s ⟨0, hN⟩) = 0 := by
    have hcongr : ∫ s in (0 : ℝ)..t, v s ⟨0, hN⟩ = ∫ _ in (0 : ℝ)..t, (0 : Euc d) :=
      intervalIntegral.integral_congr fun s hs ↦ hv_zero s ((uIcc_of_le ht ▸ hs).1)
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hxeq, hx0, hint0, add_zero]

private lemma ex2_sum_seg_le {N : ℕ} (z : Fin N → ℝ) (a b : Fin N) (hab : a.val ≤ b.val) :
    z a - z b ≤
      ∑ p : Fin (N - 1), max (0 : ℝ) (z ⟨p.val, by omega⟩ - z ⟨p.val + 1, by omega⟩) := by
  suffices hrec : ∀ d : ℕ, ∀ (u : Fin N) (hu : u.val + d < N),
      z u - z ⟨u.val + d, hu⟩ ≤
        ∑ p ∈ Finset.univ.filter (fun q : Fin (N - 1) ↦ u.val ≤ q.val ∧ q.val < u.val + d),
          max (0 : ℝ) (z ⟨p.val, by omega⟩ - z ⟨p.val + 1, by omega⟩) by
    have haN : a.val + (b.val - a.val) < N := by omega
    have hd := hrec (b.val - a.val) a haN
    have hbeq : (⟨a.val + (b.val - a.val), haN⟩ : Fin N) = b := by ext; dsimp; omega
    rw [hbeq] at hd
    exact hd.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun p _ _ ↦ le_max_left (0 : ℝ) _)
  intro d; induction d with
  | zero =>
    intro u hu
    have hueq : (⟨u.val + 0, hu⟩ : Fin N) = u := by ext; simp
    rw [hueq, sub_self]; exact Finset.sum_nonneg fun p _ ↦ le_max_left (0 : ℝ) _
  | succ d ih =>
    intro u hu
    have hprev := ih u (by omega)
    let q₀ : Fin (N - 1) := ⟨u.val + d, by omega⟩
    have hsplit : Finset.univ.filter
        (fun q : Fin (N - 1) ↦ u.val ≤ q.val ∧ q.val < u.val + (d + 1)) =
        insert q₀ (Finset.univ.filter
          (fun q : Fin (N - 1) ↦ u.val ≤ q.val ∧ q.val < u.val + d)) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, q₀]; omega
    have hnot : q₀ ∉ Finset.univ.filter
        (fun q : Fin (N - 1) ↦ u.val ≤ q.val ∧ q.val < u.val + d) := by simp [q₀]
    rw [hsplit, Finset.sum_insert hnot]
    have hstep : z ⟨u.val + d, by omega⟩ - z ⟨u.val + (d + 1), hu⟩ ≤
        max (0 : ℝ) (z ⟨q₀.val, by omega⟩ - z ⟨q₀.val + 1, by omega⟩) :=
      le_max_right (0 : ℝ) _
    linarith

private lemma ex2_order_telescoping {N : ℕ} (z : Fin N → ℝ) (i k : Fin N)
    (hi : i.val + 1 < k.val) :
    |z k - z ⟨i.val + 1, by omega⟩| - |z k - z i| ≤
      ∑ m : Fin (N - 1), max (0 : ℝ) (z ⟨m.val, by omega⟩ - z ⟨m.val + 1, by omega⟩) := by
  let i1 : Fin N := ⟨i.val + 1, by omega⟩
  rcases le_or_gt (z i1) (z k) with h1 | h1
  · have hdiff : |z k - z i1| - |z k - z i| ≤ z i - z i1 := by
      rcases le_or_gt (z i) (z k) with h2 | h2
      · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr h2)]; linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_neg (sub_neg.mpr h2)]; linarith
    exact hdiff.trans (ex2_sum_seg_le z i i1 (by change i.val ≤ i.val + 1; omega))
  · have hdiff : |z k - z i1| - |z k - z i| ≤ z i1 - z k := by
      rw [abs_of_neg (sub_neg.mpr h1)]
      linarith [abs_nonneg (z k - z i)]
    exact hdiff.trans (ex2_sum_seg_le z i1 k (by change i.val + 1 ≤ k.val; omega))


private lemma ex2_euc1_norm_sub (a b : Euc 1) : ‖a - b‖ = |a 0 - b 0| := by
  rw [PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]

private lemma ex2_euc1_coord_hasDerivAt {f : ℝ → Euc 1} {f' : Euc 1} {t : ℝ}
    (hf : HasDerivAt f f' t) : HasDerivAt (fun s ↦ f s 0) (f' 0) t := by
  let p0 : Euc 1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  exact p0.hasFDerivAt.comp_hasDerivAt t hf

private lemma ex2_euc1_coord_ac {f : ℝ → Euc 1} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun s ↦ f s 0) a b := by
  let p0 : Euc 1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  exact p0.lipschitzWith.comp_absolutelyContinuousOnInterval hf

private lemma ex2_order_per_k {N : ℕ} {T μ : ℝ} {phi : ℝ → ℝ}
    (hbw : IsBoundedWeights (example2Weights N T μ)) (hphi : IsCuckerSmaleKernel phi)
    {Kphi : NNReal} (hKphi : LipschitzOnWith Kphi phi (Ici 0))
    {x v : ℝ → Fin N → Euc 1} {s V : ℝ} (hs0 : 0 ≤ s) (hV0 : 0 ≤ V)
    (hV_bnd : ∀ r : Fin N, |v s r 0| ≤ V)
    (m : Fin (N - 1)) (hdv_pos : 0 < v s ⟨m.val, by omega⟩ 0 - v s ⟨m.val + 1, by omega⟩ 0)
    (k : Fin N) :
    let i : Fin N := ⟨m.val, by omega⟩
    let i1 : Fin N := ⟨m.val + 1, by omega⟩
    let Px : ℝ := ∑ p : Fin (N - 1),
      max 0 (x s ⟨p.val, by omega⟩ 0 - x s ⟨p.val + 1, by omega⟩ 0)
    let Pv : ℝ := ∑ p : Fin (N - 1),
      max 0 (v s ⟨p.val, by omega⟩ 0 - v s ⟨p.val + 1, by omega⟩ 0)
    example2Weights N T μ i k s * phi ‖x s i - x s k‖ * (v s k 0 - v s i 0) -
        example2Weights N T μ i1 k s * phi ‖x s i1 - x s k‖ * (v s k 0 - v s i1 0) ≤
      2 * (Kphi : ℝ) * (2 * V) * Px + phi 0 * Pv := by
  intro i i1 Px Pv
  have hphi0_le : ∀ r ≥ 0, phi r ≤ phi 0 := fun r hr ↦ hphi.phi_le_zero_val hr
  have hphi_i : 0 ≤ phi ‖x s i - x s k‖ := (hphi.2.1 _ (norm_nonneg _)).le
  have hphi_i1 : 0 ≤ phi ‖x s i1 - x s k‖ := (hphi.2.1 _ (norm_nonneg _)).le
  have hwi0 : 0 ≤ example2Weights N T μ i k s := hbw.nonneg i k hs0
  have hwi1 : 0 ≤ example2Weights N T μ i1 k s := hbw.nonneg i1 k hs0
  have hwi_le : example2Weights N T μ i k s ≤ 1 := hbw.le_one i k hs0
  have hphi_le0 : phi ‖x s i - x s k‖ ≤ phi 0 := hphi0_le _ (norm_nonneg _)
  have hphi1_le0 : phi ‖x s i1 - x s k‖ ≤ phi 0 := hphi0_le _ (norm_nonneg _)
  have hPx0 : 0 ≤ Px := Finset.sum_nonneg fun p _ ↦ le_max_left 0 _
  have hPv0 : 0 ≤ Pv := Finset.sum_nonneg fun p _ ↦ le_max_left 0 _
  have hphi0_nn : 0 ≤ phi 0 := (hphi.2.1 0 le_rfl).le
  have hnn_rhs : 0 ≤ 2 * (Kphi : ℝ) * (2 * V) * Px + phi 0 * Pv := by positivity
  have hlip_phi (a b : Fin N) :
      |phi ‖x s a - x s k‖ - phi ‖x s b - x s k‖| ≤
        (Kphi : ℝ) * |‖x s a - x s k‖ - ‖x s b - x s k‖| := by
    simpa [Real.dist_eq] using hKphi.dist_le_mul ‖x s a - x s k‖ (norm_nonneg _)
      ‖x s b - x s k‖ (norm_nonneg _)
  have hi_val : i.val = m.val := rfl
  have hi1_val : i1.val = m.val + 1 := rfl
  rcases lt_trichotomy k.val i.val with hlt_i | heq_i | hgt_i
  · rcases lt_or_eq_of_le (show k.val + 1 ≤ i.val from hlt_i) with hlt_p | heq_p
    · have hwi0' : example2Weights N T μ i k s = 0 := by
        rw [example2Weights_def]; split_ifs with ha hb <;> first | omega | rfl
      have hwi1' : example2Weights N T μ i1 k s = 0 := by
        rw [example2Weights_def]; split_ifs with ha hb
        · rw [hi1_val] at ha; omega
        · rw [hi1_val] at hb; omega
        · rfl
      rw [hwi0', hwi1']; simp only [zero_mul, sub_self]; exact hnn_rhs
    · have hwi1' : example2Weights N T μ i1 k s = 0 := by
        rw [example2Weights_def]; split_ifs with ha hb
        · rw [hi1_val] at ha; omega
        · rw [hi1_val] at hb; omega
        · rfl
      rw [hwi1']; simp only [zero_mul, sub_zero]
      have hvk_sub : v s k 0 - v s i 0 ≤ Pv := ex2_sum_seg_le (fun r ↦ v s r 0) k i hlt_i.le
      have hcoeff_le : example2Weights N T μ i k s * phi ‖x s i - x s k‖ ≤ phi 0 :=
        (mul_le_mul hwi_le hphi_le0 hphi_i zero_le_one).trans_eq (one_mul _)
      calc example2Weights N T μ i k s * phi ‖x s i - x s k‖ * (v s k 0 - v s i 0)
        _ ≤ (example2Weights N T μ i k s * phi ‖x s i - x s k‖) * Pv :=
            mul_le_mul_of_nonneg_left hvk_sub (mul_nonneg hwi0 hphi_i)
        _ ≤ phi 0 * Pv := mul_le_mul_of_nonneg_right hcoeff_le hPv0
        _ ≤ 2 * (Kphi : ℝ) * (2 * V) * Px + phi 0 * Pv := by
            linarith [mul_nonneg Kphi.coe_nonneg (mul_nonneg hV0 hPx0)]
  · have hki : k = i := Fin.ext heq_i
    subst hki; simp only [sub_self, mul_zero, zero_sub]
    have hnonpos : -(example2Weights N T μ i1 i s * phi ‖x s i1 - x s i‖ *
        (v s i 0 - v s i1 0)) ≤ 0 := by
      linarith [mul_nonneg (mul_nonneg hwi1 hphi_i1) hdv_pos.le]
    exact hnonpos.trans hnn_rhs
  · by_cases heq_i1 : k.val = i1.val
    · have hk_eq : k = i1 := Fin.ext heq_i1
      subst hk_eq; simp only [sub_self, mul_zero, sub_zero]
      exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hwi0 hphi_i) (by linarith)).trans hnn_rhs
    · have hk_gt : i1.val < k.val := by
        rw [hi1_val]; rw [hi_val] at hgt_i; rw [hi1_val] at heq_i1; omega
      have hwi1_one : example2Weights N T μ i1 k s = 1 := by
        have hc1 : 1 ≤ i1.val ∧ i1.val < k.val := ⟨by rw [hi1_val]; omega, hk_gt⟩
        rw [example2Weights_def]; exact ite_eq_left_iff.mpr fun hn ↦ (hn hc1).elim
      by_cases hi0 : i.val = 0
      · have hwi0' : example2Weights N T μ i k s = 0 := by
          rw [example2Weights_def, hi0]; simp
        rw [hwi0', hwi1_one, zero_mul, zero_mul, zero_sub, one_mul]
        have hvk_sub : v s i1 0 - v s k 0 ≤ Pv := ex2_sum_seg_le (fun r ↦ v s r 0) i1 k hk_gt.le
        calc -(phi ‖x s i1 - x s k‖ * (v s k 0 - v s i1 0))
          _ = phi ‖x s i1 - x s k‖ * (v s i1 0 - v s k 0) := by ring
          _ ≤ phi ‖x s i1 - x s k‖ * Pv := mul_le_mul_of_nonneg_left hvk_sub hphi_i1
          _ ≤ phi 0 * Pv := mul_le_mul_of_nonneg_right hphi1_le0 hPv0
          _ ≤ 2 * (Kphi : ℝ) * (2 * V) * Px + phi 0 * Pv := by
              linarith [mul_nonneg Kphi.coe_nonneg (mul_nonneg hV0 hPx0)]
      · have hwi_one : example2Weights N T μ i k s = 1 := by
          have hc1 : 1 ≤ i.val ∧ i.val < k.val := ⟨Nat.pos_of_ne_zero hi0, hgt_i⟩
          rw [example2Weights_def]; exact ite_eq_left_iff.mpr fun hn ↦ (hn hc1).elim
        rw [hwi_one, hwi1_one, one_mul, one_mul]
        have hsplit_term :
            phi ‖x s i - x s k‖ * (v s k 0 - v s i 0) -
              phi ‖x s i1 - x s k‖ * (v s k 0 - v s i1 0) =
            phi ‖x s i - x s k‖ * (v s i1 0 - v s i 0) +
              (phi ‖x s i - x s k‖ - phi ‖x s i1 - x s k‖) * (v s k 0 - v s i1 0) := by ring
        rw [hsplit_term]
        have hfirst_nonpos : phi ‖x s i - x s k‖ * (v s i1 0 - v s i 0) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hphi_i (by linarith)
        have hsecond_le : (phi ‖x s i - x s k‖ - phi ‖x s i1 - x s k‖) * (v s k 0 - v s i1 0) ≤
            2 * (Kphi : ℝ) * (2 * V) * Px + phi 0 * Pv := by
          have hvel : |v s k 0 - v s i1 0| ≤ 2 * V :=
            (abs_sub _ _).trans (by linarith [hV_bnd k, hV_bnd i1])
          rcases le_or_gt (v s k 0 - v s i1 0) 0 with hv_nonpos | hv_pos
          · have hneg_v : v s i1 0 - v s k 0 ≤ Pv :=
              ex2_sum_seg_le (fun r ↦ v s r 0) i1 k hk_gt.le
            have hdiff_le : -(phi ‖x s i - x s k‖ - phi ‖x s i1 - x s k‖) ≤ phi 0 := by linarith
            rw [show (phi ‖x s i - x s k‖ - phi ‖x s i1 - x s k‖) * (v s k 0 - v s i1 0) =
                (-(phi ‖x s i - x s k‖ - phi ‖x s i1 - x s k‖)) * (v s i1 0 - v s k 0) by ring]
            rcases le_or_gt 0 (-(phi ‖x s i - x s k‖ - phi ‖x s i1 - x s k‖)) with hp | hn
            · calc _ ≤ (-(phi ‖x s i - x s k‖ - phi ‖x s i1 - x s k‖)) * Pv :=
                    mul_le_mul_of_nonneg_left hneg_v hp
                _ ≤ phi 0 * Pv := mul_le_mul_of_nonneg_right hdiff_le hPv0
                _ ≤ 2 * (Kphi : ℝ) * (2 * V) * Px + phi 0 * Pv := by
                    linarith [mul_nonneg Kphi.coe_nonneg (mul_nonneg hV0 hPx0)]
            · exact (mul_nonpos_of_nonpos_of_nonneg hn.le (by linarith)).trans hnn_rhs
          · rcases le_or_gt ‖x s i - x s k‖ ‖x s i1 - x s k‖ with hdist | hdist
            · have hdiff_r : phi ‖x s i - x s k‖ - phi ‖x s i1 - x s k‖ ≤
                  (Kphi : ℝ) * (‖x s i1 - x s k‖ - ‖x s i - x s k‖) := by
                calc _ ≤ |phi ‖x s i - x s k‖ - phi ‖x s i1 - x s k‖| := le_abs_self _
                  _ ≤ (Kphi : ℝ) * |‖x s i - x s k‖ - ‖x s i1 - x s k‖| := hlip_phi i i1
                  _ = (Kphi : ℝ) * (‖x s i1 - x s k‖ - ‖x s i - x s k‖) := by
                      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hdist)]
              have htele : ‖x s i1 - x s k‖ - ‖x s i - x s k‖ ≤ Px := by
                rw [ex2_euc1_norm_sub (x s i1) (x s k), ex2_euc1_norm_sub (x s i) (x s k),
                  abs_sub_comm (x s i1 0), abs_sub_comm (x s i 0)]
                have ht := ex2_order_telescoping (fun r ↦ x s r 0) i k
                  (by simp [i, i1] at *; omega)
                have hi1_eq : (⟨i.val + 1, by omega⟩ : Fin N) = i1 := Fin.ext rfl
                rwa [hi1_eq] at ht
              have hv_le : v s k 0 - v s i1 0 ≤ 2 * V := (le_abs_self _).trans hvel
              calc (phi ‖x s i - x s k‖ - phi ‖x s i1 - x s k‖) * (v s k 0 - v s i1 0)
                _ ≤ ((Kphi : ℝ) * (‖x s i1 - x s k‖ - ‖x s i - x s k‖)) * (v s k 0 - v s i1 0) :=
                    mul_le_mul_of_nonneg_right hdiff_r hv_pos.le
                _ ≤ ((Kphi : ℝ) * Px) * (v s k 0 - v s i1 0) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left htele Kphi.coe_nonneg) hv_pos.le
                _ ≤ ((Kphi : ℝ) * Px) * (2 * V) :=
                    mul_le_mul_of_nonneg_left hv_le (mul_nonneg Kphi.coe_nonneg hPx0)
                _ ≤ 2 * (Kphi : ℝ) * (2 * V) * Px + phi 0 * Pv := by
                    nlinarith [mul_nonneg Kphi.coe_nonneg (mul_nonneg hV0 hPx0)]
            · have hanti : phi ‖x s i - x s k‖ ≤ phi ‖x s i1 - x s k‖ :=
                hphi.2.2 (norm_nonneg _) (norm_nonneg _) hdist.le
              exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hanti) hv_pos.le).trans hnn_rhs
        linarith

private lemma ex2_order_Phi_deriv_le {N : ℕ} {T μ : ℝ} {phi : ℝ → ℝ}
    (hbw : IsBoundedWeights (example2Weights N T μ)) (hphi : IsCuckerSmaleKernel phi)
    {Kphi : NNReal} (hKphi : LipschitzOnWith Kphi phi (Ici 0))
    {x v : ℝ → Fin N → Euc 1} (hsol : IsSecondOrderSol phi (example2Weights N T μ) x v)
    {t₀ V : ℝ} (hV0 : 0 ≤ V)
    (hV_bnd : ∀ s ∈ Icc 0 t₀, ∀ i : Fin N, |v s i 0| ≤ V) :
    let dx (m : Fin (N - 1)) (s : ℝ) : ℝ := x s ⟨m.val, by omega⟩ 0 - x s ⟨m.val + 1, by omega⟩ 0
    let dv (m : Fin (N - 1)) (s : ℝ) : ℝ := v s ⟨m.val, by omega⟩ 0 - v s ⟨m.val + 1, by omega⟩ 0
    let Φ : ℝ → ℝ := fun s ↦ ∑ m : Fin (N - 1), (max 0 (dx m s) ^ 2 + max 0 (dv m s) ^ 2)
    let C : ℝ := 1 + (2 * (Kphi : ℝ) * (2 * V) * ((N : ℝ) + (N - 1 : ℕ)) +
      2 * phi 0 * ((N - 1 : ℕ) : ℝ))
    ∀ᵐ s ∂volume.restrict (Icc 0 t₀), deriv Φ s ≤ C * Φ s := by
  intro dx dv Φ C
  have hphi0_nn : 0 ≤ phi 0 := (hphi.2.1 0 le_rfl).le
  have hae := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Ici_self : Icc 0 t₀ ⊆ Ici 0) hsol.2
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with s hs_der hs
  have hs0 : 0 ≤ s := hs.1
  have hdx_der (m : Fin (N - 1)) : HasDerivAt (dx m) (dv m s) s :=
    (ex2_euc1_coord_hasDerivAt ((hs_der hs ⟨m.val, by omega⟩).1)).sub
      (ex2_euc1_coord_hasDerivAt ((hs_der hs ⟨m.val + 1, by omega⟩).1))
  let rhs_diff (m : Fin (N - 1)) : ℝ :=
    secondOrderVelRHS phi (example2Weights N T μ) s (x s) (v s) ⟨m.val, by omega⟩ 0 -
      secondOrderVelRHS phi (example2Weights N T μ) s (x s) (v s) ⟨m.val + 1, by omega⟩ 0
  have hdv_der (m : Fin (N - 1)) : HasDerivAt (dv m) (rhs_diff m) s :=
    (ex2_euc1_coord_hasDerivAt ((hs_der hs ⟨m.val, by omega⟩).2)).sub
      (ex2_euc1_coord_hasDerivAt ((hs_der hs ⟨m.val + 1, by omega⟩).2))
  have hd_Φ : HasDerivAt Φ
      (∑ m : Fin (N - 1), (2 * max 0 (dx m s) * dv m s + 2 * max 0 (dv m s) * rhs_diff m)) s :=
    HasDerivAt.fun_sum fun m _ ↦
      ((hasDerivAt_posPartSq (dx m s)).comp s (hdx_der m)).add
        ((hasDerivAt_posPartSq (dv m s)).comp s (hdv_der m))
  rw [hd_Φ.deriv]
  let Px : ℝ := ∑ p : Fin (N - 1), max 0 (dx p s)
  let Pv : ℝ := ∑ p : Fin (N - 1), max 0 (dv p s)
  have hterm_le : ∀ m : Fin (N - 1),
      2 * max 0 (dx m s) * dv m s + 2 * max 0 (dv m s) * rhs_diff m ≤
        (max 0 (dx m s) ^ 2 + max 0 (dv m s) ^ 2) +
        2 * max 0 (dv m s) * (2 * (Kphi : ℝ) * (2 * V) * Px + phi 0 * Pv) := by
    intro m
    have h1 : 2 * max 0 (dx m s) * dv m s ≤ max 0 (dx m s) ^ 2 + max 0 (dv m s) ^ 2 :=
      (mul_le_mul_of_nonneg_left (le_max_right 0 _) (by positivity)).trans
        (two_mul_le_add_sq _ _)
    rcases le_or_gt (dv m s) 0 with hdv_nonpos | hdv_pos
    · have hmv0 : max 0 (dv m s) = 0 := max_eq_left hdv_nonpos
      rw [hmv0] at h1; rw [hmv0]; simpa using h1
    · have hrhs_le : rhs_diff m ≤ 2 * (Kphi : ℝ) * (2 * V) * Px + phi 0 * Pv := by
        let i : Fin N := ⟨m.val, by omega⟩
        let i1 : Fin N := ⟨m.val + 1, by omega⟩
        let p0 : Euc 1 →ₗ[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 1)).toLinearMap
        have hcoord (a : Fin N) :
            secondOrderVelRHS phi (example2Weights N T μ) s (x s) (v s) a 0 =
            (1 / (N : ℝ)) * ∑ k : Fin N,
              example2Weights N T μ a k s * phi ‖x s a - x s k‖ * (v s k 0 - v s a 0) := by
          have hp : secondOrderVelRHS phi (example2Weights N T μ) s (x s) (v s) a 0 =
              p0 (secondOrderVelRHS phi (example2Weights N T μ) s (x s) (v s) a) := rfl
          rw [hp, secondOrderVelRHS_def, map_smul, map_sum, smul_eq_mul]
          exact congrArg ((1 / (N : ℝ)) * ·)
            (Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, map_sub, smul_eq_mul]; rfl)
        have hrhs_eq : rhs_diff m = (1 / (N : ℝ)) * ∑ k : Fin N,
            (example2Weights N T μ i k s * phi ‖x s i - x s k‖ * (v s k 0 - v s i 0) -
              example2Weights N T μ i1 k s * phi ‖x s i1 - x s k‖ * (v s k 0 - v s i1 0)) := by
          rw [show rhs_diff m =
              secondOrderVelRHS phi (example2Weights N T μ) s (x s) (v s) i 0 -
                secondOrderVelRHS phi (example2Weights N T μ) s (x s) (v s) i1 0 from rfl,
            hcoord i, hcoord i1, ← mul_sub, ← Finset.sum_sub_distrib]
        rw [hrhs_eq]
        have hN_pos : (0 : ℝ) < (N : ℝ) := by
          exact_mod_cast (by have := m.isLt; omega : 0 < N)
        have hsum_le : (∑ k : Fin N,
              (example2Weights N T μ i k s * phi ‖x s i - x s k‖ * (v s k 0 - v s i 0) -
                example2Weights N T μ i1 k s * phi ‖x s i1 - x s k‖ * (v s k 0 - v s i1 0))) ≤
            (N : ℝ) * (2 * (Kphi : ℝ) * (2 * V) * Px + phi 0 * Pv) :=
          (Finset.sum_le_sum fun k _ ↦
            ex2_order_per_k hbw hphi hKphi hs0 hV0 (hV_bnd s hs) m hdv_pos k).trans_eq
            (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
        calc (1 / (N : ℝ)) * _
          _ ≤ (1 / (N : ℝ)) * ((N : ℝ) * (2 * (Kphi : ℝ) * (2 * V) * Px + phi 0 * Pv)) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = 2 * (Kphi : ℝ) * (2 * V) * Px + phi 0 * Pv := by field_simp [hN_pos.ne']
      have hmxv0 : 0 ≤ 2 * max 0 (dv m s) := mul_nonneg (by norm_num) (le_max_left 0 _)
      linarith [mul_le_mul_of_nonneg_left hrhs_le hmxv0]
  calc ∑ m : Fin (N - 1), (2 * max 0 (dx m s) * dv m s + 2 * max 0 (dv m s) * rhs_diff m)
    _ ≤ ∑ m : Fin (N - 1), ((max 0 (dx m s) ^ 2 + max 0 (dv m s) ^ 2) +
          2 * max 0 (dv m s) * (2 * (Kphi : ℝ) * (2 * V) * Px + phi 0 * Pv)) :=
        Finset.sum_le_sum fun m _ ↦ hterm_le m
    _ = Φ s + 2 * Pv * (2 * (Kphi : ℝ) * (2 * V) * Px + phi 0 * Pv) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, show ∑ x : Fin (N - 1), 2 * max 0 (dv x s) =
          2 * Pv by rw [← Finset.mul_sum]]
    _ ≤ Φ s + 2 * (Kphi : ℝ) * (2 * V) * (Pv ^ 2 + Px ^ 2) + 2 * phi 0 * (Pv ^ 2) := by
        have h2ab : 2 * (Pv * Px) ≤ Pv ^ 2 + Px ^ 2 := by nlinarith [sq_nonneg (Pv - Px)]
        nlinarith [show 0 ≤ 2 * (Kphi : ℝ) * (2 * V) by positivity]
    _ ≤ C * Φ s := by
        have hPx2 : Px ^ 2 ≤ (N - 1 : ℕ) * ∑ m : Fin (N - 1), max 0 (dx m s) ^ 2 := by
          simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (N - 1))))
            (f := fun m ↦ max 0 (dx m s))
        have hPv2 : Pv ^ 2 ≤ (N - 1 : ℕ) * ∑ m : Fin (N - 1), max 0 (dv m s) ^ 2 := by
          simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (N - 1))))
            (f := fun m ↦ max 0 (dv m s))
        have hPx_le : Px ^ 2 ≤ ((N - 1 : ℕ) : ℝ) * Φ s :=
          hPx2.trans (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun m _ ↦ le_add_of_nonneg_right (sq_nonneg _))
            (Nat.cast_nonneg _))
        have hPv_le : Pv ^ 2 ≤ ((N - 1 : ℕ) : ℝ) * Φ s :=
          hPv2.trans (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun m _ ↦ le_add_of_nonneg_left (sq_nonneg _))
            (Nat.cast_nonneg _))
        have hΦ_nn : 0 ≤ Φ s := Finset.sum_nonneg fun m _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
        have hN_le : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
        have hterm1 : 2 * (Kphi : ℝ) * (2 * V) * (Pv ^ 2 + Px ^ 2) ≤
            2 * (Kphi : ℝ) * (2 * V) * (((N : ℝ) + (N - 1 : ℕ)) * Φ s) :=
          mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_right hN_le hΦ_nn])
            (by positivity)
        have hterm2 : 2 * phi 0 * (Pv ^ 2) ≤ 2 * phi 0 * ((N - 1 : ℕ) : ℝ) * Φ s := by
          linarith [mul_le_mul_of_nonneg_left hPv_le (mul_nonneg two_pos.le hphi0_nn)]
        dsimp only [C]; linarith

/-- Index order preservation for the second-order Cucker–Smale system on the line (`d = 1`) with
weights `example2Weights`: if `x 0 i 0 ≤ x 0 j 0` and `v 0 i 0 ≤ v 0 j 0` for all `i ≤ j`, then
`x t i 0 ≤ x t j 0` and `v t i 0 ≤ v t j 0` for all `t ≥ 0` and `i ≤ j`. -/
theorem example2_order_preserved {N : ℕ} {T μ : ℝ} {phi : ℝ → ℝ}
    (hphi : IsCuckerSmaleKernel phi)
    {x v : ℝ → Fin N → Euc 1}
    (hsol : IsSecondOrderSol phi (example2Weights N T μ) x v)
    (hinit : ∀ i j : Fin N, i ≤ j → x 0 i 0 ≤ x 0 j 0 ∧ v 0 i 0 ≤ v 0 j 0) :
    ∀ t ≥ 0, ∀ i j : Fin N, i ≤ j → x t i 0 ≤ x t j 0 ∧ v t i 0 ≤ v t j 0 := by
  suffices hstep : ∀ t ≥ 0, ∀ m : Fin (N - 1),
      x t ⟨m.val, by omega⟩ 0 ≤ x t ⟨m.val + 1, by omega⟩ 0 ∧
      v t ⟨m.val, by omega⟩ 0 ≤ v t ⟨m.val + 1, by omega⟩ 0 by
    intro t ht i j hij
    have hi_le : i.val ≤ j.val := hij
    suffices hrec : ∀ d : ℕ, ∀ (a : Fin N) (ha : a.val + d < N),
        x t a 0 ≤ x t ⟨a.val + d, ha⟩ 0 ∧ v t a 0 ≤ v t ⟨a.val + d, ha⟩ 0 by
      have haN : i.val + (j.val - i.val) < N := by omega
      have hd := hrec (j.val - i.val) i haN
      have hj_eq : (⟨i.val + (j.val - i.val), haN⟩ : Fin N) = j := by ext; dsimp; omega
      rwa [hj_eq] at hd
    intro d; induction d with
    | zero =>
      intro a ha; have ha_eq : (⟨a.val + 0, ha⟩ : Fin N) = a := by ext; simp
      rw [ha_eq]; exact ⟨le_rfl, le_rfl⟩
    | succ d ih =>
      intro a ha
      have h1 := ih a (by omega)
      have h2 := hstep t ht ⟨a.val + d, by omega⟩
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  intro t₀ ht₀
  rcases le_or_gt N 1 with hN1 | hN2
  · intro m; exfalso; have hm := m.isLt; omega
  have hbw : IsBoundedWeights (example2Weights N T μ) := isBoundedWeights_example2Weights
  obtain ⟨Kphi, hKphi⟩ := hphi.1
  have hv_cont (i : Fin N) : ContinuousOn (fun s ↦ v s i 0) (Icc 0 t₀) := by
    have hc := (ex2_euc1_coord_ac (hsol.1 0 t₀ le_rfl ht₀ i).2).continuousOn
    rwa [uIcc_of_le ht₀] at hc
  have hv_bnd : ∃ V : ℝ, 0 ≤ V ∧ ∀ s ∈ Icc 0 t₀, ∀ i : Fin N, |v s i 0| ≤ V := by
    have hV (i : Fin N) : ∃ Vi : ℝ, ∀ s ∈ Icc 0 t₀, |v s i 0| ≤ Vi := by
      obtain ⟨Vi, hVi⟩ := isCompact_Icc.exists_bound_of_continuousOn (hv_cont i)
      exact ⟨Vi, fun s hs ↦ by simpa [Real.norm_eq_abs] using hVi s hs⟩
    choose Vi hVi using hV
    refine ⟨max 0 (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ Vi), le_max_left _ _, ?_⟩
    intro s hs i
    exact (hVi i s hs).trans ((Finset.le_sup' Vi (Finset.mem_univ i)).trans (le_max_right _ _))
  obtain ⟨V, hV0, hV_bnd⟩ := hv_bnd
  let dx (m : Fin (N - 1)) (s : ℝ) : ℝ := x s ⟨m.val, by omega⟩ 0 - x s ⟨m.val + 1, by omega⟩ 0
  let dv (m : Fin (N - 1)) (s : ℝ) : ℝ := v s ⟨m.val, by omega⟩ 0 - v s ⟨m.val + 1, by omega⟩ 0
  let Φ : ℝ → ℝ := fun s ↦ ∑ m : Fin (N - 1), (max 0 (dx m s) ^ 2 + max 0 (dv m s) ^ 2)
  have hdx_ac (m : Fin (N - 1)) : AbsolutelyContinuousOnInterval (dx m) 0 t₀ :=
    (ex2_euc1_coord_ac (hsol.1 0 t₀ le_rfl ht₀ ⟨m.val, by omega⟩).1).sub
      (ex2_euc1_coord_ac (hsol.1 0 t₀ le_rfl ht₀ ⟨m.val + 1, by omega⟩).1)
  have hdv_ac (m : Fin (N - 1)) : AbsolutelyContinuousOnInterval (dv m) 0 t₀ :=
    (ex2_euc1_coord_ac (hsol.1 0 t₀ le_rfl ht₀ ⟨m.val, by omega⟩).2).sub
      (ex2_euc1_coord_ac (hsol.1 0 t₀ le_rfl ht₀ ⟨m.val + 1, by omega⟩).2)
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ 0 t₀ :=
    ac_finset_sum Finset.univ fun m _ ↦
      (ac_posPartSq_comp (hdx_ac m)).add (ac_posPartSq_comp (hdv_ac m))
  have hΦ_cont : ContinuousOn Φ (Icc 0 t₀) := by
    have h := hΦ_ac.continuousOn; rwa [uIcc_of_le ht₀] at h
  have hΦ0 : Φ 0 = 0 := Finset.sum_eq_zero fun m _ ↦ by
    have hm := hinit ⟨m.val, by omega⟩ ⟨m.val + 1, by omega⟩ (by change m.val ≤ m.val + 1; omega)
    rw [max_eq_left (sub_nonpos.mpr hm.1), max_eq_left (sub_nonpos.mpr hm.2)]; norm_num
  have hphi0_nn : 0 ≤ phi 0 := (hphi.2.1 0 le_rfl).le
  let C : ℝ := 1 + (2 * (Kphi : ℝ) * (2 * V) * ((N : ℝ) + (N - 1 : ℕ)) +
    2 * phi 0 * ((N - 1 : ℕ) : ℝ))
  have hC_nn : 0 ≤ C := by
    have hK0 : 0 ≤ (Kphi : ℝ) := Kphi.coe_nonneg
    dsimp only [C]; positivity
  have hΦ_deriv_le : ∀ᵐ s ∂volume.restrict (Icc 0 t₀), deriv Φ s ≤ C * Φ s :=
    ex2_order_Phi_deriv_le hbw hphi hKphi hsol hV0 hV_bnd
  have hΦ_le : ∀ s ∈ Icc 0 t₀, Φ s ≤ 0 + ∫ r in (0 : ℝ)..s, C * Φ r := by
    intro s hs
    have hΦ_acs : AbsolutelyContinuousOnInterval Φ 0 s :=
      hΦ_ac.mono (by rw [uIcc_of_le hs.1, uIcc_of_le ht₀]; exact Icc_subset_Icc_right hs.2)
    have hsub : Icc 0 s ⊆ Icc 0 t₀ := Icc_subset_Icc_right hs.2
    have hCΦ_si : IntervalIntegrable (fun r ↦ C * Φ r) volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        (((hΦ_cont.const_mul C).integrableOn_Icc).mono_set hsub)
    have hint_le : ∫ r in (0 : ℝ)..s, deriv Φ r ≤ ∫ r in (0 : ℝ)..s, C * Φ r :=
      intervalIntegral.integral_mono_ae_restrict hs.1 hΦ_acs.intervalIntegrable_deriv hCΦ_si
        (ae_restrict_of_ae_restrict_of_subset hsub hΦ_deriv_le)
    linarith [hΦ_acs.integral_deriv_eq_sub, hΦ0]
  have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hΦ_cont
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ hC_nn) hΦ_le t₀ ⟨ht₀, le_rfl⟩
  rw [zero_mul] at hgr
  intro m
  have hm_sq : max 0 (dx m t₀) ^ 2 + max 0 (dv m t₀) ^ 2 ≤ 0 := by
    let gΦ : Fin (N - 1) → ℝ := fun p ↦ max 0 (dx p t₀) ^ 2 + max 0 (dv p t₀) ^ 2
    have hle := Finset.single_le_sum (fun p _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
      (Finset.mem_univ m) (f := gΦ)
    exact hle.trans hgr
  have hdx0 : max 0 (dx m t₀) = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (max 0 (dv m t₀))]) (sq_nonneg _))
  have hdv0 : max 0 (dv m t₀) = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (max 0 (dx m t₀))]) (sq_nonneg _))
  exact ⟨sub_nonpos.mp ((le_max_right 0 _).trans hdx0.le),
    sub_nonpos.mp ((le_max_right 0 _).trans hdv0.le)⟩

/-- Concrete order preservation and stationarity of agent `0` under `example2Weights` for the
step initial configuration `x₀ 0 = v₀ 0 = 0`, `x₀ j = v₀ j = single 0 1` (`j ≥ 1`). -/
theorem example2_order_preserved_canonical {N : ℕ} (hN : 2 ≤ N) {T μ : ℝ} {phi : ℝ → ℝ}
    (hphi : IsCuckerSmaleKernel phi)
    {x v : ℝ → Fin N → Euc 1}
    (hsol : IsSecondOrderSol phi (example2Weights N T μ) x v)
    (hx0 : ∀ j : Fin N, x 0 j = if j.val = 0 then 0 else EuclideanSpace.single 0 1)
    (hv0 : ∀ j : Fin N, v 0 j = if j.val = 0 then 0 else EuclideanSpace.single 0 1) :
    (∀ t ≥ 0, x t ⟨0, by omega⟩ = 0 ∧ v t ⟨0, by omega⟩ = 0) ∧
    (∀ t ≥ 0, ∀ i j : Fin N, i ≤ j → x t i 0 ≤ x t j 0 ∧ v t i 0 ≤ v t j 0) := by
  have hstat := example2_agent_zero_stationary (by omega) hphi hsol
    (by simp [hx0 ⟨0, by omega⟩]) (by simp [hv0 ⟨0, by omega⟩])
  refine ⟨hstat, example2_order_preserved hphi hsol fun i j hij ↦ ?_⟩
  rw [hx0 i, hx0 j, hv0 i, hv0 j]
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · simp [hi, hj]
  · simp [hi, hj, EuclideanSpace.single]
  · have hle : i.val ≤ j.val := hij; omega
  · simp [hi, hj]

/-- Unconditional velocity alignment for the second-order Cucker–Smale system with weights
`example2Weights N T μ` ($N \ge 2$, $d^* = N - 1$) whenever $0 \le \beta \le \frac{1}{2(N - 1)}$. -/
theorem example2_cuckerSmale_alignment {N d : ℕ} (hN : 2 ≤ N) {T μ β : ℝ}
    (hT : 0 < T) (hμ : 0 < μ) (hNμ : ((N - 1 : ℕ) : ℝ) * μ ≤ 1)
    (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / (2 * ((N - 1 : ℕ) : ℝ)))
    {x v : ℝ → Fin N → Euc d}
    (hsol : IsSecondOrderSol (cuckerSmaleKernel β) (example2Weights N T μ) x v) :
    Tendsto (fun t ↦ velDiam (v t)) atTop (𝓝 0) ∧ Aligns v := by
  have h1 : 1 ≤ N := by omega
  have hReach : IsGloballyReachable (example2Digraph N) ⟨0, h1⟩ :=
    (example2_unique_globallyReachable h1 ⟨0, h1⟩).mpr rfl
  have hd : graphLength (example2Digraph N) ⟨0, h1⟩ = N - 1 :=
    example2_graphLength h1
  refine cuckerSmale_alignment hT hμ isBoundedWeights_example2Weights hβ0 hsol hReach
    (fun k ↦ (example2_connGraph_eq hN hT hμ hNμ ((k : ℝ) * T)).symm.le) (by omega) ?_
  rwa [hd]

/-- Unconditional flocking for the second-order Cucker–Smale system with weights
`example2Weights N T μ` ($N \ge 2$, $d^* = N - 1$) whenever $0 \le \beta < \frac{1}{2(N - 1)}$. -/
theorem example2_cuckerSmale_flocking {N d : ℕ} (hN : 2 ≤ N) {T μ β : ℝ}
    (hT : 0 < T) (hμ : 0 < μ) (hNμ : ((N - 1 : ℕ) : ℝ) * μ ≤ 1)
    (hβ0 : 0 ≤ β) (hβ : β < 1 / (2 * ((N - 1 : ℕ) : ℝ)))
    {x v : ℝ → Fin N → Euc d}
    (hsol : IsSecondOrderSol (cuckerSmaleKernel β) (example2Weights N T μ) x v) :
    Flocks x v := by
  have h1 : 1 ≤ N := by omega
  have hReach : IsGloballyReachable (example2Digraph N) ⟨0, h1⟩ :=
    (example2_unique_globallyReachable h1 ⟨0, h1⟩).mpr rfl
  have hd : graphLength (example2Digraph N) ⟨0, h1⟩ = N - 1 :=
    example2_graphLength h1
  refine cuckerSmale_flocking hT hμ isBoundedWeights_example2Weights hβ0 hsol hReach
    (fun k ↦ (example2_connGraph_eq hN hT hμ hNμ ((k : ℝ) * T)).symm.le) (by omega) ?_
  rwa [hd]

end Example2

end Papers.arxiv_2510_11334
