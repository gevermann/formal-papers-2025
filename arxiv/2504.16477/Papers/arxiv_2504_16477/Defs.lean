module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apostolos I. Rikos, Wei Jiang, Themistoklis
   Charalambous, Karl H. Johansson, "Distributed Optimization with Efficient Communication,
   Event-Triggered Solution Enhancement, and Operation Stopping", arXiv:2504.16477 (v1),
   https://arxiv.org/abs/2504.16477. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.Metric
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Quantizers, Digraph Communication Model, and Smooth Strongly Convex Objectives

Foundational definitions and preliminary lemmas for `arXiv:2504.16477v1`:
symmetric mid-rise quantizers (infinite-range `symMidRiseQuant`, literal bounded-range
`finiteMidRiseQuant`, and base-shifted `shiftedMidRiseQuant`), virtual-self-loop out-neighborhoods
and routing probabilities on strongly connected digraphs (`Digraph V`), smooth strongly convex
local and global cost functions (`StrongConvexOn` and `TauCeti.HasLipschitzGrad`), and the
gradient-descent contraction lemma (`lemma_rule`).

## Main declarations

- `Papers.arxiv_2504_16477.symMidRiseQuant`, `abs_sub_symMidRiseQuant_le`
- `Papers.arxiv_2504_16477.finiteMidRiseQuant`, `shiftedMidRiseQuant`,
  `shiftedMidRiseQuant_three_eq_piecewise`
- `Papers.arxiv_2504_16477.closedOutNbrSet`, `routingProb`
- `Papers.arxiv_2504_16477.IsLocalSmoothStronglyConvex`, `globalCost`, `globalGrad`,
  `globalCost_hasLipschitzGrad`, `globalCost_strongConvexOn_min`,
  `existsUnique_globalMinimizer`, `globalGrad_eq_zero_of_isMin`
- `Papers.arxiv_2504_16477.gradStep_contraction`, `lemma_rule_neg_beta_counterexample`

## Source correspondence

- `main.tex` (`arXiv:2504.16477v1`):
  - Eq. `\eqref{asymm_quant_defn}` (`main.tex:608`): `symMidRiseQuant`.
  - `$N$-bit` & `$3$-bit` MRU quantizers (`main.tex:614-635`,
    Fig. `\ref{3bit_Mid_Rise_Uniform_Quantizer}`): `finiteMidRiseQuant`, `shiftedMidRiseQuant`.
  - Digraph model & Assumptions `\ref{str_conn}`–`\ref{diam_quant}` (`main.tex:580-592, 806-837`):
    `Digraph.IsStronglyConnected`, `Digraph.diam`, `closedOutNbrSet`, `routingProb`,
    `IsLocalSmoothStronglyConvex`, `globalCost`.
  - Appendix A Lemma `\ref{lemma_rule}` (`main.tex:1617-1624`): `gradStep_contraction`.

## Discrepancy notes

- In `main.tex:614-617`, the general formula for `Q^{NMRU}` uses `\lfloor \xi / \Delta \rfloor`
  and symmetric bounds `[-N, N]` rather than `\lfloor (\xi - b_q) / \Delta \rfloor` and asymmetric
  bounds `[-N - 1, N]` used in `Q^{3MRU}` (`main.tex:624-635`, Fig. 1).
- In `main.tex:1619`, Lemma `\ref{lemma_rule}` writes `\beta \le \frac{2}{\mu + L}` omitting
  `0 \le \beta` (`lemma_rule_neg_beta_counterexample` refutes negative `\beta`).
-/

public section

namespace Papers.arxiv_2504_16477

open Set Finset

/-! ### Uniform Mid-Rise Scalar Quantizers -/

section Quantizers

/-- Symmetric mid-rise uniform quantizer with infinite range:
`q_Δ^s(ξ) = Δ * (⌊ξ / Δ⌋ + 1 / 2)` (`main.tex:608`). -/
noncomputable def symMidRiseQuant (Δ ξ : ℝ) : ℝ :=
  Δ * (↑⌊ξ / Δ⌋ + (1 : ℝ) / 2)

/-- Definitional unfolding of `symMidRiseQuant`. -/
theorem symMidRiseQuant_def (Δ ξ : ℝ) :
    symMidRiseQuant Δ ξ = Δ * (↑⌊ξ / Δ⌋ + (1 : ℝ) / 2) := by
  unfold symMidRiseQuant; rfl

/-- Evaluation formula for `symMidRiseQuant`. -/
@[simp, grind =]
theorem symMidRiseQuant_apply (Δ ξ : ℝ) :
    symMidRiseQuant Δ ξ = Δ * (↑⌊ξ / Δ⌋ + (1 : ℝ) / 2) :=
  symMidRiseQuant_def Δ ξ

/-- Half-step quantization error bound for `symMidRiseQuant`: when `0 < Δ`,
`|ξ - symMidRiseQuant Δ ξ| ≤ Δ / 2`. -/
theorem abs_sub_symMidRiseQuant_le {Δ : ℝ} (hΔ : 0 < Δ) (ξ : ℝ) :
    |ξ - symMidRiseQuant Δ ξ| ≤ Δ / 2 := by
  rw [symMidRiseQuant_apply]
  have h1 : (⌊ξ / Δ⌋ : ℝ) ≤ ξ / Δ := Int.floor_le (ξ / Δ)
  have h2 : ξ / Δ < (⌊ξ / Δ⌋ : ℝ) + 1 := Int.lt_floor_add_one (ξ / Δ)
  have hlo : (⌊ξ / Δ⌋ : ℝ) * Δ ≤ ξ := (le_div_iff₀ hΔ).mp h1
  have hhi : ξ < ((⌊ξ / Δ⌋ : ℝ) + 1) * Δ := (div_lt_iff₀ hΔ).mp h2
  rw [abs_le]
  constructor <;> linarith

/-- Floor-multiple error bound for `0 < Δ`: `0 ≤ ξ - Δ * ⌊ξ / Δ⌋ < Δ`. -/
theorem floor_mul_sub_bounds {Δ : ℝ} (hΔ : 0 < Δ) (ξ : ℝ) :
    0 ≤ ξ - Δ * ↑⌊ξ / Δ⌋ ∧ ξ - Δ * ↑⌊ξ / Δ⌋ < Δ := by
  have h1 : (⌊ξ / Δ⌋ : ℝ) ≤ ξ / Δ := Int.floor_le (ξ / Δ)
  have h2 : ξ / Δ < (⌊ξ / Δ⌋ : ℝ) + 1 := Int.lt_floor_add_one (ξ / Δ)
  have hlo : (⌊ξ / Δ⌋ : ℝ) * Δ ≤ ξ := (le_div_iff₀ hΔ).mp h1
  have hhi : ξ < ((⌊ξ / Δ⌋ : ℝ) + 1) * Δ := (div_lt_iff₀ hΔ).mp h2
  exact ⟨by linarith, by linarith⟩

/-- Scaling `symMidRiseQuant Δ ξ / Δ` by `2` yields the odd integer `2 * ⌊ξ / Δ⌋ + 1`. -/
theorem two_mul_symMidRiseQuant_div {Δ : ℝ} (hΔ : Δ ≠ 0) (ξ : ℝ) :
    2 * (symMidRiseQuant Δ ξ / Δ) = ↑(2 * ⌊ξ / Δ⌋ + 1) := by
  rw [symMidRiseQuant_apply, mul_div_cancel_left₀ _ hΔ]
  push_cast
  ring

/-- Literal `N`-level bounded-range mid-rise uniform quantizer from `main.tex:614-617`:
`b_q + (max (-N) (min N ⌊ξ / Δ⌋) + 1 / 2) * Δ`. -/
noncomputable def finiteMidRiseQuant (N : ℤ) (b_q ξ Δ : ℝ) : ℝ :=
  b_q + (↑(max (-N) (min N ⌊ξ / Δ⌋)) + (1 : ℝ) / 2) * Δ

/-- Definitional unfolding of `finiteMidRiseQuant`. -/
theorem finiteMidRiseQuant_def (N : ℤ) (b_q ξ Δ : ℝ) :
    finiteMidRiseQuant N b_q ξ Δ =
      b_q + (↑(max (-N) (min N ⌊ξ / Δ⌋)) + (1 : ℝ) / 2) * Δ := by
  unfold finiteMidRiseQuant; rfl

/-- Evaluation formula for `finiteMidRiseQuant`. -/
@[simp, grind =]
theorem finiteMidRiseQuant_apply (N : ℤ) (b_q ξ Δ : ℝ) :
    finiteMidRiseQuant N b_q ξ Δ =
      b_q + (↑(max (-N) (min N ⌊ξ / Δ⌋)) + (1 : ℝ) / 2) * Δ :=
  finiteMidRiseQuant_def N b_q ξ Δ

/-- Base-shifted `N`-level mid-rise uniform quantizer matching the piecewise formula of
`Q^{3MRU}` (`main.tex:624-635`) and Fig. 1 (`main.tex:640-699`):
`b_q + (max (-N - 1) (min N ⌊(ξ - b_q) / Δ⌋) + 1 / 2) * Δ`. -/
noncomputable def shiftedMidRiseQuant (N : ℕ) (b_q ξ Δ : ℝ) : ℝ :=
  b_q + (↑(max (-(N : ℤ) - 1) (min (N : ℤ) ⌊(ξ - b_q) / Δ⌋)) + (1 : ℝ) / 2) * Δ

/-- Definitional unfolding of `shiftedMidRiseQuant`. -/
theorem shiftedMidRiseQuant_def (N : ℕ) (b_q ξ Δ : ℝ) :
    shiftedMidRiseQuant N b_q ξ Δ =
      b_q + (↑(max (-(N : ℤ) - 1) (min (N : ℤ) ⌊(ξ - b_q) / Δ⌋)) + (1 : ℝ) / 2) * Δ := by
  unfold shiftedMidRiseQuant; rfl

/-- Evaluation formula for `shiftedMidRiseQuant`. -/
@[simp, grind =]
theorem shiftedMidRiseQuant_apply (N : ℕ) (b_q ξ Δ : ℝ) :
    shiftedMidRiseQuant N b_q ξ Δ =
      b_q + (↑(max (-(N : ℤ) - 1) (min (N : ℤ) ⌊(ξ - b_q) / Δ⌋)) + (1 : ℝ) / 2) * Δ :=
  shiftedMidRiseQuant_def N b_q ξ Δ

private theorem floor_eq_of_mem_Ico {x : ℝ} {k : ℤ}
    (hlo : (k : ℝ) ≤ x) (hhi : x < (k : ℝ) + 1) : ⌊x⌋ = k :=
  Int.floor_eq_iff.mpr ⟨hlo, hhi⟩

/-- Exact equivalence between `shiftedMidRiseQuant 3 b_q ξ Δ` and the 8-branch piecewise
specification of `Q^{3MRU}` in `main.tex:624-635` when `0 < Δ`. -/
theorem shiftedMidRiseQuant_three_eq_piecewise {b_q ξ Δ : ℝ} (hΔ : 0 < Δ) :
    shiftedMidRiseQuant 3 b_q ξ Δ =
      if ξ < b_q - 3 * Δ then b_q - 7 * Δ / 2
      else if ξ < b_q - 2 * Δ then b_q - 5 * Δ / 2
      else if ξ < b_q - Δ then b_q - 3 * Δ / 2
      else if ξ < b_q then b_q - Δ / 2
      else if ξ < b_q + Δ then b_q + Δ / 2
      else if ξ < b_q + 2 * Δ then b_q + 3 * Δ / 2
      else if ξ < b_q + 3 * Δ then b_q + 5 * Δ / 2
      else b_q + 7 * Δ / 2 := by
  rw [shiftedMidRiseQuant_apply]
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · have hlt : (ξ - b_q) / Δ < ((-3 : ℤ) : ℝ) := (div_lt_iff₀ hΔ).mpr (by push_cast; linarith)
    have hfl : ⌊(ξ - b_q) / Δ⌋ ≤ -4 := by
      have := Int.floor_lt.mpr hlt
      omega
    have hmax : max (-(3 : ℕ) - 1 : ℤ) (min (3 : ℕ) ⌊(ξ - b_q) / Δ⌋) = -4 := by omega
    rw [hmax]; norm_num; ring
  · have hfl : ⌊(ξ - b_q) / Δ⌋ = -3 := floor_eq_of_mem_Ico
      ((le_div_iff₀ hΔ).mpr (by push_cast; linarith))
      ((div_lt_iff₀ hΔ).mpr (by push_cast; linarith))
    rw [hfl]; norm_num; ring
  · have hfl : ⌊(ξ - b_q) / Δ⌋ = -2 := floor_eq_of_mem_Ico
      ((le_div_iff₀ hΔ).mpr (by push_cast; linarith))
      ((div_lt_iff₀ hΔ).mpr (by push_cast; linarith))
    rw [hfl]; norm_num; ring
  · have hfl : ⌊(ξ - b_q) / Δ⌋ = -1 := floor_eq_of_mem_Ico
      ((le_div_iff₀ hΔ).mpr (by push_cast; linarith))
      ((div_lt_iff₀ hΔ).mpr (by push_cast; linarith))
    rw [hfl]; norm_num; ring
  · have hfl : ⌊(ξ - b_q) / Δ⌋ = 0 := floor_eq_of_mem_Ico
      ((le_div_iff₀ hΔ).mpr (by push_cast; linarith))
      ((div_lt_iff₀ hΔ).mpr (by push_cast; linarith))
    rw [hfl]; norm_num; ring
  · have hfl : ⌊(ξ - b_q) / Δ⌋ = 1 := floor_eq_of_mem_Ico
      ((le_div_iff₀ hΔ).mpr (by push_cast; linarith))
      ((div_lt_iff₀ hΔ).mpr (by push_cast; linarith))
    rw [hfl]; norm_num; ring
  · have hfl : ⌊(ξ - b_q) / Δ⌋ = 2 := floor_eq_of_mem_Ico
      ((le_div_iff₀ hΔ).mpr (by push_cast; linarith))
      ((div_lt_iff₀ hΔ).mpr (by push_cast; linarith))
    rw [hfl]; norm_num; ring
  · have hle : (3 : ℤ) ≤ ⌊(ξ - b_q) / Δ⌋ :=
      Int.le_floor.mpr ((le_div_iff₀ hΔ).mpr (by push_cast; linarith))
    have hmax : max (-(3 : ℕ) - 1 : ℤ) (min (3 : ℕ) ⌊(ξ - b_q) / Δ⌋) = 3 := by omega
    rw [hmax]; norm_num; ring

/-- When `b_q = 0` and `0 ≤ ξ`, `finiteMidRiseQuant` and `shiftedMidRiseQuant` agree for `0 < Δ`. -/
theorem finiteMidRiseQuant_zero_eq_shifted {N : ℕ} {ξ Δ : ℝ} (hΔ : 0 < Δ) (hξ : 0 ≤ ξ) :
    finiteMidRiseQuant (N : ℤ) 0 ξ Δ = shiftedMidRiseQuant N 0 ξ Δ := by
  have hfl : 0 ≤ ⌊ξ / Δ⌋ := Int.floor_nonneg.mpr (div_nonneg hξ hΔ.le)
  have hmax : max (-(N : ℤ)) (min (N : ℤ) ⌊ξ / Δ⌋) =
      max (-(N : ℤ) - 1) (min (N : ℤ) ⌊(ξ - 0) / Δ⌋) := by
    rw [sub_zero]
    omega
  simp only [finiteMidRiseQuant_apply, shiftedMidRiseQuant_apply, hmax]

end Quantizers

/-! ### Digraph Communication Neighborhoods and Routing Weights -/

section Network

variable {V : Type*}

/-- Closed out-neighborhood `N_i^+ ∪ {v_i}` including each vertex's virtual self-loop
(`main.tex:583, 588`). -/
def closedOutNbrSet (G : Digraph V) (i : V) : Set V :=
  insert i (G.outNeighborSet i)

/-- Definitional unfolding of `closedOutNbrSet`. -/
theorem closedOutNbrSet_def (G : Digraph V) (i : V) :
    closedOutNbrSet G i = insert i (G.outNeighborSet i) := by
  unfold closedOutNbrSet; rfl

/-- Membership characterization for `closedOutNbrSet`. -/
@[simp, grind =]
theorem mem_closedOutNbrSet_iff {G : Digraph V} {i l : V} :
    l ∈ closedOutNbrSet G i ↔ l = i ∨ G.Adj i l := by
  simp [closedOutNbrSet_def, Digraph.mem_outNeighborSet_iff]

/-- Every vertex belongs to its own closed out-neighborhood. -/
theorem self_mem_closedOutNbrSet (G : Digraph V) (i : V) : i ∈ closedOutNbrSet G i :=
  mem_closedOutNbrSet_iff.mpr (Or.inl rfl)

/-- Uniform routing probability `b_{li}` over `N_i^+ ∪ {v_i}` from Algorithm 2 (`main.tex:910-914`).
-/
noncomputable def routingProb [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (i l : V) : ℝ :=
  if l = i ∨ G.Adj i l then
    1 / ((Finset.univ.filter fun v : V ↦ v = i ∨ G.Adj i v).card : ℝ)
  else 0

/-- Definitional unfolding of `routingProb`. -/
theorem routingProb_def [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (i l : V) :
    routingProb G i l =
      if l = i ∨ G.Adj i l then
        1 / ((Finset.univ.filter fun v : V ↦ v = i ∨ G.Adj i v).card : ℝ)
      else 0 := by
  unfold routingProb; rfl

/-- Evaluation formula for `routingProb`. -/
@[simp, grind =]
theorem routingProb_apply [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (i l : V) :
    routingProb G i l =
      if l = i ∨ G.Adj i l then
        1 / ((Finset.univ.filter fun v : V ↦ v = i ∨ G.Adj i v).card : ℝ)
      else 0 :=
  routingProb_def G i l

/-- Routing probabilities `b_{li}` are always nonnegative. -/
theorem routingProb_nonneg [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (i l : V) : 0 ≤ routingProb G i l := by
  rw [routingProb_apply]
  split_ifs <;> positivity

/-- For every node `i`, the routing probabilities `b_{li}` sum to `1` over all `l : V`. -/
theorem sum_routingProb_eq_one [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (i : V) : ∑ l : V, routingProb G i l = 1 := by
  let S : Finset V := Finset.univ.filter fun v : V ↦ v = i ∨ G.Adj i v
  have hne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl rfl⟩⟩
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hne.card_pos
  have hsum : ∑ l : V, routingProb G i l = ∑ l ∈ S, (1 / (S.card : ℝ)) := by
    calc
      ∑ l : V, routingProb G i l =
          ∑ l : V, if l = i ∨ G.Adj i l then (1 / (S.card : ℝ)) else 0 := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [routingProb_apply]
      _ = ∑ l ∈ S, (1 / (S.card : ℝ)) := by
        rw [Finset.sum_filter]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hcard_pos.ne']

end Network

/-! ### Smooth Strongly Convex Objectives and Gradient Contraction -/

section Optimization

/-- Local cost assumption (Assumption 2, `main.tex:814-827`): `0 < μ`, `0 < L`, `f` is `μ`-strongly
convex on `Set.univ`, and `f` has `L`-Lipschitz gradient `g`. -/
def IsLocalSmoothStronglyConvex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ L : ℝ) (f : E → ℝ) (g : E → E) : Prop :=
  0 < μ ∧ 0 < L ∧ StrongConvexOn Set.univ μ f ∧ TauCeti.HasLipschitzGrad L f g

/-- Definitional unfolding of `IsLocalSmoothStronglyConvex`. -/
theorem isLocalSmoothStronglyConvex_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ L : ℝ) (f : E → ℝ) (g : E → E) :
    IsLocalSmoothStronglyConvex μ L f g =
      (0 < μ ∧ 0 < L ∧ StrongConvexOn Set.univ μ f ∧ TauCeti.HasLipschitzGrad L f g) := by
  unfold IsLocalSmoothStronglyConvex; rfl

/-- Characterization of `IsLocalSmoothStronglyConvex`. -/
@[simp, grind =]
theorem isLocalSmoothStronglyConvex_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ L : ℝ} {f : E → ℝ} {g : E → E} :
    IsLocalSmoothStronglyConvex μ L f g ↔
      0 < μ ∧ 0 < L ∧ StrongConvexOn Set.univ μ f ∧ TauCeti.HasLipschitzGrad L f g := by
  rw [isLocalSmoothStronglyConvex_def]

/-- Positive strong-convexity constant from `IsLocalSmoothStronglyConvex`. -/
theorem IsLocalSmoothStronglyConvex.pos_mu {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (h : IsLocalSmoothStronglyConvex μ L f g) : 0 < μ :=
  (isLocalSmoothStronglyConvex_iff.mp h).1

/-- Positive smoothness constant from `IsLocalSmoothStronglyConvex`. -/
theorem IsLocalSmoothStronglyConvex.pos_L {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (h : IsLocalSmoothStronglyConvex μ L f g) : 0 < L :=
  (isLocalSmoothStronglyConvex_iff.mp h).2.1

/-- Strong convexity on `Set.univ` from `IsLocalSmoothStronglyConvex`. -/
theorem IsLocalSmoothStronglyConvex.strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (h : IsLocalSmoothStronglyConvex μ L f g) : StrongConvexOn Set.univ μ f :=
  (isLocalSmoothStronglyConvex_iff.mp h).2.2.1

/-- Lipschitz gradient property from `IsLocalSmoothStronglyConvex`. -/
theorem IsLocalSmoothStronglyConvex.hasLipschitzGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (h : IsLocalSmoothStronglyConvex μ L f g) : TauCeti.HasLipschitzGrad L f g :=
  (isLocalSmoothStronglyConvex_iff.mp h).2.2.2

/-- Scalar characterization of `IsLocalSmoothStronglyConvex` on `ℝ` via `HasDerivAt`. -/
theorem isLocalSmoothStronglyConvex_real_iff {μ L : ℝ} {f f' : ℝ → ℝ} :
    IsLocalSmoothStronglyConvex μ L f f' ↔
      0 < μ ∧ 0 < L ∧ StrongConvexOn Set.univ μ f ∧
        (∀ x : ℝ, HasDerivAt f (f' x) x) ∧ ∀ x y : ℝ, |f' x - f' y| ≤ L * |x - y| := by
  rw [isLocalSmoothStronglyConvex_iff, TauCeti.hasLipschitzGrad_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hL ↦ and_congr_right fun _ ↦ ?_
  have hderiv : (∀ x : ℝ, HasFDerivAt f (innerSL ℝ (f' x)) x) ↔ ∀ x : ℝ, HasDerivAt f (f' x) x := by
    refine forall_congr' fun x ↦ ?_
    have heq : innerSL ℝ (f' x) = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' x) := by
      ext
      simp [innerSL_apply_apply]
    rw [heq, hasFDerivAt_iff_hasDerivAt]
    simp
  simp only [hL.le, true_and, Real.norm_eq_abs, hderiv]

/-- Global cost `F(x) = ∑ i, f_i(x)` (`main.tex:739`). -/
def globalCost {V E : Type*} [Fintype V] (f : V → E → ℝ) (x : E) : ℝ :=
  ∑ i : V, f i x

/-- Definitional unfolding of `globalCost`. -/
theorem globalCost_def {V E : Type*} [Fintype V] (f : V → E → ℝ) (x : E) :
    globalCost f x = ∑ i : V, f i x := by
  unfold globalCost; rfl

/-- Evaluation formula for `globalCost`. -/
@[simp, grind =]
theorem globalCost_apply {V E : Type*} [Fintype V] (f : V → E → ℝ) (x : E) :
    globalCost f x = ∑ i : V, f i x :=
  globalCost_def f x

/-- Global gradient `∇ F(x) = ∑ i, g_i(x)`. -/
def globalGrad {V E : Type*} [Fintype V] [AddCommMonoid E] (g : V → E → E) (x : E) : E :=
  ∑ i : V, g i x

/-- Definitional unfolding of `globalGrad`. -/
theorem globalGrad_def {V E : Type*} [Fintype V] [AddCommMonoid E] (g : V → E → E) (x : E) :
    globalGrad g x = ∑ i : V, g i x := by
  unfold globalGrad; rfl

/-- Evaluation formula for `globalGrad`. -/
@[simp, grind =]
theorem globalGrad_apply {V E : Type*} [Fintype V] [AddCommMonoid E] (g : V → E → E) (x : E) :
    globalGrad g x = ∑ i : V, g i x :=
  globalGrad_def g x

/-- Smoothness constant `L = ∑ i, L_i` for the global cost `F = ∑ i, f_i` (`main.tex:830`). -/
theorem globalCost_hasLipschitzGrad {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L_i : V → ℝ} {f : V → E → ℝ} {g : V → E → E}
    (hf : ∀ i : V, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i)) :
    TauCeti.HasLipschitzGrad (∑ i : V, L_i i) (globalCost f) (globalGrad g) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨Finset.sum_nonneg fun i _ ↦ (hf i).nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hf i).hasFDerivAt x
    have hclm : (∑ i : V, innerSL ℝ (g i x)) = innerSL ℝ (globalGrad g x) := by
      ext v
      simp [globalGrad_apply]
    convert hsum using 1
    · ext z; simp [globalCost_apply]
    · exact hclm.symm
  · calc
      ‖globalGrad g x - globalGrad g y‖ = ‖∑ i : V, (g i x - g i y)‖ := by
        simp [globalGrad_apply, Finset.sum_sub_distrib]
      _ ≤ ∑ i : V, ‖g i x - g i y‖ := norm_sum_le _ _
      _ ≤ ∑ i : V, L_i i * ‖x - y‖ :=
        Finset.sum_le_sum fun i _ ↦ (hf i).lipschitz x y
      _ = (∑ i : V, L_i i) * ‖x - y‖ := by rw [← Finset.sum_mul]

/-- The global cost `F = ∑ i, f_i` is `(∑ i, μ_i i)`-strongly convex on `Set.univ`. -/
theorem globalCost_strongConvexOn_sum {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ_i : V → ℝ} {f : V → E → ℝ}
    (hf : ∀ i : V, StrongConvexOn Set.univ (μ_i i) (f i)) :
    StrongConvexOn Set.univ (∑ i : V, μ_i i) (globalCost f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hcoord : ∀ i : V, f i (a • x + b • y) ≤
      a * f i x + b * f i y - a * b * (μ_i i / 2 * ‖x - y‖ ^ 2) := fun i ↦ by
    simpa [smul_eq_mul] using (hf i).2 (mem_univ x) (mem_univ y) ha hb hab
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset V)) fun i _ ↦ hcoord i
  simp only [globalCost_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    smul_eq_mul] at hsum ⊢
  have hnorm : (∑ i : V, μ_i i / 2 * ‖x - y‖ ^ 2) = (∑ i : V, μ_i i) / 2 * ‖x - y‖ ^ 2 := by
    have hmul : ∀ i : V, μ_i i / 2 * ‖x - y‖ ^ 2 = μ_i i * (‖x - y‖ ^ 2 / 2) := fun i ↦ by ring
    simp_rw [hmul, ← Finset.sum_mul]
    ring
  rw [hnorm] at hsum
  exact hsum

/-- Under `μ_min ≤ ∑ i, μ_i i` (e.g. `μ_min = min_i μ_i` for nonempty `V` and `0 < μ_i`), the global
cost `globalCost f` is `μ_min`-strongly convex on `Set.univ` (`main.tex:830`). -/
theorem globalCost_strongConvexOn_min {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ_i : V → ℝ} {f : V → E → ℝ}
    (hμ_pos : ∀ i : V, 0 < μ_i i) (hf : ∀ i : V, StrongConvexOn Set.univ (μ_i i) (f i)) :
    StrongConvexOn Set.univ (Finset.univ.inf' Finset.univ_nonempty μ_i) (globalCost f) := by
  let μmin := Finset.univ.inf' Finset.univ_nonempty μ_i
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty μ_i
  have hμmin_le : μmin ≤ ∑ i : V, μ_i i := by
    calc
      μmin = μ_i i₀ := hi₀
      _ ≤ ∑ i : V, μ_i i :=
        Finset.single_le_sum (fun j _ ↦ (hμ_pos j).le) (Finset.mem_univ i₀)
  exact (globalCost_strongConvexOn_sum hf).mono hμmin_le

/-- Existence and uniqueness of the global minimizer `x^*` of `globalCost f` on a
finite-dimensional real inner product space (`main.tex:831-833`). -/
theorem existsUnique_globalMinimizer {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {μ_i L_i : V → ℝ} {f : V → E → ℝ} {g : V → E → E}
    (hf : ∀ i : V, IsLocalSmoothStronglyConvex (μ_i i) (L_i i) (f i) (g i)) :
    ∃! xStar : E, IsMinOn (globalCost f) Set.univ xStar := by
  let μmin := Finset.univ.inf' Finset.univ_nonempty μ_i
  have hμ_pos : 0 < μmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ (hf i).pos_mu
  exact PaperLib.Optimization.FirstOrder.existsUnique_isMinOn_of_strongConvexOn hμ_pos
    (globalCost_strongConvexOn_min (fun i ↦ (hf i).pos_mu) fun i ↦ (hf i).strongConvexOn)

/-- First-order optimality: at any global minimizer `xStar` of `globalCost f`, the global gradient
`globalGrad g xStar` vanishes (`main.tex:1646`). -/
theorem globalGrad_eq_zero_of_isMin {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ_i L_i : V → ℝ} {f : V → E → ℝ} {g : V → E → E}
    (hf : ∀ i : V, IsLocalSmoothStronglyConvex (μ_i i) (L_i i) (f i) (g i))
    {xStar : E} (hmin : IsMinOn (globalCost f) Set.univ xStar) :
    globalGrad g xStar = 0 :=
  (globalCost_hasLipschitzGrad fun i ↦ (hf i).hasLipschitzGrad).grad_eq_zero_of_isMin hmin

/-- **Gradient-descent contraction (Appendix A Lemma `lemma_rule`, `main.tex:1617-1624`)**:
for any `μ`-strongly convex and `L`-smooth function `f` on a nontrivial real inner product space `E`
with `0 ≤ β ≤ 2 / (μ + L)`,
`‖(x₁ - x₂) - β • (g x₁ - g x₂)‖ ≤ (1 - μ * β) * ‖x₁ - x₂‖`. -/
theorem gradStep_contraction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] {μ L β : ℝ} {f : E → ℝ} {g : E → E}
    (hf : IsLocalSmoothStronglyConvex μ L f g) (hβ0 : 0 ≤ β) (hβ : β ≤ 2 / (μ + L))
    (x₁ x₂ : E) :
    ‖x₁ - x₂ - β • (g x₁ - g x₂)‖ ≤ (1 - μ * β) * ‖x₁ - x₂‖ := by
  have heq : x₁ - x₂ - β • (g x₁ - g x₂) = (x₁ - β • g x₁) - (x₂ - β • g x₂) := by
    rw [smul_sub]
    abel
  rw [heq]
  exact TauCeti.norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad_of_nontrivial
    hf.pos_mu hf.pos_L hf.strongConvexOn hf.hasLipschitzGrad hβ0 hβ x₁ x₂

/-- **Counterexample witness for `lemma_rule` (`main.tex:1619`)**: omitting `0 ≤ β` from the literal
hypothesis `β ≤ 2 / (μ + L)` allows negative `β` for which the inequality fails. -/
theorem lemma_rule_neg_beta_counterexample :
    ∃ (μ L β : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x₁ x₂ : EuclideanSpace ℝ (Fin 2)),
      IsLocalSmoothStronglyConvex μ L f g ∧
        β ≤ 2 / (μ + L) ∧
        (1 - μ * β) * ‖x₁ - x₂‖ < ‖x₁ - x₂ - β • (g x₁ - g x₂)‖ := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * x 0 ^ 2 + x 1 ^ 2
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
    WithLp.toLp 2 ![x 0, 2 * x 1]
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let x₂ : EuclideanSpace ℝ (Fin 2) := 0
  have hf_sc : StrongConvexOn Set.univ (1 : ℝ) f := by
    rw [strongConvexOn_iff_convex]
    have hsub : (fun x : EuclideanSpace ℝ (Fin 2) ↦ f x - 1 / 2 * ‖x‖ ^ 2) =
        fun x ↦ (1 / 2 : ℝ) * (x 1) ^ 2 := by
      ext x
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [f, Real.norm_eq_abs, sq_abs]
      ring
    rw [hsub]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
    have hq : (a * x 1 + b * y 1) ^ 2 ≤ a * x 1 ^ 2 + b * y 1 ^ 2 := by
      have h1 : 0 ≤ a * b * (x 1 - y 1) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      nlinarith
    linarith
  have hf_lip : TauCeti.HasLipschitzGrad (2 : ℝ) f g := by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨by norm_num, fun x ↦ ?_, fun u v ↦ ?_⟩
    · let φ0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
      let φ1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
      have hd0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * z 0 ^ 2)
          ((x 0) • φ0) x := by
        have hmul := ((φ0.hasFDerivAt (x := x)).pow 2).const_mul (1 / 2 : ℝ)
        refine hmul.congr_fderiv ?_
        ext w
        simp [φ0]
        ring
      have hd1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 ^ 2)
          ((2 * x 1) • φ1) x := by
        have hpow := (φ1.hasFDerivAt (x := x)).pow 2
        refine hpow.congr_fderiv ?_
        ext w
        simp [φ1]
      refine (hd0.add hd1).congr_fderiv ?_
      ext w
      simp [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, g, φ0, φ1]
      ring
    · rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))]
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp only [Fin.sum_univ_two, PiLp.sub_apply, g, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1)]
  refine ⟨1, 2, -1, f, g, x₁, x₂, ⟨by norm_num, by norm_num, hf_sc, hf_lip⟩, by norm_num, ?_⟩
  have hn1 : ‖x₁ - x₂‖ = 1 := by
    have hsq : ‖x₁ - x₂‖ ^ 2 = 1 := by
      rw [sub_zero, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [x₁]
    nlinarith [norm_nonneg (x₁ - x₂)]
  have hn2 : ‖x₁ - x₂ - (-1 : ℝ) • (g x₁ - g x₂)‖ = 3 := by
    have hsq : ‖x₁ - x₂ - (-1 : ℝ) • (g x₁ - g x₂)‖ ^ 2 = 9 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [x₁, x₂, g]
      norm_num
    nlinarith [norm_nonneg (x₁ - x₂ - (-1 : ℝ) • (g x₁ - g x₂))]
  rw [hn1, hn2]
  norm_num

end Optimization

end Papers.arxiv_2504_16477
