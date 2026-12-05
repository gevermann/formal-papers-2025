module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dahoon Lee, Chenglin Fan, Euiwoong Lee,
   "1.64-Approximation for Chromatic Correlation Clustering via Chromatic Cluster LP",
   arXiv:2507.15417, https://arxiv.org/abs/2507.15417. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15417.PivotRounding
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Triangle Analysis and `(18/11)`-Approximation of Algorithm 3 (`alg:mix`)

This module formalizes Section 3 (`main.tex:455-641`) of Dahoon Lee, Chenglin Fan, and
Euiwoong Lee, *1.64-Approximation for Chromatic Correlation Clustering via Chromatic Cluster LP*
(`arXiv:2507.15417`):

- Auxiliary charging functions `chargeG` (`g(x) = x² / (1 + x)`) and `chargeH`
  (`h(x) = (3 - 2x)x / (2(2 - x))`), with elementary algebraic proofs of monotonicity and
  midpoint convexity.
- Unpaired-edge bounds (`main.tex:462-477`) for `α ∈ [3/2, 2]`, plus tightness at `x = 1/2`.
- Edge sign assignment `E⁺, E⁻, E∘` (`main.tex:482-484`), charging factors `chargeB` (`eq:ccc_b`),
  `eLP` (`eq:ccc_elp`), `triALG`, and `triLP` (`main.tex:556-559`).
- Sufficient-condition lemma (`main.tex:516-553`): if `triALG ≤ triLP` holds on every triple in
  every `V_c`, then Algorithm 3 (`clusterPivotMix`) achieves expected cost at most `α * z.obj φ`.
- Claim (`main.tex:565-572`) and triangle lemma (`main.tex:560-639`): `triALG ≤ triLP` holds for
  `greedyRoundingFuncs` and `α = 18/11`.
- Corollary `clusterPivotMix_expect_obj_le_eighteen_elevenths`: Algorithm 3 achieves expected cost
  at most `(18 / 11) * z.obj φ` for any feasible Chromatic Cluster LP solution `z`.
-/

public section

namespace Papers.arxiv_2507_15417

/-! ### Auxiliary functions `g` and `h` (`main.tex:529, 541, 576`) -/

/-- Charging function `g(x) = x² / (1 + x)` (`main.tex:541`). -/
noncomputable def chargeG (x : ℝ) : ℝ := x ^ 2 / (1 + x)

/-- Charging function `h(x) = (3 - 2x) x / (2 (2 - x))` (`main.tex:529`). -/
noncomputable def chargeH (x : ℝ) : ℝ := (3 - 2 * x) * x / (2 * (2 - x))

/-- `chargeG x ≥ 0` for `x ≥ 0`. -/
theorem chargeG_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ chargeG x :=
  div_nonneg (sq_nonneg x) (by linarith)

/-- `chargeG (1 / 2) = 1 / 6`. -/
theorem chargeG_half : chargeG (1 / 2) = 1 / 6 := by
  unfold chargeG; norm_num

/-- `chargeG` is monotone increasing on `[0, ∞)` (`main.tex:542`). -/
theorem chargeG_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : chargeG x ≤ chargeG y := by
  unfold chargeG
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 + y := by linarith
  rw [div_le_div_iff₀ h1 h2]
  have hfac : y ^ 2 * (1 + x) - x ^ 2 * (1 + y) = (y - x) * (x + y + x * y) := by ring
  have hxy0 : 0 ≤ x * y := mul_nonneg hx (by linarith)
  have hnn : 0 ≤ (y - x) * (x + y + x * y) := mul_nonneg (by linarith) (by linarith)
  linarith

/-- Midpoint convexity of `chargeG` on `[0, ∞)` (`main.tex:581-582`):
`g(x) + g(y) ≥ 2 g((x + y) / 2)`. -/
theorem chargeG_midpoint_convex {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * chargeG ((x + y) / 2) ≤ chargeG x + chargeG y := by
  unfold chargeG
  have hx1 : 0 < 1 + x := by linarith
  have hy1 : 0 < 1 + y := by linarith
  have hm1 : 0 < 1 + (x + y) / 2 := by linarith
  have hdiff : x ^ 2 / (1 + x) + y ^ 2 / (1 + y) -
      2 * (((x + y) / 2) ^ 2 / (1 + (x + y) / 2)) =
      (x - y) ^ 2 / ((1 + x) * (1 + y) * (2 + x + y)) := by
    field_simp [hx1.ne', hy1.ne', hm1.ne', show (2 + x + y : ℝ) ≠ 0 by linarith]
    ring
  have hnn : 0 ≤ (x - y) ^ 2 / ((1 + x) * (1 + y) * (2 + x + y)) :=
    div_nonneg (sq_nonneg _) (by positivity)
  linarith

/-- `chargeH (1 - z) = (1 + 2z)(1 - z) / (2(1 + z))` (`main.tex:576`). -/
theorem chargeH_one_sub (z : ℝ) :
    chargeH (1 - z) = (1 + 2 * z) * (1 - z) / (2 * (1 + z)) := by
  unfold chargeH
  ring_nf

/-- `chargeH x ≥ 0` on `[0, 1]`. -/
theorem chargeH_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ chargeH x := by
  unfold chargeH
  exact div_nonneg (mul_nonneg (by linarith) hx0) (by linarith)

/-- `chargeH` is monotone increasing on `(-∞, 1]` (in particular `[0, 1]`, `main.tex:530`). -/
theorem chargeH_mono {x y : ℝ} (hy1 : y ≤ 1) (hxy : x ≤ y) :
    chargeH x ≤ chargeH y := by
  unfold chargeH
  have h1 : 0 < 2 * (2 - x) := by linarith
  have h2 : 0 < 2 * (2 - y) := by linarith
  rw [div_le_div_iff₀ h1 h2]
  have hfac : (3 - 2 * y) * y * (2 * (2 - x)) - (3 - 2 * x) * x * (2 * (2 - y)) =
      4 * (y - x) * ((1 - x) * (1 - y) + (1 - x) + (1 - y)) := by ring
  have hprod : 0 ≤ (1 - x) * (1 - y) := mul_nonneg (by linarith) (by linarith)
  have hnn : 0 ≤ 4 * (y - x) * ((1 - x) * (1 - y) + (1 - x) + (1 - y)) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  linarith

/-- `z ↦ chargeH (1 - z)` is decreasing on `[0, 1]` (`main.tex:576`). -/
theorem chargeH_one_sub_antitone {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (h : z₁ ≤ z₂) :
    chargeH (1 - z₂) ≤ chargeH (1 - z₁) :=
  chargeH_mono (by linarith) (by linarith)

/-! ### Unpaired-edge analysis (`main.tex:462-477`) -/

/-- Positive-edge unpaired bound (`main.tex:465-471`): for `α ∈ [3/2, 2]` and `x ∈ [1/2, 1]`,
`(α / 2) * (2 x / (1 + x)) + (1 - α / 2) ≤ α x`. -/
theorem unpaired_pos_bound {α x : ℝ} (hα : 3 / 2 ≤ α) (hx : 1 / 2 ≤ x) :
    (α / 2) * (2 * x / (1 + x)) + (1 - α / 2) ≤ α * x := by
  have hden : 0 < 1 + x := by linarith
  have hdiff : α * x - ((α / 2) * (2 * x / (1 + x)) + (1 - α / 2)) =
      (α / 2) * (4 / 3 + (2 * x - 1) * (3 * x + 1) / (3 * (1 + x))) - 1 := by
    field_simp [hden.ne']
    ring
  have hterm : 0 ≤ (2 * x - 1) * (3 * x + 1) / (3 * (1 + x)) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hα0 : 0 ≤ α / 2 := by linarith
  nlinarith

/-- Tightness at `x = 1 / 2` (`main.tex:472`): the unpaired positive-edge inequality holds at
`x = 1 / 2` if and only if `α ≥ 3 / 2`. -/
theorem unpaired_pos_tight_iff {α : ℝ} :
    (α / 2) * (2 * (1 / 2 : ℝ) / (1 + 1 / 2)) + (1 - α / 2) ≤ α * (1 / 2) ↔ 3 / 2 ≤ α := by
  constructor <;> intro h <;> linarith

/-! ### Edge sign assignment and triangle charging definitions (`main.tex:482-507, 556-559`) -/

/-- Positive edges `E⁺ = φ⁻¹(c) ∩ (V_c choose 2)` with respect to color `c` (`main.tex:483`). -/
noncomputable def posEdges {V L : Type*} [Fintype V] [DecidableEq V]
    (φ : CCCInstance V L) (x : StandardLPSol V L) (c : L) :
    Finset (Sym2 V) := by
  classical
  exact ((colorClass x c).offDiag.image (fun p ↦ s(p.1, p.2))).filter fun e ↦
    Sym2.lift ⟨fun u v ↦ φ.edge u v = CCCLabel.color c,
      fun u v ↦ by simp only [φ.symm u v]⟩ e

/-- Negative edges `E⁻ = φ⁻¹(γ) ∩ (V_c choose 2)` with respect to color `c` (`main.tex:483`). -/
noncomputable def negEdges {V L : Type*} [Fintype V] [DecidableEq V]
    (φ : CCCInstance V L) (x : StandardLPSol V L) (c : L) :
    Finset (Sym2 V) := by
  classical
  exact ((colorClass x c).offDiag.image (fun p ↦ s(p.1, p.2))).filter fun e ↦
    Sym2.lift ⟨fun u v ↦ φ.edge u v = CCCLabel.neg,
      fun u v ↦ by simp only [φ.symm u v]⟩ e

/-- Other-color edges `E∘ = φ⁻¹(L \ {c}) ∩ (V_c choose 2)` with respect to color `c`
(`main.tex:483`). -/
noncomputable def otherEdges {V L : Type*} [Fintype V] [DecidableEq V]
    (φ : CCCInstance V L) (x : StandardLPSol V L) (c : L) :
    Finset (Sym2 V) := by
  classical
  exact ((colorClass x c).offDiag.image (fun p ↦ s(p.1, p.2))).filter fun e ↦
    Sym2.lift ⟨fun u v ↦ ∃ d : L, d ≠ c ∧ φ.edge u v = CCCLabel.color d,
      fun u v ↦ by simp only [φ.symm u v]⟩ e

/-- Charging factor `b(uv)` (with third triangle vertex `w` for `uv ∈ E∘`, `eq:ccc_b`,
`main.tex:501-507`), vanishing on the diagonal `u = v`. -/
noncomputable def chargeB {V L : Type*} [DecidableEq L]
    (φ : CCCInstance V L) (x : StandardLPSol V L) (α : ℝ) (c : L) (w u v : V) : ℝ :=
  let scale := α / (1 - α / 2)
  match φ.edge u v with
  | CCCLabel.diag => 0
  | CCCLabel.color d =>
    if d = c then scale * chargeG (x.xe u v c)
    else scale * chargeG (max (1 / 2) (max (1 - x.xe u v c)
      (max (1 - x.xe v w c) (1 - x.xe w u c))))
  | CCCLabel.neg => scale * chargeH (1 - x.xe u v c)

/-- Pivot-independent upper edge budget `B(u, v)` (`main.tex:525, 532, 544`), matching `chargeB`
on `E⁺` and `E⁻` and bounding `chargeB` on `E∘` via `max{1/2, 1-x_{uv}^c, ...} ≤ x_{uv}^{φ(uv)}`. -/
noncomputable def edgeBudget {V L : Type*}
    (φ : CCCInstance V L) (x : StandardLPSol V L) (α : ℝ) (c : L) (u v : V) : ℝ :=
  let scale := α / (1 - α / 2)
  match φ.edge u v with
  | CCCLabel.diag => 0
  | CCCLabel.color d => scale * chargeG (x.xe u v d)
  | CCCLabel.neg => scale * chargeH (1 - x.xe u v c)

/-- `edgeBudget` vanishes on the diagonal `u = v`. -/
@[simp]
theorem edgeBudget_self {V L : Type*}
    (φ : CCCInstance V L) (x : StandardLPSol V L) (α : ℝ) (c : L) (u : V) :
    edgeBudget φ x α c u u = 0 := by
  simp [edgeBudget]

/-- `chargeB` is nonnegative for feasible `x` and `0 ≤ α < 2`. -/
theorem chargeB_nonneg {V L : Type*} [Fintype L] [DecidableEq L]
    (φ : CCCInstance V L) {x : StandardLPSol V L} (hx : StandardLPFeasible x)
    {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α < 2) (c : L) (w u v : V) :
    0 ≤ chargeB φ x α c w u v := by
  have hscale : 0 ≤ α / (1 - α / 2) := div_nonneg hα0 (by linarith)
  unfold chargeB
  cases φ.edge u v with
  | diag => exact le_rfl
  | color d =>
    dsimp only
    split_ifs
    · exact mul_nonneg hscale (chargeG_nonneg (hx.xe_bounds u v c).1)
    · exact mul_nonneg hscale (chargeG_nonneg (le_trans (by norm_num) (le_max_left _ _)))
  | neg =>
    dsimp only
    exact mul_nonneg hscale
      (chargeH_nonneg (by linarith [(hx.xe_bounds u v c).2]) (by linarith [(hx.xe_bounds u v c).1]))

/-- Key domination (`main.tex:543`): for `u ∈ V_c` and `φ(u, v) = color d` with `d ≠ c`,
`max{1/2, 1 - x_{uv}^c, 1 - x_{vw}^c, 1 - x_{wu}^c} ≤ x_{uv}^d`. -/
theorem max_le_xe_of_other_color {V L : Type*} [Fintype V] [Fintype L]
    {x : StandardLPSol V L} (hx : StandardLPFeasible x)
    {c d : L} (hdc : d ≠ c) {u v w : V} (hu : u ∈ colorClass x c) :
    max (1 / 2) (max (1 - x.xe u v c) (max (1 - x.xe v w c) (1 - x.xe w u c))) ≤ x.xe u v d := by
  rw [mem_colorClass] at hu
  have h1 : 1 / 2 ≤ x.xe u v d := by
    have := hx.one_sub_xv_le_xv_of_ne u hdc.symm
    have := hx.evdom u v d
    linarith
  have h2 : 1 - x.xe u v c ≤ x.xe u v d := by
    have := hx.evdom u v c
    have := hx.one_sub_xv_le_xv_of_ne u hdc.symm
    have := hx.evdom u v d
    linarith
  have h3 : 1 - x.xe v w c ≤ x.xe u v d := by
    have := hx.evdom v w c
    have := hx.one_sub_xv_le_xv_of_ne v hdc.symm
    have := hx.evdom_right u v d
    linarith
  have h4 : 1 - x.xe w u c ≤ x.xe u v d := by
    have := hx.evdom_right w u c
    have := hx.one_sub_xv_le_xv_of_ne u hdc.symm
    have := hx.evdom u v d
    linarith
  exact max_le h1 (max_le h2 (max_le h3 h4))

/-- `chargeB` is dominated by the `w`-independent `edgeBudget` for `u ∈ V_c`. -/
theorem chargeB_le_edgeBudget {V L : Type*} [Fintype V] [Fintype L] [DecidableEq L]
    (φ : CCCInstance V L) {x : StandardLPSol V L}
    (hx : StandardLPFeasible x) {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α < 2) (c : L)
    {u : V} (hu : u ∈ colorClass x c) (v w : V) :
    chargeB φ x α c w u v ≤ edgeBudget φ x α c u v := by
  have hscale : 0 ≤ α / (1 - α / 2) := div_nonneg hα0 (by linarith)
  unfold chargeB edgeBudget
  cases hφ : φ.edge u v with
  | diag => exact le_rfl
  | color d =>
    dsimp only
    by_cases hdc : d = c
    · subst hdc; simp
    · rw [ite_eq_right hdc]
      refine mul_le_mul_of_nonneg_left ?_ hscale
      exact chargeG_mono (le_trans (by norm_num) (le_max_left _ _))
        (max_le_xe_of_other_color hx hdc hu)
  | neg => exact le_rfl

/-- Conditional LP charge `e.lp_w(u, v) = (1 - p_{wu} p_{wv}) * b_w(u, v)` (`eq:ccc_elp`,
`main.tex:499`). -/
noncomputable def eLP {V L : Type*} [DecidableEq L]
    (φ : CCCInstance V L) (x : StandardLPSol V L) (rf : RoundingFuncs) (α : ℝ)
    (c : L) (w u v : V) : ℝ :=
  (1 - pivotProb φ x rf c w u * pivotProb φ x rf c w v) * chargeB φ x α c w u v

/-- Triangle algorithm cost `ALG(u, v, w)` (`main.tex:557`). -/
def triALG {V L : Type*} [DecidableEq L]
    (φ : CCCInstance V L) (x : StandardLPSol V L) (rf : RoundingFuncs)
    (c : L) (u v w : V) : ℝ :=
  eCost φ x rf c w u v + eCost φ x rf c u v w + eCost φ x rf c v w u

/-- Triangle LP budget `LP(u, v, w)` (`main.tex:558`). -/
noncomputable def triLP {V L : Type*} [DecidableEq L]
    (φ : CCCInstance V L) (x : StandardLPSol V L) (rf : RoundingFuncs) (α : ℝ)
    (c : L) (u v w : V) : ℝ :=
  eLP φ x rf α c w u v + eLP φ x rf α c u v w + eLP φ x rf α c v w u

/-- Claim at `main.tex:565-572`: `LP(u, v, w) ≥ 0`. -/
theorem triLP_nonneg {V L : Type*} [Fintype L] [DecidableEq L]
    (φ : CCCInstance V L) {x : StandardLPSol V L} (hx : StandardLPFeasible x)
    (rf : RoundingFuncs) {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α < 2) (c : L) (u v w : V) :
    0 ≤ triLP φ x rf α c u v w := by
  have heLP_nn : ∀ a b d : V, 0 ≤ eLP φ x rf α c a b d := by
    intro a b d
    unfold eLP
    have hp1 := pivotProb_mem φ hx rf c a b
    have hp2 := pivotProb_mem φ hx rf c a d
    have hprod : pivotProb φ x rf c a b * pivotProb φ x rf c a d ≤ 1 := by
      nlinarith [hp1.1, hp1.2, hp2.1, hp2.2]
    exact mul_nonneg (by linarith) (chargeB_nonneg φ hx hα0 hα2 c a b d)
  unfold triLP
  linarith [heLP_nn w u v, heLP_nn u v w, heLP_nn v w u]

/-- Claim at `main.tex:565-572`: if `ALG(u, v, w) = 0`, then `ALG(u, v, w) ≤ LP(u, v, w)`. -/
theorem triALG_le_triLP_of_eq_zero {V L : Type*} [Fintype L] [DecidableEq L]
    (φ : CCCInstance V L) {x : StandardLPSol V L}
    (hx : StandardLPFeasible x) (rf : RoundingFuncs) {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α < 2)
    (c : L) {u v w : V} (h0 : triALG φ x rf c u v w = 0) :
    triALG φ x rf c u v w ≤ triLP φ x rf α c u v w := by
  rw [h0]
  exact triLP_nonneg φ hx rf hα0 hα2 c u v w

/-! ### Sufficient condition lemma (`main.tex:516-553`) -/

/-- Sufficient condition (`main.tex:516-553`): if `triALG ≤ triLP` holds on every color class `V_c`
for `α ∈ [3/2, 2)`, then Algorithm 3 (`clusterPivotMix`) achieves expected cost at most
`α * z.obj φ`. -/
theorem clusterPivotMix_expect_obj_le_of_tri {V L : Type*}
    [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    (φ : CCCInstance V L) (z : ClusterLPSol V L)
    (hz : z.Feasible) (rf : RoundingFuncs) {α : ℝ} (hα : 3 / 2 ≤ α) (hα2 : α < 2)
    (htri : ∀ c : L, ∀ u ∈ colorClass z.toStandardLPSol c,
      ∀ v ∈ colorClass z.toStandardLPSol c, ∀ w ∈ colorClass z.toStandardLPSol c,
      triALG φ z.toStandardLPSol rf c u v w ≤ triLP φ z.toStandardLPSol rf α c u v w) :
    pmfExpect (clusterPivotMix φ z hz rf α (by linarith) hα2.le) (fun Φ ↦ (obj φ Φ : ℝ)) ≤
      α * z.obj φ := by
  have hα0 : 0 ≤ α := by linarith
  have h1m_pos : 0 < 1 - α / 2 := by linarith
  let x := z.toStandardLPSol
  have hx : StandardLPFeasible x := hz.toStandardLPFeasible
  have hdisj := pairwise_disjoint_colorClass hx
  rw [clusterPivotMix_expect_obj, pmfExpect_obj_eq_half_sum, pivotBasedRounding_expect_obj,
    ClusterLPSol.obj_eq_standardLPObj, standardLPObj_eq_half_sum]
  -- Step 1: Bound Algorithm 2 on each color class `V_c` using `edgeBudget`.
  have hcolor : ∀ c : L,
      pmfExpect (pivotColorOn φ x hx rf c (colorClass x c))
        (fun Φ ↦ ∑ u ∈ colorClass x c, ∑ v ∈ colorClass x c,
          if φ.edge u v ≠ Φ.val u v then (1 : ℝ) else 0) ≤
      ∑ u ∈ colorClass x c, ∑ v ∈ colorClass x c, edgeBudget φ x α c u v := by
    intro c
    refine pivotColorOn_expect_violations_le φ x hx rf c (edgeBudget φ x α c)
      (edgeBudget_self φ x α c) (fun u hu v hv w hw ↦ ?_) (colorClass x c) Finset.Subset.rfl
    have hle := htri c u hu v hv w hw
    unfold triALG triLP eLP at hle
    have hfac : ∀ a b d : V, 0 ≤ 1 - pivotProb φ x rf c a b * pivotProb φ x rf c a d := by
      intro a b d
      have hp1 := pivotProb_mem φ hx rf c a b
      have hp2 := pivotProb_mem φ hx rf c a d
      nlinarith [hp1.1, hp1.2, hp2.1, hp2.2]
    have h1 := mul_le_mul_of_nonneg_left
      (chargeB_le_edgeBudget φ hx hα0 hα2 c hu v w) (hfac w u v)
    have h2 := mul_le_mul_of_nonneg_left
      (chargeB_le_edgeBudget φ hx hα0 hα2 c hv w u) (hfac u v w)
    have h3 := mul_le_mul_of_nonneg_left
      (chargeB_le_edgeBudget φ hx hα0 hα2 c hw u v) (hfac v w u)
    linarith
  -- Step 2: Combine paired and unpaired Algorithm 2 budgets into a single `(u, v)` double sum.
  have hsum_paired : (∑ c : L, ∑ u ∈ colorClass x c, ∑ v ∈ colorClass x c,
      edgeBudget φ x α c u v) =
      ∑ u : V, ∑ v : V, ∑ c : L,
        if u ∈ colorClass x c ∧ v ∈ colorClass x c then edgeBudget φ x α c u v else 0 := by
    have hrewrite : ∀ c : L, (∑ u ∈ colorClass x c, ∑ v ∈ colorClass x c, edgeBudget φ x α c u v) =
        ∑ u : V, ∑ v : V,
          if u ∈ colorClass x c ∧ v ∈ colorClass x c then edgeBudget φ x α c u v else 0 := by
      intro c
      have hinner : ∀ u : V,
          (∑ v : V, if u ∈ colorClass x c ∧ v ∈ colorClass x c then
            edgeBudget φ x α c u v else 0) =
          if u ∈ colorClass x c then ∑ v ∈ colorClass x c, edgeBudget φ x α c u v else 0 := by
        intro u
        by_cases hu : u ∈ colorClass x c
        · simp only [hu, true_and, ↓reduceIte, ← Finset.sum_filter,
            Finset.filter_mem_eq_inter, Finset.univ_inter]
        · simp [hu]
      simp_rw [hinner, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp_rw [hrewrite]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm)
  have halg2_le :
      (∑ u : V, ∑ v : V,
        if (∃ c : L, u ∈ colorClass x c ∧ v ∈ colorClass x c) then 0
        else if φ.edge u v ≠ CCCLabel.neg ∧ u ≠ v then (1 : ℝ) else 0) +
      (∑ c : L, pmfExpect (pivotColorOn φ x hx rf c (colorClass x c))
        (fun Φ ↦ ∑ u ∈ colorClass x c, ∑ v ∈ colorClass x c,
          if φ.edge u v ≠ Φ.val u v then (1 : ℝ) else 0)) ≤
      ∑ u : V, ∑ v : V,
        ((if (∃ c : L, u ∈ colorClass x c ∧ v ∈ colorClass x c) then 0
          else if φ.edge u v ≠ CCCLabel.neg ∧ u ≠ v then (1 : ℝ) else 0) +
         ∑ c : L,
           if u ∈ colorClass x c ∧ v ∈ colorClass x c then edgeBudget φ x α c u v else 0) := by
    calc (∑ u : V, ∑ v : V,
            if (∃ c : L, u ∈ colorClass x c ∧ v ∈ colorClass x c) then 0
            else if φ.edge u v ≠ CCCLabel.neg ∧ u ≠ v then (1 : ℝ) else 0) +
          (∑ c : L, pmfExpect (pivotColorOn φ x hx rf c (colorClass x c))
            (fun Φ ↦ ∑ u ∈ colorClass x c, ∑ v ∈ colorClass x c,
              if φ.edge u v ≠ Φ.val u v then (1 : ℝ) else 0))
        ≤ (∑ u : V, ∑ v : V,
            if (∃ c : L, u ∈ colorClass x c ∧ v ∈ colorClass x c) then 0
            else if φ.edge u v ≠ CCCLabel.neg ∧ u ≠ v then (1 : ℝ) else 0) +
          (∑ c : L, ∑ u ∈ colorClass x c, ∑ v ∈ colorClass x c, edgeBudget φ x α c u v) :=
            add_le_add le_rfl (Finset.sum_le_sum fun c _ ↦ hcolor c)
      _ = (∑ u : V, ∑ v : V,
            if (∃ c : L, u ∈ colorClass x c ∧ v ∈ colorClass x c) then 0
            else if φ.edge u v ≠ CCCLabel.neg ∧ u ≠ v then (1 : ℝ) else 0) +
          (∑ u : V, ∑ v : V, ∑ c : L,
            if u ∈ colorClass x c ∧ v ∈ colorClass x c then edgeBudget φ x α c u v else 0) := by
            rw [hsum_paired]
      _ = _ := by simp_rw [← Finset.sum_add_distrib]
  -- Step 3: Check the convex combination edge-by-edge for every ordered pair `(u, v)`.
  have hpair : ∀ u v : V,
      (α / 2) * pmfExpect (clusterBasedRounding z hz)
        (fun Φ ↦ if φ.edge u v ≠ Φ.val u v then (1 : ℝ) else 0) +
      (1 - α / 2) *
        ((if (∃ c : L, u ∈ colorClass x c ∧ v ∈ colorClass x c) then 0
          else if φ.edge u v ≠ CCCLabel.neg ∧ u ≠ v then (1 : ℝ) else 0) +
         ∑ c : L, if u ∈ colorClass x c ∧ v ∈ colorClass x c then edgeBudget φ x α c u v else 0) ≤
      α * lpEdgeCost φ x.xe u v := by
    intro u v
    by_cases huv : u = v
    · subst huv
      simp [pmfExpect_const]
    · by_cases hex : ∃ c : L, u ∈ colorClass x c ∧ v ∈ colorClass x c
      · rcases hex with ⟨c₀, hu0, hv0⟩
        have huniq : ∀ c : L, u ∈ colorClass x c ∧ v ∈ colorClass x c → c = c₀ := by
          intro c hc
          by_contra hne
          exact Finset.disjoint_left.1 (hdisj hne) hc.1 hu0
        have hbud : (∑ c : L, if u ∈ colorClass x c ∧ v ∈ colorClass x c then
            edgeBudget φ x α c u v else 0) = edgeBudget φ x α c₀ u v := by
          rw [Finset.sum_eq_single c₀]
          · rw [ite_eq_left ⟨hu0, hv0⟩]
          · intro c _ hne; exact ite_eq_right fun hc ↦ hne (huniq c hc)
          · intro hnot; exact absurd (Finset.mem_univ c₀) hnot
        rw [ite_eq_left ⟨c₀, hu0, hv0⟩, zero_add, hbud]
        -- Case split on `φ.edge u v`: `color d` (covers both `d = c₀` and `d ≠ c₀`) or `neg`.
        cases hφ : φ.edge u v with
        | diag => exact absurd hφ (φ.edge_ne_diag huv)
        | color d =>
          rw [lpEdgeCost_of_color hφ]
          have hprob := (clusterBasedRounding_prob_viol_pos z hz huv d).2
          have hbud_eq : edgeBudget φ x α c₀ u v = (α / (1 - α / 2)) * chargeG (x.xe u v d) := by
            simp [edgeBudget, hφ]
          rw [hbud_eq]
          have hxd_nn : 0 ≤ x.xe u v d := (hx.xe_bounds u v d).1
          have hden : 0 < 1 + x.xe u v d := by linarith
          have hident : (α / 2) * (2 * z.xe u v d / (1 + z.xe u v d)) +
              (1 - α / 2) * ((α / (1 - α / 2)) * chargeG (x.xe u v d)) = α * x.xe u v d := by
            have hxz : z.xe u v d = x.xe u v d := rfl
            rw [hxz]
            unfold chargeG
            field_simp [h1m_pos.ne', hden.ne']
          nlinarith
        | neg =>
          rw [lpEdgeCost_of_neg hφ]
          have hprob := (clusterBasedRounding_prob_viol_neg z hz huv).1
          have hbud_eq : edgeBudget φ x α c₀ u v =
              (α / (1 - α / 2)) * chargeH (1 - x.xe u v c₀) := by
            simp [edgeBudget, hφ]
          rw [hbud_eq, hprob]
          let S := ∑ c : L, (1 - x.xe u v c)
          have hS_eq : ∑ c : L, (1 - z.xe u v c) = S := rfl
          rw [hS_eq]
          have hS_le : S ≤ 1 := hz.sum_one_sub_xe_le_one u v
          have h1m_le_S : 1 - x.xe u v c₀ ≤ S :=
            Finset.single_le_sum (f := fun c : L ↦ 1 - x.xe u v c)
              (fun c _ ↦ by linarith [(hx.xe_bounds u v c).2]) (Finset.mem_univ c₀)
          have hH_le : chargeH (1 - x.xe u v c₀) ≤ chargeH S :=
            chargeH_mono hS_le h1m_le_S
          have hden : 0 < 2 - S := by linarith
          have hident : (α / 2) * (S / (2 - S)) +
              (1 - α / 2) * ((α / (1 - α / 2)) * chargeH S) = α * S := by
            unfold chargeH
            field_simp [h1m_pos.ne', hden.ne']
            ring
          have hscale : (1 - α / 2) * (α / (1 - α / 2)) = α := mul_div_cancel₀ α h1m_pos.ne'
          nlinarith
      · -- Unpaired edge `¬ ∃ c, u ∈ V_c ∧ v ∈ V_c` (`main.tex:462-477`)
        have hsum0 : (∑ c : L, if u ∈ colorClass x c ∧ v ∈ colorClass x c then
            edgeBudget φ x α c u v else 0) = 0 :=
          Finset.sum_eq_zero fun c _ ↦ ite_eq_right fun hc ↦ hex ⟨c, hc⟩
        rw [ite_eq_right hex, hsum0, add_zero]
        cases hφ : φ.edge u v with
        | diag => exact absurd hφ (φ.edge_ne_diag huv)
        | color d =>
          rw [lpEdgeCost_of_color hφ]
          simp only [ne_eq, reduceCtorEq, not_false_eq_true, huv, and_self, ↓reduceIte, mul_one]
          have hprob := (clusterBasedRounding_prob_viol_pos z hz huv d).2
          have hnot : ¬ (x.xv u d < 1 / 2 ∧ x.xv v d < 1 / 2) := fun h ↦
            hex ⟨d, (mem_colorClass x d u).2 h.1, (mem_colorClass x d v).2 h.2⟩
          have hge : 1 / 2 ≤ x.xe u v d := by
            by_cases hu : x.xv u d < 1 / 2
            · exact (not_lt.1 fun hv ↦ hnot ⟨hu, hv⟩).trans (hx.evdom_right u v d)
            · exact (not_lt.1 hu).trans (hx.evdom u v d)
          have hbound := unpaired_pos_bound hα hge
          have hxz : z.xe u v d = x.xe u v d := rfl
          rw [hxz] at hprob
          nlinarith
        | neg =>
          rw [lpEdgeCost_of_neg hφ]
          simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, mul_zero, add_zero]
          have hprob := (clusterBasedRounding_prob_viol_neg z hz huv).2
          have hS_eq : ∑ c : L, (1 - z.xe u v c) = ∑ c : L, (1 - x.xe u v c) := rfl
          rw [hS_eq] at hprob
          have hS_nn : 0 ≤ ∑ c : L, (1 - x.xe u v c) :=
            Finset.sum_nonneg fun c _ ↦ by linarith [(hx.xe_bounds u v c).2]
          nlinarith
  -- Step 4: Sum `hpair` over all `(u, v)` and multiply by `1 / 2`.
  have hsum_all :
      (α / 2) * (∑ u : V, ∑ v : V, pmfExpect (clusterBasedRounding z hz)
        (fun Φ ↦ if φ.edge u v ≠ Φ.val u v then (1 : ℝ) else 0)) +
      (1 - α / 2) * (∑ u : V, ∑ v : V,
        ((if (∃ c : L, u ∈ colorClass x c ∧ v ∈ colorClass x c) then 0
          else if φ.edge u v ≠ CCCLabel.neg ∧ u ≠ v then (1 : ℝ) else 0) +
         ∑ c : L, if u ∈ colorClass x c ∧ v ∈ colorClass x c then edgeBudget φ x α c u v else 0)) ≤
      α * (∑ u : V, ∑ v : V, lpEdgeCost φ x.xe u v) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hpair u v
  calc (α / 2) * ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V, pmfExpect (clusterBasedRounding z hz)
          (fun Φ ↦ if φ.edge u v ≠ Φ.val u v then (1 : ℝ) else 0)) +
        (1 - α / 2) * ((1 / 2 : ℝ) *
          ((∑ u : V, ∑ v : V,
            if (∃ c : L, u ∈ colorClass x c ∧ v ∈ colorClass x c) then 0
            else if φ.edge u v ≠ CCCLabel.neg ∧ u ≠ v then (1 : ℝ) else 0) +
           ∑ c : L, pmfExpect (pivotColorOn φ x hx rf c (colorClass x c))
            (fun Φ ↦ ∑ u ∈ colorClass x c, ∑ v ∈ colorClass x c,
              if φ.edge u v ≠ Φ.val u v then (1 : ℝ) else 0)))
      ≤ (α / 2) * ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V, pmfExpect (clusterBasedRounding z hz)
          (fun Φ ↦ if φ.edge u v ≠ Φ.val u v then (1 : ℝ) else 0)) +
        (1 - α / 2) * ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
          ((if (∃ c : L, u ∈ colorClass x c ∧ v ∈ colorClass x c) then 0
            else if φ.edge u v ≠ CCCLabel.neg ∧ u ≠ v then (1 : ℝ) else 0) +
           ∑ c : L, if u ∈ colorClass x c ∧ v ∈ colorClass x c then
             edgeBudget φ x α c u v else 0)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left halg2_le (by norm_num)) h1m_pos.le)
    _ ≤ α * ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V, lpEdgeCost φ x.xe u v) := by linarith

/-! ### Algebraic inequalities for `α = 18 / 11` (`main.tex:560-639`) -/

/-- `(+, +, -)` triangle inequality (`main.tex:577-599`): for `x, y, z ∈ [0, 1]` with `z ≤ x + y`,
`3 ≤ 9 (g(x) + g(y) + h(1 - z))`. -/
theorem triangle_pos_pos_neg {x y z : ℝ} (hx0 : 0 ≤ x)
    (hy0 : 0 ≤ y) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (htri : z ≤ x + y) :
    (3 : ℝ) ≤ 9 * (chargeG x + chargeG y + chargeH (1 - z)) := by
  let m := (x + y) / 2
  have hm0 : 0 ≤ m := by dsimp [m]; linarith
  have hconv : 2 * chargeG m ≤ chargeG x + chargeG y := chargeG_midpoint_convex hx0 hy0
  by_cases hm : m < 1 / 2
  · have hz_le : z ≤ 2 * m := by dsimp [m]; linarith
    have hH : chargeH (1 - 2 * m) ≤ chargeH (1 - z) := chargeH_one_sub_antitone hz0 hz_le
    have hden1 : 0 < 1 + m := by linarith
    have hden2 : 0 < 1 + 2 * m := by linarith
    have hid : 9 * (2 * chargeG m + chargeH (1 - 2 * m)) - 3 =
        3 * (1 - 2 * m) * (1 + 5 * m) / (2 * (1 + m) * (1 + 2 * m)) := by
      rw [chargeH_one_sub]
      unfold chargeG
      field_simp [hden1.ne', hden2.ne']
      ring
    have hnn : 0 ≤ 3 * (1 - 2 * m) * (1 + 5 * m) / (2 * (1 + m) * (1 + 2 * m)) :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (by positivity)
    linarith
  · have hm_ge : 1 / 2 ≤ m := not_lt.1 hm
    have hg : 1 / 6 ≤ chargeG m := chargeG_half ▸ chargeG_mono (by norm_num) hm_ge
    have hH : 0 ≤ chargeH (1 - z) := chargeH_nonneg (by linarith) (by linarith)
    linarith

/-- `(+, +, ∘)` triangle inequality (`main.tex:600-622`): for `x, y ∈ [0, 1]` and
`M ≥ max{1/2, 1 - x, 1 - y}`, `3 ≤ 9 (g(x) + g(y) + g(M))`. -/
theorem triangle_pos_pos_other {x y M : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hM_half : 1 / 2 ≤ M) (hM_x : 1 - x ≤ M) (hM_y : 1 - y ≤ M) :
    (3 : ℝ) ≤ 9 * (chargeG x + chargeG y + chargeG M) := by
  let m := (x + y) / 2
  have hm0 : 0 ≤ m := by dsimp [m]; linarith
  have hconv : 2 * chargeG m ≤ chargeG x + chargeG y := chargeG_midpoint_convex hx0 hy0
  by_cases hm : m < 1 / 2
  · have hM_ge : 1 - m ≤ M := by dsimp [m]; linarith
    have hgM : chargeG (1 - m) ≤ chargeG M := chargeG_mono (by linarith) hM_ge
    have hden1 : 0 < 1 + m := by linarith
    have hden2 : 0 < 2 - m := by linarith
    have hid : 9 * (2 * chargeG m + chargeG (1 - m)) - 3 =
        3 * ((1 - 2 * m) ^ 2 + 3 * m ^ 2 * (2 - m)) / ((1 + m) * (2 - m)) := by
      unfold chargeG
      have h1m : 1 + (1 - m) = 2 - m := by ring
      rw [h1m]
      field_simp [hden1.ne', hden2.ne']
      ring
    have hnum_nn : 0 ≤ 3 * ((1 - 2 * m) ^ 2 + 3 * m ^ 2 * (2 - m)) := by
      have h1 : 0 ≤ (1 - 2 * m) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ 3 * m ^ 2 * (2 - m) :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg m)) (by linarith)
      linarith
    have hnn : 0 ≤ 3 * ((1 - 2 * m) ^ 2 + 3 * m ^ 2 * (2 - m)) / ((1 + m) * (2 - m)) :=
      div_nonneg hnum_nn (by positivity)
    linarith
  · have hm_ge : 1 / 2 ≤ m := not_lt.1 hm
    have hgm : 1 / 6 ≤ chargeG m := chargeG_half ▸ chargeG_mono (by norm_num) hm_ge
    have hgM : 1 / 6 ≤ chargeG M := chargeG_half ▸ chargeG_mono (by norm_num) hM_half
    linarith

/-! ### Main triangle lemma for `α = 18 / 11` (`main.tex:560-639`) -/

/-- Lemma at `main.tex:560-639`: inequality `eq:triangle` (`triALG ≤ triLP`) holds for
`greedyRoundingFuncs` (`eq:round`) and `α = 18 / 11` on all `u, v, w ∈ V`. -/
theorem greedy_triangle_eighteen_elevenths {V L : Type*} [Fintype L] [DecidableEq L]
    (φ : CCCInstance V L) {x : StandardLPSol V L} (hx : StandardLPFeasible x) (c : L)
    {u v w : V} :
    triALG φ x greedyRoundingFuncs c u v w ≤
      triLP φ x greedyRoundingFuncs (18 / 11) c u v w := by
  classical
  have hscale : (18 / 11 : ℝ) / (1 - (18 / 11) / 2) = 9 := by norm_num
  have hα0 : (0 : ℝ) ≤ 18 / 11 := by norm_num
  have hα2 : (18 / 11 : ℝ) < 2 := by norm_num
  have hp_eq : ∀ a b : V,
      pivotProb φ x greedyRoundingFuncs c a b =
        match φ.edge a b with
        | CCCLabel.diag => 0
        | CCCLabel.color d => if d = c then 0 else 1
        | CCCLabel.neg => 1 := fun a b ↦ rfl
  have he_p : ∀ a b : V, pivotProb φ x greedyRoundingFuncs c a b =
      pivotProb φ x greedyRoundingFuncs c b a := fun a b ↦ pivotProb_symm φ hx _ c a b
  have hb_nn : ∀ a b d : V, 0 ≤ chargeB φ x (18 / 11) c a b d := fun a b d ↦
    chargeB_nonneg φ hx hα0 hα2 c a b d
  have hb_other_ge : ∀ a b d : V, ∀ l : L, φ.edge b d = CCCLabel.color l → l ≠ c →
      (3 / 2 : ℝ) ≤ chargeB φ x (18 / 11) c a b d := by
    intro a b d l hφ hl
    unfold chargeB
    dsimp only
    rw [hφ]
    dsimp only
    rw [ite_eq_right hl, hscale]
    have hg : 1 / 6 ≤ chargeG (max (1 / 2) (max (1 - x.xe b d c)
        (max (1 - x.xe d a c) (1 - x.xe a b c)))) :=
      chargeG_half ▸ chargeG_mono (by norm_num) (le_max_left _ _)
    linarith
  -- Helper for degenerate triangles where two vertices coincide.
  have hself : ∀ a b : V,
      eCost φ x greedyRoundingFuncs c a a b ≤ eLP φ x greedyRoundingFuncs (18 / 11) c a a b := by
    intro a b
    unfold eLP
    rw [eCost_eq, pivotProb_self]
    cases hφ : φ.edge a b with
    | diag =>
      have hab : a = b := (φ.eq_diag_iff a b).1 hφ
      subst hab; simp [chargeB]
    | color d =>
      dsimp only
      by_cases hd : d = c
      · subst hd
        rw [ite_eq_left rfl, hp_eq, hφ]
        dsimp only
        rw [ite_eq_left rfl]
        have := hb_nn a a b; linarith
      · rw [ite_eq_right hd]
        have := hb_other_ge a a b d hφ hd
        linarith
    | neg =>
      dsimp only
      rw [hp_eq, hφ]
      have := hb_nn a a b; linarith
  have heLP_symm : ∀ a b d : V,
      eLP φ x greedyRoundingFuncs (18 / 11) c a b d =
        eLP φ x greedyRoundingFuncs (18 / 11) c a d b := by
    intro a b d
    unfold eLP chargeB
    dsimp only
    rw [φ.symm b d, hx.xe_symm b d c, hx.xe_symm d a c, hx.xe_symm a b c]
    cases φ.edge d b with
    | diag => ring
    | color l =>
      dsimp only
      by_cases hl : l = c
      · simp only [hl, ↓reduceIte]; ring
      · simp only [hl, ↓reduceIte, max_comm (1 - x.xe a d c) (1 - x.xe b a c)]; ring
    | neg => dsimp only; ring
  have heLP_diag : ∀ a b : V, eLP φ x greedyRoundingFuncs (18 / 11) c a b b = 0 := by
    intro a b; simp [eLP, chargeB]
  -- Handle degenerate 2-vertex triangles.
  by_cases huv_eq : u = v
  · subst huv_eq
    unfold triALG triLP
    rw [eCost_self, heLP_diag, zero_add, zero_add, eCost_symm φ x _ c u w u, heLP_symm u w u]
    linarith [hself u w]
  by_cases hvw_eq : v = w
  · subst hvw_eq
    unfold triALG triLP
    rw [eCost_self, heLP_diag, add_zero, add_zero, eCost_symm φ x _ c v u v, heLP_symm v u v]
    linarith [hself v u]
  by_cases hwu_eq : w = u
  · subst hwu_eq
    unfold triALG triLP
    rw [eCost_self, heLP_diag, add_zero, add_zero, eCost_symm φ x _ c w v w, heLP_symm w v w]
    linarith [hself w v]
  -- Distinct vertices `u, v, w`: classify each edge into `+`, `-`, or `∘`.
  have hcase : ∀ a b : V, a ≠ b →
      (φ.edge a b = CCCLabel.color c ∧ pivotProb φ x greedyRoundingFuncs c a b = 0) ∨
      (φ.edge a b = CCCLabel.neg ∧ pivotProb φ x greedyRoundingFuncs c a b = 1) ∨
      (∃ d : L, d ≠ c ∧ φ.edge a b = CCCLabel.color d ∧
        pivotProb φ x greedyRoundingFuncs c a b = 1) := by
    intro a b hab
    cases hφ : φ.edge a b with
    | diag => exact absurd hφ (φ.edge_ne_diag hab)
    | color d =>
      by_cases hd : d = c
      · subst hd; exact Or.inl ⟨rfl, by simp [hp_eq, hφ]⟩
      · exact Or.inr (Or.inr ⟨d, hd, rfl, by simp [hp_eq, hφ, hd]⟩)
    | neg => exact Or.inr (Or.inl ⟨rfl, by simp [hp_eq, hφ]⟩)
  -- Helper lemmas for `(+, +, -)` and `(+, +, ∘)` up to cyclic permutation.
  have hppn : ∀ a b d : V,
      φ.edge a b = CCCLabel.color c → φ.edge b d = CCCLabel.color c →
      φ.edge d a = CCCLabel.neg →
      (3 : ℝ) ≤ chargeB φ x (18 / 11) c d a b + chargeB φ x (18 / 11) c a b d +
        chargeB φ x (18 / 11) c b d a := by
    intro a b d h1 h2 h3
    unfold chargeB
    dsimp only
    rw [h1, h2, h3]
    dsimp only
    rw [ite_eq_left rfl, ite_eq_left rfl, hscale]
    have htri' : x.xe d a c ≤ x.xe a b c + x.xe b d c := hx.triangle a b d c
    have hres := triangle_pos_pos_neg (hx.xe_bounds a b c).1
      (hx.xe_bounds b d c).1 (hx.xe_bounds d a c).1 (hx.xe_bounds d a c).2 htri'
    linarith
  have hppo : ∀ a b d : V, ∀ l : L, l ≠ c →
      φ.edge a b = CCCLabel.color c → φ.edge b d = CCCLabel.color c →
      φ.edge d a = CCCLabel.color l →
      (3 : ℝ) ≤ chargeB φ x (18 / 11) c d a b + chargeB φ x (18 / 11) c a b d +
        chargeB φ x (18 / 11) c b d a := by
    intro a b d l hl h1 h2 h3
    unfold chargeB
    dsimp only
    rw [h1, h2, h3]
    dsimp only
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hl, hscale]
    set M := max (1 / 2) (max (1 - x.xe d a c) (max (1 - x.xe a b c) (1 - x.xe b d c)))
    have hM1 : 1 / 2 ≤ M := le_max_left _ _
    have hM2 : 1 - x.xe a b c ≤ M :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hM3 : 1 - x.xe b d c ≤ M :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hres := triangle_pos_pos_other (hx.xe_bounds a b c).1 (hx.xe_bounds b d c).1
      hM1 hM2 hM3
    linarith
  have hnn1 := hb_nn w u v
  have hnn2 := hb_nn u v w
  have hnn3 := hb_nn v w u
  have hr1 : pivotProb φ x greedyRoundingFuncs c w v = pivotProb φ x greedyRoundingFuncs c v w :=
    he_p w v
  have hr2 : pivotProb φ x greedyRoundingFuncs c u w = pivotProb φ x greedyRoundingFuncs c w u :=
    he_p u w
  have hr3 : pivotProb φ x greedyRoundingFuncs c v u = pivotProb φ x greedyRoundingFuncs c u v :=
    he_p v u
  unfold triALG triLP eLP
  simp_rw [eCost_eq]
  rw [hr1, hr2, hr3]
  rcases hcase u v huv_eq with ⟨h1, hp1⟩ | ⟨h1, hp1⟩ | ⟨d1, hd1, h1, hp1⟩ <;>
  rcases hcase v w hvw_eq with ⟨h2, hp2⟩ | ⟨h2, hp2⟩ | ⟨d2, hd2, h2, hp2⟩ <;>
  rcases hcase w u hwu_eq with ⟨h3, hp3⟩ | ⟨h3, hp3⟩ | ⟨d3, hd3, h3, hp3⟩
  all_goals
    simp only [h1, h2, h3, hp1, hp2, hp3, ↓reduceIte]
    try simp only [hd1, ↓reduceIte]
    try simp only [hd2, ↓reduceIte]
    try simp only [hd3, ↓reduceIte]
    first
    | linarith
    | linarith [hppn u v w h1 h2 h3]
    | linarith [hppn v w u h2 h3 h1]
    | linarith [hppn w u v h3 h1 h2]
    | linarith [hppo u v w d3 hd3 h1 h2 h3]
    | linarith [hppo v w u d1 hd1 h2 h3 h1]
    | linarith [hppo w u v d2 hd2 h3 h1 h2]
    | linarith [hb_other_ge w u v d1 h1 hd1]
    | linarith [hb_other_ge u v w d2 h2 hd2]
    | linarith [hb_other_ge v w u d3 h3 hd3]
    | linarith [hb_other_ge w u v d1 h1 hd1, hb_other_ge u v w d2 h2 hd2]
    | linarith [hb_other_ge u v w d2 h2 hd2, hb_other_ge v w u d3 h3 hd3]
    | linarith [hb_other_ge v w u d3 h3 hd3, hb_other_ge w u v d1 h1 hd1]

/-- Main rounding theorem (`main.tex:455, 641`): Algorithm 3 (`clusterPivotMix`) with `α = 18 / 11`
and `greedyRoundingFuncs` achieves expected cost at most `(18 / 11) * z.obj φ` for any feasible
Chromatic Cluster LP solution `z`. -/
theorem clusterPivotMix_expect_obj_le_eighteen_elevenths {V L : Type*}
    [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    (φ : CCCInstance V L) (z : ClusterLPSol V L) (hz : z.Feasible) :
    pmfExpect (clusterPivotMix φ z hz greedyRoundingFuncs (18 / 11)
        (by norm_num) (by norm_num))
      (fun Φ ↦ (obj φ Φ : ℝ)) ≤ (18 / 11 : ℝ) * z.obj φ :=
  clusterPivotMix_expect_obj_le_of_tri φ z hz greedyRoundingFuncs (by norm_num) (by norm_num)
    (fun c _ _ _ _ _ _ ↦ greedy_triangle_eighteen_elevenths φ hz.toStandardLPFeasible c)

end Papers.arxiv_2507_15417
