module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Byeonguk Kang, Hwi Kim, Hee-Kap Ahn,
   "Guarding Terrains with Guards on a Line", arXiv:2505.02373,
   https://arxiv.org/abs/2505.02373. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2505_02373.BATCGuards

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# BATC Altitude Optimization Envelope Geometry (Lemma 20 & Pass 1)

This module formalizes **Lemma 20** (`lem:BATC.lowest_verex_properties`, `main.tex:1177-1184`)
together with its unbounded-domain counterexample (`lemma20_unbounded_counterexample`), and builds
the $O(n)$-time right-to-left positive-slope lower envelope in $(h, x)$-coordinates (Pass 1 of
**Lemma 21**, `main.tex:1199-1204`) using `Deque`.

## Main definitions

- `Papers.arxiv_2505_02373.Terrain.IsPosFullNegPrefixLowestVert`: canonical lowest vertex of
  $\mathcal{E}^+(i, n) \cap \mathcal{E}^-(i, j) \cap \{y \ge y(T)\}$.
- `Papers.arxiv_2505_02373.Terrain.posEdgeInvLine`, `negEdgeInvLine`, `posXUpper`: exact
  $(h, x)$-coordinate boundary of $\mathcal{E}^+(i, n)$ and $\mathcal{E}^-(i, j)$.
- `Papers.arxiv_2505_02373.Terrain.PosInvEnvInv`: deque invariant for the lower envelope of
  positive-edge inverse lines on $[y(T), \mathrm{hi})$.
- `Papers.arxiv_2505_02373.Terrain.insertPosInvEdgeM`: $O(1)$-amortized right-to-left edge
  insertion into the Pass 1 lower-envelope deque.

## Main results

- `Papers.arxiv_2505_02373.Terrain.lowestVertex_eq_posFull_inter_negPrefix`: **Lemma 20**
  (`lem:BATC.lowest_verex_properties`, `main.tex:1177-1184`).
- `Papers.arxiv_2505_02373.lemma20_unbounded_counterexample`: concrete 4-vertex terrain showing
  that restricting to $\{y \ge y(T)\}$ is necessary for Lemma 20.
- `Papers.arxiv_2505_02373.Terrain.exists_mem_subchainRegion_iff_neg_le_posXUpper`: exact
  feasibility equivalence in $(h, x)$-coordinates.
- `Papers.arxiv_2505_02373.Terrain.insertPosInvEdgeM_spec`, `insertPosInvEdgeM_pot`: correctness
  and amortized potential bound for right-to-left positive-edge insertion.
-/

public section

namespace Papers.arxiv_2505_02373

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM

namespace Terrain

variable (T : Terrain)

/-! ### Lemma 20: $w(i, j)$ as lowest vertex of $\mathcal{E}^+(i, n) \cap \mathcal{E}^-(i, j)$ -/

/-- Specification of the canonical lowest vertex of
$\mathcal{E}^+(i, n) \cap \mathcal{E}^-(i, j) \cap \{y \ge y(T)\}$ (`main.tex:1178`). -/
def IsPosFullNegPrefixLowestVert (i j : ℕ) (hi : i < T.n) (w : ℝ × ℝ) : Prop :=
  T.maxY ≤ w.2 ∧ (T.verts ⟨i, hi⟩).1 ≤ w.1 ∧
  w ∈ T.posHalfPlanes i (T.n - 1) ∩ T.negHalfPlanes i j ∧
  ∀ u : ℝ × ℝ, T.maxY ≤ u.2 → u ∈ T.posHalfPlanes i (T.n - 1) ∩ T.negHalfPlanes i j →
    w.2 ≤ u.2 ∧ (u.2 = w.2 → (T.verts ⟨i, hi⟩).1 ≤ u.1 → w.1 ≤ u.1)

/-- Characterization of `IsPosFullNegPrefixLowestVert`. -/
theorem isPosFullNegPrefixLowestVert_iff (i j : ℕ) (hi : i < T.n) (w : ℝ × ℝ) :
    T.IsPosFullNegPrefixLowestVert i j hi w ↔
      T.maxY ≤ w.2 ∧ (T.verts ⟨i, hi⟩).1 ≤ w.1 ∧
      w ∈ T.posHalfPlanes i (T.n - 1) ∩ T.negHalfPlanes i j ∧
      ∀ u : ℝ × ℝ, T.maxY ≤ u.2 → u ∈ T.posHalfPlanes i (T.n - 1) ∩ T.negHalfPlanes i j →
        w.2 ≤ u.2 ∧ (u.2 = w.2 → (T.verts ⟨i, hi⟩).1 ≤ u.1 → w.1 ≤ u.1) := Iff.rfl

/-- Any point `u ∈ E(i, j)` with `u.2 ≥ T.maxY` and `u.1 ≤ x(v_j)` automatically satisfies every
positive-slope edge `e ≥ j`, hence lies in `E^+(i, n - 1) ∩ E^-(i, j)`. -/
theorem mem_posFull_inter_negPrefix_of_subchainRegion {i j : ℕ} (hj : j < T.n)
    {u : ℝ × ℝ} (hu : T.maxY ≤ u.2) (hux : u.1 ≤ (T.verts ⟨j, hj⟩).1)
    (hm : u ∈ T.subchainRegion i j) :
    u ∈ T.posHalfPlanes i (T.n - 1) ∩ T.negHalfPlanes i j := by
  have ⟨hpos, hneg⟩ := (T.mem_subchainRegion_iff_pos_neg hu).mp hm
  refine ⟨(T.mem_posHalfPlanes_iff i (T.n - 1) u).mpr fun e h1 _ h3 => ?_, hneg⟩
  rcases lt_or_ge e.val j with hlt | hge
  · exact (T.mem_posHalfPlanes_iff i j u).mp hpos e h1 hlt h3
  · rw [T.mem_edgeUpperHalfPlane_iff, T.edgeLine_eq]
    have hvj : (T.verts ⟨j, hj⟩).1 ≤ (T.leftVert e).1 := by
      rw [T.leftVert_eq]; exact T.strictMono_x.monotone hge
    have hmul : T.edgeSlope e * (u.1 - (T.leftVert e).1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h3.le (sub_nonpos.mpr (hux.trans hvj))
    linarith [T.point_y_le_maxY (T.leftVert_mem_graph e)]

/-- Conversely, on `{y ≥ T.maxY}`, `E^+(i, n - 1) ∩ E^-(i, j) ⊆ E(i, j)` for any `j < T.n`. -/
theorem mem_subchainRegion_of_posFull_inter_negPrefix {i j : ℕ} (hj : j < T.n)
    {u : ℝ × ℝ} (hu : T.maxY ≤ u.2)
    (hm : u ∈ T.posHalfPlanes i (T.n - 1) ∩ T.negHalfPlanes i j) :
    u ∈ T.subchainRegion i j := by
  rw [T.mem_subchainRegion_iff_pos_neg hu]
  refine ⟨(T.mem_posHalfPlanes_iff i j u).mpr fun e h1 h2 h3 =>
    (T.mem_posHalfPlanes_iff i (T.n - 1) u).mp hm.1 e h1 (by omega) h3, hm.2⟩

/-- **Lemma 20** (`lem:BATC.lowest_verex_properties`, `main.tex:1177-1184`): for any vertex indices
`i ≤ j < T.n`, the canonical lowest vertex $w(i, j)$ of $\mathcal{E}(i, j) \cap \{y \ge y(T)\}$
coincides with the canonical lowest vertex of
$\mathcal{E}^+(i, n) \cap \mathcal{E}^-(i, j) \cap \{y \ge y(T)\}$. -/
theorem lowestVertex_eq_posFull_inter_negPrefix {i j : ℕ} (hi : i < T.n) (hj : j < T.n)
    (hij : i ≤ j) (w : ℝ × ℝ) :
    T.IsSubchainLowestVert i j hi w ↔ T.IsPosFullNegPrefixLowestVert i j hi w := by
  rw [T.isSubchainLowestVert_iff, T.isPosFullNegPrefixLowestVert_iff]
  constructor
  · intro hw
    have hwx : w.1 ≤ (T.verts ⟨j, hj⟩).1 :=
      T.isSubchainLowestVert_x_le hj hij ((T.isSubchainLowestVert_iff i j hi w).mpr hw)
    refine ⟨hw.1, hw.2.1, T.mem_posFull_inter_negPrefix_of_subchainRegion hj hw.1 hwx hw.2.2.1,
      fun u hu hm => hw.2.2.2 u hu (T.mem_subchainRegion_of_posFull_inter_negPrefix hj hu hm)⟩
  · rintro ⟨hw1, hw2, hwm, hwmin⟩
    refine ⟨hw1, hw2, T.mem_subchainRegion_of_posFull_inter_negPrefix hj hw1 hwm,
      fun u hu hm => ?_⟩
    obtain ⟨hix, hxj, hcm⟩ := T.subchainRegion_clamp_x hi hj hij hu hm
    set x' := max (T.verts ⟨i, hi⟩).1 (min (T.verts ⟨j, hj⟩).1 u.1)
    have hcm' : (x', u.2) ∈ T.subchainRegion i j := hcm
    have hmem' := T.mem_posFull_inter_negPrefix_of_subchainRegion (u := (x', u.2)) hj hu hxj hcm'
    have ⟨hy, hx⟩ := hwmin (x', u.2) hu hmem'
    refine ⟨hy, fun heq hui => (hx heq hix).trans ?_⟩
    dsimp only [x']
    exact max_le hui (min_le_right _ _)

/-- Feasibility equivalence from **Lemma 20**: for `h ≥ T.maxY` and `i ≤ j < T.n`,
`E(i, j) ∩ L(h) ≠ ∅ ↔ (E^+(i, n - 1) ∩ E^-(i, j)) ∩ L(h) ≠ ∅`. -/
theorem exists_mem_subchainRegion_iff_posFull_negPrefix {i j : ℕ} (hi : i < T.n) (hj : j < T.n)
    (hij : i ≤ j) {h : ℝ} (hh : T.maxY ≤ h) :
    (∃ x : ℝ, (x, h) ∈ T.subchainRegion i j) ↔
    ∃ x : ℝ, (x, h) ∈ T.posHalfPlanes i (T.n - 1) ∩ T.negHalfPlanes i j := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨_, hxj, hcm⟩ := T.subchainRegion_clamp_x hi hj hij hh hx
    exact ⟨_, T.mem_posFull_inter_negPrefix_of_subchainRegion hj hh hxj hcm⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, T.mem_subchainRegion_of_posFull_inter_negPrefix hj hh hx⟩

/-! ### $(h, x)$-coordinate representation of $\mathcal{E}^+(i, n)$ and $\mathcal{E}^-(i, j)$ -/

/-- Inverse affine line $x_e(h) = m_e^{-1} h + (x(v_e) - y(v_e) / m_e)$ of a positive-slope
terrain edge `e`, giving the exact upper bound on $x$ for $(x, h) \in H^+(e)$. -/
noncomputable def posEdgeInvLine (e : Fin T.numEdges) : AffineLine :=
  ⟨(T.edgeSlope e)⁻¹, (T.leftVert e).1 - (T.leftVert e).2 / T.edgeSlope e⟩

/-- Inverse affine line $x_e(h) = m_e^{-1} h + (x(v_e) - y(v_e) / m_e)$ of a negative-slope
terrain edge `e`, giving the exact lower bound on $x$ for $(x, h) \in H^+(e)$. -/
noncomputable def negEdgeInvLine (e : Fin T.numEdges) : AffineLine :=
  ⟨(T.edgeSlope e)⁻¹, (T.leftVert e).1 - (T.leftVert e).2 / T.edgeSlope e⟩

/-- Slope of `posEdgeInvLine e` is `(T.edgeSlope e)⁻¹`. -/
theorem posEdgeInvLine_a (e : Fin T.numEdges) :
    (T.posEdgeInvLine e).a = (T.edgeSlope e)⁻¹ := by rfl

/-- Slope of `negEdgeInvLine e` is `(T.edgeSlope e)⁻¹`. -/
theorem negEdgeInvLine_a (e : Fin T.numEdges) :
    (T.negEdgeInvLine e).a = (T.edgeSlope e)⁻¹ := by rfl

/-- Exact evaluation formula for `posEdgeInvLine`. -/
theorem posEdgeInvLine_eval (e : Fin T.numEdges) (h : ℝ) :
    (T.posEdgeInvLine e).eval h = (T.leftVert e).1 + (h - (T.leftVert e).2) / T.edgeSlope e := by
  rw [AffineLine.eval_eq]; unfold posEdgeInvLine; dsimp only; ring

/-- Exact evaluation formula for `negEdgeInvLine`. -/
theorem negEdgeInvLine_eval (e : Fin T.numEdges) (h : ℝ) :
    (T.negEdgeInvLine e).eval h = (T.leftVert e).1 + (h - (T.leftVert e).2) / T.edgeSlope e := by
  rw [AffineLine.eval_eq]; unfold negEdgeInvLine; dsimp only; ring

/-- Positive-slope half-plane membership in $(h, x)$-coordinates:
`T.edgeLine e x ≤ h ↔ x ≤ (T.posEdgeInvLine e).eval h`. -/
theorem edgeLine_le_iff_le_posEdgeInvLine {e : Fin T.numEdges} (hpos : 0 < T.edgeSlope e)
    (x h : ℝ) : T.edgeLine e x ≤ h ↔ x ≤ (T.posEdgeInvLine e).eval h := by
  rw [T.edgeLine_eq, T.posEdgeInvLine_eval]
  constructor
  · intro hle
    have h1 : x - (T.leftVert e).1 ≤ (h - (T.leftVert e).2) / T.edgeSlope e := by
      rw [le_div_iff₀ hpos]; linarith
    linarith
  · intro hle
    have h1 : x - (T.leftVert e).1 ≤ (h - (T.leftVert e).2) / T.edgeSlope e := by linarith
    rw [le_div_iff₀ hpos] at h1; linarith

/-- Negative-slope half-plane membership in $(h, x)$-coordinates:
`T.edgeLine e x ≤ h ↔ (T.negEdgeInvLine e).eval h ≤ x`. -/
theorem edgeLine_le_iff_negEdgeInvLine_le {e : Fin T.numEdges} (hneg : T.edgeSlope e < 0)
    (x h : ℝ) : T.edgeLine e x ≤ h ↔ (T.negEdgeInvLine e).eval h ≤ x := by
  rw [T.edgeLine_eq, T.negEdgeInvLine_eval]
  have hneg' : 0 < -T.edgeSlope e := by linarith
  constructor
  · intro hle
    have h1 : -(h - (T.leftVert e).2) / (-T.edgeSlope e) ≤ x - (T.leftVert e).1 := by
      rw [div_le_iff₀ hneg']; linarith
    have hdiv : -(h - (T.leftVert e).2) / (-T.edgeSlope e) =
        (h - (T.leftVert e).2) / T.edgeSlope e := by rw [neg_div_neg_eq]
    linarith
  · intro hle
    have hdiv : -(h - (T.leftVert e).2) / (-T.edgeSlope e) =
        (h - (T.leftVert e).2) / T.edgeSlope e := by rw [neg_div_neg_eq]
    have h1 : -(h - (T.leftVert e).2) / (-T.edgeSlope e) ≤ x - (T.leftVert e).1 := by linarith
    rw [div_le_iff₀ hneg'] at h1; linarith

/-- Rightmost $x$-coordinate in $\mathcal{E}^+(i, n)$ at altitude `h`, as a `WithTop ℝ`
(returning `⊤` when no positive-slope edge lies in `[i, n - 1)`). -/
noncomputable def posXUpper (i : ℕ) (h : ℝ) : WithTop ℝ :=
  (Finset.univ.filter fun e : Fin T.numEdges => i ≤ e.val ∧ 0 < T.edgeSlope e).inf
    (fun e => ((T.posEdgeInvLine e).eval h : WithTop ℝ))

/-- Characterization of `x ≤ T.posXUpper i h` via `posHalfPlanes`. -/
theorem coe_le_posXUpper_iff {i : ℕ} {x h : ℝ} :
    (x : WithTop ℝ) ≤ T.posXUpper i h ↔ (x, h) ∈ T.posHalfPlanes i (T.n - 1) := by
  unfold posXUpper
  rw [Finset.le_inf_iff, T.mem_posHalfPlanes_iff]
  constructor
  · intro hall e h1 _ h3
    rw [T.mem_edgeUpperHalfPlane_iff, T.edgeLine_le_iff_le_posEdgeInvLine h3]
    exact WithTop.coe_le_coe.mp (hall e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h3⟩))
  · intro hall e he
    have ⟨h1, h3⟩ := (Finset.mem_filter.mp he).2
    rw [WithTop.coe_le_coe, ← T.edgeLine_le_iff_le_posEdgeInvLine h3]
    exact (T.mem_edgeUpperHalfPlane_iff e _).mp (hall e h1 e.isLt h3)

/-- Any positive-slope edge `e ≥ i` upper-bounds `T.posXUpper i h`. -/
theorem posXUpper_le_edge {i : ℕ} {e : Fin T.numEdges} (h1 : i ≤ e.val) (h3 : 0 < T.edgeSlope e)
    (h : ℝ) : T.posXUpper i h ≤ ((T.posEdgeInvLine e).eval h : WithTop ℝ) :=
  Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h3⟩)

/-- `T.posXUpper i h = ⊤` iff no edge `e ≥ i` has strictly positive slope. -/
theorem posXUpper_eq_top_iff (i : ℕ) (h : ℝ) :
    T.posXUpper i h = ⊤ ↔ ∀ e : Fin T.numEdges, i ≤ e.val → ¬ 0 < T.edgeSlope e := by
  unfold posXUpper
  rw [Finset.inf_eq_top_iff]
  constructor
  · intro hall e h1 h3
    have := hall e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h3⟩)
    simp at this
  · intro hall e he
    have ⟨h1, h3⟩ := (Finset.mem_filter.mp he).2
    exact (hall e h1 h3).elim

/-- Monotonicity of `posXUpper` in `h`: higher altitude relaxes the right boundary. -/
theorem posXUpper_mono_h (i : ℕ) {h₁ h₂ : ℝ} (hle : h₁ ≤ h₂) :
    T.posXUpper i h₁ ≤ T.posXUpper i h₂ := by
  unfold posXUpper
  rw [Finset.le_inf_iff]
  intro e he
  have ⟨h1, h3⟩ := (Finset.mem_filter.mp he).2
  refine (Finset.inf_le he).trans ?_
  rw [WithTop.coe_le_coe, T.posEdgeInvLine_eval, T.posEdgeInvLine_eval]
  have : (h₁ - (T.leftVert e).2) / T.edgeSlope e ≤ (h₂ - (T.leftVert e).2) / T.edgeSlope e :=
    div_le_div_of_nonneg_right (by linarith) h3.le
  linarith

/-- Step identity for `posXUpper` when prepending edge `e` from the right. -/
theorem posXUpper_step (e : Fin T.numEdges) (h : ℝ) :
    T.posXUpper e.val h =
      if 0 < T.edgeSlope e then
        min ((T.posEdgeInvLine e).eval h : WithTop ℝ) (T.posXUpper (e.val + 1) h)
      else T.posXUpper (e.val + 1) h := by
  apply le_antisymm
  · split_ifs with hpos
    · refine le_min (T.posXUpper_le_edge le_rfl hpos h) ?_
      unfold posXUpper; rw [Finset.le_inf_iff]
      intro r hr; have ⟨hr1, hr3⟩ := (Finset.mem_filter.mp hr).2
      exact Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hr3⟩)
    · unfold posXUpper; rw [Finset.le_inf_iff]
      intro r hr; have ⟨hr1, hr3⟩ := (Finset.mem_filter.mp hr).2
      exact Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hr3⟩)
  · unfold posXUpper; rw [Finset.le_inf_iff]
    intro r hr; have ⟨hr1, hr3⟩ := (Finset.mem_filter.mp hr).2
    rcases hr1.eq_or_lt with heq | hlt
    · have hre : r = e := Fin.ext heq.symm
      rw [hre] at hr3 ⊢
      simp only [hr3, ↓reduceIte]; exact min_le_left _ _
    · have hm : ((Finset.univ.filter fun e' : Fin T.numEdges =>
          e.val + 1 ≤ e'.val ∧ 0 < T.edgeSlope e').inf
            (fun e' => ((T.posEdgeInvLine e').eval h : WithTop ℝ))) ≤
          ((T.posEdgeInvLine r).eval h : WithTop ℝ) :=
        Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hr3⟩)
      split_ifs
      · exact (min_le_right _ _).trans hm
      · exact hm

/-- Exact feasibility equivalence in $(h, x)$-coordinates (combining **Lemma 20** with
`posXUpper` and `negEdgeInvLine`): for `i ≤ j < T.n` and `h ≥ T.maxY`,
`E(i, j) ∩ L(h) ≠ ∅` iff every negative-slope edge `e ∈ [i, j)` satisfies
`negEdgeInvLine e h ≤ posXUpper i h`. -/
theorem exists_mem_subchainRegion_iff_neg_le_posXUpper {i j : ℕ} (hi : i < T.n) (hj : j < T.n)
    (hij : i ≤ j) {h : ℝ} (hh : T.maxY ≤ h) :
    (∃ x : ℝ, (x, h) ∈ T.subchainRegion i j) ↔
    ∀ e : Fin T.numEdges, i ≤ e.val → e.val < j → T.edgeSlope e < 0 →
      ((T.negEdgeInvLine e).eval h : WithTop ℝ) ≤ T.posXUpper i h := by
  rw [T.exists_mem_subchainRegion_iff_posFull_negPrefix hi hj hij hh]
  constructor
  · rintro ⟨x, hpos, hneg⟩ e h1 h2 h3
    have hx_le : (x : WithTop ℝ) ≤ T.posXUpper i h := T.coe_le_posXUpper_iff.mpr hpos
    have hne_le : (T.negEdgeInvLine e).eval h ≤ x :=
      (T.edgeLine_le_iff_negEdgeInvLine_le h3 x h).mp
        ((T.mem_edgeUpperHalfPlane_iff e _).mp ((T.mem_negHalfPlanes_iff i j _).mp hneg e h1 h2 h3))
    exact (WithTop.coe_le_coe.mpr hne_le).trans hx_le
  · intro hall
    cases htop : T.posXUpper i h with
    | top =>
      refine ⟨T.xMax, T.coe_le_posXUpper_iff.mp (by rw [htop]; exact le_top),
        (T.mem_negHalfPlanes_iff i j _).mpr fun e h1 h2 h3 => ?_⟩
      rw [T.mem_edgeUpperHalfPlane_iff]
      have hR_le : (T.rightVert e).1 ≤ T.xMax := by
        rw [T.rightVert_eq]; exact T.vert_x_le_xMax _
      have hR_eq : T.edgeLine e T.xMax =
          (T.rightVert e).2 + T.edgeSlope e * (T.xMax - (T.rightVert e).1) := by
        rw [← T.edgeLine_right e, T.edgeLine_eq, T.edgeLine_eq]; ring
      rw [hR_eq]
      have hmul : T.edgeSlope e * (T.xMax - (T.rightVert e).1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h3.le (sub_nonneg.mpr hR_le)
      linarith [T.point_y_le_maxY (T.rightVert_mem_graph e)]
    | coe x =>
      refine ⟨x, T.coe_le_posXUpper_iff.mp (by rw [htop]),
        (T.mem_negHalfPlanes_iff i j _).mpr fun e h1 h2 h3 => ?_⟩
      rw [T.mem_edgeUpperHalfPlane_iff, T.edgeLine_le_iff_negEdgeInvLine_le h3]
      have hle := hall e h1 h2 h3
      rw [htop, WithTop.coe_le_coe] at hle
      exact hle

/-! ### Slope dominance in $(h, x)$-coordinates (right-to-left counterpart of Lemma 19) -/

/-- Inverse-line slope dominance: if `e₀ ≤ r` are positive-slope edges and `e₀` maximizes
terrain slope over `[e₀, r]`, then `posEdgeInvLine e₀ h ≤ posEdgeInvLine r h` for all
`h ≥ T.maxY`. -/
theorem posEdgeInvLine_le_of_max_slope {e₀ r : Fin T.numEdges} (hle : e₀.val ≤ r.val)
    (hpos₀ : 0 < T.edgeSlope e₀) (hposr : 0 < T.edgeSlope r)
    (hmax : ∀ q : Fin T.numEdges, e₀.val ≤ q.val → q.val ≤ r.val → T.edgeSlope q ≤ T.edgeSlope e₀)
    {h : ℝ} (hh : T.maxY ≤ h) :
    (T.posEdgeInvLine e₀).eval h ≤ (T.posEdgeInvLine r).eval h := by
  set x := (T.posEdgeInvLine r).eval h
  have hxr : (T.leftVert r).1 ≤ x := by
    dsimp only [x]; rw [T.posEdgeInvLine_eval]
    have h1 : 0 ≤ (h - (T.leftVert r).2) / T.edgeSlope r :=
      div_nonneg (by linarith [T.point_y_le_maxY (T.leftVert_mem_graph r)]) hposr.le
    linarith
  have hr_eq : T.edgeLine r x = h := by
    dsimp only [x]; rw [T.edgeLine_eq, T.posEdgeInvLine_eval]
    field_simp [hposr.ne']; ring
  have hle_line : h ≤ T.edgeLine e₀ x := hr_eq ▸ T.edgeLine_le_of_max_slope hle hmax hxr
  rw [T.edgeLine_eq] at hle_line
  rw [T.posEdgeInvLine_eval]
  have h1 : (h - (T.leftVert e₀).2) / T.edgeSlope e₀ ≤ x - (T.leftVert e₀).1 := by
    rw [div_le_iff₀ hpos₀]; linarith
  linarith

/-- Prefix-max dominance: for any positive edges `e₀ < r` with `m_r ≤ m_{e₀}`, either
`posEdgeInvLine e₀` itself dominates `r` on all `h ≥ T.maxY`, or some intermediate edge `q* > e₀`
with strictly larger terrain slope `m_{q*} > m_{e₀}` (smaller inverse slope) dominates `r` on all
`h ≥ T.maxY`. -/
theorem posEdgeInvLine_dominated_by_prefix_max {e₀ r : Fin T.numEdges} (hlt : e₀.val < r.val)
    (hpos₀ : 0 < T.edgeSlope e₀) (hposr : 0 < T.edgeSlope r) :
    (∀ h : ℝ, T.maxY ≤ h → (T.posEdgeInvLine e₀).eval h ≤ (T.posEdgeInvLine r).eval h) ∨
    ∃ q : Fin T.numEdges, e₀.val < q.val ∧ T.edgeSlope e₀ < T.edgeSlope q ∧
      ∀ h : ℝ, T.maxY ≤ h → (T.posEdgeInvLine q).eval h ≤ (T.posEdgeInvLine r).eval h := by
  let S : Finset (Fin T.numEdges) := Finset.univ.filter fun q => e₀.val ≤ q.val ∧ q.val ≤ r.val
  have hne : S.Nonempty := ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hlt.le⟩⟩
  obtain ⟨q, hq_mem, hq_max⟩ := Finset.exists_max_image S (fun q => T.edgeSlope q) hne
  have ⟨hq1, hq2⟩ := (Finset.mem_filter.mp hq_mem).2
  have he₀_le : T.edgeSlope e₀ ≤ T.edgeSlope q :=
    hq_max e₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hlt.le⟩)
  rcases he₀_le.eq_or_lt with heq | hgt
  · left
    intro h hh
    exact T.posEdgeInvLine_le_of_max_slope hlt.le hpos₀ hposr
      (fun u hu1 hu2 => (hq_max u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1, hu2⟩)).trans
        heq.symm.le) hh
  · right
    have hq_gt : e₀.val < q.val := lt_of_le_of_ne hq1 (fun heq => by
      have : q = e₀ := Fin.ext heq.symm; rw [this] at hgt; exact lt_irrefl _ hgt)
    refine ⟨q, hq_gt, hgt, fun h hh => T.posEdgeInvLine_le_of_max_slope hq2 (hpos₀.trans hgt) hposr
      (fun u hu1 hu2 => hq_max u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq1.trans hu1, hu2⟩))
      hh⟩

/-! ### Pass 1: Right-to-left lower-envelope deque in $(h, x)$-coordinates -/

/-- Deque invariant for the lower envelope of `{posEdgeInvLine e | s ≤ e < n - 1, m_e > 0}` on
`[T.maxY, hi)`, stored from `front` (smallest slope `a = 1 / m_e`, highest `h`) to `back`
(largest slope `a = 1 / m_e`, lowest `h = T.maxY`). -/
def PosInvEnvInv (s : ℕ) (hi : WithTop ℝ) (L : List AffineLine) : Prop :=
  L.Pairwise (fun a b => a.a < b.a) ∧
  (∀ f ∈ L, ∃ e : Fin T.numEdges, s ≤ e.val ∧ 0 < T.edgeSlope e ∧ f = T.posEdgeInvLine e) ∧
  (∀ a b rest, L = a :: b :: rest → (lineInterX a b : WithTop ℝ) < hi) ∧
  (∀ l₁ a b c l₂, L = l₁ ++ a :: b :: c :: l₂ → lineInterX b c < lineInterX a b) ∧
  (∀ pre a b, L = pre ++ [a, b] → T.maxY < lineInterX a b) ∧
  (L = [] → ∀ h : ℝ, T.posXUpper s h = ⊤) ∧
  (L ≠ [] → ∀ h : ℝ, T.maxY ≤ h → (h : WithTop ℝ) < hi →
    ∃ f ∈ L, T.posXUpper s h = (f.eval h : WithTop ℝ))

/-- Characterization of `PosInvEnvInv`. -/
theorem posInvEnvInv_iff (s : ℕ) (hi : WithTop ℝ) (L : List AffineLine) :
    T.PosInvEnvInv s hi L ↔
      L.Pairwise (fun a b => a.a < b.a) ∧
      (∀ f ∈ L, ∃ e : Fin T.numEdges, s ≤ e.val ∧ 0 < T.edgeSlope e ∧ f = T.posEdgeInvLine e) ∧
      (∀ a b rest, L = a :: b :: rest → (lineInterX a b : WithTop ℝ) < hi) ∧
      (∀ l₁ a b c l₂, L = l₁ ++ a :: b :: c :: l₂ → lineInterX b c < lineInterX a b) ∧
      (∀ pre a b, L = pre ++ [a, b] → T.maxY < lineInterX a b) ∧
      (L = [] → ∀ h : ℝ, T.posXUpper s h = ⊤) ∧
      (L ≠ [] → ∀ h : ℝ, T.maxY ≤ h → (h : WithTop ℝ) < hi →
        ∃ f ∈ L, T.posXUpper s h = (f.eval h : WithTop ℝ)) := Iff.rfl

/-- Empty deque satisfies `PosInvEnvInv (T.n - 1) ⊤ []`. -/
theorem posInvEnvInv_empty : T.PosInvEnvInv (T.n - 1) ⊤ [] := by
  refine ⟨List.Pairwise.nil, fun _ h => (List.not_mem_nil h).elim,
    fun _ _ _ h => (by cases h), fun l₁ _ _ _ _ h => (by cases l₁ <;> simp at h),
    fun pre _ _ h => (by cases pre <;> simp at h),
    fun _ h => (T.posXUpper_eq_top_iff (T.n - 1) h).mpr
      (fun e h1 => by have := e.isLt; change e.val < T.n - 1 at this; omega),
    fun hne => (hne rfl).elim⟩

/-- Every line in a valid inverse-envelope chain has positive slope and upper-bounds `posXUpper`. -/
theorem posInvEnv_mem_bounds {s : ℕ} {hi : WithTop ℝ} {L : List AffineLine}
    (hinv : T.PosInvEnvInv s hi L) {f : AffineLine} (hf : f ∈ L) :
    0 < f.a ∧ ∀ h : ℝ, T.posXUpper s h ≤ (f.eval h : WithTop ℝ) := by
  obtain ⟨e, he1, he3, rfl⟩ := hinv.2.1 f hf
  exact ⟨inv_pos.mpr he3, fun h => T.posXUpper_le_edge he1 he3 h⟩

/-- Algebraic 3-line dominance for a LOWER envelope: if `a.a < b.a < c.a` and
`lineInterX a b ≤ lineInterX b c`, then `min (a.eval h) (c.eval h) ≤ b.eval h` for all `h`. -/
private lemma lower_middle_line_dominated {a b c : AffineLine} (hab : a.a < b.a) (hbc : b.a < c.a)
    (hbp : lineInterX a b ≤ lineInterX b c) (h : ℝ) :
    min (a.eval h) (c.eval h) ≤ b.eval h := by
  rcases le_or_gt (lineInterX a b) h with hle | hgt
  · exact (min_le_left _ _).trans ((lineInterX_le_iff hab h).mpr hle)
  · exact (min_le_right _ _).trans ((lineInterX_ge_iff hbc h).mpr (hgt.le.trans hbp))

/-- Step 1 of Pass 1 insertion: pop from `back` all lines with inverse slope `≥ newL.a`. -/
noncomputable def popBackSlopeGeM : ℕ → AffineLine → Deque AffineLine → TimeM ℕ (Deque AffineLine)
  | 0, _, d => pure d
  | fuel + 1, newL, d => do
    let (pb, d1) ← d.peekBackM
    match pb with
    | some b =>
      if newL.a ≤ b.a then
        let d2 ← d1.popBackM
        popBackSlopeGeM fuel newL d2
      else pure d1
    | none => pure d1

/-- Amortized potential bound for `popBackSlopeGeM`: at most `d.pot + 6`. -/
private lemma popBackSlopeGeM_pot (fuel : ℕ) (newL : AffineLine) {d : Deque AffineLine}
    (hv : d.Valid) :
    (popBackSlopeGeM fuel newL d).time + ⟪popBackSlopeGeM fuel newL d⟫.pot ≤ d.pot + 6 ∧
    ⟪popBackSlopeGeM fuel newL d⟫.Valid := by
  induction fuel generalizing d with
  | zero => simp only [popBackSlopeGeM, time_pure, ret_pure]; exact ⟨by omega, hv⟩
  | succ fuel ih =>
    unfold popBackSlopeGeM; simp only [time_bind, ret_bind]
    have ⟨hv1, hl1, hp1⟩ := d.peekBackM_spec hv
    have hpot1 := d.peekBackM_pot hv
    set d1 := ⟪d.peekBackM⟫.2
    cases hm : ⟪d.peekBackM⟫.1 with
    | none => simp only [time_pure, ret_pure]; exact ⟨by omega, hv1⟩
    | some b =>
      by_cases hge : newL.a ≤ b.a
      · simp only [hge, ↓reduceIte, time_bind, ret_bind]
        have hne1 : d1.toList ≠ [] := by
          rw [hl1]; intro hnil; rw [hnil] at hp1; simp [hm] at hp1
        have ⟨hv2, _⟩ := d1.popBackM_spec hv1
        have hpot2 := d1.popBackM_pot hv1 hne1
        have ⟨hpot3, hv3⟩ := ih hv2
        exact ⟨by omega, hv3⟩
      · simp only [hge, ↓reduceIte, time_pure, ret_pure]; exact ⟨by omega, hv1⟩

/-- Exact list-model specification of `popBackSlopeGeM`: returns the exact prefix of `d.toList`
consisting of all elements with slope `< newL.a`. -/
private lemma popBackSlopeGeM_spec (fuel : ℕ) (newL : AffineLine) {d : Deque AffineLine}
    (hv : d.Valid) (hfuel : d.toList.length ≤ fuel)
    (hpw : d.toList.Pairwise (fun a b => a.a < b.a)) :
    ∃ suf : List AffineLine,
      d.toList = ⟪popBackSlopeGeM fuel newL d⟫.toList ++ suf ∧
      (∀ f ∈ ⟪popBackSlopeGeM fuel newL d⟫.toList, f.a < newL.a) ∧
      (∀ g ∈ suf, newL.a ≤ g.a) := by
  induction fuel generalizing d with
  | zero =>
    have hnil : d.toList = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hfuel)
    refine ⟨[], by simp [popBackSlopeGeM, hnil], fun _ h => by simp [popBackSlopeGeM, hnil] at h,
      fun _ h => (List.not_mem_nil h).elim⟩
  | succ fuel ih =>
    unfold popBackSlopeGeM; simp only [ret_bind]
    have ⟨hv1, hl1, hp1⟩ := d.peekBackM_spec hv
    set d1 := ⟪d.peekBackM⟫.2
    cases hm : ⟪d.peekBackM⟫.1 with
    | none =>
      simp only [ret_pure]
      have hnil : d.toList = [] := List.getLast?_eq_none_iff.mp (hm ▸ hp1).symm
      exact ⟨[], by rw [hl1, hnil]; simp, fun _ h => (by rw [hl1, hnil] at h; cases h),
        fun _ h => (List.not_mem_nil h).elim⟩
    | some b =>
      have hne : d.toList ≠ [] := by intro hnil; rw [hnil] at hp1; simp [hm] at hp1
      have hsplit : d.toList = d.toList.dropLast ++ [b] := by
        have hb : d.toList.getLast hne = b := by
          rw [List.getLast?_eq_some_getLast hne, hm] at hp1; injection hp1 with h; exact h.symm
        rw [← hb]; exact (List.dropLast_append_getLast hne).symm
      by_cases hge : newL.a ≤ b.a
      · simp only [hge, ↓reduceIte, ret_bind]
        have ⟨hv2, hl2⟩ := d1.popBackM_spec hv1
        set d2 := ⟪d1.popBackM⟫
        have hL2 : d2.toList = d.toList.dropLast := by rw [hl2, hl1]
        have hpw2 : d2.toList.Pairwise (fun a c => a.a < c.a) := by
          rw [hL2]; exact (List.pairwise_append.mp (hsplit ▸ hpw)).1
        have hlen2 : d2.toList.length ≤ fuel := by
          rw [hL2]; rw [hsplit] at hfuel; simp at hfuel ⊢; omega
        obtain ⟨suf, heq, hlt, hge_s⟩ := ih hv2 hlen2 hpw2
        refine ⟨suf ++ [b], by rw [hsplit, ← hL2, heq, List.append_assoc], hlt, fun g hg => ?_⟩
        rcases List.mem_append.mp hg with h1 | h2
        · exact hge_s g h1
        · rw [List.mem_singleton.mp h2]; exact hge
      · simp only [hge, ↓reduceIte, ret_pure]
        refine ⟨[], by rw [hl1, List.append_nil], fun f hf => ?_,
          fun _ h => (List.not_mem_nil h).elim⟩
        rw [hl1] at hf
        have hlt_b : b.a < newL.a := not_le.mp hge
        rw [hsplit] at hf
        rcases List.mem_append.mp hf with hf1 | hf2
        · have hpw_app := (List.pairwise_append.mp (hsplit ▸ hpw)).2.2
          exact (hpw_app f hf1 b List.mem_cons_self).trans hlt_b
        · rw [List.mem_singleton.mp hf2]; exact hlt_b

/-- Step 2 of Pass 1 insertion: trim dominated `back` lines when `∀ f ∈ d, f.a < newL.a`, then
insert `newL` if it is active on a nonempty subinterval of `[T.maxY, hi)`. -/
noncomputable def trimBackPosInvM :
    ℕ → ℝ → WithTop ℝ → AffineLine → Deque AffineLine → TimeM ℕ (Deque AffineLine)
  | 0, _, _, _, d => pure d
  | fuel + 1, yMin, hi, newL, d => do
    let (p2, d1) ← d.peekBack2M
    match p2 with
    | some (a, b) =>
      if lineInterX a b ≤ lineInterX b newL then
        let d2 ← d1.popBackM
        trimBackPosInvM fuel yMin hi newL d2
      else if lineInterX b newL ≤ yMin then
        pure d1
      else
        d1.pushBackM newL
    | none =>
      let (p1, d2) ← d1.peekBackM
      match p1 with
      | some b =>
        if lineInterX b newL ≤ yMin then
          pure d2
        else if hi ≤ (lineInterX b newL : WithTop ℝ) then
          let d3 ← d2.popBackM
          d3.pushBackM newL
        else
          d2.pushBackM newL
      | none =>
        d2.pushBackM newL

/-- Amortized potential bound for `trimBackPosInvM`: at most `d.pot + 29`. -/
private lemma trimBackPosInvM_pot (fuel : ℕ) (yMin : ℝ) (hi : WithTop ℝ) (newL : AffineLine)
    {d : Deque AffineLine} (hv : d.Valid) :
    (trimBackPosInvM fuel yMin hi newL d).time +
      ⟪trimBackPosInvM fuel yMin hi newL d⟫.pot ≤ d.pot + 29 ∧
    ⟪trimBackPosInvM fuel yMin hi newL d⟫.Valid := by
  induction fuel generalizing d with
  | zero => simp only [trimBackPosInvM, time_pure, ret_pure]; exact ⟨by omega, hv⟩
  | succ fuel ih =>
    unfold trimBackPosInvM; simp only [time_bind, ret_bind]
    have ⟨hv1, hl1, hp2⟩ := d.peekBack2M_spec hv
    have hpot1 := d.peekBack2M_pot hv
    set d1 := ⟪d.peekBack2M⟫.2
    cases hmatch : ⟪d.peekBack2M⟫.1 with
    | some pr =>
      obtain ⟨a, b⟩ := pr
      by_cases htrim : lineInterX a b ≤ lineInterX b newL
      · simp only [htrim, ↓reduceIte, time_bind, ret_bind]
        have hne1 : d1.toList ≠ [] := by
          rw [hl1]; intro hnil; rw [hnil] at hp2; simp [hmatch] at hp2
        have ⟨hv2, _⟩ := d1.popBackM_spec hv1
        have hpot2 := d1.popBackM_pot hv1 hne1
        have ⟨hpot3, hv3⟩ := ih hv2
        exact ⟨by omega, hv3⟩
      · simp only [htrim, ↓reduceIte]
        by_cases hlow : lineInterX b newL ≤ yMin
        · simp only [hlow, ↓reduceIte, time_pure, ret_pure]; exact ⟨by omega, hv1⟩
        · simp only [hlow, ↓reduceIte]
          have ⟨hv2, _⟩ := d1.pushBackM_spec newL hv1
          have hpot2 := d1.pushBackM_pot newL
          exact ⟨by omega, hv2⟩
    | none =>
      simp only [time_bind, ret_bind]
      have ⟨hv2, hl2, hp1⟩ := d1.peekBackM_spec hv1
      have hpot2 := d1.peekBackM_pot hv1
      set d2 := ⟪d1.peekBackM⟫.2
      cases hm1 : ⟪d1.peekBackM⟫.1 with
      | some b =>
        by_cases hlow : lineInterX b newL ≤ yMin
        · simp only [hlow, ↓reduceIte, time_pure, ret_pure]; exact ⟨by omega, hv2⟩
        · simp only [hlow, ↓reduceIte]
          by_cases hhi : hi ≤ (lineInterX b newL : WithTop ℝ)
          · simp only [hhi, ↓reduceIte, time_bind, ret_bind]
            have hne2 : d2.toList ≠ [] := by
              rw [hl2]; intro hnil; rw [hnil] at hp1; simp [hm1] at hp1
            have ⟨hv3, _⟩ := d2.popBackM_spec hv2
            have hpot3 := d2.popBackM_pot hv2 hne2
            set d3 := ⟪d2.popBackM⟫
            have ⟨hv4, _⟩ := d3.pushBackM_spec newL hv3
            have hpot4 := d3.pushBackM_pot newL
            exact ⟨by omega, hv4⟩
          · simp only [hhi, ↓reduceIte]
            have ⟨hv3, _⟩ := d2.pushBackM_spec newL hv2
            have hpot3 := d2.pushBackM_pot newL
            exact ⟨by omega, hv3⟩
      | none =>
        dsimp only
        have ⟨hv3, _⟩ := d2.pushBackM_spec newL hv2
        have hpot3 := d2.pushBackM_pot newL
        exact ⟨by omega, hv3⟩

/-- Exact list-model specification of `trimBackPosInvM` on a valid prefix where every line has
slope strictly less than `newL.a`. -/
private lemma trimBackPosInvM_spec (fuel : ℕ) (yMin : ℝ) (hi : WithTop ℝ) (newL : AffineLine)
    {d : Deque AffineLine} (hv : d.Valid) (hfuel : d.toList.length ≤ fuel)
    (hpw : d.toList.Pairwise (fun a b => a.a < b.a))
    (hgt : ∀ f ∈ d.toList, f.a < newL.a)
    (hhi_bp : ∀ a b rest, d.toList = a :: b :: rest → (lineInterX a b : WithTop ℝ) < hi)
    (hbp : ∀ l₁ a b c l₂, d.toList = l₁ ++ a :: b :: c :: l₂ → lineInterX b c < lineInterX a b)
    (hlow_bp : ∀ pre a b, d.toList = pre ++ [a, b] → yMin < lineInterX a b) :
    let out := ⟪trimBackPosInvM (fuel + 1) yMin hi newL d⟫.toList
    out ≠ [] ∧
    (∀ f ∈ out, f = newL ∨ f ∈ d.toList) ∧
    out.Pairwise (fun a b => a.a < b.a) ∧
    (∀ a b rest, out = a :: b :: rest → (lineInterX a b : WithTop ℝ) < hi) ∧
    (∀ l₁ a b c l₂, out = l₁ ++ a :: b :: c :: l₂ → lineInterX b c < lineInterX a b) ∧
    (∀ pre a b, out = pre ++ [a, b] → yMin < lineInterX a b) ∧
    (∀ h : ℝ, yMin ≤ h → (h : WithTop ℝ) < hi →
      ∃ g ∈ out, g.eval h ≤ newL.eval h ∧ ∀ f ∈ d.toList, g.eval h ≤ f.eval h) := by
  induction fuel generalizing d with
  | zero =>
    have hnil : d.toList = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hfuel)
    unfold trimBackPosInvM; simp only [ret_bind]
    have ⟨hv1, hl1, hp2⟩ := d.peekBack2M_spec hv
    set d1 := ⟪d.peekBack2M⟫.2
    have hnone2 : ⟪d.peekBack2M⟫.1 = none := by rw [hnil] at hp2; simpa using hp2
    rw [hnone2]; simp only [ret_bind]
    have ⟨hv2, hl2, hp1⟩ := d1.peekBackM_spec hv1
    set d2 := ⟪d1.peekBackM⟫.2
    have hnone1 : ⟪d1.peekBackM⟫.1 = none := by rw [hl1, hnil] at hp1; simpa using hp1
    rw [hnone1]
    have ⟨_, hl3⟩ := d2.pushBackM_spec newL hv2
    have hout : ⟪d2.pushBackM newL⟫.toList = [newL] := by rw [hl3, hl2, hl1, hnil]; rfl
    rw [hout]
    refine ⟨List.cons_ne_nil _ _, fun f hf => Or.inl (List.mem_singleton.mp hf),
      List.pairwise_singleton _ _, fun _ _ _ h => (by cases h),
      fun l₁ _ _ _ _ h => (by cases l₁ <;> simp at h),
      fun pre _ _ h => (by cases pre <;> simp at h),
      fun h _ _ => ⟨newL, List.mem_cons_self, le_rfl, fun f hf => by rw [hnil] at hf; cases hf⟩⟩
  | succ fuel ih =>
    unfold trimBackPosInvM; simp only [ret_bind]
    have ⟨hv1, hl1, hp2⟩ := d.peekBack2M_spec hv
    set d1 := ⟪d.peekBack2M⟫.2
    cases hmatch : ⟪d.peekBack2M⟫.1 with
    | some pr =>
      obtain ⟨a, b⟩ := pr
      rw [hmatch] at hp2
      cases hrev : d.toList.reverse with
      | nil => rw [hrev] at hp2; simp at hp2
      | cons b' tl =>
        cases tl with
        | nil => rw [hrev] at hp2; simp at hp2
        | cons a' preRev =>
          rw [hrev] at hp2
          have hpair : a = a' ∧ b = b' := Prod.mk.inj (Option.some.inj hp2)
          rcases hpair with ⟨rfl, rfl⟩
          have hL_eq : d.toList = preRev.reverse ++ [a, b] := by
            have := congrArg List.reverse hrev
            simpa [List.reverse_cons, List.append_assoc] using this
          have hab : a.a < b.a := by
            have := List.pairwise_append.mp (hL_eq ▸ hpw)
            exact (List.pairwise_cons.mp this.2.1).1 b List.mem_cons_self
          have hbc : b.a < newL.a := hgt b (hL_eq ▸ by simp)
          by_cases htrim : lineInterX a b ≤ lineInterX b newL
          · simp only [htrim, ↓reduceIte, ret_bind]
            have ⟨hv2, hl2⟩ := d1.popBackM_spec hv1
            set d2 := ⟪d1.popBackM⟫
            have hL2 : d2.toList = preRev.reverse ++ [a] := by
              rw [hl2, hl1, hL_eq]
              rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]; rfl
            have hlen2 : d2.toList.length ≤ fuel := by
              rw [hL2]; rw [hL_eq] at hfuel; simp at hfuel ⊢; omega
            have hsub2 : ∀ f ∈ d2.toList, f ∈ d.toList := fun f hf => by
              rw [hL2] at hf; rw [hL_eq]
              rcases List.mem_append.mp hf with h1 | h2
              · exact List.mem_append_left _ h1
              · rw [List.mem_singleton.mp h2]; simp
            have hpw2 : d2.toList.Pairwise (fun u v => u.a < v.a) := by
              rw [hL2]; have hp := List.pairwise_append.mp (hL_eq ▸ hpw)
              exact List.pairwise_append.mpr ⟨hp.1, List.pairwise_singleton _ _,
                fun u hu v hv' => by rw [List.mem_singleton.mp hv']; exact hp.2.2 u hu a (by simp)⟩
            have hhi2 : ∀ u v rest, d2.toList = u :: v :: rest →
                (lineInterX u v : WithTop ℝ) < hi := by
              intro u v rest heq
              have hfull : d.toList = u :: v :: (rest ++ [b]) := by
                have h1 : d.toList = d2.toList ++ [b] := by
                  rw [hL_eq, hL2, List.append_assoc]; rfl
                rw [h1, heq]; rfl
              exact hhi_bp u v (rest ++ [b]) hfull
            have hbp2 : ∀ l₁ u v w l₂, d2.toList = l₁ ++ u :: v :: w :: l₂ →
                lineInterX v w < lineInterX u v := by
              intro l₁ u v w l₂ heq
              have hfull : d.toList = l₁ ++ u :: v :: w :: (l₂ ++ [b]) := by
                have h1 : d.toList = d2.toList ++ [b] := by
                  rw [hL_eq, hL2, List.append_assoc]; rfl
                rw [h1, heq]; simp [List.append_assoc]
              exact hbp l₁ u v w (l₂ ++ [b]) hfull
            have hlow2 : ∀ pre u v, d2.toList = pre ++ [u, v] → yMin < lineInterX u v := by
              intro pre u v heq
              have hfull : d.toList = pre ++ u :: v :: b :: [] := by
                have h1 : d.toList = d2.toList ++ [b] := by
                  rw [hL_eq, hL2, List.append_assoc]; rfl
                rw [h1, heq]; simp [List.append_assoc]
              have h1 := hbp pre u v b [] hfull
              have h2 := hlow_bp (pre ++ [u]) v b (by simpa [List.append_assoc] using hfull)
              exact h2.trans h1
            obtain ⟨hne_o, hsub_o, hpw_o, hhi_o, hbp_o, hlow_o, hex_o⟩ :=
              ih hv2 hlen2 hpw2 (fun f hf => hgt f (hsub2 f hf)) hhi2 hbp2 hlow2
            refine ⟨hne_o, fun f hf => (hsub_o f hf).imp id (hsub2 f), hpw_o, hhi_o, hbp_o, hlow_o,
              fun h h1 h2 => ?_⟩
            obtain ⟨g, hg_m, hg_new, hg_d2⟩ := hex_o h h1 h2
            refine ⟨g, hg_m, hg_new, fun f hf => ?_⟩
            rw [hL_eq] at hf
            rcases List.mem_append.mp hf with hf1 | hf2
            · exact hg_d2 f (hL2.symm ▸ List.mem_append_left _ hf1)
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf2
              rcases hf2 with hfa | hfb
              · rw [hfa]; exact hg_d2 a (hL2.symm ▸ List.mem_append_right _ List.mem_cons_self)
              · rw [hfb]
                have ha_ge : g.eval h ≤ a.eval h :=
                  hg_d2 a (hL2.symm ▸ List.mem_append_right _ List.mem_cons_self)
                exact (le_min ha_ge hg_new).trans (lower_middle_line_dominated hab hbc htrim h)
          · simp only [htrim, ↓reduceIte]
            have hlt_bp : lineInterX b newL < lineInterX a b := not_le.mp htrim
            by_cases hlow : lineInterX b newL ≤ yMin
            · simp only [hlow, ↓reduceIte, ret_pure]
              rw [hl1]
              refine ⟨by rw [hL_eq]; simp, fun f hf => Or.inr hf, hpw, hhi_bp, hbp, hlow_bp,
                fun h h1 _ => ?_⟩
              classical
              have hne_f : d.toList.toFinset.Nonempty :=
                ⟨b, List.mem_toFinset.mpr (hL_eq ▸ by simp)⟩
              obtain ⟨g, hg, hmin⟩ :=
                Finset.exists_min_image _ (fun u : AffineLine => u.eval h) hne_f
              refine ⟨g, List.mem_toFinset.mp hg, ?_, fun f hf => hmin f (List.mem_toFinset.mpr hf)⟩
              have hgb : g.eval h ≤ b.eval h := hmin b (List.mem_toFinset.mpr (hL_eq ▸ by simp))
              exact hgb.trans ((lineInterX_le_iff hbc h).mpr (hlow.trans h1))
            · simp only [hlow, ↓reduceIte]
              have ⟨_, hl2⟩ := d1.pushBackM_spec newL hv1
              rw [hl2, hl1]
              refine ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
                fun f hf => (List.mem_append.mp hf).elim Or.inr
                  (fun hm => Or.inl (List.mem_singleton.mp hm)),
                List.pairwise_append.mpr ⟨hpw, List.pairwise_singleton _ _,
                  fun u hu v hv' => by rw [List.mem_singleton.mp hv']; exact hgt u hu⟩,
                ?_, ?_, ?_, fun h _ _ => ?_⟩
              · intro u v rest heq
                have h2 : d.toList = u :: v :: rest.dropLast := by
                  have hdrop := congrArg List.dropLast heq
                  rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)] at hdrop
                  simp only [List.dropLast_singleton, List.append_nil] at hdrop
                  have hrest_ne : rest ≠ [] := by
                    intro hnil; rw [hnil] at heq
                    have hlen := congrArg List.length heq
                    rw [hL_eq] at hlen; simp at hlen
                  rw [hdrop, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
                    List.dropLast_cons_of_ne_nil hrest_ne]
                exact hhi_bp u v rest.dropLast h2
              · intro l₁ u v w l₂ heq
                cases hl₂ : l₂ with
                | nil =>
                  have hw_eq : w = newL := by
                    have := congrArg List.getLast? heq; simp [hl₂] at this; exact this.symm
                  subst w
                  have hd_eq : d.toList = l₁ ++ [u, v] := by
                    have h1 : d.toList ++ [newL] = (l₁ ++ [u, v]) ++ [newL] := by
                      simpa [hl₂, List.append_assoc] using heq
                    exact List.append_inj_left' h1 rfl
                  have hlast2 : u = a ∧ v = b := by
                    have h1 : (preRev.reverse ++ [a]) ++ [b] = (l₁ ++ [u]) ++ [v] := by
                      rw [List.append_assoc, List.append_assoc]; exact hL_eq.symm.trans hd_eq
                    have ⟨hleft, hv_eq⟩ := List.append_inj' h1 rfl
                    have hv' : b = v := List.cons.inj hv_eq |>.1
                    have ⟨_, hu_eq⟩ := List.append_inj' hleft rfl
                    exact ⟨(List.cons.inj hu_eq |>.1).symm, hv'.symm⟩
                  rcases hlast2 with ⟨rfl, rfl⟩
                  exact hlt_bp
                | cons z zs =>
                  have hd_eq : d.toList = l₁ ++ u :: v :: w :: (z :: zs).dropLast := by
                    have h1 := congrArg List.dropLast heq
                    rw [hl₂, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)] at h1
                    simp only [List.dropLast_singleton, List.append_nil] at h1
                    rw [h1, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
                      List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
                      List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
                      List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
                  exact hbp l₁ u v w (z :: zs).dropLast hd_eq
              · intro pre u v heq
                have hv_eq : v = newL := by
                  have := congrArg List.getLast? heq; simp at this; exact this.symm
                subst v
                have hd_eq : d.toList = pre ++ [u] := by
                  have h1 : d.toList ++ [newL] = (pre ++ [u]) ++ [newL] := by
                    simpa [List.append_assoc] using heq
                  exact List.append_inj_left' h1 rfl
                have hu_eq : u = b := by
                  have h1 : (preRev.reverse ++ [a]) ++ [b] = pre ++ [u] := by
                    rw [List.append_assoc]; exact hL_eq.symm.trans hd_eq
                  exact (List.cons.inj (List.append_inj' h1 rfl).2).1.symm
                subst u
                exact not_le.mp hlow
              · classical
                have hne_f : (d.toList ++ [newL]).toFinset.Nonempty :=
                  ⟨newL, List.mem_toFinset.mpr (by simp)⟩
                obtain ⟨g, hg, hmin⟩ :=
                  Finset.exists_min_image _ (fun u : AffineLine => u.eval h) hne_f
                exact ⟨g, List.mem_toFinset.mp hg, hmin newL (List.mem_toFinset.mpr (by simp)),
                  fun f hf => hmin f (List.mem_toFinset.mpr (List.mem_append_left _ hf))⟩
    | none =>
      rw [hmatch] at hp2
      have hlen1 : d.toList.length ≤ 1 := by
        rw [← List.length_reverse]
        cases hrev : d.toList.reverse with
        | nil => simp
        | cons b tl =>
          cases tl with
          | nil => simp
          | cons a rest => rw [hrev] at hp2; simp at hp2
      have ⟨hv2, hl2, hp1⟩ := d1.peekBackM_spec hv1
      set d2 := ⟪d1.peekBackM⟫.2
      simp only [ret_bind]
      cases hm1 : ⟪d1.peekBackM⟫.1 with
      | some b =>
        rw [hm1, hl1] at hp1
        have hL_eq : d.toList = [b] := by
          cases hdl : d.toList with
          | nil => rw [hdl] at hp1; simp at hp1
          | cons u tl =>
            cases tl with
            | nil =>
              rw [hdl] at hp1
              simp only [List.getLast?_singleton, Option.some.injEq] at hp1
              rw [hp1]
            | cons v rest => rw [hdl] at hlen1; simp at hlen1
        have hbc : b.a < newL.a := hgt b (hL_eq ▸ List.mem_cons_self)
        by_cases hlow : lineInterX b newL ≤ yMin
        · simp only [hlow, ↓reduceIte, ret_pure]
          rw [hl2, hl1, hL_eq]
          refine ⟨List.cons_ne_nil _ _, fun f hf => Or.inr (hL_eq.symm ▸ hf),
            List.pairwise_singleton _ _, fun _ _ _ h => (by cases h),
            fun l₁ _ _ _ _ h => (by cases l₁ <;> simp at h),
            fun pre _ _ h => (by cases pre <;> simp at h), fun h h1 _ => ?_⟩
          refine ⟨b, List.mem_cons_self, (lineInterX_le_iff hbc h).mpr (hlow.trans h1),
            fun f hf => by rw [List.mem_singleton] at hf; rw [hf]⟩
        · simp only [hlow, ↓reduceIte]
          by_cases hhi : hi ≤ (lineInterX b newL : WithTop ℝ)
          · simp only [hhi, ↓reduceIte, ret_bind]
            have ⟨hv3, hl3⟩ := d2.popBackM_spec hv2
            set d3 := ⟪d2.popBackM⟫
            have ⟨_, hl4⟩ := d3.pushBackM_spec newL hv3
            have hout : ⟪d3.pushBackM newL⟫.toList = [newL] := by
              rw [hl4, hl3, hl2, hl1, hL_eq]; rfl
            rw [hout]
            refine ⟨List.cons_ne_nil _ _, fun f hf => Or.inl (List.mem_singleton.mp hf),
              List.pairwise_singleton _ _, fun _ _ _ h => (by cases h),
              fun l₁ _ _ _ _ h => (by cases l₁ <;> simp at h),
              fun pre _ _ h => (by cases pre <;> simp at h), fun h _ h2 => ?_⟩
            refine ⟨newL, List.mem_cons_self, le_rfl, fun f hf => ?_⟩
            rw [hL_eq, List.mem_singleton] at hf; subst hf
            exact (lineInterX_ge_iff hbc h).mpr (WithTop.coe_le_coe.mp (h2.le.trans hhi))
          · simp only [hhi, ↓reduceIte]
            have ⟨_, hl3⟩ := d2.pushBackM_spec newL hv2
            have hout : ⟪d2.pushBackM newL⟫.toList = [b, newL] := by
              rw [hl3, hl2, hl1, hL_eq]; rfl
            rw [hout]
            refine ⟨List.cons_ne_nil _ _, fun f hf => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
                exact hf.elim (fun h => Or.inr (hL_eq.symm ▸ h ▸ List.mem_cons_self)) Or.inl,
              List.pairwise_cons.mpr ⟨fun v hv' => by rw [List.mem_singleton.mp hv']; exact hbc,
                List.pairwise_singleton _ _⟩,
              fun u v rest heq => by
                injection heq with h1 h2; injection h2 with h2a _; subst h1; subst h2a
                exact not_le.mp hhi,
              fun l₁ _ _ _ _ h => by
                have := congrArg List.length h; simp at this; omega,
              fun pre u v heq => (by
                cases pre with
                | nil =>
                  injection heq with h1 h2; injection h2 with h2a _; subst h1; subst h2a
                  exact not_le.mp hlow
                | cons _ _ => have := congrArg List.length heq; simp at this),
              fun h _ _ => ?_⟩
            rcases le_or_gt (b.eval h) (newL.eval h) with hle | hgt'
            · exact ⟨b, List.mem_cons_self, hle,
                fun f hf => by rw [hL_eq, List.mem_singleton] at hf; rw [hf]⟩
            · exact ⟨newL, List.mem_cons_of_mem _ List.mem_cons_self, le_rfl,
                fun f hf => by rw [hL_eq, List.mem_singleton] at hf; rw [hf]; exact hgt'.le⟩
      | none =>
        rw [hm1, hl1] at hp1
        have hnil : d.toList = [] := List.getLast?_eq_none_iff.mp hp1.symm
        have ⟨_, hl3⟩ := d2.pushBackM_spec newL hv2
        have hout : ⟪d2.pushBackM newL⟫.toList = [newL] := by rw [hl3, hl2, hl1, hnil]; rfl
        rw [hout]
        refine ⟨List.cons_ne_nil _ _, fun f hf => Or.inl (List.mem_singleton.mp hf),
          List.pairwise_singleton _ _, fun _ _ _ h => (by cases h),
          fun l₁ _ _ _ _ h => (by cases l₁ <;> simp at h),
          fun pre _ _ h => (by cases pre <;> simp at h),
          fun h _ _ => ⟨newL, List.mem_cons_self, le_rfl,
            fun f hf => by rw [hnil] at hf; cases hf⟩⟩

/-- Insert edge `e` from the right into the Pass 1 lower-envelope deque on `[T.maxY, hi)`. -/
noncomputable def insertPosInvEdgeM (hi : WithTop ℝ) (e : Fin T.numEdges)
    (d : Deque AffineLine) : TimeM ℕ (Deque AffineLine) := do
  ✓
  if 0 < T.edgeSlope e then
    let newL := T.posEdgeInvLine e
    let d1 ← popBackSlopeGeM (d.fLen + d.bLen) newL d
    trimBackPosInvM (d1.fLen + d1.bLen + 1) T.maxY hi newL d1
  else
    pure d

/-- Amortized potential bound for `insertPosInvEdgeM`: at most `d.pot + 36`. -/
theorem insertPosInvEdgeM_pot (hi : WithTop ℝ) (e : Fin T.numEdges) {d : Deque AffineLine}
    (hv : d.Valid) :
    (T.insertPosInvEdgeM hi e d).time + ⟪T.insertPosInvEdgeM hi e d⟫.pot ≤ d.pot + 36 ∧
    ⟪T.insertPosInvEdgeM hi e d⟫.Valid := by
  unfold insertPosInvEdgeM
  simp only [time_bind, time_tick, ret_bind]
  by_cases hpos : 0 < T.edgeSlope e
  · simp only [hpos, ↓reduceIte, time_bind, ret_bind]
    have ⟨hp1, hv1⟩ := popBackSlopeGeM_pot (d.fLen + d.bLen) (T.posEdgeInvLine e) hv
    set d1 := ⟪popBackSlopeGeM (d.fLen + d.bLen) (T.posEdgeInvLine e) d⟫
    have ⟨hp2, hv2⟩ :=
      trimBackPosInvM_pot (d1.fLen + d1.bLen + 1) T.maxY hi (T.posEdgeInvLine e) hv1
    exact ⟨by omega, hv2⟩
  · simp only [hpos, ↓reduceIte, time_pure, ret_pure]
    exact ⟨by omega, hv⟩

/-- Correctness of `insertPosInvEdgeM`: preserves `PosInvEnvInv` when stepping left from `e + 1`
to `e`. -/
theorem insertPosInvEdgeM_spec {hi : WithTop ℝ} (hy_hi : (T.maxY : WithTop ℝ) < hi)
    (e : Fin T.numEdges) {d : Deque AffineLine} (hv : d.Valid)
    (hinv : T.PosInvEnvInv (e.val + 1) hi d.toList) :
    let d' := ⟪T.insertPosInvEdgeM hi e d⟫
    d'.Valid ∧ T.PosInvEnvInv e.val hi d'.toList := by
  unfold insertPosInvEdgeM; simp only [ret_bind]
  by_cases hpos : 0 < T.edgeSlope e
  · simp only [hpos, ↓reduceIte, ret_bind]
    set newL := T.posEdgeInvLine e
    have ⟨_, hv1⟩ := popBackSlopeGeM_pot (d.fLen + d.bLen) newL hv
    obtain ⟨suf, hsplit, hlt1, hge_s⟩ :=
      popBackSlopeGeM_spec (d.fLen + d.bLen) newL hv (d.toList_length hv).le hinv.1
    set d1 := ⟪popBackSlopeGeM (d.fLen + d.bLen) newL d⟫
    have hsub1 : ∀ f ∈ d1.toList, f ∈ d.toList := fun f hf =>
      hsplit.symm ▸ List.mem_append_left suf hf
    have hpw1 : d1.toList.Pairwise (fun a b => a.a < b.a) :=
      (List.pairwise_append.mp (hsplit ▸ hinv.1)).1
    have hhi1 : ∀ a b rest, d1.toList = a :: b :: rest → (lineInterX a b : WithTop ℝ) < hi := by
      intro a b rest heq
      exact hinv.2.2.1 a b (rest ++ suf) (by rw [hsplit, heq]; rfl)
    have hbp1 : ∀ l₁ a b c l₂, d1.toList = l₁ ++ a :: b :: c :: l₂ →
        lineInterX b c < lineInterX a b := by
      intro l₁ a b c l₂ heq
      exact hinv.2.2.2.1 l₁ a b c (l₂ ++ suf) (by rw [hsplit, heq]; simp [List.append_assoc])
    have hlow1 : ∀ pre a b, d1.toList = pre ++ [a, b] → T.maxY < lineInterX a b := by
      intro pre a b heq
      cases hsuf : suf with
      | nil => exact hinv.2.2.2.2.1 pre a b (by rw [hsplit, hsuf, List.append_nil, heq])
      | cons c cs =>
        have hfull : d.toList = pre ++ a :: b :: c :: cs := by
          rw [hsplit, heq, hsuf]; simp [List.append_assoc]
        have hbc_lt : lineInterX b c < lineInterX a b := hinv.2.2.2.1 pre a b c cs hfull
        have hlast_gt : T.maxY < lineInterX b c := by
          have hwalk : ∀ (zs pre' : List AffineLine) (u v : AffineLine),
              d.toList = pre' ++ u :: v :: zs → T.maxY < lineInterX u v := by
            intro zs
            induction zs with
            | nil => intro pre' u v heq'; exact hinv.2.2.2.2.1 pre' u v heq'
            | cons z zs ihz =>
              intro pre' u v heq'
              have h1 := hinv.2.2.2.1 pre' u v z zs heq'
              have h2 := ihz (pre' ++ [u]) v z (by simpa [List.append_assoc] using heq')
              exact h2.trans h1
          exact hwalk cs (pre ++ [a]) b c (by simpa [List.append_assoc] using hfull)
        exact hlast_gt.trans hbc_lt
    have ⟨_, hv2⟩ := trimBackPosInvM_pot (d1.fLen + d1.bLen + 1) T.maxY hi newL hv1
    obtain ⟨hne_o, hsub_o, hpw_o, hhi_o, hbp_o, hlow_o, hex_o⟩ :=
      trimBackPosInvM_spec (d1.fLen + d1.bLen) T.maxY hi newL hv1 (d1.toList_length hv1).le
        hpw1 hlt1 hhi1 hbp1 hlow1
    set d2 := ⟪trimBackPosInvM (d1.fLen + d1.bLen + 1) T.maxY hi newL d1⟫
    refine ⟨hv2, hpw_o, fun f hf => ?_, hhi_o, hbp_o, hlow_o, fun hnil => (hne_o hnil).elim,
      fun _ h h1 h2 => ?_⟩
    · rcases hsub_o f hf with rfl | hf1
      · exact ⟨e, le_rfl, hpos, rfl⟩
      · obtain ⟨r, hr1, hr3, rfl⟩ := hinv.2.1 f (hsub1 f hf1)
        exact ⟨r, by omega, hr3, rfl⟩
    · obtain ⟨g, hg_m, hg_new, hg_d1⟩ := hex_o h h1 h2
      refine ⟨g, hg_m, le_antisymm ?_ ?_⟩
      · rcases hsub_o g hg_m with rfl | hg1
        · exact T.posXUpper_le_edge le_rfl hpos h
        · obtain ⟨r, hr1, hr3, rfl⟩ := hinv.2.1 g (hsub1 g hg1)
          exact T.posXUpper_le_edge (by omega) hr3 h
      · rw [T.posXUpper_step e h, ite_eq_left hpos]
        cases hd_nil : d.toList with
        | nil =>
          rw [hinv.2.2.2.2.2.1 hd_nil h, min_eq_left le_top]
          exact WithTop.coe_le_coe.mpr hg_new
        | cons _ _ =>
          obtain ⟨f, hf, hfeq⟩ := hinv.2.2.2.2.2.2 (by rw [hd_nil]; simp) h h1 h2
          rw [hfeq, ← WithTop.coe_min, WithTop.coe_le_coe]
          by_cases hf_in : f ∈ d1.toList
          · exact le_min hg_new (hg_d1 f hf_in)
          · have hf_suf : f ∈ suf := by
              rw [hsplit] at hf
              exact (List.mem_append.mp hf).resolve_left hf_in
            have hnew_le_f : newL.a ≤ f.a := hge_s f hf_suf
            obtain ⟨r, hr1, hr3, rfl⟩ := hinv.2.1 f hf
            rcases T.posEdgeInvLine_dominated_by_prefix_max (by omega) hpos hr3 with
              hdom_e | ⟨q, hq1, hq_sl, hdom_q⟩
            · exact le_min hg_new (hg_new.trans (hdom_e h h1))
            · -- `q` has strictly smaller inverse slope than `newL`, and `L_q(h) ≤ L_r(h)`.
              -- Show some `u ∈ d1.toList` attains `u.eval h ≤ L_r(h)`.
              set Lq := T.posEdgeInvLine q
              have hLq_a : Lq.a < newL.a := by
                rw [T.posEdgeInvLine_a, T.posEdgeInvLine_a]
                exact inv_strictAnti₀ hpos hq_sl
              have hLq_eq : Lq.eval h = (T.posEdgeInvLine r).eval h := by
                apply le_antisymm (hdom_q h h1)
                have hle := T.posXUpper_le_edge (i := e.val + 1) (by omega) (hpos.trans hq_sl) h
                rw [hfeq, WithTop.coe_le_coe] at hle; exact hle
              -- Pick `u ∈ d.toList` of minimal slope attaining `(T.posEdgeInvLine r).eval h`.
              have hex_u : ∃ u ∈ d1.toList, u.eval h ≤ (T.posEdgeInvLine r).eval h := by
                by_contra hno; push Not at hno
                have hstrict : ∀ v ∈ d.toList, (T.posEdgeInvLine r).eval h < v.eval h ∨
                    Lq.a < v.a := fun v hv => by
                  rw [hsplit] at hv
                  rcases List.mem_append.mp hv with hv1 | hv2
                  · exact Or.inl (hno v hv1)
                  · exact Or.inr (hLq_a.trans_le (hge_s v hv2))
                -- Choose `ε > 0` small enough that `h + ε < hi` and every `v ∈ d.toList`
                -- strictly exceeds `Lq` at `h + ε`.
                have hex_eps' : ∀ L : List AffineLine,
                    (∀ v ∈ L, Lq.eval h ≤ v.eval h) →
                    (∀ v ∈ L, Lq.eval h < v.eval h ∨ Lq.a < v.a) →
                    ∃ ε : ℝ, 0 < ε ∧ (h + ε : WithTop ℝ) < hi ∧
                      ∀ v ∈ L, Lq.eval (h + ε) < v.eval (h + ε) := by
                  intro L
                  induction L with
                  | nil =>
                    intro _ _
                    cases hi with
                    | top =>
                      exact ⟨1, zero_lt_one, WithTop.coe_lt_top _,
                        fun _ h' => (List.not_mem_nil h').elim⟩
                    | coe y =>
                      have hy_gt : h < y := WithTop.coe_lt_coe.mp h2
                      exact ⟨(y - h) / 2, by linarith, WithTop.coe_lt_coe.mpr (by linarith),
                        fun _ h' => (List.not_mem_nil h').elim⟩
                  | cons v vs ihL =>
                    intro hle_all hstr_all
                    obtain ⟨ε₀, hε₀, hhi₀, hvs⟩ := ihL
                      (fun u hu => hle_all u (List.mem_cons_of_mem _ hu))
                      (fun u hu => hstr_all u (List.mem_cons_of_mem _ hu))
                    have hv_le := hle_all v List.mem_cons_self
                    rcases hstr_all v List.mem_cons_self with hlt_v | hsl_v
                    · set δ := min ε₀ ((v.eval h - Lq.eval h) / (|Lq.a - v.a| + 1))
                      have hδ_pos : 0 < δ :=
                        lt_min hε₀ (div_pos (sub_pos.mpr hlt_v) (by positivity))
                      have hδ_le : δ ≤ ε₀ := min_le_left _ _
                      have hδ_b : δ * |Lq.a - v.a| < v.eval h - Lq.eval h := by
                        have h1 : δ ≤ (v.eval h - Lq.eval h) / (|Lq.a - v.a| + 1) :=
                          min_le_right _ _
                        have h2 : δ * (|Lq.a - v.a| + 1) ≤ v.eval h - Lq.eval h :=
                          (le_div_iff₀ (by positivity)).mp h1
                        nlinarith
                      refine ⟨δ, hδ_pos,
                        (WithTop.coe_le_coe.mpr (by linarith)).trans_lt hhi₀, fun u hu => ?_⟩
                      rcases List.mem_cons.mp hu with hu_eq | hu'
                      · rw [hu_eq]
                        have hstep : v.eval (h + δ) - Lq.eval (h + δ) =
                            (v.eval h - Lq.eval h) - δ * (Lq.a - v.a) := by
                          rw [AffineLine.eval_eq, AffineLine.eval_eq, AffineLine.eval_eq,
                            AffineLine.eval_eq]; ring
                        have habs : δ * (Lq.a - v.a) ≤ δ * |Lq.a - v.a| :=
                          mul_le_mul_of_nonneg_left (le_abs_self _) hδ_pos.le
                        linarith
                      · have hu_le := hle_all u (List.mem_cons_of_mem _ hu')
                        have hlin := hvs u hu'
                        have hconv : u.eval (h + δ) - Lq.eval (h + δ) =
                            (1 - δ / ε₀) * (u.eval h - Lq.eval h) +
                            (δ / ε₀) * (u.eval (h + ε₀) - Lq.eval (h + ε₀)) := by
                          rw [AffineLine.eval_eq, AffineLine.eval_eq, AffineLine.eval_eq,
                            AffineLine.eval_eq, AffineLine.eval_eq, AffineLine.eval_eq]
                          field_simp [hε₀.ne']; ring
                        have h1 : 0 ≤ (1 - δ / ε₀) * (u.eval h - Lq.eval h) :=
                          mul_nonneg (sub_nonneg.mpr ((div_le_one hε₀).mpr hδ_le))
                            (sub_nonneg.mpr hu_le)
                        have h2 : 0 < (δ / ε₀) * (u.eval (h + ε₀) - Lq.eval (h + ε₀)) :=
                          mul_pos (div_pos hδ_pos hε₀) (sub_pos.mpr hlin)
                        linarith
                    · refine ⟨ε₀, hε₀, hhi₀, fun u hu => ?_⟩
                      rcases List.mem_cons.mp hu with hu_eq | hu'
                      · rw [hu_eq]
                        rw [AffineLine.eval_eq, AffineLine.eval_eq] at hv_le ⊢; nlinarith
                      · exact hvs u hu'
                have hle_d : ∀ v ∈ d.toList, Lq.eval h ≤ v.eval h := fun v hv => by
                  rw [hLq_eq, ← WithTop.coe_le_coe, ← hfeq]
                  exact (T.posInvEnv_mem_bounds hinv hv).2 h
                obtain ⟨ε, hε, hhi_ε, hall_ε⟩ :=
                  hex_eps' d.toList hle_d (fun v hv => by rw [hLq_eq]; exact hstrict v hv)
                obtain ⟨v, hv, hveq⟩ := hinv.2.2.2.2.2.2 (by rw [hd_nil]; simp) (h + ε)
                  (by linarith) hhi_ε
                have hle_q := T.posXUpper_le_edge (i := e.val + 1) (by omega)
                  (hpos.trans hq_sl) (h + ε)
                rw [hveq, WithTop.coe_le_coe] at hle_q
                exact (hall_ε v hv).not_ge hle_q
              obtain ⟨u, hu_m, hu_le⟩ := hex_u
              exact le_min hg_new ((hg_d1 u hu_m).trans hu_le)
  · simp only [hpos, ↓reduceIte, ret_pure]
    have hunch : ∀ h, T.posXUpper e.val h = T.posXUpper (e.val + 1) h := fun h => by
      rw [T.posXUpper_step e h, ite_eq_right hpos]
    refine ⟨hv, hinv.1, fun f hf => ?_, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1,
      fun hnil h => by rw [hunch]; exact hinv.2.2.2.2.2.1 hnil h,
      fun hne h h1 h2 => by rw [hunch]; exact hinv.2.2.2.2.2.2 hne h h1 h2⟩
    obtain ⟨r, hr1, hr3, rfl⟩ := hinv.2.1 f hf
    exact ⟨r, by omega, hr3, rfl⟩

end Terrain

/-! ### Unbounded-domain counterexample for Lemma 20 (`main.tex:1177-1184`) -/

/-- Counterexample showing that the altitude constraint $y \ge y(T)$ (implicit in Section 4) is
necessary for **Lemma 20** (`lem:BATC.lowest_verex_properties`, `main.tex:1177-1184`): on the
4-vertex terrain `(0, 4), (1, 0), (2, 3), (3, 4)` with `i = 0, j = 2`, the unconstrained region
$\mathcal{E}(0, 2)$ contains `(1, 0)` at height `0`, whereas every point `(x, y)` in
$\mathcal{E}^+(0, 3) \cap \mathcal{E}^-(0, 2)$ satisfies `y ≥ 8 / 5 > 0` (attained at `(3/5, 8/5)`).
Logged in `Papers/arxiv_2505_02373/README.md` (`## Formalization Notes`). -/
theorem lemma20_unbounded_counterexample :
    ∃ (T : Terrain), 3 < T.n ∧
      (∃ u ∈ T.subchainRegion 0 2, u.2 = 0) ∧
      (∀ w ∈ T.posHalfPlanes 0 (T.n - 1) ∩ T.negHalfPlanes 0 2, (8 / 5 : ℝ) ≤ w.2) := by
  let v : Fin 4 → ℝ × ℝ := ![(0, 4), (1, 0), (2, 3), (3, 4)]
  have hv_mono : StrictMono (fun i => (v i).1) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [v]
    norm_num
  let T : Terrain := ⟨4, by omega, v, hv_mono⟩
  have hn4 : T.n = 4 := rfl
  have hne3 : T.numEdges = 3 := rfl
  let e0 : Fin T.numEdges := ⟨0, by omega⟩
  let e1 : Fin T.numEdges := ⟨1, by omega⟩
  let e2 : Fin T.numEdges := ⟨2, by omega⟩
  have he0L : T.leftVert e0 = (0, 4) := by rw [T.leftVert_eq]; rfl
  have he0R : T.rightVert e0 = (1, 0) := by rw [T.rightVert_eq]; rfl
  have he1L : T.leftVert e1 = (1, 0) := by rw [T.leftVert_eq]; rfl
  have he2L : T.leftVert e2 = (2, 3) := by rw [T.leftVert_eq]; rfl
  have he2R : T.rightVert e2 = (3, 4) := by rw [T.rightVert_eq]; rfl
  have he0_sl : T.edgeSlope e0 = -4 := by
    rw [T.edgeSlope_eq, he0L, he0R]; norm_num
  have he2_sl : T.edgeSlope e2 = 1 := by
    rw [T.edgeSlope_eq, he2L, he2R]; norm_num
  refine ⟨T, by omega, ⟨(1, 0), ?_, rfl⟩, ?_⟩
  · rw [T.mem_subchainRegion_iff]
    intro e _ he2
    have he_cases : e = e0 ∨ e = e1 := by
      have : e.val = 0 ∨ e.val = 1 := by omega
      rcases this with h0 | h1
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext h1)
    rw [T.mem_edgeUpperHalfPlane_iff, T.edgeLine_eq]
    rcases he_cases with rfl | rfl
    · rw [he0L, he0_sl]; norm_num
    · rw [he1L]; norm_num
  · intro w ⟨hpos, hneg⟩
    have h0 := (T.mem_edgeUpperHalfPlane_iff e0 w).mp
      ((T.mem_negHalfPlanes_iff 0 2 w).mp hneg e0 (by omega) (by change 0 < 2; omega)
        (by rw [he0_sl]; norm_num))
    have h2 := (T.mem_edgeUpperHalfPlane_iff e2 w).mp
      ((T.mem_posHalfPlanes_iff 0 (T.n - 1) w).mp hpos e2 (by omega)
        (by change 2 < T.n - 1; omega) (by rw [he2_sl]; norm_num))
    rw [T.edgeLine_eq, he0L, he0_sl] at h0
    rw [T.edgeLine_eq, he2L, he2_sl] at h2
    linarith

end Papers.arxiv_2505_02373
