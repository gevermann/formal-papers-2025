module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Chambers, Brittany Terese Fasy, Erfan
   Hosseini Sereshgi, Maarten Löffler, "Drawing Reeb Graphs", arXiv:2504.21329,
   https://arxiv.org/abs/2504.21329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21329.CyclesTopDown
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cycle Drawing Geometry and Edge Curves (Section 5.2 Helper)

This module packages the greedy top-down decomposition (`CycleDrawHyp`) and defines the vertex
coordinates (`cycleXFun`) and single-bend edge curves (`cycleEdgeCurve`) used to prove Theorem
`thm:cycle-drawing` (`main.tex:863-866`) in `Cycles.lean`, together with vertex-placement
injectivity, curve continuity, and endpoint evaluations.
-/

open Set

namespace Papers.arxiv_2504_21329

public section

/-- Bundled invariants of a greedy top-down alternating extremal decomposition of a cycle Reeb
graph `R` (`exists_greedy_topDown_decomposition`). -/
structure CycleDrawHyp {V : Type*} (R : ReebGraph V) {m : ℕ} (e : Fin m ≃ V)
    (b t : ℝ) {k : ℕ} (c : Fin (2 * k) → Fin m) : Prop where
  /-- Cycle length is at least `3`. -/
  hm : 3 ≤ m
  /-- Cyclic adjacency relation under `e`. -/
  he : ∀ i j : Fin m, R.graph.Adj (e i) (e j) ↔
    (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val
  /-- Global lower and upper height bounds `b ≤ h(v) ≤ t`. -/
  hbt_bounds : ∀ v : V, b ≤ R.height v ∧ R.height v ≤ t
  /-- Strict separation `b < t`. -/
  hbt : b < t
  /-- At least one top-down iteration (`1 ≤ k`). -/
  hk_pos : 1 ≤ k
  /-- First critical vertex sits at index `0`. -/
  hc0 : (c ⟨0, by omega⟩).val = 0
  /-- Critical indices are strictly increasing around the cycle. -/
  hc_mono : StrictMono c
  /-- Even critical indices have height `t` and odd critical indices have height `b`. -/
  hc_ht : ∀ r : Fin k,
    R.height (e (c ⟨2 * r.val, by omega⟩)) = t ∧
    R.height (e (c ⟨2 * r.val + 1, by omega⟩)) = b
  /-- Downward arcs have no internal `b`-vertices. -/
  hdown_int : ∀ r : Fin k, ∀ j : Fin m,
    (c ⟨2 * r.val, by omega⟩).val < j.val →
    j.val < (c ⟨2 * r.val + 1, by omega⟩).val →
    b < R.height (e j)
  /-- Upward arcs have no internal `t`-vertices. -/
  hup_int : ∀ r : Fin k, ∀ hr : r.val + 1 < k, ∀ j : Fin m,
    (c ⟨2 * r.val + 1, by omega⟩).val < j.val →
    j.val < (c ⟨2 * (r.val + 1), by omega⟩).val →
    R.height (e j) < t
  /-- On the wrap-around arc, no `t`-vertex precedes a `b`-vertex. -/
  hwrap : ∀ j₁ j₂ : Fin m,
    (c ⟨2 * k - 1, by omega⟩).val < j₁.val →
    j₁.val < j₂.val →
    ¬ (R.height (e j₁) = t ∧ R.height (e j₂) = b)

/-- Extended critical index `cycleCVal c s`: `(c s).val` for `s < 2*k`, and sentinel `m`
otherwise. -/
@[expose] def cycleCVal {m k : ℕ} (c : Fin (2 * k) → Fin m) (s : ℕ) : ℕ :=
  if hs : s < 2 * k then (c ⟨s, hs⟩).val else m

/-- Evaluation formula for `cycleCVal`. -/
theorem cycleCVal_eq {m k : ℕ} (c : Fin (2 * k) → Fin m) (s : ℕ) :
    cycleCVal c s = if hs : s < 2 * k then (c ⟨s, hs⟩).val else m := rfl

/-- First internal `t`-vertex on the wrap-around arc `(c (2k-1), m)`, or sentinel `m` if none. -/
@[expose] noncomputable def cycleWcVal {V : Type*} (R : ReebGraph V) {m k : ℕ}
    (e : Fin m ≃ V) (t : ℝ) (c : Fin (2 * k) → Fin m) : ℕ :=
  let S : Finset (Fin m) :=
    @Finset.filter (Fin m) (fun i : Fin m ↦ cycleCVal c (2 * k - 1) < i.val ∧ R.height (e i) = t)
      (fun _ ↦ @instDecidableAnd _ _ (Nat.decLt _ _) (Classical.propDecidable _)) Finset.univ
  if hne : S.Nonempty then (S.min' hne).val else m

/-- Uniform bend height margin `ε > 0`, strictly smaller than one-third of the gap from `b` to any
higher vertex and from `t` to any lower vertex. -/
@[expose] noncomputable def cycleEps {V : Type*} (R : ReebGraph V) {m : ℕ}
    (e : Fin m ≃ V) (b t : ℝ) : ℝ :=
  let aboveB : Finset (Fin m) :=
    @Finset.filter (Fin m) (fun i : Fin m ↦ b < R.height (e i)) (Classical.decPred _) Finset.univ
  let belowT : Finset (Fin m) :=
    @Finset.filter (Fin m) (fun i : Fin m ↦ R.height (e i) < t) (Classical.decPred _) Finset.univ
  let δB : ℝ := if h : aboveB.Nonempty then aboveB.inf' h (fun i ↦ R.height (e i) - b) else 1
  let δT : ℝ := if h : belowT.Nonempty then belowT.inf' h (fun i ↦ t - R.height (e i)) else 1
  min δB δT / 3

/-- Unique arc index `s < 2*k` containing `j : Fin m` (`cVal s ≤ j < cVal (s + 1)`). -/
@[expose] def cycleSeg {m k : ℕ} (c : Fin (2 * k) → Fin m) (j : Fin m) : ℕ :=
  let S : Finset ℕ := (Finset.range (2 * k)).filter fun s ↦ cycleCVal c s ≤ j.val
  if h : S.Nonempty then S.max' h else 0

/-- Column index of critical vertex `s` (`0 ≤ s < 2*k`). -/
@[expose] def cycleCol (k s : ℕ) : ℕ := if s < k then s else 2 * k - 1 - s

/-- Evaluation formula for `cycleCol`. -/
theorem cycleCol_eq (k s : ℕ) : cycleCol k s = if s < k then s else 2 * k - 1 - s := rfl

/-- Cyclic successor `(i + 1) % m` on `Fin m`. -/
@[expose] def cycleNextI {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩

/-- Value of the cyclic successor `cycleNextI`. -/
theorem cycleNextI_val {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    (cycleNextI hm i).val = (i.val + 1) % m := rfl

/-- Vertex `x`-coordinate function for the `k - 1`-crossing cycle drawing (`thm:cycle-drawing`). -/
@[expose] noncomputable def cycleXFun {V : Type*} (R : ReebGraph V) {m k : ℕ}
    (e : Fin m ≃ V) (t : ℝ) (c : Fin (2 * k) → Fin m) (j : Fin m) : ℝ :=
  let s := cycleSeg c j
  let cVal := cycleCVal c
  let col := cycleCol k
  let wcVal := cycleWcVal R e t c
  if j.val = cVal s then (col s : ℝ)
  else if s < k then
    (col s : ℝ) + (4 / 10 : ℝ) * (((j.val - cVal s : ℕ) : ℝ) / ((cVal (s + 1) - cVal s : ℕ) : ℝ))
  else if s < 2 * k - 1 then
    (col s : ℝ) - (4 / 10 : ℝ) * (((j.val - cVal s : ℕ) : ℝ) / ((cVal (s + 1) - cVal s : ℕ) : ℝ))
  else if wcVal = m then
    -((4 / 10 : ℝ) * (((j.val - cVal s : ℕ) : ℝ) / ((m - cVal s : ℕ) : ℝ)))
  else if j.val < wcVal then
    -(11 / 10 : ℝ) - (8 / 10 : ℝ) * (((j.val - cVal s : ℕ) : ℝ) / ((wcVal - cVal s : ℕ) : ℝ))
  else if j.val = wcVal then -1
  else -1 + (((j.val - wcVal : ℕ) : ℝ) / ((m - wcVal : ℕ) : ℝ))

/-- Evaluation formula for `cycleXFun`. -/
theorem cycleXFun_eq {V : Type*} (R : ReebGraph V) {m k : ℕ}
    (e : Fin m ≃ V) (t : ℝ) (c : Fin (2 * k) → Fin m) (j : Fin m) :
    cycleXFun R e t c j =
      if j.val = cycleCVal c (cycleSeg c j) then (cycleCol k (cycleSeg c j) : ℝ)
      else if cycleSeg c j < k then
        (cycleCol k (cycleSeg c j) : ℝ) +
          (4 / 10 : ℝ) * (((j.val - cycleCVal c (cycleSeg c j) : ℕ) : ℝ) /
            ((cycleCVal c (cycleSeg c j + 1) - cycleCVal c (cycleSeg c j) : ℕ) : ℝ))
      else if cycleSeg c j < 2 * k - 1 then
        (cycleCol k (cycleSeg c j) : ℝ) -
          (4 / 10 : ℝ) * (((j.val - cycleCVal c (cycleSeg c j) : ℕ) : ℝ) /
            ((cycleCVal c (cycleSeg c j + 1) - cycleCVal c (cycleSeg c j) : ℕ) : ℝ))
      else if cycleWcVal R e t c = m then
        -((4 / 10 : ℝ) * (((j.val - cycleCVal c (cycleSeg c j) : ℕ) : ℝ) /
          ((m - cycleCVal c (cycleSeg c j) : ℕ) : ℝ)))
      else if j.val < cycleWcVal R e t c then
        -(11 / 10 : ℝ) - (8 / 10 : ℝ) * (((j.val - cycleCVal c (cycleSeg c j) : ℕ) : ℝ) /
          ((cycleWcVal R e t c - cycleCVal c (cycleSeg c j) : ℕ) : ℝ))
      else if j.val = cycleWcVal R e t c then -1
      else -1 + (((j.val - cycleWcVal R e t c : ℕ) : ℝ) / ((m - cycleWcVal R e t c : ℕ) : ℝ)) :=
  rfl

/-- Directed edge curve `cycleEdgeCurve` for edge `i ↦ (i + 1) % m` in the cycle drawing. -/
@[expose] noncomputable def cycleEdgeCurve {V : Type*} (R : ReebGraph V) {m k : ℕ}
    (hm : 3 ≤ m) (e : Fin m ≃ V) (b t : ℝ) (c : Fin (2 * k) → Fin m) (i : Fin m) (y : ℝ) : ℝ :=
  let s := cycleSeg c i
  let j := cycleNextI hm i
  let cVal := cycleCVal c
  let col := cycleCol k
  let wcVal := cycleWcVal R e t c
  let ε := cycleEps R e b t
  let xFun := cycleXFun R e t c
  let xi := xFun i; let hi := R.height (e i)
  let xj := xFun j; let hj := R.height (e j)
  if i.val + 1 = cVal (s + 1) ∧ s < k then
    if s % 2 = 0 then oneBendCurve xj b ((col s : ℝ) + 45 / 100) (b + ε) xi hi y
    else oneBendCurve xi hi ((col s : ℝ) + 45 / 100) (t - ε) xj t y
  else if i.val + 1 = cVal (s + 1) ∧ s < 2 * k - 1 then
    let c_slab : ℕ := 2 * k - 2 - s
    if s % 2 = 0 then oneBendCurve xj b ((c_slab : ℝ) + 55 / 100) (b + ε) xi hi y
    else oneBendCurve xi hi ((c_slab : ℝ) + 55 / 100) (t - ε) xj t y
  else if s = 2 * k - 1 ∧ wcVal = m ∧ i.val + 1 = m then
    oneBendCurve xi hi (-(45 / 100 : ℝ)) (t - ε) 0 t y
  else if s = 2 * k - 1 ∧ wcVal < m ∧ i.val = cVal (2 * k - 1) then
    oneBendCurve 0 b (-(11 / 10 : ℝ)) (b + ε) xj hj y
  else if s = 2 * k - 1 ∧ wcVal < m ∧ cVal (2 * k - 1) < i.val ∧ i.val + 1 = wcVal then
    oneBendCurve xi hi (-(195 / 100 : ℝ)) (t - ε) (-1) t y
  else
    linearInterp xi hi xj hj y

/-- Evaluation formula for `cycleEdgeCurve`. -/
theorem cycleEdgeCurve_eq {V : Type*} (R : ReebGraph V) {m k : ℕ}
    (hm : 3 ≤ m) (e : Fin m ≃ V) (b t : ℝ) (c : Fin (2 * k) → Fin m) (i : Fin m) (y : ℝ) :
    cycleEdgeCurve R hm e b t c i y =
      if i.val + 1 = cycleCVal c (cycleSeg c i + 1) ∧ cycleSeg c i < k then
        if cycleSeg c i % 2 = 0 then
          oneBendCurve (cycleXFun R e t c (cycleNextI hm i)) b
            ((cycleCol k (cycleSeg c i) : ℝ) + 45 / 100) (b + cycleEps R e b t)
            (cycleXFun R e t c i) (R.height (e i)) y
        else
          oneBendCurve (cycleXFun R e t c i) (R.height (e i))
            ((cycleCol k (cycleSeg c i) : ℝ) + 45 / 100) (t - cycleEps R e b t)
            (cycleXFun R e t c (cycleNextI hm i)) t y
      else if i.val + 1 = cycleCVal c (cycleSeg c i + 1) ∧ cycleSeg c i < 2 * k - 1 then
        if cycleSeg c i % 2 = 0 then
          oneBendCurve (cycleXFun R e t c (cycleNextI hm i)) b
            (((2 * k - 2 - cycleSeg c i : ℕ) : ℝ) + 55 / 100) (b + cycleEps R e b t)
            (cycleXFun R e t c i) (R.height (e i)) y
        else
          oneBendCurve (cycleXFun R e t c i) (R.height (e i))
            (((2 * k - 2 - cycleSeg c i : ℕ) : ℝ) + 55 / 100) (t - cycleEps R e b t)
            (cycleXFun R e t c (cycleNextI hm i)) t y
      else if cycleSeg c i = 2 * k - 1 ∧ cycleWcVal R e t c = m ∧ i.val + 1 = m then
        oneBendCurve (cycleXFun R e t c i) (R.height (e i)) (-(45 / 100 : ℝ))
          (t - cycleEps R e b t) 0 t y
      else if cycleSeg c i = 2 * k - 1 ∧ cycleWcVal R e t c < m ∧
          i.val = cycleCVal c (2 * k - 1) then
        oneBendCurve 0 b (-(11 / 10 : ℝ)) (b + cycleEps R e b t)
          (cycleXFun R e t c (cycleNextI hm i)) (R.height (e (cycleNextI hm i))) y
      else if cycleSeg c i = 2 * k - 1 ∧ cycleWcVal R e t c < m ∧
          cycleCVal c (2 * k - 1) < i.val ∧ i.val + 1 = cycleWcVal R e t c then
        oneBendCurve (cycleXFun R e t c i) (R.height (e i)) (-(195 / 100 : ℝ))
          (t - cycleEps R e b t) (-1) t y
      else
        linearInterp (cycleXFun R e t c i) (R.height (e i))
          (cycleXFun R e t c (cycleNextI hm i)) (R.height (e (cycleNextI hm i))) y := rfl

/-- `cycleCVal c 0 = 0`. -/
theorem cycleCVal_zero {V : Type*} {R : ReebGraph V} {m k : ℕ} {e : Fin m ≃ V} {b t : ℝ}
    {c : Fin (2 * k) → Fin m} (hctx : CycleDrawHyp R e b t c) :
    cycleCVal c 0 = 0 := by
  have hk_pos := hctx.hk_pos
  simp [cycleCVal, show 0 < 2 * k by omega, hctx.hc0]

/-- `cycleCVal c` is strictly increasing on `s < 2*k`. -/
theorem cycleCVal_strict {V : Type*} {R : ReebGraph V} {m k : ℕ} {e : Fin m ≃ V} {b t : ℝ}
    {c : Fin (2 * k) → Fin m} (hctx : CycleDrawHyp R e b t c) {s : ℕ} (hs : s < 2 * k) :
    cycleCVal c s < cycleCVal c (s + 1) := by
  by_cases hs1 : s + 1 < 2 * k
  · simp only [cycleCVal, hs, hs1, ↓reduceDIte]
    exact hctx.hc_mono (show (⟨s, hs⟩ : Fin (2 * k)) < ⟨s + 1, hs1⟩ from by change s < s + 1; omega)
  · simp only [cycleCVal, hs, hs1, ↓reduceDIte]
    exact (c ⟨s, hs⟩).isLt

/-- `cycleCVal c` is monotone on `[0, 2*k]`. -/
theorem cycleCVal_mono {V : Type*} {R : ReebGraph V} {m k : ℕ} {e : Fin m ≃ V} {b t : ℝ}
    {c : Fin (2 * k) → Fin m} (hctx : CycleDrawHyp R e b t c) {s₁ s₂ : ℕ}
    (hle : s₁ ≤ s₂) (h2k : s₂ ≤ 2 * k) : cycleCVal c s₁ ≤ cycleCVal c s₂ := by
  induction s₂ with
  | zero =>
    have h0 : s₁ = 0 := by omega
    subst h0; exact le_rfl
  | succ s ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact le_trans (ih (by omega) (by omega)) (cycleCVal_strict hctx (by omega)).le

/-- `cycleCVal c` is strictly monotone on `[0, 2*k]`. -/
theorem cycleCVal_strict' {V : Type*} {R : ReebGraph V} {m k : ℕ} {e : Fin m ≃ V} {b t : ℝ}
    {c : Fin (2 * k) → Fin m} (hctx : CycleDrawHyp R e b t c) {s₁ s₂ : ℕ}
    (hlt : s₁ < s₂) (h2k : s₂ ≤ 2 * k) : cycleCVal c s₁ < cycleCVal c s₂ :=
  lt_of_lt_of_le (cycleCVal_strict hctx (by omega)) (cycleCVal_mono hctx (by omega) h2k)

/-- Critical vertex heights alternate between `t` (even `s`) and `b` (odd `s`). -/
theorem cycleC_height {V : Type*} {R : ReebGraph V} {m k : ℕ} {e : Fin m ≃ V} {b t : ℝ}
    {c : Fin (2 * k) → Fin m} (hctx : CycleDrawHyp R e b t c) (s : ℕ) (hs : s < 2 * k) :
    R.height (e ⟨cycleCVal c s, by simp only [cycleCVal, hs, ↓reduceDIte]; exact (c ⟨s,
      hs⟩).isLt⟩) =
      if s % 2 = 0 then t else b := by
  have heq : (⟨cycleCVal c s, by simp only [cycleCVal, hs, ↓reduceDIte]; exact (c ⟨s, hs⟩).isLt⟩ :
      Fin m) = c ⟨s, hs⟩ := Fin.ext (by simp [cycleCVal, hs])
  rw [heq]
  by_cases hev : s % 2 = 0
  · simp only [hev, ↓reduceIte]
    have h1 := (hctx.hc_ht ⟨s / 2, by omega⟩).1
    exact (congrArg (fun x ↦ R.height (e (c x))) (Fin.ext (by dsimp only; omega))).trans h1
  · simp only [hev, ↓reduceIte]
    have h1 := (hctx.hc_ht ⟨s / 2, by omega⟩).2
    exact (congrArg (fun x ↦ R.height (e (c x))) (Fin.ext (by dsimp only; omega))).trans h1

/-- `cycleCVal c (2 * k - 1) < cycleWcVal R e t c`. -/
theorem cycleWcVal_gt {V : Type*} {R : ReebGraph V} {m k : ℕ} {e : Fin m ≃ V} {b t : ℝ}
    {c : Fin (2 * k) → Fin m} (hctx : CycleDrawHyp R e b t c) :
    cycleCVal c (2 * k - 1) < cycleWcVal R e t c := by
  classical
  have hk_pos := hctx.hk_pos
  dsimp only [cycleWcVal]
  split_ifs with hne
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2.1
  · simp only [cycleCVal, show 2 * k - 1 < 2 * k by omega, ↓reduceDIte]
    exact (c ⟨2 * k - 1, by omega⟩).isLt

/-- `cycleWcVal R e t c ≤ m`. -/
theorem cycleWcVal_le {V : Type*} {R : ReebGraph V} {m k : ℕ} {e : Fin m ≃ V} {t : ℝ}
    {c : Fin (2 * k) → Fin m} : cycleWcVal R e t c ≤ m := by
  classical
  dsimp only [cycleWcVal]
  split_ifs with hne
  · exact (Finset.min' _ hne).isLt.le
  · exact le_rfl

/-- If `cycleWcVal < m`, its vertex has height `t`. -/
theorem cycleWcVal_ht {V : Type*} {R : ReebGraph V} {m k : ℕ} {e : Fin m ≃ V} {t : ℝ}
    {c : Fin (2 * k) → Fin m} (hlt : cycleWcVal R e t c < m) :
    R.height (e ⟨cycleWcVal R e t c, hlt⟩) = t := by
  classical
  dsimp only [cycleWcVal] at hlt ⊢
  split_ifs at hlt with hne
  · simp only [hne, ↓reduceDIte]
    exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2.2
  · omega

/-- Every vertex strictly between `cVal (2k-1)` and `wcVal` has height `< t`. -/
theorem cycleWcVal_before_lt_t {V : Type*} {R : ReebGraph V} {m k : ℕ} {e : Fin m ≃ V} {b t : ℝ}
    {c : Fin (2 * k) → Fin m} (hctx : CycleDrawHyp R e b t c) (i : Fin m)
    (hlo : cycleCVal c (2 * k - 1) < i.val) (hhi : i.val < cycleWcVal R e t c) :
    R.height (e i) < t := by
  classical
  refine lt_of_le_of_ne (hctx.hbt_bounds (e i)).2 fun heq ↦ ?_
  dsimp only [cycleWcVal] at hhi
  split_ifs at hhi with hne
  · have hmem : i ∈ Finset.univ.filter (fun j : Fin m ↦
        cycleCVal c (2 * k - 1) < j.val ∧ R.height (e j) = t) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo, heq⟩
    have hmin : (Finset.min' _ hne).val ≤ i.val := Finset.min'_le _ i hmem
    omega
  · exact hne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo, heq⟩⟩

/-- Every vertex at or after `wcVal` has height `> b`. -/
theorem cycleWcVal_after_gt_b {V : Type*} {R : ReebGraph V} {m k : ℕ} {e : Fin m ≃ V} {b t : ℝ}
    {c : Fin (2 * k) → Fin m} (hctx : CycleDrawHyp R e b t c) (i : Fin m)
    (hge : cycleWcVal R e t c ≤ i.val) : b < R.height (e i) := by
  have hk_pos := hctx.hk_pos
  have hlt_m : cycleWcVal R e t c < m := lt_of_le_of_lt hge i.isLt
  rcases eq_or_lt_of_le hge with heq | hlt
  · have hi' : i = ⟨cycleWcVal R e t c, hlt_m⟩ := Fin.ext heq.symm
    rw [hi', cycleWcVal_ht hlt_m]; exact hctx.hbt
  · refine lt_of_le_of_ne (hctx.hbt_bounds (e i)).1 fun heq ↦ ?_
    have hgt_last : (c ⟨2 * k - 1, by omega⟩).val < cycleWcVal R e t c := by
      simpa [cycleCVal, show 2 * k - 1 < 2 * k by omega] using cycleWcVal_gt hctx
    exact hctx.hwrap ⟨cycleWcVal R e t c, hlt_m⟩ i hgt_last hlt ⟨cycleWcVal_ht hlt_m, heq.symm⟩

/-- Bend-height margin invariants for `cycleEps R e b t`. -/
theorem cycleEps_props {V : Type*} {R : ReebGraph V} {m k : ℕ} {e : Fin m ≃ V} {b t : ℝ}
    {c : Fin (2 * k) → Fin m} (hctx : CycleDrawHyp R e b t c) :
    let ε := cycleEps R e b t
    0 < ε ∧
    (∀ i : Fin m, b < R.height (e i) → b + ε < R.height (e i)) ∧
    (∀ i : Fin m, R.height (e i) < t → R.height (e i) < t - ε) ∧
    b + ε < t - ε := by
  classical
  have hm := hctx.hm; have hk_pos := hctx.hk_pos; have hbt := hctx.hbt
  let aboveB : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ b < R.height (e i)
  let belowT : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ R.height (e i) < t
  have h0_ht : R.height (e ⟨0, by omega⟩) = t := by
    have h0 := cycleC_height hctx 0 (by omega)
    simp only [cycleCVal_zero hctx, Nat.zero_mod, ↓reduceIte] at h0; exact h0
  have haboveB_ne : aboveB.Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h0_ht]; exact hbt⟩⟩
  have hbelowT_ne : belowT.Nonempty :=
    ⟨c ⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have h1 : (⟨1, by omega⟩ : Fin (2 * k)) = ⟨2 * (⟨0, by omega⟩ : Fin k).val + 1, by omega⟩ :=
        rfl
      rw [h1, (hctx.hc_ht ⟨0, by omega⟩).2]; exact hbt⟩⟩
  let δB : ℝ := aboveB.inf' haboveB_ne (fun i ↦ R.height (e i) - b)
  let δT : ℝ := belowT.inf' hbelowT_ne (fun i ↦ t - R.height (e i))
  have hδB_pos : 0 < δB := by
    rw [Finset.lt_inf'_iff]; intro i hi; exact sub_pos.mpr (Finset.mem_filter.mp hi).2
  have hδT_pos : 0 < δT := by
    rw [Finset.lt_inf'_iff]; intro i hi; exact sub_pos.mpr (Finset.mem_filter.mp hi).2
  have hε_eq : cycleEps R e b t = min δB δT / 3 := by
    simp only [cycleEps, aboveB, belowT, haboveB_ne, hbelowT_ne, ↓reduceDIte, δB, δT]
  have hε_pos : 0 < cycleEps R e b t := by rw [hε_eq]; linarith [lt_min hδB_pos hδT_pos]
  refine ⟨hε_pos, ?_, ?_, ?_⟩
  · intro i hi
    have h1 : δB ≤ R.height (e i) - b :=
      Finset.inf'_le (f := fun i : Fin m ↦ R.height (e i) - b)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    rw [hε_eq]; linarith [min_le_left δB δT, lt_min hδB_pos hδT_pos]
  · intro i hi
    have h1 : δT ≤ t - R.height (e i) :=
      Finset.inf'_le (f := fun i : Fin m ↦ t - R.height (e i))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    rw [hε_eq]; linarith [min_le_right δB δT, lt_min hδB_pos hδT_pos]
  · have h2 : δB ≤ t - b := by
      have hmem : (⟨0, by omega⟩ : Fin m) ∈ aboveB :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h0_ht]; exact hbt⟩
      simpa [h0_ht] using Finset.inf'_le (f := fun i : Fin m ↦ R.height (e i) - b) hmem
    rw [hε_eq]
    have hmin_le : min δB δT ≤ t - b := le_trans (min_le_left δB δT) h2
    linarith [lt_min hδB_pos hδT_pos]

/-- Arc containment for `cycleSeg c j`. -/
theorem cycleSeg_spec {V : Type*} {R : ReebGraph V} {m k : ℕ} {e : Fin m ≃ V} {b t : ℝ}
    {c : Fin (2 * k) → Fin m} (hctx : CycleDrawHyp R e b t c) (j : Fin m) :
    cycleSeg c j < 2 * k ∧ cycleCVal c (cycleSeg c j) ≤ j.val ∧
      j.val < cycleCVal c (cycleSeg c j + 1) := by
  have hk_pos := hctx.hk_pos
  let S_le : Finset ℕ := (Finset.range (2 * k)).filter fun s ↦ cycleCVal c s ≤ j.val
  have hne : S_le.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    by rw [cycleCVal_zero hctx]; exact Nat.zero_le _⟩⟩
  have hseg_eq : cycleSeg c j = S_le.max' hne := by simp only [cycleSeg, S_le, hne, ↓reduceDIte]
  rw [hseg_eq]
  have hs_mem := Finset.max'_mem S_le hne
  have hs_lt : S_le.max' hne < 2 * k := Finset.mem_range.mp (Finset.mem_filter.mp hs_mem).1
  have hs_le : cycleCVal c (S_le.max' hne) ≤ j.val := (Finset.mem_filter.mp hs_mem).2
  refine ⟨hs_lt, hs_le, ?_⟩
  by_contra hge
  have hle' : cycleCVal c (S_le.max' hne + 1) ≤ j.val := not_lt.mp hge
  by_cases hs1 : S_le.max' hne + 1 < 2 * k
  · have hmem1 : S_le.max' hne + 1 ∈ S_le :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs1, hle'⟩
    have := Finset.le_max' S_le (S_le.max' hne + 1) hmem1; omega
  · have : cycleCVal c (S_le.max' hne + 1) = m := by simp [cycleCVal, hs1]
    have := j.isLt; omega

/-- Uniqueness of `cycleSeg c j`. -/
theorem cycleSeg_uniq {V : Type*} {R : ReebGraph V} {m k : ℕ} {e : Fin m ≃ V} {b t : ℝ}
    {c : Fin (2 * k) → Fin m} (hctx : CycleDrawHyp R e b t c) (j : Fin m) (s : ℕ)
    (hs : s < 2 * k) (hlo : cycleCVal c s ≤ j.val) (hhi : j.val < cycleCVal c (s + 1)) :
    cycleSeg c j = s := by
  obtain ⟨h1, h2, h3⟩ := cycleSeg_spec hctx j
  rcases lt_trichotomy (cycleSeg c j) s with hlt | heq | hgt
  · have := cycleCVal_mono hctx (by omega : cycleSeg c j + 1 ≤ s) (by omega); omega
  · exact heq
  · have := cycleCVal_mono hctx (by omega : s + 1 ≤ cycleSeg c j) (by omega); omega

/-- Strict `x`-coordinate range of `cycleXFun` across all regimes. -/
theorem cycleXFun_range {V : Type*} {R : ReebGraph V} {m k : ℕ} {e : Fin m ≃ V} {b t : ℝ}
    {c : Fin (2 * k) → Fin m} (hctx : CycleDrawHyp R e b t c) (j : Fin m) :
    let s := cycleSeg c j
    let xFun := cycleXFun R e t c
    let cVal := cycleCVal c
    let col := cycleCol k
    let wcVal := cycleWcVal R e t c
    (j.val = cVal s → xFun j = (col s : ℝ)) ∧
    (cVal s < j.val → s < k - 1 →
      (s : ℝ) < xFun j ∧ xFun j < (s : ℝ) + 4 / 10) ∧
    (cVal s < j.val → s = k - 1 →
      ((k - 1 : ℕ) : ℝ) < xFun j ∧ xFun j < ((k - 1 : ℕ) : ℝ) + 4 / 10) ∧
    (cVal s < j.val → k ≤ s → s < 2 * k - 1 →
      ((2 * k - 2 - s : ℕ) : ℝ) + 6 / 10 < xFun j ∧
      xFun j < ((2 * k - 2 - s : ℕ) : ℝ) + 1) ∧
    (cVal s < j.val → s = 2 * k - 1 →
      (wcVal = m → -(4 / 10 : ℝ) < xFun j ∧ xFun j < 0) ∧
      (wcVal < m →
        (j.val < wcVal → -(19 / 10 : ℝ) < xFun j ∧ xFun j < -(11 / 10 : ℝ)) ∧
        (j.val = wcVal → xFun j = -1) ∧
        (wcVal < j.val → -1 < xFun j ∧ xFun j < 0))) := by
  have hk_pos := hctx.hk_pos
  have hwc_gt := cycleWcVal_gt hctx
  obtain ⟨hs_lt, hs_lo, hs_hi⟩ := cycleSeg_spec hctx j
  dsimp only
  set s := cycleSeg c j
  refine ⟨fun h ↦ by simp [cycleXFun, s, h], ?_, ?_, ?_, ?_⟩
  · intro hgt hsk
    have hne : j.val ≠ cycleCVal c s := hgt.ne'
    have hsk' : s < k := by omega
    simp only [cycleXFun, cycleCol, s, hne, hsk', ↓reduceIte]
    have hden : (0 : ℝ) < ((cycleCVal c (s + 1) - cycleCVal c s : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by omega)
    have hnum_pos : (0 : ℝ) < ((j.val - cycleCVal c s : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnum_lt : ((j.val - cycleCVal c s : ℕ) : ℝ) <
        ((cycleCVal c (s + 1) - cycleCVal c s : ℕ) : ℝ) :=
      Nat.cast_lt.mpr (by omega)
    have h0 : 0 < ((j.val - cycleCVal c s : ℕ) : ℝ) /
        ((cycleCVal c (s + 1) - cycleCVal c s : ℕ) : ℝ) := div_pos hnum_pos hden
    have h1 : ((j.val - cycleCVal c s : ℕ) : ℝ) /
        ((cycleCVal c (s + 1) - cycleCVal c s : ℕ) : ℝ) < 1 := (div_lt_one hden).mpr hnum_lt
    exact ⟨by linarith, by linarith⟩
  · intro hgt hsk
    have hne : j.val ≠ cycleCVal c s := hgt.ne'
    have hsk' : s < k := by omega
    simp only [cycleXFun, cycleCol, s, hne, hsk', ↓reduceIte]
    have hs_eq : cycleSeg c j = k - 1 := hsk
    rw [hs_eq]
    have hden : (0 : ℝ) < ((cycleCVal c (k - 1 + 1) - cycleCVal c (k - 1) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by rw [← hsk]; omega)
    have hnum_pos : (0 : ℝ) < ((j.val - cycleCVal c (k - 1) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by rw [← hsk]; omega)
    have hnum_lt : ((j.val - cycleCVal c (k - 1) : ℕ) : ℝ) <
        ((cycleCVal c (k - 1 + 1) - cycleCVal c (k - 1) : ℕ) : ℝ) :=
      Nat.cast_lt.mpr (by rw [← hsk]; omega)
    have h0 := div_pos hnum_pos hden
    have h1 := (div_lt_one hden).mpr hnum_lt
    exact ⟨by linarith, by linarith⟩
  · intro hgt hks hs2
    have hne : j.val ≠ cycleCVal c s := hgt.ne'
    have hnotk : ¬ s < k := by omega
    simp only [cycleXFun, cycleCol, s, hne, hnotk, hs2, ↓reduceIte]
    have hcol_eq : ((2 * k - 1 - s : ℕ) : ℝ) = ((2 * k - 2 - s : ℕ) : ℝ) + 1 := by
      have : 2 * k - 1 - s = (2 * k - 2 - s) + 1 := by omega
      rw [this]; push_cast; ring
    rw [hcol_eq]
    have hden : (0 : ℝ) < ((cycleCVal c (s + 1) - cycleCVal c s : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by omega)
    have hnum_pos : (0 : ℝ) < ((j.val - cycleCVal c s : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnum_lt : ((j.val - cycleCVal c s : ℕ) : ℝ) <
        ((cycleCVal c (s + 1) - cycleCVal c s : ℕ) : ℝ) :=
      Nat.cast_lt.mpr (by omega)
    have h0 := div_pos hnum_pos hden
    have h1 := (div_lt_one hden).mpr hnum_lt
    exact ⟨by linarith, by linarith⟩
  · intro hgt hs2
    have hne : j.val ≠ cycleCVal c s := hgt.ne'
    have hnotk : ¬ s < k := by omega
    have hnot2 : ¬ s < 2 * k - 1 := by omega
    have hm_eq : cycleCVal c (s + 1) = m := by
      simp [cycleCVal, show ¬ s + 1 < 2 * k by omega]
    rw [hm_eq] at hs_hi
    refine ⟨fun hwm ↦ ?_, fun hwm ↦ ⟨?_, ?_, ?_⟩⟩
    · simp only [cycleXFun, s, hne, hnotk, hnot2, hwm, ↓reduceIte]
      have hden : (0 : ℝ) < ((m - cycleCVal c s : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have h0 : 0 < ((j.val - cycleCVal c s : ℕ) : ℝ) / ((m - cycleCVal c s : ℕ) : ℝ) :=
        div_pos (Nat.cast_pos.mpr (by omega)) hden
      have h1 : ((j.val - cycleCVal c s : ℕ) : ℝ) / ((m - cycleCVal c s : ℕ) : ℝ) < 1 :=
        (div_lt_one hden).mpr (Nat.cast_lt.mpr (by omega))
      exact ⟨by linarith, by linarith⟩
    · intro hjw
      simp only [cycleXFun, s, hne, hnotk, hnot2, hwm.ne, hjw, ↓reduceIte]
      have hden : (0 : ℝ) < ((cycleWcVal R e t c - cycleCVal c s : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (by rw [hs2]; omega)
      have h0 : 0 < ((j.val - cycleCVal c s : ℕ) : ℝ) /
          ((cycleWcVal R e t c - cycleCVal c s : ℕ) : ℝ) :=
        div_pos (Nat.cast_pos.mpr (by omega)) hden
      have h1 : ((j.val - cycleCVal c s : ℕ) : ℝ) /
          ((cycleWcVal R e t c - cycleCVal c s : ℕ) : ℝ) < 1 :=
        (div_lt_one hden).mpr (Nat.cast_lt.mpr (by omega))
      exact ⟨by linarith, by linarith⟩
    · intro hjw
      simp only [cycleXFun, s, hne, hnotk, hnot2, hwm.ne, ↓reduceIte]
      rw [hjw]; simp
    · intro hjw
      simp only [cycleXFun, s, hne, hnotk, hnot2, hwm.ne,
        show ¬ j.val < cycleWcVal R e t c by omega,
        show j.val ≠ cycleWcVal R e t c by omega, ↓reduceIte]
      have hden : (0 : ℝ) < ((m - cycleWcVal R e t c : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have h0 : 0 < ((j.val - cycleWcVal R e t c : ℕ) : ℝ) / ((m - cycleWcVal R e t c : ℕ) : ℝ) :=
        div_pos (Nat.cast_pos.mpr (by omega)) hden
      have h1 : ((j.val - cycleWcVal R e t c : ℕ) : ℝ) / ((m - cycleWcVal R e t c : ℕ) : ℝ) < 1 :=
        (div_lt_one hden).mpr (Nat.cast_lt.mpr (by omega))
      exact ⟨by linarith, by linarith⟩

/-- Within any single arc, `cycleXFun` is injective on interior vertices. -/
theorem cycleXFun_arc_inj {V : Type*} {R : ReebGraph V} {m k : ℕ} {e : Fin m ≃ V} {b t : ℝ}
    {c : Fin (2 * k) → Fin m} (hctx : CycleDrawHyp R e b t c) (j₁ j₂ : Fin m)
    (hlt : j₁.val < j₂.val) (hseg : cycleSeg c j₁ = cycleSeg c j₂)
    (hgt1 : cycleCVal c (cycleSeg c j₁) < j₁.val) :
    cycleXFun R e t c j₁ ≠ cycleXFun R e t c j₂ := by
  have hk_pos := hctx.hk_pos
  have hwc_gt := cycleWcVal_gt hctx
  have hwc_le : cycleWcVal R e t c ≤ m := cycleWcVal_le
  have hseg_spec := cycleSeg_spec hctx
  have hxFun_range := cycleXFun_range hctx
  set s := cycleSeg c j₁
  obtain ⟨hs_lt, _, hs_hi2⟩ := hseg_spec j₂
  rw [← hseg] at hs_lt hs_hi2
  have hne1 : j₁.val ≠ cycleCVal c s := hgt1.ne'
  have hne2 : j₂.val ≠ cycleCVal c s := by omega
  by_cases hsk : s < k
  · simp only [cycleXFun, ← hseg, s, hne1, hne2, hsk, ↓reduceIte]
    have hden : (0 : ℝ) < ((cycleCVal c (s + 1) - cycleCVal c s : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by omega)
    have hlt_q : ((j₁.val - cycleCVal c s : ℕ) : ℝ) /
        ((cycleCVal c (s + 1) - cycleCVal c s : ℕ) : ℝ) <
        ((j₂.val - cycleCVal c s : ℕ) : ℝ) /
        ((cycleCVal c (s + 1) - cycleCVal c s : ℕ) : ℝ) :=
      div_lt_div_of_pos_right (Nat.cast_lt.mpr (by omega)) hden
    linarith
  · by_cases hs2 : s < 2 * k - 1
    · simp only [cycleXFun, ← hseg, s, hne1, hne2, hsk, hs2, ↓reduceIte]
      have hden : (0 : ℝ) < ((cycleCVal c (s + 1) - cycleCVal c s : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (by omega)
      have hlt_q : ((j₁.val - cycleCVal c s : ℕ) : ℝ) /
          ((cycleCVal c (s + 1) - cycleCVal c s : ℕ) : ℝ) <
          ((j₂.val - cycleCVal c s : ℕ) : ℝ) /
          ((cycleCVal c (s + 1) - cycleCVal c s : ℕ) : ℝ) :=
        div_lt_div_of_pos_right (Nat.cast_lt.mpr (by omega)) hden
      linarith
    · have hs_eq : s = 2 * k - 1 := by omega
      by_cases hwm : cycleWcVal R e t c = m
      · simp only [cycleXFun, ← hseg, s, hne1, hne2, hsk, hs2, hwm, ↓reduceIte]
        have hden : (0 : ℝ) < ((m - cycleCVal c s : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlt_q : ((j₁.val - cycleCVal c s : ℕ) : ℝ) / ((m - cycleCVal c s : ℕ) : ℝ) <
            ((j₂.val - cycleCVal c s : ℕ) : ℝ) / ((m - cycleCVal c s : ℕ) : ℝ) :=
          div_lt_div_of_pos_right (Nat.cast_lt.mpr (by omega)) hden
        linarith
      · have hwm_lt : cycleWcVal R e t c < m := lt_of_le_of_ne hwc_le hwm
        have hr1 := (hxFun_range j₁).2.2.2.2 hgt1 hs_eq |>.2 hwm_lt
        have hr2 := (hxFun_range j₂).2.2.2.2 (by rw [← hseg]; omega) (by rw [← hseg]; exact hs_eq)
          |>.2 hwm_lt
        rcases lt_trichotomy j₁.val (cycleWcVal R e t c) with h1l | h1e | h1g <;>
          rcases lt_trichotomy j₂.val (cycleWcVal R e t c) with h2l | h2e | h2g
        · simp only [cycleXFun, ← hseg, s, hne1, hne2, hsk, hs2, hwm, h1l, h2l, ↓reduceIte]
          have hden : (0 : ℝ) < ((cycleWcVal R e t c - cycleCVal c s : ℕ) : ℝ) :=
            Nat.cast_pos.mpr (by rw [hs_eq]; omega)
          have hlt_q : ((j₁.val - cycleCVal c s : ℕ) : ℝ) /
              ((cycleWcVal R e t c - cycleCVal c s : ℕ) : ℝ) <
              ((j₂.val - cycleCVal c s : ℕ) : ℝ) /
              ((cycleWcVal R e t c - cycleCVal c s : ℕ) : ℝ) :=
            div_lt_div_of_pos_right (Nat.cast_lt.mpr (by omega)) hden
          linarith
        · linarith [(hr1.1 h1l).2, hr2.2.1 h2e]
        · linarith [(hr1.1 h1l).2, (hr2.2.2 h2g).1]
        · omega
        · omega
        · linarith [hr1.2.1 h1e, (hr2.2.2 h2g).1]
        · omega
        · omega
        · simp only [cycleXFun, ← hseg, s, hne1, hne2, hsk, hs2, hwm,
            show ¬ j₁.val < cycleWcVal R e t c by omega,
            show j₁.val ≠ cycleWcVal R e t c by omega,
            show ¬ j₂.val < cycleWcVal R e t c by omega,
            show j₂.val ≠ cycleWcVal R e t c by omega, ↓reduceIte]
          have hden : (0 : ℝ) < ((m - cycleWcVal R e t c : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hlt_q : ((j₁.val - cycleWcVal R e t c : ℕ) : ℝ) /
              ((m - cycleWcVal R e t c : ℕ) : ℝ) <
              ((j₂.val - cycleWcVal R e t c : ℕ) : ℝ) /
              ((m - cycleWcVal R e t c : ℕ) : ℝ) :=
            div_lt_div_of_pos_right (Nat.cast_lt.mpr (by omega)) hden
          linarith

/-- Vertex-placement injectivity `(xFun (e.symm v), R.height v)`. -/
theorem cycleXPos_injective {V : Type*} {R : ReebGraph V} {m k : ℕ} {e : Fin m ≃ V} {b t : ℝ}
    {c : Fin (2 * k) → Fin m} (hctx : CycleDrawHyp R e b t c) :
    Function.Injective (fun v : V ↦ (cycleXFun R e t c (e.symm v), R.height v)) := by
  have hk_pos := hctx.hk_pos; have hbt := hctx.hbt
  have hwc_le : cycleWcVal R e t c ≤ m := cycleWcVal_le
  have hseg_spec := cycleSeg_spec hctx
  have hxFun_range := cycleXFun_range hctx
  have hxFun_arc_inj := cycleXFun_arc_inj hctx
  have hc_height := cycleC_height hctx
  intro u v h
  suffices hfin : ∀ j₁ j₂ : Fin m,
      cycleXFun R e t c j₁ = cycleXFun R e t c j₂ →
      R.height (e j₁) = R.height (e j₂) → j₁.val < j₂.val → False by
    have hx : cycleXFun R e t c (e.symm u) = cycleXFun R e t c (e.symm v) := congrArg Prod.fst h
    have hy : R.height (e (e.symm u)) = R.height (e (e.symm v)) := by
      simpa using congrArg Prod.snd h
    by_contra hne
    have hval_ne : (e.symm u).val ≠ (e.symm v).val := fun heq ↦
      hne (e.symm.injective (Fin.ext heq))
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · exact hfin (e.symm u) (e.symm v) hx hy hlt
    · exact hfin (e.symm v) (e.symm u) hx.symm hy.symm hgt
  intro j₁ j₂ hx hy' hlt
  obtain ⟨hs₁_lt, hs₁_lo, _⟩ := hseg_spec j₁
  obtain ⟨hs₂_lt, hs₂_lo, _⟩ := hseg_spec j₂
  set s₁ := cycleSeg c j₁; set s₂ := cycleSeg c j₂
  have hr1 := hxFun_range j₁; have hr2 := hxFun_range j₂
  have hnot_nat : ∀ j : Fin m, cycleCVal c (cycleSeg c j) < j.val →
      ∀ n : ℕ, cycleXFun R e t c j ≠ (n : ℝ) := by
    intro j hgt n hn
    have hr := hxFun_range j
    obtain ⟨hsl, _, _⟩ := hseg_spec j
    by_cases h1 : cycleSeg c j < k - 1
    · obtain ⟨hl, hru⟩ := hr.2.1 hgt h1
      rw [hn] at hl hru
      have hlt1 : cycleSeg c j < n := by exact_mod_cast hl
      have hlt2 : (n : ℝ) < ((cycleSeg c j + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hlt2' : n < cycleSeg c j + 1 := by exact_mod_cast hlt2
      omega
    · by_cases h2 : cycleSeg c j = k - 1
      · obtain ⟨hl, hru⟩ := hr.2.2.1 hgt h2
        rw [hn] at hl hru
        have hlt1 : k - 1 < n := by exact_mod_cast hl
        have hlt2 : (n : ℝ) < ((k : ℕ) : ℝ) := by
          have : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
            have : (k - 1) + 1 = k := by omega
            exact_mod_cast this
          linarith
        have hlt2' : n < k := by exact_mod_cast hlt2
        omega
      · by_cases h3 : cycleSeg c j < 2 * k - 1
        · obtain ⟨hl, hru⟩ := hr.2.2.2.1 hgt (by omega) h3
          rw [hn] at hl hru
          have hlt1 : 2 * k - 2 - cycleSeg c j < n := by
            have : ((2 * k - 2 - cycleSeg c j : ℕ) : ℝ) < (n : ℝ) := by linarith
            exact_mod_cast this
          have hlt2 : n < (2 * k - 2 - cycleSeg c j) + 1 := by
            have : (n : ℝ) < (((2 * k - 2 - cycleSeg c j) + 1 : ℕ) : ℝ) := by push_cast; linarith
            exact_mod_cast this
          omega
        · have h4 : cycleSeg c j = 2 * k - 1 := by omega
          have hneg : cycleXFun R e t c j < 0 := by
            rcases eq_or_lt_of_le hwc_le with hwm | hwm
            · exact ((hr.2.2.2.2 hgt h4).1 hwm).2
            · have h := (hr.2.2.2.2 hgt h4).2 hwm
              rcases lt_trichotomy j.val (cycleWcVal R e t c) with hlt' | heq' | hgt'
              · linarith [(h.1 hlt').2]
              · linarith [h.2.1 heq']
              · exact (h.2.2 hgt').2
          rw [hn] at hneg
          linarith [Nat.cast_nonneg (α := ℝ) n]
  by_cases hc1 : j₁.val = cycleCVal c s₁ <;> by_cases hc2 : j₂.val = cycleCVal c s₂
  · have hcol_eq : cycleCol k s₁ = cycleCol k s₂ := by
      have : (cycleCol k s₁ : ℝ) = (cycleCol k s₂ : ℝ) := by
        rw [← hr1.1 hc1, ← hr2.1 hc2]; exact hx
      exact_mod_cast this
    have hs_ne : s₁ ≠ s₂ := fun heq ↦ by rw [heq] at hc1; omega
    have hpar : s₁ % 2 ≠ s₂ % 2 := by
      dsimp [cycleCol] at hcol_eq
      split_ifs at hcol_eq <;> omega
    have hh1 : R.height (e j₁) = if s₁ % 2 = 0 then t else b := by
      have heq : j₁ =
        ⟨cycleCVal c s₁, by simp only [cycleCVal, hs₁_lt, ↓reduceDIte]; exact (c ⟨s₁,
          hs₁_lt⟩).isLt⟩ :=
        Fin.ext hc1
      rw [heq]; exact hc_height s₁ hs₁_lt
    have hh2 : R.height (e j₂) = if s₂ % 2 = 0 then t else b := by
      have heq : j₂ =
        ⟨cycleCVal c s₂, by simp only [cycleCVal, hs₂_lt, ↓reduceDIte]; exact (c ⟨s₂,
          hs₂_lt⟩).isLt⟩ :=
        Fin.ext hc2
      rw [heq]; exact hc_height s₂ hs₂_lt
    rw [hh1, hh2] at hy'
    split_ifs at hy' with hp1 hp2 hp2
    · omega
    · exact hbt.ne' hy'
    · exact hbt.ne hy'
    · omega
  · rw [hr1.1 hc1] at hx
    exact hnot_nat j₂ (by dsimp only [s₂] at hs₂_lo hc2; omega) (cycleCol k s₁) hx.symm
  · rw [hr2.1 hc2] at hx
    exact hnot_nat j₁ (by dsimp only [s₁] at hs₁_lo hc1; omega) (cycleCol k s₂) hx
  · by_cases hseg : s₁ = s₂
    · exact hxFun_arc_inj j₁ j₂ hlt hseg (by dsimp only [s₁] at hs₁_lo hc1; omega) hx
    · have hdisj_int : ∀ a : Fin m, cycleCVal c (cycleSeg c a) < a.val →
          (cycleSeg c a < k - 1 ∧ (cycleSeg c a : ℝ) < cycleXFun R e t c a ∧
            cycleXFun R e t c a < (cycleSeg c a : ℝ) + 4 / 10) ∨
          (cycleSeg c a = k - 1 ∧ ((k - 1 : ℕ) : ℝ) < cycleXFun R e t c a ∧
            cycleXFun R e t c a < ((k - 1 : ℕ) : ℝ) + 4 / 10) ∨
          (k ≤ cycleSeg c a ∧ cycleSeg c a < 2 * k - 1 ∧
            ((2 * k - 2 - cycleSeg c a : ℕ) : ℝ) + 6 / 10 < cycleXFun R e t c a ∧
            cycleXFun R e t c a < ((2 * k - 2 - cycleSeg c a : ℕ) : ℝ) + 1) ∨
          (cycleSeg c a = 2 * k - 1 ∧ cycleXFun R e t c a < 0) := by
        intro a ha
        have hra := hxFun_range a; obtain ⟨hsa, _, _⟩ := hseg_spec a
        by_cases h1 : cycleSeg c a < k - 1
        · exact Or.inl ⟨h1, hra.2.1 ha h1⟩
        · by_cases h2 : cycleSeg c a = k - 1
          · exact Or.inr (Or.inl ⟨h2, hra.2.2.1 ha h2⟩)
          · by_cases h3 : cycleSeg c a < 2 * k - 1
            · exact Or.inr (Or.inr (Or.inl ⟨by omega, h3, hra.2.2.2.1 ha (by omega) h3⟩))
            · have h4 : cycleSeg c a = 2 * k - 1 := by omega
              refine Or.inr (Or.inr (Or.inr ⟨h4, ?_⟩))
              rcases eq_or_lt_of_le hwc_le with hwm | hwm
              · exact ((hra.2.2.2.2 ha h4).1 hwm).2
              · have h := (hra.2.2.2.2 ha h4).2 hwm
                rcases lt_trichotomy a.val (cycleWcVal R e t c) with hlt' | heq' | hgt'
                · linarith [(h.1 hlt').2]
                · linarith [h.2.1 heq']
                · exact (h.2.2 hgt').2
      have hdisj_floor : ∀ (n₁ n₂ : ℕ) (x : ℝ),
          (n₁ : ℝ) < x → x < (n₁ : ℝ) + 1 → (n₂ : ℝ) < x → x < (n₂ : ℝ) + 1 → n₁ = n₂ := by
        intro n₁ n₂ x h1l h1r h2l h2r
        have h1 : n₁ < n₂ + 1 := by
          exact_mod_cast (by push_cast; linarith : (n₁ : ℝ) < ((n₂ + 1 : ℕ) : ℝ))
        have h2 : n₂ < n₁ + 1 := by
          exact_mod_cast (by push_cast; linarith : (n₂ : ℝ) < ((n₁ + 1 : ℕ) : ℝ))
        omega
      have hgt1' : cycleCVal c (cycleSeg c j₁) < j₁.val := by dsimp only [s₁] at hs₁_lo hc1; omega
      have hgt2' : cycleCVal c (cycleSeg c j₂) < j₂.val := by dsimp only [s₂] at hs₂_lo hc2; omega
      rcases hdisj_int j₁ hgt1' with ⟨h1a, hl1, hr1'⟩ | ⟨h1a, hl1, hr1'⟩ |
          ⟨h1a, h1b, hl1, hr1'⟩ | ⟨h1a, hr1'⟩ <;>
        rcases hdisj_int j₂ hgt2' with ⟨h2a, hl2, hr2'⟩ | ⟨h2a, hl2, hr2'⟩ |
          ⟨h2a, h2b, hl2, hr2'⟩ | ⟨h2a, hr2'⟩
      · exact hseg (hdisj_floor s₁ s₂ (cycleXFun R e t c j₁) hl1 (by linarith)
          (hx ▸ hl2) (by linarith))
      · have := hdisj_floor s₁ (k - 1) (cycleXFun R e t c j₁) hl1 (by linarith)
          (hx ▸ hl2) (by linarith)
        omega
      · have hfl : cycleSeg c j₁ = 2 * k - 2 - cycleSeg c j₂ :=
          hdisj_floor s₁ (2 * k - 2 - s₂) (cycleXFun R e t c j₁) hl1 (by linarith)
            (by linarith) (by linarith)
        rw [hfl] at hr1'; linarith
      · linarith [Nat.cast_nonneg (α := ℝ) s₁]
      · have := hdisj_floor (k - 1) s₂ (cycleXFun R e t c j₁) hl1 (by linarith)
          (hx ▸ hl2) (by linarith)
        omega
      · exact hseg (h1a.trans h2a.symm)
      · have := hdisj_floor (k - 1) (2 * k - 2 - s₂) (cycleXFun R e t c j₁) hl1 (by linarith)
          (by linarith) (by linarith)
        omega
      · linarith [Nat.cast_nonneg (α := ℝ) (k - 1)]
      · have hfl : 2 * k - 2 - cycleSeg c j₁ = cycleSeg c j₂ :=
          hdisj_floor (2 * k - 2 - s₁) s₂ (cycleXFun R e t c j₁) (by linarith) (by linarith)
            (hx ▸ hl2) (by linarith)
        rw [hfl] at hl1; linarith
      · have := hdisj_floor (2 * k - 2 - s₁) (k - 1) (cycleXFun R e t c j₁) (by linarith)
          (by linarith) (hx ▸ hl2) (by linarith)
        omega
      · have := hdisj_floor (2 * k - 2 - s₁) (2 * k - 2 - s₂) (cycleXFun R e t c j₁) (by linarith)
          (by linarith) (by linarith) (by linarith)
        exact hseg (by omega)
      · linarith [Nat.cast_nonneg (α := ℝ) (2 * k - 2 - s₁)]
      · linarith [Nat.cast_nonneg (α := ℝ) s₂]
      · linarith [Nat.cast_nonneg (α := ℝ) (k - 1)]
      · linarith [Nat.cast_nonneg (α := ℝ) (2 * k - 2 - s₂)]
      · exact hseg (h1a.trans h2a.symm)

/-- Every cyclic step `e i ↦ e (cycleNextI hm i)` is an edge of `R`. -/
theorem cycleNext_adj {V : Type*} {R : ReebGraph V} {m k : ℕ} {e : Fin m ≃ V} {b t : ℝ}
    {c : Fin (2 * k) → Fin m} (hctx : CycleDrawHyp R e b t c) (i : Fin m) :
    R.graph.Adj (e i) (e (cycleNextI hctx.hm i)) :=
  (hctx.he _ _).mpr (Or.inl rfl)

/-- Endpoint height/position invariants for every bent branch of `cycleEdgeCurve`. -/
theorem cycleEdge_bent_conds {V : Type*} {R : ReebGraph V} {m k : ℕ} {e : Fin m ≃ V} {b t : ℝ}
    {c : Fin (2 * k) → Fin m} (hctx : CycleDrawHyp R e b t c) (i : Fin m) :
    let s := cycleSeg c i
    let j := cycleNextI hctx.hm i
    let cVal := cycleCVal c
    let wcVal := cycleWcVal R e t c
    let ε := cycleEps R e b t
    let xFun := cycleXFun R e t c
    (i.val + 1 = cVal (s + 1) ∧ s < 2 * k - 1 →
      (s % 2 = 0 → R.height (e j) = b ∧ b + ε < R.height (e i)) ∧
      (s % 2 ≠ 0 → R.height (e j) = t ∧ R.height (e i) < t - ε)) ∧
    (s = 2 * k - 1 ∧ wcVal = m ∧ i.val + 1 = m →
      R.height (e j) = t ∧ xFun j = 0 ∧ R.height (e i) < t - ε) ∧
    (s = 2 * k - 1 ∧ wcVal < m ∧ i.val = cVal (2 * k - 1) →
      R.height (e i) = b ∧ xFun i = 0 ∧ b + ε < R.height (e j)) ∧
    (s = 2 * k - 1 ∧ wcVal < m ∧ cVal (2 * k - 1) < i.val ∧ i.val + 1 = wcVal →
      R.height (e j) = t ∧ xFun j = -1 ∧ R.height (e i) < t - ε) := by
  have hm := hctx.hm; have hk_pos := hctx.hk_pos; have hbt_bounds := hctx.hbt_bounds
  have hwc_gt := cycleWcVal_gt hctx
  obtain ⟨_, hε_gt_b, hε_lt_t, _⟩ := cycleEps_props hctx
  have hcVal_0 := cycleCVal_zero hctx
  have hcVal_strict : ∀ s < 2 * k, cycleCVal c s < cycleCVal c (s + 1) :=
    fun s hs ↦ cycleCVal_strict hctx hs
  have hc_height := cycleC_height hctx
  have hwc_ht := fun hlt ↦ cycleWcVal_ht (R := R) (e := e) (t := t) (c := c) hlt
  have hseg_spec := cycleSeg_spec hctx
  have hseg_uniq := cycleSeg_uniq hctx
  have hxFun_range := cycleXFun_range hctx
  have hnext_adj := cycleNext_adj hctx
  dsimp only
  set s := cycleSeg c i
  set j := cycleNextI hm i
  obtain ⟨hs_lt, hs_lo, hs_hi⟩ := hseg_spec i
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hlast, hs2⟩
    have hj_val : j.val = cycleCVal c (s + 1) := by
      have hlt_m : cycleCVal c (s + 1) < m := by
        have : s + 1 < 2 * k := by omega
        simp only [cycleCVal, this, ↓reduceDIte]; exact (c ⟨s + 1, this⟩).isLt
      dsimp [j, cycleNextI]; rw [hlast, Nat.mod_eq_of_lt hlt_m]
    have hj_ht : R.height (e j) = if (s + 1) % 2 = 0 then t else b := by
      have hlt_m : cycleCVal c (s + 1) < m := by
        have : s + 1 < 2 * k := by omega
        simp only [cycleCVal, this, ↓reduceDIte]; exact (c ⟨s + 1, this⟩).isLt
      have heq : j = ⟨cycleCVal c (s + 1), hlt_m⟩ := Fin.ext hj_val
      rw [heq]; exact hc_height (s + 1) (by omega)
    refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
    · have hj_b : R.height (e j) = b := by
        rw [hj_ht]; simp [show (s + 1) % 2 ≠ 0 by omega]
      refine ⟨hj_b, hε_gt_b i (lt_of_le_of_ne (hbt_bounds (e i)).1 ?_)⟩
      intro heq; exact R.height_ne_of_adj (hnext_adj i) (heq.symm.trans hj_b.symm)
    · have hj_t : R.height (e j) = t := by
        rw [hj_ht]; simp [show (s + 1) % 2 = 0 by omega]
      refine ⟨hj_t, hε_lt_t i (lt_of_le_of_ne (hbt_bounds (e i)).2 ?_)⟩
      intro heq; exact R.height_ne_of_adj (hnext_adj i) (heq.trans hj_t.symm)
  · rintro ⟨hs2, hwm, hlast⟩
    have hj0 : j = ⟨0, by omega⟩ :=
      Fin.ext (by dsimp [j, cycleNextI]; rw [hlast, Nat.mod_self])
    have hj_t : R.height (e j) = t := by
      rw [hj0]; have h0 := hc_height 0 (by omega)
      simp only [hcVal_0, Nat.zero_mod, ↓reduceIte] at h0; exact h0
    have hj_x : cycleXFun R e t c j = 0 := by
      rw [hj0]
      have hs0 : cycleSeg c ⟨0, by omega⟩ = 0 := hseg_uniq _ 0 (by omega) (by rw [hcVal_0])
        (by change 0 < cycleCVal c 1; rw [← hcVal_0]; exact hcVal_strict 0 (by omega))
      simp [cycleXFun, cycleCol, hs0, hcVal_0, show 0 < k by omega]
    refine ⟨hj_t, hj_x, hε_lt_t i (lt_of_le_of_ne (hbt_bounds (e i)).2 ?_)⟩
    intro heq; exact R.height_ne_of_adj (hnext_adj i) (heq.trans hj_t.symm)
  · rintro ⟨hs2, hwm, hi_eq⟩
    have hi_b : R.height (e i) = b := by
      have hlt_m : cycleCVal c (2 * k - 1) < m := by
        simp only [cycleCVal, show 2 * k - 1 < 2 * k by omega, ↓reduceDIte]
        exact (c ⟨2 * k - 1, by omega⟩).isLt
      have heq : i = ⟨cycleCVal c (2 * k - 1), hlt_m⟩ := Fin.ext hi_eq
      rw [heq]; have h := hc_height (2 * k - 1) (by omega)
      simp only [show (2 * k - 1) % 2 ≠ 0 by omega, ↓reduceIte] at h; exact h
    have hi_x : cycleXFun R e t c i = 0 := by
      have hs2' : cycleSeg c i = 2 * k - 1 := hs2
      have h1 := (hxFun_range i).1 (by rw [hs2']; exact hi_eq)
      rw [h1, hs2']; simp [cycleCol, show ¬ 2 * k - 1 < k by omega]
    refine ⟨hi_b, hi_x, hε_gt_b j (lt_of_le_of_ne (hbt_bounds (e j)).1 ?_)⟩
    intro heq; exact R.height_ne_of_adj (hnext_adj i) (hi_b.trans heq)
  · rintro ⟨hs2, hwm, hgt, hlast⟩
    have hj_eq : j = ⟨cycleWcVal R e t c, hwm⟩ := Fin.ext (by
      dsimp [j, cycleNextI]; rw [hlast, Nat.mod_eq_of_lt hwm])
    have hj_t : R.height (e j) = t := by rw [hj_eq]; exact hwc_ht hwm
    have hj_seg : cycleSeg c j = 2 * k - 1 := hseg_uniq j (2 * k - 1) (by omega)
      (by rw [hj_eq]; exact hwc_gt.le)
      (by rw [hj_eq]; simp only [cycleCVal, show ¬ (2 * k - 1) +
        1 < 2 * k by omega, ↓reduceDIte]; exact hwm)
    have hj_x : cycleXFun R e t c j = -1 :=
      ((hxFun_range j).2.2.2.2 (by rw [hj_seg, hj_eq]; exact hwc_gt)
        hj_seg).2 hwm |>.2.1 (by rw [hj_eq])
    refine ⟨hj_t, hj_x, hε_lt_t i (lt_of_le_of_ne (hbt_bounds (e i)).2 ?_)⟩
    intro heq; exact R.height_ne_of_adj (hnext_adj i) (heq.trans hj_t.symm)

/-- Combined continuity and endpoint evaluation properties of `cycleEdgeCurve`. -/
private theorem cycleEdgeCurve_basic_props {V : Type*} {R : ReebGraph V} {m k : ℕ} {e : Fin m ≃ V}
    {b t : ℝ} {c : Fin (2 * k) → Fin m} (hctx : CycleDrawHyp R e b t c) (i : Fin m) :
    Continuous (cycleEdgeCurve R hctx.hm e b t c i) ∧
    cycleEdgeCurve R hctx.hm e b t c i (R.height (e i)) = cycleXFun R e t c i ∧
    cycleEdgeCurve R hctx.hm e b t c i (R.height (e (cycleNextI hctx.hm i))) =
      cycleXFun R e t c (cycleNextI hctx.hm i) := by
  have hk_pos := hctx.hk_pos
  obtain ⟨hε_pos, _, _, _⟩ := cycleEps_props hctx
  have hbc := cycleEdge_bent_conds hctx i
  refine ⟨?_, ?_, ?_⟩
  · unfold cycleEdgeCurve; dsimp only
    split_ifs with h1 h2 h3 h4 h5 h6 h7
    · exact oneBendCurve_continuous (by linarith)
    · exact oneBendCurve_continuous (hbc.1 ⟨h1.1, by omega⟩ |>.2 h2 |>.2)
    · exact oneBendCurve_continuous (by linarith)
    · exact oneBendCurve_continuous (hbc.1 h3 |>.2 h4 |>.2)
    · exact oneBendCurve_continuous (hbc.2.1 h5 |>.2.2)
    · exact oneBendCurve_continuous (by linarith)
    · exact oneBendCurve_continuous (hbc.2.2.2 h7 |>.2.2)
    · exact continuous_linearInterp _ _ _ _
  · unfold cycleEdgeCurve; dsimp only
    split_ifs with h1 h2 h3 h4 h5 h6 h7
    · exact oneBendCurve_right (hbc.1 ⟨h1.1, by omega⟩ |>.1 h2 |>.2)
    · exact oneBendCurve_left (hbc.1 ⟨h1.1, by omega⟩ |>.2 h2 |>.2)
    · exact oneBendCurve_right (hbc.1 h3 |>.1 h4 |>.2)
    · exact oneBendCurve_left (hbc.1 h3 |>.2 h4 |>.2)
    · exact oneBendCurve_left (hbc.2.1 h5 |>.2.2)
    · obtain ⟨hi_b, hi_x, _⟩ := hbc.2.2.1 h6
      rw [hi_b, hi_x]; exact oneBendCurve_left (by linarith)
    · exact oneBendCurve_left (hbc.2.2.2 h7 |>.2.2)
    · exact linearInterp_left _ _ _ _
  · unfold cycleEdgeCurve; dsimp only
    split_ifs with h1 h2 h3 h4 h5 h6 h7
    · rw [(hbc.1 ⟨h1.1, by omega⟩ |>.1 h2).1]; exact oneBendCurve_left (by linarith)
    · rw [(hbc.1 ⟨h1.1, by omega⟩ |>.2 h2).1]; exact oneBendCurve_right (by linarith)
    · rw [(hbc.1 h3 |>.1 h4).1]; exact oneBendCurve_left (by linarith)
    · rw [(hbc.1 h3 |>.2 h4).1]; exact oneBendCurve_right (by linarith)
    · obtain ⟨hj_t, hj_x, _⟩ := hbc.2.1 h5
      rw [hj_t, hj_x]; exact oneBendCurve_right (by linarith)
    · exact oneBendCurve_right (hbc.2.2.1 h6 |>.2.2)
    · obtain ⟨hj_t, hj_x, _⟩ := hbc.2.2.2 h7
      rw [hj_t, hj_x]; exact oneBendCurve_right (by linarith)
    · exact linearInterp_right (R.height_ne_of_adj (cycleNext_adj hctx i))

/-- Continuity of `cycleEdgeCurve`. -/
theorem cycleEdgeCurve_continuous {V : Type*} {R : ReebGraph V} {m k : ℕ} {e : Fin m ≃ V}
    {b t : ℝ} {c : Fin (2 * k) → Fin m} (hctx : CycleDrawHyp R e b t c) (i : Fin m) :
    Continuous (cycleEdgeCurve R hctx.hm e b t c i) :=
  (cycleEdgeCurve_basic_props hctx i).1

/-- Left endpoint value of `cycleEdgeCurve`. -/
theorem cycleEdgeCurve_left {V : Type*} {R : ReebGraph V} {m k : ℕ} {e : Fin m ≃ V}
    {b t : ℝ} {c : Fin (2 * k) → Fin m} (hctx : CycleDrawHyp R e b t c) (i : Fin m) :
    cycleEdgeCurve R hctx.hm e b t c i (R.height (e i)) = cycleXFun R e t c i :=
  (cycleEdgeCurve_basic_props hctx i).2.1

/-- Right endpoint value of `cycleEdgeCurve`. -/
theorem cycleEdgeCurve_right {V : Type*} {R : ReebGraph V} {m k : ℕ} {e : Fin m ≃ V}
    {b t : ℝ} {c : Fin (2 * k) → Fin m} (hctx : CycleDrawHyp R e b t c) (i : Fin m) :
    cycleEdgeCurve R hctx.hm e b t c i (R.height (e (cycleNextI hctx.hm i))) =
      cycleXFun R e t c (cycleNextI hctx.hm i) :=
  (cycleEdgeCurve_basic_props hctx i).2.2

end

end Papers.arxiv_2504_21329
