module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agustin Castellano, Shijie Pan, Enrique
   Mallada, "Data-driven Acceleration of MPC with Guarantees", arXiv:2511.13588 (v2),
   https://arxiv.org/abs/2511.13588. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2511_13588.Performance

import Mathlib.Tactic.Linarith

/-!
# Algorithm 2: Hypercube Verification and Tree Splitting

Formalizes Section 5 (Algorithm 2 / Figure 2), Appendix A (Algorithm 2), and Appendix B.5
of *Data-driven Acceleration of MPC with Guarantees* (`arXiv:2511.13588v2`).

## Main declarations

- `Papers.arxiv_2511_13588.HypercubeCell`, `Papers.arxiv_2511_13588.cellSet`:
  axis-aligned $\ell_\infty$-hypercube cells in `Fin n → ℝ`.
- `Papers.arxiv_2511_13588.splitChild`: $3^n$-ary trisection of a cell (`appen:c5`).
- `Papers.arxiv_2511_13588.splitChild_center_mid`,
  `Papers.arxiv_2511_13588.iUnion_cellSet_splitChild`,
  `Papers.arxiv_2511_13588.disjoint_ball_splitChild`: center preservation, exact covering,
  and open-interior disjointness under trisection.
- `Papers.arxiv_2511_13588.CellTree`, `Papers.arxiv_2511_13588.CellTree.refine`:
  recursive adaptive cell-verification tree (`alg:verification`, `alg:2`).
- `Papers.arxiv_2511_13588.refine_feasibility_terminates`: Stage (a) termination within depth
  `⌈log_3(h₀ L_f / ε)⌉` and certified one-step feasibility across `cellSet c₀`.
- `Papers.arxiv_2511_13588.refine_optimality_terminates`: Stage (b) `relErrorBound ≤ β`
  termination depth guarantee.

## Source correspondence

- `alg:verification`, `alg:2`, `appen:c5`, `assu:15`, `rem:4` (`main.tex:542-548`,
  `1128-1235`, `1265-1266`, `figs/algobox-and-picture.png`): all declarations in this module.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2511_13588

section HypercubeGeometry

/-- Axis-aligned hypercube ($\ell_\infty$-ball) cell in `Fin n → ℝ` (`appen:c5`, `assu:15`,
`main.tex:1196-1203`). -/
@[ext]
structure HypercubeCell (n : ℕ) where
  /-- Center point of the cell. -/
  center : Fin n → ℝ
  /-- Cell half-width ($\ell_\infty$-radius). -/
  halfWidth : ℝ

attribute [nolint defsWithUnderscore] HypercubeCell.center HypercubeCell.halfWidth

/-- Set of states represented by a hypercube cell: `Metric.closedBall c.center c.halfWidth`. -/
@[nolint defsWithUnderscore]
def cellSet {n : ℕ} (c : HypercubeCell n) : Set (Fin n → ℝ) :=
  Metric.closedBall c.center c.halfWidth

/-- Definitional formula for `cellSet`. -/
theorem cellSet_def {n : ℕ} (c : HypercubeCell n) :
    cellSet c = Metric.closedBall c.center c.halfWidth := by rfl

/-- Coordinatewise characterization of `x ∈ cellSet c` when `0 ≤ c.halfWidth`. -/
theorem mem_cellSet_iff {n : ℕ} {c : HypercubeCell n} (hh : 0 ≤ c.halfWidth) {x : Fin n → ℝ} :
    x ∈ cellSet c ↔ ∀ i : Fin n, |x i - c.center i| ≤ c.halfWidth := by
  rw [cellSet_def, Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hh]
  simp only [Pi.sub_apply, Real.norm_eq_abs]

/-- $3^n$-ary trisection child cell of `c` indexed by offset digits `d : Fin n → Fin 3`
(`appen:c5`, `main.tex:1203`, `1223`). -/
@[nolint defsWithUnderscore]
def splitChild {n : ℕ} (c : HypercubeCell n) (d : Fin n → Fin 3) : HypercubeCell n where
  center i := c.center i + (2 * c.halfWidth / 3) * (((d i : ℕ) : ℝ) - 1)
  halfWidth := c.halfWidth / 3

/-- Definitional formula for the child center. -/
@[simp]
theorem splitChild_center {n : ℕ} (c : HypercubeCell n) (d : Fin n → Fin 3) (i : Fin n) :
    (splitChild c d).center i = c.center i + (2 * c.halfWidth / 3) * (((d i : ℕ) : ℝ) - 1) :=
  by rfl

/-- Definitional formula for the child half-width (`h_{k+1} = h_k / 3`). -/
@[simp]
theorem splitChild_halfWidth {n : ℕ} (c : HypercubeCell n) (d : Fin n → Fin 3) :
    (splitChild c d).halfWidth = c.halfWidth / 3 := by rfl

/-- Center preservation (`main.tex:1203`, footnote 3): the middle child `d = fun _ ↦ 1` preserves
the parent center `c.center`. -/
theorem splitChild_center_mid {n : ℕ} (c : HypercubeCell n) :
    (splitChild c (fun _ ↦ 1)).center = c.center := by
  funext i
  rw [splitChild_center]
  simp

/-- **Exact covering of trisection (`appen:c5`, `rem:4`, `main.tex:1223`, `1265`)**:
for `0 ≤ c.halfWidth`, the $3^n$ children of `c` cover `cellSet c` exactly. -/
theorem iUnion_cellSet_splitChild {n : ℕ} {c : HypercubeCell n} (hh : 0 ≤ c.halfWidth) :
    (⋃ d : Fin n → Fin 3, cellSet (splitChild c d)) = cellSet c := by
  ext x
  rw [Set.mem_iUnion, mem_cellSet_iff hh]
  have hh3 : 0 ≤ c.halfWidth / 3 := div_nonneg hh (by norm_num)
  constructor
  · rintro ⟨d, hd⟩ i
    rw [mem_cellSet_iff hh3] at hd
    have hi := hd i
    rw [splitChild_center, splitChild_halfWidth] at hi
    match hdi : d i with
    | ⟨0, _⟩ =>
      rw [hdi] at hi
      simp only [Nat.cast_zero] at hi
      rw [abs_sub_le_iff] at hi ⊢
      exact ⟨by linarith, by linarith⟩
    | ⟨1, _⟩ =>
      rw [hdi] at hi
      simp only [Nat.cast_one] at hi
      rw [abs_sub_le_iff] at hi ⊢
      exact ⟨by linarith, by linarith⟩
    | ⟨2, _⟩ =>
      rw [hdi] at hi
      simp only [Nat.cast_ofNat] at hi
      rw [abs_sub_le_iff] at hi ⊢
      exact ⟨by linarith, by linarith⟩
  · intro hx
    choose d hd using fun i : Fin n ↦ show ∃ di : Fin 3,
        |x i - (c.center i + (2 * c.halfWidth / 3) * (((di : ℕ) : ℝ) - 1))| ≤
          c.halfWidth / 3 by
      have hi := hx i
      rw [abs_sub_le_iff] at hi
      by_cases h1 : x i ≤ c.center i - c.halfWidth / 3
      · refine ⟨⟨0, by decide⟩, ?_⟩
        rw [abs_sub_le_iff]
        simp only [Nat.cast_zero]
        exact ⟨by linarith, by linarith⟩
      · by_cases h2 : x i ≤ c.center i + c.halfWidth / 3
        · refine ⟨⟨1, by decide⟩, ?_⟩
          rw [abs_sub_le_iff]
          simp only [Nat.cast_one]
          exact ⟨by linarith, by linarith⟩
        · refine ⟨⟨2, by decide⟩, ?_⟩
          rw [abs_sub_le_iff]
          simp only [Nat.cast_ofNat]
          exact ⟨by linarith, by linarith⟩
    refine ⟨d, (mem_cellSet_iff hh3).mpr fun i ↦ ?_⟩
    rw [splitChild_center, splitChild_halfWidth]
    exact hd i

/-- **Disjoint open interiors (`rem:4`, `main.tex:1200`, `1265`)**: distinct children `d₁ ≠ d₂` of
a cell with `0 < c.halfWidth` have disjoint open $\ell_\infty$-balls. -/
theorem disjoint_ball_splitChild {n : ℕ} {c : HypercubeCell n} (hh : 0 < c.halfWidth)
    {d₁ d₂ : Fin n → Fin 3} (hne : d₁ ≠ d₂) :
    Disjoint (Metric.ball (splitChild c d₁).center (splitChild c d₁).halfWidth)
      (Metric.ball (splitChild c d₂).center (splitChild c d₂).halfWidth) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [Metric.mem_ball, dist_eq_norm, splitChild_halfWidth] at hx₁ hx₂
  have ⟨i, hi⟩ : ∃ i, d₁ i ≠ d₂ i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have hxi₁ := (norm_le_pi_norm (x - (splitChild c d₁).center) i).trans_lt hx₁
  have hxi₂ := (norm_le_pi_norm (x - (splitChild c d₂).center) i).trans_lt hx₂
  simp only [Pi.sub_apply, Real.norm_eq_abs, splitChild_center, abs_sub_lt_iff] at hxi₁ hxi₂
  have hgap : (d₁ i : ℕ) + 1 ≤ (d₂ i : ℕ) ∨ (d₂ i : ℕ) + 1 ≤ (d₁ i : ℕ) := by
    have hval : (d₁ i : ℕ) ≠ (d₂ i : ℕ) := fun heq ↦ hi (Fin.ext heq)
    omega
  rcases hgap with hlt | hgt
  · have hreal : ((d₁ i : ℕ) : ℝ) + 1 ≤ ((d₂ i : ℕ) : ℝ) := by exact_mod_cast hlt
    nlinarith
  · have hreal : ((d₂ i : ℕ) : ℝ) + 1 ≤ ((d₁ i : ℕ) : ℝ) := by exact_mod_cast hgt
    nlinarith

end HypercubeGeometry

section RefinementTree

/-- Refinement tree of hypercube cells generated by Algorithm 2 (`appen:c5`, `alg:verification`). -/
inductive CellTree (n : ℕ) : Type
  | leaf (cell : HypercubeCell n) : CellTree n
  | node (children : (Fin n → Fin 3) → CellTree n) : CellTree n

/-- Union of all leaf hypercubes in a `CellTree`. -/
@[nolint defsWithUnderscore]
def CellTree.leafUnion {n : ℕ} : CellTree n → Set (Fin n → ℝ)
  | .leaf c => cellSet c
  | .node ch => ⋃ d : Fin n → Fin 3, (ch d).leafUnion

/-- Unfolding of `CellTree.leafUnion` on a leaf. -/
@[simp]
theorem CellTree.leafUnion_leaf {n : ℕ} (c : HypercubeCell n) :
    (CellTree.leaf c).leafUnion = cellSet c := by rfl

/-- Unfolding of `CellTree.leafUnion` on an internal node. -/
@[simp]
theorem CellTree.leafUnion_node {n : ℕ} (ch : (Fin n → Fin 3) → CellTree n) :
    (CellTree.node ch).leafUnion = ⋃ d : Fin n → Fin 3, (ch d).leafUnion := by rfl

/-- Universal leaf predicate on a `CellTree`. -/
@[nolint defsWithUnderscore]
def CellTree.AllLeaves {n : ℕ} (P : HypercubeCell n → Prop) : CellTree n → Prop
  | .leaf c => P c
  | .node ch => ∀ d : Fin n → Fin 3, (ch d).AllLeaves P

/-- Unfolding of `CellTree.AllLeaves` on a leaf. -/
@[simp]
theorem CellTree.allLeaves_leaf {n : ℕ} {P : HypercubeCell n → Prop} (c : HypercubeCell n) :
    (CellTree.leaf c).AllLeaves P ↔ P c := by rfl

/-- Unfolding of `CellTree.AllLeaves` on an internal node. -/
@[simp]
theorem CellTree.allLeaves_node {n : ℕ} {P : HypercubeCell n → Prop}
    (ch : (Fin n → Fin 3) → CellTree n) :
    (CellTree.node ch).AllLeaves P ↔ ∀ d : Fin n → Fin 3, (ch d).AllLeaves P := by rfl

/-- Pointwise implication on `CellTree.AllLeaves`. -/
theorem CellTree.AllLeaves.imp {n : ℕ} {P Q : HypercubeCell n → Prop} {t : CellTree n}
    (hPQ : ∀ c, P c → Q c) (ht : t.AllLeaves P) : t.AllLeaves Q := by
  induction t with
  | leaf c => exact hPQ c ht
  | node ch ih => exact fun d ↦ ih d (ht d)

/-- Pointwise conjunction of two `CellTree.AllLeaves` invariants. -/
theorem CellTree.AllLeaves.merge {n : ℕ} {P Q R : HypercubeCell n → Prop} {t : CellTree n}
    (hPQR : ∀ c, P c → Q c → R c) (hP : t.AllLeaves P) (hQ : t.AllLeaves Q) :
    t.AllLeaves R := by
  induction t with
  | leaf c => exact hPQR c hP hQ
  | node ch ih => exact fun d ↦ ih d (hP d) (hQ d)

/-- Number of leaves in a `CellTree`. -/
@[nolint defsWithUnderscore]
def CellTree.leafCount {n : ℕ} : CellTree n → ℕ
  | .leaf _ => 1
  | .node ch => ∑ d : Fin n → Fin 3, (ch d).leafCount

/-- Leaf count of a single leaf. -/
@[simp]
theorem CellTree.leafCount_leaf {n : ℕ} (c : HypercubeCell n) :
    (CellTree.leaf c).leafCount = 1 := by rfl

/-- Leaf count of an internal node. -/
@[simp]
theorem CellTree.leafCount_node {n : ℕ} (ch : (Fin n → Fin 3) → CellTree n) :
    (CellTree.node ch).leafCount = ∑ d : Fin n → Fin 3, (ch d).leafCount := by rfl

/-- Splitting a single cell `c` into its $3^n$ trisection children yields $3^n$ child leaves
(`alg:2`, `main.tex:1154`, `1182`). -/
theorem CellTree.leafCount_splitChild {n : ℕ} (c : HypercubeCell n) :
    (CellTree.node fun d ↦ CellTree.leaf (splitChild c d)).leafCount = 3 ^ n := by
  cases c
  simp

/-- Maximum leaf depth in a `CellTree`. -/
@[nolint defsWithUnderscore]
def CellTree.maxDepth {n : ℕ} : CellTree n → ℕ
  | .leaf _ => 0
  | .node ch => 1 + Finset.univ.sup (fun d : Fin n → Fin 3 ↦ (ch d).maxDepth)

/-- Maximum depth of a single leaf is `0`. -/
@[simp]
theorem CellTree.maxDepth_leaf {n : ℕ} (c : HypercubeCell n) :
    (CellTree.leaf c).maxDepth = 0 := by rfl

/-- Maximum depth of an internal node. -/
@[simp]
theorem CellTree.maxDepth_node {n : ℕ} (ch : (Fin n → Fin 3) → CellTree n) :
    (CellTree.node ch).maxDepth =
      1 + Finset.univ.sup (fun d : Fin n → Fin 3 ↦ (ch d).maxDepth) := by
  rfl

/-- If `x ∈ t.leafUnion` and `t.AllLeaves P`, there is a leaf cell `l` satisfying `P l` and
`x ∈ cellSet l`. -/
theorem CellTree.exists_leaf_of_mem {n : ℕ} {P : HypercubeCell n → Prop} {t : CellTree n}
    (hall : t.AllLeaves P) {x : Fin n → ℝ} (hx : x ∈ t.leafUnion) :
    ∃ l : HypercubeCell n, P l ∧ x ∈ cellSet l := by
  induction t with
  | leaf c => exact ⟨c, hall, hx⟩
  | node ch ih =>
    rw [CellTree.leafUnion_node, Set.mem_iUnion] at hx
    obtain ⟨d, hd⟩ := hx
    exact ih d (hall d) hd

/-- Bounded-depth recursive verification-and-splitting procedure (`alg:verification`, `alg:2`):
tests `accept c`, accepting `c` as a leaf when `accept c` holds or depth `maxD = 0`, and otherwise
splitting into its $3^n$ trisection children. -/
@[nolint defsWithUnderscore]
def CellTree.refine {n : ℕ} (accept : HypercubeCell n → Prop) :
    ℕ → HypercubeCell n → CellTree n
  | 0, c => .leaf c
  | k + 1, c => by
    classical
    exact if accept c then .leaf c else .node fun d ↦ CellTree.refine accept k (splitChild c d)

private lemma CellTree.refine_zero {n : ℕ} (accept : HypercubeCell n → Prop)
    (c : HypercubeCell n) :
    CellTree.refine accept 0 c = .leaf c := by
  rfl

private lemma CellTree.refine_succ {n : ℕ} (accept : HypercubeCell n → Prop) (k : ℕ)
    (c : HypercubeCell n) :
    CellTree.refine accept (k + 1) c =
      @ite _ (accept c) (Classical.propDecidable (accept c)) (.leaf c)
        (.node fun d ↦ CellTree.refine accept k (splitChild c d)) := by
  classical
  rfl

/-- Every leaf generated from `c` with `0 ≤ c.halfWidth` covers the exact same set `cellSet c`. -/
theorem CellTree.leafUnion_refine {n : ℕ} (accept : HypercubeCell n → Prop) (k : ℕ)
    {c : HypercubeCell n} (hh : 0 ≤ c.halfWidth) :
    (CellTree.refine accept k c).leafUnion = cellSet c := by
  induction k generalizing c with
  | zero => rw [CellTree.refine_zero, CellTree.leafUnion_leaf]
  | succ k ih =>
    classical
    rw [CellTree.refine_succ]
    split_ifs
    · rw [CellTree.leafUnion_leaf]
    · rw [CellTree.leafUnion_node]
      have hsub : ∀ d : Fin n → Fin 3,
          (CellTree.refine accept k (splitChild c d)).leafUnion = cellSet (splitChild c d) :=
        fun d ↦ ih (by rw [splitChild_halfWidth]; exact div_nonneg hh (by norm_num))
      simp only [hsub]
      exact iUnion_cellSet_splitChild hh

/-- The refinement depth is bounded by `k`. -/
theorem CellTree.maxDepth_refine_le {n : ℕ} (accept : HypercubeCell n → Prop) (k : ℕ)
    (c : HypercubeCell n) :
    (CellTree.refine accept k c).maxDepth ≤ k := by
  induction k generalizing c with
  | zero => rw [CellTree.refine_zero, CellTree.maxDepth_leaf]
  | succ k ih =>
    classical
    rw [CellTree.refine_succ]
    split_ifs
    · simp
    · rw [CellTree.maxDepth_node]
      have hsup : Finset.univ.sup
          (fun d : Fin n → Fin 3 ↦ (CellTree.refine accept k (splitChild c d)).maxDepth) ≤ k :=
        Finset.sup_le fun d _ ↦ ih (splitChild c d)
      omega

/-- Every leaf generated by `CellTree.refine accept k c` is contained in `cellSet c`. -/
theorem CellTree.allLeaves_refine_subset {n : ℕ} (accept : HypercubeCell n → Prop) (k : ℕ)
    {c : HypercubeCell n} (hh : 0 ≤ c.halfWidth) :
    (CellTree.refine accept k c).AllLeaves (fun l ↦ cellSet l ⊆ cellSet c) := by
  induction k generalizing c with
  | zero =>
    rw [CellTree.refine_zero, CellTree.allLeaves_leaf]
  | succ k ih =>
    classical
    rw [CellTree.refine_succ]
    split_ifs
    · rw [CellTree.allLeaves_leaf]
    · rw [CellTree.allLeaves_node]
      intro d
      have hh_d : 0 ≤ (splitChild c d).halfWidth := by
        rw [splitChild_halfWidth]
        exact div_nonneg hh (by norm_num)
      refine (ih hh_d).imp fun l hl x hx ↦ ?_
      rw [← iUnion_cellSet_splitChild hh]
      exact Set.mem_iUnion.mpr ⟨d, hl hx⟩

/-- Every leaf produced by `CellTree.refine accept k c` has half-width `c.halfWidth / 3 ^ k` or
passed `accept`. -/
theorem CellTree.allLeaves_refine {n : ℕ} (accept : HypercubeCell n → Prop) (k : ℕ)
    (c : HypercubeCell n) :
    (CellTree.refine accept k c).AllLeaves
      (fun l ↦ accept l ∨ l.halfWidth = c.halfWidth / 3 ^ k) := by
  induction k generalizing c with
  | zero =>
    rw [CellTree.refine_zero, CellTree.allLeaves_leaf]
    right
    simp
  | succ k ih =>
    classical
    rw [CellTree.refine_succ]
    split_ifs with hacc
    · rw [CellTree.allLeaves_leaf]
      exact Or.inl hacc
    · rw [CellTree.allLeaves_node]
      intro d
      refine (ih (splitChild c d)).imp fun l hl ↦ ?_
      rcases hl with ha | hw
      · exact Or.inl ha
      · right
        rw [hw, splitChild_halfWidth, div_div, mul_comm 3 (3 ^ k), ← pow_succ]

/-- **Algorithm 2 Stage (a) termination depth (`main.tex:1136`, `1203`)**:
in positive dimension (`[NeZero n]`), for any initial cell `c₀` with `0 < c₀.halfWidth` and
`cellSet c₀ ⊆ X` whose points all have conservative one-step feasible controls `u_opt`, setting
`D = Nat.ceil (Real.log (c₀.halfWidth * L_f / ε) / Real.log 3)` guarantees
`c₀.halfWidth / 3 ^ D ≤ ε / L_f`, so every leaf of `CellTree.refine feasAccept D c₀` passes the
local one-step feasibility test `localFeasibilityRadius` (Proposition 2) without further
splitting. -/
theorem refine_feasibility_terminates {n : ℕ} [NeZero n] {U : Type*} [NormedAddCommGroup U]
    {f : (Fin n → ℝ) → U → (Fin n → ℝ)} {X : Set (Fin n → ℝ)} {U_set : Set U}
    {ε L_f L_u : ℝ} (hX : IsCompact X) (hε : 0 < ε)
    (hlip : IsLipschitzDynamics f X U_set L_f L_u) (hLf : 0 < L_f) (u_opt : (Fin n → ℝ) → U)
    (htraj : ∀ x ∈ X, IsOneStepFeasibleConservative f X U_set ε x (u_opt x))
    {c₀ : HypercubeCell n} (hh₀ : 0 < c₀.halfWidth) (hc₀_sub : cellSet c₀ ⊆ X) :
    let D := Nat.ceil (Real.log (c₀.halfWidth * L_f / ε) / Real.log 3)
    let feasAccept := fun c : HypercubeCell n ↦
      c.center ∈ X ∧ IsOneStepFeasible f X U_set c.center (u_opt c.center) ∧
        c.halfWidth ≤ localFeasibilityRadius f X L_f c.center (u_opt c.center)
    let t := CellTree.refine feasAccept D c₀
    t.maxDepth ≤ D ∧ t.leafUnion = cellSet c₀ ∧
      t.AllLeaves feasAccept ∧
      ∀ x ∈ cellSet c₀, ∃ l : HypercubeCell n, feasAccept l ∧
        x ∈ cellSet l ∧ IsOneStepFeasible f X U_set x (u_opt l.center) := by
  intro D feasAccept t
  have hXne : X ≠ Set.univ := by
    intro huniv
    obtain ⟨M, hM⟩ := hX.isBounded.subset_closedBall (0 : Fin n → ℝ)
    let y : Fin n → ℝ := fun _ ↦ max M 0 + 1
    have hyM : dist y 0 ≤ M := Metric.mem_closedBall.mp (hM (huniv ▸ Set.mem_univ y))
    have hy_norm : max M 0 + 1 ≤ ‖y‖ := by
      have hcomp := norm_le_pi_norm y (0 : Fin n)
      simp only [y, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < max M 0 + 1)] at hcomp
      exact hcomp
    rw [dist_zero_right] at hyM
    linarith [le_max_left M 0]
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hratio_le : c₀.halfWidth / 3 ^ D ≤ ε / L_f := by
    have hD_le : Real.log (c₀.halfWidth * L_f / ε) / Real.log 3 ≤ D := Nat.le_ceil _
    have hlog_le : Real.log (c₀.halfWidth * L_f / ε) ≤ (D : ℝ) * Real.log 3 :=
      (div_le_iff₀ hlog3_pos).mp hD_le
    rw [← Real.log_pow 3 D] at hlog_le
    have h3pow_pos : (0 : ℝ) < 3 ^ D := by positivity
    have harg_pos : 0 < c₀.halfWidth * L_f / ε := by positivity
    have hval_le : c₀.halfWidth * L_f / ε ≤ 3 ^ D :=
      (Real.log_le_log_iff harg_pos h3pow_pos).mp hlog_le
    rw [div_le_iff₀ hε] at hval_le
    rw [div_le_iff₀ h3pow_pos]
    calc
      c₀.halfWidth = (c₀.halfWidth * L_f) / L_f := by field_simp [hLf.ne']
      _ ≤ (3 ^ D * ε) / L_f := div_le_div_of_nonneg_right hval_le hLf.le
      _ = (ε / L_f) * 3 ^ D := by ring
  have hsub_all := CellTree.allLeaves_refine_subset feasAccept D hh₀.le
  have hall_raw := CellTree.allLeaves_refine feasAccept D c₀
  have hall_feas : t.AllLeaves feasAccept := by
    refine hsub_all.merge (fun l hl_sub hl_raw ↦ ?_) hall_raw
    rcases hl_raw with hacc | hw
    · exact hacc
    · have hl_nn : 0 ≤ l.halfWidth := by rw [hw]; positivity
      have hcen_c0 : l.center ∈ cellSet c₀ := hl_sub (Metric.mem_closedBall_self hl_nn)
      have hcen_X : l.center ∈ X := hc₀_sub hcen_c0
      have hcons := htraj l.center hcen_X
      have hcons' := isOneStepFeasibleConservative_iff.mp hcons
      have hfeas : IsOneStepFeasible f X U_set l.center (u_opt l.center) := by
        rw [isOneStepFeasible_iff]
        exact ⟨hcons'.1, hcons'.2.1, erodedSet_subset X hε.le hcons'.2.2⟩
      have hrad : l.halfWidth ≤ localFeasibilityRadius f X L_f l.center (u_opt l.center) := by
        rw [hw]
        exact hratio_le.trans (eps_div_le_localFeasibilityRadius hε.le hLf hXne hcons)
      exact ⟨hcen_X, hfeas, hrad⟩
  refine ⟨CellTree.maxDepth_refine_le feasAccept D c₀,
    CellTree.leafUnion_refine feasAccept D hh₀.le, hall_feas, ?_⟩
  intro x hx
  have hx_union : x ∈ t.leafUnion := by
    rw [CellTree.leafUnion_refine feasAccept D hh₀.le]
    exact hx
  obtain ⟨l, hl_acc, hxl⟩ := CellTree.exists_leaf_of_mem hall_feas hx_union
  refine ⟨l, hl_acc, hxl, ?_⟩
  have hx_ball : x ∈ Metric.closedBall l.center
      (localFeasibilityRadius f X L_f l.center (u_opt l.center)) :=
    Metric.closedBall_subset_closedBall hl_acc.2.2 hxl
  exact oneStepFeasible_of_mem_closedBall_localFeasibilityRadius' hX hlip hLf hl_acc.2.1
    ⟨hx_ball, hc₀_sub hx⟩

/-- **Algorithm 2 Stage (b) termination depth (`main.tex:1173-1192`, `1232`)**:
at depth `D = Nat.ceil (Real.log (c₀.halfWidth * (2 + β) * lam / (β * η)) / Real.log 3)`,
every leaf has radius
`l.halfWidth ≤ (β / ((2 + β) * lam)) * η ≤ (β / ((2 + β) * lam)) * (J_ε l.center + η)`,
and therefore satisfies `relErrorBound (J_ε l.center) lam l.halfWidth η ≤ β`. -/
theorem refine_optimality_terminates {n : ℕ} {J_ε : (Fin n → ℝ) → ℝ} {X : Set (Fin n → ℝ)}
    {lam β η : ℝ} (hlam : 0 < lam) (hβ : 0 < β) (hη : 0 < η) (hJ_nn : ∀ x ∈ X, 0 ≤ J_ε x)
    {c₀ : HypercubeCell n} (hh₀ : 0 < c₀.halfWidth) (hc₀_sub : cellSet c₀ ⊆ X) :
    let D := Nat.ceil (Real.log (c₀.halfWidth * (2 + β) * lam / (β * η)) / Real.log 3)
    let optAccept := fun c : HypercubeCell n ↦
      c.center ∈ X ∧ 0 < J_ε c.center + η - lam * c.halfWidth ∧
        relErrorBound (J_ε c.center) lam c.halfWidth η ≤ β
    let t := CellTree.refine optAccept D c₀
    t.maxDepth ≤ D ∧ t.leafUnion = cellSet c₀ ∧ t.AllLeaves optAccept ∧
      ∀ x ∈ cellSet c₀, ∃ l : HypercubeCell n,
        optAccept l ∧ x ∈ cellSet l ∧
          ‖x - l.center‖ ≤ (β / ((2 + β) * lam)) * (J_ε l.center + η) := by
  intro D optAccept t
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h2β_pos : 0 < (2 + β) * lam := mul_pos (by linarith) hlam
  have hratio_le : c₀.halfWidth / 3 ^ D ≤ (β / ((2 + β) * lam)) * η := by
    have hD_le : Real.log (c₀.halfWidth * (2 + β) * lam / (β * η)) / Real.log 3 ≤ D :=
      Nat.le_ceil _
    have hlog_le : Real.log (c₀.halfWidth * (2 + β) * lam / (β * η)) ≤ (D : ℝ) * Real.log 3 :=
      (div_le_iff₀ hlog3_pos).mp hD_le
    rw [← Real.log_pow 3 D] at hlog_le
    have h3pow_pos : (0 : ℝ) < 3 ^ D := by positivity
    have harg_pos : 0 < c₀.halfWidth * (2 + β) * lam / (β * η) := by positivity
    have hval_le : c₀.halfWidth * (2 + β) * lam / (β * η) ≤ 3 ^ D :=
      (Real.log_le_log_iff harg_pos h3pow_pos).mp hlog_le
    rw [div_le_iff₀ (mul_pos hβ hη)] at hval_le
    rw [div_le_iff₀ h3pow_pos]
    calc
      c₀.halfWidth = (c₀.halfWidth * (2 + β) * lam) / ((2 + β) * lam) := by
        field_simp [h2β_pos.ne']
      _ ≤ (3 ^ D * (β * η)) / ((2 + β) * lam) :=
        div_le_div_of_nonneg_right hval_le h2β_pos.le
      _ = (β / ((2 + β) * lam)) * η * 3 ^ D := by ring
  have hsub_all := CellTree.allLeaves_refine_subset optAccept D hh₀.le
  have hall_raw := CellTree.allLeaves_refine optAccept D c₀
  have hall_opt : t.AllLeaves optAccept := by
    refine hsub_all.merge (fun l hl_sub hl_raw ↦ ?_) hall_raw
    rcases hl_raw with hacc | hw
    · exact hacc
    · have hl_nn : 0 ≤ l.halfWidth := by rw [hw]; positivity
      have hcen_X : l.center ∈ X := hc₀_sub (hl_sub (Metric.mem_closedBall_self hl_nn))
      have hJ_nn_c : 0 ≤ J_ε l.center := hJ_nn l.center hcen_X
      have hrad : l.halfWidth ≤ (β / ((2 + β) * lam)) * (J_ε l.center + η) := by
        have hstep : l.halfWidth ≤ (β / ((2 + β) * lam)) * η := hw ▸ hratio_le
        have hcoeff : 0 ≤ β / ((2 + β) * lam) := by positivity
        exact hstep.trans (mul_le_mul_of_nonneg_left (by linarith) hcoeff)
      have hden : 0 < J_ε l.center + η - lam * l.halfWidth := by
        have h1 : lam * l.halfWidth ≤ (β / (2 + β)) * (J_ε l.center + η) := by
          have hmul := mul_le_mul_of_nonneg_left hrad hlam.le
          have heq : lam * ((β / ((2 + β) * lam)) * (J_ε l.center + η)) =
              (β / (2 + β)) * (J_ε l.center + η) := by
            field_simp [hlam.ne']
          exact hmul.trans_eq heq
        have h2 : (β / (2 + β)) * (J_ε l.center + η) < J_ε l.center + η := by
          have hlt : β / (2 + β) < 1 := by
            rw [div_lt_one (by linarith)]
            linarith
          nlinarith
        linarith
      have herr := (relErrorBound_le_iff hlam hβ hden).mpr hrad
      exact ⟨hcen_X, hden, herr⟩
  have hunion : t.leafUnion = cellSet c₀ := CellTree.leafUnion_refine optAccept D hh₀.le
  refine ⟨CellTree.maxDepth_refine_le optAccept D c₀, hunion, hall_opt, fun x hx ↦ ?_⟩
  obtain ⟨l, hacc, hxl⟩ := CellTree.exists_leaf_of_mem hall_opt (hunion.symm ▸ hx)
  have hrad_l : l.halfWidth ≤ (β / ((2 + β) * lam)) * (J_ε l.center + η) :=
    (relErrorBound_le_iff hlam hβ hacc.2.1).mp hacc.2.2
  have hdist_l : ‖x - l.center‖ ≤ l.halfWidth := by
    rwa [cellSet, Metric.mem_closedBall, dist_eq_norm] at hxl
  exact ⟨l, hacc, hxl, hdist_l.trans hrad_l⟩

end RefinementTree

end Papers.arxiv_2511_13588
