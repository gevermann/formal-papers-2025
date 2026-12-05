module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Woźny, Filip Chudy, "Fast subdivision
   of Bézier curves", arXiv:2509.15691 (v3), https://arxiv.org/abs/2509.15691. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FastFourier.ArithmeticCircuit
public import Papers.arxiv_2509_15691.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Straight-Line Arithmetic Circuits for the de Casteljau Algorithm

Formalization under standard Lean axioms of the explicit real straight-line arithmetic circuits
for the de Casteljau evaluation and subdivision algorithm (Sections 1–2 of
`BC-fast-subdivision-NUMA-rev.tex`, `arXiv:2509.15691v3`), proving exact
evaluation and quadratic `O(d n^2)` gate-count bounds together with concrete planar witnesses:

1. **Input wire environment**:
   `deCasteljauEnv`, `deCasteljauEnv_inl`, `deCasteljauEnv_inr`.
2. **de Casteljau table and evaluation circuits**:
   `deCasteljauTableCircuit`, `deCasteljauTableCircuit_size`, `deCasteljauTableCircuit_size_le`,
   `deCasteljauTableCircuit_eval`, `deCasteljauCircuit`, `deCasteljauCircuit_size`,
   `deCasteljauCircuit_size_le`, `deCasteljauCircuit_isBigO`, `deCasteljauCircuit_eval`.
3. **de Casteljau subdivision circuits**:
   `deCasteljauSubdivisionCircuit`, `deCasteljauSubdivisionCircuit_size_le`,
   `deCasteljauSubdivisionCircuit_isBigO`, `deCasteljauSubdivisionCircuit_eval`,
   `deCasteljauBothSubdivisionCircuit`, `deCasteljauBothSubdivisionCircuit_size`,
   `deCasteljauBothSubdivisionCircuit_size_le`, `deCasteljauBothSubdivisionCircuit_isBigO`,
   `deCasteljauBothSubdivisionCircuit_eval_left`,
   `deCasteljauBothSubdivisionCircuit_eval_right`.
4. **Concrete planar witnesses**:
   `planarCubicSubdivisionWitness` and `planarCubicBothSubdivisionWitness` in
   `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Papers.arxiv_2509_15691.deCasteljauEnv`,
  `Papers.arxiv_2509_15691.deCasteljauEnv_inl`,
  `Papers.arxiv_2509_15691.deCasteljauEnv_inr`
- `Papers.arxiv_2509_15691.deCasteljauTableCircuit`,
  `Papers.arxiv_2509_15691.deCasteljauTableCircuit_size`,
  `Papers.arxiv_2509_15691.deCasteljauTableCircuit_size_le`,
  `Papers.arxiv_2509_15691.deCasteljauTableCircuit_eval`
- `Papers.arxiv_2509_15691.deCasteljauCircuit`,
  `Papers.arxiv_2509_15691.deCasteljauCircuit_size`,
  `Papers.arxiv_2509_15691.deCasteljauCircuit_size_le`,
  `Papers.arxiv_2509_15691.deCasteljauCircuit_isBigO`,
  `Papers.arxiv_2509_15691.deCasteljauCircuit_eval`
- `Papers.arxiv_2509_15691.deCasteljauSubdivisionCircuit`,
  `Papers.arxiv_2509_15691.deCasteljauSubdivisionCircuit_size_le`,
  `Papers.arxiv_2509_15691.deCasteljauSubdivisionCircuit_isBigO`,
  `Papers.arxiv_2509_15691.deCasteljauSubdivisionCircuit_eval`
- `Papers.arxiv_2509_15691.deCasteljauBothSubdivisionCircuit`,
  `Papers.arxiv_2509_15691.deCasteljauBothSubdivisionCircuit_size`,
  `Papers.arxiv_2509_15691.deCasteljauBothSubdivisionCircuit_size_le`,
  `Papers.arxiv_2509_15691.deCasteljauBothSubdivisionCircuit_isBigO`,
  `Papers.arxiv_2509_15691.deCasteljauBothSubdivisionCircuit_eval_left`,
  `Papers.arxiv_2509_15691.deCasteljauBothSubdivisionCircuit_eval_right`
- `Papers.arxiv_2509_15691.planarCubicSubdivisionWitness`,
  `Papers.arxiv_2509_15691.planarCubicBothSubdivisionWitness`

## Source correspondence

From `BC-fast-subdivision-NUMA-rev.tex` (`arXiv:2509.15691v3`):
- Section 1, Eq. (1.3), Table 1.1:
  `deCasteljauEnv`, `deCasteljauTableCircuit`, `deCasteljauCircuit`,
  `deCasteljauCircuit_size_le`, `deCasteljauCircuit_isBigO`, `deCasteljauCircuit_eval`.
- Section 2, Eqs. (2.1)–(2.2), Problem 2.1:
  `deCasteljauSubdivisionCircuit`, `deCasteljauSubdivisionCircuit_size_le`,
  `deCasteljauSubdivisionCircuit_isBigO`, `deCasteljauSubdivisionCircuit_eval`,
  `deCasteljauBothSubdivisionCircuit`, `deCasteljauBothSubdivisionCircuit_size`,
  `deCasteljauBothSubdivisionCircuit_size_le`, `deCasteljauBothSubdivisionCircuit_isBigO`,
  `deCasteljauBothSubdivisionCircuit_eval_left`,
  `deCasteljauBothSubdivisionCircuit_eval_right`.
-/

public section

namespace Papers.arxiv_2509_15691

/-! ### Input Environment and Internal Circuit Gadgets -/

/-- Input wire assignment encoding parameter `c : ℝ` and control points
`W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)` for `deCasteljauCircuit`. -/
@[expose] def deCasteljauEnv {d n : ℕ} (c : ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    Unit ⊕ (Fin (n + 1) × Fin d) → ℝ
  | .inl () => c
  | .inr (i, j) => W i j

/-- Evaluation of `deCasteljauEnv` at `.inl ()` returns `c`. -/
@[simp, grind =]
theorem deCasteljauEnv_inl {d n : ℕ} (c : ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    deCasteljauEnv c W (.inl ()) = c :=
  rfl

/-- Evaluation of `deCasteljauEnv` at `.inr (i, j)` returns coordinate `W i j`. -/
@[simp, grind =]
theorem deCasteljauEnv_inr {d n : ℕ} (c : ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin (n + 1)) (j : Fin d) :
    deCasteljauEnv c W (.inr (i, j)) = W i j :=
  rfl

private def affineBlendGate : NumericalAnalysis.ArithmeticCircuit ℝ (Fin 3) Unit where
  size := 4
  gates k :=
    if h0 : k.val = 0 then ⟨.sub, .const 1, .input 0⟩
    else if h1 : k.val = 1 then ⟨.mul, .gate ⟨0, by omega⟩, .input 1⟩
    else if h2 : k.val = 2 then ⟨.mul, .input 0, .input 2⟩
    else ⟨.add, .gate ⟨1, by omega⟩, .gate ⟨2, by omega⟩⟩
  outputs _ := .gate ⟨3, by decide⟩

private theorem affineBlendGate_size : affineBlendGate.size = 4 := rfl

private theorem affineBlendGate_eval (c a b : ℝ) :
    affineBlendGate.eval ![c, a, b] () = (1 - c) * a + c * b := by
  rw [NumericalAnalysis.ArithmeticCircuit.eval_def]
  change affineBlendGate.wireVal ![c, a, b] le_rfl (.gate ⟨3, by decide⟩) = _
  rw [NumericalAnalysis.ArithmeticCircuit.wireVal_gate]
  have g0 : affineBlendGate.gateVal ![c, a, b] ⟨0, by decide⟩ = 1 - c := by
    rw [NumericalAnalysis.ArithmeticCircuit.gateVal_eq_wireVal]
    rfl
  have g1 : affineBlendGate.gateVal ![c, a, b] ⟨1, by decide⟩ = (1 - c) * a := by
    rw [NumericalAnalysis.ArithmeticCircuit.gateVal_eq_wireVal]
    change affineBlendGate.gateVal ![c, a, b] ⟨0, by decide⟩ * a = _
    rw [g0]
  have g2 : affineBlendGate.gateVal ![c, a, b] ⟨2, by decide⟩ = c * b := by
    rw [NumericalAnalysis.ArithmeticCircuit.gateVal_eq_wireVal]
    rfl
  rw [NumericalAnalysis.ArithmeticCircuit.gateVal_eq_wireVal]
  change affineBlendGate.gateVal ![c, a, b] ⟨1, by decide⟩ +
    affineBlendGate.gateVal ![c, a, b] ⟨2, by decide⟩ = _
  rw [g1, g2]

private def dcStepCore (d m : ℕ) :
    NumericalAnalysis.ArithmeticCircuit ℝ (Unit ⊕ (Fin (m + 1) × Fin d)) (Fin m × Fin d) :=
  (NumericalAnalysis.ArithmeticCircuit.finPi m fun i ↦
    NumericalAnalysis.ArithmeticCircuit.finPi d fun j ↦
      (affineBlendGate.mapInput fun idx : Fin 3 ↦
        match idx with
        | 0 => .inl ()
        | 1 => .inr (i.castSucc, j)
        | 2 => .inr (i.succ, j)).reindexOutput (fun _ : Unit ↦ ())).reindexOutput
    (fun p ↦ (p.1, (p.2, ())))

private theorem dcStepCore_size (d m : ℕ) : (dcStepCore d m).size = m * (d * 4) := by
  rw [dcStepCore, NumericalAnalysis.ArithmeticCircuit.reindexOutput_size,
    NumericalAnalysis.ArithmeticCircuit.finPi_size]
  simp [NumericalAnalysis.ArithmeticCircuit.finPi_size, affineBlendGate_size]

private theorem dcStepCore_eval (d m : ℕ)
    (env : Unit ⊕ (Fin (m + 1) × Fin d) → ℝ) (i : Fin m) (j : Fin d) :
    (dcStepCore d m).eval env (i, j) =
      (1 - env (.inl ())) * env (.inr (i.castSucc, j)) +
        env (.inl ()) * env (.inr (i.succ, j)) := by
  simp only [dcStepCore, NumericalAnalysis.ArithmeticCircuit.eval_reindexOutput,
    NumericalAnalysis.ArithmeticCircuit.eval_finPi,
    NumericalAnalysis.ArithmeticCircuit.eval_mapInput]
  have hvec :
      (fun idx : Fin 3 ↦
        env (match idx with
          | 0 => .inl ()
          | 1 => .inr (i.castSucc, j)
          | 2 => .inr (i.succ, j))) =
        ![env (.inl ()), env (.inr (i.castSucc, j)), env (.inr (i.succ, j))] := by
    ext idx
    fin_cases idx <;> rfl
  rw [hvec, affineBlendGate_eval]

private def dcStepState (d m : ℕ) :
    NumericalAnalysis.ArithmeticCircuit ℝ
      (Unit ⊕ (Fin (m + 1) × Fin d)) (Unit ⊕ (Fin m × Fin d)) :=
  (NumericalAnalysis.ArithmeticCircuit.wireMap ℝ
    (Unit ⊕ (Fin (m + 1) × Fin d)) Unit (fun _ ↦ .inr (.inl ()))).prod
    (dcStepCore d m)

private theorem dcStepState_size (d m : ℕ) : (dcStepState d m).size = m * (d * 4) := by
  simp [dcStepState, dcStepCore_size]

private theorem dcStepState_eval_inl (d m : ℕ)
    (env : Unit ⊕ (Fin (m + 1) × Fin d) → ℝ) :
    (dcStepState d m).eval env (.inl ()) = env (.inl ()) := by
  simp [dcStepState]

private theorem dcStepState_eval_inr (d m : ℕ)
    (env : Unit ⊕ (Fin (m + 1) × Fin d) → ℝ) (i : Fin m) (j : Fin d) :
    (dcStepState d m).eval env (.inr (i, j)) =
      (1 - env (.inl ())) * env (.inr (i.castSucc, j)) +
        env (.inl ()) * env (.inr (i.succ, j)) := by
  simp [dcStepState, dcStepCore_eval]

private def dcTableIter (d m : ℕ) :
    (k : ℕ) →
      NumericalAnalysis.ArithmeticCircuit ℝ
        (Unit ⊕ (Fin (m + k) × Fin d))
        (Fin (k + 1) × Fin (m + k) × Fin d)
  | 0 =>
    NumericalAnalysis.ArithmeticCircuit.wireMap ℝ
      (Unit ⊕ (Fin m × Fin d)) (Fin 1 × Fin m × Fin d)
      (fun p ↦ .inr (.inr (p.2.1, p.2.2)))
  | k + 1 =>
    let row0 : NumericalAnalysis.ArithmeticCircuit ℝ
        (Unit ⊕ (Fin (m + k + 1) × Fin d)) (Fin (m + k + 1) × Fin d) :=
      NumericalAnalysis.ArithmeticCircuit.wireMap ℝ
        (Unit ⊕ (Fin (m + k + 1) × Fin d)) (Fin (m + k + 1) × Fin d)
        (fun p ↦ .inr (.inr p))
    let stepAndRest : NumericalAnalysis.ArithmeticCircuit ℝ
        (Unit ⊕ (Fin (m + k + 1) × Fin d)) (Fin (k + 1) × Fin (m + k) × Fin d) :=
      (dcTableIter d m k).comp (dcStepState d (m + k))
    (row0.prod stepAndRest).reindexOutput fun p ↦
      Fin.cases (.inl (p.2.1, p.2.2))
        (fun r' ↦
          if h : p.2.1.val < m + k then .inr (r', ⟨p.2.1.val, h⟩, p.2.2)
          else .inl (⟨0, Nat.zero_lt_succ _⟩, p.2.2))
        p.1

private theorem dcTableIter_one_size (d k : ℕ) :
    (dcTableIter d 1 k).size = 2 * d * k * (k + 1) := by
  induction k with
  | zero => simp [dcTableIter]
  | succ k ih =>
    change 0 + ((dcStepState d (1 + k)).size + (dcTableIter d 1 k).size) = _
    rw [dcStepState_size, ih]
    ring

private theorem p_succ_eq {d m k : ℕ}
    (P : (r : ℕ) → Fin (m + (k + 1) - r) → Fin d → ℝ)
    (r' : Fin (k + 1)) (i : Fin (m + (k + 1) - r'.succ.val)) (j : Fin d) :
    P (r'.val + 1) ⟨i.val, i.isLt⟩ j = P r'.succ.val i j :=
  rfl

private theorem dcTableIter_eval (d m k : ℕ) (c : ℝ)
    (P : (r : ℕ) → Fin (m + k - r) → Fin d → ℝ)
    (env : Unit ⊕ (Fin (m + k) × Fin d) → ℝ)
    (hc : env (.inl ()) = c)
    (h0 : ∀ (i : Fin (m + k)) (j : Fin d), env (.inr (i, j)) = P 0 ⟨i.val, by omega⟩ j)
    (hstep : ∀ (r : ℕ) (i : Fin (m + k - (r + 1))) (j : Fin d),
      P (r + 1) i j =
        (1 - c) * P r ⟨i.val, by omega⟩ j + c * P r ⟨i.val + 1, by omega⟩ j)
    (r : Fin (k + 1)) (i : Fin (m + k - r.val)) (j : Fin d) :
    (dcTableIter d m k).eval env (r, ⟨i.val, by omega⟩, j) = P r.val i j := by
  induction k with
  | zero =>
    obtain rfl : r = 0 := Fin.ext (Nat.lt_one_iff.mp r.isLt)
    change env (.inr (⟨i.val, by omega⟩, j)) = P 0 i j
    rw [h0 ⟨i.val, by omega⟩ j]
    congr 2
  | succ k ih =>
    induction r using Fin.cases with
    | zero =>
      change (dcTableIter d m (k + 1)).eval env (0, ⟨i.val, by omega⟩, j) = P 0 i j
      simp only [dcTableIter, NumericalAnalysis.ArithmeticCircuit.eval_reindexOutput,
        Fin.cases_zero, NumericalAnalysis.ArithmeticCircuit.eval_prod_inl]
      change env (.inr (⟨i.val, by omega⟩, j)) = P 0 i j
      rw [h0 ⟨i.val, by omega⟩ j]
      congr 2
    | succ r' =>
      have hi_lt : i.val < m + k - r'.val :=
        Nat.succ_sub_succ_eq_sub (m + k) r'.val ▸ i.isLt
      have hi' : i.val < m + k := by omega
      change (dcTableIter d m (k + 1)).eval env (r'.succ, ⟨i.val, by omega⟩, j) =
        P r'.succ.val i j
      simp only [dcTableIter, NumericalAnalysis.ArithmeticCircuit.eval_reindexOutput,
        Fin.cases_succ, dite_eq_left hi', NumericalAnalysis.ArithmeticCircuit.eval_prod_inr,
        NumericalAnalysis.ArithmeticCircuit.eval_comp]
      let P' : (s : ℕ) → Fin (m + k - s) → Fin d → ℝ := fun s i'' j'' ↦
        P (s + 1) ⟨i''.val, by have := i''.isLt; omega⟩ j''
      have hih := ih P' ((dcStepState d (m + k)).eval env)
        (by rw [dcStepState_eval_inl, hc])
        (fun i'' j'' ↦ by
          rw [dcStepState_eval_inr, hc, h0, h0]
          dsimp only [P']
          rw [hstep 0 ⟨i''.val, by have := i''.isLt; omega⟩ j'']
          rfl)
        (fun s i'' j'' ↦ by
          dsimp only [P']
          exact hstep (s + 1) ⟨i''.val, by have := i''.isLt; omega⟩ j'')
        r' ⟨i.val, hi_lt⟩
      exact hih.trans (p_succ_eq P r' i j)

/-! ### de Casteljau Table, Evaluation, and Subdivision Circuits -/

/-- Real straight-line arithmetic circuit computing all entries `deCasteljauPoint W c k i j` of
the degree-`n` de Casteljau table in `ℝ^d` using `2 * d * n * (n + 1)` gates. -/
def deCasteljauTableCircuit (d n : ℕ) :
    NumericalAnalysis.ArithmeticCircuit ℝ
      (Unit ⊕ (Fin (n + 1) × Fin d))
      ((k : Fin (n + 1)) × Fin (n + 1 - k.val) × Fin d) :=
  ((dcTableIter d 1 n).mapInput
    (Sum.map (fun x ↦ x) (fun p ↦ (⟨p.1.val, by omega⟩, p.2)))).reindexOutput
    (fun ⟨k, i, j⟩ ↦ (k, ⟨i.val, by omega⟩, j))

/-- Exact gate count of `deCasteljauTableCircuit d n`. -/
theorem deCasteljauTableCircuit_size (d n : ℕ) :
    (deCasteljauTableCircuit d n).size = 2 * d * n * (n + 1) := by
  simp [deCasteljauTableCircuit, dcTableIter_one_size]

/-- Quadratic `O(d n^2)` gate-count bound for `deCasteljauTableCircuit d n`. -/
theorem deCasteljauTableCircuit_size_le (d n : ℕ) :
    (deCasteljauTableCircuit d n).size ≤ 4 * d * n ^ 2 := by
  rw [deCasteljauTableCircuit_size]
  rcases n with _ | m
  · simp
  · calc
      2 * d * (m + 1) * (m + 1 + 1) ≤ 2 * d * (m + 1) * (2 * (m + 1)) := by
        gcongr
        omega
      _ = 4 * d * (m + 1) ^ 2 := by ring

/-- Exact evaluation of `deCasteljauTableCircuit d n` on `deCasteljauEnv c W` at every table
entry `⟨k, i, j⟩`. -/
theorem deCasteljauTableCircuit_eval {d n : ℕ} (c : ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d))
    (k : Fin (n + 1)) (i : Fin (n + 1 - k.val)) (j : Fin d) :
    (deCasteljauTableCircuit d n).eval (deCasteljauEnv c W) ⟨k, i, j⟩ =
      (deCasteljauPoint W c k.val i) j := by
  rw [deCasteljauTableCircuit, NumericalAnalysis.ArithmeticCircuit.eval_reindexOutput,
    NumericalAnalysis.ArithmeticCircuit.eval_mapInput]
  let P : (r : ℕ) → Fin (1 + n - r) → Fin d → ℝ := fun r i' j' ↦
    (deCasteljauPoint W c r ⟨i'.val, by have := i'.isLt; omega⟩) j'
  have hev := dcTableIter_eval d 1 n c P
    (fun a ↦ deCasteljauEnv c W (Sum.map (fun x ↦ x) (fun p ↦ (⟨p.1.val, by omega⟩, p.2)) a))
    rfl
    (fun i' j' ↦ by
      simp only [Sum.map_inr, deCasteljauEnv_inr, P, deCasteljauPoint_zero])
    (fun r' i' j' ↦ by
      dsimp only [P]
      rw [deCasteljauPoint_succ]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul])
    k ⟨i.val, by have := i.isLt; omega⟩ j
  exact hev

/-- Real straight-line arithmetic circuit evaluating a degree-`n` Bézier curve in `ℝ^d` at
parameter `c` via the de Casteljau algorithm. -/
def deCasteljauCircuit (d n : ℕ) :
    NumericalAnalysis.ArithmeticCircuit ℝ (Unit ⊕ (Fin (n + 1) × Fin d)) (Fin d) :=
  (deCasteljauTableCircuit d n).reindexOutput
    (fun j ↦ ⟨Fin.last n, ⟨0, by omega⟩, j⟩)

/-- Exact gate count of `deCasteljauCircuit d n`. -/
theorem deCasteljauCircuit_size (d n : ℕ) :
    (deCasteljauCircuit d n).size = 2 * d * n * (n + 1) :=
  deCasteljauTableCircuit_size d n

/-- Quadratic `O(d n^2)` gate-count bound for `deCasteljauCircuit d n`. -/
theorem deCasteljauCircuit_size_le (d n : ℕ) :
    (deCasteljauCircuit d n).size ≤ 4 * d * n ^ 2 :=
  deCasteljauTableCircuit_size_le d n

/-- Asymptotic `O(d n^2)` gate complexity of `deCasteljauCircuit d n` for every dimension `d : ℕ`.
-/
theorem deCasteljauCircuit_isBigO (d : ℕ) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ ((deCasteljauCircuit d n).size : ℝ))
      (fun n : ℕ ↦ (d : ℝ) * (n : ℝ) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 4 (Filter.Eventually.of_forall fun n ↦ ?_)
  have hle : ((deCasteljauCircuit d n).size : ℝ) ≤ 4 * ((d : ℝ) * (n : ℝ) ^ 2) := by
    exact_mod_cast (by simpa [mul_assoc] using deCasteljauCircuit_size_le d n)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hle

/-- Exact evaluation of `deCasteljauCircuit d n` on `deCasteljauEnv c W` equals `bezierCurve n W c`.
-/
theorem deCasteljauCircuit_eval {d n : ℕ} (c : ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (deCasteljauCircuit d n).eval (deCasteljauEnv c W) j = (bezierCurve n W c) j := by
  rw [deCasteljauCircuit, NumericalAnalysis.ArithmeticCircuit.eval_reindexOutput,
    deCasteljauTableCircuit_eval, ← deCasteljauPoint_top_eq_bezierCurve]
  rfl

/-- Real straight-line arithmetic circuit computing all left subdivision control points
`leftSubdivisionControlPoints n c W k` in `O(d n^2)` gates. -/
def deCasteljauSubdivisionCircuit (d n : ℕ) :
    NumericalAnalysis.ArithmeticCircuit ℝ
      (Unit ⊕ (Fin (n + 1) × Fin d)) (Fin (n + 1) × Fin d) :=
  (deCasteljauTableCircuit d n).reindexOutput (fun (k, j) ↦ ⟨k, ⟨0, by omega⟩, j⟩)

/-- Quadratic `O(d n^2)` gate-count bound for `deCasteljauSubdivisionCircuit d n`. -/
theorem deCasteljauSubdivisionCircuit_size_le (d n : ℕ) :
    (deCasteljauSubdivisionCircuit d n).size ≤ 4 * d * n ^ 2 :=
  deCasteljauTableCircuit_size_le d n

/-- Asymptotic `O(d n^2)` gate complexity of `deCasteljauSubdivisionCircuit d n` for every
dimension `d : ℕ`. -/
theorem deCasteljauSubdivisionCircuit_isBigO (d : ℕ) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ ((deCasteljauSubdivisionCircuit d n).size : ℝ))
      (fun n : ℕ ↦ (d : ℝ) * (n : ℝ) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 4 (Filter.Eventually.of_forall fun n ↦ ?_)
  have hle : ((deCasteljauSubdivisionCircuit d n).size : ℝ) ≤
      4 * ((d : ℝ) * (n : ℝ) ^ 2) := by
    exact_mod_cast (by simpa [mul_assoc] using deCasteljauSubdivisionCircuit_size_le d n)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hle

/-- Exact evaluation of `deCasteljauSubdivisionCircuit d n` on `deCasteljauEnv c W` equals the
coordinates of `leftSubdivisionControlPoints n c W`. -/
theorem deCasteljauSubdivisionCircuit_eval {d n : ℕ} (c : ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (k : Fin (n + 1)) (j : Fin d) :
    (deCasteljauSubdivisionCircuit d n).eval (deCasteljauEnv c W) (k, j) =
      (leftSubdivisionControlPoints n c W k) j := by
  simp only [deCasteljauSubdivisionCircuit,
    NumericalAnalysis.ArithmeticCircuit.eval_reindexOutput, deCasteljauTableCircuit_eval]
  rw [leftSubdivisionControlPoints_eq_deCasteljau]

/-- Real straight-line arithmetic circuit computing both left and right subdivision control
points `leftSubdivisionControlPoints n c W k` and `rightSubdivisionControlPoints n c W k` from a
single de Casteljau table evaluation in `O(d n^2)` gates. -/
def deCasteljauBothSubdivisionCircuit (d n : ℕ) :
    NumericalAnalysis.ArithmeticCircuit ℝ
      (Unit ⊕ (Fin (n + 1) × Fin d))
      ((Fin (n + 1) × Fin d) ⊕ (Fin (n + 1) × Fin d)) :=
  (deCasteljauTableCircuit d n).reindexOutput
    (Sum.elim (fun (k, j) ↦ ⟨k, ⟨0, by omega⟩, j⟩)
      (fun (k, j) ↦ ⟨⟨n - k.val, by omega⟩, ⟨k.val, by dsimp only; omega⟩, j⟩))

/-- Exact gate count of `deCasteljauBothSubdivisionCircuit d n`. -/
theorem deCasteljauBothSubdivisionCircuit_size (d n : ℕ) :
    (deCasteljauBothSubdivisionCircuit d n).size = 2 * d * n * (n + 1) :=
  deCasteljauTableCircuit_size d n

/-- Quadratic `O(d n^2)` gate-count bound for `deCasteljauBothSubdivisionCircuit d n`. -/
theorem deCasteljauBothSubdivisionCircuit_size_le (d n : ℕ) :
    (deCasteljauBothSubdivisionCircuit d n).size ≤ 4 * d * n ^ 2 :=
  deCasteljauTableCircuit_size_le d n

/-- Asymptotic `O(d n^2)` gate complexity of `deCasteljauBothSubdivisionCircuit d n` for every
dimension `d : ℕ`. -/
theorem deCasteljauBothSubdivisionCircuit_isBigO (d : ℕ) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ ((deCasteljauBothSubdivisionCircuit d n).size : ℝ))
      (fun n : ℕ ↦ (d : ℝ) * (n : ℝ) ^ 2) :=
  deCasteljauSubdivisionCircuit_isBigO d

/-- Exact left-segment evaluation of `deCasteljauBothSubdivisionCircuit d n` on
`deCasteljauEnv c W` equals the coordinates of `leftSubdivisionControlPoints n c W`. -/
theorem deCasteljauBothSubdivisionCircuit_eval_left {d n : ℕ} (c : ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (k : Fin (n + 1)) (j : Fin d) :
    (deCasteljauBothSubdivisionCircuit d n).eval (deCasteljauEnv c W) (.inl (k, j)) =
      (leftSubdivisionControlPoints n c W k) j := by
  simp only [deCasteljauBothSubdivisionCircuit,
    NumericalAnalysis.ArithmeticCircuit.eval_reindexOutput, Sum.elim_inl,
    deCasteljauTableCircuit_eval]
  rw [leftSubdivisionControlPoints_eq_deCasteljau]

/-- Exact right-segment evaluation of `deCasteljauBothSubdivisionCircuit d n` on
`deCasteljauEnv c W` equals the coordinates of `rightSubdivisionControlPoints n c W`. -/
theorem deCasteljauBothSubdivisionCircuit_eval_right {d n : ℕ} (c : ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (k : Fin (n + 1)) (j : Fin d) :
    (deCasteljauBothSubdivisionCircuit d n).eval (deCasteljauEnv c W) (.inr (k, j)) =
      (rightSubdivisionControlPoints n c W k) j := by
  rw [rightSubdivisionControlPoints_eq_deCasteljau, deCasteljauBothSubdivisionCircuit,
    NumericalAnalysis.ArithmeticCircuit.eval_reindexOutput, Sum.elim_inr,
    deCasteljauTableCircuit_eval]

/-! ### Concrete Planar Witnesses -/

/-- Non-vacuity witness on a planar cubic Bézier arch in `EuclideanSpace ℝ (Fin 2)` subdivided at
`c = 1 / 2`, verifying exact values of `bezierCurve`, `deCasteljauPoint`,
`leftSubdivisionControlPoints`, `leftSubdivisionCurve`, `rightSubdivisionControlPoints`,
`rightSubdivisionCurve`, and `deCasteljauCircuit`. -/
theorem planarCubicSubdivisionWitness :
    ∃ (W : Fin 4 → EuclideanSpace ℝ (Fin 2)),
      W = ![!₂[0, 0], !₂[0, 4], !₂[4, 4], !₂[4, 0]] ∧
      bezierCurve 3 W 0 = !₂[0, 0] ∧
      bezierCurve 3 W (1 / 2) = !₂[2, 3] ∧
      bezierCurve 3 W 1 = !₂[4, 0] ∧
      deCasteljauPoint W (1 / 2) 1 ⟨0, by decide⟩ = !₂[0, 2] ∧
      deCasteljauPoint W (1 / 2) 2 ⟨0, by decide⟩ = !₂[1, 3] ∧
      deCasteljauPoint W (1 / 2) 3 ⟨0, by decide⟩ = !₂[2, 3] ∧
      leftSubdivisionControlPoints 3 (1 / 2) W 0 = !₂[0, 0] ∧
      leftSubdivisionControlPoints 3 (1 / 2) W 1 = !₂[0, 2] ∧
      leftSubdivisionControlPoints 3 (1 / 2) W 2 = !₂[1, 3] ∧
      leftSubdivisionControlPoints 3 (1 / 2) W 3 = !₂[2, 3] ∧
      leftSubdivisionCurve 3 (1 / 2) W 1 = !₂[2, 3] ∧
      leftSubdivisionCurve 3 (1 / 2) W (1 / 2) = !₂[5 / 8, 9 / 4] ∧
      rightSubdivisionControlPoints 3 (1 / 2) W 0 = !₂[2, 3] ∧
      rightSubdivisionControlPoints 3 (1 / 2) W 1 = !₂[3, 3] ∧
      rightSubdivisionControlPoints 3 (1 / 2) W 2 = !₂[4, 2] ∧
      rightSubdivisionControlPoints 3 (1 / 2) W 3 = !₂[4, 0] ∧
      rightSubdivisionCurve 3 (1 / 2) W 0 = !₂[2, 3] ∧
      (deCasteljauCircuit 2 3).eval (deCasteljauEnv (1 / 2) W) 0 = 2 ∧
      (deCasteljauCircuit 2 3).eval (deCasteljauEnv (1 / 2) W) 1 = 3 := by
  let W : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[0, 4], !₂[4, 4], !₂[4, 0]]
  refine ⟨W, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [W]
  · ext j
    rw [bezierCurve_coord]
    fin_cases j <;> simp [W, Fin.sum_univ_four, Nat.choose]
    all_goals norm_num
  · simp [W]
  · ext j
    rw [deCasteljauPoint_succ]
    fin_cases j <;> simp [W]
    norm_num
  · ext j
    rw [deCasteljauPoint_succ, deCasteljauPoint_succ, deCasteljauPoint_succ]
    fin_cases j <;> simp [W]
    all_goals norm_num
  · ext j
    rw [deCasteljauPoint_top_eq_bezierCurve, bezierCurve_coord]
    fin_cases j <;> simp [W, Fin.sum_univ_four, Nat.choose]
    all_goals norm_num
  · ext j
    rw [leftSubdivisionControlPoints_apply]
    fin_cases j <;> simp [W]
  · ext j
    rw [leftSubdivisionControlPoints_apply]
    fin_cases j <;> simp [W, Fin.sum_univ_two]
    norm_num
  · ext j
    rw [leftSubdivisionControlPoints_apply]
    fin_cases j <;> simp [W, Fin.sum_univ_three]
    all_goals norm_num
  · ext j
    rw [leftSubdivisionControlPoints_apply]
    fin_cases j <;> simp [W, Fin.sum_univ_four, Nat.choose]
    all_goals norm_num
  · rw [leftSubdivisionCurve_eq, mul_one]
    ext j
    rw [bezierCurve_coord]
    fin_cases j <;> simp [W, Fin.sum_univ_four, Nat.choose]
    all_goals norm_num
  · rw [leftSubdivisionCurve_eq]
    ext j
    rw [bezierCurve_coord]
    fin_cases j <;> simp [W, Fin.sum_univ_four, Nat.choose]
    all_goals norm_num
  · ext j
    rw [rightSubdivisionControlPoints_apply]
    fin_cases j <;> simp [W, Fin.sum_univ_four, Nat.choose]
    all_goals norm_num
  · ext j
    rw [rightSubdivisionControlPoints_apply]
    fin_cases j <;> simp [W, Fin.sum_univ_three]
    all_goals norm_num
  · ext j
    rw [rightSubdivisionControlPoints_apply]
    fin_cases j <;> simp [W, Fin.sum_univ_two]
    all_goals norm_num
  · ext j
    rw [rightSubdivisionControlPoints_apply]
    fin_cases j <;> simp [W]
  · rw [rightSubdivisionCurve_eq, mul_zero, add_zero]
    ext j
    rw [bezierCurve_coord]
    fin_cases j <;> simp [W, Fin.sum_univ_four, Nat.choose]
    all_goals norm_num
  · rw [deCasteljauCircuit_eval, bezierCurve_coord]
    simp [W, Fin.sum_univ_four, Nat.choose]
    norm_num
  · rw [deCasteljauCircuit_eval, bezierCurve_coord]
    simp [W, Fin.sum_univ_four, Nat.choose]
    norm_num

/-- Non-vacuity witness for `deCasteljauBothSubdivisionCircuit 2 3` on the planar cubic Bézier
arch `![!₂[0, 0], !₂[0, 4], !₂[4, 4], !₂[4, 0]]` subdivided at `c = 1 / 2`, verifying all eight
left-segment and all eight right-segment output coordinates from a single circuit evaluation. -/
theorem planarCubicBothSubdivisionWitness :
    ∃ (W : Fin 4 → EuclideanSpace ℝ (Fin 2)),
      W = ![!₂[0, 0], !₂[0, 4], !₂[4, 4], !₂[4, 0]] ∧
      (deCasteljauBothSubdivisionCircuit 2 3).eval (deCasteljauEnv (1 / 2) W) (.inl (0, 0)) = 0 ∧
      (deCasteljauBothSubdivisionCircuit 2 3).eval (deCasteljauEnv (1 / 2) W) (.inl (0, 1)) = 0 ∧
      (deCasteljauBothSubdivisionCircuit 2 3).eval (deCasteljauEnv (1 / 2) W) (.inl (1, 0)) = 0 ∧
      (deCasteljauBothSubdivisionCircuit 2 3).eval (deCasteljauEnv (1 / 2) W) (.inl (1, 1)) = 2 ∧
      (deCasteljauBothSubdivisionCircuit 2 3).eval (deCasteljauEnv (1 / 2) W) (.inl (2, 0)) = 1 ∧
      (deCasteljauBothSubdivisionCircuit 2 3).eval (deCasteljauEnv (1 / 2) W) (.inl (2, 1)) = 3 ∧
      (deCasteljauBothSubdivisionCircuit 2 3).eval (deCasteljauEnv (1 / 2) W) (.inl (3, 0)) = 2 ∧
      (deCasteljauBothSubdivisionCircuit 2 3).eval (deCasteljauEnv (1 / 2) W) (.inl (3, 1)) = 3 ∧
      (deCasteljauBothSubdivisionCircuit 2 3).eval (deCasteljauEnv (1 / 2) W) (.inr (0, 0)) = 2 ∧
      (deCasteljauBothSubdivisionCircuit 2 3).eval (deCasteljauEnv (1 / 2) W) (.inr (0, 1)) = 3 ∧
      (deCasteljauBothSubdivisionCircuit 2 3).eval (deCasteljauEnv (1 / 2) W) (.inr (1, 0)) = 3 ∧
      (deCasteljauBothSubdivisionCircuit 2 3).eval (deCasteljauEnv (1 / 2) W) (.inr (1, 1)) = 3 ∧
      (deCasteljauBothSubdivisionCircuit 2 3).eval (deCasteljauEnv (1 / 2) W) (.inr (2, 0)) = 4 ∧
      (deCasteljauBothSubdivisionCircuit 2 3).eval (deCasteljauEnv (1 / 2) W) (.inr (2, 1)) = 2 ∧
      (deCasteljauBothSubdivisionCircuit 2 3).eval (deCasteljauEnv (1 / 2) W) (.inr (3, 0)) = 4 ∧
      (deCasteljauBothSubdivisionCircuit 2 3).eval (deCasteljauEnv (1 / 2) W) (.inr (3, 1)) =
        0 := by
  obtain ⟨W, hW, _, _, _, _, _, _, hL0, hL1, hL2, hL3, _, _, hR0, hR1, hR2, hR3, _, _, _⟩ :=
    planarCubicSubdivisionWitness
  refine ⟨W, hW, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [deCasteljauBothSubdivisionCircuit_eval_left, hL0]; simp
  · rw [deCasteljauBothSubdivisionCircuit_eval_left, hL0]; simp
  · rw [deCasteljauBothSubdivisionCircuit_eval_left, hL1]; simp
  · rw [deCasteljauBothSubdivisionCircuit_eval_left, hL1]; simp
  · rw [deCasteljauBothSubdivisionCircuit_eval_left, hL2]; simp
  · rw [deCasteljauBothSubdivisionCircuit_eval_left, hL2]; simp
  · rw [deCasteljauBothSubdivisionCircuit_eval_left, hL3]; simp
  · rw [deCasteljauBothSubdivisionCircuit_eval_left, hL3]; simp
  · rw [deCasteljauBothSubdivisionCircuit_eval_right, hR0]; simp
  · rw [deCasteljauBothSubdivisionCircuit_eval_right, hR0]; simp
  · rw [deCasteljauBothSubdivisionCircuit_eval_right, hR1]; simp
  · rw [deCasteljauBothSubdivisionCircuit_eval_right, hR1]; simp
  · rw [deCasteljauBothSubdivisionCircuit_eval_right, hR2]; simp
  · rw [deCasteljauBothSubdivisionCircuit_eval_right, hR2]; simp
  · rw [deCasteljauBothSubdivisionCircuit_eval_right, hR3]; simp
  · rw [deCasteljauBothSubdivisionCircuit_eval_right, hR3]; simp

end Papers.arxiv_2509_15691
