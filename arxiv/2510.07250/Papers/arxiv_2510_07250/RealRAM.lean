module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengqi Lou, Guy Bresler, Ashwin Pananjady,
   "Efficient reductions from a Gaussian source with applications to statistical-computational
   tradeoffs", arXiv:2510.07250, https://arxiv.org/abs/2510.07250. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HermiteBounds
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2510_07250.Defs
public import Papers.arxiv_2510_07250.FaaDiBruno
public import Papers.arxiv_2510_07250.LocationBounds
public import Papers.arxiv_2510_07250.NonlinearProposal
public import Papers.arxiv_2510_07250.TensorSymm

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Real-RAM Randomized Circuit Model and Reduction Builders (`arXiv:2510.07250`)

Concrete real-RAM straight-line arithmetic/comparison circuit model (`RealOp`, `RealCircuit`)
supporting unit-interval uniform draws, standard normal draws, and Haar orthogonal matrix draws
(`HaarTape`), together with constructive Markov-kernel interpretations (`RealCircuit.toKernel`,
`RealCircuit.toScalarKernel`), sequential composition (`RealCircuit.comp`), parallel execution
(`parallelFamilyCircuit`), rejection sampling (`rejCircuit`), piecewise truncation
(`absLePiecewiseCircuit`), and the Section 3.1 BB20 symmetrization-and-Haar-rotation circuit
(`tensorBB20JointCircuit`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal Matrix NNReal Nat Topology

namespace Papers.arxiv_2510_07250

/-! ### Elementary operations and straight-line tape semantics -/

/-- Primitive real-RAM arithmetic, elementary-function, and comparison-branching gate. -/
inductive RealOp : Type
  | const (c : ℝ)
  | add (i j : ℕ)
  | sub (i j : ℕ)
  | mul (i j : ℕ)
  | div (i j : ℕ)
  | neg (i : ℕ)
  | exp (i : ℕ)
  | log (i : ℕ)
  | sqrt (i : ℕ)
  | sin (i : ℕ)
  | cos (i : ℕ)
  | abs (i : ℕ)
  | selectLe (a b t e : ℕ)
  deriving DecidableEq

/-- Evaluate one `RealOp` gate against a wire valuation `w : ℕ → ℝ`. -/
@[expose]
def RealOp.eval (w : ℕ → ℝ) : RealOp → ℝ
  | .const c => c
  | .add i j => w i + w j
  | .sub i j => w i - w j
  | .mul i j => w i * w j
  | .div i j => w i / w j
  | .neg i => -(w i)
  | .exp i => Real.exp (w i)
  | .log i => Real.log (w i)
  | .sqrt i => Real.sqrt (w i)
  | .sin i => Real.sin (w i)
  | .cos i => Real.cos (w i)
  | .abs i => |w i|
  | .selectLe a b t e => if w a ≤ w b then w t else w e

@[simp] theorem RealOp.eval_const (w : ℕ → ℝ) (c : ℝ) : (RealOp.const c).eval w = c := rfl
@[simp] theorem RealOp.eval_add (w : ℕ → ℝ) (i j : ℕ) : (RealOp.add i j).eval w = w i + w j := rfl
@[simp] theorem RealOp.eval_sub (w : ℕ → ℝ) (i j : ℕ) : (RealOp.sub i j).eval w = w i - w j := rfl
@[simp] theorem RealOp.eval_mul (w : ℕ → ℝ) (i j : ℕ) : (RealOp.mul i j).eval w = w i * w j := rfl
@[simp] theorem RealOp.eval_div (w : ℕ → ℝ) (i j : ℕ) : (RealOp.div i j).eval w = w i / w j := rfl
@[simp] theorem RealOp.eval_neg (w : ℕ → ℝ) (i : ℕ) : (RealOp.neg i).eval w = -(w i) := rfl
@[simp] theorem RealOp.eval_exp (w : ℕ → ℝ) (i : ℕ) : (RealOp.exp i).eval w = Real.exp (w i) := rfl
@[simp] theorem RealOp.eval_log (w : ℕ → ℝ) (i : ℕ) : (RealOp.log i).eval w = Real.log (w i) := rfl
@[simp] theorem RealOp.eval_sqrt (w : ℕ → ℝ) (i : ℕ) :
    (RealOp.sqrt i).eval w = Real.sqrt (w i) := rfl
@[simp] theorem RealOp.eval_sin (w : ℕ → ℝ) (i : ℕ) : (RealOp.sin i).eval w = Real.sin (w i) := rfl
@[simp] theorem RealOp.eval_cos (w : ℕ → ℝ) (i : ℕ) : (RealOp.cos i).eval w = Real.cos (w i) := rfl
@[simp] theorem RealOp.eval_abs (w : ℕ → ℝ) (i : ℕ) : (RealOp.abs i).eval w = |w i| := rfl
@[simp] theorem RealOp.eval_selectLe (w : ℕ → ℝ) (a b t e : ℕ) :
    (RealOp.selectLe a b t e).eval w = if w a ≤ w b then w t else w e := rfl

/-- Remap all wire indices of a `RealOp` gate along `ρ : ℕ → ℕ`. -/
@[expose]
def RealOp.remap (ρ : ℕ → ℕ) : RealOp → RealOp
  | .const c => .const c
  | .add i j => .add (ρ i) (ρ j)
  | .sub i j => .sub (ρ i) (ρ j)
  | .mul i j => .mul (ρ i) (ρ j)
  | .div i j => .div (ρ i) (ρ j)
  | .neg i => .neg (ρ i)
  | .exp i => .exp (ρ i)
  | .log i => .log (ρ i)
  | .sqrt i => .sqrt (ρ i)
  | .sin i => .sin (ρ i)
  | .cos i => .cos (ρ i)
  | .abs i => .abs (ρ i)
  | .selectLe a b t e => .selectLe (ρ a) (ρ b) (ρ t) (ρ e)

theorem RealOp.eval_remap {W w : ℕ → ℝ} {ρ : ℕ → ℕ} (hW : ∀ a : ℕ, W (ρ a) = w a)
    (op : RealOp) : (op.remap ρ).eval W = op.eval w := by
  cases op <;> simp [RealOp.remap, RealOp.eval, hW]

/-- Sequential tape execution of `ops` starting at wire index `off`. -/
@[expose]
def runOps (off : ℕ) (w : ℕ → ℝ) : List RealOp → ℕ → ℝ
  | [], m => w m
  | op :: rest, m => runOps (off + 1) (fun k ↦ if k = off then op.eval w else w k) rest m

@[simp] theorem runOps_nil (off : ℕ) (w : ℕ → ℝ) : runOps off w [] = w := rfl

@[simp] theorem runOps_cons (off : ℕ) (w : ℕ → ℝ) (op : RealOp) (rest : List RealOp) :
    runOps off w (op :: rest) =
      runOps (off + 1) (fun k ↦ if k = off then op.eval w else w k) rest := rfl

theorem runOps_lt : ∀ {off : ℕ} {w : ℕ → ℝ} {ops : List RealOp} {j : ℕ},
    j < off → runOps off w ops j = w j
  | _, _, [], _, _ => rfl
  | off, w, op :: rest, j, hj => by
    rw [runOps_cons, runOps_lt (Nat.lt_succ_of_lt hj), ite_eq_right hj.ne]

theorem runOps_append : ∀ (off : ℕ) (w : ℕ → ℝ) (ops₁ ops₂ : List RealOp),
    runOps off w (ops₁ ++ ops₂) = runOps (off + ops₁.length) (runOps off w ops₁) ops₂
  | off, w, [], ops₂ => by simp
  | off, w, op :: rest, ops₂ => by
    simp only [List.cons_append, List.length_cons, runOps_cons,
      show off + (rest.length + 1) = (off + 1) + rest.length by omega]
    exact runOps_append (off + 1) _ rest ops₂

private lemma measurable_realOp_eval {α : Type*} [MeasurableSpace α] {w : α → ℕ → ℝ}
    (hw : ∀ i : ℕ, Measurable fun x : α ↦ w x i) (op : RealOp) :
    Measurable fun x : α ↦ op.eval (w x) := by
  cases op with
  | const c => exact measurable_const
  | add i j => exact (hw i).add (hw j)
  | sub i j => exact (hw i).sub (hw j)
  | mul i j => exact (hw i).mul (hw j)
  | div i j => exact (hw i).div (hw j)
  | neg i => exact (hw i).neg
  | exp i => exact Real.continuous_exp.measurable.comp (hw i)
  | log i => exact Real.measurable_log.comp (hw i)
  | sqrt i => exact Real.continuous_sqrt.measurable.comp (hw i)
  | sin i => exact Real.continuous_sin.measurable.comp (hw i)
  | cos i => exact Real.continuous_cos.measurable.comp (hw i)
  | abs i => exact continuous_abs.measurable.comp (hw i)
  | selectLe a b t e => exact Measurable.ite (measurableSet_le (hw a) (hw b)) (hw t) (hw e)

theorem measurable_runOps {α : Type*} [MeasurableSpace α] :
    ∀ (off : ℕ) (ops : List RealOp) {w : α → ℕ → ℝ},
      (∀ i : ℕ, Measurable fun x : α ↦ w x i) →
      ∀ j : ℕ, Measurable fun x : α ↦ runOps off (w x) ops j
  | _, [], _, hw, j => hw j
  | off, op :: rest, w, hw, j => by
    refine measurable_runOps (off + 1) rest (fun k ↦ ?_) j
    by_cases hk : k = off
    · simp only [hk, ↓reduceIte]; exact measurable_realOp_eval hw op
    · simp only [hk, ↓reduceIte]; exact hw k

theorem runOps_map_remap :
    ∀ {ops : List RealOp} {off₁ off₂ : ℕ} {ρ : ℕ → ℕ} {W w : ℕ → ℝ},
      Function.Injective ρ → (∀ t : ℕ, t < ops.length → ρ (off₁ + t) = off₂ + t) →
      (∀ a : ℕ, W (ρ a) = w a) →
      ∀ a : ℕ, runOps off₂ W (ops.map (RealOp.remap ρ)) (ρ a) = runOps off₁ w ops a
  | [], _, _, _, _, _, _, _, hW, a => hW a
  | op :: rest, off₁, off₂, ρ, W, w, hρ, hoff, hW, a => by
    have h0 : ρ off₁ = off₂ := by simpa using hoff 0 (Nat.succ_pos _)
    have hstep : ∀ k : ℕ,
        (if ρ k = off₂ then (op.remap ρ).eval W else W (ρ k)) =
          if k = off₁ then op.eval w else w k := fun k ↦ by
      by_cases hk : k = off₁
      · subst hk; simp [h0, RealOp.eval_remap hW op]
      · have hne : ρ k ≠ off₂ := fun h ↦ hk (hρ (h.trans h0.symm))
        simp [hk, hne, hW]
    rw [List.map_cons, runOps_cons, runOps_cons]
    refine runOps_map_remap hρ (fun t ht ↦ ?_) hstep a
    have h := hoff (t + 1) (Nat.succ_lt_succ ht)
    rwa [show off₁ + 1 + t = off₁ + (t + 1) by omega,
      show off₂ + 1 + t = off₂ + (t + 1) by omega]

/-! ### Wire list arithmetic helpers (`emitSum`, `emitProd`, `emitLinearComb`) -/

private def emitSumAux (acc off : ℕ) : List ℕ → List RealOp × ℕ
  | [] => ([], acc)
  | w :: rest =>
      let recRes := emitSumAux off (off + 1) rest
      (RealOp.add acc w :: recRes.1, recRes.2)

/-- Emit gates summing the values on wires `ws` starting at offset `off`. -/
def emitSum (off : ℕ) : List ℕ → List RealOp × ℕ
  | [] => ([RealOp.const 0], off)
  | w :: rest => emitSumAux w off rest

private lemma emitSumAux_spec (acc : ℕ) :
    ∀ (off : ℕ) (ws : List ℕ) (tape : ℕ → ℝ),
      acc < off → (∀ x ∈ ws, x < off) →
      (emitSumAux acc off ws).1.length = ws.length ∧
      (emitSumAux acc off ws).2 < off + ws.length ∧
      runOps off tape (emitSumAux acc off ws).1 (emitSumAux acc off ws).2 =
        tape acc + (ws.map tape).sum
  | off, [], tape, hacc, _ => by
    exact ⟨rfl, by simpa [emitSumAux] using hacc, by simp [emitSumAux]⟩
  | off, w :: rest, tape, hacc, hws => by
    have hw : w < off := hws w (by simp)
    have hrest : ∀ x ∈ rest, x < off + 1 := fun x hx ↦
      Nat.lt_succ_of_lt (hws x (by simp [hx]))
    let tape' : ℕ → ℝ := fun k ↦ if k = off then tape acc + tape w else tape k
    have ih := emitSumAux_spec off (off + 1) rest tape' (Nat.lt_succ_self off) hrest
    have hmap : rest.map tape' = rest.map tape := List.map_congr_left fun x hx ↦ by
      dsimp only [tape']; exact ite_eq_right (hws x (by simp [hx])).ne
    refine ⟨by simp [emitSumAux, ih.1], by simp only [emitSumAux, List.length_cons]; omega, ?_⟩
    change runOps (off + 1) tape' (emitSumAux off (off + 1) rest).1
        (emitSumAux off (off + 1) rest).2 = _
    rw [ih.2.2, hmap]
    dsimp only [tape']
    simp only [↓reduceIte, List.map_cons, List.sum_cons]
    ring

theorem emitSum_length_le (off : ℕ) (ws : List ℕ) : (emitSum off ws).1.length ≤ ws.length + 1 := by
  cases ws with
  | nil => simp [emitSum]
  | cons w rest =>
    have haux : ∀ acc o (l : List ℕ), (emitSumAux acc o l).1.length = l.length := by
      intro acc o l
      induction l generalizing acc o with
      | nil => rfl
      | cons _ _ ih => simp [emitSumAux, ih]
    rw [emitSum, haux, List.length_cons]
    omega

theorem emitSum_spec (off : ℕ) (ws : List ℕ) (tape : ℕ → ℝ) (hws : ∀ x ∈ ws, x < off) :
    (emitSum off ws).1.length ≤ ws.length + 1 ∧
    (emitSum off ws).2 < off + (emitSum off ws).1.length ∧
    runOps off tape (emitSum off ws).1 (emitSum off ws).2 = (ws.map tape).sum := by
  cases ws with
  | nil => simp [emitSum, RealOp.eval]
  | cons w rest =>
    have hw : w < off := hws w (by simp)
    have h := emitSumAux_spec w off rest tape hw fun x hx ↦ hws x (by simp [hx])
    rcases rest with _ | ⟨w', rest'⟩
    · simp [emitSum, emitSumAux, hw]
    · refine ⟨by simp only [emitSum, h.1, List.length_cons]; omega,
        by simpa only [emitSum, h.1] using h.2.1, ?_⟩
      simpa [emitSum] using h.2.2

private def emitProdAux (acc off : ℕ) : List ℕ → List RealOp × ℕ
  | [] => ([], acc)
  | w :: rest =>
      let recRes := emitProdAux off (off + 1) rest
      (RealOp.mul acc w :: recRes.1, recRes.2)

/-- Emit gates multiplying the values on wires `ws` starting at offset `off`. -/
def emitProd (off : ℕ) : List ℕ → List RealOp × ℕ
  | [] => ([RealOp.const 1], off)
  | w :: rest => emitProdAux w off rest

private lemma emitProdAux_spec (acc : ℕ) :
    ∀ (off : ℕ) (ws : List ℕ) (tape : ℕ → ℝ),
      acc < off → (∀ x ∈ ws, x < off) →
      (emitProdAux acc off ws).1.length = ws.length ∧
      (emitProdAux acc off ws).2 < off + ws.length ∧
      runOps off tape (emitProdAux acc off ws).1 (emitProdAux acc off ws).2 =
        tape acc * (ws.map tape).prod
  | off, [], tape, hacc, _ => by
    exact ⟨rfl, by simpa [emitProdAux] using hacc, by simp [emitProdAux]⟩
  | off, w :: rest, tape, hacc, hws => by
    have hw : w < off := hws w (by simp)
    have hrest : ∀ x ∈ rest, x < off + 1 := fun x hx ↦
      Nat.lt_succ_of_lt (hws x (by simp [hx]))
    let tape' : ℕ → ℝ := fun k ↦ if k = off then tape acc * tape w else tape k
    have ih := emitProdAux_spec off (off + 1) rest tape' (Nat.lt_succ_self off) hrest
    have hmap : rest.map tape' = rest.map tape := List.map_congr_left fun x hx ↦ by
      dsimp only [tape']; exact ite_eq_right (hws x (by simp [hx])).ne
    refine ⟨by simp [emitProdAux, ih.1], by simp only [emitProdAux, List.length_cons]; omega, ?_⟩
    change runOps (off + 1) tape' (emitProdAux off (off + 1) rest).1
        (emitProdAux off (off + 1) rest).2 = _
    rw [ih.2.2, hmap]
    dsimp only [tape']
    simp only [↓reduceIte, List.map_cons, List.prod_cons]
    ring

theorem emitProd_spec (off : ℕ) (ws : List ℕ) (tape : ℕ → ℝ) (hws : ∀ x ∈ ws, x < off) :
    (emitProd off ws).1.length ≤ ws.length + 1 ∧
    (emitProd off ws).2 < off + (emitProd off ws).1.length ∧
    runOps off tape (emitProd off ws).1 (emitProd off ws).2 = (ws.map tape).prod := by
  cases ws with
  | nil => simp [emitProd, RealOp.eval]
  | cons w rest =>
    have hw : w < off := hws w (by simp)
    have h := emitProdAux_spec w off rest tape hw fun x hx ↦ hws x (by simp [hx])
    rcases rest with _ | ⟨w', rest'⟩
    · simp [emitProd, emitProdAux, hw]
    · refine ⟨by simp only [emitProd, h.1, List.length_cons]; omega,
        by simpa only [emitProd, h.1] using h.2.1, ?_⟩
      simpa [emitProd] using h.2.2

/-! ### Haar orthogonal matrix tape and probability measure -/

/-- Product type of independent orthogonal matrices indexed by `hDims : List ℕ`. -/
abbrev HaarTape (hDims : List ℕ) : Type :=
  (k : Fin hDims.length) → Matrix.orthogonalGroup (Fin hDims[k]) ℝ

/-- Total number of real scalar coordinates in `HaarTape hDims`. -/
@[expose]
def haarWireCount (hDims : List ℕ) : ℕ := (hDims.map fun d ↦ d * d).sum

/-- Real-RAM sampling cost assigned to `HaarTape hDims`: `∑ d^3` (0 for `[]`, `n^3` for `[n]`). -/
@[expose]
def haarCost (hDims : List ℕ) : ℕ := (hDims.map fun d ↦ d ^ 3).sum

@[simp] theorem haarWireCount_nil : haarWireCount [] = 0 := rfl
@[simp] theorem haarWireCount_cons (d : ℕ) (ds : List ℕ) :
    haarWireCount (d :: ds) = d * d + haarWireCount ds := rfl
@[simp] theorem haarWireCount_append (h₁ h₂ : List ℕ) :
    haarWireCount (h₁ ++ h₂) = haarWireCount h₁ + haarWireCount h₂ := by
  simp [haarWireCount, List.map_append, List.sum_append]

@[simp] theorem haarCost_nil : haarCost [] = 0 := rfl
@[simp] theorem haarCost_singleton (n : ℕ) : haarCost [n] = n ^ 3 := by simp [haarCost]
@[simp] theorem haarCost_append (h₁ h₂ : List ℕ) :
    haarCost (h₁ ++ h₂) = haarCost h₁ + haarCost h₂ := by
  simp [haarCost, List.map_append, List.sum_append]

/-- Normalized Haar product probability measure on `HaarTape hDims`. -/
@[expose]
def haarTapeMeasure (hDims : List ℕ) : Measure (HaarTape hDims) :=
  Measure.pi fun k : Fin hDims.length ↦ orthogonalGroupProbMeasure hDims[k]

instance instIsProbabilityMeasureHaarTapeMeasure (hDims : List ℕ) :
    IsProbabilityMeasure (haarTapeMeasure hDims) := by
  dsimp only [haarTapeMeasure]
  infer_instance

/-- Read flattened real entry `t` from a `HaarTape hDims` (totalized to `0` for `t ≥ count`). -/
@[expose]
def haarWireAt : (hDims : List ℕ) → HaarTape hDims → ℕ → ℝ
  | [], _, _ => 0
  | d :: ds, U, t =>
      if ht : t < d * d then
        have hd : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at ht
        (U ⟨0, Nat.succ_pos _⟩).1
          ⟨t / d, Nat.div_lt_of_lt_mul (by rwa [mul_comm] at ht)⟩
          ⟨t % d, Nat.mod_lt t hd⟩
      else
        haarWireAt ds (fun k ↦ U k.succ) (t - d * d)

theorem haarWireAt_singleton {n : ℕ} (U : HaarTape [n]) (i j : Fin n) :
    haarWireAt [n] U (i.1 * n + j.1) = (U ⟨0, Nat.succ_pos _⟩).1 i j := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.2
  have hlt : i.1 * n + j.1 < n * n := by nlinarith [i.2, j.2]
  simp only [haarWireAt, hlt, ↓reduceDIte]
  have hdiv : (i.1 * n + j.1) / n = i.1 := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt j.2, zero_add]
  have hmod : (i.1 * n + j.1) % n = j.1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
  exact congrArg₂ (U ⟨0, Nat.succ_pos _⟩).1 (Fin.ext hdiv) (Fin.ext hmod)

theorem measurable_haarWireAt :
    ∀ (hDims : List ℕ) (t : ℕ), Measurable fun U : HaarTape hDims ↦ haarWireAt hDims U t
  | [], _ => measurable_const
  | d :: ds, t => by
    by_cases ht : t < d * d
    · simp only [haarWireAt, ht, ↓reduceDIte]
      let e₁ : HaarTape (d :: ds) ≃ᵐ
          Matrix.orthogonalGroup (Fin d) ℝ × HaarTape ds :=
        MeasurableEquiv.piFinSuccAbove
          (fun k : Fin (d :: ds).length ↦
            Matrix.orthogonalGroup (Fin (d :: ds)[k]) ℝ) 0
      have h0 : Measurable fun U : HaarTape (d :: ds) ↦ ((e₁ U).1 : Matrix (Fin d) (Fin d) ℝ) :=
        continuous_subtype_val.measurable.comp (measurable_fst.comp e₁.measurable)
      exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp h0)
    · simp only [haarWireAt, ht, ↓reduceDIte]
      exact (measurable_haarWireAt ds (t - d * d)).comp
        (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.succ)

/-- Tail-decomposition equivalence for `HaarTape (h₁ ++ h₂) ≃ᵐ HaarTape h₁ × HaarTape h₂`. -/
@[expose]
def haarTapeAppendEquiv : (h₁ h₂ : List ℕ) → HaarTape (h₁ ++ h₂) ≃ᵐ HaarTape h₁ × HaarTape h₂
  | [], h₂ =>
      { toFun := fun U ↦ (fun i ↦ Fin.elim0 i, U)
        invFun := fun p ↦ p.2
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨u, v⟩ ↦ Prod.ext (funext fun i ↦ Fin.elim0 i) rfl
        measurable_toFun := measurable_const.prodMk measurable_id
        measurable_invFun := measurable_snd }
  | d :: ds, h₂ =>
      let e₁ : HaarTape ((d :: ds) ++ h₂) ≃ᵐ
          Matrix.orthogonalGroup (Fin d) ℝ × HaarTape (ds ++ h₂) :=
        MeasurableEquiv.piFinSuccAbove
          (fun k : Fin ((d :: ds) ++ h₂).length ↦
            Matrix.orthogonalGroup (Fin ((d :: ds) ++ h₂)[k]) ℝ) 0
      let e₂ := haarTapeAppendEquiv ds h₂
      let e₃ : Matrix.orthogonalGroup (Fin d) ℝ × HaarTape ds ≃ᵐ HaarTape (d :: ds) :=
        (MeasurableEquiv.piFinSuccAbove
          (fun k : Fin (d :: ds).length ↦
            Matrix.orthogonalGroup (Fin (d :: ds)[k]) ℝ) 0).symm
      { toFun := fun U ↦
          let p := e₁ U
          let q := e₂ p.2
          (e₃ (p.1, q.1), q.2)
        invFun := fun p ↦
          let q := e₃.symm p.1
          e₁.symm (q.1, e₂.symm (q.2, p.2))
        left_inv := fun U ↦ by
          dsimp only
          rw [e₃.symm_apply_apply, e₂.symm_apply_apply, e₁.symm_apply_apply]
        right_inv := fun ⟨u, v⟩ ↦ by
          dsimp only
          rw [e₁.apply_symm_apply, e₂.apply_symm_apply, e₃.apply_symm_apply]
        measurable_toFun := by
          have hm1 : Measurable e₁ := e₁.measurable
          have hm2 : Measurable (fun U ↦ e₂ (e₁ U).2) :=
            e₂.measurable.comp (measurable_snd.comp hm1)
          exact (e₃.measurable.comp
            ((measurable_fst.comp hm1).prodMk (measurable_fst.comp hm2))).prodMk
            (measurable_snd.comp hm2)
        measurable_invFun := by
          have hm3 : Measurable (fun p : HaarTape (d :: ds) × HaarTape h₂ ↦ e₃.symm p.1) :=
            e₃.symm.measurable.comp measurable_fst
          exact e₁.symm.measurable.comp ((measurable_fst.comp hm3).prodMk
            (e₂.symm.measurable.comp ((measurable_snd.comp hm3).prodMk measurable_snd))) }

theorem measurePreserving_haarTapeAppendEquiv :
    ∀ (h₁ h₂ : List ℕ),
      MeasurePreserving (haarTapeAppendEquiv h₁ h₂) (haarTapeMeasure (h₁ ++ h₂))
        ((haarTapeMeasure h₁).prod (haarTapeMeasure h₂))
  | [], h₂ => by
    refine ⟨(haarTapeAppendEquiv [] h₂).measurable, ?_⟩
    have huniq : haarTapeMeasure [] = Measure.dirac (fun i ↦ Fin.elim0 i) := by
      refine Measure.ext fun s hs ↦ ?_
      by_cases hmem : (fun i : Fin 0 ↦ Fin.elim0 i) ∈ s
      · have hs1 : s = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
          rwa [show x = fun i ↦ Fin.elim0 i from funext fun i ↦ Fin.elim0 i]
        simp [hs1]
      · have hs0 : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
          hmem (by rwa [show x = fun i ↦ Fin.elim0 i from funext fun i ↦ Fin.elim0 i] at hx)
        simp [hs0]
    rw [huniq, Measure.dirac_prod]
    rfl
  | d :: ds, h₂ => by
    let e₁ : HaarTape ((d :: ds) ++ h₂) ≃ᵐ
        Matrix.orthogonalGroup (Fin d) ℝ × HaarTape (ds ++ h₂) :=
      MeasurableEquiv.piFinSuccAbove
        (fun k : Fin ((d :: ds) ++ h₂).length ↦
          Matrix.orthogonalGroup (Fin ((d :: ds) ++ h₂)[k]) ℝ) 0
    have hm1 : MeasurePreserving e₁ (haarTapeMeasure ((d :: ds) ++ h₂))
        ((orthogonalGroupProbMeasure d).prod (haarTapeMeasure (ds ++ h₂))) :=
      MeasureTheory.measurePreserving_piFinSuccAbove
        (fun k ↦ orthogonalGroupProbMeasure ((d :: ds) ++ h₂)[k]) 0
    have hm2 := measurePreserving_haarTapeAppendEquiv ds h₂
    let e₃ : Matrix.orthogonalGroup (Fin d) ℝ × HaarTape ds ≃ᵐ HaarTape (d :: ds) :=
      (MeasurableEquiv.piFinSuccAbove
        (fun k : Fin (d :: ds).length ↦
          Matrix.orthogonalGroup (Fin (d :: ds)[k]) ℝ) 0).symm
    have hm3 : MeasurePreserving e₃
        ((orthogonalGroupProbMeasure d).prod (haarTapeMeasure ds))
        (haarTapeMeasure (d :: ds)) :=
      (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun k ↦ orthogonalGroupProbMeasure (d :: ds)[k]) 0).symm
    have hcomp : ⇑(haarTapeAppendEquiv (d :: ds) h₂) =
        (Prod.map ⇑e₃ id) ∘ ⇑(MeasurableEquiv.prodAssoc.symm) ∘
          (Prod.map id ⇑(haarTapeAppendEquiv ds h₂)) ∘ ⇑e₁ := rfl
    rw [hcomp]
    have hmp_assoc : MeasurePreserving
        (MeasurableEquiv.prodAssoc.symm :
          Matrix.orthogonalGroup (Fin d) ℝ × (HaarTape ds × HaarTape h₂) ≃ᵐ
            (Matrix.orthogonalGroup (Fin d) ℝ × HaarTape ds) × HaarTape h₂)
        ((orthogonalGroupProbMeasure d).prod ((haarTapeMeasure ds).prod (haarTapeMeasure h₂)))
        (((orthogonalGroupProbMeasure d).prod (haarTapeMeasure ds)).prod (haarTapeMeasure h₂)) :=
      (MeasureTheory.measurePreserving_prodAssoc (orthogonalGroupProbMeasure d)
        (haarTapeMeasure ds) (haarTapeMeasure h₂)).symm
    exact (hm3.prod (MeasurePreserving.id _)).comp
      (hmp_assoc.comp (((MeasurePreserving.id _).prod hm2).comp hm1))

theorem haarWireAt_append_eq {h₁ h₂ : List ℕ} (U : HaarTape (h₁ ++ h₂)) (t : ℕ) :
    haarWireAt (h₁ ++ h₂) U t =
      if t < haarWireCount h₁ then haarWireAt h₁ (haarTapeAppendEquiv h₁ h₂ U).1 t
      else haarWireAt h₂ (haarTapeAppendEquiv h₁ h₂ U).2 (t - haarWireCount h₁) := by
  induction h₁ generalizing t with
  | nil => simp [haarTapeAppendEquiv]
  | cons d ds ih =>
    by_cases ht : t < d * d
    · have hlt : t < haarWireCount (d :: ds) := by simp; omega
      simp only [List.cons_append, haarWireAt, ht, hlt, ↓reduceDIte, ↓reduceIte,
        haarTapeAppendEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      rfl
    · simp only [List.cons_append, haarWireAt, ht, ↓reduceDIte]
      have ih_t := ih (fun k ↦ U k.succ) (t - d * d)
      have hcount : t < haarWireCount (d :: ds) ↔ t - d * d < haarWireCount ds := by
        simp; omega
      by_cases hlt : t < haarWireCount (d :: ds)
      · have hlt' : t - d * d < haarWireCount ds := hcount.mp hlt
        rw [ite_eq_left hlt]
        rw [ite_eq_left hlt'] at ih_t
        rw [ih_t]
        congr 1
      · have hlt' : ¬ (t - d * d < haarWireCount ds) := fun h ↦ hlt (hcount.mpr h)
        rw [ite_eq_right hlt]
        rw [ite_eq_right hlt'] at ih_t
        rw [ih_t, show t - haarWireCount (d :: ds) = t - d * d - haarWireCount ds by simp; omega]
        rfl

/-! ### `RealCircuit` model, cost, and Markov kernel semantics -/

/-- Randomized real-RAM straight-line circuit taking `inDim` real inputs, `rUnif` draws from
`Unif(0, 1)`, `rNorm` draws from `𝒩(0, 1)`, and Haar orthogonal matrices `rHaar : List ℕ`,
returning `outDim` real outputs. -/
structure RealCircuit (inDim rUnif rNorm : ℕ) (rHaar : List ℕ) (outDim : ℕ) : Type where
  /-- Sequence of arithmetic/comparison gates evaluated starting at wire `totalIn`. -/
  steps : List RealOp
  /-- Output wire indices in `Fin outDim → ℕ`. -/
  outputs : Fin outDim → ℕ

/-- Total number of input and random-tape wires reserved before gate execution starts. -/
@[expose]
def RealCircuit.totalIn {inDim rUnif rNorm : ℕ} {rHaar : List ℕ} {outDim : ℕ}
    (_ : RealCircuit inDim rUnif rNorm rHaar outDim) : ℕ :=
  inDim + rUnif + rNorm + haarWireCount rHaar

theorem RealCircuit.totalIn_eq {inDim rUnif rNorm : ℕ} {rHaar : List ℕ} {outDim : ℕ}
    (c : RealCircuit inDim rUnif rNorm rHaar outDim) :
    c.totalIn = inDim + rUnif + rNorm + haarWireCount rHaar := rfl

/-- Real-RAM time cost `steps.length + rUnif + rNorm + haarCost rHaar`. -/
@[expose]
def RealCircuit.cost {inDim rUnif rNorm : ℕ} {rHaar : List ℕ} {outDim : ℕ}
    (c : RealCircuit inDim rUnif rNorm rHaar outDim) : ℕ :=
  c.steps.length + rUnif + rNorm + haarCost rHaar

theorem RealCircuit.cost_eq {inDim rUnif rNorm : ℕ} {rHaar : List ℕ} {outDim : ℕ}
    (c : RealCircuit inDim rUnif rNorm rHaar outDim) :
    c.cost = c.steps.length + rUnif + rNorm + haarCost rHaar := rfl

/-- Construct initial tape storing `x`, `u`, `g`, and flattened `h`. -/
@[expose]
def RealCircuit.initTape {inDim rUnif rNorm : ℕ} {rHaar : List ℕ}
    (x : Fin inDim → ℝ) (u : Fin rUnif → ℝ) (g : Fin rNorm → ℝ) (h : HaarTape rHaar) :
    ℕ → ℝ := fun k ↦
  if hk1 : k < inDim then x ⟨k, hk1⟩
  else if hk2 : k < inDim + rUnif then u ⟨k - inDim, by omega⟩
  else if hk3 : k < inDim + rUnif + rNorm then g ⟨k - (inDim + rUnif), by omega⟩
  else if _ : k < inDim + rUnif + rNorm + haarWireCount rHaar then
    haarWireAt rHaar h (k - (inDim + rUnif + rNorm))
  else 0

theorem RealCircuit.initTape_eq {inDim rUnif rNorm : ℕ} {rHaar : List ℕ}
    (x : Fin inDim → ℝ) (u : Fin rUnif → ℝ) (g : Fin rNorm → ℝ) (h : HaarTape rHaar) (k : ℕ) :
    RealCircuit.initTape x u g h k =
      if hk1 : k < inDim then x ⟨k, hk1⟩
      else if hk2 : k < inDim + rUnif then u ⟨k - inDim, by omega⟩
      else if hk3 : k < inDim + rUnif + rNorm then g ⟨k - (inDim + rUnif), by omega⟩
      else if _ : k < inDim + rUnif + rNorm + haarWireCount rHaar then
        haarWireAt rHaar h (k - (inDim + rUnif + rNorm))
      else 0 := rfl

/-- Deterministic circuit evaluation given inputs `x` and explicit random tapes `(u, g, h)`. -/
@[expose]
def RealCircuit.evalDet {inDim rUnif rNorm : ℕ} {rHaar : List ℕ} {outDim : ℕ}
    (c : RealCircuit inDim rUnif rNorm rHaar outDim)
    (x : Fin inDim → ℝ) (u : Fin rUnif → ℝ) (g : Fin rNorm → ℝ) (h : HaarTape rHaar) :
    Fin outDim → ℝ :=
  fun i ↦ runOps c.totalIn (RealCircuit.initTape x u g h) c.steps (c.outputs i)

theorem RealCircuit.evalDet_eq {inDim rUnif rNorm : ℕ} {rHaar : List ℕ} {outDim : ℕ}
    (c : RealCircuit inDim rUnif rNorm rHaar outDim)
    (x : Fin inDim → ℝ) (u : Fin rUnif → ℝ) (g : Fin rNorm → ℝ) (h : HaarTape rHaar)
    (i : Fin outDim) :
    c.evalDet x u g h i = runOps c.totalIn (RealCircuit.initTape x u g h) c.steps (c.outputs i) :=
  rfl

/-- Joint product randomness law on `(u, g, h)` for a `RealCircuit`. -/
@[expose]
def RealCircuit.randMeasure (rUnif rNorm : ℕ) (rHaar : List ℕ) :
    Measure ((Fin rUnif → ℝ) × (Fin rNorm → ℝ) × HaarTape rHaar) :=
  (Measure.pi fun _ : Fin rUnif ↦ TauCeti.Probability.uniformMeasure 0 1).prod
    ((Measure.pi fun _ : Fin rNorm ↦ ProbabilityTheory.gaussianReal 0 1).prod
      (haarTapeMeasure rHaar))

instance instIsProbabilityMeasureRandMeasure (rUnif rNorm : ℕ) (rHaar : List ℕ) :
    IsProbabilityMeasure (RealCircuit.randMeasure rUnif rNorm rHaar) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (0 : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  dsimp only [RealCircuit.randMeasure]
  infer_instance

theorem measurable_evalDet {inDim rUnif rNorm : ℕ} {rHaar : List ℕ} {outDim : ℕ}
    (c : RealCircuit inDim rUnif rNorm rHaar outDim) :
    Measurable fun q : (Fin inDim → ℝ) × ((Fin rUnif → ℝ) × (Fin rNorm → ℝ) × HaarTape rHaar) ↦
      c.evalDet q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  refine measurable_runOps c.totalIn c.steps (fun k ↦ ?_) (c.outputs i)
  dsimp only [RealCircuit.initTape]
  split_ifs
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
  · exact (measurable_pi_apply _).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  · exact (measurable_haarWireAt rHaar _).comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))
  · exact measurable_const

/-- Markov kernel induced by pushing `RealCircuit.randMeasure` through `c.evalDet`. -/
@[expose]
def RealCircuit.toKernel {inDim rUnif rNorm : ℕ} {rHaar : List ℕ} {outDim : ℕ}
    (c : RealCircuit inDim rUnif rNorm rHaar outDim) :
    ProbabilityTheory.Kernel (Fin inDim → ℝ) (Fin outDim → ℝ) :=
  (ProbabilityTheory.Kernel.id ×ₖ
    ProbabilityTheory.Kernel.const (Fin inDim → ℝ) (RealCircuit.randMeasure rUnif rNorm rHaar)).map
    fun q ↦ c.evalDet q.1 q.2.1 q.2.2.1 q.2.2.2

instance instIsMarkovKernelRealCircuit {inDim rUnif rNorm : ℕ} {rHaar : List ℕ} {outDim : ℕ}
    (c : RealCircuit inDim rUnif rNorm rHaar outDim) :
    IsMarkovKernel c.toKernel :=
  ProbabilityTheory.Kernel.IsMarkovKernel.map _ (measurable_evalDet c)

theorem RealCircuit.toKernel_apply {inDim rUnif rNorm : ℕ} {rHaar : List ℕ} {outDim : ℕ}
    (c : RealCircuit inDim rUnif rNorm rHaar outDim) (x : Fin inDim → ℝ) :
    c.toKernel x = (RealCircuit.randMeasure rUnif rNorm rHaar).map
      fun rng ↦ c.evalDet x rng.1 rng.2.1 rng.2.2 := by
  have hm : Measurable fun rng : (Fin rUnif → ℝ) × (Fin rNorm → ℝ) × HaarTape rHaar ↦ (x, rng) :=
    measurable_const.prodMk measurable_id
  rw [RealCircuit.toKernel, ProbabilityTheory.Kernel.map_apply _ (measurable_evalDet c),
    ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.id_apply,
    ProbabilityTheory.Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (measurable_evalDet c) hm]
  rfl

/-- Canonical `MeasurableEquiv` identifying `Fin 1 → ℝ` with `ℝ`. -/
@[expose]
def finOneEquiv : (Fin 1 → ℝ) ≃ᵐ ℝ where
  toFun v := v 0
  invFun x _ := x
  left_inv v := funext fun i ↦ by fin_cases i; rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_apply 0
  measurable_invFun := measurable_pi_iff.mpr fun _ ↦ measurable_id

@[simp] theorem finOneEquiv_apply (v : Fin 1 → ℝ) : finOneEquiv v = v 0 := rfl

@[simp] theorem finOneEquiv_symm_apply (x : ℝ) (i : Fin 1) : finOneEquiv.symm x i = x := rfl

/-- Lift a `RealCircuit 1 rUnif rNorm rHaar 1` to a scalar `ProbabilityTheory.Kernel ℝ ℝ`. -/
@[expose]
def RealCircuit.toScalarKernel {rUnif rNorm : ℕ} {rHaar : List ℕ}
    (c : RealCircuit 1 rUnif rNorm rHaar 1) : ProbabilityTheory.Kernel ℝ ℝ :=
  (c.toKernel.map finOneEquiv).comap finOneEquiv.symm finOneEquiv.symm.measurable

theorem RealCircuit.toScalarKernel_eq {rUnif rNorm : ℕ} {rHaar : List ℕ}
    (c : RealCircuit 1 rUnif rNorm rHaar 1) :
    c.toScalarKernel =
      (c.toKernel.map finOneEquiv).comap finOneEquiv.symm finOneEquiv.symm.measurable := rfl

instance instIsMarkovKernelToScalarKernel {rUnif rNorm : ℕ} {rHaar : List ℕ}
    (c : RealCircuit 1 rUnif rNorm rHaar 1) : IsMarkovKernel c.toScalarKernel :=
  let _ : IsMarkovKernel (c.toKernel.map finOneEquiv) :=
    ProbabilityTheory.Kernel.IsMarkovKernel.map _ finOneEquiv.measurable
  ProbabilityTheory.Kernel.IsMarkovKernel.comap _ finOneEquiv.symm.measurable

theorem RealCircuit.toScalarKernel_apply {rUnif rNorm : ℕ} {rHaar : List ℕ}
    (c : RealCircuit 1 rUnif rNorm rHaar 1) (x : ℝ) :
    c.toScalarKernel x = (RealCircuit.randMeasure rUnif rNorm rHaar).map
      fun rng ↦ c.evalDet (fun _ ↦ x) rng.1 rng.2.1 rng.2.2 0 := by
  have hm : Measurable fun rng : (Fin rUnif → ℝ) × (Fin rNorm → ℝ) × HaarTape rHaar ↦
      c.evalDet (fun _ ↦ x) rng.1 rng.2.1 rng.2.2 :=
    (measurable_evalDet c).comp (measurable_const.prodMk measurable_id)
  rw [RealCircuit.toScalarKernel, ProbabilityTheory.Kernel.comap_apply,
    ProbabilityTheory.Kernel.map_apply _ finOneEquiv.measurable, RealCircuit.toKernel_apply]
  exact Measure.map_map finOneEquiv.measurable hm

theorem RealCircuit.toKernel_det {inDim outDim : ℕ}
    (c : RealCircuit inDim 0 0 [] outDim) (x : Fin inDim → ℝ) :
    c.toKernel x = Measure.dirac (c.evalDet x Fin.elim0 Fin.elim0 (fun i ↦ Fin.elim0 i)) := by
  rw [RealCircuit.toKernel_apply]
  have hsub : Subsingleton ((Fin 0 → ℝ) × (Fin 0 → ℝ) × HaarTape []) :=
    ⟨fun a b ↦ Prod.ext (funext fun i ↦ Fin.elim0 i)
      (Prod.ext (funext fun i ↦ Fin.elim0 i) (funext fun i ↦ Fin.elim0 i))⟩
  have hconst : (fun rng : (Fin 0 → ℝ) × (Fin 0 → ℝ) × HaarTape [] ↦
      c.evalDet x rng.1 rng.2.1 rng.2.2) =
        fun _ ↦ c.evalDet x Fin.elim0 Fin.elim0 (fun i ↦ Fin.elim0 i) :=
    funext fun rng ↦ by rw [hsub.elim rng (Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i)]
  rw [hconst, Measure.map_const, measure_univ, one_smul]

theorem RealCircuit.toScalarKernel_det (c : RealCircuit 1 0 0 [] 1) (x : ℝ) :
    c.toScalarKernel x =
      Measure.dirac (c.evalDet (fun _ ↦ x) Fin.elim0 Fin.elim0 (fun i ↦ Fin.elim0 i) 0) := by
  have h := RealCircuit.toKernel_det c (fun _ ↦ x)
  rw [RealCircuit.toScalarKernel, ProbabilityTheory.Kernel.comap_apply,
    ProbabilityTheory.Kernel.map_apply _ finOneEquiv.measurable,
    show finOneEquiv.symm x = fun _ ↦ x from rfl, h]
  exact (Measure.map_dirac' finOneEquiv.measurable _).trans rfl

/-! ### Measure-splitting equivalences and sequential composition (`RealCircuit.comp`) -/

/-- Measurable equivalence splitting `Fin (a + b) → α` into `(Fin a → α) × (Fin b → α)`. -/
@[expose]
def piAddEquiv (α : Type*) [MeasurableSpace α] (a b : ℕ) :
    (Fin (a + b) → α) ≃ᵐ (Fin a → α) × (Fin b → α) where
  toFun f := (fun i ↦ f ⟨i.1, by omega⟩, fun j ↦ f ⟨a + j.1, by omega⟩)
  invFun p k := if hk : k.1 < a then p.1 ⟨k.1, hk⟩ else p.2 ⟨k.1 - a, by omega⟩
  left_inv f := funext fun k ↦ by
    by_cases hk : k.1 < a
    · simp [hk]
    · simp only [hk, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp; have := k.2; omega)
  right_inv p := Prod.ext (funext fun i ↦ by simp [i.2]) (funext fun j ↦ by
    have hnot : ¬ (a + j.1 < a) := by omega
    simp only [hnot, ↓reduceDIte]
    exact congrArg p.2 (Fin.ext (by dsimp; omega)))
  measurable_toFun :=
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  measurable_invFun := measurable_pi_iff.mpr fun k ↦ by
    change Measurable fun p : (Fin a → α) × (Fin b → α) ↦
      if hk : k.1 < a then p.1 ⟨k.1, hk⟩ else p.2 ⟨k.1 - a, by omega⟩
    by_cases hk : k.1 < a
    · simp only [hk, ↓reduceDIte]; exact (measurable_pi_apply _).comp measurable_fst
    · simp only [hk, ↓reduceDIte]; exact (measurable_pi_apply _).comp measurable_snd

@[simp] theorem piAddEquiv_apply {α : Type*} [MeasurableSpace α] (a b : ℕ)
    (f : Fin (a + b) → α) :
    piAddEquiv α a b f = (fun i ↦ f ⟨i.1, by omega⟩, fun j ↦ f ⟨a + j.1, by omega⟩) := rfl

@[simp] theorem piAddEquiv_symm_apply {α : Type*} [MeasurableSpace α] (a b : ℕ)
    (p : (Fin a → α) × (Fin b → α)) (k : Fin (a + b)) :
    (piAddEquiv α a b).symm p k =
      if hk : k.1 < a then p.1 ⟨k.1, hk⟩ else p.2 ⟨k.1 - a, by omega⟩ := rfl

theorem measurePreserving_piAddEquiv {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (a b : ℕ) :
    MeasurePreserving (piAddEquiv α a b)
      (Measure.pi fun _ : Fin (a + b) ↦ μ)
      ((Measure.pi fun _ : Fin a ↦ μ).prod (Measure.pi fun _ : Fin b ↦ μ)) := by
  let p : Fin (a + b) → Prop := fun k ↦ k.1 < a
  have mp₁ := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin (a + b) ↦ μ) p
  let eL : Fin a ≃ {k : Fin (a + b) // p k} :=
    { toFun := fun i ↦ ⟨⟨i.1, by omega⟩, i.2⟩
      invFun := fun k ↦ ⟨k.1.1, k.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eR : Fin b ≃ {k : Fin (a + b) // ¬ p k} :=
    { toFun := fun j ↦ ⟨⟨a + j.1, by omega⟩, by dsimp [p]; omega⟩
      invFun := fun k ↦ ⟨k.1.1 - a, by have := k.1.2; dsimp [p] at k; omega⟩
      left_inv := fun j ↦ Fin.ext (by dsimp; have := j.2; omega)
      right_inv := fun k ↦ Subtype.ext (Fin.ext (by dsimp; have := k.2; dsimp [p] at this; omega)) }
  have mpL := (MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : {k : Fin (a + b) // p k} ↦ μ) eL).symm
  have mpR := (MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : {k : Fin (a + b) // ¬ p k} ↦ μ) eR).symm
  have hcomp : ⇑(piAddEquiv α a b) =
      (Prod.map (MeasurableEquiv.piCongrLeft _ eL).symm
        (MeasurableEquiv.piCongrLeft _ eR).symm) ∘
        ⇑(MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (a + b) ↦ α) p) := by
    funext f; exact Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)
  rw [hcomp]
  exact (mpL.prod mpR).comp mp₁

private def compRemap₁ (inDim u₁ u₂ n₁ n₂ : ℕ) (h₁ h₂ : List ℕ) (k : ℕ) : ℕ :=
  let H₁ := haarWireCount h₁
  let H₂ := haarWireCount h₂
  let off₁ := inDim + u₁ + n₁ + H₁
  let offC := inDim + (u₁ + u₂) + (n₁ + n₂) + (H₁ + H₂)
  if k < inDim + u₁ then k
  else if k < inDim + u₁ + n₁ then k + u₂
  else if k < off₁ then k + u₂ + n₂
  else k - off₁ + offC

private def compRemap₂ (inDim midDim u₁ u₂ n₁ n₂ : ℕ) (h₁ h₂ : List ℕ) (base₂ : ℕ)
    (k : ℕ) : ℕ :=
  let H₁ := haarWireCount h₁
  let H₂ := haarWireCount h₂
  let off₂ := midDim + u₂ + n₂ + H₂
  if k < midDim then base₂ + k
  else if k < midDim + u₂ then inDim + u₁ + (k - midDim)
  else if k < midDim + u₂ + n₂ then inDim + u₁ + u₂ + n₁ + (k - (midDim + u₂))
  else if k < off₂ then inDim + u₁ + u₂ + n₁ + n₂ + H₁ + (k - (midDim + u₂ + n₂))
  else base₂ + midDim + (k - off₂)

private lemma injective_compRemap₁ (inDim u₁ u₂ n₁ n₂ : ℕ) (h₁ h₂ : List ℕ) :
    Function.Injective (compRemap₁ inDim u₁ u₂ n₁ n₂ h₁ h₂) := by
  intro a b hab
  dsimp only [compRemap₁] at hab
  split_ifs at hab <;> omega

private lemma injective_compRemap₂ (inDim midDim u₁ u₂ n₁ n₂ : ℕ) (h₁ h₂ : List ℕ)
    (base₂ : ℕ) (hbase : inDim + (u₁ + u₂) + (n₁ + n₂) + (haarWireCount h₁ + haarWireCount h₂) ≤
      base₂) :
    Function.Injective (compRemap₂ inDim midDim u₁ u₂ n₁ n₂ h₁ h₂ base₂) := by
  intro a b hab
  dsimp only [compRemap₂] at hab
  split_ifs at hab <;> omega

theorem measurePreserving_prod_four {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μA : Measure α) (μB : Measure β) (μC : Measure γ) (μD : Measure δ)
    [IsProbabilityMeasure μA] [IsProbabilityMeasure μB]
    [IsProbabilityMeasure μC] [IsProbabilityMeasure μD] :
    MeasurePreserving
      (fun q : (α × β) × (γ × δ) ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2)))
      ((μA.prod μB).prod (μC.prod μD))
      ((μA.prod μC).prod (μB.prod μD)) := by
  have mp1 := MeasureTheory.measurePreserving_prodAssoc μA μB (μC.prod μD)
  have mp2 := (MeasureTheory.measurePreserving_prodAssoc μB μC μD).symm
  have mp3 : MeasurePreserving (fun q : (β × γ) × δ ↦ ((q.1.2, q.1.1), q.2))
      ((μB.prod μC).prod μD) ((μC.prod μB).prod μD) :=
    (Measure.measurePreserving_swap (μ := μB) (ν := μC)).prod (MeasurePreserving.id μD)
  have mp4 := MeasureTheory.measurePreserving_prodAssoc μC μB μD
  have mp5 := (MeasureTheory.measurePreserving_prodAssoc μA μC (μB.prod μD)).symm
  have hmid : MeasurePreserving (fun q : β × (γ × δ) ↦ (q.2.1, (q.1, q.2.2)))
      (μB.prod (μC.prod μD)) (μC.prod (μB.prod μD)) :=
    mp4.comp (mp3.comp mp2)
  exact mp5.comp (((MeasurePreserving.id μA).prod hmid).comp mp1)

theorem runOps_eq_zero_of_ge :
    ∀ {off : ℕ} {w : ℕ → ℝ} {ops : List RealOp} {j : ℕ},
      off + ops.length ≤ j → runOps off w ops j = w j
  | _, _, [], _, _ => rfl
  | off, w, op :: rest, j, hj => by
    rw [runOps_cons, runOps_eq_zero_of_ge (by simp only [List.length_cons] at hj; omega)]
    exact ite_eq_right (by simp only [List.length_cons] at hj; omega)

/-- Sequential composition of `c₁` followed by `c₂`. Copies `c₁`'s `midDim` outputs to fresh
consecutive wires `base₂ .. base₂ + midDim - 1` so `compRemap₂` is strictly injective. -/
def RealCircuit.comp {inDim u₁ n₁ midDim u₂ n₂ outDim : ℕ} {h₁ h₂ : List ℕ}
    (c₁ : RealCircuit inDim u₁ n₁ h₁ midDim)
    (c₂ : RealCircuit midDim u₂ n₂ h₂ outDim) :
    RealCircuit inDim (u₁ + u₂) (n₁ + n₂) (h₁ ++ h₂) outDim :=
  let offC := inDim + (u₁ + u₂) + (n₁ + n₂) + haarWireCount (h₁ ++ h₂)
  let base₂ := offC + c₁.steps.length
  let ρ₁ := compRemap₁ inDim u₁ u₂ n₁ n₂ h₁ h₂
  let ρ₂ := compRemap₂ inDim midDim u₁ u₂ n₁ n₂ h₁ h₂ base₂
  let copyOps := List.ofFn fun i : Fin midDim ↦
    if c₁.outputs i < c₁.totalIn + c₁.steps.length then
      let w := ρ₁ (c₁.outputs i)
      RealOp.selectLe w w w w
    else
      RealOp.const 0
  { steps := c₁.steps.map (RealOp.remap ρ₁) ++ copyOps ++ c₂.steps.map (RealOp.remap ρ₂)
    outputs := fun i ↦ ρ₂ (c₂.outputs i) }

theorem RealCircuit.cost_comp {inDim u₁ n₁ midDim u₂ n₂ outDim : ℕ} {h₁ h₂ : List ℕ}
    (c₁ : RealCircuit inDim u₁ n₁ h₁ midDim) (c₂ : RealCircuit midDim u₂ n₂ h₂ outDim) :
    (c₁.comp c₂).cost = c₁.cost + c₂.cost + midDim := by
  simp only [RealCircuit.cost, RealCircuit.comp, List.length_append, List.length_map,
    List.length_ofFn, haarCost_append]
  omega

theorem RealCircuit.toKernel_comp {inDim u₁ n₁ midDim u₂ n₂ outDim : ℕ} {h₁ h₂ : List ℕ}
    (c₁ : RealCircuit inDim u₁ n₁ h₁ midDim) (c₂ : RealCircuit midDim u₂ n₂ h₂ outDim) :
    (c₁.comp c₂).toKernel = c₂.toKernel ∘ₖ c₁.toKernel := by
  ext1 x
  let ρ₁ := compRemap₁ inDim u₁ u₂ n₁ n₂ h₁ h₂
  let off₁ := inDim + u₁ + n₁ + haarWireCount h₁
  let off₂ := midDim + u₂ + n₂ + haarWireCount h₂
  let offC := inDim + (u₁ + u₂) + (n₁ + n₂) + haarWireCount (h₁ ++ h₂)
  let base₂ := offC + c₁.steps.length
  let ρ₂ := compRemap₂ inDim midDim u₁ u₂ n₁ n₂ h₁ h₂ base₂
  have hbase : inDim + (u₁ + u₂) + (n₁ + n₂) + (haarWireCount h₁ + haarWireCount h₂) ≤ base₂ := by
    simp only [base₂, offC, haarWireCount_append]; omega
  have hρ₁ := injective_compRemap₁ inDim u₁ u₂ n₁ n₂ h₁ h₂
  have hρ₂ := injective_compRemap₂ inDim midDim u₁ u₂ n₁ n₂ h₁ h₂ base₂ hbase
  let splitRng : ((Fin (u₁ + u₂) → ℝ) × (Fin (n₁ + n₂) → ℝ) × HaarTape (h₁ ++ h₂)) →
      ((Fin u₁ → ℝ) × (Fin n₁ → ℝ) × HaarTape h₁) ×
      ((Fin u₂ → ℝ) × (Fin n₂ → ℝ) × HaarTape h₂) := fun rng ↦
    let u := piAddEquiv ℝ u₁ u₂ rng.1
    let g := piAddEquiv ℝ n₁ n₂ rng.2.1
    let h := haarTapeAppendEquiv h₁ h₂ rng.2.2
    ((u.1, g.1, h.1), (u.2, g.2, h.2))
  have hsplit_mp : MeasurePreserving splitRng
      (RealCircuit.randMeasure (u₁ + u₂) (n₁ + n₂) (h₁ ++ h₂))
      ((RealCircuit.randMeasure u₁ n₁ h₁).prod (RealCircuit.randMeasure u₂ n₂ h₂)) := by
    have mpU := measurePreserving_piAddEquiv (TauCeti.Probability.uniformMeasure (0 : ℝ) 1) u₁ u₂
    have mpN := measurePreserving_piAddEquiv (ProbabilityTheory.gaussianReal (0 : ℝ) 1) n₁ n₂
    have mpH := measurePreserving_haarTapeAppendEquiv h₁ h₂
    have mpAll := mpU.prod (mpN.prod mpH)
    have mpNH := measurePreserving_prod_four
      (Measure.pi fun _ : Fin n₁ ↦ ProbabilityTheory.gaussianReal (0 : ℝ) 1)
      (Measure.pi fun _ : Fin n₂ ↦ ProbabilityTheory.gaussianReal (0 : ℝ) 1)
      (haarTapeMeasure h₁) (haarTapeMeasure h₂)
    have mpOuter := measurePreserving_prod_four
      (Measure.pi fun _ : Fin u₁ ↦ TauCeti.Probability.uniformMeasure (0 : ℝ) 1)
      (Measure.pi fun _ : Fin u₂ ↦ TauCeti.Probability.uniformMeasure (0 : ℝ) 1)
      ((Measure.pi fun _ : Fin n₁ ↦ ProbabilityTheory.gaussianReal (0 : ℝ) 1).prod
        (haarTapeMeasure h₁))
      ((Measure.pi fun _ : Fin n₂ ↦ ProbabilityTheory.gaussianReal (0 : ℝ) 1).prod
        (haarTapeMeasure h₂))
    exact mpOuter.comp (((MeasurePreserving.id _).prod mpNH).comp mpAll)
  have heval : ∀ rng : (Fin (u₁ + u₂) → ℝ) × (Fin (n₁ + n₂) → ℝ) × HaarTape (h₁ ++ h₂),
      (c₁.comp c₂).evalDet x rng.1 rng.2.1 rng.2.2 =
        c₂.evalDet (c₁.evalDet x (splitRng rng).1.1 (splitRng rng).1.2.1 (splitRng rng).1.2.2)
          (splitRng rng).2.1 (splitRng rng).2.2.1 (splitRng rng).2.2.2 := by
    intro rng
    let u₁' := (splitRng rng).1.1
    let g₁' := (splitRng rng).1.2.1
    let h₁' := (splitRng rng).1.2.2
    let u₂' := (splitRng rng).2.1
    let g₂' := (splitRng rng).2.2.1
    let h₂' := (splitRng rng).2.2.2
    let W₀ := RealCircuit.initTape x rng.1 rng.2.1 rng.2.2
    let W₁ := runOps offC W₀ (c₁.steps.map (RealOp.remap ρ₁))
    let copyOps := List.ofFn fun i : Fin midDim ↦
      if c₁.outputs i < c₁.totalIn + c₁.steps.length then
        let w := ρ₁ (c₁.outputs i)
        RealOp.selectLe w w w w
      else
        RealOp.const 0
    let W₂ := runOps base₂ W₁ copyOps
    have hW₁_init : ∀ a : ℕ, W₀ (ρ₁ a) = RealCircuit.initTape x u₁' g₁' h₁' a := by
      intro a
      simp only [W₀, RealCircuit.initTape, ρ₁, compRemap₁, u₁', g₁', h₁', splitRng, piAddEquiv,
        haarWireCount_append]
      by_cases h1 : a < inDim
      · have h1' : a < inDim + u₁ := by omega
        simp [h1, h1']
      · by_cases h2 : a < inDim + u₁
        · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
          have h3' : a < inDim + (u₁ + u₂) := by omega
          simp [h3']
        · by_cases h3 : a < inDim + u₁ + n₁
          · simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]
            have ha1 : ¬ a + u₂ < inDim := by omega
            have ha2 : ¬ a + u₂ < inDim + (u₁ + u₂) := by omega
            have ha3 : a + u₂ < inDim + (u₁ + u₂) + (n₁ + n₂) := by omega
            simp only [ha1, ha2, ha3, ↓reduceDIte]
            exact congrArg _ (Fin.ext (by dsimp; omega))
          · by_cases h4 : a < inDim + u₁ + n₁ + haarWireCount h₁
            · simp only [h1, h2, h3, h4, ↓reduceIte, ↓reduceDIte]
              have ha1 : ¬ a + u₂ + n₂ < inDim := by omega
              have ha2 : ¬ a + u₂ + n₂ < inDim + (u₁ + u₂) := by omega
              have ha3 : ¬ a + u₂ + n₂ < inDim + (u₁ + u₂) + (n₁ + n₂) := by omega
              have ha4 : a + u₂ + n₂ <
                  inDim + (u₁ + u₂) + (n₁ + n₂) + (haarWireCount h₁ + haarWireCount h₂) := by
                omega
              simp only [ha1, ha2, ha3, ha4, ↓reduceDIte]
              rw [haarWireAt_append_eq]
              have hlt : a + u₂ + n₂ - (inDim + (u₁ + u₂) + (n₁ + n₂)) < haarWireCount h₁ := by
                omega
              rw [ite_eq_left hlt]
              congr 1; omega
            · simp only [h1, h2, h3, h4, ↓reduceIte, ↓reduceDIte]
              have ha1 : ¬ a - (inDim + u₁ + n₁ + haarWireCount h₁) +
                  (inDim + (u₁ + u₂) + (n₁ + n₂) + (haarWireCount h₁ + haarWireCount h₂)) <
                  inDim := by omega
              have ha2 : ¬ a - (inDim + u₁ + n₁ + haarWireCount h₁) +
                  (inDim + (u₁ + u₂) + (n₁ + n₂) + (haarWireCount h₁ + haarWireCount h₂)) <
                  inDim + (u₁ + u₂) := by omega
              have ha3 : ¬ a - (inDim + u₁ + n₁ + haarWireCount h₁) +
                  (inDim + (u₁ + u₂) + (n₁ + n₂) + (haarWireCount h₁ + haarWireCount h₂)) <
                  inDim + (u₁ + u₂) + (n₁ + n₂) := by omega
              have ha4 : ¬ a - (inDim + u₁ + n₁ + haarWireCount h₁) +
                  (inDim + (u₁ + u₂) + (n₁ + n₂) + (haarWireCount h₁ + haarWireCount h₂)) <
                  inDim + (u₁ + u₂) + (n₁ + n₂) + (haarWireCount h₁ + haarWireCount h₂) := by omega
              simp [ha1, ha2, ha3, ha4]
    have hW₁ : ∀ a : ℕ, W₁ (ρ₁ a) = runOps off₁ (RealCircuit.initTape x u₁' g₁' h₁') c₁.steps a :=
      runOps_map_remap hρ₁ (fun t _ ↦ by
        have h1 : ¬ off₁ + t < inDim + u₁ := by dsimp [off₁]; omega
        have h2 : ¬ off₁ + t < inDim + u₁ + n₁ := by dsimp [off₁]; omega
        have h3 : ¬ off₁ + t < inDim + u₁ + n₁ + haarWireCount h₁ := by dsimp [off₁]; omega
        dsimp only [off₁] at h1 h2 h3
        simp only [ρ₁, compRemap₁, off₁, offC, haarWireCount_append, h1, h2, h3, ↓reduceIte]
        omega) hW₁_init
    have hcopy_eq : ∀ i : Fin midDim, W₂ (base₂ + i.1) = c₁.evalDet x u₁' g₁' h₁' i := by
      have hgen : ∀ (m : ℕ) (hm : m ≤ midDim),
          (∀ j : Fin midDim, j.1 < m →
            runOps base₂ W₁ (copyOps.take m) (base₂ + j.1) = c₁.evalDet x u₁' g₁' h₁' j) ∧
          (∀ k : ℕ, k < base₂ → runOps base₂ W₁ (copyOps.take m) k = W₁ k) ∧
          (∀ k : ℕ, base₂ + m ≤ k → runOps base₂ W₁ (copyOps.take m) k = W₁ k) := by
        intro m
        induction m with
        | zero =>
          intro _
          refine ⟨fun j hj ↦ by omega, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
        | succ m ih =>
          intro hm
          obtain ⟨ihJ, ihLt, ihGe⟩ := ih (by omega)
          have hlen_take : (copyOps.take m).length = m := by
            rw [List.length_take, Nat.min_eq_left (by simp [copyOps]; omega)]
          have htake_succ : copyOps.take (m + 1) = copyOps.take m ++ [copyOps[m]'(by
              simp [copyOps]; omega)] :=
            List.take_succ_eq_append_getElem (by simp [copyOps]; omega)
          have hrun_succ : ∀ k : ℕ,
              runOps base₂ W₁ (copyOps.take (m + 1)) k =
                if k = base₂ + m then
                  (copyOps[m]'(by simp [copyOps]; omega)).eval (runOps base₂ W₁ (copyOps.take m))
                else runOps base₂ W₁ (copyOps.take m) k := fun k ↦ by
            rw [htake_succ, runOps_append, hlen_take, runOps_cons, runOps_nil]
          have heval_m :
              (copyOps[m]'(by simp [copyOps]; omega)).eval (runOps base₂ W₁ (copyOps.take m)) =
                c₁.evalDet x u₁' g₁' h₁' ⟨m, hm⟩ := by
            simp only [copyOps, List.getElem_ofFn]
            split_ifs with hlt
            · simp only [RealOp.eval]
              have hρ_lt : ρ₁ (c₁.outputs ⟨m, hm⟩) < base₂ := by
                simp only [ρ₁, compRemap₁, base₂, offC, RealCircuit.totalIn,
                  haarWireCount_append] at hlt ⊢
                split_ifs <;> omega
              rw [ihLt _ hρ_lt, hW₁]
              dsimp only [RealCircuit.evalDet, off₁, RealCircuit.totalIn]
              exact ite_eq_left le_rfl
            · simp only [RealOp.eval]
              symm
              dsimp only [RealCircuit.evalDet, RealCircuit.totalIn]
              have hge_out : off₁ + c₁.steps.length ≤ c₁.outputs ⟨m, hm⟩ := by
                dsimp only [RealCircuit.totalIn, off₁] at hlt; omega
              rw [runOps_eq_zero_of_ge hge_out]
              dsimp only [RealCircuit.initTape]
              have h1 : ¬ c₁.outputs ⟨m, hm⟩ < inDim := by omega
              have h2 : ¬ c₁.outputs ⟨m, hm⟩ < inDim + u₁ := by omega
              have h3 : ¬ c₁.outputs ⟨m, hm⟩ < inDim + u₁ + n₁ := by omega
              have h4 : ¬ c₁.outputs ⟨m, hm⟩ < inDim + u₁ + n₁ + haarWireCount h₁ := by omega
              simp [h1, h2, h3, h4]
          refine ⟨fun j hj ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
          · rw [hrun_succ]
            by_cases hjm : j.1 = m
            · have hj_eq : j = ⟨m, hm⟩ := Fin.ext hjm
              rw [ite_eq_left (by omega), heval_m, hj_eq]
            · rw [ite_eq_right (by omega)]
              exact ihJ j (by omega)
          · rw [hrun_succ, ite_eq_right (by omega)]
            exact ihLt k hk
          · rw [hrun_succ, ite_eq_right (by omega)]
            exact ihGe k (by omega)
      intro i
      have h := (hgen midDim le_rfl).1 i i.2
      rwa [List.take_of_length_le (by simp [copyOps])] at h
    have hW₂_lt : ∀ k : ℕ, k < base₂ → W₂ k = W₁ k := fun k hk ↦
      runOps_lt hk
    have hW₂_ge : ∀ k : ℕ, base₂ + midDim ≤ k → W₂ k = W₁ k := fun k hk ↦
      runOps_eq_zero_of_ge (by simpa [copyOps] using hk)
    have hW₂_init : ∀ a : ℕ,
        W₂ (ρ₂ a) = RealCircuit.initTape (c₁.evalDet x u₁' g₁' h₁') u₂' g₂' h₂' a := by
      intro a
      dsimp only [RealCircuit.initTape, ρ₂, compRemap₂]
      by_cases h1 : a < midDim
      · simp only [h1, ↓reduceIte, ↓reduceDIte]
        exact hcopy_eq ⟨a, h1⟩
      · by_cases h2 : a < midDim + u₂
        · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
          have hlt_b : inDim + u₁ + (a - midDim) < base₂ := by
            simp only [base₂, offC, haarWireCount_append]; omega
          have hlt_c : inDim + u₁ + (a - midDim) < offC := by
            simp only [offC, haarWireCount_append]; omega
          rw [hW₂_lt _ hlt_b]; dsimp only [W₁]; rw [runOps_lt hlt_c]
          dsimp only [W₀, RealCircuit.initTape, u₂', splitRng, piAddEquiv]
          have ha1 : ¬ inDim + u₁ + (a - midDim) < inDim := by omega
          have ha2 : inDim + u₁ + (a - midDim) < inDim + (u₁ + u₂) := by omega
          simp only [ha1, ha2, ↓reduceDIte]
          exact congrArg _ (Fin.ext (by dsimp; omega))
        · by_cases h3 : a < midDim + u₂ + n₂
          · simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]
            have hlt_b : inDim + u₁ + u₂ + n₁ + (a - (midDim + u₂)) < base₂ := by
              simp only [base₂, offC, haarWireCount_append]; omega
            have hlt_c : inDim + u₁ + u₂ + n₁ + (a - (midDim + u₂)) < offC := by
              simp only [offC, haarWireCount_append]; omega
            rw [hW₂_lt _ hlt_b]; dsimp only [W₁]; rw [runOps_lt hlt_c]
            dsimp only [W₀, RealCircuit.initTape, g₂', splitRng, piAddEquiv]
            have ha1 : ¬ inDim + u₁ + u₂ + n₁ + (a - (midDim + u₂)) < inDim := by omega
            have ha2 : ¬ inDim + u₁ + u₂ + n₁ + (a - (midDim + u₂)) < inDim + (u₁ + u₂) := by
              omega
            have ha3 : inDim + u₁ + u₂ + n₁ + (a - (midDim + u₂)) <
                inDim + (u₁ + u₂) + (n₁ + n₂) := by omega
            simp only [ha1, ha2, ha3, ↓reduceDIte]
            exact congrArg _ (Fin.ext (by dsimp; omega))
          · by_cases h4 : a < midDim + u₂ + n₂ + haarWireCount h₂
            · simp only [h1, h2, h3, h4, ↓reduceIte, ↓reduceDIte]
              have hlt_b :
                  inDim + u₁ + u₂ + n₁ + n₂ + haarWireCount h₁ +
                    (a - (midDim + u₂ + n₂)) < base₂ := by
                simp only [base₂, offC, haarWireCount_append]; omega
              have hlt_c :
                  inDim + u₁ + u₂ + n₁ + n₂ + haarWireCount h₁ +
                    (a - (midDim + u₂ + n₂)) < offC := by
                simp only [offC, haarWireCount_append]; omega
              rw [hW₂_lt _ hlt_b]; dsimp only [W₁]; rw [runOps_lt hlt_c]
              dsimp only [W₀, RealCircuit.initTape, h₂', splitRng]
              have ha1 : ¬ inDim + u₁ + u₂ + n₁ + n₂ + haarWireCount h₁ +
                  (a - (midDim + u₂ + n₂)) < inDim := by omega
              have ha2 : ¬ inDim + u₁ + u₂ + n₁ + n₂ + haarWireCount h₁ +
                  (a - (midDim + u₂ + n₂)) < inDim + (u₁ + u₂) := by omega
              have ha3 : ¬ inDim + u₁ + u₂ + n₁ + n₂ + haarWireCount h₁ +
                  (a - (midDim + u₂ + n₂)) < inDim + (u₁ + u₂) + (n₁ + n₂) := by omega
              have ha4 : inDim + u₁ + u₂ + n₁ + n₂ + haarWireCount h₁ +
                  (a - (midDim + u₂ + n₂)) <
                  inDim + (u₁ + u₂) + (n₁ + n₂) + haarWireCount (h₁ ++ h₂) := by
                rw [haarWireCount_append]; omega
              simp only [ha1, ha2, ha3, ha4, ↓reduceDIte]
              rw [haarWireAt_append_eq]
              have hnot : ¬ (inDim + u₁ + u₂ + n₁ + n₂ + haarWireCount h₁ +
                  (a - (midDim + u₂ + n₂)) - (inDim + (u₁ + u₂) + (n₁ + n₂)) <
                  haarWireCount h₁) := by omega
              rw [ite_eq_right hnot]
              congr 1; omega
            · simp only [h1, h2, h3, h4, ↓reduceIte, ↓reduceDIte]
              have hge_b : base₂ + midDim ≤
                  base₂ + midDim + (a - (midDim + u₂ + n₂ + haarWireCount h₂)) := by omega
              have hge_c : offC + c₁.steps.length ≤
                  base₂ + midDim + (a - (midDim + u₂ + n₂ + haarWireCount h₂)) := by
                dsimp [base₂]; omega
              rw [hW₂_ge _ hge_b]; dsimp only [W₁]; rw [runOps_eq_zero_of_ge (by simpa using hge_c)]
              dsimp only [W₀, RealCircuit.initTape]
              have ha1 : ¬ base₂ + midDim + (a - (midDim + u₂ + n₂ + haarWireCount h₂)) <
                  inDim := by simp only [base₂, offC, haarWireCount_append]; omega
              have ha2 : ¬ base₂ + midDim + (a - (midDim + u₂ + n₂ + haarWireCount h₂)) <
                  inDim + (u₁ + u₂) := by simp only [base₂, offC, haarWireCount_append]; omega
              have ha3 : ¬ base₂ + midDim + (a - (midDim + u₂ + n₂ + haarWireCount h₂)) <
                  inDim + (u₁ + u₂) + (n₁ + n₂) := by
                simp only [base₂, offC, haarWireCount_append]; omega
              have ha4 : ¬ base₂ + midDim + (a - (midDim + u₂ + n₂ + haarWireCount h₂)) <
                  inDim + (u₁ + u₂) + (n₁ + n₂) + (haarWireCount h₁ + haarWireCount h₂) := by
                simp only [base₂, offC, haarWireCount_append]; omega
              simp [ha1, ha2, ha3, ha4]
    have hW₃ : ∀ a : ℕ,
        runOps (base₂ + midDim) W₂ (c₂.steps.map (RealOp.remap ρ₂)) (ρ₂ a) =
          runOps off₂ (RealCircuit.initTape (c₁.evalDet x u₁' g₁' h₁') u₂' g₂' h₂') c₂.steps a :=
      runOps_map_remap hρ₂ (fun t _ ↦ by
        have h1 : ¬ off₂ + t < midDim := by dsimp [off₂]; omega
        have h2 : ¬ off₂ + t < midDim + u₂ := by dsimp [off₂]; omega
        have h3 : ¬ off₂ + t < midDim + u₂ + n₂ := by dsimp [off₂]; omega
        have h4 : ¬ off₂ + t < midDim + u₂ + n₂ + haarWireCount h₂ := by dsimp [off₂]; omega
        dsimp only [off₂] at h1 h2 h3 h4
        simp only [ρ₂, compRemap₂, off₂, h1, h2, h3, h4, ↓reduceIte]
        omega) hW₂_init
    funext i
    change runOps offC W₀
        (c₁.steps.map (RealOp.remap ρ₁) ++ copyOps ++ c₂.steps.map (RealOp.remap ρ₂))
        (ρ₂ (c₂.outputs i)) = _
    rw [runOps_append, runOps_append, List.length_append, List.length_map, ← Nat.add_assoc]
    change runOps (base₂ + copyOps.length) W₂ (c₂.steps.map (RealOp.remap ρ₂))
        (ρ₂ (c₂.outputs i)) = _
    rw [show copyOps.length = midDim by simp [copyOps], hW₃ (c₂.outputs i)]
    rfl
  rw [RealCircuit.toKernel_apply, ProbabilityTheory.Kernel.comp_apply,
    RealCircuit.toKernel_apply]
  have hmeas₁ : Measurable fun r₁ : (Fin u₁ → ℝ) × (Fin n₁ → ℝ) × HaarTape h₁ ↦
      c₁.evalDet x r₁.1 r₁.2.1 r₁.2.2 :=
    (measurable_evalDet c₁).comp (measurable_const.prodMk measurable_id)
  have hmeas₂ : Measurable fun p : ((Fin u₁ → ℝ) × (Fin n₁ → ℝ) × HaarTape h₁) ×
      ((Fin u₂ → ℝ) × (Fin n₂ → ℝ) × HaarTape h₂) ↦
      c₂.evalDet (c₁.evalDet x p.1.1 p.1.2.1 p.1.2.2) p.2.1 p.2.2.1 p.2.2.2 :=
    (measurable_evalDet c₂).comp ((hmeas₁.comp measurable_fst).prodMk measurable_snd)
  have hbind :
      ((RealCircuit.randMeasure u₁ n₁ h₁).map
          (fun r₁ ↦ c₁.evalDet x r₁.1 r₁.2.1 r₁.2.2)).bind c₂.toKernel =
        ((RealCircuit.randMeasure u₁ n₁ h₁).prod (RealCircuit.randMeasure u₂ n₂ h₂)).map
          fun p ↦ c₂.evalDet (c₁.evalDet x p.1.1 p.1.2.1 p.1.2.2) p.2.1 p.2.2.1 p.2.2.2 := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.bind_apply hs c₂.toKernel.measurable.aemeasurable,
      Measure.map_apply hmeas₂ hs,
      lintegral_map (c₂.toKernel.measurable_coe hs) hmeas₁,
      Measure.prod_apply (hs.preimage hmeas₂)]
    refine lintegral_congr fun r₁ ↦ ?_
    have hm_r₁ : Measurable fun rng : (Fin u₂ → ℝ) × (Fin n₂ → ℝ) × HaarTape h₂ ↦
        c₂.evalDet (c₁.evalDet x r₁.1 r₁.2.1 r₁.2.2) rng.1 rng.2.1 rng.2.2 :=
      (measurable_evalDet c₂).comp (measurable_const.prodMk measurable_id)
    rw [RealCircuit.toKernel_apply, Measure.map_apply hm_r₁ hs]
    rfl
  rw [hbind, ← hsplit_mp.map_eq, Measure.map_map hmeas₂ hsplit_mp.measurable]
  congr 1
  funext rng
  exact heval rng

end Papers.arxiv_2510_07250
