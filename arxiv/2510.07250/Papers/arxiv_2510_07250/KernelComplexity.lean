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

public import Papers.arxiv_2510_07250.RealRAM
public import Papers.arxiv_2510_07250.SubmatrixReduction

/-!
# Real-RAM Circuit Combinators and Rejection-Sampling Realization (`arXiv:2510.07250`)

Constructive `RealCircuit` combinators and finite-horizon rejection-sampling realization for
Lou, Bresler, and Pananjady (`arXiv:2510.07250`):

## Main definitions

- `RealCircuit.const`, `RealCircuit.id`, `RealCircuit.evalDet1`, `RealCircuit.evalDet2`,
  `RealCircuit.fanOut`, `RealCircuit.absLePiecewise`: elementary deterministic, branching, and
  piecewise truncation circuits.
- `RealCircuit.consParallel`, `RealCircuit.replicate`: independent parallel composition and
  `m`-fold replication realizing `piKernelFin`.
- `rejStepCircuit`, `rejCircuit`: finite-horizon rejection-sampling circuit realizing `rejKernel`
  with cost `T * (cProp.cost + cDens.cost + cS.cost + 20) + 1`.

## Main results

- `RealCircuit.toKernel_replicate`: exact Markov-kernel equality with `piKernelFin`.
- `toScalarKernel_rejCircuit`: exact Markov-kernel equality with `rejKernel`.
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib Polynomial ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal Matrix NNReal Nat Topology

namespace Papers.arxiv_2510_07250

/-! ### Elementary deterministic, fan-out, and piecewise circuits -/

/-- Deterministic `RealCircuit` outputting a constant vector `v : Fin outDim → ℝ`. -/
def RealCircuit.const (inDim outDim : ℕ) (v : Fin outDim → ℝ) :
    RealCircuit inDim 0 0 [] outDim where
  steps := List.ofFn fun i : Fin outDim ↦ RealOp.const (v i)
  outputs := fun i ↦ inDim + i.1

theorem RealCircuit.cost_const (inDim outDim : ℕ) (v : Fin outDim → ℝ) :
    (RealCircuit.const inDim outDim v).cost = outDim := by
  simp [RealCircuit.cost_eq, RealCircuit.const]

theorem RealCircuit.evalDet_const (inDim outDim : ℕ) (v : Fin outDim → ℝ)
    (x : Fin inDim → ℝ) (u g : Fin 0 → ℝ) (h : HaarTape []) :
    (RealCircuit.const inDim outDim v).evalDet x u g h = v := by
  let ops := List.ofFn fun i : Fin outDim ↦ RealOp.const (v i)
  have hgen : ∀ (m : ℕ) (hm : m ≤ outDim) (i : Fin outDim), i.1 < m →
      runOps inDim (RealCircuit.initTape x u g h) (ops.take m) (inDim + i.1) = v i := by
    intro m
    induction m with
    | zero => intro _ _ hi; omega
    | succ m ih =>
      intro hm i hi
      have hlen : (ops.take m).length = m := by
        rw [List.length_take, Nat.min_eq_left (by simp [ops]; omega)]
      have htake : ops.take (m + 1) = ops.take m ++ [ops[m]'(by simp [ops]; omega)] :=
        List.take_succ_eq_append_getElem (by simp [ops]; omega)
      rw [htake, runOps_append, hlen, runOps_cons, runOps_nil]
      by_cases him : i.1 = m
      · rw [ite_eq_left (by omega)]
        simp only [ops, List.getElem_ofFn]
        exact congrArg v (Fin.ext him.symm)
      · rw [ite_eq_right (by omega)]
        exact ih (by omega) i (by omega)
  funext i
  have h0 := hgen outDim le_rfl i i.2
  rw [List.take_of_length_le (by simp [ops])] at h0
  exact h0

theorem RealCircuit.toKernel_const (inDim outDim : ℕ) (v : Fin outDim → ℝ)
    (x : Fin inDim → ℝ) :
    (RealCircuit.const inDim outDim v).toKernel x = Measure.dirac v := by
  rw [RealCircuit.toKernel_det, RealCircuit.evalDet_const]

theorem RealCircuit.toScalarKernel_const (y₀ : ℝ) :
    (RealCircuit.const 1 1 (fun _ ↦ y₀)).toScalarKernel =
      ProbabilityTheory.Kernel.const ℝ (Measure.dirac y₀) := by
  ext1 x
  rw [RealCircuit.toScalarKernel_det, RealCircuit.evalDet_const,
    ProbabilityTheory.Kernel.const_apply]

/-- Identity `RealCircuit` forwarding `d` real inputs with zero cost. -/
def RealCircuit.id (d : ℕ) : RealCircuit d 0 0 [] d where
  steps := []
  outputs := fun i ↦ i.1

theorem RealCircuit.cost_id (d : ℕ) : (RealCircuit.id d).cost = 0 := by
  simp [RealCircuit.cost_eq, RealCircuit.id]

theorem RealCircuit.toKernel_id (d : ℕ) :
    (RealCircuit.id d).toKernel = ProbabilityTheory.Kernel.id := by
  ext1 x
  rw [RealCircuit.toKernel_det, ProbabilityTheory.Kernel.id_apply]
  congr 1
  funext i
  simp [RealCircuit.evalDet_eq, RealCircuit.id, RealCircuit.totalIn_eq, RealCircuit.initTape_eq,
    i.2]

/-- Evaluate a deterministic `RealCircuit 1 0 0 [] 1` on a single scalar input `x`. -/
def RealCircuit.evalDet1 (c : RealCircuit 1 0 0 [] 1) (x : ℝ) : ℝ :=
  c.evalDet (fun _ ↦ x) Fin.elim0 Fin.elim0 (fun i ↦ Fin.elim0 i) 0

theorem RealCircuit.evalDet1_eq (c : RealCircuit 1 0 0 [] 1) (x : ℝ) :
    c.evalDet1 x = c.evalDet (fun _ ↦ x) Fin.elim0 Fin.elim0 (fun i ↦ Fin.elim0 i) 0 := by
  unfold RealCircuit.evalDet1; rfl

/-- Evaluate a deterministic `RealCircuit 2 0 0 [] 1` on scalar inputs `(x, y)`. -/
def RealCircuit.evalDet2 (c : RealCircuit 2 0 0 [] 1) (x y : ℝ) : ℝ :=
  c.evalDet (fun i ↦ if i.1 = 0 then x else y) Fin.elim0 Fin.elim0 (fun i ↦ Fin.elim0 i) 0

theorem RealCircuit.evalDet2_eq (c : RealCircuit 2 0 0 [] 1) (x y : ℝ) :
    c.evalDet2 x y =
      c.evalDet (fun i ↦ if i.1 = 0 then x else y) Fin.elim0 Fin.elim0
        (fun i ↦ Fin.elim0 i) 0 := by
  unfold RealCircuit.evalDet2; rfl

theorem RealCircuit.measurable_evalDet1 (c : RealCircuit 1 0 0 [] 1) :
    Measurable c.evalDet1 := by
  have harg : Measurable fun x : ℝ ↦
      ((fun _ : Fin 1 ↦ x), ((Fin.elim0 : Fin 0 → ℝ), (Fin.elim0 : Fin 0 → ℝ),
        (fun i ↦ Fin.elim0 i : HaarTape []))) :=
    (measurable_pi_iff.mpr fun _ ↦ measurable_id).prodMk measurable_const
  convert (measurable_pi_apply (0 : Fin 1)).comp ((measurable_evalDet c).comp harg) using 1
  funext x
  exact c.evalDet1_eq x

theorem RealCircuit.measurable_evalDet2 (c : RealCircuit 2 0 0 [] 1) :
    Measurable (Function.uncurry fun y x ↦ c.evalDet2 x y) := by
  have harg : Measurable fun p : ℝ × ℝ ↦
      ((fun i : Fin 2 ↦ if i.1 = 0 then p.2 else p.1),
        ((Fin.elim0 : Fin 0 → ℝ), (Fin.elim0 : Fin 0 → ℝ),
          (fun i ↦ Fin.elim0 i : HaarTape []))) :=
    (measurable_pi_iff.mpr fun i ↦ by
      by_cases hi : i.1 = 0
      · simp only [hi, ↓reduceIte]; exact measurable_snd
      · simp only [hi, ↓reduceIte]; exact measurable_fst).prodMk measurable_const
  convert (measurable_pi_apply (0 : Fin 1)).comp ((measurable_evalDet c).comp harg) using 1
  funext p
  exact c.evalDet2_eq p.2 p.1

/-- Safe output wire of `c` after appending `RealOp.const 0` at `c.totalIn + c.steps.length`. -/
private def safeOutWire {inDim u n o : ℕ} {h : List ℕ}
    (c : RealCircuit inDim u n h o) (i : Fin o) : ℕ :=
  if c.outputs i < c.totalIn + c.steps.length then c.outputs i else c.totalIn + c.steps.length

private lemma evalDet_safeOutWire {inDim u n o : ℕ} {h : List ℕ}
    (c : RealCircuit inDim u n h o) (x : Fin inDim → ℝ) (uT : Fin u → ℝ) (gT : Fin n → ℝ)
    (hT : HaarTape h) (i : Fin o) :
    runOps c.totalIn (RealCircuit.initTape x uT gT hT) (c.steps ++ [RealOp.const 0])
      (safeOutWire c i) = c.evalDet x uT gT hT i := by
  rw [runOps_append, runOps_cons, runOps_nil]
  simp only [safeOutWire, RealCircuit.evalDet_eq]
  by_cases hlt : c.outputs i < c.totalIn + c.steps.length
  · simp only [hlt, ↓reduceIte, hlt.ne]
  · simp only [hlt, ↓reduceIte, RealOp.eval_const]
    rw [runOps_eq_zero_of_ge (by omega)]
    simp only [RealCircuit.initTape_eq, RealCircuit.totalIn_eq] at hlt ⊢
    have h1 : ¬ c.outputs i < inDim := by omega
    have h2 : ¬ c.outputs i < inDim + u := by omega
    have h3 : ¬ c.outputs i < inDim + u + n := by omega
    have h4 : ¬ c.outputs i < inDim + u + n + haarWireCount h := by omega
    simp [h1, h2, h3, h4]

/-- Pair input `x` with output of `c : RealCircuit 1 u n [] 1` into `Fin 2 → ℝ`. -/
def RealCircuit.fanOut {u n : ℕ} (c : RealCircuit 1 u n [] 1) :
    RealCircuit 1 u n [] 2 where
  steps := c.steps ++ [RealOp.const 0]
  outputs := fun i ↦ if i.1 = 0 then 0 else safeOutWire c 0

theorem RealCircuit.cost_fanOut {u n : ℕ} (c : RealCircuit 1 u n [] 1) :
    c.fanOut.cost = c.cost + 1 := by
  simp [RealCircuit.cost_eq, RealCircuit.fanOut]; omega

theorem RealCircuit.toKernel_fanOut {u n : ℕ} (c : RealCircuit 1 u n [] 1)
    (x : Fin 1 → ℝ) :
    c.fanOut.toKernel x =
      (c.toScalarKernel (x 0)).map fun y i ↦ if i.1 = 0 then x 0 else y := by
  have hm : Measurable fun y : ℝ ↦ (fun i : Fin 2 ↦ if i.1 = 0 then x 0 else y) :=
    measurable_pi_iff.mpr fun i ↦ by
      by_cases hi : i.1 = 0
      · simp only [hi, ↓reduceIte]; exact measurable_const
      · simp only [hi, ↓reduceIte]; exact measurable_id
  have hmr : Measurable fun rng : (Fin u → ℝ) × (Fin n → ℝ) × HaarTape [] ↦
      c.evalDet (fun _ ↦ x 0) rng.1 rng.2.1 rng.2.2 0 :=
    (measurable_pi_apply 0).comp
      ((measurable_evalDet c).comp (measurable_const.prodMk measurable_id))
  rw [RealCircuit.toKernel_apply, RealCircuit.toScalarKernel_apply, Measure.map_map hm hmr]
  congr 1
  funext rng
  funext i
  simp only [Function.comp_apply, RealCircuit.evalDet_eq, RealCircuit.fanOut]
  by_cases hi : i.1 = 0
  · simp only [hi, ↓reduceIte]
    have hlt : 0 < c.totalIn := by simp only [RealCircuit.totalIn_eq]; omega
    change runOps c.totalIn (RealCircuit.initTape x rng.1 rng.2.1 rng.2.2)
      (c.steps ++ [RealOp.const 0]) 0 = x 0
    rw [runOps_lt hlt]
    simp [RealCircuit.initTape_eq]
  · simp only [hi, ↓reduceIte]
    have hx : x = fun _ ↦ x 0 := funext fun j ↦ by fin_cases j; rfl
    rw [← hx]
    exact evalDet_safeOutWire c x rng.1 rng.2.1 rng.2.2 0

/-- Piecewise truncation circuit: runs `cIn` if `|x| ≤ τ` and outputs `y₀` otherwise. -/
def RealCircuit.absLePiecewise {u n : ℕ} {h : List ℕ}
    (τ : ℝ) (cIn : RealCircuit 1 u n h 1) (y₀ : ℝ) : RealCircuit 1 u n h 1 :=
  let off := cIn.totalIn + cIn.steps.length
  let wOut := if cIn.outputs 0 < off then cIn.outputs 0 else off + 2
  { steps := cIn.steps ++
      [RealOp.abs 0, RealOp.const τ, RealOp.const 0, RealOp.const y₀,
       RealOp.selectLe off (off + 1) wOut (off + 3)]
    outputs := fun _ ↦ off + 4 }

theorem RealCircuit.cost_absLePiecewise {u n : ℕ} {h : List ℕ}
    (τ : ℝ) (cIn : RealCircuit 1 u n h 1) (y₀ : ℝ) :
    (cIn.absLePiecewise τ y₀).cost = cIn.cost + 5 := by
  simp [RealCircuit.cost_eq, RealCircuit.absLePiecewise]; omega

theorem RealCircuit.toScalarKernel_absLePiecewise {u n : ℕ} {h : List ℕ}
    (τ : ℝ) (cIn : RealCircuit 1 u n h 1) (y₀ : ℝ) :
    (cIn.absLePiecewise τ y₀).toScalarKernel =
      ProbabilityTheory.Kernel.piecewise (s := Set.Icc (-τ) τ) measurableSet_Icc
        cIn.toScalarKernel (ProbabilityTheory.Kernel.const ℝ (Measure.dirac y₀)) := by
  ext1 x
  rw [RealCircuit.toScalarKernel_apply, ProbabilityTheory.Kernel.piecewise_apply,
    ProbabilityTheory.Kernel.const_apply]
  have heval : ∀ rng : (Fin u → ℝ) × (Fin n → ℝ) × HaarTape h,
      (cIn.absLePiecewise τ y₀).evalDet (fun _ ↦ x) rng.1 rng.2.1 rng.2.2 0 =
        if x ∈ Set.Icc (-τ) τ then
          cIn.evalDet (fun _ ↦ x) rng.1 rng.2.1 rng.2.2 0
        else y₀ := by
    intro rng
    set off := cIn.totalIn + cIn.steps.length
    set W₁ := runOps cIn.totalIn (RealCircuit.initTape (fun _ : Fin 1 ↦ x) rng.1 rng.2.1 rng.2.2)
      cIn.steps
    have h0 : W₁ 0 = x := by
      dsimp only [W₁]
      rw [runOps_lt (by simp only [RealCircuit.totalIn_eq]; omega), RealCircuit.initTape_eq]
      simp
    change runOps cIn.totalIn (RealCircuit.initTape (fun _ : Fin 1 ↦ x) rng.1 rng.2.1 rng.2.2)
      (cIn.steps ++ [RealOp.abs 0, RealOp.const τ, RealOp.const 0, RealOp.const y₀,
        RealOp.selectLe off (off + 1)
          (if cIn.outputs 0 < off then cIn.outputs 0 else off + 2) (off + 3)])
      (off + 4) = _
    rw [runOps_append]
    change runOps off W₁ [RealOp.abs 0, RealOp.const τ, RealOp.const 0, RealOp.const y₀,
      RealOp.selectLe off (off + 1)
        (if cIn.outputs 0 < off then cIn.outputs 0 else off + 2) (off + 3)] (off + 4) = _
    simp only [runOps_cons, runOps_nil, RealOp.eval_const, RealOp.eval_abs, RealOp.eval_selectLe,
      Nat.add_assoc, Nat.reduceAdd, Nat.add_left_cancel_iff, Nat.reduceEqDiff,
      show ¬ (off = off + 1) by omega, show ¬ (off = off + 2) by omega,
      show ¬ (off = off + 3) by omega,
      ↓reduceIte, h0, Set.mem_Icc, ← abs_le]
    by_cases hx : |x| ≤ τ
    · simp only [hx, ↓reduceIte]
      by_cases hlt : cIn.outputs 0 < off
      · have hne0 : cIn.outputs 0 ≠ off := by omega
        have hne1 : ∀ k : ℕ, cIn.outputs 0 ≠ off + k := fun k ↦ by omega
        simp only [hlt, hne0, hne1, ↓reduceIte, RealCircuit.evalDet_eq, W₁]
      · simp only [hlt, ↓reduceIte, Nat.add_left_cancel_iff, Nat.reduceEqDiff,
          RealCircuit.evalDet_eq]
        rw [runOps_eq_zero_of_ge (by omega)]
        simp only [RealCircuit.initTape_eq, RealCircuit.totalIn_eq, off] at hlt ⊢
        have h1 : ¬ cIn.outputs 0 < 1 := by omega
        have h2 : ¬ cIn.outputs 0 < 1 + u := by omega
        have h3 : ¬ cIn.outputs 0 < 1 + u + n := by omega
        have h4 : ¬ cIn.outputs 0 < 1 + u + n + haarWireCount h := by omega
        simp [h1, h2, h3, h4]
    · simp [hx]
  simp_rw [heval]
  by_cases hx : x ∈ Set.Icc (-τ) τ
  · simp only [hx, ↓reduceIte]
    rw [RealCircuit.toScalarKernel_apply]
  · simp only [hx, ↓reduceIte, Measure.map_const, measure_univ, one_smul]

/-! ### Parallel replication realizing `piKernelFin` -/

private def consRemap₁ (m u₁ u₂ n₁ n₂ : ℕ) (k : ℕ) : ℕ :=
  let off₁ := 1 + u₁ + n₁
  let offC := (m + 1) + (u₁ + u₂) + (n₁ + n₂)
  if k < 1 then 0
  else if k < 1 + u₁ then m + k
  else if k < off₁ then m + u₂ + k
  else k - off₁ + offC

private def consRemap₂ (m u₁ u₂ n₁ n₂ len₁ : ℕ) (k : ℕ) : ℕ :=
  let off₂ := m + u₂ + n₂
  let offC := (m + 1) + (u₁ + u₂) + (n₁ + n₂)
  if k < m then k + 1
  else if k < m + u₂ then 1 + u₁ + k
  else if k < off₂ then 1 + u₁ + n₁ + k
  else k - off₂ + offC + len₁

private lemma injective_consRemap₁ (m u₁ u₂ n₁ n₂ : ℕ) :
    Function.Injective (consRemap₁ m u₁ u₂ n₁ n₂) := by
  intro a b hab
  dsimp only [consRemap₁] at hab
  split_ifs at hab <;> omega

private lemma injective_consRemap₂ (m u₁ u₂ n₁ n₂ len₁ : ℕ) :
    Function.Injective (consRemap₂ m u₁ u₂ n₁ n₂ len₁) := by
  intro a b hab
  dsimp only [consRemap₂] at hab
  split_ifs at hab <;> omega

/-- Parallel composition of a scalar circuit `c₁` on coordinate `0` and an `m`-dimensional circuit
`c₂` on coordinates `1 .. m`. -/
def RealCircuit.consParallel {m u₁ n₁ u₂ n₂ : ℕ}
    (c₁ : RealCircuit 1 u₁ n₁ [] 1) (c₂ : RealCircuit m u₂ n₂ [] m) :
    RealCircuit (m + 1) (u₁ + u₂) (n₁ + n₂) [] (m + 1) :=
  let offC := (m + 1) + (u₁ + u₂) + (n₁ + n₂)
  let ρ₁ := consRemap₁ m u₁ u₂ n₁ n₂
  let ρ₂ := consRemap₂ m u₁ u₂ n₁ n₂ c₁.steps.length
  let wZero := offC + c₁.steps.length + c₂.steps.length
  { steps := c₁.steps.map (RealOp.remap ρ₁) ++ c₂.steps.map (RealOp.remap ρ₂) ++
      [RealOp.const 0]
    outputs := fun i ↦
      if h0 : i.1 = 0 then
        if c₁.outputs 0 < c₁.totalIn + c₁.steps.length then ρ₁ (c₁.outputs 0) else wZero
      else
        let j : Fin m := ⟨i.1 - 1, by omega⟩
        if c₂.outputs j < c₂.totalIn + c₂.steps.length then ρ₂ (c₂.outputs j) else wZero }

theorem RealCircuit.cost_consParallel {m u₁ n₁ u₂ n₂ : ℕ}
    (c₁ : RealCircuit 1 u₁ n₁ [] 1) (c₂ : RealCircuit m u₂ n₂ [] m) :
    (c₁.consParallel c₂).cost = c₁.cost + c₂.cost + 1 := by
  simp only [RealCircuit.cost_eq, RealCircuit.consParallel, List.length_append, List.length_map,
    List.length_singleton, haarCost_nil]
  omega

theorem RealCircuit.toKernel_consParallel {m u₁ n₁ u₂ n₂ : ℕ}
    (c₁ : RealCircuit 1 u₁ n₁ [] 1) (c₂ : RealCircuit m u₂ n₂ [] m) :
    (c₁.consParallel c₂).toKernel =
      (((c₁.toScalarKernel.comap (fun x : Fin (m + 1) → ℝ ↦ x 0) (measurable_pi_apply 0)) ×ₖ
        (c₂.toKernel.comap (fun x i ↦ x i.succ)
          (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.succ))).map
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm) := by
  ext1 x
  let ρ₁ := consRemap₁ m u₁ u₂ n₁ n₂
  let ρ₂ := consRemap₂ m u₁ u₂ n₁ n₂ c₁.steps.length
  let off₁ := 1 + u₁ + n₁
  let off₂ := m + u₂ + n₂
  let offC := (m + 1) + (u₁ + u₂) + (n₁ + n₂)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  let splitRng : ((Fin (u₁ + u₂) → ℝ) × (Fin (n₁ + n₂) → ℝ) × HaarTape []) →
      ((Fin u₁ → ℝ) × (Fin n₁ → ℝ) × HaarTape []) ×
      ((Fin u₂ → ℝ) × (Fin n₂ → ℝ) × HaarTape []) := fun rng ↦
    let u := piAddEquiv ℝ u₁ u₂ rng.1
    let g := piAddEquiv ℝ n₁ n₂ rng.2.1
    ((u.1, g.1, (fun i ↦ Fin.elim0 i)), (u.2, g.2, (fun i ↦ Fin.elim0 i)))
  have hsplit_mp : MeasurePreserving splitRng
      (RealCircuit.randMeasure (u₁ + u₂) (n₁ + n₂) [])
      ((RealCircuit.randMeasure u₁ n₁ []).prod (RealCircuit.randMeasure u₂ n₂ [])) := by
    have mpU := measurePreserving_piAddEquiv (TauCeti.Probability.uniformMeasure (0 : ℝ) 1) u₁ u₂
    have mpN := measurePreserving_piAddEquiv (ProbabilityTheory.gaussianReal (0 : ℝ) 1) n₁ n₂
    have mpH := measurePreserving_haarTapeAppendEquiv [] []
    have mpAll := mpU.prod (mpN.prod mpH)
    have mpNH := measurePreserving_prod_four
      (Measure.pi fun _ : Fin n₁ ↦ ProbabilityTheory.gaussianReal (0 : ℝ) 1)
      (Measure.pi fun _ : Fin n₂ ↦ ProbabilityTheory.gaussianReal (0 : ℝ) 1)
      (haarTapeMeasure []) (haarTapeMeasure [])
    have mpOuter := measurePreserving_prod_four
      (Measure.pi fun _ : Fin u₁ ↦ TauCeti.Probability.uniformMeasure (0 : ℝ) 1)
      (Measure.pi fun _ : Fin u₂ ↦ TauCeti.Probability.uniformMeasure (0 : ℝ) 1)
      ((Measure.pi fun _ : Fin n₁ ↦ ProbabilityTheory.gaussianReal (0 : ℝ) 1).prod
        (haarTapeMeasure []))
      ((Measure.pi fun _ : Fin n₂ ↦ ProbabilityTheory.gaussianReal (0 : ℝ) 1).prod
        (haarTapeMeasure []))
    have heq : splitRng =
        (fun q : ((Fin u₁ → ℝ) × (Fin u₂ → ℝ)) ×
            (((Fin n₁ → ℝ) × HaarTape []) × ((Fin n₂ → ℝ) × HaarTape [])) ↦
          ((q.1.1, q.2.1), (q.1.2, q.2.2))) ∘
        (Prod.map _root_.id fun q : ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) ×
            (HaarTape [] × HaarTape []) ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))) ∘
        (Prod.map ⇑(piAddEquiv ℝ u₁ u₂) (Prod.map ⇑(piAddEquiv ℝ n₁ n₂)
          ⇑(haarTapeAppendEquiv [] []))) := by
      funext rng
      simp only [splitRng, Function.comp_apply, Prod.map]
      exact Prod.ext (Prod.ext rfl (Prod.ext rfl (funext fun i ↦ Fin.elim0 i)))
        (Prod.ext rfl (Prod.ext rfl (funext fun i ↦ Fin.elim0 i)))
    rw [heq]
    exact mpOuter.comp (((MeasurePreserving.id _).prod mpNH).comp mpAll)
  have heval : ∀ rng : (Fin (u₁ + u₂) → ℝ) × (Fin (n₁ + n₂) → ℝ) × HaarTape [],
      (c₁.consParallel c₂).evalDet x rng.1 rng.2.1 rng.2.2 =
        e.symm (c₁.evalDet (fun _ ↦ x 0) (splitRng rng).1.1 (splitRng rng).1.2.1
            (fun i ↦ Fin.elim0 i) 0,
          c₂.evalDet (fun j ↦ x j.succ) (splitRng rng).2.1 (splitRng rng).2.2.1
            (fun i ↦ Fin.elim0 i)) := by
    intro rng
    let u₁' := (splitRng rng).1.1; let g₁' := (splitRng rng).1.2.1
    let u₂' := (splitRng rng).2.1; let g₂' := (splitRng rng).2.2.1
    let W₀ := RealCircuit.initTape x rng.1 rng.2.1 rng.2.2
    let W₁ := runOps offC W₀ (c₁.steps.map (RealOp.remap ρ₁))
    let W₂ := runOps (offC + c₁.steps.length) W₁ (c₂.steps.map (RealOp.remap ρ₂))
    let wZero := offC + c₁.steps.length + c₂.steps.length
    have hW₁_init : ∀ a : ℕ, W₀ (ρ₁ a) =
      RealCircuit.initTape (fun _ : Fin 1 ↦ x 0) u₁' g₁'
        (fun i ↦ Fin.elim0 i : HaarTape []) a := by
      intro a
      simp only [W₀, RealCircuit.initTape_eq, ρ₁, consRemap₁, u₁', g₁', splitRng, piAddEquiv_apply,
        haarWireCount_nil, add_zero]
      by_cases h1 : a < 1
      · simp only [h1, ↓reduceIte, ↓reduceDIte]
        have ha : a = 0 := by omega
        subst ha; simp
      · by_cases h2 : a < 1 + u₁
        · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
          have ha1 : ¬ m + a < m + 1 := by omega
          have ha2 : m + a < m + 1 + (u₁ + u₂) := by omega
          simp only [ha1, ha2, ↓reduceDIte]
          exact congrArg _ (Fin.ext (by dsimp; omega))
        · by_cases h3 : a < 1 + u₁ + n₁
          · simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]
            have ha1 : ¬ m + u₂ + a < m + 1 := by omega
            have ha2 : ¬ m + u₂ + a < m + 1 + (u₁ + u₂) := by omega
            have ha3 : m + u₂ + a < m + 1 + (u₁ + u₂) + (n₁ + n₂) := by omega
            simp only [ha1, ha2, ha3, ↓reduceDIte]
            exact congrArg _ (Fin.ext (by dsimp; omega))
          · simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]
            have ha1 : ¬ a - (1 + u₁ + n₁) + (m + 1 + (u₁ + u₂) + (n₁ + n₂)) < m + 1 := by omega
            have ha2 : ¬ a - (1 + u₁ + n₁) + (m + 1 + (u₁ + u₂) + (n₁ + n₂)) <
                m + 1 + (u₁ + u₂) := by omega
            have ha3 : ¬ a - (1 + u₁ + n₁) + (m + 1 + (u₁ + u₂) + (n₁ + n₂)) <
                m + 1 + (u₁ + u₂) + (n₁ + n₂) := by omega
            simp [ha1, ha2, ha3]
    have hW₁ : ∀ a : ℕ, W₁ (ρ₁ a) =
        runOps off₁ (RealCircuit.initTape (fun _ : Fin 1 ↦ x 0) u₁' g₁'
          (fun i ↦ Fin.elim0 i : HaarTape [])) c₁.steps a :=
      runOps_map_remap (injective_consRemap₁ m u₁ u₂ n₁ n₂) (fun t _ ↦ by
        dsimp only [ρ₁, consRemap₁]
        have h1 : ¬ off₁ + t < 1 := by dsimp [off₁]; omega
        have h2 : ¬ off₁ + t < 1 + u₁ := by dsimp [off₁]; omega
        have h3 : ¬ off₁ + t < 1 + u₁ + n₁ := by dsimp [off₁]; omega
        simp only [h1, h2, h3, ↓reduceIte]; dsimp only [off₁, offC]; omega) hW₁_init
    have hW₂_init : ∀ a : ℕ, W₁ (ρ₂ a) =
        RealCircuit.initTape (fun j ↦ x j.succ) u₂' g₂' (fun i ↦ Fin.elim0 i : HaarTape []) a := by
      intro a
      simp only [RealCircuit.initTape_eq, ρ₂, consRemap₂, u₂', g₂', splitRng, piAddEquiv_apply,
        haarWireCount_nil, add_zero]
      by_cases h1 : a < m
      · simp only [h1, ↓reduceIte, ↓reduceDIte]
        dsimp only [W₁]
        rw [runOps_lt (by dsimp [offC]; omega)]
        simp only [W₀, RealCircuit.initTape_eq]
        have ha1 : a + 1 < m + 1 := by omega
        simp only [ha1, ↓reduceDIte]
        rfl
      · by_cases h2 : a < m + u₂
        · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
          dsimp only [W₁]
          rw [runOps_lt (by dsimp [offC]; omega)]
          simp only [W₀, RealCircuit.initTape_eq]
          have ha1 : ¬ 1 + u₁ + a < m + 1 := by omega
          have ha2 : 1 + u₁ + a < m + 1 + (u₁ + u₂) := by omega
          simp only [ha1, ha2, ↓reduceDIte]
          exact congrArg _ (Fin.ext (by dsimp; omega))
        · by_cases h3 : a < m + u₂ + n₂
          · simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]
            dsimp only [W₁]
            rw [runOps_lt (by dsimp [offC]; omega)]
            simp only [W₀, RealCircuit.initTape_eq]
            have ha1 : ¬ 1 + u₁ + n₁ + a < m + 1 := by omega
            have ha2 : ¬ 1 + u₁ + n₁ + a < m + 1 + (u₁ + u₂) := by omega
            have ha3 : 1 + u₁ + n₁ + a < m + 1 + (u₁ + u₂) + (n₁ + n₂) := by omega
            simp only [ha1, ha2, ha3, ↓reduceDIte]
            exact congrArg _ (Fin.ext (by dsimp; omega))
          · simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]
            dsimp only [W₁]
            rw [runOps_eq_zero_of_ge (by rw [List.length_map]; dsimp [offC]; omega)]
            simp only [W₀, RealCircuit.initTape_eq]
            have ha1 : ¬ a - (m + u₂ + n₂) + offC + c₁.steps.length < m + 1 := by
              dsimp [offC]; omega
            have ha2 : ¬ a - (m + u₂ + n₂) + offC + c₁.steps.length < m + 1 + (u₁ + u₂) := by
              dsimp [offC]; omega
            have ha3 : ¬ a - (m + u₂ + n₂) + offC + c₁.steps.length <
                m + 1 + (u₁ + u₂) + (n₁ + n₂) := by dsimp [offC]; omega
            dsimp only [offC] at ha1 ha2 ha3
            simp only [ha1, ha2, ha3, haarWireCount_nil, add_zero, ↓reduceDIte]
    have hW₂ : ∀ a : ℕ,
        W₂ (ρ₂ a) = runOps off₂ (RealCircuit.initTape (fun j ↦ x j.succ) u₂' g₂'
          (fun i ↦ Fin.elim0 i : HaarTape [])) c₂.steps a :=
      runOps_map_remap (injective_consRemap₂ m u₁ u₂ n₁ n₂ c₁.steps.length) (fun t _ ↦ by
        dsimp only [ρ₂, consRemap₂]
        have h1 : ¬ off₂ + t < m := by dsimp [off₂]; omega
        have h2 : ¬ off₂ + t < m + u₂ := by dsimp [off₂]; omega
        have h3 : ¬ off₂ + t < m + u₂ + n₂ := by dsimp [off₂]; omega
        simp only [h1, h2, h3, ↓reduceIte]; dsimp only [off₂, offC]; omega) hW₂_init
    have he0 : ∀ a b, e.symm (a, b) 0 = a := fun a b ↦ by simp [e]
    have heS : ∀ a b (j : Fin m), e.symm (a, b) j.succ = b j := fun a b j ↦ by simp [e]
    funext i
    change runOps offC W₀
        (c₁.steps.map (RealOp.remap ρ₁) ++ c₂.steps.map (RealOp.remap ρ₂) ++ [RealOp.const 0])
        ((c₁.consParallel c₂).outputs i) = _
    rw [runOps_append, runOps_append, List.length_append, List.length_map, List.length_map,
      ← Nat.add_assoc, runOps_cons, runOps_nil]
    change (if (c₁.consParallel c₂).outputs i = wZero then (0 : ℝ) else
        W₂ ((c₁.consParallel c₂).outputs i)) = _
    cases i using Fin.cases with
    | zero =>
      rw [he0]
      simp only [RealCircuit.consParallel, Fin.val_zero, ↓reduceDIte]
      by_cases hlt : c₁.outputs 0 < c₁.totalIn + c₁.steps.length
      · have hρlt : ρ₁ (c₁.outputs 0) < offC + c₁.steps.length := by
          simp only [ρ₁, consRemap₁, offC, RealCircuit.totalIn_eq, haarWireCount_nil, add_zero]
            at hlt ⊢
          split_ifs <;> omega
        have hne : consRemap₁ m u₁ u₂ n₁ n₂ (c₁.outputs 0) ≠ wZero := by
          change ρ₁ (c₁.outputs 0) ≠ wZero; omega
        simp only [hlt, ↓reduceIte, hne]
        change W₂ (ρ₁ (c₁.outputs 0)) = _
        rw [show W₂ (ρ₁ (c₁.outputs 0)) = W₁ (ρ₁ (c₁.outputs 0)) from runOps_lt hρlt, hW₁]
        rfl
      · simp only [hlt, ↓reduceIte]
        rw [ite_eq_left (rfl : wZero = wZero)]
        symm
        simp only [RealCircuit.evalDet_eq]
        have htot : c₁.totalIn = off₁ := by simp [RealCircuit.totalIn_eq, off₁, haarWireCount_nil]
        have hge : off₁ + c₁.steps.length ≤ c₁.outputs 0 := by
          simp only [RealCircuit.totalIn_eq, off₁, haarWireCount_nil] at hlt ⊢; omega
        rw [htot, runOps_eq_zero_of_ge hge]
        simp only [RealCircuit.initTape_eq, RealCircuit.totalIn_eq, haarWireCount_nil] at hlt ⊢
        have h1 : ¬ c₁.outputs 0 < 1 := by omega
        have h2 : ¬ c₁.outputs 0 < 1 + u₁ := by omega
        have h3 : ¬ c₁.outputs 0 < 1 + u₁ + n₁ := by omega
        simp [h1, h2, h3]
    | succ j =>
      rw [heS]
      simp only [RealCircuit.consParallel, Fin.val_succ, show j.1 + 1 ≠ 0 by omega, ↓reduceDIte,
        Nat.add_sub_cancel]
      by_cases hlt : c₂.outputs j < c₂.totalIn + c₂.steps.length
      · have hρlt : ρ₂ (c₂.outputs j) < wZero := by
          simp only [ρ₂, consRemap₂, wZero, offC, RealCircuit.totalIn_eq, haarWireCount_nil,
            add_zero] at hlt ⊢
          split_ifs <;> omega
        have hne : consRemap₂ m u₁ u₂ n₁ n₂ c₁.steps.length (c₂.outputs j) ≠ wZero := hρlt.ne
        simp only [hlt, ↓reduceIte, hne]
        change W₂ (ρ₂ (c₂.outputs j)) = _
        rw [hW₂]
        rfl
      · simp only [hlt, ↓reduceIte]
        rw [ite_eq_left (rfl : wZero = wZero)]
        symm
        simp only [RealCircuit.evalDet_eq]
        have htot : c₂.totalIn = off₂ := by simp [RealCircuit.totalIn_eq, off₂, haarWireCount_nil]
        have hge : off₂ + c₂.steps.length ≤ c₂.outputs j := by
          simp only [RealCircuit.totalIn_eq, off₂, haarWireCount_nil] at hlt ⊢; omega
        rw [htot, runOps_eq_zero_of_ge hge]
        simp only [RealCircuit.initTape_eq, RealCircuit.totalIn_eq, haarWireCount_nil] at hlt ⊢
        have h1 : ¬ c₂.outputs j < m := by omega
        have h2 : ¬ c₂.outputs j < m + u₂ := by omega
        have h3 : ¬ c₂.outputs j < m + u₂ + n₂ := by omega
        simp [h1, h2, h3]
  have hm₁ : Measurable fun r₁ : (Fin u₁ → ℝ) × (Fin n₁ → ℝ) × HaarTape [] ↦
      c₁.evalDet (fun _ ↦ x 0) r₁.1 r₁.2.1 r₁.2.2 0 :=
    (measurable_pi_apply 0).comp
      ((measurable_evalDet c₁).comp (measurable_const.prodMk measurable_id))
  have hm₂ : Measurable fun r₂ : (Fin u₂ → ℝ) × (Fin n₂ → ℝ) × HaarTape [] ↦
      c₂.evalDet (fun j ↦ x j.succ) r₂.1 r₂.2.1 r₂.2.2 :=
    (measurable_evalDet c₂).comp (measurable_const.prodMk measurable_id)
  rw [RealCircuit.toKernel_apply, ProbabilityTheory.Kernel.map_apply _ e.symm.measurable,
    ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.comap_apply,
    ProbabilityTheory.Kernel.comap_apply, RealCircuit.toScalarKernel_apply,
    RealCircuit.toKernel_apply, Measure.map_prod_map _ _ hm₁ hm₂,
    Measure.map_map e.symm.measurable (hm₁.prodMap hm₂), ← hsplit_mp.map_eq,
    Measure.map_map (e.symm.measurable.comp (hm₁.prodMap hm₂)) hsplit_mp.measurable]
  congr 1
  funext rng
  exact heval rng

/-- Cast random-tape indices of a `RealCircuit` along propositional equalities. -/
private def RealCircuit.castRand {inDim u₁ u₂ n₁ n₂ o : ℕ} {h₁ h₂ : List ℕ}
    (hu : u₁ = u₂) (hn : n₁ = n₂) (hh : h₁ = h₂)
    (c : RealCircuit inDim u₁ n₁ h₁ o) : RealCircuit inDim u₂ n₂ h₂ o :=
  hu ▸ hn ▸ hh ▸ c

private lemma RealCircuit.cost_castRand {inDim u₁ u₂ n₁ n₂ o : ℕ} {h₁ h₂ : List ℕ}
    (hu : u₁ = u₂) (hn : n₁ = n₂) (hh : h₁ = h₂)
    (c : RealCircuit inDim u₁ n₁ h₁ o) : (c.castRand hu hn hh).cost = c.cost := by
  subst hu; subst hn; subst hh; rfl

private lemma RealCircuit.toKernel_castRand {inDim u₁ u₂ n₁ n₂ o : ℕ} {h₁ h₂ : List ℕ}
    (hu : u₁ = u₂) (hn : n₁ = n₂) (hh : h₁ = h₂)
    (c : RealCircuit inDim u₁ n₁ h₁ o) : (c.castRand hu hn hh).toKernel = c.toKernel := by
  subst hu; subst hn; subst hh; rfl

private lemma RealCircuit.toScalarKernel_castRand {u₁ u₂ n₁ n₂ : ℕ} {h₁ h₂ : List ℕ}
    (hu : u₁ = u₂) (hn : n₁ = n₂) (hh : h₁ = h₂)
    (c : RealCircuit 1 u₁ n₁ h₁ 1) :
    (c.castRand hu hn hh).toScalarKernel = c.toScalarKernel := by
  subst hu; subst hn; subst hh; rfl

/-- `m`-fold independent coordinatewise replication of a scalar `RealCircuit`. -/
def RealCircuit.replicate {u n : ℕ} (c : RealCircuit 1 u n [] 1) :
    (m : ℕ) → RealCircuit m (m * u) (m * n) [] m
  | 0 => (RealCircuit.const 0 0 Fin.elim0).castRand (Nat.zero_mul u).symm (Nat.zero_mul n).symm rfl
  | m + 1 =>
    (c.consParallel (c.replicate m)).castRand (by ring) (by ring) rfl

theorem RealCircuit.cost_replicate {u n : ℕ} (c : RealCircuit 1 u n [] 1) :
    ∀ m : ℕ, (c.replicate m).cost ≤ m * (c.cost + 1)
  | 0 => by simp [RealCircuit.replicate, RealCircuit.cost_castRand, RealCircuit.cost_const]
  | m + 1 => by
    have ih := c.cost_replicate m
    rw [RealCircuit.replicate, RealCircuit.cost_castRand, RealCircuit.cost_consParallel]
    nlinarith

theorem RealCircuit.cost_replicate_pos {u n : ℕ} (c : RealCircuit 1 u n [] 1)
    {m : ℕ} (hm : 0 < m) : 0 < (c.replicate m).cost := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [RealCircuit.replicate, RealCircuit.cost_castRand, RealCircuit.cost_consParallel]
  omega

theorem RealCircuit.toKernel_replicate {u n : ℕ} (c : RealCircuit 1 u n [] 1) :
    ∀ m : ℕ, (c.replicate m).toKernel = piKernelFin c.toScalarKernel m
  | 0 => by
    ext1 x
    rw [RealCircuit.replicate, RealCircuit.toKernel_castRand, RealCircuit.toKernel_const,
      piKernelFin_zero, ProbabilityTheory.Kernel.const_apply]
  | m + 1 => by
    have ih := c.toKernel_replicate m
    rw [RealCircuit.replicate, RealCircuit.toKernel_castRand, RealCircuit.toKernel_consParallel,
      ih, piKernelFin_succ]

/-! ### Finite-horizon rejection sampling circuit (`rejCircuit`) -/

private def rejRemapProp (uP nP : ℕ) (k : ℕ) : ℕ :=
  let offP := 1 + uP + nP
  let offC := 2 + (uP + 1) + nP
  if k < 1 then 0
  else if k < 1 + uP then k + 1
  else if k < offP then k + 2
  else k - offP + offC

private def rejRemapDet (wY base : ℕ) (k : ℕ) : ℕ :=
  if k = 0 then 0 else if k = 1 then wY else base + (k - 2)

private lemma injective_rejRemapProp (uP nP : ℕ) : Function.Injective (rejRemapProp uP nP) := by
  intro a b hab
  dsimp only [rejRemapProp] at hab
  split_ifs at hab <;> omega

private lemma injective_rejRemapDet {wY base : ℕ} (hwY0 : 0 < wY) (hwYb : wY < base) :
    Function.Injective (rejRemapDet wY base) := by
  intro a b hab
  dsimp only [rejRemapDet] at hab
  split_ifs at hab <;> omega

/-- One rejection-sampling trial step taking `(x, y_tail)` and drawing `(uP, u, nP)`. -/
def rejStepCircuit {uP nP : ℕ} (cProp : RealCircuit 1 uP nP [] 1)
    (cDens cS : RealCircuit 2 0 0 [] 1) (M : ℝ) : RealCircuit 2 (uP + 1) nP [] 1 :=
  let offC := 2 + (uP + 1) + nP
  let ρP := rejRemapProp uP nP
  let wZeroP := offC + cProp.steps.length
  let wYsrc := if cProp.outputs 0 < cProp.totalIn + cProp.steps.length then ρP (cProp.outputs 0)
    else wZeroP
  let wY := wZeroP + 1
  let baseD := wY + 1
  let ρD := rejRemapDet wY baseD
  let wZeroD := baseD + cDens.steps.length
  let wDsrc := if cDens.outputs 0 < cDens.totalIn + cDens.steps.length then ρD (cDens.outputs 0)
    else wZeroD
  let wD := wZeroD + 1
  let baseS := wD + 1
  let ρS := rejRemapDet wY baseS
  let wZeroS := baseS + cS.steps.length
  let wSsrc := if cS.outputs 0 < cS.totalIn + cS.steps.length then ρS (cS.outputs 0)
    else wZeroS
  let wS := wZeroS + 1
  let b := wS + 1
  let wU := 2 + uP
  let accOps : List RealOp :=
    [ RealOp.const 0,                              -- b + 0 = wZero
      RealOp.const 1,                              -- b + 1 = wOne
      RealOp.const M,                              -- b + 2 = wM
      RealOp.mul (b + 2) wD,                       -- b + 3 = M * d
      RealOp.mul (b + 3) wU,                       -- b + 4 = M * d * u
      RealOp.selectLe (b + 0) wS wS (b + 0),       -- b + 5 = max S 0
      RealOp.selectLe (b + 4) (b + 5) wY 1,        -- b + 6 = if M*d*u ≤ max S 0 then y else y_tail
      RealOp.selectLe wD (b + 0) 1 (b + 6),        -- b + 7 = if 0 < d then (b+6) else y_tail
      RealOp.selectLe wU (b + 1) (b + 7) 1,        -- b + 8 = if u ≤ 1 then (b+7) else y_tail
      RealOp.selectLe (b + 0) wU (b + 8) 1 ]       -- b + 9 = if 0 ≤ u then (b+8) else y_tail
  { steps := cProp.steps.map (RealOp.remap ρP) ++
      [RealOp.const 0, RealOp.selectLe wYsrc wYsrc wYsrc wYsrc] ++
      cDens.steps.map (RealOp.remap ρD) ++
      [RealOp.const 0, RealOp.selectLe wDsrc wDsrc wDsrc wDsrc] ++
      cS.steps.map (RealOp.remap ρS) ++
      [RealOp.const 0, RealOp.selectLe wSsrc wSsrc wSsrc wSsrc] ++
      accOps
    outputs := fun _ ↦ b + 9 }

theorem cost_rejStepCircuit {uP nP : ℕ} (cProp : RealCircuit 1 uP nP [] 1)
    (cDens cS : RealCircuit 2 0 0 [] 1) (M : ℝ) :
    (rejStepCircuit cProp cDens cS M).cost = cProp.cost + cDens.cost + cS.cost + 17 := by
  simp only [RealCircuit.cost_eq, rejStepCircuit, List.length_append, List.length_map,
    List.length_cons, List.length_nil, haarCost_nil]
  omega

private lemma runOps_rejAccOps (b wY wD wS wU : ℕ) (M : ℝ) (W : ℕ → ℝ)
    (h1 : 1 < b) (hY : wY < b) (hD : wD < b) (hS : wS < b) (hU : wU < b) :
    runOps b W
      [ RealOp.const 0,
        RealOp.const 1,
        RealOp.const M,
        RealOp.mul (b + 2) wD,
        RealOp.mul (b + 3) wU,
        RealOp.selectLe (b + 0) wS wS (b + 0),
        RealOp.selectLe (b + 4) (b + 5) wY 1,
        RealOp.selectLe wD (b + 0) 1 (b + 6),
        RealOp.selectLe wU (b + 1) (b + 7) 1,
        RealOp.selectLe (b + 0) wU (b + 8) 1 ] (b + 9) =
      if 0 ≤ W wU then
        if W wU ≤ 1 then
          if W wD ≤ 0 then W 1
          else if M * W wD * W wU ≤ (if 0 ≤ W wS then W wS else 0) then W wY else W 1
        else W 1
      else W 1 := by
  let W0 : ℕ → ℝ := fun k ↦ if k = b then 0 else W k
  let W1 : ℕ → ℝ := fun k ↦ if k = b + 1 then 1 else W0 k
  let W2 : ℕ → ℝ := fun k ↦ if k = b + 2 then M else W1 k
  let W3 : ℕ → ℝ := fun k ↦ if k = b + 3 then W2 (b + 2) * W2 wD else W2 k
  let W4 : ℕ → ℝ := fun k ↦ if k = b + 4 then W3 (b + 3) * W3 wU else W3 k
  let W5 : ℕ → ℝ := fun k ↦
    if k = b + 5 then (if W4 (b + 0) ≤ W4 wS then W4 wS else W4 (b + 0)) else W4 k
  let W6 : ℕ → ℝ := fun k ↦
    if k = b + 6 then (if W5 (b + 4) ≤ W5 (b + 5) then W5 wY else W5 1) else W5 k
  let W7 : ℕ → ℝ := fun k ↦
    if k = b + 7 then (if W6 wD ≤ W6 (b + 0) then W6 1 else W6 (b + 6)) else W6 k
  let W8 : ℕ → ℝ := fun k ↦
    if k = b + 8 then (if W7 wU ≤ W7 (b + 1) then W7 (b + 7) else W7 1) else W7 k
  have hrun : runOps b W
      [ RealOp.const 0, RealOp.const 1, RealOp.const M, RealOp.mul (b + 2) wD,
        RealOp.mul (b + 3) wU, RealOp.selectLe (b + 0) wS wS (b + 0),
        RealOp.selectLe (b + 4) (b + 5) wY 1, RealOp.selectLe wD (b + 0) 1 (b + 6),
        RealOp.selectLe wU (b + 1) (b + 7) 1, RealOp.selectLe (b + 0) wU (b + 8) 1 ] (b + 9) =
      if W8 (b + 0) ≤ W8 wU then W8 (b + 8) else W8 1 := by
    rw [runOps_cons]; change runOps (b + 1) W0 _ (b + 9) = _
    rw [runOps_cons]; change runOps (b + 2) W1 _ (b + 9) = _
    rw [runOps_cons]; change runOps (b + 3) W2 _ (b + 9) = _
    rw [runOps_cons]; change runOps (b + 4) W3 _ (b + 9) = _
    rw [runOps_cons]; change runOps (b + 5) W4 _ (b + 9) = _
    rw [runOps_cons]; change runOps (b + 6) W5 _ (b + 9) = _
    rw [runOps_cons]; change runOps (b + 7) W6 _ (b + 9) = _
    rw [runOps_cons]; change runOps (b + 8) W7 _ (b + 9) = _
    rw [runOps_cons]; change runOps (b + 9) W8 _ (b + 9) = _
    rw [runOps_cons, runOps_nil]
    simp only [RealOp.eval_selectLe, ↓reduceIte]
  have hlt_W0 : ∀ {j}, j < b → W0 j = W j := fun {j} hj ↦ by simp [W0, show j ≠ b by omega]
  have hlt_W1 : ∀ {j}, j < b → W1 j = W j := fun {j} hj ↦ by
    simp [W1, show j ≠ b + 1 by omega, hlt_W0 hj]
  have hlt_W2 : ∀ {j}, j < b → W2 j = W j := fun {j} hj ↦ by
    simp [W2, show j ≠ b + 2 by omega, hlt_W1 hj]
  have hlt_W3 : ∀ {j}, j < b → W3 j = W j := fun {j} hj ↦ by
    simp [W3, show j ≠ b + 3 by omega, hlt_W2 hj]
  have hlt_W4 : ∀ {j}, j < b → W4 j = W j := fun {j} hj ↦ by
    simp [W4, show j ≠ b + 4 by omega, hlt_W3 hj]
  have hlt_W5 : ∀ {j}, j < b → W5 j = W j := fun {j} hj ↦ by
    simp [W5, show j ≠ b + 5 by omega, hlt_W4 hj]
  have hlt_W6 : ∀ {j}, j < b → W6 j = W j := fun {j} hj ↦ by
    simp [W6, show j ≠ b + 6 by omega, hlt_W5 hj]
  have hlt_W7 : ∀ {j}, j < b → W7 j = W j := fun {j} hj ↦ by
    simp [W7, show j ≠ b + 7 by omega, hlt_W6 hj]
  have hlt_W8 : ∀ {j}, j < b → W8 j = W j := fun {j} hj ↦ by
    simp [W8, show j ≠ b + 8 by omega, hlt_W7 hj]
  have h0_4 : W4 b = 0 := by simp [W4, W3, W2, W1, W0]
  have h0_6 : W6 b = 0 := by simp [W6, W5, h0_4]
  have h0_8 : W8 b = 0 := by simp [W8, W7, h0_6]
  have h1_7 : W7 (b + 1) = 1 := by simp [W7, W6, W5, W4, W3, W2, W1]
  have h2_2 : W2 (b + 2) = M := by simp [W2]
  have h3_3 : W3 (b + 3) = M * W wD := by simp [W3, h2_2, hlt_W2 hD]
  have h4_5 : W5 (b + 4) = M * W wD * W wU := by simp [W5, W4, h3_3, hlt_W3 hU]
  have h5_5 : W5 (b + 5) = if 0 ≤ W wS then W wS else 0 := by
    simp [W5, h0_4, hlt_W4 hS]
  have h6_6 : W6 (b + 6) =
      if M * W wD * W wU ≤ (if 0 ≤ W wS then W wS else 0) then W wY else W 1 := by
    simp [W6, h4_5, h5_5, hlt_W5 hY, hlt_W5 h1]
  have h7_7 : W7 (b + 7) = if W wD ≤ 0 then W 1 else W6 (b + 6) := by
    simp [W7, hlt_W6 hD, h0_6, hlt_W6 h1]
  have h8_8 : W8 (b + 8) = if W wU ≤ 1 then W7 (b + 7) else W 1 := by
    simp [W8, hlt_W7 hU, h1_7, hlt_W7 h1]
  rw [hrun, Nat.add_zero, h0_8, hlt_W8 hU, hlt_W8 h1, h8_8, h7_7, h6_6]

theorem evalDet_rejStepCircuit {uP nP : ℕ} (cProp : RealCircuit 1 uP nP [] 1)
    (cDens cS : RealCircuit 2 0 0 [] 1) (M x yTail : ℝ)
    (uP_t : Fin uP → ℝ) (u : ℝ) (gP : Fin nP → ℝ) :
    let uFull : Fin (uP + 1) → ℝ := fun i ↦ if hi : i.1 < uP then uP_t ⟨i.1, hi⟩ else u
    let y := cProp.evalDet (fun _ ↦ x) uP_t gP (fun i ↦ Fin.elim0 i) 0
    (rejStepCircuit cProp cDens cS M).evalDet (fun i ↦ if i.1 = 0 then x else yTail)
        uFull gP (fun i ↦ Fin.elim0 i) 0 =
      @ite _ ((x, (y, u)) ∈ rejAcceptSet (fun b a ↦ cDens.evalDet2 a b)
          (fun b a ↦ cS.evalDet2 a b) M) (Classical.propDecidable _) y yTail := by
  intro uFull y
  classical
  let offP := 1 + uP + nP
  let offC := 2 + (uP + 1) + nP
  let ρP := rejRemapProp uP nP
  let wZeroP := offC + cProp.steps.length
  let wYsrc := if cProp.outputs 0 < cProp.totalIn + cProp.steps.length then ρP (cProp.outputs 0)
    else wZeroP
  let wY := wZeroP + 1
  let baseD := wY + 1
  let ρD := rejRemapDet wY baseD
  let wZeroD := baseD + cDens.steps.length
  let wDsrc := if cDens.outputs 0 < cDens.totalIn + cDens.steps.length then ρD (cDens.outputs 0)
    else wZeroD
  let wD := wZeroD + 1
  let baseS := wD + 1
  let ρS := rejRemapDet wY baseS
  let wZeroS := baseS + cS.steps.length
  let wSsrc := if cS.outputs 0 < cS.totalIn + cS.steps.length then ρS (cS.outputs 0)
    else wZeroS
  let wS := wZeroS + 1
  let b := wS + 1
  let wU := 2 + uP
  let W₀ := RealCircuit.initTape (fun i : Fin 2 ↦ if i.1 = 0 then x else yTail) uFull gP
    (fun i ↦ Fin.elim0 i : HaarTape [])
  let W₁ := runOps offC W₀ (cProp.steps.map (RealOp.remap ρP))
  let W₂ := runOps wZeroP W₁ [RealOp.const 0, RealOp.selectLe wYsrc wYsrc wYsrc wYsrc]
  let W₃ := runOps baseD W₂ (cDens.steps.map (RealOp.remap ρD))
  let W₄ := runOps wZeroD W₃ [RealOp.const 0, RealOp.selectLe wDsrc wDsrc wDsrc wDsrc]
  let W₅ := runOps baseS W₄ (cS.steps.map (RealOp.remap ρS))
  let W₆ := runOps wZeroS W₅ [RealOp.const 0, RealOp.selectLe wSsrc wSsrc wSsrc wSsrc]
  have hW₁_init : ∀ a : ℕ, W₀ (ρP a) =
      RealCircuit.initTape (fun _ : Fin 1 ↦ x) uP_t gP (fun i ↦ Fin.elim0 i : HaarTape []) a := by
    intro a
    simp only [W₀, RealCircuit.initTape_eq, ρP, rejRemapProp, uFull, haarWireCount_nil, add_zero]
    by_cases h1 : a < 1
    · simp only [h1, ↓reduceIte, ↓reduceDIte]; have ha : a = 0 := by omega
      subst ha; simp
    · by_cases h2 : a < 1 + uP
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        have ha1 : ¬ a + 1 < 2 := by omega
        have ha2 : a + 1 < 2 + (uP + 1) := by omega
        have hlt : a + 1 - 2 < uP := by omega
        simp only [ha1, ha2, ↓reduceDIte, hlt]
        exact congrArg _ (Fin.ext (by dsimp; omega))
      · by_cases h3 : a < 1 + uP + nP
        · simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]
          have ha1 : ¬ a + 2 < 2 := by omega
          have ha2 : ¬ a + 2 < 2 + (uP + 1) := by omega
          have ha3 : a + 2 < 2 + (uP + 1) + nP := by omega
          simp only [ha1, ha2, ha3, ↓reduceDIte]
          exact congrArg _ (Fin.ext (by dsimp; omega))
        · simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]
          have ha1 : ¬ a - (1 + uP + nP) + (2 + (uP + 1) + nP) < 2 := by omega
          have ha2 : ¬ a - (1 + uP + nP) + (2 + (uP + 1) + nP) < 2 + (uP + 1) := by omega
          have ha3 : ¬ a - (1 + uP + nP) + (2 + (uP + 1) + nP) < 2 + (uP + 1) + nP := by omega
          simp [ha1, ha2, ha3]
  have hW₁ : ∀ a : ℕ, W₁ (ρP a) =
      runOps offP (RealCircuit.initTape (fun _ : Fin 1 ↦ x) uP_t gP
        (fun i ↦ Fin.elim0 i : HaarTape [])) cProp.steps a :=
    runOps_map_remap (injective_rejRemapProp uP nP) (fun t _ ↦ by
      dsimp only [ρP, rejRemapProp]
      have h1 : ¬ offP + t < 1 := by dsimp [offP]; omega
      have h2 : ¬ offP + t < 1 + uP := by dsimp [offP]; omega
      have h3 : ¬ offP + t < 1 + uP + nP := by dsimp [offP]; omega
      simp only [h1, h2, h3, ↓reduceIte]; dsimp only [offP, offC]; omega) hW₁_init
  have hW₂_y : W₂ wY = y := by
    simp only [W₂, runOps_cons, runOps_nil, RealOp.eval_const, RealOp.eval_selectLe,
      wY, wYsrc, le_refl, ↓reduceIte]
    by_cases hlt : cProp.outputs 0 < cProp.totalIn + cProp.steps.length
    · have hρlt : ρP (cProp.outputs 0) < wZeroP := by
        simp only [ρP, rejRemapProp, wZeroP, offC, RealCircuit.totalIn_eq, haarWireCount_nil,
          add_zero] at hlt ⊢
        split_ifs <;> omega
      simp only [hlt, ↓reduceIte, hρlt.ne]
      rw [hW₁]; rfl
    · simp only [hlt, ↓reduceIte]
      symm
      simp only [y, RealCircuit.evalDet_eq]
      have htot : cProp.totalIn = offP := by
        simp [RealCircuit.totalIn_eq, offP, haarWireCount_nil]
      have hge : offP + cProp.steps.length ≤ cProp.outputs 0 := by
        rw [← htot]; omega
      rw [htot, runOps_eq_zero_of_ge hge]
      simp only [RealCircuit.initTape_eq, RealCircuit.totalIn_eq, haarWireCount_nil] at hlt ⊢
      have h1 : ¬ cProp.outputs 0 < 1 := by omega
      have h2 : ¬ cProp.outputs 0 < 1 + uP := by omega
      have h3 : ¬ cProp.outputs 0 < 1 + uP + nP := by omega
      simp [h1, h2, h3]
  have hW₂_0 : W₂ 0 = x := by
    dsimp only [W₂, W₁]
    rw [runOps_lt (by dsimp [wZeroP, offC]; omega), runOps_lt (by dsimp [offC]; omega)]
    simp [W₀, RealCircuit.initTape_eq]
  have hW₃_init : ∀ a : ℕ,
      W₂ (ρD a) = RealCircuit.initTape (fun i : Fin 2 ↦ if i.1 = 0 then x else y)
        (Fin.elim0 : Fin 0 → ℝ) (Fin.elim0 : Fin 0 → ℝ) (fun i ↦ Fin.elim0 i : HaarTape []) a := by
    intro a
    simp only [RealCircuit.initTape_eq, ρD, rejRemapDet, haarWireCount_nil, add_zero]
    by_cases h0 : a = 0
    · subst h0; simp [hW₂_0]
    · by_cases h1 : a = 1
      · subst h1; simp [hW₂_y]
      · simp only [h0, h1, ↓reduceIte, show ¬ a < 2 by omega, ↓reduceDIte]
        dsimp only [W₂, W₁]
        rw [runOps_eq_zero_of_ge (by dsimp [baseD, wY, wZeroP]; omega),
          runOps_eq_zero_of_ge (by rw [List.length_map]; dsimp [baseD, wY, wZeroP]; omega)]
        simp only [W₀, RealCircuit.initTape_eq]
        have ha1 : ¬ baseD + (a - 2) < 2 := by dsimp [baseD, wY, wZeroP, offC]; omega
        have ha2 : ¬ baseD + (a - 2) < 2 + (uP + 1) := by dsimp [baseD, wY, wZeroP, offC]; omega
        have ha3 : ¬ baseD + (a - 2) < 2 + (uP + 1) + nP := by
          dsimp [baseD, wY, wZeroP, offC]; omega
        simp [ha1, ha2, ha3]
  have hW₃ : ∀ a : ℕ, W₃ (ρD a) = runOps 2 (RealCircuit.initTape
      (fun i : Fin 2 ↦ if i.1 = 0 then x else y) (Fin.elim0 : Fin 0 → ℝ) (Fin.elim0 : Fin 0 → ℝ)
      (fun i ↦ Fin.elim0 i : HaarTape [])) cDens.steps a :=
    runOps_map_remap (injective_rejRemapDet (by dsimp [wY, wZeroP, offC]; omega)
      (by dsimp [baseD]; omega)) (fun t _ ↦ by
      dsimp only [ρD, rejRemapDet]
      simp only [show ¬ (2 + t = 0) by omega, show ¬ (2 + t = 1) by omega, ↓reduceIte,
        Nat.add_sub_cancel_left]) hW₃_init
  have hW₄_d : W₄ wD = cDens.evalDet2 x y := by
    simp only [W₄, runOps_cons, runOps_nil, RealOp.eval_const, RealOp.eval_selectLe,
      wD, wDsrc, le_refl, ↓reduceIte]
    by_cases hlt : cDens.outputs 0 < cDens.totalIn + cDens.steps.length
    · have hρlt : ρD (cDens.outputs 0) < wZeroD := by
        simp only [ρD, rejRemapDet, wZeroD, baseD, wY, wZeroP, offC, RealCircuit.totalIn_eq,
          haarWireCount_nil, add_zero] at hlt ⊢
        split_ifs <;> omega
      simp only [hlt, ↓reduceIte, hρlt.ne]
      rw [hW₃]; rfl
    · simp only [hlt, ↓reduceIte]
      symm
      simp only [RealCircuit.evalDet2_eq, RealCircuit.evalDet_eq]
      have htot : cDens.totalIn = 2 := by simp [RealCircuit.totalIn_eq, haarWireCount_nil]
      have hge : 2 + cDens.steps.length ≤ cDens.outputs 0 := by omega
      rw [htot, runOps_eq_zero_of_ge hge]
      simp only [RealCircuit.initTape_eq, RealCircuit.totalIn_eq, haarWireCount_nil] at hlt ⊢
      have h1 : ¬ cDens.outputs 0 < 2 := by omega
      simp [h1]
  have hW₄_0 : W₄ 0 = x := by
    dsimp only [W₄, W₃]
    rw [runOps_lt (by dsimp [wZeroD, baseD, wY, wZeroP, offC]; omega),
      runOps_lt (by dsimp [baseD, wY, wZeroP, offC]; omega), hW₂_0]
  have hW₄_y : W₄ wY = y := by
    dsimp only [W₄, W₃]
    rw [runOps_lt (by dsimp [wZeroD, baseD]; omega),
      runOps_lt (by dsimp [baseD]; omega), hW₂_y]
  have hW₅_init : ∀ a : ℕ,
      W₄ (ρS a) = RealCircuit.initTape (fun i : Fin 2 ↦ if i.1 = 0 then x else y)
        (Fin.elim0 : Fin 0 → ℝ) (Fin.elim0 : Fin 0 → ℝ) (fun i ↦ Fin.elim0 i : HaarTape []) a := by
    intro a
    simp only [RealCircuit.initTape_eq, ρS, rejRemapDet, haarWireCount_nil, add_zero]
    by_cases h0 : a = 0
    · subst h0; simp [hW₄_0]
    · by_cases h1 : a = 1
      · subst h1; simp [hW₄_y]
      · simp only [h0, h1, ↓reduceIte, show ¬ a < 2 by omega, ↓reduceDIte]
        have hge3 : baseD + cDens.steps.length ≤ baseS + (a - 2) := by
          dsimp [baseS, wD, wZeroD]; omega
        have hge4 : wZeroP + 2 ≤ baseS + (a - 2) := by
          dsimp [baseS, wD, wZeroD, baseD, wY, wZeroP]; omega
        have hge5 : offC + (cProp.steps.map (RealOp.remap ρP)).length ≤ baseS + (a - 2) := by
          rw [List.length_map]; dsimp [baseS, wD, wZeroD, baseD, wY, wZeroP]; omega
        dsimp only [W₄, W₃, W₂, W₁]
        rw [runOps_eq_zero_of_ge (by dsimp [baseS, wD, wZeroD]; omega),
          runOps_eq_zero_of_ge (by rw [List.length_map]; exact hge3),
          runOps_eq_zero_of_ge hge4,
          runOps_eq_zero_of_ge hge5]
        simp only [W₀, RealCircuit.initTape_eq]
        have ha1 : ¬ baseS + (a - 2) < 2 := by
          dsimp [baseS, wD, wZeroD, baseD, wY, wZeroP, offC]; omega
        have ha2 : ¬ baseS + (a - 2) < 2 + (uP + 1) := by
          dsimp [baseS, wD, wZeroD, baseD, wY, wZeroP, offC]; omega
        have ha3 : ¬ baseS + (a - 2) < 2 + (uP + 1) + nP := by
          dsimp [baseS, wD, wZeroD, baseD, wY, wZeroP, offC]; omega
        simp [ha1, ha2, ha3]
  have hW₅ : ∀ a : ℕ, W₅ (ρS a) = runOps 2 (RealCircuit.initTape
      (fun i : Fin 2 ↦ if i.1 = 0 then x else y) (Fin.elim0 : Fin 0 → ℝ) (Fin.elim0 : Fin 0 → ℝ)
      (fun i ↦ Fin.elim0 i : HaarTape [])) cS.steps a :=
    runOps_map_remap (injective_rejRemapDet (by dsimp [wY, wZeroP, offC]; omega)
      (by dsimp [baseS, wD, wZeroD, baseD]; omega)) (fun t _ ↦ by
      dsimp only [ρS, rejRemapDet]
      simp only [show ¬ (2 + t = 0) by omega, show ¬ (2 + t = 1) by omega, ↓reduceIte,
        Nat.add_sub_cancel_left]) hW₅_init
  have hW₆_s : W₆ wS = cS.evalDet2 x y := by
    simp only [W₆, runOps_cons, runOps_nil, RealOp.eval_const, RealOp.eval_selectLe,
      wS, wSsrc, le_refl, ↓reduceIte]
    by_cases hlt : cS.outputs 0 < cS.totalIn + cS.steps.length
    · have hρlt : ρS (cS.outputs 0) < wZeroS := by
        simp only [ρS, rejRemapDet, wZeroS, baseS, wD, wZeroD, baseD, wY, wZeroP, offC,
          RealCircuit.totalIn_eq, haarWireCount_nil, add_zero] at hlt ⊢
        split_ifs <;> omega
      simp only [hlt, ↓reduceIte, hρlt.ne]
      rw [hW₅]; rfl
    · simp only [hlt, ↓reduceIte]
      symm
      simp only [RealCircuit.evalDet2_eq, RealCircuit.evalDet_eq]
      have htot : cS.totalIn = 2 := by simp [RealCircuit.totalIn_eq, haarWireCount_nil]
      have hge : 2 + cS.steps.length ≤ cS.outputs 0 := by omega
      rw [htot, runOps_eq_zero_of_ge hge]
      simp only [RealCircuit.initTape_eq, RealCircuit.totalIn_eq, haarWireCount_nil] at hlt ⊢
      have h1 : ¬ cS.outputs 0 < 2 := by omega
      simp [h1]
  have hW₆_d : W₆ wD = cDens.evalDet2 x y := by
    dsimp only [W₆, W₅]
    rw [runOps_lt (by dsimp [wZeroS, baseS]; omega),
      runOps_lt (by dsimp [baseS]; omega), hW₄_d]
  have hW₆_y : W₆ wY = y := by
    dsimp only [W₆, W₅]
    rw [runOps_lt (by dsimp [wZeroS, baseS, wD, wZeroD, baseD]; omega),
      runOps_lt (by dsimp [baseS, wD, wZeroD, baseD]; omega), hW₄_y]
  have hW₆_1 : W₆ 1 = yTail := by
    dsimp only [W₆, W₅, W₄, W₃, W₂, W₁]
    rw [runOps_lt (by dsimp [wZeroS, baseS, wD, wZeroD, baseD, wY, wZeroP, offC]; omega),
      runOps_lt (by dsimp [baseS, wD, wZeroD, baseD, wY, wZeroP, offC]; omega),
      runOps_lt (by dsimp [wZeroD, baseD, wY, wZeroP, offC]; omega),
      runOps_lt (by dsimp [baseD, wY, wZeroP, offC]; omega),
      runOps_lt (by dsimp [wZeroP, offC]; omega),
      runOps_lt (by dsimp [offC]; omega)]
    simp [W₀, RealCircuit.initTape_eq]
  have hW₆_u : W₆ wU = u := by
    dsimp only [W₆, W₅, W₄, W₃, W₂, W₁]
    rw [runOps_lt (by dsimp [wZeroS, baseS, wD, wZeroD, baseD, wY, wZeroP, offC, wU]; omega),
      runOps_lt (by dsimp [baseS, wD, wZeroD, baseD, wY, wZeroP, offC, wU]; omega),
      runOps_lt (by dsimp [wZeroD, baseD, wY, wZeroP, offC, wU]; omega),
      runOps_lt (by dsimp [baseD, wY, wZeroP, offC, wU]; omega),
      runOps_lt (by dsimp [wZeroP, offC, wU]; omega),
      runOps_lt (by dsimp [offC, wU]; omega)]
    simp only [W₀, RealCircuit.initTape_eq, wU, uFull]
    have ha1 : ¬ 2 + uP < 2 := by omega
    have ha2 : 2 + uP < 2 + (uP + 1) := by omega
    simp only [ha1, ha2, ↓reduceDIte, Nat.add_sub_cancel_left, lt_irrefl]
  change runOps offC W₀
      (cProp.steps.map (RealOp.remap ρP) ++
        [RealOp.const 0, RealOp.selectLe wYsrc wYsrc wYsrc wYsrc] ++
        cDens.steps.map (RealOp.remap ρD) ++
        [RealOp.const 0, RealOp.selectLe wDsrc wDsrc wDsrc wDsrc] ++
        cS.steps.map (RealOp.remap ρS) ++
        [RealOp.const 0, RealOp.selectLe wSsrc wSsrc wSsrc wSsrc] ++ _)
      (b + 9) = _
  rw [runOps_append, runOps_append, runOps_append, runOps_append, runOps_append, runOps_append]
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil,
    Nat.zero_add, ← Nat.add_assoc]
  change runOps b W₆
      [ RealOp.const 0, RealOp.const 1, RealOp.const M,
        RealOp.mul (b + 2) wD, RealOp.mul (b + 3) wU,
        RealOp.selectLe (b + 0) wS wS (b + 0),
        RealOp.selectLe (b + 4) (b + 5) wY 1,
        RealOp.selectLe wD (b + 0) 1 (b + 6),
        RealOp.selectLe wU (b + 1) (b + 7) 1,
        RealOp.selectLe (b + 0) wU (b + 8) 1 ] (b + 9) = _
  have hlt1 : 1 < b := by dsimp [b, wS, wZeroS, baseS, wD, wZeroD, baseD, wY, wZeroP, offC]; omega
  have hltY : wY < b := by dsimp [b, wS, wZeroS, baseS, wD, wZeroD, baseD]; omega
  have hltD : wD < b := by dsimp [b, wS, wZeroS, baseS]; omega
  have hltS : wS < b := by dsimp [b]; omega
  have hltU : wU < b := by
    dsimp [b, wS, wZeroS, baseS, wD, wZeroD, baseD, wY, wZeroP, offC, wU]; omega
  rw [runOps_rejAccOps b wY wD wS wU M W₆ hlt1 hltY hltD hltS hltU,
    hW₆_u, hW₆_d, hW₆_s, hW₆_y, hW₆_1]
  have hmax : (if 0 ≤ cS.evalDet2 x y then cS.evalDet2 x y else 0) = max (cS.evalDet2 x y) 0 := by
    by_cases hs : 0 ≤ cS.evalDet2 x y
    · simp [hs]
    · simp [hs, max_eq_right (le_of_not_ge hs)]
  rw [hmax]
  simp only [mem_rejAcceptSet_iff]
  by_cases h1 : 0 ≤ u
  · by_cases h2 : u ≤ 1
    · by_cases h3 : cDens.evalDet2 x y ≤ 0
      · simp [h1, h2, h3, not_lt.mpr h3]
      · have h3' : 0 < cDens.evalDet2 x y := lt_of_not_ge h3
        by_cases h4 : M * cDens.evalDet2 x y * u ≤ max (cS.evalDet2 x y) 0 <;>
          simp [h1, h2, h3, h3', h4]
    · simp [h1, h2]
  · simp [h1]

/-- Finite-horizon rejection-sampling `RealCircuit` built recursively in `T`. -/
def rejCircuit {uP nP : ℕ} (cProp : RealCircuit 1 uP nP [] 1)
    (cDens cS : RealCircuit 2 0 0 [] 1) (M y₀ : ℝ) :
    (T : ℕ) → RealCircuit 1 (T * (uP + 1)) (T * nP) [] 1
  | 0 => (RealCircuit.const 1 1 (fun _ ↦ y₀)).castRand
      (Nat.zero_mul _).symm (Nat.zero_mul _).symm rfl
  | T + 1 =>
    ((rejCircuit cProp cDens cS M y₀ T).fanOut.comp (rejStepCircuit cProp cDens cS M)).castRand
      (by ring) (by ring) rfl

theorem cost_rejCircuit {uP nP : ℕ} (cProp : RealCircuit 1 uP nP [] 1)
    (cDens cS : RealCircuit 2 0 0 [] 1) (M y₀ : ℝ) :
    ∀ T : ℕ, (rejCircuit cProp cDens cS M y₀ T).cost =
      T * (cProp.cost + cDens.cost + cS.cost + 20) + 1
  | 0 => by simp [rejCircuit, RealCircuit.cost_castRand, RealCircuit.cost_const]
  | T + 1 => by
    have ih := cost_rejCircuit cProp cDens cS M y₀ T
    rw [rejCircuit, RealCircuit.cost_castRand, RealCircuit.cost_comp, RealCircuit.cost_fanOut,
      cost_rejStepCircuit, ih]
    ring

private lemma rejKernel_succ_eq (D : ProbabilityTheory.Kernel ℝ ℝ) [IsMarkovKernel D]
    {d S : ℝ → ℝ → ℝ} (hd : Measurable (Function.uncurry d))
    (hS : Measurable (Function.uncurry S)) (M y₀ : ℝ) (T : ℕ) (x : ℝ) :
    rejKernel D d S M y₀ (T + 1) x =
      (((D x).prod (TauCeti.Probability.uniformMeasure 0 1)).prod
          (rejKernel D d S M y₀ T x)).map
        fun q : (ℝ × ℝ) × ℝ ↦
          @ite _ ((x, q.1) ∈ rejAcceptSet d S M) (Classical.propDecidable _) q.1.1 q.2 := by
  classical
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (0 : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  let E := rejAcceptSet d S M
  have hE : MeasurableSet E := measurableSet_rejAcceptSet hd hS M
  let trial : ProbabilityTheory.Kernel ℝ (ℝ × ℝ) :=
    D ×ₖ ProbabilityTheory.Kernel.const ℝ (TauCeti.Probability.uniformMeasure 0 1)
  have htrial_x : trial x = (D x).prod (TauCeti.Probability.uniformMeasure 0 1) := by
    rw [ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.const_apply]
  have hrej_apply : ∀ n : ℕ, rejKernel D d S M y₀ n x =
      (Measure.pi fun _ : Fin n ↦ trial x).map (fun ω ↦ rejOutcome E y₀ n (x, ω)) := fun n ↦ by
    rw [rejKernel_apply_of_measurable D hd hS,
      ProbabilityTheory.Kernel.map_apply _ (measurable_rejOutcome hE y₀ n),
      ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.id_apply, iidKernel_apply,
      Measure.dirac_prod, Measure.map_map (measurable_rejOutcome hE y₀ n) measurable_prodMk_left]
    rfl
  rw [hrej_apply (T + 1), hrej_apply T, ← htrial_x]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 1) ↦ ℝ × ℝ) 0
  have hmp : (Measure.pi fun _ : Fin (T + 1) ↦ trial x).map e =
      (trial x).prod (Measure.pi fun _ : Fin T ↦ trial x) :=
    (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (T + 1) ↦ trial x) 0).map_eq
  have hm_step : Measurable fun q : (ℝ × ℝ) × ℝ ↦ if (x, q.1) ∈ E then q.1.1 else q.2 :=
    Measurable.ite (hE.preimage (measurable_const.prodMk measurable_fst))
      (measurable_fst.comp measurable_fst) measurable_snd
  have hm_out : Measurable fun ω : Fin T → ℝ × ℝ ↦ rejOutcome E y₀ T (x, ω) :=
    (measurable_rejOutcome hE y₀ T).comp (measurable_const.prodMk measurable_id)
  have hprod := Measure.map_prod_map (trial x) (Measure.pi fun _ : Fin T ↦ trial x)
    measurable_id hm_out
  rw [Measure.map_id] at hprod
  rw [hprod, Measure.map_map hm_step (measurable_id.prodMap hm_out), ← hmp,
    Measure.map_map (hm_step.comp (measurable_id.prodMap hm_out)) e.measurable]
  congr 1

theorem toScalarKernel_rejCircuit {uP nP : ℕ}
    {D : ProbabilityTheory.Kernel ℝ ℝ} [IsMarkovKernel D]
    (cProp : RealCircuit 1 uP nP [] 1) (hcProp : cProp.toScalarKernel = D)
    (cDens cS : RealCircuit 2 0 0 [] 1)
    {d S : ℝ → ℝ → ℝ} (hd : ∀ x y, cDens.evalDet2 x y = d y x)
    (hS : ∀ x y, cS.evalDet2 x y = S y x) (M y₀ : ℝ) :
    ∀ T : ℕ, (rejCircuit cProp cDens cS M y₀ T).toScalarKernel = rejKernel D d S M y₀ T
  | 0 => by
    have hd_meas : Measurable (Function.uncurry d) := by
      have heq : Function.uncurry d = Function.uncurry fun y x ↦ cDens.evalDet2 x y :=
        funext fun p ↦ (hd p.2 p.1).symm
      rw [heq]; exact cDens.measurable_evalDet2
    have hS_meas : Measurable (Function.uncurry S) := by
      have heq : Function.uncurry S = Function.uncurry fun y x ↦ cS.evalDet2 x y :=
        funext fun p ↦ (hS p.2 p.1).symm
      rw [heq]; exact cS.measurable_evalDet2
    ext1 x
    rw [rejCircuit, RealCircuit.toScalarKernel_castRand, RealCircuit.toScalarKernel_const,
      ProbabilityTheory.Kernel.const_apply,
      rejKernel_apply_of_measurable D hd_meas hS_meas,
      ProbabilityTheory.Kernel.map_apply _ (measurable_rejOutcome
        (measurableSet_rejAcceptSet hd_meas hS_meas M) y₀ 0)]
    have hzero : rejOutcome (rejAcceptSet d S M) y₀ 0 = fun _ ↦ y₀ :=
      funext fun _ ↦ rejOutcome_zero _ _ _
    rw [hzero, Measure.map_const, measure_univ, one_smul]
  | T + 1 => by
    classical
    have ih := toScalarKernel_rejCircuit cProp hcProp cDens cS hd hS M y₀ T
    have hd_meas : Measurable (Function.uncurry d) := by
      have heq : Function.uncurry d = Function.uncurry fun y x ↦ cDens.evalDet2 x y :=
        funext fun p ↦ (hd p.2 p.1).symm
      rw [heq]; exact cDens.measurable_evalDet2
    have hS_meas : Measurable (Function.uncurry S) := by
      have heq : Function.uncurry S = Function.uncurry fun y x ↦ cS.evalDet2 x y :=
        funext fun p ↦ (hS p.2 p.1).symm
      rw [heq]; exact cS.measurable_evalDet2
    ext1 x
    rw [rejCircuit, RealCircuit.toScalarKernel_castRand,
      RealCircuit.toScalarKernel_eq, ProbabilityTheory.Kernel.comap_apply,
      ProbabilityTheory.Kernel.map_apply _ finOneEquiv.measurable,
      RealCircuit.toKernel_comp, ProbabilityTheory.Kernel.comp_apply,
      RealCircuit.toKernel_fanOut, ih, rejKernel_succ_eq D hd_meas hS_meas M y₀ T x]
    have hstep : ∀ yTail : ℝ,
        ((rejStepCircuit cProp cDens cS M).toKernel (fun i ↦ if i.1 = 0 then x else yTail)).map
            finOneEquiv =
          ((D x).prod (TauCeti.Probability.uniformMeasure 0 1)).map
            fun q : ℝ × ℝ ↦ if (x, q) ∈ rejAcceptSet d S M then q.1 else yTail := by
      intro yTail
      have hm_eval : Measurable fun rng : (Fin (uP + 1) → ℝ) × (Fin nP → ℝ) × HaarTape [] ↦
          (rejStepCircuit cProp cDens cS M).evalDet
            (fun i ↦ if i.1 = 0 then x else yTail) rng.1 rng.2.1 rng.2.2 :=
        (measurable_evalDet _).comp (measurable_const.prodMk measurable_id)
      rw [RealCircuit.toKernel_apply, Measure.map_map finOneEquiv.measurable hm_eval]
      have hrand_split : MeasurePreserving
          (fun rng : (Fin (uP + 1) → ℝ) × (Fin nP → ℝ) × HaarTape [] ↦
            (((fun i : Fin uP ↦ rng.1 ⟨i.1, by omega⟩), rng.2.1, rng.2.2), rng.1 ⟨uP, by omega⟩))
          (RealCircuit.randMeasure (uP + 1) nP [])
          ((RealCircuit.randMeasure uP nP []).prod (TauCeti.Probability.uniformMeasure 0 1)) := by
        have mpU := measurePreserving_piAddEquiv
          (TauCeti.Probability.uniformMeasure (0 : ℝ) 1) uP 1
        have mp1 : MeasurePreserving (fun f : Fin 1 → ℝ ↦ f 0)
            (Measure.pi fun _ : Fin 1 ↦ TauCeti.Probability.uniformMeasure (0 : ℝ) 1)
            (TauCeti.Probability.uniformMeasure (0 : ℝ) 1) :=
          MeasureTheory.measurePreserving_eval _ 0
        have mpU' : MeasurePreserving
            (fun f : Fin (uP + 1) → ℝ ↦ (fun i : Fin uP ↦ f ⟨i.1, by omega⟩, f ⟨uP, by omega⟩))
            (Measure.pi fun _ : Fin (uP + 1) ↦ TauCeti.Probability.uniformMeasure (0 : ℝ) 1)
            ((Measure.pi fun _ : Fin uP ↦ TauCeti.Probability.uniformMeasure (0 : ℝ) 1).prod
              (TauCeti.Probability.uniformMeasure (0 : ℝ) 1)) :=
          ((MeasurePreserving.id _).prod mp1).comp mpU
        have mpAll := mpU'.prod (MeasurePreserving.id
          ((Measure.pi fun _ : Fin nP ↦ ProbabilityTheory.gaussianReal (0 : ℝ) 1).prod
            (haarTapeMeasure [])))
        have mpSwap : MeasurePreserving
            (fun q : ((Fin uP → ℝ) × ℝ) × ((Fin nP → ℝ) × HaarTape []) ↦
              ((q.1.1, q.2), q.1.2))
            (((Measure.pi fun _ : Fin uP ↦ TauCeti.Probability.uniformMeasure (0 : ℝ) 1).prod
                (TauCeti.Probability.uniformMeasure (0 : ℝ) 1)).prod
              ((Measure.pi fun _ : Fin nP ↦ ProbabilityTheory.gaussianReal (0 : ℝ) 1).prod
                (haarTapeMeasure [])))
            ((RealCircuit.randMeasure uP nP []).prod
              (TauCeti.Probability.uniformMeasure (0 : ℝ) 1)) := by
          have mpA : MeasurePreserving
              (fun q : ((Fin uP → ℝ) × ℝ) × ((Fin nP → ℝ) × HaarTape []) ↦ (q.1.1, (q.1.2, q.2)))
              _ _ := MeasureTheory.measurePreserving_prodAssoc
                (Measure.pi fun _ : Fin uP ↦ TauCeti.Probability.uniformMeasure (0 : ℝ) 1)
                (TauCeti.Probability.uniformMeasure (0 : ℝ) 1)
                ((Measure.pi fun _ : Fin nP ↦ ProbabilityTheory.gaussianReal (0 : ℝ) 1).prod
                  (haarTapeMeasure []))
          have mpSw : MeasurePreserving
              (fun q : ℝ × ((Fin nP → ℝ) × HaarTape []) ↦ (q.2, q.1))
              ((TauCeti.Probability.uniformMeasure (0 : ℝ) 1).prod
                ((Measure.pi fun _ : Fin nP ↦ ProbabilityTheory.gaussianReal (0 : ℝ) 1).prod
                  (haarTapeMeasure [])))
              (((Measure.pi fun _ : Fin nP ↦ ProbabilityTheory.gaussianReal (0 : ℝ) 1).prod
                  (haarTapeMeasure [])).prod
                (TauCeti.Probability.uniformMeasure (0 : ℝ) 1)) :=
            Measure.measurePreserving_swap
          have mpB : MeasurePreserving
              (fun q : (Fin uP → ℝ) × (((Fin nP → ℝ) × HaarTape []) × ℝ) ↦ ((q.1, q.2.1), q.2.2))
              _ _ := (MeasureTheory.measurePreserving_prodAssoc
                (Measure.pi fun _ : Fin uP ↦ TauCeti.Probability.uniformMeasure (0 : ℝ) 1)
                ((Measure.pi fun _ : Fin nP ↦ ProbabilityTheory.gaussianReal (0 : ℝ) 1).prod
                  (haarTapeMeasure []))
                (TauCeti.Probability.uniformMeasure (0 : ℝ) 1)).symm
          exact mpB.comp (((MeasurePreserving.id _).prod mpSw).comp mpA)
        exact mpSwap.comp mpAll
      have hm_acc : Measurable fun q : ℝ × ℝ ↦
          if (x, q) ∈ rejAcceptSet d S M then q.1 else yTail :=
        Measurable.ite ((measurableSet_rejAcceptSet hd_meas hS_meas M).preimage
          (measurable_const.prodMk measurable_id)) measurable_fst measurable_const
      have hm_y : Measurable fun r : (Fin uP → ℝ) × (Fin nP → ℝ) × HaarTape [] ↦
          cProp.evalDet (fun _ ↦ x) r.1 r.2.1 r.2.2 0 :=
        (measurable_pi_apply 0).comp
          ((measurable_evalDet cProp).comp (measurable_const.prodMk measurable_id))
      have hprod2 := Measure.map_prod_map (RealCircuit.randMeasure uP nP [])
        (TauCeti.Probability.uniformMeasure (0 : ℝ) 1) hm_y measurable_id
      rw [Measure.map_id] at hprod2
      rw [← hcProp, RealCircuit.toScalarKernel_apply, hprod2,
        Measure.map_map hm_acc (hm_y.prodMap measurable_id), ← hrand_split.map_eq,
        Measure.map_map (hm_acc.comp (hm_y.prodMap measurable_id)) hrand_split.measurable]
      congr 1
      funext rng
      have hfu : (fun i : Fin (uP + 1) ↦ if hi : i.1 < uP then rng.1 ⟨i.1, by omega⟩
          else rng.1 ⟨uP, by omega⟩) = rng.1 := funext fun i ↦ by
        by_cases hi : i.1 < uP
        · simp [hi]
        · simp only [hi, ↓reduceDIte]; exact congrArg rng.1 (Fin.ext (by dsimp; omega))
      have hEv := evalDet_rejStepCircuit cProp cDens cS M x yTail
        (fun i : Fin uP ↦ rng.1 ⟨i.1, by omega⟩) (rng.1 ⟨uP, by omega⟩) rng.2.1
      have hsub : rng.2.2 = (fun i ↦ Fin.elim0 i) := funext fun i ↦ Fin.elim0 i
      simp only [hfu, hsub, finOneEquiv_apply, Function.comp_apply] at hEv ⊢
      have hacc_eq : rejAcceptSet (fun b a ↦ cDens.evalDet2 a b)
          (fun b a ↦ cS.evalDet2 a b) M = rejAcceptSet d S M := by
        ext p; simp [mem_rejAcceptSet_iff, hd, hS]
      rw [← hacc_eq]
      exact hEv
    have hm_map : Measurable fun yTail : ℝ ↦ (fun i : Fin 2 ↦ if i.1 = 0 then x else yTail) :=
      measurable_pi_iff.mpr fun i ↦ by
        by_cases hi : i.1 = 0
        · simp only [hi, ↓reduceIte]; exact measurable_const
        · simp only [hi, ↓reduceIte]; exact measurable_id
    have hm_ker : Measurable fun yTail : ℝ ↦
        (rejStepCircuit cProp cDens cS M).toKernel (fun i ↦ if i.1 = 0 then x else yTail) :=
      (rejStepCircuit cProp cDens cS M).toKernel.measurable.comp hm_map
    have hfin : finOneEquiv.symm x 0 = x := rfl
    rw [hfin, Measure.bind_map hm_map.aemeasurable
        (rejStepCircuit cProp cDens cS M).toKernel.measurable.aemeasurable,
      Measure.map_bind hm_ker.aemeasurable finOneEquiv.measurable.aemeasurable]
    have hfun : (fun yTail ↦ ((rejStepCircuit cProp cDens cS M).toKernel
        (fun i ↦ if i.1 = 0 then x else yTail)).map finOneEquiv) =
        fun yTail ↦ ((D x).prod (TauCeti.Probability.uniformMeasure 0 1)).map
          fun q : ℝ × ℝ ↦ if (x, q) ∈ rejAcceptSet d S M then q.1 else yTail :=
      funext hstep
    rw [hfun]
    refine Measure.ext fun s hs ↦ ?_
    have hm_pair : Measurable fun q : (ℝ × ℝ) × ℝ ↦
        if (x, q.1) ∈ rejAcceptSet d S M then q.1.1 else q.2 :=
      Measurable.ite ((measurableSet_rejAcceptSet hd_meas hS_meas M).preimage
        (measurable_const.prodMk measurable_fst))
          (measurable_fst.comp measurable_fst) measurable_snd
    rw [Measure.bind_apply hs (by
      have : Measurable fun yTail : ℝ ↦
          ((D x).prod (TauCeti.Probability.uniformMeasure 0 1)).map
            fun q : ℝ × ℝ ↦ if (x, q) ∈ rejAcceptSet d S M then q.1 else yTail := by
        rw [← hfun]; exact (Measure.measurable_map _ finOneEquiv.measurable).comp hm_ker
      exact this.aemeasurable), Measure.map_apply hm_pair hs]
    have hmeas_ind : AEMeasurable
        (((fun q : (ℝ × ℝ) × ℝ ↦
            if (x, q.1) ∈ rejAcceptSet d S M then q.1.1 else q.2) ⁻¹' s).indicator
          (1 : (ℝ × ℝ) × ℝ → ℝ≥0∞))
        (((D x).prod (TauCeti.Probability.uniformMeasure 0 1)).prod
          (rejKernel D d S M y₀ T x)) :=
      (measurable_const.indicator (hs.preimage hm_pair)).aemeasurable
    rw [← lintegral_indicator_one (hs.preimage hm_pair),
      MeasureTheory.lintegral_prod_symm _ hmeas_ind]
    refine lintegral_congr fun yTail ↦ ?_
    have hm_q : Measurable fun q : ℝ × ℝ ↦ if (x, q) ∈ rejAcceptSet d S M then q.1 else yTail :=
      hm_pair.comp (measurable_id.prodMk measurable_const)
    rw [Measure.map_apply hm_q hs, ← lintegral_indicator_one (hs.preimage hm_q)]
    rfl

/-! ### Nonlinear Gaussian proposal, Hermite, Bell polynomial, and signed-kernel circuits -/

end Papers.arxiv_2510_07250
