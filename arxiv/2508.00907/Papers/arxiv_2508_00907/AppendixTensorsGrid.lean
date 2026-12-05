module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Mata Ali, Jorge Martínez Martín,
   Sergio Muñiz Subiñas, Miguel Franco Hernando, Javier Sedano, Ángel Miguel García-Vico,
   "Prime Factorization Equation from a Tensor Network Perspective", arXiv:2508.00907,
   https://arxiv.org/abs/2508.00907. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2508_00907.BinaryCircuit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Appendix A Tensor Definitions, Grid Architecture, and Unpatched Disproof

This module defines the local indicator tensors of Appendix A ("Tensor network definition") of
*Prime Factorization Equation from a Tensor Network Perspective* (`arXiv:2508.00907`), constructs
the contracted 2D grid tensor network `contractAppendixGrid` and its `GridWires` type,
establishes local carry-arithmetic invariants, and proves that the literal unpatched Appendix A
network `contractAppendixPaper` vanishes identically (`appendixPaperNetwork_eq_zero`).

## Main declarations

- `decodeDim3`, `encodeDim3`: encoding and decoding of dimension-`3` vertical `(c, y)` wires.
- `tensorZ0`, `tensorZk`, `tensorZTop`, `tensorT`, `tensorS`, `tensorK`: initial and interior
  indicator tensors of the multiplication grid.
- `tensorSSatPaper`, `tensorRPostPaper`, `tensorFFinalPaper`: literal boundary tensors from
  Appendix A (`S^{n-1}`, `R^{n-1}`, `F^{n-1}`) with ceiling carry bounds.
- `tensorRPostFloorOnly`, `tensorFFinalFloorOnly`: floor-only intermediate boundary variants
  isolating the missing overflow-bit tracking in `R^{n-1}` and `F^{n-1}`.
- `tensorSSat`, `tensorRPost`, `tensorFFinal`: repaired boundary tensors.
- `tensorT_arith`, `tensorS_arith`, `tensorK_arith`, `tensorSSat_arith`, `tensorRPost_arith`,
  `tensorFFinal_arith`: local carry-conservation and control-bit propagation invariants.
- `GridWires`, `colRows`, `col0Weight`, `colWeight`, `gridWeight`, `contractAppendixGrid`,
  `contractAppendixPaper`, `contractAppendixFloorOnlyR`, `contractAppendixFloorOnlyF`,
  `contractAppendixRepaired`: exact finite-sum contraction of the 2D tensor network.
- `tensorFFinalPaper_eq_zero`, `tensorSSatPaper_sum_zero`, `tensorRPostPaper_sum_zero`,
  `appendixPaperNetwork_eq_zero`, `tensorZkConcat`, `tensorZTopConcat`, `col0WeightConcat`,
  `col0WeightConcat_odd_eq_zero`: formal disproofs of the unpatched Appendix A equations.

## Source correspondence

From `templateArxiv.tex` (`arXiv:2508.00907`, Appendix A ("Tensor network definition"),
lines 514--618):

- Eq. (A.1)--(A.3) (Initial layer, lines 519--540): `tensorZ0`, `tensorZk`, `tensorZTop`,
  together with literal binary-concatenation definitions `tensorZkConcat`, `tensorZTopConcat`,
  `col0WeightConcat`, and disproof `col0WeightConcat_odd_eq_zero`.
- Eq. (A.4)--(A.6) (Presaturation layers, lines 544--571): `tensorT`, `decodeDim3`, `encodeDim3`,
  `tensorS`, `tensorK`, and invariants `tensorT_arith`, `tensorS_arith`, `tensorK_arith`.
- Eq. (A.7) (Saturation layer `S^{n-1}`, lines 575--587): `tensorSSatPaper`, `tensorSSat`, and
  `tensorSSatPaper_sum_zero`.
- Eq. (A.8) (Post-saturation layer `R^{n-1}`, lines 590--602): `tensorRPostPaper`,
  `tensorRPostFloorOnly`, `tensorRPost`, and `tensorRPostPaper_sum_zero`.
- Eq. (A.9) (Final layer `F^{n-1}`, lines 605--618): `tensorFFinalPaper`,
  `tensorFFinalFloorOnly`, `tensorFFinal`, `tensorFFinalPaper_eq_zero`, and
  `appendixPaperNetwork_eq_zero`.

## Formalization notes

1. Eqs. (A.7)--(A.9) write `\lceil \cdot / 2 \rceil = 0` instead of `\lfloor \cdot / 2 \rfloor =
   0`, causing `tensorFFinalPaper_eq_zero`, `appendixPaperNetwork_eq_zero`,
   `tensorSSatPaper_sum_zero`, and `tensorRPostPaper_sum_zero`.
2. Eq. (A.8) uses the incomplete guard `c y_s (l + y) = 0` and drops `y_s` from `\mu`; repaired in
   `tensorRPost` (spurious witness `appendixFloorOnlyR_spurious_93` in `AppendixTensors`).
3. Eq. (A.9) uses the incomplete guard `y_s = 1 \Rightarrow c(l + y) = 0`; repaired in
   `tensorFFinal` (spurious witness `appendixFloorOnlyF_spurious_123` in `AppendixTensors`).
4. Line 515 describes `\mu = jl` as binary concatenation, whereas Eqs. (A.2)--(A.3) use a
   dimension-2 wire `j * l` (`col0WeightConcat_odd_eq_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2508_00907

/-! ### Dimension-3 Carry/Control Encoding and Elementary Helpers -/

/-- Decode a dimension-`3` vertical wire value `j : Fin 3` into `(c, y)` where
`c = ⌈j / 2⌉ = (j + 1) / 2` is the control bit and `y = j - c` is the incoming carry bit. -/
def decodeDim3 (j : Fin 3) : ℕ × ℕ :=
  let c := (j.1 + 1) / 2
  (c, j.1 - c)

/-- Definitional unfolding lemma for `decodeDim3`. -/
lemma decodeDim3_def (j : Fin 3) :
    decodeDim3 j = ((j.1 + 1) / 2, j.1 - (j.1 + 1) / 2) := rfl

@[simp, grind =] lemma decodeDim3_zero : decodeDim3 0 = (0, 0) := rfl
@[simp, grind =] lemma decodeDim3_one : decodeDim3 1 = (1, 0) := rfl
@[simp, grind =] lemma decodeDim3_two : decodeDim3 2 = (1, 1) := rfl

/-- Encode a control bit `c` and carry bit `y` (with `c = 0 → y = 0`) into `Fin 3`. -/
def encodeDim3 (c y : ℕ) : Fin 3 :=
  if c = 0 then 0 else if y = 0 then 1 else 2

/-- Definitional unfolding lemma for `encodeDim3`. -/
lemma encodeDim3_def (c y : ℕ) :
    encodeDim3 c y = if c = 0 then 0 else if y = 0 then 1 else 2 := rfl

@[simp, grind =] lemma encodeDim3_zero_left (y : ℕ) : encodeDim3 0 y = 0 := rfl
@[simp, grind =] lemma encodeDim3_one_zero : encodeDim3 1 0 = 1 := rfl
@[simp, grind =] lemma encodeDim3_one_one : encodeDim3 1 1 = 2 := rfl

/-- Encoding `decodeDim3 j` recovers `j`. -/
@[simp, grind =] theorem encodeDim3_decodeDim3 (j : Fin 3) :
    encodeDim3 (decodeDim3 j).1 (decodeDim3 j).2 = j := by
  fin_cases j <;> rfl

/-- Bounds and coupling invariant satisfied by `decodeDim3 j` for every `j : Fin 3`. -/
theorem decodeDim3_prop (j : Fin 3) :
    (decodeDim3 j).1 ≤ 1 ∧ (decodeDim3 j).2 ≤ 1 ∧
      ((decodeDim3 j).1 = 0 → (decodeDim3 j).2 = 0) := by
  fin_cases j <;> simp

/-- Decoding `encodeDim3 c y` recovers `(c, y)` whenever `c ≤ 1`, `y ≤ 1`, and `c = 0 → y = 0`. -/
theorem decodeDim3_encodeDim3 {c y : ℕ} (hc : c ≤ 1) (hy : y ≤ 1) (hcy : c = 0 → y = 0) :
    decodeDim3 (encodeDim3 c y) = (c, y) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl
  · simp [hcy rfl]
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hy with rfl | rfl <;> rfl

/-- Numeric value `(encodeDim3 c y).1 = c * (1 + y)` for valid `(c, y)` pairs. -/
theorem val_encodeDim3 {c y : ℕ} (hc : c ≤ 1) (hy : y ≤ 1) (hcy : c = 0 → y = 0) :
    (encodeDim3 c y).1 = c * (1 + y) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl
  · simp
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hy with rfl | rfl <;> rfl

private lemma ite_one_zero_eq_one_iff (P : Prop) [Decidable P] :
    (if P then (1 : ℝ) else 0) = 1 ↔ P := by
  split_ifs with h <;> simp [h]

private lemma ite_one_zero_ne_zero_iff (P : Prop) [Decidable P] :
    (if P then (1 : ℝ) else 0) ≠ 0 ↔ P := by
  split_ifs with h <;> simp [h]

private lemma ite_one_zero_mul (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then (1 : ℝ) else 0) * (if Q then (1 : ℝ) else 0) =
      if P ∧ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma prod_ite_one_zero {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (∏ x : α, (if P x then (1 : ℝ) else 0)) = if ∀ x : α, P x then 1 else 0 := by
  classical
  by_cases h : ∀ x : α, P x
  · simp [h]
  · simp only [h, ↓reduceIte]
    obtain ⟨x₀, hx₀⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ x₀) (by simp [hx₀])

/-! ### Local Indicator Tensors of Appendix A -/

/-- Initial-layer bottom tensor `Z^0` enforcing `nu = j` and `mu = j`. -/
def tensorZ0 (j mu nu : Fin 2) : ℝ :=
  if nu = j ∧ mu = j then 1 else 0

/-- Initial-layer intermediate tensor `Z^k` enforcing `nu = j` and `mu = j * l`. -/
def tensorZk (j l mu nu : Fin 2) : ℝ :=
  if nu = j ∧ mu.1 = j.1 * l.1 then 1 else 0

/-- Initial-layer top tensor `Z^{\lceil n/2 \rceil}` enforcing `l < 2` and `mu = j * l`. -/
def tensorZTop (j mu : Fin 2) (l : Fin 4) : ℝ :=
  if l.1 < 2 ∧ mu.1 = j.1 * l.1 then 1 else 0

/-- Column-bottom half-adder tensor `T^k` enforcing `mu = i ⊕ j` and `nu = j * (i + 1)`. -/
def tensorT (i j mu : Fin 2) (nu : Fin 3) : ℝ :=
  if mu.1 = (i.1 + j.1) % 2 ∧ nu.1 = j.1 * (i.1 + 1) then 1 else 0

/-- Interior controlled full-adder tensor `S^k` decoding `(c, y) = decodeDim3 j` and outputting
sum bit `mu`, vertical `(c, carryOut)` wire `nu`, and diagonal copy `eta = l`. -/
def tensorS (i : Fin 2) (j : Fin 3) (l mu : Fin 2) (nu : Fin 3) (eta : Fin 2) : ℝ :=
  let c := (j.1 + 1) / 2
  let y := j.1 - c
  if mu.1 = (i.1 + c * ((l.1 + y) % 2)) % 2 ∧
      nu.1 = c * (1 + (i.1 + l.1 + y) / 2) ∧ eta = l then 1 else 0

/-- Presaturation top tensor `K^k` adding the top partial-sum bit `y_i = l / 2` with `c * y_l`
and carry `y`, outputting horizontal sum bit `mu` and top diagonal `(carryOut, y_l)` in `eta`. -/
def tensorK (j : Fin 3) (l : Fin 4) (mu : Fin 2) (eta : Fin 4) : ℝ :=
  let c := (j.1 + 1) / 2
  let y := j.1 - c
  let yi := l.1 / 2
  let yl := l.1 % 2
  if mu.1 = (yi + c * ((yl + y) % 2)) % 2 ∧
      eta.1 = 2 * ((yi + c * (yl + y)) / 2) + yl then 1 else 0

/-- Literal Appendix A saturation top tensor `S^{n-1}` using the ceiling carry condition
`⌈(y_i + c(y_l + y)) / 2⌉ = 0`. -/
def tensorSSatPaper (j : Fin 3) (l mu : Fin 4) : ℝ :=
  let c := (j.1 + 1) / 2
  let y := j.1 - c
  let yi := l.1 / 2
  let yl := l.1 % 2
  if (yi + c * (yl + y) + 1) / 2 = 0 ∧
      mu.1 = 2 * yl + (yi + c * ((yl + y) % 2)) % 2 then 1 else 0

/-- Repaired saturation top tensor `S^{n-1}` enforcing zero carry-out `⌊(y_i + c(y_l + y)) / 2⌋ = 0`
and forwarding `(y_l, sumBit)` in `mu`. -/
def tensorSSat (j : Fin 3) (l mu : Fin 4) : ℝ :=
  let c := (j.1 + 1) / 2
  let y := j.1 - c
  let yi := l.1 / 2
  let yl := l.1 % 2
  if (yi + c * (yl + y)) / 2 = 0 ∧
      mu.1 = 2 * yl + (yi + c * ((yl + y) % 2)) % 2 then 1 else 0

/-- Literal Appendix A post-saturation top tensor `R^{n-1}` with ceiling carry condition,
incomplete overflow guard `c * y_s * (l + y) = 0`, and unpropagated flag `mu = 2 * l + ...`. -/
def tensorRPostPaper (i : Fin 4) (j : Fin 3) (l : Fin 2) (mu : Fin 4) : ℝ :=
  let c := (j.1 + 1) / 2
  let y := j.1 - c
  let ys := i.1 / 2
  let yi := i.1 % 2
  if c * ys * (l.1 + y) = 0 ∧ (yi + c * (l.1 + y) + 1) / 2 = 0 ∧
      mu.1 = 2 * l.1 + (yi + c * ((l.1 + y) % 2)) % 2 then 1 else 0

/-- Floor-only intermediate post-saturation tensor `R^{n-1}` retaining the paper's incomplete
overflow guard `c * y_s * (l + y) = 0` and flag-dropping output `mu = 2 * l + ...`. -/
def tensorRPostFloorOnly (i : Fin 4) (j : Fin 3) (l : Fin 2) (mu : Fin 4) : ℝ :=
  let c := (j.1 + 1) / 2
  let y := j.1 - c
  let ys := i.1 / 2
  let yi := i.1 % 2
  if c * ys * (l.1 + y) = 0 ∧ (yi + c * (l.1 + y)) / 2 = 0 ∧
      mu.1 = 2 * l.1 + (yi + c * ((l.1 + y) % 2)) % 2 then 1 else 0

/-- Repaired post-saturation top tensor `R^{n-1}` enforcing `c * y_s = 0`, zero carry-out
`⌊(y_i + c(l + y)) / 2⌋ = 0`, and cumulative overflow flag `mu = 2 * max y_s l + sumBit`. -/
def tensorRPost (i : Fin 4) (j : Fin 3) (l : Fin 2) (mu : Fin 4) : ℝ :=
  let c := (j.1 + 1) / 2
  let y := j.1 - c
  let ys := i.1 / 2
  let yi := i.1 % 2
  if c * ys = 0 ∧ (yi + c * (l.1 + y)) / 2 = 0 ∧
      mu.1 = 2 * max ys l.1 + (yi + c * ((l.1 + y) % 2)) % 2 then 1 else 0

/-- Literal Appendix A final top tensor `F^{n-1}` with ceiling carry condition and incomplete
overflow guard `y_s = 1 → c * (l + y) = 0`. -/
def tensorFFinalPaper (i : Fin 4) (j : Fin 3) (l : Fin 2) : ℝ :=
  let c := (j.1 + 1) / 2
  let y := j.1 - c
  let ys := i.1 / 2
  let yi := i.1 % 2
  if (ys = 1 → c * (l.1 + y) = 0) ∧ (yi + c * (l.1 + y) + 1) / 2 = 0 ∧
      (yi + c * ((l.1 + y) % 2)) % 2 = 1 then 1 else 0

/-- Floor-only intermediate final top tensor `F^{n-1}` retaining the paper's incomplete overflow
guard `y_s = 1 → c * (l + y) = 0`. -/
def tensorFFinalFloorOnly (i : Fin 4) (j : Fin 3) (l : Fin 2) : ℝ :=
  let c := (j.1 + 1) / 2
  let y := j.1 - c
  let ys := i.1 / 2
  let yi := i.1 % 2
  if (ys = 1 → c * (l.1 + y) = 0) ∧ (yi + c * (l.1 + y)) / 2 = 0 ∧
      (yi + c * ((l.1 + y) % 2)) % 2 = 1 then 1 else 0

/-- Repaired final top tensor `F^{n-1}` enforcing `y_s = 1 → c = 0`, zero carry-out
`⌊(y_i + c(l + y)) / 2⌋ = 0`, and output bit `N_{n-1} = 1`. -/
def tensorFFinal (i : Fin 4) (j : Fin 3) (l : Fin 2) : ℝ :=
  let c := (j.1 + 1) / 2
  let y := j.1 - c
  let ys := i.1 / 2
  let yi := i.1 % 2
  if (ys = 1 → c = 0) ∧ (yi + c * (l.1 + y)) / 2 = 0 ∧
      (yi + c * ((l.1 + y) % 2)) % 2 = 1 then 1 else 0

/-! ### Local Carry-Arithmetic Invariants and Paper Discrepancies -/

/-- Equivalence characterizing `tensorT i j mu nu = 1` in terms of `encodeDim3`. -/
theorem tensorT_eq_one_iff (i j mu : Fin 2) (nu : Fin 3) :
    tensorT i j mu nu = 1 ↔
      mu.1 = (i.1 + j.1) % 2 ∧ nu = encodeDim3 j.1 ((i.1 + j.1) / 2) := by
  rw [tensorT, ite_one_zero_eq_one_iff]
  fin_cases j <;> fin_cases i <;> fin_cases nu <;> simp

/-- Every nonzero entry of `tensorT` satisfies exact carry conservation
`i + j * 1 = mu + 2 * carryOut` and `c = j`. -/
theorem tensorT_arith {i j mu : Fin 2} {nu : Fin 3} (h : tensorT i j mu nu = 1) :
    let (c, carryOut) := decodeDim3 nu
    c = j.1 ∧ (c = 0 → carryOut = 0) ∧ carryOut ≤ 1 ∧ i.1 + j.1 * 1 = mu.1 + 2 * carryOut := by
  rw [tensorT_eq_one_iff] at h
  rcases h with ⟨hmu, hnu⟩
  subst hnu
  fin_cases j <;> fin_cases i <;> simp_all

/-- Equivalence characterizing `tensorS i j l mu nu eta = 1` in terms of `decodeDim3` and
`encodeDim3`. -/
theorem tensorS_eq_one_iff (i : Fin 2) (j : Fin 3) (l mu : Fin 2) (nu : Fin 3) (eta : Fin 2) :
    tensorS i j l mu nu eta = 1 ↔
      let (c, carryIn) := decodeDim3 j
      mu.1 = (i.1 + c * l.1 + carryIn) % 2 ∧
        nu = encodeDim3 c ((i.1 + c * l.1 + carryIn) / 2) ∧ eta = l := by
  rw [tensorS, ite_one_zero_eq_one_iff]
  fin_cases j <;> fin_cases i <;> fin_cases l <;> fin_cases nu <;> simp

/-- Every nonzero entry of `tensorS` satisfies exact carry conservation
`i + c * l + carryIn = mu + 2 * carryOut`, `cOut = c`, and `eta = l`. -/
theorem tensorS_arith {i : Fin 2} {j : Fin 3} {l mu : Fin 2} {nu : Fin 3} {eta : Fin 2}
    (h : tensorS i j l mu nu eta = 1) :
    let (c, carryIn) := decodeDim3 j
    let (cOut, carryOut) := decodeDim3 nu
    cOut = c ∧ eta = l ∧ (cOut = 0 → carryOut = 0) ∧ carryOut ≤ 1 ∧
      i.1 + c * l.1 + carryIn = mu.1 + 2 * carryOut := by
  rw [tensorS_eq_one_iff] at h
  rcases h with ⟨hmu, hnu, heta⟩
  subst hnu
  fin_cases j <;> fin_cases i <;> fin_cases l <;> simp_all

/-- Equivalence characterizing `tensorK j l mu eta = 1`. -/
theorem tensorK_eq_one_iff (j : Fin 3) (l : Fin 4) (mu : Fin 2) (eta : Fin 4) :
    tensorK j l mu eta = 1 ↔
      let (c, carryIn) := decodeDim3 j
      let inBit := l.1 / 2
      let qBit := l.1 % 2
      mu.1 = (inBit + c * qBit + carryIn) % 2 ∧
        eta.1 = 2 * ((inBit + c * qBit + carryIn) / 2) + qBit := by
  rw [tensorK, ite_one_zero_eq_one_iff]
  fin_cases j
  · simp
  · simp
  · simp; omega

/-- Every nonzero entry of `tensorK` satisfies exact carry conservation
`inBit + c * qBit + carryIn = mu + 2 * carryOut` and `qOut = qBit`. -/
theorem tensorK_arith {j : Fin 3} {l : Fin 4} {mu : Fin 2} {eta : Fin 4}
    (h : tensorK j l mu eta = 1) :
    let (c, carryIn) := decodeDim3 j
    let inBit := l.1 / 2
    let qBit := l.1 % 2
    let carryOut := eta.1 / 2
    let qOut := eta.1 % 2
    qOut = qBit ∧ carryOut ≤ 1 ∧ inBit + c * qBit + carryIn = mu.1 + 2 * carryOut := by
  rw [tensorK_eq_one_iff] at h
  fin_cases j <;> dsimp only at h ⊢ <;> omega

/-- Equivalence characterizing `tensorSSat j l mu = 1`. -/
theorem tensorSSat_eq_one_iff (j : Fin 3) (l mu : Fin 4) :
    tensorSSat j l mu = 1 ↔
      let (c, carryIn) := decodeDim3 j
      let inBit := l.1 / 2
      let qBit := l.1 % 2
      (inBit + c * qBit + carryIn) / 2 = 0 ∧
        mu.1 = 2 * qBit + (inBit + c * qBit + carryIn) % 2 := by
  rw [tensorSSat, ite_one_zero_eq_one_iff]
  fin_cases j
  · simp
  · simp
  · simp; omega

/-- Every nonzero entry of `tensorSSat` has zero carry-out (`inBit + c * qBit + carryIn = outBit`)
and preserves `qOut = qBit`. -/
theorem tensorSSat_arith {j : Fin 3} {l mu : Fin 4} (h : tensorSSat j l mu = 1) :
    let (c, carryIn) := decodeDim3 j
    let inBit := l.1 / 2
    let qBit := l.1 % 2
    let qOut := mu.1 / 2
    let outBit := mu.1 % 2
    qOut = qBit ∧ inBit + c * qBit + carryIn = outBit := by
  rw [tensorSSat_eq_one_iff] at h
  fin_cases j <;> dsimp only at h ⊢ <;> omega

/-- Equivalence characterizing `tensorRPost i j l mu = 1`. -/
theorem tensorRPost_eq_one_iff (i : Fin 4) (j : Fin 3) (l : Fin 2) (mu : Fin 4) :
    tensorRPost i j l mu = 1 ↔
      let (c, carryIn) := decodeDim3 j
      let ys := i.1 / 2
      let inBit := i.1 % 2
      (ys = 1 → c = 0) ∧ (inBit + c * l.1 + carryIn) / 2 = 0 ∧
        mu.1 = 2 * max ys l.1 + (inBit + c * l.1 + carryIn) % 2 := by
  rw [tensorRPost, ite_one_zero_eq_one_iff]
  fin_cases j <;> dsimp only <;> simp <;> omega

/-- Every nonzero entry of `tensorRPost` enforces `ys = 1 → c = 0`, zero carry-out, and
`ysOut = max ys l`. -/
theorem tensorRPost_arith {i : Fin 4} {j : Fin 3} {l : Fin 2} {mu : Fin 4}
    (h : tensorRPost i j l mu = 1) :
    let (c, carryIn) := decodeDim3 j
    let ys := i.1 / 2
    let inBit := i.1 % 2
    let ysOut := mu.1 / 2
    let outBit := mu.1 % 2
    (ys = 1 → c = 0) ∧ ysOut = max ys l.1 ∧ inBit + c * l.1 + carryIn = outBit := by
  rw [tensorRPost_eq_one_iff] at h
  fin_cases j <;> dsimp only at h ⊢ <;> omega

/-- Equivalence characterizing `tensorFFinal i j l = 1`. -/
theorem tensorFFinal_eq_one_iff (i : Fin 4) (j : Fin 3) (l : Fin 2) :
    tensorFFinal i j l = 1 ↔
      let (c, carryIn) := decodeDim3 j
      let ys := i.1 / 2
      let inBit := i.1 % 2
      (ys = 1 → c = 0) ∧ inBit + c * l.1 + carryIn = 1 := by
  rw [tensorFFinal, ite_one_zero_eq_one_iff]
  fin_cases j <;> dsimp only <;> simp <;> omega

/-- Every nonzero entry of `tensorFFinal` enforces `ys = 1 → c = 0` and exact sum `1`. -/
theorem tensorFFinal_arith {i : Fin 4} {j : Fin 3} {l : Fin 2} (h : tensorFFinal i j l = 1) :
    let (c, carryIn) := decodeDim3 j
    let ys := i.1 / 2
    let inBit := i.1 % 2
    (ys = 1 → c = 0) ∧ inBit + c * l.1 + carryIn = 1 :=
  (tensorFFinal_eq_one_iff i j l).mp h

/-- The literal Appendix A final tensor `F^{n-1}` is identically zero because its ceiling carry
bound forces the output bit to `0` while simultaneously requiring it to equal `1`. -/
theorem tensorFFinalPaper_eq_zero (i : Fin 4) (j : Fin 3) (l : Fin 2) :
    tensorFFinalPaper i j l = 0 := by
  rw [tensorFFinalPaper]
  split_ifs with h
  · exfalso
    fin_cases j <;> dsimp only at h <;> omega
  · rfl

/-- The literal Appendix A saturation tensor `S^{n-1}` forces its output sum bit `mu % 2` to `0`
because its ceiling carry bound forces `y_i + c(y_l + y) = 0`. -/
theorem tensorSSatPaper_sum_zero {j : Fin 3} {l mu : Fin 4} (h : tensorSSatPaper j l mu = 1) :
    mu.1 % 2 = 0 := by
  rw [tensorSSatPaper, ite_one_zero_eq_one_iff] at h
  fin_cases j <;> dsimp only at h <;> omega

/-- The literal Appendix A post-saturation tensor `R^{n-1}` also forces its output sum bit `mu % 2`
to `0` due to its ceiling carry bound. -/
theorem tensorRPostPaper_sum_zero {i : Fin 4} {j : Fin 3} {l : Fin 2} {mu : Fin 4}
    (h : tensorRPostPaper i j l mu = 1) : mu.1 % 2 = 0 := by
  rw [tensorRPostPaper, ite_one_zero_eq_one_iff] at h
  fin_cases j <;> dsimp only at h <;> omega

/-! ### 2D Grid Architecture and Exact Tensor Network Contraction -/

/-- Number of active bit rows in column `k` of the optimized `n`-bit network. -/
def colRows (n k : ℕ) : ℕ := min ((n + 1) / 2) (n - k)

/-- In column `k ≤ n - ⌈n/2⌉`, the row count equals `⌈n/2⌉`. -/
lemma colRows_eq_m {n k : ℕ} (hk : k ≤ n - (n + 1) / 2) :
    colRows n k = (n + 1) / 2 := by
  simp only [colRows]; omega

/-- In column `k ≥ n - ⌈n/2⌉`, the row count equals `n - k`. -/
lemma colRows_eq_sub {n k : ℕ} (hk : n - (n + 1) / 2 ≤ k) :
    colRows n k = n - k := by
  simp only [colRows]; omega

/-- Every column `k ≤ n - 2` for `n ≥ 5` has at least two active rows. -/
lemma two_le_colRows {n k : ℕ} (hn : 5 ≤ n) (hk : k ≤ n - 2) :
    2 ≤ colRows n k := by
  simp only [colRows]; omega

/-- A column containing at least one intermediate `S^k` row satisfies `k < n - 2`. -/
lemma lt_sub_two_of_lt_colRows_sub_two {n k r : ℕ} (hn : 5 ≤ n)
    (hr : r < colRows n k - 2) : k < n - 2 := by
  simp only [colRows] at hr; omega

/-- Row counts are non-increasing across columns. -/
lemma colRows_le_prev {n k : ℕ} (hk : 1 ≤ k) :
    colRows n k ≤ colRows n (k - 1) := by
  simp only [colRows]; omega

/-- Intermediate row index `r < colRows n k - 2` fits in `colRows n (k + 1) - 1`. -/
lemma lt_colRows_succ_sub_one {n k r : ℕ} (hn : 5 ≤ n)
    (hr : r < colRows n k - 2) : r < colRows n (k + 1) - 1 := by
  simp only [colRows] at hr ⊢; omega

/-- Complete internal-wire assignment for the contracted Appendix A 2D tensor network on `n` bits.
-/
structure GridWires (n : ℕ) where
  /-- Vertical `p_0`-propagation wires inside column `0` (`Fin 2`). -/
  vZ : Fin ((n + 1) / 2 - 1) → Fin 2
  /-- Vertical `(p_k, carry)` wires inside columns `1 ≤ k ≤ n - 2` (`Fin 3`). -/
  vCol : (k : Fin (n - 2)) → Fin (colRows n (k.1 + 1) - 1) → Fin 3
  /-- Horizontal `Fin 2` partial-sum wires from column `k` (`0 ≤ k ≤ n - 3`) to column `k + 1`. -/
  hWire : (k : Fin (n - 2)) → Fin (colRows n (k.1 + 1) - 1) → Fin 2
  /-- Top horizontal `Fin 4` wires `(y_s, sum_{n-1})` from columns `kSat ≤ k ≤ n - 3`. -/
  hTop : Fin (n - 2 - (n - (n + 1) / 2)) → Fin 4
  /-- Diagonal `Fin 2` wires propagating `q_r` out of columns `1 ≤ k ≤ n - 3`. -/
  dWire : (k : Fin (n - 3)) → Fin (colRows n (k.1 + 1) - 2) → Fin 2
  /-- Top diagonal `Fin 4` wires `(carry_{k+m}, q_{m-1})` out of columns `0 ≤ k < kSat`. -/
  dTop : Fin (n - (n + 1) / 2) → Fin 4
  deriving DecidableEq

/-- Explicit equivalence flattening `GridWires n` into nested finite products for `Fintype`. -/
def gridWiresEquiv (n : ℕ) :
    GridWires n ≃
      (Fin ((n + 1) / 2 - 1) → Fin 2) ×
      ((k : Fin (n - 2)) → Fin (colRows n (k.1 + 1) - 1) → Fin 3) ×
      ((k : Fin (n - 2)) → Fin (colRows n (k.1 + 1) - 1) → Fin 2) ×
      (Fin (n - 2 - (n - (n + 1) / 2)) → Fin 4) ×
      ((k : Fin (n - 3)) → Fin (colRows n (k.1 + 1) - 2) → Fin 2) ×
      (Fin (n - (n + 1) / 2) → Fin 4) where
  toFun w := ⟨w.vZ, w.vCol, w.hWire, w.hTop, w.dWire, w.dTop⟩
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite enumeration instance for `GridWires n` via `gridWiresEquiv`. -/
instance instFintypeGridWires (n : ℕ) : Fintype (GridWires n) :=
  Fintype.ofEquiv _ (gridWiresEquiv n).symm

/-- Extensionality for `GridWires n`. -/
lemma GridWires.ext {n : ℕ} {w₁ w₂ : GridWires n}
    (hvZ : w₁.vZ = w₂.vZ) (hvCol : w₁.vCol = w₂.vCol) (hhWire : w₁.hWire = w₂.hWire)
    (hhTop : w₁.hTop = w₂.hTop) (hdWire : w₁.dWire = w₂.dWire) (hdTop : w₁.dTop = w₂.dTop) :
    w₁ = w₂ := by
  cases w₁; cases w₂
  simp only at hvZ hvCol hhWire hhTop hdWire hdTop
  subst hvZ hvCol hhWire hhTop hdWire hdTop
  rfl

/-- Product of the initial-layer tensors (`Z^0`, intermediate `Z^r`, and `Z^{\lceil n/2 \rceil}`
with external `q_{m-1}` projection) in column `0`. -/
noncomputable def col0Weight (n : ℕ) (hn : 5 ≤ n) (N : ℕ) (p : Fin (2 ^ (n - 1)))
    (q : Fin (2 ^ ((n + 1) / 2))) (w : GridWires n) : ℝ :=
  let m := (n + 1) / 2
  let p0 := boolToFin2 (p.1.testBit 0)
  let n0 := boolToFin2 (N.testBit 0)
  let qTop := boolToFin2 (q.1.testBit (m - 1))
  let d0 := w.dTop ⟨0, by omega⟩
  tensorZ0 p0 n0 (w.vZ ⟨0, by omega⟩) *
    (∏ r : Fin (m - 2),
      tensorZk (w.vZ ⟨r.1, by omega⟩) (boolToFin2 (q.1.testBit (r.1 + 1)))
        (w.hWire ⟨0, by omega⟩
          ⟨r.1, by dsimp only; rw [colRows_eq_m (by omega)]; dsimp only [m]; omega⟩)
        (w.vZ ⟨r.1 + 1, by omega⟩)) *
    (if d0.1 % 2 = qTop.1 then (1 : ℝ) else 0) *
    tensorZTop (w.vZ ⟨m - 2, by omega⟩)
      (w.hWire ⟨0, by omega⟩
        ⟨m - 2, by dsimp only; rw [colRows_eq_m (by omega)]; dsimp only [m]; omega⟩) d0

/-- Bottom half-adder tensor `T^k` factor in column `k = kIdx + 1`. -/
noncomputable def colTVal (n : ℕ) (hn : 5 ≤ n) (N : ℕ) (p : Fin (2 ^ (n - 1)))
    (w : GridWires n) (kIdx : Fin (n - 2)) : ℝ :=
  let k := kIdx.1 + 1
  have hcr : 2 ≤ colRows n k := two_le_colRows hn (by omega)
  tensorT (w.hWire ⟨kIdx.1, kIdx.isLt⟩ ⟨0, by dsimp only; change 0 < colRows n k - 1; omega⟩)
    (boolToFin2 (p.1.testBit k)) (boolToFin2 (N.testBit k))
    (w.vCol kIdx ⟨0, by change 0 < colRows n k - 1; omega⟩)

/-- Intermediate `S^k` tensor factor at row `rIdx + 1` in column `k = kIdx + 1`. -/
noncomputable def colSFactor (n : ℕ) (hn : 5 ≤ n) (q : Fin (2 ^ ((n + 1) / 2)))
    (w : GridWires n) (kIdx : Fin (n - 2)) (rIdx : Fin (colRows n (kIdx.1 + 1) - 2)) : ℝ :=
  have hk_lt : kIdx.1 + 1 < n - 2 := lt_sub_two_of_lt_colRows_sub_two hn rIdx.isLt
  have hr_prev : rIdx.1 < colRows n (kIdx.1 + 1 - 1) - 2 :=
    lt_of_lt_of_le rIdx.isLt (Nat.sub_le_sub_right (colRows_le_prev (by omega)) 2)
  have hr_next : rIdx.1 < colRows n (kIdx.1 + 1 + 1) - 1 := lt_colRows_succ_sub_one hn rIdx.isLt
  let qIn : Fin 2 :=
    if _ : kIdx.1 = 0 then boolToFin2 (q.1.testBit (rIdx.1 + 1))
    else w.dWire ⟨kIdx.1 - 1, by omega⟩
      ⟨rIdx.1, by dsimp only; rw [show kIdx.1 - 1 + 1 = kIdx.1 + 1 - 1 by omega]; omega⟩
  tensorS
    (w.hWire ⟨kIdx.1, kIdx.isLt⟩
      ⟨rIdx.1 + 1, by dsimp only; have := rIdx.isLt; omega⟩)
    (w.vCol kIdx ⟨rIdx.1, by have := rIdx.isLt; omega⟩) qIn
    (w.hWire ⟨kIdx.1 + 1, by omega⟩
      ⟨rIdx.1, by dsimp only; rw [show kIdx.1 + 1 + 1 = (kIdx.1 + 1) + 1 by omega]; exact hr_next⟩)
    (w.vCol kIdx ⟨rIdx.1 + 1, by have := rIdx.isLt; omega⟩)
    (w.dWire ⟨kIdx.1, by omega⟩ rIdx)

/-- Product of all intermediate `S^k` tensors in column `k = kIdx + 1`. -/
noncomputable def colSProd (n : ℕ) (hn : 5 ≤ n) (q : Fin (2 ^ ((n + 1) / 2)))
    (w : GridWires n) (kIdx : Fin (n - 2)) : ℝ :=
  ∏ rIdx : Fin (colRows n (kIdx.1 + 1) - 2), colSFactor n hn q w kIdx rIdx

/-- Top boundary tensor (`K^k`, `sSat`, `rPost`, or `fFinal`) in column `k = kIdx + 1`. -/
noncomputable def colTopVal (sSat : Fin 3 → Fin 4 → Fin 4 → ℝ)
    (rPost : Fin 4 → Fin 3 → Fin 2 → Fin 4 → ℝ)
    (fFinal : Fin 4 → Fin 3 → Fin 2 → ℝ)
    (n : ℕ) (hn : 5 ≤ n) (w : GridWires n) (kIdx : Fin (n - 2)) : ℝ :=
  let m := (n + 1) / 2
  let kSat := n - m
  let k := kIdx.1 + 1
  if hk1 : k < kSat then
    have hcrk : colRows n k = m := colRows_eq_m (by omega)
    have hcrk1 : colRows n (k + 1) = m := colRows_eq_m (by omega)
    tensorK (w.vCol kIdx ⟨m - 2, by rw [hcrk]; dsimp only [m]; omega⟩)
      (w.dTop ⟨kIdx.1, by omega⟩)
      (w.hWire ⟨kIdx.1 + 1, by omega⟩
        ⟨m - 2, by
          dsimp only; rw [show kIdx.1 + 1 + 1 = k + 1 by omega, hcrk1]; dsimp only [m]; omega⟩)
      (w.dTop ⟨k, by omega⟩)
  else if hk2 : k = kSat then
    have hcrk : colRows n k = m := colRows_eq_m (by omega)
    sSat (w.vCol kIdx ⟨m - 2, by rw [hcrk]; dsimp only [m]; omega⟩) (w.dTop ⟨kIdx.1, by omega⟩)
      (w.hTop ⟨0, by omega⟩)
  else if hk3 : k < n - 2 then
    have hcrk : colRows n k = n - k := colRows_eq_sub (by omega)
    have hcrkp : colRows n (k - 1) = n - (k - 1) := colRows_eq_sub (by omega)
    rPost (w.hTop ⟨k - 1 - kSat, by omega⟩)
      (w.vCol kIdx ⟨colRows n k - 2, by rw [hcrk]; omega⟩)
      (w.dWire ⟨kIdx.1 - 1, by omega⟩
        ⟨colRows n k - 2, by
          dsimp only; rw [show kIdx.1 - 1 + 1 = k - 1 by omega, hcrk, hcrkp]; omega⟩)
      (w.hTop ⟨k - kSat, by omega⟩)
  else
    have hcrk : colRows n k = 2 := by rw [colRows_eq_sub (by omega)]; omega
    have hcrkp : colRows n (k - 1) = 3 := by rw [colRows_eq_sub (by omega)]; omega
    fFinal (w.hTop ⟨n - 3 - kSat, by omega⟩)
      (w.vCol kIdx ⟨0, by rw [hcrk]; omega⟩)
      (w.dWire ⟨n - 4, by omega⟩
        ⟨0, by dsimp only; rw [show n - 4 + 1 = k - 1 by omega, hcrkp]; omega⟩)

/-- Product of the local tensors in column `k = kIdx + 1` (`1 ≤ k ≤ n - 2`): bottom `T^k`,
intermediate `S^k` rows, and top boundary tensor (`K^k`, `sSat`, `rPost`, or `fFinal`). -/
noncomputable def colWeight (sSat : Fin 3 → Fin 4 → Fin 4 → ℝ)
    (rPost : Fin 4 → Fin 3 → Fin 2 → Fin 4 → ℝ)
    (fFinal : Fin 4 → Fin 3 → Fin 2 → ℝ)
    (n : ℕ) (hn : 5 ≤ n) (N : ℕ) (p : Fin (2 ^ (n - 1))) (q : Fin (2 ^ ((n + 1) / 2)))
    (w : GridWires n) (kIdx : Fin (n - 2)) : ℝ :=
  colTVal n hn N p w kIdx * colSProd n hn q w kIdx * colTopVal sSat rPost fFinal n hn w kIdx

/-- Total weight (product of all local indicator tensors) on wire assignment `w : GridWires n`. -/
noncomputable def gridWeight (sSat : Fin 3 → Fin 4 → Fin 4 → ℝ)
    (rPost : Fin 4 → Fin 3 → Fin 2 → Fin 4 → ℝ)
    (fFinal : Fin 4 → Fin 3 → Fin 2 → ℝ)
    (n : ℕ) (hn : 5 ≤ n) (N : ℕ) (p : Fin (2 ^ (n - 1))) (q : Fin (2 ^ ((n + 1) / 2)))
    (w : GridWires n) : ℝ :=
  col0Weight n hn N p q w * ∏ kIdx : Fin (n - 2), colWeight sSat rPost fFinal n hn N p q w kIdx

/-- Contraction of the Appendix A 2D tensor network over all internal wires `w : GridWires n`,
parameterized by the boundary tensors `(sSat, rPost, fFinal)`. Returns `0` when `n < 5`. -/
noncomputable def contractAppendixGrid (sSat : Fin 3 → Fin 4 → Fin 4 → ℝ)
    (rPost : Fin 4 → Fin 3 → Fin 2 → Fin 4 → ℝ)
    (fFinal : Fin 4 → Fin 3 → Fin 2 → ℝ)
    (n N : ℕ) (p : Fin (2 ^ (n - 1))) (q : Fin (2 ^ ((n + 1) / 2))) : ℝ :=
  if hn : 5 ≤ n then
    ∑ w : GridWires n, gridWeight sSat rPost fFinal n hn N p q w
  else 0

/-- Contracted network using the literal Appendix A boundary tensors. -/
noncomputable abbrev contractAppendixPaper (n N : ℕ) (p : Fin (2 ^ (n - 1)))
    (q : Fin (2 ^ ((n + 1) / 2))) : ℝ :=
  contractAppendixGrid tensorSSatPaper tensorRPostPaper tensorFFinalPaper n N p q

/-- Contracted network using repaired `S^{n-1}` and `F^{n-1}` together with floor-only `R^{n-1}`.
-/
noncomputable abbrev contractAppendixFloorOnlyR (n N : ℕ) (p : Fin (2 ^ (n - 1)))
    (q : Fin (2 ^ ((n + 1) / 2))) : ℝ :=
  contractAppendixGrid tensorSSat tensorRPostFloorOnly tensorFFinal n N p q

/-- Contracted network using repaired `S^{n-1}` and `R^{n-1}` together with floor-only `F^{n-1}`.
-/
noncomputable abbrev contractAppendixFloorOnlyF (n N : ℕ) (p : Fin (2 ^ (n - 1)))
    (q : Fin (2 ^ ((n + 1) / 2))) : ℝ :=
  contractAppendixGrid tensorSSat tensorRPost tensorFFinalFloorOnly n N p q

/-- Contracted network using the repaired boundary tensors `tensorSSat`, `tensorRPost`, and
`tensorFFinal`. -/
noncomputable abbrev contractAppendixRepaired (n N : ℕ) (p : Fin (2 ^ (n - 1)))
    (q : Fin (2 ^ ((n + 1) / 2))) : ℝ :=
  contractAppendixGrid tensorSSat tensorRPost tensorFFinal n N p q

/-- The literal Appendix A contracted tensor network vanishes identically for all `n ≥ 5`, `N`,
`p`, and `q`, because `tensorFFinalPaper` is identically zero. -/
theorem appendixPaperNetwork_eq_zero {n : ℕ} (hn : 5 ≤ n) (N : ℕ) (p : Fin (2 ^ (n - 1)))
    (q : Fin (2 ^ ((n + 1) / 2))) : contractAppendixPaper n N p q = 0 := by
  simp only [contractAppendixPaper, contractAppendixGrid, hn, ↓reduceDIte]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  have hk_last : n - 3 < n - 2 := by omega
  let kLast : Fin (n - 2) := ⟨n - 3, hk_last⟩
  have htop : colTopVal tensorSSatPaper tensorRPostPaper tensorFFinalPaper n hn w kLast = 0 := by
    dsimp only [colTopVal, kLast]
    have h1 : ¬ ((n - 3) + 1 < n - (n + 1) / 2) := by omega
    have h2 : ¬ ((n - 3) + 1 = n - (n + 1) / 2) := by omega
    have h3 : ¬ ((n - 3) + 1 < n - 2) := by omega
    simp only [h1, h2, h3, ↓reduceDIte, tensorFFinalPaper_eq_zero]
  have hcol : colWeight tensorSSatPaper tensorRPostPaper tensorFFinalPaper n hn N p q w kLast =
      0 := by
    rw [colWeight, htop, mul_zero]
  rw [gridWeight, Finset.prod_eq_zero (Finset.mem_univ kLast) hcol, mul_zero]

/-- Literal binary-concatenation interpretation (`μ = 2 * j + l`) of the initial-layer tensor
`Z^k_{2×2×2×2}` from the Appendix A preamble remark. -/
def tensorZkConcat (j l mu nu : Fin 2) : ℝ :=
  if nu = j ∧ mu.1 = 2 * j.1 + l.1 then 1 else 0

/-- Literal binary-concatenation interpretation (`μ = 2 * j + l`) of the initial-layer top tensor
`Z^{\lceil n/2 \rceil}_{2×2×4}`. -/
def tensorZTopConcat (j mu : Fin 2) (l : Fin 4) : ℝ :=
  if l.1 < 2 ∧ mu.1 = 2 * j.1 + l.1 then 1 else 0

/-- When `j = 1`, binary concatenation `2 * j + l ≥ 2` cannot lie in `Fin 2`, so `tensorZkConcat`
vanishes identically. -/
theorem tensorZkConcat_one_left (l mu nu : Fin 2) : tensorZkConcat 1 l mu nu = 0 := by
  rw [tensorZkConcat]
  split_ifs with h
  · have hlt := mu.isLt
    omega
  · rfl

/-- When `j = 1`, binary concatenation `2 * j + l ≥ 2` cannot lie in `Fin 2`, so
`tensorZTopConcat` vanishes identically. -/
theorem tensorZTopConcat_one_left (mu : Fin 2) (l : Fin 4) : tensorZTopConcat 1 mu l = 0 := by
  rw [tensorZTopConcat]
  split_ifs with h
  · have hlt := mu.isLt
    omega
  · rfl

/-- Initial-layer column `0` weight using the literal binary-concatenation tensors `tensorZkConcat`
and `tensorZTopConcat`. -/
noncomputable def col0WeightConcat (n : ℕ) (hn : 5 ≤ n) (N : ℕ) (p : Fin (2 ^ (n - 1)))
    (q : Fin (2 ^ ((n + 1) / 2))) (w : GridWires n) : ℝ :=
  let m := (n + 1) / 2
  let p0 := boolToFin2 (p.1.testBit 0)
  let n0 := boolToFin2 (N.testBit 0)
  let qTop := boolToFin2 (q.1.testBit (m - 1))
  let d0 := w.dTop ⟨0, by omega⟩
  tensorZ0 p0 n0 (w.vZ ⟨0, by omega⟩) *
    (∏ r : Fin (m - 2),
      tensorZkConcat (w.vZ ⟨r.1, by omega⟩) (boolToFin2 (q.1.testBit (r.1 + 1)))
        (w.hWire ⟨0, by omega⟩
          ⟨r.1, by dsimp only; rw [colRows_eq_m (by omega)]; dsimp only [m]; omega⟩)
        (w.vZ ⟨r.1 + 1, by omega⟩)) *
    (if d0.1 % 2 = qTop.1 then (1 : ℝ) else 0) *
    tensorZTopConcat (w.vZ ⟨m - 2, by omega⟩)
      (w.hWire ⟨0, by omega⟩
        ⟨m - 2, by dsimp only; rw [colRows_eq_m (by omega)]; dsimp only [m]; omega⟩) d0

/-- Under the literal binary-concatenation reading of `μ = j l` for initial-layer tensors, the
initial column vanishes on every odd `N`, `n ≥ 5`, `p`, `q`, and wire assignment `w`, because
`N_0 = 1` forces `w.vZ 0 = 1` and hence `tensorZkConcat 1 ... = 0`. -/
theorem col0WeightConcat_odd_eq_zero {n : ℕ} (hn : 5 ≤ n) {N : ℕ} (hN_odd : Odd N)
    (p : Fin (2 ^ (n - 1))) (q : Fin (2 ^ ((n + 1) / 2))) (w : GridWires n) :
    col0WeightConcat n hn N p q w = 0 := by
  dsimp only [col0WeightConcat]
  have hN0 : boolToFin2 (N.testBit 0) = 1 := by
    obtain ⟨t, ht⟩ := hN_odd
    simp [Nat.testBit_zero, ht, Nat.add_mod]
  by_cases hv : w.vZ ⟨0, by omega⟩ = 1
  · have hm : 0 < (n + 1) / 2 - 2 := by omega
    have hprod : (∏ r : Fin ((n + 1) / 2 - 2),
        tensorZkConcat (w.vZ ⟨r.1, by omega⟩) (boolToFin2 (q.1.testBit (r.1 + 1)))
          (w.hWire ⟨0, by omega⟩
            ⟨r.1, by dsimp only; rw [colRows_eq_m (by omega)]; omega⟩)
          (w.vZ ⟨r.1 + 1, by omega⟩)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hm⟩ : Fin ((n + 1) / 2 - 2))) ?_
      have hv0 : w.vZ ⟨(⟨0, hm⟩ : Fin ((n + 1) / 2 - 2)).1, by omega⟩ = 1 := hv
      rw [hv0]
      exact tensorZkConcat_one_left _ _ _
    rw [hprod, mul_zero, zero_mul, zero_mul]
  · have hz0 : tensorZ0 (boolToFin2 (p.1.testBit 0)) (boolToFin2 (N.testBit 0))
        (w.vZ ⟨0, by omega⟩) = 0 := by
      rw [tensorZ0, hN0]
      split_ifs with h
      · exact absurd (h.1.trans h.2.symm) hv
      · rfl
    rw [hz0, zero_mul, zero_mul, zero_mul]

/-! ### Definitional Unfolding API -/

/-- Definitional unfolding lemma for `tensorZkConcat`. -/
lemma tensorZkConcat_def (j l mu nu : Fin 2) :
    tensorZkConcat j l mu nu = if nu = j ∧ mu.1 = 2 * j.1 + l.1 then 1 else 0 := rfl

/-- Definitional unfolding lemma for `tensorZTopConcat`. -/
lemma tensorZTopConcat_def (j mu : Fin 2) (l : Fin 4) :
    tensorZTopConcat j mu l = if l.1 < 2 ∧ mu.1 = 2 * j.1 + l.1 then 1 else 0 := rfl

/-- Definitional unfolding lemma for `col0WeightConcat`. -/
lemma col0WeightConcat_def (n : ℕ) (hn : 5 ≤ n) (N : ℕ) (p : Fin (2 ^ (n - 1)))
    (q : Fin (2 ^ ((n + 1) / 2))) (w : GridWires n) :
    col0WeightConcat n hn N p q w =
      (let m := (n + 1) / 2
       let p0 := boolToFin2 (p.1.testBit 0)
       let n0 := boolToFin2 (N.testBit 0)
       let qTop := boolToFin2 (q.1.testBit (m - 1))
       let d0 := w.dTop ⟨0, by omega⟩
       tensorZ0 p0 n0 (w.vZ ⟨0, by omega⟩) *
         (∏ r : Fin (m - 2),
           tensorZkConcat (w.vZ ⟨r.1, by omega⟩) (boolToFin2 (q.1.testBit (r.1 + 1)))
             (w.hWire ⟨0, by omega⟩
               ⟨r.1, by dsimp only; rw [colRows_eq_m (by omega)]; dsimp only [m]; omega⟩)
             (w.vZ ⟨r.1 + 1, by omega⟩)) *
         (if d0.1 % 2 = qTop.1 then (1 : ℝ) else 0) *
         tensorZTopConcat (w.vZ ⟨m - 2, by omega⟩)
           (w.hWire ⟨0, by omega⟩
             ⟨m - 2, by dsimp only; rw [colRows_eq_m (by omega)]; dsimp only [m]; omega⟩) d0) :=
  rfl

/-- Definitional unfolding lemma for `tensorZ0`. -/
lemma tensorZ0_def (j mu nu : Fin 2) :
    tensorZ0 j mu nu = if nu = j ∧ mu = j then 1 else 0 := rfl

/-- Definitional unfolding lemma for `tensorZk`. -/
lemma tensorZk_def (j l mu nu : Fin 2) :
    tensorZk j l mu nu = if nu = j ∧ mu.1 = j.1 * l.1 then 1 else 0 := rfl

/-- Definitional unfolding lemma for `tensorZTop`. -/
lemma tensorZTop_def (j mu : Fin 2) (l : Fin 4) :
    tensorZTop j mu l = if l.1 < 2 ∧ mu.1 = j.1 * l.1 then 1 else 0 := rfl

/-- Definitional unfolding lemma for `tensorT`. -/
lemma tensorT_def (i j mu : Fin 2) (nu : Fin 3) :
    tensorT i j mu nu = if mu.1 = (i.1 + j.1) % 2 ∧ nu.1 = j.1 * (i.1 + 1) then 1 else 0 := rfl

/-- Definitional unfolding lemma for `tensorS`. -/
lemma tensorS_def (i : Fin 2) (j : Fin 3) (l mu : Fin 2) (nu : Fin 3) (eta : Fin 2) :
    tensorS i j l mu nu eta =
      let c := (j.1 + 1) / 2
      let y := j.1 - c
      if mu.1 = (i.1 + c * ((l.1 + y) % 2)) % 2 ∧
          nu.1 = c * (1 + (i.1 + l.1 + y) / 2) ∧ eta = l then 1 else 0 := rfl

/-- Definitional unfolding lemma for `tensorK`. -/
lemma tensorK_def (j : Fin 3) (l : Fin 4) (mu : Fin 2) (eta : Fin 4) :
    tensorK j l mu eta =
      let c := (j.1 + 1) / 2
      let y := j.1 - c
      let yi := l.1 / 2
      let yl := l.1 % 2
      if mu.1 = (yi + c * ((yl + y) % 2)) % 2 ∧
          eta.1 = 2 * ((yi + c * (yl + y)) / 2) + yl then 1 else 0 := rfl

/-- Definitional unfolding lemma for `tensorSSat`. -/
lemma tensorSSat_def (j : Fin 3) (l mu : Fin 4) :
    tensorSSat j l mu =
      let c := (j.1 + 1) / 2
      let y := j.1 - c
      let yi := l.1 / 2
      let yl := l.1 % 2
      if (yi + c * (yl + y)) / 2 = 0 ∧
          mu.1 = 2 * yl + (yi + c * ((yl + y) % 2)) % 2 then 1 else 0 := rfl

/-- Definitional unfolding lemma for `tensorRPostFloorOnly`. -/
lemma tensorRPostFloorOnly_def (i : Fin 4) (j : Fin 3) (l : Fin 2) (mu : Fin 4) :
    tensorRPostFloorOnly i j l mu =
      let c := (j.1 + 1) / 2
      let y := j.1 - c
      let ys := i.1 / 2
      let yi := i.1 % 2
      if c * ys * (l.1 + y) = 0 ∧ (yi + c * (l.1 + y)) / 2 = 0 ∧
          mu.1 = 2 * l.1 + (yi + c * ((l.1 + y) % 2)) % 2 then 1 else 0 := rfl

/-- Definitional unfolding lemma for `tensorRPost`. -/
lemma tensorRPost_def (i : Fin 4) (j : Fin 3) (l : Fin 2) (mu : Fin 4) :
    tensorRPost i j l mu =
      let c := (j.1 + 1) / 2
      let y := j.1 - c
      let ys := i.1 / 2
      let yi := i.1 % 2
      if c * ys = 0 ∧ (yi + c * (l.1 + y)) / 2 = 0 ∧
          mu.1 = 2 * max ys l.1 + (yi + c * ((l.1 + y) % 2)) % 2 then 1 else 0 := rfl

/-- Definitional unfolding lemma for `tensorFFinalFloorOnly`. -/
lemma tensorFFinalFloorOnly_def (i : Fin 4) (j : Fin 3) (l : Fin 2) :
    tensorFFinalFloorOnly i j l =
      let c := (j.1 + 1) / 2
      let y := j.1 - c
      let ys := i.1 / 2
      let yi := i.1 % 2
      if (ys = 1 → c * (l.1 + y) = 0) ∧ (yi + c * (l.1 + y)) / 2 = 0 ∧
          (yi + c * ((l.1 + y) % 2)) % 2 = 1 then 1 else 0 := rfl

/-- Definitional unfolding lemma for `tensorFFinal`. -/
lemma tensorFFinal_def (i : Fin 4) (j : Fin 3) (l : Fin 2) :
    tensorFFinal i j l =
      let c := (j.1 + 1) / 2
      let y := j.1 - c
      let ys := i.1 / 2
      let yi := i.1 % 2
      if (ys = 1 → c = 0) ∧ (yi + c * (l.1 + y)) / 2 = 0 ∧
          (yi + c * ((l.1 + y) % 2)) % 2 = 1 then 1 else 0 := rfl

/-- Definitional unfolding lemma for `colRows`. -/
lemma colRows_def (n k : ℕ) : colRows n k = min ((n + 1) / 2) (n - k) := rfl

/-- Definitional unfolding lemma for `col0Weight`. -/
lemma col0Weight_def (n : ℕ) (hn : 5 ≤ n) (N : ℕ) (p : Fin (2 ^ (n - 1)))
    (q : Fin (2 ^ ((n + 1) / 2))) (w : GridWires n) :
    col0Weight n hn N p q w =
      (let m := (n + 1) / 2
       let p0 := boolToFin2 (p.1.testBit 0)
       let n0 := boolToFin2 (N.testBit 0)
       let qTop := boolToFin2 (q.1.testBit (m - 1))
       let d0 := w.dTop ⟨0, by omega⟩
       tensorZ0 p0 n0 (w.vZ ⟨0, by omega⟩) *
         (∏ r : Fin (m - 2),
           tensorZk (w.vZ ⟨r.1, by omega⟩) (boolToFin2 (q.1.testBit (r.1 + 1)))
             (w.hWire ⟨0, by omega⟩
               ⟨r.1, by dsimp only; rw [colRows_eq_m (by omega)]; dsimp only [m]; omega⟩)
             (w.vZ ⟨r.1 + 1, by omega⟩)) *
         (if d0.1 % 2 = qTop.1 then (1 : ℝ) else 0) *
         tensorZTop (w.vZ ⟨m - 2, by omega⟩)
           (w.hWire ⟨0, by omega⟩
             ⟨m - 2, by dsimp only; rw [colRows_eq_m (by omega)]; dsimp only [m]; omega⟩) d0) :=
  rfl

/-- Definitional unfolding lemma for `colTVal`. -/
lemma colTVal_def (n : ℕ) (hn : 5 ≤ n) (N : ℕ) (p : Fin (2 ^ (n - 1)))
    (w : GridWires n) (kIdx : Fin (n - 2)) :
    colTVal n hn N p w kIdx =
      (let k := kIdx.1 + 1
       have hcr : 2 ≤ colRows n k := two_le_colRows hn (by omega)
       tensorT (w.hWire ⟨kIdx.1, kIdx.isLt⟩ ⟨0, by dsimp only; change 0 < colRows n k - 1; omega⟩)
         (boolToFin2 (p.1.testBit k)) (boolToFin2 (N.testBit k))
         (w.vCol kIdx ⟨0, by change 0 < colRows n k - 1; omega⟩)) := rfl

/-- Definitional unfolding lemma for `colSFactor`. -/
lemma colSFactor_def (n : ℕ) (hn : 5 ≤ n) (q : Fin (2 ^ ((n + 1) / 2)))
    (w : GridWires n) (kIdx : Fin (n - 2)) (rIdx : Fin (colRows n (kIdx.1 + 1) - 2)) :
    colSFactor n hn q w kIdx rIdx =
      (have hk_lt : kIdx.1 + 1 < n - 2 := lt_sub_two_of_lt_colRows_sub_two hn rIdx.isLt
       have hr_prev : rIdx.1 < colRows n (kIdx.1 + 1 - 1) - 2 :=
         lt_of_lt_of_le rIdx.isLt (Nat.sub_le_sub_right (colRows_le_prev (by omega)) 2)
       have hr_next : rIdx.1 < colRows n (kIdx.1 + 1 + 1) - 1 :=
         lt_colRows_succ_sub_one hn rIdx.isLt
       let qIn : Fin 2 :=
         if _ : kIdx.1 = 0 then boolToFin2 (q.1.testBit (rIdx.1 + 1))
         else w.dWire ⟨kIdx.1 - 1, by omega⟩
           ⟨rIdx.1, by dsimp only; rw [show kIdx.1 - 1 + 1 = kIdx.1 + 1 - 1 by omega]; omega⟩
       tensorS
         (w.hWire ⟨kIdx.1, kIdx.isLt⟩
           ⟨rIdx.1 + 1, by dsimp only; have := rIdx.isLt; omega⟩)
         (w.vCol kIdx ⟨rIdx.1, by have := rIdx.isLt; omega⟩) qIn
         (w.hWire ⟨kIdx.1 + 1, by omega⟩
           ⟨rIdx.1, by
             dsimp only; rw [show kIdx.1 + 1 + 1 = (kIdx.1 + 1) + 1 by omega]; exact hr_next⟩)
         (w.vCol kIdx ⟨rIdx.1 + 1, by have := rIdx.isLt; omega⟩)
         (w.dWire ⟨kIdx.1, by omega⟩ rIdx)) := rfl

/-- Definitional unfolding lemma for `colSProd`. -/
lemma colSProd_def (n : ℕ) (hn : 5 ≤ n) (q : Fin (2 ^ ((n + 1) / 2)))
    (w : GridWires n) (kIdx : Fin (n - 2)) :
    colSProd n hn q w kIdx = ∏ rIdx : Fin (colRows n (kIdx.1 + 1) - 2),
      colSFactor n hn q w kIdx rIdx := rfl

/-- Definitional unfolding lemma for `colTopVal`. -/
lemma colTopVal_def (sSat : Fin 3 → Fin 4 → Fin 4 → ℝ)
    (rPost : Fin 4 → Fin 3 → Fin 2 → Fin 4 → ℝ) (fFinal : Fin 4 → Fin 3 → Fin 2 → ℝ)
    (n : ℕ) (hn : 5 ≤ n) (w : GridWires n) (kIdx : Fin (n - 2)) :
    colTopVal sSat rPost fFinal n hn w kIdx =
      (let m := (n + 1) / 2
       let kSat := n - m
       let k := kIdx.1 + 1
       if hk1 : k < kSat then
         have hcrk : colRows n k = m := colRows_eq_m (by omega)
         have hcrk1 : colRows n (k + 1) = m := colRows_eq_m (by omega)
         tensorK (w.vCol kIdx ⟨m - 2, by rw [hcrk]; dsimp only [m]; omega⟩)
           (w.dTop ⟨kIdx.1, by omega⟩)
           (w.hWire ⟨kIdx.1 + 1, by omega⟩
             ⟨m - 2, by
               dsimp only; rw [show kIdx.1 + 1 + 1 = k + 1 by omega, hcrk1]
               dsimp only [m]; omega⟩)
           (w.dTop ⟨k, by omega⟩)
       else if hk2 : k = kSat then
         have hcrk : colRows n k = m := colRows_eq_m (by omega)
         sSat (w.vCol kIdx ⟨m - 2, by rw [hcrk]; dsimp only [m]; omega⟩)
           (w.dTop ⟨kIdx.1, by omega⟩) (w.hTop ⟨0, by omega⟩)
       else if hk3 : k < n - 2 then
         have hcrk : colRows n k = n - k := colRows_eq_sub (by omega)
         have hcrkp : colRows n (k - 1) = n - (k - 1) := colRows_eq_sub (by omega)
         rPost (w.hTop ⟨k - 1 - kSat, by omega⟩)
           (w.vCol kIdx ⟨colRows n k - 2, by rw [hcrk]; omega⟩)
           (w.dWire ⟨kIdx.1 - 1, by omega⟩
             ⟨colRows n k - 2, by
               dsimp only; rw [show kIdx.1 - 1 + 1 = k - 1 by omega, hcrk, hcrkp]; omega⟩)
           (w.hTop ⟨k - kSat, by omega⟩)
       else
         have hcrk : colRows n k = 2 := by rw [colRows_eq_sub (by omega)]; omega
         have hcrkp : colRows n (k - 1) = 3 := by rw [colRows_eq_sub (by omega)]; omega
         fFinal (w.hTop ⟨n - 3 - kSat, by omega⟩)
           (w.vCol kIdx ⟨0, by rw [hcrk]; omega⟩)
           (w.dWire ⟨n - 4, by omega⟩
             ⟨0, by dsimp only; rw [show n - 4 + 1 = k - 1 by omega, hcrkp]; omega⟩)) := rfl

/-- Definitional unfolding lemma for `colWeight`. -/
lemma colWeight_def (sSat : Fin 3 → Fin 4 → Fin 4 → ℝ)
    (rPost : Fin 4 → Fin 3 → Fin 2 → Fin 4 → ℝ) (fFinal : Fin 4 → Fin 3 → Fin 2 → ℝ)
    (n : ℕ) (hn : 5 ≤ n) (N : ℕ) (p : Fin (2 ^ (n - 1))) (q : Fin (2 ^ ((n + 1) / 2)))
    (w : GridWires n) (kIdx : Fin (n - 2)) :
    colWeight sSat rPost fFinal n hn N p q w kIdx =
      colTVal n hn N p w kIdx * colSProd n hn q w kIdx *
        colTopVal sSat rPost fFinal n hn w kIdx := rfl

/-- Definitional unfolding lemma for `gridWeight`. -/
lemma gridWeight_def (sSat : Fin 3 → Fin 4 → Fin 4 → ℝ)
    (rPost : Fin 4 → Fin 3 → Fin 2 → Fin 4 → ℝ) (fFinal : Fin 4 → Fin 3 → Fin 2 → ℝ)
    (n : ℕ) (hn : 5 ≤ n) (N : ℕ) (p : Fin (2 ^ (n - 1))) (q : Fin (2 ^ ((n + 1) / 2)))
    (w : GridWires n) :
    gridWeight sSat rPost fFinal n hn N p q w =
      col0Weight n hn N p q w *
        ∏ kIdx : Fin (n - 2), colWeight sSat rPost fFinal n hn N p q w kIdx := rfl

/-- Definitional unfolding lemma for `contractAppendixGrid`. -/
lemma contractAppendixGrid_def (sSat : Fin 3 → Fin 4 → Fin 4 → ℝ)
    (rPost : Fin 4 → Fin 3 → Fin 2 → Fin 4 → ℝ) (fFinal : Fin 4 → Fin 3 → Fin 2 → ℝ)
    (n N : ℕ) (p : Fin (2 ^ (n - 1))) (q : Fin (2 ^ ((n + 1) / 2))) :
    contractAppendixGrid sSat rPost fFinal n N p q =
      if hn : 5 ≤ n then
        ∑ w : GridWires n, gridWeight sSat rPost fFinal n hn N p q w
      else 0 := rfl

/-- Definitional unfolding lemma for `contractAppendixFloorOnlyR`. -/
lemma contractAppendixFloorOnlyR_def (n N : ℕ) (p : Fin (2 ^ (n - 1)))
    (q : Fin (2 ^ ((n + 1) / 2))) :
    contractAppendixFloorOnlyR n N p q =
      contractAppendixGrid tensorSSat tensorRPostFloorOnly tensorFFinal n N p q := rfl

/-- Definitional unfolding lemma for `contractAppendixFloorOnlyF`. -/
lemma contractAppendixFloorOnlyF_def (n N : ℕ) (p : Fin (2 ^ (n - 1)))
    (q : Fin (2 ^ ((n + 1) / 2))) :
    contractAppendixFloorOnlyF n N p q =
      contractAppendixGrid tensorSSat tensorRPost tensorFFinalFloorOnly n N p q := rfl

/-- Definitional unfolding lemma for `contractAppendixRepaired`. -/
lemma contractAppendixRepaired_def (n N : ℕ) (p : Fin (2 ^ (n - 1)))
    (q : Fin (2 ^ ((n + 1) / 2))) :
    contractAppendixRepaired n N p q =
      contractAppendixGrid tensorSSat tensorRPost tensorFFinal n N p q := rfl

end Papers.arxiv_2508_00907
