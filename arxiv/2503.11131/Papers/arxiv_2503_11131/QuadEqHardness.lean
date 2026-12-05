module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay Bhattiprolu, Venkatesan Guruswami,
   Xuandi Ren, "PCP-free APX-Hardness of Nearest Codeword and Minimum Distance",
   arXiv:2503.11131, https://arxiv.org/abs/2503.11131. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.CircuitSAT
public import Papers.arxiv_2503_11131.Defs

import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic.Ring

/-!
# NP-Hardness of Homogeneous Quadratic Equations (`arXiv:2503.11131`, Proposition `prop:quadeq`)

This module proves **Proposition `prop:quadeq`** (`main.tex:179-188`, Appendix A
`main.tex:422-448`) over every finite field `F` by a deterministic polynomial-time Karp reduction
from `Cslib.Complexity.CircuitSAT`:

- `circuitToQuadEq`: maps a single-output Boolean circuit `c` with `n` inputs and `s` gates to a
  system of homogeneous quadratic equations in `n + s + 1` variables `x₀, …, x_{n+s-1}, z`
  encoding Booleanity `xᵢ² - xᵢ z = 0`, every De Morgan gate (`const`, `not`, `and`, `or`), and
  the output constraint `z² - xₒ² = 0`.
- `circuitToQuadEq_yes` and `circuitToQuadEq_no`: completeness (with distinguished coordinate
  `z = 1` and `{0, 1}`-valued witness) and soundness (every nonzero solution forces `z ≠ 0` and
  yields a satisfying assignment to `c`).
- `computableInPolyTime_circuitToQuadEq`: polynomial-time computability of the reduction.
- `distHomQuadEq_npHard` and `homQuadEq_npHard`: NP-hardness of `DistHomQuadEqPromise F` and
  `HomQuadEqPromise F` for every finite field `F`.
-/

public section

namespace Papers.arxiv_2503_11131

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Sparse 4-term quadratic matrix builder -/

/-- Entry `(i, j)` contributed by a single quadratic term `c * xₐ x_b`. -/
@[expose] def quadTermEntry {F : Type} [Zero F] (i j a b : ℕ) (c : F) : F :=
  if i == a && j == b then c else 0

/-- Build a `d × d` matrix as a list of rows encoding the sum of four quadratic monomials
`c₁ x_{a₁} x_{b₁} + c₂ x_{a₂} x_{b₂} + c₃ x_{a₃} x_{b₃} + c₄ x_{a₄} x_{b₄}`. Summing terms
rather than branching ensures colliding indices (such as an OR gate with equal inputs) add
their coefficients faithfully in every characteristic. -/
def quadMat4 {F : Type} [Add F] [Zero F] (d a₁ b₁ : ℕ) (c₁ : F) (a₂ b₂ : ℕ) (c₂ : F)
    (a₃ b₃ : ℕ) (c₃ : F) (a₄ b₄ : ℕ) (c₄ : F) : List (List F) :=
  (List.range d).map fun i =>
    (List.range d).map fun j =>
      quadTermEntry i j a₁ b₁ c₁ + quadTermEntry i j a₂ b₂ c₂ +
        quadTermEntry i j a₃ b₃ c₃ + quadTermEntry i j a₄ b₄ c₄

private lemma sum_quadTermEntry {F : Type} [Semiring F] {d a b : ℕ}
    (ha : a < d) (hb : b < d) (c : F) (x : Fin d → F) :
    ∑ i : Fin d, ∑ j : Fin d, quadTermEntry i.val j.val a b c * (x i * x j) =
      c * (x ⟨a, ha⟩ * x ⟨b, hb⟩) := by
  rw [Finset.sum_eq_single ⟨a, ha⟩]
  · rw [Finset.sum_eq_single ⟨b, hb⟩]
    · simp [quadTermEntry]
    · intro j _ hjb
      have hne : j.val ≠ b := fun h => hjb (Fin.ext h)
      simp [quadTermEntry, hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro i _ hia
    apply Finset.sum_eq_zero
    intro j _
    have hne : i.val ≠ a := fun h => hia (Fin.ext h)
    simp [quadTermEntry, hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Evaluating `quadMat4` on `x xᵀ` gives the exact 4-term quadratic form whenever all indices
are strictly below `d`. -/
theorem evalQuadMatrix_matOfList_quadMat4 {F : Type} [Semiring F] {d a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℕ}
    (ha₁ : a₁ < d) (hb₁ : b₁ < d) (ha₂ : a₂ < d) (hb₂ : b₂ < d)
    (ha₃ : a₃ < d) (hb₃ : b₃ < d) (ha₄ : a₄ < d) (hb₄ : b₄ < d)
    (c₁ c₂ c₃ c₄ : F) (x : Fin d → F) :
    evalQuadMatrix
        (matOfList d d (quadMat4 d a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ a₄ b₄ c₄))
        (Matrix.vecMulVec x x) =
      c₁ * (x ⟨a₁, ha₁⟩ * x ⟨b₁, hb₁⟩) + c₂ * (x ⟨a₂, ha₂⟩ * x ⟨b₂, hb₂⟩) +
        c₃ * (x ⟨a₃, ha₃⟩ * x ⟨b₃, hb₃⟩) + c₄ * (x ⟨a₄, ha₄⟩ * x ⟨b₄, hb₄⟩) := by
  rw [evalQuadMatrix_vecMulVec]
  have hentry : ∀ i j : Fin d,
      matOfList d d (quadMat4 d a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ a₄ b₄ c₄) i j =
        quadTermEntry i.val j.val a₁ b₁ c₁ + quadTermEntry i.val j.val a₂ b₂ c₂ +
          quadTermEntry i.val j.val a₃ b₃ c₃ + quadTermEntry i.val j.val a₄ b₄ c₄ := by
    intro i j
    simp [matOfList_apply, quadMat4, List.getD_eq_getElem?_getD, i.isLt, j.isLt]
  simp_rw [hentry, add_mul, Finset.sum_add_distrib]
  rw [sum_quadTermEntry ha₁ hb₁, sum_quadTermEntry ha₂ hb₂,
    sum_quadTermEntry ha₃ hb₃, sum_quadTermEntry ha₄ hb₄]

/-- Every row of `quadMat4 d ...` has length `d`, and the matrix has `d` rows. -/
theorem length_quadMat4 {F : Type} [Add F] [Zero F] (d a₁ b₁ : ℕ) (c₁ : F) (a₂ b₂ : ℕ) (c₂ : F)
    (a₃ b₃ : ℕ) (c₃ : F) (a₄ b₄ : ℕ) (c₄ : F) :
    (quadMat4 d a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ a₄ b₄ c₄).length = d ∧
      ∀ row ∈ quadMat4 d a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ a₄ b₄ c₄, row.length = d := by
  refine ⟨by simp [quadMat4], fun row hrow => ?_⟩
  simp only [quadMat4, List.mem_map] at hrow
  obtain ⟨_, _, rfl⟩ := hrow
  simp

/-! ### Circuit-SAT to Homogeneous Quadratic Equations reduction (Appendix A) -/

/-- The quadratic equation matrix for a single indexed De Morgan gate `(g, idx)` at wire
`k = n + idx`, with homogenizing variable `z` at index `w` (`main.tex:430-435`). -/
def gateQuadMat (F : Type) [Ring F] (d w n : ℕ) (g : (Op × List ℕ) × ℕ) : List (List F) :=
  let k := n + g.2
  let a := g.1.2.getD 0 0
  let b := g.1.2.getD 1 0
  match g.1.1 with
  | .const false => quadMat4 d k k 1 0 0 0 0 0 0 0 0 0
  | .const true => quadMat4 d w w 1 k k (-1) 0 0 0 0 0 0
  | .not => quadMat4 d w w 1 k k (-1) a a (-1) 0 0 0
  | .and => quadMat4 d k k 1 a b (-1) 0 0 0 0 0 0
  | .or => quadMat4 d k k 1 a w (-1) b w (-1) a b 1

/-- Raw circuit-code reduction to a `QuadEqSystem F` (`main.tex:427-436`). -/
def circuitCodeToQuadEq (F : Type) [Ring F] (n : ℕ) (code : List (Op × List ℕ) × List ℕ) :
    QuadEqSystem F :=
  let w := n + code.1.length
  let d := w + 1
  let boolEqs := (List.range w).map fun i => quadMat4 d i i 1 i w (-1) 0 0 0 0 0 0
  let gateEqs := code.1.zipIdx.map fun g => gateQuadMat F d w n g
  let o := code.2.getD 0 0
  let outEq := quadMat4 d w w 1 o o (-1) 0 0 0 0 0 0
  ⟨d, boolEqs ++ gateEqs ++ [outEq]⟩

/-- Reduction from `CircuitSAT` to `DistHomQuadEqPromise F` (`main.tex:427-448`,
Proposition `prop:quadeq`). -/
def circuitToQuadEq (F : Type) [Ring F] (c : Σ n, Circuit signature n 1) : QuadEqSystem F :=
  circuitCodeToQuadEq F c.1 c.2.code

/-- The number of variables in `circuitToQuadEq F c` is `c.1 + c.2.size + 1`. -/
theorem circuitToQuadEq_numVars {F : Type} [Ring F] (c : Σ n, Circuit signature n 1) :
    (circuitToQuadEq F c).numVars = c.1 + c.2.size + 1 := by
  simp only [circuitToQuadEq, circuitCodeToQuadEq]
  rw [Circuit.length_code_fst c.2]

private lemma boolToField_sq {F : Type} [Ring F] (b : Bool) :
    (if b then (1 : F) else 0) * (if b then (1 : F) else 0) = if b then (1 : F) else 0 := by
  cases b <;> simp

private lemma circuit_isCodeFrom (c : Σ n, Circuit signature n 1) :
    Program.IsCodeFrom signature c.1 0 c.2.code.1 := by
  have hs : (Circuit.ofCode c.1 1 c.2.code : Option (Circuit signature c.1 1)).isSome := by
    simp
  exact (Circuit.isSome_ofCode_iff.mp hs).1

private lemma circuit_output_eq (c : Σ n, Circuit signature n 1) :
    c.2.code.2.getD 0 0 = (c.2.outputs 0).toNat := by
  simp [Circuit.code, List.getD_eq_getElem?_getD]

/-- Completeness of `circuitToQuadEq`: every satisfiable circuit maps to a YES instance of
`DistHomQuadEqPromise F` (`main.tex:437-442`). -/
theorem circuitToQuadEq_yes {F : Type} [Field F] {c : Σ n, Circuit signature n 1}
    (hc : c ∈ CircuitSAT) :
    circuitToQuadEq F c ∈ (DistHomQuadEqPromise F).yes := by
  rw [mem_CircuitSAT] at hc
  obtain ⟨xin, hxin⟩ := hc
  set w : ℕ := c.1 + c.2.code.1.length with hw_def
  have hw_size : w = c.1 + c.2.size := by rw [hw_def, Circuit.length_code_fst c.2]
  have hd : (circuitToQuadEq F c).numVars = w + 1 := by
    simp [circuitToQuadEq, circuitCodeToQuadEq, hw_def]
  have hcode : Program.IsCodeFrom signature c.1 0 c.2.code.1 := circuit_isCodeFrom c
  set trace : List Bool := evalCode interpretation false (List.ofFn xin) c.2.code.1
  let y : Fin (w + 1) → F := fun i =>
    if i.val < w then (if trace.getD i.val false then 1 else 0) else 1
  have hy_val : ∀ i : ℕ, (hi : i < w) →
      y ⟨i, Nat.lt_succ_of_lt hi⟩ = if trace.getD i false then 1 else 0 := by
    intro i hi
    simp [y, hi]
  have hy_last : y ⟨w, Nat.lt_succ_self w⟩ = 1 := by
    simp [y]
  rw [mem_distHomQuadEqPromise_yes]
  refine ⟨by rw [hd]; exact Nat.succ_pos w, ?_⟩
  refine ⟨fun i => y (Fin.cast hd i), ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 := congrFun h0 ⟨w, by rw [hd]; exact Nat.lt_succ_self w⟩
    simp only [Fin.cast, Pi.zero_apply, hy_last] at h1
    exact one_ne_zero h1
  · intro i
    dsimp only [y]
    split_ifs <;> simp
  · simp [Fin.cast, hd, hy_last]
  · rw [QuadEqSystem.satisfiedBy_iff]
    intro Q hQ
    have hQ' : Q ∈ (circuitCodeToQuadEq F c.1 c.2.code).equations := hQ
    simp only [circuitCodeToQuadEq, List.mem_append, List.mem_map, List.mem_range,
      List.mem_singleton] at hQ'
    have hcast : ∀ M : List (List F),
        evalQuadMatrix (matOfList (circuitToQuadEq F c).numVars (circuitToQuadEq F c).numVars M)
            (Matrix.vecMulVec (fun i => y (Fin.cast hd i)) (fun i => y (Fin.cast hd i))) =
          evalQuadMatrix (matOfList (w + 1) (w + 1) M) (Matrix.vecMulVec y y) := by
      intro M
      cases hd
      rfl
    rw [hcast]
    rcases hQ' with (⟨i, hi, rfl⟩ | ⟨g, hg, rfl⟩) | rfl
    · -- Booleanity equation `xᵢ² - xᵢ z = 0`
      rw [evalQuadMatrix_matOfList_quadMat4 (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hi)
        (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self w)
        (Nat.succ_pos w) (Nat.succ_pos w) (Nat.succ_pos w) (Nat.succ_pos w)]
      rw [hy_val i hi, hy_last]
      cases trace.getD i false <;> simp
    · -- Gate equation for `g ∈ c.2.code.1.zipIdx`
      have hget : c.2.code.1[g.2]? = some g.1 := by
        simpa [List.mem_zipIdx_iff_getElem?] using hg
      have hj_lt : g.2 < c.2.code.1.length := (List.getElem?_eq_some_iff.mp hget).1
      have hgate_eq : c.2.code.1[g.2] = g.1 := (List.getElem?_eq_some_iff.mp hget).2
      have hspec := hcode.getElem g.2 hj_lt
      rw [hgate_eq] at hspec
      have heval := getD_evalCode interpretation false (List.ofFn xin)
        (by simpa [List.length_ofFn] using hcode)
        (j := g.2) (gate := g.1) hget
      simp only [List.length_ofFn] at heval
      have hk_lt : c.1 + g.2 < w := by omega
      have h0_lt : 0 < w + 1 := Nat.succ_pos w
      have hw_lt : w < w + 1 := Nat.lt_succ_self w
      have hk_lt' : c.1 + g.2 < w + 1 := Nat.lt_succ_of_lt hk_lt
      unfold gateQuadMat
      cases hop : g.1.1 with
      | const b =>
        cases b with
        | false =>
          rw [evalQuadMatrix_matOfList_quadMat4 hk_lt' hk_lt' h0_lt h0_lt h0_lt h0_lt h0_lt h0_lt]
          rw [hy_val _ hk_lt, heval, hop]
          simp [interpretation]
        | true =>
          rw [evalQuadMatrix_matOfList_quadMat4 hw_lt hw_lt hk_lt' hk_lt' h0_lt h0_lt h0_lt h0_lt]
          rw [hy_last, hy_val _ hk_lt, heval, hop]
          simp [interpretation]
      | not =>
        have hlen : g.1.2.length = 1 := by simpa [hop] using hspec.1
        have ha_mem : g.1.2.getD 0 0 ∈ g.1.2 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          exact List.getElem_mem (by omega)
        have ha_lt : g.1.2.getD 0 0 < w := by
          have := hspec.2 _ ha_mem; omega
        have ha_get : g.1.2[0]? = some (g.1.2.getD 0 0) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          rfl
        rw [evalQuadMatrix_matOfList_quadMat4 hw_lt hw_lt hk_lt' hk_lt'
          (Nat.lt_succ_of_lt ha_lt) (Nat.lt_succ_of_lt ha_lt) h0_lt h0_lt]
        rw [hy_last, hy_val _ hk_lt, hy_val _ ha_lt, heval, hop]
        simp only [interpretation, Fin.val_zero, ha_get, Option.elim_some]
        cases trace.getD (g.1.2.getD 0 0) false <;> simp
      | and =>
        have hlen : g.1.2.length = 2 := by simpa [hop] using hspec.1
        have ha_mem : g.1.2.getD 0 0 ∈ g.1.2 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          exact List.getElem_mem (by omega)
        have hb_mem : g.1.2.getD 1 0 ∈ g.1.2 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          exact List.getElem_mem (by omega)
        have ha_lt : g.1.2.getD 0 0 < w := by have := hspec.2 _ ha_mem; omega
        have hb_lt : g.1.2.getD 1 0 < w := by have := hspec.2 _ hb_mem; omega
        have ha_get : g.1.2[0]? = some (g.1.2.getD 0 0) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
        have hb_get : g.1.2[1]? = some (g.1.2.getD 1 0) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
        rw [evalQuadMatrix_matOfList_quadMat4 hk_lt' hk_lt'
          (Nat.lt_succ_of_lt ha_lt) (Nat.lt_succ_of_lt hb_lt) h0_lt h0_lt h0_lt h0_lt]
        rw [hy_val _ hk_lt, hy_val _ ha_lt, hy_val _ hb_lt, heval, hop]
        simp only [interpretation, Fin.val_zero, Fin.val_one, ha_get, hb_get, Option.elim_some]
        cases trace.getD (g.1.2.getD 0 0) false <;>
          cases trace.getD (g.1.2.getD 1 0) false <;> simp
      | or =>
        have hlen : g.1.2.length = 2 := by simpa [hop] using hspec.1
        have ha_mem : g.1.2.getD 0 0 ∈ g.1.2 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          exact List.getElem_mem (by omega)
        have hb_mem : g.1.2.getD 1 0 ∈ g.1.2 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          exact List.getElem_mem (by omega)
        have ha_lt : g.1.2.getD 0 0 < w := by have := hspec.2 _ ha_mem; omega
        have hb_lt : g.1.2.getD 1 0 < w := by have := hspec.2 _ hb_mem; omega
        have ha_get : g.1.2[0]? = some (g.1.2.getD 0 0) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
        have hb_get : g.1.2[1]? = some (g.1.2.getD 1 0) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
        rw [evalQuadMatrix_matOfList_quadMat4 hk_lt' hk_lt'
          (Nat.lt_succ_of_lt ha_lt) hw_lt (Nat.lt_succ_of_lt hb_lt) hw_lt
          (Nat.lt_succ_of_lt ha_lt) (Nat.lt_succ_of_lt hb_lt)]
        rw [hy_val _ hk_lt, hy_val _ ha_lt, hy_val _ hb_lt, hy_last, heval, hop]
        simp only [interpretation, Fin.val_zero, Fin.val_one, ha_get, hb_get, Option.elim_some]
        cases trace.getD (g.1.2.getD 0 0) false <;>
          cases trace.getD (g.1.2.getD 1 0) false <;> simp
    · -- Output equation `z² - xₒ² = 0`
      have ho_eq : c.2.code.2.getD 0 0 = (c.2.outputs 0).toNat := circuit_output_eq c
      have ho_lt : c.2.code.2.getD 0 0 < w := by
        rw [ho_eq, hw_size]
        exact Wire.toNat_lt (c.2.outputs 0)
      have htr : trace.getD (c.2.code.2.getD 0 0) false = true := by
        rw [ho_eq]
        have heq := Circuit.eval_eq_evalOutput c.2 xin 0
        rw [hxin] at heq
        exact heq.symm
      rw [evalQuadMatrix_matOfList_quadMat4 (Nat.lt_succ_self w) (Nat.lt_succ_self w)
        (Nat.lt_succ_of_lt ho_lt) (Nat.lt_succ_of_lt ho_lt)
        (Nat.succ_pos w) (Nat.succ_pos w) (Nat.succ_pos w) (Nat.succ_pos w)]
      rw [hy_last, hy_val _ ho_lt, htr]
      simp

private lemma getD_mem_of_lt {l : List ℕ} {idx : ℕ} (h : idx < l.length) :
    l.getD idx 0 ∈ l := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

private lemma getElem?_eq_some_getD {l : List ℕ} {idx : ℕ} (h : idx < l.length) :
    l[idx]? = some (l.getD idx 0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- Every nonzero solution to `circuitToQuadEq F c` has nonzero homogenizing (last) coordinate.
This follows from the Booleanity equations `x_i (x_i - z) = 0`: setting `z = 0` forces `x_i = 0`
for every wire `i`. -/
theorem circuitToQuadEq_last_ne_zero {F : Type} [Field F] {c : Σ n, Circuit signature n 1}
    {x : Fin (circuitToQuadEq F c).numVars → F} (hx0 : x ≠ 0)
    (hsat : (circuitToQuadEq F c).SatisfiedBy x) :
    x ⟨(circuitToQuadEq F c).numVars - 1, by
      have : (circuitToQuadEq F c).numVars = c.1 + c.2.code.1.length + 1 := by
        simp [circuitToQuadEq, circuitCodeToQuadEq]
      omega⟩ ≠ 0 := by
  classical
  set w : ℕ := c.1 + c.2.code.1.length with hw_def
  have hd : (circuitToQuadEq F c).numVars = w + 1 := by
    simp [circuitToQuadEq, circuitCodeToQuadEq, hw_def]
  rw [QuadEqSystem.satisfiedBy_iff] at hsat
  let y : Fin (w + 1) → F := fun i => x (Fin.cast hd.symm i)
  have hy_sat : ∀ Q ∈ (circuitCodeToQuadEq F c.1 c.2.code).equations,
      evalQuadMatrix (matOfList (w + 1) (w + 1) Q) (Matrix.vecMulVec y y) = 0 := by
    intro Q hQ
    have := hsat Q hQ
    cases hd
    exact this
  intro hz
  have hzw : y ⟨w, Nat.lt_succ_self w⟩ = 0 := by
    have heq : (Fin.cast hd.symm ⟨w, Nat.lt_succ_self w⟩ : Fin (circuitToQuadEq F c).numVars) =
        ⟨(circuitToQuadEq F c).numVars - 1, by omega⟩ := by
      ext; simp [hd]
    simpa [y, heq] using hz
  apply hx0
  ext j
  have hj : j.val < w + 1 := hd ▸ j.isLt
  have hxy : x j = y ⟨j.val, hj⟩ := by simp [y, Fin.cast]
  rw [hxy, Pi.zero_apply]
  by_cases hlt : j.val < w
  · have hmem : quadMat4 (w + 1) j.val j.val 1 j.val w (-1) 0 0 0 0 0 0 ∈
        (circuitCodeToQuadEq F c.1 c.2.code).equations := by
      simp only [circuitCodeToQuadEq, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl ⟨j.val, hlt, rfl⟩)
    have heq := hy_sat _ hmem
    rw [evalQuadMatrix_matOfList_quadMat4 (Nat.lt_succ_of_lt hlt) (Nat.lt_succ_of_lt hlt)
      (Nat.lt_succ_of_lt hlt) (Nat.lt_succ_self w)
      (Nat.succ_pos w) (Nat.succ_pos w) (Nat.succ_pos w) (Nat.succ_pos w)] at heq
    rw [hzw] at heq
    have hsq : y ⟨j.val, Nat.lt_succ_of_lt hlt⟩ * y ⟨j.val, Nat.lt_succ_of_lt hlt⟩ = 0 := by
      linear_combination heq
    exact mul_self_eq_zero.mp hsq
  · have hjeq : j.val = w := by omega
    simpa [hjeq] using hzw

/-- Soundness of `circuitToQuadEq`: every nonzero solution forces `z ≠ 0` and recovers a
satisfying input to `c`, so unsatisfiable circuits map to NO instances of
`DistHomQuadEqPromise F` (`main.tex:444-447`). -/
theorem circuitToQuadEq_no {F : Type} [Field F] {c : Σ n, Circuit signature n 1}
    (hc : c ∉ CircuitSAT) :
    circuitToQuadEq F c ∈ (DistHomQuadEqPromise F).no := by
  classical
  set w : ℕ := c.1 + c.2.code.1.length with hw_def
  have hw_size : w = c.1 + c.2.size := by rw [hw_def, Circuit.length_code_fst c.2]
  have hd : (circuitToQuadEq F c).numVars = w + 1 := by
    simp [circuitToQuadEq, circuitCodeToQuadEq, hw_def]
  rw [mem_distHomQuadEqPromise_no]
  refine ⟨by rw [hd]; exact Nat.succ_pos w, fun x hx0 hsat => hc ?_⟩
  rw [QuadEqSystem.satisfiedBy_iff] at hsat
  let y : Fin (w + 1) → F := fun i => x (Fin.cast hd.symm i)
  have hy_sat : ∀ Q ∈ (circuitCodeToQuadEq F c.1 c.2.code).equations,
      evalQuadMatrix (matOfList (w + 1) (w + 1) Q) (Matrix.vecMulVec y y) = 0 := by
    intro Q hQ
    have := hsat Q hQ
    cases hd
    exact this
  set z : F := y ⟨w, Nat.lt_succ_self w⟩
  have hbool : ∀ i : ℕ, (hi : i < w) →
      y ⟨i, Nat.lt_succ_of_lt hi⟩ * y ⟨i, Nat.lt_succ_of_lt hi⟩ -
        y ⟨i, Nat.lt_succ_of_lt hi⟩ * z = 0 := by
    intro i hi
    have hmem : quadMat4 (w + 1) i i 1 i w (-1) 0 0 0 0 0 0 ∈
        (circuitCodeToQuadEq F c.1 c.2.code).equations := by
      simp only [circuitCodeToQuadEq, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl ⟨i, hi, rfl⟩)
    have heq := hy_sat _ hmem
    rw [evalQuadMatrix_matOfList_quadMat4 (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hi)
      (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self w)
      (Nat.succ_pos w) (Nat.succ_pos w) (Nat.succ_pos w) (Nat.succ_pos w)] at heq
    simpa [z, sub_eq_add_neg] using heq
  have hz0 : z ≠ 0 := by
    intro hz
    apply hx0
    ext j
    have hj : j.val < w + 1 := hd ▸ j.isLt
    have hxy : x j = y ⟨j.val, hj⟩ := by
      simp [y, Fin.cast]
    rw [hxy, Pi.zero_apply]
    by_cases hlt : j.val < w
    · have hb := hbool j.val hlt
      rw [hz, mul_zero, sub_zero] at hb
      exact mul_self_eq_zero.mp hb
    · have hjeq : j.val = w := by omega
      simpa [hjeq] using hz
  let u : Fin w → F := fun i => y i.castSucc * z⁻¹
  have hu_mul : ∀ i : ℕ, (hi : i < w) → y ⟨i, Nat.lt_succ_of_lt hi⟩ = u ⟨i, hi⟩ * z := by
    intro i hi
    simp [u, mul_assoc, inv_mul_cancel₀ hz0]
  have hu_bool : ∀ i : Fin w, u i = 0 ∨ u i = 1 := by
    intro i
    have hb := hbool i.val i.isLt
    have hfact : y i.castSucc * (y i.castSucc - z) = 0 := by
      calc y i.castSucc * (y i.castSucc - z)
          = y i.castSucc * y i.castSucc - y i.castSucc * z := by ring
        _ = 0 := hb
    rcases mul_eq_zero.mp hfact with h0 | h1
    · left; simp [u, h0]
    · right
      have hyz : y i.castSucc = z := sub_eq_zero.mp h1
      simp [u, hyz, mul_inv_cancel₀ hz0]
  let xin : Fin c.1 → Bool := fun i => decide (u ⟨i.val, by omega⟩ = 1)
  set trace : List Bool := evalCode interpretation false (List.ofFn xin) c.2.code.1
  have hcode : Program.IsCodeFrom signature c.1 0 c.2.code.1 := circuit_isCodeFrom c
  have htrace_eq : ∀ t : ℕ, (ht : t < w) →
      u ⟨t, ht⟩ = if trace.getD t false then 1 else 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      by_cases htin : t < c.1
      · have hget : trace.getD t false = xin ⟨t, htin⟩ := by
          have := getD_evalCode_of_lt interpretation false (List.ofFn xin) c.2.code.1
            (i := t) (by simpa using htin)
          simpa [trace, List.getD_eq_getElem?_getD, htin] using this
        rw [hget]
        simp only [xin]
        rcases hu_bool ⟨t, ht⟩ with h0 | h1
        · simp only [h0, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
        · simp only [h1, decide_true, ↓reduceIte]
      · set j : ℕ := t - c.1
        have ht_eq : t = c.1 + j := by omega
        have hj_lt : j < c.2.code.1.length := by omega
        set g : Op × List ℕ := c.2.code.1[j]
        have hget : c.2.code.1[j]? = some g := List.getElem?_eq_getElem hj_lt
        have hzip : (g, j) ∈ c.2.code.1.zipIdx := by
          rw [List.mem_zipIdx_iff_getElem?]
          simpa using hget
        have hmem : gateQuadMat F (w + 1) w c.1 (g, j) ∈
            (circuitCodeToQuadEq F c.1 c.2.code).equations := by
          simp only [circuitCodeToQuadEq, List.mem_append, List.mem_map]
          exact Or.inl (Or.inr ⟨(g, j), hzip, rfl⟩)
        have hgeq := hy_sat _ hmem
        have heval := getD_evalCode interpretation false (List.ofFn xin)
          (by simpa [List.length_ofFn] using hcode) (j := j) (gate := g) hget
        simp only [List.length_ofFn] at heval
        have hspec := hcode.getElem j hj_lt
        have hzz : z * z ≠ 0 := mul_ne_zero hz0 hz0
        have h0_lt : 0 < w + 1 := Nat.succ_pos w
        have hw_lt : w < w + 1 := Nat.lt_succ_self w
        have hk_lt : c.1 + j < w := by omega
        have hk_lt' : c.1 + j < w + 1 := Nat.lt_succ_of_lt hk_lt
        have huf : u ⟨t, ht⟩ = u ⟨c.1 + j, hk_lt⟩ := by congr 1; exact Fin.ext ht_eq
        rw [huf, ht_eq, heval]
        unfold gateQuadMat at hgeq
        dsimp only at hgeq
        cases hop : g.1 with
        | const b =>
          cases b with
          | false =>
            rw [hop] at hgeq
            rw [evalQuadMatrix_matOfList_quadMat4 hk_lt' hk_lt' h0_lt h0_lt
              h0_lt h0_lt h0_lt h0_lt] at hgeq
            rw [hu_mul _ hk_lt] at hgeq
            have hsq : u ⟨c.1 + j, hk_lt⟩ * u ⟨c.1 + j, hk_lt⟩ * (z * z) = 0 := by
              linear_combination hgeq
            have h0 : u ⟨c.1 + j, hk_lt⟩ = 0 :=
              mul_self_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_right hzz)
            simp [interpretation, h0]
          | true =>
            rw [hop] at hgeq
            rw [evalQuadMatrix_matOfList_quadMat4 hw_lt hw_lt hk_lt' hk_lt'
              h0_lt h0_lt h0_lt h0_lt] at hgeq
            rw [hu_mul _ hk_lt] at hgeq
            have hsq : (1 - u ⟨c.1 + j, hk_lt⟩ * u ⟨c.1 + j, hk_lt⟩) * (z * z) = 0 := by
              linear_combination hgeq
            have h1 : 1 - u ⟨c.1 + j, hk_lt⟩ * u ⟨c.1 + j, hk_lt⟩ = 0 :=
              (mul_eq_zero.mp hsq).resolve_right hzz
            rcases hu_bool ⟨c.1 + j, hk_lt⟩ with h0 | h1'
            · rw [h0] at h1; simp at h1
            · simp [interpretation, h1']
        | not =>
          have hlen : g.2.length = 1 := by simpa [g, hop] using hspec.1
          set a := g.2.getD 0 0
          have ha_mem : a ∈ g.2 := getD_mem_of_lt (by omega)
          have ha_lt_t : a < t := by have := hspec.2 _ ha_mem; omega
          have ha_lt : a < w := lt_trans ha_lt_t ht
          have ha_get : g.2[0]? = some a := getElem?_eq_some_getD (by omega)
          have hiha := ih a ha_lt_t ha_lt
          rw [hop] at hgeq
          rw [evalQuadMatrix_matOfList_quadMat4 hw_lt hw_lt hk_lt' hk_lt'
            (Nat.lt_succ_of_lt ha_lt) (Nat.lt_succ_of_lt ha_lt) h0_lt h0_lt] at hgeq
          rw [hu_mul _ hk_lt, hu_mul _ ha_lt] at hgeq
          have hsq : (1 - u ⟨c.1 + j, hk_lt⟩ * u ⟨c.1 + j, hk_lt⟩ -
              u ⟨a, ha_lt⟩ * u ⟨a, ha_lt⟩) * (z * z) = 0 := by
            linear_combination hgeq
          have heq0 : 1 - u ⟨c.1 + j, hk_lt⟩ * u ⟨c.1 + j, hk_lt⟩ -
              u ⟨a, ha_lt⟩ * u ⟨a, ha_lt⟩ = 0 :=
            (mul_eq_zero.mp hsq).resolve_right hzz
          simp only [interpretation, Fin.val_zero, ha_get, Option.elim_some]
          rw [hiha] at heq0
          rcases hu_bool ⟨c.1 + j, hk_lt⟩ with h0 | h1 <;>
            cases hb : trace.getD a false <;> simp_all
        | and =>
          have hlen : g.2.length = 2 := by simpa [g, hop] using hspec.1
          set a := g.2.getD 0 0
          set b := g.2.getD 1 0
          have ha_mem : a ∈ g.2 := getD_mem_of_lt (by omega)
          have hb_mem : b ∈ g.2 := getD_mem_of_lt (by omega)
          have ha_lt_t : a < t := by have := hspec.2 _ ha_mem; omega
          have hb_lt_t : b < t := by have := hspec.2 _ hb_mem; omega
          have ha_lt : a < w := lt_trans ha_lt_t ht
          have hb_lt : b < w := lt_trans hb_lt_t ht
          have ha_get : g.2[0]? = some a := getElem?_eq_some_getD (by omega)
          have hb_get : g.2[1]? = some b := getElem?_eq_some_getD (by omega)
          have hiha := ih a ha_lt_t ha_lt
          have hihb := ih b hb_lt_t hb_lt
          rw [hop] at hgeq
          rw [evalQuadMatrix_matOfList_quadMat4 hk_lt' hk_lt'
            (Nat.lt_succ_of_lt ha_lt) (Nat.lt_succ_of_lt hb_lt) h0_lt h0_lt h0_lt h0_lt] at hgeq
          rw [hu_mul _ hk_lt, hu_mul _ ha_lt, hu_mul _ hb_lt] at hgeq
          have hsq : (u ⟨c.1 + j, hk_lt⟩ * u ⟨c.1 + j, hk_lt⟩ -
              u ⟨a, ha_lt⟩ * u ⟨b, hb_lt⟩) * (z * z) = 0 := by
            linear_combination hgeq
          have heq0 : u ⟨c.1 + j, hk_lt⟩ * u ⟨c.1 + j, hk_lt⟩ -
              u ⟨a, ha_lt⟩ * u ⟨b, hb_lt⟩ = 0 :=
            (mul_eq_zero.mp hsq).resolve_right hzz
          simp only [interpretation, Fin.val_zero, Fin.val_one, ha_get, hb_get, Option.elim_some]
          rw [hiha, hihb] at heq0
          rcases hu_bool ⟨c.1 + j, hk_lt⟩ with h0 | h1 <;>
            cases hta : trace.getD a false <;> cases htb : trace.getD b false <;> simp_all
        | or =>
          have hlen : g.2.length = 2 := by simpa [g, hop] using hspec.1
          set a := g.2.getD 0 0
          set b := g.2.getD 1 0
          have ha_mem : a ∈ g.2 := getD_mem_of_lt (by omega)
          have hb_mem : b ∈ g.2 := getD_mem_of_lt (by omega)
          have ha_lt_t : a < t := by have := hspec.2 _ ha_mem; omega
          have hb_lt_t : b < t := by have := hspec.2 _ hb_mem; omega
          have ha_lt : a < w := lt_trans ha_lt_t ht
          have hb_lt : b < w := lt_trans hb_lt_t ht
          have ha_get : g.2[0]? = some a := getElem?_eq_some_getD (by omega)
          have hb_get : g.2[1]? = some b := getElem?_eq_some_getD (by omega)
          have hiha := ih a ha_lt_t ha_lt
          have hihb := ih b hb_lt_t hb_lt
          rw [hop] at hgeq
          rw [evalQuadMatrix_matOfList_quadMat4 hk_lt' hk_lt'
            (Nat.lt_succ_of_lt ha_lt) hw_lt (Nat.lt_succ_of_lt hb_lt) hw_lt
            (Nat.lt_succ_of_lt ha_lt) (Nat.lt_succ_of_lt hb_lt)] at hgeq
          rw [hu_mul _ hk_lt, hu_mul _ ha_lt, hu_mul _ hb_lt] at hgeq
          have hsq : (u ⟨c.1 + j, hk_lt⟩ * u ⟨c.1 + j, hk_lt⟩ -
              u ⟨a, ha_lt⟩ - u ⟨b, hb_lt⟩ + u ⟨a, ha_lt⟩ * u ⟨b, hb_lt⟩) * (z * z) = 0 := by
            linear_combination hgeq
          have heq0 : u ⟨c.1 + j, hk_lt⟩ * u ⟨c.1 + j, hk_lt⟩ -
              u ⟨a, ha_lt⟩ - u ⟨b, hb_lt⟩ + u ⟨a, ha_lt⟩ * u ⟨b, hb_lt⟩ = 0 :=
            (mul_eq_zero.mp hsq).resolve_right hzz
          simp only [interpretation, Fin.val_zero, Fin.val_one, ha_get, hb_get, Option.elim_some]
          rw [hiha, hihb] at heq0
          rcases hu_bool ⟨c.1 + j, hk_lt⟩ with h0 | h1 <;>
            cases hta : trace.getD a false <;> cases htb : trace.getD b false <;> simp_all
  -- Apply the output equation to show `c.2.eval interpretation xin 0 = true`
  set o := c.2.code.2.getD 0 0
  have ho_eq : o = (c.2.outputs 0).toNat := circuit_output_eq c
  have ho_lt : o < w := by
    rw [ho_eq, hw_size]
    exact Wire.toNat_lt (c.2.outputs 0)
  have hout_mem : quadMat4 (w + 1) w w 1 o o (-1) 0 0 0 0 0 0 ∈
      (circuitCodeToQuadEq F c.1 c.2.code).equations := by
    simp only [circuitCodeToQuadEq, List.mem_append, List.mem_singleton]
    exact Or.inr rfl
  have hout := hy_sat _ hout_mem
  rw [evalQuadMatrix_matOfList_quadMat4 (Nat.lt_succ_self w) (Nat.lt_succ_self w)
    (Nat.lt_succ_of_lt ho_lt) (Nat.lt_succ_of_lt ho_lt)
    (Nat.succ_pos w) (Nat.succ_pos w) (Nat.succ_pos w) (Nat.succ_pos w)] at hout
  rw [hu_mul o ho_lt] at hout
  have hsq : (1 - u ⟨o, ho_lt⟩ * u ⟨o, ho_lt⟩) * (z * z) = 0 := by
    linear_combination hout
  have huo_eq : 1 - u ⟨o, ho_lt⟩ * u ⟨o, ho_lt⟩ = 0 :=
    (mul_eq_zero.mp hsq).resolve_right (mul_ne_zero hz0 hz0)
  have htr_o : trace.getD o false = true := by
    have htr := htrace_eq o ho_lt
    rw [htr] at huo_eq
    cases hb : trace.getD o false
    · rw [hb] at huo_eq; simp at huo_eq
    · rfl
  rw [mem_CircuitSAT]
  refine ⟨xin, ?_⟩
  rw [Circuit.eval_eq_evalOutput, evalOutput, ← ho_eq]
  exact htr_o

/-! ### Polynomial-time computability of `circuitToQuadEq` -/

private theorem computableInPolyTime_quadMat4 {F : Type} [Ring F] [Finite F]
    {α : Type} {encIn : α ↪ List Bool}
    {d a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : α → ℕ} {c₁ c₂ c₃ c₄ : α → F}
    (hd : ComputableInPolyTime d encIn encUnary)
    (ha₁ : ComputableInPolyTime a₁ encIn encNat) (hb₁ : ComputableInPolyTime b₁ encIn encNat)
    (hc₁ : ComputableInPolyTime c₁ encIn (encFinite F))
    (ha₂ : ComputableInPolyTime a₂ encIn encNat) (hb₂ : ComputableInPolyTime b₂ encIn encNat)
    (hc₂ : ComputableInPolyTime c₂ encIn (encFinite F))
    (ha₃ : ComputableInPolyTime a₃ encIn encNat) (hb₃ : ComputableInPolyTime b₃ encIn encNat)
    (hc₃ : ComputableInPolyTime c₃ encIn (encFinite F))
    (ha₄ : ComputableInPolyTime a₄ encIn encNat) (hb₄ : ComputableInPolyTime b₄ encIn encNat)
    (hc₄ : ComputableInPolyTime c₄ encIn (encFinite F)) :
    ComputableInPolyTime
      (fun x => quadMat4 (d x) (a₁ x) (b₁ x) (c₁ x) (a₂ x) (b₂ x) (c₂ x)
        (a₃ x) (b₃ x) (c₃ x) (a₄ x) (b₄ x) (c₄ x))
      encIn (encList (encList (encFinite F))) := by
  have hadd : ComputableInPolyTime (fun p : F × F => p.1 + p.2)
      (encPair (encFinite F) (encFinite F)) (encFinite F) := of_finite _
  have hand : ComputableInPolyTime (fun p : Bool × Bool => p.1 && p.2)
      (encPair encBool encBool) encBool := of_finite _
  unfold quadMat4
  refine mapWithInput (range.comp hd) ?_
  refine mapWithInput (range.comp (hd.comp (fst _ _))) ?_
  have hi : ComputableInPolyTime (fun t : (α × ℕ) × ℕ => t.1.2)
      (encPair (encPair encIn encUnary) encUnary) encNat :=
    unary_to_binary.comp ((snd encIn encUnary).comp (fst _ _))
  have hj : ComputableInPolyTime (fun t : (α × ℕ) × ℕ => t.2)
      (encPair (encPair encIn encUnary) encUnary) encNat :=
    unary_to_binary.comp (snd _ _)
  have hterm : ∀ {a b : α → ℕ} {c : α → F},
      ComputableInPolyTime a encIn encNat →
      ComputableInPolyTime b encIn encNat →
      ComputableInPolyTime c encIn (encFinite F) →
      ComputableInPolyTime
        (fun t : (α × ℕ) × ℕ => quadTermEntry t.1.2 t.2 (a t.1.1) (b t.1.1) (c t.1.1))
        (encPair (encPair encIn encUnary) encUnary) (encFinite F) := by
    intro a b c ha hb hc
    have hcond : ComputableInPolyTime
        (fun t : (α × ℕ) × ℕ => (t.1.2 == a t.1.1) && (t.2 == b t.1.1))
        (encPair (encPair encIn encUnary) encUnary) encBool :=
      hand.comp ((beq hi ((ha.comp (fst _ _)).comp (fst _ _))).prod
        (beq hj ((hb.comp (fst _ _)).comp (fst _ _))))
    exact hcond.ite ((hc.comp (fst _ _)).comp (fst _ _)) (const 0)
  have ht₁ := hterm ha₁ hb₁ hc₁
  have ht₂ := hterm ha₂ hb₂ hc₂
  have ht₃ := hterm ha₃ hb₃ hc₃
  have ht₄ := hterm ha₄ hb₄ hc₄
  exact hadd.comp ((hadd.comp ((hadd.comp (ht₁.prod ht₂)).prod ht₃)).prod ht₄)

/-- `circuitToQuadEq F` is computable in deterministic polynomial time for every finite field
`F`. -/
theorem computableInPolyTime_circuitToQuadEq (F : Type) [Field F] [Finite F] :
    ComputableInPolyTime (circuitToQuadEq F) (encCircuit 1) (encQuadEqSystem F) := by
  let encC := encPair encUnary encCode
  have hcode_raw : ComputableInPolyTime
      (fun p : ℕ × (List (Op × List ℕ) × List ℕ) => circuitCodeToQuadEq F p.1 p.2)
      encC (encQuadEqSystem F) := by
    have hn : ComputableInPolyTime (fun p : ℕ × (List (Op × List ℕ) × List ℕ) => p.1)
        encC encUnary := fst _ _
    have hgates : ComputableInPolyTime (fun p : ℕ × (List (Op × List ℕ) × List ℕ) => p.2.1)
        encC (encList encGate) := (snd _ _).fst'
    have houts : ComputableInPolyTime (fun p : ℕ × (List (Op × List ℕ) × List ℕ) => p.2.2)
        encC (encList encNat) := (snd _ _).snd'
    have hw : ComputableInPolyTime
        (fun p : ℕ × (List (Op × List ℕ) × List ℕ) => p.1 + p.2.1.length)
        encC encUnary :=
      unary_add.comp (hn.prod ((length (enc := encGate)).comp hgates))
    have hd : ComputableInPolyTime
        (fun p : ℕ × (List (Op × List ℕ) × List ℕ) => p.1 + p.2.1.length + 1)
        encC encUnary :=
      unary_add.comp (hw.prod (const 1))
    have hboolEqs : ComputableInPolyTime
        (fun p : ℕ × (List (Op × List ℕ) × List ℕ) =>
          (List.range (p.1 + p.2.1.length)).map fun i =>
            quadMat4 (p.1 + p.2.1.length + 1) i i 1 i (p.1 + p.2.1.length) (-1 : F)
              0 0 0 0 0 0)
        encC (encList (encList (encList (encFinite F)))) := by
      refine mapWithInput (range.comp hw) ?_
      have hd' : ComputableInPolyTime
          (fun t : (ℕ × (List (Op × List ℕ) × List ℕ)) × ℕ => t.1.1 + t.1.2.1.length + 1)
          (encPair encC encUnary) encUnary :=
        hd.comp (fst encC encUnary)
      have hi : ComputableInPolyTime
          (fun t : (ℕ × (List (Op × List ℕ) × List ℕ)) × ℕ => t.2)
          (encPair encC encUnary) encNat :=
        unary_to_binary.comp (snd encC encUnary)
      have hw' : ComputableInPolyTime
          (fun t : (ℕ × (List (Op × List ℕ) × List ℕ)) × ℕ => t.1.1 + t.1.2.1.length)
          (encPair encC encUnary) encNat :=
        unary_to_binary.comp (hw.comp (fst encC encUnary))
      exact computableInPolyTime_quadMat4 hd' hi hi (const 1) hi hw' (const (-1))
        (const 0) (const 0) (const 0) (const 0) (const 0) (const 0)
    have hgateEqs : ComputableInPolyTime
        (fun p : ℕ × (List (Op × List ℕ) × List ℕ) =>
          p.2.1.zipIdx.map fun g =>
            gateQuadMat F (p.1 + p.2.1.length + 1) (p.1 + p.2.1.length) p.1 g)
        encC (encList (encList (encList (encFinite F)))) := by
      refine mapWithInput ((zipIdx encGate).comp hgates) ?_
      let encG := encPair encC (encPair encGate encUnary)
      have hd' : ComputableInPolyTime (fun t : (ℕ × (List (Op × List ℕ) × List ℕ)) ×
          ((Op × List ℕ) × ℕ) => t.1.1 + t.1.2.1.length + 1) encG encUnary :=
        hd.comp (fst _ _)
      have hw' : ComputableInPolyTime (fun t : (ℕ × (List (Op × List ℕ) × List ℕ)) ×
          ((Op × List ℕ) × ℕ) => t.1.1 + t.1.2.1.length) encG encNat :=
        unary_to_binary.comp (hw.comp (fst _ _))
      have hk : ComputableInPolyTime (fun t : (ℕ × (List (Op × List ℕ) × List ℕ)) ×
          ((Op × List ℕ) × ℕ) => t.1.1 + t.2.2) encG encNat :=
        unary_to_binary.comp (unary_add.comp ((hn.comp (fst _ _)).prod (snd _ _).snd'))
      have hargs : ComputableInPolyTime (fun t : (ℕ × (List (Op × List ℕ) × List ℕ)) ×
          ((Op × List ℕ) × ℕ) => t.2.1.2) encG (encList encNat) :=
        (snd _ _).fst'.snd'
      have ha : ComputableInPolyTime (fun t : (ℕ × (List (Op × List ℕ) × List ℕ)) ×
          ((Op × List ℕ) × ℕ) => t.2.1.2.getD 0 0) encG encNat :=
        listGetD_binary (encA := encNat) 0 hargs (const 0)
      have hb : ComputableInPolyTime (fun t : (ℕ × (List (Op × List ℕ) × List ℕ)) ×
          ((Op × List ℕ) × ℕ) => t.2.1.2.getD 1 0) encG encNat :=
        listGetD_binary (encA := encNat) 0 hargs (const 1)
      have hop : ComputableInPolyTime (fun t : (ℕ × (List (Op × List ℕ) × List ℕ)) ×
          ((Op × List ℕ) × ℕ) => t.2.1.1) encG encOp :=
        (snd _ _).fst'.fst'
      refine finite_cases (tagEncoding := encOp)
        (branch := fun op t =>
          let d := t.1.1 + t.1.2.1.length + 1
          let w := t.1.1 + t.1.2.1.length
          let k := t.1.1 + t.2.2
          let a := t.2.1.2.getD 0 0
          let b := t.2.1.2.getD 1 0
          match op with
          | .const false => quadMat4 d k k (1 : F) 0 0 0 0 0 0 0 0 0
          | .const true => quadMat4 d w w (1 : F) k k (-1) 0 0 0 0 0 0
          | .not => quadMat4 d w w (1 : F) k k (-1) a a (-1) 0 0 0
          | .and => quadMat4 d k k (1 : F) a b (-1) 0 0 0 0 0 0
          | .or => quadMat4 d k k (1 : F) a w (-1) b w (-1) a b 1)
        hop fun op => ?_
      cases op with
      | const v =>
        cases v with
        | false =>
          exact computableInPolyTime_quadMat4 hd' hk hk (const 1)
            (const 0) (const 0) (const 0) (const 0) (const 0) (const 0)
            (const 0) (const 0) (const 0)
        | true =>
          exact computableInPolyTime_quadMat4 hd' hw' hw' (const 1)
            hk hk (const (-1)) (const 0) (const 0) (const 0)
            (const 0) (const 0) (const 0)
      | not =>
        exact computableInPolyTime_quadMat4 hd' hw' hw' (const 1)
          hk hk (const (-1)) ha ha (const (-1)) (const 0) (const 0) (const 0)
      | and =>
        exact computableInPolyTime_quadMat4 hd' hk hk (const 1)
          ha hb (const (-1)) (const 0) (const 0) (const 0) (const 0) (const 0) (const 0)
      | or =>
        exact computableInPolyTime_quadMat4 hd' hk hk (const 1)
          ha hw' (const (-1)) hb hw' (const (-1)) ha hb (const 1)
    have ho : ComputableInPolyTime
        (fun p : ℕ × (List (Op × List ℕ) × List ℕ) => p.2.2.getD 0 0) encC encNat :=
      listGetD_binary (encA := encNat) 0 houts (const 0)
    have houtEq : ComputableInPolyTime
        (fun p : ℕ × (List (Op × List ℕ) × List ℕ) =>
          quadMat4 (p.1 + p.2.1.length + 1) (p.1 + p.2.1.length) (p.1 + p.2.1.length) (1 : F)
            (p.2.2.getD 0 0) (p.2.2.getD 0 0) (-1) 0 0 0 0 0 0)
        encC (encList (encList (encFinite F))) :=
      computableInPolyTime_quadMat4 hd (unary_to_binary.comp hw) (unary_to_binary.comp hw)
        (const 1) ho ho (const (-1)) (const 0) (const 0) (const 0) (const 0) (const 0) (const 0)
    have heqs : ComputableInPolyTime
        (fun p : ℕ × (List (Op × List ℕ) × List ℕ) =>
          (circuitCodeToQuadEq F p.1 p.2).equations)
        encC (encList (encList (encList (encFinite F)))) :=
      listAppend' (listAppend' hboolEqs hgateEqs) (cons' houtEq (const []))
    exact (hd.prod heqs).of_enc_eq fun p => encQuadEqSystem_apply _
  exact hcode_raw.comp (Boolean.computableInPolyTime_arity_code 1)

/-! ### Proposition `prop:quadeq`: NP-hardness of homogeneous quadratic equations -/

/-- `CircuitSAT` Karp-reduces in deterministic polynomial time to `DistHomQuadEqPromise F`. -/
theorem polyTimeReducible_circuitSAT_distHomQuadEq (F : Type) [Field F] [Finite F] :
    PromiseProblem.PolyTimeReducible (encCircuit 1) (encQuadEqSystem F)
      (PromiseProblem.ofSet CircuitSAT) (DistHomQuadEqPromise F) :=
  ⟨circuitToQuadEq F, computableInPolyTime_circuitToQuadEq F,
    fun _ hc => circuitToQuadEq_yes hc,
    fun _ hc => circuitToQuadEq_no hc⟩

/-- **Proposition `prop:quadeq` (distinguished-coordinate form)** (`main.tex:179-188`):
for every finite field `F`, `DistHomQuadEqPromise F` is NP-hard. -/
theorem distHomQuadEq_npHard (F : Type) [Field F] [Finite F] :
    PromiseProblem.NPHard (encQuadEqSystem F) (DistHomQuadEqPromise F) :=
  (PromiseProblem.npHard_ofSet_iff.mpr CircuitSAT_npHard).trans
    (polyTimeReducible_circuitSAT_distHomQuadEq F)

/-- **Proposition `prop:quadeq`** (`main.tex:179-188`): for every finite field `F`,
`HomQuadEqPromise F` is NP-hard. -/
theorem homQuadEq_npHard (F : Type) [Field F] [Finite F] :
    PromiseProblem.NPHard (encQuadEqSystem F) (HomQuadEqPromise F) :=
  (distHomQuadEq_npHard F).trans
    ⟨id, ComputableInPolyTime.id',
      fun _ h => by
        rw [mem_distHomQuadEqPromise_yes] at h
        rw [mem_homQuadEqPromise_yes]
        obtain ⟨_, x, hx0, h01, _, hsat⟩ := h
        exact ⟨x, hx0, h01, hsat⟩,
      fun _ h => by
        rw [mem_distHomQuadEqPromise_no] at h
        rw [mem_homQuadEqPromise_no]
        exact h.2⟩

end Papers.arxiv_2503_11131
