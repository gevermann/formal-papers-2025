module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Fischer, Marvin Künnemann, Mirza
   Redžić, Julian Stieß, "The Role of Regularity in (Hyper-)Clique Detection and Implications
   for Optimizing Boolean CSPs", arXiv:2505.17314, https://arxiv.org/abs/2505.17314, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2025.78. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.RateExponent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2505_17314.WordRAM

import CslibFrontier.Computability.WordRAM.CountingLoop
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Rectangular and Square Word-RAM Matrix Multiplication Exponents

Formalizes `{0, 1}` rectangular matrix multiplication `(n^a × n^b) × (n^b × n^c)` over `ℕ` on
`Cslib.WordRAM` (`Basis.standard`) and its rate exponents `rectMatMulOmega a b c` (`ω(a, b, c)`)
and `matMulOmega` (`ω = ω(1, 1, 1)`) via `Cslib.rateExponent`, under standard Lean axioms:

- `naiveMatMulCode`, `rectMatMulAtRate_sum`, `rectMatMulOmega_le_sum`: naive triple-loop Word-RAM
  matrix multiplication runs in `O(n^{a + b + c})` instructions, proving
  `rectMatMulOmega a b c ≤ a + b + c`.
- `rectMatMulAtRate_of_lt`: every rate strictly above `rectMatMulOmega a b c` is attained on
  `Cslib.WordRAM`.
- `max_le_rectMatMulOmega`: for all `1 ≤ a`, `1 ≤ b`, `1 ≤ c`, uninspected-entry and
  output-sparsity lower bounds prove
  `max (a + b) (max (b + c) (a + c)) ≤ rectMatMulOmega a b c`.
- `two_le_matMulOmega_and_le_three`: `2 ≤ matMulOmega ∧ matMulOmega ≤ 3`.
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset

/-! ### 1. Rectangular Matrix Multiplication Carrier and Rate Exponent -/

/-- A `{0, 1}`-valued rectangular matrix multiplication instance `(p × q) × (q × r)` over `ℕ`. -/
structure RectMatMulInstance where
  /-- Number of rows of `matA`. -/
  p : ℕ
  /-- Shared inner dimension (columns of `matA`, rows of `matB`). -/
  q : ℕ
  /-- Number of columns of `matB`. -/
  r : ℕ
  /-- Left factor `A` of shape `p × q`. -/
  matA : Fin p → Fin q → ℕ
  /-- Right factor `B` of shape `q × r`. -/
  matB : Fin q → Fin r → ℕ
  /-- Entries of `A` lie in `{0, 1}`. -/
  matA_le_one : ∀ i l, matA i l ≤ 1
  /-- Entries of `B` lie in `{0, 1}`. -/
  matB_le_one : ∀ l j, matB l j ≤ 1

/-- Flat row-major word encoding `[p, q, r, A_{0,0}, ..., A_{p-1,q-1}, B_{0,0}, ..., B_{q-1,r-1}]`
of `RectMatMulInstance`. -/
@[expose] def encodeRectMatMul (M : RectMatMulInstance) : List ℕ :=
  [M.p, M.q, M.r] ++
    ((List.finRange M.p).flatMap fun i ↦ (List.finRange M.q).map fun l ↦ M.matA i l) ++
    ((List.finRange M.q).flatMap fun l ↦ (List.finRange M.r).map fun j ↦ M.matB l j)

/-- Header-plus-payload expansion of `encodeRectMatMul M`. -/
theorem encodeRectMatMul_eq (M : RectMatMulInstance) :
    encodeRectMatMul M =
      [M.p, M.q, M.r] ++
        ((List.finRange M.p).flatMap fun i ↦ (List.finRange M.q).map fun l ↦ M.matA i l) ++
        ((List.finRange M.q).flatMap fun l ↦ (List.finRange M.r).map fun j ↦ M.matB l j) := rfl

/-- Exact word length `3 + p * q + q * r` of `encodeRectMatMul M`. -/
theorem length_encodeRectMatMul (M : RectMatMulInstance) :
    (encodeRectMatMul M).length = 3 + M.p * M.q + M.q * M.r := by
  have hA : (((List.finRange M.p).flatMap fun i ↦
      (List.finRange M.q).map fun l ↦ M.matA i l)).length = M.p * M.q := by
    rw [List.length_flatMap]; simp
  have hB : (((List.finRange M.q).flatMap fun l ↦
      (List.finRange M.r).map fun j ↦ M.matB l j)).length = M.q * M.r := by
    rw [List.length_flatMap]; simp
  simp only [encodeRectMatMul, List.length_append, hA, hB, List.length_cons, List.length_nil]

/-- Exact matrix product output `[p, r, C_{0,0}, ..., C_{p-1,r-1}]` where
`C_{i,j} = ∑ l : Fin q, A_{i,l} * B_{l,j}`. -/
@[expose] def rectMatMulOutput (M : RectMatMulInstance) : List ℕ :=
  [M.p, M.r] ++
    ((List.finRange M.p).flatMap fun i ↦
      (List.finRange M.r).map fun j ↦ ∑ l : Fin M.q, M.matA i l * M.matB l j)

/-- Exact word length `2 + p * r` of `rectMatMulOutput M`. -/
theorem length_rectMatMulOutput (M : RectMatMulInstance) :
    (rectMatMulOutput M).length = 2 + M.p * M.r := by
  have hC : (((List.finRange M.p).flatMap fun i ↦
      (List.finRange M.r).map fun j ↦ ∑ l : Fin M.q, M.matA i l * M.matB l j)).length =
        M.p * M.r := by
    rw [List.length_flatMap]; simp
  simp [rectMatMulOutput, hC]; omega

/-- Scale parameter `p + q + r + 3` for word-size admissibility on `RectMatMulInstance`. -/
@[expose] def RectMatMulInstance.scale (M : RectMatMulInstance) : ℕ :=
  M.p + M.q + M.r + 3

/-- Additive formula for `RectMatMulInstance.scale M`. -/
theorem RectMatMulInstance.scale_eq (M : RectMatMulInstance) :
    M.scale = M.p + M.q + M.r + 3 := rfl

private lemma le_scale_cubed (M : RectMatMulInstance) :
    8 + M.p * M.q + M.q * M.r + M.p * M.r + M.p + M.q + M.r ≤ M.scale ^ 3 ∧
    M.scale ^ 3 < (M.scale + 1) ^ 3 := by
  refine ⟨by dsimp only [RectMatMulInstance.scale]; ring_nf; omega,
    Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide)⟩

/-- Every word of `encodeRectMatMul M` and its length fit in `logWidth 3 M.scale` bits. -/
theorem inputFits_encodeRectMatMul (M : RectMatMulInstance) :
    InputFits (logWidth 3 M.scale) (encodeRectMatMul M) := by
  obtain ⟨hle, hlt⟩ := le_scale_cubed M
  refine ⟨fits_of_lt_pow ?_, fun v hv ↦ fits_of_lt_pow ?_⟩
  · rw [length_encodeRectMatMul]; omega
  · simp only [encodeRectMatMul, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_map] at hv
    rcases hv with ((rfl | rfl | rfl) | ⟨i, _, l, _, rfl⟩) | ⟨l, _, j, _, rfl⟩
    · omega
    · omega
    · omega
    · have := M.matA_le_one i l; omega
    · have := M.matB_le_one l j; omega

/-- Rectangular `{0, 1}` matrix multiplication `(n^a × n^b) × (n^b × n^c)` is solvable at rate
exponent `γ` on `Cslib.WordRAM` (`Basis.standard`) if a uniform fixed Word-RAM program computes
`rectMatMulOutput` on all instances within `C_scale`-scaled shapes `(p ≤ C n^a, q ≤ C n^b,
r ≤ C n^c)` in `O(n^γ)` instructions. -/
@[expose] def RectMatMulAtRate (a b c : ℕ) (γ : ℝ) : Prop :=
  ∃ (kW R : ℕ) (p : Program .standard R) (time : RectMatMulInstance → ℕ → ℕ),
    0 < kW ∧
    p.ComputesListInTime (fun _ ↦ encodeRectMatMul) time
      (fun M w ↦ logWidth kW M.scale ≤ w) rectMatMulOutput ∧
    ∀ C_scale : ℕ, 0 < C_scale →
      ∃ K : ℕ, 0 < K ∧ ∀ (n : ℕ) (M : RectMatMulInstance) (w : ℕ),
        1 ≤ n →
        M.p ≤ C_scale * n ^ a →
        M.q ≤ C_scale * n ^ b →
        M.r ≤ C_scale * n ^ c →
        logWidth kW M.scale ≤ w →
        (time M w : ℝ) ≤ (K : ℝ) * (n : ℝ) ^ γ

/-- Monotonicity of `RectMatMulAtRate` in the rate exponent `γ`. -/
theorem RectMatMulAtRate.mono {a b c : ℕ} {γ₁ γ₂ : ℝ} (h : RectMatMulAtRate a b c γ₁)
    (hle : γ₁ ≤ γ₂) : RectMatMulAtRate a b c γ₂ := by
  obtain ⟨kW, R, p, time, hkW, hp, hbound⟩ := h
  refine ⟨kW, R, p, time, hkW, hp, fun C_scale hC ↦ ?_⟩
  obtain ⟨K, hK, hKb⟩ := hbound C_scale hC
  refine ⟨K, hK, fun n M w hn hp_le hq_le hr_le hw ↦
    (hKb n M w hn hp_le hq_le hr_le hw).trans ?_⟩
  gcongr
  exact_mod_cast hn

/-- Rectangular Word-RAM matrix multiplication exponent `ω(a, b, c)`, defined via
`Cslib.rateExponent` by normalizing `[0, a + b + c]` to `[0, 1]`. -/
noncomputable def rectMatMulOmega (a b c : ℕ) : ℝ :=
  (a + b + c : ℝ) * rateExponent fun δ ↦ RectMatMulAtRate a b c ((a + b + c : ℝ) * δ)

/-- Square Word-RAM matrix multiplication exponent `ω = ω(1, 1, 1)`. -/
noncomputable def matMulOmega : ℝ := rectMatMulOmega 1 1 1

/-! ### 2. Naive Triple-Loop Matrix Multiplication and Upper Bound -/

private lemma getElem?_flatMap_finRange {p q : ℕ} (f : Fin p → Fin q → ℕ) (i : Fin p)
    (l : Fin q) :
    (((List.finRange p).flatMap fun i' ↦
      (List.finRange q).map fun l' ↦ f i' l'))[i.val * q + l.val]? = some (f i l) := by
  have hsplit : List.finRange p =
      (List.finRange p).take i.val ++ i :: (List.finRange p).drop (i.val + 1) := by
    have hi_get : (List.finRange p)[i.val]'(by simp) = i := by simp
    conv_lhs => rw [← List.take_append_drop i.val (List.finRange p)]
    rw [List.drop_eq_getElem_cons (by simp), hi_get]
  have htake : (((List.finRange p).take i.val).flatMap fun i' ↦
      (List.finRange q).map fun l' ↦ f i' l').length = i.val * q := by
    rw [List.length_flatMap]; simp
  rw [hsplit, List.flatMap_append, List.flatMap_cons,
    List.getElem?_append_right (by rw [htake]; omega), htake,
    show i.val * q + l.val - i.val * q = l.val from by omega,
    List.getElem?_append_left (by simp), List.getElem?_map,
    List.getElem?_eq_getElem (by simp)]
  simp

private lemma getElem?_encodeRectMatMul_A (M : RectMatMulInstance) (i : Fin M.p) (l : Fin M.q) :
    (encodeRectMatMul M)[3 + i.val * M.q + l.val]? = some (M.matA i l) := by
  let listA := (List.finRange M.p).flatMap fun i' ↦ (List.finRange M.q).map fun l' ↦ M.matA i' l'
  have hlenA : listA.length = M.p * M.q := by dsimp only [listA]; rw [List.length_flatMap]; simp
  have hltA : i.val * M.q + l.val < listA.length := by
    rw [hlenA]
    calc i.val * M.q + l.val < i.val * M.q + M.q := Nat.add_lt_add_left l.isLt _
      _ = (i.val + 1) * M.q := by ring
      _ ≤ M.p * M.q := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
  change ([M.p, M.q, M.r] ++ (listA ++
    ((List.finRange M.q).flatMap fun l' ↦ (List.finRange M.r).map fun j' ↦ M.matB l' j')))[3 +
      i.val * M.q + l.val]? = _
  have h3 : ([M.p, M.q, M.r] : List ℕ).length = 3 := rfl
  rw [List.getElem?_append_right (by rw [h3]; omega), h3,
    show 3 + i.val * M.q + l.val - 3 = i.val * M.q + l.val from by omega,
    List.getElem?_append_left hltA]
  exact getElem?_flatMap_finRange M.matA i l

private lemma getElem?_encodeRectMatMul_B (M : RectMatMulInstance) (l : Fin M.q) (j : Fin M.r) :
    (encodeRectMatMul M)[3 + M.p * M.q + l.val * M.r + j.val]? = some (M.matB l j) := by
  let listA := (List.finRange M.p).flatMap fun i' ↦ (List.finRange M.q).map fun l' ↦ M.matA i' l'
  let listB := (List.finRange M.q).flatMap fun l' ↦ (List.finRange M.r).map fun j' ↦ M.matB l' j'
  have hlenA : listA.length = M.p * M.q := by dsimp only [listA]; rw [List.length_flatMap]; simp
  change ([M.p, M.q, M.r] ++ (listA ++ listB))[3 + M.p * M.q + l.val * M.r + j.val]? = _
  have h3 : ([M.p, M.q, M.r] : List ℕ).length = 3 := rfl
  rw [List.getElem?_append_right (by rw [h3]; omega), h3,
    show 3 + M.p * M.q + l.val * M.r + j.val - 3 = M.p * M.q + (l.val * M.r + j.val) from by omega,
    List.getElem?_append_right (by rw [hlenA]; omega), hlenA, Nat.add_sub_cancel_left]
  exact getElem?_flatMap_finRange M.matB l j

private lemma getElem?_rectMatMulOutput_entry (M : RectMatMulInstance) (i : Fin M.p)
    (j : Fin M.r) :
    (rectMatMulOutput M)[2 + i.val * M.r + j.val]? =
      some (∑ l : Fin M.q, M.matA i l * M.matB l j) := by
  let listC := (List.finRange M.p).flatMap fun i' ↦
    (List.finRange M.r).map fun j' ↦ ∑ l : Fin M.q, M.matA i' l * M.matB l j'
  change ([M.p, M.r] ++ listC)[2 + i.val * M.r + j.val]? = _
  have h2 : ([M.p, M.r] : List ℕ).length = 2 := rfl
  rw [List.getElem?_append_right (by rw [h2]; omega), h2,
    show 2 + i.val * M.r + j.val - 2 = i.val * M.r + j.val from by omega]
  exact getElem?_flatMap_finRange (fun i' j' ↦ ∑ l : Fin M.q, M.matA i' l * M.matB l j') i j

/-- Inner dot-product body on 16 registers:
`0=p, 1=q, 2=r, 3=baseA(=4), 4=baseB, 5=outBase, 6=i, 7=j, 8=l, 9=acc, 10=one, 11=t1, 12=t2,
13=t3, 14=outCur, 15=t4`. -/
def naiveMatMulInnerBody : Code .standard 16 :=
  .seq (.op (.bin .mul 11 6 1)) <|
  .seq (.op (.bin .add 11 11 8)) <|
  .seq (.op (.bin .add 11 3 11)) <|
  .seq (.op (.load 12 11)) <|
  .seq (.op (.bin .mul 11 8 2)) <|
  .seq (.op (.bin .add 11 11 7)) <|
  .seq (.op (.bin .add 11 4 11)) <|
  .seq (.op (.load 13 11)) <|
  .seq (.op (.bin .mul 12 12 13)) <|
  .seq (.op (.bin .add 9 9 12)) <|
  .op (.bin .add 8 8 10)

/-- Middle column-loop body computing entry `(i, j)` and storing it at `*outCur`. -/
def naiveMatMulColBody : Code .standard 16 :=
  .seq (.op (.const 8 0)) <|
  .seq (.op (.const 9 0)) <|
  .seq (.loop (.lt 8 1) naiveMatMulInnerBody) <|
  .seq (.op (.store 14 9)) <|
  .seq (.op (.bin .add 14 14 10)) <|
  .op (.bin .add 7 7 10)

/-- Outer row-loop body iterating `j` from `0` to `r`. -/
def naiveMatMulRowBody : Code .standard 16 :=
  .seq (.op (.const 7 0)) <|
  .seq (.loop (.lt 7 2) naiveMatMulColBody) <|
  .op (.bin .add 6 6 10)

private def naiveMatMulSetup : Code .standard 16 :=
  .seq (.op (.const 10 1)) <|
  .seq (.op (.const 11 0)) <|
  .seq (.op (.load 5 11)) <|
  .seq (.op (.bin .add 5 5 10)) <|
  .seq (.op (.const 11 1)) <|
  .seq (.op (.load 0 11)) <|
  .seq (.op (.const 11 2)) <|
  .seq (.op (.load 1 11)) <|
  .seq (.op (.const 11 3)) <|
  .seq (.op (.load 2 11)) <|
  .seq (.op (.const 3 4)) <|
  .seq (.op (.bin .mul 11 0 1)) <|
  .seq (.op (.bin .add 4 3 11)) <|
  .seq (.op (.bin .mul 11 0 2)) <|
  .seq (.op (.const 12 2)) <|
  .seq (.op (.bin .add 11 11 12)) <|
  .seq (.op (.store 5 11)) <|
  .seq (.op (.bin .add 14 5 10)) <|
  .seq (.op (.store 14 0)) <|
  .seq (.op (.bin .add 14 14 10)) <|
  .seq (.op (.store 14 2)) <|
  .seq (.op (.bin .add 14 14 10)) <|
  .op (.const 6 0)

/-- Complete naive cubic matrix multiplication structured program on 16 registers, leaving the
output list header address in register `5`. -/
def naiveMatMulCode : Code .standard 16 :=
  .seq naiveMatMulSetup (.loop (.lt 6 0) naiveMatMulRowBody)

private lemma partial_dot_le (M : RectMatMulInstance) (i : Fin M.p) (j : Fin M.r) (k : ℕ)
    (hk : k ≤ M.q) :
    (∑ l ∈ (Finset.range k).attach,
      M.matA i ⟨l.1, lt_of_lt_of_le (Finset.mem_range.mp l.2) hk⟩ *
        M.matB ⟨l.1, lt_of_lt_of_le (Finset.mem_range.mp l.2) hk⟩ j) ≤ k := by
  calc _ ≤ ∑ _l ∈ (Finset.range k).attach, 1 := Finset.sum_le_sum fun l _ ↦ by
        have h1 := M.matA_le_one i ⟨l.1, lt_of_lt_of_le (Finset.mem_range.mp l.2) hk⟩
        have h2 := M.matB_le_one ⟨l.1, lt_of_lt_of_le (Finset.mem_range.mp l.2) hk⟩ j
        nlinarith
    _ = k := by simp

private lemma exec_naiveMatMulInnerLoop {w : ℕ} (M : RectMatMulInstance) (i : Fin M.p)
    (j : Fin M.r) (x : Data 16)
    (hfit : Fits w (M.scale ^ 3))
    (hr : x.regs 0 = M.p ∧ x.regs 1 = M.q ∧ x.regs 2 = M.r ∧ x.regs 3 = 4 ∧
      x.regs 4 = 4 + M.p * M.q ∧ x.regs 6 = i.val ∧ x.regs 7 = j.val ∧ x.regs 8 = 0 ∧
      x.regs 9 = 0 ∧ x.regs 10 = 1)
    (hmemA : ∀ (i' : Fin M.p) (l' : Fin M.q), x.mem (4 + i'.val * M.q + l'.val) = M.matA i' l')
    (hmemB : ∀ (l' : Fin M.q) (j' : Fin M.r),
      x.mem (4 + M.p * M.q + l'.val * M.r + j'.val) = M.matB l' j') :
    ∃ y : Data 16, ExecWithin w (.loop (.lt 8 1) naiveMatMulInnerBody) x y (13 * M.q + 2) ∧
      y.mem = x.mem ∧
      y.regs 9 = ∑ l : Fin M.q, M.matA i l * M.matB l j ∧
      (∀ idx : Fin 16, idx ≠ 8 → idx ≠ 9 → idx ≠ 11 → idx ≠ 12 → idx ≠ 13 →
        y.regs idx = x.regs idx) := by
  let P (k : ℕ) (y : Data 16) : Prop :=
    ∃ hk : k ≤ M.q,
      y.mem = x.mem ∧
      y.regs 9 = ∑ l ∈ (Finset.range k).attach,
        M.matA i ⟨l.1, lt_of_lt_of_le (Finset.mem_range.mp l.2) hk⟩ *
          M.matB ⟨l.1, lt_of_lt_of_le (Finset.mem_range.mp l.2) hk⟩ j ∧
      ∀ idx : Fin 16, idx ≠ 8 → idx ≠ 9 → idx ≠ 11 → idx ≠ 12 → idx ≠ 13 →
        y.regs idx = x.regs idx
  have hInv : ∀ y : Data 16, y.regs 8 ≤ M.q ∧ P (y.regs 8) y →
      Cond.Holds (.lt 8 1) y →
      ∃ z : Data 16, ExecWithin w naiveMatMulInnerBody y z 11 ∧
        (z.regs 8 ≤ M.q ∧ P (z.regs 8) z) ∧ M.q - z.regs 8 < M.q - y.regs 8 := by
    rintro y ⟨_, ⟨hk_le, hymem, hy9, hyf⟩⟩ hlt_cond
    have hy1 : y.regs 1 = M.q := (hyf 1 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hr.2.1
    have hlt : y.regs 8 < M.q := by simpa [Cond.holds_lt, hy1] using hlt_cond
    set l : Fin M.q := ⟨y.regs 8, hlt⟩
    have hy2 := (hyf 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr.2.2.1
    have hy3 := (hyf 3 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hr.2.2.2.1
    have hy4 := (hyf 4 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hr.2.2.2.2.1
    have hy6 := (hyf 6 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hr.2.2.2.2.2.1
    have hy7 := (hyf 7 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hr.2.2.2.2.2.2.1
    have hy10 := (hyf 10 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hr.2.2.2.2.2.2.2.2.2
    have hbd : ∀ v : ℕ, v ≤ M.scale ^ 3 → Fits w v := fun _ hv ↦ hfit.of_le hv
    have hsc3 := (le_scale_cubed M).1
    have hi_lt := i.isLt; have hj_lt := j.isLt; have hl_lt := l.isLt
    have hiq_lt : i.val * M.q + l.val < M.p * M.q := by
      calc i.val * M.q + l.val < i.val * M.q + M.q := Nat.add_lt_add_left hl_lt _
        _ = (i.val + 1) * M.q := by ring
        _ ≤ M.p * M.q := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hi_lt)
    have hlr_lt : l.val * M.r + j.val < M.q * M.r := by
      calc l.val * M.r + j.val < l.val * M.r + M.r := Nat.add_lt_add_left hj_lt _
        _ = (l.val + 1) * M.r := by ring
        _ ≤ M.q * M.r := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hl_lt)
    have hfA1 : Fits w (i.val * M.q) := hbd _ (by omega)
    have hfA2 : Fits w (i.val * M.q + l.val) := hbd _ (by omega)
    have hfA3 : Fits w (4 + (i.val * M.q + l.val)) := hbd _ (by omega)
    have hfB1 : Fits w (l.val * M.r) := hbd _ (by omega)
    have hfB2 : Fits w (l.val * M.r + j.val) := hbd _ (by omega)
    have hfB3 : Fits w ((4 + M.p * M.q) + (l.val * M.r + j.val)) := hbd _ (by omega)
    have hAB_le : M.matA i l * M.matB l j ≤ 1 := by
      have := M.matA_le_one i l; have := M.matB_le_one l j; nlinarith
    have hfMul : Fits w (M.matA i l * M.matB l j) := hbd _ (by omega)
    have hpart_le := partial_dot_le M i j (y.regs 8) hk_le
    have hfAcc : Fits w (y.regs 9 + M.matA i l * M.matB l j) :=
      hbd _ (by rw [hy9]; omega)
    have hfInc : Fits w (l.val + 1) := hbd _ (by omega)
    let y1 := y.set 11 (i.val * M.q)
    let y2 := y1.set 11 (i.val * M.q + l.val)
    let y3 := y2.set 11 (4 + (i.val * M.q + l.val))
    let y4 := y3.set 12 (y3.mem (y3.regs 11))
    let y5 := y4.set 11 (l.val * M.r)
    let y6 := y5.set 11 (l.val * M.r + j.val)
    let y7 := y6.set 11 ((4 + M.p * M.q) + (l.val * M.r + j.val))
    let y8 := y7.set 13 (y7.mem (y7.regs 11))
    let y9 := y8.set 12 (y8.regs 12 * y8.regs 13)
    let y10 := y9.set 9 (y9.regs 9 + y9.regs 12)
    let z := y10.set 8 (l.val + 1)
    have hy4_12 : y4.regs 12 = M.matA i l := by
      simp only [y4, y3, y2, y1, Data.set_regs, Data.set_mem, Function.update_self, hymem]
      rw [show 4 + (i.val * M.q + l.val) = 4 + i.val * M.q + l.val from by omega]
      exact hmemA i l
    have hy8_13 : y8.regs 13 = M.matB l j := by
      simp only [y8, y7, y6, y5, y4, y3, y2, y1, Data.set_regs, Data.set_mem, Function.update_self,
        hymem]
      rw [show 4 + M.p * M.q + (l.val * M.r + j.val) =
          4 + M.p * M.q + l.val * M.r + j.val from by omega]
      exact hmemB l j
    have hy8_12 : y8.regs 12 = M.matA i l := by
      simpa [y8, y7, y6, y5] using hy4_12
    have e1 : ExecWithin w (.op (.bin .mul 11 6 1)) y y1 1 := by
      simpa [y1, BinOp.eval, hy6, hy1] using ExecWithin.bin (f := .mul) (d := 11) (i := 6) (j := 1)
        (x := y) (by simpa [BinOp.eval, hy6, hy1] using hfA1)
    have e2 : ExecWithin w (.op (.bin .add 11 11 8)) y1 y2 1 := by
      simpa [y2, y1, Data.set_set, BinOp.eval] using
        ExecWithin.bin (f := .add) (d := 11) (i := 11) (j := 8) (x := y1)
          (by simpa [y1, BinOp.eval] using hfA2)
    have e3 : ExecWithin w (.op (.bin .add 11 3 11)) y2 y3 1 := by
      simpa [y3, y2, y1, Data.set_set, BinOp.eval, hy3] using
        ExecWithin.bin (f := .add) (d := 11) (i := 3) (j := 11) (x := y2)
          (by simpa [y2, y1, BinOp.eval, hy3] using hfA3)
    have e4 : ExecWithin (B := .standard) w (.op (.load 12 11)) y3 y4 1 := ExecWithin.load
    have e5 : ExecWithin w (.op (.bin .mul 11 8 2)) y4 y5 1 := by
      simpa [y5, y4, y3, y2, y1, BinOp.eval, hy2] using
        ExecWithin.bin (f := .mul) (d := 11) (i := 8) (j := 2) (x := y4)
          (by simpa [y4, y3, y2, y1, BinOp.eval, hy2] using hfB1)
    have e6 : ExecWithin w (.op (.bin .add 11 11 7)) y5 y6 1 := by
      simpa [y6, y5, Data.set_set, BinOp.eval, y4, y3, y2, y1, hy7] using
        ExecWithin.bin (f := .add) (d := 11) (i := 11) (j := 7) (x := y5)
          (by simpa [y5, y4, y3, y2, y1, BinOp.eval, hy7] using hfB2)
    have e7 : ExecWithin w (.op (.bin .add 11 4 11)) y6 y7 1 := by
      simpa [y7, y6, Data.set_set, BinOp.eval, y5, y4, y3, y2, y1, hy4] using
        ExecWithin.bin (f := .add) (d := 11) (i := 4) (j := 11) (x := y6)
          (by simpa [y6, y5, y4, y3, y2, y1, BinOp.eval, hy4] using hfB3)
    have e8 : ExecWithin (B := .standard) w (.op (.load 13 11)) y7 y8 1 := ExecWithin.load
    have e9 : ExecWithin w (.op (.bin .mul 12 12 13)) y8 y9 1 :=
      ExecWithin.bin (f := .mul) (d := 12) (i := 12) (j := 13) (x := y8)
        (by simpa [BinOp.eval, hy8_12, hy8_13] using hfMul)
    have hy9_9 : y9.regs 9 = y.regs 9 := by simp [y9, y8, y7, y6, y5, y4, y3, y2, y1]
    have hy9_12 : y9.regs 12 = M.matA i l * M.matB l j := by
      simp [y9, hy8_12, hy8_13]
    have e10 : ExecWithin w (.op (.bin .add 9 9 12)) y9 y10 1 :=
      ExecWithin.bin (f := .add) (d := 9) (i := 9) (j := 12) (x := y9)
        (by simpa [BinOp.eval, hy9_9, hy9_12] using hfAcc)
    have hy10_8 : y10.regs 8 = l.val := by simp [y10, y9, y8, y7, y6, y5, y4, y3, y2, y1, l]
    have hy10_10 : y10.regs 10 = 1 := by simp [y10, y9, y8, y7, y6, y5, y4, y3, y2, y1, hy10]
    have e11 : ExecWithin w (.op (.bin .add 8 8 10)) y10 z 1 := by
      simpa [z, BinOp.eval, hy10_8, hy10_10] using
        ExecWithin.bin (f := .add) (d := 8) (i := 8) (j := 10) (x := y10)
          (by simpa [BinOp.eval, hy10_8, hy10_10] using hfInc)
    have eBody : ExecWithin w naiveMatMulInnerBody y z 11 := by
      unfold naiveMatMulInnerBody
      exact (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq
        (e9.seq (e10.seq e11)))))))))).mono (by omega)
    have hz_8 : z.regs 8 = l.val + 1 := by simp [z]
    refine ⟨z, eBody, ⟨by rw [hz_8]; omega, ⟨by rw [hz_8]; omega, ?_, ?_, ?_⟩⟩,
      by rw [hz_8]; dsimp only [l]; omega⟩
    · simp [z, y10, y9, y8, y7, y6, y5, y4, y3, y2, y1, hymem]
    · simp only [z, y10, Data.set_regs, Function.update_of_ne (by decide : (9 : Fin 16) ≠ 8),
        Function.update_self, hy9_9, hy9_12, hy9]
      have hsum_succ :
          ∑ x' ∈ (Finset.range (l.val + 1)).attach,
              M.matA i ⟨x'.1, lt_of_lt_of_le (Finset.mem_range.mp x'.2) (by omega)⟩ *
                M.matB ⟨x'.1, lt_of_lt_of_le (Finset.mem_range.mp x'.2) (by omega)⟩ j =
            (∑ x' ∈ (Finset.range l.val).attach,
              M.matA i ⟨x'.1, lt_of_lt_of_le (Finset.mem_range.mp x'.2) hk_le⟩ *
                M.matB ⟨x'.1, lt_of_lt_of_le (Finset.mem_range.mp x'.2) hk_le⟩ j) +
              M.matA i l * M.matB l j := by
        let g : ℕ → ℕ := fun u ↦
          if hu : u < M.q then M.matA i ⟨u, hu⟩ * M.matB ⟨u, hu⟩ j else 0
        have h1 : ∀ (k' : ℕ) (hk' : k' ≤ M.q),
            (∑ x' ∈ (Finset.range k').attach,
              M.matA i ⟨x'.1, lt_of_lt_of_le (Finset.mem_range.mp x'.2) hk'⟩ *
                M.matB ⟨x'.1, lt_of_lt_of_le (Finset.mem_range.mp x'.2) hk'⟩ j) =
              ∑ u ∈ Finset.range k', g u := fun k' hk' ↦ by
          rw [← Finset.sum_attach (Finset.range k') g]
          refine Finset.sum_congr rfl fun x' _ ↦ ?_
          have hlt' : x'.1 < M.q := lt_of_lt_of_le (Finset.mem_range.mp x'.2) hk'
          dsimp only [g]
          rw [dite_eq_left hlt']
        rw [h1 (l.val + 1) (by omega), h1 l.val hk_le, Finset.sum_range_succ]
        dsimp only [g]
        rw [dite_eq_left l.isLt]
      exact hsum_succ.symm
    · intro idx h8 h9 h11 h12 h13
      simp only [z, y10, y9, y8, y7, y6, y5, y4, y3, y2, y1, Data.set_regs,
        Function.update_of_ne h8, Function.update_of_ne h9, Function.update_of_ne h11,
        Function.update_of_ne h12, Function.update_of_ne h13]
      exact hyf idx h8 h9 h11 h12 h13
  have hr8 : x.regs 8 = 0 := hr.2.2.2.2.2.2.2.1
  have hr9 : x.regs 9 = 0 := hr.2.2.2.2.2.2.2.2.1
  obtain ⟨y, hy_exec, ⟨_, ⟨hk_end, hymem, hy9, hyf⟩⟩, hy_stop⟩ :=
    ExecWithin.loop_invariant (cond := .lt 8 1) (body := naiveMatMulInnerBody)
      (fun y ↦ y.regs 8 ≤ M.q ∧ P (y.regs 8) y) (fun y ↦ M.q - y.regs 8) hInv
      ⟨by rw [hr8]; exact Nat.zero_le _,
        ⟨by rw [hr8]; exact Nat.zero_le _, rfl,
          by
            rw [hr9]
            symm
            exact Finset.sum_eq_zero fun x' _ ↦
              absurd (Finset.mem_range.mp x'.2) (by omega),
          fun _ _ _ _ _ _ ↦ rfl⟩⟩
  have hy1 : y.regs 1 = M.q := (hyf 1 (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans hr.2.1
  have hy8_eq : y.regs 8 = M.q := by
    have := hy_stop
    simp only [Cond.holds_lt, hy1] at this
    omega
  refine ⟨y, hy_exec.mono (by rw [hr8]; omega), hymem, ?_, hyf⟩
  revert hk_end hy9
  rw [hy8_eq]
  intro _ hy9
  rw [hy9]
  refine Finset.sum_bij (fun x' _ ↦ (⟨x'.1, Finset.mem_range.mp x'.2⟩ : Fin M.q))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg Fin.val h))
    (fun l' _ ↦ ⟨⟨l'.val, Finset.mem_range.mpr l'.isLt⟩, Finset.mem_attach _ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- Naive triple-loop matrix multiplication proves `RectMatMulAtRate a b c (a + b + c)` for all
`a, b, c : ℕ`. -/
theorem rectMatMulAtRate_sum (a b c : ℕ) :
    RectMatMulAtRate a b c (a + b + c : ℝ) := by
  refine ⟨3, 16, naiveMatMulCode.program 5,
    fun M _ ↦ 13 * M.p * M.q * M.r + 10 * M.p * M.r + 6 * M.p + 25 + 1,
    by decide, ?_, ?_⟩
  · refine Code.computesListInTime_program naiveMatMulCode 5 fun M w hw _ ↦ ?_
    obtain ⟨hsc3, hsc_lt⟩ := le_scale_cubed M
    have hfit3 : Fits w (M.scale ^ 3) :=
      ((fits_of_lt_pow (k := 3) (n := M.scale) hsc_lt).of_le le_rfl).mono hw
    have hbd : ∀ v : ℕ, v ≤ M.scale ^ 3 → Fits w v := fun _ hv ↦ hfit3.of_le hv
    let outBase := 4 + M.p * M.q + M.q * M.r
    obtain ⟨x0, hx0_eq, hlen, hm1, hm2, hm3, hmemA, hmemB⟩ :
        ∃ x0 : Data 16, x0 = .init (encodeRectMatMul M) ∧
          x0.mem 0 = 3 + M.p * M.q + M.q * M.r ∧
          x0.mem 1 = M.p ∧ x0.mem 2 = M.q ∧ x0.mem 3 = M.r ∧
          (∀ (i : Fin M.p) (l : Fin M.q), x0.mem (4 + i.val * M.q + l.val) = M.matA i l) ∧
          (∀ (l : Fin M.q) (j : Fin M.r),
            x0.mem (4 + M.p * M.q + l.val * M.r + j.val) = M.matB l j) := by
      refine ⟨.init (encodeRectMatMul M), rfl, by simp [length_encodeRectMatMul],
        by simp [encodeRectMatMul], by simp [encodeRectMatMul], by simp [encodeRectMatMul],
        fun i l ↦ ?_, fun l j ↦ ?_⟩
      · rw [show 4 + i.val * M.q + l.val = (3 + i.val * M.q + l.val) + 1 from by omega]
        simp [List.getD_eq_getElem?_getD, getElem?_encodeRectMatMul_A]
      · rw [show 4 + M.p * M.q + l.val * M.r + j.val =
            (3 + M.p * M.q + l.val * M.r + j.val) + 1 from by omega]
        simp [List.getD_eq_getElem?_getD, getElem?_encodeRectMatMul_B]
    rw [← hx0_eq]
    obtain ⟨s23, heSetup, hs23_0, hs23_1, hs23_2, hs23_3, hs23_4, hs23_5, hs23_6, hs23_10,
      hs23_14, hs23_mem⟩ :
        ∃ s23 : Data 16,
          ExecWithin w naiveMatMulSetup x0 s23 23 ∧
          s23.regs 0 = M.p ∧ s23.regs 1 = M.q ∧ s23.regs 2 = M.r ∧ s23.regs 3 = 4 ∧
          s23.regs 4 = 4 + M.p * M.q ∧ s23.regs 5 = outBase ∧ s23.regs 6 = 0 ∧
          s23.regs 10 = 1 ∧ s23.regs 14 = outBase + 3 ∧
          s23.mem = Function.update (Function.update
            (Function.update x0.mem outBase (M.p * M.r + 2)) (outBase + 1) M.p)
            (outBase + 2) M.r := by
      let s1 := x0.set 10 1
      let s2 := s1.set 11 0
      let s3 := s2.set 5 (s2.mem (s2.regs 11))
      let s4 := s3.set 5 (s3.regs 5 + s3.regs 10)
      have hs3_5 : s3.regs 5 = 3 + M.p * M.q + M.q * M.r := by simp [s3, s2, s1, hlen]
      have hs3_10 : s3.regs 10 = 1 := by simp [s3, s2, s1]
      have hs4_5 : s4.regs 5 = outBase := by
        change s3.regs 5 + s3.regs 10 = outBase; rw [hs3_5, hs3_10]; dsimp only [outBase]; omega
      have hs4_10 : s4.regs 10 = 1 := by simp [s4, hs3_10]
      have hs4_mem : s4.mem = x0.mem := rfl
      let s5 := s4.set 11 1
      let s6 := s5.set 0 (s5.mem (s5.regs 11))
      let s7 := s6.set 11 2
      let s8 := s7.set 1 (s7.mem (s7.regs 11))
      let s9 := s8.set 11 3
      let s10 := s9.set 2 (s9.mem (s9.regs 11))
      have hs10_0 : s10.regs 0 = M.p := by simp [s10, s9, s8, s7, s6, s5, hs4_mem, hm1]
      have hs10_1 : s10.regs 1 = M.q := by simp [s10, s9, s8, s7, s6, s5, hs4_mem, hm2]
      have hs10_2 : s10.regs 2 = M.r := by simp [s10, s9, s8, s7, s6, s5, hs4_mem, hm3]
      have hs10_5 : s10.regs 5 = outBase := by simp [s10, s9, s8, s7, s6, s5, hs4_5]
      have hs10_10 : s10.regs 10 = 1 := by simp [s10, s9, s8, s7, s6, s5, hs4_10]
      let s11 := s10.set 3 4
      let s12 := s11.set 11 (s11.regs 0 * s11.regs 1)
      let s13 := s12.set 4 (s12.regs 3 + s12.regs 11)
      let s14 := s13.set 11 (s13.regs 0 * s13.regs 2)
      let s15 := s14.set 12 2
      let s16 := s15.set 11 (s15.regs 11 + s15.regs 12)
      have hs16_0 : s16.regs 0 = M.p := by simp [s16, s15, s14, s13, s12, s11, hs10_0]
      have hs16_1 : s16.regs 1 = M.q := by simp [s16, s15, s14, s13, s12, s11, hs10_1]
      have hs16_2 : s16.regs 2 = M.r := by simp [s16, s15, s14, s13, s12, s11, hs10_2]
      have hs16_3 : s16.regs 3 = 4 := by simp [s16, s15, s14, s13, s12, s11]
      have hs16_4 : s16.regs 4 = 4 + M.p * M.q := by
        simp [s16, s15, s14, s13, s12, s11, hs10_0, hs10_1]
      have hs16_5 : s16.regs 5 = outBase := by simp [s16, s15, s14, s13, s12, s11, hs10_5]
      have hs16_10 : s16.regs 10 = 1 := by simp [s16, s15, s14, s13, s12, s11, hs10_10]
      have hs16_11 : s16.regs 11 = M.p * M.r + 2 := by
        simp [s16, s15, s14, s13, s12, s11, hs10_0, hs10_2]
      let s17 := s16.write (s16.regs 5) (s16.regs 11)
      let s18 := s17.set 14 (s17.regs 5 + s17.regs 10)
      let s19 := s18.write (s18.regs 14) (s18.regs 0)
      let s20 := s19.set 14 (s19.regs 14 + s19.regs 10)
      let s21 := s20.write (s20.regs 14) (s20.regs 2)
      let s22 := s21.set 14 (s21.regs 14 + s21.regs 10)
      let s23 := s22.set 6 0
      have es1 : ExecWithin (B := .standard) w (.op (.const 10 1)) x0 s1 1 :=
        ExecWithin.const (hbd 1 (by omega))
      have es2 : ExecWithin (B := .standard) w (.op (.const 11 0)) s1 s2 1 :=
        ExecWithin.const (fits_zero w)
      have es3 : ExecWithin (B := .standard) w (.op (.load 5 11)) s2 s3 1 := ExecWithin.load
      have es4 : ExecWithin w (.op (.bin .add 5 5 10)) s3 s4 1 :=
        ExecWithin.bin (f := .add)
          (by simpa [BinOp.eval, hs3_5, hs3_10] using (hbd (3 + M.p * M.q + M.q * M.r +
            1) (by omega)))
      have es5 : ExecWithin (B := .standard) w (.op (.const 11 1)) s4 s5 1 :=
        ExecWithin.const (hbd 1 (by omega))
      have es6 : ExecWithin (B := .standard) w (.op (.load 0 11)) s5 s6 1 := ExecWithin.load
      have es7 : ExecWithin (B := .standard) w (.op (.const 11 2)) s6 s7 1 :=
        ExecWithin.const (hbd 2 (by omega))
      have es8 : ExecWithin (B := .standard) w (.op (.load 1 11)) s7 s8 1 := ExecWithin.load
      have es9 : ExecWithin (B := .standard) w (.op (.const 11 3)) s8 s9 1 :=
        ExecWithin.const (hbd 3 (by omega))
      have es10 : ExecWithin (B := .standard) w (.op (.load 2 11)) s9 s10 1 := ExecWithin.load
      have es11 : ExecWithin (B := .standard) w (.op (.const 3 4)) s10 s11 1 :=
        ExecWithin.const (hbd 4 (by omega))
      have es12 : ExecWithin w (.op (.bin .mul 11 0 1)) s11 s12 1 :=
        ExecWithin.bin (f := .mul)
          (by simpa [s11, BinOp.eval, hs10_0, hs10_1] using (hbd (M.p * M.q) (by omega)))
      have es13 : ExecWithin w (.op (.bin .add 4 3 11)) s12 s13 1 :=
        ExecWithin.bin (f := .add)
          (by simpa [s12, s11, BinOp.eval, hs10_0, hs10_1] using (hbd (4 + M.p * M.q) (by omega)))
      have es14 : ExecWithin w (.op (.bin .mul 11 0 2)) s13 s14 1 :=
        ExecWithin.bin (f := .mul)
          (by simpa [s13, s12, s11, BinOp.eval, hs10_0, hs10_2] using (hbd (M.p * M.r) (by omega)))
      have es15 : ExecWithin (B := .standard) w (.op (.const 12 2)) s14 s15 1 :=
        ExecWithin.const (hbd 2 (by omega))
      have es16 : ExecWithin w (.op (.bin .add 11 11 12)) s15 s16 1 :=
        ExecWithin.bin (f := .add)
          (by simpa [s15, s14, s13, s12, s11, BinOp.eval, hs10_0, hs10_2] using
            (hbd (M.p * M.r + 2) (by omega)))
      have es17 : ExecWithin (B := .standard) w (.op (.store 5 11)) s16 s17 1 := ExecWithin.store
      have es18 : ExecWithin w (.op (.bin .add 14 5 10)) s17 s18 1 :=
        ExecWithin.bin (f := .add)
          (by simpa [s17, BinOp.eval, hs16_5, hs16_10] using
            (hbd (outBase + 1) (by dsimp only [outBase]; omega)))
      have es19 : ExecWithin (B := .standard) w (.op (.store 14 0)) s18 s19 1 := ExecWithin.store
      have es20 : ExecWithin w (.op (.bin .add 14 14 10)) s19 s20 1 :=
        ExecWithin.bin (f := .add)
          (by simpa [s19, s18, s17, BinOp.eval, hs16_5, hs16_10] using
            (hbd (outBase + 1 + 1) (by dsimp only [outBase]; omega)))
      have es21 : ExecWithin (B := .standard) w (.op (.store 14 2)) s20 s21 1 := ExecWithin.store
      have es22 : ExecWithin w (.op (.bin .add 14 14 10)) s21 s22 1 :=
        ExecWithin.bin (f := .add)
          (by simpa [s21, s20, s19, s18, s17, BinOp.eval, hs16_5, hs16_10] using
            (hbd (outBase + 1 + 1 + 1) (by dsimp only [outBase]; omega)))
      have es23 : ExecWithin (B := .standard) w (.op (.const 6 0)) s22 s23 1 :=
        ExecWithin.const (fits_zero w)
      have heChain := es1.seq (es2.seq (es3.seq (es4.seq (es5.seq (es6.seq (es7.seq (es8.seq
        (es9.seq (es10.seq (es11.seq (es12.seq (es13.seq (es14.seq (es15.seq (es16.seq
          (es17.seq (es18.seq (es19.seq (es20.seq (es21.seq (es22.seq es23)))))))))))))))))))))
      have hm17 : s17.mem = Function.update x0.mem outBase (M.p * M.r + 2) := by
        simp only [s17, Data.write_mem, hs16_5, hs16_11]; rfl
      have hr18 : s18.regs 14 = outBase + 1 ∧ s18.regs 0 = M.p ∧ s18.regs 10 = 1 ∧
          s18.regs 2 = M.r := by
        simp [s18, s17, hs16_5, hs16_10, hs16_0, hs16_2]
      have hm19 : s19.mem = Function.update s17.mem (outBase + 1) M.p := by
        simp only [s19, Data.write_mem, hr18.1, hr18.2.1]; rfl
      have hr20 : s20.regs 14 = outBase + 2 ∧ s20.regs 2 = M.r := by
        simp [s20, s19, hr18.1, hr18.2.2.1, hr18.2.2.2]
      have hs23_m : s23.mem = Function.update (Function.update
          (Function.update x0.mem outBase (M.p * M.r + 2)) (outBase + 1) M.p)
          (outBase + 2) M.r := by
        change Function.update s19.mem (s20.regs 14) (s20.regs 2) = _
        rw [hr20.1, hr20.2, hm19, hm17]
      exact ⟨s23, heChain.mono (by omega),
        by simp [s23, s22, s21, s20, s19, s18, s17, hs16_0],
        by simp [s23, s22, s21, s20, s19, s18, s17, hs16_1],
        by simp [s23, s22, s21, s20, s19, s18, s17, hs16_2],
        by simp [s23, s22, s21, s20, s19, s18, s17, hs16_3],
        by simp [s23, s22, s21, s20, s19, s18, s17, hs16_4],
        by simp [s23, s22, s21, s20, s19, s18, s17, hs16_5],
        rfl,
        by simp [s23, s22, s21, s20, s19, s18, s17, hs16_10],
        by simp [s23, s22, s21, s20, s19, s18, s17, hs16_5, hs16_10],
        hs23_m⟩
    let RowInv (iRow : ℕ) (y : Data 16) : Prop :=
      iRow ≤ M.p ∧
      y.regs 0 = M.p ∧ y.regs 1 = M.q ∧ y.regs 2 = M.r ∧ y.regs 3 = 4 ∧
      y.regs 4 = 4 + M.p * M.q ∧ y.regs 5 = outBase ∧ y.regs 6 = iRow ∧ y.regs 10 = 1 ∧
      y.regs 14 = outBase + 3 + iRow * M.r ∧
      (∀ a < outBase, y.mem a = x0.mem a) ∧
      y.mem outBase = 2 + M.p * M.r ∧
      y.mem (outBase + 1) = M.p ∧
      y.mem (outBase + 2) = M.r ∧
      ∀ (i' : Fin M.p) (j' : Fin M.r), i'.val < iRow →
        y.mem (outBase + 3 + i'.val * M.r + j'.val) = ∑ l : Fin M.q, M.matA i' l * M.matB l j'
    have hRowStep : ∀ y : Data 16, RowInv (y.regs 6) y → Cond.Holds (.lt 6 0) y →
        ∃ z : Data 16, ExecWithin w naiveMatMulRowBody y z (M.r * (13 * M.q + 10) + 4) ∧
          RowInv (z.regs 6) z ∧ M.p - z.regs 6 < M.p - y.regs 6 := by
      intro y hy hlt_cond_p
      obtain ⟨_, hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy10, hy14, hy_pre, hy_h0, hy_h1, hy_h2,
        hy_prev⟩ := hy
      have hlt_p : y.regs 6 < M.p := by simpa [Cond.holds_lt, hy0] using hlt_cond_p
      let i : Fin M.p := ⟨y.regs 6, hlt_p⟩
      let yCol0 := y.set 7 0
      let ColInv (jCol : ℕ) (u : Data 16) : Prop :=
        jCol ≤ M.r ∧
        u.regs 0 = M.p ∧ u.regs 1 = M.q ∧ u.regs 2 = M.r ∧ u.regs 3 = 4 ∧
        u.regs 4 = 4 + M.p * M.q ∧ u.regs 5 = outBase ∧ u.regs 6 = i.val ∧ u.regs 7 = jCol ∧
        u.regs 10 = 1 ∧ u.regs 14 = outBase + 3 + i.val * M.r + jCol ∧
        (∀ a < outBase, u.mem a = x0.mem a) ∧
        u.mem outBase = 2 + M.p * M.r ∧
        u.mem (outBase + 1) = M.p ∧
        u.mem (outBase + 2) = M.r ∧
        (∀ (i' : Fin M.p) (j' : Fin M.r), i'.val < i.val →
          u.mem (outBase + 3 + i'.val * M.r + j'.val) = ∑ l : Fin M.q, M.matA i' l * M.matB l j') ∧
        ∀ (j' : Fin M.r), j'.val < jCol →
          u.mem (outBase + 3 + i.val * M.r + j'.val) = ∑ l : Fin M.q, M.matA i l * M.matB l j'
      have hColStep : ∀ u : Data 16, ColInv (u.regs 7) u → Cond.Holds (.lt 7 2) u →
          ∃ v : Data 16, ExecWithin w naiveMatMulColBody u v (13 * M.q + 8) ∧
            ColInv (v.regs 7) v ∧ M.r - v.regs 7 < M.r - u.regs 7 := by
        intro u hu hlt_cond_r
        obtain ⟨_, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu10, hu14, hu_pre, hu_h0, hu_h1,
          hu_h2, hu_prev, hu_cur⟩ := hu
        have hlt_r : u.regs 7 < M.r := by simpa [Cond.holds_lt, hu2] using hlt_cond_r
        let j : Fin M.r := ⟨u.regs 7, hlt_r⟩
        let u1 := u.set 8 0
        let u2 := u1.set 9 0
        have hu2_A : ∀ (i' : Fin M.p) (l' : Fin M.q),
            u2.mem (4 + i'.val * M.q + l'.val) = M.matA i' l' := fun i' l' ↦ by
          have hlt_a : 4 + i'.val * M.q + l'.val < outBase := by
            have : i'.val * M.q + l'.val < M.p * M.q := by
              calc i'.val * M.q + l'.val < i'.val * M.q + M.q := Nat.add_lt_add_left l'.isLt _
                _ = (i'.val + 1) * M.q := by ring
                _ ≤ M.p * M.q := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i'.isLt)
            dsimp only [outBase]; omega
          exact (hu_pre _ hlt_a).trans (hmemA i' l')
        have hu2_B : ∀ (l' : Fin M.q) (j' : Fin M.r),
            u2.mem (4 + M.p * M.q + l'.val * M.r + j'.val) = M.matB l' j' := fun l' j' ↦ by
          have hlt_b : 4 + M.p * M.q + l'.val * M.r + j'.val < outBase := by
            have : l'.val * M.r + j'.val < M.q * M.r := by
              calc l'.val * M.r + j'.val < l'.val * M.r + M.r := Nat.add_lt_add_left j'.isLt _
                _ = (l'.val + 1) * M.r := by ring
                _ ≤ M.q * M.r := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt l'.isLt)
            dsimp only [outBase]; omega
          exact (hu_pre _ hlt_b).trans (hmemB l' j')
        obtain ⟨u3, heInner, hu3_mem, hu3_9, hu3_f⟩ := exec_naiveMatMulInnerLoop M i j u2 hfit3
          ⟨by simp [u2, u1, hu0], by simp [u2, u1, hu1], by simp [u2, u1, hu2],
            by simp [u2, u1, hu3], by simp [u2, u1, hu4], by simp [u2, u1, hu6],
            by simp [u2, u1, j], by simp [u2, u1], by simp [u2, u1],
            by simp [u2, u1, hu10]⟩
          hu2_A hu2_B
        have hu3_14 : u3.regs 14 = outBase + 3 + i.val * M.r + j.val :=
          (hu3_f 14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            (by simp [u2, u1, hu14, j])
        have hu3_10 : u3.regs 10 = 1 :=
          (hu3_f 10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            (by simp [u2, u1, hu10])
        have hu3_7 : u3.regs 7 = j.val :=
          (hu3_f 7 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            (by simp [u2, u1, j])
        let u4 := u3.write (u3.regs 14) (u3.regs 9)
        let u5 := u4.set 14 (u4.regs 14 + u4.regs 10)
        let v := u5.set 7 (u5.regs 7 + u5.regs 10)
        have hpr_lt : i.val * M.r + j.val < M.p * M.r := by
          calc i.val * M.r + j.val < i.val * M.r + M.r := Nat.add_lt_add_left j.isLt _
            _ = (i.val + 1) * M.r := by ring
            _ ≤ M.p * M.r := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
        have hf14 : Fits w (BinOp.add.eval (u4.regs 14) (u4.regs 10)) := by
          simp only [BinOp.eval, u4, Data.write_regs, hu3_14, hu3_10]
          exact hbd _ (by dsimp only [outBase]; omega)
        have hf7 : Fits w (BinOp.add.eval (u5.regs 7) (u5.regs 10)) := by
          simp only [BinOp.eval, u5, u4, Data.set_regs, Data.write_regs,
            Function.update_of_ne (by decide : (7 : Fin 16) ≠ 14),
            Function.update_of_ne (by decide : (10 : Fin 16) ≠ 14), hu3_7, hu3_10]
          have := j.isLt
          exact hbd _ (by omega)
        have eCol : ExecWithin w naiveMatMulColBody u v (13 * M.q + 8) := by
          unfold naiveMatMulColBody
          exact ((ExecWithin.const (fits_zero w)).seq <|
            (ExecWithin.const (fits_zero w)).seq <|
            heInner.seq <| ExecWithin.store.seq <|
            (ExecWithin.bin (f := .add) hf14).seq
            (ExecWithin.bin (f := .add) hf7)).mono (by omega)
        have hv_f : ∀ idx : Fin 16, idx ≠ 7 → idx ≠ 8 → idx ≠ 9 → idx ≠ 11 → idx ≠ 12 →
            idx ≠ 13 → idx ≠ 14 → v.regs idx = u.regs idx := fun idx h7 h8 h9 h11 h12 h13 h14 ↦ by
          simp only [v, u5, u4, Data.set_regs, Data.write_regs, Function.update_of_ne h7,
            Function.update_of_ne h14]
          exact (hu3_f idx h8 h9 h11 h12 h13).trans
            (by simp [u2, u1, Function.update_of_ne h8, Function.update_of_ne h9])
        have hv7 : v.regs 7 = j.val + 1 := by
          simp [v, u5, u4, hu3_7, hu3_10]
        refine ⟨v, eCol, ⟨by rw [hv7]; exact Nat.succ_le_of_lt j.isLt,
          (hv_f 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans hu0,
          (hv_f 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans hu1,
          (hv_f 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans hu2,
          (hv_f 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans hu3,
          (hv_f 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans hu4,
          (hv_f 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans hu5,
          (hv_f 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans hu6,
          rfl,
          (hv_f 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans hu10,
          by rw [hv7]; simp [v, u5, u4, hu3_14, hu3_10]; omega,
          fun a ha ↦ by
            simp only [v, u5, u4, Data.set_mem, Data.write_mem, hu3_14, hu3_mem, u2, u1]
            rw [Function.update_of_ne (by omega)]; exact hu_pre a ha,
          by
            simp only [v, u5, u4, Data.set_mem, Data.write_mem, hu3_14, hu3_mem, u2, u1]
            rw [Function.update_of_ne (by omega)]; exact hu_h0,
          by
            simp only [v, u5, u4, Data.set_mem, Data.write_mem, hu3_14, hu3_mem, u2, u1]
            rw [Function.update_of_ne (by omega)]; exact hu_h1,
          by
            simp only [v, u5, u4, Data.set_mem, Data.write_mem, hu3_14, hu3_mem, u2, u1]
            rw [Function.update_of_ne (by omega)]; exact hu_h2,
          fun i' j' hi' ↦ by
            simp only [v, u5, u4, Data.set_mem, Data.write_mem, hu3_14, hu3_mem, u2, u1]
            have hlt_row : i'.val * M.r + j'.val < i.val * M.r := by
              calc i'.val * M.r + j'.val < i'.val * M.r + M.r := Nat.add_lt_add_left j'.isLt _
                _ = (i'.val + 1) * M.r := by ring
                _ ≤ i.val * M.r := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hi')
            rw [Function.update_of_ne (by omega)]
            exact hu_prev i' j' hi',
          fun j' hj' ↦ by
            rw [hv7] at hj'
            simp only [v, u5, u4, Data.set_mem, Data.write_mem, hu3_14, hu3_mem, u2, u1]
            by_cases hjEq : j' = j
            · subst hjEq; simpa using hu3_9
            · have hne : j'.val ≠ j.val := fun h ↦ hjEq (Fin.ext h)
              rw [Function.update_of_ne (by omega)]
              exact hu_cur j' (by dsimp only [j] at hne hj'; omega)⟩,
          by rw [hv7]; change M.r - (u.regs 7 + 1) < M.r - u.regs 7; omega⟩
      obtain ⟨yEnd, heColLoop, hColEnd, hColStop⟩ :=
        ExecWithin.loop_invariant (x := yCol0) (cond := .lt 7 2) (body := naiveMatMulColBody)
          (fun u ↦ ColInv (u.regs 7) u) (fun u ↦ M.r - u.regs 7) hColStep
          ⟨by simp [yCol0], by simp [yCol0, hy0], by simp [yCol0, hy1], by simp [yCol0, hy2],
            by simp [yCol0, hy3], by simp [yCol0, hy4], by simp [yCol0, hy5],
            by simp [yCol0, i], rfl, by simp [yCol0, hy10],
            by simp [yCol0, hy14, i], hy_pre, hy_h0, hy_h1, hy_h2, hy_prev,
            fun _ h ↦ absurd h (by simp [yCol0])⟩
      obtain ⟨he7_le, he0, he1, he2, he3, he4, he5, he6, _, he10, he14, he_pre, he_h0, he_h1,
        he_h2, he_prev, he_cur⟩ := hColEnd
      have he7_eq : yEnd.regs 7 = M.r := by
        simp only [Cond.holds_lt, he2] at hColStop; omega
      rw [he7_eq] at he14 he_cur
      let z := yEnd.set 6 (yEnd.regs 6 + yEnd.regs 10)
      have hf6 : Fits w (BinOp.add.eval (yEnd.regs 6) (yEnd.regs 10)) := by
        simp only [BinOp.eval, he6, he10]
        have := i.isLt
        exact hbd _ (by omega)
      have eRow : ExecWithin w naiveMatMulRowBody y z (M.r * (13 * M.q + 10) + 4) := by
        unfold naiveMatMulRowBody
        exact ((ExecWithin.const (fits_zero w)).seq
          (heColLoop.seq (ExecWithin.bin (f := .add) hf6))).mono (by simp [yCol0]; linarith)
      have hz6 : z.regs 6 = i.val + 1 := by simp [z, he6, he10]
      refine ⟨z, eRow, ⟨by rw [hz6]; exact Nat.succ_le_of_lt i.isLt,
        by simp [z, he0], by simp [z, he1], by simp [z, he2], by simp [z, he3],
        by simp [z, he4], by simp [z, he5], rfl, by simp [z, he10],
        by rw [hz6]; simp [z, he14]; ring, he_pre, he_h0, he_h1, he_h2, fun i' j' hi' ↦ ?_⟩,
        by rw [hz6]; change M.p - (y.regs 6 + 1) < M.p - y.regs 6; omega⟩
      rw [hz6] at hi'
      by_cases hiEq : i' = i
      · subst hiEq; exact he_cur j' j'.isLt
      · have hne : i'.val ≠ i.val := fun h ↦ hiEq (Fin.ext h)
        exact he_prev i' j' (by omega)
    have hRowInit : RowInv (s23.regs 6) s23 := by
      rw [hs23_6]
      refine ⟨Nat.zero_le _, hs23_0, hs23_1, hs23_2, hs23_3, hs23_4, hs23_5, hs23_6, hs23_10,
        by simpa using hs23_14, fun a ha ↦ ?_, ?_, ?_, ?_, fun _ _ h ↦ absurd h (by omega)⟩
      · rw [hs23_mem, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
      · rw [hs23_mem, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self]; omega
      · rw [hs23_mem, Function.update_of_ne (by omega), Function.update_self]
      · rw [hs23_mem, Function.update_self]
    obtain ⟨yFinal, heRows, hFinal, hRowStop⟩ :=
      ExecWithin.loop_invariant (cond := .lt 6 0) (body := naiveMatMulRowBody)
        (fun y ↦ RowInv (y.regs 6) y) (fun y ↦ M.p - y.regs 6) hRowStep hRowInit
    obtain ⟨hyF_le, hyF_0, _, _, _, _, hyF_5, _, _, _, _, hyF_h0, hyF_h1, hyF_h2,
      hyF_entries⟩ := hFinal
    have hyF_6 : yFinal.regs 6 = M.p := by
      simp only [Cond.holds_lt, hyF_0] at hRowStop; omega
    rw [hyF_6] at hyF_entries
    have htime_le : 23 + ((M.p - s23.regs 6) * (M.r * (13 * M.q + 10) + 4 + 2) + 2) ≤
        13 * M.p * M.q * M.r + 10 * M.p * M.r + 6 * M.p + 25 := by
      rw [hs23_6, Nat.sub_zero]
      linarith
    refine ⟨yFinal, (heSetup.seq heRows).mono htime_le, ?_, ?_⟩
    · rw [hyF_5]
      refine outputList_eq_iff.mpr ⟨by rw [hyF_h0, length_rectMatMulOutput], fun idx ↦ ?_⟩
      change yFinal.mem (outBase + 1 + idx.val) = (rectMatMulOutput M)[idx.val]
      rcases idx with ⟨k, hk⟩
      have hk_len : k < 2 + M.p * M.r := by simpa [length_rectMatMulOutput] using hk
      cases k with
      | zero => simpa [rectMatMulOutput] using hyF_h1
      | succ k =>
        cases k with
        | zero =>
          rw [show outBase + 1 + 1 = outBase + 2 from by omega]
          simpa [rectMatMulOutput] using hyF_h2
        | succ t =>
          have ht : t < M.p * M.r := by omega
          have hr_pos : 0 < M.r := by
            by_contra hr0; simp [Nat.eq_zero_of_not_pos hr0] at ht
          let iIdx : Fin M.p := ⟨t / M.r, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
          let jIdx : Fin M.r := ⟨t % M.r, Nat.mod_lt t hr_pos⟩
          have ht_eq : iIdx.val * M.r + jIdx.val = t := by
            dsimp only [iIdx, jIdx]; rw [Nat.mul_comm]; exact Nat.div_add_mod t M.r
          have hmem_eq : yFinal.mem (outBase + 1 + (t + 2)) =
              ∑ l : Fin M.q, M.matA iIdx l * M.matB l jIdx := by
            rw [show outBase + 1 + (t + 2) = outBase + 3 + iIdx.val * M.r + jIdx.val from by omega]
            exact hyF_entries iIdx jIdx iIdx.isLt
          rw [hmem_eq]
          have hget : (rectMatMulOutput M)[t + 2]? =
              some (∑ l : Fin M.q, M.matA iIdx l * M.matB l jIdx) := by
            rw [show t + 2 = 2 + iIdx.val * M.r + jIdx.val from by omega]
            exact getElem?_rectMatMulOutput_entry M iIdx jIdx
          exact ((List.getElem?_eq_some_iff.mp hget).2).symm
    · rw [hyF_5, length_rectMatMulOutput]
      exact hbd _ (by dsimp only [outBase]; omega)
  · intro C_scale hC
    refine ⟨13 * C_scale ^ 3 + 10 * C_scale ^ 2 + 6 * C_scale + 26, by positivity,
      fun n M w hn hp_le hq_le hr_le _ ↦ ?_⟩
    have hna : 1 ≤ n ^ a := Nat.one_le_pow a n hn
    have hnb : 1 ≤ n ^ b := Nat.one_le_pow b n hn
    have hnc : 1 ≤ n ^ c := Nat.one_le_pow c n hn
    have hpow : n ^ a * n ^ b * n ^ c = n ^ (a + b + c) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
    have hpqr : M.p * M.q * M.r ≤ C_scale ^ 3 * n ^ (a + b + c) := by
      calc M.p * M.q * M.r ≤ (C_scale * n ^ a) * (C_scale * n ^ b) * (C_scale * n ^ c) :=
            Nat.mul_le_mul (Nat.mul_le_mul hp_le hq_le) hr_le
        _ = C_scale ^ 3 * (n ^ a * n ^ b * n ^ c) := by ring
        _ = C_scale ^ 3 * n ^ (a + b + c) := by rw [hpow]
    have hpr : M.p * M.r ≤ C_scale ^ 2 * n ^ (a + b + c) := by
      calc M.p * M.r ≤ (C_scale * n ^ a) * (C_scale * n ^ c) := Nat.mul_le_mul hp_le hr_le
        _ = C_scale ^ 2 * (n ^ a * 1 * n ^ c) := by ring
        _ ≤ C_scale ^ 2 * (n ^ a * n ^ b * n ^ c) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hnb))
        _ = C_scale ^ 2 * n ^ (a + b + c) := by rw [hpow]
    have hp_abc : M.p ≤ C_scale * n ^ (a + b + c) := by
      calc M.p ≤ C_scale * n ^ a := hp_le
        _ = C_scale * (n ^ a * 1 * 1) := by ring
        _ ≤ C_scale * (n ^ a * n ^ b * n ^ c) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hnb) hnc)
        _ = C_scale * n ^ (a + b + c) := by rw [hpow]
    have h1_abc : 1 ≤ n ^ (a + b + c) := Nat.one_le_pow _ n hn
    have hnat : 13 * M.p * M.q * M.r + 10 * M.p * M.r + 6 * M.p + 25 + 1 ≤
        (13 * C_scale ^ 3 + 10 * C_scale ^ 2 + 6 * C_scale + 26) * n ^ (a + b + c) := by
      nlinarith
    have hcast : ((13 * M.p * M.q * M.r + 10 * M.p * M.r + 6 * M.p + 25 + 1 : ℕ) : ℝ) ≤
        ((13 * C_scale ^ 3 + 10 * C_scale ^ 2 + 6 * C_scale + 26 : ℕ) : ℝ) *
          ((n ^ (a + b + c) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hrpow : (n : ℝ) ^ (a + b + c : ℝ) = ((n ^ (a + b + c) : ℕ) : ℝ) := by
      rw [show (a + b + c : ℝ) = ((a + b + c : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      norm_cast
    rw [hrpow]
    exact hcast

/-- `rectMatMulOmega a b c ≤ a + b + c` for all `a, b, c : ℕ`. -/
theorem rectMatMulOmega_le_sum (a b c : ℕ) :
    rectMatMulOmega a b c ≤ (a + b + c : ℝ) := by
  unfold rectMatMulOmega
  have h1 : rateExponent (fun δ ↦ RectMatMulAtRate a b c ((a + b + c : ℝ) * δ)) ≤ 1 :=
    rateExponent_le_one (by simpa using rectMatMulAtRate_sum a b c)
  have hnonneg : (0 : ℝ) ≤ (a + b + c : ℝ) := by positivity
  nlinarith

/-- Every rate `γ > rectMatMulOmega a b c` is attained on `Cslib.WordRAM`. -/
theorem rectMatMulAtRate_of_lt {a b c : ℕ} {γ : ℝ} (h : rectMatMulOmega a b c < γ) :
    RectMatMulAtRate a b c γ := by
  by_cases hsum : a + b + c = 0
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    have hc : c = 0 := by omega
    subst ha hb hc
    have h0 : 0 ≤ γ := by simpa [rectMatMulOmega] using h.le
    exact (rectMatMulAtRate_sum 0 0 0).mono (by simpa using h0)
  · have hS : (0 : ℝ) < (a + b + c : ℝ) := by
      have : 0 < a + b + c := Nat.pos_of_ne_zero hsum
      exact_mod_cast this
    have hlt_div :
        rateExponent (fun δ ↦ RectMatMulAtRate a b c ((a + b + c : ℝ) * δ)) <
          γ / (a + b + c : ℝ) := by
      rw [lt_div_iff₀ hS]
      simpa [rectMatMulOmega, mul_comm] using h
    have hatt := of_rateExponent_lt
      (fun δ₁ δ₂ hle h₁ ↦ h₁.mono (mul_le_mul_of_nonneg_left hle hS.le))
      (by simpa using rectMatMulAtRate_sum a b c) hlt_div
    simpa [mul_div_cancel₀ _ hS.ne'] using hatt

/-! ### 3. Uninspected-Entry and Output-Sparsity Lower Bounds on `rectMatMulOmega` -/

private lemma exists_large_nat_for_sub_rate {L γ : ℝ} (h0 : 0 ≤ γ) (hγ : γ < L) (C : ℕ) :
    ∃ n : ℕ, 6 ≤ n ∧ (C : ℝ) * (n : ℝ) ^ γ + (C : ℝ) < (n : ℝ) ^ L := by
  set δ := L - γ
  have hδ : 0 < δ := sub_pos.mpr hγ
  let B : ℝ := 2 * (C : ℝ) + 2
  let n : ℕ := max 6 (⌈B ^ (1 / δ)⌉₊ + 1)
  refine ⟨n, le_max_left _ _, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 6 ≤ n := le_max_left _ _
    positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : 6 ≤ n := le_max_left _ _
    exact_mod_cast (by omega : 1 ≤ n)
  have hgt : B ^ (1 / δ) < (n : ℝ) := by
    have h1 : ⌈B ^ (1 / δ)⌉₊ + 1 ≤ n := le_max_right _ _
    calc B ^ (1 / δ) ≤ (⌈B ^ (1 / δ)⌉₊ : ℝ) := Nat.le_ceil _
      _ < (⌈B ^ (1 / δ)⌉₊ : ℝ) + 1 := lt_add_one _
      _ ≤ (n : ℝ) := by exact_mod_cast h1
  have hpow_gt : B < (n : ℝ) ^ δ := by
    have := Real.rpow_lt_rpow (by positivity) hgt hδ
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one] at this
  have hγ_pos : (0 : ℝ) < (n : ℝ) ^ γ := Real.rpow_pos_of_pos hn_pos γ
  have hL_eq : (n : ℝ) ^ L = (n : ℝ) ^ γ * (n : ℝ) ^ δ := by
    rw [← Real.rpow_add hn_pos]
    dsimp only [δ]; ring_nf
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ γ := Real.one_le_rpow hn_ge1 h0
  rw [hL_eq]
  calc (C : ℝ) * (n : ℝ) ^ γ + (C : ℝ) ≤ (2 * (C : ℝ) + 1) * (n : ℝ) ^ γ := by nlinarith
    _ < B * (n : ℝ) ^ γ := by dsimp only [B]; nlinarith
    _ < (n : ℝ) ^ δ * (n : ℝ) ^ γ := mul_lt_mul_of_pos_right hpow_gt hγ_pos
    _ = (n : ℝ) ^ γ * (n : ℝ) ^ δ := mul_comm _ _

private lemma uninspected_single_flip_contradiction {R w n₀ N : ℕ} {p : Program .standard R}
    {inp₀ out₀ : List ℕ}
    (hexec₀ : ExecutesList w p (.init inp₀) out₀ n₀)
    (hn₀ : n₀ ≤ N)
    (pos : Fin N → ℕ) (hpos_inj : Function.Injective pos)
    (_hpos_lt : ∀ k : Fin N, pos k < inp₀.length)
    (hflip : ∀ k : Fin N, ∃ inp₁ out₁ n₁,
      inp₁.length = inp₀.length ∧
      (∀ idx < inp₀.length, idx ≠ pos k → inp₁.getD idx 0 = inp₀.getD idx 0) ∧
      ExecutesList w p (.init inp₁) out₁ n₁ ∧
      ∃ idx₁ idx₂ : ℕ, idx₁ < out₀.length ∧ idx₂ < out₀.length ∧
        idx₁ < out₁.length ∧ idx₂ < out₁.length ∧ idx₁ ≠ idx₂ ∧
        out₁[idx₁]? ≠ out₀[idx₁]? ∧ out₁[idx₂]? ≠ out₀[idx₂]?) :
    False := by
  classical
  obtain ⟨t₀, m₀, v₀, hruns₀, hhalt₀, hout₀, _, rfl⟩ := hexec₀
  obtain ⟨S, hScard, hS⟩ := exists_readSet_mem_eq_of_runs hruns₀
  have hexists : ∃ k : Fin N, pos k + 1 ∉ S := by
    by_contra hall
    push Not at hall
    have himg : Finset.univ.image (fun k : Fin N ↦ pos k + 1) ⊆ S := by
      intro a ha
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
      exact hall k
    have hcard_img : (Finset.univ.image fun k : Fin N ↦ pos k + 1).card = N := by
      rw [Finset.card_image_of_injective _ fun k₁ k₂ hEq ↦ hpos_inj (Nat.succ.inj hEq)]
      simp
    have : N ≤ m₀ := hcard_img ▸ (Finset.card_le_card himg).trans hScard
    omega
  obtain ⟨k, hk_notS⟩ := hexists
  obtain ⟨inp₁, out₁, n₁, hlen₁, hagree₁, hexec₁, idx₁, idx₂, h1_0, h2_0, h1_1, h2_1, hne12,
    hdiff1, hdiff2⟩ := hflip k
  have hmem_agree : ∀ addr : ℕ, addr ≠ pos k + 1 →
      (Data.init inp₁ : Data R).mem addr = (Data.init inp₀ : Data R).mem addr := by
    intro addr hne
    cases addr with
    | zero => simp [hlen₁]
    | succ idx =>
      simp only [Data.init_mem_succ]
      by_cases hlt : idx < inp₀.length
      · exact hagree₁ idx hlt fun hEq ↦ hne (congrArg (· + 1) hEq)
      · have hge₀ : inp₀.length ≤ idx := Nat.le_of_not_lt hlt
        have hge₁ : inp₁.length ≤ idx := hlen₁ ▸ hge₀
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge₀, List.getElem?_eq_none hge₁]
  obtain ⟨mem'', hruns_sim, hmem''_eq⟩ := hS (Data.init inp₁ : Data R).mem
    fun addr haS ↦ hmem_agree addr fun hEq ↦ hk_notS (hEq ▸ haS)
  have hhalt_sim : step w p ⟨t₀.pc, ⟨t₀.data.regs, mem''⟩⟩ = .halt v₀ := by
    unfold step at hhalt₀ ⊢
    cases hp : p[t₀.pc]? with
    | none => simp [hp] at hhalt₀
    | some ins =>
      rw [hp] at hhalt₀
      cases ins with
      | halt _ => exact hhalt₀
      | op o => cases ho : o.eval w t₀.data <;> simp [ho] at hhalt₀
      | _ => simp at hhalt₀
  obtain ⟨t₁, m₁, v₁, hruns₁, hhalt₁, hout₁, _, rfl⟩ := hexec₁
  obtain ⟨ht_eq, hv_eq, -⟩ := runs_halt_unique hruns_sim hhalt_sim hruns₁ hhalt₁
  subst hv_eq
  have hmem₁_eq : t₁.data.mem = mem'' := congrArg (fun s ↦ s.data.mem) ht_eq.symm
  rw [hmem₁_eq] at hout₁
  have haddr_eq : ∀ idx : ℕ, idx < out₀.length → idx < out₁.length →
      out₁[idx]? ≠ out₀[idx]? → v₀ + 1 + idx = pos k + 1 := by
    intro idx hi₀ hi₁ hne_out
    by_contra hne_addr
    have hm_eq : mem'' (v₀ + 1 + idx) = t₀.data.mem (v₀ + 1 + idx) :=
      hmem''_eq _ (hmem_agree _ hne_addr)
    have hg₀ := getElem_outputList t₀.data.mem v₀ idx (by simpa [hout₀] using hi₀)
    have hg₁ := getElem_outputList mem'' v₀ idx (by simpa [hout₁] using hi₁)
    simp only [hout₀] at hg₀
    simp only [hout₁] at hg₁
    apply hne_out
    rw [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₀, hg₁, hg₀, hm_eq]
  have e1 := haddr_eq idx₁ h1_0 h1_1 hdiff1
  have e2 := haddr_eq idx₂ h2_0 h2_1 hdiff2
  omega

private lemma getD_encodeRectMatMul_of_same_dims {M₀ M₁ : RectMatMulInstance}
    (hp : M₁.p = M₀.p) (hq : M₁.q = M₀.q) (hr : M₁.r = M₀.r)
    (idx : ℕ) (hidx : idx < (encodeRectMatMul M₀).length) :
    (idx < 3 → (encodeRectMatMul M₁).getD idx 0 = (encodeRectMatMul M₀).getD idx 0) ∧
    (3 ≤ idx → idx < 3 + M₀.p * M₀.q →
      ∃ (i : Fin M₀.p) (l : Fin M₀.q), idx = 3 + i.val * M₀.q + l.val ∧
        (encodeRectMatMul M₀).getD idx 0 = M₀.matA i l ∧
        (encodeRectMatMul M₁).getD idx 0 = M₁.matA (i.cast hp.symm) (l.cast hq.symm)) ∧
    (3 + M₀.p * M₀.q ≤ idx →
      ∃ (l : Fin M₀.q) (j : Fin M₀.r), idx = 3 + M₀.p * M₀.q + l.val * M₀.r + j.val ∧
        (encodeRectMatMul M₀).getD idx 0 = M₀.matB l j ∧
        (encodeRectMatMul M₁).getD idx 0 = M₁.matB (l.cast hq.symm) (j.cast hr.symm)) := by
  rw [length_encodeRectMatMul] at hidx
  refine ⟨fun hlt3 ↦ ?_, fun hge3 hltA ↦ ?_, fun hgeB ↦ ?_⟩
  · rcases idx with _ | _ | _ | idx
    · simp [encodeRectMatMul, hp]
    · simp [encodeRectMatMul, hq]
    · simp [encodeRectMatMul, hr]
    · omega
  · have ht : idx - 3 < M₀.p * M₀.q := by omega
    have hq_pos : 0 < M₀.q := by
      by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at ht
    let i : Fin M₀.p := ⟨(idx - 3) / M₀.q, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
    let l : Fin M₀.q := ⟨(idx - 3) % M₀.q, Nat.mod_lt _ hq_pos⟩
    have heq : idx = 3 + i.val * M₀.q + l.val := by
      have hdm : i.val * M₀.q + l.val = idx - 3 := by
        dsimp only [i, l]; rw [Nat.mul_comm]; exact Nat.div_add_mod (idx - 3) M₀.q
      omega
    refine ⟨i, l, heq, ?_, ?_⟩
    · rw [heq, List.getD_eq_getElem?_getD, getElem?_encodeRectMatMul_A]; rfl
    · have heq₁ : idx = 3 + (i.cast hp.symm).val * M₁.q + (l.cast hq.symm).val := by
        simpa [hq] using heq
      rw [heq₁, List.getD_eq_getElem?_getD, getElem?_encodeRectMatMul_A]; rfl
  · have ht : idx - (3 + M₀.p * M₀.q) < M₀.q * M₀.r := by omega
    have hr_pos : 0 < M₀.r := by
      by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at ht
    let t := idx - (3 + M₀.p * M₀.q)
    let l : Fin M₀.q := ⟨t / M₀.r, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
    let j : Fin M₀.r := ⟨t % M₀.r, Nat.mod_lt _ hr_pos⟩
    have heq : idx = 3 + M₀.p * M₀.q + l.val * M₀.r + j.val := by
      have hdm : l.val * M₀.r + j.val = t := by
        dsimp only [l, j]; rw [Nat.mul_comm]; exact Nat.div_add_mod t M₀.r
      omega
    refine ⟨l, j, heq, ?_, ?_⟩
    · rw [heq, List.getD_eq_getElem?_getD, getElem?_encodeRectMatMul_B]; rfl
    · have heq₁ : idx = 3 + M₁.p * M₁.q + (l.cast hq.symm).val * M₁.r + (j.cast hr.symm).val := by
        simpa [hp, hq, hr] using heq
      rw [heq₁, List.getD_eq_getElem?_getD, getElem?_encodeRectMatMul_B]; rfl

private lemma not_rectMatMulAtRate_of_lt_ab {a b c : ℕ} (hc : 1 ≤ c) {γ : ℝ}
    (h0 : 0 ≤ γ) (hγ : γ < (a + b : ℝ)) :
    ¬ RectMatMulAtRate a b c γ := by
  rintro ⟨kW, R, p, time, hkW, hp_comp, hbound⟩
  obtain ⟨K, _, hKb⟩ := hbound 1 Nat.one_pos
  obtain ⟨n, hn6, hn_gt⟩ := exists_large_nat_for_sub_rate h0 hγ (K + 2)
  have hn1 : 1 ≤ n := by omega
  let P := n ^ a
  let Q := n ^ b
  let Rc := n ^ c
  have hRc_ge2 : 2 ≤ Rc := by
    calc 2 ≤ 6 ^ 1 := by decide
      _ ≤ n ^ 1 := Nat.pow_le_pow_left hn6 1
      _ ≤ n ^ c := Nat.pow_le_pow_right hn1 hc
  let M₀ : RectMatMulInstance :=
    { p := P, q := Q, r := Rc
      matA := fun _ _ ↦ 0, matB := fun _ _ ↦ 1
      matA_le_one := fun _ _ ↦ Nat.zero_le 1
      matB_le_one := fun _ _ ↦ le_rfl }
  let w := logWidth (max kW 3) M₀.scale
  have hw₀ : logWidth kW M₀.scale ≤ w := logWidth_mono (le_max_left _ _) le_rfl
  have hw3₀ : logWidth 3 M₀.scale ≤ w := logWidth_mono (le_max_right _ _) le_rfl
  obtain ⟨n₀, hexec₀, hn₀_le⟩ := hp_comp M₀ w hw₀ ((inputFits_encodeRectMatMul M₀).mono hw3₀)
  have htime₀ := hKb n M₀ w hn1 (by simp [M₀, P]) (by simp [M₀, Q]) (by simp [M₀, Rc]) hw₀
  have hN_eq : (n : ℝ) ^ (a + b : ℝ) = ((P * Q : ℕ) : ℝ) := by
    rw [show (a + b : ℝ) = ((a + b : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    dsimp only [P, Q]
    rw [← Nat.pow_add]
    norm_cast
  have hn₀_lt_PQ : n₀ ≤ P * Q := by
    have h1 : (n₀ : ℝ) ≤ (time M₀ w : ℝ) := by exact_mod_cast hn₀_le
    have h2 : (0 : ℝ) < (n : ℝ) ^ γ := Real.rpow_pos_of_pos (by positivity) γ
    have h3 : (n₀ : ℝ) < ((P * Q : ℕ) : ℝ) := by
      calc (n₀ : ℝ) ≤ (time M₀ w : ℝ) := h1
        _ ≤ (K : ℝ) * (n : ℝ) ^ γ := htime₀
        _ < ((K + 2 : ℕ) : ℝ) * (n : ℝ) ^ γ + ((K + 2 : ℕ) : ℝ) := by push_cast; nlinarith
        _ < (n : ℝ) ^ (a + b : ℝ) := hn_gt
        _ = ((P * Q : ℕ) : ℝ) := hN_eq
    exact le_of_lt (by exact_mod_cast h3)
  apply uninspected_single_flip_contradiction hexec₀ hn₀_lt_PQ
    (fun k : Fin (P * Q) ↦ 3 + k.val)
    (fun k₁ k₂ hEq ↦ Fin.ext (by dsimp at hEq; omega))
    (fun k ↦ by rw [length_encodeRectMatMul]; dsimp only [M₀]; have := k.isLt; omega)
  intro k
  have hQ_pos : 0 < Q := Nat.pow_pos (by omega)
  let i₀ : Fin P := ⟨k.val / Q, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm _ _))⟩
  let l₀ : Fin Q := ⟨k.val % Q, Nat.mod_lt _ hQ_pos⟩
  have hk_eq : i₀.val * Q + l₀.val = k.val := by
    dsimp only [i₀, l₀]; rw [Nat.mul_comm]; exact Nat.div_add_mod k.val Q
  let M₁ : RectMatMulInstance :=
    { p := P, q := Q, r := Rc
      matA := fun i l ↦ if i = i₀ ∧ l = l₀ then 1 else 0
      matB := fun _ _ ↦ 1
      matA_le_one := fun i l ↦ by split_ifs <;> decide
      matB_le_one := fun _ _ ↦ le_rfl }
  obtain ⟨n₁, hexec₁, _⟩ := hp_comp M₁ w hw₀
    ((inputFits_encodeRectMatMul M₁).mono hw3₀)
  have hidx_bound : i₀.val * Rc + 1 < P * Rc := by
    calc i₀.val * Rc + 1 < i₀.val * Rc + Rc := by omega
      _ = (i₀.val + 1) * Rc := by ring
      _ ≤ P * Rc := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i₀.isLt)
  refine ⟨encodeRectMatMul M₁, rectMatMulOutput M₁, n₁, by simp [length_encodeRectMatMul, M₁, M₀],
    fun idx hidx hne ↦ ?_, hexec₁,
    2 + i₀.val * Rc + 0, 2 + i₀.val * Rc + 1,
    by rw [length_rectMatMulOutput]; dsimp only [M₀]; omega,
    by rw [length_rectMatMulOutput]; dsimp only [M₀]; omega,
    by rw [length_rectMatMulOutput]; dsimp only [M₁]; omega,
    by rw [length_rectMatMulOutput]; dsimp only [M₁]; omega,
    by omega, ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := getD_encodeRectMatMul_of_same_dims (M₀ := M₀) (M₁ := M₁) rfl rfl rfl
      idx hidx
    by_cases hlt3 : idx < 3
    · exact h1 hlt3
    · by_cases hltA : idx < 3 + P * Q
      · obtain ⟨i, l, rfl, hd₀, hd₁⟩ := h2 (by omega) hltA
        rw [hd₀, hd₁]
        have hnot : ¬(i = i₀ ∧ l = l₀) := by
          rintro ⟨rfl, rfl⟩
          apply hne
          dsimp only [M₀]
          omega
        simp [M₁, M₀, hnot]
      · obtain ⟨l, j, rfl, hd₀, hd₁⟩ := h3 (by dsimp only [M₀]; omega)
        rw [hd₀, hd₁]
  · let j₀ : Fin Rc := ⟨0, by omega⟩
    rw [show 2 + i₀.val * Rc + 0 = 2 + i₀.val * M₁.r + j₀.val from rfl,
      getElem?_rectMatMulOutput_entry M₁ i₀ j₀,
      show 2 + i₀.val * M₁.r + j₀.val = 2 + i₀.val * M₀.r + j₀.val from rfl,
      getElem?_rectMatMulOutput_entry M₀ i₀ j₀]
    simp [M₁, M₀]
  · let j₁ : Fin Rc := ⟨1, by omega⟩
    rw [show 2 + i₀.val * Rc + 1 = 2 + i₀.val * M₁.r + j₁.val from rfl,
      getElem?_rectMatMulOutput_entry M₁ i₀ j₁,
      show 2 + i₀.val * M₁.r + j₁.val = 2 + i₀.val * M₀.r + j₁.val from rfl,
      getElem?_rectMatMulOutput_entry M₀ i₀ j₁]
    simp [M₁, M₀]

private lemma not_rectMatMulAtRate_of_lt_bc {a b c : ℕ} (ha : 1 ≤ a) {γ : ℝ}
    (h0 : 0 ≤ γ) (hγ : γ < (b + c : ℝ)) :
    ¬ RectMatMulAtRate a b c γ := by
  rintro ⟨kW, R, p, time, hkW, hp_comp, hbound⟩
  obtain ⟨K, _, hKb⟩ := hbound 1 Nat.one_pos
  obtain ⟨n, hn6, hn_gt⟩ := exists_large_nat_for_sub_rate h0 hγ (K + 2)
  have hn1 : 1 ≤ n := by omega
  let P := n ^ a
  let Q := n ^ b
  let Rc := n ^ c
  have hP_ge2 : 2 ≤ P := by
    calc 2 ≤ 6 ^ 1 := by decide
      _ ≤ n ^ 1 := Nat.pow_le_pow_left hn6 1
      _ ≤ n ^ a := Nat.pow_le_pow_right hn1 ha
  let M₀ : RectMatMulInstance :=
    { p := P, q := Q, r := Rc
      matA := fun _ _ ↦ 1, matB := fun _ _ ↦ 0
      matA_le_one := fun _ _ ↦ le_rfl
      matB_le_one := fun _ _ ↦ Nat.zero_le 1 }
  let w := logWidth (max kW 3) M₀.scale
  have hw₀ : logWidth kW M₀.scale ≤ w := logWidth_mono (le_max_left _ _) le_rfl
  have hw3₀ : logWidth 3 M₀.scale ≤ w := logWidth_mono (le_max_right _ _) le_rfl
  obtain ⟨n₀, hexec₀, hn₀_le⟩ := hp_comp M₀ w hw₀ ((inputFits_encodeRectMatMul M₀).mono hw3₀)
  have htime₀ := hKb n M₀ w hn1 (by simp [M₀, P]) (by simp [M₀, Q]) (by simp [M₀, Rc]) hw₀
  have hN_eq : (n : ℝ) ^ (b + c : ℝ) = ((Q * Rc : ℕ) : ℝ) := by
    rw [show (b + c : ℝ) = ((b + c : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    dsimp only [Q, Rc]
    rw [← Nat.pow_add]
    norm_cast
  have hn₀_lt_QR : n₀ ≤ Q * Rc := by
    have h1 : (n₀ : ℝ) ≤ (time M₀ w : ℝ) := by exact_mod_cast hn₀_le
    have h2 : (0 : ℝ) < (n : ℝ) ^ γ := Real.rpow_pos_of_pos (by positivity) γ
    have h3 : (n₀ : ℝ) < ((Q * Rc : ℕ) : ℝ) := by
      calc (n₀ : ℝ) ≤ (time M₀ w : ℝ) := h1
        _ ≤ (K : ℝ) * (n : ℝ) ^ γ := htime₀
        _ < ((K + 2 : ℕ) : ℝ) * (n : ℝ) ^ γ + ((K + 2 : ℕ) : ℝ) := by push_cast; nlinarith
        _ < (n : ℝ) ^ (b + c : ℝ) := hn_gt
        _ = ((Q * Rc : ℕ) : ℝ) := hN_eq
    exact le_of_lt (by exact_mod_cast h3)
  apply uninspected_single_flip_contradiction hexec₀ hn₀_lt_QR
    (fun k : Fin (Q * Rc) ↦ 3 + P * Q + k.val)
    (fun k₁ k₂ hEq ↦ Fin.ext (by dsimp at hEq; omega))
    (fun k ↦ by rw [length_encodeRectMatMul]; dsimp only [M₀]; have := k.isLt; omega)
  intro k
  have hRc_pos : 0 < Rc := Nat.pow_pos (by omega)
  let l₀ : Fin Q := ⟨k.val / Rc,
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm _ _))⟩
  let j₀ : Fin Rc := ⟨k.val % Rc, Nat.mod_lt _ hRc_pos⟩
  have hk_eq : l₀.val * Rc + j₀.val = k.val := by
    dsimp only [l₀, j₀]; rw [Nat.mul_comm]; exact Nat.div_add_mod k.val Rc
  let M₁ : RectMatMulInstance :=
    { p := P, q := Q, r := Rc
      matA := fun _ _ ↦ 1
      matB := fun l j ↦ if l = l₀ ∧ j = j₀ then 1 else 0
      matA_le_one := fun _ _ ↦ le_rfl
      matB_le_one := fun _ _ ↦ by split_ifs <;> decide }
  obtain ⟨n₁, hexec₁, _⟩ := hp_comp M₁ w hw₀
    ((inputFits_encodeRectMatMul M₁).mono hw3₀)
  have hj₀_lt := j₀.isLt
  have hidx_bound : Rc + j₀.val < P * Rc := by
    calc Rc + j₀.val < Rc + Rc := Nat.add_lt_add_left hj₀_lt _
      _ = 2 * Rc := by ring
      _ ≤ P * Rc := Nat.mul_le_mul_right _ hP_ge2
  refine ⟨encodeRectMatMul M₁, rectMatMulOutput M₁, n₁, by simp [length_encodeRectMatMul, M₁, M₀],
    fun idx hidx hne ↦ ?_, hexec₁,
    2 + 0 * Rc + j₀.val, 2 + 1 * Rc + j₀.val,
    by rw [length_rectMatMulOutput]; dsimp only [M₀]; omega,
    by rw [length_rectMatMulOutput]; dsimp only [M₀]; omega,
    by rw [length_rectMatMulOutput]; dsimp only [M₁]; omega,
    by rw [length_rectMatMulOutput]; dsimp only [M₁]; omega,
    by omega, ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := getD_encodeRectMatMul_of_same_dims (M₀ := M₀) (M₁ := M₁) rfl rfl rfl
      idx hidx
    by_cases hlt3 : idx < 3
    · exact h1 hlt3
    · by_cases hltA : idx < 3 + P * Q
      · obtain ⟨i, l, rfl, hd₀, hd₁⟩ := h2 (by omega) hltA
        rw [hd₀, hd₁]
      · obtain ⟨l, j, rfl, hd₀, hd₁⟩ := h3 (by dsimp only [M₀]; omega)
        rw [hd₀, hd₁]
        have hnot : ¬(l = l₀ ∧ j = j₀) := by
          rintro ⟨rfl, rfl⟩
          apply hne
          dsimp only [M₀]
          omega
        simp [M₁, M₀, hnot]
  · let i₀ : Fin P := ⟨0, by omega⟩
    rw [show 2 + 0 * Rc + j₀.val = 2 + i₀.val * M₁.r + j₀.val from rfl,
      getElem?_rectMatMulOutput_entry M₁ i₀ j₀,
      show 2 + i₀.val * M₁.r + j₀.val = 2 + i₀.val * M₀.r + j₀.val from rfl,
      getElem?_rectMatMulOutput_entry M₀ i₀ j₀]
    simp [M₁, M₀]
  · let i₁ : Fin P := ⟨1, by omega⟩
    rw [show 2 + 1 * Rc + j₀.val = 2 + i₁.val * M₁.r + j₀.val from rfl,
      getElem?_rectMatMulOutput_entry M₁ i₁ j₀,
      show 2 + i₁.val * M₁.r + j₀.val = 2 + i₁.val * M₀.r + j₀.val from rfl,
      getElem?_rectMatMulOutput_entry M₀ i₁ j₀]
    simp [M₁, M₀]

private lemma not_rectMatMulAtRate_of_lt_ac_strict {a b c : ℕ} (hb : 1 ≤ b)
    (hba : b < a) (hbc : b < c) {γ : ℝ} (h0 : 0 ≤ γ) (hγ : γ < (a + c : ℝ)) :
    ¬ RectMatMulAtRate a b c γ := by
  rintro ⟨kW, R, p, time, hkW, hp_comp, hbound⟩
  obtain ⟨K, _, hKb⟩ := hbound 1 Nat.one_pos
  obtain ⟨n, hn6, hn_gt⟩ := exists_large_nat_for_sub_rate h0 hγ (6 * K + 12)
  have hn1 : 1 ≤ n := by omega
  let P := n ^ a
  let Q := n ^ b
  let Rc := n ^ c
  have hQ_pos : 0 < Q := Nat.pos_of_ne_zero (by positivity)
  have hP_pos : 0 < P := Nat.pos_of_ne_zero (by positivity)
  have hRc_pos : 0 < Rc := Nat.pos_of_ne_zero (by positivity)
  let M : RectMatMulInstance :=
    { p := P, q := Q, r := Rc
      matA := fun _ _ ↦ 1, matB := fun _ _ ↦ 1
      matA_le_one := fun _ _ ↦ le_rfl
      matB_le_one := fun _ _ ↦ le_rfl }
  let w := logWidth (max kW 3) M.scale
  have hw₀ : logWidth kW M.scale ≤ w := logWidth_mono (le_max_left _ _) le_rfl
  have hw3₀ : logWidth 3 M.scale ≤ w := logWidth_mono (le_max_right _ _) le_rfl
  obtain ⟨steps, hexec, hsteps_le⟩ := hp_comp M w hw₀ ((inputFits_encodeRectMatMul M).mono hw3₀)
  have hnz_eq : #((Finset.range (rectMatMulOutput M).length).filter
      fun j ↦ (rectMatMulOutput M).getD j 0 ≠ 0) = 2 + P * Rc := by
    have hall : ∀ j ∈ Finset.range (rectMatMulOutput M).length,
        (rectMatMulOutput M).getD j 0 ≠ 0 := by
      intro j hj
      have hj_lt := Finset.mem_range.mp hj
      rw [length_rectMatMulOutput] at hj_lt
      dsimp only [M] at hj_lt
      cases j with
      | zero => simp [rectMatMulOutput, M]; omega
      | succ j =>
        cases j with
        | zero => simp [rectMatMulOutput, M]; omega
        | succ t =>
          have ht : t < P * Rc := by omega
          let iIdx : Fin P := ⟨t / Rc, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
          let jIdx : Fin Rc := ⟨t % Rc, Nat.mod_lt t hRc_pos⟩
          have ht_eq : t + 2 = 2 + iIdx.val * M.r + jIdx.val := by
            have : iIdx.val * Rc + jIdx.val = t := by
              dsimp only [iIdx, jIdx]; rw [Nat.mul_comm]; exact Nat.div_add_mod t Rc
            dsimp only [M]; omega
          rw [ht_eq, List.getD_eq_getElem?_getD, getElem?_rectMatMulOutput_entry M iIdx jIdx]
          simp only [Option.getD_some, M, mul_one, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
          omega
    rw [Finset.filter_true_of_mem hall, Finset.card_range, length_rectMatMulOutput]
  have hsp := nonzero_output_le_length_add_steps hexec
  rw [hnz_eq, length_encodeRectMatMul] at hsp
  dsimp only [M] at hsp
  have hPQ_le : 6 * (P * Q) ≤ P * Rc := by
    have h6Q : 6 * Q ≤ Rc := by
      calc 6 * n ^ b ≤ n * n ^ b := Nat.mul_le_mul_right _ hn6
        _ = n ^ (b + 1) := by rw [pow_succ, Nat.mul_comm]
        _ ≤ n ^ c := Nat.pow_le_pow_right hn1 hbc
    nlinarith
  have hQR_le : 6 * (Q * Rc) ≤ P * Rc := by
    have h6Q : 6 * Q ≤ P := by
      calc 6 * n ^ b ≤ n * n ^ b := Nat.mul_le_mul_right _ hn6
        _ = n ^ (b + 1) := by rw [pow_succ, Nat.mul_comm]
        _ ≤ n ^ a := Nat.pow_le_pow_right hn1 hba
    nlinarith
  have hsteps_lb : P * Rc ≤ 3 * steps + 6 := by omega
  have htime_ub := hKb n M w hn1 (by simp [M, P]) (by simp [M, Q]) (by simp [M, Rc]) hw₀
  have hN_eq : (n : ℝ) ^ (a + c : ℝ) = ((P * Rc : ℕ) : ℝ) := by
    rw [show (a + c : ℝ) = ((a + c : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    dsimp only [P, Rc]; rw [← Nat.pow_add]; norm_cast
  have _ := hb
  have h1 : ((P * Rc : ℕ) : ℝ) ≤ 3 * (time M w : ℝ) + 6 := by
    have h1a : ((P * Rc : ℕ) : ℝ) ≤ ((3 * steps + 6 : ℕ) : ℝ) := by exact_mod_cast hsteps_lb
    have h1b : (steps : ℝ) ≤ (time M w : ℝ) := by exact_mod_cast hsteps_le
    push_cast at h1a ⊢
    linarith
  have h2 : (0 : ℝ) < (n : ℝ) ^ γ := Real.rpow_pos_of_pos (by positivity) γ
  have hcontr : ((P * Rc : ℕ) : ℝ) < ((P * Rc : ℕ) : ℝ) := by
    calc ((P * Rc : ℕ) : ℝ) ≤ 3 * (time M w : ℝ) + 6 := h1
      _ ≤ 3 * ((K : ℝ) * (n : ℝ) ^ γ) + 6 := by linarith
      _ < ((6 * K + 12 : ℕ) : ℝ) * (n : ℝ) ^ γ + ((6 * K + 12 : ℕ) : ℝ) := by
          push_cast; nlinarith
      _ < (n : ℝ) ^ (a + c : ℝ) := hn_gt
      _ = ((P * Rc : ℕ) : ℝ) := hN_eq
  exact lt_irrefl _ hcontr

private lemma le_rectMatMulOmega_of_forall_not {a b c : ℕ} {L : ℝ} (hL : 1 ≤ L)
    (hnot : ∀ γ : ℝ, 0 ≤ γ → γ < L → ¬ RectMatMulAtRate a b c γ) :
    L ≤ rectMatMulOmega a b c := by
  by_cases hsum : a + b + c = 0
  · exfalso
    exact hnot 0 le_rfl (by linarith) (by
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      have hc : c = 0 := by omega
      subst ha hb hc
      simpa using rectMatMulAtRate_sum 0 0 0)
  · have hS : (0 : ℝ) < (a + b + c : ℝ) := by
      have : 0 < a + b + c := Nat.pos_of_ne_zero hsum
      exact_mod_cast this
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set γ := max 0 (L - ε / 2)
    have h0 : 0 ≤ γ := le_max_left _ _
    have hlt : γ < L := max_lt (by linarith) (by linarith)
    have hnot_div : ¬ RectMatMulAtRate a b c ((a + b + c : ℝ) * (γ / (a + b + c : ℝ))) := by
      rw [mul_div_cancel₀ _ hS.ne']
      exact hnot γ h0 hlt
    have hle_exp : γ / (a + b + c : ℝ) ≤
        rateExponent (fun δ ↦ RectMatMulAtRate a b c ((a + b + c : ℝ) * δ)) :=
      le_rateExponent
        (fun δ₁ δ₂ hle h₁ ↦ h₁.mono (mul_le_mul_of_nonneg_left hle hS.le))
        (by simpa using rectMatMulAtRate_sum a b c)
        hnot_div
    have hγ_le : γ ≤ rectMatMulOmega a b c := by
      unfold rectMatMulOmega
      calc γ = (a + b + c : ℝ) * (γ / (a + b + c : ℝ)) := (mul_div_cancel₀ _ hS.ne').symm
        _ ≤ (a + b + c : ℝ) *
              rateExponent (fun δ ↦ RectMatMulAtRate a b c ((a + b + c : ℝ) * δ)) :=
            mul_le_mul_of_nonneg_left hle_exp hS.le
    have hsub_le : L - ε / 2 ≤ γ := le_max_right _ _
    linarith

/-- For all positive exponent triples `1 ≤ a`, `1 ≤ b`, `1 ≤ c`,
`max (a + b) (max (b + c) (a + c)) ≤ rectMatMulOmega a b c`. -/
theorem max_le_rectMatMulOmega {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    max (a + b : ℝ) (max (b + c : ℝ) (a + c : ℝ)) ≤ rectMatMulOmega a b c := by
  have hab : (a + b : ℝ) ≤ rectMatMulOmega a b c :=
    le_rectMatMulOmega_of_forall_not
      (by exact_mod_cast (by omega : 1 ≤ a + b))
      (fun _ h0 hlt ↦ not_rectMatMulAtRate_of_lt_ab hc h0 hlt)
  have hbc : (b + c : ℝ) ≤ rectMatMulOmega a b c :=
    le_rectMatMulOmega_of_forall_not
      (by exact_mod_cast (by omega : 1 ≤ b + c))
      (fun _ h0 hlt ↦ not_rectMatMulAtRate_of_lt_bc ha h0 hlt)
  have hac : (a + c : ℝ) ≤ rectMatMulOmega a b c := by
    by_cases hba : a ≤ b
    · exact le_trans (by exact_mod_cast (by omega : a + c ≤ b + c)) hbc
    · by_cases hbc_le : c ≤ b
      · exact le_trans (by exact_mod_cast (by omega : a + c ≤ a + b)) hab
      · exact le_rectMatMulOmega_of_forall_not
          (by exact_mod_cast (by omega : 1 ≤ a + c))
          (fun _ h0 hlt ↦ not_rectMatMulAtRate_of_lt_ac_strict hb (by omega) (by omega) h0 hlt)
  exact max_le hab (max_le hbc hac)

/-- Square matrix multiplication exponent bounds: `2 ≤ matMulOmega ∧ matMulOmega ≤ 3`. -/
theorem two_le_matMulOmega_and_le_three : 2 ≤ matMulOmega ∧ matMulOmega ≤ 3 := by
  unfold matMulOmega
  refine ⟨?_, ?_⟩
  · have h := max_le_rectMatMulOmega (a := 1) (b := 1) (c := 1) le_rfl le_rfl le_rfl
    norm_num at h
    exact h
  · have h := rectMatMulOmega_le_sum 1 1 1
    norm_num at h
    exact h

end Papers.arxiv_2505_17314

end
