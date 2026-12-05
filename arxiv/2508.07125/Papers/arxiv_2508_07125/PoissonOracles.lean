module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin Pechan, John Golden, Daniel
   O'Malley, "Block encoding the 3D heterogeneous Poisson equation with application to fracture
   flow", arXiv:2508.07125, https://arxiv.org/abs/2508.07125, DOI:
   https://doi.org/10.1103/mx5c-8vqk. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2508_07125.InfoExtraction
public import Papers.arxiv_2508_07125.PoissonGrid

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block-Encoding Oracles and Subroutines for the 3D Heterogeneous Poisson Matrix

Formalizes the matrix section partition, padding relations, transposition oracle `O_t`,
column oracle `O_c`, geometric 7-point stencil bijection, 5-gate `(del, in-range)` out-of-range
circuit `O_rg`, Hermitian data-loading rotation `R_X(2 arccos x) · Z`, and multi-qubit
Walsh–Hadamard transform from Section 4 and Appendix E.1–E.3 (`main.tex:587-720`) of
`arXiv:2508.07125`.

## Main definitions

* `Papers.arxiv_2508_07125.SectionInd`: the 4 matrix sections `00` (`a = b`), `01`
  (`b = a ± 1`), `10` (`b = a ± n`), and `11` (`b = a ± n²`) (`main.tex:601`).
* `Papers.arxiv_2508_07125.SparsityReg`: padded sparsity register
  `s_c = (d^{ind}, d^{val}, m^{hi})`.
* `Papers.arxiv_2508_07125.transpositionPerm`: transposition oracle `O_t` (`Section E.1`).
* `Papers.arxiv_2508_07125.columnPerm`, `oracleCol`, `oracleRow`: column oracle `O_c` and its
  row/column index maps (`Section E.2`).
* `Papers.arxiv_2508_07125.geomOutOfRange`, `fiveGateOorPerm`: geometric out-of-range
  conditions 1–4 and the 5-gate `(del, in-range)` reversible circuit (`Section E.3`).
* `Papers.arxiv_2508_07125.dataRotZ`: Hermitian unitary rotation `R_X(2 arccos x) · Z`.
* `Papers.arxiv_2508_07125.walshHadamard`, `sparsityHadamard`: multi-qubit Walsh–Hadamard
  transform on the padded sparsity register.

## Main results

* `Papers.arxiv_2508_07125.padding_relations`: `D' ≤ D < 2 D'`, `D - D' < D'`, `S = 2D ≥ 8 > 7`,
  and `M · D = N · S = 2 N D` (`main.tex:599-605`).
* `Papers.arxiv_2508_07125.relabeled_distinct_bounds`: `4 ≤ D' ≤ 4 D^{init}` for `n ≥ 2`
  (`main.tex:602`).
* `Papers.arxiv_2508_07125.inRange_row_col_bijection`: exact bijection between geometrically
  in-range triples `(d^{ind}, m^{hi}, m^{lo})` and the 7-point 3D stencil pairs `(a, b)`.
* `Papers.arxiv_2508_07125.fiveGateOorPerm_from_zero`: the 5-gate `(del, in-range)` circuit
  computes `(geomOor || padOor, geomOor)` with zero double-flips (`main.tex:689`).
* `Papers.arxiv_2508_07125.dataRotZ_isHermitian`, `dataRotZ_mul_self`,
  `dataRotZ_apply_false_false`: `R_X(2 arccos x) · Z` is Hermitian unitary with `(0, 0)` entry `x`.
-/

public section

namespace Papers.arxiv_2508_07125

open Matrix Finset

/-! ### 1. Matrix Sections (`00`, `01`, `10`, `11`) and Padding Relations -/

/-- The four sections of `G'` (`main.tex:601`):
* `diag` (`00`): `a = b`,
* `dirZ` (`01`): `b = a ± 1`,
* `dirY` (`10`): `b = a ± n`,
* `dirX` (`11`): `b = a ± n²`. -/
inductive SectionInd : Type
  | diag
  | dirZ
  | dirY
  | dirX
  deriving DecidableEq, Repr

/-- Equivalence between `SectionInd` and 2-bit indicators `Bool × Bool` (`00, 01, 10, 11`). -/
def sectionIndEquiv : SectionInd ≃ Bool × Bool where
  toFun
    | .diag => (false, false)
    | .dirZ => (false, true)
    | .dirY => (true, false)
    | .dirX => (true, true)
  invFun
    | (false, false) => .diag
    | (false, true) => .dirZ
    | (true, false) => .dirY
    | (true, true) => .dirX
  left_inv s := by cases s <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl

instance instFintypeSectionInd : Fintype SectionInd :=
  Fintype.ofEquiv (Bool × Bool) sectionIndEquiv.symm

/-- Cardinality of the 4 matrix sections `SectionInd`. -/
theorem card_sectionInd : Fintype.card SectionInd = 4 := by
  rw [Fintype.card_congr sectionIndEquiv]
  decide

/-- Padding parameters `D = 2^⌈log₂ D'⌉`, `M = 2N`, `S = 2D` satisfy `D' ≤ D < 2 D'`,
`D - D' < D'`, `S ≥ 8 > 7`, and `M · D = N · S = 2 N D` (`main.tex:599-605, 720`). -/
theorem padding_relations {N D' : ℕ} (hD' : 4 ≤ D') :
    let D := 2 ^ Nat.clog 2 D'
    let M := 2 * N
    let S := 2 * D
    D' ≤ D ∧ D < 2 * D' ∧ D - D' < D' ∧ 8 ≤ S ∧ 7 < S ∧ M * D = N * S ∧ M * D = 2 * N * D := by
  intro D M S
  have hle : D' ≤ D := Nat.le_pow_clog (by norm_num) D'
  have hlt : D < 2 * D' := by
    have hpos : 0 < Nat.clog 2 D' := Nat.clog_pos (by norm_num) (by omega)
    have hprev : 2 ^ (Nat.clog 2 D' - 1) < D' :=
      Nat.pow_pred_clog_lt_self 2 (by omega)
    have hpow : D = 2 * 2 ^ (Nat.clog 2 D' - 1) := by
      simp only [D]
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
    omega
  refine ⟨hle, hlt, by omega, by omega, by omega, ?_, ?_⟩ <;> ring

/-- Predicate testing whether a pair `(a, b)` belongs to matrix section `s`. -/
def inSection {n : ℕ} (s : SectionInd) (a b : Fin (n ^ 3)) : Prop :=
  let p := (gridEquiv n).symm a
  let q := (gridEquiv n).symm b
  match s with
  | .diag => a = b
  | .dirZ =>
      p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ (p.2.2.val + 1 = q.2.2.val ∨ q.2.2.val + 1 = p.2.2.val)
  | .dirY =>
      p.1 = q.1 ∧ (p.2.1.val + 1 = q.2.1.val ∨ q.2.1.val + 1 = p.2.1.val) ∧ p.2.2 = q.2.2
  | .dirX =>
      (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val) ∧ p.2.1 = q.2.1 ∧ p.2.2 = q.2.2

/-- Distinct nonzero entries of `G'` occurring inside section `s`. -/
noncomputable def sectionValues {n : ℕ} (P : Poisson3DParams n) (s : SectionInd) : Finset ℝ := by
  classical
  exact (((Finset.univ ×ˢ Finset.univ).filter fun ab : Fin (n ^ 3) × Fin (n ^ 3) ↦
    inSection s ab.1 ab.2).image fun ab ↦ normalizedPoissonMatrix P ab.1 ab.2).filter (· ≠ 0)

/-- Membership characterization for `sectionValues`. -/
theorem mem_sectionValues {n : ℕ} {P : Poisson3DParams n} {s : SectionInd} {x : ℝ} :
    x ∈ sectionValues P s ↔
      (∃ a b : Fin (n ^ 3), inSection s a b ∧ normalizedPoissonMatrix P a b = x) ∧ x ≠ 0 := by
  classical
  simp only [sectionValues, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Finset.mem_univ, and_self, true_and, Prod.exists]

/-- **Appendix E Relabeling Bound (`main.tex:602`)**: for `n ≥ 2`, the relabeled count
`D' = ∑_s |sectionValues P s|` satisfies `4 ≤ D' ≤ 4 · D^{init}`. -/
theorem relabeled_distinct_bounds {n : ℕ} (P : Poisson3DParams n) (hn : 2 ≤ n) :
    4 ≤ (∑ s : SectionInd, (sectionValues P s).card) ∧
      (∑ s : SectionInd, (sectionValues P s).card) ≤
        4 * (distinctNonzeroEntries (normalizedPoissonMatrix P)).card := by
  classical
  have hn0 : 0 < n := by omega
  have hscale_pos : 0 < P.aMax * (n : ℝ) ^ 2 := by
    have h1 := P.aMax_pos hn0
    have h2 : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    positivity
  have hinv_pos : 0 < (P.aMax * (n : ℝ) ^ 2)⁻¹ := inv_pos.mpr hscale_pos
  have hsub : ∀ s : SectionInd,
      sectionValues P s ⊆ distinctNonzeroEntries (normalizedPoissonMatrix P) := by
    intro s x hx
    rw [mem_sectionValues] at hx
    rw [mem_distinctNonzeroEntries]
    rcases hx with ⟨⟨a, b, _, rfl⟩, hne⟩
    exact ⟨⟨a, b, rfl⟩, hne⟩
  have hupper : ∑ s : SectionInd, (sectionValues P s).card ≤
      4 * (distinctNonzeroEntries (normalizedPoissonMatrix P)).card := by
    calc
      ∑ s : SectionInd, (sectionValues P s).card
        ≤ ∑ _s : SectionInd, (distinctNonzeroEntries (normalizedPoissonMatrix P)).card :=
          Finset.sum_le_sum fun s _ ↦ Finset.card_le_card (hsub s)
      _ = Fintype.card SectionInd *
            (distinctNonzeroEntries (normalizedPoissonMatrix P)).card := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = 4 * (distinctNonzeroEntries (normalizedPoissonMatrix P)).card := by
          rw [card_sectionInd]
  have hnonempty : ∀ s : SectionInd, 1 ≤ (sectionValues P s).card := by
    intro s
    apply Finset.one_le_card.mpr
    let z0 : Fin n := ⟨0, by omega⟩
    let z1 : Fin n := ⟨1, by omega⟩
    let p000 : Fin n × Fin n × Fin n := (z0, z0, z0)
    let a000 := gridEquiv n p000
    have hdx_pos : 0 < P.invDxSq := P.invDxSq_pos hn0
    cases s with
    | diag =>
      refine ⟨normalizedPoissonMatrix P a000 a000, mem_sectionValues.mpr ⟨⟨a000, a000, rfl, rfl⟩,
        ?_⟩⟩
      rw [normalizedPoissonMatrix_apply, poissonMatrix_diag]
      have hge := P.kFace_ge_kMin_all ((gridEquiv n).symm a000)
      have hkpos := P.hkMin_pos
      exact ne_of_gt (mul_pos hinv_pos (mul_pos (by linarith) hdx_pos))
    | dirZ =>
      let b := gridEquiv n (z0, z0, z1)
      have hin : inSection .dirZ a000 b := by
        simp [inSection, a000, b, p000, z0, z1]
      have hadj : GridAdj ((gridEquiv n).symm a000) ((gridEquiv n).symm b) :=
        Or.inr (Or.inr hin)
      refine ⟨normalizedPoissonMatrix P a000 b, mem_sectionValues.mpr ⟨⟨a000, b, hin, rfl⟩, ?_⟩⟩
      rw [normalizedPoissonMatrix_apply, poissonMatrix_offDiag_of_adj P hadj]
      have hkpos : 0 < P.kFace ((gridEquiv n).symm a000) ((gridEquiv n).symm b) :=
        lt_of_lt_of_le P.hkMin_pos (P.kFace_ge _ _)
      exact ne_of_lt
        (mul_neg_of_pos_of_neg hinv_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hkpos) hdx_pos))
    | dirY =>
      let b := gridEquiv n (z0, z1, z0)
      have hin : inSection .dirY a000 b := by
        simp [inSection, a000, b, p000, z0, z1]
      have hadj : GridAdj ((gridEquiv n).symm a000) ((gridEquiv n).symm b) :=
        Or.inr (Or.inl hin)
      refine ⟨normalizedPoissonMatrix P a000 b, mem_sectionValues.mpr ⟨⟨a000, b, hin, rfl⟩, ?_⟩⟩
      rw [normalizedPoissonMatrix_apply, poissonMatrix_offDiag_of_adj P hadj]
      have hkpos : 0 < P.kFace ((gridEquiv n).symm a000) ((gridEquiv n).symm b) :=
        lt_of_lt_of_le P.hkMin_pos (P.kFace_ge _ _)
      exact ne_of_lt
        (mul_neg_of_pos_of_neg hinv_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hkpos) hdx_pos))
    | dirX =>
      let b := gridEquiv n (z1, z0, z0)
      have hin : inSection .dirX a000 b := by
        simp [inSection, a000, b, p000, z0, z1]
      have hadj : GridAdj ((gridEquiv n).symm a000) ((gridEquiv n).symm b) :=
        Or.inl hin
      refine ⟨normalizedPoissonMatrix P a000 b, mem_sectionValues.mpr ⟨⟨a000, b, hin, rfl⟩, ?_⟩⟩
      rw [normalizedPoissonMatrix_apply, poissonMatrix_offDiag_of_adj P hadj]
      have hkpos : 0 < P.kFace ((gridEquiv n).symm a000) ((gridEquiv n).symm b) :=
        lt_of_lt_of_le P.hkMin_pos (P.kFace_ge _ _)
      exact ne_of_lt
        (mul_neg_of_pos_of_neg hinv_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hkpos) hdx_pos))
  have hlower : 4 ≤ ∑ s : SectionInd, (sectionValues P s).card := by
    calc
      4 = Fintype.card SectionInd := card_sectionInd.symm
      _ = ∑ _s : SectionInd, 1 := by simp
      _ ≤ ∑ s : SectionInd, (sectionValues P s).card := Finset.sum_le_sum fun s _ ↦ hnonempty s
  exact ⟨hlower, hupper⟩

/-! ### 2. Transposition Oracle `O_t`, Column Oracle `O_c`, and 7-Point Stencil Bijection -/

/-- Register type for the padded sparsity index `s_c = d^{ind} ‖ d^{val} ‖ m^{hi}`
(`main.tex:679`), of cardinality `S = 2D = 8 · 2^{qVal}`. -/
abbrev SparsityReg (qVal : ℕ) : Type := SectionInd × Fin (2 ^ qVal) × Bool

/-- Cardinality of `SparsityReg qVal`: `2 * (4 * 2^{qVal}) = 2D`. -/
theorem card_sparsityReg (qVal : ℕ) :
    Fintype.card (SparsityReg qVal) = 2 * (4 * 2 ^ qVal) := by
  simp only [SparsityReg, Fintype.card_prod, card_sectionInd, Fintype.card_fin, Fintype.card_bool]
  ring

/-- **Transposition oracle `O_t` (`Section E.1`, `main.tex:616-620`)**: leaves `m^{hi}` fixed on
section `00` (`diag`) and flips `m^{hi}` on off-diagonal sections `01, 10, 11`. -/
def transpositionPerm {n qVal : ℕ} (x : SparsityReg qVal × Fin (n ^ 3)) :
    SparsityReg qVal × Fin (n ^ 3) :=
  match x.1.1 with
  | .diag => x
  | _ => ((x.1.1, x.1.2.1, !x.1.2.2), x.2)

/-- `O_t` is an involution (`O_t ∘ O_t = id`). -/
theorem transpositionPerm_involutive {n qVal : ℕ} :
    Function.Involutive (@transpositionPerm n qVal) := by
  rintro ⟨⟨s, v, mhi⟩, mlo⟩
  cases s <;> simp [transpositionPerm]

/-- `O_t` preserves the section indicator `d^{ind}` and value index `d^{val}`. -/
theorem transpositionPerm_section_val {n qVal : ℕ} (x : SparsityReg qVal × Fin (n ^ 3)) :
    (transpositionPerm x).1.1 = x.1.1 ∧ (transpositionPerm x).1.2.1 = x.1.2.1 := by
  rcases x with ⟨⟨s, v, mhi⟩, mlo⟩
  cases s <;> simp [transpositionPerm]

/-- Equivalence of the 3-gate controlled-NOT circuit (`main.tex:633-639`) with `O_t`. -/
theorem transpositionPerm_eq_three_ccnot {n qVal : ℕ} (x : SparsityReg qVal × Fin (n ^ 3)) :
    let flipIf (t : SectionInd) (y : SparsityReg qVal × Fin (n ^ 3)) :
        SparsityReg qVal × Fin (n ^ 3) :=
      if y.1.1 = t then ((y.1.1, y.1.2.1, !y.1.2.2), y.2) else y
    flipIf .dirX (flipIf .dirY (flipIf .dirZ x)) = transpositionPerm x := by
  rcases x with ⟨⟨s, v, mhi⟩, mlo⟩
  cases s <;> rfl

/-- Modular subtraction `a - δ (mod N)` on `Fin N` (`main.tex:677`). -/
def subMod {N : ℕ} (a : Fin N) (δ : ℕ) : Fin N :=
  ⟨(a.val + (N - δ % N)) % N, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

/-- Modular addition `a + δ (mod N)` on `Fin N`. -/
def addMod {N : ℕ} (a : Fin N) (δ : ℕ) : Fin N :=
  ⟨(a.val + δ) % N, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

/-- `addMod` is a left inverse to `subMod`. -/
theorem addMod_subMod {N : ℕ} (a : Fin N) (δ : ℕ) : addMod (subMod a δ) δ = a := by
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  have hlt : δ % N < N := Nat.mod_lt δ hN
  apply Fin.ext
  change ((a.val + (N - δ % N)) % N + δ) % N = a.val
  rw [Nat.mod_add_mod]
  have hdiv := Nat.div_add_mod δ N
  have hrew : a.val + (N - δ % N) + δ = a.val + N * (δ / N + 1) := by
    rw [mul_add, mul_one]; omega
  rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]

/-- `subMod` is a left inverse to `addMod`. -/
theorem subMod_addMod {N : ℕ} (a : Fin N) (δ : ℕ) : subMod (addMod a δ) δ = a := by
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  have hlt : δ % N < N := Nat.mod_lt δ hN
  apply Fin.ext
  change ((a.val + δ) % N + (N - δ % N)) % N = a.val
  rw [Nat.mod_add_mod]
  have hdiv := Nat.div_add_mod δ N
  have hrew : a.val + δ + (N - δ % N) = a.val + N * (δ / N + 1) := by
    rw [mul_add, mul_one]; omega
  rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]

/-- Modular subtraction by `0` is the identity. -/
private lemma subMod_zero {N : ℕ} (a : Fin N) : subMod a 0 = a := by
  apply Fin.ext
  simp [subMod, Nat.mod_eq_of_lt a.isLt]

/-- Shift subtracted from `m^{lo}` by the column oracle `O_c`
(`Section E.2`, `main.tex:648-654`). -/
def columnShift (n : ℕ) (dInd : SectionInd) (mHi : Bool) : ℕ :=
  if mHi then 0
  else match dInd with
  | .diag => 0
  | .dirZ => 1
  | .dirY => n
  | .dirX => n ^ 2

/-- **Column oracle `O_c` (`Section E.2`, `main.tex:647-679`)**: preserves the sparsity register
`s_c = (d^{ind}, d^{val}, m^{hi})` and updates `m^{lo}` to `j = m^{lo} - shift (mod N)`. -/
def columnPerm {n qVal : ℕ} (x : SparsityReg qVal × Fin (n ^ 3)) :
    SparsityReg qVal × Fin (n ^ 3) :=
  (x.1, subMod x.2 (columnShift n x.1.1 x.1.2.2))

/-- Inverse column oracle `O_c†`: adds the controlled shift back modulo `N`. -/
def columnPermInv {n qVal : ℕ} (x : SparsityReg qVal × Fin (n ^ 3)) :
    SparsityReg qVal × Fin (n ^ 3) :=
  (x.1, addMod x.2 (columnShift n x.1.1 x.1.2.2))

/-- `O_c` as a bijection (`Equiv.Perm`) on the `(s, j)` register. -/
def columnPermEquiv (n qVal : ℕ) : Equiv.Perm (SparsityReg qVal × Fin (n ^ 3)) where
  toFun := columnPerm
  invFun := columnPermInv
  left_inv x := Prod.ext rfl (addMod_subMod x.2 _)
  right_inv x := Prod.ext rfl (subMod_addMod x.2 _)

/-- `columnPermInv` is a left inverse to `columnPerm`. -/
theorem columnPermInv_columnPerm {n qVal : ℕ} (x : SparsityReg qVal × Fin (n ^ 3)) :
    columnPermInv (columnPerm x) = x :=
  (columnPermEquiv n qVal).left_inv x

/-- `columnPerm` is a left inverse to `columnPermInv`. -/
theorem columnPerm_columnPermInv {n qVal : ℕ} (x : SparsityReg qVal × Fin (n ^ 3)) :
    columnPerm (columnPermInv x) = x :=
  (columnPermEquiv n qVal).right_inv x

/-- Column index `j(d, m)` output by `O_c` (`main.tex:599, 648`). -/
def oracleCol {n qVal : ℕ} (x : SparsityReg qVal × Fin (n ^ 3)) : Fin (n ^ 3) :=
  (columnPerm x).2

/-- Row index `i(d, m)` output by `O_c ∘ O_t` (`main.tex:599, 721`). -/
def oracleRow {n qVal : ℕ} (x : SparsityReg qVal × Fin (n ^ 3)) : Fin (n ^ 3) :=
  (columnPerm (transpositionPerm x)).2

/-- `oracleCol` extracts the grid coordinate of `columnPerm`. -/
theorem oracleCol_eq {n qVal : ℕ} (x : SparsityReg qVal × Fin (n ^ 3)) :
    oracleCol x = (columnPerm x).2 := by
  rfl

/-- Transposing the register swaps `oracleRow` and `oracleCol`. -/
theorem oracleRow_transposition {n qVal : ℕ} (x : SparsityReg qVal × Fin (n ^ 3)) :
    oracleRow (transpositionPerm x) = oracleCol x := by
  unfold oracleRow oracleCol
  rw [transpositionPerm_involutive]

/-- Transposing the register sends `oracleCol` to `oracleRow`. -/
theorem oracleCol_transposition {n qVal : ℕ} (x : SparsityReg qVal × Fin (n ^ 3)) :
    oracleCol (transpositionPerm x) = oracleRow x := by
  rfl

/-- `oracleRow` depends only on `(d^{ind}, m^{hi}, m^{lo})`, not on `d^{val}`. -/
theorem oracleRow_congr_val {n qVal₁ qVal₂ : ℕ} (s : SectionInd) (v₁ : Fin (2 ^ qVal₁))
    (v₂ : Fin (2 ^ qVal₂)) (mHi : Bool) (mLo : Fin (n ^ 3)) :
    oracleRow ((s, v₁, mHi), mLo) = oracleRow ((s, v₂, mHi), mLo) := by
  cases s <;> rfl

/-- `oracleCol` depends only on `(d^{ind}, m^{hi}, m^{lo})`, not on `d^{val}`. -/
theorem oracleCol_congr_val {n qVal₁ qVal₂ : ℕ} (s : SectionInd) (v₁ : Fin (2 ^ qVal₁))
    (v₂ : Fin (2 ^ qVal₂)) (mHi : Bool) (mLo : Fin (n ^ 3)) :
    oracleCol ((s, v₁, mHi), mLo) = oracleCol ((s, v₂, mHi), mLo) := by
  cases s <;> rfl

/-- Geometric out-of-range conditions 1–4 (`Section E.3`, `main.tex:683-686`):
1. `d^{ind} = 00` and `m^{hi} = 1`,
2. `d^{ind} = 01` and `m^{lo} ≡ 0 (mod n)`,
3. `d^{ind} = 10` and `⌊(m^{lo} mod n²) / n⌋ = 0`,
4. `d^{ind} = 11` and `m^{lo} < n²`. -/
def geomOutOfRange {n : ℕ} (dInd : SectionInd) (mHi : Bool) (mLo : Fin (n ^ 3)) : Bool :=
  match dInd with
  | .diag => mHi
  | .dirZ => decide (mLo.val % n = 0)
  | .dirY => decide ((mLo.val % n ^ 2) / n = 0)
  | .dirX => decide (mLo.val < n ^ 2)

/-- Equivalence of geometric out-of-range conditions 1–4 with the `(N_c, N_b, N_a)` coordinate
zero checks (`main.tex:690-715`). -/
theorem geomOutOfRange_eq_coord_zero {n : ℕ} (dInd : SectionInd) (mHi : Bool)
    (mLo : Fin (n ^ 3)) :
    geomOutOfRange dInd mHi mLo =
      match dInd with
      | .diag => mHi
      | .dirZ => decide (((gridEquiv n).symm mLo).2.2.val = 0)
      | .dirY => decide (((gridEquiv n).symm mLo).2.1.val = 0)
      | .dirX => decide (((gridEquiv n).symm mLo).1.val = 0) := by
  have hn : 0 < n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst hn0; exact Fin.elim0 mLo
  cases dInd with
  | diag => rfl
  | dirZ =>
    simp only [geomOutOfRange, gridEquiv_symm_apply_snd_snd_val]
  | dirY =>
    simp only [geomOutOfRange, gridEquiv_symm_apply_snd_fst_val]
    congr 1
    have heq : (mLo.val % n ^ 2) / n = (mLo.val / n) % n := by
      rw [sq, Nat.mod_mul_left_div_self]
    rw [heq]
  | dirX =>
    simp only [geomOutOfRange, gridEquiv_symm_apply_fst_val]
    congr 1
    have hsq : 0 < n ^ 2 := by positivity
    rw [Nat.div_eq_zero_iff]
    simp only [Nat.ne_of_gt hsq, false_or]

/-- Geometric out-of-range status is invariant under `O_t`. -/
theorem geomOutOfRange_transposition {n qVal : ℕ} (x : SparsityReg qVal × Fin (n ^ 3)) :
    geomOutOfRange (transpositionPerm x).1.1 (transpositionPerm x).1.2.2 (transpositionPerm x).2 =
      geomOutOfRange x.1.1 x.1.2.2 x.2 := by
  rcases x with ⟨⟨s, v, mhi⟩, mlo⟩
  cases s <;> rfl

/-- Helper: subtracting `δ ≤ a.val` modulo `N` is exact natural subtraction `a.val - δ`. -/
private lemma subMod_val_of_le {N : ℕ} (a : Fin N) {δ : ℕ} (hδ : δ ≤ a.val) :
    (subMod a δ).val = a.val - δ := by
  have hlt : δ < N := lt_of_le_of_lt hδ a.isLt
  simp only [subMod]
  rw [Nat.mod_eq_of_lt hlt,
    show a.val + (N - δ) = (a.val - δ) + N by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- On geometrically in-range triples `(s, mhi, mlo)`, `(oracleRow, oracleCol)` yields the exact
7-point stencil coordinates of `G'` (`main.tex:615-686`). -/
theorem inRange_row_col_coords {n qVal : ℕ} {s : SectionInd} {v : Fin (2 ^ qVal)} {mhi : Bool}
    {mlo : Fin (n ^ 3)} (hin : geomOutOfRange s mhi mlo = false) :
    let p := (gridEquiv n).symm mlo
    let x : SparsityReg qVal × Fin (n ^ 3) := ((s, v, mhi), mlo)
    match s with
    | .diag =>
      mhi = false ∧ oracleRow x = mlo ∧ oracleCol x = mlo
    | .dirZ =>
      0 < p.2.2.val ∧
        let prev := gridEquiv n (p.1, p.2.1, ⟨p.2.2.val - 1, by omega⟩)
        (mhi = false → oracleRow x = mlo ∧ oracleCol x = prev) ∧
        (mhi = true → oracleRow x = prev ∧ oracleCol x = mlo)
    | .dirY =>
      0 < p.2.1.val ∧
        let prev := gridEquiv n (p.1, ⟨p.2.1.val - 1, by omega⟩, p.2.2)
        (mhi = false → oracleRow x = mlo ∧ oracleCol x = prev) ∧
        (mhi = true → oracleRow x = prev ∧ oracleCol x = mlo)
    | .dirX =>
      0 < p.1.val ∧
        let prev := gridEquiv n (⟨p.1.val - 1, by omega⟩, p.2.1, p.2.2)
        (mhi = false → oracleRow x = mlo ∧ oracleCol x = prev) ∧
        (mhi = true → oracleRow x = prev ∧ oracleCol x = mlo) := by
  rw [geomOutOfRange_eq_coord_zero] at hin
  have hmlo_eq : mlo.val = ((gridEquiv n).symm mlo).2.2.val +
      ((gridEquiv n).symm mlo).2.1.val * n + ((gridEquiv n).symm mlo).1.val * n ^ 2 := by
    have h := congrArg Fin.val ((gridEquiv n).apply_symm_apply mlo)
    rw [gridEquiv_apply_val] at h
    exact h.symm
  cases s with
  | diag =>
    dsimp only at hin ⊢
    refine ⟨hin, ?_, ?_⟩
    · simp [oracleRow, columnPerm, transpositionPerm, columnShift, hin, subMod_zero]
    · simp [oracleCol, columnPerm, columnShift, hin, subMod_zero]
  | dirZ =>
    dsimp only at hin ⊢
    rw [decide_eq_false_iff_not] at hin
    have hpos : 0 < ((gridEquiv n).symm mlo).2.2.val := Nat.pos_of_ne_zero hin
    have hprev_eq : subMod mlo 1 =
        gridEquiv n (((gridEquiv n).symm mlo).1, ((gridEquiv n).symm mlo).2.1,
          ⟨((gridEquiv n).symm mlo).2.2.val - 1, by omega⟩) := by
      apply Fin.ext
      rw [subMod_val_of_le mlo (by omega), gridEquiv_apply_val]
      dsimp only; omega
    refine ⟨hpos, fun hm ↦ ?_, fun hm ↦ ?_⟩
    · refine ⟨by simp [oracleRow, columnPerm, transpositionPerm, columnShift, hm, subMod_zero],
        by simpa [oracleCol, columnPerm, columnShift, hm] using hprev_eq⟩
    · refine ⟨by simpa [oracleRow, columnPerm, transpositionPerm, columnShift, hm] using hprev_eq,
        by simp [oracleCol, columnPerm, columnShift, hm, subMod_zero]⟩
  | dirY =>
    dsimp only at hin ⊢
    rw [decide_eq_false_iff_not] at hin
    have hpos : 0 < ((gridEquiv n).symm mlo).2.1.val := Nat.pos_of_ne_zero hin
    have hprev_eq : subMod mlo n =
        gridEquiv n (((gridEquiv n).symm mlo).1,
          ⟨((gridEquiv n).symm mlo).2.1.val - 1, by omega⟩, ((gridEquiv n).symm mlo).2.2) := by
      apply Fin.ext
      have hge : n ≤ mlo.val := by
        have h1 : 1 * n ≤ ((gridEquiv n).symm mlo).2.1.val * n := Nat.mul_le_mul_right n hpos
        omega
      rw [subMod_val_of_le mlo hge, gridEquiv_apply_val]
      dsimp only
      have hsub : (((gridEquiv n).symm mlo).2.1.val - 1) * n + n =
          ((gridEquiv n).symm mlo).2.1.val * n := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by
          have : 1 * n ≤ ((gridEquiv n).symm mlo).2.1.val * n := Nat.mul_le_mul_right n hpos
          omega)]
      omega
    refine ⟨hpos, fun hm ↦ ?_, fun hm ↦ ?_⟩
    · refine ⟨by simp [oracleRow, columnPerm, transpositionPerm, columnShift, hm, subMod_zero],
        by simpa [oracleCol, columnPerm, columnShift, hm] using hprev_eq⟩
    · refine ⟨by simpa [oracleRow, columnPerm, transpositionPerm, columnShift, hm] using hprev_eq,
        by simp [oracleCol, columnPerm, columnShift, hm, subMod_zero]⟩
  | dirX =>
    dsimp only at hin ⊢
    rw [decide_eq_false_iff_not] at hin
    have hpos : 0 < ((gridEquiv n).symm mlo).1.val := Nat.pos_of_ne_zero hin
    have hprev_eq : subMod mlo (n ^ 2) =
        gridEquiv n (⟨((gridEquiv n).symm mlo).1.val - 1, by omega⟩,
          ((gridEquiv n).symm mlo).2.1, ((gridEquiv n).symm mlo).2.2) := by
      apply Fin.ext
      have hge : n ^ 2 ≤ mlo.val := by
        have h1 : 1 * n ^ 2 ≤ ((gridEquiv n).symm mlo).1.val * n ^ 2 :=
          Nat.mul_le_mul_right (n ^ 2) hpos
        omega
      rw [subMod_val_of_le mlo hge, gridEquiv_apply_val]
      dsimp only
      have hsub : (((gridEquiv n).symm mlo).1.val - 1) * n ^ 2 + n ^ 2 =
          ((gridEquiv n).symm mlo).1.val * n ^ 2 := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by
          have : 1 * n ^ 2 ≤ ((gridEquiv n).symm mlo).1.val * n ^ 2 :=
            Nat.mul_le_mul_right (n ^ 2) hpos
          omega)]
      omega
    refine ⟨hpos, fun hm ↦ ?_, fun hm ↦ ?_⟩
    · refine ⟨by simp [oracleRow, columnPerm, transpositionPerm, columnShift, hm, subMod_zero],
        by simpa [oracleCol, columnPerm, columnShift, hm] using hprev_eq⟩
    · refine ⟨by simpa [oracleRow, columnPerm, transpositionPerm, columnShift, hm] using hprev_eq,
        by simp [oracleCol, columnPerm, columnShift, hm, subMod_zero]⟩

/-- Any geometrically in-range state `x` produces a pair `(oracleRow x, oracleCol x)` lying in
section `x.1.1`. -/
theorem inSection_of_inRange {n qVal : ℕ} {x : SparsityReg qVal × Fin (n ^ 3)}
    (hin : geomOutOfRange x.1.1 x.1.2.2 x.2 = false) :
    inSection x.1.1 (oracleRow x) (oracleCol x) := by
  rcases x with ⟨⟨s, v, h⟩, m⟩
  have hrc := inRange_row_col_coords (v := v) hin
  cases s with
  | diag =>
    rcases hrc with ⟨_, h1, h2⟩
    exact h1.trans h2.symm
  | dirZ =>
    rcases hrc with ⟨hpos, hf, ht⟩
    cases h
    · rcases hf rfl with ⟨h1, h2⟩
      dsimp only at hpos h1 h2 ⊢
      rw [h1, h2]
      unfold inSection
      dsimp only
      rw [Equiv.symm_apply_apply]
      exact ⟨rfl, rfl, Or.inr (by dsimp only; omega)⟩
    · rcases ht rfl with ⟨h1, h2⟩
      dsimp only at hpos h1 h2 ⊢
      rw [h1, h2]
      unfold inSection
      dsimp only
      rw [Equiv.symm_apply_apply]
      exact ⟨rfl, rfl, Or.inl (by dsimp only; omega)⟩
  | dirY =>
    rcases hrc with ⟨hpos, hf, ht⟩
    cases h
    · rcases hf rfl with ⟨h1, h2⟩
      dsimp only at hpos h1 h2 ⊢
      rw [h1, h2]
      unfold inSection
      dsimp only
      rw [Equiv.symm_apply_apply]
      exact ⟨rfl, Or.inr (by dsimp only; omega), rfl⟩
    · rcases ht rfl with ⟨h1, h2⟩
      dsimp only at hpos h1 h2 ⊢
      rw [h1, h2]
      unfold inSection
      dsimp only
      rw [Equiv.symm_apply_apply]
      exact ⟨rfl, Or.inl (by dsimp only; omega), rfl⟩
  | dirX =>
    rcases hrc with ⟨hpos, hf, ht⟩
    cases h
    · rcases hf rfl with ⟨h1, h2⟩
      dsimp only at hpos h1 h2 ⊢
      rw [h1, h2]
      unfold inSection
      dsimp only
      rw [Equiv.symm_apply_apply]
      exact ⟨Or.inr (by dsimp only; omega), rfl, rfl⟩
    · rcases ht rfl with ⟨h1, h2⟩
      dsimp only at hpos h1 h2 ⊢
      rw [h1, h2]
      unfold inSection
      dsimp only
      rw [Equiv.symm_apply_apply]
      exact ⟨Or.inl (by dsimp only; omega), rfl, rfl⟩

/-- Any geometrically in-range state `x` maps `(oracleRow x, oracleCol x)` into the 7-point
3D stencil (`a = b ∨ GridAdj`). -/
theorem inRange_implies_stencil {n qVal : ℕ} {x : SparsityReg qVal × Fin (n ^ 3)}
    (hin : geomOutOfRange x.1.1 x.1.2.2 x.2 = false) :
    oracleRow x = oracleCol x ∨
      GridAdj ((gridEquiv n).symm (oracleRow x)) ((gridEquiv n).symm (oracleCol x)) := by
  have hsec := inSection_of_inRange hin
  cases hs : x.1.1 <;> rw [hs] at hsec
  · exact Or.inl hsec
  · exact Or.inr (Or.inr (Or.inr hsec))
  · exact Or.inr (Or.inr (Or.inl hsec))
  · exact Or.inr (Or.inl hsec)

/-- Off-diagonal in-range states produce distinct row and column indices. -/
theorem inRange_row_ne_col_of_ne_diag {n qVal : ℕ} {x : SparsityReg qVal × Fin (n ^ 3)}
    (hin : geomOutOfRange x.1.1 x.1.2.2 x.2 = false) (hne : x.1.1 ≠ .diag) :
    oracleRow x ≠ oracleCol x := by
  have hsec := inSection_of_inRange hin
  cases hs : x.1.1
  · exact (hne hs).elim
  · rw [hs] at hsec
    intro heq
    have h := congrArg (fun t ↦ ((gridEquiv n).symm t).2.2.val) heq
    rcases hsec with ⟨_, _, h1 | h1⟩ <;> omega
  · rw [hs] at hsec
    intro heq
    have h := congrArg (fun t ↦ ((gridEquiv n).symm t).2.1.val) heq
    rcases hsec with ⟨_, h1 | h1, _⟩ <;> omega
  · rw [hs] at hsec
    intro heq
    have h := congrArg (fun t ↦ ((gridEquiv n).symm t).1.val) heq
    rcases hsec with ⟨h1 | h1, _, _⟩ <;> omega

/-- **Exact 7-Point Stencil Bijection**: a pair `(a, b)` lies in the 7-point 3D stencil
(`a = b ∨ GridAdj`) iff there is a unique geometrically in-range triple `(s, mhi, mlo)`
mapped to `(a, b)` by `(oracleRow, oracleCol)`. -/
theorem inRange_row_col_bijection {n : ℕ} (a b : Fin (n ^ 3)) :
    (a = b ∨ GridAdj ((gridEquiv n).symm a) ((gridEquiv n).symm b)) ↔
      ∃! t : SectionInd × Bool × Fin (n ^ 3),
        geomOutOfRange t.1 t.2.1 t.2.2 = false ∧
        oracleRow (qVal := 0) ((t.1, 0, t.2.1), t.2.2) = a ∧
        oracleCol (qVal := 0) ((t.1, 0, t.2.1), t.2.2) = b := by
  have huniq : ∀ (t₁ t₂ : SectionInd × Bool × Fin (n ^ 3)),
      geomOutOfRange t₁.1 t₁.2.1 t₁.2.2 = false →
      geomOutOfRange t₂.1 t₂.2.1 t₂.2.2 = false →
      oracleRow (qVal := 0) ((t₁.1, 0, t₁.2.1), t₁.2.2) =
        oracleRow (qVal := 0) ((t₂.1, 0, t₂.2.1), t₂.2.2) →
      oracleCol (qVal := 0) ((t₁.1, 0, t₁.2.1), t₁.2.2) =
        oracleCol (qVal := 0) ((t₂.1, 0, t₂.2.1), t₂.2.2) →
      t₁ = t₂ := by
    rintro ⟨s₁, h₁, m₁⟩ ⟨s₂, h₂, m₂⟩ hin₁ hin₂ hr hc
    have hchar : ∀ (s : SectionInd) (h : Bool) (m : Fin (n ^ 3))
        (hin : geomOutOfRange s h m = false),
        let r := (gridEquiv n).symm (oracleRow (qVal := 0) ((s, 0, h), m))
        let c := (gridEquiv n).symm (oracleCol (qVal := 0) ((s, 0, h), m))
        (match s with
         | .diag => r.1.val = c.1.val ∧ r.2.1.val = c.2.1.val ∧ r.2.2.val = c.2.2.val ∧
             h = false ∧ m = oracleRow (qVal := 0) ((s, 0, h), m)
         | .dirZ => r.1.val = c.1.val ∧ r.2.1.val = c.2.1.val ∧
             (if h then r.2.2.val + 1 = c.2.2.val ∧ m = oracleCol (qVal := 0) ((s, 0, h), m)
              else c.2.2.val + 1 = r.2.2.val ∧ m = oracleRow (qVal := 0) ((s, 0, h), m))
         | .dirY => r.1.val = c.1.val ∧ r.2.2.val = c.2.2.val ∧
             (if h then r.2.1.val + 1 = c.2.1.val ∧ m = oracleCol (qVal := 0) ((s, 0, h), m)
              else c.2.1.val + 1 = r.2.1.val ∧ m = oracleRow (qVal := 0) ((s, 0, h), m))
         | .dirX => r.2.1.val = c.2.1.val ∧ r.2.2.val = c.2.2.val ∧
             (if h then r.1.val + 1 = c.1.val ∧ m = oracleCol (qVal := 0) ((s, 0, h), m)
              else c.1.val + 1 = r.1.val ∧ m = oracleRow (qVal := 0) ((s, 0, h), m))) := by
      intro s h m hin
      have hrc := inRange_row_col_coords (qVal := 0) (v := 0) hin
      cases s with
      | diag =>
        rcases hrc with ⟨hm, hrow, hcol⟩
        refine ⟨?_, ?_, ?_, hm, hrow.symm⟩ <;> rw [hrow, hcol]
      | dirZ =>
        rcases hrc with ⟨hpos, hf, ht⟩
        cases h with
        | false =>
          rcases hf rfl with ⟨hrow, hcol⟩
          dsimp only
          rw [hrow, hcol, Equiv.symm_apply_apply]
          exact ⟨rfl, rfl, by dsimp only; omega, rfl⟩
        | true =>
          rcases ht rfl with ⟨hrow, hcol⟩
          dsimp only
          rw [hrow, hcol, Equiv.symm_apply_apply]
          exact ⟨rfl, rfl, by dsimp only; omega, rfl⟩
      | dirY =>
        rcases hrc with ⟨hpos, hf, ht⟩
        cases h with
        | false =>
          rcases hf rfl with ⟨hrow, hcol⟩
          dsimp only
          rw [hrow, hcol, Equiv.symm_apply_apply]
          exact ⟨rfl, rfl, by dsimp only; omega, rfl⟩
        | true =>
          rcases ht rfl with ⟨hrow, hcol⟩
          dsimp only
          rw [hrow, hcol, Equiv.symm_apply_apply]
          exact ⟨rfl, rfl, by dsimp only; omega, rfl⟩
      | dirX =>
        rcases hrc with ⟨hpos, hf, ht⟩
        cases h with
        | false =>
          rcases hf rfl with ⟨hrow, hcol⟩
          dsimp only
          rw [hrow, hcol, Equiv.symm_apply_apply]
          exact ⟨rfl, rfl, by dsimp only; omega, rfl⟩
        | true =>
          rcases ht rfl with ⟨hrow, hcol⟩
          dsimp only
          rw [hrow, hcol, Equiv.symm_apply_apply]
          exact ⟨rfl, rfl, by dsimp only; omega, rfl⟩
    have hd₁ := hchar s₁ h₁ m₁ hin₁
    have hd₂ := hchar s₂ h₂ m₂ hin₂
    dsimp only at hr hc hd₁ hd₂
    rw [hr, hc] at hd₁
    cases s₁ <;> cases s₂ <;> cases h₁ <;> cases h₂ <;>
      simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, true_and,
        false_and, and_false] at hd₁ hd₂ <;>
      first
      | (rcases hd₁ with ⟨_, _, _, hm1⟩; rcases hd₂ with ⟨_, _, _, hm2⟩;
          exact Prod.ext rfl (Prod.ext rfl (hm1.trans hm2.symm)))
      | (exfalso; rcases hd₁ with ⟨a1, a2, a3, _⟩; rcases hd₂ with ⟨b1, b2, b3, _⟩; omega)
  constructor
  · intro hst
    have hex : ∃ t : SectionInd × Bool × Fin (n ^ 3),
        geomOutOfRange t.1 t.2.1 t.2.2 = false ∧
        oracleRow (qVal := 0) ((t.1, 0, t.2.1), t.2.2) = a ∧
        oracleCol (qVal := 0) ((t.1, 0, t.2.1), t.2.2) = b := by
      rcases hst with rfl | hadj
      · refine ⟨(.diag, false, a), rfl, ?_, ?_⟩
        · simp [oracleRow, columnPerm, transpositionPerm, columnShift, subMod_zero]
        · simp [oracleCol, columnPerm, columnShift, subMod_zero]
      · rcases hadj with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · rcases h1 with h1 | h1
          · have hin : geomOutOfRange .dirX true b = false := by
              rw [geomOutOfRange_eq_coord_zero]; simp only [decide_eq_false_iff_not]; omega
            refine ⟨(.dirX, true, b), hin, ?_, ?_⟩
            · have hrc := (inRange_row_col_coords (qVal := 0) (v := 0) hin).2.2 rfl
              rw [hrc.1]
              apply (gridEquiv n).symm.injective
              rw [Equiv.symm_apply_apply]
              refine Prod.ext (Fin.ext (by dsimp only; omega)) (Prod.ext h2.symm h3.symm)
            · simp [oracleCol, columnPerm, columnShift, subMod_zero]
          · have hin : geomOutOfRange .dirX false a = false := by
              rw [geomOutOfRange_eq_coord_zero]; simp only [decide_eq_false_iff_not]; omega
            refine ⟨(.dirX, false, a), hin, ?_, ?_⟩
            · simp [oracleRow, columnPerm, transpositionPerm, columnShift, subMod_zero]
            · have hrc := (inRange_row_col_coords (qVal := 0) (v := 0) hin).2.1 rfl
              rw [hrc.2]
              apply (gridEquiv n).symm.injective
              rw [Equiv.symm_apply_apply]
              refine Prod.ext (Fin.ext (by dsimp only; omega)) (Prod.ext h2 h3)
        · rcases h2 with h2 | h2
          · have hin : geomOutOfRange .dirY true b = false := by
              rw [geomOutOfRange_eq_coord_zero]; simp only [decide_eq_false_iff_not]; omega
            refine ⟨(.dirY, true, b), hin, ?_, ?_⟩
            · have hrc := (inRange_row_col_coords (qVal := 0) (v := 0) hin).2.2 rfl
              rw [hrc.1]
              apply (gridEquiv n).symm.injective
              rw [Equiv.symm_apply_apply]
              refine Prod.ext h1.symm (Prod.ext (Fin.ext (by dsimp only; omega)) h3.symm)
            · simp [oracleCol, columnPerm, columnShift, subMod_zero]
          · have hin : geomOutOfRange .dirY false a = false := by
              rw [geomOutOfRange_eq_coord_zero]; simp only [decide_eq_false_iff_not]; omega
            refine ⟨(.dirY, false, a), hin, ?_, ?_⟩
            · simp [oracleRow, columnPerm, transpositionPerm, columnShift, subMod_zero]
            · have hrc := (inRange_row_col_coords (qVal := 0) (v := 0) hin).2.1 rfl
              rw [hrc.2]
              apply (gridEquiv n).symm.injective
              rw [Equiv.symm_apply_apply]
              refine Prod.ext h1 (Prod.ext (Fin.ext (by dsimp only; omega)) h3)
        · rcases h3 with h3 | h3
          · have hin : geomOutOfRange .dirZ true b = false := by
              rw [geomOutOfRange_eq_coord_zero]; simp only [decide_eq_false_iff_not]; omega
            refine ⟨(.dirZ, true, b), hin, ?_, ?_⟩
            · have hrc := (inRange_row_col_coords (qVal := 0) (v := 0) hin).2.2 rfl
              rw [hrc.1]
              apply (gridEquiv n).symm.injective
              rw [Equiv.symm_apply_apply]
              refine Prod.ext h1.symm (Prod.ext h2.symm (Fin.ext (by dsimp only; omega)))
            · simp [oracleCol, columnPerm, columnShift, subMod_zero]
          · have hin : geomOutOfRange .dirZ false a = false := by
              rw [geomOutOfRange_eq_coord_zero]; simp only [decide_eq_false_iff_not]; omega
            refine ⟨(.dirZ, false, a), hin, ?_, ?_⟩
            · simp [oracleRow, columnPerm, transpositionPerm, columnShift, subMod_zero]
            · have hrc := (inRange_row_col_coords (qVal := 0) (v := 0) hin).2.1 rfl
              rw [hrc.2]
              apply (gridEquiv n).symm.injective
              rw [Equiv.symm_apply_apply]
              refine Prod.ext h1 (Prod.ext h2 (Fin.ext (by dsimp only; omega)))
    obtain ⟨t, ht⟩ := hex
    exact ⟨t, ht, fun t' ht' ↦ huniq t' t ht'.1 ht.1 (ht'.2.1.trans ht.2.1.symm)
      (ht'.2.2.trans ht.2.2.symm)⟩
  · rintro ⟨⟨s, h, m⟩, ⟨hin, hrow, hcol⟩, _⟩
    have hst := inRange_implies_stencil (qVal := 0) (x := ((s, 0, h), m)) hin
    rwa [hrow, hcol] at hst

/-! ### 3. The 5-Gate `(del, in-range)` Out-of-Range Circuit (`Section E.3`) -/

/-- The 5 sequential multi-controlled NOT gates of `O_{rg}` acting on `(del, inRange)`
(`Section E.3`, `main.tex:705-715`). -/
def fiveGateOorPerm {n : ℕ} (dInd : SectionInd) (mHi : Bool) (mLo : Fin (n ^ 3)) (padOor : Bool)
    (state : Bool × Bool) : Bool × Bool :=
  let c1 : Bool := decide (dInd = .diag) && mHi
  let c2 : Bool := decide (dInd = .dirZ) && decide (mLo.val % n = 0)
  let c3 : Bool := decide (dInd = .dirY) && decide ((mLo.val % n ^ 2) / n = 0)
  let c4 : Bool := decide (dInd = .dirX) && decide (mLo.val < n ^ 2)
  let g1 : Bool × Bool := (xor state.1 c1, xor state.2 c1)
  let g2 : Bool × Bool := (xor g1.1 c2, xor g1.2 c2)
  let g3 : Bool × Bool := (xor g2.1 c3, xor g2.2 c3)
  let g4 : Bool × Bool := (xor g3.1 c4, xor g3.2 c4)
  (xor g4.1 (!g4.2 && padOor), g4.2)

/-- **Section E.3 Zero-Double-Flip Verification (`main.tex:689, 705-720`)**:
starting from `(del, inRange) = (false, false)`, the 5-gate `O_{rg}` circuit sets
`del = geomOutOfRange || padOor` and `inRange = geomOutOfRange` without ever flipping `del`
twice; in particular `(del, inRange) = (false, false)` iff neither geometric nor padding
out-of-range holds. -/
theorem fiveGateOorPerm_from_zero {n : ℕ} (dInd : SectionInd) (mHi : Bool) (mLo : Fin (n ^ 3))
    (padOor : Bool) :
    fiveGateOorPerm dInd mHi mLo padOor (false, false) =
      (geomOutOfRange dInd mHi mLo || padOor, geomOutOfRange dInd mHi mLo) := by
  unfold fiveGateOorPerm geomOutOfRange
  generalize decide (mLo.val % n = 0) = b2
  generalize decide ((mLo.val % n ^ 2) / n = 0) = b3
  generalize decide (mLo.val < n ^ 2) = b4
  cases dInd <;> cases mHi <;> cases padOor <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl

/-- `fiveGateOorPerm` is a bijection on `Bool × Bool` (hence a reversible unitary gate). -/
theorem fiveGateOorPerm_bijective {n : ℕ} (dInd : SectionInd) (mHi : Bool) (mLo : Fin (n ^ 3))
    (padOor : Bool) :
    Function.Bijective (fiveGateOorPerm dInd mHi mLo padOor) := by
  refine (Finite.injective_iff_bijective).mp ?_
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  unfold fiveGateOorPerm at h
  generalize decide (mLo.val % n = 0) = c2 at h
  generalize decide ((mLo.val % n ^ 2) / n = 0) = c3 at h
  generalize decide (mLo.val < n ^ 2) = c4 at h
  cases dInd <;> cases mHi <;> cases padOor <;> cases c2 <;> cases c3 <;> cases c4 <;>
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp_all

/-! ### 4. Hermitian Data Rotation `R_X(2 arccos x) · Z` and Hadamard Tensor -/

/-- Single-qubit X-rotation `R_X(θ) = cos(θ/2) I - i sin(θ/2) X` (`main.tex:281`). -/
noncomputable def rxMatrix (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦
    if b = c then (Real.cos (θ / 2) : ℂ) else -Complex.I * (Real.sin (θ / 2) : ℂ)

/-- Hermitian unitary data-loading gate `R_X(2 arccos x) · Z` (`main.tex:281, 728`). -/
noncomputable def dataRotZ (x : ℝ) : Matrix Bool Bool ℂ :=
  rxMatrix (2 * Real.arccos x) * Cslib.Quantum.pauliZ

/-- Entrywise formula for `dataRotZ x`. -/
theorem dataRotZ_apply (x : ℝ) (b c : Bool) :
    dataRotZ x b c =
      (if b = c then (Real.cos (Real.arccos x) : ℂ)
       else -Complex.I * (Real.sin (Real.arccos x) : ℂ)) *
      (if c then (-1 : ℂ) else 1) := by
  have hhalf : 2 * Real.arccos x / 2 = Real.arccos x := by ring
  unfold dataRotZ rxMatrix
  rw [Matrix.mul_apply, Fintype.sum_bool]
  cases b <;> cases c <;>
    simp [Cslib.Quantum.pauliZ_apply, hhalf]

/-- `dataRotZ x` is Hermitian (`(R_X(2 arccos x) · Z)ᴴ = R_X(2 arccos x) · Z`). -/
theorem dataRotZ_isHermitian (x : ℝ) : (dataRotZ x).IsHermitian := by
  ext b c
  rw [Matrix.conjTranspose_apply, dataRotZ_apply, dataRotZ_apply]
  cases b <;> cases c <;>
    simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, mul_one, mul_neg,
      Complex.star_def, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, neg_neg,
      neg_mul]

/-- `dataRotZ x` is an involution (and hence unitary). -/
theorem dataRotZ_mul_self (x : ℝ) : dataRotZ x * dataRotZ x = 1 := by
  ext b c
  rw [Matrix.mul_apply, Fintype.sum_bool]
  simp only [dataRotZ_apply, Matrix.one_apply]
  have hcs : (Real.cos (Real.arccos x) : ℂ) ^ 2 + (Real.sin (Real.arccos x) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (Real.arccos x)
  cases b <;> cases c <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
    mul_one, mul_neg, neg_neg, neg_mul]
  · ring_nf; rw [Complex.I_sq]; linear_combination hcs
  · ring
  · ring
  · ring_nf; rw [Complex.I_sq]; linear_combination hcs

/-- The `(false, false)` matrix element of `R_X(2 arccos x) · Z` equals `x` whenever `|x| ≤ 1`
(`main.tex:281, 744`). -/
theorem dataRotZ_apply_false_false {x : ℝ} (hx : |x| ≤ 1) :
    dataRotZ x false false = (x : ℂ) := by
  rw [dataRotZ_apply]
  simp only [↓reduceIte, Bool.false_eq_true, mul_one]
  exact_mod_cast Real.cos_arccos (neg_le_of_abs_le hx) (le_of_abs_le hx)

/-- Multi-qubit Walsh–Hadamard matrix on `k` qubits (`Fin k → Bool`). -/
noncomputable def walshHadamard (k : ℕ) : Matrix (Fin k → Bool) (Fin k → Bool) ℂ :=
  Matrix.of fun y x ↦
    ((Real.sqrt (2 ^ k : ℕ) : ℂ)⁻¹) *
      ∏ i : Fin k, if y i && x i then (-1 : ℂ) else 1

/-- The `k`-qubit Walsh–Hadamard matrix is Hermitian. -/
theorem walshHadamard_isHermitian (k : ℕ) : (walshHadamard k).IsHermitian := by
  ext y x
  simp only [Matrix.conjTranspose_apply, walshHadamard, Matrix.of_apply, Complex.star_def,
    map_mul, map_inv₀, Complex.conj_ofReal, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases y i <;> cases x i <;> simp

/-- The `k`-qubit Walsh–Hadamard matrix is an involution (`H^{\otimes k} · H^{\otimes k} = I`). -/
theorem walshHadamard_mul_self (k : ℕ) : walshHadamard k * walshHadamard k = 1 := by
  induction k with
  | zero =>
    ext y x
    have hyx : y = x := Subsingleton.elim y x
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_subsingleton _ y]
    simp [walshHadamard, hyx]
  | succ m ih =>
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
      { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        invFun := fun p ↦ Fin.cases p.1 p.2
        left_inv := fun f ↦ by funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨b, g⟩ ↦ by ext <;> rfl }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hsqrt_pow : ((Real.sqrt (2 ^ (m + 1) : ℕ) : ℂ)⁻¹) *
        ((Real.sqrt (2 ^ (m + 1) : ℕ) : ℂ)⁻¹) =
        (2 : ℂ)⁻¹ * (((Real.sqrt (2 ^ m : ℕ) : ℂ)⁻¹) * ((Real.sqrt (2 ^ m : ℕ) : ℂ)⁻¹)) := by
      have hsq : ∀ t : ℕ, ((Real.sqrt (2 ^ t : ℕ) : ℂ)⁻¹) * ((Real.sqrt (2 ^ t : ℕ) : ℂ)⁻¹) =
          (((2 ^ t : ℕ) : ℂ))⁻¹ := fun t ↦ by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity),
          Complex.ofReal_natCast]
      rw [hsq (m + 1), hsq m, pow_succ', Nat.cast_mul, Nat.cast_ofNat, mul_inv]
    have hterm : ∀ (b : Bool) (g : Fin m → Bool),
        walshHadamard (m + 1) y (e.symm (b, g)) * walshHadamard (m + 1) (e.symm (b, g)) x =
        ((2 : ℂ)⁻¹ *
          ((if y 0 && b then (-1 : ℂ) else 1) * (if b && x 0 then (-1 : ℂ) else 1))) *
          (walshHadamard m (fun i ↦ y i.succ) g * walshHadamard m g (fun i ↦ x i.succ)) := by
      intro b g
      simp only [walshHadamard, Matrix.of_apply, e, Equiv.coe_fn_symm_mk, Fin.prod_univ_succ,
        Fin.cases_zero, Fin.cases_succ]
      calc
        ((Real.sqrt (2 ^ (m + 1) : ℕ) : ℂ)⁻¹ *
            ((if y 0 && b then (-1 : ℂ) else 1) *
              ∏ i : Fin m, if y i.succ && g i then (-1 : ℂ) else 1)) *
          ((Real.sqrt (2 ^ (m + 1) : ℕ) : ℂ)⁻¹ *
            ((if b && x 0 then (-1 : ℂ) else 1) *
              ∏ i : Fin m, if g i && x i.succ then (-1 : ℂ) else 1))
          = (((Real.sqrt (2 ^ (m + 1) : ℕ) : ℂ)⁻¹) * ((Real.sqrt (2 ^ (m + 1) : ℕ) : ℂ)⁻¹)) *
              (((if y 0 && b then (-1 : ℂ) else 1) * (if b && x 0 then (-1 : ℂ) else 1)) *
               ((∏ i : Fin m, if y i.succ && g i then (-1 : ℂ) else 1) *
                (∏ i : Fin m, if g i && x i.succ then (-1 : ℂ) else 1))) := by ring
        _ = _ := by rw [hsqrt_pow]; ring
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
    have hbit : (∑ b : Bool, (2 : ℂ)⁻¹ *
          ((if y 0 && b then (-1 : ℂ) else 1) * (if b && x 0 then (-1 : ℂ) else 1))) =
        if y 0 = x 0 then 1 else 0 := by
      rw [Fintype.sum_bool]
      cases y 0 <;> cases x 0 <;> simp <;> ring
    have htail : (∑ g : Fin m → Bool,
          walshHadamard m (fun i ↦ y i.succ) g * walshHadamard m g (fun i ↦ x i.succ)) =
        if (fun i : Fin m ↦ y i.succ) = (fun i : Fin m ↦ x i.succ) then 1 else 0 := by
      have h := congrFun (congrFun ih (fun i ↦ y i.succ)) (fun i ↦ x i.succ)
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    rw [hbit, htail]
    have heq_iff :
        y = x ↔ y 0 = x 0 ∧ (fun i : Fin m ↦ y i.succ) = (fun i : Fin m ↦ x i.succ) := by
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · rintro ⟨h0, hs⟩
        funext i
        refine Fin.cases h0 (fun j ↦ congrFun hs j) i
    by_cases hy0 : y 0 = x 0
    · by_cases hys : (fun i : Fin m ↦ y i.succ) = (fun i : Fin m ↦ x i.succ)
      · have hyx : y = x := heq_iff.mpr ⟨hy0, hys⟩
        simp [hyx]
      · have hyx : y ≠ x := fun h ↦ hys (heq_iff.mp h).2
        simp [hy0, hys, hyx]
    · have hyx : y ≠ x := fun h ↦ hy0 (heq_iff.mp h).1
      simp [hy0, hyx]

/-- Canonical equivalence `SparsityReg qVal ≃ (Fin (qVal + 3) → Bool)` matching the
`log₂(2D) = qVal + 3` qubits of the sparsity register `s = s^{hi} ‖ s^{mid} ‖ s^{else} ‖ s^{lo}`
(`main.tex:679, 731-734`). -/
def sparsityBitsEquiv (qVal : ℕ) : SparsityReg qVal ≃ (Fin (qVal + 3) → Bool) where
  toFun s := fun i : Fin (qVal + 3) ↦
    if h0 : i.val = 0 then s.2.2
    else if h1 : i.val = 1 then (sectionIndEquiv s.1).2
    else if h2 : i.val = 2 then (sectionIndEquiv s.1).1
    else bitsEquiv qVal s.2.1 ⟨i.val - 3, by omega⟩
  invFun f :=
    (sectionIndEquiv.symm (f ⟨2, by omega⟩, f ⟨1, by omega⟩),
     (bitsEquiv qVal).symm (fun j : Fin qVal ↦ f ⟨j.val + 3, by omega⟩),
     f ⟨0, by omega⟩)
  left_inv s := by
    rcases s with ⟨dInd, dVal, mHi⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [show ¬(2 = 0) by omega, show ¬(2 = 1) by omega, ↓reduceDIte,
        show ¬(1 = 0) by omega]
      rw [Prod.mk.eta, Equiv.symm_apply_apply]
    · have hfn : (fun j : Fin qVal ↦
          if h0 : j.val + 3 = 0 then mHi
          else if h1 : j.val + 3 = 1 then (sectionIndEquiv dInd).2
          else if h2 : j.val + 3 = 2 then (sectionIndEquiv dInd).1
          else bitsEquiv qVal dVal ⟨j.val + 3 - 3, by omega⟩) = bitsEquiv qVal dVal := by
        funext j
        simp only [show ¬(j.val + 3 = 0) by omega, show ¬(j.val + 3 = 1) by omega,
          show ¬(j.val + 3 = 2) by omega, ↓reduceDIte]
        congr 1
      dsimp only
      rw [hfn, Equiv.symm_apply_apply]
    · simp
  right_inv f := by
    funext i
    dsimp only
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceDIte]
      exact congrArg f (Fin.ext h0.symm)
    · by_cases h1 : i.val = 1
      · simp only [h1, ↓reduceDIte, Equiv.apply_symm_apply]
        exact congrArg f (Fin.ext h1.symm)
      · by_cases h2 : i.val = 2
        · simp only [h2, ↓reduceDIte, Equiv.apply_symm_apply]
          exact congrArg f (Fin.ext h2.symm)
        · simp only [h0, h1, h2, ↓reduceDIte, Equiv.apply_symm_apply]
          exact congrArg f (Fin.ext (by dsimp only; omega))

/-- Flag sparsity state `s₀ = (00, 0, 0)` corresponding to the all-zero bit string. -/
def sparsityZero (qVal : ℕ) : SparsityReg qVal :=
  (.diag, ⟨0, by positivity⟩, false)

/-- `sparsityZero` encodes to the all-`false` bit string on `qVal + 3` qubits. -/
theorem sparsityBitsEquiv_zero (qVal : ℕ) :
    sparsityBitsEquiv qVal (sparsityZero qVal) = fun _ ↦ false := by
  funext i
  simp only [sparsityBitsEquiv, sparsityZero, sectionIndEquiv, Equiv.coe_fn_mk]
  split_ifs
  · rfl
  · rfl
  · rfl
  · exact congrFun (bitsEquiv_zero qVal) _

/-- Hadamard matrix `H^{\otimes \log_2(2D)}` reindexed onto `SparsityReg qVal`. -/
noncomputable def sparsityHadamard (qVal : ℕ) : Matrix (SparsityReg qVal) (SparsityReg qVal) ℂ :=
  (walshHadamard (qVal + 3)).submatrix (sparsityBitsEquiv qVal) (sparsityBitsEquiv qVal)

/-- `sparsityHadamard qVal` is Hermitian. -/
theorem sparsityHadamard_isHermitian (qVal : ℕ) : (sparsityHadamard qVal).IsHermitian := by
  ext s₁ s₂
  simpa [sparsityHadamard, Matrix.conjTranspose_apply] using
    congrFun (congrFun (walshHadamard_isHermitian (qVal + 3)).eq
      (sparsityBitsEquiv qVal s₁)) (sparsityBitsEquiv qVal s₂)

/-- `sparsityHadamard qVal` is an involution (`H_s · H_s = I`). -/
theorem sparsityHadamard_mul_self (qVal : ℕ) :
    sparsityHadamard qVal * sparsityHadamard qVal = 1 := by
  unfold sparsityHadamard
  rw [Matrix.submatrix_mul_equiv, walshHadamard_mul_self, Matrix.submatrix_one_equiv]

/-- Row `s₀` of `sparsityHadamard qVal` is uniformly `(√(2D))⁻¹`. -/
theorem sparsityHadamard_zero_left (qVal : ℕ) (s : SparsityReg qVal) :
    sparsityHadamard qVal (sparsityZero qVal) s = ((Real.sqrt (2 ^ (qVal + 3) : ℕ) : ℂ)⁻¹) := by
  simp [sparsityHadamard, walshHadamard, sparsityBitsEquiv_zero]

/-- Column `s₀` of `sparsityHadamard qVal` is uniformly `(√(2D))⁻¹`. -/
theorem sparsityHadamard_zero_right (qVal : ℕ) (s : SparsityReg qVal) :
    sparsityHadamard qVal s (sparsityZero qVal) = ((Real.sqrt (2 ^ (qVal + 3) : ℕ) : ℂ)⁻¹) := by
  simp [sparsityHadamard, walshHadamard, sparsityBitsEquiv_zero]

end Papers.arxiv_2508_07125
