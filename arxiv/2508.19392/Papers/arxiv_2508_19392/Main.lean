module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, Juha
   Kontinen, "Towards New Characterizations of Small Circuit Classes via Discrete Ordinary
   Differential Equations", arXiv:2508.19392, https://arxiv.org/abs/2508.19392, DOI:
   https://doi.org/10.1016/j.tcs.2025.115655. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19392.NonUniformCRN
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Entrypoint, Examples, Remarks, and Non-Uniform Circuit Converse

Completes the remaining compiled examples and remarks of `arXiv:2508.19392` and packages all
headline characterizations into a single summary theorem:

- **Example (`ArXiv_TCS.tex:816-826`)**: essential linearity and constancy of `sg`-polynomial
  expressions `P`, `P'`, and `Q` (`example_essLinear_sgPolyExpr`).
- **Remarks `remark:smashODE4` & `remark:mspODE` (`ArXiv_TCS.tex:1824-1826, 1875-1877`)**:
  `smash` and `msp` as explicit instances of `ℓ-ODE₄` (`remark_smash_ODE4`, `remark_msp_ODE4`).
- **Non-uniform converse remark (`ArXiv_TCS.tex:2447-2450`)**: proves that every circuit-oracle
  function in `F.circOracles` lies in `NonUniformFAC0` and deduces that every function in
  `ACDLRel F.circOracles` is computable by a polynomial-size constant-depth circuit family
  (`remark_converse_dirACDL`).
- **Summary (`main_characterizations`)**: combines `FAC0 = CloteA0 = ACDL = ACDLSmash = ACDLWk =
  ACDL4`, `FTC0 = CloteTC0 = TCDL = TCDLStar = TCDL1Star`, and the strict separations `FAC0 ⊊ FTC0`
  and `ACDL ⊊ TCDLStar`.
-/

public section

namespace Papers.arxiv_2508_19392

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Part 1: Remaining Compiled Examples and Remarks -/

/-- **Example** (`ArXiv_TCS.tex:816-826`):
- `P(x₁, x₂, x₃) = 3x₁x₃ + 2x₂x₃` is essentially linear in each single variable but has total
  degree `2` (so is not essentially linear in `{x₁, x₂, x₃}`).
- `P'(x₁, x₂, x₃) = x₁ · sg((x₁ - x₃)x₂) + x₂³` is essentially linear in `x₁`, essentially constant
  in `x₃`, and not essentially linear in `x₂` or `{x₁, x₂, x₃}`.
- `Q(f₁, f₂) = f₁ · f₂` is essentially linear in `f₁` and in `f₂`, but not in `{f₁, f₂}`. -/
theorem example_essLinear_sgPolyExpr :
    let P : SgPolyExpr (Fin 3) :=
      .add (.mul (.mul (.const 3) (.var 0)) (.var 2))
        (.mul (.mul (.const 2) (.var 1)) (.var 2))
    let P' : SgPolyExpr (Fin 3) :=
      .add (.mul (.var 0) (.sg (.mul (.sub (.var 0) (.var 2)) (.var 1))))
        (.mul (.var 1) (.mul (.var 1) (.var 1)))
    let Q : SgPolyExpr (Fin 2) := .mul (.var 0) (.var 1)
    (P.IsEssLinear {0} ∧ P.IsEssLinear {1} ∧ P.IsEssLinear {2} ∧
      ¬P.IsEssLinear Set.univ ∧ P.deg Set.univ = 2) ∧
    (P'.IsEssLinear {0} ∧ P'.IsEssConst {2} ∧
      ¬P'.IsEssLinear {1} ∧ ¬P'.IsEssLinear Set.univ) ∧
    (Q.IsEssLinear {0} ∧ Q.IsEssLinear {1} ∧ ¬Q.IsEssLinear Set.univ) := by
  dsimp only
  simp [SgPolyExpr.isEssLinear_iff, SgPolyExpr.isEssConst_iff]

/-- **Remark** (`ArXiv_TCS.tex:1824-1826`):
the smash function `x # y = 2^(ℓ(x) * ℓ(y))` is an instance of `ℓ-ODE₄` with `dir = true`,
`g(y) = 1`, and `k(y) = y`. -/
theorem remark_smash_ODE4 :
    IsLenODE4 (p := 1) true (fun _ => 1) (fun y => y 0) (fun x y => smash x (y 0)) := by
  have h := isLenODE4_lenODE4 (p := 1) true (fun _ => 1) (fun y => y 0)
  convert h using 1
  funext x y
  simp [lenODE4_eq_ite, smash_eq_pow, Nat.mul_comm]

/-- **Remark** (`ArXiv_TCS.tex:1875-1877`):
`msp(x, y) = ⌊y / 2^(ℓ(x))⌋` is an instance of `ℓ-ODE₄` with `dir = false`, `g(y) = y`, and
`k(y) = 1`. -/
theorem remark_msp_ODE4 :
    IsLenODE4 (p := 1) false (fun y => y 0) (fun _ => 1) (fun x y => msp x (y 0)) := by
  have h := isLenODE4_lenODE4 (p := 1) false (fun y => y 0) (fun _ => 1)
  convert h using 1
  funext x y
  simp [lenODE4_eq_ite, msp_eq_div]


/-! ### Part 2: Circuit Oracle Embeddings and Non-Uniform Converse (`ArXiv_TCS.tex:2447-2450`) -/

/-- Any function `(x, u₁, ..., uₘ) ↦ f(ℓ(x), u)` that vanishes outside `u_r < (ℓ(x) + 1)^K` and
has bit-length `≤ (ℓ(x) + 1)^K` belongs to `NonUniformFAC0 (m + 1)`. -/
private theorem ellBoundedFunc_mem_NonUniformFAC0 {m K : ℕ}
    (f : ℕ → (Fin m → ℕ) → ℕ)
    (hvan : ∀ L u, (∃ r : Fin m, (L + 1) ^ K ≤ u r) → f L u = 0)
    (hell : ∀ L u, ell (f L u) ≤ (L + 1) ^ K) :
    (fun v : Fin (m + 1) → ℕ => f (ell (v 0)) (Fin.tail v)) ∈ NonUniformFAC0 (m + 1) := by
  classical
  let B (n : ℕ) : ℕ := (n + 1) ^ K
  have hBpos : ∀ n, 0 < B n := fun n => Nat.pow_pos (Nat.succ_pos n)
  let Bm (n : ℕ) : ℕ := (B n) ^ m
  have hBmpos : ∀ n, 0 < Bm n := fun n => Nat.pow_pos (hBpos n)
  let N (n : ℕ) : ℕ := (n + 1) * Bm n
  let decTuple (n t : ℕ) : Fin m → ℕ := fun r => (t / (B n) ^ r.val) % B n
  have hdec_lt : ∀ n t (r : Fin m), decTuple n t r < B n := fun n t r =>
    Nat.mod_lt _ (hBpos n)
  have henc_dec : ∀ n (u : Fin m → ℕ), (∀ r, u r < B n) →
      ∃ t < Bm n, decTuple n t = u := by
    intro n u hu
    refine ⟨∑ r : Fin m, u r * (B n) ^ r.val, ?_, ?_⟩
    · have haux : ∀ k (hk : k ≤ m),
          (∑ r ∈ range k, (if hr : r < m then u ⟨r, hr⟩ else 0) * (B n) ^ r) < (B n) ^ k := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, pow_succ']
          have hlt : (if hr : k < m then u ⟨k, hr⟩ else 0) + 1 ≤ B n := by
            rw [dite_eq_left (by omega : k < m)]; exact hu ⟨k, by omega⟩
          have ih' := ih (by omega)
          have hmul : ((if hr : k < m then u ⟨k, hr⟩ else 0) + 1) * (B n) ^ k ≤
              B n * (B n) ^ k := Nat.mul_le_mul_right _ hlt
          rw [add_mul, one_mul] at hmul; omega
      have heq : (∑ r : Fin m, u r * (B n) ^ r.val) =
          ∑ r ∈ range m, (if hr : r < m then u ⟨r, hr⟩ else 0) * (B n) ^ r := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun r _ => by rw [dite_eq_left r.isLt]
      rw [heq]; exact haux m le_rfl
    · funext r
      dsimp only [decTuple]
      have hsplit : (∑ i : Fin m, u i * (B n) ^ i.val) =
          (∑ i ∈ range r.val, (if hi : i < m then u ⟨i, hi⟩ else 0) * (B n) ^ i) +
          (u r + B n * ∑ i ∈ range (m - (r.val + 1)),
            (if hi : r.val + 1 + i < m then u ⟨r.val + 1 + i, hi⟩ else 0) * (B n) ^ i) *
            (B n) ^ r.val := by
        have hsumR : (∑ i : Fin m, u i * (B n) ^ i.val) =
            ∑ i ∈ range m, (if hi : i < m then u ⟨i, hi⟩ else 0) * (B n) ^ i := by
          rw [← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun i _ => by rw [dite_eq_left i.isLt]
        rw [hsumR]
        conv_lhs => arg 1; rw [show m = (r.val + 1) + (m - (r.val + 1)) by omega]
        rw [Finset.sum_range_add, Finset.sum_range_succ, dite_eq_left r.isLt, add_mul, add_assoc]
        congr 1; congr 1
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show r.val + 1 + i = r.val + (i + 1) by omega, pow_add, pow_succ']; ring
      have hlo : (∑ i ∈ range r.val,
          (if hi : i < m then u ⟨i, hi⟩ else 0) * (B n) ^ i) < (B n) ^ r.val := by
        have haux : ∀ k (hk : k ≤ m),
            (∑ i ∈ range k, (if hi : i < m then u ⟨i, hi⟩ else 0) * (B n) ^ i) < (B n) ^ k := by
          intro k hk
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, pow_succ']
            have hlt : (if hi : k < m then u ⟨k, hi⟩ else 0) + 1 ≤ B n := by
              rw [dite_eq_left (by omega : k < m)]; exact hu ⟨k, by omega⟩
            have ih' := ih (by omega)
            have hmul : ((if hi : k < m then u ⟨k, hi⟩ else 0) + 1) * (B n) ^ k ≤
                B n * (B n) ^ k := Nat.mul_le_mul_right _ hlt
            rw [add_mul, one_mul] at hmul; omega
        exact haux r.val (Nat.le_of_lt r.isLt)
      rw [hsplit, Nat.add_mul_div_right _ _ (Nat.pow_pos (hBpos n)), Nat.div_eq_of_lt hlo,
        zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hu r)]
  let b2 (n : ℕ) : ℕ := 1 + (m + 1) * n
  let b3 (n : ℕ) : ℕ := b2 n + (n + 1)
  let b4 (n : ℕ) : ℕ := b3 n + m * B n
  let b5 (n : ℕ) : ℕ := b4 n + N n
  let S (n : ℕ) : ℕ := b5 n + B n
  let linesF (n : ℕ) (g : Fin (S n)) : Line Unbounded.signature ((m + 1) * n) g.val :=
    if hg0 : g.val = 0 then ⟨.or 0, Fin.elim0⟩
    else if hg1 : g.val < b2 n then
      ⟨.not, fun _ => .input ⟨g.val - 1, by dsimp [b2] at hg1; omega⟩⟩
    else if hg2 : g.val < b3 n then
      let L := g.val - b2 n
      if hL0 : L = 0 then ⟨.and n, fun i => .gate ⟨1 + i.val, by
        have hi : i.val < n := i.isLt
        have hn : n ≤ (m + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos m)
        dsimp [b2] at hg1 L hL0; omega⟩⟩
      else
        let k := L - 1
        ⟨.and (n - k), fun i =>
          if i.val = 0 then .input ⟨k, by
            have hn : n ≤ (m + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos m)
            dsimp [k, L, b2, b3] at hg1 hg2 hL0 ⊢; omega⟩
          else .gate ⟨1 + (k + i.val), by
            have hi : i.val < n - k := i.isLt
            have hn : n ≤ (m + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos m)
            dsimp [k, L, b2, b3] at hg1 hg2 hL0 hi ⊢; omega⟩⟩
    else if hg3 : g.val < b4 n then
      let r := (g.val - b3 n) / B n
      let a := (g.val - b3 n) % B n
      if ha : a < 2 ^ n then
        ⟨.and n, fun i =>
          if a.testBit i.val then .input ⟨(r + 1) * n + i.val, by
            have hr : r < m := (Nat.div_lt_iff_lt_mul (hBpos n)).mpr (by dsimp [b4] at hg3; omega)
            have hi : i.val < n := i.isLt
            have hmul : (r + 1 + 1) * n ≤ (m + 1) * n := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.succ_mul] at hmul; omega⟩
          else .gate ⟨1 + ((r + 1) * n + i.val), by
            have hr : r < m := (Nat.div_lt_iff_lt_mul (hBpos n)).mpr (by dsimp [b4] at hg3; omega)
            have hi : i.val < n := i.isLt
            have hmul : (r + 1 + 1) * n ≤ (m + 1) * n := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.succ_mul] at hmul; dsimp [b3, b2] at hg2 ⊢; omega⟩⟩
      else ⟨.or 0, Fin.elim0⟩
    else if hg4 : g.val < b5 n then
      let u := g.val - b4 n
      let L := u / Bm n
      let t := u % Bm n
      ⟨.and (m + 1), fun i =>
        if hi0 : i.val = 0 then .gate ⟨b2 n + L, by
          have hL : L < n + 1 := (Nat.div_lt_iff_lt_mul (hBmpos n)).mpr
            (by dsimp [u, b5, N] at hg4 ⊢; omega)
          dsimp [b4, b3] at hg3 ⊢; omega⟩
        else
          let r : Fin m := ⟨i.val - 1, by have hi : i.val < m + 1 := i.isLt; omega⟩
          .gate ⟨b3 n + r.val * B n + decTuple n t r, by
            have hmul : (r.val + 1) * B n ≤ m * B n := Nat.mul_le_mul_right _ r.isLt
            have hd := hdec_lt n t r
            rw [Nat.succ_mul] at hmul; dsimp [b4] at hg3 ⊢; omega⟩⟩
    else
      let j := g.val - b5 n
      ⟨.or (N n), fun idx =>
        let L := idx.val / Bm n
        let t := idx.val % Bm n
        if (f L (decTuple n t)).testBit j then
          .gate ⟨b4 n + idx.val, by
            have hidx : idx.val < N n := idx.isLt
            dsimp [b5] at hg4 ⊢; omega⟩
        else .gate ⟨0, by dsimp [b5, b4, b3, b2] at hg4 ⊢; omega⟩⟩
  let outsF (n : ℕ) (j : Fin (B n)) : Wire ((m + 1) * n) (S n) :=
    .gate ⟨b5 n + j.val, by dsimp [S]; omega⟩
  let C (n : ℕ) : Circuit Unbounded.signature ((m + 1) * n) (B n) :=
    ⟨mkProgram (S n) (linesF n), outsF n⟩
  have hG0 : ∀ n inp,
      (mkProgram (S n) (linesF n)).trace Unbounded.interpretation inp
        (.gate ⟨0, by dsimp [S, b5, b4, b3, b2]; omega⟩) = false ∧
      (mkProgram (S n) (linesF n)).depths ⟨0, by dsimp [S, b5, b4, b3, b2]; omega⟩ ≤ 1 := by
    intro n inp
    constructor
    · change (mkProgram (S n) (linesF n)).eval Unbounded.interpretation inp ⟨0, _⟩ = false
      rw [← Program.lines_eval, lines_mkProgram, Line.eval]; simp [Line.mapWires, linesF]
    · rw [program_depths_eq, lines_mkProgram]
      simp only [Line.depth, Line.mapWires, linesF, ↓reduceDIte, Unbounded.Op.arity]
      exact Nat.add_le_add_right (foldl_max_le _ 0 0 le_rfl fun c => Fin.elim0 c) 1
  have hG1 : ∀ n inp (i : ℕ) (hi : i < (m + 1) * n),
      (mkProgram (S n) (linesF n)).trace Unbounded.interpretation inp
        (.gate ⟨1 + i, by dsimp [S, b5, b4, b3, b2]; omega⟩) = !inp ⟨i, hi⟩ ∧
      (mkProgram (S n) (linesF n)).depths
        ⟨1 + i, by dsimp [S, b5, b4, b3, b2]; omega⟩ ≤ 1 := by
    intro n inp i hi
    constructor
    · change (mkProgram (S n) (linesF n)).eval Unbounded.interpretation inp ⟨1 + i, _⟩ = _
      rw [← Program.lines_eval, lines_mkProgram, Line.eval]
      dsimp only [Line.mapWires, linesF]
      rw [dite_eq_right (by omega), dite_eq_left (by dsimp [b2]; omega)]
      dsimp only; rw [Unbounded.interpretation_not]
      simp only [Function.comp_apply, wireCastLE_input, Wire.elim,
        Nat.add_sub_cancel_left]
    · rw [program_depths_eq, lines_mkProgram]
      dsimp only [Line.depth, Line.mapWires, linesF]
      rw [dite_eq_right (by omega), dite_eq_left (by dsimp [b2]; omega)]
      dsimp only
      exact Nat.add_le_add_right (foldl_max_le _ 0 0 le_rfl fun _ => le_rfl) 1
  let K' : ℕ := (m + 1) * K + m + 10
  refine ⟨4, K', B, C, ?_, ?_, ?_, ?_⟩
  · -- Depth `≤ 4`.
    intro n
    have hDepAt := program_depths_eq (mkProgram (S n) (linesF n))
    have hG2 : ∀ L (hL : L ≤ n),
        (mkProgram (S n) (linesF n)).depths
          ⟨b2 n + L, by dsimp [S, b5, b4, b3]; omega⟩ ≤ 2 := by
      intro L hL
      rw [hDepAt, lines_mkProgram]; dsimp only [Line.depth, Line.mapWires, linesF]
      rw [dite_eq_right (by dsimp [b2]; omega), dite_eq_right (by omega),
        dite_eq_left (by dsimp [b3]; omega)]
      by_cases hL0 : L = 0
      · rw [dite_eq_left (by omega)]; dsimp only
        exact Nat.add_le_add_right (foldl_max_le _ 0 1 (by omega) fun i => by
          have hi : i.val < n := i.isLt
          have hn : n ≤ (m + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos m)
          dsimp only [Program.wireDepths, wireCastLE_input, wireCastLE_gate, Function.comp_apply,
            Wire.elim]
          exact (hG1 n (fun _ => false) i.val (by omega)).2) 1
      · rw [dite_eq_right (by omega)]; dsimp only
        exact Nat.add_le_add_right (foldl_max_le _ 0 1 (by omega) fun i => by
          have hi : i.val < n - (b2 n + L - b2 n - 1) := i.isLt
          have hn : n ≤ (m + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos m)
          dsimp only [Program.wireDepths, wireCastLE_input, wireCastLE_gate, Function.comp_apply,
            Wire.elim]
          split_ifs
          · exact Nat.zero_le 1
          · exact (hG1 n (fun _ => false) (b2 n + L - b2 n - 1 + i.val) (by omega)).2) 1
    have hG3 : ∀ (r : Fin m) (a : ℕ) (ha : a < B n),
        (mkProgram (S n) (linesF n)).depths
          ⟨b3 n + r.val * B n + a, by
            have hmul : (r.val + 1) * B n ≤ m * B n := Nat.mul_le_mul_right _ r.isLt
            rw [Nat.succ_mul] at hmul; dsimp [S, b5, b4]; omega⟩ ≤ 2 := by
      intro r a ha
      rw [hDepAt, lines_mkProgram]; dsimp only [Line.depth, Line.mapWires, linesF]
      rw [dite_eq_right (by dsimp [b3, b2]; omega),
        dite_eq_right (by dsimp [b3]; omega),
        dite_eq_right (by omega),
        dite_eq_left (by
          have hmul : (r.val + 1) * B n ≤ m * B n := Nat.mul_le_mul_right _ r.isLt
          rw [Nat.succ_mul] at hmul; dsimp [b4]; omega)]
      by_cases hlt : (b3 n + r.val * B n + a - b3 n) % B n < 2 ^ n
      · rw [dite_eq_left hlt]; dsimp only
        exact Nat.add_le_add_right (foldl_max_le _ 0 1 (by omega) fun i => by
          dsimp only [Function.comp_apply]
          by_cases htb : ((b3 n + r.val * B n + a - b3 n) % B n).testBit i.val = true
          · rw [ite_eq_left htb]; exact Nat.zero_le 1
          · rw [ite_eq_right htb]
            dsimp only [Program.wireDepths, wireCastLE_input, wireCastLE_gate, Wire.elim]
            have hi : i.val < n := i.isLt
            have hdiv : (b3 n + r.val * B n + a - b3 n) / B n = r.val := by
              rw [Nat.add_assoc, Nat.add_sub_cancel_left, mul_comm, Nat.mul_add_div (hBpos n),
                Nat.div_eq_of_lt ha, add_zero]
            have hmul : (r.val + 1 + 1) * n ≤ (m + 1) * n :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.succ_mul] at hmul
            exact (hG1 n (fun _ => false) _ (by rw [hdiv]; omega)).2) 1
      · rw [dite_eq_right hlt]; dsimp only
        exact Nat.add_le_add_right (foldl_max_le _ 0 1 (by omega) fun c => Fin.elim0 c) 1
    have hG4 : ∀ idx : Fin (N n),
        (mkProgram (S n) (linesF n)).depths
          ⟨b4 n + idx.val, by dsimp [S, b5]; omega⟩ ≤ 3 := by
      intro idx
      rw [hDepAt, lines_mkProgram]; dsimp only [Line.depth, Line.mapWires, linesF]
      rw [dite_eq_right (by dsimp [b4, b3, b2]; omega),
        dite_eq_right (by dsimp [b4, b3]; omega),
        dite_eq_right (by dsimp [b4]; omega),
        dite_eq_right (by omega),
        dite_eq_left (by dsimp [b5]; omega)]
      dsimp only
      exact Nat.add_le_add_right (foldl_max_le _ 0 2 (by omega) fun i => by
        dsimp only [Program.wireDepths, wireCastLE_input, wireCastLE_gate, Function.comp_apply,
          Wire.elim]
        by_cases hi0 : i.val = 0
        · rw [dite_eq_left hi0]
          exact hG2 _ (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (hBmpos n)).mpr
            (by rw [Nat.add_sub_cancel_left]; exact idx.isLt)))
        · rw [dite_eq_right hi0]
          have hi : i.val < m + 1 := i.isLt
          exact hG3 ⟨i.val - 1, by omega⟩ _ (hdec_lt n _ _)) 1
    refine circuit_depth_le_of_forall (C n) 4 fun j => ?_
    change (mkProgram (S n) (linesF n)).depths ⟨b5 n + j.val, _⟩ ≤ 4
    rw [hDepAt, lines_mkProgram]; dsimp only [Line.depth, Line.mapWires, linesF]
    rw [dite_eq_right (by dsimp [b5, b4, b3, b2]; omega),
      dite_eq_right (by dsimp [b5, b4, b3]; omega),
      dite_eq_right (by dsimp [b5, b4]; omega),
      dite_eq_right (by dsimp [b5]; omega),
      dite_eq_right (by omega)]
    dsimp only
    exact Nat.add_le_add_right (foldl_max_le _ 0 3 (by omega) fun idx => by
      dsimp only [Program.wireDepths, wireCastLE_input, wireCastLE_gate, Function.comp_apply,
        Wire.elim]
      split_ifs
      · exact hG4 idx
      · exact (hG0 n (fun _ => false)).2.trans (by omega)) 1
  · -- Size `≤ (n + 2)^K'`.
    intro n
    set E := (m + 1) * K + 1
    have hBase : 1 ≤ (n + 2) ^ E := Nat.one_le_pow _ _ (by omega)
    have hBle : B n ≤ (n + 2) ^ K := Nat.pow_le_pow_left (by omega) K
    have hB1 : B n ≤ (n + 2) ^ E :=
      hBle.trans (Nat.pow_le_pow_right (by omega) (by dsimp [E]; nlinarith))
    have hN : N n ≤ (n + 2) ^ E := by
      have h1 : Bm n ≤ (n + 2) ^ (m * K) := by
        dsimp [Bm, B]; rw [← pow_mul, mul_comm K m]; exact Nat.pow_le_pow_left (by omega) _
      have h2 : (n + 1) * Bm n ≤ (n + 2) ^ 1 * (n + 2) ^ (m * K) :=
        Nat.mul_le_mul (by simp) h1
      rw [← pow_add] at h2
      exact h2.trans (Nat.pow_le_pow_right (by omega) (by dsimp [E]; nlinarith))
    have hn1 : n ≤ (n + 2) ^ E :=
      (show n ≤ (n + 2) ^ 1 by simp).trans (Nat.pow_le_pow_right (by omega) (by dsimp [E]; omega))
    have h1 : (m + 1) * n ≤ (m + 1) * (n + 2) ^ E := Nat.mul_le_mul_left _ hn1
    have h2 : m * B n ≤ m * (n + 2) ^ E := Nat.mul_le_mul_left _ hB1
    have hsum : (m + 1) * n + (C n).size + 3 ≤ (3 * m + 10) * (n + 2) ^ E := by
      change (m + 1) * n + S n + 3 ≤ _
      dsimp only [S, b5, b4, b3, b2]; linarith
    have hc : 3 * m + 10 ≤ (n + 2) ^ (m + 9) := by
      have hq : ∀ r, 3 * r + 10 ≤ 2 ^ (r + 9) := fun r => by
        induction r with
        | zero => decide
        | succ k ih => rw [pow_succ']; omega
      exact (hq m).trans (Nat.pow_le_pow_left (by omega) _)
    calc (m + 1) * n + (C n).size + 3
        ≤ (3 * m + 10) * (n + 2) ^ E := hsum
      _ ≤ (n + 2) ^ (m + 9) * (n + 2) ^ E := Nat.mul_le_mul_right _ hc
      _ = (n + 2) ^ K' := by rw [← pow_add]; congr 1; dsimp [K', E]; omega
  · -- Output length `≤ (n + 2)^K'`.
    intro n
    exact (Nat.pow_le_pow_left (by omega) K).trans
      (Nat.pow_le_pow_right (by omega) (by dsimp [K']; nlinarith))
  · -- Semantic correctness.
    intro n v hv
    let x := v 0
    let u : Fin m → ℕ := Fin.tail v
    have hx : ell x ≤ n := (ell_le_inputMaxEll v 0).trans hv
    have hu : ∀ r : Fin m, ell (u r) ≤ n := fun r => (ell_le_inputMaxEll v r.succ).trans hv
    let inp : BitString ((m + 1) * n) := encodeTupleBits n v
    have hG2_val : ∀ L (hL : L ≤ n),
        (mkProgram (S n) (linesF n)).trace Unbounded.interpretation inp
          (.gate ⟨b2 n + L, by dsimp [S, b5, b4, b3]; omega⟩) = decide (ell x = L) := by
      intro L hL
      change (mkProgram (S n) (linesF n)).eval Unbounded.interpretation inp ⟨b2 n + L, _⟩ = _
      rw [← Program.lines_eval, lines_mkProgram, Line.eval]
      dsimp only [Line.mapWires, linesF]
      rw [dite_eq_right (by dsimp [b2]; omega), dite_eq_right (by omega),
        dite_eq_left (by dsimp [b3]; omega)]
      have hn : n ≤ (m + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos m)
      cases L with
      | zero =>
        rw [dite_eq_left (Nat.add_sub_cancel_left _ _)]; dsimp only
        rw [Unbounded.interpretation_and]; congr 1; apply propext; rw [ell_eq_iff_bits hx hL]
        constructor
        · intro hall i
          have h1 := hall i
          change (mkProgram (S n) (linesF n)).trace Unbounded.interpretation inp
            (.gate ⟨1 + i.val, _⟩) = true at h1
          rw [(hG1 n inp i.val (by omega)).1] at h1
          have hbit := encodeTupleBits_mul_add v 0 i
          simp only [Fin.val_zero, zero_mul, zero_add] at hbit
          rw [show inp ⟨i.val, _⟩ = x.testBit i.val from hbit] at h1; simpa using h1
        · intro hall i
          change (mkProgram (S n) (linesF n)).trace Unbounded.interpretation inp
            (.gate ⟨1 + i.val, _⟩) = true
          rw [(hG1 n inp i.val (by omega)).1]
          have hbit := encodeTupleBits_mul_add v 0 i
          simp only [Fin.val_zero, zero_mul, zero_add] at hbit
          rw [show inp ⟨i.val, _⟩ = x.testBit i.val from hbit, hall i]; rfl
      | succ k =>
        have hksub : b2 n + (k + 1) - b2 n - 1 = k := by omega
        rw [dite_eq_right (show ¬(b2 n + (k + 1) - b2 n = 0) by omega)]; dsimp only
        rw [Unbounded.interpretation_and]; congr 1; apply propext; rw [ell_eq_iff_bits hx hL]
        constructor
        · intro hall
          refine ⟨?_, fun i => ?_⟩
          · have h0 := hall ⟨0, by omega⟩
            simp only [Function.comp_apply, ↓reduceIte, hksub] at h0
            have hbit := encodeTupleBits_mul_add v 0 (⟨k, by omega⟩ : Fin n)
            simp only [Fin.val_zero, zero_mul, zero_add] at hbit
            simpa [Program.trace, inp, x, Wire.elim, hbit] using h0
          · have hi := hall ⟨i.val + 1, by omega⟩
            simp only [Function.comp_apply, Nat.succ_ne_zero, ↓reduceIte, hksub] at hi
            change (mkProgram (S n) (linesF n)).trace Unbounded.interpretation inp
              (.gate ⟨1 + (k + (i.val + 1)), _⟩) = true at hi
            rw [(hG1 n inp (k + (i.val + 1)) (by omega)).1] at hi
            have hbit := encodeTupleBits_mul_add v 0 (⟨k + (i.val + 1), by omega⟩ : Fin n)
            simp only [Fin.val_zero, zero_mul, zero_add] at hbit
            rw [show inp ⟨k + (i.val + 1), _⟩ = x.testBit (k + (i.val + 1)) from hbit] at hi
            simpa [show k + 1 + i.val = k + (i.val + 1) by omega] using hi
        · rintro ⟨hk, hhi⟩ i
          by_cases hi0 : i.val = 0
          · simp only [Function.comp_apply, hi0, ↓reduceIte, hksub]
            have hbit := encodeTupleBits_mul_add v 0 (⟨k, by omega⟩ : Fin n)
            simp only [Fin.val_zero, zero_mul, zero_add] at hbit
            simpa [Program.trace, inp, x, Wire.elim, hbit] using hk
          · simp only [Function.comp_apply, hi0, ↓reduceIte, hksub]
            change (mkProgram (S n) (linesF n)).trace Unbounded.interpretation inp
              (.gate ⟨1 + (k + i.val), _⟩) = true
            rw [(hG1 n inp (k + i.val) (by omega)).1]
            have hbit := encodeTupleBits_mul_add v 0 (⟨k + i.val, by omega⟩ : Fin n)
            simp only [Fin.val_zero, zero_mul, zero_add] at hbit
            rw [show inp ⟨k + i.val, _⟩ = x.testBit (k + i.val) from hbit]
            have h' := hhi ⟨i.val - 1, by omega⟩
            simp only [show k + 1 + (i.val - 1) = k + i.val by omega] at h'
            rw [h']; rfl
    have hG3_val : ∀ (r : Fin m) (a : ℕ) (ha : a < B n),
        (mkProgram (S n) (linesF n)).trace Unbounded.interpretation inp
          (.gate ⟨b3 n + r.val * B n + a, by
            have hmul : (r.val + 1) * B n ≤ m * B n := Nat.mul_le_mul_right _ r.isLt
            rw [Nat.succ_mul] at hmul; dsimp [S, b5, b4]; omega⟩) = decide (u r = a) := by
      intro r a ha
      have hdiv : (b3 n + r.val * B n + a - b3 n) / B n = r.val := by
        rw [Nat.add_assoc, Nat.add_sub_cancel_left, mul_comm, Nat.mul_add_div (hBpos n),
          Nat.div_eq_of_lt ha, add_zero]
      have hmod : (b3 n + r.val * B n + a - b3 n) % B n = a := by
        rw [Nat.add_assoc, Nat.add_sub_cancel_left, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
      change (mkProgram (S n) (linesF n)).eval Unbounded.interpretation inp
        ⟨b3 n + r.val * B n + a, _⟩ = _
      rw [← Program.lines_eval, lines_mkProgram, Line.eval]
      dsimp only [Line.mapWires, linesF]
      rw [dite_eq_right (by dsimp [b3, b2]; omega),
        dite_eq_right (by dsimp [b3]; omega),
        dite_eq_right (by omega),
        dite_eq_left (by
          have hmul : (r.val + 1) * B n ≤ m * B n := Nat.mul_le_mul_right _ r.isLt
          rw [Nat.succ_mul] at hmul; dsimp [b4]; omega)]
      have hult : u r < 2 ^ n :=
        (lt_two_pow_ell (u r)).trans_le (Nat.pow_le_pow_right (by decide) (hu r))
      by_cases halt : a < 2 ^ n
      · rw [dite_eq_left (by rw [hmod]; exact halt)]; dsimp only
        rw [Unbounded.interpretation_and]; congr 1; apply propext
        have hbit_eq : ∀ i : Fin n,
            (Wire.elim inp ((mkProgram (S n) (linesF n)).eval Unbounded.interpretation inp)
              (wireCastLE (by
                  have hmul : (r.val + 1) * B n ≤ m * B n := Nat.mul_le_mul_right _ r.isLt
                  rw [Nat.succ_mul] at hmul; dsimp [S, b5, b4]; omega)
                (if ((b3 n + r.val * B n + a - b3 n) % B n).testBit i.val then
                (.input ⟨((b3 n + r.val * B n + a - b3 n) / B n + 1) * n + i.val, by
                  rw [hdiv]; have hmul : (r.val + 1 + 1) * n ≤ (m + 1) * n :=
                    Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.succ_mul] at hmul; omega⟩ :
                  Wire ((m + 1) * n) (b3 n + r.val * B n + a))
              else .gate ⟨1 + (((b3 n + r.val * B n + a - b3 n) / B n + 1) * n + i.val), by
                rw [hdiv]; have hmul : (r.val + 1 + 1) * n ≤ (m + 1) * n :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.succ_mul] at hmul; dsimp [b3, b2]; omega⟩)) = true) ↔
            (u r).testBit i.val = a.testBit i.val := by
          intro i
          have hmul : (r.val + 1 + 1) * n ≤ (m + 1) * n := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at hmul
          have hbit := encodeTupleBits_mul_add v r.succ i
          simp only [Fin.val_succ] at hbit
          have hEvalEq : ∀ {c d : ℕ} {hc : c < S n} {hd : d < S n}, c = d →
              (mkProgram (S n) (linesF n)).eval Unbounded.interpretation inp ⟨c, hc⟩ =
              (mkProgram (S n) (linesF n)).eval Unbounded.interpretation inp ⟨d, hd⟩ := fun h => by
            subst h; rfl
          rw [hmod]
          cases htb : a.testBit i.val
          · simp only [Bool.false_eq_true, ↓reduceIte, wireCastLE_gate, Wire.elim]
            rw [hEvalEq (hd := by dsimp [S, b5, b4, b3, b2]; omega)
              (show 1 + (((b3 n + r.val * B n + a - b3 n) / B n + 1) * n + i.val) =
                1 + ((r.val + 1) * n + i.val) by rw [hdiv])]
            have hg1 := (hG1 n inp ((r.val + 1) * n + i.val) (by omega)).1
            change (mkProgram (S n) (linesF n)).trace Unbounded.interpretation inp
              (.gate ⟨1 + ((r.val + 1) * n + i.val), _⟩) = true ↔ _
            rw [hg1, show inp ⟨(r.val + 1) * n + i.val, _⟩ = (u r).testBit i.val from hbit]
            cases (u r).testBit i.val <;> decide
          · simp only [↓reduceIte, wireCastLE_input, Wire.elim]
            have hinp_eq : inp ⟨((b3 n + r.val * B n + a - b3 n) / B n + 1) * n + i.val,
                by rw [hdiv]; omega⟩ = inp ⟨(r.val + 1) * n + i.val, by omega⟩ :=
              congrArg inp (Fin.ext (by dsimp only; rw [hdiv]))
            rw [hinp_eq,
              show inp ⟨(r.val + 1) * n + i.val, by omega⟩ = (u r).testBit i.val from hbit]
        constructor
        · intro hall
          refine Nat.eq_of_testBit_eq fun i => ?_
          by_cases hi : i < n
          · exact (hbit_eq ⟨i, hi⟩).mp (hall ⟨i, hi⟩)
          · rw [Nat.testBit_lt_two_pow (hult.trans_le
                (Nat.pow_le_pow_right (by decide) (by omega))),
              Nat.testBit_lt_two_pow (halt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
        · intro heq i
          exact (hbit_eq i).mpr (by rw [heq])
      · rw [dite_eq_right (by rw [hmod]; exact halt)]; dsimp only
        rw [Unbounded.interpretation_or]
        have hne : u r ≠ a := by omega
        simp [hne]
    have hG4_val : ∀ idx : Fin (N n),
        (mkProgram (S n) (linesF n)).trace Unbounded.interpretation inp
          (.gate ⟨b4 n + idx.val, by dsimp [S, b5]; omega⟩) =
          decide (ell x = idx.val / Bm n ∧ u = decTuple n (idx.val % Bm n)) := by
      intro idx
      change (mkProgram (S n) (linesF n)).eval Unbounded.interpretation inp ⟨b4 n + idx.val, _⟩ = _
      rw [← Program.lines_eval, lines_mkProgram, Line.eval]
      dsimp only [Line.mapWires, linesF]
      rw [dite_eq_right (by dsimp [b4, b3, b2]; omega),
        dite_eq_right (by dsimp [b4, b3]; omega),
        dite_eq_right (by dsimp [b4]; omega),
        dite_eq_right (by omega),
        dite_eq_left (by dsimp [b5]; omega)]
      dsimp only; rw [Unbounded.interpretation_and]; congr 1; apply propext
      have hLle : idx.val / Bm n ≤ n :=
        Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (hBmpos n)).mpr idx.isLt)
      constructor
      · intro hall
        have h0 := hall 0
        simp only [Function.comp_apply, Fin.val_zero, ↓reduceDIte,
          wireCastLE_gate, Wire.elim,
          Nat.add_sub_cancel_left] at h0
        change (mkProgram (S n) (linesF n)).trace Unbounded.interpretation inp
          (.gate ⟨b2 n + idx.val / Bm n, _⟩) = true at h0
        rw [hG2_val _ hLle, decide_eq_true_eq] at h0
        refine ⟨h0, funext fun r => ?_⟩
        have hr := hall r.succ
        simp only [Function.comp_apply, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte,
          Nat.add_sub_cancel, wireCastLE_gate, Wire.elim,
            Nat.add_sub_cancel_left] at hr
        change (mkProgram (S n) (linesF n)).trace Unbounded.interpretation inp
          (.gate ⟨b3 n + r.val * B n + decTuple n (idx.val % Bm n) r, _⟩) = true at hr
        rw [hG3_val r _ (hdec_lt n _ r), decide_eq_true_eq] at hr
        exact hr
      · rintro ⟨h0, hu_eq⟩ i
        cases i using Fin.cases with
        | zero =>
          simp only [Function.comp_apply, Fin.val_zero, ↓reduceDIte,
            wireCastLE_gate, Wire.elim,
            Nat.add_sub_cancel_left]
          change (mkProgram (S n) (linesF n)).trace Unbounded.interpretation inp
            (.gate ⟨b2 n + idx.val / Bm n, _⟩) = true
          rw [hG2_val _ hLle, decide_eq_true_eq]; exact h0
        | succ r =>
          simp only [Function.comp_apply, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte,
            Nat.add_sub_cancel, wireCastLE_gate, Wire.elim,
              Nat.add_sub_cancel_left]
          change (mkProgram (S n) (linesF n)).trace Unbounded.interpretation inp
            (.gate ⟨b3 n + r.val * B n + decTuple n (idx.val % Bm n) r, _⟩) = true
          rw [hG3_val r _ (hdec_lt n _ r), decide_eq_true_eq]; exact congrFun hu_eq r
    have heval : (C n).eval Unbounded.interpretation inp =
        fun j : Fin (B n) => (f (ell x) u).testBit j.val := by
      funext j
      change (mkProgram (S n) (linesF n)).eval Unbounded.interpretation inp ⟨b5 n + j.val, _⟩ = _
      rw [← Program.lines_eval, lines_mkProgram, Line.eval]
      dsimp only [Line.mapWires, linesF]
      rw [dite_eq_right (by dsimp [b5, b4, b3, b2]; omega),
        dite_eq_right (by dsimp [b5, b4, b3]; omega),
        dite_eq_right (by dsimp [b5, b4]; omega),
        dite_eq_right (by dsimp [b5]; omega),
        dite_eq_right (by omega)]
      dsimp only; rw [Unbounded.interpretation_or]
      simp only [Function.comp_apply, Nat.add_sub_cancel_left]
      have hiff : (∃ idx : Fin (N n),
          Wire.elim inp ((mkProgram (S n) (linesF n)).eval Unbounded.interpretation inp)
            (wireCastLE (Nat.le_of_lt (show b5 n + j.val < S n by dsimp [S]; omega))
              (if (f (idx.val / Bm n) (decTuple n (idx.val % Bm n))).testBit j.val = true then
                (.gate ⟨b4 n + idx.val, by have := idx.isLt; dsimp [b5]; omega⟩ :
                  Wire ((m + 1) * n) (b5 n + j.val))
              else .gate ⟨0, by dsimp [b5, b4, b3, b2]; omega⟩)) = true) ↔
          (f (ell x) u).testBit j.val = true := by
        constructor
        · rintro ⟨idx, hidx⟩
          cases htb : (f (idx.val / Bm n) (decTuple n (idx.val % Bm n))).testBit j.val
          · simp only [htb, Bool.false_eq_true, ↓reduceIte, wireCastLE_gate,
            Wire.elim] at hidx
            change (mkProgram (S n) (linesF n)).trace Unbounded.interpretation inp
              (.gate ⟨0, _⟩) = true at hidx
            rw [(hG0 n inp).1] at hidx; simp at hidx
          · simp only [htb, ↓reduceIte, wireCastLE_gate, Wire.elim] at hidx
            change (mkProgram (S n) (linesF n)).trace Unbounded.interpretation inp
              (.gate ⟨b4 n + idx.val, _⟩) = true at hidx
            rw [hG4_val idx, decide_eq_true_eq] at hidx
            rw [hidx.1, hidx.2]; exact htb
        · intro htb
          have hu_in : ∀ r : Fin m, u r < B n := by
            intro r
            by_contra hge; push Not at hge
            have hge' : (ell x + 1) ^ K ≤ u r :=
              (Nat.pow_le_pow_left (by omega) K).trans hge
            rw [hvan (ell x) u ⟨r, hge'⟩, Nat.zero_testBit] at htb
            simp at htb
          obtain ⟨t, htlt, htdec⟩ := henc_dec n u hu_in
          have hidx_lt : ell x * Bm n + t < N n := by
            have hmul : (ell x + 1) * Bm n ≤ (n + 1) * Bm n :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.succ_mul] at hmul; dsimp [N]; omega
          refine ⟨⟨ell x * Bm n + t, hidx_lt⟩, ?_⟩
          have hd : (ell x * Bm n + t) / Bm n = ell x := by
            rw [mul_comm, Nat.mul_add_div (hBmpos n), Nat.div_eq_of_lt htlt, add_zero]
          have hm : (ell x * Bm n + t) % Bm n = t := by
            rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt htlt]
          simp only [hd, hm, htdec, htb, ↓reduceIte, wireCastLE_gate, Wire.elim]
          change (mkProgram (S n) (linesF n)).trace Unbounded.interpretation inp
            (.gate ⟨b4 n + (ell x * Bm n + t), _⟩) = true
          rw [hG4_val ⟨ell x * Bm n + t, hidx_lt⟩, decide_eq_true_eq]
          exact ⟨hd.symm, by dsimp only; rw [hm]; exact htdec.symm⟩
      cases hb : (f (ell x) u).testBit j.val
      · exact decide_eq_false fun h => by
          have h1 : (f (ell x) u).testBit j.val = true := hiff.mp h
          rw [h1] at hb; simp at hb
      · exact decide_eq_true (hiff.mpr hb)
    rw [heval]
    have hell_le : ell (f (ell x) u) ≤ B n :=
      (hell (ell x) u).trans (Nat.pow_le_pow_left (by omega) K)
    exact decodeBitsNat_testBit_eq hell_le


/-- Every oracle in `F.circOracles` belongs to `NonUniformFAC0` whenever `F.level` and `F.edge`
vanish outside valid gate indices `< (n + 1)^F.k`. -/
theorem NormalFormACCircuitFamily.circOracles_subset_NonUniformFAC0
    (F : NormalFormACCircuitFamily)
    (hLevel : ∀ n a, (n + 1) ^ F.k ≤ a → F.level n a = 0)
    (hEdge : ∀ n a b, (n + 1) ^ F.k ≤ a ∨ (n + 1) ^ F.k ≤ b → F.edge n a b = false) :
    FuncClassSub F.circOracles NonUniformFAC0 := by
  intro p f hf
  match p with
  | 0 => exact hf.elim
  | 1 =>
    rcases hf with rfl
    have h := ellBoundedFunc_mem_NonUniformFAC0 (m := 0) (K := F.k)
      (fun L _ => F.outCount L) (fun _ _ ⟨r, _⟩ => Fin.elim0 r)
      (fun L _ => (ell_le_iff.mpr Nat.lt_two_pow_self).trans (F.outCount_le L))
    exact h
  | 2 =>
    rcases hf with (rfl | rfl) | ⟨e, he1, _, rfl⟩
    · -- `v 0 < ell (v 1)` is in `ACDL = FAC0 ⊆ NonUniformFAC0`.
      have hACDL : (fun v : Fin 2 → ℕ => if v 0 < ell (v 1) then 1 else 0) ∈ ACDL 2 := by
        have H := hasACDLCore_ACDL
        exact (H.sg (H.sub (H.ell (.proj 1)) (.proj 0))).of_eq fun v => by
          rw [sgNat_eq_ite]; split_ifs <;> omega
      rw [acdl_eq_fac0] at hACDL
      exact fac0_subset_NonUniformFAC0 2 hACDL
    · -- `ell (v 1) ≤ v 0 ∧ v 0 < 2 * ell (v 1)` is in `ACDL = FAC0 ⊆ NonUniformFAC0`.
      have hACDL : (fun v : Fin 2 → ℕ =>
          if ell (v 1) ≤ v 0 ∧ v 0 < 2 * ell (v 1) then 1 else 0) ∈ ACDL 2 := by
        have H := hasACDLCore_ACDL
        have hge : Generated acdlBase { hasODE2 := true, hasODE3 := true }
            (fun v : Fin 2 → ℕ => if ell (v 1) ≤ v 0 then 1 else 0) :=
          (H.sub (H.one 2) (H.sg (H.sub (H.ell (.proj 1)) (.proj 0)))).of_eq fun v => by
            rw [sgNat_eq_ite]; split_ifs <;> omega
        have hlt : Generated acdlBase { hasODE2 := true, hasODE3 := true }
            (fun v : Fin 2 → ℕ => if v 0 < 2 * ell (v 1) then 1 else 0) :=
          (H.sg (H.sub (H.twoMul (H.ell (.proj 1))) (.proj 0))).of_eq fun v => by
            rw [sgNat_eq_ite]; split_ifs <;> omega
        exact (H.ifNat hge (H.zero 2) hlt).of_eq fun v => by
          unfold ifNat; by_cases h1 : ell (v 1) ≤ v 0 <;> by_cases h2 : v 0 < 2 * ell (v 1) <;>
            simp [h1, h2]
      rw [acdl_eq_fac0] at hACDL
      exact fac0_subset_NonUniformFAC0 2 hACDL
    · -- `F.level (ell (v 1)) (v 0) = e` via `ellBoundedFunc_mem_NonUniformFAC0` + argument swap.
      have hswap := ellBoundedFunc_mem_NonUniformFAC0 (m := 1) (K := F.k)
        (fun L u => if F.level L (u 0) = e then 1 else 0)
        (fun L u ⟨r, hr⟩ => by
          rw [Fin.eq_zero r] at hr
          rw [hLevel L (u 0) hr, ite_eq_right (by omega)])
        (fun L u => by
          have hle1 : ell (if F.level L (u 0) = e then 1 else 0) ≤ 1 := by
            split_ifs <;> decide
          exact hle1.trans (Nat.one_le_pow _ _ (Nat.succ_pos L)))
      have hcomp := comp_mem_NonUniformFAC0
        (gs := ![fun v : Fin 2 → ℕ => v 1, fun v : Fin 2 → ℕ => v 0]) hswap
        (fun j : Fin 2 => by
          fin_cases j
          · exact linearFAC0_subset_NonUniformFAC0 2 (proj_mem_LinearCircClass _ _ _ 1)
          · exact linearFAC0_subset_NonUniformFAC0 2 (proj_mem_LinearCircClass _ _ _ 0))
      convert hcomp using 1; funext v; rfl
  | 3 =>
    rcases hf with rfl
    have h := ellBoundedFunc_mem_NonUniformFAC0 (m := 2) (K := F.k)
      (fun L u => if F.edge L (u 0) (u 1) = true then 1 else 0)
      (fun L u ⟨r, hr⟩ => by
        fin_cases r
        · rw [hEdge L (u 0) (u 1) (Or.inl hr)]; simp
        · rw [hEdge L (u 0) (u 1) (Or.inr hr)]; simp)
      (fun L u => by
        have hle1 : ell (if F.edge L (u 0) (u 1) = true then 1 else 0) ≤ 1 := by
          split_ifs <;> decide
        exact hle1.trans (Nat.one_le_pow _ _ (Nat.succ_pos L)))
    convert h using 1; funext v; rfl
  | _ + 4 => exact hf.elim

/-- **Remark** (`ArXiv_TCS.tex:2447-2450`, converse to Proposition `prop:dirACDL`):
if a function `f` belongs to `ACDLRel F.circOracles` for a polynomial-size constant-depth
normal-form circuit family `F` (whose `level` and `edge` vanish outside gate indices
`< (n + 1)^F.k`), then `f` is computable by a polynomial-size constant-depth circuit family
(`f ∈ NonUniformFAC0`). -/
theorem remark_converse_dirACDL (F : NormalFormACCircuitFamily)
    (hLevel : ∀ n a, (n + 1) ^ F.k ≤ a → F.level n a = 0)
    (hEdge : ∀ n a b, (n + 1) ^ F.k ≤ a ∨ (n + 1) ^ F.k ≤ b → F.edge n a b = false)
    {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : f ∈ ACDLRel F.circOracles p) :
    f ∈ NonUniformFAC0 p :=
  acdlRel_subset_NonUniformFAC0 (F.circOracles_subset_NonUniformFAC0 hLevel hEdge) p hf

/-! ### Part 3: Headline Summary Theorem -/

/-- **Main Headline Characterization Summary (`arXiv:2508.19392`)**:
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
1. `FAC⁰ = 𝒜₀ = 𝔸ℂ𝔻𝕃` together with all three `FAC⁰` ODE variants (`ACDLSmash`, `ACDLWk`, `ACDL4`);
2. `FTC⁰ = 𝒯𝒞₀ = 𝕋ℂ𝔻𝕃 = 𝕋ℂ𝔻𝕃* = 𝕋ℂ𝔻𝕃₁*`;
3. `FAC⁰ ⊊ FTC⁰` and `𝔸ℂ𝔻𝕃 ⊊ 𝕋ℂ𝔻𝕃*` via Håstad's parity lower bound. -/
theorem main_characterizations :
    (FAC0 = CloteA0 ∧ ACDL = FAC0 ∧ ACDLSmash = FAC0 ∧ ACDLWk = FAC0 ∧ ACDL4 = FAC0) ∧
    (FTC0 = CloteTC0 ∧ TCDL = FTC0 ∧ TCDLStar = FTC0 ∧ TCDL1Star = FTC0) ∧
    ((FuncClassSub FAC0 FTC0 ∧ FAC0 ≠ FTC0) ∧
      (FuncClassSub ACDL TCDLStar ∧ ACDL ≠ TCDLStar)) :=
  ⟨⟨fac0_eq_cloteA0, acdl_eq_fac0, acdlSmash_eq_fac0, acdlWk_eq_fac0, acdl4_eq_fac0⟩,
   ⟨ftc0_eq_cloteTC0, tcdl_eq_ftc0, tcdlStar_eq_ftc0, tcdl1Star_eq_ftc0⟩,
   ⟨fac0_ssubset_ftc0, acdl_ssubset_tcdlStar⟩⟩

end Papers.arxiv_2508_19392
