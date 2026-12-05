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

public import Papers.arxiv_2508_19392.UniformBase
public import Papers.arxiv_2508_19392.UniformBcount
public import Papers.arxiv_2508_19392.UniformCRN
public import Papers.arxiv_2508_19392.UniformFOCompile
import CslibFrontier.Logics.FirstOrder.Ordered.Multiplication
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clote's `𝒜₀ ⊆ FAC⁰` and Clote–Takeuti's `𝒯𝒞₀ ⊆ FTC⁰`

Instantiates the uniform `FO(≤, BIT)` compiler from `UniformFOCompile` on
`Cslib.Logic.FO.Ordered.multiplication` to realize `smash (x, y) = 2 ^ (ℓ(x) * ℓ(y))` in
`LinearFAC0`. Combining with `UniformBase`, `UniformComp`, `UniformCRN`, and `UniformBcount`
yields `CloteA0 ⊆ LinearFAC0 ⊆ FAC0`, `mul ∈ LinearFTC0`, and `CloteTC0 ⊆ LinearFTC0 ⊆ FTC0`.
-/

public section

namespace Papers.arxiv_2508_19392

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing Turing.MultiTapeTM
open FirstOrder FirstOrder.Language

/-! ### Part 3: `smash ∈ LinearFAC0` via `Cslib.Logic.FO.Ordered.multiplication` -/

private noncomputable def smashPhiMul : emptyOrdLang.BoundedFormula (Fin 3) 0 :=
  Cslib.Logic.FO.Ordered.multiplication Language.empty

private noncomputable def smashA : ℕ := 3 + foQuantDepth smashPhiMul

private theorem smashHA : 3 + 0 + foQuantDepth smashPhiMul ≤ smashA := by
  dsimp [smashA]; omega

private noncomputable def smashB : ℕ := foBlocks smashPhiMul

private theorem smashB_pos : 0 < smashB := foBlocks_pos smashPhiMul

private noncomputable def smashD : ℕ := foDepthBound smashPhiMul

private def smashOutLen (n : ℕ) : ℕ := 2 ^ (2 * ell n) + 1
private def smashSn (n : ℕ) : ℕ := 2 ^ (ell n + 1)
private def smashSn2 (n : ℕ) : ℕ := 2 ^ (2 * ell n + 2)
private def smashMulIdx (a b j n : ℕ) : ℕ := a + b * foDom n + j * foStride 2 n

private def smashB2 (n : ℕ) : ℕ := 1 + 2 * n
private def smashB3 (n : ℕ) : ℕ := 2 + 3 * n
private def smashB4 (n : ℕ) : ℕ := 3 + 4 * n
private noncomputable def smashB5 (n : ℕ) : ℕ := smashB4 n + smashB * foStride smashA n
private noncomputable def smashB6 (n : ℕ) : ℕ := smashB5 n + smashOutLen n * smashSn2 n
private noncomputable def smashS (n : ℕ) : ℕ := smashB6 n + smashOutLen n
private noncomputable def smashK : ℕ := 13 * smashA + smashB + 20

private theorem smashSn2_eq (n : ℕ) : smashSn2 n = smashSn n * smashSn n := by
  dsimp only [smashSn2, smashSn]; rw [← pow_add]; congr 1; ring

private theorem smashSn_pos (n : ℕ) : 0 < smashSn n := Nat.two_pow_pos _

private theorem smash_n1_le_Sn (n : ℕ) : n + 1 ≤ smashSn n := by
  have := add_two_pow_le_powTwo_ell 1 n; dsimp [smashSn]; simp at this; omega

private theorem smash_out_lt_dom (n : ℕ) : smashOutLen n < foDom n := by
  dsimp only [smashOutLen, foDom_eq, foWidth_eq]
  have : 2 ^ (2 * ell n + 9) = 512 * 2 ^ (2 * ell n) := by rw [pow_add]; ring
  have hp : 1 ≤ 2 ^ (2 * ell n) := Nat.one_le_pow _ _ (by decide)
  omega

private theorem smash_n_lt_dom (n : ℕ) : n < foDom n := by
  have h1 := lt_two_pow_ell n
  have h2 : 2 ^ ell n ≤ foDom n :=
    Nat.pow_le_pow_right (by decide) (by dsimp [foWidth_eq]; omega)
  omega

private theorem smashMulIdx_lt {a b j n : ℕ} (ha : a < foDom n) (hb : b < foDom n)
    (hj : j < foDom n) : smashMulIdx a b j n < foStride smashA n := by
  have h1 : smashMulIdx a b j n < foStride 3 n := by
    dsimp only [smashMulIdx]
    rw [foStride_eq_pow, foStride_eq_pow]
    have hsq : (foDom n) ^ 3 = (foDom n) * (foDom n) ^ 2 := by ring
    have h2 : a + b * foDom n < (foDom n) ^ 2 := by nlinarith
    have h3 : (j + 1) * (foDom n) ^ 2 ≤ (foDom n) * (foDom n) ^ 2 := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at h3; nlinarith
  have h3A : foStride 3 n ≤ foStride smashA n := by
    rw [foStride_eq_pow, foStride_eq_pow]
    exact Nat.pow_le_pow_right (foDom_pos n) (by dsimp [smashA]; omega)
  exact lt_of_lt_of_le h1 h3A

private theorem smashMulIdx_slots {a b j n : ℕ} (ha : a < foDom n) (hb : b < foDom n)
    (hj : j < foDom n) :
    getSlot 0 (smashMulIdx a b j n) n = a ∧
    getSlot 1 (smashMulIdx a b j n) n = b ∧
    getSlot 2 (smashMulIdx a b j n) n = j := by
  have hB := foDom_pos n
  dsimp only [getSlot_eq, smashMulIdx]
  have hS0 : foStride 0 n = 1 := by simp [foStride_eq]
  have hS1 : foStride 1 n = foDom n := by rw [foStride_eq_pow, pow_one]
  have hS2 : foStride 2 n = foDom n * foDom n := by rw [foStride_eq_pow, pow_two]
  refine ⟨?_, ?_, ?_⟩
  · rw [hS0, Nat.div_one, hS2]
    have hrew : a + b * foDom n + j * (foDom n * foDom n) =
        a + foDom n * (b + j * foDom n) := by ring
    rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  · rw [hS1, hS2]
    have hrew : a + b * foDom n + j * (foDom n * foDom n) =
        a + foDom n * (b + j * foDom n) := by ring
    rw [hrew, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt ha, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  · rw [hS2]
    have h2 : a + b * foDom n < foDom n * foDom n := by nlinarith
    rw [mul_comm j, Nat.add_mul_div_left _ _ (mul_pos hB hB), Nat.div_eq_of_lt h2, zero_add,
      Nat.mod_eq_of_lt hj]

private noncomputable def smashLines (n : ℕ) (g : Fin (smashS n)) :
    Line Unbounded.signature (2 * n) g.val :=
  if hg0 : g.val = 0 then ⟨.or 0, Fin.elim0⟩
  else if hg1 : g.val < smashB2 n then
    ⟨.not, fun _ => .input ⟨g.val - 1, by dsimp [smashB2] at hg1; omega⟩⟩
  else if hg2 : g.val < smashB3 n then
    let a := g.val - smashB2 n
    if ha0 : a = 0 then
      ⟨.and n, fun i => .gate ⟨1 + i.val, by
        have hi : i.val < n := i.isLt; dsimp [smashB2] at hg1 a ha0; omega⟩⟩
    else
      let k := a - 1
      ⟨.and (n - k), fun i =>
        if i.val = 0 then .input ⟨k, by dsimp [k, a, smashB2, smashB3] at hg1 hg2 ha0 ⊢; omega⟩
        else .gate ⟨1 + (k + i.val), by
          have hi : i.val < n - k := i.isLt
          dsimp [k, a, smashB2, smashB3] at hg1 hg2 ha0 hi ⊢; omega⟩⟩
  else if hg3 : g.val < smashB4 n then
    let b := g.val - smashB3 n
    if hb0 : b = 0 then
      ⟨.and n, fun i => .gate ⟨1 + (n + i.val), by
        have hi : i.val < n := i.isLt; dsimp [b, smashB3] at hg2 hb0 ⊢; omega⟩⟩
    else
      let k := b - 1
      ⟨.and (n - k), fun i =>
        if i.val = 0 then .input ⟨n + k, by dsimp [k, b, smashB3, smashB4] at hg2 hg3 hb0 ⊢; omega⟩
        else .gate ⟨1 + (n + (k + i.val)), by
          have hi : i.val < n - k := i.isLt
          dsimp [k, b, smashB3, smashB4] at hg2 hg3 hb0 hi ⊢; omega⟩⟩
  else if hg4 : g.val < smashB5 n then
    let r : Fin (smashB * foStride smashA n) :=
      ⟨g.val - smashB4 n, by dsimp [smashB5] at hg4; omega⟩
    let sub := linesFO smashA smashPhiMul smashHA n r
    ⟨sub.op, fun i => match sub.wires i with
      | .input idx => Fin.elim0 (Fin.cast (Nat.zero_mul n) idx)
      | .gate m => .gate ⟨smashB4 n + m.val, by have := m.isLt; dsimp [r] at this; omega⟩⟩
  else if hg5 : g.val < smashB6 n then
    let u := g.val - smashB5 n
    let j := u / smashSn2 n
    let rem := u % smashSn2 n
    let a := rem / smashSn n
    let b := rem % smashSn n
    if hab : a ≤ n ∧ b ≤ n then
      ⟨.and 3, fun i =>
        if i.val = 0 then .gate ⟨smashB2 n +
          a, by dsimp [smashB5, smashB4, smashB3, smashB2] at hg4 ⊢; omega⟩
        else if i.val =
          1 then .gate ⟨smashB3 n + b, by dsimp [smashB5, smashB4, smashB3] at hg4 ⊢; omega⟩
        else .gate ⟨smashB4 n + ((smashB - 1) * foStride smashA n + smashMulIdx a b j n), by
          have hjlt : j < smashOutLen n := by
            have hu : u < smashOutLen n * smashSn2 n := by dsimp [u, smashB6] at hg5 ⊢; omega
            exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr hu
          have hmlt := smashMulIdx_lt (lt_of_le_of_lt hab.1 (smash_n_lt_dom n))
            (lt_of_le_of_lt hab.2 (smash_n_lt_dom n)) (lt_trans hjlt (smash_out_lt_dom n))
          have hW : (smashB - 1 + 1) * foStride smashA n = smashB * foStride smashA n := by
            rw [Nat.sub_add_cancel smashB_pos]
          rw [Nat.succ_mul] at hW; dsimp [smashB5] at hg4; omega⟩⟩
    else ⟨.or 0, Fin.elim0⟩
  else
    let j := g.val - smashB6 n
    ⟨.or (smashSn2 n), fun i =>
      .gate ⟨smashB5 n + j * smashSn2 n + i.val, by
        have hj : j < smashOutLen n := by have hg := g.isLt; dsimp [smashS] at hg; dsimp [j]; omega
        have hi : i.val < smashSn2 n := i.isLt
        have hmul : (j + 1) * smashSn2 n ≤ smashOutLen n * smashSn2 n := Nat.mul_le_mul_right _ hj
        rw [Nat.succ_mul] at hmul; dsimp [smashB6] at hg5; omega⟩⟩

private noncomputable def smashOuts (n : ℕ) (j : Fin (smashOutLen n)) : Wire (2 * n) (smashS n) :=
  .gate ⟨smashB6 n + j.val, by dsimp [smashS]; omega⟩

private noncomputable def smashCirc (n : ℕ) : Circuit Unbounded.signature (2 * n) (smashOutLen n) :=
  ⟨mkProgram (smashS n) (smashLines n), smashOuts n⟩

private theorem smash_mulSub (n : ℕ) (inp : BitString (2 * n)) :
    let zeroInp : Fin (0 * n) → Bool := fun i => Fin.elim0 (Fin.cast (Nat.zero_mul n) i)
    (∀ r : Fin (smashB * foStride smashA n),
      (mkProgram (smashS n) (smashLines n)).trace Unbounded.interpretation inp
        (.gate ⟨smashB4 n + r.val, by dsimp [smashS, smashB6, smashB5]; omega⟩) =
      (mkProgram (smashB * foStride smashA n) (linesFO smashA smashPhiMul smashHA n)).trace
        Unbounded.interpretation zeroInp (.gate r)) ∧
    (∀ r : Fin (smashB * foStride smashA n),
      (mkProgram (smashS n) (smashLines n)).depths
        ⟨smashB4 n + r.val, by dsimp [smashS, smashB6, smashB5]; omega⟩ ≤
      0 + (mkProgram (smashB * foStride smashA n)
        (linesFO smashA smashPhiMul smashHA n)).depths r) := by
  let zeroInp : Fin (0 * n) → Bool := fun i => Fin.elim0 (Fin.cast (Nat.zero_mul n) i)
  let zeroInMap : Fin (0 * n) → Wire (2 * n) (smashB4 n) := fun i =>
    Fin.elim0 (Fin.cast (Nat.zero_mul n) i)
  have hm : ∀ r : Fin (smashB * foStride smashA n),
      smashLines n ⟨smashB4 n + r.val, by dsimp [smashS, smashB6, smashB5]; omega⟩ =
        ⟨(linesFO smashA smashPhiMul smashHA n r).op, fun i =>
          match (linesFO smashA smashPhiMul smashHA n r).wires i with
          | .input idx => Fin.elim0 (Fin.cast (Nat.zero_mul n) idx)
          | .gate m => .gate ⟨smashB4 n + m.val, Nat.add_lt_add_left m.isLt _⟩⟩ := fun r => by
    dsimp only [smashLines]
    rw [dite_eq_right (by dsimp [smashB4]; omega),
      dite_eq_right (by dsimp [smashB4, smashB2]; omega),
      dite_eq_right (by dsimp [smashB4, smashB3]; omega),
      dite_eq_right (by omega),
      dite_eq_left (by dsimp [smashB5]; omega)]
    have hstep : ∀ (r' : Fin (smashB * foStride smashA n)) (hr' : r' = r),
        (⟨(linesFO smashA smashPhiMul smashHA n r').op, fun i =>
          match (linesFO smashA smashPhiMul smashHA n r').wires i with
          | .input idx => Fin.elim0 (Fin.cast (Nat.zero_mul n) idx)
          | .gate m => .gate ⟨smashB4 n + m.val,
              Nat.add_lt_add_left (lt_of_lt_of_eq m.isLt (congrArg Fin.val hr')) _⟩⟩ :
          Line Unbounded.signature (2 * n) (smashB4 n + r.val)) =
        ⟨(linesFO smashA smashPhiMul smashHA n r).op, fun i =>
          match (linesFO smashA smashPhiMul smashHA n r).wires i with
          | .input idx => Fin.elim0 (Fin.cast (Nat.zero_mul n) idx)
          | .gate m => .gate ⟨smashB4 n + m.val, Nat.add_lt_add_left m.isLt _⟩⟩ := by
      intro r' hr'; subst hr'; rfl
    exact hstep ⟨smashB4 n + r.val - smashB4 n, by rw [Nat.add_sub_cancel_left]; exact r.isLt⟩
      (Fin.ext (by simp))
  have hop : ∀ r : Fin (smashB * foStride smashA n),
      (smashLines n ⟨smashB4 n + r.val, by dsimp [smashS, smashB6, smashB5]; omega⟩).op =
        ((mkProgram (smashB * foStride smashA n)
          (linesFO smashA smashPhiMul smashHA n)).lines r).op := fun r => by
    have hL := lines_mkProgram (smashB * foStride smashA n)
      (linesFO smashA smashPhiMul smashHA n) r
    rw [congrArg Line.op (hm r), hL]; rfl
  have hIn : ∀ (r : Fin (smashB * foStride smashA n))
      (i : Fin (smashLines n ⟨smashB4 n +
        r.val, by dsimp [smashS, smashB6, smashB5]; omega⟩).op.arity)
      (idx : Fin (0 * n)),
      ((mkProgram (smashB * foStride smashA n)
        (linesFO smashA smashPhiMul smashHA n)).lines r).wires
        (Fin.cast (congrArg Unbounded.Op.arity (hop r)) i) = .input idx →
      (smashLines n ⟨smashB4 n + r.val, by dsimp [smashS, smashB6, smashB5]; omega⟩).wires i =
        wireCastLE (Nat.le_add_right (smashB4 n) r.val) (zeroInMap idx) :=
    fun _ _ idx _ => Fin.elim0 (Fin.cast (Nat.zero_mul n) idx)
  have hGt : ∀ (r : Fin (smashB * foStride smashA n))
      (i : Fin (smashLines n ⟨smashB4 n +
        r.val, by dsimp [smashS, smashB6, smashB5]; omega⟩).op.arity)
      (m : Fin (smashB * foStride smashA n)),
      ((mkProgram (smashB * foStride smashA n)
        (linesFO smashA smashPhiMul smashHA n)).lines r).wires
        (Fin.cast (congrArg Unbounded.Op.arity (hop r)) i) = .gate m →
      ∃ hlt : smashB4 n + m.val < smashB4 n + r.val,
        (smashLines n ⟨smashB4 n + r.val, by dsimp [smashS, smashB6, smashB5]; omega⟩).wires i =
          .gate ⟨smashB4 n + m.val, hlt⟩ := fun r i m hw => by
    have h := line_wires_of_eq (hm r) i; dsimp only at h
    have hL := line_wires_of_eq (lines_mkProgram (smashB * foStride smashA n)
      (linesFO smashA smashPhiMul smashHA n) r) (Fin.cast (congrArg Unbounded.Op.arity (hop r)) i)
    rw [hL] at hw; dsimp only [Line.mapWires, Function.comp_apply] at hw
    cases hw0 : (linesFO smashA smashPhiMul smashHA n r).wires
        (Fin.cast (congrArg Unbounded.Op.arity (congrArg Line.op (hm r))) i) with
    | input idx => exact Fin.elim0 (Fin.cast (Nat.zero_mul n) idx)
    | gate m0 =>
      rw [hw0] at h
      have hw0' : (linesFO smashA smashPhiMul smashHA n r).wires
          (Fin.cast (congrArg Unbounded.Op.arity
            (congrArg Line.op (lines_mkProgram (smashB * foStride smashA n)
              (linesFO smashA smashPhiMul smashHA n) r)))
            (Fin.cast (congrArg Unbounded.Op.arity (hop r)) i)) = .gate m0 :=
        (congrArg (linesFO smashA smashPhiMul smashHA n r).wires (Fin.ext rfl)).trans hw0
      rw [hw0'] at hw; simp only [wireCastLE_gate] at hw; cases hw
      exact ⟨_, h⟩
  exact ⟨trace_mkProgram_subblock Unbounded.interpretation inp (smashLines n) _ (smashB4 n)
      (by dsimp [smashS, smashB6, smashB5]; omega) zeroInMap zeroInp
      (fun idx => Fin.elim0 (Fin.cast (Nat.zero_mul n) idx)) hop hIn hGt,
    depths_mkProgram_subblock_le (smashLines n) _ (smashB4 n) 0
      (by dsimp [smashS, smashB6, smashB5]; omega) zeroInMap
      (fun idx => Fin.elim0 (Fin.cast (Nat.zero_mul n) idx)) hop hIn hGt⟩

private theorem smash_size_poly (n : ℕ) : 2 * n + smashS n + 3 ≤ (n + 2) ^ smashK := by
  have hW13 : foStride smashA n ≤ (n + 2) ^ (13 * smashA) := by
    simpa [foStride_eq, show 2 * (2 * smashA) + 9 * smashA = 13 * smashA by omega] using
      powTwo_mul_ell_le_pow (2 * smashA) (9 * smashA) n
  have hOut : smashOutLen n ≤ (n + 2) ^ 5 := by
    have h : 2 ^ (2 * ell n) ≤ (n + 2) ^ 4 := by simpa using powTwo_mul_ell_le_pow 2 0 n
    have h1 : 1 ≤ (n + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
    have h5 : (n + 2) ^ 5 = (n + 2) * (n + 2) ^ 4 := by ring
    dsimp [smashOutLen]; nlinarith
  have hSn2 : smashSn2 n ≤ (n + 2) ^ 6 := powTwo_mul_ell_le_pow 2 2 n
  have hmul : smashOutLen n * smashSn2 n ≤ (n + 2) ^ 11 := by
    calc smashOutLen n * smashSn2 n ≤ (n + 2) ^ 5 * (n + 2) ^ 6 := Nat.mul_le_mul hOut hSn2
      _ = (n + 2) ^ 11 := by rw [← pow_add]
  have hBase : 1 ≤ (n + 2) ^ (13 * smashA + 11) := Nat.one_le_pow _ _ (by omega)
  have h1 : 2 * n + smashS n + 3 ≤ (smashB + 14) * (n + 2) ^ (13 * smashA + 11) := by
    dsimp only [smashS, smashB6, smashB5, smashB4]
    have ha1 : foStride smashA n ≤ (n + 2) ^ (13 * smashA + 11) :=
      hW13.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hmulB : smashB * foStride smashA n ≤ smashB * (n + 2) ^ (13 * smashA + 11) :=
      Nat.mul_le_mul_left _ ha1
    have ha2 : smashOutLen n * smashSn2 n ≤ (n + 2) ^ (13 * smashA + 11) :=
      hmul.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have ha3 : smashOutLen n ≤ (n + 2) ^ (13 * smashA + 11) :=
      hOut.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have ha4 : n ≤ (n + 2) ^ (13 * smashA + 11) :=
      (show n ≤ (n + 2) ^ 1 by simp).trans (Nat.pow_le_pow_right (by omega) (by omega))
    linarith
  have hB : ∀ m, m + 14 ≤ 2 ^ (m + 6) := fun m => by
    induction m with
    | zero => decide
    | succ m ih => rw [pow_succ']; omega
  calc 2 * n + smashS n + 3
      ≤ (smashB + 14) * (n + 2) ^ (13 * smashA + 11) := h1
    _ ≤ (n + 2) ^ (smashB + 6) * (n + 2) ^ (13 * smashA + 11) :=
        Nat.mul_le_mul_right _ ((hB smashB).trans (Nat.pow_le_pow_left (by omega) _))
    _ = (n + 2) ^ (smashB + 6 + (13 * smashA + 11)) := (pow_add _ _ _).symm
    _ ≤ (n + 2) ^ smashK := Nat.pow_le_pow_right (by omega) (by dsimp [smashK]; omega)

private theorem smash_cid_W : ComputableInDegree (fun n => foStride smashA n) encNat encNat 1 1 :=
  cid_powTwoMulEll (2 * smashA) (9 * smashA)

private theorem smash_cid_out : ComputableInDegree smashOutLen encNat encNat 1 1 :=
  (ComputableInDegree.natAdd.comp
    ((cid_powTwoMulEll 2 0).prod (ComputableInDegree.const 1))).mono

private theorem smash_cid_b2 : ComputableInDegree smashB2 encNat encNat 1 1 :=
  (ComputableInDegree.natAdd.comp ((ComputableInDegree.const 1).prod (cid_constMul 2))).mono

private theorem smash_cid_b3 : ComputableInDegree smashB3 encNat encNat 1 1 :=
  (ComputableInDegree.natAdd.comp ((ComputableInDegree.const 2).prod (cid_constMul 3))).mono

private theorem smash_cid_b4 : ComputableInDegree smashB4 encNat encNat 1 1 :=
  (ComputableInDegree.natAdd.comp ((ComputableInDegree.const 3).prod (cid_constMul 4))).mono

private theorem smash_cid_b5 : ComputableInDegree smashB5 encNat encNat 1 1 :=
  (ComputableInDegree.natAdd.comp
    (smash_cid_b4.prod ((cid_constMul smashB).comp smash_cid_W))).mono

private theorem smash_cid_b6 : ComputableInDegree smashB6 encNat encNat 1 1 :=
  (ComputableInDegree.natAdd.comp
    (smash_cid_b5.prod ((cid_shiftLeftByEll 2 2).comp
      (smash_cid_out.prod ComputableInDegree.id')))).mono

private theorem smash_cid_S : ComputableInDegree smashS encNat encNat 1 1 :=
  (ComputableInDegree.natAdd.comp (smash_cid_b6.prod smash_cid_out)).mono

private theorem smash_depth_le (n : ℕ) : (smashCirc n).depth ≤ max 2 smashD + 2 := by
  have hDepAt : ∀ g : Fin (smashS n),
      (mkProgram (smashS n) (smashLines n)).depths g =
        ((mkProgram (smashS n) (smashLines n)).lines g).depth
          (mkProgram (smashS n) (smashLines n)).wireDepths :=
    program_depths_eq (mkProgram (smashS n) (smashLines n))
  have hG1 : ∀ i (hi : i < 2 * n),
      (mkProgram (smashS n) (smashLines n)).depths
        ⟨1 + i, by dsimp [smashS, smashB6, smashB5, smashB4]; omega⟩ ≤ 1 := by
    intro i hi
    rw [hDepAt, lines_mkProgram]
    dsimp only [Line.depth, Line.mapWires, smashLines]
    rw [dite_eq_right (by omega), dite_eq_left (by dsimp [smashB2]; omega)]
    dsimp only
    exact Nat.add_le_add_right (foldl_max_le _ 0 0 le_rfl fun _ => le_rfl) 1
  have hG2 : ∀ a (ha : a ≤ n),
      (mkProgram (smashS n) (smashLines n)).depths
        ⟨smashB2 n + a, by dsimp [smashS, smashB6, smashB5, smashB4, smashB2]; omega⟩ ≤ 2 := by
    intro a ha
    rw [hDepAt, lines_mkProgram]
    dsimp only [Line.depth, Line.mapWires, smashLines]
    rw [dite_eq_right (by dsimp [smashB2]; omega), dite_eq_right (by omega),
      dite_eq_left (by dsimp [smashB2, smashB3]; omega)]
    by_cases ha0 : a = 0
    · rw [dite_eq_left (by omega)]; dsimp only
      exact Nat.add_le_add_right
        (foldl_max_le _ 0 1 (by omega) fun i => by
          have hi : i.val < n := i.isLt
          simpa [Program.wireDepths, Function.comp_apply, Wire.elim] using
            hG1 i.val (by omega)) 1
    · rw [dite_eq_right (by omega)]; dsimp only
      exact Nat.add_le_add_right
        (foldl_max_le _ 0 1 (by omega) fun i => by
          have hi : i.val < n - (smashB2 n + a - smashB2 n - 1) := i.isLt
          dsimp only [Program.wireDepths, wireCastLE_input, wireCastLE_gate, Function.comp_apply,
            Wire.elim]
          split_ifs
          · exact Nat.zero_le 1
          · simpa [Program.wireDepths, Function.comp_apply, Wire.elim] using
              hG1 (smashB2 n + a - smashB2 n - 1 + i.val) (by omega)) 1
  have hG3 : ∀ b (hb : b ≤ n),
      (mkProgram (smashS n) (smashLines n)).depths
        ⟨smashB3 n + b, by dsimp [smashS, smashB6, smashB5, smashB4, smashB3]; omega⟩ ≤ 2 := by
    intro b hb
    rw [hDepAt, lines_mkProgram]
    dsimp only [Line.depth, Line.mapWires, smashLines]
    rw [dite_eq_right (by dsimp [smashB3]; omega),
      dite_eq_right (by dsimp [smashB2, smashB3]; omega),
      dite_eq_right (by omega), dite_eq_left (by dsimp [smashB3, smashB4]; omega)]
    by_cases hb0 : b = 0
    · rw [dite_eq_left (by omega)]; dsimp only
      exact Nat.add_le_add_right
        (foldl_max_le _ 0 1 (by omega) fun i => by
          have hi : i.val < n := i.isLt
          simpa [Program.wireDepths, Function.comp_apply, Wire.elim] using
            hG1 (n + i.val) (by omega)) 1
    · rw [dite_eq_right (by omega)]; dsimp only
      exact Nat.add_le_add_right
        (foldl_max_le _ 0 1 (by omega) fun i => by
          have hi : i.val < n - (smashB3 n + b - smashB3 n - 1) := i.isLt
          dsimp only [Program.wireDepths, wireCastLE_input, wireCastLE_gate, Function.comp_apply,
            Wire.elim]
          split_ifs
          · exact Nat.zero_le 1
          · simpa [Program.wireDepths, Function.comp_apply, Wire.elim] using
              hG1 (n + (smashB3 n + b - smashB3 n - 1 + i.val)) (by omega)) 1
  have hG5 : ∀ (j : Fin (smashOutLen n)) (i : Fin (smashSn2 n)),
      (mkProgram (smashS n) (smashLines n)).depths
        ⟨smashB5 n + j.val * smashSn2 n + i.val, by
          have hmul : (j.val + 1) * smashSn2 n ≤ smashOutLen n * smashSn2 n :=
            Nat.mul_le_mul_right _ j.isLt
          rw [Nat.succ_mul] at hmul; dsimp [smashS, smashB6]; omega⟩ ≤ max 2 smashD + 1 := by
    intro j i
    rw [hDepAt, lines_mkProgram]
    dsimp only [Line.depth, Line.mapWires, smashLines]
    rw [dite_eq_right (by dsimp [smashB5, smashB4]; omega),
      dite_eq_right (by dsimp [smashB5, smashB4, smashB2]; omega),
      dite_eq_right (by dsimp [smashB5, smashB4, smashB3]; omega),
      dite_eq_right (by dsimp [smashB5]; omega),
      dite_eq_right (by omega),
      dite_eq_left (by
        have hmul : (j.val + 1) * smashSn2 n ≤ smashOutLen n * smashSn2 n :=
          Nat.mul_le_mul_right _ j.isLt
        rw [Nat.succ_mul] at hmul; dsimp [smashB6]; omega)]
    by_cases hab :
        (smashB5 n + j.val * smashSn2 n + i.val - smashB5 n) % smashSn2 n / smashSn n ≤ n ∧
        (smashB5 n + j.val * smashSn2 n + i.val - smashB5 n) % smashSn2 n % smashSn n ≤ n
    · rw [dite_eq_left hab]; dsimp only
      refine Nat.add_le_add_right
        (foldl_max_le _ 0 (max 2 smashD) (Nat.zero_le _) fun c => by
          dsimp only [Program.wireDepths, wireCastLE_input, wireCastLE_gate, Function.comp_apply,
            Wire.elim]
          by_cases hc0 : c.val = 0
          · rw [ite_eq_left hc0]; exact (hG2 _ hab.1).trans (le_max_left _ _)
          · rw [ite_eq_right hc0]
            by_cases hc1 : c.val = 1
            · rw [ite_eq_left hc1]; exact (hG3 _ hab.2).trans (le_max_left _ _)
            · rw [ite_eq_right hc1]
              have hdiv : (smashB5 n + j.val * smashSn2 n + i.val - smashB5 n) / smashSn2 n =
                  j.val := by
                rw [Nat.add_assoc, Nat.add_sub_cancel_left, mul_comm,
                  Nat.mul_add_div (show 0 < smashSn2 n from Nat.two_pow_pos _),
                  Nat.div_eq_of_lt i.isLt, add_zero]
              have hjlt : (smashB5 n + j.val * smashSn2 n + i.val - smashB5 n) / smashSn2 n <
                  smashOutLen n := by rw [hdiv]; exact j.isLt
              have hmlt := smashMulIdx_lt (lt_of_le_of_lt hab.1 (smash_n_lt_dom n))
                (lt_of_le_of_lt hab.2 (smash_n_lt_dom n)) (lt_trans hjlt (smash_out_lt_dom n))
              have hW : (smashB - 1 + 1) * foStride smashA n = smashB * foStride smashA n := by
                rw [Nat.sub_add_cancel smashB_pos]
              rw [Nat.succ_mul] at hW
              have hrlt : (smashB - 1) * foStride smashA n +
                  smashMulIdx
                    ((smashB5 n + j.val * smashSn2 n + i.val - smashB5 n) % smashSn2 n / smashSn n)
                    ((smashB5 n + j.val * smashSn2 n + i.val - smashB5 n) % smashSn2 n % smashSn n)
                    ((smashB5 n + j.val * smashSn2 n + i.val - smashB5 n) / smashSn2 n) n <
                  smashB * foStride smashA n := by omega
              have hsub := (smash_mulSub n (fun _ => false)).2 ⟨_, hrlt⟩
              have hd := (fo_depth_and_trace smashA smashPhiMul smashHA n).1 ⟨_, hrlt⟩
              change (mkProgram (smashS n) (smashLines n)).depths ⟨smashB4 n + _, _⟩ ≤ max 2 smashD
              dsimp only [smashD, smashB] at hsub hd ⊢; omega) 1
    · rw [dite_eq_right hab]; dsimp only
      exact Nat.add_le_add_right (foldl_max_le _ 0 (max 2 smashD) (Nat.zero_le _) fun c =>
        Fin.elim0 c) 1
  refine circuit_depth_le_of_forall (smashCirc n) (max 2 smashD + 2) fun j => ?_
  change (mkProgram (smashS n) (smashLines n)).depths ⟨smashB6 n + j.val, _⟩ ≤ max 2 smashD + 2
  rw [hDepAt, lines_mkProgram]
  dsimp only [Line.depth, Line.mapWires, smashLines]
  rw [dite_eq_right (by dsimp [smashB6, smashB5, smashB4]; omega),
    dite_eq_right (by dsimp [smashB6, smashB5, smashB4, smashB2]; omega),
    dite_eq_right (by dsimp [smashB6, smashB5, smashB4, smashB3]; omega),
    dite_eq_right (by dsimp [smashB6, smashB5]; omega),
    dite_eq_right (by dsimp [smashB6]; omega),
    dite_eq_right (by omega)]
  dsimp only
  exact Nat.add_le_add_right
    (foldl_max_le _ 0 (max 2 smashD + 1) (Nat.zero_le _) fun i => by
      have h := hG5 j i
      simpa only [Program.wireDepths, wireCastLE_input, wireCastLE_gate, Function.comp_apply,
        Wire.elim,
        Nat.add_sub_cancel_left] using h) 1

private theorem smash_arity_le (n : ℕ) (g : Fin (smashCirc n).size) :
    ((smashCirc n).program.lines g).op.arity ≤ (n + 2) ^ smashK := by
  rcases g with ⟨gv, hgv⟩
  change ((mkProgram (smashS n) (smashLines n)).lines ⟨gv, hgv⟩).op.arity ≤ (n + 2) ^ smashK
  rw [lines_mkProgram, Line.mapWires_op]
  have hs := smash_size_poly n
  dsimp only [smashLines]
  by_cases hg0 : gv = 0
  · rw [dite_eq_left hg0]; exact Nat.zero_le _
  · rw [dite_eq_right hg0]
    by_cases hg1 : gv < smashB2 n
    · rw [dite_eq_left hg1]; exact Nat.one_le_pow _ _ (by omega)
    · rw [dite_eq_right hg1]
      by_cases hg2 : gv < smashB3 n
      · rw [dite_eq_left hg2]
        split_ifs <;>
          (dsimp [Unbounded.Op.arity, smashS, smashB6, smashB5, smashB4] at hs ⊢; omega)
      · rw [dite_eq_right hg2]
        by_cases hg3 : gv < smashB4 n
        · rw [dite_eq_left hg3]
          split_ifs <;>
            (dsimp [Unbounded.Op.arity, smashS, smashB6, smashB5, smashB4] at hs ⊢; omega)
        · rw [dite_eq_right hg3]
          by_cases hg4 : gv < smashB5 n
          · rw [dite_eq_left hg4]
            have har := (fo_depth_and_trace smashA smashPhiMul smashHA n).2.1
              ⟨gv - smashB4 n, by dsimp [smashB5, smashB] at hg4 ⊢; omega⟩
            rw [lines_mkProgram, Line.mapWires_op] at har
            have hdom : foDom n ≤ (n + 2) ^ 13 := by
              simpa [foDom_eq, foWidth_eq] using powTwo_mul_ell_le_pow 2 9 n
            exact har.trans (hdom.trans
              (Nat.pow_le_pow_right (by omega) (by dsimp [smashK]; omega)))
          · rw [dite_eq_right hg4]
            by_cases hg5 : gv < smashB6 n
            · rw [dite_eq_left hg5]
              split_ifs <;>
                (dsimp [Unbounded.Op.arity, smashS, smashB6, smashB5, smashB4] at hs ⊢; omega)
            · rw [dite_eq_right hg5]
              have hSn2 : smashSn2 n ≤ (n + 2) ^ 6 := powTwo_mul_ell_le_pow 2 2 n
              exact hSn2.trans (Nat.pow_le_pow_right (by omega) (by dsimp [smashK]; omega))

private lemma smash_not_hab_decide_false {g n : ℕ}
    (hab : ¬((g - smashB5 n) % smashSn2 n / smashSn n ≤ n ∧
      (g - smashB5 n) % smashSn2 n % smashSn n ≤ n)) :
    (decide ((g - smashB5 n) % 2 ^ (2 * ell n + 2) / 2 ^ (ell n + 1) ≤ n) &&
      decide ((g - smashB5 n) % 2 ^ (2 * ell n + 2) % 2 ^ (ell n + 1) ≤ n)) = false := by
  by_contra ht
  simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at ht
  exact hab ht

private theorem smash_cid_gateKind :
    ComputableInDegree (fun q : ℕ × ℕ => circGateKind unboundedOpKind smashCirc q.2 q.1)
      (encPair encNat encNat) encNat 1 1 := by
  obtain ⟨hk_mul, _, _⟩ := fo_dcl smashA smashPhiMul smashHA
  have hg : ComputableInDegree (fun q : ℕ × ℕ => q.1) (encPair encNat encNat) encNat 1 1 :=
    ComputableInDegree.fst encNat encNat
  have hn : ComputableInDegree (fun q : ℕ × ℕ => q.2) (encPair encNat encNat) encNat 1 1 :=
    ComputableInDegree.snd encNat encNat
  have hMulK := (hk_mul.comp ((cid_natSub.comp (hg.prod (smash_cid_b4.comp hn))).prod hn)).mono
    (d' := 1) (e' := 1)
  have hrem5 := ((cid_modByPowTwoMulEll 2 2).comp
    ((cid_natSub.comp (hg.prod (smash_cid_b5.comp hn))).prod hn)).mono (d' := 1) (e' := 1)
  have ha5 := ((cid_divByPowTwoMulEll 1 1).comp (hrem5.prod hn)).mono (d' := 1) (e' := 1)
  have hb5 := ((cid_modByPowTwoMulEll 1 1).comp (hrem5.prod hn)).mono (d' := 1) (e' := 1)
  have hab5 := (cid_boolAnd.comp ((cid_natLe.comp (ha5.prod hn)).prod
    (cid_natLe.comp (hb5.prod hn)))).mono (d' := 1) (e' := 1)
  have h5K : ComputableInDegree _ (encPair encNat encNat) encNat 1 1 :=
    (cid_ite hab5 (ComputableInDegree.const 1) (ComputableInDegree.const 2)).mono
  have hfn := cid_ite (cid_natLt.comp (hg.prod (smash_cid_S.comp hn)))
    (cid_ite (cid_natEq.comp (hg.prod (ComputableInDegree.const 0)))
      (ComputableInDegree.const 2)
      (cid_ite (cid_natLt.comp (hg.prod (smash_cid_b2.comp hn))) (ComputableInDegree.const 0)
        (cid_ite (cid_natLt.comp (hg.prod (smash_cid_b3.comp hn))) (ComputableInDegree.const 1)
          (cid_ite (cid_natLt.comp (hg.prod (smash_cid_b4.comp hn))) (ComputableInDegree.const 1)
            (cid_ite (cid_natLt.comp (hg.prod (smash_cid_b5.comp hn))) hMulK
              (cid_ite (cid_natLt.comp (hg.prod (smash_cid_b6.comp hn))) h5K
                (ComputableInDegree.const 2)))))))
    (ComputableInDegree.const 0)
  refine hfn.mono.of_enc_eq fun ⟨g, n⟩ => ?_
  congr 1; unfold smashCirc; dsimp only [Function.comp_apply]; rw [circGateKind_mkProgram]
  by_cases hgS : g < smashS n
  · rw [dite_eq_left hgS, ite_eq_left (decide_eq_true hgS)]; dsimp only [smashLines]
    by_cases h0 : g = 0
    · simp [h0]
    · rw [dite_eq_right h0, ite_eq_right (by simp [h0])]
      by_cases h1 : g < smashB2 n
      · simp [h1]
      · rw [dite_eq_right h1, ite_eq_right (by simp [h1])]
        by_cases h2 : g < smashB3 n
        · rw [dite_eq_left h2, ite_eq_left (decide_eq_true h2)]; split_ifs <;> rfl
        · rw [dite_eq_right h2, ite_eq_right (by simp [h2])]
          by_cases h3 : g < smashB4 n
          · rw [dite_eq_left h3, ite_eq_left (decide_eq_true h3)]; split_ifs <;> rfl
          · rw [dite_eq_right h3, ite_eq_right (by simp [h3])]
            by_cases h4 : g < smashB5 n
            · rw [dite_eq_left h4, ite_eq_left (decide_eq_true h4), circGateKind_mkProgram,
                dite_eq_left (by dsimp [smashB5, smashB] at h4 ⊢; omega)]; rfl
            · rw [dite_eq_right h4, ite_eq_right (by simp [h4])]
              by_cases h5 : g < smashB6 n
              · rw [dite_eq_left h5, ite_eq_left (decide_eq_true h5)]
                by_cases hab :
                    (g - smashB5 n) % smashSn2 n / smashSn n ≤ n ∧
                    (g - smashB5 n) % smashSn2 n % smashSn n ≤ n
                · rw [dite_eq_left hab]
                  simp only [smashSn2, smashSn] at hab
                  simp [hab]
                · rw [dite_eq_right hab]
                  have hf := smash_not_hab_decide_false hab
                  simp [one_mul, hf]
              · simp [h5]
  · rw [dite_eq_right hgS, ite_eq_right (by simp [hgS])]

private theorem smash_cid_gateArity :
    ComputableInDegree (fun q : ℕ × ℕ => circGateArity smashCirc q.2 q.1)
      (encPair encNat encNat) encNat 1 1 := by
  obtain ⟨_, ha_mul, _⟩ := fo_dcl smashA smashPhiMul smashHA
  have hg : ComputableInDegree (fun q : ℕ × ℕ => q.1) (encPair encNat encNat) encNat 1 1 :=
    ComputableInDegree.fst encNat encNat
  have hn : ComputableInDegree (fun q : ℕ × ℕ => q.2) (encPair encNat encNat) encNat 1 1 :=
    ComputableInDegree.snd encNat encNat
  have ha2 := (cid_natSub.comp (hg.prod (smash_cid_b2.comp hn))).mono (d' := 1) (e' := 1)
  have h2A := (cid_ite (cid_natEq.comp (ha2.prod (ComputableInDegree.const 0))) hn
    (cid_natSub.comp (hn.prod (cid_natSub.comp (ha2.prod (ComputableInDegree.const 1)))))).mono
      (d' := 1) (e' := 1)
  have hb3 := (cid_natSub.comp (hg.prod (smash_cid_b3.comp hn))).mono (d' := 1) (e' := 1)
  have h3A := (cid_ite (cid_natEq.comp (hb3.prod (ComputableInDegree.const 0))) hn
    (cid_natSub.comp (hn.prod (cid_natSub.comp (hb3.prod (ComputableInDegree.const 1)))))).mono
      (d' := 1) (e' := 1)
  have hMulA := (ha_mul.comp ((cid_natSub.comp (hg.prod (smash_cid_b4.comp hn))).prod hn)).mono
    (d' := 1) (e' := 1)
  have hrem5 := ((cid_modByPowTwoMulEll 2 2).comp
    ((cid_natSub.comp (hg.prod (smash_cid_b5.comp hn))).prod hn)).mono (d' := 1) (e' := 1)
  have ha5 := ((cid_divByPowTwoMulEll 1 1).comp (hrem5.prod hn)).mono (d' := 1) (e' := 1)
  have hb5 := ((cid_modByPowTwoMulEll 1 1).comp (hrem5.prod hn)).mono (d' := 1) (e' := 1)
  have hab5 := (cid_boolAnd.comp ((cid_natLe.comp (ha5.prod hn)).prod
    (cid_natLe.comp (hb5.prod hn)))).mono (d' := 1) (e' := 1)
  have h5A : ComputableInDegree _ (encPair encNat encNat) encNat 1 1 :=
    (cid_ite hab5 (ComputableInDegree.const 3) (ComputableInDegree.const 0)).mono
  have hSn2 := ((cid_powTwoMulEll 2 2).comp hn).mono (d' := 1) (e' := 1)
  have hfn := cid_ite (cid_natLt.comp (hg.prod (smash_cid_S.comp hn)))
    (cid_ite (cid_natEq.comp (hg.prod (ComputableInDegree.const 0)))
      (ComputableInDegree.const 0)
      (cid_ite (cid_natLt.comp (hg.prod (smash_cid_b2.comp hn))) (ComputableInDegree.const 1)
        (cid_ite (cid_natLt.comp (hg.prod (smash_cid_b3.comp hn))) h2A
          (cid_ite (cid_natLt.comp (hg.prod (smash_cid_b4.comp hn))) h3A
            (cid_ite (cid_natLt.comp (hg.prod (smash_cid_b5.comp hn))) hMulA
              (cid_ite (cid_natLt.comp (hg.prod (smash_cid_b6.comp hn))) h5A hSn2))))))
    (ComputableInDegree.const 0)
  refine hfn.mono.of_enc_eq fun ⟨g, n⟩ => ?_
  congr 1; unfold smashCirc; dsimp only [Function.comp_apply]; rw [circGateArity_mkProgram]
  by_cases hgS : g < smashS n
  · rw [dite_eq_left hgS, ite_eq_left (decide_eq_true hgS)]; dsimp only [smashLines]
    by_cases h0 : g = 0
    · simp [h0]
    · rw [dite_eq_right h0, ite_eq_right (by simp [h0])]
      by_cases h1 : g < smashB2 n
      · simp [h1]
      · rw [dite_eq_right h1, ite_eq_right (by simp [h1])]
        by_cases h2 : g < smashB3 n
        · rw [dite_eq_left h2, ite_eq_left (decide_eq_true h2)]
          by_cases ha0 : g - smashB2 n = 0 <;> simp [ha0]
        · rw [dite_eq_right h2, ite_eq_right (by simp [h2])]
          by_cases h3 : g < smashB4 n
          · rw [dite_eq_left h3, ite_eq_left (decide_eq_true h3)]
            by_cases hb0 : g - smashB3 n = 0 <;> simp [hb0]
          · rw [dite_eq_right h3, ite_eq_right (by simp [h3])]
            by_cases h4 : g < smashB5 n
            · rw [dite_eq_left h4, ite_eq_left (decide_eq_true h4), circGateArity_mkProgram,
                dite_eq_left (by dsimp [smashB5, smashB] at h4 ⊢; omega)]; rfl
            · rw [dite_eq_right h4, ite_eq_right (by simp [h4])]
              by_cases h5 : g < smashB6 n
              · rw [dite_eq_left h5, ite_eq_left (decide_eq_true h5)]
                by_cases hab :
                    (g - smashB5 n) % smashSn2 n / smashSn n ≤ n ∧
                    (g - smashB5 n) % smashSn2 n % smashSn n ≤ n
                · rw [dite_eq_left hab]
                  simp only [smashSn2, smashSn] at hab
                  simp [hab]
                · rw [dite_eq_right hab]
                  have hf := smash_not_hab_decide_false hab
                  simp [one_mul, hf]
              · simp [h5, smashSn2]
  · rw [dite_eq_right hgS, ite_eq_right (by simp [hgS])]

private theorem smash_cid_gateWire :
    ComputableInDegree (fun x : (ℕ × ℕ) × ℕ => circGateWire smashCirc x.2 x.1.1 x.1.2)
      (encPair (encPair encNat encNat) encNat) encNat 1 1 := by
  obtain ⟨_, ha_mul, hw_mul⟩ := fo_dcl smashA smashPhiMul smashHA
  let enc2 := encPair encNat encNat
  let enc3 := encPair enc2 encNat
  have hg : ComputableInDegree (fun x : (ℕ × ℕ) × ℕ => x.1.1) enc3 encNat 1 1 :=
    ((ComputableInDegree.fst encNat encNat).comp (ComputableInDegree.fst enc2 encNat)).mono
  have ha : ComputableInDegree (fun x : (ℕ × ℕ) × ℕ => x.1.2) enc3 encNat 1 1 :=
    ((ComputableInDegree.snd encNat encNat).comp (ComputableInDegree.fst enc2 encNat)).mono
  have hn : ComputableInDegree (fun x : (ℕ × ℕ) × ℕ => x.2) enc3 encNat 1 1 :=
    ComputableInDegree.snd enc2 encNat
  have h2n := ((cid_constMul 2).comp hn).mono (d' := 1) (e' := 1)
  have hbr1 := (cid_ite (cid_natLt.comp (ha.prod (ComputableInDegree.const 1)))
    (cid_natSub.comp (hg.prod (ComputableInDegree.const 1)))
      (ComputableInDegree.const 0)).mono (d' := 1) (e' := 1)
  have ha2 := (cid_natSub.comp (hg.prod (smash_cid_b2.comp hn))).mono (d' := 1) (e' := 1)
  have hk2 := (cid_natSub.comp (ha2.prod (ComputableInDegree.const 1))).mono (d' := 1) (e' := 1)
  have hbr2 := (cid_ite (cid_natEq.comp (ha2.prod (ComputableInDegree.const 0)))
    (cid_ite (cid_natLt.comp (ha.prod hn))
      (ComputableInDegree.natAdd.comp (h2n.prod
        (ComputableInDegree.natAdd.comp ((ComputableInDegree.const 1).prod ha))))
      (ComputableInDegree.const 0))
    (cid_ite (cid_natLt.comp (ha.prod (cid_natSub.comp (hn.prod hk2))))
      (cid_ite (cid_natEq.comp (ha.prod (ComputableInDegree.const 0))) hk2
        (ComputableInDegree.natAdd.comp (h2n.prod
          (ComputableInDegree.natAdd.comp ((ComputableInDegree.const 1).prod
            (ComputableInDegree.natAdd.comp (hk2.prod ha)))))))
      (ComputableInDegree.const 0))).mono (d' := 1) (e' := 1)
  have hb3 := (cid_natSub.comp (hg.prod (smash_cid_b3.comp hn))).mono (d' := 1) (e' := 1)
  have hk3 := (cid_natSub.comp (hb3.prod (ComputableInDegree.const 1))).mono (d' := 1) (e' := 1)
  have hbr3 := (cid_ite (cid_natEq.comp (hb3.prod (ComputableInDegree.const 0)))
    (cid_ite (cid_natLt.comp (ha.prod hn))
      (ComputableInDegree.natAdd.comp (h2n.prod
        (ComputableInDegree.natAdd.comp ((ComputableInDegree.const 1).prod
          (ComputableInDegree.natAdd.comp (hn.prod ha))))))
      (ComputableInDegree.const 0))
    (cid_ite (cid_natLt.comp (ha.prod (cid_natSub.comp (hn.prod hk3))))
      (cid_ite (cid_natEq.comp (ha.prod (ComputableInDegree.const 0)))
        (ComputableInDegree.natAdd.comp (hn.prod hk3))
        (ComputableInDegree.natAdd.comp (h2n.prod
          (ComputableInDegree.natAdd.comp ((ComputableInDegree.const 1).prod
            (ComputableInDegree.natAdd.comp (hn.prod
              (ComputableInDegree.natAdd.comp (hk3.prod ha)))))))))
      (ComputableInDegree.const 0))).mono (d' := 1) (e' := 1)
  have hr4 := (cid_natSub.comp (hg.prod (smash_cid_b4.comp hn))).mono (d' := 1) (e' := 1)
  have hbr4 := (cid_ite (cid_natLt.comp (ha.prod (ha_mul.comp (hr4.prod hn))))
    (ComputableInDegree.natAdd.comp (h2n.prod
      (ComputableInDegree.natAdd.comp ((smash_cid_b4.comp hn).prod
        (hw_mul.comp ((hr4.prod ha).prod hn))))))
    (ComputableInDegree.const 0)).mono (d' := 1) (e' := 1)
  have hu5 := (cid_natSub.comp (hg.prod (smash_cid_b5.comp hn))).mono (d' := 1) (e' := 1)
  have hj5 := ((cid_divByPowTwoMulEll 2 2).comp (hu5.prod hn)).mono (d' := 1) (e' := 1)
  have hrem5 := ((cid_modByPowTwoMulEll 2 2).comp (hu5.prod hn)).mono (d' := 1) (e' := 1)
  have ha5 := ((cid_divByPowTwoMulEll 1 1).comp (hrem5.prod hn)).mono (d' := 1) (e' := 1)
  have hb5 := ((cid_modByPowTwoMulEll 1 1).comp (hrem5.prod hn)).mono (d' := 1) (e' := 1)
  have hab5 := (cid_boolAnd.comp ((cid_natLe.comp (ha5.prod hn)).prod
    (cid_natLe.comp (hb5.prod hn)))).mono (d' := 1) (e' := 1)
  have hmulIdx5 := (ComputableInDegree.natAdd.comp
    ((ComputableInDegree.natAdd.comp (ha5.prod
      ((cid_shiftLeftByEll 2 9).comp (hb5.prod hn)))).prod
      ((cid_shiftLeftByEll 4 18).comp (hj5.prod hn)))).mono (d' := 1) (e' := 1)
  have hbr5 := (cid_ite hab5
    (cid_ite (cid_natLt.comp (ha.prod (ComputableInDegree.const 3)))
      (cid_ite (cid_natEq.comp (ha.prod (ComputableInDegree.const 0)))
        (ComputableInDegree.natAdd.comp (h2n.prod
          (ComputableInDegree.natAdd.comp ((smash_cid_b2.comp hn).prod ha5))))
        (cid_ite (cid_natEq.comp (ha.prod (ComputableInDegree.const 1)))
          (ComputableInDegree.natAdd.comp (h2n.prod
            (ComputableInDegree.natAdd.comp ((smash_cid_b3.comp hn).prod hb5))))
          (ComputableInDegree.natAdd.comp (h2n.prod
            (ComputableInDegree.natAdd.comp ((smash_cid_b4.comp hn).prod
              (ComputableInDegree.natAdd.comp
                ((((cid_constMul (smashB - 1)).comp smash_cid_W).comp hn).prod hmulIdx5))))))))
      (ComputableInDegree.const 0))
    (ComputableInDegree.const 0)).mono (d' := 1) (e' := 1)
  have hj6 := (cid_natSub.comp (hg.prod (smash_cid_b6.comp hn))).mono (d' := 1) (e' := 1)
  have hbr6 := (cid_ite (cid_natLt.comp (ha.prod ((cid_powTwoMulEll 2 2).comp hn)))
    (ComputableInDegree.natAdd.comp (h2n.prod
      (ComputableInDegree.natAdd.comp
        ((ComputableInDegree.natAdd.comp ((smash_cid_b5.comp hn).prod
          ((cid_shiftLeftByEll 2 2).comp (hj6.prod hn)))).prod ha))))
    (ComputableInDegree.const 0)).mono (d' := 1) (e' := 1)
  have hfn := cid_ite (cid_natLt.comp (hg.prod (smash_cid_S.comp hn)))
    (cid_ite (cid_natEq.comp (hg.prod (ComputableInDegree.const 0)))
      (ComputableInDegree.const 0)
      (cid_ite (cid_natLt.comp (hg.prod (smash_cid_b2.comp hn))) hbr1
        (cid_ite (cid_natLt.comp (hg.prod (smash_cid_b3.comp hn))) hbr2
          (cid_ite (cid_natLt.comp (hg.prod (smash_cid_b4.comp hn))) hbr3
            (cid_ite (cid_natLt.comp (hg.prod (smash_cid_b5.comp hn))) hbr4
              (cid_ite (cid_natLt.comp (hg.prod (smash_cid_b6.comp hn))) hbr5 hbr6))))))
    (ComputableInDegree.const 0)
  refine hfn.mono.of_enc_eq fun ⟨⟨g, a⟩, n⟩ => ?_
  congr 1; unfold smashCirc; dsimp only [Function.comp_apply]; rw [circGateWire_mkProgram]
  by_cases hgS : g < smashS n
  · rw [dite_eq_left hgS, ite_eq_left (decide_eq_true hgS)]
    generalize hl : smashLines n ⟨g, hgS⟩ = l
    dsimp only [smashLines] at hl
    by_cases h0 : g = 0
    · rw [dite_eq_left h0] at hl; subst l; simp [h0]
    · rw [dite_eq_right h0] at hl; rw [ite_eq_right (by simp [h0])]
      by_cases h1 : g < smashB2 n
      · rw [dite_eq_left h1] at hl; subst l; rw [ite_eq_left (decide_eq_true h1)]
        by_cases ha1 : a < 1 <;> simp [ha1]
      · rw [dite_eq_right h1] at hl; rw [ite_eq_right (by simp [h1])]
        by_cases h2 : g < smashB3 n
        · rw [dite_eq_left h2] at hl; rw [ite_eq_left (decide_eq_true h2)]
          by_cases ha0 : g - smashB2 n = 0
          · rw [dite_eq_left ha0] at hl; subst l; rw [ite_eq_left (decide_eq_true ha0)]
            by_cases han : a < n <;> simp [han]
          · rw [dite_eq_right ha0] at hl; subst l; rw [ite_eq_right (by simp [ha0])]
            by_cases han : a < n - (g - smashB2 n - 1)
            · rw [dite_eq_left han, ite_eq_left (decide_eq_true han)]
              by_cases ha0' : a = 0 <;> simp [ha0']
            · simp [han]
        · rw [dite_eq_right h2] at hl; rw [ite_eq_right (by simp [h2])]
          by_cases h3 : g < smashB4 n
          · rw [dite_eq_left h3] at hl; rw [ite_eq_left (decide_eq_true h3)]
            by_cases hb0 : g - smashB3 n = 0
            · rw [dite_eq_left hb0] at hl; subst l; rw [ite_eq_left (decide_eq_true hb0)]
              by_cases han : a < n <;> simp [han]
            · rw [dite_eq_right hb0] at hl; subst l; rw [ite_eq_right (by simp [hb0])]
              by_cases han : a < n - (g - smashB3 n - 1)
              · rw [dite_eq_left han, ite_eq_left (decide_eq_true han)]
                by_cases ha0' : a = 0 <;> simp [ha0']
              · simp [han]
          · rw [dite_eq_right h3] at hl; rw [ite_eq_right (by simp [h3])]
            by_cases h4 : g < smashB5 n
            · rw [dite_eq_left h4] at hl; subst l; rw [ite_eq_left (decide_eq_true h4)]
              have hr4' : g - smashB4 n < foBlocks smashPhiMul * foStride smashA n := by
                dsimp [smashB5, smashB] at h4 ⊢; omega
              dsimp only [smashB]
              simp only [circGateArity_mkProgram, hr4', ↓reduceDIte]
              by_cases hal :
                  a < (linesFO smashA smashPhiMul smashHA n ⟨g - smashB4 n, hr4'⟩).op.arity
              · simp only [hal, ↓reduceDIte, decide_true, ↓reduceIte, circGateWire_mkProgram, hr4']
                cases (linesFO smashA smashPhiMul smashHA n ⟨g - smashB4 n, hr4'⟩).wires ⟨a, hal⟩
                  with
                | input idx => exact Fin.elim0 (Fin.cast (Nat.zero_mul n) idx)
                | gate m => simp
              · simp only [hal, ↓reduceDIte, decide_false, Bool.false_eq_true, ↓reduceIte]
            · rw [dite_eq_right h4] at hl; rw [ite_eq_right (by simp [h4])]
              by_cases h5 : g < smashB6 n
              · rw [dite_eq_left h5] at hl; rw [ite_eq_left (decide_eq_true h5)]
                by_cases hab :
                    (g - smashB5 n) % smashSn2 n / smashSn n ≤ n ∧
                    (g - smashB5 n) % smashSn2 n % smashSn n ≤ n
                · rw [dite_eq_left hab] at hl; subst l
                  have ht : (decide ((g - smashB5 n) % 2 ^ (2 * ell n + 2) / 2 ^ (ell n + 1) ≤ n) &&
                      decide ((g - smashB5 n) % 2 ^ (2 * ell n + 2) % 2 ^ (ell n + 1) ≤ n)) =
                        true := by
                    simp [smashSn2, smashSn] at hab; simp [hab]
                  simp only [one_mul]
                  rw [ite_eq_left ht]
                  by_cases ha3 : a < 3
                  · rw [dite_eq_left ha3, ite_eq_left (decide_eq_true ha3)]
                    interval_cases a
                    · simp [smashSn2, smashSn]
                    · simp [smashSn2, smashSn]
                    · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
                        ↓reduceIte, decide_false, Bool.false_eq_true,
                          encodeWire_gate, smashMulIdx,
                        foDom_eq, foWidth_eq, foStride_eq, smashSn2, smashSn]
                  · simp [ha3]
                · rw [dite_eq_right hab] at hl; subst l
                  have hf := smash_not_hab_decide_false hab
                  simp only [one_mul]
                  rw [ite_eq_right (by simp [hf])]
                  simp
              · rw [dite_eq_right h5] at hl; subst l; rw [ite_eq_right (by simp [h5])]
                by_cases haS : a < smashSn2 n
                · dsimp only [smashSn2] at haS
                  simp [haS, smashSn2]
                · dsimp only [smashSn2] at haS
                  simp [haS, smashSn2]
  · rw [dite_eq_right hgS, ite_eq_right (by simp [hgS])]

private theorem smash_cid_outWire :
    ComputableInDegree (fun q : ℕ × ℕ => circOutWire smashCirc q.2 q.1)
      (encPair encNat encNat) encNat 1 1 := by
  have hj : ComputableInDegree (fun q : ℕ × ℕ => q.1) (encPair encNat encNat) encNat 1 1 :=
    ComputableInDegree.fst encNat encNat
  have hn : ComputableInDegree (fun q : ℕ × ℕ => q.2) (encPair encNat encNat) encNat 1 1 :=
    ComputableInDegree.snd encNat encNat
  have hval := (ComputableInDegree.natAdd.comp
    (((cid_constMul 2).comp hn).prod
      (ComputableInDegree.natAdd.comp ((smash_cid_b6.comp hn).prod hj)))).mono (d' := 1) (e' := 1)
  exact (cid_ite (cid_natLt.comp (hj.prod (smash_cid_out.comp hn))) hval
    (ComputableInDegree.const 0)).mono.of_enc_eq fun ⟨j, n⟩ => by
      congr 1; unfold smashCirc; dsimp only [Function.comp_apply]; rw [circOutWire_mkProgram]
      by_cases hjn : j < smashOutLen n <;> simp [hjn, smashOuts]

private theorem smash_hG1 (n : ℕ) (inp : BitString (2 * n)) (i : ℕ) (hi : i < 2 * n) :
    (mkProgram (smashS n) (smashLines n)).trace Unbounded.interpretation inp
      (.gate ⟨1 + i, by dsimp [smashS, smashB6, smashB5, smashB4]; omega⟩) = !inp ⟨i, hi⟩ := by
  change (mkProgram (smashS n) (smashLines n)).eval Unbounded.interpretation inp
    ⟨1 + i, by dsimp [smashS, smashB6, smashB5, smashB4]; omega⟩ = !inp ⟨i, hi⟩
  rw [← Program.lines_eval, lines_mkProgram, Line.eval]
  dsimp only [Line.mapWires, smashLines]
  rw [dite_eq_right (by omega), dite_eq_left (by dsimp [smashB2]; omega)]
  dsimp only
  rw [Unbounded.interpretation_not]
  simp only [Function.comp_apply, wireCastLE_input, Wire.elim,
    Nat.add_sub_cancel_left]

private theorem smash_hG2 (n : ℕ) (v : Fin 2 → ℕ) (hx : ell (v 0) ≤ n) (a : ℕ) (ha : a ≤ n) :
    (mkProgram (smashS n) (smashLines n)).trace Unbounded.interpretation (encodeTupleBits n v)
      (.gate ⟨smashB2 n + a, by dsimp [smashS, smashB6, smashB5, smashB4, smashB2]; omega⟩) =
      decide (ell (v 0) = a) := by
  let x := v 0
  let inp : BitString (2 * n) := encodeTupleBits n v
  change (mkProgram (smashS n) (smashLines n)).eval Unbounded.interpretation inp
    ⟨smashB2 n + a, _⟩ = decide (ell x = a)
  rw [← Program.lines_eval, lines_mkProgram, Line.eval]
  dsimp only [Line.mapWires, smashLines]
  rw [dite_eq_right (by dsimp [smashB2]; omega), dite_eq_right (by omega),
    dite_eq_left (by dsimp [smashB2, smashB3]; omega)]
  cases a with
  | zero =>
    rw [dite_eq_left (Nat.add_sub_cancel_left _ _)]
    dsimp only; rw [Unbounded.interpretation_and]
    congr 1; apply propext; rw [ell_eq_iff_bits hx ha]
    constructor
    · intro hall i
      have h := hall i
      change (mkProgram (smashS n) (smashLines n)).trace Unbounded.interpretation inp
        (.gate ⟨1 + i.val, _⟩) = true at h
      rw [smash_hG1 n inp i.val (by omega)] at h
      have hbit := encodeTupleBits_mul_add v 0 i
      simp only [Fin.val_zero, zero_mul, zero_add] at hbit
      simpa [inp, x, hbit] using h
    · intro hall i
      change (mkProgram (smashS n) (smashLines n)).trace Unbounded.interpretation inp
        (.gate ⟨1 + i.val, _⟩) = true
      rw [smash_hG1 n inp i.val (by omega)]
      have hbit := encodeTupleBits_mul_add v 0 i
      simp only [Fin.val_zero, zero_mul, zero_add] at hbit
      rw [show inp ⟨i.val, _⟩ = x.testBit i.val from hbit, hall i]; rfl
  | succ k =>
    have hksub : smashB2 n + (k + 1) - smashB2 n - 1 = k := by omega
    rw [dite_eq_right (show ¬(smashB2 n + (k + 1) - smashB2 n = 0) by omega)]
    dsimp only; rw [Unbounded.interpretation_and]
    congr 1; apply propext; rw [ell_eq_iff_bits hx ha]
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
        change (mkProgram (smashS n) (smashLines n)).trace Unbounded.interpretation inp
          (.gate ⟨1 + (k + (i.val + 1)), _⟩) = true at hi
        rw [smash_hG1 n inp (k + (i.val + 1)) (by omega)] at hi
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
        change (mkProgram (smashS n) (smashLines n)).trace Unbounded.interpretation inp
          (.gate ⟨1 + (k + i.val), _⟩) = true
        rw [smash_hG1 n inp (k + i.val) (by omega)]
        have hbit := encodeTupleBits_mul_add v 0 (⟨k + i.val, by omega⟩ : Fin n)
        simp only [Fin.val_zero, zero_mul, zero_add] at hbit
        rw [show inp ⟨k + i.val, _⟩ = x.testBit (k + i.val) from hbit]
        have h' := hhi ⟨i.val - 1, by omega⟩
        simp only [show k + 1 + (i.val - 1) = k + i.val by omega] at h'
        rw [h']; rfl

private theorem smash_hG3 (n : ℕ) (v : Fin 2 → ℕ) (hy : ell (v 1) ≤ n) (b : ℕ) (hb : b ≤ n) :
    (mkProgram (smashS n) (smashLines n)).trace Unbounded.interpretation (encodeTupleBits n v)
      (.gate ⟨smashB3 n + b, by dsimp [smashS, smashB6, smashB5, smashB4, smashB3]; omega⟩) =
      decide (ell (v 1) = b) := by
  let y := v 1
  let inp : BitString (2 * n) := encodeTupleBits n v
  change (mkProgram (smashS n) (smashLines n)).eval Unbounded.interpretation inp
    ⟨smashB3 n + b, _⟩ = decide (ell y = b)
  rw [← Program.lines_eval, lines_mkProgram, Line.eval]
  dsimp only [Line.mapWires, smashLines]
  rw [dite_eq_right (by dsimp [smashB3]; omega),
    dite_eq_right (by dsimp [smashB2, smashB3]; omega),
    dite_eq_right (by omega), dite_eq_left (by dsimp [smashB3, smashB4]; omega)]
  cases b with
  | zero =>
    rw [dite_eq_left (Nat.add_sub_cancel_left _ _)]
    dsimp only; rw [Unbounded.interpretation_and]
    congr 1; apply propext; rw [ell_eq_iff_bits hy hb]
    constructor
    · intro hall i
      have h := hall i
      change (mkProgram (smashS n) (smashLines n)).trace Unbounded.interpretation inp
        (.gate ⟨1 + (n + i.val), _⟩) = true at h
      rw [smash_hG1 n inp (n + i.val) (by omega)] at h
      have hbit := encodeTupleBits_mul_add v 1 i
      simp only [Fin.val_one, one_mul] at hbit
      simpa [inp, y, hbit] using h
    · intro hall i
      change (mkProgram (smashS n) (smashLines n)).trace Unbounded.interpretation inp
        (.gate ⟨1 + (n + i.val), _⟩) = true
      rw [smash_hG1 n inp (n + i.val) (by omega)]
      have hbit := encodeTupleBits_mul_add v 1 i
      simp only [Fin.val_one, one_mul] at hbit
      rw [show inp ⟨n + i.val, _⟩ = y.testBit i.val from hbit, hall i]; rfl
  | succ k =>
    have hksub : smashB3 n + (k + 1) - smashB3 n - 1 = k := by omega
    rw [dite_eq_right (show ¬(smashB3 n + (k + 1) - smashB3 n = 0) by omega)]
    dsimp only; rw [Unbounded.interpretation_and]
    congr 1; apply propext; rw [ell_eq_iff_bits hy hb]
    constructor
    · intro hall
      refine ⟨?_, fun i => ?_⟩
      · have h0 := hall ⟨0, by omega⟩
        simp only [Function.comp_apply, ↓reduceIte, hksub] at h0
        have hbit := encodeTupleBits_mul_add v 1 (⟨k, by omega⟩ : Fin n)
        simp only [Fin.val_one, one_mul] at hbit
        simpa [Program.trace, inp, y, Wire.elim, hbit] using h0
      · have hi := hall ⟨i.val + 1, by omega⟩
        simp only [Function.comp_apply, Nat.succ_ne_zero, ↓reduceIte, hksub] at hi
        change (mkProgram (smashS n) (smashLines n)).trace Unbounded.interpretation inp
          (.gate ⟨1 + (n + (k + (i.val + 1))), _⟩) = true at hi
        rw [smash_hG1 n inp (n + (k + (i.val + 1))) (by omega)] at hi
        have hbit := encodeTupleBits_mul_add v 1 (⟨k + (i.val + 1), by omega⟩ : Fin n)
        simp only [Fin.val_one, one_mul] at hbit
        rw [show inp ⟨n + (k + (i.val + 1)), _⟩ = y.testBit (k + (i.val + 1)) from hbit] at hi
        simpa [show k + 1 + i.val = k + (i.val + 1) by omega] using hi
    · rintro ⟨hk, hhi⟩ i
      by_cases hi0 : i.val = 0
      · simp only [Function.comp_apply, hi0, ↓reduceIte, hksub]
        have hbit := encodeTupleBits_mul_add v 1 (⟨k, by omega⟩ : Fin n)
        simp only [Fin.val_one, one_mul] at hbit
        simpa [Program.trace, inp, y, Wire.elim, hbit] using hk
      · simp only [Function.comp_apply, hi0, ↓reduceIte, hksub]
        change (mkProgram (smashS n) (smashLines n)).trace Unbounded.interpretation inp
          (.gate ⟨1 + (n + (k + i.val)), _⟩) = true
        rw [smash_hG1 n inp (n + (k + i.val)) (by omega)]
        have hbit := encodeTupleBits_mul_add v 1 (⟨k + i.val, by omega⟩ : Fin n)
        simp only [Fin.val_one, one_mul] at hbit
        rw [show inp ⟨n + (k + i.val), _⟩ = y.testBit (k + i.val) from hbit]
        have h' := hhi ⟨i.val - 1, by omega⟩
        simp only [show k + 1 + (i.val - 1) = k + i.val by omega] at h'
        rw [h']; rfl

private theorem smash_hMulVal (n : ℕ) (inp : BitString (2 * n)) {a b j : ℕ}
    (ha : a ≤ n) (hb : b ≤ n) (hj : j < smashOutLen n) :
    (mkProgram (smashS n) (smashLines n)).trace Unbounded.interpretation inp
      (.gate ⟨smashB4 n + ((smashB - 1) * foStride smashA n + smashMulIdx a b j n), by
        have hmlt := smashMulIdx_lt (lt_of_le_of_lt ha (smash_n_lt_dom n))
          (lt_of_le_of_lt hb (smash_n_lt_dom n)) (lt_trans hj (smash_out_lt_dom n))
        have hW : (smashB - 1 + 1) * foStride smashA n = smashB * foStride smashA n := by
          rw [Nat.sub_add_cancel smashB_pos]
        rw [Nat.succ_mul] at hW; dsimp [smashS, smashB6, smashB5]; omega⟩) =
      decide (a * b = j) := by
  classical
  have ha' : a < foDom n := lt_of_le_of_lt ha (smash_n_lt_dom n)
  have hb' : b < foDom n := lt_of_le_of_lt hb (smash_n_lt_dom n)
  have hj' : j < foDom n := lt_trans hj (smash_out_lt_dom n)
  have hmlt := smashMulIdx_lt ha' hb' hj'
  have hW : (smashB - 1 + 1) * foStride smashA n = smashB * foStride smashA n := by
    rw [Nat.sub_add_cancel smashB_pos]
  rw [Nat.succ_mul] at hW
  rw [(smash_mulSub n inp).1 ⟨(smashB - 1) * foStride smashA n + smashMulIdx a b j n, by omega⟩]
  let _ : Language.empty.Structure (Fin (foDom n)) := emptyFinStruct (foDom n)
  let _ : Fact (2 ≤ foDom n) := ⟨by have := foDom_ge_512 n; omega⟩
  have htr := (fo_depth_and_trace smashA smashPhiMul smashHA n).2.2 _ hmlt
  have hreal : smashPhiMul.Realize (decodeFree 3 (smashMulIdx a b j n) n)
      (decodeBound 3 0 (smashMulIdx a b j n) n) ↔ a * b = j := by
    have hrm := Cslib.Logic.FO.Ordered.realize_multiplication (L := Language.empty)
      (n := foDom n) (decodeFree 3 (smashMulIdx a b j n) n)
    have hslots := smashMulIdx_slots ha' hb' hj'
    have hbd : decodeBound 3 0 (smashMulIdx a b j n) n = default := Subsingleton.elim _ _
    rw [hbd]
    change (Cslib.Logic.FO.Ordered.multiplication Language.empty).Realize
      (decodeFree 3 (smashMulIdx a b j n) n) ↔ a * b = j
    rw [hrm]
    simp only [decodeFree_eq, Fin.val_zero, Fin.val_one, Fin.val_two, hslots.1, hslots.2.1,
      hslots.2.2]
  have hiff : (mkProgram (smashB * foStride smashA n)
      (linesFO smashA smashPhiMul smashHA n)).trace Unbounded.interpretation
      (fun i : Fin (0 * n) => Fin.elim0 (Fin.cast (Nat.zero_mul n) i))
      (.gate ⟨(smashB - 1) * foStride smashA n + smashMulIdx a b j n, by omega⟩) = true ↔
      a * b = j :=
    htr.trans hreal
  by_cases hab : a * b = j
  · rw [decide_eq_true hab, hiff.mpr hab]
  · rw [decide_eq_false hab]
    cases h : (mkProgram (smashB * foStride smashA n)
        (linesFO smashA smashPhiMul smashHA n)).trace Unbounded.interpretation
        (fun i : Fin (0 * n) => Fin.elim0 (Fin.cast (Nat.zero_mul n) i))
        (.gate ⟨(smashB - 1) * foStride smashA n + smashMulIdx a b j n, by omega⟩)
    · rfl
    · exact absurd (hiff.mp h) hab

private theorem smash_computes :
    CircuitFamilyComputes Unbounded.interpretation smashCirc
      (fun v : Fin 2 → ℕ => smash (v 0) (v 1)) := by
  classical
  intro n v hv
  let x := v 0
  let y := v 1
  have hx : ell x ≤ n := (ell_le_inputMaxEll v 0).trans hv
  have hy : ell y ≤ n := (ell_le_inputMaxEll v 1).trans hv
  let inp : BitString (2 * n) := encodeTupleBits n v
  have hEvalEq : ∀ {a b : ℕ} {ha : a < smashS n} {hb : b < smashS n}, a = b →
      (mkProgram (smashS n) (smashLines n)).eval Unbounded.interpretation inp ⟨a, ha⟩ =
      (mkProgram (smashS n) (smashLines n)).eval Unbounded.interpretation inp ⟨b, hb⟩ := by
    intro a b ha hb h; subst h; rfl
  have heval : (smashCirc n).eval Unbounded.interpretation inp =
      fun j : Fin (smashOutLen n) => (smash x y).testBit j.val := by
    funext j
    change (mkProgram (smashS n) (smashLines n)).eval Unbounded.interpretation inp
      ⟨smashB6 n + j.val, _⟩ = (2 ^ (ell x * ell y)).testBit j.val
    rw [← Program.lines_eval, lines_mkProgram, Line.eval]
    dsimp only [Line.mapWires, smashLines]
    rw [dite_eq_right (by dsimp [smashB6, smashB5, smashB4]; omega),
      dite_eq_right (by dsimp [smashB6, smashB5, smashB4, smashB2]; omega),
      dite_eq_right (by dsimp [smashB6, smashB5, smashB4, smashB3]; omega),
      dite_eq_right (by dsimp [smashB6, smashB5]; omega),
      dite_eq_right (by dsimp [smashB6]; omega),
      dite_eq_right (by omega)]
    dsimp only
    simp only [Nat.add_sub_cancel_left, Unbounded.interpretation_or, Function.comp_apply]
    have hBlk5 : ∀ i : Fin (smashSn2 n),
        (mkProgram (smashS n) (smashLines n)).trace Unbounded.interpretation inp
          (.gate ⟨smashB5 n + j.val * smashSn2 n + i.val, by
            have hmul : (j.val + 1) * smashSn2 n ≤ smashOutLen n * smashSn2 n :=
              Nat.mul_le_mul_right _ j.isLt
            rw [Nat.succ_mul] at hmul; dsimp [smashS, smashB6]; omega⟩) = true ↔
          i.val / smashSn n ≤ n ∧ i.val % smashSn n ≤ n ∧
            ell x = i.val / smashSn n ∧ ell y = i.val % smashSn n ∧
            (i.val / smashSn n) * (i.val % smashSn n) = j.val := by
      intro i
      have hdiv : (smashB5 n + j.val * smashSn2 n + i.val - smashB5 n) / smashSn2 n = j.val := by
        rw [Nat.add_assoc, Nat.add_sub_cancel_left, mul_comm,
          Nat.mul_add_div (show 0 < smashSn2 n from Nat.two_pow_pos _),
          Nat.div_eq_of_lt i.isLt, add_zero]
      have hmod : (smashB5 n + j.val * smashSn2 n + i.val - smashB5 n) % smashSn2 n = i.val := by
        rw [Nat.add_assoc, Nat.add_sub_cancel_left, mul_comm,
          Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
      change (mkProgram (smashS n) (smashLines n)).eval Unbounded.interpretation inp
        ⟨smashB5 n + j.val * smashSn2 n + i.val, _⟩ = true ↔ _
      rw [← Program.lines_eval, lines_mkProgram, Line.eval]
      dsimp only [Line.mapWires, smashLines]
      rw [dite_eq_right (by dsimp [smashB5, smashB4]; omega),
        dite_eq_right (by dsimp [smashB5, smashB4, smashB2]; omega),
        dite_eq_right (by dsimp [smashB5, smashB4, smashB3]; omega),
        dite_eq_right (by dsimp [smashB5]; omega),
        dite_eq_right (by omega),
        dite_eq_left (by
          have hmul : (j.val + 1) * smashSn2 n ≤ smashOutLen n * smashSn2 n :=
            Nat.mul_le_mul_right _ j.isLt
          rw [Nat.succ_mul] at hmul; dsimp [smashB6]; omega)]
      have hab_iff :
          ((smashB5 n + j.val * smashSn2 n + i.val - smashB5 n) % smashSn2 n / smashSn n ≤ n ∧
            (smashB5 n + j.val * smashSn2 n + i.val - smashB5 n) % smashSn2 n % smashSn n ≤ n) ↔
          (i.val / smashSn n ≤ n ∧ i.val % smashSn n ≤ n) := by rw [hmod]
      by_cases hab : i.val / smashSn n ≤ n ∧ i.val % smashSn n ≤ n
      · rw [dite_eq_left (hab_iff.mpr hab)]
        dsimp only
        rw [Unbounded.interpretation_and, decide_eq_true_eq]
        have h0_eq : (mkProgram (smashS n) (smashLines n)).eval Unbounded.interpretation inp
              ⟨smashB2 n +
                (smashB5 n + j.val * smashSn2 n + i.val - smashB5 n) % smashSn2 n / smashSn n,
                by rw [hmod]; dsimp [smashS, smashB6, smashB5, smashB4, smashB2]; omega⟩ =
            (mkProgram (smashS n) (smashLines n)).trace Unbounded.interpretation inp
              (.gate ⟨smashB2 n + i.val / smashSn n,
                by dsimp [smashS, smashB6, smashB5, smashB4, smashB2]; omega⟩) :=
          hEvalEq (by rw [hmod])
        have h1_eq : (mkProgram (smashS n) (smashLines n)).eval Unbounded.interpretation inp
              ⟨smashB3 n +
                (smashB5 n + j.val * smashSn2 n + i.val - smashB5 n) % smashSn2 n % smashSn n,
                by rw [hmod]; dsimp [smashS, smashB6, smashB5, smashB4, smashB3]; omega⟩ =
            (mkProgram (smashS n) (smashLines n)).trace Unbounded.interpretation inp
              (.gate ⟨smashB3 n + i.val % smashSn n,
                by dsimp [smashS, smashB6, smashB5, smashB4, smashB3]; omega⟩) :=
          hEvalEq (by rw [hmod])
        have h2_eq : (mkProgram (smashS n) (smashLines n)).eval Unbounded.interpretation inp
              ⟨smashB4 n + ((smashB - 1) * foStride smashA n +
                smashMulIdx
                  ((smashB5 n + j.val * smashSn2 n + i.val - smashB5 n) % smashSn2 n / smashSn n)
                  ((smashB5 n + j.val * smashSn2 n + i.val - smashB5 n) % smashSn2 n % smashSn n)
                  ((smashB5 n + j.val * smashSn2 n + i.val - smashB5 n) / smashSn2 n) n),
                by
                  rw [hdiv, hmod]
                  have hmlt := smashMulIdx_lt (lt_of_le_of_lt hab.1 (smash_n_lt_dom n))
                    (lt_of_le_of_lt hab.2 (smash_n_lt_dom n))
                    (lt_trans j.isLt (smash_out_lt_dom n))
                  have hW : (smashB - 1 + 1) * foStride smashA n =
                      smashB * foStride smashA n := by rw [Nat.sub_add_cancel smashB_pos]
                  rw [Nat.succ_mul] at hW; dsimp [smashS, smashB6, smashB5]; omega⟩ =
            (mkProgram (smashS n) (smashLines n)).trace Unbounded.interpretation inp
              (.gate ⟨smashB4 n + ((smashB - 1) * foStride smashA n +
                smashMulIdx (i.val / smashSn n) (i.val % smashSn n) j.val n), by
                have hmlt := smashMulIdx_lt (lt_of_le_of_lt hab.1 (smash_n_lt_dom n))
                  (lt_of_le_of_lt hab.2 (smash_n_lt_dom n))
                  (lt_trans j.isLt (smash_out_lt_dom n))
                have hW : (smashB - 1 + 1) * foStride smashA n =
                    smashB * foStride smashA n := by rw [Nat.sub_add_cancel smashB_pos]
                rw [Nat.succ_mul] at hW; dsimp [smashS, smashB6, smashB5]; omega⟩) :=
          hEvalEq (by rw [hdiv, hmod])
        constructor
        · intro hall
          have h0 := hall 0
          have h1 := hall 1
          have h2 := hall 2
          simp only [Function.comp_apply, Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero,
            Fin.val_two, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
            wireCastLE_gate, Wire.elim] at h0 h1 h2
          rw [h0_eq, smash_hG2 n v hx _ hab.1, decide_eq_true_eq] at h0
          rw [h1_eq, smash_hG3 n v hy _ hab.2, decide_eq_true_eq] at h1
          rw [h2_eq, smash_hMulVal n inp hab.1 hab.2 j.isLt, decide_eq_true_eq] at h2
          exact ⟨hab.1, hab.2, h0, h1, h2⟩
        · rintro ⟨_, _, h0, h1, h2⟩ c
          fin_cases c
          · simp only [Function.comp_apply, ↓reduceIte, wireCastLE_gate,
            Wire.elim]
            rw [h0_eq, smash_hG2 n v hx _ hab.1, decide_eq_true_eq]; exact h0
          · simp only [Function.comp_apply, Nat.one_ne_zero, ↓reduceIte,
            wireCastLE_gate, Wire.elim]
            rw [h1_eq, smash_hG3 n v hy _ hab.2, decide_eq_true_eq]; exact h1
          · simp only [Function.comp_apply, show (2 : ℕ) ≠ 0 by decide,
              show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, wireCastLE_gate, Wire.elim]
            rw [h2_eq, smash_hMulVal n inp hab.1 hab.2 j.isLt, decide_eq_true_eq]; exact h2
      · rw [dite_eq_right (fun h => hab (hab_iff.mp h))]
        dsimp only; rw [Unbounded.interpretation_or]
        simp only [IsEmpty.exists_iff, decide_false, Bool.false_eq_true, false_iff]
        rintro ⟨h1, h2, _, _, _⟩
        exact hab ⟨h1, h2⟩
    have hiff : (∃ i : Fin (smashSn2 n),
        (mkProgram (smashS n) (smashLines n)).trace Unbounded.interpretation inp
          (.gate ⟨smashB5 n + j.val * smashSn2 n + i.val, by
            have hmul : (j.val + 1) * smashSn2 n ≤ smashOutLen n * smashSn2 n :=
              Nat.mul_le_mul_right _ j.isLt
            rw [Nat.succ_mul] at hmul; dsimp [smashS, smashB6]; omega⟩) = true) ↔
        (2 ^ (ell x * ell y)).testBit j.val = true := by
      rw [Nat.testBit_two_pow, decide_eq_true_eq]
      constructor
      · rintro ⟨i, hi⟩
        obtain ⟨_, _, h1, h2, h3⟩ := (hBlk5 i).mp hi
        rw [h1, h2, h3]
      · intro heq
        have hSn := smash_n1_le_Sn n
        have hilt : ell x * smashSn n + ell y < smashSn2 n := by
          rw [smashSn2_eq]
          have hmul : (ell x + 1) * smashSn n ≤ smashSn n * smashSn n :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at hmul; omega
        refine ⟨⟨ell x * smashSn n + ell y, hilt⟩, (hBlk5 _).mpr ?_⟩
        have hd : (ell x * smashSn n + ell y) / smashSn n = ell x := by
          rw [mul_comm, Nat.mul_add_div (smashSn_pos n), Nat.div_eq_of_lt (by omega), add_zero]
        have hm : (ell x * smashSn n + ell y) % smashSn n = ell y := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hd, hm]
        exact ⟨hx, hy, rfl, rfl, heq⟩
    cases hb : (2 ^ (ell x * ell y)).testBit j.val
    · exact decide_eq_false fun h => by
        have h1 : (2 ^ (ell x * ell y)).testBit j.val = true := hiff.mp h
        rw [h1] at hb; simp at hb
    · exact decide_eq_true (hiff.mpr hb)
  rw [heval]
  have hell : ell (smash x y) ≤ smashOutLen n := by
    dsimp only [smash, smashOutLen]
    rw [ell_two_pow]
    have hlt : n < 2 ^ ell n := lt_two_pow_ell n
    have hsq : ell x * ell y ≤ n * n := Nat.mul_le_mul hx hy
    have hsq2 : n * n < 2 ^ (2 * ell n) := by
      rw [show 2 * ell n = ell n + ell n by omega, pow_add]
      exact Nat.mul_lt_mul'' hlt hlt
    omega
  exact decodeBitsNat_testBit_eq hell

/-- Smash function `smash x y = 2 ^ (ℓ(x) * ℓ(y))` belongs to `LinearFAC0 2`. -/
theorem smash_mem_LinearFAC0 :
    (fun v : Fin 2 → ℕ => smash (v 0) (v 1)) ∈ LinearFAC0 2 :=
  ⟨max 2 smashD + 2, smashK, smashOutLen, smashCirc,
    { depth_le := smash_depth_le
      size_le := smash_size_poly
      outLen_le := fun n => by
        have hs := smash_size_poly n; dsimp only [smashS, smashB6, smashB5, smashB4] at hs; omega
      arity_le := smash_arity_le
      cid_size := smash_cid_S
      cid_outLen := smash_cid_out
      cid_gateKind := smash_cid_gateKind
      cid_gateArity := smash_cid_gateArity
      cid_gateWire := smash_cid_gateWire
      cid_outWire := smash_cid_outWire },
    smash_computes⟩

/-! ### Part 4: `CloteA0 ⊆ LinearFAC0 ⊆ FAC0` and `CloteTC0 ⊆ LinearFTC0 ⊆ FTC0` -/

/-- Every function in Clote's `𝒜₀` lies in `LinearFAC0`. -/
theorem cloteA0_subset_LinearFAC0 : FuncClassSub CloteA0 LinearFAC0 := by
  intro p f hf
  induction hf with
  | @basic p f h =>
    match p with
    | 0 =>
      simp only [cloteA0Base_zero_eq,
        Set.mem_singleton_iff] at h; subst h; exact zero_mem_LinearFAC0
    | 1 =>
      simp only [cloteA0Base_one_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with rfl | rfl | rfl
      · exact binSucc0_mem_LinearFAC0
      · exact binSucc1_mem_LinearFAC0
      · exact ell_mem_LinearFAC0
    | 2 =>
      simp only [cloteA0Base_two_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with rfl | rfl
      · exact bitFun_mem_LinearFAC0
      · exact smash_mem_LinearFAC0
    | _ + 3 => simp [cloteA0Base_ge_three] at h
  | proj i => exact proj_mem_LinearCircClass _ _ _ i
  | comp _ _ ihf ihg => exact comp_mem_LinearFAC0 ihf ihg
  | crn _ _ _ _ his ihg ih0 ih1 => exact crn_mem_LinearFAC0 ihg ih0 ih1 his
  | ode1 h => simp at h
  | ode2 h => simp at h
  | wkOde2 h => simp at h
  | ode3 h => simp at h
  | ode4 h => simp at h
  | ode2Star h => simp at h
  | ode1Star h => simp at h

/-- **Clote (1988/1990), upper bound**: `𝒜₀ ⊆ FAC⁰`. -/
theorem cloteA0_subset_FAC0 : FuncClassSub CloteA0 FAC0 :=
  fun p _ hf => linearFAC0_subset_FAC0 p (cloteA0_subset_LinearFAC0 p hf)

/-- Singleton base containing only `bcount`. -/
private def bcountBase : FuncClass
  | 1 => {fun v => bcount (v 0)}
  | _ => ∅

/-- Multiplication `(x, y) ↦ x * y` belongs to `LinearFTC0 2` via `bcount ∈ LinearFTC0 1`,
`CloteA0 ⊆ LinearFTC0`, and `TCDLEquiv.mul_of_bcount`. -/
theorem mul_mem_LinearFTC0 :
    (fun v : Fin 2 → ℕ => v 0 * v 1) ∈ LinearFTC0 2 := by
  have H_alg : HasACDLCore (unionBase acdlBase bcountBase) { hasODE2 := true, hasODE3 := true } :=
    ⟨fun _ => Set.subset_union_left, Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inl rfl)⟩
  have hmul_alg : Generated (unionBase acdlBase bcountBase) { hasODE2 := true, hasODE3 := true }
      (fun v : Fin 2 → ℕ => v 0 * v 1) :=
    mul_of_bcount H_alg (.basic (Or.inr rfl))
  have H_clote : HasCloteA0Core (unionBase cloteA0Base bcountBase) { hasCRN := true } :=
    ⟨fun _ => Set.subset_union_left, rfl⟩
  have hsub_acdl := H_clote.acdlFamily_subset
    (S' := { hasODE2 := true, hasODE3 := true })
    (fun p => match p with | 2 => Set.subset_union_left | 0 | 1 | _ + 3 => Set.Subset.rfl)
    rfl rfl rfl
  have hmul_clote : Generated (unionBase cloteA0Base bcountBase) { hasCRN := true }
      (fun v : Fin 2 → ℕ => v 0 * v 1) := by
    have hgen : ∀ {p} {f : (Fin p → ℕ) → ℕ},
        Generated (unionBase acdlBase bcountBase) { hasODE2 := true, hasODE3 := true } f →
        Generated (unionBase cloteA0Base bcountBase) { hasCRN := true } f := by
      intro p f hf
      induction hf with
      | @basic p f h =>
        rcases h with h0 | h1
        · exact hsub_acdl p (.basic h0)
        · exact .basic (Or.inr h1)
      | proj i => exact .proj i
      | comp _ _ ihf ihg => exact .comp ihf ihg
      | crn h => simp at h
      | ode1 h => simp at h
      | ode2 _ _ _ _ his ihg ihk ihh => exact H_clote.of_lenODE2 ihg ihk ihh his
      | wkOde2 h => simp at h
      | ode3 _ _ his ihg => exact H_clote.of_lenODE3 ihg his
      | ode4 h => simp at h
      | ode2Star h => simp at h
      | ode1Star h => simp at h
    exact hgen hmul_alg
  have hclote_sub : ∀ {p} {f : (Fin p → ℕ) → ℕ},
      Generated (unionBase cloteA0Base bcountBase) { hasCRN := true } f →
      f ∈ LinearFTC0 p := by
    intro p f hf
    induction hf with
    | @basic p f h =>
      rcases h with h0 | h1
      · exact linearFAC0_subset_LinearFTC0 p (cloteA0_subset_LinearFAC0 p (.basic h0))
      · match p with
        | 1 =>
          simp only [bcountBase, Set.mem_singleton_iff] at h1; subst h1
          exact bcount_mem_LinearFTC0
        | 0 | _ + 2 => simp [bcountBase] at h1
    | proj i => exact proj_mem_LinearCircClass _ _ _ i
    | comp _ _ ihf ihg => exact comp_mem_LinearFTC0 ihf ihg
    | crn _ _ _ _ his ihg ih0 ih1 => exact crn_mem_LinearFTC0 ihg ih0 ih1 his
    | ode1 h => simp at h
    | ode2 h => simp at h
    | wkOde2 h => simp at h
    | ode3 h => simp at h
    | ode4 h => simp at h
    | ode2Star h => simp at h
    | ode1Star h => simp at h
  exact hclote_sub hmul_clote

/-- Every function in Clote–Takeuti's `𝒯𝒞₀` lies in `LinearFTC0`. -/
theorem cloteTC0_subset_LinearFTC0 : FuncClassSub CloteTC0 LinearFTC0 := by
  intro p f hf
  induction hf with
  | @basic p f h =>
    match p with
    | 0 | 1 | _ + 3 =>
      exact linearFAC0_subset_LinearFTC0 _ (cloteA0_subset_LinearFAC0 _ (.basic h))
    | 2 =>
      rcases h with h0 | rfl
      · exact linearFAC0_subset_LinearFTC0 2 (cloteA0_subset_LinearFAC0 2 (.basic h0))
      · exact mul_mem_LinearFTC0
  | proj i => exact proj_mem_LinearCircClass _ _ _ i
  | comp _ _ ihf ihg => exact comp_mem_LinearFTC0 ihf ihg
  | crn _ _ _ _ his ihg ih0 ih1 => exact crn_mem_LinearFTC0 ihg ih0 ih1 his
  | ode1 h => simp at h
  | ode2 h => simp at h
  | wkOde2 h => simp at h
  | ode3 h => simp at h
  | ode4 h => simp at h
  | ode2Star h => simp at h
  | ode1Star h => simp at h

/-- **Clote–Takeuti, upper bound**: `𝒯𝒞₀ ⊆ FTC⁰`. -/
theorem cloteTC0_subset_FTC0 : FuncClassSub CloteTC0 FTC0 :=
  fun p _ hf => linearFTC0_subset_FTC0 p (cloteTC0_subset_LinearFTC0 p hf)

end Papers.arxiv_2508_19392
