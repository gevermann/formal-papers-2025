module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasper Engelen, Guillermo A. Pérez, Shrisha
   Rao, "Analyzing Value Functions of States in Parametric Markov Chains", arXiv:2504.17020,
   https://arxiv.org/abs/2504.17020, DOI: https://doi.org/10.1007/978-3-031-75775-4_7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17020.Defs
import CslibFrontier.Computability.Circuit.Bird
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2504_17020.DepthReduction

/-!
# `SignConst` Circuit Builder, Binary Integer Expansion, and Bird Determinants

This module provides the `SignConst`-restricted circuit synthesis primitives used in
`ValueCircuits.lean` to prove Theorems 5, 7, and 9 (`thm:circuit-val`, `thm:part-der-val`,
`thm:pmc2pds`) of `arXiv:2504.17020`, unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* `SignProg`: depth-tracked `SignConst`-constant straight-line program builder.
* Balanced divide-and-conquer binary integer expansion (`compile_ratCircuit_to_sign`).
* Denominator-cleared integer reachability matrix (`intReachMatrix`) and Bird's division-free
  determinant synthesis (`Cslib.Circuits.Bird.spec_eq_det`) combined with VSBR depth reduction
  (`exists_signCircuit_det_of_intReachMatrix`).
-/

public section

namespace Papers.arxiv_2504_17020

open MvPolynomial Matrix Cslib.Circuits

/-! ### Balanced Binary Integer Expansion to `SignConst` Circuits -/

/-- Depth-tracked `SignConst`-constant straight-line program. -/
structure SignProg (m : ℕ) where
  /-- Number of gates in the straight-line program. -/
  size : ℕ
  /-- Underlying `SignConst`-constant straight-line program. -/
  prog : Program (arithSignature SignConst) m size

/-- `P` computes polynomial `f` on some wire of depth `≤ d`. -/
@[expose] def SignProg.HasWire {m : ℕ} (P : SignProg m) (f : MvPolynomial (Fin m) ℚ) (d : ℕ) :
    Prop :=
  ∃ w : Wire m P.size,
    P.prog.trace (arithInterpretationWith SignConst (C ∘ SignConst.toRat)) X w = f ∧
    P.prog.wireDepths w ≤ d

/-- `P₂` preserves all polynomial wires and depth bounds of `P₁`. -/
@[expose] def SignProg.Extends {m : ℕ} (P₁ P₂ : SignProg m) : Prop :=
  ∀ f d, P₁.HasWire f d → P₂.HasWire f d

/-- Reflexivity of `SignProg.Extends`. -/
theorem SignProg.extends_refl {m : ℕ} (P : SignProg m) : P.Extends P :=
  fun _ _ h => h

/-- Transitivity of `SignProg.Extends`. -/
theorem SignProg.extends_trans {m : ℕ} {P₁ P₂ P₃ : SignProg m}
    (h₁ : P₁.Extends P₂) (h₂ : P₂.Extends P₃) : P₁.Extends P₃ :=
  fun f d h => h₂ f d (h₁ f d h)

/-- Depth monotonicity of `SignProg.HasWire`. -/
theorem SignProg.hasWire_mono {m : ℕ} {P : SignProg m} {f : MvPolynomial (Fin m) ℚ}
    {d₁ d₂ : ℕ} (h : P.HasWire f d₁) (hle : d₁ ≤ d₂) : P.HasWire f d₂ :=
  let ⟨w, hw, hd⟩ := h; ⟨w, hw, hd.trans hle⟩

/-- Append a `SignConst` constant gate to `P`. -/
theorem SignProg.push_const {m : ℕ} (P : SignProg m) (s : SignConst) :
    ∃ P' : SignProg m, P'.size = P.size + 1 ∧ P.Extends P' ∧
      P'.HasWire (C s.toRat) 1 := by
  let line : Line (arithSignature SignConst) m P.size := ⟨.const s, Fin.elim0⟩
  refine ⟨⟨P.size + 1, P.prog.gate line⟩, rfl, ?_, ⟨.gate (Fin.last P.size), ?_, ?_⟩⟩
  · intro f d ⟨w, hw, hd⟩
    exact ⟨w.castSucc, by simpa [Program.trace_gate_castSucc] using hw, by simpa using hd⟩
  · rw [DepthProg.program_trace_gate_last]; rfl
  · simp only [Program.wireDepths_gateWire, Program.depths_gate_last]
    exact (Line.depth_le_add_one_iff line P.prog.wireDepths).mpr fun j => j.elim0

/-- Append an addition gate to `P`. -/
theorem SignProg.push_add {m : ℕ} (P : SignProg m) {f₁ f₂ : MvPolynomial (Fin m) ℚ}
    {d₁ d₂ : ℕ} (h₁ : P.HasWire f₁ d₁) (h₂ : P.HasWire f₂ d₂) :
    ∃ P' : SignProg m, P'.size = P.size + 1 ∧ P.Extends P' ∧
      P'.HasWire (f₁ + f₂) (max d₁ d₂ + 1) := by
  obtain ⟨w₁, hw₁, hd₁⟩ := h₁; obtain ⟨w₂, hw₂, hd₂⟩ := h₂
  let line : Line (arithSignature SignConst) m P.size := ⟨.add, ![w₁, w₂]⟩
  refine ⟨⟨P.size + 1, P.prog.gate line⟩, rfl, ?_, ⟨.gate (Fin.last P.size), ?_, ?_⟩⟩
  · intro f d ⟨w, hw, hd⟩
    exact ⟨w.castSucc, by simpa [Program.trace_gate_castSucc] using hw, by simpa using hd⟩
  · rw [DepthProg.program_trace_gate_last]
    exact congrArg₂ (· + ·) hw₁ hw₂
  · simp only [Program.wireDepths_gateWire, Program.depths_gate_last]
    refine (Line.depth_le_add_one_iff line P.prog.wireDepths).mpr fun j => ?_
    fin_cases j
    · exact hd₁.trans (le_max_left d₁ d₂)
    · exact hd₂.trans (le_max_right d₁ d₂)

/-- Append a multiplication gate to `P`. -/
theorem SignProg.push_mul {m : ℕ} (P : SignProg m) {f₁ f₂ : MvPolynomial (Fin m) ℚ}
    {d₁ d₂ : ℕ} (h₁ : P.HasWire f₁ d₁) (h₂ : P.HasWire f₂ d₂) :
    ∃ P' : SignProg m, P'.size = P.size + 1 ∧ P.Extends P' ∧
      P'.HasWire (f₁ * f₂) (max d₁ d₂ + 1) := by
  obtain ⟨w₁, hw₁, hd₁⟩ := h₁; obtain ⟨w₂, hw₂, hd₂⟩ := h₂
  let line : Line (arithSignature SignConst) m P.size := ⟨.mul, ![w₁, w₂]⟩
  refine ⟨⟨P.size + 1, P.prog.gate line⟩, rfl, ?_, ⟨.gate (Fin.last P.size), ?_, ?_⟩⟩
  · intro f d ⟨w, hw, hd⟩
    exact ⟨w.castSucc, by simpa [Program.trace_gate_castSucc] using hw, by simpa using hd⟩
  · rw [DepthProg.program_trace_gate_last]
    exact congrArg₂ (· * ·) hw₁ hw₂
  · simp only [Program.wireDepths_gateWire, Program.depths_gate_last]
    refine (Line.depth_le_add_one_iff line P.prog.wireDepths).mpr fun j => ?_
    fin_cases j
    · exact hd₁.trans (le_max_left d₁ d₂)
    · exact hd₂.trans (le_max_right d₁ d₂)

/-- Precompute `0, 1, -1` (depth `1`) and the repeated-squaring tower `2 ^ (2 ^ r)` (depth `r + 2`)
for `0 ≤ r ≤ k` in a `SignConst` program of size `k + 4`. -/
private theorem SignProg.exists_powTwoTower (m k : ℕ) :
    ∃ P : SignProg m,
      P.size = k + 4 ∧
      P.HasWire 0 1 ∧ P.HasWire 1 1 ∧ P.HasWire (C (-1)) 1 ∧
      ∀ r : ℕ, r ≤ k → P.HasWire (C ((2 ^ (2 ^ r) : ℕ) : ℚ)) (r + 2) := by
  induction k with
  | zero =>
    let P₀ : SignProg m := ⟨0, .empty⟩
    obtain ⟨P₁, hs₁, he₁, hw0⟩ := P₀.push_const .zero
    obtain ⟨P₂, hs₂, he₂, hw1⟩ := P₁.push_const .one
    obtain ⟨P₃, hs₃, he₃, hwm1⟩ := P₂.push_const .negOne
    have hw1' : P₃.HasWire 1 1 := by simpa using he₃ _ _ hw1
    obtain ⟨P₄, hs₄, he₄, hw2⟩ := P₃.push_add hw1' hw1'
    have hsz4 : P₄.size = 0 + 4 := by dsimp only [P₀] at hs₁; omega
    refine ⟨P₄, hsz4, ?_, ?_, ?_, fun r hr => ?_⟩
    · simpa using he₄ _ _ (he₃ _ _ (he₂ _ _ hw0))
    · exact he₄ _ _ hw1'
    · simpa using he₄ _ _ hwm1
    · have hr0 : r = 0 := by omega
      subst hr0
      have h2eq : (1 : MvPolynomial (Fin m) ℚ) + 1 = C ((2 ^ (2 ^ 0) : ℕ) : ℚ) := by
        rw [show (2 ^ (2 ^ 0) : ℕ) = 2 by rfl, Nat.cast_ofNat, ← map_one (C (σ := Fin m) (R := ℚ)),
          ← map_add]
        norm_num
      simpa [h2eq] using hw2
  | succ k ih =>
    obtain ⟨P, hsz, hw0, hw1, hwm1, hpow⟩ := ih
    have hpk := hpow k le_rfl
    obtain ⟨P', hs', he', hmul⟩ := P.push_mul hpk hpk
    refine ⟨P', by omega, he' _ _ hw0, he' _ _ hw1, he' _ _ hwm1, fun r hr => ?_⟩
    by_cases hrk : r ≤ k
    · exact he' _ _ (hpow r hrk)
    · have hreq : r = k + 1 := by omega
      subst hreq
      have hsq : (C ((2 ^ (2 ^ k) : ℕ) : ℚ) * C ((2 ^ (2 ^ k) : ℕ) : ℚ) :
          MvPolynomial (Fin m) ℚ) = C ((2 ^ (2 ^ (k + 1)) : ℕ) : ℚ) := by
        rw [← map_mul]; congr 1; norm_cast; rw [← pow_add, pow_succ, mul_two]
      rw [hsq] at hmul
      exact SignProg.hasWire_mono hmul (by omega)

/-- Balanced divide-and-conquer binary synthesis of any natural number `a < 2 ^ (2 ^ k)` using at
most `2 * (2 ^ k - 1)` gates and depth `≤ 2 * k + 2`. -/
private theorem SignProg.exists_nat_lt_two_pow_two_pow {m : ℕ} :
    ∀ (k : ℕ) (P : SignProg m),
      P.HasWire 0 1 → P.HasWire 1 1 →
      (∀ r : ℕ, r < k → P.HasWire (C ((2 ^ (2 ^ r) : ℕ) : ℚ)) (r + 2)) →
      ∀ a : ℕ, a < 2 ^ (2 ^ k) →
        ∃ P' : SignProg m,
          P'.size ≤ P.size + 2 * (2 ^ k - 1) ∧ P.Extends P' ∧
          P'.HasWire (C (a : ℚ)) (2 * k + 2) := by
  intro k
  induction k with
  | zero =>
    intro P hw0 hw1 _ a ha
    have ha2 : a < 2 := by simpa using ha
    interval_cases a
    · exact ⟨P, by simp, P.extends_refl, by simpa using SignProg.hasWire_mono hw0 (by omega)⟩
    · exact ⟨P, by simp, P.extends_refl, by simpa using SignProg.hasWire_mono hw1 (by omega)⟩
  | succ k ih =>
    intro P hw0 hw1 hpow a ha
    let base := 2 ^ (2 ^ k)
    have hbase_pos : 0 < base := Nat.two_pow_pos _
    have hbase_sq : base * base = 2 ^ (2 ^ (k + 1)) := by
      dsimp only [base]; rw [← pow_add, pow_succ, mul_two]
    have hlo : a % base < 2 ^ (2 ^ k) := Nat.mod_lt a hbase_pos
    have hhi : a / base < 2 ^ (2 ^ k) := by
      rw [Nat.div_lt_iff_lt_mul hbase_pos, hbase_sq]; exact ha
    obtain ⟨P₁, hs₁, he₁, hw_lo⟩ := ih P hw0 hw1 (fun r hr => hpow r (by omega)) (a % base) hlo
    obtain ⟨P₂, hs₂, he₂, hw_hi⟩ := ih P₁ (he₁ _ _ hw0) (he₁ _ _ hw1)
      (fun r hr => he₁ _ _ (hpow r (by omega))) (a / base) hhi
    have hbase_w : P₂.HasWire (C (base : ℚ)) (k + 2) :=
      he₂ _ _ (he₁ _ _ (hpow k (Nat.lt_succ_self k)))
    obtain ⟨P₃, hs₃, he₃, hmul⟩ := P₂.push_mul hbase_w hw_hi
    obtain ⟨P₄, hs₄, he₄, hadd⟩ := P₃.push_add (he₃ _ _ (he₂ _ _ hw_lo)) hmul
    have ha_eq : (C ((a % base : ℕ) : ℚ) + C (base : ℚ) * C ((a / base : ℕ) : ℚ) :
        MvPolynomial (Fin m) ℚ) = C (a : ℚ) := by
      rw [← map_mul, ← map_add]; congr 1
      norm_cast
      have hdiv := Nat.mod_add_div a base
      omega
    have hdep_le : max (2 * k + 2) (max (k + 2) (2 * k + 2) + 1) + 1 ≤ 2 * (k + 1) + 2 := by omega
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hsz : P₄.size ≤ P.size + 2 * (2 ^ (k + 1) - 1) := by
      rw [pow_succ]; omega
    exact ⟨P₄, hsz, P.extends_trans he₁ (P₁.extends_trans he₂ (P₂.extends_trans he₃ he₄)),
      by rw [← ha_eq]; exact SignProg.hasWire_mono hadd hdep_le⟩

private theorem SignProg.exists_int_lt_two_pow {m : ℕ} {B : ℕ} (hB : 1 ≤ B) (P : SignProg m)
    (hw0 : P.HasWire 0 1) (hw1 : P.HasWire 1 1) (hwm1 : P.HasWire (C (-1)) 1)
    (hpow : ∀ r : ℕ, r ≤ Nat.clog 2 B → P.HasWire (C ((2 ^ (2 ^ r) : ℕ) : ℚ)) (r + 2))
    (z : ℤ) (hz : z.natAbs < 2 ^ B) :
    ∃ P' : SignProg m,
      P'.size ≤ P.size + 4 * B ∧ P.Extends P' ∧
      P'.HasWire (C (z : ℚ)) (2 * Nat.clog 2 B + 3) := by
  let k := Nat.clog 2 B
  have hBk : B ≤ 2 ^ k := Nat.le_pow_clog (by decide) B
  have h2k_le : 2 ^ k ≤ 2 * B := by
    by_cases hB1 : B = 1
    · subst hB1; simp [k]
    · have hk_pos : 0 < k := Nat.clog_pos (by decide) (by omega)
      have hprev : 2 ^ (k - 1) < B := by
        by_contra h; push Not at h
        have := Nat.clog_le_of_le_pow h; omega
      have hsplit : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
      omega
  have hlt : z.natAbs < 2 ^ (2 ^ k) :=
    lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide) hBk)
  obtain ⟨P₁, hs₁, he₁, hw_abs⟩ :=
    P.exists_nat_lt_two_pow_two_pow k hw0 hw1 (fun r hr => hpow r hr.le) z.natAbs hlt
  by_cases hnonneg : 0 ≤ z
  · have hzeq : (z.natAbs : ℚ) = (z : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnonneg]
    rw [hzeq] at hw_abs
    exact ⟨P₁, by omega, he₁, SignProg.hasWire_mono hw_abs (by omega)⟩
  · obtain ⟨P₂, hs₂, he₂, hmul⟩ := P₁.push_mul (he₁ _ _ hwm1) hw_abs
    have hzeq : (C (-1 : ℚ) * C (z.natAbs : ℚ) : MvPolynomial (Fin m) ℚ) = C (z : ℚ) := by
      rw [← map_mul]; congr 1
      rw [← Int.cast_natCast, ← Int.cast_one, ← Int.cast_neg, ← Int.cast_mul]
      congr 1; omega
    rw [hzeq] at hmul
    exact ⟨P₂, by omega, P.extends_trans he₁ he₂, SignProg.hasWire_mono hmul (by omega)⟩

/-- Compile any `ℚ`-circuit `c` whose constants are integers `|z| < 2 ^ B` (`B ≥ 1`) into an
equivalent `SignConst` circuit of size `≤ 4 * B * c.size + Nat.clog 2 B + 4` and depth
`≤ c.depth + 2 * Nat.clog 2 B + 3`. -/
private theorem compile_ratCircuit_to_sign {m : ℕ} (c : Circuit (arithSignature ℚ) m 1)
    {B : ℕ} (hB : 1 ≤ B)
    (hconst : ∀ j : Fin c.size, ∀ q : ℚ, (c.program.lines j).op = .const q →
      ∃ z : ℤ, q = z ∧ z.natAbs < 2 ^ B) :
    ∃ c' : Circuit (arithSignature SignConst) m 1,
      signCircPoly c' 0 = c.polynomial 0 ∧
      c'.size ≤ 4 * B * c.size + Nat.clog 2 B + 4 ∧
      c'.depth ≤ c.depth + 2 * Nat.clog 2 B + 3 := by
  let k := Nat.clog 2 B
  let shift := 2 * k + 3
  obtain ⟨P₀, hs₀, hw0, hw1, hwm1, hpow⟩ := SignProg.exists_powTwoTower m k
  suffices hprog : ∀ {g : ℕ} (p : Program (arithSignature ℚ) m g),
      (∀ j : Fin g, ∀ q : ℚ, (p.lines j).op = .const q → ∃ z : ℤ, q = z ∧ z.natAbs < 2 ^ B) →
      ∃ P : SignProg m,
        P.size ≤ P₀.size + 4 * B * g ∧ P₀.Extends P ∧
        ∀ w : Wire m g, P.HasWire (p.trace (arithInterpretationWith ℚ C) X w)
          (p.wireDepths w + shift) by
    obtain ⟨P, hPsz, _, hPw⟩ := hprog c.program hconst
    obtain ⟨w_out, hw_out, hd_out⟩ := hPw (c.outputs 0)
    have hD_le : c.program.wireDepths (c.outputs 0) ≤ c.depth :=
      (Circuit.depth_le_iff c).mp le_rfl 0
    refine ⟨⟨P.prog, fun _ => w_out⟩, hw_out, ?_, ?_⟩
    · change P.size ≤ 4 * B * c.size + k + 4; omega
    · rw [Circuit.depth_le_iff]; intro _; exact hd_out.trans (by omega)
  intro g p
  induction p with
  | empty =>
    intro _
    refine ⟨P₀, by simp, P₀.extends_refl, fun w => ?_⟩
    cases w with
    | input i => exact ⟨.input i, rfl, by simp⟩
    | gate j => exact j.elim0
  | @gate g p line ih =>
    intro hconst_g
    have hconst_p : ∀ j : Fin g, ∀ q : ℚ, (p.lines j).op = .const q →
        ∃ z : ℤ, q = z ∧ z.natAbs < 2 ^ B := fun j q hq => by
      have hcast : ((p.gate line).lines j.castSucc).op = .const q := by
        rw [Program.lines_gate_castSucc]; simpa [Line.mapWires] using hq
      exact hconst_g j.castSucc q hcast
    obtain ⟨P, hPsz, hPext, hPw⟩ := ih hconst_p
    rcases line with ⟨op, ws⟩
    cases op with
    | const q =>
      have hlast : ((p.gate ⟨.const q, ws⟩).lines (Fin.last g)).op = .const q := by
        rw [Program.lines_gate_last]; rfl
      obtain ⟨z, rfl, hzlt⟩ := hconst_g (Fin.last g) q hlast
      obtain ⟨P', hs', he', hwz⟩ := P.exists_int_lt_two_pow hB (hPext _ _ hw0) (hPext _ _ hw1)
        (hPext _ _ hwm1) (fun r hr => hPext _ _ (hpow r hr)) z hzlt
      refine ⟨P', by rw [Nat.mul_succ]; omega, P₀.extends_trans hPext he', fun w => ?_⟩
      cases w with
      | input i => exact ⟨.input i, rfl, by simp⟩
      | gate j =>
        induction j using Fin.lastCases with
        | cast j' =>
          simpa [Program.trace_gate_castSucc, Program.wireDepths_gateWire,
            Program.depths_gate_castSucc] using he' _ _ (hPw (.gate j'))
        | last =>
          rw [DepthProg.program_trace_gate_last]
          exact SignProg.hasWire_mono hwz (by omega)
    | add =>
      obtain ⟨P', hs', he', hwadd⟩ := P.push_add (hPw (ws 0)) (hPw (ws 1))
      refine ⟨P', by rw [Nat.mul_succ]; omega, P₀.extends_trans hPext he', fun w => ?_⟩
      cases w with
      | input i => exact ⟨.input i, rfl, by simp⟩
      | gate j =>
        induction j using Fin.lastCases with
        | cast j' =>
          simpa [Program.trace_gate_castSucc, Program.wireDepths_gateWire,
            Program.depths_gate_castSucc] using he' _ _ (hPw (.gate j'))
        | last =>
          rw [DepthProg.program_trace_gate_last]
          have hdep : max (p.wireDepths (ws 0) + shift) (p.wireDepths (ws 1) + shift) + 1 ≤
              (p.gate ⟨.add, ws⟩).wireDepths (.gate (Fin.last g)) + shift := by
            simp only [Program.wireDepths_gateWire, Program.depths_gate_last]
            let ln : Line (arithSignature ℚ) m g := ⟨ArithOp.add, ws⟩
            have hle := (Line.depth_le_add_one_iff
              (d := ln.depth p.wireDepths - 1) ln p.wireDepths).mp (by simp [ln, Line.depth])
            have h0 : p.wireDepths (ws 0) ≤ ln.depth p.wireDepths - 1 := hle 0
            have h1 : p.wireDepths (ws 1) ≤ ln.depth p.wireDepths - 1 := hle 1
            have hpos : 1 ≤ ln.depth p.wireDepths := by simp [ln, Line.depth]
            change max (p.wireDepths (ws 0) + shift) (p.wireDepths (ws 1) + shift) + 1 ≤
              ln.depth p.wireDepths + shift
            omega
          exact SignProg.hasWire_mono hwadd hdep
    | mul =>
      obtain ⟨P', hs', he', hwmul⟩ := P.push_mul (hPw (ws 0)) (hPw (ws 1))
      refine ⟨P', by rw [Nat.mul_succ]; omega, P₀.extends_trans hPext he', fun w => ?_⟩
      cases w with
      | input i => exact ⟨.input i, rfl, by simp⟩
      | gate j =>
        induction j using Fin.lastCases with
        | cast j' =>
          simpa [Program.trace_gate_castSucc, Program.wireDepths_gateWire,
            Program.depths_gate_castSucc] using he' _ _ (hPw (.gate j'))
        | last =>
          rw [DepthProg.program_trace_gate_last]
          have hdep : max (p.wireDepths (ws 0) + shift) (p.wireDepths (ws 1) + shift) + 1 ≤
              (p.gate ⟨.mul, ws⟩).wireDepths (.gate (Fin.last g)) + shift := by
            simp only [Program.wireDepths_gateWire, Program.depths_gate_last]
            let ln : Line (arithSignature ℚ) m g := ⟨ArithOp.mul, ws⟩
            have hle := (Line.depth_le_add_one_iff
              (d := ln.depth p.wireDepths - 1) ln p.wireDepths).mp (by simp [ln, Line.depth])
            have h0 : p.wireDepths (ws 0) ≤ ln.depth p.wireDepths - 1 := hle 0
            have h1 : p.wireDepths (ws 1) ≤ ln.depth p.wireDepths - 1 := hle 1
            have hpos : 1 ≤ ln.depth p.wireDepths := by simp [ln, Line.depth]
            change max (p.wireDepths (ws 0) + shift) (p.wireDepths (ws 1) + shift) + 1 ≤
              ln.depth p.wireDepths + shift
            omega
          exact SignProg.hasWire_mono hwmul hdep

/-! ### Denominator-Cleared Integer Reachability Matrix -/

private theorem support_card_le_polyRepSize_factor {m : ℕ} (f : MvPolynomial (Fin m) ℚ) :
    f.support.card ≤ f.support.card * f.totalDegree + 1 := by
  by_cases hd : f.totalDegree = 0
  · have hsub : f.support ⊆ {0} := by
      intro α hα
      rw [Finset.mem_singleton]
      have hsum : α.sum (fun _ k => k) = 0 :=
        Nat.eq_zero_of_le_zero ((MvPolynomial.le_totalDegree hα).trans hd.le)
      ext i
      have hle : α i ≤ α.sum (fun _ k => k) := by
        rw [Finsupp.sum]
        by_cases hi : i ∈ α.support
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
        · simp [Finsupp.notMem_support_iff.mp hi]
      simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
    exact (Finset.card_le_card hsub).trans (by simp)
  · have hd1 : 1 ≤ f.totalDegree := Nat.one_le_iff_ne_zero.mpr hd
    calc f.support.card = f.support.card * 1 := (mul_one _).symm
      _ ≤ f.support.card * f.totalDegree := Nat.mul_le_mul_left _ hd1
      _ ≤ f.support.card * f.totalDegree + 1 := Nat.le_succ _

private theorem totalDegree_le_polyRepSize {m : ℕ} (f : MvPolynomial (Fin m) ℚ) :
    f.totalDegree ≤ polyRepSize f := by
  by_cases hf : f = 0
  · subst hf; simp [polyRepSize_eq_mul]
  · have hcard : 1 ≤ f.support.card := Finset.card_pos.mpr (MvPolynomial.support_nonempty.mpr hf)
    rw [polyRepSize_eq_mul]
    have h1 : f.totalDegree ≤ f.support.card * f.totalDegree + 1 := by nlinarith
    have h2 : 1 ≤ Nat.log 2 (maxCoeff f) + 2 := by omega
    nlinarith

private theorem prod_den_le_two_pow_polyRepSize {m : ℕ} (f : MvPolynomial (Fin m) ℚ) :
    ∏ α ∈ f.support, (f.coeff α).den ≤ 2 ^ polyRepSize f := by
  calc ∏ α ∈ f.support, (f.coeff α).den
      ≤ ∏ _α ∈ f.support, 2 ^ (Nat.log 2 (maxCoeff f) + 2) := by
        refine Finset.prod_le_prod fun α hα => ?_
        calc (f.coeff α).den ≤ maxCoeff f := den_le_maxCoeff hα
          _ ≤ 2 ^ (Nat.log 2 (maxCoeff f) + 1) := (Nat.lt_pow_succ_log_self (by decide) _).le
          _ ≤ 2 ^ (Nat.log 2 (maxCoeff f) + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2 ^ (f.support.card * (Nat.log 2 (maxCoeff f) + 2)) := by
        rw [Finset.prod_const, ← pow_mul, mul_comm]
    _ ≤ 2 ^ polyRepSize f := by
        refine Nat.pow_le_pow_right (by decide) ?_
        rw [polyRepSize_eq_mul]
        exact Nat.mul_le_mul_right _ (support_card_le_polyRepSize_factor f)

/-- Common integer denominator for row `i` of `M.reachMatrix` (`1` on `sink` and `target`). -/
noncomputable def rowDen {m n : ℕ} (M : ParametricMC m n) (i : Fin n) : ℕ :=
  if i = M.sink ∨ i = M.target then 1
  else ∏ j : Fin n, ∏ α ∈ (M.P i j).support, ((M.P i j).coeff α).den

private theorem rowDen_pos {m n : ℕ} (M : ParametricMC m n) (i : Fin n) : 1 ≤ rowDen M i := by
  unfold rowDen; split_ifs
  · exact le_rfl
  · exact Finset.one_le_prod fun j _ => Finset.one_le_prod fun α _ => ((M.P i j).coeff α).pos

private theorem rowDen_target {m n : ℕ} (M : ParametricMC m n) : rowDen M M.target = 1 := by
  simp [rowDen]

private theorem rowDen_le_two_pow_pmcSize {m n : ℕ} (M : ParametricMC m n) (i : Fin n) :
    rowDen M i ≤ 2 ^ M.pmcSize := by
  unfold rowDen; split_ifs
  · exact Nat.one_le_pow _ _ (by decide)
  · calc ∏ j : Fin n, ∏ α ∈ (M.P i j).support, ((M.P i j).coeff α).den
        ≤ ∏ j : Fin n, 2 ^ polyRepSize (M.P i j) :=
          Finset.prod_le_prod fun j _ => prod_den_le_two_pow_polyRepSize (M.P i j)
      _ = 2 ^ (∑ j : Fin n, polyRepSize (M.P i j)) := by rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ 2 ^ M.pmcSize := Nat.pow_le_pow_right (by decide) (by
          rw [ParametricMC.pmcSize_eq_sum]
          exact Finset.single_le_sum (f := fun r => ∑ c : Fin n, polyRepSize (M.P r c))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

/-- Row-scaled integer-polynomial reachability matrix `diag(rowDen M) * M.reachMatrix`. -/
noncomputable def intReachMatrix {m n : ℕ} (M : ParametricMC m n) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin m) ℚ) :=
  Matrix.diagonal (fun i => C (rowDen M i : ℚ)) * M.reachMatrix

/-- Entrywise formula for `intReachMatrix M`. -/
theorem intReachMatrix_apply {m n : ℕ} (M : ParametricMC m n) (i j : Fin n) :
    intReachMatrix M i j = C (rowDen M i : ℚ) * M.reachMatrix i j := by
  simp [intReachMatrix, Matrix.diagonal_mul]

/-- Product of all row denominator multipliers of `M`. -/
noncomputable def rowDenProd {m n : ℕ} (M : ParametricMC m n) : ℕ := ∏ i : Fin n, rowDen M i

/-- The product of row denominator multipliers is at least `1`. -/
theorem rowDenProd_pos {m n : ℕ} (M : ParametricMC m n) : 1 ≤ rowDenProd M :=
  Finset.one_le_prod fun i _ => rowDen_pos M i

/-- The product of row denominator multipliers is bounded by `2 ^ (n * M.pmcSize)`. -/
theorem rowDenProd_le_two_pow {m n : ℕ} (M : ParametricMC m n) :
    rowDenProd M ≤ 2 ^ (n * M.pmcSize) := by
  calc rowDenProd M = ∏ r : Fin n, rowDen M r := rfl
    _ ≤ ∏ _r : Fin n, 2 ^ M.pmcSize := Finset.prod_le_prod fun r _ => rowDen_le_two_pow_pmcSize M r
    _ = 2 ^ (n * M.pmcSize) := by simp [← pow_mul, mul_comm]

/-- Determinant scaling identity for `intReachMatrix M`. -/
theorem det_intReachMatrix {m n : ℕ} (M : ParametricMC m n) :
    (intReachMatrix M).det = C (rowDenProd M : ℚ) * M.valueDen := by
  rw [intReachMatrix, Matrix.det_mul, Matrix.det_diagonal, ParametricMC.valueDen_eq_det]
  congr 1
  simp [rowDenProd, map_prod]

/-- Adjugate/Cramer scaling identity for `intReachMatrix M`. -/
theorem adjugate_intReachMatrix_eq_det {m n : ℕ} (M : ParametricMC m n) (i : Fin n) :
    ((intReachMatrix M).updateRow M.target (Pi.single i 1)).det =
      C (rowDenProd M : ℚ) * M.valueNum i := by
  have hmat : (intReachMatrix M).updateRow M.target (Pi.single i 1) =
      Matrix.diagonal (fun r => C (rowDen M r : ℚ)) *
        (M.reachMatrix.updateRow M.target (Pi.single i 1)) := by
    ext r c
    rw [Matrix.diagonal_mul]
    by_cases hrt : r = M.target
    · subst hrt
      simp [Matrix.updateRow_self, rowDen_target]
    · simp [Matrix.updateRow_ne hrt, intReachMatrix_apply]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal, ParametricMC.valueNum_eq_adjugate,
    Matrix.adjugate_apply]
  congr 1
  simp [rowDenProd, map_prod]

private theorem coeff_sub_eq {m : ℕ} (p q : MvPolynomial (Fin m) ℚ) (α : Fin m →₀ ℕ) :
    (p - q).coeff α = p.coeff α - q.coeff α := by
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]

private theorem totalDegree_sub_le' {m : ℕ} (p q : MvPolynomial (Fin m) ℚ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  unfold MvPolynomial.totalDegree
  refine Finset.sup_le fun α hα => ?_
  rw [MvPolynomial.mem_support_iff, coeff_sub_eq] at hα
  by_cases hp : p.coeff α ≠ 0
  · exact (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hp)).trans
      (le_max_left _ _)
  · push Not at hp
    have hq : q.coeff α ≠ 0 := by intro h; exact hα (by rw [hp, h, sub_self])
    exact (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hq)).trans
      (le_max_right _ _)

private theorem totalDegree_finset_sum_le' {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin m) ℚ) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup fun i => (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max le_rfl ih)

private theorem totalDegree_finset_prod_le' {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin m) ℚ) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private theorem intReachMatrix_coeff_int {m n : ℕ} (M : ParametricMC m n) (i j : Fin n)
    (α : Fin m →₀ ℕ) :
    ∃ z : ℤ, (intReachMatrix M i j).coeff α = z ∧ z.natAbs ≤ 2 ^ (2 * M.pmcSize) := by
  rw [intReachMatrix_apply, MvPolynomial.coeff_C_mul]
  by_cases hex : i = M.sink ∨ i = M.target
  · have hrd : rowDen M i = 1 := by simp [rowDen, hex]
    have hrm : M.reachMatrix i j = if i = j then 1 else 0 := by
      rw [ParametricMC.reachMatrix_apply]; simp [hex]
    rw [hrd, hrm]
    by_cases hij : i = j
    · by_cases hα0 : α = 0
      · subst hα0
        refine ⟨1, by simp [hij], Nat.one_le_pow _ _ (by decide)⟩
      · refine ⟨0, by simp [hij, MvPolynomial.coeff_one, Ne.symm hα0], Nat.zero_le _⟩
    · refine ⟨0, by simp [hij], Nat.zero_le _⟩
  · have hrm : M.reachMatrix i j = (if i = j then 1 else 0) - M.P i j := by
      rw [ParametricMC.reachMatrix_apply]; simp [hex]
    rw [hrm, coeff_sub_eq]
    have hD_le : rowDen M i ≤ 2 ^ M.pmcSize := rowDen_le_two_pow_pmcSize M i
    have hp_int : ∃ z₁ : ℤ, (rowDen M i : ℚ) * (M.P i j).coeff α = z₁ ∧
        z₁.natAbs ≤ rowDen M i * maxCoeff (M.P i j) := by
      by_cases hα : α ∈ (M.P i j).support
      · have hdvd : ((M.P i j).coeff α).den ∣ rowDen M i := by
          unfold rowDen; simp only [hex, ite_false]
          have h1 : ((M.P i j).coeff α).den ∣
              ∏ β ∈ (M.P i j).support, ((M.P i j).coeff β).den :=
            Finset.dvd_prod_of_mem _ hα
          have h2 : (∏ β ∈ (M.P i j).support, ((M.P i j).coeff β).den) ∣
              ∏ c : Fin n, ∏ β ∈ (M.P i c).support, ((M.P i c).coeff β).den :=
            Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
          exact h1.trans h2
        obtain ⟨q, hq⟩ := hdvd
        let z₁ : ℤ := (q : ℤ) * ((M.P i j).coeff α).num
        refine ⟨z₁, ?_, ?_⟩
        · let c : ℚ := (M.P i j).coeff α
          have hden_ne : (c.den : ℚ) ≠ 0 := by exact_mod_cast c.den_nz
          change (rowDen M i : ℚ) * c = (z₁ : ℚ)
          rw [hq, ← c.num_div_den]
          push_cast [z₁, c]
          field_simp [hden_ne]
        · have hqle : q ≤ rowDen M i := by
            have hdpos : 1 ≤ ((M.P i j).coeff α).den := ((M.P i j).coeff α).pos
            rw [hq]; exact Nat.le_mul_of_pos_left q hdpos
          have hnum : ((M.P i j).coeff α).num.natAbs ≤ maxCoeff (M.P i j) :=
            num_natAbs_le_maxCoeff (M.P i j) α
          have hna : z₁.natAbs = q * ((M.P i j).coeff α).num.natAbs := by
            dsimp only [z₁]; simp [Int.natAbs_mul]
          rw [hna]
          exact Nat.mul_le_mul hqle hnum
      · refine ⟨0, by simp [MvPolynomial.notMem_support_iff.mp hα], Nat.zero_le _⟩
    obtain ⟨z₁, hz₁, hz₁_le⟩ := hp_int
    let z₀ : ℤ := if i = j ∧ α = 0 then (rowDen M i : ℤ) else 0
    have hz₀ : (rowDen M i : ℚ) * ((if i = j then (1 : MvPolynomial (Fin m) ℚ) else 0).coeff α) =
        z₀ := by
      by_cases hij : i = j
      · by_cases hα0 : α = 0
        · simp [z₀, hij, hα0]
        · simp [z₀, hij, hα0, Ne.symm hα0, MvPolynomial.coeff_one]
      · simp [z₀, hij]
    refine ⟨z₀ - z₁, by rw [mul_sub, hz₀, hz₁]; push_cast; rfl, ?_⟩
    have hz₀_le : z₀.natAbs ≤ rowDen M i := by
      dsimp only [z₀]; split_ifs <;> simp
    have hmc_le : maxCoeff (M.P i j) + 1 ≤ 2 ^ polyRepSize (M.P i j) := by
      have hlt : maxCoeff (M.P i j) < 2 ^ (Nat.log 2 (maxCoeff (M.P i j)) + 1) :=
        Nat.lt_pow_succ_log_self (by decide) _
      have hexp : Nat.log 2 (maxCoeff (M.P i j)) + 1 ≤ polyRepSize (M.P i j) := by
        rw [polyRepSize_eq_mul]
        have : 1 ≤ (M.P i j).support.card * (M.P i j).totalDegree + 1 := Nat.le_add_left 1 _
        nlinarith
      exact (Nat.succ_le_of_lt hlt).trans (Nat.pow_le_pow_right (by decide) hexp)
    have hp_le : polyRepSize (M.P i j) ≤ M.pmcSize := by
      rw [ParametricMC.pmcSize_eq_sum]
      calc polyRepSize (M.P i j) ≤ ∑ c : Fin n, polyRepSize (M.P i c) :=
            Finset.single_le_sum (f := fun c => polyRepSize (M.P i c))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        _ ≤ ∑ r : Fin n, ∑ c : Fin n, polyRepSize (M.P r c) :=
            Finset.single_le_sum (f := fun r => ∑ c : Fin n, polyRepSize (M.P r c))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    calc (z₀ - z₁).natAbs ≤ z₀.natAbs + z₁.natAbs := Int.natAbs_sub_le z₀ z₁
      _ ≤ rowDen M i + rowDen M i * maxCoeff (M.P i j) := Nat.add_le_add hz₀_le hz₁_le
      _ = rowDen M i * (maxCoeff (M.P i j) + 1) := by ring
      _ ≤ 2 ^ M.pmcSize * 2 ^ M.pmcSize :=
          Nat.mul_le_mul hD_le (hmc_le.trans (Nat.pow_le_pow_right (by decide) hp_le))
      _ = 2 ^ (2 * M.pmcSize) := by rw [← pow_add, two_mul]

private theorem intReachMatrix_totalDegree_le {m n : ℕ} (M : ParametricMC m n) (i j : Fin n) :
    (intReachMatrix M i j).totalDegree ≤ M.maxDegree := by
  rw [intReachMatrix_apply]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add, ParametricMC.reachMatrix_apply]
  by_cases hex : i = M.sink ∨ i = M.target
  · simp only [hex, ite_true, sub_zero]
    by_cases hij : i = j <;> simp [hij]
  · simp only [hex, ite_false]
    refine (totalDegree_sub_le' _ _).trans (max_le ?_ (M.deg_le_maxDegree i j))
    split_ifs <;> simp

private theorem det_totalDegree_le {m n : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin m) ℚ))
    {d : ℕ} (hd : ∀ i j, (A i j).totalDegree ≤ d) :
    A.det.totalDegree ≤ n * d := by
  rw [Matrix.det_apply]
  refine (totalDegree_finset_sum_le' _ _).trans (Finset.sup_le fun σ _ => ?_)
  rw [Units.smul_def, zsmul_eq_mul]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin m) ℚ).totalDegree = 0 := by
    rw [show ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin m) ℚ) = C ((Equiv.Perm.sign σ : ℤ) : ℚ)
      by simp, MvPolynomial.totalDegree_C]
  rw [h1, zero_add]
  refine (totalDegree_finset_prod_le' _ _).trans ?_
  calc ∑ i : Fin n, (A (σ i) i).totalDegree
      ≤ ∑ _i : Fin n, d := Finset.sum_le_sum fun i _ => hd (σ i) i
    _ = n * d := by simp

/-! ### Bird Determinant Circuit Synthesis with `eval 0` Integer Tracking -/

private structure ValProg (m : ℕ) where
  size : ℕ
  prog : Program (arithSignature ℚ) m size

private def ValProg.HasWire {m : ℕ} (P : ValProg m) (f : MvPolynomial (Fin m) ℚ) : Prop :=
  ∃ w : Wire m P.size, P.prog.trace (arithInterpretationWith ℚ C) X w = f

private def ValProg.Extends {m : ℕ} (P₁ P₂ : ValProg m) : Prop :=
  ∀ f, P₁.HasWire f → P₂.HasWire f

private def ValProg.EvalZeroBounded {m : ℕ} (P : ValProg m) (K : ℕ) : Prop :=
  ∀ w : Wire m P.size,
    ∃ z : ℤ, MvPolynomial.eval 0 (P.prog.trace (arithInterpretationWith ℚ C) X w) = z ∧
      z.natAbs ≤ K

private theorem ValProg.evalZeroBounded_mono {m : ℕ} {P : ValProg m} {K₁ K₂ : ℕ}
    (h : P.EvalZeroBounded K₁) (hle : K₁ ≤ K₂) : P.EvalZeroBounded K₂ := fun w =>
  let ⟨z, hz, hzle⟩ := h w; ⟨z, hz, hzle.trans hle⟩

private theorem ValProg.push_const {m : ℕ} (P : ValProg m) {K : ℕ} (hK : P.EvalZeroBounded K)
    (z : ℤ) (hz : z.natAbs ≤ K) :
    ∃ P' : ValProg m, P'.size = P.size + 1 ∧ P.Extends P' ∧
      P'.EvalZeroBounded K ∧ P'.HasWire (C (z : ℚ)) := by
  let line : Line (arithSignature ℚ) m P.size := ⟨.const (z : ℚ), Fin.elim0⟩
  refine ⟨⟨P.size + 1, P.prog.gate line⟩, rfl, ?_, ?_, ⟨.gate (Fin.last P.size), ?_⟩⟩
  · intro f ⟨w, hw⟩; exact ⟨w.castSucc, by simpa [Program.trace_gate_castSucc] using hw⟩
  · intro w
    cases w with
    | input i => exact ⟨0, by simp, Nat.zero_le _⟩
    | gate j =>
      induction j using Fin.lastCases with
      | cast j' => simpa [Program.trace_gate_castSucc] using hK (.gate j')
      | last =>
        rw [DepthProg.program_trace_gate_last]
        exact ⟨z, by simp [line, Line.eval, arithInterpretationWith], hz⟩
  · rw [DepthProg.program_trace_gate_last]; rfl

private theorem ValProg.push_add {m : ℕ} (P : ValProg m) {K : ℕ} (hK : P.EvalZeroBounded K)
    {f₁ f₂ : MvPolynomial (Fin m) ℚ} (h₁ : P.HasWire f₁) (h₂ : P.HasWire f₂)
    (hsum : ∃ z : ℤ, MvPolynomial.eval 0 (f₁ + f₂) = z ∧ z.natAbs ≤ K) :
    ∃ P' : ValProg m, P'.size = P.size + 1 ∧ P.Extends P' ∧
      P'.EvalZeroBounded K ∧ P'.HasWire (f₁ + f₂) := by
  obtain ⟨w₁, hw₁⟩ := h₁; obtain ⟨w₂, hw₂⟩ := h₂
  let line : Line (arithSignature ℚ) m P.size := ⟨.add, ![w₁, w₂]⟩
  have hval : (P.prog.gate line).trace (arithInterpretationWith ℚ C) X (.gate (Fin.last P.size)) =
      f₁ + f₂ := by
    rw [DepthProg.program_trace_gate_last]
    exact congrArg₂ (· + ·) hw₁ hw₂
  refine ⟨⟨P.size + 1, P.prog.gate line⟩, rfl, ?_, ?_, ⟨.gate (Fin.last P.size), hval⟩⟩
  · intro f ⟨w, hw⟩; exact ⟨w.castSucc, by simpa [Program.trace_gate_castSucc] using hw⟩
  · intro w
    cases w with
    | input i => exact ⟨0, by simp, Nat.zero_le _⟩
    | gate j =>
      induction j using Fin.lastCases with
      | cast j' => simpa [Program.trace_gate_castSucc] using hK (.gate j')
      | last => rw [hval]; exact hsum

private theorem ValProg.push_mul {m : ℕ} (P : ValProg m) {K : ℕ} (hK : P.EvalZeroBounded K)
    {f₁ f₂ : MvPolynomial (Fin m) ℚ} (h₁ : P.HasWire f₁) (h₂ : P.HasWire f₂)
    (hprod : ∃ z : ℤ, MvPolynomial.eval 0 (f₁ * f₂) = z ∧ z.natAbs ≤ K) :
    ∃ P' : ValProg m, P'.size = P.size + 1 ∧ P.Extends P' ∧
      P'.EvalZeroBounded K ∧ P'.HasWire (f₁ * f₂) := by
  obtain ⟨w₁, hw₁⟩ := h₁; obtain ⟨w₂, hw₂⟩ := h₂
  let line : Line (arithSignature ℚ) m P.size := ⟨.mul, ![w₁, w₂]⟩
  have hval : (P.prog.gate line).trace (arithInterpretationWith ℚ C) X (.gate (Fin.last P.size)) =
      f₁ * f₂ := by
    rw [DepthProg.program_trace_gate_last]
    exact congrArg₂ (· * ·) hw₁ hw₂
  refine ⟨⟨P.size + 1, P.prog.gate line⟩, rfl, ?_, ?_, ⟨.gate (Fin.last P.size), hval⟩⟩
  · intro f ⟨w, hw⟩; exact ⟨w.castSucc, by simpa [Program.trace_gate_castSucc] using hw⟩
  · intro w
    cases w with
    | input i => exact ⟨0, by simp, Nat.zero_le _⟩
    | gate j =>
      induction j using Fin.lastCases with
      | cast j' => simpa [Program.trace_gate_castSucc] using hK (.gate j')
      | last => rw [hval]; exact hprod

private theorem ValProg.exists_monomial {m : ℕ} (P : ValProg m) {K : ℕ} (hK : P.EvalZeroBounded K)
    (α : Fin m →₀ ℕ) (z : ℤ) (hz : z.natAbs ≤ K) :
    ∃ P' : ValProg m,
      P'.size ≤ P.size + α.sum (fun _ k => k) + 1 ∧ P.Extends P' ∧
      P'.EvalZeroBounded K ∧ P'.HasWire (monomial α (z : ℚ)) := by
  suffices hgen : ∀ (d : ℕ) (α : Fin m →₀ ℕ), α.sum (fun _ k => k) = d →
      ∃ P' : ValProg m, P'.size ≤ P.size + d + 1 ∧ P.Extends P' ∧
        P'.EvalZeroBounded K ∧ P'.HasWire (monomial α (z : ℚ)) from
    hgen _ α rfl
  intro d
  induction d with
  | zero =>
    intro α hα
    have hα0 : α = 0 := by
      ext i
      have hle : α i ≤ α.sum (fun _ k => k) := by
        rw [Finsupp.sum]
        by_cases hi : i ∈ α.support
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
        · simp [Finsupp.notMem_support_iff.mp hi]
      simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
    subst hα0
    obtain ⟨P', hs', he', hK', hw'⟩ := P.push_const hK z hz
    exact ⟨P', by omega, he', hK', by simpa [MvPolynomial.monomial_zero'] using hw'⟩
  | succ d ih =>
    intro α hα
    have hne : α ≠ 0 := fun h => by rw [h, Finsupp.sum_zero_index] at hα; omega
    obtain ⟨i, hi⟩ : ∃ i : Fin m, 0 < α i := by
      by_contra hall; push Not at hall
      exact hne (Finsupp.ext fun i => Nat.eq_zero_of_le_zero (hall i))
    let β : Fin m →₀ ℕ := α - Finsupp.single i 1
    have hα_eq : α = β + Finsupp.single i 1 := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [β]; omega
      · simp [β, Ne.symm hji]
    have hβ_sum : β.sum (fun _ k => k) = d := by
      have hadd : α.sum (fun _ k => k) = β.sum (fun _ k => k) + 1 := by
        rw [hα_eq, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl]
      omega
    obtain ⟨P₁, hs₁, he₁, hK₁, hw₁⟩ := ih β hβ_sum
    have hwX : P₁.HasWire (X i) := ⟨.input i, rfl⟩
    have hmul_eq : monomial β (z : ℚ) * X i = monomial α (z : ℚ) := by
      rw [hα_eq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
    obtain ⟨P₂, hs₂, he₂, hK₂, hw₂⟩ := P₁.push_mul hK₁ hw₁ hwX
      ⟨0, by simp, Nat.zero_le _⟩
    rw [hmul_eq] at hw₂
    exact ⟨P₂, by omega, fun f hf => he₂ f (he₁ f hf), hK₂, hw₂⟩

private theorem ValProg.exists_poly {m : ℕ} (P : ValProg m) {K : ℕ} (hK : P.EvalZeroBounded K)
    (hw0 : P.HasWire 0) (f : MvPolynomial (Fin m) ℚ)
    (hint : ∀ α : Fin m →₀ ℕ, ∃ z : ℤ, f.coeff α = z ∧ z.natAbs ≤ K) :
    ∃ P' : ValProg m,
      P'.size ≤ P.size + f.support.card * (f.totalDegree + 2) ∧ P.Extends P' ∧
      P'.EvalZeroBounded K ∧ P'.HasWire f := by
  classical
  let L : List (Fin m →₀ ℕ) := f.support.toList
  have hnodup : L.Nodup := Finset.nodup_toList _
  have hsub : ∀ α ∈ L, α ∈ f.support := fun α h => Finset.mem_toList.mp h
  have hsum_eq : (L.map fun α => monomial α (f.coeff α)).sum = f := by
    have h1 : (L.map fun α => monomial α (f.coeff α)).sum =
        ∑ α ∈ f.support, monomial α (f.coeff α) := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe]
      change (Multiset.map (fun α => monomial α (f.coeff α)) (↑f.support.toList)).sum = _
      rw [Finset.coe_toList]; rfl
    rw [h1, ← MvPolynomial.as_sum f]
  suffices hlist : ∀ (T : List (Fin m →₀ ℕ)), T.Nodup → (∀ α ∈ T, α ∈ f.support) →
      ∃ P' : ValProg m,
        P'.size ≤ P.size + T.length * (f.totalDegree + 2) ∧ P.Extends P' ∧
        P'.EvalZeroBounded K ∧ P'.HasWire (T.map fun α => monomial α (f.coeff α)).sum by
    obtain ⟨P', hs', he', hK', hw'⟩ := hlist L hnodup hsub
    rw [hsum_eq] at hw'
    have hlen : L.length = f.support.card := Finset.length_toList _
    exact ⟨P', by rw [← hlen]; exact hs', he', hK', hw'⟩
  intro T
  induction T with
  | nil =>
    intro _ _
    exact ⟨P, by simp, fun _ h => h, hK, by simpa using hw0⟩
  | cons α ts ih =>
    intro hnd hmem
    rw [List.nodup_cons] at hnd
    obtain ⟨P₁, hs₁, he₁, hK₁, hw₁⟩ := ih hnd.2 (fun β hβ => hmem β (List.mem_cons_of_mem α hβ))
    obtain ⟨zα, hzα, hzα_le⟩ := hint α
    have hdeg_α : α.sum (fun _ k => k) ≤ f.totalDegree :=
      MvPolynomial.le_totalDegree (hmem α List.mem_cons_self)
    obtain ⟨P₂, hs₂, he₂, hK₂, hw_mon⟩ := P₁.exists_monomial hK₁ α zα hzα_le
    rw [← hzα] at hw_mon
    have hev_sum : ∃ z : ℤ,
        MvPolynomial.eval 0 (monomial α (f.coeff α) +
          (ts.map fun β => monomial β (f.coeff β)).sum) = z ∧ z.natAbs ≤ K := by
      have hev_mon : ∀ β : Fin m →₀ ℕ,
          MvPolynomial.eval (0 : Fin m → ℚ) (monomial β (f.coeff β)) =
            if β = 0 then f.coeff 0 else 0 := fun β => by
        by_cases h0 : β = 0
        · subst h0; simp
        · simp only [h0, ite_false]
          rw [MvPolynomial.eval_monomial]
          obtain ⟨i, hi⟩ : ∃ i, β i ≠ 0 := by
            by_contra hall; push Not at hall; exact h0 (Finsupp.ext hall)
          have h0p : (0 : ℚ) ^ (β i) = 0 := zero_pow hi
          have hprod0 : (β.prod fun i e => (0 : Fin m → ℚ) i ^ e) = 0 := by
            rw [Finsupp.prod]
            exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi) (by simpa using h0p)
          rw [hprod0, mul_zero]
      have hev_ts : MvPolynomial.eval (0 : Fin m → ℚ)
            (ts.map fun β => monomial β (f.coeff β)).sum =
          if (0 : Fin m →₀ ℕ) ∈ ts then f.coeff 0 else 0 := by
        have hgen : ∀ (U : List (Fin m →₀ ℕ)), U.Nodup →
            MvPolynomial.eval (0 : Fin m → ℚ) (U.map fun β => monomial β (f.coeff β)).sum =
              if (0 : Fin m →₀ ℕ) ∈ U then f.coeff 0 else 0 := by
          intro U
          induction U with
          | nil => intro _; simp
          | cons b bs ihb =>
            intro hndU
            rw [List.nodup_cons] at hndU
            simp only [List.map_cons, List.sum_cons, map_add, hev_mon, ihb hndU.2, List.mem_cons]
            by_cases hb0 : b = 0
            · subst hb0
              have hnot : (0 : Fin m →₀ ℕ) ∉ bs := hndU.1
              simp [hnot]
            · simp [Ne.symm hb0, hb0]
        exact hgen ts hnd.2
      rw [map_add, hev_mon, hev_ts]
      by_cases hα0 : α = 0
      · subst hα0
        have hnot : (0 : Fin m →₀ ℕ) ∉ ts := hnd.1
        obtain ⟨z0, hz0, hz0_le⟩ := hint 0
        exact ⟨z0, by simp [hnot, hz0], hz0_le⟩
      · by_cases h0ts : (0 : Fin m →₀ ℕ) ∈ ts
        · obtain ⟨z0, hz0, hz0_le⟩ := hint 0
          exact ⟨z0, by simp [hα0, h0ts, hz0], hz0_le⟩
        · exact ⟨0, by simp [hα0, h0ts], Nat.zero_le _⟩
    obtain ⟨P₃, hs₃, he₃, hK₃, hw₃⟩ := P₂.push_add hK₂ hw_mon (he₂ _ hw₁) hev_sum
    refine ⟨P₃, ?_, fun g hg => he₃ g (he₂ g (he₁ g hg)), hK₃, by simpa using hw₃⟩
    simp only [List.length_cons, Nat.add_mul, one_mul]
    omega

/-- Helper to sum a list of polynomials already in `P` with uniform `eval 0` bound `B_el`. -/
private theorem ValProg.exists_sum_list {m : ℕ} (P : ValProg m) {K B_el : ℕ}
    (hK : P.EvalZeroBounded K) (hw0 : P.HasWire 0) (L : List (MvPolynomial (Fin m) ℚ))
    (hL : ∀ f ∈ L, P.HasWire f ∧ ∃ z : ℤ, MvPolynomial.eval 0 f = z ∧ z.natAbs ≤ B_el)
    (hbound : L.length * B_el ≤ K) :
    ∃ P' : ValProg m, P'.size ≤ P.size + L.length ∧ P.Extends P' ∧
      P'.EvalZeroBounded K ∧ P'.HasWire L.sum ∧
      ∃ z : ℤ, MvPolynomial.eval 0 L.sum = z ∧ z.natAbs ≤ L.length * B_el := by
  induction L with
  | nil => exact ⟨P, by simp, fun _ h => h, hK, by simpa using hw0, 0, by simp, Nat.zero_le _⟩
  | cons a as ih =>
    obtain ⟨hwa, za, hza, hza_le⟩ := hL a List.mem_cons_self
    have hbound_as : as.length * B_el ≤ K := by
      simp only [List.length_cons, Nat.add_mul, one_mul] at hbound; omega
    obtain ⟨P₁, hs₁, he₁, hK₁, hwas, zas, hzas, hzas_le⟩ :=
      ih (fun f hf => hL f (List.mem_cons_of_mem a hf)) hbound_as
    have hsum_z : ∃ z : ℤ, MvPolynomial.eval 0 (a + as.sum) = z ∧
        z.natAbs ≤ (a :: as).length * B_el := by
      refine ⟨za + zas, by rw [map_add, hza, hzas]; push_cast; rfl, ?_⟩
      calc (za + zas).natAbs ≤ za.natAbs + zas.natAbs := Int.natAbs_add_le za zas
        _ ≤ B_el + as.length * B_el := Nat.add_le_add hza_le hzas_le
        _ = (a :: as).length * B_el := by simp [Nat.add_mul, add_comm]
    obtain ⟨z, hz, hzle⟩ := hsum_z
    obtain ⟨P₂, hs₂, he₂, hK₂, hw₂⟩ := P₁.push_add hK₁ (he₁ a hwa) hwas ⟨z, hz, hzle.trans hbound⟩
    exact ⟨P₂, by simp only [List.length_cons]; omega, fun f hf => he₂ f (he₁ f hf), hK₂,
      by simpa using hw₂, z, by simpa using hz, hzle⟩

/-- Synthesize `A.det` via Bird's division-free algorithm (`BirdDet.Spec.birdDet`,
`Cslib.Circuits.Bird.spec_eq_det`) on top of an initial `ValProg` already containing all entries
of `A`, keeping size `≤ P.size + 4 * n^4 + 4` and every wire's `eval 0` an integer of magnitude
`≤ (2 * max n 1 * K₀) ^ max n 1`. -/
private theorem ValProg.exists_bird_det {m n : ℕ}
    (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin m) ℚ))
    (P : ValProg m) {K₀ : ℕ} (hK₀_pos : 1 ≤ K₀) (hK₀ : P.EvalZeroBounded K₀)
    (hA : ∀ i j : Fin n, P.HasWire (A i j)) :
    let K := (2 * max n 1 * K₀) ^ max n 1
    ∃ P' : ValProg m,
      P'.size ≤ P.size + 4 * n ^ 4 + 4 ∧ P.Extends P' ∧
      P'.EvalZeroBounded K ∧ P'.HasWire A.det := by
  intro K
  have hK₀_le_K : K₀ ≤ K := by
    have h1 : K₀ ≤ 2 * max n 1 * K₀ := by nlinarith [le_max_right n 1]
    have h2 : 1 ≤ 2 * max n 1 * K₀ := by omega
    calc K₀ ≤ (2 * max n 1 * K₀) ^ 1 := by simpa using h1
      _ ≤ (2 * max n 1 * K₀) ^ max n 1 := Nat.pow_le_pow_right h2 (le_max_right n 1)
  have h1_le_K : 1 ≤ K := hK₀_pos.trans hK₀_le_K
  obtain ⟨P₁, hs₁, he₁, hK₁, hw0⟩ :=
    P.push_const (ValProg.evalZeroBounded_mono hK₀ hK₀_le_K) 0 (Nat.zero_le _)
  obtain ⟨P₂, hs₂, he₂, hK₂, hw1⟩ := P₁.push_const hK₁ 1 h1_le_K
  obtain ⟨P₃, hs₃, he₃, hK₃, hwm1⟩ := P₂.push_const hK₂ (-1) (by simpa using h1_le_K)
  have hP₃ext : P.Extends P₃ := fun f hf => he₃ f (he₂ f (he₁ f hf))
  have hw0_3 : P₃.HasWire 0 := by simpa using he₃ _ (he₂ _ hw0)
  have hw1_3 : P₃.HasWire 1 := by simpa using he₃ _ hw1
  cases n with
  | zero =>
    refine ⟨P₃, by omega, hP₃ext, hK₃, ?_⟩
    rw [Matrix.det_fin_zero]; exact hw1_3
  | succ k =>
    let n' := k + 1
    have hn'1 : max n' 1 = n' := max_eq_left (Nat.succ_pos k)
    have hA_z : ∀ i j : Fin n', ∃ z : ℤ, MvPolynomial.eval 0 (A i j) = z ∧ z.natAbs ≤ K₀ := by
      intro i j
      obtain ⟨w, hw⟩ := hA i j
      obtain ⟨z, hz, hzle⟩ := hK₀ w
      exact ⟨z, hw ▸ hz, hzle⟩
    -- One Bird step `F ↦ BirdDet.Spec.stepEntry A F` adds `≤ n' * n' * (3 * n' + 3)` gates.
    have hBirdStep : ∀ (Q : ValProg m) (F : Matrix (Fin n') (Fin n') (MvPolynomial (Fin m) ℚ))
        (M_cur : ℕ), P₃.Extends Q → Q.EvalZeroBounded K →
        (∀ i j : Fin n', Q.HasWire (F i j) ∧
          ∃ z : ℤ, MvPolynomial.eval 0 (F i j) = z ∧ z.natAbs ≤ M_cur) →
        2 * n' * K₀ * M_cur ≤ K →
        ∃ Q' : ValProg m,
          Q'.size ≤ Q.size + n' * n' * (3 * n' + 3) ∧ Q.Extends Q' ∧ Q'.EvalZeroBounded K ∧
          ∀ i j : Fin n', Q'.HasWire (BirdDet.Spec.stepEntry A F i j) ∧
            ∃ z : ℤ, MvPolynomial.eval 0 (BirdDet.Spec.stepEntry A F i j) = z ∧
              z.natAbs ≤ 2 * n' * K₀ * M_cur := by
      intro Q F M_cur hP₃Q hQK hF hM_le
      have hOneEntry : ∀ (R : ValProg m) (i j : Fin n'), P₃.Extends R → Q.Extends R →
          R.EvalZeroBounded K →
          ∃ R' : ValProg m,
            R'.size ≤ R.size + (3 * n' + 3) ∧ R.Extends R' ∧ R'.EvalZeroBounded K ∧
            R'.HasWire (BirdDet.Spec.stepEntry A F i j) ∧
            ∃ z : ℤ, MvPolynomial.eval 0 (BirdDet.Spec.stepEntry A F i j) = z ∧
              z.natAbs ≤ 2 * n' * K₀ * M_cur := by
        intro R i j hP₃R hQR hRK
        let tail : List (Fin n') := (List.finRange n').filter (fun r => decide (i < r))
        have htail_len : tail.length ≤ n' :=
          (List.length_filter_le _ _).trans (by simp)
        have htail_sum : ∀ g : Fin n' → MvPolynomial (Fin m) ℚ,
            (tail.map g).sum = ∑ r ∈ Finset.Ioi i, g r := by
          intro g
          have hfilt : ∀ (L : List (Fin n')), L.Nodup →
              ((L.filter (fun r => decide (i < r))).map g).sum =
                ∑ r ∈ L.toFinset.filter (fun r => i < r), g r := by
            intro L
            induction L with
            | nil => intro _; simp
            | cons a as ihL =>
              intro hnd
              rw [List.nodup_cons] at hnd
              simp only [List.filter_cons, List.toFinset_cons]
              by_cases hia : i < a
              · have hnot : a ∉ as.toFinset.filter (fun r => i < r) := by
                  simp [hnd.1]
                simp [hia, Finset.filter_insert, Finset.sum_insert hnot, ihL hnd.2]
              · simp [hia, Finset.filter_insert, ihL hnd.2]
          rw [hfilt (List.finRange n') (List.nodup_finRange n')]
          congr 1; ext r; simp [Finset.mem_Ioi]
        have htr_bound : tail.length * M_cur ≤ K := by
          have h1 : tail.length * M_cur ≤ n' * M_cur := Nat.mul_le_mul_right M_cur htail_len
          have h2 : n' * M_cur ≤ (2 * n' * K₀) * M_cur :=
            Nat.mul_le_mul_right M_cur (by nlinarith)
          exact h1.trans (h2.trans hM_le)
        obtain ⟨R₁, hs₁', he₁', hK₁', hw_tr, ztr, hztr, hztr_le⟩ :=
          R.exists_sum_list hRK (hP₃R _ hw0_3) (tail.map fun r => F r r) (fun f hf => by
            obtain ⟨r, _, rfl⟩ := List.mem_map.mp hf
            obtain ⟨hwf, zf, hzf, hzf_le⟩ := hF r r
            exact ⟨hQR _ hwf, zf, hzf, hzf_le⟩) (by simpa using htr_bound)
        rw [htail_sum] at hw_tr hztr
        have hneg_le : ztr.natAbs ≤ K := hztr_le.trans (by simpa using htr_bound)
        obtain ⟨R₂, hs₂', he₂', hK₂', hw_ntr⟩ := R₁.push_mul hK₁' (he₁' _ (hP₃R _ hwm1)) hw_tr
          ⟨-ztr, by rw [map_mul, MvPolynomial.eval_C, hztr]; push_cast; ring,
            by simpa using hneg_le⟩
        have hntr_eq : C (-1 : ℚ) * (∑ r ∈ Finset.Ioi i, F r r) = -(∑ r ∈ Finset.Ioi i, F r r) := by
          rw [map_neg, map_one, neg_one_mul]
        push_cast at hw_ntr
        rw [hntr_eq] at hw_ntr
        obtain ⟨za, hza, hza_le⟩ := hA_z i j
        have ht1_le : ((-ztr) * za).natAbs ≤ n' * K₀ * M_cur := by
          rw [Int.natAbs_mul, Int.natAbs_neg]
          have h1 : ztr.natAbs ≤ n' * M_cur := by
            have := hztr_le; simp at this; exact this.trans (Nat.mul_le_mul_right M_cur htail_len)
          calc ztr.natAbs * za.natAbs ≤ (n' * M_cur) * K₀ := Nat.mul_le_mul h1 hza_le
            _ = n' * K₀ * M_cur := by ring
        obtain ⟨R₃, hs₃', he₃', hK₃', hw_t1⟩ := R₂.push_mul hK₂' hw_ntr
          (he₂' _ (he₁' _ (hP₃R _ (hP₃ext _ (hA i j)))))
          ⟨(-ztr) * za, by rw [map_mul, map_neg, hztr, hza]; push_cast; ring,
            ht1_le.trans (by
              have : n' * K₀ * M_cur ≤ 2 * n' * K₀ * M_cur := by
                calc n' * K₀ * M_cur = 1 * (n' * K₀ * M_cur) := (one_mul _).symm
                  _ ≤ 2 * (n' * K₀ * M_cur) := Nat.mul_le_mul_right _ (by decide)
                  _ = 2 * n' * K₀ * M_cur := by ring
              exact this.trans hM_le)⟩
        have hProds : ∀ (L : List (Fin n')) (S : ValProg m),
            P₃.Extends S → Q.Extends S → S.EvalZeroBounded K →
            ∃ S' : ValProg m, S'.size ≤ S.size + L.length ∧ S.Extends S' ∧
              S'.EvalZeroBounded K ∧
              ∀ r ∈ L, S'.HasWire (F i r * A r j) ∧
                ∃ z : ℤ, MvPolynomial.eval 0 (F i r * A r j) = z ∧ z.natAbs ≤ M_cur * K₀ := by
          intro L
          induction L with
          | nil => intro S _ _ hSK; exact ⟨S, by simp, fun _ h => h, hSK, fun _ h => by simp at h⟩
          | cons r rs ihr =>
            intro S hP₃S hQS hSK
            obtain ⟨S₁, hs₁'', he₁'', hK₁'', hdone⟩ := ihr S hP₃S hQS hSK
            obtain ⟨hwF, zF, hzF, hzF_le⟩ := hF i r
            obtain ⟨zA, hzA, hzA_le⟩ := hA_z r j
            have hprod_le : (zF * zA).natAbs ≤ M_cur * K₀ := by
              rw [Int.natAbs_mul]; exact Nat.mul_le_mul hzF_le hzA_le
            have hprod_K : (zF * zA).natAbs ≤ K := by
              have h1 : M_cur * K₀ ≤ 2 * n' * K₀ * M_cur := by
                calc M_cur * K₀ = 1 * (K₀ * M_cur) := by ring
                  _ ≤ (2 * n') * (K₀ * M_cur) := Nat.mul_le_mul_right _ (by omega)
                  _ = 2 * n' * K₀ * M_cur := by ring
              exact hprod_le.trans (h1.trans hM_le)
            obtain ⟨S₂, hs₂'', he₂'', hK₂'', hwP⟩ := S₁.push_mul hK₁''
              (he₁'' _ (hQS _ hwF)) (he₁'' _ (hP₃S _ (hP₃ext _ (hA r j))))
              ⟨zF * zA, by rw [map_mul, hzF, hzA]; push_cast; rfl, hprod_K⟩
            refine ⟨S₂, by simp only [List.length_cons]; omega, fun f hf => he₂'' f (he₁'' f hf),
              hK₂'', fun r' hr' => ?_⟩
            rw [List.mem_cons] at hr'
            rcases hr' with rfl | hr'
            · exact ⟨hwP, zF * zA, by rw [map_mul, hzF, hzA]; push_cast; rfl, hprod_le⟩
            · obtain ⟨hw', hz'⟩ := hdone r' hr'; exact ⟨he₂'' _ hw', hz'⟩
        obtain ⟨R₄, hs₄', he₄', hK₄', hprods⟩ := hProds tail R₃
          (fun f hf => he₃' f (he₂' f (he₁' f (hP₃R f hf))))
          (fun f hf => he₃' f (he₂' f (he₁' f (hQR f hf)))) hK₃'
        have ht2_bound : tail.length * (M_cur * K₀) ≤ K := by
          calc tail.length * (M_cur * K₀) ≤ n' * (M_cur * K₀) := Nat.mul_le_mul_right _ htail_len
            _ = 1 * (n' * K₀ * M_cur) := by ring
            _ ≤ 2 * (n' * K₀ * M_cur) := Nat.mul_le_mul_right _ (by decide)
            _ = 2 * n' * K₀ * M_cur := by ring
            _ ≤ K := hM_le
        obtain ⟨R₅, hs₅', he₅', hK₅', hw_t2, zt2, hzt2, hzt2_le⟩ :=
          R₄.exists_sum_list hK₄' (he₄' _ (he₃' _ (he₂' _ (he₁' _ (hP₃R _ hw0_3)))))
            (tail.map fun r => F i r * A r j)
            (fun f hf => by obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hf; exact hprods r hr)
            (by simpa using ht2_bound)
        rw [htail_sum] at hw_t2 hzt2
        have hfinal_le : ((-ztr) * za + zt2).natAbs ≤ 2 * n' * K₀ * M_cur := by
          have hzt2' : zt2.natAbs ≤ n' * K₀ * M_cur := by
            have hle_t : zt2.natAbs ≤ tail.length * (M_cur * K₀) := by
              simpa [List.length_map] using hzt2_le
            calc zt2.natAbs ≤ tail.length * (M_cur * K₀) := hle_t
              _ ≤ n' * (M_cur * K₀) := Nat.mul_le_mul_right _ htail_len
              _ = n' * K₀ * M_cur := by ring
          calc ((-ztr) * za + zt2).natAbs
              ≤ ((-ztr) * za).natAbs + zt2.natAbs := Int.natAbs_add_le _ _
            _ ≤ n' * K₀ * M_cur + n' * K₀ * M_cur := Nat.add_le_add ht1_le hzt2'
            _ = 2 * n' * K₀ * M_cur := by ring
        obtain ⟨R₆, hs₆', he₆', hK₆', hw_fin⟩ := R₅.push_add hK₅'
          (he₅' _ (he₄' _ hw_t1)) hw_t2
          ⟨(-ztr) * za + zt2, by rw [map_add, map_mul, map_neg, hztr, hza, hzt2]; push_cast; ring,
            hfinal_le.trans hM_le⟩
        have hstep_eq : (-(∑ r ∈ Finset.Ioi i, F r r)) * A i j +
            ∑ r ∈ Finset.Ioi i, F i r * A r j = BirdDet.Spec.stepEntry A F i j := by
          rw [BirdDet.Spec.stepEntry_eq]; rfl
        rw [hstep_eq] at hw_fin
        have hev_fin : MvPolynomial.eval 0 (BirdDet.Spec.stepEntry A F i j) =
            ((-ztr) * za + zt2 : ℤ) := by
          rw [← hstep_eq, map_add, map_mul, map_neg, hztr, hza, hzt2]; push_cast; ring
        have hlen_map : (tail.map fun r => F r r).length = tail.length := List.length_map _
        have hlen_map2 : (tail.map fun r => F i r * A r j).length = tail.length := List.length_map _
        refine ⟨R₆, by omega,
          fun f hf => he₆' f (he₅' f (he₄' f (he₃' f (he₂' f (he₁' f hf))))),
          hK₆', hw_fin, (-ztr) * za + zt2, hev_fin, hfinal_le⟩
      let pairs : List (Fin n' × Fin n') :=
        (List.finRange n').flatMap fun i => (List.finRange n').map fun j => (i, j)
      have hpairs_len : pairs.length = n' * n' := by
        simp [pairs, List.length_flatMap]
      have hLoop : ∀ (L : List (Fin n' × Fin n')),
          ∃ Q' : ValProg m,
            Q'.size ≤ Q.size + L.length * (3 * n' + 3) ∧ Q.Extends Q' ∧ Q'.EvalZeroBounded K ∧
            ∀ p ∈ L, Q'.HasWire (BirdDet.Spec.stepEntry A F p.1 p.2) ∧
              ∃ z : ℤ, MvPolynomial.eval 0 (BirdDet.Spec.stepEntry A F p.1 p.2) = z ∧
                z.natAbs ≤ 2 * n' * K₀ * M_cur := by
        intro L
        induction L with
        | nil => exact ⟨Q, by simp, fun _ h => h, hQK, fun _ h => by simp at h⟩
        | cons p ps ihL =>
          obtain ⟨R, hsR, heR, hKR, hdone⟩ := ihL
          obtain ⟨R', hsR', heR', hKR', hwP, hzP⟩ :=
            hOneEntry R p.1 p.2 (fun f hf => heR f (hP₃Q f hf)) heR hKR
          refine ⟨R', by simp only [List.length_cons, Nat.add_mul, one_mul]; omega,
            fun f hf => heR' f (heR f hf), hKR', fun q hq => ?_⟩
          rw [List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact ⟨hwP, hzP⟩
          · obtain ⟨hw', hz'⟩ := hdone q hq; exact ⟨heR' _ hw', hz'⟩
      obtain ⟨Q', hsQ', heQ', hKQ', hdone⟩ := hLoop pairs
      exact ⟨Q', by rw [← hpairs_len]; exact hsQ', heQ', hKQ',
        fun i j => hdone (i, j) (by simp [pairs])⟩
    -- Iterate Bird's step `t` times (`0 ≤ t ≤ k`).
    have hIter : ∀ t : ℕ, t ≤ k →
        ∃ Q : ValProg m,
          Q.size ≤ P₃.size + t * (n' * n' * (3 * n' + 3)) ∧ P₃.Extends Q ∧ Q.EvalZeroBounded K ∧
          ∀ i j : Fin n', Q.HasWire ((BirdDet.Spec.stepEntry A)^[t] A i j) ∧
            ∃ z : ℤ, MvPolynomial.eval 0 ((BirdDet.Spec.stepEntry A)^[t] A i j) = z ∧
              z.natAbs ≤ (2 * n' * K₀) ^ (t + 1) := by
      intro t ht
      induction t with
      | zero =>
        refine ⟨P₃, by simp, fun _ h => h, hK₃, fun i j => ?_⟩
        obtain ⟨z, hz, hzle⟩ := hA_z i j
        refine ⟨hP₃ext _ (hA i j), z, hz, hzle.trans ?_⟩
        rw [pow_one]
        calc K₀ = 1 * K₀ := (one_mul K₀).symm
          _ ≤ (2 * n') * K₀ := Nat.mul_le_mul_right K₀ (by omega)
      | succ t iht =>
        obtain ⟨Q, hsQ, heQ, hKQ, hF⟩ := iht (by omega)
        have hM_le : 2 * n' * K₀ * (2 * n' * K₀) ^ (t + 1) ≤ K := by
          have h1 : 1 ≤ 2 * n' * K₀ := Nat.mul_pos (by omega) hK₀_pos
          have heq : 2 * n' * K₀ * (2 * n' * K₀) ^ (t + 1) = (2 * n' * K₀) ^ (t + 2) := by ring
          rw [heq]; dsimp only [K]; rw [hn'1]
          exact Nat.pow_le_pow_right h1 (by omega)
        obtain ⟨Q', hsQ', heQ', hKQ', hF'⟩ :=
          hBirdStep Q ((BirdDet.Spec.stepEntry A)^[t] A) ((2 * n' * K₀) ^ (t + 1)) heQ hKQ hF hM_le
        refine ⟨Q', by rw [Nat.succ_mul]; omega, fun f hf => heQ' f (heQ f hf), hKQ', fun i j => ?_⟩
        rw [Function.iterate_succ_apply']
        obtain ⟨hw, z, hz, hzle⟩ := hF' i j
        exact ⟨hw, z, hz, by rwa [pow_succ, mul_comm]⟩
    obtain ⟨Q_fin, hsQ, heQ, hKQ, hFfin⟩ := hIter k le_rfl
    obtain ⟨hw00, z00, hz00, hz00_le⟩ := hFfin 0 0
    have hK_eq : (2 * n' * K₀) ^ (k + 1) = K := by dsimp only [K, n']; rw [hn'1]
    have hsz_step : k * (n' * n' * (3 * n' + 3)) ≤ 4 * (k + 1) ^ 4 := by
      have h1 : k * (n' * n' * (3 * n' + 3)) + 3 * n' ^ 2 = 3 * (k + 1) ^ 4 := by
        dsimp only [n']; ring
      omega
    have hP3_sz : P₃.size = P.size + 3 := by omega
    have hdet_eq : (-1 : MvPolynomial (Fin m) ℚ) ^ k * (BirdDet.Spec.stepEntry A)^[k] A 0 0 =
        A.det := by
      rw [← BirdDet.Spec.birdDetSpec_succ, Cslib.Circuits.Bird.spec_eq_det]
    by_cases heven : Even k
    · have hsign : (-1 : MvPolynomial (Fin m) ℚ) ^ k = 1 := heven.neg_one_pow
      rw [hsign, one_mul] at hdet_eq
      rw [hdet_eq] at hw00
      exact ⟨Q_fin, by omega, fun f hf => heQ f (hP₃ext f hf), hKQ, hw00⟩
    · have hodd : Odd k := Nat.not_even_iff_odd.mp heven
      have hsign : (-1 : MvPolynomial (Fin m) ℚ) ^ k = C (-1 : ℚ) := by
        rw [hodd.neg_one_pow, map_neg, map_one]
      rw [hsign] at hdet_eq
      obtain ⟨Q_out, hsO, heO, hKO, hw_out⟩ := Q_fin.push_mul hKQ (heQ _ hwm1) hw00
        ⟨-z00, by rw [map_mul, MvPolynomial.eval_C, hz00]; push_cast; ring,
          by simpa [hK_eq] using hz00_le⟩
      push_cast at hw_out
      rw [hdet_eq] at hw_out
      exact ⟨Q_out, by omega, fun f hf => heO f (heQ f (hP₃ext f hf)), hKO, hw_out⟩

/-! ### `SignConst` Circuits for Determinants of `intReachMatrix` and Its Row Replacements -/

private theorem support_card_mul_deg_le_pmcEntry {m n : ℕ} (M : ParametricMC m n) (i j : Fin n) :
    (intReachMatrix M i j).support.card * ((intReachMatrix M i j).totalDegree + 2) ≤
      3 * polyRepSize (M.P i j) + 2 := by
  have hsub : (intReachMatrix M i j).support ⊆ insert 0 (M.P i j).support := by
    intro α hα
    rw [Finset.mem_insert]
    by_cases hα0 : α = 0
    · exact Or.inl hα0
    · right
      rw [MvPolynomial.mem_support_iff] at hα ⊢
      intro hp0
      apply hα
      rw [intReachMatrix_apply, MvPolynomial.coeff_C_mul, ParametricMC.reachMatrix_apply]
      by_cases hex : i = M.sink ∨ i = M.target
      · simp only [hex, ite_true, sub_zero]
        by_cases hij : i = j <;> simp [hij, MvPolynomial.coeff_one, Ne.symm hα0]
      · simp only [hex, ite_false]
        rw [coeff_sub_eq, hp0, sub_zero]
        by_cases hij : i = j <;> simp [hij, MvPolynomial.coeff_one, Ne.symm hα0]
  have hdeg : (intReachMatrix M i j).totalDegree ≤ (M.P i j).totalDegree := by
    rw [intReachMatrix_apply]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add, ParametricMC.reachMatrix_apply]
    by_cases hex : i = M.sink ∨ i = M.target
    · simp only [hex, ite_true, sub_zero]
      by_cases hij : i = j <;> simp [hij]
    · simp only [hex, ite_false]
      refine (totalDegree_sub_le' _ _).trans (max_le ?_ le_rfl)
      split_ifs <;> simp
  have hcard : (intReachMatrix M i j).support.card ≤ (M.P i j).support.card + 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  by_cases hd0 : (M.P i j).totalDegree = 0
  · have hsub0 : (intReachMatrix M i j).support ⊆ {0} := by
      intro α hα
      have hα' := hsub hα
      rw [Finset.mem_insert] at hα'
      rcases hα' with rfl | hαp
      · exact Finset.mem_singleton_self 0
      · rw [Finset.mem_singleton]
        have hsum : α.sum (fun _ k => k) = 0 :=
          Nat.eq_zero_of_le_zero ((MvPolynomial.le_totalDegree hαp).trans hd0.le)
        ext r
        have hle : α r ≤ α.sum (fun _ k => k) := by
          rw [Finsupp.sum]
          by_cases hr : r ∈ α.support
          · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hr
          · simp [Finsupp.notMem_support_iff.mp hr]
        simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
    have hc1 : (intReachMatrix M i j).support.card ≤ 1 :=
      (Finset.card_le_card hsub0).trans (by simp)
    have hd' : (intReachMatrix M i j).totalDegree = 0 := by omega
    rw [hd']; have := two_le_polyRepSize (M.P i j); omega
  · have hd1 : 1 ≤ (M.P i j).totalDegree := Nat.one_le_iff_ne_zero.mpr hd0
    have hs1 : 1 ≤ (M.P i j).support.card := by
      have hne : M.P i j ≠ 0 := fun h => by
        rw [h, MvPolynomial.totalDegree_zero] at hd0; exact hd0 rfl
      exact Finset.card_pos.mpr (MvPolynomial.support_nonempty.mpr hne)
    have hrep : 2 * ((M.P i j).support.card * (M.P i j).totalDegree + 1) ≤
        polyRepSize (M.P i j) := by
      rw [polyRepSize_eq_mul]
      have h2 : 2 ≤ Nat.log 2 (maxCoeff (M.P i j)) + 2 := Nat.le_add_left 2 _
      calc 2 * ((M.P i j).support.card * (M.P i j).totalDegree + 1)
          = ((M.P i j).support.card * (M.P i j).totalDegree + 1) * 2 := mul_comm _ _
        _ ≤ ((M.P i j).support.card * (M.P i j).totalDegree + 1) *
              (Nat.log 2 (maxCoeff (M.P i j)) + 2) := Nat.mul_le_mul_left _ h2
    calc (intReachMatrix M i j).support.card * ((intReachMatrix M i j).totalDegree + 2)
        ≤ ((M.P i j).support.card + 1) * ((M.P i j).totalDegree + 2) :=
          Nat.mul_le_mul hcard (Nat.add_le_add_right hdeg 2)
      _ ≤ (2 * (M.P i j).support.card) * (3 * (M.P i j).totalDegree) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 6 * ((M.P i j).support.card * (M.P i j).totalDegree) := by ring
      _ ≤ 3 * polyRepSize (M.P i j) + 2 := by omega

private theorem maxDegree_le_pmcSize {m n : ℕ} (M : ParametricMC m n) :
    M.maxDegree ≤ M.pmcSize := by
  rw [ParametricMC.maxDegree_eq_sup]
  refine Finset.sup_le fun p _ => (totalDegree_le_polyRepSize (M.P p.1 p.2)).trans ?_
  rw [ParametricMC.pmcSize_eq_sum]
  calc polyRepSize (M.P p.1 p.2) ≤ ∑ c : Fin n, polyRepSize (M.P p.1 c) :=
        Finset.single_le_sum (f := fun c => polyRepSize (M.P p.1 c))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ p.2)
    _ ≤ ∑ r : Fin n, ∑ c : Fin n, polyRepSize (M.P r c) :=
        Finset.single_le_sum (f := fun r => ∑ c : Fin n, polyRepSize (M.P r c))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ p.1)

/-- Polynomial-size, polylog-depth `SignConst` circuit for `det(A)` when `A` is `intReachMatrix M`
or a target-row unit replacement. -/
theorem exists_signCircuit_det_of_intReachMatrix {m n : ℕ} (M : ParametricMC m n)
    (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin m) ℚ))
    (hA : ∀ r c : Fin n, A r c = intReachMatrix M r c ∨ A r c = 0 ∨ A r c = 1) :
    ∃ c : Circuit (arithSignature SignConst) m 1,
      signCircPoly c 0 = A.det ∧
      c.size ≤ 10 ^ 8 * M.pmcSize ^ 26 ∧
      c.depth ≤ 50 * (Nat.clog 2 M.pmcSize + 1) * (Nat.clog 2 (n * M.maxDegree + 2) + 1) := by
  let L := M.pmcSize
  have hn2 : 2 ≤ n := M.hn
  have h2n2 : 2 * (n * n) ≤ L := M.two_mul_sq_le_pmcSize
  have hL8 : 8 ≤ L := by nlinarith
  have hnL : n ≤ L := by nlinarith
  have hdL : M.maxDegree ≤ L := maxDegree_le_pmcSize M
  let K₀ := 2 ^ (2 * L)
  have hK₀_pos : 1 ≤ K₀ := Nat.one_le_pow _ _ (by decide)
  -- Step 1: Build a `ValProg` computing all entries of `A` with `EvalZeroBounded K₀`.
  let P_init : ValProg m := ⟨0, .empty⟩
  have hP_init_K : P_init.EvalZeroBounded K₀ := fun w => by
    cases w with | input i => exact ⟨0, by simp, Nat.zero_le _⟩ | gate j => exact j.elim0
  obtain ⟨P₀, hs₀, _, hK₀_0, hw0⟩ := P_init.push_const hP_init_K 0 (Nat.zero_le _)
  obtain ⟨P₁, hs₁, he₁, hK₀_1, hw1⟩ := P₀.push_const hK₀_0 1 hK₀_pos
  have hw0_1 : P₁.HasWire 0 := by simpa using he₁ _ hw0
  have hw1_1 : P₁.HasWire 1 := by simpa using hw1
  let allPairs : List (Fin n × Fin n) :=
    (List.finRange n).flatMap fun r => (List.finRange n).map fun c => (r, c)
  have hBuildA : ∀ (ps : List (Fin n × Fin n)),
      ∃ P : ValProg m,
        P.size ≤ P₁.size + (ps.map fun p => 3 * polyRepSize (M.P p.1 p.2) + 2).sum ∧
        P₁.Extends P ∧ P.EvalZeroBounded K₀ ∧ ∀ p ∈ ps, P.HasWire (A p.1 p.2) := by
    intro ps
    induction ps with
    | nil => exact ⟨P₁, by simp, fun _ h => h, hK₀_1, fun _ h => by simp at h⟩
    | cons p rest ih =>
      obtain ⟨P, hsP, heP, hKP, hdone⟩ := ih
      rcases hA p.1 p.2 with heq | h0 | h1
      · obtain ⟨P', hsP', heP', hKP', hwP'⟩ :=
          P.exists_poly hKP (heP _ hw0_1) (intReachMatrix M p.1 p.2)
            (intReachMatrix_coeff_int M p.1 p.2)
        have hcost := support_card_mul_deg_le_pmcEntry M p.1 p.2
        refine ⟨P', by simp only [List.map_cons, List.sum_cons]; omega,
          fun f hf => heP' f (heP f hf), hKP', fun q hq => ?_⟩
        rw [List.mem_cons] at hq
        rcases hq with rfl | hq
        · rw [heq]; exact hwP'
        · exact heP' _ (hdone q hq)
      · refine ⟨P, by simp only [List.map_cons, List.sum_cons]; omega, heP, hKP, fun q hq => ?_⟩
        rw [List.mem_cons] at hq
        rcases hq with rfl | hq
        · rw [h0]; exact heP _ hw0_1
        · exact hdone q hq
      · refine ⟨P, by simp only [List.map_cons, List.sum_cons]; omega, heP, hKP, fun q hq => ?_⟩
        rw [List.mem_cons] at hq
        rcases hq with rfl | hq
        · rw [h1]; exact heP _ hw1_1
        · exact hdone q hq
  obtain ⟨P_A, hsA, _, hKA, hPA⟩ := hBuildA allPairs
  have hcost_all : (allPairs.map fun p => 3 * polyRepSize (M.P p.1 p.2) + 2).sum =
      3 * L + 2 * (n * n) := by
    have hflat_sum : ∀ (L₁ : List (Fin n)) (f : Fin n → List ℕ),
        (L₁.flatMap f).sum = (L₁.map fun r => (f r).sum).sum := fun L₁ f => by
      induction L₁ with
      | nil => rfl
      | cons a as ih => simp [List.flatMap_cons, List.sum_append, ih]
    have hmap : (allPairs.map fun p => 3 * polyRepSize (M.P p.1 p.2) + 2).sum =
        ∑ r : Fin n, ∑ c : Fin n, (3 * polyRepSize (M.P r c) + 2) := by
      dsimp only [allPairs]
      rw [List.map_flatMap, hflat_sum]
      simp only [List.map_map, Function.comp_def]
      rw [← Fin.sum_univ_def]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Fin.sum_univ_def]
    rw [hmap]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    rw [show L = ∑ i : Fin n, ∑ j : Fin n, polyRepSize (M.P i j) from M.pmcSize_eq_sum]
    ring
  -- Step 2: Bird's determinant synthesis.
  obtain ⟨P_det, hsDet, _, hKDet, w_det, hw_det⟩ :=
    P_A.exists_bird_det A hK₀_pos hKA (fun r c => hPA (r, c) (by simp [allPairs]))
  let c_bird : Circuit (arithSignature ℚ) m 1 := ⟨P_det.prog, fun _ => w_det⟩
  have hc_poly : c_bird.polynomial 0 = A.det := hw_det
  have hc_size : c_bird.size ≤ 2 * L ^ 2 := by
    change P_det.size ≤ 2 * L ^ 2
    have h4n4 : 4 * n ^ 4 ≤ L ^ 2 := by
      have : 4 * n ^ 4 = (2 * (n * n)) ^ 2 := by ring
      rw [this]; exact Nat.pow_le_pow_left h2n2 2
    have hs1' : P₁.size = 2 := by dsimp only [P_init] at hs₀; omega
    have hL2 : 64 ≤ L ^ 2 := by nlinarith
    have h4L : 4 * L + 6 ≤ L ^ 2 := by nlinarith
    calc P_det.size ≤ P_A.size + 4 * n ^ 4 + 4 := hsDet
      _ ≤ (P₁.size + (3 * L + 2 * (n * n))) + 4 * n ^ 4 + 4 := by rw [← hcost_all]; omega
      _ ≤ 2 + (3 * L + L) + L ^ 2 + 4 := by omega
      _ = (4 * L + 6) + L ^ 2 := by ring
      _ ≤ L ^ 2 + L ^ 2 := Nat.add_le_add_right h4L _
      _ = 2 * L ^ 2 := by ring
  have hdeg_A : ∀ r c : Fin n, (A r c).totalDegree ≤ M.maxDegree := fun r c => by
    rcases hA r c with h | h | h
    · rw [h]; exact intReachMatrix_totalDegree_le M r c
    · rw [h]; simp
    · rw [h]; simp
  have hdeg_det : (c_bird.polynomial 0).totalDegree ≤ n * M.maxDegree := by
    rw [hc_poly]; exact det_totalDegree_le A hdeg_A
  -- Step 3: VSBR depth reduction with constant tracking.
  obtain ⟨c_vsbr, hv_poly, hv_size, hv_dep, hv_consts⟩ := vsbr_depth_reduction_with_consts c_bird
  set deg := (c_bird.polynomial 0).totalDegree
  set s := c_bird.size
  set S := (s + 1) * (2 * (max deg 1) ^ 2 + 4 * (max deg 1) + 2) + (max deg 1)
  have hL1 : 1 ≤ L := by omega
  have hdeg_L2 : max deg 1 ≤ L ^ 2 :=
    max_le (hdeg_det.trans (by rw [sq]; exact Nat.mul_le_mul hnL hdL))
      (Nat.one_le_pow 2 L hL1)
  have hL2_le_L4 : L ^ 2 ≤ L ^ 4 := Nat.pow_le_pow_right hL1 (by decide)
  have hL2_le_L6 : L ^ 2 ≤ L ^ 6 := Nat.pow_le_pow_right hL1 (by decide)
  have h2_le_L4 : 2 ≤ L ^ 4 := by
    calc 2 ≤ L := by omega
      _ = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 4 := Nat.pow_le_pow_right hL1 (by decide)
  have hS_bound : S ≤ 25 * L ^ 6 := by
    have hmd2 : (max deg 1) ^ 2 ≤ L ^ 4 := by
      have : (L ^ 2) ^ 2 = L ^ 4 := by ring
      rw [← this]; exact Nat.pow_le_pow_left hdeg_L2 2
    have hmd4 : max deg 1 ≤ L ^ 4 := hdeg_L2.trans hL2_le_L4
    have hquad : 2 * (max deg 1) ^ 2 + 4 * (max deg 1) + 2 ≤ 8 * L ^ 4 := by omega
    have hs1 : s + 1 ≤ 3 * L ^ 2 := by
      have : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L hL1
      omega
    have hmul : (s + 1) * (2 * (max deg 1) ^ 2 + 4 * (max deg 1) + 2) ≤ 24 * L ^ 6 := by
      calc (s + 1) * (2 * (max deg 1) ^ 2 + 4 * (max deg 1) + 2)
          ≤ (3 * L ^ 2) * (8 * L ^ 4) := Nat.mul_le_mul hs1 hquad
        _ = 24 * L ^ 6 := by ring
    have hmd_L6 : max deg 1 ≤ L ^ 6 := hdeg_L2.trans hL2_le_L6
    dsimp only [S]; omega
  have hS_pos : 1 ≤ S := by dsimp only [S]; have := le_max_right deg 1; omega
  -- Bound `K_bird = (2 * max n 1 * K₀) ^ max n 1 ≤ 2 ^ (3 * L ^ 2)`.
  have hK_le : (2 * max n 1 * K₀) ^ max n 1 ≤ 2 ^ (3 * L ^ 2) := by
    have hmn : max n 1 = n := max_eq_left (by omega)
    rw [hmn]
    have h2n_pow : 2 * n ≤ 2 ^ L := by
      have h1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
      have h2 : 2 * n ≤ 2 ^ (n + 1) := by
        rw [pow_succ, mul_comm 2 n]; exact Nat.mul_le_mul_right 2 (Nat.le_of_lt Nat.lt_two_pow_self)
      have h3 : n + 1 ≤ L := by
        have : 2 * n ≤ n * n := Nat.mul_le_mul_right n hn2
        omega
      exact h2.trans (Nat.pow_le_pow_right (by decide) h3)
    have hbase : 2 * n * K₀ ≤ 2 ^ (3 * L) := by
      dsimp only [K₀]
      calc 2 * n * 2 ^ (2 * L) ≤ 2 ^ L * 2 ^ (2 * L) := Nat.mul_le_mul_right _ h2n_pow
        _ = 2 ^ (3 * L) := by rw [← pow_add]; congr 1; ring
    calc (2 * n * K₀) ^ n ≤ (2 ^ (3 * L)) ^ n := Nat.pow_le_pow_left hbase n
      _ = 2 ^ (3 * L * n) := by rw [← pow_mul]
      _ ≤ 2 ^ (3 * L ^ 2) := Nat.pow_le_pow_right (by decide) (by
          rw [sq]; calc 3 * L * n = 3 * (L * n) := by ring
            _ ≤ 3 * (L * L) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left L hnL)
            _ = 3 * (L * L) := rfl)
  -- Step 4: Compile `c_vsbr` to `SignConst` using `B = 3 * L ^ 2 * S + 1`.
  let B := 3 * L ^ 2 * S + 1
  have hB1 : 1 ≤ B := Nat.le_add_left 1 _
  have hconst_B : ∀ j : Fin c_vsbr.size, ∀ q : ℚ, (c_vsbr.program.lines j).op = .const q →
      ∃ z : ℤ, q = z ∧ z.natAbs < 2 ^ B := by
    intro j q hq
    obtain ⟨z, hz, hzle⟩ := hv_consts ((2 * max n 1 * K₀) ^ max n 1) hKDet j q hq
    refine ⟨z, hz, lt_of_le_of_lt hzle ?_⟩
    have h3L2_ne : 3 * L ^ 2 ≠ 0 := by
      have : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L hL1
      omega
    have hmax_le : max 2 ((2 * max n 1 * K₀) ^ max n 1) ≤ 2 ^ (3 * L ^ 2) :=
      max_le (Nat.le_self_pow h3L2_ne 2) hK_le
    calc (max 2 ((2 * max n 1 * K₀) ^ max n 1)) ^ S
        ≤ (2 ^ (3 * L ^ 2)) ^ S := Nat.pow_le_pow_left hmax_le S
      _ = 2 ^ (3 * L ^ 2 * S) := by rw [← pow_mul]
      _ < 2 ^ B := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  obtain ⟨c_sign, hs_poly, hs_size, hs_dep⟩ := compile_ratCircuit_to_sign c_vsbr hB1 hconst_B
  have hB_le : B ≤ 76 * L ^ 8 := by
    have h1L8 : 1 ≤ L ^ 8 := Nat.one_le_pow 8 L hL1
    have h3S : 3 * L ^ 2 * S ≤ 75 * L ^ 8 := by
      calc 3 * L ^ 2 * S ≤ 3 * L ^ 2 * (25 * L ^ 6) := Nat.mul_le_mul_left _ hS_bound
        _ = 75 * L ^ 8 := by ring
    dsimp only [B]; omega
  refine ⟨c_sign, by rw [hs_poly, hv_poly, hc_poly], ?_, ?_⟩
  · -- Size bound `≤ 10 ^ 8 * L ^ 26`
    have hvsbr_sz : c_vsbr.size ≤ 250000 * L ^ 18 := by
      have hS2 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS_pos (by decide)
      have h1S3 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S hS_pos
      have hdegS : deg ≤ S ^ 3 := by
        have h1 : deg ≤ S :=
          (le_max_left deg 1).trans (Nat.le_add_left (max deg 1)
            ((s + 1) * (2 * (max deg 1) ^ 2 + 4 * (max deg 1) + 2)))
        have hS13 : S ≤ S ^ 3 := by
          calc S = S ^ 1 := (pow_one S).symm
            _ ≤ S ^ 3 := Nat.pow_le_pow_right hS_pos (by decide)
        exact h1.trans hS13
      have hS3 : S ^ 3 ≤ 15625 * L ^ 18 := by
        calc S ^ 3 ≤ (25 * L ^ 6) ^ 3 := Nat.pow_le_pow_left hS_bound 3
          _ = 15625 * L ^ 18 := by ring
      have h16 : c_vsbr.size ≤ 16 * S ^ 3 := by omega
      omega
    have hclogB_le : Nat.clog 2 B ≤ B := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
    have hL26 : L ^ 8 ≤ L ^ 26 := Nat.pow_le_pow_right hL1 (by decide)
    have h1L26 : 1 ≤ L ^ 26 := Nat.one_le_pow 26 L hL1
    have hprod : 4 * B * c_vsbr.size ≤ 76000000 * L ^ 26 := by
      calc 4 * B * c_vsbr.size
          ≤ 4 * (76 * L ^ 8) * (250000 * L ^ 18) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 hB_le) hvsbr_sz
        _ = 76000000 * L ^ 26 := by ring
    change c_sign.size ≤ 10 ^ 8 * L ^ 26
    omega
  · -- Depth bound `≤ 50 * (Nat.clog 2 L + 1) * (Nat.clog 2 (n * M.maxDegree + 2) + 1)`
    have hmaxS_L8 : max S 1 ≤ L ^ 8 := by
      have h25 : 25 ≤ L ^ 2 := by
        calc 25 ≤ 8 ^ 2 := by decide
          _ ≤ L ^ 2 := Nat.pow_le_pow_left hL8 2
      have hS8 : S ≤ L ^ 8 := by
        calc S ≤ 25 * L ^ 6 := hS_bound
          _ ≤ L ^ 2 * L ^ 6 := Nat.mul_le_mul_right (L ^ 6) h25
          _ = L ^ 8 := by ring
      exact max_le hS8 (Nat.one_le_pow 8 L hL1)
    have hclogS : Nat.clog 2 (max S 1) ≤ 8 * Nat.clog 2 L := by
      have hpow : L ^ 8 ≤ 2 ^ (8 * Nat.clog 2 L) := by
        rw [Nat.pow_mul']; exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) L) 8
      exact Nat.clog_le_of_le_pow (hmaxS_L8.trans hpow)
    have hB_L11 : B ≤ L ^ 11 := by
      have h76 : 76 ≤ L ^ 3 := (by decide : 76 ≤ 8 ^ 3).trans (Nat.pow_le_pow_left hL8 3)
      calc B ≤ 76 * L ^ 8 := hB_le
        _ ≤ L ^ 3 * L ^ 8 := Nat.mul_le_mul_right (L ^ 8) h76
        _ = L ^ 11 := by ring
    have hclogB : Nat.clog 2 B ≤ 11 * Nat.clog 2 L :=
      Nat.clog_le_of_le_pow <| hB_L11.trans <| by
        rw [Nat.pow_mul']; exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) L) 11
    have hR : Nat.clog 2 (max deg 1) ≤ Nat.clog 2 (n * M.maxDegree + 2) :=
      Nat.clog_mono_right 2 (max_le (by omega) (by omega))
    have hD1 : Nat.clog 2 (max (deg + 1) 1) ≤ Nat.clog 2 (n * M.maxDegree + 2) :=
      Nat.clog_mono_right 2 (max_le (by omega) (by omega))
    set C_L := Nat.clog 2 L; set C_nd := Nat.clog 2 (n * M.maxDegree + 2)
    have hvsbr_d : c_vsbr.depth ≤ (C_nd + 1) * (16 * C_L + 8) + C_nd + 1 := by
      have hmul := Nat.mul_le_mul (Nat.add_le_add_right hR 1)
        (by omega : 2 * (Nat.clog 2 (max S 1) + 4) ≤ 16 * C_L + 8)
      omega
    have hCL : 22 * C_L ≤ 22 * (C_L + 1) * (C_nd + 1) := by
      calc 22 * C_L ≤ 22 * (C_L + 1) * 1 := by omega
        _ ≤ 22 * (C_L + 1) * (C_nd + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos _)
    have hmain : (C_nd + 1) * (16 * C_L + 8) + (C_nd + 1) + 3 ≤ 28 * (C_L + 1) * (C_nd + 1) := by
      calc (C_nd + 1) * (16 * C_L + 8) + (C_nd + 1) + 3
          ≤ (C_nd + 1) * (16 * C_L + 8) + (C_nd + 1) + 3 * (C_nd + 1) := by omega
        _ = (16 * C_L + 12) * (C_nd + 1) := by ring
        _ ≤ (28 * (C_L + 1)) * (C_nd + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = 28 * (C_L + 1) * (C_nd + 1) := by ring
    have hsum50 : 22 * (C_L + 1) * (C_nd + 1) + 28 * (C_L + 1) * (C_nd + 1) =
        50 * (C_L + 1) * (C_nd + 1) := by ring
    change c_sign.depth ≤ 50 * (C_L + 1) * (C_nd + 1); omega

end Papers.arxiv_2504_17020
