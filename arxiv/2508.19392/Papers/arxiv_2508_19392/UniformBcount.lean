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

public import Papers.arxiv_2508_19392.UniformCircuits
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Popcount `bcount` in `LinearFTC0`

Constructs a depth-5, linear-size `DLOGTIME`-uniform threshold circuit family computing the binary
popcount function `bcount` (`bcount_mem_LinearFTC0`) using padded majority gates.
-/

public section

namespace Papers.arxiv_2508_19392

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing Turing.MultiTapeTM

/-! ### Part 7: Binary Popcount `bcount ∈ LinearFTC0` via Padded Majority Gates -/

private lemma weight_padded_majority_iff {n k : ℕ} (hk : k ≤ n + 1) (x : BitString n) :
    majority (2 * n + 2)
      (fun a : Fin (2 * n + 2) =>
        if ha : a.val < n then x ⟨a.val, ha⟩
        else decide (a.val < 2 * n + 1 - k)) =
      decide (k ≤ BitString.weight x) := by
  rw [majority, threshold_apply]
  have hwt : BitString.weight (fun a : Fin (2 * n + 2) =>
      if ha : a.val < n then x ⟨a.val, ha⟩
      else decide (a.val < 2 * n + 1 - k)) =
      BitString.weight x + (n + 1 - k) := by
    unfold BitString.weight
    rw [Finset.card_filter, Finset.card_filter]
    have h1 : (∑ a : Fin (2 * n + 2),
        if (if ha : a.val < n then x ⟨a.val, ha⟩ else decide (a.val < 2 * n + 1 - k)) = true
        then 1 else 0) =
        ∑ a ∈ range (2 * n + 2),
          if ha : a < n then (if x ⟨a, ha⟩ = true then 1 else 0)
          else (if a < 2 * n + 1 - k then 1 else 0) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a.val < n
      · simp [ha]
      · simp [ha]
    rw [h1, show 2 * n + 2 = n + (n + 2) by omega, Finset.sum_range_add]
    congr 1
    · rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun a _ => by rw [dite_eq_left a.isLt]
    · have h2 : (∑ j ∈ range (n + 2),
          if ha : n + j < n then (if x ⟨n + j, ha⟩ = true then 1 else 0)
          else if n + j < 2 * n + 1 - k then 1 else 0) =
          ∑ j ∈ range (n + 2), if j < n + 1 - k then 1 else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [dite_eq_right (by omega)]
        have hiff : n + j < 2 * n + 1 - k ↔ j < n + 1 - k := by omega
        by_cases hj : j < n + 1 - k
        · rw [ite_eq_left (hiff.mpr hj), ite_eq_left hj]
        · rw [ite_eq_right (fun h => hj (hiff.mp h)), ite_eq_right hj]
      rw [h2, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have hfilt : (range (n + 2)).filter (fun j => j < n + 1 - k) = range (n + 1 - k) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt, Finset.card_range]
  rw [hwt]
  have hiff : (2 * n + 2 + 1) / 2 ≤ BitString.weight x + (n + 1 - k) ↔ k ≤ BitString.weight x := by
    omega
  by_cases h : k ≤ BitString.weight x
  · rw [decide_eq_true (hiff.mpr h), decide_eq_true h]
  · rw [decide_eq_false (fun h' => h (hiff.mp h')), decide_eq_false h]

private lemma bcount_eq_weight_encodeTupleBits {n x : ℕ} (hx : ell x ≤ n) :
    bcount x = BitString.weight (encodeTupleBits n ![x]) := by
  rw [bcount_eq_sum]
  unfold BitString.weight
  rw [Finset.card_filter]
  have hsum : (∑ i : Fin (1 * n), if encodeTupleBits n ![x] i = true then 1 else 0) =
      ∑ j ∈ range n, bitFun x j := by
    have h1 : (∑ i : Fin (1 * n), if encodeTupleBits n ![x] i = true then 1 else 0) =
        ∑ j : Fin n, if encodeTupleBits n ![x] ⟨0 * n + j.val, by
          have := j.isLt; omega⟩ = true then 1 else 0 := by
      refine Finset.sum_bij (fun i _ => ⟨i.val, by have := i.isLt; omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h
        exact Fin.ext (Fin.mk.inj h)
      · intro j _; exact ⟨⟨j.val, by have := j.isLt; omega⟩, Finset.mem_univ _, by ext; rfl⟩
      · intro i _; simp
    rw [h1, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hbit := encodeTupleBits_mul_add ![x] (0 : Fin 1) j
    simp only [Fin.val_zero] at hbit
    rw [hbit]
    simp only [Matrix.cons_val_zero, bitFun_eq_testBit]
    rcases Bool.eq_false_or_eq_true (x.testBit j.val) with hb | hb <;> simp [hb]
  rw [hsum]
  exact Finset.sum_subset (Finset.range_mono hx) fun j _ hj =>
    bitFun_eq_zero_of_ell_le (by simp only [Finset.mem_range] at hj; omega)

/-- `bcount` (binary popcount) belongs to `LinearFTC0` (depth `5`, linear size `O(n)`). -/
theorem bcount_mem_LinearFTC0 :
    (fun v : Fin 1 → ℕ => bcount (v 0)) ∈ LinearFTC0 1 := by
  let S : ℕ → ℕ := fun n => 2 + 4 * (n + 1) + (ell n + 1)
  let outLen : ℕ → ℕ := fun n => ell n + 1
  let f : ∀ n (g : Fin (S n)), Line Unbounded.extSignature (1 * n) g.val := fun n g =>
    if hg0 : g.val = 0 then ⟨.ac (.or 0), Fin.elim0⟩
    else if hg1 : g.val = 1 then ⟨.ac (.and 0), Fin.elim0⟩
    else if hgBlk : g.val < 2 + 4 * (n + 1) then
      let k := (g.val - 2) / 4
      let r := (g.val - 2) % 4
      if hr0 : r = 0 then
        ⟨.gate (2 * n + 2), fun a =>
          if ha : a.val < n then .input ⟨a.val, by omega⟩
          else if a.val < 2 * n + 1 - k then .gate ⟨1, by omega⟩
          else .gate ⟨0, by omega⟩⟩
      else if hr1 : r = 1 then
        ⟨.gate (2 * n + 2), fun a =>
          if ha : a.val < n then .input ⟨a.val, by omega⟩
          else if a.val < 2 * n - k then .gate ⟨1, by omega⟩
          else .gate ⟨0, by omega⟩⟩
      else if hr2 : r = 2 then
        ⟨.ac .not, fun _ => .gate ⟨g.val - 1, by omega⟩⟩
      else
        ⟨.ac (.and 2), fun a =>
          if a.val = 0 then .gate ⟨g.val - 3, by omega⟩
          else .gate ⟨g.val - 1, by omega⟩⟩
    else
      let j := g.val - (2 + 4 * (n + 1))
      ⟨.ac (.or (n + 1)), fun k =>
        if k.val.testBit j then
          .gate ⟨2 + 4 * k.val + 3, by have hk : k.val < n + 1 := k.isLt; omega⟩
        else .gate ⟨0, by omega⟩⟩
  let outs : ∀ n, Fin (outLen n) → Wire (1 * n) (S n) := fun n j =>
    .gate ⟨2 + 4 * (n + 1) + j.val, by dsimp [S, outLen] at j ⊢; have := j.isLt; omega⟩
  let C : ∀ n, Circuit Unbounded.extSignature (1 * n) (outLen n) :=
    fun n => ⟨mkProgram (S n) (f n), outs n⟩
  have hEllLe : ∀ n, ell n ≤ n := fun n => ell_le_iff.mpr Nat.lt_two_pow_self
  have hPow4 : ∀ n, 16 + 32 * n ≤ (n + 2) ^ 4 := fun n => by
    have : (n + 2) ^ 4 = n ^ 4 + 8 * n ^ 3 + 24 * n ^ 2 + 32 * n + 16 := by ring
    omega
  have hSizeBound : ∀ n, 1 * n + S n + 3 ≤ (n + 2) ^ 4 := fun n => by
    have h1 := hEllLe n
    have h4 := hPow4 n
    dsimp only [S]
    omega
  -- Witness `LinearCircWitness`.
  have hDepth : ∀ n, (C n).depth ≤ 5 := fun n => by
    let d : Fin (S n) → ℕ := fun g =>
      if g.val < 2 then 1
      else if g.val < 2 + 4 * (n + 1) then
        if (g.val - 2) % 4 < 2 then 2
        else if (g.val - 2) % 4 = 2 then 3
        else 4
      else 5
    have hdep : ∀ g : Fin (S n), (mkProgram (S n) (f n)).depths g ≤ d g := by
      refine depths_mkProgram_le (S n) (f n) d fun g => ?_
      refine ⟨by dsimp only [d]; split_ifs <;> omega, ?_⟩
      have hLineDep : ∀ {l₁ l₂ : Line Unbounded.extSignature (1 * n) g.val}, l₁ = l₂ →
          (∀ a, Wire.elim (fun _ => 0)
            (fun j => d ⟨j.val, lt_trans j.isLt g.isLt⟩) (l₂.wires a) < d g) →
          (∀ a, Wire.elim (fun _ => 0)
            (fun j => d ⟨j.val, lt_trans j.isLt g.isLt⟩) (l₁.wires a) < d g) := fun h => h ▸ id
      by_cases hg0 : g.val = 0
      · have hL : f n g = ⟨.ac (.or 0), Fin.elim0⟩ := by dsimp only [f]; rw [dite_eq_left hg0]
        exact hLineDep hL fun a => Fin.elim0 a
      · by_cases hg1 : g.val = 1
        · have hL : f n g = ⟨.ac (.and 0), Fin.elim0⟩ := by
            dsimp only [f]; rw [dite_eq_right hg0, dite_eq_left hg1]
          exact hLineDep hL fun a => Fin.elim0 a
        · by_cases hgBlk : g.val < 2 + 4 * (n + 1)
          · by_cases hr0 : (g.val - 2) % 4 = 0
            · have hL : f n g = ⟨.gate (2 * n + 2), fun a =>
                  if ha : a.val < n then .input ⟨a.val, by omega⟩
                  else if a.val < 2 * n + 1 - (g.val - 2) / 4 then .gate ⟨1, by omega⟩
                  else .gate ⟨0, by omega⟩⟩ := by
                dsimp only [f]
                rw [dite_eq_right hg0, dite_eq_right hg1, dite_eq_left hgBlk, dite_eq_left hr0]
              refine hLineDep hL fun a => ?_
              dsimp only
              have hgd : d g = 2 := by dsimp only [d]; split_ifs <;> omega
              rw [hgd]
              by_cases ha : a.val < n
              · simp only [ha, ↓reduceDIte, Wire.elim_input]; omega
              · rw [dite_eq_right ha]
                by_cases h1 : a.val < 2 * n + 1 - (g.val - 2) / 4
                · rw [ite_eq_left h1, Wire.elim_gate]; dsimp only [d]; split_ifs <;> omega
                · rw [ite_eq_right h1, Wire.elim_gate]; dsimp only [d]; split_ifs <;> omega
            · by_cases hr1 : (g.val - 2) % 4 = 1
              · have hL : f n g = ⟨.gate (2 * n + 2), fun a =>
                    if ha : a.val < n then .input ⟨a.val, by omega⟩
                    else if a.val < 2 * n - (g.val - 2) / 4 then .gate ⟨1, by omega⟩
                    else .gate ⟨0, by omega⟩⟩ := by
                  dsimp only [f]
                  rw [dite_eq_right hg0, dite_eq_right hg1, dite_eq_left hgBlk, dite_eq_right hr0,
                    dite_eq_left hr1]
                refine hLineDep hL fun a => ?_
                dsimp only
                have hgd : d g = 2 := by dsimp only [d]; split_ifs <;> omega
                rw [hgd]
                by_cases ha : a.val < n
                · simp only [ha, ↓reduceDIte, Wire.elim_input]; omega
                · rw [dite_eq_right ha]
                  by_cases h1 : a.val < 2 * n - (g.val - 2) / 4
                  · rw [ite_eq_left h1, Wire.elim_gate]; dsimp only [d]; split_ifs <;> omega
                  · rw [ite_eq_right h1, Wire.elim_gate]; dsimp only [d]; split_ifs <;> omega
              · by_cases hr2 : (g.val - 2) % 4 = 2
                · have hL : f n g = ⟨.ac .not, fun _ => .gate ⟨g.val - 1, by omega⟩⟩ := by
                    dsimp only [f]
                    rw [dite_eq_right hg0, dite_eq_right hg1, dite_eq_left hgBlk, dite_eq_right hr0,
                      dite_eq_right hr1, dite_eq_left hr2]
                  refine hLineDep hL fun a => ?_
                  dsimp only
                  have hgd : d g = 3 := by dsimp only [d]; split_ifs <;> omega
                  have hgd1 : d ⟨g.val - 1, by omega⟩ = 2 := by dsimp only [d]; split_ifs <;> omega
                  rw [hgd, Wire.elim_gate, hgd1]; omega
                · have hL : f n g = ⟨.ac (.and 2), fun a =>
                      if a.val = 0 then .gate ⟨g.val - 3, by omega⟩
                      else .gate ⟨g.val - 1, by omega⟩⟩ := by
                    dsimp only [f]
                    rw [dite_eq_right hg0, dite_eq_right hg1, dite_eq_left hgBlk, dite_eq_right hr0,
                      dite_eq_right hr1, dite_eq_right hr2]
                  refine hLineDep hL fun a => ?_
                  dsimp only
                  have hgd : d g = 4 := by dsimp only [d]; split_ifs <;> omega
                  rw [hgd]
                  by_cases ha0 : a.val = 0
                  · rw [ite_eq_left ha0, Wire.elim_gate]
                    have hgd3 : d ⟨g.val - 3, by omega⟩ = 2 := by
                      dsimp only [d]; split_ifs <;> omega
                    rw [hgd3]; omega
                  · rw [ite_eq_right ha0, Wire.elim_gate]
                    have hgd1 : d ⟨g.val - 1, by omega⟩ = 3 := by
                      dsimp only [d]; split_ifs <;> omega
                    rw [hgd1]; omega
          · have hL : f n g = ⟨.ac (.or (n + 1)), fun k =>
                if k.val.testBit (g.val - (2 + 4 * (n + 1))) then
                  .gate ⟨2 + 4 * k.val + 3, by have hk : k.val < n + 1 := k.isLt; omega⟩
                else .gate ⟨0, by omega⟩⟩ := by
              dsimp only [f]
              rw [dite_eq_right hg0, dite_eq_right hg1, dite_eq_right hgBlk]
            refine hLineDep hL fun a => ?_
            dsimp only
            have hgd : d g = 5 := by dsimp only [d]; split_ifs <;> omega
            rw [hgd]
            by_cases htb : a.val.testBit (g.val - (2 + 4 * (n + 1))) = true
            · rw [ite_eq_left htb, Wire.elim_gate]
              have ha : a.val < n + 1 := a.isLt
              have hda : d ⟨2 + 4 * a.val + 3, by dsimp only [S]; omega⟩ ≤ 4 := by
                dsimp only [d]; split_ifs <;> omega
              exact lt_of_le_of_lt hda (by decide)
            · rw [ite_eq_right htb, Wire.elim_gate]
              have hd0 : d ⟨0, by dsimp only [S]; omega⟩ = 1 := by
                dsimp only [d]; split_ifs <;> omega
              rw [hd0]; omega
    refine circuit_depth_le_of_forall (C n) 5 fun j => ?_
    change (mkProgram (S n) (f n)).depths ⟨2 + 4 * (n + 1) + j.val, _⟩ ≤ 5
    exact (hdep _).trans (by dsimp only [d]; split_ifs <;> omega)
  have hArity : ∀ n (g : Fin (C n).size),
      Unbounded.extSignature.Arity ((C n).program.lines g).op ≤ (n + 2) ^ 4 := fun n g => by
    change ((mkProgram (S n) (f n)).lines g).op.arity ≤ (n + 2) ^ 4
    rw [lines_mkProgram, Line.mapWires_op]
    have h4 := hPow4 n
    dsimp only [f]
    split_ifs <;> simp only [Unbounded.ExtOp.arity, Unbounded.Op.arity] <;> omega
  -- Linear-time DCL combinators for `bcount`.
  have cid_S : ComputableInDegree S encNat encNat 1 1 := by
    have h1 : ComputableInDegree (fun n => 2 + 4 * (n + 1)) encNat encNat 1 1 :=
      (ComputableInDegree.natAdd.comp ((ComputableInDegree.const 2).prod
        ((cid_constMul 4).comp (ComputableInDegree.natAdd.comp
          (ComputableInDegree.id'.prod (ComputableInDegree.const 1)))))).mono
    have h2 : ComputableInDegree outLen encNat encNat 1 1 :=
      (ComputableInDegree.natAdd.comp (cid_natBitLen.prod (ComputableInDegree.const 1))).mono
    exact (ComputableInDegree.natAdd.comp (h1.prod h2)).mono
  have cid_outLen : ComputableInDegree outLen encNat encNat 1 1 :=
    (ComputableInDegree.natAdd.comp (cid_natBitLen.prod (ComputableInDegree.const 1))).mono
  have cid_blkEnd : ComputableInDegree (fun q : ℕ × ℕ => 2 + 4 * (q.2 + 1))
      (encPair encNat encNat) encNat 1 1 :=
    (ComputableInDegree.natAdd.comp ((ComputableInDegree.const 2).prod
      ((cid_constMul 4).comp (ComputableInDegree.natAdd.comp
        ((ComputableInDegree.snd encNat encNat).prod (ComputableInDegree.const 1)))))).mono
  have cid_S2 : ComputableInDegree (fun q : ℕ × ℕ => S q.2) (encPair encNat encNat) encNat 1 1 :=
    (cid_S.comp (ComputableInDegree.snd encNat encNat)).mono
  have cid_r : ComputableInDegree (fun q : ℕ × ℕ => (q.1 - 2) % 4)
      (encPair encNat encNat) encNat 1 1 :=
    ((cid_modConstPow 2).comp (cid_natSub.comp
      ((ComputableInDegree.fst encNat encNat).prod (ComputableInDegree.const 2)))).mono
  have cid_ltS : ComputableInDegree (fun q : ℕ × ℕ => decide (q.1 < S q.2))
      (encPair encNat encNat) encBool 1 0 :=
    (cid_natLt.comp ((ComputableInDegree.fst encNat encNat).prod cid_S2)).mono
  have cid_eq0 : ComputableInDegree (fun q : ℕ × ℕ => decide (q.1 = 0))
      (encPair encNat encNat) encBool 1 0 :=
    (cid_natEq.comp ((ComputableInDegree.fst encNat encNat).prod (ComputableInDegree.const 0))).mono
  have cid_eq1 : ComputableInDegree (fun q : ℕ × ℕ => decide (q.1 = 1))
      (encPair encNat encNat) encBool 1 0 :=
    (cid_natEq.comp ((ComputableInDegree.fst encNat encNat).prod (ComputableInDegree.const 1))).mono
  have cid_ltBlk : ComputableInDegree (fun q : ℕ × ℕ => decide (q.1 < 2 + 4 * (q.2 + 1)))
      (encPair encNat encNat) encBool 1 0 :=
    (cid_natLt.comp ((ComputableInDegree.fst encNat encNat).prod cid_blkEnd)).mono
  have cid_r0 : ComputableInDegree (fun q : ℕ × ℕ => decide ((q.1 - 2) % 4 = 0))
      (encPair encNat encNat) encBool 1 0 :=
    (cid_natEq.comp (cid_r.prod (ComputableInDegree.const 0))).mono
  have cid_r1 : ComputableInDegree (fun q : ℕ × ℕ => decide ((q.1 - 2) % 4 = 1))
      (encPair encNat encNat) encBool 1 0 :=
    (cid_natEq.comp (cid_r.prod (ComputableInDegree.const 1))).mono
  have cid_r2 : ComputableInDegree (fun q : ℕ × ℕ => decide ((q.1 - 2) % 4 = 2))
      (encPair encNat encNat) encBool 1 0 :=
    (cid_natEq.comp (cid_r.prod (ComputableInDegree.const 2))).mono
  have cid_kind : ComputableInDegree (fun q : ℕ × ℕ => circGateKind extOpKind C q.2 q.1)
      (encPair encNat encNat) encNat 1 1 := by
    have hfn : ComputableInDegree _ (encPair encNat encNat) encNat 1 1 :=
      (cid_ite cid_ltS
        (cid_ite cid_eq0 (ComputableInDegree.const 2)
          (cid_ite cid_eq1 (ComputableInDegree.const 1)
            (cid_ite cid_ltBlk
              (cid_ite cid_r0 (ComputableInDegree.const 3)
                (cid_ite cid_r1 (ComputableInDegree.const 3)
                  (cid_ite cid_r2 (ComputableInDegree.const 0) (ComputableInDegree.const 1))))
              (ComputableInDegree.const 2))))
        (ComputableInDegree.const 0)).mono
    refine hfn.of_enc_eq fun ⟨g, n⟩ => ?_
    congr 1
    rw [circGateKind_mkProgram]
    by_cases hgS : g < S n
    · rw [dite_eq_left hgS, ite_eq_left (decide_eq_true hgS)]
      dsimp only [f]
      by_cases hg0 : g = 0
      · simp [hg0]
      · rw [dite_eq_right hg0, ite_eq_right (by simp [hg0])]
        by_cases hg1 : g = 1
        · simp [hg1]
        · rw [dite_eq_right hg1, ite_eq_right (by simp [hg1])]
          by_cases hgBlk : g < 2 + 4 * (n + 1)
          · rw [dite_eq_left hgBlk, ite_eq_left (decide_eq_true hgBlk)]
            by_cases hr0 : (g - 2) % 4 = 0
            · simp [hr0]
            · rw [dite_eq_right hr0, ite_eq_right (by simp [hr0])]
              by_cases hr1 : (g - 2) % 4 = 1
              · simp [hr1]
              · rw [dite_eq_right hr1, ite_eq_right (by simp [hr1])]
                by_cases hr2 : (g - 2) % 4 = 2 <;> simp [hr2]
          · simp [hgBlk]
    · rw [dite_eq_right hgS, ite_eq_right (by simp [hgS])]
  have cid_arity : ComputableInDegree (fun q : ℕ × ℕ => circGateArity C q.2 q.1)
      (encPair encNat encNat) encNat 1 1 := by
    have h2n2 : ComputableInDegree (fun q : ℕ × ℕ => 2 * q.2 + 2)
        (encPair encNat encNat) encNat 1 1 :=
      (ComputableInDegree.natAdd.comp
        (((cid_constMul 2).comp (ComputableInDegree.snd encNat encNat)).prod
          (ComputableInDegree.const 2))).mono
    have hn1 : ComputableInDegree (fun q : ℕ × ℕ => q.2 + 1)
        (encPair encNat encNat) encNat 1 1 :=
      (ComputableInDegree.natAdd.comp
        ((ComputableInDegree.snd encNat encNat).prod (ComputableInDegree.const 1))).mono
    have hfn := cid_ite cid_ltS
      (cid_ite cid_eq0 (ComputableInDegree.const 0)
        (cid_ite cid_eq1 (ComputableInDegree.const 0)
          (cid_ite cid_ltBlk
            (cid_ite cid_r0 h2n2
              (cid_ite cid_r1 h2n2
                (cid_ite cid_r2 (ComputableInDegree.const 1) (ComputableInDegree.const 2))))
            hn1)))
      (ComputableInDegree.const 0)
    refine hfn.mono.of_enc_eq fun ⟨g, n⟩ => ?_
    congr 1
    rw [circGateArity_mkProgram]
    by_cases hgS : g < S n
    · rw [dite_eq_left hgS, ite_eq_left (decide_eq_true hgS)]
      dsimp only [f]
      by_cases hg0 : g = 0
      · simp [hg0]
      · rw [dite_eq_right hg0, ite_eq_right (by simp [hg0])]
        by_cases hg1 : g = 1
        · simp [hg1]
        · rw [dite_eq_right hg1, ite_eq_right (by simp [hg1])]
          by_cases hgBlk : g < 2 + 4 * (n + 1)
          · rw [dite_eq_left hgBlk, ite_eq_left (decide_eq_true hgBlk)]
            by_cases hr0 : (g - 2) % 4 = 0
            · simp [hr0]
            · rw [dite_eq_right hr0, ite_eq_right (by simp [hr0])]
              by_cases hr1 : (g - 2) % 4 = 1
              · simp [hr1]
              · rw [dite_eq_right hr1, ite_eq_right (by simp [hr1])]
                by_cases hr2 : (g - 2) % 4 = 2 <;> simp [hr2]
          · simp [hgBlk]
    · rw [dite_eq_right hgS, ite_eq_right (by simp [hgS])]
  have cid_wire : ComputableInDegree (fun q : (ℕ × ℕ) × ℕ => circGateWire C q.2 q.1.1 q.1.2)
      (encPair (encPair encNat encNat) encNat) encNat 1 1 := by
    let enc2 := encPair encNat encNat
    let enc3 := encPair enc2 encNat
    have hg : ComputableInDegree (fun q : (ℕ × ℕ) × ℕ => q.1.1) enc3 encNat 1 1 :=
      ((ComputableInDegree.fst encNat encNat).comp (ComputableInDegree.fst enc2 encNat)).mono
    have ha : ComputableInDegree (fun q : (ℕ × ℕ) × ℕ => q.1.2) enc3 encNat 1 1 :=
      ((ComputableInDegree.snd encNat encNat).comp (ComputableInDegree.fst enc2 encNat)).mono
    have hn : ComputableInDegree (fun q : (ℕ × ℕ) × ℕ => q.2) enc3 encNat 1 1 :=
      ComputableInDegree.snd enc2 encNat
    have hgn : ComputableInDegree (fun q : (ℕ × ℕ) × ℕ => (q.1.1, q.2)) enc3 enc2 1 1 :=
      (hg.prod hn).mono
    have hltS : ComputableInDegree (fun q : (ℕ × ℕ) × ℕ => decide (q.1.1 < S q.2))
        enc3 encBool 1 0 := (cid_ltS.comp hgn).mono
    have heq0 : ComputableInDegree (fun q : (ℕ × ℕ) × ℕ => decide (q.1.1 = 0))
        enc3 encBool 1 0 := (cid_eq0.comp hgn).mono
    have heq1 : ComputableInDegree (fun q : (ℕ × ℕ) × ℕ => decide (q.1.1 = 1))
        enc3 encBool 1 0 := (cid_eq1.comp hgn).mono
    have hltBlk : ComputableInDegree (fun q : (ℕ × ℕ) × ℕ => decide (q.1.1 < 2 + 4 * (q.2 + 1)))
        enc3 encBool 1 0 := (cid_ltBlk.comp hgn).mono
    have hr0 : ComputableInDegree (fun q : (ℕ × ℕ) × ℕ => decide ((q.1.1 - 2) % 4 = 0))
        enc3 encBool 1 0 := (cid_r0.comp hgn).mono
    have hr1 : ComputableInDegree (fun q : (ℕ × ℕ) × ℕ => decide ((q.1.1 - 2) % 4 = 1))
        enc3 encBool 1 0 := (cid_r1.comp hgn).mono
    have hr2 : ComputableInDegree (fun q : (ℕ × ℕ) × ℕ => decide ((q.1.1 - 2) % 4 = 2))
        enc3 encBool 1 0 := (cid_r2.comp hgn).mono
    have hk : ComputableInDegree (fun q : (ℕ × ℕ) × ℕ => (q.1.1 - 2) / 4) enc3 encNat 1 1 :=
      ((cid_divConstPow 2).comp (cid_natSub.comp (hg.prod (ComputableInDegree.const 2)))).mono
    have h2n2 : ComputableInDegree (fun q : (ℕ × ℕ) × ℕ => 2 * q.2 + 2) enc3 encNat 1 1 :=
      (ComputableInDegree.natAdd.comp
        (((cid_constMul 2).comp hn).prod (ComputableInDegree.const 2))).mono
    have h2n1k : ComputableInDegree (fun q : (ℕ × ℕ) × ℕ => 2 * q.2 + 1 - (q.1.1 - 2) / 4)
        enc3 encNat 1 1 :=
      (cid_natSub.comp ((ComputableInDegree.natAdd.comp
        (((cid_constMul 2).comp hn).prod (ComputableInDegree.const 1))).prod hk)).mono
    have h2nk : ComputableInDegree (fun q : (ℕ × ℕ) × ℕ => 2 * q.2 - (q.1.1 - 2) / 4)
        enc3 encNat 1 1 :=
      (cid_natSub.comp (((cid_constMul 2).comp hn).prod hk)).mono
    have h0w : ComputableInDegree (fun q : (ℕ × ℕ) × ℕ => q.2 + 0) enc3 encNat 1 1 :=
      (ComputableInDegree.natAdd.comp (hn.prod (ComputableInDegree.const 0))).mono
    have h1w : ComputableInDegree (fun q : (ℕ × ℕ) × ℕ => q.2 + 1) enc3 encNat 1 1 :=
      (ComputableInDegree.natAdd.comp (hn.prod (ComputableInDegree.const 1))).mono
    have hbr0 : ComputableInDegree (fun q : (ℕ × ℕ) × ℕ =>
        if decide (q.1.2 < 2 * q.2 + 2) then
          if decide (q.1.2 < q.2) then q.1.2
          else if decide (q.1.2 < 2 * q.2 + 1 - (q.1.1 - 2) / 4) then q.2 + 1 else q.2 + 0
        else 0) enc3 encNat 1 1 :=
      (cid_ite (cid_natLt.comp (ha.prod h2n2))
        (cid_ite (cid_natLt.comp (ha.prod hn)) ha
          (cid_ite (cid_natLt.comp (ha.prod h2n1k)) h1w h0w))
        (ComputableInDegree.const 0)).mono
    have hbr1 : ComputableInDegree (fun q : (ℕ × ℕ) × ℕ =>
        if decide (q.1.2 < 2 * q.2 + 2) then
          if decide (q.1.2 < q.2) then q.1.2
          else if decide (q.1.2 < 2 * q.2 - (q.1.1 - 2) / 4) then q.2 + 1 else q.2 + 0
        else 0) enc3 encNat 1 1 :=
      (cid_ite (cid_natLt.comp (ha.prod h2n2))
        (cid_ite (cid_natLt.comp (ha.prod hn)) ha
          (cid_ite (cid_natLt.comp (ha.prod h2nk)) h1w h0w))
        (ComputableInDegree.const 0)).mono
    have hbr2 : ComputableInDegree (fun q : (ℕ × ℕ) × ℕ =>
        if decide (q.1.2 < 1) then q.2 + (q.1.1 - 1) else 0) enc3 encNat 1 1 :=
      (cid_ite (cid_natLt.comp (ha.prod (ComputableInDegree.const 1)))
        (ComputableInDegree.natAdd.comp
          (hn.prod (cid_natSub.comp (hg.prod (ComputableInDegree.const 1)))))
        (ComputableInDegree.const 0)).mono
    have hbr3 : ComputableInDegree (fun q : (ℕ × ℕ) × ℕ =>
        if decide (q.1.2 < 2) then
          if decide (q.1.2 = 0) then q.2 + (q.1.1 - 3) else q.2 + (q.1.1 - 1)
        else 0) enc3 encNat 1 1 :=
      (cid_ite (cid_natLt.comp (ha.prod (ComputableInDegree.const 2)))
        (cid_ite (cid_natEq.comp (ha.prod (ComputableInDegree.const 0)))
          (ComputableInDegree.natAdd.comp
            (hn.prod (cid_natSub.comp (hg.prod (ComputableInDegree.const 3)))))
          (ComputableInDegree.natAdd.comp
            (hn.prod (cid_natSub.comp (hg.prod (ComputableInDegree.const 1))))))
        (ComputableInDegree.const 0)).mono
    have hj : ComputableInDegree (fun q : (ℕ × ℕ) × ℕ => q.1.1 - (2 + 4 * (q.2 + 1)))
        enc3 encNat 1 1 :=
      (cid_natSub.comp (hg.prod (cid_blkEnd.comp hgn))).mono
    have htb : ComputableInDegree (fun q : (ℕ × ℕ) × ℕ =>
        q.1.2.testBit (q.1.1 - (2 + 4 * (q.2 + 1)))) enc3 encBool 1 0 :=
      (cid_natTestBit.comp (ha.prod hj)).mono
    have h24a3 : ComputableInDegree (fun q : (ℕ × ℕ) × ℕ => q.2 + (2 + 4 * q.1.2 + 3))
        enc3 encNat 1 1 :=
      (ComputableInDegree.natAdd.comp (hn.prod
        (ComputableInDegree.natAdd.comp ((ComputableInDegree.natAdd.comp
          ((ComputableInDegree.const 2).prod ((cid_constMul 4).comp ha))).prod
          (ComputableInDegree.const 3))))).mono
    have hbrOr : ComputableInDegree (fun q : (ℕ × ℕ) × ℕ =>
        if decide (q.1.2 < q.2 + 1) then
          if q.1.2.testBit (q.1.1 - (2 + 4 * (q.2 + 1))) then q.2 + (2 + 4 * q.1.2 + 3)
          else q.2 + 0
        else 0) enc3 encNat 1 1 :=
      (cid_ite (cid_natLt.comp (ha.prod h1w)) (cid_ite htb h24a3 h0w)
        (ComputableInDegree.const 0)).mono
    have hfn := cid_ite hltS
      (cid_ite heq0 (ComputableInDegree.const 0)
        (cid_ite heq1 (ComputableInDegree.const 0)
          (cid_ite hltBlk
            (cid_ite hr0 hbr0 (cid_ite hr1 hbr1 (cid_ite hr2 hbr2 hbr3)))
            hbrOr)))
      (ComputableInDegree.const 0)
    refine hfn.mono.of_enc_eq fun q => ?_
    rcases q with ⟨⟨g, a⟩, n⟩
    congr 1
    dsimp only [Function.comp_apply]
    rw [circGateWire_mkProgram]
    have hLineWire : ∀ {l₁ l₂ : Line Unbounded.extSignature (1 * n) g}, l₁ = l₂ →
        (if ha : a < Unbounded.extSignature.Arity l₁.op then encodeWire (l₁.wires ⟨a, ha⟩)
          else 0) =
        (if ha : a < Unbounded.extSignature.Arity l₂.op then encodeWire (l₂.wires ⟨a, ha⟩)
          else 0) := by
      intro l₁ l₂ h; subst h; rfl
    by_cases hgS : g < S n
    · rw [dite_eq_left hgS, ite_eq_left (decide_eq_true hgS)]
      by_cases hg0 : g = 0
      · have hL : f n ⟨g, hgS⟩ = ⟨.ac (.or 0), Fin.elim0⟩ := by
          dsimp only [f]; rw [dite_eq_left hg0]
        rw [ite_eq_left (decide_eq_true hg0), hLineWire hL]
        simp
      · rw [ite_eq_right (by simp [hg0])]
        by_cases hg1 : g = 1
        · have hL : f n ⟨g, hgS⟩ = ⟨.ac (.and 0), Fin.elim0⟩ := by
            dsimp only [f]; rw [dite_eq_right hg0, dite_eq_left hg1]
          rw [ite_eq_left (decide_eq_true hg1), hLineWire hL]
          simp
        · rw [ite_eq_right (by simp [hg1])]
          by_cases hgBlk : g < 2 + 4 * (n + 1)
          · rw [ite_eq_left (decide_eq_true hgBlk)]
            by_cases hr0 : (g - 2) % 4 = 0
            · have hL : f n ⟨g, hgS⟩ = (⟨.gate (2 * n + 2), fun a =>
                  if ha : a.val < n then .input ⟨a.val, by omega⟩
                  else if a.val < 2 * n + 1 - (g - 2) / 4 then .gate ⟨1, by omega⟩
                  else .gate ⟨0, by omega⟩⟩ : Line Unbounded.extSignature (1 * n) g) := by
                dsimp only [f]
                rw [dite_eq_right hg0, dite_eq_right hg1, dite_eq_left hgBlk, dite_eq_left hr0]
              rw [ite_eq_left (decide_eq_true hr0), hLineWire hL]
              by_cases ha2 : a < 2 * n + 2
              · rw [dite_eq_left ha2, ite_eq_left (decide_eq_true ha2)]
                dsimp only
                by_cases han : a < n
                · simp [han]
                · rw [dite_eq_right han, decide_eq_false han, ite_eq_right Bool.false_ne_true]
                  by_cases hak : a < 2 * n + 1 - (g - 2) / 4
                  · rw [ite_eq_left hak, decide_eq_true hak, ite_eq_left rfl]; simp
                  · rw [ite_eq_right hak, decide_eq_false hak, ite_eq_right Bool.false_ne_true]
                    simp
              · simp [ha2]
            · rw [ite_eq_right (by simp [hr0])]
              by_cases hr1 : (g - 2) % 4 = 1
              · have hL : f n ⟨g, hgS⟩ = (⟨.gate (2 * n + 2), fun a =>
                    if ha : a.val < n then .input ⟨a.val, by omega⟩
                    else if a.val < 2 * n - (g - 2) / 4 then .gate ⟨1, by omega⟩
                    else .gate ⟨0, by omega⟩⟩ : Line Unbounded.extSignature (1 * n) g) := by
                  dsimp only [f]
                  rw [dite_eq_right hg0, dite_eq_right hg1, dite_eq_left hgBlk, dite_eq_right hr0,
                    dite_eq_left hr1]
                rw [ite_eq_left (decide_eq_true hr1), hLineWire hL]
                by_cases ha2 : a < 2 * n + 2
                · rw [dite_eq_left ha2, ite_eq_left (decide_eq_true ha2)]
                  dsimp only
                  by_cases han : a < n
                  · simp [han]
                  · rw [dite_eq_right han, decide_eq_false han, ite_eq_right Bool.false_ne_true]
                    by_cases hak : a < 2 * n - (g - 2) / 4
                    · rw [ite_eq_left hak, decide_eq_true hak, ite_eq_left rfl]; simp
                    · rw [ite_eq_right hak, decide_eq_false hak, ite_eq_right Bool.false_ne_true]
                      simp
                · simp [ha2]
              · rw [ite_eq_right (by simp [hr1])]
                by_cases hr2 : (g - 2) % 4 = 2
                · have hL : f n ⟨g, hgS⟩ =
                      (⟨.ac .not, fun _ => .gate ⟨g - 1, by omega⟩⟩ :
                        Line Unbounded.extSignature (1 * n) g) := by
                    dsimp only [f]
                    rw [dite_eq_right hg0, dite_eq_right hg1, dite_eq_left hgBlk, dite_eq_right hr0,
                      dite_eq_right hr1, dite_eq_left hr2]
                  rw [ite_eq_left (decide_eq_true hr2), hLineWire hL]
                  by_cases ha1 : a < 1 <;> simp [ha1]
                · have hL : f n ⟨g, hgS⟩ = (⟨.ac (.and 2), fun a =>
                      if a.val = 0 then .gate ⟨g - 3, by omega⟩
                      else .gate ⟨g - 1, by omega⟩⟩ : Line Unbounded.extSignature (1 * n) g) := by
                    dsimp only [f]
                    rw [dite_eq_right hg0, dite_eq_right hg1, dite_eq_left hgBlk, dite_eq_right hr0,
                      dite_eq_right hr1, dite_eq_right hr2]
                  rw [ite_eq_right (by simp [hr2]), hLineWire hL]
                  by_cases ha2 : a < 2
                  · rw [dite_eq_left ha2, ite_eq_left (decide_eq_true ha2)]
                    by_cases ha0 : a = 0 <;> simp [ha0]
                  · simp [ha2]
          · have hL : f n ⟨g, hgS⟩ = (⟨.ac (.or (n + 1)), fun k =>
                if k.val.testBit (g - (2 + 4 * (n + 1))) then
                  .gate ⟨2 + 4 * k.val + 3, by have hk : k.val < n + 1 := k.isLt; omega⟩
                else .gate ⟨0, by omega⟩⟩ : Line Unbounded.extSignature (1 * n) g) := by
              dsimp only [f]
              rw [dite_eq_right hg0, dite_eq_right hg1, dite_eq_right hgBlk]
            rw [ite_eq_right (by simp [hgBlk]), hLineWire hL]
            by_cases ha1 : a < n + 1
            · rw [dite_eq_left ha1, ite_eq_left (decide_eq_true ha1)]
              rcases Bool.eq_false_or_eq_true (a.testBit (g - (2 + 4 * (n + 1)))) with htb | htb <;>
                simp [htb]
            · simp [ha1]
    · simp [hgS]
  have cid_outW : ComputableInDegree (fun q : ℕ × ℕ => circOutWire C q.2 q.1)
      (encPair encNat encNat) encNat 1 1 := by
    have hlt : ComputableInDegree (fun q : ℕ × ℕ => decide (q.1 < outLen q.2))
        (encPair encNat encNat) encBool 1 0 :=
      (cid_natLt.comp ((ComputableInDegree.fst encNat encNat).prod
        (cid_outLen.comp (ComputableInDegree.snd encNat encNat)))).mono
    have hval : ComputableInDegree (fun q : ℕ × ℕ => q.2 + (2 + 4 * (q.2 + 1) + q.1))
        (encPair encNat encNat) encNat 1 1 :=
      (ComputableInDegree.natAdd.comp ((ComputableInDegree.snd encNat encNat).prod
        (ComputableInDegree.natAdd.comp (cid_blkEnd.prod
          (ComputableInDegree.fst encNat encNat))))).mono
    exact ((cid_ite hlt hval (ComputableInDegree.const 0)).mono).of_enc_eq fun ⟨j, n⟩ => by
      congr 1
      rw [circOutWire_mkProgram]
      by_cases hj : j < outLen n <;> simp [hj, outs]
  -- Semantic correctness on any `x : Fin 1 → ℕ` with `inputMaxEll x ≤ n`.
  refine ⟨5, 4, outLen, C,
    { depth_le := hDepth
      size_le := hSizeBound
      outLen_le := fun n => by have := hEllLe n; have := hPow4 n; dsimp [outLen]; omega
      arity_le := hArity
      cid_size := cid_S
      cid_outLen := cid_outLen
      cid_gateKind := cid_kind
      cid_gateArity := cid_arity
      cid_gateWire := cid_wire
      cid_outWire := cid_outW }, fun n x hx => ?_⟩
  let inp : BitString (1 * n) := encodeTupleBits n x
  let inpN : BitString n := fun i => inp ⟨i.val, by omega⟩
  have hwt_eq : BitString.weight inpN = bcount (x 0) := by
    have hx0 : ell (x 0) ≤ n := (ell_le_inputMaxEll x 0).trans hx
    have hEqX : x = ![x 0] := by funext i; fin_cases i; rfl
    rw [bcount_eq_weight_encodeTupleBits hx0, ← hEqX]
    unfold BitString.weight
    rw [Finset.card_filter, Finset.card_filter]
    refine Finset.sum_bij (fun i _ => ⟨i.val, by have := i.isLt; omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro j _; exact ⟨⟨j.val, by have := j.isLt; omega⟩, Finset.mem_univ _, by ext; rfl⟩
    · intro i _; rfl
  let val : Fin (S n) → Bool := fun g =>
    if g.val = 0 then false
    else if g.val = 1 then true
    else if g.val < 2 + 4 * (n + 1) then
      let k := (g.val - 2) / 4
      let r := (g.val - 2) % 4
      if r = 0 then decide (k ≤ BitString.weight inpN)
      else if r = 1 then decide (k + 1 ≤ BitString.weight inpN)
      else if r = 2 then !decide (k + 1 ≤ BitString.weight inpN)
      else decide (BitString.weight inpN = k)
    else
      (BitString.weight inpN).testBit (g.val - (2 + 4 * (n + 1)))
  have htrace := trace_mkProgram_gate (Unbounded.extInterpretation majority) inp (S n) (f n) val
    (fun g => by
      have hLineEval : ∀ {l₁ l₂ : Line Unbounded.extSignature (1 * n) g.val}, l₁ = l₂ →
          Unbounded.extInterpretation majority l₁.op
            (fun a => Wire.elim inp (fun j => val ⟨j.val, lt_trans j.isLt g.isLt⟩) (l₁.wires a)) =
          Unbounded.extInterpretation majority l₂.op
            (fun a => Wire.elim inp (fun j => val ⟨j.val, lt_trans j.isLt g.isLt⟩)
              (l₂.wires a)) := by
        intro l₁ l₂ h; subst h; rfl
      by_cases hg0 : g.val = 0
      · have hL : f n g = ⟨.ac (.or 0), Fin.elim0⟩ := by dsimp only [f]; rw [dite_eq_left hg0]
        rw [hLineEval hL]
        simp only [val, hg0, ↓reduceIte, Unbounded.extInterpretation_ac,
          Unbounded.interpretation_or]
        rfl
      · by_cases hg1 : g.val = 1
        · have hL : f n g = ⟨.ac (.and 0), Fin.elim0⟩ := by
            dsimp only [f]; rw [dite_eq_right hg0, dite_eq_left hg1]
          rw [hLineEval hL]
          simp only [val, hg1, Nat.one_ne_zero, ↓reduceIte, Unbounded.extInterpretation_ac,
            Unbounded.interpretation_and]
          rfl
        · dsimp only [f]
          rw [dite_eq_right hg0, dite_eq_right hg1]
          by_cases hgBlk : g.val < 2 + 4 * (n + 1)
          · rw [dite_eq_left hgBlk]
            have hk_le : (g.val - 2) / 4 ≤ n := by omega
            by_cases hr0 : (g.val - 2) % 4 = 0
            · rw [dite_eq_left hr0]
              simp only [val, hg0, hg1, hgBlk, hr0, ↓reduceIte, Unbounded.extInterpretation_gate]
              rw [← weight_padded_majority_iff (show (g.val - 2) / 4 ≤ n + 1 by omega) inpN]
              congr 1; funext a
              by_cases ha : a.val < n
              · simp [ha, inpN]
              · rw [dite_eq_right ha, dite_eq_right ha]
                by_cases h1 : a.val < 2 * n + 1 - (g.val - 2) / 4
                · simp [h1]
                · simp [h1]
            · rw [dite_eq_right hr0]
              by_cases hr1 : (g.val - 2) % 4 = 1
              · rw [dite_eq_left hr1]
                simp only [val, hg0, hg1, hgBlk, hr1, Nat.one_ne_zero, ↓reduceIte,
                  Unbounded.extInterpretation_gate]
                rw [← weight_padded_majority_iff (show (g.val - 2) / 4 + 1 ≤ n + 1 by omega) inpN]
                congr 1; funext a
                by_cases ha : a.val < n
                · simp [ha, inpN]
                · rw [dite_eq_right ha, dite_eq_right ha]
                  have hsub : 2 * n + 1 - ((g.val - 2) / 4 + 1) = 2 * n - (g.val - 2) / 4 := by
                    omega
                  rw [hsub]
                  by_cases h1 : a.val < 2 * n - (g.val - 2) / 4
                  · simp [h1]
                  · simp [h1]
              · rw [dite_eq_right hr1]
                by_cases hr2 : (g.val - 2) % 4 = 2
                · rw [dite_eq_left hr2]
                  simp only [val, hg0, hg1, hgBlk, hr2, ↓reduceIte,
                    show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
                    Unbounded.extInterpretation_ac, Unbounded.interpretation_not, Wire.elim_gate]
                  have hg1_ne0 : ¬(g.val - 1 = 0) := by omega
                  have hg1_ne1 : ¬(g.val - 1 = 1) := by omega
                  have hg1_blk : g.val - 1 < 2 + 4 * (n + 1) := by omega
                  have hg1_k : (g.val - 1 - 2) / 4 = (g.val - 2) / 4 := by omega
                  have hg1_r : (g.val - 1 - 2) % 4 = 1 := by omega
                  simp [hg1_ne0, hg1_ne1, hg1_blk, hg1_k, hg1_r]
                · rw [dite_eq_right hr2]
                  have hrem3 : (g.val - 2) % 4 = 3 := by omega
                  have h0_val : val ⟨g.val - 3, by omega⟩ =
                      decide ((g.val - 2) / 4 ≤ BitString.weight inpN) := by
                    dsimp only [val]
                    have c1 : ¬(g.val - 3 = 0) := by omega
                    have c2 : ¬(g.val - 3 = 1) := by omega
                    have c3 : g.val - 3 < 2 + 4 * (n + 1) := by omega
                    have c4 : (g.val - 3 - 2) % 4 = 0 := by omega
                    have c5 : (g.val - 3 - 2) / 4 = (g.val - 2) / 4 := by omega
                    simp [c1, c2, c3, c4, c5]
                  have h1_val : val ⟨g.val - 1, by omega⟩ =
                      !decide ((g.val - 2) / 4 + 1 ≤ BitString.weight inpN) := by
                    dsimp only [val]
                    have c1 : ¬(g.val - 1 = 0) := by omega
                    have c2 : ¬(g.val - 1 = 1) := by omega
                    have c3 : g.val - 1 < 2 + 4 * (n + 1) := by omega
                    have c4 : (g.val - 1 - 2) % 4 = 2 := by omega
                    have c5 : (g.val - 1 - 2) / 4 = (g.val - 2) / 4 := by omega
                    simp [c1, c2, c3, c4, c5]
                  conv_lhs =>
                    dsimp only [val]
                    simp only [hg0, hg1, hgBlk, hr0, hr1, hr2, ↓reduceIte]
                  simp only [Unbounded.extInterpretation_ac, Unbounded.interpretation_and,
                    Fin.forall_fin_two, Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero,
                    Wire.elim_gate, h0_val, h1_val]
                  by_cases heq : BitString.weight inpN = (g.val - 2) / 4
                  · rw [decide_eq_true heq, eq_comm, decide_eq_true_iff]
                    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
                    omega
                  · rw [decide_eq_false heq, eq_comm, decide_eq_false_iff_not]
                    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
                    omega
          · rw [dite_eq_right hgBlk]
            simp only [val, hg0, hg1, hgBlk, ↓reduceIte, Unbounded.extInterpretation_ac,
              Unbounded.interpretation_or]
            have hwt_le : BitString.weight inpN ≤ n := by
              unfold BitString.weight
              exact (Finset.card_le_univ _).trans (by simp)
            have hk_val : ∀ k : Fin (n + 1),
                val ⟨2 + 4 * k.val + 3, by omega⟩ = decide (BitString.weight inpN = k.val) := by
              intro k
              dsimp only [val]
              have c2 : ¬(2 + 4 * k.val + 3 = 1) := by omega
              have c3 : 2 + 4 * k.val + 3 < 2 + 4 * (n + 1) := by omega
              have hsub : 2 + 4 * k.val + 3 - 2 = 4 * k.val + 3 := by omega
              simp only [show ¬(2 + 4 * k.val + 3 = 0) by omega, c2, c3, hsub, ↓reduceIte]
              have c4 : (4 * k.val + 3) % 4 = 3 := by omega
              have c5 : (4 * k.val + 3) / 4 = k.val := by omega
              simp [c4, c5]
            have hiff : (∃ k : Fin (n + 1),
                Wire.elim inp (fun j : Fin g.val => val ⟨j.val, lt_trans j.isLt g.isLt⟩)
                  (if k.val.testBit (g.val - (2 + 4 * (n + 1))) then
                    .gate ⟨2 + 4 * k.val + 3, by omega⟩ else .gate ⟨0, by omega⟩) = true) ↔
                (BitString.weight inpN).testBit (g.val - (2 + 4 * (n + 1))) = true := by
              constructor
              · rintro ⟨k, hk⟩
                by_cases htb : k.val.testBit (g.val - (2 + 4 * (n + 1))) = true
                · rw [ite_eq_left htb, Wire.elim_gate, hk_val k] at hk
                  have heq : BitString.weight inpN = k.val := of_decide_eq_true hk
                  rwa [heq]
                · rw [ite_eq_right htb, Wire.elim_gate] at hk
                  simp [val] at hk
              · intro htb
                refine ⟨⟨BitString.weight inpN, by omega⟩, ?_⟩
                rw [ite_eq_left htb, Wire.elim_gate, hk_val]
                simp
            cases hb : (BitString.weight inpN).testBit (g.val - (2 + 4 * (n + 1)))
            · exact (decide_eq_false (fun h => by rw [hiff.mp h] at hb; simp at hb)).symm
            · exact (decide_eq_true (hiff.mpr hb)).symm)
  have heval : (C n).eval (Unbounded.extInterpretation majority) inp =
      fun j : Fin (outLen n) => (bcount (x 0)).testBit j.val := by
    funext j
    change (mkProgram (S n) (f n)).trace (Unbounded.extInterpretation majority) inp
      (.gate ⟨2 + 4 * (n + 1) + j.val, _⟩) = (bcount (x 0)).testBit j.val
    rw [htrace]
    dsimp only [val]
    have c2 : ¬(2 + 4 * (n + 1) + j.val = 1) := by omega
    have c3 : ¬(2 + 4 * (n + 1) + j.val < 2 + 4 * (n + 1)) := by omega
    simp [c2, c3, hwt_eq]
  rw [heval]
  have hb_le : ell (bcount (x 0)) ≤ outLen n := by
    have hle : bcount (x 0) ≤ n := by
      rw [← hwt_eq]; unfold BitString.weight
      exact (Finset.card_le_univ _).trans (by simp)
    exact (ell_mono hle).trans (Nat.le_succ _)
  exact decodeBitsNat_testBit_eq hb_le

end Papers.arxiv_2508_19392
