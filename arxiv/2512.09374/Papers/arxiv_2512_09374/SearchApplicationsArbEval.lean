module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.SearchApplicationsArbCircuit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Stage-by-Stage Semantic Evaluation for Weighted Arborescence `TC¹` Circuits

Proves the helper arithmetic lemmas and stage-level semantic evaluation invariants
(`arbL1_eval`, `arbL2_eval`, `arbL3_eval`, `arbL4_eval`) for `arbCircuitUniform cW`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
  Cslib.Complexity Polynomial Matrix

/-! ### 1. Layer-by-Layer Semantic Evaluation of `arbCircuitUniform` -/

section ArbCircuitEval

theorem sum_ite_one_eq_card {W : ℕ} (P : Fin W → Prop) [DecidablePred P]
    (x : Fin W → Bool) :
    (∑ s : Fin W, (if P s then 1 else 0) * (x s).toNat) =
      (Finset.univ.filter fun s : Fin W => P s ∧ x s = true).card := by
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hP : P s <;> cases hx : x s <;> simp [hP]

theorem sum_eq_single_nat {W : ℕ} (s0 : Fin W) (x : Fin W → Bool) :
    (∑ s : Fin W, (if s.val = s0.val then 1 else 0) * (x s).toNat) = (x s0).toNat := by
  rw [Finset.sum_eq_single s0]
  · simp
  · intro s _ hne
    have : s.val ≠ s0.val := fun h => hne (Fin.ext h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem sum_two_distinct_nat {W : ℕ} {s1 s2 : Fin W} (hne : s1.val ≠ s2.val)
    (x : Fin W → Bool) :
    (∑ s : Fin W, (if s.val = s1.val ∨ s.val = s2.val then 1 else 0) * (x s).toNat) =
      (x s1).toNat + (x s2).toNat := by
  have h12 : s1 ≠ s2 := fun h => hne (congrArg Fin.val h)
  have hsub : ({s1, s2} : Finset (Fin W)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair h12]; simp
  · intro s _ hs
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    have h1 : s.val ≠ s1.val := fun h => hs.1 (Fin.ext h)
    have h2 : s.val ≠ s2.val := fun h => hs.2 (Fin.ext h)
    simp [h1, h2]

theorem sum_three_distinct_nat {W : ℕ} {s1 s2 s3 : Fin W}
    (h12 : s1.val ≠ s2.val) (h13 : s1.val ≠ s3.val) (h23 : s2.val ≠ s3.val)
    (x : Fin W → Bool) :
    (∑ s : Fin W, (if s.val = s1.val ∨ s.val = s2.val ∨ s.val = s3.val then 1 else 0) *
      (x s).toNat) = (x s1).toNat + (x s2).toNat + (x s3).toNat := by
  have hn12 : s1 ≠ s2 := fun h => h12 (congrArg Fin.val h)
  have hn13 : s1 ≠ s3 := fun h => h13 (congrArg Fin.val h)
  have hn23 : s2 ≠ s3 := fun h => h23 (congrArg Fin.val h)
  have hsub : ({s1, s2, s3} : Finset (Fin W)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_insert (by simp [hn12, hn13]), Finset.sum_pair hn23]
    simp; omega
  · intro s _ hs
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    have ha : s.val ≠ s1.val := fun h => hs.1 (Fin.ext h)
    have hb : s.val ≠ s2.val := fun h => hs.2.1 (Fin.ext h)
    have hc : s.val ≠ s3.val := fun h => hs.2.2 (Fin.ext h)
    simp [ha, hb, hc]

theorem nat_eq_iff_testBit_lt {a d b : ℕ} (ha : a < 2 ^ b) (hd : d < 2 ^ b) :
    a = d ↔ ∀ bit < b, Nat.testBit a bit = Nat.testBit d bit := by
  constructor
  · rintro rfl _ _; rfl
  · intro h
    refine Nat.eq_of_testBit_eq fun i => ?_
    by_cases hi : i < b
    · exact h i hi
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hd (Nat.pow_le_pow_right (by omega) (by omega)))]

/-- Decode a `b`-bit little-endian natural number starting at offset `off` in `w`. -/
@[expose] def readWordNat (w : List Bool) (off b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range b, if h : off + i < w.length then if w[off + i]'h then 2 ^ i else 0 else 0

theorem readWordNat_lt (w : List Bool) (off b : ℕ) :
    readWordNat w off b < 2 ^ b := by
  unfold readWordNat
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, pow_succ]
    split_ifs <;> omega

theorem testBit_readWordNat (w : List Bool) (off b i : ℕ) (hi : i < b)
    (hb : off + b ≤ w.length) :
    Nat.testBit (readWordNat w off b) i = w[off + i]'(by omega) := by
  have heq : readWordNat w off b =
      readCatNat (fun p : Fin w.length => w[p.val]'p.isLt) off b := rfl
  rw [heq]
  exact testBit_readCatNat (fun p : Fin w.length => w[p.val]'p.isLt) off b i hi hb

private theorem getD_eq_getElem_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem bitMatch_sum_eq {W L off b d : ℕ} (w : List Bool) (hw : w.length = L)
    (hoff : off + b ≤ L) (h2L : 2 * L ≤ W)
    (xLit : Fin W → Bool)
    (hpos : ∀ k (hk : k < L) (h2 : 2 * k < W), xLit ⟨2 * k, h2⟩ = w[k]'(by omega))
    (hneg : ∀ k (hk : k < L) (h2 : 2 * k + 1 < W), xLit ⟨2 * k + 1, h2⟩ = !(w[k]'(by omega))) :
    (∑ src : Fin W,
      (if 2 * off ≤ src.val ∧ src.val < 2 * (off + b) then
        if (src.val - 2 * off) % 2 =
            (if testBitClamp d ((src.val - 2 * off) / 2) b then 0 else 1) then 1 else 0
      else 0) * (xLit src).toNat) =
    ∑ bit ∈ Finset.range b,
      if w.getD (off + bit) false = Nat.testBit d bit then 1 else 0 := by
  let f : Fin b → Fin W := fun bit =>
    ⟨2 * (off + bit.val) + (if Nat.testBit d bit.val then 0 else 1), by
      have := bit.isLt; split_ifs <;> omega⟩
  have hfinj : Function.Injective f := by
    intro a c h
    have hv := congrArg Fin.val h; dsimp only [f] at hv
    apply Fin.ext; split_ifs at hv <;> omega
  have hsub : Finset.univ.image f ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun a _ c _ h => hfinj h)]
    have hterm : ∀ bit : Fin b,
        (if 2 * off ≤ (f bit).val ∧ (f bit).val < 2 * (off + b) then
          if ((f bit).val - 2 * off) % 2 =
              (if testBitClamp d (((f bit).val - 2 * off) / 2) b then 0 else 1) then 1 else 0
        else 0) * (xLit (f bit)).toNat =
        if w.getD (off + bit.val) false = Nat.testBit d bit.val then 1 else 0 := by
      intro bit
      have hlt := bit.isLt
      have hr : 2 * off ≤ (f bit).val ∧ (f bit).val < 2 * (off + b) := by
        dsimp only [f]; split_ifs <;> omega
      have hdiv : ((f bit).val - 2 * off) / 2 = bit.val := by
        dsimp only [f]; split_ifs <;> omega
      have hmod : ((f bit).val - 2 * off) % 2 = if Nat.testBit d bit.val then 0 else 1 := by
        dsimp only [f]; split_ifs <;> omega
      have hget : w.getD (off + bit.val) false = w[off + bit.val]'(by omega) :=
        getD_eq_getElem_of_lt w false (by omega)
      rw [ite_eq_left hr, hdiv, testBitClamp_eq_testBit hlt, hmod, ite_eq_left rfl, one_mul, hget]
      cases htb : Nat.testBit d bit.val
      · have hfeq : f bit = ⟨2 * (off + bit.val) + 1, by omega⟩ := Fin.ext (by simp [f, htb])
        rw [hfeq, hneg (off + bit.val) (by omega) (by omega)]
        cases w[off + bit.val]'(by omega) <;> rfl
      · have hfeq : f bit = ⟨2 * (off + bit.val), by omega⟩ := Fin.ext (by simp [f, htb])
        rw [hfeq, hpos (off + bit.val) (by omega) (by omega)]
        cases w[off + bit.val]'(by omega) <;> rfl
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      if w.getD (off + k) false = Nat.testBit d k then 1 else 0)]
  · intro src _ hnot
    by_cases h1 : 2 * off ≤ src.val ∧ src.val < 2 * (off + b)
    · have hbit : (src.val - 2 * off) / 2 < b := by omega
      by_cases h2 : (src.val - 2 * off) % 2 =
          (if testBitClamp d ((src.val - 2 * off) / 2) b then 0 else 1)
      · exfalso; apply hnot
        refine Finset.mem_image.mpr ⟨⟨(src.val - 2 * off) / 2, hbit⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext; dsimp only [f]
        rw [testBitClamp_eq_testBit hbit] at h2
        omega
      · simp [h1, h2]
    · simp [h1]

theorem sum_range_bool_eq_iff (b : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    b ≤ (∑ i ∈ Finset.range b, if P i then 1 else 0) ↔ ∀ i < b, P i := by
  have hle : ∀ i ∈ Finset.range b, (if P i then 1 else 0) ≤ 1 := fun _ _ => by split_ifs <;> omega
  constructor
  · intro hge i hi
    by_contra hni
    have hlt : (∑ k ∈ Finset.range b, if P k then 1 else 0) < ∑ _k ∈ Finset.range b, 1 :=
      Finset.sum_lt_sum hle ⟨i, Finset.mem_range.mpr hi, by simp [hni]⟩
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hlt
    omega
  · intro hall
    have heq : (∑ i ∈ Finset.range b, if P i then 1 else 0) = ∑ _i ∈ Finset.range b, 1 :=
      Finset.sum_congr rfl fun i hi => by simp [hall i (Finset.mem_range.mp hi)]
    simp [heq]

theorem arbWtot_bounds (cW L : ℕ) :
    2 * L + 1 ≤ arbWtot cW L ∧ arbL1End cW L ≤ arbWtot cW L ∧ arbL2End cW L ≤ arbWtot cW L ∧
    arbL3End cW L ≤ arbWtot cW L ∧ arbPBWL cW L ≤ arbWtot cW L ∧ arbL6End cW L ≤ arbWtot cW L := by
  dsimp only [arbWtot_eq]; omega

theorem arbVL_le_of_hL {cW L : ℕ} (hL : L = arbQueryLen cW (arbVL cW L)) :
    arbVL cW L ≤ L := by
  conv_rhs => rw [hL]
  dsimp only [arbQueryLen_eq, arbInstLen_eq]; omega

theorem arbVL_add_sq_le_of_hL {cW L : ℕ} (hL : L = arbQueryLen cW (arbVL cW L)) :
    arbVL cW L + arbVL cW L * arbVL cW L ≤ L := by
  conv_rhs => rw [hL]
  dsimp only [arbQueryLen_eq, arbInstLen_eq]; omega

private theorem arbL1_eval_apply (cW L : ℕ) (x : Fin (arbWtot cW L) → Bool)
    (i : Fin (arbWtot cW L)) :
    ((arbL1Uniform cW).block L).eval x i =
      xor (arbL1Neg cW L i.val) (decide (arbL1Th cW L i.val ≤
        ∑ src : Fin (arbWtot cW L), arbL1WW cW L i.val src.val * (x src).toNat)) := rfl

private theorem arbL2_eval_apply (cW L : ℕ) (x : Fin (arbWtot cW L) → Bool)
    (i : Fin (arbWtot cW L)) :
    ((arbL2Uniform cW).block L).eval x i =
      xor (arbL2Neg cW L i.val) (decide (arbL2Th cW L i.val ≤
        ∑ src : Fin (arbWtot cW L), arbL2WW cW L i.val src.val * (x src).toNat)) := rfl

private theorem arbL3_eval_apply (cW L : ℕ) (x : Fin (arbWtot cW L) → Bool)
    (i : Fin (arbWtot cW L)) :
    ((arbL3Uniform cW).block L).eval x i =
      xor false (decide (arbL3Th cW L i.val ≤
        ∑ src : Fin (arbWtot cW L), arbL3WW cW L i.val src.val * (x src).toNat)) := rfl

private theorem arbL4_eval_apply (cW L : ℕ) (x : Fin (arbWtot cW L) → Bool)
    (i : Fin (arbWtot cW L)) :
    ((arbL4Uniform cW).block L).eval x i =
      xor (arbL4Neg cW L i.val) (decide (1 ≤
        ∑ src : Fin (arbWtot cW L), arbL4WW cW L i.val src.val * (x src).toNat)) := rfl

theorem arbL1_eval (cW : ℕ) (w : List Bool)
    (_hV : 1 ≤ arbVL cW w.length) (hL : w.length = arbQueryLen cW (arbVL cW w.length)) :
    let L := w.length
    let W := arbWtot cW L
    let V := arbVL cW L
    let bW := arbBWL cW L
    let B := arbBL cW L
    let nInst := arbNInstL cW L
    let offT := arbOffTL cW L
    let x0 : Fin W → Bool := fun i => if h : i.val < L then w[i.val]'h else false
    let xLit := ((litExpandUniform (arbWtot cW) (budget_arbWtot cW)).block L).eval x0
    let x1 := ((arbL1Uniform cW).block L).eval xLit
    let Ww : Fin (V * V) → ℕ := fun e => readWordNat w (nInst + e.val * bW) bW
    let thrW : ℕ := readWordNat w offT bW
    let rSum : ℕ := ∑ r : Fin V, (w[r.val]'(lt_of_lt_of_le r.isLt (arbVL_le_of_hL hL))).toNat
    (∀ (e : Fin (V * V)) (d : Fin B) (hdst : e.val * B + d.val < W),
      x1 ⟨e.val * B + d.val, hdst⟩ =
        decide (e.val / V ≠ e.val % V ∧
          w[V + e.val]'(lt_of_lt_of_le (Nat.add_lt_add_left e.isLt V)
            (arbVL_add_sq_le_of_hL hL)) = true ∧
          Ww e = d.val)) ∧
    (∀ (t : Fin B) (hdst : arbOff1T cW L + t.val < W),
      x1 ⟨arbOff1T cW L + t.val, hdst⟩ = decide (thrW = t.val)) ∧
    (∀ (r : Fin V) (hdst : arbOff1R cW L + r.val < W),
      x1 ⟨arbOff1R cW L + r.val, hdst⟩ =
        w[r.val]'(lt_of_lt_of_le r.isLt (arbVL_le_of_hL hL))) ∧
    (∀ hdst : arbOff1RGe cW L < W, x1 ⟨arbOff1RGe cW L, hdst⟩ = decide (1 ≤ rSum)) ∧
    (∀ hdst : arbOff1RLe cW L < W, x1 ⟨arbOff1RLe cW L, hdst⟩ = decide (rSum ≤ 1)) := by
  intro L W V bW B nInst offT x0 xLit x1 Ww thrW rSum
  have hBpos : 0 < B := arbBL_pos cW L
  have h2L : 2 * L ≤ W := by have := (arbWtot_bounds cW L).1; omega
  have hVL : V ≤ L := arbVL_le_of_hL hL
  have hVsqL : V + V * V ≤ L := arbVL_add_sq_le_of_hL hL
  have hposLit : ∀ k (hk : k < L) (h2 : 2 * k < W), xLit ⟨2 * k, h2⟩ = w[k]'hk := fun k hk h2 => by
    change (litExpandBlock L W).eval x0 ⟨2 * k, h2⟩ = w[k]'hk
    rw [litExpandBlock_eval_pos hk h2 (by omega) x0]; simp [x0, hk]
  have hnegLit : ∀ k (hk : k < L) (h2 : 2 * k + 1 < W), xLit ⟨2 * k + 1, h2⟩ = !(w[k]'hk) :=
    fun k hk h2 => by
      change (litExpandBlock L W).eval x0 ⟨2 * k + 1, h2⟩ = !(w[k]'hk)
      rw [litExpandBlock_eval_neg hk h2 (by omega) x0]; simp [x0, hk]
  have hL_true : (L = arbQueryLen cW (arbVL cW L)) = True := propext (iff_true_intro hL)
  have hnInst_ge : V + V * V ≤ nInst := by
    dsimp only [V, nInst]; dsimp only [arbNInstL_eq, arbInstLen_eq]; omega
  have hoffT_le : offT + bW ≤ L := by
    dsimp only [offT, bW, L]
    conv_rhs => rw [hL]
    dsimp only [arbOffTL_eq, arbNInstL_eq, arbQueryLen_eq, arbBWL_eq, arbBInL_eq]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e d hdst
    change xor (arbL1Neg cW L (e.val * B + d.val)) (decide (arbL1Th cW L (e.val * B + d.val) ≤
      ∑ src : Fin W, arbL1WW cW L (e.val * B + d.val) src.val * (xLit src).toNat)) = _
    have hlt1T : e.val * B + d.val < arbOff1T cW L := by
      dsimp only [arbOff1T_eq]
      have h1 : (e.val + 1) * B ≤ V * V * B := Nat.mul_le_mul_right B e.isLt
      rw [Nat.add_mul, one_mul] at h1
      change e.val * B + d.val < V * V * B; omega
    have hneLe : e.val * B + d.val ≠ arbOff1RLe cW L := by
      dsimp only [arbOff1RLe_eq, arbOff1RGe_eq, arbOff1R_eq]; omega
    have hneg : arbL1Neg cW L (e.val * B + d.val) = false := by
      dsimp only [arbL1Neg_eq]; simp [hneLe]
    have hdiv : (e.val * B + d.val) / B = e.val := by
      rw [mul_comm e.val B, Nat.mul_add_div hBpos, Nat.div_eq_of_lt d.isLt, add_zero]
    have hmod : (e.val * B + d.val) % B = d.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt d.isLt]
    rw [hneg, Bool.false_xor]
    by_cases huv : e.val / V = e.val % V
    · have hth : arbL1Th cW L (e.val * B + d.val) = 1 := by
        dsimp only [arbL1Th_eq]; dsimp only [V, B, bW] at hlt1T hdiv huv ⊢
        simp [hL_true, hlt1T, hdiv, huv]
      have hww : ∀ src : Fin W, arbL1WW cW L (e.val * B + d.val) src.val = 0 := fun src => by
        dsimp only [arbL1WW_eq]; dsimp only [V, B, bW] at hlt1T hdiv huv ⊢
        simp [hL_true, hlt1T, hdiv, huv]
      simp [hth, hww, huv]
    · have hth : arbL1Th cW L (e.val * B + d.val) = bW + 1 := by
        dsimp only [arbL1Th_eq]; dsimp only [V, B, bW] at hlt1T hdiv huv ⊢
        simp [hL_true, hlt1T, hdiv, huv]
      have hoff_e : nInst + e.val * bW + bW ≤ L := by
        have h1 : (e.val + 1) * bW ≤ V * V * bW := Nat.mul_le_mul_right bW e.isLt
        rw [Nat.add_mul, one_mul] at h1
        have h2 : nInst + V * V * bW = offT := rfl
        omega
      have hsplit : ∀ src : Fin W,
          arbL1WW cW L (e.val * B + d.val) src.val * (xLit src).toNat =
          (if src.val = 2 * (V + e.val) then 1 else 0) * (xLit src).toNat +
          (if 2 * (nInst + e.val * bW) ≤ src.val ∧ src.val < 2 * (nInst + e.val * bW + bW) then
            if (src.val - 2 * (nInst + e.val * bW)) % 2 =
                (if testBitClamp d.val ((src.val - 2 * (nInst + e.val * bW)) / 2) bW then 0 else 1)
            then 1 else 0 else 0) * (xLit src).toNat := by
        intro src
        have hdisj : 2 * (V + e.val) < 2 * (nInst + e.val * bW) := by omega
        have heq1 : (e.val + 1) * bW = e.val * bW + bW := by ring
        dsimp only [arbL1WW_eq]
        dsimp only [V, B, bW, nInst] at hlt1T hdiv hmod huv hdisj heq1 ⊢
        simp only [hL_true, hlt1T, ↓reduceIte, hdiv, hmod, huv, ne_eq, not_false_eq_true, heq1,
          ← Nat.add_assoc]
        by_cases hs1 : src.val = 2 * (arbVL cW L + e.val)
        · have hnot' : ¬ (arbNInstL cW L + e.val * arbBWL cW L ≤ arbVL cW L + e.val ∧
              arbVL cW L + e.val < arbNInstL cW L + e.val * arbBWL cW L + arbBWL cW L) := by omega
          simp [hs1, hnot']
        · simp [hs1]
      rw [hth, Finset.sum_congr rfl fun src _ => hsplit src, Finset.sum_add_distrib]
      have h2Ve_lt : 2 * (V + e.val) < W := by omega
      have hA : (∑ src : Fin W, (if src.val = 2 * (V + e.val) then 1 else 0) * (xLit src).toNat) =
          (w[V + e.val]'(by omega)).toNat := by
        rw [sum_eq_single_nat ⟨2 * (V + e.val), h2Ve_lt⟩ xLit, hposLit (V +
          e.val) (by omega) h2Ve_lt]
      have hB := bitMatch_sum_eq (off := nInst + e.val * bW) (b := bW) (d := d.val) w rfl
        hoff_e h2L xLit hposLit hnegLit
      rw [hA, hB]
      have hsum_le : (∑ bit ∈ Finset.range bW,
          if w.getD (nInst + e.val * bW + bit) false =
            Nat.testBit d.val bit then 1 else 0) ≤ bW := by
        calc _ ≤ ∑ _i ∈ Finset.range bW, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
          _ = bW := by simp
      have hbit_le : (w[V + e.val]'(by omega)).toNat ≤ 1 := by
        cases w[V + e.val]'(by omega) <;> decide
      have hiff : bW + 1 ≤ (w[V + e.val]'(by omega)).toNat + (∑ bit ∈ Finset.range bW,
            if w.getD (nInst + e.val * bW + bit) false = Nat.testBit d.val bit then 1 else 0) ↔
          e.val / V ≠ e.val % V ∧ w[V + e.val]'(by omega) = true ∧ Ww e = d.val := by
        constructor
        · intro hge
          have hw1 : w[V + e.val]'(by omega) = true := by
            cases h : w[V + e.val]'(by omega) with
            | false => rw [h, Bool.toNat_false, zero_add] at hge; omega
            | true => rfl
          have hbm : ∀ bit < bW,
              w.getD (nInst + e.val * bW + bit) false = Nat.testBit d.val bit :=
            (sum_range_bool_eq_iff bW _).mp (by omega)
          refine ⟨huv, hw1,
            (nat_eq_iff_testBit_lt (readWordNat_lt w _ bW) d.isLt).mpr fun bit hb => ?_⟩
          rw [testBit_readWordNat w _ bW bit hb (by omega),
            ← getD_eq_getElem_of_lt w false (by omega)]
          exact hbm bit hb
        · rintro ⟨_, hw1, heqW⟩
          have hbm : bW ≤ ∑ bit ∈ Finset.range bW,
              if w.getD (nInst + e.val * bW + bit) false =
                Nat.testBit d.val bit then 1 else 0 := by
            refine (sum_range_bool_eq_iff bW _).mpr fun bit hb => ?_
            rw [getD_eq_getElem_of_lt w false (by omega),
              ← testBit_readWordNat w _ bW bit hb (by omega)]
            exact congrArg (·.testBit bit) heqW
          rw [hw1, Bool.toNat_true]; omega
      exact decide_eq_decide.mpr hiff
  · intro t hdst
    change xor (arbL1Neg cW L (arbOff1T cW L + t.val))
      (decide (arbL1Th cW L (arbOff1T cW L + t.val) ≤
        ∑ src : Fin W, arbL1WW cW L (arbOff1T cW L + t.val) src.val * (xLit src).toNat)) = _
    have hge1T : ¬ arbOff1T cW L + t.val < arbOff1T cW L := by omega
    have hlt1R : arbOff1T cW L + t.val < arbOff1R cW L := by dsimp only [arbOff1R_eq]; omega
    have hneLe : arbOff1T cW L + t.val ≠ arbOff1RLe cW L := by
      dsimp only [arbOff1RLe_eq, arbOff1RGe_eq, arbOff1R_eq]; omega
    have hneg : arbL1Neg cW L (arbOff1T cW L + t.val) = false := by
      dsimp only [arbL1Neg_eq]; simp [hneLe]
    have hth : arbL1Th cW L (arbOff1T cW L + t.val) = bW := by
      dsimp only [arbL1Th_eq]; dsimp only [bW]; simp [hL_true, hge1T, hlt1R]
    have hww : ∀ src : Fin W, arbL1WW cW L (arbOff1T cW L + t.val) src.val =
        if 2 * offT ≤ src.val ∧ src.val < 2 * (offT + bW) then
          if (src.val - 2 * offT) % 2 =
              (if testBitClamp t.val ((src.val - 2 * offT) / 2) bW then 0 else 1) then 1 else 0
        else 0 := fun src => by
      dsimp only [arbL1WW_eq]; dsimp only [offT, bW]; simp [hL_true, hge1T, hlt1R]
    rw [hneg, Bool.false_xor, hth]
    simp_rw [hww]
    rw [bitMatch_sum_eq (off := offT) (b := bW) (d := t.val) w rfl hoffT_le h2L xLit
      hposLit hnegLit]
    refine decide_eq_decide.mpr ?_
    rw [sum_range_bool_eq_iff, nat_eq_iff_testBit_lt (readWordNat_lt w _ bW) t.isLt]
    refine forall₂_congr fun bit hb => ?_
    rw [getD_eq_getElem_of_lt w false (by omega), testBit_readWordNat w offT bW bit hb hoffT_le]
  · intro r hdst
    change xor (arbL1Neg cW L (arbOff1R cW L + r.val))
      (decide (arbL1Th cW L (arbOff1R cW L + r.val) ≤
        ∑ src : Fin W, arbL1WW cW L (arbOff1R cW L + r.val) src.val * (xLit src).toNat)) = _
    have hge1T : ¬ arbOff1R cW L + r.val < arbOff1T cW L := by dsimp only [arbOff1R_eq]; omega
    have hge1R : ¬ arbOff1R cW L + r.val < arbOff1R cW L := by omega
    have hltGe : arbOff1R cW L + r.val < arbOff1RGe cW L := by dsimp only [arbOff1RGe_eq]; omega
    have hneLe : arbOff1R cW L + r.val ≠ arbOff1RLe cW L := by
      dsimp only [arbOff1RLe_eq, arbOff1RGe_eq]; omega
    have hneg : arbL1Neg cW L (arbOff1R cW L + r.val) = false := by
      dsimp only [arbL1Neg_eq]; simp [hneLe]
    have hth : arbL1Th cW L (arbOff1R cW L + r.val) = 1 := by
      dsimp only [arbL1Th_eq]; simp [hL_true, hge1T, hge1R, hneLe]
    have hww : ∀ src : Fin W, arbL1WW cW L (arbOff1R cW L + r.val) src.val =
        if src.val = 2 * r.val then 1 else 0 := fun src => by
      dsimp only [arbL1WW_eq]; simp [hL_true, hge1T, hge1R, hltGe]
    rw [hneg, Bool.false_xor, hth]
    simp_rw [hww]
    have h2r : 2 * r.val < W := by omega
    rw [sum_eq_single_nat ⟨2 * r.val, h2r⟩ xLit, hposLit r.val (by omega) h2r]
    cases w[r.val]'(by omega) <;> rfl
  · intro hdst
    change xor (arbL1Neg cW L (arbOff1RGe cW L))
      (decide (arbL1Th cW L (arbOff1RGe cW L) ≤
        ∑ src : Fin W, arbL1WW cW L (arbOff1RGe cW L) src.val * (xLit src).toNat)) = _
    have hge1T : ¬ arbOff1RGe cW L < arbOff1T cW L := by
      dsimp only [arbOff1RGe_eq, arbOff1R_eq]; omega
    have hge1R : ¬ arbOff1RGe cW L < arbOff1R cW L := by dsimp only [arbOff1RGe_eq]; omega
    have hgeGe : ¬ arbOff1RGe cW L < arbOff1RGe cW L := by omega
    have hneLe : arbOff1RGe cW L ≠ arbOff1RLe cW L := by dsimp only [arbOff1RLe_eq]; omega
    have hneg : arbL1Neg cW L (arbOff1RGe cW L) = false := by dsimp only [arbL1Neg_eq]; simp [hneLe]
    have hth : arbL1Th cW L (arbOff1RGe cW L) = 1 := by
      dsimp only [arbL1Th_eq]; simp [hL_true, hge1T, hge1R, hneLe]
    have hsum : (∑ src : Fin W, arbL1WW cW L (arbOff1RGe cW L) src.val * (xLit src).toNat) =
        rSum := by
      have hww : ∀ src : Fin W, arbL1WW cW L (arbOff1RGe cW L) src.val =
          if src.val < 2 * V ∧ src.val % 2 = 0 then 1 else 0 := fun src => by
        dsimp only [arbL1WW_eq]; dsimp only [V]; simp [hL_true, hge1T, hge1R]
      simp_rw [hww]
      let g : Fin V → Fin W := fun r => ⟨2 * r.val, by omega⟩
      have hginj : Function.Injective g := fun a b h => Fin.ext (by
        have hv := congrArg Fin.val h; dsimp only [g] at hv; omega)
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g))]
      · rw [Finset.sum_image (fun a _ b _ h => hginj h)]
        refine Finset.sum_congr rfl fun r _ => ?_
        have h1 : (g r).val < 2 * V ∧ (g r).val % 2 = 0 := by dsimp only [g]; omega
        rw [ite_eq_left h1, one_mul, hposLit r.val (by omega) (by omega)]
      · intro src _ hnot
        by_cases h1 : src.val < 2 * V ∧ src.val % 2 = 0
        · exfalso; apply hnot
          exact Finset.mem_image.mpr ⟨⟨src.val / 2, by omega⟩, Finset.mem_univ _,
            Fin.ext (by dsimp only [g]; omega)⟩
        · simp [h1]
    rw [hneg, Bool.false_xor, hth, hsum]
  · intro hdst
    change xor (arbL1Neg cW L (arbOff1RLe cW L))
      (decide (arbL1Th cW L (arbOff1RLe cW L) ≤
        ∑ src : Fin W, arbL1WW cW L (arbOff1RLe cW L) src.val * (xLit src).toNat)) = _
    have hge1T : ¬ arbOff1RLe cW L < arbOff1T cW L := by
      dsimp only [arbOff1RLe_eq, arbOff1RGe_eq, arbOff1R_eq]; omega
    have hge1R : ¬ arbOff1RLe cW L < arbOff1R cW L := by
      dsimp only [arbOff1RLe_eq, arbOff1RGe_eq]; omega
    have hgeGe : ¬ arbOff1RLe cW L < arbOff1RGe cW L := by dsimp only [arbOff1RLe_eq]; omega
    have hneg : arbL1Neg cW L (arbOff1RLe cW L) = true := by
      dsimp only [arbL1Neg_eq]; simp [hL_true]
    have hth : arbL1Th cW L (arbOff1RLe cW L) = 2 := by
      dsimp only [arbL1Th_eq]; simp [hL_true, hge1T, hge1R]
    have hsum : (∑ src : Fin W, arbL1WW cW L (arbOff1RLe cW L) src.val * (xLit src).toNat) =
        rSum := by
      have hww : ∀ src : Fin W, arbL1WW cW L (arbOff1RLe cW L) src.val =
          if src.val < 2 * V ∧ src.val % 2 = 0 then 1 else 0 := fun src => by
        dsimp only [arbL1WW_eq]; dsimp only [V]; simp [hL_true, hge1T, hge1R, hgeGe]
      simp_rw [hww]
      let g : Fin V → Fin W := fun r => ⟨2 * r.val, by omega⟩
      have hginj : Function.Injective g := fun a b h => Fin.ext (by
        have hv := congrArg Fin.val h; dsimp only [g] at hv; omega)
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g))]
      · rw [Finset.sum_image (fun a _ b _ h => hginj h)]
        refine Finset.sum_congr rfl fun r _ => ?_
        have h1 : (g r).val < 2 * V ∧ (g r).val % 2 = 0 := by dsimp only [g]; omega
        rw [ite_eq_left h1, one_mul, hposLit r.val (by omega) (by omega)]
      · intro src _ hnot
        by_cases h1 : src.val < 2 * V ∧ src.val % 2 = 0
        · exfalso; apply hnot
          exact Finset.mem_image.mpr ⟨⟨src.val / 2, by omega⟩, Finset.mem_univ _,
            Fin.ext (by dsimp only [g]; omega)⟩
        · simp [h1]
    rw [hneg, Bool.true_xor, hth, hsum]
    by_cases hle : rSum ≤ 1
    · simp [hle, show ¬ 2 ≤ rSum by omega]
    · simp [hle, show 2 ≤ rSum by omega]

/-- Adjacency matrix decoded from a valid arborescence query word `w`. -/
abbrev arbAdjOfWord (cW : ℕ) (w : List Bool)
    (hL : w.length = arbQueryLen cW (arbVL cW w.length)) :
    Fin (arbVL cW w.length) → Fin (arbVL cW w.length) → Bool :=
  fun u v =>
    w[arbVL cW w.length + (u.val * arbVL cW w.length + v.val)]'(by
      have h1 : (u.val + 1) * arbVL cW w.length ≤ arbVL cW w.length * arbVL cW w.length :=
        Nat.mul_le_mul_right _ u.isLt
      rw [Nat.add_mul, one_mul] at h1
      have h2 := arbVL_add_sq_le_of_hL hL
      omega)

/-- Out-degree by edge weight bucket decoded from a valid arborescence query word `w`. -/
abbrev arbDegOfWord (cW : ℕ) (w : List Bool)
    (hL : w.length = arbQueryLen cW (arbVL cW w.length)) :
    Fin (arbVL cW w.length) → Fin (arbBL cW w.length) → ℕ :=
  fun u d =>
    (Finset.univ.filter fun v : Fin (arbVL cW w.length) =>
      v ≠ u ∧ arbAdjOfWord cW w hL u v = true ∧
      readWordNat w (arbNInstL cW w.length + (u.val * arbVL cW w.length + v.val) *
        arbBWL cW w.length) (arbBWL cW w.length) = d.val).card

theorem arbL2_eval (cW : ℕ) (w : List Bool)
    (hV : 1 ≤ arbVL cW w.length) (hL : w.length = arbQueryLen cW (arbVL cW w.length)) :
    let L := w.length
    let W := arbWtot cW L
    let V := arbVL cW L
    let bW := arbBWL cW L
    let B := arbBL cW L
    let offT := arbOffTL cW L
    let x0 : Fin W → Bool := fun i => if h : i.val < L then w[i.val]'h else false
    let xLit := ((litExpandUniform (arbWtot cW) (budget_arbWtot cW)).block L).eval x0
    let x1 := ((arbL1Uniform cW).block L).eval xLit
    let x2 := ((arbL2Uniform cW).block L).eval x1
    let thrW : ℕ := readWordNat w offT bW
    let rSum : ℕ := ∑ r : Fin V, (w[r.val]'(lt_of_lt_of_le r.isLt (arbVL_le_of_hL hL))).toNat
    let degW := arbDegOfWord cW w hL
    (∀ (d : Fin B) (hdst : d.val < W), x2 ⟨d.val, hdst⟩ = decide (d.val ≤ thrW)) ∧
    (∀ hdst : B < W, x2 ⟨B, hdst⟩ = decide (rSum = 1)) ∧
    (∀ (u : Fin V) (d : Fin B) (k : Fin V) (hdst : arbOff2Ge cW L + (u.val * B + d.val) * V +
      k.val < W),
      x2 ⟨arbOff2Ge cW L + (u.val * B + d.val) * V + k.val, hdst⟩ = decide (k.val ≤ degW u d)) ∧
    (∀ (u : Fin V) (d : Fin B) (k : Fin V) (hdst : arbOff2Le cW L + (u.val * B + d.val) * V +
      k.val < W),
      x2 ⟨arbOff2Le cW L + (u.val * B + d.val) * V + k.val, hdst⟩ = decide (degW u d ≤ k.val)) ∧
    (∀ (e : Fin (V * V)) (d : Fin B) (hdst : arbOff2Arc cW L + (e.val * B + d.val) < W),
      x2 ⟨arbOff2Arc cW L + (e.val * B + d.val), hdst⟩ =
        x1 ⟨e.val * B + d.val, by
          have h1 := (arbWtot_bounds cW L).2.1
          have h2 : (e.val + 1) * B ≤ V * V * B := Nat.mul_le_mul_right B e.isLt
          rw [Nat.add_mul, one_mul] at h2
          dsimp only [arbL1End_eq, arbOff1RLe_eq, arbOff1RGe_eq, arbOff1R_eq, arbOff1T_eq] at h1
          dsimp only [V, B, W] at h1 h2 ⊢; omega⟩) ∧
    (∀ (r : Fin V) (hdst : arbOff2Root cW L + r.val < W),
      x2 ⟨arbOff2Root cW L + r.val, hdst⟩ =
        w[r.val]'(lt_of_lt_of_le r.isLt (arbVL_le_of_hL hL))) := by
  intro L W V bW B offT x0 xLit x1 x2 thrW rSum degW
  let nInst := arbNInstL cW L
  let Ww : Fin (V * V) → ℕ := fun e => readWordNat w (nInst + e.val * bW) bW
  let adjW := arbAdjOfWord cW w hL
  obtain ⟨hL1_arc, hL1_thr, hL1_r, hL1_ge, hL1_le⟩ := arbL1_eval cW w hV hL
  have hBpos : 0 < B := arbBL_pos cW L
  have hW1 : arbL1End cW L ≤ W := (arbWtot_bounds cW L).2.1
  have hW2 : arbL2End cW L ≤ W := (arbWtot_bounds cW L).2.2.1
  have hdeg_sum : ∀ (u : Fin V) (d : Fin B),
      (∑ src : Fin W, (if src.val < arbOff1T cW L ∧ (src.val / B) / V = u.val ∧ src.val % B = d.val
        then 1 else 0) * (x1 src).toNat) = degW u d := by
    intro u d
    let g : Fin V → Fin W := fun v =>
      ⟨(u.val * V + v.val) * B + d.val, by
        have h1 : (u.val + 1) * V ≤ V * V := Nat.mul_le_mul_right V u.isLt
        rw [Nat.add_mul, one_mul] at h1
        have h2 : (u.val * V + v.val + 1) * B ≤ V * V * B := Nat.mul_le_mul_right B (by omega)
        rw [Nat.add_mul, one_mul] at h2
        dsimp only [arbL1End_eq, arbOff1RLe_eq, arbOff1RGe_eq, arbOff1R_eq, arbOff1T_eq] at hW1
        dsimp only [V, B, W] at hW1 h2 ⊢; omega⟩
    have hginj : Function.Injective g := fun a b h => Fin.ext (by
      have hv := congrArg Fin.val h; dsimp only [g] at hv
      have hdiv := congrArg (· / B) hv
      have ha : ((u.val * V + a.val) * B + d.val) / B = u.val * V + a.val := by
        rw [mul_comm _ B, Nat.mul_add_div hBpos, Nat.div_eq_of_lt d.isLt, add_zero]
      have hb : ((u.val * V + b.val) * B + d.val) / B = u.val * V + b.val := by
        rw [mul_comm _ B, Nat.mul_add_div hBpos, Nat.div_eq_of_lt d.isLt, add_zero]
      rw [ha, hb] at hdiv; omega)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g))]
    · rw [Finset.sum_image (fun a _ b _ h => hginj h)]
      rw [show degW u d = ∑ v : Fin V, if v ≠ u ∧ adjW u v = true ∧
          Ww ⟨u.val * V + v.val, by
            have h1 : (u.val + 1) * V ≤ V * V := Nat.mul_le_mul_right V u.isLt
            rw [Nat.add_mul, one_mul] at h1; omega⟩ =
              d.val then 1 else 0 from Finset.card_filter _ _]
      refine Finset.sum_congr rfl fun v _ => ?_
      have he_lt : u.val * V + v.val < V * V := by
        have h1 : (u.val + 1) * V ≤ V * V := Nat.mul_le_mul_right V u.isLt
        rw [Nat.add_mul, one_mul] at h1; omega
      have hdiv1 : ((u.val * V + v.val) * B + d.val) / B = u.val * V + v.val := by
        rw [mul_comm _ B, Nat.mul_add_div hBpos, Nat.div_eq_of_lt d.isLt, add_zero]
      have hdiv2 : (u.val * V + v.val) / V = u.val := by
        rw [mul_comm u.val V, Nat.mul_add_div hV, Nat.div_eq_of_lt v.isLt, add_zero]
      have hmod2 : (u.val * V + v.val) % V = v.val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt v.isLt]
      have hmod1 : ((u.val * V + v.val) * B + d.val) % B = d.val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt d.isLt]
      have hcond : (g v).val < arbOff1T cW L ∧ ((g v).val / B) / V = u.val ∧
        (g v).val % B = d.val := by
        refine ⟨?_, by dsimp only [g]; rw [hdiv1, hdiv2], by dsimp only [g]; rw [hmod1]⟩
        dsimp only [g]; dsimp only [arbOff1T_eq]
        have h2 : (u.val * V + v.val + 1) * B ≤ V * V * B := Nat.mul_le_mul_right B he_lt
        rw [Nat.add_mul, one_mul] at h2
        dsimp only [V, B] at h2 ⊢; omega
      rw [ite_eq_left hcond, one_mul]
      have hxv : x1 (g v) = decide ((u.val * V + v.val) / V ≠ (u.val * V + v.val) % V ∧
          w[V + (u.val * V + v.val)]'(lt_of_lt_of_le (Nat.add_lt_add_left he_lt V)
            (arbVL_add_sq_le_of_hL hL)) = true ∧
          Ww ⟨u.val * V + v.val, he_lt⟩ = d.val) :=
        hL1_arc ⟨u.val * V + v.val, he_lt⟩ d (g v).isLt
      rw [hxv, hdiv2, hmod2]
      have hne_iff : u.val ≠ v.val ↔ v ≠ u := ⟨fun h heq => h (congrArg Fin.val heq).symm,
        fun h heq => h (Fin.ext heq.symm)⟩
      have hadj : adjW u v = w[V + (u.val * V + v.val)]'(lt_of_lt_of_le
          (Nat.add_lt_add_left he_lt V) (arbVL_add_sq_le_of_hL hL)) := rfl
      by_cases hp : v ≠ u ∧ adjW u v = true ∧ Ww ⟨u.val * V + v.val, he_lt⟩ = d.val
      · simp [hne_iff.mpr hp.1, hp, ← hadj]
      · have hp' : ¬ (u.val ≠ v.val ∧ adjW u v = true ∧ Ww ⟨u.val * V + v.val, he_lt⟩ = d.val) :=
          fun h => hp ⟨hne_iff.mp h.1, h.2⟩
        simp [hp, ← hadj, hp']
    · intro src _ hnot
      by_cases hc : src.val < arbOff1T cW L ∧ (src.val / B) / V = u.val ∧ src.val % B = d.val
      · exfalso; apply hnot
        have he_lt : src.val / B < V * V :=
          Nat.div_lt_of_lt_mul (mul_comm (V * V) B ▸ hc.1)
        refine Finset.mem_image.mpr ⟨⟨(src.val / B) % V, Nat.mod_lt _ hV⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext; dsimp only [g]
        have h1 : (src.val / B) / V * V + (src.val / B) % V = src.val / B := by
          rw [mul_comm]; exact Nat.div_add_mod (src.val / B) V
        have h2 : src.val / B * B + src.val % B = src.val := by
          rw [mul_comm]; exact Nat.div_add_mod src.val B
        rw [← hc.2.1, h1, ← hc.2.2, h2]
      · simp [hc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hdst
    rw [show x2 ⟨d.val, hdst⟩ = xor (arbL2Neg cW L d.val) (decide (arbL2Th cW L d.val ≤
      ∑ src : Fin W, arbL2WW cW L d.val src.val * (x1 src).toNat)) from
      arbL2_eval_apply cW L x1 ⟨d.val, hdst⟩]
    have hd_lt : d.val < arbBL cW L := d.isLt
    have hneg : arbL2Neg cW L d.val = false := by
      dsimp only [arbL2Neg_eq, arbOff2Le_eq, arbOff2Ge_eq]
      simp [show ¬ arbBL cW L + 1 + arbVL cW L * arbBL cW L * arbVL cW L ≤ d.val by omega]
    have hth : arbL2Th cW L d.val = 1 := by dsimp only [arbL2Th_eq]; simp [hd_lt]
    have hww : ∀ src : Fin W, arbL2WW cW L d.val src.val =
        if arbOff1T cW L + d.val ≤ src.val ∧ src.val < arbOff1T cW L + B then 1 else 0 :=
          fun src => by
      dsimp only [arbL2WW_eq]; dsimp only [B]; simp [hd_lt]
    rw [hneg, Bool.false_xor, hth]
    simp_rw [hww]
    rw [sum_ite_one_eq_card]
    refine decide_eq_decide.mpr ?_
    rw [Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
    constructor
    · rintro ⟨src, hsrc⟩
      obtain ⟨_, ⟨h1, h2⟩, hx⟩ := Finset.mem_filter.mp hsrc
      have hlt : src.val - arbOff1T cW L < B := by omega
      have hseq : src = ⟨arbOff1T cW L + (src.val - arbOff1T cW L), by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hseq, show x1 ⟨arbOff1T cW L + (src.val - arbOff1T cW L), by omega⟩ =
        decide (thrW = src.val - arbOff1T cW L) from hL1_thr ⟨src.val - arbOff1T cW L, hlt⟩ _] at hx
      have heq := of_decide_eq_true hx
      omega
    · intro hle
      have hthr_lt : thrW < B := readWordNat_lt w offT bW
      have hsrc_lt : arbOff1T cW L + thrW < W := by
        dsimp only [arbL1End_eq, arbOff1RLe_eq, arbOff1RGe_eq, arbOff1R_eq] at hW1
        dsimp only [B, W] at hW1 hthr_lt ⊢; omega
      refine ⟨⟨arbOff1T cW L + thrW, hsrc_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨by dsimp only; omega, by dsimp only; omega⟩, ?_⟩⟩
      rw [show x1 ⟨arbOff1T cW L + thrW, hsrc_lt⟩ = decide (thrW = thrW) from
        hL1_thr ⟨thrW, hthr_lt⟩ hsrc_lt]; simp
  · intro hdst
    rw [show x2 ⟨B, hdst⟩ = xor (arbL2Neg cW L B) (decide (arbL2Th cW L B ≤
      ∑ src : Fin W, arbL2WW cW L B src.val * (x1 src).toNat)) from
      arbL2_eval_apply cW L x1 ⟨B, hdst⟩]
    have hneg : arbL2Neg cW L B = false := by
      dsimp only [arbL2Neg_eq, arbOff2Le_eq, arbOff2Ge_eq]; dsimp only [B]
      simp [show ¬ arbBL cW L + 1 + arbVL cW L * arbBL cW L * arbVL cW L ≤ arbBL cW L by omega]
    have hth : arbL2Th cW L B = 2 := by dsimp only [arbL2Th_eq]; dsimp only [B]; simp
    have hww : ∀ src : Fin W, arbL2WW cW L B src.val =
        if src.val = arbOff1RGe cW L ∨ src.val = arbOff1RLe cW L then 1 else 0 := fun src => by
      dsimp only [arbL2WW_eq]; dsimp only [B]; simp
    rw [hneg, Bool.false_xor, hth]
    simp_rw [hww]
    have hge_lt : arbOff1RGe cW L < W := by dsimp only [arbL1End_eq, arbOff1RLe_eq] at hW1; omega
    have hle_lt : arbOff1RLe cW L < W := by dsimp only [arbL1End_eq] at hW1; omega
    have hne : arbOff1RGe cW L ≠ arbOff1RLe cW L := by dsimp only [arbOff1RLe_eq]; omega
    rw [sum_two_distinct_nat (s1 := ⟨arbOff1RGe cW L, hge_lt⟩) (s2 := ⟨arbOff1RLe cW L, hle_lt⟩)
      hne x1,
      show x1 ⟨arbOff1RGe cW L, hge_lt⟩ = decide (1 ≤ rSum) from hL1_ge hge_lt,
      show x1 ⟨arbOff1RLe cW L, hle_lt⟩ = decide (rSum ≤ 1) from hL1_le hle_lt]
    by_cases h1 : rSum = 1
    · simp [h1]
    · rcases lt_or_gt_of_ne h1 with h0 | h2
      · simp [show ¬ 1 ≤ rSum by omega, show rSum ≤ 1 by omega, h1]
      · simp [show 1 ≤ rSum by omega, show ¬ rSum ≤ 1 by omega, h1]
  · intro u d k hdst
    set dst := arbOff2Ge cW L + (u.val * B + d.val) * V + k.val
    have hrel_lt : (u.val * B + d.val) * V + k.val < V * B * V := by
      have h1 : u.val * B + d.val + 1 ≤ V * B := by
        have := Nat.mul_le_mul_right B u.isLt; rw [Nat.succ_mul] at this; omega
      have h2 := Nat.mul_le_mul_right V h1
      rw [Nat.add_mul, one_mul] at h2; omega
    have hgeB : ¬ dst < arbBL cW L := by
      unfold dst; dsimp only [arbOff2Ge_eq]; dsimp only [B]; omega
    have hneB : dst ≠ arbBL cW L := by unfold dst; dsimp only [arbOff2Ge_eq]; dsimp only [B]; omega
    have hltLe : dst < arbOff2Le cW L := by
      unfold dst; dsimp only [arbOff2Le_eq]; dsimp only [V, B] at hrel_lt ⊢; omega
    have hltArc : dst < arbOff2Arc cW L := by
      unfold dst; dsimp only [arbOff2Arc_eq, arbOff2Le_eq]; dsimp only [V, B] at hrel_lt ⊢; omega
    have hneg : arbL2Neg cW L dst = false := by
      dsimp only [arbL2Neg_eq]; simp [show ¬ arbOff2Le cW L ≤ dst by omega]
    have hsub : dst - arbOff2Ge cW L = (u.val * B + d.val) * V + k.val := by omega
    have hdivV : (dst - arbOff2Ge cW L) / V = u.val * B + d.val := by
      rw [hsub, mul_comm _ V, Nat.mul_add_div hV, Nat.div_eq_of_lt k.isLt, add_zero]
    have hmodV : (dst - arbOff2Ge cW L) % V = k.val := by
      rw [hsub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt k.isLt]
    have hdivB : (u.val * B + d.val) / B = u.val := by
      rw [mul_comm u.val B, Nat.mul_add_div hBpos, Nat.div_eq_of_lt d.isLt, add_zero]
    have hmodB : (u.val * B + d.val) % B = d.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt d.isLt]
    have hth : arbL2Th cW L dst = k.val := by
      dsimp only [arbL2Th_eq]; dsimp only [V] at hmodV; simp [hgeB, hneB, hltLe, hmodV]
    have hww : ∀ src : Fin W, arbL2WW cW L dst src.val =
        if src.val < arbOff1T cW L ∧ (src.val / B) / V = u.val ∧
          src.val % B = d.val then 1 else 0 :=
      fun src => by
        dsimp only [arbL2WW_eq]; dsimp only [V, B] at hdivV hdivB hmodB ⊢
        simp only [hgeB, hneB, hltArc, hltLe, ↓reduceIte, hdivV, hdivB, hmodB]
    rw [show x2 ⟨dst, hdst⟩ = xor (arbL2Neg cW L dst) (decide (arbL2Th cW L dst ≤
      ∑ src : Fin W, arbL2WW cW L dst src.val * (x1 src).toNat)) from
      arbL2_eval_apply cW L x1 ⟨dst, hdst⟩]
    rw [hneg, Bool.false_xor, hth]
    simp_rw [hww]
    rw [hdeg_sum u d]
  · intro u d k hdst
    set dst := arbOff2Le cW L + (u.val * B + d.val) * V + k.val
    have hrel_lt : (u.val * B + d.val) * V + k.val < V * B * V := by
      have h1 : u.val * B + d.val + 1 ≤ V * B := by
        have := Nat.mul_le_mul_right B u.isLt; rw [Nat.succ_mul] at this; omega
      have h2 := Nat.mul_le_mul_right V h1
      rw [Nat.add_mul, one_mul] at h2; omega
    have hgeB : ¬ dst < arbBL cW L := by
      unfold dst; dsimp only [arbOff2Le_eq, arbOff2Ge_eq]; dsimp only [B]; omega
    have hneB : dst ≠ arbBL cW L := by
      unfold dst; dsimp only [arbOff2Le_eq, arbOff2Ge_eq]; dsimp only [B]; omega
    have hgeLe : ¬ dst < arbOff2Le cW L := by omega
    have hltArc : dst < arbOff2Arc cW L := by
      unfold dst; dsimp only [arbOff2Arc_eq]; dsimp only [V, B] at hrel_lt ⊢; omega
    have hneg : arbL2Neg cW L dst = true := by
      dsimp only [arbL2Neg_eq]; simp [show arbOff2Le cW L ≤ dst by omega, hltArc]
    have hsub : dst - arbOff2Le cW L = (u.val * B + d.val) * V + k.val := by omega
    have hdivV : (dst - arbOff2Le cW L) / V = u.val * B + d.val := by
      rw [hsub, mul_comm _ V, Nat.mul_add_div hV, Nat.div_eq_of_lt k.isLt, add_zero]
    have hmodV : (dst - arbOff2Le cW L) % V = k.val := by
      rw [hsub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt k.isLt]
    have hdivB : (u.val * B + d.val) / B = u.val := by
      rw [mul_comm u.val B, Nat.mul_add_div hBpos, Nat.div_eq_of_lt d.isLt, add_zero]
    have hmodB : (u.val * B + d.val) % B = d.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt d.isLt]
    have hth : arbL2Th cW L dst = k.val + 1 := by
      dsimp only [arbL2Th_eq]; dsimp only [V] at hmodV; simp [hgeB, hneB, hgeLe, hltArc, hmodV]
    have hww : ∀ src : Fin W, arbL2WW cW L dst src.val =
        if src.val < arbOff1T cW L ∧ (src.val / B) / V = u.val ∧
          src.val % B = d.val then 1 else 0 :=
      fun src => by
        dsimp only [arbL2WW_eq]; dsimp only [V, B] at hdivV hdivB hmodB ⊢
        simp only [hgeB, hneB, hltArc, hgeLe, ↓reduceIte, hdivV, hdivB, hmodB]
    rw [show x2 ⟨dst, hdst⟩ = xor (arbL2Neg cW L dst) (decide (arbL2Th cW L dst ≤
      ∑ src : Fin W, arbL2WW cW L dst src.val * (x1 src).toNat)) from
      arbL2_eval_apply cW L x1 ⟨dst, hdst⟩]
    rw [hneg, Bool.true_xor, hth]
    simp_rw [hww]
    rw [hdeg_sum u d]
    by_cases hle : degW u d ≤ k.val
    · simp [hle, show ¬ k.val + 1 ≤ degW u d by omega]
    · simp [hle, show k.val + 1 ≤ degW u d by omega]
  · intro e d hdst
    set dst := arbOff2Arc cW L + (e.val * B + d.val)
    have hed_lt : e.val * B + d.val < V * V * B := by
      have h1 := Nat.mul_le_mul_right B e.isLt; rw [Nat.succ_mul] at h1; omega
    have hgeB : ¬ dst < arbBL cW L := by
      unfold dst; dsimp only [arbOff2Arc_eq, arbOff2Le_eq, arbOff2Ge_eq]; dsimp only [B]; omega
    have hneB : dst ≠ arbBL cW L := by
      unfold dst; dsimp only [arbOff2Arc_eq, arbOff2Le_eq, arbOff2Ge_eq]; dsimp only [B]; omega
    have hgeArc : ¬ dst < arbOff2Arc cW L := by omega
    have hltRoot : dst < arbOff2Root cW L := by
      unfold dst; dsimp only [arbOff2Root_eq]; dsimp only [V, B] at hed_lt ⊢; omega
    have hneg : arbL2Neg cW L dst = false := by dsimp only [arbL2Neg_eq]; simp [hgeArc]
    have hth : arbL2Th cW L dst = 1 := by
      dsimp only [arbL2Th_eq]; simp [hgeB, hneB,
        show ¬ dst < arbOff2Le cW L by dsimp only [arbOff2Arc_eq] at hgeArc; omega, hgeArc]
    have hww : ∀ src : Fin W, arbL2WW cW L dst src.val =
        if src.val = e.val * B + d.val then 1 else 0 := fun src => by
      dsimp only [arbL2WW_eq]; simp [hgeB, hneB, hgeArc, hltRoot, dst]
    rw [show x2 ⟨dst, hdst⟩ = xor (arbL2Neg cW L dst) (decide (arbL2Th cW L dst ≤
      ∑ src : Fin W, arbL2WW cW L dst src.val * (x1 src).toNat)) from
      arbL2_eval_apply cW L x1 ⟨dst, hdst⟩]
    rw [hneg, Bool.false_xor, hth]
    simp_rw [hww]
    have hs_lt : e.val * B + d.val < W := by
      dsimp only [arbL1End_eq, arbOff1RLe_eq, arbOff1RGe_eq, arbOff1R_eq, arbOff1T_eq] at hW1
      dsimp only [V, B, W] at hW1 hed_lt ⊢; omega
    rw [sum_eq_single_nat ⟨e.val * B + d.val, hs_lt⟩ x1]
    cases x1 ⟨e.val * B + d.val, hs_lt⟩ <;> rfl
  · intro r hdst
    set dst := arbOff2Root cW L + r.val
    have hgeB : ¬ dst < arbBL cW L := by
      unfold dst; dsimp only [arbOff2Root_eq, arbOff2Arc_eq, arbOff2Le_eq, arbOff2Ge_eq]; omega
    have hneB : dst ≠ arbBL cW L := by
      unfold dst; dsimp only [arbOff2Root_eq, arbOff2Arc_eq, arbOff2Le_eq, arbOff2Ge_eq]; omega
    have hgeArc : ¬ dst < arbOff2Arc cW L := by unfold dst; dsimp only [arbOff2Root_eq]; omega
    have hgeRoot : ¬ dst < arbOff2Root cW L := by omega
    have hltEnd : dst < arbL2End cW L := by
      unfold dst; dsimp only [arbL2End_eq]; have hr := r.isLt; dsimp only [V] at hr; omega
    have hneg : arbL2Neg cW L dst = false := by dsimp only [arbL2Neg_eq]; simp [hgeArc]
    have hth : arbL2Th cW L dst = 1 := by
      dsimp only [arbL2Th_eq]; simp [hgeB, hneB,
        show ¬ dst < arbOff2Le cW L by dsimp only [arbOff2Arc_eq] at hgeArc; omega, hgeArc]
    have hww : ∀ src : Fin W, arbL2WW cW L dst src.val =
        if src.val = arbOff1R cW L + r.val then 1 else 0 := fun src => by
      dsimp only [arbL2WW_eq]; simp [hgeB, hneB, hgeArc, hgeRoot, hltEnd, dst]
    rw [show x2 ⟨dst, hdst⟩ = xor (arbL2Neg cW L dst) (decide (arbL2Th cW L dst ≤
      ∑ src : Fin W, arbL2WW cW L dst src.val * (x1 src).toNat)) from
      arbL2_eval_apply cW L x1 ⟨dst, hdst⟩]
    rw [hneg, Bool.false_xor, hth]
    simp_rw [hww]
    have hs_lt : arbOff1R cW L + r.val < W := by
      dsimp only [arbL1End_eq, arbOff1RLe_eq, arbOff1RGe_eq] at hW1
      have hr := r.isLt; dsimp only [V, W] at hW1 hr ⊢; omega
    rw [sum_eq_single_nat ⟨arbOff1R cW L + r.val, hs_lt⟩ x1,
      show x1 ⟨arbOff1R cW L + r.val, hs_lt⟩ =
        w[r.val]'(lt_of_lt_of_le r.isLt (arbVL_le_of_hL hL)) from hL1_r r hs_lt]
    cases w[r.val]'(lt_of_lt_of_le r.isLt (arbVL_le_of_hL hL)) <;> rfl

theorem arbL3_eval (cW : ℕ) (w : List Bool)
    (hV : 1 ≤ arbVL cW w.length) (hL : w.length = arbQueryLen cW (arbVL cW w.length)) :
    let L := w.length
    let W := arbWtot cW L
    let V := arbVL cW L
    let s := arbSL cW L
    let bW := arbBWL cW L
    let B := arbBL cW L
    let nInst := arbNInstL cW L
    let x0 : Fin W → Bool := fun i => if h : i.val < L then w[i.val]'h else false
    let xLit := ((litExpandUniform (arbWtot cW) (budget_arbWtot cW)).block L).eval x0
    let x1 := ((arbL1Uniform cW).block L).eval xLit
    let x2 := ((arbL2Uniform cW).block L).eval x1
    let x3 := ((arbL3Uniform cW).block L).eval x2
    let Ww : Fin (V * V) → ℕ := fun e => readWordNat w (nInst + e.val * bW) bW
    let adjW := arbAdjOfWord cW w hL
    let degW := arbDegOfWord cW w hL
    (∀ (i : Fin (B + 1)) (hdst : i.val < W), x3 ⟨i.val, hdst⟩ = x2 ⟨i.val, hdst⟩) ∧
    (2 ≤ V →
      (∀ (r : Fin V) (i j : Fin s) (d : Fin B), i ≠ j →
        ∀ (hdst : arbOff3Off cW L + (((r.val * s + i.val) * s + j.val) * B + d.val) < W),
        let u := skipRoot r i
        let v := skipRoot r j
        x3 ⟨arbOff3Off cW L + (((r.val * s + i.val) * s + j.val) * B + d.val), hdst⟩ =
          decide (w[r.val]'(lt_of_lt_of_le r.isLt (arbVL_le_of_hL hL)) = true ∧
            adjW u v = true ∧
            Ww ⟨u.val * V + v.val, by
              have h1 : (u.val + 1) * V ≤ V * V := Nat.mul_le_mul_right V u.isLt
              rw [Nat.add_mul, one_mul] at h1; omega⟩ = d.val)) ∧
      (∀ (r : Fin V) (i : Fin s) (d : Fin B) (k : Fin V)
        (hdst : arbOff3Diag cW L + (((r.val * s + i.val) * B + d.val) * V + k.val) < W),
        x3 ⟨arbOff3Diag cW L + (((r.val * s + i.val) * B + d.val) * V + k.val), hdst⟩ =
          decide (w[r.val]'(lt_of_lt_of_le r.isLt (arbVL_le_of_hL hL)) = true ∧
            degW (skipRoot r i) d = k.val))) := by
  intro L W V s bW B nInst x0 xLit x1 x2 x3 Ww adjW degW
  obtain ⟨hL1_arc, _, _, _, _⟩ := arbL1_eval cW w hV hL
  obtain ⟨_, _, hL2_ge, hL2_le, hL2_arc, hL2_root⟩ := arbL2_eval cW w hV hL
  have hBpos : 0 < B := arbBL_pos cW L
  have hW2 : arbL2End cW L ≤ W := (arbWtot_bounds cW L).2.2.1
  refine ⟨?_, ?_⟩
  · intro i hdst
    change xor false (decide (arbL3Th cW L i.val ≤
      ∑ src : Fin W, arbL3WW cW L i.val src.val * (x2 src).toNat)) = _
    have hlt : i.val < arbOff3Off cW L := i.isLt
    have hth : arbL3Th cW L i.val = 1 := by dsimp only [arbL3Th_eq]; simp [hlt]
    have hww : ∀ src : Fin W, arbL3WW cW L i.val src.val = if src.val = i.val then 1 else 0 :=
      fun src => by dsimp only [arbL3WW_eq]; simp [hlt]
    rw [Bool.false_xor, hth]
    simp_rw [hww]
    rw [sum_eq_single_nat ⟨i.val, hdst⟩ x2]
    cases x2 ⟨i.val, hdst⟩ <;> rfl
  · intro hV2
    have hV2' : 2 ≤ arbVL cW L := hV2
    have hspos : 0 < s := by unfold s; dsimp only [arbSL_eq]; dsimp only [V] at hV2; omega
    refine ⟨?_, ?_⟩
    · intro r i j d hij hdst u v
      set rel := ((r.val * s + i.val) * s + j.val) * B + d.val
      set dst := arbOff3Off cW L + rel
      have hi_lt : i.val < s := i.isLt
      have hj_lt : j.val < s := j.isLt
      have hrel_lt : rel < V * s * s * B := by
        have h1 : r.val * s + i.val + 1 ≤ V * s := by
          have := Nat.mul_le_mul_right s r.isLt; rw [Nat.succ_mul] at this; omega
        have h2 : (r.val * s + i.val) * s + j.val + 1 ≤ V * s * s := by
          have := Nat.mul_le_mul_right s h1; rw [Nat.add_mul, one_mul] at this; omega
        have h3 := Nat.mul_le_mul_right B h2; rw [Nat.add_mul, one_mul] at h3; omega
      have hgeOff : ¬ dst < arbOff3Off cW L := by omega
      have hltDiag : dst < arbOff3Diag cW L := by
        unfold dst; dsimp only [arbOff3Diag_eq]; dsimp only [V, s, B] at hrel_lt ⊢; omega
      have hsub : dst - arbOff3Off cW L = rel := by omega
      have hmodB : rel % B = d.val := by
        unfold rel; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt d.isLt]
      have hdivB : rel / B = (r.val * s + i.val) * s + j.val := by
        unfold rel; rw [mul_comm _ B, Nat.mul_add_div hBpos, Nat.div_eq_of_lt d.isLt, add_zero]
      have hmodS1 : ((r.val * s + i.val) * s + j.val) % s = j.val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj_lt]
      have hdivS1 : ((r.val * s + i.val) * s + j.val) / s = r.val * s + i.val := by
        rw [mul_comm _ s, Nat.mul_add_div hspos, Nat.div_eq_of_lt hj_lt, add_zero]
      have hmodS2 : (r.val * s + i.val) % s = i.val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi_lt]
      have hdivS2 : (r.val * s + i.val) / s = r.val := by
        rw [mul_comm r.val s, Nat.mul_add_div hspos, Nat.div_eq_of_lt hi_lt, add_zero]
      have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hth : arbL3Th cW L dst = 2 := by
        dsimp only [arbL3Th_eq]; dsimp only [V, s, B] at hdivB hdivS1 hmodS1 hmodS2 ⊢
        simp [hgeOff, hV2', hltDiag, hsub, hdivB, hdivS1, hmodS1, hmodS2, hij']
      have hu_val : (if i.val < r.val then i.val else i.val + 1) = u.val := rfl
      have hv_val : (if j.val < r.val then j.val else j.val + 1) = v.val := rfl
      have hww : ∀ src : Fin W, arbL3WW cW L dst src.val =
          if src.val = arbOff2Root cW L + r.val ∨
              src.val = arbOff2Arc cW L + (u.val * V + v.val) * B + d.val then 1 else 0 :=
        fun src => by
          dsimp only [arbL3WW_eq]
          dsimp only [V, s, B] at hmodB hdivB hmodS1 hdivS1 hmodS2 hdivS2 ⊢
          simp only [hgeOff, hV2', hltDiag, ↓reduceIte, hsub, hmodB, hdivB, hmodS1, hdivS1,
            hmodS2, hdivS2, hij', ne_eq, not_false_eq_true, hu_val, hv_val]
      rw [show x3 ⟨dst, hdst⟩ = xor false (decide (arbL3Th cW L dst ≤
        ∑ src : Fin W, arbL3WW cW L dst src.val * (x2 src).toNat)) from
        arbL3_eval_apply cW L x2 ⟨dst, hdst⟩]
      rw [Bool.false_xor, hth]
      simp_rw [hww]
      have he_lt : u.val * V + v.val < V * V := by
        have h1 := Nat.mul_le_mul_right V u.isLt; rw [Nat.succ_mul] at h1; omega
      have hs1_lt : arbOff2Root cW L + r.val < W := by
        dsimp only [arbL2End_eq] at hW2; have hr := r.isLt; dsimp only [V, W] at hW2 hr ⊢; omega
      have hs2_lt : arbOff2Arc cW L + ((u.val * V + v.val) * B + d.val) < W := by
        have h1 : (u.val * V + v.val + 1) * B ≤ V * V * B := Nat.mul_le_mul_right B he_lt
        rw [Nat.add_mul, one_mul] at h1
        dsimp only [arbL2End_eq, arbOff2Root_eq] at hW2; dsimp only [V, B, W] at hW2 h1 ⊢; omega
      have hne_src : arbOff2Root cW L + r.val ≠
        arbOff2Arc cW L + (u.val * V + v.val) * B + d.val := by
        have h1 : (u.val * V + v.val + 1) * B ≤ V * V * B := Nat.mul_le_mul_right B he_lt
        rw [Nat.add_mul, one_mul] at h1; dsimp only [arbOff2Root_eq]
        dsimp only [V, B] at h1 ⊢; omega
      rw [sum_two_distinct_nat (s1 := ⟨arbOff2Root cW L + r.val, hs1_lt⟩)
        (s2 := ⟨arbOff2Arc cW L + (u.val * V + v.val) * B + d.val, by omega⟩) hne_src x2]
      rw [show x2 ⟨arbOff2Root cW L + r.val, hs1_lt⟩ =
        w[r.val]'(lt_of_lt_of_le r.isLt (arbVL_le_of_hL hL)) from hL2_root r hs1_lt]
      have h2eq : (⟨arbOff2Arc cW L + (u.val * V + v.val) * B + d.val, by omega⟩ : Fin W) =
          ⟨arbOff2Arc cW L + ((u.val * V + v.val) * B + d.val), hs2_lt⟩ :=
        Fin.ext (by dsimp only; omega)
      have harc_eq : x2 ⟨arbOff2Arc cW L + ((u.val * V + v.val) * B + d.val), hs2_lt⟩ =
          decide ((u.val * V + v.val) / V ≠ (u.val * V + v.val) % V ∧
            w[V + (u.val * V + v.val)]'(lt_of_lt_of_le (Nat.add_lt_add_left he_lt V)
              (arbVL_add_sq_le_of_hL hL)) = true ∧
            Ww ⟨u.val * V + v.val, he_lt⟩ = d.val) :=
        (hL2_arc ⟨u.val * V + v.val, he_lt⟩ d hs2_lt).trans (hL1_arc ⟨u.val * V + v.val, he_lt⟩ d _)
      rw [h2eq, harc_eq]
      have hdivU : (u.val * V + v.val) / V = u.val := by
        rw [mul_comm u.val V, Nat.mul_add_div hV, Nat.div_eq_of_lt v.isLt, add_zero]
      have hmodV' : (u.val * V + v.val) % V = v.val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt v.isLt]
      have huv_ne : u.val ≠ v.val := by
        intro h; exact hij ((skipRootEquiv r).injective (Subtype.ext (Fin.ext h)))
      rw [hdivU, hmodV']
      change decide (2 ≤ (w[r.val]'(lt_of_lt_of_le r.isLt (arbVL_le_of_hL hL))).toNat +
        (decide (u.val ≠ v.val ∧ adjW u v = true ∧
          Ww ⟨u.val * V + v.val, he_lt⟩ = d.val)).toNat) = _
      cases w[r.val]'(lt_of_lt_of_le r.isLt (arbVL_le_of_hL hL)) <;>
        by_cases ha : adjW u v = true <;>
        by_cases hwe : Ww ⟨u.val * V + v.val, he_lt⟩ = d.val <;>
        simp [ha, hwe, huv_ne]
    · intro r i d k hdst
      set rel := ((r.val * s + i.val) * B + d.val) * V + k.val
      set dst := arbOff3Diag cW L + rel
      have hi_lt : i.val < s := i.isLt
      have hrel_lt : rel < V * s * B * V := by
        have h1 : r.val * s + i.val + 1 ≤ V * s := by
          have := Nat.mul_le_mul_right s r.isLt; rw [Nat.succ_mul] at this; omega
        have h2 : (r.val * s + i.val) * B + d.val + 1 ≤ V * s * B := by
          have := Nat.mul_le_mul_right B h1; rw [Nat.add_mul, one_mul] at this; omega
        have h3 := Nat.mul_le_mul_right V h2; rw [Nat.add_mul, one_mul] at h3; omega
      have hgeOff : ¬ dst < arbOff3Off cW L := by unfold dst; dsimp only [arbOff3Diag_eq]; omega
      have hgeDiag : ¬ dst < arbOff3Diag cW L := by omega
      have hltEnd : dst < arbL3End cW L := by
        unfold dst; dsimp only [arbL3End_eq]; dsimp only [V, s, B] at hrel_lt ⊢; omega
      have hsub : dst - arbOff3Diag cW L = rel := by omega
      have hmodV : rel % V = k.val := by
        unfold rel; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt k.isLt]
      have hdivV : rel / V = (r.val * s + i.val) * B + d.val := by
        unfold rel; rw [mul_comm _ V, Nat.mul_add_div hV, Nat.div_eq_of_lt k.isLt, add_zero]
      have hmodB : ((r.val * s + i.val) * B + d.val) % B = d.val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt d.isLt]
      have hdivB : ((r.val * s + i.val) * B + d.val) / B = r.val * s + i.val := by
        rw [mul_comm _ B, Nat.mul_add_div hBpos, Nat.div_eq_of_lt d.isLt, add_zero]
      have hmodS : (r.val * s + i.val) % s = i.val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi_lt]
      have hdivS : (r.val * s + i.val) / s = r.val := by
        rw [mul_comm r.val s, Nat.mul_add_div hspos, Nat.div_eq_of_lt hi_lt, add_zero]
      have hth : arbL3Th cW L dst = 3 := by
        dsimp only [arbL3Th_eq]; simp [hgeOff, hV2', hgeDiag, hltEnd]
      set u := skipRoot r i
      have hu_val : (if i.val < r.val then i.val else i.val + 1) = u.val := rfl
      have hww : ∀ src : Fin W, arbL3WW cW L dst src.val =
          if src.val = arbOff2Root cW L + r.val ∨
              src.val = arbOff2Ge cW L + (u.val * B + d.val) * V + k.val ∨
              src.val = arbOff2Le cW L + (u.val * B + d.val) * V + k.val then 1 else 0 :=
        fun src => by
          dsimp only [arbL3WW_eq]
          dsimp only [V, s, B] at hmodV hdivV hmodB hdivB hmodS hdivS ⊢
          simp only [hgeOff, hV2', hgeDiag, hltEnd, ↓reduceIte, hsub, hmodV, hdivV, hmodB, hdivB,
            hmodS, hdivS, hu_val, Nat.add_assoc]
      rw [show x3 ⟨dst, hdst⟩ = xor false (decide (arbL3Th cW L dst ≤
        ∑ src : Fin W, arbL3WW cW L dst src.val * (x2 src).toNat)) from
        arbL3_eval_apply cW L x2 ⟨dst, hdst⟩]
      rw [Bool.false_xor, hth]
      simp_rw [hww]
      have hidx_lt : (u.val * B + d.val) * V + k.val < V * B * V := by
        have h1 : u.val * B + d.val + 1 ≤ V * B := by
          have := Nat.mul_le_mul_right B u.isLt; rw [Nat.succ_mul] at this; omega
        have h2 := Nat.mul_le_mul_right V h1; rw [Nat.add_mul, one_mul] at h2; omega
      have hs1_lt : arbOff2Root cW L + r.val < W := by
        dsimp only [arbL2End_eq] at hW2; have hr := r.isLt; dsimp only [V, W] at hW2 hr ⊢; omega
      have hs2_lt : arbOff2Ge cW L + (u.val * B + d.val) * V + k.val < W := by
        dsimp only [arbL2End_eq, arbOff2Root_eq, arbOff2Arc_eq, arbOff2Le_eq] at hW2
        dsimp only [V, B, W] at hW2 hidx_lt ⊢; omega
      have hs3_lt : arbOff2Le cW L + (u.val * B + d.val) * V + k.val < W := by
        dsimp only [arbL2End_eq, arbOff2Root_eq, arbOff2Arc_eq] at hW2
        dsimp only [V, B, W] at hW2 hidx_lt ⊢; omega
      have h12 : arbOff2Root cW L + r.val ≠ arbOff2Ge cW L + (u.val * B + d.val) * V + k.val := by
        dsimp only [arbOff2Root_eq, arbOff2Arc_eq, arbOff2Le_eq]; dsimp only [V,
          B] at hidx_lt ⊢; omega
      have h13 : arbOff2Root cW L + r.val ≠ arbOff2Le cW L + (u.val * B + d.val) * V + k.val := by
        dsimp only [arbOff2Root_eq, arbOff2Arc_eq]; dsimp only [V, B] at hidx_lt ⊢; omega
      have h23 : arbOff2Ge cW L + (u.val * B + d.val) * V + k.val ≠
          arbOff2Le cW L + (u.val * B + d.val) * V + k.val := by
        dsimp only [arbOff2Le_eq]; dsimp only [V, B] at hidx_lt ⊢; omega
      rw [sum_three_distinct_nat (s1 := ⟨arbOff2Root cW L + r.val, hs1_lt⟩)
        (s2 := ⟨arbOff2Ge cW L + (u.val * B + d.val) * V + k.val, hs2_lt⟩)
        (s3 := ⟨arbOff2Le cW L + (u.val * B + d.val) * V + k.val, hs3_lt⟩) h12 h13 h23 x2]
      rw [show x2 ⟨arbOff2Root cW L + r.val, hs1_lt⟩ =
            w[r.val]'(lt_of_lt_of_le r.isLt (arbVL_le_of_hL hL)) from hL2_root r hs1_lt,
          show x2 ⟨arbOff2Ge cW L + (u.val * B + d.val) * V + k.val, hs2_lt⟩ =
            decide (k.val ≤ degW u d) from hL2_ge u d k hs2_lt,
          show x2 ⟨arbOff2Le cW L + (u.val * B + d.val) * V + k.val, hs3_lt⟩ =
            decide (degW u d ≤ k.val) from hL2_le u d k hs3_lt]
      cases hw : w[r.val]'(lt_of_lt_of_le r.isLt (arbVL_le_of_hL hL)) <;>
        by_cases hke : degW u d = k.val
      · simp [hke]
      · cases decide (k.val ≤ degW u d) <;> cases decide (degW u d ≤ k.val) <;> simp [hke]
      · simp [hke]
      · rcases lt_or_gt_of_ne hke with hlt | hgt
        · simp [hke, show ¬ k.val ≤ degW u d by omega, show degW u d ≤ k.val by omega]
        · simp [hke, show k.val ≤ degW u d by omega, show ¬ degW u d ≤ k.val by omega]

theorem arbL4_eval (cW : ℕ) (w : List Bool)
    (hV : 1 ≤ arbVL cW w.length) (hL : w.length = arbQueryLen cW (arbVL cW w.length)) :
    let L := w.length
    let W := arbWtot cW L
    let V := arbVL cW L
    let s := arbSL cW L
    let bW := arbBWL cW L
    let B := arbBL cW L
    let D := arbDL cW L
    let nInst := arbNInstL cW L
    let x0 : Fin W → Bool := fun i => if h : i.val < L then w[i.val]'h else false
    let xLit := ((litExpandUniform (arbWtot cW) (budget_arbWtot cW)).block L).eval x0
    let x1 := ((arbL1Uniform cW).block L).eval xLit
    let x2 := ((arbL2Uniform cW).block L).eval x1
    let x3 := ((arbL3Uniform cW).block L).eval x2
    let x4 := ((arbL4Uniform cW).block L).eval x3
    let Ww : Fin (V * V) → ℕ := fun e => readWordNat w (nInst + e.val * bW) bW
    let adjW := arbAdjOfWord cW w hL
    (∀ (i : Fin (B + 1)) (hdst : i.val < W), x4 ⟨i.val, hdst⟩ = x2 ⟨i.val, hdst⟩) ∧
    (∀ (hV2 : 2 ≤ V) (r0 : Fin V),
      (∀ r : Fin V, w[r.val]'(lt_of_lt_of_le r.isLt (arbVL_le_of_hL hL)) = true ↔ r = r0) →
      ∀ (p : ℕ) (hp_le : p ≤ arbPmaxL cW L) (hp : p.Prime),
        EncodesPolyMat (D := D) (arbPolyMat (ZMod p) adjW Ww r0)
          (fun wi : Fin (berkDetWidth p s D) =>
            x4 ⟨B + 1 + p * arbCopyWL cW L + wi.val, by
              have hPB := (arbWtot_bounds cW L).2.2.2.2.1
              have hle := berkDetWidth_mono_p (s := s) (D := D)
                (hp_le.trans (le_max_left (arbPmaxL cW L) 2))
              have hw : wi.val < arbCopyWL cW L := lt_of_lt_of_le wi.isLt hle
              have h1 := LayeredBlock.mul_add_lt_mul (K := arbPmaxL cW L + 1)
                (W := arbCopyWL cW L) (Nat.lt_succ_of_le hp_le) hw
              dsimp only [arbPBWL_eq, parBerkWidth_eq] at hPB
              change B + 1 + p * arbCopyWL cW L + wi.val < W
              dsimp only [W, B] at hPB ⊢; dsimp only [arbCopyWL_eq] at h1 ⊢; omega⟩)) := by
  intro L W V s bW B D nInst x0 xLit x1 x2 x3 x4 Ww adjW
  obtain ⟨hL3_carry, hL3_main⟩ := arbL3_eval cW w hV hL
  have hBpos : 0 < B := arbBL_pos cW L
  have hD1 : D + 1 = B := arbDL_add_one cW L
  have hW3 : arbL3End cW L ≤ W := (arbWtot_bounds cW L).2.2.2.1
  have hPB : arbPBWL cW L ≤ W := (arbWtot_bounds cW L).2.2.2.2.1
  refine ⟨?_, ?_⟩
  · intro i hdst
    change xor (arbL4Neg cW L i.val) (decide (1 ≤
      ∑ src : Fin W, arbL4WW cW L i.val src.val * (x3 src).toNat)) = _
    have hlt : i.val < arbBL cW L + 1 := i.isLt
    have hneg : arbL4Neg cW L i.val = false := by
      dsimp only [arbL4Neg_eq]; simp [show ¬ arbBL cW L + 1 ≤ i.val by omega]
    have hww : ∀ src : Fin W, arbL4WW cW L i.val src.val = if src.val = i.val then 1 else 0 :=
      fun src => by dsimp only [arbL4WW_eq]; simp [hlt]
    rw [hneg, Bool.false_xor]
    simp_rw [hww]
    rw [sum_eq_single_nat ⟨i.val, hdst⟩ x3,
      show x3 ⟨i.val, hdst⟩ = x2 ⟨i.val, hdst⟩ from hL3_carry i hdst]
    cases x2 ⟨i.val, hdst⟩ <;> rfl
  · intro hV2 r0 hr0 p hp_le hp
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    have hV2' : 2 ≤ arbVL cW L := hV2
    have hspos : 0 < s := by unfold s; dsimp only [arbSL_eq]; dsimp only [V] at hV2; omega
    have hp_pos : 0 < p := hp.pos
    have hp_two : 2 ≤ p := hp.two_le
    obtain ⟨hL3_off, hL3_diag⟩ := hL3_main hV2
    intro i j d c hwi
    have hi_lt : i.val < s := i.isLt
    have hj_lt : j.val < s := j.isLt
    set wi := polyMatWire s D p i.val j.val d.val c.val
    set dst := B + 1 + p * arbCopyWL cW L + wi
    have hwi_lt_copy : wi < arbCopyWL cW L :=
      lt_of_lt_of_le hwi (berkDetWidth_mono_p (hp_le.trans (le_max_left (arbPmaxL cW L) 2)))
    have hdB : d.val < B := hD1 ▸ d.isLt
    have hwi_eq : wi = ((i.val * s + j.val) * B + d.val) * p + c.val := by
      unfold wi; dsimp only [polyMatWire_eq]
      exact congrArg (fun t => ((i.val * s + j.val) * t + d.val) * p + c.val) hD1
    have hwi_lt_lim : wi < s * s * B * p := by
      rw [hwi_eq]
      have h1 : i.val * s + j.val + 1 ≤ s * s := by
        have := Nat.mul_le_mul_right s hi_lt; rw [Nat.succ_mul] at this; omega
      have h2 : (i.val * s + j.val) * B + d.val + 1 ≤ s * s * B := by
        have := Nat.mul_le_mul_right B h1; rw [Nat.add_mul, one_mul] at this; omega
      have h3 := Nat.mul_le_mul_right p h2; rw [Nat.add_mul, one_mul] at h3; omega
    have hdst_lt_pb : dst < arbPBWL cW L := by
      unfold dst; dsimp only [arbPBWL_eq, parBerkWidth_eq]
      have h1 := LayeredBlock.mul_add_lt_mul (K := arbPmaxL cW L + 1) (W := arbCopyWL cW L)
        (Nat.lt_succ_of_le hp_le) hwi_lt_copy
      dsimp only [B] at ⊢; dsimp only [arbCopyWL_eq] at h1 ⊢; omega
    have hgeB1 : arbBL cW L + 1 ≤ dst := by unfold dst; dsimp only [B]; omega
    have hsub : dst - (arbBL cW L + 1) = p * arbCopyWL cW L + wi := by
      unfold dst; dsimp only [B]; omega
    have hdivCW : (dst - (arbBL cW L + 1)) / arbCopyWL cW L = p := by
      rw [hsub, mul_comm p, Nat.mul_add_div (arbCopyWL_pos cW L),
        Nat.div_eq_of_lt hwi_lt_copy, add_zero]
    have hmodCW : (dst - (arbBL cW L + 1)) % arbCopyWL cW L = wi := by
      rw [hsub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hwi_lt_copy]
    have hep : effPrime p = p := effPrime_of_prime hp
    have hmodP : wi % p = c.val := by
      rw [hwi_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c.isLt]
    have hdivP : wi / p = (i.val * s + j.val) * B + d.val := by
      rw [hwi_eq, mul_comm _ p, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt c.isLt, add_zero]
    have hmodB : ((i.val * s + j.val) * B + d.val) % B = d.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hdB]
    have hdivB : ((i.val * s + j.val) * B + d.val) / B = i.val * s + j.val := by
      rw [mul_comm _ B, Nat.mul_add_div hBpos, Nat.div_eq_of_lt hdB, add_zero]
    have hdivS : (i.val * s + j.val) / s = i.val := by
      rw [mul_comm i.val s, Nat.mul_add_div hspos, Nat.div_eq_of_lt hj_lt, add_zero]
    have hmodS : (i.val * s + j.val) % s = j.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj_lt]
    have hdst_lt_W : dst < W := lt_of_lt_of_le hdst_lt_pb hPB
    dsimp only
    rw [show x4 ⟨B + 1 + p * arbCopyWL cW L + polyMatWire (V - 1) D p i.val j.val d.val c.val, _⟩ =
        x4 ⟨dst, hdst_lt_W⟩ from congrArg x4 (Fin.ext rfl),
      show x4 ⟨dst, hdst_lt_W⟩ = xor (arbL4Neg cW L dst) (decide (1 ≤
        ∑ src : Fin W, arbL4WW cW L dst src.val * (x3 src).toNat)) from
        arbL4_eval_apply cW L x3 ⟨dst, hdst_lt_W⟩]
    rw [arbPolyMat_coeff (ZMod p) adjW Ww r0 i j d.val]
    by_cases hij : i = j
    · subst hij
      have hneg : arbL4Neg cW L dst = false := by
        dsimp only [arbL4Neg_eq]
        dsimp only [s, B] at hwi_lt_lim hdivP hdivB hdivS hmodS ⊢
        simp only [hgeB1, hV2', hdst_lt_pb, and_self, ↓reduceIte, hdivCW, hmodCW, hep, hwi_lt_lim,
          hmodP, hdivP, hdivB, hdivS, hmodS, ne_eq, not_true_eq_false, false_and, decide_false]
      have hww : ∀ src : Fin W, arbL4WW cW L dst src.val =
          if arbOff3Diag cW L ≤ src.val ∧ src.val < arbL3End cW L then
            let srel := src.val - arbOff3Diag cW L
            if ((srel / V) / B) % s = i.val ∧ (srel / V) % B = d.val ∧ (srel % V) % p = c.val
            then 1 else 0
          else 0 := fun src => by
        dsimp only [arbL4WW_eq]
        dsimp only [V, s, B] at hwi_lt_lim hdivP hmodB hdivB hdivS hmodS ⊢
        simp only [show ¬ dst < arbBL cW L + 1 by omega, hV2', hdst_lt_pb, and_self, ↓reduceIte,
          hdivCW, hmodCW, hep, hwi_lt_lim, hmodP, hdivP, hmodB, hdivB, hdivS, hmodS]
      rw [hneg, Bool.false_xor]
      simp_rw [hww]
      have hdeg_lt : (Finset.univ.filter fun v : Fin V => v ≠ skipRoot r0 i ∧
          adjW (skipRoot r0 i) v = true ∧
          Ww ⟨(skipRoot r0 i).val * V + v.val, by
            have h1 := Nat.mul_le_mul_right V (skipRoot r0 i).isLt
            rw [Nat.succ_mul] at h1; omega⟩ = d.val).card < V := by
        have hsub : (Finset.univ.filter fun v : Fin V => v ≠ skipRoot r0 i ∧
            adjW (skipRoot r0 i) v = true ∧
            Ww ⟨(skipRoot r0 i).val * V + v.val, by
              have h1 := Nat.mul_le_mul_right V (skipRoot r0 i).isLt
              rw [Nat.succ_mul] at h1; omega⟩ =
                d.val) ⊆ Finset.univ.erase (skipRoot r0 i) := by
          intro v hv; exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hv).2.1, Finset.mem_univ v⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc
        omega
      set k0 := (Finset.univ.filter fun v : Fin V => v ≠ skipRoot r0 i ∧
        adjW (skipRoot r0 i) v = true ∧
        Ww ⟨(skipRoot r0 i).val * V + v.val, by
          have h1 := Nat.mul_le_mul_right V (skipRoot r0 i).isLt
          rw [Nat.succ_mul] at h1; omega⟩ = d.val).card
      have hsum_eq : (1 ≤ ∑ src : Fin W,
          (if arbOff3Diag cW L ≤ src.val ∧ src.val < arbL3End cW L then
            if (((src.val - arbOff3Diag cW L) / V) / B) % s = i.val ∧
                ((src.val - arbOff3Diag cW L) / V) % B = d.val ∧
                ((src.val - arbOff3Diag cW L) % V) % p = c.val
            then 1 else 0 else 0) * (x3 src).toNat) ↔ k0 % p = c.val := by
        have hrew : ∀ src : Fin W,
            (if arbOff3Diag cW L ≤ src.val ∧ src.val < arbL3End cW L then
              if (((src.val - arbOff3Diag cW L) / V) / B) % s = i.val ∧
                  ((src.val - arbOff3Diag cW L) / V) % B = d.val ∧
                  ((src.val - arbOff3Diag cW L) % V) % p = c.val
              then 1 else 0 else 0) =
            if arbOff3Diag cW L ≤ src.val ∧ src.val < arbL3End cW L ∧
                (((src.val - arbOff3Diag cW L) / V) / B) % s = i.val ∧
                ((src.val - arbOff3Diag cW L) / V) % B = d.val ∧
                ((src.val - arbOff3Diag cW L) % V) % p = c.val then 1 else 0 := fun src => by
          by_cases h1 : arbOff3Diag cW L ≤ src.val ∧ src.val < arbL3End cW L <;>
            by_cases h2 : (((src.val - arbOff3Diag cW L) / V) / B) % s = i.val ∧
              ((src.val - arbOff3Diag cW L) / V) % B = d.val ∧
              ((src.val - arbOff3Diag cW L) % V) % p = c.val <;> simp [h1, h2]
        simp_rw [hrew]
        rw [sum_ite_one_eq_card, Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
        constructor
        · rintro ⟨src, hsrc⟩
          obtain ⟨_, ⟨hlo, hhi, hsi, hsd, hsc⟩, hx⟩ := Finset.mem_filter.mp hsrc
          set srel := src.val - arbOff3Diag cW L
          have hsrel_lt : srel < V * s * B * V := by
            unfold srel; dsimp only [arbL3End_eq] at hhi; dsimp only [V, s, B]; omega
          have hq1_lt : srel / V < V * s * B := Nat.div_lt_of_lt_mul (mul_comm _ V ▸ hsrel_lt)
          have hq2_lt : (srel / V) / B < V * s := Nat.div_lt_of_lt_mul (mul_comm _ B ▸ hq1_lt)
          have hr_lt : ((srel / V) / B) / s < V := Nat.div_lt_of_lt_mul (mul_comm V s ▸ hq2_lt)
          let r' : Fin V := ⟨((srel / V) / B) / s, hr_lt⟩
          let k' : Fin V := ⟨srel % V, Nat.mod_lt _ hV⟩
          have hsrel_eq : srel = ((r'.val * s + i.val) * B + d.val) * V + k'.val := by
            have e1 : V * (srel / V) + srel % V = srel := Nat.div_add_mod srel V
            have e2 : B * ((srel / V) / B) + (srel / V) % B = srel / V :=
              Nat.div_add_mod (srel / V) B
            have e3 : s * (((srel / V) / B) / s) + ((srel / V) / B) % s = (srel / V) / B :=
              Nat.div_add_mod ((srel / V) / B) s
            dsimp only [r', k']; rw [hsi] at e3; rw [hsd] at e2
            calc srel = V * (srel / V) + srel % V := e1.symm
              _ = V * (B * ((srel / V) / B) + d.val) + srel % V :=
                congrArg (fun t => V * t + srel % V) e2.symm
              _ = V * (B * (s * (((srel / V) / B) / s) + i.val) + d.val) + srel % V :=
                congrArg (fun t => V * (B * t + d.val) + srel % V) e3.symm
              _ = ((↑(((srel / V) / B) / s) * s + i.val) * B + d.val) * V + srel % V := by ring
          have hsrc_val : src.val =
              arbOff3Diag cW L + (((r'.val * s + i.val) * B + d.val) * V + k'.val) := by
            dsimp only [srel] at hsrel_eq; omega
          have hsrc_lt_W : arbOff3Diag cW L +
              (((r'.val * s + i.val) * B + d.val) * V + k'.val) < W := hsrc_val ▸ src.isLt
          have hsrc_eq : src =
              ⟨arbOff3Diag cW L + (((r'.val * s + i.val) * B + d.val) * V + k'.val),
                hsrc_lt_W⟩ := Fin.ext hsrc_val
          have hdiag := hL3_diag r' i ⟨d.val, hdB⟩ k' hsrc_lt_W
          rw [hsrc_eq, show x3 ⟨arbOff3Diag cW L +
              (((r'.val * s + i.val) * B + d.val) * V + k'.val), hsrc_lt_W⟩ = _ from hdiag] at hx
          obtain ⟨hwr, hkd⟩ := of_decide_eq_true hx
          have hr_eq : r' = r0 := (hr0 r').mp hwr
          subst hr_eq
          have hkeq : k0 = k'.val := hkd
          rw [hkeq]; exact hsc
        · intro hmod
          have hrel_lt : ((r0.val * s + i.val) * B + d.val) * V + k0 < V * s * B * V := by
            have h1 : r0.val * s + i.val + 1 ≤ V * s := by
              have := Nat.mul_le_mul_right s r0.isLt; rw [Nat.succ_mul] at this; omega
            have h2 : (r0.val * s + i.val) * B + d.val + 1 ≤ V * s * B := by
              have := Nat.mul_le_mul_right B h1; rw [Nat.add_mul, one_mul] at this; omega
            have h3 := Nat.mul_le_mul_right V h2; rw [Nat.add_mul, one_mul] at h3; omega
          set s0 := arbOff3Diag cW L + (((r0.val * s + i.val) * B + d.val) * V + k0)
          have hs0_lt : s0 < arbL3End cW L := by
            unfold s0; dsimp only [arbL3End_eq]; dsimp only [V, s, B] at hrel_lt ⊢; omega
          have hs0_W : s0 < W := lt_of_lt_of_le hs0_lt hW3
          refine ⟨⟨s0, hs0_W⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
          · have hsub0 : s0 - arbOff3Diag cW L = ((r0.val * s + i.val) * B + d.val) * V + k0 := by
              omega
            have hdivV0 : (s0 - arbOff3Diag cW L) / V = (r0.val * s + i.val) * B + d.val := by
              rw [hsub0, mul_comm _ V, Nat.mul_add_div hV, Nat.div_eq_of_lt hdeg_lt, add_zero]
            have hmodV0 : (s0 - arbOff3Diag cW L) % V = k0 := by
              rw [hsub0, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hdeg_lt]
            have hdivB0 : ((s0 - arbOff3Diag cW L) / V) / B = r0.val * s + i.val := by
              rw [hdivV0, mul_comm _ B, Nat.mul_add_div hBpos, Nat.div_eq_of_lt hdB, add_zero]
            have hmodB0 : ((s0 - arbOff3Diag cW L) / V) % B = d.val := by
              rw [hdivV0, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hdB]
            have hmodS0 : (((s0 - arbOff3Diag cW L) / V) / B) % s = i.val := by
              rw [hdivB0, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi_lt]
            exact ⟨Nat.le_add_right _ _, hs0_lt, hmodS0, hmodB0, hmodV0 ▸ hmod⟩
          · rw [show x3 ⟨s0, hs0_W⟩ = _ from hL3_diag r0 i ⟨d.val, hdB⟩ ⟨k0, hdeg_lt⟩ hs0_W]
            exact decide_eq_true ⟨(hr0 r0).mpr rfl, rfl⟩
      simp only [↓reduceIte, ZMod.val_natCast]
      exact decide_eq_decide.mpr hsum_eq
    · have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
      set hasArc : Prop := adjW (skipRoot r0 i) (skipRoot r0 j) = true ∧
        Ww ⟨(skipRoot r0 i).val * V + (skipRoot r0 j).val, by
          have h1 := Nat.mul_le_mul_right V (skipRoot r0 i).isLt
          rw [Nat.succ_mul] at h1; omega⟩ = d.val
      have hsum_off : (1 ≤ ∑ src : Fin W,
          (if arbOff3Off cW L ≤ src.val ∧ src.val < arbOff3Diag cW L then
            if (((src.val - arbOff3Off cW L) / B) / s) % s = i.val ∧
                ((src.val - arbOff3Off cW L) / B) % s = j.val ∧
                (src.val - arbOff3Off cW L) % B = d.val
            then 1 else 0 else 0) * (x3 src).toNat) ↔ hasArc := by
        have hrew : ∀ src : Fin W,
            (if arbOff3Off cW L ≤ src.val ∧ src.val < arbOff3Diag cW L then
              if (((src.val - arbOff3Off cW L) / B) / s) % s = i.val ∧
                  ((src.val - arbOff3Off cW L) / B) % s = j.val ∧
                  (src.val - arbOff3Off cW L) % B = d.val
              then 1 else 0 else 0) =
            if arbOff3Off cW L ≤ src.val ∧ src.val < arbOff3Diag cW L ∧
                (((src.val - arbOff3Off cW L) / B) / s) % s = i.val ∧
                ((src.val - arbOff3Off cW L) / B) % s = j.val ∧
                (src.val - arbOff3Off cW L) % B = d.val then 1 else 0 := fun src => by
          by_cases h1 : arbOff3Off cW L ≤ src.val ∧ src.val < arbOff3Diag cW L <;>
            by_cases h2 : (((src.val - arbOff3Off cW L) / B) / s) % s = i.val ∧
              ((src.val - arbOff3Off cW L) / B) % s = j.val ∧
              (src.val - arbOff3Off cW L) % B = d.val <;> simp [h1, h2]
        simp_rw [hrew]
        rw [sum_ite_one_eq_card, Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
        constructor
        · rintro ⟨src, hsrc⟩
          obtain ⟨_, ⟨hlo, hhi, hsi, hsj, hsd⟩, hx⟩ := Finset.mem_filter.mp hsrc
          set srel := src.val - arbOff3Off cW L
          have hsrel_lt : srel < V * s * s * B := by
            unfold srel; dsimp only [arbOff3Diag_eq] at hhi; dsimp only [V, s, B]; omega
          have hq1_lt : srel / B < V * s * s := Nat.div_lt_of_lt_mul (mul_comm _ B ▸ hsrel_lt)
          have hq2_lt : (srel / B) / s < V * s := Nat.div_lt_of_lt_mul (mul_comm _ s ▸ hq1_lt)
          have hr_lt : ((srel / B) / s) / s < V := Nat.div_lt_of_lt_mul (mul_comm V s ▸ hq2_lt)
          let r' : Fin V := ⟨((srel / B) / s) / s, hr_lt⟩
          have hsrel_eq : srel = ((r'.val * s + i.val) * s + j.val) * B + d.val := by
            have e1 : B * (srel / B) + srel % B = srel := Nat.div_add_mod srel B
            have e2 : s * ((srel / B) / s) + (srel / B) % s = srel / B :=
              Nat.div_add_mod (srel / B) s
            have e3 : s * (((srel / B) / s) / s) + ((srel / B) / s) % s = (srel / B) / s :=
              Nat.div_add_mod ((srel / B) / s) s
            dsimp only [r']; rw [hsi] at e3; rw [hsj] at e2; rw [hsd] at e1
            calc srel = B * (srel / B) + d.val := e1.symm
              _ = B * (s * ((srel / B) / s) + j.val) + d.val :=
                congrArg (fun t => B * t + d.val) e2.symm
              _ = B * (s * (s * (((srel / B) / s) / s) + i.val) + j.val) + d.val :=
                congrArg (fun t => B * (s * t + j.val) + d.val) e3.symm
              _ = ((↑(((srel / B) / s) / s) * s + i.val) * s + j.val) * B + d.val := by ring
          have hsrc_val : src.val =
              arbOff3Off cW L + (((r'.val * s + i.val) * s + j.val) * B + d.val) := by
            dsimp only [srel] at hsrel_eq; omega
          have hsrc_lt_W : arbOff3Off cW L +
              (((r'.val * s + i.val) * s + j.val) * B + d.val) < W := hsrc_val ▸ src.isLt
          have hsrc_eq : src =
              ⟨arbOff3Off cW L + (((r'.val * s + i.val) * s + j.val) * B + d.val),
                hsrc_lt_W⟩ := Fin.ext hsrc_val
          have hoff := hL3_off r' i j ⟨d.val, hdB⟩ hij hsrc_lt_W
          rw [hsrc_eq, show x3 ⟨arbOff3Off cW L + (((r'.val * s + i.val) * s + j.val) * B + d.val),
              hsrc_lt_W⟩ = _ from hoff] at hx
          obtain ⟨hwr, ha, hw⟩ := of_decide_eq_true hx
          have hr_eq : r' = r0 := (hr0 r').mp hwr
          subst hr_eq; exact ⟨ha, hw⟩
        · rintro ⟨ha, hw⟩
          have hrel_lt : ((r0.val * s + i.val) * s + j.val) * B + d.val < V * s * s * B := by
            have h1 : r0.val * s + i.val + 1 ≤ V * s := by
              have := Nat.mul_le_mul_right s r0.isLt; rw [Nat.succ_mul] at this; omega
            have h2 : (r0.val * s + i.val) * s + j.val + 1 ≤ V * s * s := by
              have := Nat.mul_le_mul_right s h1; rw [Nat.add_mul, one_mul] at this; omega
            have h3 := Nat.mul_le_mul_right B h2; rw [Nat.add_mul, one_mul] at h3; omega
          set s0 := arbOff3Off cW L + (((r0.val * s + i.val) * s + j.val) * B + d.val)
          have hs0_lt : s0 < arbOff3Diag cW L := by
            unfold s0; dsimp only [arbOff3Diag_eq]; dsimp only [V, s, B] at hrel_lt ⊢; omega
          have hs0_W : s0 < W := lt_of_lt_of_le (by dsimp only [arbL3End_eq] at hW3; omega) le_rfl
          refine ⟨⟨s0, hs0_W⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
          · have hsub0 : s0 - arbOff3Off cW L = ((r0.val * s + i.val) * s + j.val) * B + d.val := by
              omega
            have hmodB0 : (s0 - arbOff3Off cW L) % B = d.val := by
              rw [hsub0, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hdB]
            have hdivB0 : (s0 - arbOff3Off cW L) / B = (r0.val * s + i.val) * s + j.val := by
              rw [hsub0, mul_comm _ B, Nat.mul_add_div hBpos, Nat.div_eq_of_lt hdB, add_zero]
            have hmodS1 : ((s0 - arbOff3Off cW L) / B) % s = j.val := by
              rw [hdivB0, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj_lt]
            have hdivS1 : ((s0 - arbOff3Off cW L) / B) / s = r0.val * s + i.val := by
              rw [hdivB0, mul_comm _ s, Nat.mul_add_div hspos, Nat.div_eq_of_lt hj_lt, add_zero]
            have hmodS2 : (((s0 - arbOff3Off cW L) / B) / s) % s = i.val := by
              rw [hdivS1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi_lt]
            exact ⟨Nat.le_add_right _ _, hs0_lt, hmodS2, hmodS1, hmodB0⟩
          · rw [show x3 ⟨s0, hs0_W⟩ = _ from hL3_off r0 i j ⟨d.val, hdB⟩ hij hs0_W]
            exact decide_eq_true ⟨(hr0 r0).mpr rfl, ha, hw⟩
      have hneg_val : arbL4Neg cW L dst = decide (c.val = 0) := by
        dsimp only [arbL4Neg_eq]
        dsimp only [s, B] at hwi_lt_lim hdivP hdivB hdivS hmodS ⊢
        simp only [hgeB1, hV2', hdst_lt_pb, and_self, ↓reduceIte, hdivCW, hmodCW, hep, hwi_lt_lim,
          hmodP, hdivP, hdivB, hdivS, hmodS, hij', ne_eq, not_false_eq_true, true_and]
      have hneg1_val : (-1 : ZMod p).val = p - 1 := by
        obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
        simp [ZMod.val_neg_one]
      simp only [hij, ↓reduceIte, hneg_val]
      change xor (decide (c.val = 0)) _ =
        decide ((if hasArc then (-1 : ZMod p) else 0).val = c.val)
      by_cases hc : c.val = p - 1 ∨ c.val = 0
      · have hww : ∀ src : Fin W, arbL4WW cW L dst src.val =
            if arbOff3Off cW L ≤ src.val ∧ src.val < arbOff3Diag cW L then
              if (((src.val - arbOff3Off cW L) / B) / s) % s = i.val ∧
                  ((src.val - arbOff3Off cW L) / B) % s = j.val ∧
                  (src.val - arbOff3Off cW L) % B = d.val
              then 1 else 0 else 0 := fun src => by
          dsimp only [arbL4WW_eq]
          dsimp only [V, s, B] at hwi_lt_lim hdivP hmodB hdivB hdivS hmodS ⊢
          simp only [show ¬ dst < arbBL cW L + 1 by omega, hV2', hdst_lt_pb, and_self, ↓reduceIte,
            hdivCW, hmodCW, hep, hwi_lt_lim, hmodP, hdivP, hmodB, hdivB, hdivS, hmodS, hij', hc]
        simp_rw [hww]
        have hdec : decide (1 ≤ ∑ src : Fin W,
            (if arbOff3Off cW L ≤ src.val ∧ src.val < arbOff3Diag cW L then
              if (((src.val - arbOff3Off cW L) / B) / s) % s = i.val ∧
                  ((src.val - arbOff3Off cW L) / B) % s = j.val ∧
                  (src.val - arbOff3Off cW L) % B = d.val
              then 1 else 0 else 0) * (x3 src).toNat) = decide hasArc :=
                decide_eq_decide.mpr hsum_off
        rw [hdec]
        rcases hc with hcp | hc0
        · by_cases ha : hasArc
          · simp [ha, hneg1_val, hcp, show p - 1 ≠ 0 by omega]
          · simp [ha, hcp, show p - 1 ≠ 0 by omega, show (0 : ℕ) ≠ p - 1 by omega]
        · by_cases ha : hasArc
          · simp [hc0, ha, hneg1_val, show p - 1 ≠ 0 by omega]
          · simp [hc0, ha]
      · push Not at hc
        have hww : ∀ src : Fin W, arbL4WW cW L dst src.val = 0 := fun src => by
          dsimp only [arbL4WW_eq]
          dsimp only [V, s, B] at hwi_lt_lim hdivP hdivB hdivS hmodS ⊢
          simp only [show ¬ dst < arbBL cW L + 1 by omega, hV2', hdst_lt_pb, and_self, ↓reduceIte,
            hdivCW, hmodCW, hep, hwi_lt_lim, hmodP, hdivP, hdivB, hdivS, hmodS, hij',
            hc.1, hc.2, or_self]
        simp_rw [hww]
        by_cases ha : hasArc
        · simp [hc.2, ha, hneg1_val, show p - 1 ≠ c.val from Ne.symm hc.1]
        · simp [hc.2, ha, show (0 : ℕ) ≠ c.val from Ne.symm hc.2]

end ArbCircuitEval

end Papers.arxiv_2512_09374
