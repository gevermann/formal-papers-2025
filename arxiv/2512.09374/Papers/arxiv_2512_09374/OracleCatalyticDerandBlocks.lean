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

public import Papers.arxiv_2512_09374.OracleCatalyticDerandRounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared Block-Decomposition and Trace Helpers for Two-Round Catalytic Derandomization

Provides arithmetic, register, and `foldl` helpers (`drFoldl_range_add`, `drFoldl_range_succ`),
together with the unified Case-A / Case-B end-aligned catalytic block decomposition (`DrBlockMode`,
`drUntouch`, `drBlk`, `drBlkT`, `drBlkW`, `drCBlk`, `drCompPref`, `drRawSuf`, `IsDrThresh`,
`IsDrCompressed`) shared by the Round 0 and Round 1 trace proofs in
`OracleCatalyticDerandRound0.lean` and `OracleCatalyticDerandRound1.lean`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Complexity

/-! ### 1. Arithmetic, Register, and `foldl` Helpers -/

section DerandTraceHelpers

theorem drNatSize_le_log2_add_one (n : ℕ) : Nat.size n ≤ Nat.log2 n + 1 := by
  refine Nat.size_le.mpr ?_
  by_cases h0 : n = 0
  · simp [h0]
  · exact Nat.lt_log2_self

theorem drTake_natBits_of_lt {idx w capI : ℕ} (hidx : idx < 2 ^ w) (hw : w ≤ capI) :
    decFixed ((Nat.bits idx).take capI) = idx := by
  have hlen : (Nat.bits idx).length ≤ capI := by
    rw [Nat.size_eq_bits_len]
    exact (Nat.size_le.mpr hidx).trans hw
  rw [List.take_of_length_le hlen, decFixed_natBits]

theorem drGetReg_pack8_0 {w a0 a1 a2 a3 a4 a5 a6 a7 : ℕ} (h : a0 < 2 ^ w) :
    getReg w (drPack8 w a0 a1 a2 a3 a4 a5 a6 a7) 0 = a0 :=
  getReg_packRegs (vs := [a0, a1, a2, a3, a4, a5, a6, a7]) (slot := 0) (by simp) h

theorem drGetReg_pack8_1 {w a0 a1 a2 a3 a4 a5 a6 a7 : ℕ} (h : a1 < 2 ^ w) :
    getReg w (drPack8 w a0 a1 a2 a3 a4 a5 a6 a7) 1 = a1 :=
  getReg_packRegs (vs := [a0, a1, a2, a3, a4, a5, a6, a7]) (slot := 1) (by simp) h

theorem drGetReg_pack8_2 {w a0 a1 a2 a3 a4 a5 a6 a7 : ℕ} (h : a2 < 2 ^ w) :
    getReg w (drPack8 w a0 a1 a2 a3 a4 a5 a6 a7) 2 = a2 :=
  getReg_packRegs (vs := [a0, a1, a2, a3, a4, a5, a6, a7]) (slot := 2) (by simp) h

theorem drGetReg_pack8_3 {w a0 a1 a2 a3 a4 a5 a6 a7 : ℕ} (h : a3 < 2 ^ w) :
    getReg w (drPack8 w a0 a1 a2 a3 a4 a5 a6 a7) 3 = a3 :=
  getReg_packRegs (vs := [a0, a1, a2, a3, a4, a5, a6, a7]) (slot := 3) (by simp) h

theorem drGetReg_pack8_4 {w a0 a1 a2 a3 a4 a5 a6 a7 : ℕ} (h : a4 < 2 ^ w) :
    getReg w (drPack8 w a0 a1 a2 a3 a4 a5 a6 a7) 4 = a4 :=
  getReg_packRegs (vs := [a0, a1, a2, a3, a4, a5, a6, a7]) (slot := 4) (by simp) h

theorem drGetReg_pack8_5 {w a0 a1 a2 a3 a4 a5 a6 a7 : ℕ} (h : a5 < 2 ^ w) :
    getReg w (drPack8 w a0 a1 a2 a3 a4 a5 a6 a7) 5 = a5 :=
  getReg_packRegs (vs := [a0, a1, a2, a3, a4, a5, a6, a7]) (slot := 5) (by simp) h

theorem drGetReg_pack8_6 {w a0 a1 a2 a3 a4 a5 a6 a7 : ℕ} (h : a6 < 2 ^ w) :
    getReg w (drPack8 w a0 a1 a2 a3 a4 a5 a6 a7) 6 = a6 :=
  getReg_packRegs (vs := [a0, a1, a2, a3, a4, a5, a6, a7]) (slot := 6) (by simp) h

theorem drGetReg_pack8_7 {w a0 a1 a2 a3 a4 a5 a6 a7 : ℕ} (h : a7 < 2 ^ w) :
    getReg w (drPack8 w a0 a1 a2 a3 a4 a5 a6 a7) 7 = a7 :=
  getReg_packRegs (vs := [a0, a1, a2, a3, a4, a5, a6, a7]) (slot := 7) (by simp) h

theorem drPack8_len_le (cW n a0 a1 a2 a3 a4 a5 a6 a7 : ℕ) :
    (drPack8 (drWBits cW n) a0 a1 a2 a3 a4 a5 a6 a7).length ≤ 16 * cW * (Nat.size n + 1) := by
  rw [length_drPack8]; exact drWBits_mul_le cW n

theorem drPack8_cons_len_le (cW n a0 a1 a2 a3 a4 a5 a6 a7 : ℕ) :
    (false :: drPack8 (drWBits cW n) a0 a1 a2 a3 a4 a5 a6 a7).length ≤
      16 * cW * (Nat.size n + 1) + 1 := by
  simp only [List.length_cons, length_drPack8]
  have := drWBits_mul_le cW n
  omega

theorem drFoldl_zipIdx_range {σ : Type*} (f : σ → ℕ → Bool → σ) (g : ℕ → Bool)
    (init : σ) (k : ℕ) :
    (((List.range k).map g).zipIdx).foldl (fun st p => f st p.2 p.1) init =
      (List.range k).foldl (fun st idx => f st idx (g idx)) init := by
  have haux : ∀ m (l : List Bool) (s : σ),
      (l.zipIdx m).foldl (fun st p => f st p.2 p.1) s =
        (List.range l.length).foldl (fun st j => f st (m + j) (l.getD j false)) s := by
    intro m l
    induction l generalizing m with
    | nil => intro s; simp
    | cons b l ih =>
      intro s
      simp only [List.zipIdx_cons, List.foldl_cons, List.length_cons, List.range_succ_eq_map,
        List.foldl_map, add_zero, List.getD_cons_zero]
      rw [ih (m + 1)]
      congr 1; ext st j; simp [Nat.add_assoc, Nat.add_comm 1 j]
  rw [haux 0, List.length_map, List.length_range]
  have hcongr : ∀ (l : List ℕ) (s : σ), (∀ j ∈ l, j < k) →
      l.foldl (fun st j => f st (0 + j) (((List.range k).map g).getD j false)) s =
        l.foldl (fun st j => f st j (g j)) s := by
    intro l
    induction l with
    | nil => intro s _; rfl
    | cons j l ih =>
      intro s hl
      have hj : j < k := hl j (by simp)
      have hget : ((List.range k).map g).getD j false = g j := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range hj, Option.map_some, Option.getD_some]
      rw [List.foldl_cons, List.foldl_cons, zero_add, hget]
      exact ih (f s j (g j)) fun x hx => hl x (by simp [hx])
  exact hcongr (List.range k) init fun j hj => List.mem_range.mp hj

theorem drFoldl_zipIdx_take_range {σ : Type*} (f : σ → ℕ → Bool → σ) (g : ℕ → Bool)
    (init : σ) {k i : ℕ} (hi : i ≤ k) :
    ((((List.range k).map g).zipIdx).take i).foldl (fun st p => f st p.2 p.1) init =
      (List.range i).foldl (fun st idx => f st idx (g idx)) init := by
  have htk : (((List.range k).map g).zipIdx).take i = ((List.range i).map g).zipIdx := by
    refine List.ext_getElem (by simp; omega) fun j h1 h2 => ?_
    simp only [List.getElem_take, List.getElem_zipIdx, List.getElem_map, List.getElem_range]
  rw [htk]
  exact drFoldl_zipIdx_range f g init i

theorem drFoldl_range_add {σ : Type*} (f : σ → ℕ → σ) (s : σ) (a b : ℕ) :
    (List.range (a + b)).foldl f s =
      (List.range b).foldl (fun st d => f st (a + d)) ((List.range a).foldl f s) := by
  rw [List.range_add, List.foldl_append, List.foldl_map]

theorem drFoldl_range_succ {σ : Type*} (f : σ → ℕ → σ) (s : σ) (a : ℕ) :
    (List.range (a + 1)).foldl f s = f ((List.range a).foldl f s) a := by
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

end DerandTraceHelpers

/-! ### 2. Unified Case-A / Case-B Catalytic Block Decomposition -/

section DerandBlockDecomp

/-- Compression record for a non-hard catalytic block `(T_i, W_i)`:
* `caseA j`: threshold bit `j < drM e n` in `W_i` (deletes `B_W` weight bits, prepends
  `true :: encFixed hLen j`).
* `caseB C`: isolated canonical circuit certificate `C` of length `drM e n` computing `T_i`
  (overwrites `T_i[0..m)` with `C`, deletes `T_i[m..m+2)`, prepends `[false]`). -/
inductive DrBlockMode where
  | caseA (j : ℕ)
  | caseB (C : List Bool)

/-- Untouched prefix of `τ₀` before the `N` blocks. -/
@[expose] def drUntouch (base : ℕ) (τ₀ : List Bool) : List Bool := τ₀.take base

/-- `i`-th uncompressed block `T_i ++ W_i` of `τ₀` (`drL e n` bits). -/
@[expose] def drBlk (base L : ℕ) (τ₀ : List Bool) (i : ℕ) : List Bool :=
  (τ₀.drop (base + i * L)).take L

/-- Truth-table slice `T_i` of the `i`-th block (`drLT e n` bits). -/
@[expose] def drBlkT (base e n : ℕ) (τ₀ : List Bool) (i : ℕ) : List Bool :=
  (drBlk base (drL e n) τ₀ i).take (drLT e n)

/-- Weight-table slice `W_i` of the `i`-th block (`drLW e n` bits). -/
@[expose] def drBlkW (base e n : ℕ) (τ₀ : List Bool) (i : ℕ) : List Bool :=
  (drBlk base (drL e n) τ₀ i).drop (drLT e n)

/-- Compressed form of block `i` under `bm : DrBlockMode` (always length `drL' e n`). -/
@[expose] def drCBlk (base e n : ℕ) (τ₀ : List Bool) (i : ℕ) : DrBlockMode → List Bool
  | .caseA j =>
    let T := drBlkT base e n τ₀ i
    let W := drBlkW base e n τ₀ i
    let B := drBW e n
    (true :: encFixed (drHLen e n) j) ++ T ++ W.take (j * B) ++ W.drop ((j + 1) * B)
  | .caseB C =>
    let T := drBlkT base e n τ₀ i
    let W := drBlkW base e n τ₀ i
    [false] ++ C ++ T.drop (drM e n + 2) ++ W

theorem drCBlk_caseA (base e n : ℕ) (τ₀ : List Bool) (i j : ℕ) :
    drCBlk base e n τ₀ i (.caseA j) =
      (true :: encFixed (drHLen e n) j) ++ drBlkT base e n τ₀ i ++
        (drBlkW base e n τ₀ i).take (j * drBW e n) ++
        (drBlkW base e n τ₀ i).drop ((j + 1) * drBW e n) := rfl

theorem drCBlk_caseB (base e n : ℕ) (τ₀ : List Bool) (i : ℕ) (C : List Bool) :
    drCBlk base e n τ₀ i (.caseB C) =
      [false] ++ C ++ (drBlkT base e n τ₀ i).drop (drM e n + 2) ++
        drBlkW base e n τ₀ i := rfl

/-- Concatenation of `drUntouch` and the first `k` compressed blocks. -/
@[expose] def drCompPref (base e n : ℕ) (τ₀ : List Bool) (bms : ℕ → DrBlockMode)
    (k : ℕ) : List Bool :=
  drUntouch base τ₀ ++ (List.range k).flatMap fun i => drCBlk base e n τ₀ i (bms i)

theorem drCompPref_eq (base e n : ℕ) (τ₀ : List Bool) (bms : ℕ → DrBlockMode) (k : ℕ) :
    drCompPref base e n τ₀ bms k =
      drUntouch base τ₀ ++ (List.range k).flatMap fun i => drCBlk base e n τ₀ i (bms i) := rfl

/-- Concatenation of the remaining `N - k` uncompressed blocks `k .. N - 1`. -/
@[expose] def drRawSuf (base N L : ℕ) (τ₀ : List Bool) (k : ℕ) : List Bool :=
  (List.range (N - k)).flatMap fun d => drBlk base L τ₀ (k + d)

/-- Threshold predicate for a `(T, W)` block at coordinate `j < drM e n`. -/
@[expose] def IsDrThresh (e n : ℕ) (T W : List Bool) (j : ℕ) : Prop :=
  j < drM e n ∧
  ∃ wMin : ℕ,
    (∀ C, C.length = drM e n → derandCanonCert e n T C = true →
      wMin ≤ weightSum (drM e n) (drBW e n) W C) ∧
    (∃ C, C.length = drM e n ∧ derandCanonCert e n T C = true ∧ C.getD j false = true ∧
      weightSum (drM e n) (drBW e n) W C = wMin) ∧
    (∃ C, C.length = drM e n ∧ derandCanonCert e n T C = true ∧ C.getD j false = false ∧
      weightSum (drM e n) (drBW e n) W C = wMin)

/-- Validity predicate for `bm : DrBlockMode` on `(T, W)`. -/
@[expose] def IsDrCompressed (e n : ℕ) (T W : List Bool) : DrBlockMode → Prop
  | .caseA j => IsDrThresh e n T W j
  | .caseB C => C.length = drM e n ∧ derandCanonCert e n T C = true

theorem length_drUntouch {base : ℕ} {τ₀ : List Bool} (hbase : base ≤ τ₀.length) :
    (drUntouch base τ₀).length = base := by
  simp [drUntouch, List.length_take, hbase]

theorem length_drBlk {base L : ℕ} {τ₀ : List Bool} (i : ℕ)
    (hi : base + (i + 1) * L ≤ τ₀.length) : (drBlk base L τ₀ i).length = L := by
  simp only [drBlk, List.length_take, List.length_drop]
  have : (i + 1) * L = i * L + L := by ring
  omega

theorem length_drBlkT {base e n : ℕ} {τ₀ : List Bool} (i : ℕ)
    (hi : base + (i + 1) * drL e n ≤ τ₀.length) :
    (drBlkT base e n τ₀ i).length = drLT e n := by
  have hbl := length_drBlk i hi
  simp only [drBlkT, List.length_take, hbl]
  exact Nat.min_eq_left (by rw [drL_eq]; omega)

theorem length_drBlkW {base e n : ℕ} {τ₀ : List Bool} (i : ℕ)
    (hi : base + (i + 1) * drL e n ≤ τ₀.length) :
    (drBlkW base e n τ₀ i).length = drLW e n := by
  have hbl := length_drBlk i hi
  simp only [drBlkW, List.length_drop, hbl]
  rw [drL_eq]; omega

theorem drBlk_eq_T_append_W (base e n : ℕ) (τ₀ : List Bool) (i : ℕ) :
    drBlk base (drL e n) τ₀ i = drBlkT base e n τ₀ i ++ drBlkW base e n τ₀ i :=
  (List.take_append_drop (drLT e n) (drBlk base (drL e n) τ₀ i)).symm

theorem length_drCBlk {base e n : ℕ} {τ₀ : List Bool} (i : ℕ) (bm : DrBlockMode)
    (hi : base + (i + 1) * drL e n ≤ τ₀.length)
    (hbm : IsDrCompressed e n (drBlkT base e n τ₀ i) (drBlkW base e n τ₀ i) bm) :
    (drCBlk base e n τ₀ i bm).length = drL' e n := by
  have hT := length_drBlkT i hi
  have hW := length_drBlkW i hi
  have hL' := drL'_add_one e n
  cases bm with
  | caseA j =>
    have hj : j < drM e n := hbm.1
    have hjb : (j + 1) * drBW e n ≤ drLW e n := by
      rw [drLW_eq]; exact Nat.mul_le_mul_right _ (by omega)
    have hjb_eq : (j + 1) * drBW e n = j * drBW e n + drBW e n := by ring
    have hB : drBW e n = drHLen e n + 2 := rfl
    simp only [drCBlk, List.length_append, List.length_cons, length_encFixed,
      List.length_take, List.length_drop, hT, hW]
    rw [drL_eq] at hL'
    omega
  | caseB C =>
    have hCL : C.length = drM e n := hbm.1
    have hm2 := drM_add_two_le_LT e n
    simp only [drCBlk, List.length_append, List.length_singleton, List.length_drop, hCL, hT, hW]
    rw [drL_eq] at hL'
    omega

theorem drCompPref_zero (base e n : ℕ) (τ₀ : List Bool) (bms : ℕ → DrBlockMode) :
    drCompPref base e n τ₀ bms 0 = drUntouch base τ₀ := by
  simp [drCompPref]

theorem drCompPref_succ (base e n : ℕ) (τ₀ : List Bool) (bms : ℕ → DrBlockMode) (k : ℕ) :
    drCompPref base e n τ₀ bms (k + 1) =
      drCompPref base e n τ₀ bms k ++ drCBlk base e n τ₀ k (bms k) := by
  simp [drCompPref, List.range_succ, List.flatMap_append, List.append_assoc]

theorem length_drCompPref {base e n : ℕ} {τ₀ : List Bool} {bms : ℕ → DrBlockMode} (k : ℕ)
    (hk : base + k * drL e n ≤ τ₀.length)
    (hbms : ∀ i < k, IsDrCompressed e n (drBlkT base e n τ₀ i) (drBlkW base e n τ₀ i) (bms i)) :
    (drCompPref base e n τ₀ bms k).length = base + k * drL' e n := by
  induction k with
  | zero =>
    rw [drCompPref_zero, zero_mul, add_zero]
    exact length_drUntouch (by omega)
  | succ k ih =>
    have hprev := ih (by nlinarith) (fun i hi => hbms i (by omega))
    have hc := length_drCBlk k (bms k) hk (hbms k (Nat.lt_succ_self k))
    rw [drCompPref_succ, List.length_append, hprev, hc]
    ring

theorem drRawSuf_N (base N L : ℕ) (τ₀ : List Bool) : drRawSuf base N L τ₀ N = [] := by
  simp [drRawSuf]

theorem drRawSuf_cons {base N L : ℕ} {τ₀ : List Bool} {k : ℕ} (hk : k < N) :
    drRawSuf base N L τ₀ k = drBlk base L τ₀ k ++ drRawSuf base N L τ₀ (k + 1) := by
  unfold drRawSuf
  have heq : N - k = (N - (k + 1)) + 1 := by omega
  rw [heq, List.range_succ_eq_map, List.flatMap_cons, add_zero, List.flatMap_map]
  congr 1
  refine List.flatMap_congr fun d _ => ?_
  congr 1; omega

theorem length_drRawSuf {base N L : ℕ} {τ₀ : List Bool} {k : ℕ}
    (hN : base + N * L ≤ τ₀.length) (hk : k ≤ N) :
    (drRawSuf base N L τ₀ k).length = (N - k) * L := by
  have hrec : ∀ d k, k + d = N → (drRawSuf base N L τ₀ k).length = d * L := by
    intro d
    induction d with
    | zero =>
      intro k h; have : k = N := by omega
      subst this; simp [drRawSuf_N]
    | succ d ih =>
      intro k h
      have hblk := length_drBlk (base := base) (L := L) (τ₀ := τ₀) k (by
        have : (k + 1) * L ≤ N * L := Nat.mul_le_mul_right L (by omega)
        omega)
      rw [drRawSuf_cons (by omega), List.length_append, hblk, ih (k + 1) (by omega)]
      ring
  exact hrec (N - k) k (by omega)

theorem drUntouch_append_drRawSuf_zero {base N L : ℕ} {τ₀ : List Bool}
    (hcat : base + N * L = τ₀.length) :
    drUntouch base τ₀ ++ drRawSuf base N L τ₀ 0 = τ₀ := by
  have hrec : ∀ d ≤ N, τ₀.take (base + (N - d) * L) ++ drRawSuf base N L τ₀ (N - d) = τ₀ := by
    intro d
    induction d with
    | zero =>
      intro _
      rw [Nat.sub_zero, drRawSuf_N, List.append_nil, hcat, List.take_length]
    | succ d ih =>
      intro hd
      have hk : N - (d + 1) < N := by omega
      have hsucc : N - (d + 1) + 1 = N - d := by omega
      rw [drRawSuf_cons hk, hsucc, ← List.append_assoc]
      have hjoin : τ₀.take (base + (N - (d + 1)) * L) ++ drBlk base L τ₀ (N - (d + 1)) =
          τ₀.take (base + (N - d) * L) := by
        unfold drBlk
        have h1 : base + (N - d) * L = (base + (N - (d + 1)) * L) + L := by
          calc base + (N - d) * L = base + ((N - (d + 1)) + 1) * L := by rw [hsucc]
            _ = (base + (N - (d + 1)) * L) + L := by ring
        rw [h1]
        exact (List.take_add (l := τ₀) (i := base + (N - (d + 1)) * L) (j := L)).symm
      rw [hjoin]
      exact ih (by omega)
  simpa [drUntouch] using hrec N le_rfl

theorem drop_take_drBlkT_of_compPref {base N e n : ℕ} {τ₀ : List Bool}
    {bms : ℕ → DrBlockMode} {k : ℕ} {trail : List Bool}
    (hN : base + N * drL e n ≤ τ₀.length) (hk : k < N)
    (hbms : ∀ i < k, IsDrCompressed e n (drBlkT base e n τ₀ i) (drBlkW base e n τ₀ i) (bms i)) :
    (((drCompPref base e n τ₀ bms k ++ drRawSuf base N (drL e n) τ₀ k ++ trail).drop
      (base + k * drL' e n)).take (drLT e n)) = drBlkT base e n τ₀ k := by
  have hpLen := length_drCompPref (base := base) (e := e) (n := n) (τ₀ := τ₀) k
    (by have : k * drL e n ≤ N * drL e n := Nat.mul_le_mul_right _ hk.le; omega) hbms
  have hTLen := length_drBlkT (base := base) (e := e) (n := n) (τ₀ := τ₀) k
    (by have : (k + 1) * drL e n ≤ N * drL e n := Nat.mul_le_mul_right _ hk; omega)
  rw [drRawSuf_cons hk, drBlk_eq_T_append_W, List.append_assoc, List.append_assoc,
    List.append_assoc, ← hpLen, List.drop_left, ← hTLen, List.take_left]

theorem drop_take_drCBlk_of_compPref {base e n : ℕ} {τ₀ : List Bool}
    {bms : ℕ → DrBlockMode} {k i : ℕ} {rest : List Bool}
    (hk : base + k * drL e n ≤ τ₀.length) (hi : i < k)
    (hbms : ∀ t < k, IsDrCompressed e n (drBlkT base e n τ₀ t) (drBlkW base e n τ₀ t) (bms t)) :
    (((drCompPref base e n τ₀ bms k ++ rest).drop (base + i * drL' e n)).take (drL' e n)) =
      drCBlk base e n τ₀ i (bms i) := by
  have hsplit : drCompPref base e n τ₀ bms k =
      drCompPref base e n τ₀ bms i ++ drCBlk base e n τ₀ i (bms i) ++
        ((List.range (k - (i + 1))).flatMap fun d => drCBlk base e n τ₀ (i + 1 + d)
          (bms (i + 1 + d))) := by
    have hr : k = (i + 1) + (k - (i + 1)) := by omega
    conv_lhs => rw [hr]
    simp only [drCompPref, List.range_add, List.flatMap_append, List.flatMap_map,
      List.range_succ, List.flatMap_singleton, List.append_assoc]
  have hpLen := length_drCompPref (base := base) (e := e) (n := n) (τ₀ := τ₀) i
    (by have : i * drL e n ≤ k * drL e n := Nat.mul_le_mul_right _ hi.le; omega)
    (fun t ht => hbms t (by omega))
  have hcLen := length_drCBlk (base := base) (e := e) (n := n) (τ₀ := τ₀) i (bms i)
    (by have : (i + 1) * drL e n ≤ k * drL e n := Nat.mul_le_mul_right _ hi; omega)
    (hbms i hi)
  rw [hsplit, List.append_assoc, List.append_assoc, ← hpLen, List.drop_left,
    ← hcLen, List.take_left]

theorem drop_take_drHdr_of_compPref {base e n : ℕ} {τ₀ : List Bool}
    {bms : ℕ → DrBlockMode} {k i : ℕ} {rest : List Bool}
    (hk : base + k * drL e n ≤ τ₀.length) (hi : i < k)
    (hbms : ∀ t < k, IsDrCompressed e n (drBlkT base e n τ₀ t) (drBlkW base e n τ₀ t) (bms t)) :
    (((drCompPref base e n τ₀ bms k ++ rest).drop (base + i * drL' e n)).take (1 + drHLen e n)) =
      (drCBlk base e n τ₀ i (bms i)).take (1 + drHLen e n) := by
  have h1h_le : 1 + drHLen e n ≤ drL' e n := by
    have hL' := drL'_add_one e n
    have hbw : drBW e n = drHLen e n + 2 := rfl
    have hm := drM_pos e n
    have hlw : drBW e n ≤ drLW e n := by rw [drLW_eq]; nlinarith
    rw [drL_eq] at hL'
    omega
  rw [← drop_take_drCBlk_of_compPref hk hi hbms, List.take_take, Nat.min_eq_left h1h_le]

end DerandBlockDecomp

end Papers.arxiv_2512_09374
