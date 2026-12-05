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

public import Papers.arxiv_2512_09374.OracleCatalyticSATRounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared Trace Helpers and End-Aligned Block Decomposition for Two-Round `CL^{NP}` SAT

Provides bit-list / register / `foldl` helpers (`foldl_range_add`, `foldl_range_succ`), end-aligned
catalytic block decomposition (`satUntouch`, `satBlk`, `satCBlk`, `satCompPref`, `satRawSuf`), and
the threshold/isolation predicates (`IsSatThresh`, `IsSatIso`) shared by Round 0 and Round 1 SAT
trace proofs.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Logic.PL

/-! ### 1. Arithmetic, Register, and `foldl` Helpers -/

section SatTraceHelpers

theorem natSize_le_log2_add_one (n : ℕ) : Nat.size n ≤ Nat.log2 n + 1 := by
  refine Nat.size_le.mpr ?_
  by_cases h0 : n = 0
  · simp [h0]
  · exact Nat.lt_log2_self

theorem satHLen_le_two_size (n : ℕ) : satHLen n ≤ 2 * (Nat.size n + 1) := by
  rw [satHLen_eq]
  have := size_succ_le_size_add_one n
  omega

theorem log2_mul_succ_le (c n : ℕ) :
    Nat.log2 (c * (n + 1)) ≤ Nat.log2 (c + 1) + Nat.log2 n + 2 := by
  by_cases h0 : c * (n + 1) = 0
  · simp [h0]
  · have hlt : c * (n + 1) < 2 ^ (Nat.log2 (c + 1) + Nat.log2 n + 3) := by
      have hc : c + 1 < 2 ^ (Nat.log2 (c + 1) + 1) := Nat.lt_log2_self
      have hn : n + 1 ≤ 2 ^ (Nat.log2 n + 1) := by
        by_cases hn0 : n = 0
        · simp [hn0]
        · exact Nat.lt_log2_self
      calc c * (n + 1) < 2 ^ (Nat.log2 (c + 1) + 1) * 2 ^ (Nat.log2 n + 1) :=
            Nat.mul_lt_mul_of_lt_of_le (by omega) hn (Nat.two_pow_pos _)
        _ = 2 ^ (Nat.log2 (c + 1) + Nat.log2 n + 2) := by
            rw [← pow_add]; congr 1; omega
        _ < 2 ^ (Nat.log2 (c + 1) + Nat.log2 n + 3) :=
            Nat.pow_lt_pow_right one_lt_two (by omega)
    have hlog := (Nat.log2_lt h0).mpr hlt
    omega

theorem take_natBits_of_lt {idx w capI : ℕ} (hidx : idx < 2 ^ w) (hw : w ≤ capI) :
    decFixed ((Nat.bits idx).take capI) = idx := by
  have hlen : (Nat.bits idx).length ≤ capI := by
    rw [Nat.size_eq_bits_len]
    exact (Nat.size_le.mpr hidx).trans hw
  rw [List.take_of_length_le hlen, decFixed_natBits]

theorem satWBits_le_capI (cW n : ℕ) : satWBits cW n ≤ 4 * cW * (Nat.size n + 1) := by
  rw [satWBits_eq]
  have := size_succ_le_size_add_one n
  nlinarith

theorem satBaseOff_eqs (pN pFree : Polynomial ℕ) (n : ℕ)
    (hL : pN.eval n * satL n ≤ pFree.eval n) :
    satBaseOff pN (pFree + pN) n + pN.eval n * satL n = (pFree + pN).eval n ∧
    satBaseOff pN (pFree + pN) n + pN.eval n * satL' n = pFree.eval n := by
  have hev : (pFree + pN).eval n = pFree.eval n + pN.eval n := by simp
  have hL' : satL' n + 1 = satL n := satL'_add_one n
  have hmul : pN.eval n * satL' n + pN.eval n = pN.eval n * satL n := by
    calc pN.eval n * satL' n + pN.eval n
        = pN.eval n * (satL' n + 1) := by ring
      _ = pN.eval n * satL n := by rw [hL']
  rw [satBaseOff_eq]
  rw [hev]
  omega

theorem getReg_pack8_0 {w a0 a1 a2 a3 a4 a5 a6 a7 : ℕ} (h : a0 < 2 ^ w) :
    getReg w (pack8 w a0 a1 a2 a3 a4 a5 a6 a7) 0 = a0 :=
  getReg_packRegs (vs := [a0, a1, a2, a3, a4, a5, a6, a7]) (slot := 0) (by simp) h

theorem getReg_pack8_1 {w a0 a1 a2 a3 a4 a5 a6 a7 : ℕ} (h : a1 < 2 ^ w) :
    getReg w (pack8 w a0 a1 a2 a3 a4 a5 a6 a7) 1 = a1 :=
  getReg_packRegs (vs := [a0, a1, a2, a3, a4, a5, a6, a7]) (slot := 1) (by simp) h

theorem getReg_pack8_2 {w a0 a1 a2 a3 a4 a5 a6 a7 : ℕ} (h : a2 < 2 ^ w) :
    getReg w (pack8 w a0 a1 a2 a3 a4 a5 a6 a7) 2 = a2 :=
  getReg_packRegs (vs := [a0, a1, a2, a3, a4, a5, a6, a7]) (slot := 2) (by simp) h

theorem getReg_pack8_3 {w a0 a1 a2 a3 a4 a5 a6 a7 : ℕ} (h : a3 < 2 ^ w) :
    getReg w (pack8 w a0 a1 a2 a3 a4 a5 a6 a7) 3 = a3 :=
  getReg_packRegs (vs := [a0, a1, a2, a3, a4, a5, a6, a7]) (slot := 3) (by simp) h

theorem getReg_pack8_4 {w a0 a1 a2 a3 a4 a5 a6 a7 : ℕ} (h : a4 < 2 ^ w) :
    getReg w (pack8 w a0 a1 a2 a3 a4 a5 a6 a7) 4 = a4 :=
  getReg_packRegs (vs := [a0, a1, a2, a3, a4, a5, a6, a7]) (slot := 4) (by simp) h

theorem getReg_pack8_5 {w a0 a1 a2 a3 a4 a5 a6 a7 : ℕ} (h : a5 < 2 ^ w) :
    getReg w (pack8 w a0 a1 a2 a3 a4 a5 a6 a7) 5 = a5 :=
  getReg_packRegs (vs := [a0, a1, a2, a3, a4, a5, a6, a7]) (slot := 5) (by simp) h

theorem getReg_pack8_6 {w a0 a1 a2 a3 a4 a5 a6 a7 : ℕ} (h : a6 < 2 ^ w) :
    getReg w (pack8 w a0 a1 a2 a3 a4 a5 a6 a7) 6 = a6 :=
  getReg_packRegs (vs := [a0, a1, a2, a3, a4, a5, a6, a7]) (slot := 6) (by simp) h

theorem getReg_pack8_7 {w a0 a1 a2 a3 a4 a5 a6 a7 : ℕ} (h : a7 < 2 ^ w) :
    getReg w (pack8 w a0 a1 a2 a3 a4 a5 a6 a7) 7 = a7 :=
  getReg_packRegs (vs := [a0, a1, a2, a3, a4, a5, a6, a7]) (slot := 7) (by simp) h

theorem satR0_uLen_pack8 (cW n a0 a1 a2 a3 a4 a5 a6 a7 : ℕ) :
    (pack8 (satWBits cW n) a0 a1 a2 a3 a4 a5 a6 a7).length ≤ 16 * cW * (Nat.size n + 1) := by
  rw [length_pack8]; exact satWBits_mul_le cW n

theorem satR0_uLen_le_uBound (cW n a0 a1 a2 a3 a4 a5 a6 a7 : ℕ) :
    (pack8 (satWBits cW n) a0 a1 a2 a3 a4 a5 a6 a7).length ≤
      32 * (cW + 1) * (Nat.size n + 1) := by
  have := satR0_uLen_pack8 cW n a0 a1 a2 a3 a4 a5 a6 a7; nlinarith

theorem foldl_zipIdx_range {σ : Type*} (f : σ → ℕ → Bool → σ) (g : ℕ → Bool)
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
      congr 1
      ext st j
      simp [Nat.add_assoc, Nat.add_comm 1 j]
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

theorem foldl_zipIdx_take_range {σ : Type*} (f : σ → ℕ → Bool → σ) (g : ℕ → Bool)
    (init : σ) {k i : ℕ} (hi : i ≤ k) :
    ((((List.range k).map g).zipIdx).take i).foldl (fun st p => f st p.2 p.1) init =
      (List.range i).foldl (fun st idx => f st idx (g idx)) init := by
  have htk : (((List.range k).map g).zipIdx).take i = ((List.range i).map g).zipIdx := by
    refine List.ext_getElem (by simp; omega) fun j h1 h2 => ?_
    simp only [List.getElem_take, List.getElem_zipIdx, List.getElem_map, List.getElem_range]
  rw [htk]
  exact foldl_zipIdx_range f g init i

theorem foldl_range_add {σ : Type*} (f : σ → ℕ → σ) (s : σ) (a b : ℕ) :
    (List.range (a + b)).foldl f s =
      (List.range b).foldl (fun st d => f st (a + d)) ((List.range a).foldl f s) := by
  rw [List.range_add, List.foldl_append, List.foldl_map]

theorem foldl_range_succ {σ : Type*} (f : σ → ℕ → σ) (s : σ) (a : ℕ) :
    (List.range (a + 1)).foldl f s = f ((List.range a).foldl f s) a := by
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

end SatTraceHelpers

/-! ### 2. End-Aligned Block Decomposition Helpers -/

section BlockDecomp

/-- Untouched prefix of `τ₀` before the `N` blocks. -/
@[expose] def satUntouch (base : ℕ) (τ₀ : List Bool) : List Bool := τ₀.take base

/-- `i`-th uncompressed block of `τ₀` (`L` bits). -/
@[expose] def satBlk (base L : ℕ) (τ₀ : List Bool) (i : ℕ) : List Bool :=
  (τ₀.drop (base + i * L)).take L

/-- `i`-th compressed block using threshold index `j`. -/
@[expose] def satCBlk (base L hLen B : ℕ) (τ₀ : List Bool) (i j : ℕ) : List Bool :=
  let blk := satBlk base L τ₀ i
  encFixed hLen j ++ blk.take (j * B) ++ blk.drop ((j + 1) * B)

/-- Concatenation of `untouch` and the first `k` compressed blocks. -/
@[expose] def satCompPref (base L hLen B : ℕ) (τ₀ : List Bool) (js : ℕ → ℕ) (k : ℕ) : List Bool :=
  satUntouch base τ₀ ++ (List.range k).flatMap fun i => satCBlk base L hLen B τ₀ i (js i)

theorem satCompPref_eq (base L hLen B : ℕ) (τ₀ : List Bool) (js : ℕ → ℕ) (k : ℕ) :
    satCompPref base L hLen B τ₀ js k =
      satUntouch base τ₀ ++ (List.range k).flatMap fun i => satCBlk base L hLen B τ₀ i (js i) :=
  rfl

/-- Concatenation of the remaining `N - k` uncompressed blocks `k .. N - 1`. -/
@[expose] def satRawSuf (base N L : ℕ) (τ₀ : List Bool) (k : ℕ) : List Bool :=
  (List.range (N - k)).flatMap fun d => satBlk base L τ₀ (k + d)

theorem length_satUntouch {base : ℕ} {τ₀ : List Bool} (hbase : base ≤ τ₀.length) :
    (satUntouch base τ₀).length = base := by
  simp [satUntouch, List.length_take, hbase]

theorem length_satBlk {base L : ℕ} {τ₀ : List Bool} (i : ℕ)
    (hi : base + (i + 1) * L ≤ τ₀.length) :
    (satBlk base L τ₀ i).length = L := by
  simp only [satBlk, List.length_take, List.length_drop]
  have : (i + 1) * L = i * L + L := by ring
  omega

theorem length_satCBlk {base L hLen B : ℕ} {τ₀ : List Bool} (i j : ℕ) (hB : B = hLen + 1)
    (hi : base + (i + 1) * L ≤ τ₀.length) (hj : (j + 1) * B ≤ L) :
    (satCBlk base L hLen B τ₀ i j).length = L - 1 := by
  have hbl := length_satBlk i hi
  simp only [satCBlk, List.length_append, length_encFixed, List.length_take, List.length_drop, hbl]
  have h1 : (j + 1) * B = j * B + B := by ring
  omega

theorem satCompPref_zero (base L hLen B : ℕ) (τ₀ : List Bool) (js : ℕ → ℕ) :
    satCompPref base L hLen B τ₀ js 0 = satUntouch base τ₀ := by
  simp [satCompPref]

theorem satCompPref_succ (base L hLen B : ℕ) (τ₀ : List Bool) (js : ℕ → ℕ) (k : ℕ) :
    satCompPref base L hLen B τ₀ js (k + 1) =
      satCompPref base L hLen B τ₀ js k ++ satCBlk base L hLen B τ₀ k (js k) := by
  simp [satCompPref, List.range_succ, List.flatMap_append, List.append_assoc]

theorem length_satCompPref {base L hLen B : ℕ} {τ₀ : List Bool} {js : ℕ → ℕ} (k : ℕ)
    (hB : B = hLen + 1) (hL : 1 ≤ L) (hk : base + k * L ≤ τ₀.length)
    (hjs : ∀ i < k, (js i + 1) * B ≤ L) :
    (satCompPref base L hLen B τ₀ js k).length = base + k * (L - 1) := by
  induction k with
  | zero =>
    rw [satCompPref_zero, zero_mul, add_zero]
    exact length_satUntouch (by omega)
  | succ k ih =>
    rw [satCompPref_succ, List.length_append,
      ih (by nlinarith) (fun i hi => hjs i (by omega)),
      length_satCBlk k (js k) hB (by omega) (hjs k (Nat.lt_succ_self k))]
    have : (k + 1) * (L - 1) = k * (L - 1) + (L - 1) := by ring
    omega

theorem satRawSuf_N (base N L : ℕ) (τ₀ : List Bool) : satRawSuf base N L τ₀ N = [] := by
  simp [satRawSuf]

theorem satRawSuf_cons {base N L : ℕ} {τ₀ : List Bool} {k : ℕ} (hk : k < N) :
    satRawSuf base N L τ₀ k = satBlk base L τ₀ k ++ satRawSuf base N L τ₀ (k + 1) := by
  unfold satRawSuf
  have heq : N - k = (N - (k + 1)) + 1 := by omega
  rw [heq, List.range_succ_eq_map, List.flatMap_cons, add_zero, List.flatMap_map]
  congr 1
  refine List.flatMap_congr fun d _ => ?_
  congr 1; omega

theorem length_satRawSuf {base N L : ℕ} {τ₀ : List Bool} {k : ℕ}
    (hN : base + N * L ≤ τ₀.length) (hk : k ≤ N) :
    (satRawSuf base N L τ₀ k).length = (N - k) * L := by
  have hrec : ∀ d k, k + d = N → (satRawSuf base N L τ₀ k).length = d * L := by
    intro d
    induction d with
    | zero =>
      intro k h; have : k = N := by omega
      subst this; simp [satRawSuf_N]
    | succ d ih =>
      intro k h
      have hblk := length_satBlk (base := base) (L := L) (τ₀ := τ₀) k (by
        have : (k + 1) * L ≤ N * L := Nat.mul_le_mul_right L (by omega)
        omega)
      rw [satRawSuf_cons (by omega), List.length_append, hblk, ih (k + 1) (by omega)]
      ring
  exact hrec (N - k) k (by omega)

theorem satUntouch_append_satRawSuf_zero {base N L : ℕ} {τ₀ : List Bool}
    (hcat : base + N * L = τ₀.length) :
    satUntouch base τ₀ ++ satRawSuf base N L τ₀ 0 = τ₀ := by
  have hrec : ∀ d ≤ N, τ₀.take (base + (N - d) * L) ++ satRawSuf base N L τ₀ (N - d) = τ₀ := by
    intro d
    induction d with
    | zero =>
      intro _
      rw [Nat.sub_zero, satRawSuf_N, List.append_nil, hcat, List.take_length]
    | succ d ih =>
      intro hd
      have hk : N - (d + 1) < N := by omega
      have hsucc : N - (d + 1) + 1 = N - d := by omega
      rw [satRawSuf_cons hk, hsucc, ← List.append_assoc]
      have hjoin : τ₀.take (base + (N - (d + 1)) * L) ++ satBlk base L τ₀ (N - (d + 1)) =
          τ₀.take (base + (N - d) * L) := by
        unfold satBlk
        have h1 : base + (N - d) * L = (base + (N - (d + 1)) * L) + L := by
          calc base + (N - d) * L = base + ((N - (d + 1)) + 1) * L := by rw [hsucc]
            _ = (base + (N - (d + 1)) * L) + L := by ring
        rw [h1]
        exact (List.take_add (l := τ₀) (i := base + (N - (d + 1)) * L) (j := L)).symm
      rw [hjoin]
      exact ih (by omega)
  simpa [satUntouch] using hrec N le_rfl

theorem drop_take_satBlk_of_compPref {base N L hLen B : ℕ} {τ₀ : List Bool}
    {js : ℕ → ℕ} {k : ℕ} {trail : List Bool}
    (hB : B = hLen + 1) (hL : 1 ≤ L) (hN : base + N * L ≤ τ₀.length) (hk : k < N)
    (hjs : ∀ i < k, (js i + 1) * B ≤ L) :
    (((satCompPref base L hLen B τ₀ js k ++ satRawSuf base N L τ₀ k ++ trail).drop
      (base + k * (L - 1))).take L) = satBlk base L τ₀ k := by
  have hpLen := length_satCompPref (base := base) (L := L) (hLen := hLen) (B := B) (τ₀ := τ₀)
    (js := js) k hB hL (by have : k * L ≤ N * L := Nat.mul_le_mul_right L hk.le; omega) hjs
  have hbLen := length_satBlk (base := base) (L := L) (τ₀ := τ₀) k
    (by have : (k + 1) * L ≤ N * L := Nat.mul_le_mul_right L hk; omega)
  rw [satRawSuf_cons hk, List.append_assoc, List.append_assoc,
    List.drop_append, hpLen, Nat.sub_self, List.drop_zero,
    ← hpLen, List.drop_length, List.nil_append,
    List.take_append_of_le_length hbLen.ge, List.take_of_length_le hbLen.le]

theorem drop_take_satCBlk_of_compPref {base L hLen B : ℕ} {τ₀ : List Bool}
    {js : ℕ → ℕ} {k i : ℕ} {suf : List Bool}
    (hB : B = hLen + 1) (hL : 1 ≤ L) (hK : base + k * L ≤ τ₀.length)
    (hik : i < k) (hjs : ∀ r < k, (js r + 1) * B ≤ L) :
    (((satCompPref base L hLen B τ₀ js k ++ suf).drop (base + i * (L - 1))).take (L - 1)) =
      satCBlk base L hLen B τ₀ i (js i) := by
  have hsplit : satCompPref base L hLen B τ₀ js k =
      satCompPref base L hLen B τ₀ js i ++
        satCBlk base L hLen B τ₀ i (js i) ++
        (List.range (k - (i + 1))).flatMap fun d =>
          satCBlk base L hLen B τ₀ (i + 1 + d) (js (i + 1 + d)) := by
    have hk_eq : k = (i + 1) + (k - (i + 1)) := by omega
    conv_lhs => rw [hk_eq]
    unfold satCompPref
    rw [List.range_add, List.flatMap_append, List.flatMap_map, List.range_succ,
      List.flatMap_append, List.flatMap_singleton, ← List.append_assoc, ← List.append_assoc]
  have hpLen := length_satCompPref (base := base) (L := L) (hLen := hLen) (B := B) (τ₀ := τ₀)
    (js := js) i hB hL (by have : i * L ≤ k * L := Nat.mul_le_mul_right L hik.le; omega)
    (fun r hr => hjs r (by omega))
  have hcLen := length_satCBlk (base := base) (L := L) (hLen := hLen) (B := B) (τ₀ := τ₀)
    i (js i) hB (by have : (i + 1) * L ≤ k * L := Nat.mul_le_mul_right L hik; omega) (hjs i hik)
  rw [hsplit, List.append_assoc, List.append_assoc, List.drop_append, hpLen, Nat.sub_self,
    List.drop_zero, ← hpLen, List.drop_length, List.nil_append,
    List.take_append_of_le_length hcLen.ge, List.take_of_length_le hcLen.le]

theorem drop_take_hdr_of_compPref {base L hLen B : ℕ} {τ₀ : List Bool}
    {js : ℕ → ℕ} {k i : ℕ} {suf : List Bool}
    (hB : B = hLen + 1) (hL : 1 ≤ L) (hhLen : hLen ≤ L - 1) (hK : base + k * L ≤ τ₀.length)
    (hik : i < k) (hjs : ∀ r < k, (js r + 1) * B ≤ L) :
    (((satCompPref base L hLen B τ₀ js k ++ suf).drop (base + i * (L - 1))).take hLen) =
      encFixed hLen (js i) := by
  have h1 := drop_take_satCBlk_of_compPref (suf := suf) hB hL hK hik hjs
  have htk : ((satCompPref base L hLen B τ₀ js k ++ suf).drop (base + i * (L - 1))).take hLen =
      ((((satCompPref base L hLen B τ₀ js k ++ suf).drop (base + i * (L - 1))).take (L - 1)).take
        hLen) := by
    rw [List.take_take, Nat.min_eq_left hhLen]
  rw [htk, h1]
  unfold satCBlk
  rw [List.append_assoc, List.take_append_of_le_length (by rw [length_encFixed]),
    List.take_of_length_le (by rw [length_encFixed])]

/-- Threshold-witness predicate for a compressed block `i`. -/
@[expose] def IsSatThresh (base L B : ℕ) (φ : CNF ℕ) (τ₀ : List Bool) (i jT : ℕ) : Prop :=
  let n := (encCNF φ).length
  jT < satM n ∧ ∃ wMin ≤ satWMax n,
    (∃ y, y.length = satM n ∧ satCanonical (satM n) φ y = true ∧
      y.getD jT false = true ∧ weightSum (satM n) B (satBlk base L τ₀ i) y = wMin) ∧
    (∃ y, y.length = satM n ∧ satCanonical (satM n) φ y = true ∧
      y.getD jT false = false ∧ weightSum (satM n) B (satBlk base L τ₀ i) y = wMin) ∧
    (∀ y, y.length = satM n → satCanonical (satM n) φ y = true →
      wMin ≤ weightSum (satM n) B (satBlk base L τ₀ i) y)

/-- Isolating-witness predicate for an uncompressed block `k`. -/
@[expose] def IsSatIso (base L B : ℕ) (φ : CNF ℕ) (τ₀ : List Bool) (k wMin : ℕ)
    (yStar : List Bool) : Prop :=
  let n := (encCNF φ).length
  wMin ≤ satWMax n ∧ yStar.length = satM n ∧ satCanonical (satM n) φ yStar = true ∧
    weightSum (satM n) B (satBlk base L τ₀ k) yStar = wMin ∧
    (∀ y, y.length = satM n → satCanonical (satM n) φ y = true →
      weightSum (satM n) B (satBlk base L τ₀ k) y = wMin → y = yStar) ∧
    (∀ j < satM n, yStar.getD j false = true ↔
      ∃ y, y.length = satM n ∧ satCanonical (satM n) φ y = true ∧
        y.getD j false = true ∧ weightSum (satM n) B (satBlk base L τ₀ k) y = wMin)

end BlockDecomp

end Papers.arxiv_2512_09374
