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

public import Papers.arxiv_2512_09374.CatalyticHashCompressCompile
public import Papers.arxiv_2512_09374.ReachabilityCatalyticBackend
public import Papers.arxiv_2512_09374.ReachabilityCatalyticCore
public import Papers.arxiv_2512_09374.ReachabilityDoubleCountDefs
public import Papers.arxiv_2512_09374.UnambiguousClasses
import CslibFrontier.Computability.Complexity.Problems.STCON.Completeness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Simps.Basic

/-!
# Auxiliary Estimates and Helpers for the Compiled Reachability Oracle (`log2.tex`)

Provides `reachGraphOfInput`, `reachGraphOfInput_reachable_iff`, `log2Succ_ptls`,
`reachInit_run_valid`, and flat-parameter polynomial / space arithmetic bounds used by
`ReachabilityCatalyticOracle.lean`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeNTM.ConfigurationGraph
open Cslib Cslib.Complexity

/-! ### 1. Power-of-2 Configuration Graph, Bit-Slice Helpers, and `log2Succ_ptls` -/

section ReachHelpers

/-- Power-of-2 padded configuration layered digraph of `ntm` at radix exponent `D` on `x`. -/
@[simps -isSimp, expose] noncomputable def reachGraphOfInput {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (D : ℕ) (x : List Bool) : RectLayeredDigraph where
  width := vertexBound (k := k) (radix D x.length) + 1
  depth := 2 ^ (Nat.log2 (vertexBound (k := k) (radix D x.length)) + 1)
  hwidth := Nat.succ_pos _
  edge _ u v := decide (u = v) || STCON.sinkAdj ntm D x u v

private theorem rectLayered_path_iff {G1 G2 : RectLayeredDigraph}
    (hw : G1.width = G2.width) (hd : G1.depth = G2.depth)
    (he : ∀ l < G1.depth, ∀ u < G1.width, ∀ v < G1.width, G1.edge l u v = G2.edge l u v)
    (a1 b1 : Fin (G1.depth + 1) × Fin G1.width)
    (a2 b2 : Fin (G2.depth + 1) × Fin G2.width)
    (ha1 : a1.1.val = a2.1.val) (ha2 : a1.2.val = a2.2.val)
    (hb1 : b1.1.val = b2.1.val) (hb2 : b1.2.val = b2.2.val) :
    Nonempty (G1.toLayeredDigraph.Path a1 b1) ↔ Nonempty (G2.toLayeredDigraph.Path a2 b2) := by
  let mapV : Fin (G1.depth + 1) × Fin G1.width → Fin (G2.depth + 1) × Fin G2.width :=
    fun p => (⟨p.1.val, hd ▸ p.1.isLt⟩, ⟨p.2.val, hw ▸ p.2.isLt⟩)
  let invV : Fin (G2.depth + 1) × Fin G2.width → Fin (G1.depth + 1) × Fin G1.width :=
    fun p => (⟨p.1.val, hd.symm ▸ p.1.isLt⟩, ⟨p.2.val, hw.symm ▸ p.2.isLt⟩)
  have hfwd : ∀ {x y}, G1.toLayeredDigraph.Path x y →
      G2.toLayeredDigraph.Path (mapV x) (mapV y) := by
    let _ := G1.toLayeredDigraph.toQuiver; let _ := G2.toLayeredDigraph.toQuiver
    intro x y p
    induction p with
    | nil => exact .nil
    | @cons u v q e ih =>
      have hadj : G2.toLayeredDigraph.Adj (mapV u) (mapV v) := by
        obtain ⟨h1, h2⟩ := e.down
        have huD : u.1.val < G1.depth := by
          have := v.1.isLt; change v.1.val = u.1.val + 1 at h1; omega
        refine ⟨h1, ?_⟩
        change G2.edge u.1.val u.2.val v.2.val = true
        rw [← he u.1.val huD u.2.val u.2.isLt v.2.val v.2.isLt]; exact h2
      exact ih.cons ⟨hadj⟩
  have hbwd : ∀ {x y}, G2.toLayeredDigraph.Path x y →
      G1.toLayeredDigraph.Path (invV x) (invV y) := by
    let _ := G1.toLayeredDigraph.toQuiver; let _ := G2.toLayeredDigraph.toQuiver
    intro x y p
    induction p with
    | nil => exact .nil
    | @cons u v q e ih =>
      have hadj : G1.toLayeredDigraph.Adj (invV u) (invV v) := by
        obtain ⟨h1, h2⟩ := e.down
        have huD : u.1.val < G1.depth := by
          have := v.1.isLt; change v.1.val = u.1.val + 1 at h1; omega
        refine ⟨h1, ?_⟩
        change G1.edge u.1.val u.2.val v.2.val = true
        rw [he u.1.val huD u.2.val (hw.symm ▸ u.2.isLt) v.2.val (hw.symm ▸ v.2.isLt)]; exact h2
      exact ih.cons ⟨hadj⟩
  have haF : mapV a1 = a2 := Prod.ext (Fin.ext ha1) (Fin.ext ha2)
  have hbF : mapV b1 = b2 := Prod.ext (Fin.ext hb1) (Fin.ext hb2)
  have haB : invV a2 = a1 := Prod.ext (Fin.ext ha1.symm) (Fin.ext ha2.symm)
  have hbB : invV b2 = b1 := Prod.ext (Fin.ext hb1.symm) (Fin.ext hb2.symm)
  exact ⟨fun ⟨p⟩ => ⟨by simpa only [haF, hbF] using hfwd p⟩,
    fun ⟨p⟩ => ⟨by simpa only [haB, hbB] using hbwd p⟩⟩

theorem reachGraphOfInput_reachable_iff {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (c : ℕ) (x : List Bool) :
    let D := radixExponent State c
    let G := reachGraphOfInput ntm D x
    let vB := vertexBound (k := k) (radix D x.length)
    let a : Fin (G.depth + 1) × Fin G.width :=
      (⟨0, Nat.succ_pos _⟩,
        ⟨startID ntm (radix D x.length),
          (STCON.startID_lt_vertexBound ntm c x.length).trans (Nat.lt_succ_self _)⟩)
    let b : Fin (G.depth + 1) × Fin G.width :=
      (⟨G.depth, Nat.lt_succ_self _⟩, ⟨vB, Nat.lt_succ_self _⟩)
    Nonempty (G.toLayeredDigraph.Path a b) ↔ STCON.configurationInstance ntm c x ∈ STCON := by
  intro D G vB a b
  set I := STCON.configurationInstance ntm c x
  rw [← paddedLayeredDigraph_reachable_iff I]
  have hd : G.depth = (paddedLayeredDigraph I).depth := by
    simp [G, reachGraphOfInput_depth, paddedLayeredDigraph_depth, stconLogDepth_eq, I,
      STCON.configurationInstance, D]
  refine rectLayered_path_iff (G1 := G) (G2 := paddedLayeredDigraph I) rfl hd
    (fun _ _ u hu v hv => ?_) a b
    (⟨0, Nat.succ_pos _⟩, I.s) (⟨(paddedLayeredDigraph I).depth, Nat.lt_succ_self _⟩, I.t)
    rfl rfl hd rfl
  have hu' : u < I.n := hu
  have hv' : v < I.n := hv
  simp only [G, reachGraphOfInput_edge, paddedLayeredDigraph_edge, hu', hv', ↓reduceDIte]
  rfl

theorem nat_log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right h

private theorem decodeHashWord_cons' (b : Bool) (ws : List Bool) :
    decodeHashWord (b :: ws) = (if b then 1 else 0) + 2 * decodeHashWord ws := by
  rw [decodeHashWord_eq_sum, decodeHashWord_eq_sum, List.length_cons]
  have h1 : Finset.range (ws.length + 1) =
      insert 0 ((Finset.range ws.length).image (· + 1)) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
    cases x with
    | zero => simp
    | succ k => simp
  rw [h1, Finset.filter_insert]
  have h0not : 0 ∉ ((Finset.range ws.length).image (· + 1)).filter
      (fun j => (b :: ws).getD j false) := by
    simp [Finset.mem_filter, Finset.mem_image]
  have himg : ((Finset.range ws.length).image (· + 1)).filter (fun j => (b :: ws).getD j false) =
      ((Finset.range ws.length).filter (fun j => ws.getD j false)).image (· + 1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨k, hk, rfl⟩, hget⟩; exact ⟨k, ⟨hk, hget⟩, rfl⟩
    · rintro ⟨k, ⟨hk, hget⟩, rfl⟩; exact ⟨⟨k, hk, rfl⟩, hget⟩
  have hsum : ∑ j ∈ ((Finset.range ws.length).filter (fun j => ws.getD j false)).image (· + 1),
      2 ^ j = 2 * ∑ j ∈ (Finset.range ws.length).filter (fun j => ws.getD j false), 2 ^ j := by
    rw [Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
  cases b
  · have hbf : (false :: ws).getD 0 false = false := rfl
    rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [himg, hsum]
  · have hbt : (true :: ws).getD 0 false = true := rfl
    rw [hbt]; simp only [↓reduceIte]
    rw [Finset.sum_insert h0not, himg, hsum, pow_zero]

theorem encodeHashWord_decodeHashWord (w : List Bool) :
    encodeHashWord w.length (decodeHashWord w) = w := by
  induction w with
  | nil => rfl
  | cons b ws ih =>
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    rw [length_encodeHashWord] at hi1
    have hgi : (encodeHashWord (b :: ws).length (decodeHashWord (b :: ws)))[i] =
        (decodeHashWord (b :: ws)).testBit i := by
      have h1 := getElem?_encodeHashWord (b := (b :: ws).length) (h := decodeHashWord (b :: ws)) hi1
      rw [List.getElem?_eq_getElem (by simpa using hi1)] at h1
      exact Option.some.inj h1
    rw [hgi, decodeHashWord_cons']
    cases i with
    | zero => cases b <;> simp [Nat.testBit_zero]
    | succ j =>
      have hj : j < ws.length := by simpa using hi2
      have hdiv : ((if b then 1 else 0) + 2 * decodeHashWord ws) / 2 = decodeHashWord ws := by
        cases b <;> simp; omega
      rw [Nat.testBit_succ, hdiv]
      have hprev := congrArg (fun l => l[j]?) ih
      rw [getElem?_encodeHashWord hj, List.getElem?_eq_getElem hj] at hprev
      simpa using Option.some.inj hprev

theorem drop_encodeHashList (b : ℕ) (hs : List ℕ) (i : ℕ) (hi : i < hs.length) :
    ∃ rest, (encodeHashList b hs).drop (i * b) = encodeHashWord b (hs.getD i 0) ++ rest := by
  induction hs generalizing i with
  | nil => simp at hi
  | cons h rest ih =>
    cases i with
    | zero => exact ⟨encodeHashList b rest, by simp [encodeHashList_eq]⟩
    | succ j =>
      have hj : j < rest.length := by simpa using hi
      obtain ⟨r, hr⟩ := ih j hj
      refine ⟨r, ?_⟩
      have hadd : (j + 1) * b = b + j * b := by ring
      have hlen : (encodeHashWord b h).length = b := length_encodeHashWord b h
      have hdrop : (encodeHashWord b h ++ encodeHashList b rest).drop (b + j * b) =
          (encodeHashList b rest).drop (j * b) := by
        rw [List.drop_append, hlen, List.drop_of_length_le (by omega), List.nil_append,
          Nat.add_sub_cancel_left]
      change (encodeHashWord b h ++ encodeHashList b rest).drop ((j + 1) * b) =
        encodeHashWord b ((h :: rest).getD (j + 1) 0) ++ r
      rw [hadd, hdrop]; simpa [encodeHashList_eq] using hr

theorem layerLevel_two_pow (k : ℕ) : layerLevel (2 ^ k) = k + 1 := by
  have h1 : k < layerLevel (2 ^ k) := by
    have hd := (two_pow_dvd_iff_layerLevel k (2 ^ k)).mp (dvd_refl _)
    exact hd.resolve_left (by positivity)
  have h2 : ¬(k + 1 < layerLevel (2 ^ k)) := by
    intro hgt
    have hd := (two_pow_dvd_iff_layerLevel (k + 1) (2 ^ k)).mpr (Or.inr hgt)
    have hle := Nat.le_of_dvd (by positivity) hd
    have hlt : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k)
    omega
  omega

theorem boundedExec_mono_pos {σ : Type*} {M : StackNondetQM σ} {encS : σ ↪ List Bool}
    {input : List Bool} {Smax PosMax PosMax' : ℕ} {useStack : Bool} {fuel : ℕ}
    {s : σ} {stk : List Bool}
    (h : M.BoundedExec encS input Smax PosMax useStack fuel s stk) (hle : PosMax ≤ PosMax') :
    M.BoundedExec encS input Smax PosMax' useStack fuel s stk := by
  induction h with
  | emitAccept hs ha => exact .emitAccept hs ha
  | emitReject hs ha => exact .emitReject hs ha
  | nop hs ha _ ih => exact .nop hs ha ih
  | branch hs ha _ _ ihF ihT => exact .branch hs ha ihF ihT
  | readInput hs ha hp _ ih => exact .readInput hs ha (hp.trans hle) ih
  | push hs ha hu _ ih => exact .push hs ha hu ih
  | popNil hs ha hu _ ih => exact .popNil hs ha hu ih
  | popCons hs ha hu _ ih => exact .popCons hs ha hu ih

/-- `n ↦ Nat.log2 n + 1` is computable in simultaneous polynomial time and linear space. -/
theorem log2Succ_ptls :
    PolyTimeLinSpace (fun n : ℕ => Nat.log2 n + 1) encNat encNat := by
  have hstep : ComputableInO (fun p : ℕ × Bool => p.1 + 1) (encPair encNat encBool) encNat
      (fun p => ((encPair encNat encBool p).length + 1) ^ 2)
      (fun p => (encPair encNat encBool p).length + 1) := by
    have h1 := ComputableInO.natAdd.comp
      ((ComputableInO.fst encNat encBool).prod (ComputableInO.const (encMid := encNat) 1))
    refine h1.mono 16 (fun p => ?_) (fun p => ?_)
    · have h1c : (encNat 1).length = 1 := by decide
      set K := (encPair encNat encBool p).length + 1
      have hKdef : K = 2 * (encNat p.1).length + 3 := by
        dsimp only [K]; simp only [length_encPair, encBool_apply, List.length_singleton]
      have hlin : K ≤ K ^ 2 := Nat.le_self_pow two_ne_zero K
      have hsq : (2 * (encNat p.1).length + 1 + 1 + 1) ^ 2 ≤ K ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      simp only [length_encPair, encBool_apply, List.length_singleton, h1c]
      omega
    · simp only [length_encPair, encBool_apply, List.length_singleton,
        show (encNat 1).length = 1 by decide]
      omega
  have hfold_eq : ∀ (l : List Bool) (acc : ℕ), l.foldl (fun a _ => a + 1) acc = acc + l.length := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons _ xs ih => intro acc; simp [ih]; omega
  have hbits : ComputableInO (fun n : ℕ => n.bits) encNat encBits
      (fun n => (encNat n).length + 1) (fun n => (encNat n).length + 1) :=
    (ComputableInO.of_eq (f := fun n : ℕ => n.bits) (encIn := encNat) (encMid := encBits)
      fun _ => rfl).mono 2 (fun _ => by omega) (fun _ => by omega)
  have hfold := ComputableInO.foldl (encIn := encNat) (encA := encBool) (encL := encBits)
    (encB := encNat) (list := fun n => n.bits) (init := fun _ => 0) (step := fun a _ => a + 1)
    hbits (ComputableInO.const 0) hstep
    (R := fun n => 16 * ((encNat n).length + 1) ^ 2)
    (Q := fun n => 4 * ((encNat n).length + 1))
    (B := fun n => (encNat n).length + 1)
    (fun n i hi => by
      rw [hfold_eq, zero_add, List.length_take_of_le hi.le, length_encPair, encBool_apply,
        List.length_singleton]
      dsimp only
      have hlen : (encNat i).length ≤ i := by
        rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
      have hbn : n.bits.length = (encNat n).length := rfl
      have h1 : 2 * (encNat i).length + 1 + 1 + 1 ≤ 4 * ((encNat n).length + 1) := by omega
      calc _ ≤ (4 * ((encNat n).length + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = 16 * ((encNat n).length + 1) ^ 2 := by rw [mul_pow]; norm_num)
    (fun n i hi => by
      rw [hfold_eq, zero_add, List.length_take_of_le hi.le, length_encPair, encBool_apply,
        List.length_singleton]
      dsimp only
      have hlen : (encNat i).length ≤ i := by
        rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
      have hbn : n.bits.length = (encNat n).length := rfl
      omega)
    (fun n i hi => by
      rw [hfold_eq, zero_add, List.length_take_of_le hi]
      have hlen : (encNat i).length ≤ i := by
        rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
      have hbn : n.bits.length = (encNat n).length := rfl
      omega)
  have hsz : PolyTimeLinSpace (fun n : ℕ => n.size) encNat encNat := by
    refine ⟨3, (hfold.mono 64 (fun n => ?_) (fun n => ?_)).of_enc_eq fun n => ?_⟩
    · have hbn : n.bits.length = (encNat n).length := rfl
      set L := (encNat n).length + 1
      have hL1 : 1 ≤ L := Nat.succ_pos _
      have hL2 : L ≤ L ^ 2 := Nat.le_self_pow two_ne_zero L
      have hL3 : L ^ 2 ≤ L ^ 3 := Nat.pow_le_pow_right hL1 (by omega)
      simp only [encBits_apply, hbn]
      have hmul : L * (16 * L ^ 2 + L + (encNat n).length) ≤ 18 * L ^ 3 := by
        calc L * (16 * L ^ 2 + L + (encNat n).length)
            ≤ L * (16 * L ^ 2 + L ^ 2 + L ^ 2) := Nat.mul_le_mul_left L (by omega)
          _ = 18 * L ^ 3 := by ring
      change L + (encNat n).length + L * (16 * L ^ 2 + L + (encNat n).length) ≤ 64 * (L ^ 3 + 1)
      omega
    · have hbn : n.bits.length = (encNat n).length := rfl
      simp only [encBits_apply, hbn]; omega
    · rw [hfold_eq, zero_add, Nat.size_eq_bits_len]
  exact (PolyTimeLinSpace.iteDecide (hsz.eq (.const 0)) (.const 1) hsz).of_fun_eq fun n => by
    by_cases h0 : n = 0
    · subst h0; simp
    · have hszEq : n.size = Nat.log2 n + 1 := by
        have h1 : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le h0
        have h2 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
        have hle : n.size ≤ Nat.log2 n + 1 := Nat.size_le.mpr h2
        have hge : Nat.log2 n + 1 ≤ n.size := by
          by_contra hlt; push Not at hlt
          have := Nat.lt_size_self n
          have := Nat.pow_le_pow_right two_pos (by omega : n.size ≤ Nat.log2 n)
          omega
        omega
      simp [hszEq]

private theorem encHCHdrReadState_valid_le (inputLen L hlen n Δ b m cand cap PosMax : ℕ)
    (isEval : Bool)
    (hIn : inputLen ≤ PosMax) (hL : L ≤ PosMax) (hh : hlen ≤ PosMax) (_hP5 : 5 ≤ PosMax)
    (hLenN : (encNat n).length ≤ cap) (hLenΔ : (encNat Δ).length ≤ cap)
    (hLenB : (encNat b).length ≤ cap) (hLenM : (encNat m).length ≤ cap)
    (hLenC : (encNat cand).length ≤ cap) :
    (encHCHdrReadState
      ((4, inputLen, L, hlen, 5, 0), (0, 0, 1, true), (isEval, n, Δ, b, m, cand, hlen))).length ≤
      64 * (Nat.log2 PosMax + 1) + 64 * (cap + 2) + 128 := by
  have hB : ∀ z ≤ PosMax, (encNat z).length ≤ Nat.log2 PosMax + 1 := fun z hz =>
    (length_encNat_le_of_le hz).trans (length_encNat_le_log2_succ PosMax)
  have h4 : (encNat 4).length = 3 := by decide
  have h5 : (encNat 5).length = 3 := by decide
  have h0 : (encNat 0).length = 0 := by decide
  have h1 : (encNat 1).length = 1 := by decide
  have hIn' := hB inputLen hIn
  have hL' := hB L hL
  have hh' := hB hlen hh
  simp only [encHCHdrReadState_eq, encHCHdrCtrl_eq, encHCHdrAcc_eq, encHCHdrVals_eq, length_encPair,
    encBool_apply, List.length_singleton, h4, h5, h0, h1]
  omega

theorem reachInit_run_valid {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (D cHash cCap : ℕ) (hcCap : 1 ≤ cCap) (ΔFn : ℕ → ℕ)
    (isEval : Bool) (x : List Bool) (Δ b : ℕ) (hs : List ℕ) (cand : ℕ)
    (Bmax subSmax tPrime : ℕ)
    (hΔ1 : 1 ≤ Δ) (hΔFn : Δ ≤ ΔFn x.length) (hb1 : 1 ≤ b)
    (hbLe : b ≤ cHash * (Nat.log2 (hashCompQuery isEval x Δ b hs cand).length + 1))
    (hLenN : (encNat x.length).length ≤
      cCap * (Nat.log2 (hashCompQuery isEval x Δ b hs cand).length + 1) + 20)
    (hLenΔ : (encNat Δ).length ≤
      cCap * (Nat.log2 (hashCompQuery isEval x Δ b hs cand).length + 1) + 20)
    (hLenB : (encNat b).length ≤
      cCap * (Nat.log2 (hashCompQuery isEval x Δ b hs cand).length + 1) + 20)
    (hLenM : (encNat hs.length).length ≤
      cCap * (Nat.log2 (hashCompQuery isEval x Δ b hs cand).length + 1) + 20)
    (hLenC : (encNat cand).length ≤
      cCap * (Nat.log2 (hashCompQuery isEval x Δ b hs cand).length + 1) + 20)
    (hmEff : (if isEval then hs.length else hs.length + 1) ≤
      Nat.log2 (vertexBound (k := k) (radix D x.length)) + 1)
    (hEvLe : isEval = true →
      Nat.log2 (vertexBound (k := k) (radix D x.length)) + 1 ≤ hs.length * Δ)
    (hB_ge : ∀ n ≤ (hashCompQuery isEval x Δ b hs cand).length,
      let vB := vertexBound (k := k) (radix D n)
      let ℓ := Nat.log2 vB + 1
      let depth := 2 ^ ℓ
      let numV := (depth + 1) * (vB + 1)
      let r := (numV + 1) ^ 7
      2 * cwPrimeBase numV r ≤ Bmax ∧ 4 * (cwPrimeBase numV r) ^ 2 + 4 ≤ tPrime ∧
      4 ≤ Bmax ∧ ℓ ≤ Bmax ∧ depth ≤ Bmax ∧ r ≤ Bmax)
    (hB_def : 4 ≤ Bmax)
    (hSz :
      let input := hashCompQuery isEval x Δ b hs cand
      let cap := cCap * (Nat.log2 input.length + 1) + 20
      let Hmax := 64 * (Nat.log2 (input.length + 24 * cap + 30) + 1) + 64 * (cap + 2) + 128
      let Pmax := 8 * (Nat.log2 Bmax + 1) + 8
      32 * (Nat.log2 Bmax + 1) + 4 * Hmax + 4 * Pmax + 32 ≤ subSmax) :
    let input := hashCompQuery isEval x Δ b hs cand
    let L := Nat.log2 input.length + 1
    let cap := cCap * L + 20
    let PosMax := input.length + 24 * cap + 30
    let tHdr := input.length + L + 24 * cap + 30
    let hlen := (frame (encHCHdr (isEval, x.length, Δ, b, hs.length, cand))).length
    let vB := vertexBound (k := k) (radix D x.length)
    let ℓ := Nat.log2 vB + 1
    let depth := 2 ^ ℓ
    let mEff := if isEval then hs.length else hs.length + 1
    let blk := min ℓ (mEff * Δ)
    let numV := (depth + 1) * (vB + 1)
    let r := (numV + 1) ^ 7
    ∃ s1, DetSubRun encReachInitState reachInitDone reachInitAct
        (reachInitNext k D cHash cCap ΔFn) input subSmax PosMax
        (tHdr + 2 * Bmax + tPrime + 10) reachInitStart s1 ∧
      reachInitOk s1 = true ∧
      reachInitParams ntm D s1 =
        ((vB + 1, depth, 2 ^ blk, if isEval then 1 else 0, 0, startID ntm (radix D x.length),
          depth, vB, 0),
         ((hlen, x.length, Δ, b, hs.length),
          (cand, vB + 1, depth, cwPrime numV r, r, isEval))) := by
  intro input L cap PosMax tHdr hlen vB ℓ depth mEff blk numV r
  set Pmax := 8 * (Nat.log2 Bmax + 1) + 8
  have hDefP : (encPrimeSearchState (2, 2, false)).length ≤ Pmax :=
    length_encPrimeSearchState_le (by omega) (by omega)
  have hHdrRun := hcHdrRead_run_valid cCap hcCap isEval x Δ b hs cand
    hLenN hLenΔ hLenB hLenM hLenC
  set hS1 : HCHdrReadState :=
    ((4, input.length, L, hlen, 5, 0), (0, 0, 1, true),
      (isEval, x.length, Δ, b, hs.length, cand, hlen))
  have hInLenEq : input.length = hlen + x.length + hs.length * b := by
    have hfl : (encodeHashList b hs).length = hs.length * b := length_encodeHashList b hs
    simp [input, hashCompQuery_eq, hlen, encPair_apply, encBits_apply, hfl, Nat.add_assoc]
  have hLle : L ≤ PosMax := by have := Nat.log2_le_self input.length; dsimp only [L, PosMax]; omega
  have hHdrSz : (encHCHdrReadState hS1).length ≤
      64 * (Nat.log2 (input.length + 24 * cap + 30) + 1) + 64 * (cap + 2) + 128 :=
    encHCHdrReadState_valid_le input.length L hlen x.length Δ b hs.length cand cap PosMax isEval
      (by dsimp only [PosMax]; omega) hLle (by dsimp only [PosMax]; omega)
      (by dsimp only [PosMax]; omega) hLenN hLenΔ hLenB hLenM hLenC
  obtain ⟨s1, hContRun, _, hOkIff, hPar⟩ :=
    reachInit_from_hdr ntm D cHash cCap ΔFn input Bmax subSmax PosMax tPrime hS1
      rfl rfl rfl hB_ge hB_def hHdrSz hSz
  have hok : reachInitOk s1 = true := hOkIff.mpr (by
    change true = true ∧ x.length ≤ input.length ∧ 1 ≤ Δ ∧ Δ ≤ ΔFn x.length ∧ 1 ≤ b ∧
      b ≤ cHash * L ∧ hlen + x.length + hs.length * b ≤ input.length ∧ mEff ≤ ℓ ∧
      (isEval = true → ℓ ≤ hs.length * Δ)
    exact ⟨rfl, by omega, hΔ1, hΔFn, hb1, hbLe, by omega, hmEff, hEvLe⟩)
  refine ⟨s1, ?_, hok, hPar hok⟩
  have hFull := DetSubRun.embed
    (emb := fun hSt => ((0, false), hSt, (2, 2, false), (0, 1, 2, 0, 1, 0)))
    (doneT := reachInitDone) (actT := reachInitAct)
    (nextT := reachInitNext k D cHash cCap ΔFn) (tMax := subSmax) hHdrRun
    (fun hSt hh => (length_encReachInitState_le (Nat.zero_le _) (Nat.zero_le _) (by omega)
      (by omega) (Nat.zero_le _) (by omega) (Nat.zero_le _) hh hDefP).trans hSz)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ hnd => reachInitNext_stg0_not_done hnd)
    hContRun
  exact hFull.mono (le_of_eq (by dsimp only [tHdr, cap, L]; ring))

end ReachHelpers

/-! ### 2. Polynomial, Space, and Fuel Bounds -/

section ReachBounds

theorem ceil_rpow_mul_le_log1PlusAlpha {α : ℝ} (hα0 : 0 ≤ α) (m : ℕ) :
    ⌈((Nat.log2 m + 1 : ℕ) : ℝ) ^ α⌉₊ * (Nat.log2 m + 1) ≤ 2 * log1PlusAlpha α m := by
  have hL1 : (1 : ℝ) ≤ ((Nat.log2 m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (Nat.log2 m)
  set Lr : ℝ := ((Nat.log2 m + 1 : ℕ) : ℝ)
  have hrp : (1 : ℝ) ≤ Lr ^ α := Real.one_le_rpow hL1 hα0
  have hceil : (⌈Lr ^ α⌉₊ : ℝ) ≤ 2 * Lr ^ α := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ Lr ^ α by linarith)
    linarith
  have hpow : Lr ^ α * Lr = Lr ^ (1 + α) := by
    rw [Real.rpow_add (by linarith), Real.rpow_one, mul_comm]
  have hleC : Lr ^ (1 + α) ≤ (log1PlusAlpha α m : ℝ) := Nat.le_ceil _
  have hmul : (⌈Lr ^ α⌉₊ : ℝ) * Lr ≤ 2 * (log1PlusAlpha α m : ℝ) := by
    calc (⌈Lr ^ α⌉₊ : ℝ) * Lr
        ≤ (2 * Lr ^ α) * Lr := mul_le_mul_of_nonneg_right hceil (by linarith)
      _ = 2 * (Lr ^ α * Lr) := by ring
      _ = 2 * Lr ^ (1 + α) := by rw [hpow]
      _ ≤ 2 * (log1PlusAlpha α m : ℝ) := by linarith
  have hcast : ((⌈((Nat.log2 m + 1 : ℕ) : ℝ) ^ α⌉₊ * (Nat.log2 m + 1) : ℕ) : ℝ) ≤
      ((2 * log1PlusAlpha α m : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    exact hmul
  exact_mod_cast hcast

theorem log1PlusAlpha_le_poly {α : ℝ} (hα1 : α ≤ 1 / 2) (n : ℕ) :
    log1PlusAlpha α n ≤ (n + 2) ^ 2 := by
  have hL1 : (1 : ℝ) ≤ ((Nat.log2 n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (Nat.log2 n)
  have hLle : Nat.log2 n + 1 ≤ n + 2 := by have := Nat.log2_le_self n; omega
  have h1 : ((Nat.log2 n + 1 : ℕ) : ℝ) ^ (1 + α) ≤ ((n + 2 : ℕ) : ℝ) ^ (2 : ℕ) := by
    calc ((Nat.log2 n + 1 : ℕ) : ℝ) ^ (1 + α)
        ≤ ((Nat.log2 n + 1 : ℕ) : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      _ = ((Nat.log2 n + 1 : ℕ) : ℝ) ^ (2 : ℕ) := Real.rpow_natCast _ 2
      _ ≤ ((n + 2 : ℕ) : ℝ) ^ (2 : ℕ) := by gcongr
  have h2 : (((Nat.log2 n + 1 : ℕ) : ℝ) ^ (1 + α)) ≤ (((n + 2) ^ 2 : ℕ) : ℝ) := by
    simpa [Nat.cast_pow] using h1
  exact Nat.ceil_le.mpr h2

/-- Opaque constant `2 ^ 80`, preventing `whnf`/`omega` from expanding it in unary arithmetic. -/
def reachPow80 : ℕ := 2 ^ 80

theorem four_le_reachPow80 : 4 ≤ reachPow80 := by
  unfold reachPow80
  exact Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right two_pos (by omega))

private theorem two_mul_pow72_le_reachPow80 : 2 * 2 ^ 72 ≤ reachPow80 := by
  unfold reachPow80
  rw [← pow_succ']; exact Nat.pow_le_pow_right two_pos (by omega)

theorem reach_poly_estimates {k : ℕ} (D mLen : ℕ) :
    let R := Fintype.card (Register k)
    let E := 28 * D * R + 4
    let Bmax := reachPow80 * (mLen + 2) ^ E
    let tPrime := 4 * Bmax ^ 2 + 4
    (∀ n ≤ mLen,
      let vB := vertexBound (k := k) (radix D n)
      let ℓ := Nat.log2 vB + 1
      let depth := 2 ^ ℓ
      let numV := (depth + 1) * (vB + 1)
      let r := (numV + 1) ^ 7
      2 * cwPrimeBase numV r ≤ Bmax ∧ 4 * (cwPrimeBase numV r) ^ 2 + 4 ≤ tPrime ∧
      4 ≤ Bmax ∧ ℓ ≤ Bmax ∧ depth ≤ Bmax ∧ r ≤ Bmax) ∧
    4 ≤ Bmax ∧
    Nat.log2 Bmax + 1 ≤ (2 * E + 85) * (Nat.log2 mLen + 1) := by
  intro R E Bmax tPrime
  have hB1 : 1 ≤ (mLen + 2) ^ E := Nat.one_le_pow _ _ (by omega)
  have hB4 : 4 ≤ Bmax := four_le_reachPow80.trans (Nat.le_mul_of_pos_right _ hB1)
  refine ⟨fun n hn => ?_, hB4, ?_⟩
  · intro vB ℓ depth numV r
    have hvB_eq : vB = (n + 2) ^ (D * R) := by
      dsimp only [vB, vertexBound, radix, R]; rw [← pow_mul]
    have hvB_le : vB ≤ (mLen + 2) ^ (D * R) := by
      rw [hvB_eq]; exact Nat.pow_le_pow_left (by omega) _
    have hdep_le : depth ≤ 2 * (vB + 1) := by
      dsimp only [depth, ℓ]
      by_cases h0 : vB = 0
      · simp [h0]
      · rw [pow_succ']; have := Nat.log2_self_le h0; omega
    have hpowDR : 1 ≤ (mLen + 2) ^ (D * R) := Nat.one_le_pow _ _ (by omega)
    have hdep_m : depth ≤ 4 * (mLen + 2) ^ (D * R) := by omega
    have hnumV : numV ≤ 16 * (mLen + 2) ^ (2 * D * R) := by
      have h1 : depth + 1 ≤ 5 * (mLen + 2) ^ (D * R) := by omega
      have h2 : vB + 1 ≤ 2 * (mLen + 2) ^ (D * R) := by omega
      have h3 := Nat.mul_le_mul h1 h2
      have h4 : 5 * (mLen + 2) ^ (D * R) * (2 * (mLen + 2) ^ (D * R)) =
          10 * (mLen + 2) ^ (2 * D * R) := by
        calc 5 * (mLen + 2) ^ (D * R) * (2 * (mLen + 2) ^ (D * R))
            = 10 * ((mLen + 2) ^ (D * R) * (mLen + 2) ^ (D * R)) := by ring
          _ = 10 * (mLen + 2) ^ (2 * D * R) := by rw [← pow_add]; congr 2; ring
      dsimp only [numV]; omega
    have hpow2 : 1 ≤ (mLen + 2) ^ (2 * D * R) := Nat.one_le_pow _ _ (by omega)
    have hr_le : r ≤ 2 ^ 35 * (mLen + 2) ^ (14 * D * R) := by
      have h1 : numV + 1 ≤ 2 ^ 5 * (mLen + 2) ^ (2 * D * R) := by
        rw [show (2 ^ 5 : ℕ) = 32 by decide]; omega
      calc r = (numV + 1) ^ 7 := rfl
        _ ≤ (2 ^ 5 * (mLen + 2) ^ (2 * D * R)) ^ 7 := Nat.pow_le_pow_left h1 7
        _ = (2 ^ 5) ^ 7 * ((mLen + 2) ^ (2 * D * R)) ^ 7 := mul_pow _ _ 7
        _ = 2 ^ 35 * (mLen + 2) ^ (14 * D * R) := by rw [← pow_mul, ← pow_mul]; congr 2; ring
    have hpow14 : 1 ≤ (mLen + 2) ^ (14 * D * R) := Nat.one_le_pow _ _ (by omega)
    have hr2_le : r ^ 2 ≤ 2 ^ 70 * (mLen + 2) ^ (28 * D * R) := by
      calc r ^ 2 ≤ (2 ^ 35 * (mLen + 2) ^ (14 * D * R)) ^ 2 := Nat.pow_le_pow_left hr_le 2
        _ = (2 ^ 35) ^ 2 * ((mLen + 2) ^ (14 * D * R)) ^ 2 := mul_pow _ _ 2
        _ = 2 ^ 70 * (mLen + 2) ^ (28 * D * R) := by rw [← pow_mul, ← pow_mul]; congr 2; ring
    have hpb_le : cwPrimeBase numV r ≤ 2 ^ 72 * (mLen + 2) ^ (28 * D * R) := by
      have hnum_le_r : numV ≤ r :=
        (Nat.le_succ numV).trans (Nat.le_self_pow (by decide) (numV + 1))
      have hr_le_r2 : r ≤ r ^ 2 := Nat.le_self_pow two_ne_zero r
      have h1 : 1 ≤ (mLen + 2) ^ (28 * D * R) := Nat.one_le_pow _ _ (by omega)
      have h2 : cwPrimeBase numV r ≤ r ^ 2 + numV + 2 := by dsimp only [cwPrimeBase_eq]; omega
      have h3 : r ^ 2 + numV + 2 ≤ 4 * (2 ^ 70 * (mLen + 2) ^ (28 * D * R)) := by
        have : 1 ≤ 2 ^ 70 := Nat.one_le_two_pow
        have : 2 ≤ 2 ^ 70 * (mLen + 2) ^ (28 * D * R) := by nlinarith
        omega
      have h4 : 4 * (2 ^ 70 * (mLen + 2) ^ (28 * D * R)) =
          2 ^ 72 * (mLen + 2) ^ (28 * D * R) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.mul_assoc, ← pow_add]
      exact h2.trans (h3.trans (le_of_eq h4))
    have hpowE : (mLen + 2) ^ (28 * D * R) ≤ (mLen + 2) ^ E :=
      Nat.pow_le_pow_right (by omega) (by dsimp only [E]; omega)
    have h2pb : 2 * cwPrimeBase numV r ≤ Bmax := by
      calc 2 * cwPrimeBase numV r ≤ 2 * (2 ^ 72 * (mLen + 2) ^ (28 * D * R)) :=
            Nat.mul_le_mul_left 2 hpb_le
        _ = (2 * 2 ^ 72) * (mLen + 2) ^ (28 * D * R) := by ring
        _ ≤ reachPow80 * (mLen + 2) ^ E := Nat.mul_le_mul two_mul_pow72_le_reachPow80 hpowE
    have htp : 4 * (cwPrimeBase numV r) ^ 2 + 4 ≤ tPrime := by
      have h1 : (cwPrimeBase numV r) ^ 2 ≤ Bmax ^ 2 := Nat.pow_le_pow_left (by omega) 2
      dsimp only [tPrime]; omega
    have hℓ_le : ℓ ≤ Bmax := by
      have h1 : ℓ ≤ depth := Nat.lt_two_pow_self.le
      have h2 : depth ≤ numV := by dsimp only [numV]; nlinarith
      have h3 : numV ≤ r := (Nat.le_succ numV).trans (Nat.le_self_pow (by decide) (numV + 1))
      have h4 : r ≤ cwPrimeBase numV r := by
        have : r ≤ r ^ 2 := Nat.le_self_pow two_ne_zero r
        dsimp only [cwPrimeBase_eq]; omega
      omega
    have hdep_B : depth ≤ Bmax := by
      have h2 : depth ≤ numV := by dsimp only [numV]; nlinarith
      have h3 : numV ≤ r := (Nat.le_succ numV).trans (Nat.le_self_pow (by decide) (numV + 1))
      have h4 : r ≤ cwPrimeBase numV r := by
        have : r ≤ r ^ 2 := Nat.le_self_pow two_ne_zero r
        dsimp only [cwPrimeBase_eq]; omega
      omega
    have hr_B : r ≤ Bmax := by
      have h4 : r ≤ cwPrimeBase numV r := by
        have : r ≤ r ^ 2 := Nat.le_self_pow two_ne_zero r
        dsimp only [cwPrimeBase_eq]; omega
      omega
    exact ⟨h2pb, htp, hB4, hℓ_le, hdep_B, hr_B⟩
  · have hlt1 : mLen + 2 ≤ 2 ^ (2 * (Nat.log2 mLen + 1)) := by
      have h0 : mLen < 2 ^ (Nat.log2 mLen + 1) := Nat.lt_log2_self
      have h1 : 2 ≤ 2 ^ (Nat.log2 mLen + 1) := Nat.pow_le_pow_right two_pos (Nat.succ_pos _)
      rw [two_mul, pow_add]; nlinarith
    have hBlt : Bmax < 2 ^ (80 + 2 * E * (Nat.log2 mLen + 1) + 1) := by
      calc Bmax = 2 ^ 80 * (mLen + 2) ^ E := rfl
        _ ≤ 2 ^ 80 * (2 ^ (2 * (Nat.log2 mLen + 1))) ^ E :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlt1 E)
        _ = 2 ^ (80 + 2 * E * (Nat.log2 mLen + 1)) := by
            rw [← pow_mul, ← pow_add]; congr 1; ring
        _ < 2 ^ (80 + 2 * E * (Nat.log2 mLen + 1) + 1) :=
            Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
    have hlg : Nat.log2 Bmax ≤ 80 + 2 * E * (Nat.log2 mLen + 1) := by
      rw [Nat.log2_eq_log_two]
      exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) hBlt)
    have hL1 : 1 ≤ Nat.log2 mLen + 1 := Nat.succ_pos _
    have h85 : (2 * E + 85) * (Nat.log2 mLen + 1) =
        2 * E * (Nat.log2 mLen + 1) + 85 * (Nat.log2 mLen + 1) := by ring
    omega

theorem dcBodyFuel_le_poly {w d Wmax tW K C0 : ℕ}
    (hK : 10 ≤ K) (_hC : 1 ≤ C0)
    (hw : w + 1 ≤ K) (hd : d + 1 ≤ K) (htW : tW ≤ C0 * K)
    (hlog : Nat.log2 ((d + 1) * Wmax) ≤ C0 * K ^ 2) :
    dcBodyFuel w d Wmax 1 tW ≤ (4 * C0 + 20) * K ^ 8 := by
  have hK1 : 1 ≤ K := by omega
  have hK2 : K ≤ K ^ 2 := Nat.le_self_pow two_ne_zero K
  have hK3 : K ^ 2 ≤ K ^ 3 := Nat.pow_le_pow_right hK1 (by decide)
  have hK4 : K ^ 3 ≤ K ^ 4 := Nat.pow_le_pow_right hK1 (by decide)
  have hK5 : K ^ 4 ≤ K ^ 5 := Nat.pow_le_pow_right hK1 (by decide)
  have hK6 : K ^ 5 ≤ K ^ 6 := Nat.pow_le_pow_right hK1 (by decide)
  have hK7 : K ^ 6 ≤ K ^ 7 := Nat.pow_le_pow_right hK1 (by decide)
  have hK8 : K ^ 7 ≤ K ^ 8 := Nat.pow_le_pow_right hK1 (by decide)
  have h10_2 : 10 ≤ K ^ 2 := hK.trans hK2
  have h10_3 : 10 ≤ K ^ 3 := h10_2.trans hK3
  have h10_4 : 10 ≤ K ^ 4 := h10_3.trans hK4
  have h10_5 : 10 ≤ K ^ 5 := h10_4.trans hK5
  have h10_7 : 10 ≤ K ^ 7 := (h10_5.trans hK6).trans hK7
  have hfp : (d + 1) * (w + 1 + tW + 6) + 1 + 6 ≤ (C0 + 3) * K ^ 2 := by
    have h1 : w + 1 + tW + 6 ≤ (C0 + 2) * K := by
      have : (C0 + 2) * K = C0 * K + 2 * K := by ring
      omega
    have h2 : (d + 1) * (w + 1 + tW + 6) ≤ (C0 + 2) * K ^ 2 :=
      (Nat.mul_le_mul hd h1).trans (le_of_eq (by ring))
    have h3 : (C0 + 3) * K ^ 2 = (C0 + 2) * K ^ 2 + K ^ 2 := by ring
    exact (Nat.add_le_add_right (Nat.add_le_add_right h2 1) 6).trans
      (by rw [h3, Nat.add_assoc]; exact Nat.add_le_add_left (by omega) _)
  have hfu : (w + 1) * ((d + 1) * (w + 1 + tW + 6) + 1 + 6 + 3) + 4 ≤ (C0 + 5) * K ^ 3 := by
    have h1 : (d + 1) * (w + 1 + tW + 6) + 1 + 6 + 3 ≤ (C0 + 4) * K ^ 2 := by
      have : (C0 + 4) * K ^ 2 = (C0 + 3) * K ^ 2 + K ^ 2 := by ring
      exact (Nat.add_le_add_right hfp 3).trans
        (by rw [this]; exact Nat.add_le_add_left (by omega) _)
    have h2 := (Nat.mul_le_mul hw h1).trans
      (le_of_eq (by ring : K * ((C0 + 4) * K ^ 2) = (C0 + 4) * K ^ 3))
    have h3 : (C0 + 5) * K ^ 3 = (C0 + 4) * K ^ 3 + K ^ 3 := by ring
    exact (Nat.add_le_add_right h2 4).trans (by rw [h3]; exact Nat.add_le_add_left (by omega) _)
  have hfv : (w + 1) * ((w + 1) * ((d + 1) * (w + 1 + tW + 6) + 1 + 6 + 3) + 4 + tW + 6) + 4 ≤
      (2 * C0 + 8) * K ^ 4 := by
    have htw3 : tW ≤ C0 * K ^ 3 := htW.trans (Nat.mul_le_mul_left C0 (hK2.trans hK3))
    have h1 : (w + 1) * ((d + 1) * (w + 1 + tW + 6) + 1 + 6 + 3) + 4 + tW + 6 ≤
        (2 * C0 + 7) * K ^ 3 := by
      rw [show (2 * C0 + 7) * K ^ 3 = (C0 + 5) * K ^ 3 + C0 * K ^ 3 + 2 * K ^ 3 by ring]
      exact Nat.add_le_add (Nat.add_le_add hfu htw3) (by omega)
    have h2 := (Nat.mul_le_mul hw h1).trans
      (le_of_eq (by ring : K * ((2 * C0 + 7) * K ^ 3) = (2 * C0 + 7) * K ^ 4))
    have h3 : (2 * C0 + 8) * K ^ 4 = (2 * C0 + 7) * K ^ 4 + K ^ 4 := by ring
    exact (Nat.add_le_add_right h2 4).trans (by rw [h3]; exact Nat.add_le_add_left (by omega) _)
  have hfk : (d + 1) * ((w + 1) * ((w + 1) * ((d + 1) * (w + 1 + tW + 6) + 1 + 6 + 3) + 4 + tW + 6)
      + 4 + 4) + 4 ≤ (2 * C0 + 10) * K ^ 5 := by
    have h1 : (w + 1) * ((w + 1) * ((d + 1) * (w + 1 + tW + 6) + 1 + 6 + 3) + 4 + tW + 6) + 4 + 4 ≤
        (2 * C0 + 9) * K ^ 4 := by
      rw [show (2 * C0 + 9) * K ^ 4 = (2 * C0 + 8) * K ^ 4 + K ^ 4 by ring]
      exact Nat.add_le_add hfv (by omega)
    have h2 := (Nat.mul_le_mul hd h1).trans
      (le_of_eq (by ring : K * ((2 * C0 + 9) * K ^ 4) = (2 * C0 + 9) * K ^ 5))
    have h3 : (2 * C0 + 10) * K ^ 5 = (2 * C0 + 9) * K ^ 5 + K ^ 5 := by ring
    exact (Nat.add_le_add_right h2 4).trans (by rw [h3]; exact Nat.add_le_add_left (by omega) _)
  have hfk4 : (d + 1) * ((w + 1) * ((w + 1) * ((d + 1) * (w + 1 + tW + 6) + 1 + 6 + 3) + 4 + tW + 6)
      + 4 + 4) + 4 + 4 ≤ (2 * C0 + 12) * K ^ 5 := by
    rw [show (2 * C0 + 12) * K ^ 5 = (2 * C0 + 10) * K ^ 5 + 2 * K ^ 5 by ring]
    exact Nat.add_le_add hfk (by omega)
  have hmain : (d + 1) * (w + 1) * ((d + 1) * ((w + 1) * ((w + 1) * ((d + 1) * (w + 1 + tW + 6)
      + 1 + 6 + 3) + 4 + tW + 6) + 4 + 4) + 4 + 4) ≤ (2 * C0 + 12) * K ^ 7 :=
    (Nat.mul_le_mul (Nat.mul_le_mul hd hw) hfk4).trans (le_of_eq (by ring))
  have hK27 : K ^ 2 ≤ K ^ 7 := ((hK3.trans hK4).trans hK5).trans (hK6.trans hK7)
  have htw7 : tW ≤ C0 * K ^ 7 := htW.trans (Nat.mul_le_mul_left C0 (hK2.trans hK27))
  have hlg7 : Nat.log2 ((d + 1) * Wmax) ≤ C0 * K ^ 7 := hlog.trans (Nat.mul_le_mul_left C0 hK27)
  have htot7 : dcBodyFuel w d Wmax 1 tW ≤ (4 * C0 + 20) * K ^ 7 := by
    have hsplit : (4 * C0 + 20) * K ^ 7 =
        (2 * C0 + 12) * K ^ 7 + C0 * K ^ 7 + C0 * K ^ 7 + 8 * K ^ 7 := by ring
    have h25 : 25 ≤ 8 * K ^ 7 := by omega
    rw [dcBodyFuel_eq]
    rw [hsplit]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hmain htw7) hlg7) h25
  exact htot7.trans (Nat.mul_le_mul_left _ hK8)

theorem reach_posHdr_bounds (cCap mLen : ℕ) :
    let L := Nat.log2 mLen + 1
    let PosHdr := mLen + 24 * (cCap * L + 20) + 30
    PosHdr ≤ (25 * cCap + 600) * (mLen + 1) ∧ Nat.log2 PosHdr + 1 ≤ 2 * (cCap + 20) * L := by
  have hL1 : 1 ≤ Nat.log2 mLen + 1 := Nat.succ_pos _
  have hLleM : Nat.log2 mLen + 1 ≤ mLen + 1 := by have := Nat.log2_le_self mLen; omega
  have hPosLe : mLen + 24 * (cCap * (Nat.log2 mLen + 1) + 20) + 30 ≤
      (25 * cCap + 600) * (mLen + 1) := by
    have h24 : 24 * (cCap * (Nat.log2 mLen + 1)) ≤ 24 * cCap * (mLen + 1) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hLleM
    have hc25 : 24 * cCap * (mLen + 1) ≤ 25 * cCap * (mLen + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    have h25 : (25 * cCap + 600) * (mLen + 1) = 25 * cCap * (mLen + 1) + 600 * (mLen + 1) := by
      ring
    have hcapE : mLen + 24 * (cCap * (Nat.log2 mLen + 1) + 20) + 30 =
        24 * (cCap * (Nat.log2 mLen + 1)) + (mLen + 510) := by ring
    rw [hcapE, h25]; exact Nat.add_le_add (h24.trans hc25) (by omega)
  refine ⟨hPosLe, ?_⟩
  have h2 : 25 * cCap + 600 < 2 ^ (cCap + 11) := by
    have hc1 : cCap < 2 ^ cCap := Nat.lt_two_pow_self
    have hc2 : 2 ^ (cCap + 11) = 2048 * 2 ^ cCap := by rw [pow_add]; norm_num; ring
    have hc3 : 1 ≤ 2 ^ cCap := Nat.one_le_pow _ _ two_pos
    omega
  have h3 : mLen + 1 ≤ 2 ^ (Nat.log2 mLen + 1) := Nat.lt_log2_self
  have h4 : mLen + 24 * (cCap * (Nat.log2 mLen + 1) + 20) + 30 <
      2 ^ (cCap + 11 + (Nat.log2 mLen + 1)) :=
    calc _ ≤ (25 * cCap + 600) * (mLen + 1) := hPosLe
      _ < 2 ^ (cCap + 11) * 2 ^ (Nat.log2 mLen + 1) :=
          (Nat.mul_lt_mul_of_pos_right h2 (Nat.succ_pos mLen)).trans_le (Nat.mul_le_mul_left _ h3)
      _ = 2 ^ (cCap + 11 + (Nat.log2 mLen + 1)) := (pow_add ..).symm
  have hlg : Nat.log2 (mLen + 24 * (cCap * (Nat.log2 mLen + 1) + 20) + 30) ≤
      cCap + 11 + (Nat.log2 mLen + 1) := by
    rw [Nat.log2_eq_log_two]
    by_cases h0 : mLen + 24 * (cCap * (Nat.log2 mLen + 1) + 20) + 30 = 0
    · simp [h0]
    · exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow h0
        (h4.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))))
  have hcL : cCap ≤ cCap * (Nat.log2 mLen + 1) := Nat.le_mul_of_pos_right cCap hL1
  have hmul : 2 * (cCap + 20) * (Nat.log2 mLen + 1) =
      2 * (cCap * (Nat.log2 mLen + 1)) + 40 * (Nat.log2 mLen + 1) := by ring
  rw [hmul]; omega

theorem reach_dc_space_bound (cHash cCap cf C_B L log1A logPos logB : ℕ)
    (hCB1 : 1 ≤ C_B) (hL1 : 1 ≤ L) (hLle : L ≤ log1A)
    (hPosLog : logPos ≤ 2 * (cCap + 20) * L) (hLogB : logB ≤ C_B * L) :
    let C_m := 4 * (cf + 1) * (C_B + 4) + 20 * (cHash + cCap + 4) + 200
    let cs := 8000 * C_m + 50000 * (cCap + cHash + 2) + 50000
    let M0 := C_m * (log1A + 1)
    let Hmax := 64 * logPos + 64 * (cCap * L + 22) + 128
    let Pmax := 8 * logB + 8
    let subIMax := 32 * logB + 4 * Hmax + 4 * Pmax + 32
    let Emax := 48 * M0 + 48
    let subEdMax := 32 * M0 + 32
    let subWrMax := 16 * M0 + 16
    let subWMax := 32 * M0 + 4 * Emax + 4 * subWrMax + 32
    2000 * (M0 + 1) + 16 * Emax + 8 * subIMax + 8 * subEdMax + 8 * subWMax + 2000 ≤
      cs * (log1A + 1) ∧ logB ≤ M0 := by
  have hHmax : 64 * logPos + 64 * (cCap * L + 22) + 128 ≤ (200 * cCap + 4000) * (log1A + 1) := by
    have h1 : 64 * logPos ≤ (128 * cCap + 2560) * L :=
      (Nat.mul_le_mul_left 64 hPosLog).trans (le_of_eq (by ring))
    have h2 : 64 * (cCap * L + 22) + 128 = 64 * cCap * L + 1536 := by ring
    have hA : (128 * cCap + 2560) * L + 64 * cCap * L = (192 * cCap + 2560) * L := by ring
    have hB : (192 * cCap + 2560) * L ≤ (192 * cCap + 2560) * (log1A + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hC : 1536 ≤ 1440 * (log1A + 1) := by
      have : 2 ≤ log1A + 1 := by omega
      exact (by decide : 1536 ≤ 1440 * 2).trans (Nat.mul_le_mul_left 1440 this)
    rw [Nat.add_assoc, h2, ← Nat.add_assoc]
    calc 64 * logPos + 64 * cCap * L + 1536
        ≤ (128 * cCap + 2560) * L + 64 * cCap * L + 1536 :=
          Nat.add_le_add_right (Nat.add_le_add_right h1 _) _
      _ = (192 * cCap + 2560) * L + 1536 := by rw [hA]
      _ ≤ (192 * cCap + 2560) * (log1A + 1) + 1440 * (log1A + 1) := Nat.add_le_add hB hC
      _ = (192 * cCap + 4000) * (log1A + 1) := by ring
      _ ≤ (200 * cCap + 4000) * (log1A + 1) := Nat.mul_le_mul_right _ (by omega)
  have hPmax : 8 * logB + 8 ≤ 16 * C_B * (log1A + 1) := by
    have h1 : 8 * logB ≤ 8 * C_B * (log1A + 1) := by
      calc 8 * logB ≤ 8 * (C_B * L) := Nat.mul_le_mul_left 8 hLogB
        _ = 8 * C_B * L := (Nat.mul_assoc ..).symm
        _ ≤ 8 * C_B * (log1A + 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : 8 ≤ 8 * C_B * (log1A + 1) := by
      rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right 8 (Nat.mul_pos hCB1 (Nat.succ_pos _))
    rw [show 16 * C_B * (log1A + 1) = 8 * C_B * (log1A + 1) + 8 * C_B * (log1A + 1) by ring]
    exact Nat.add_le_add h1 h2
  have hSubI : 32 * logB + 4 * (64 * logPos + 64 * (cCap * L + 22) + 128) +
      4 * (8 * logB + 8) + 32 ≤ (100 * C_B + 800 * cCap + 20000) * (log1A + 1) := by
    have h1 : 32 * logB ≤ 32 * C_B * (log1A + 1) := by
      calc 32 * logB ≤ 32 * (C_B * L) := Nat.mul_le_mul_left 32 hLogB
        _ = 32 * C_B * L := (Nat.mul_assoc ..).symm
        _ ≤ 32 * C_B * (log1A + 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : 4 * (64 * logPos + 64 * (cCap * L + 22) + 128) ≤ (800 * cCap + 16000) * (log1A + 1) :=
      (Nat.mul_le_mul_left 4 hHmax).trans (le_of_eq (by ring))
    have h3 : 4 * (8 * logB + 8) ≤ 64 * C_B * (log1A + 1) :=
      (Nat.mul_le_mul_left 4 hPmax).trans (le_of_eq (by ring))
    have h4 : 32 ≤ 4000 * (log1A + 1) :=
      (by decide : 32 ≤ 4000).trans (Nat.le_mul_of_pos_right 4000 (Nat.succ_pos _))
    have h5 : 32 * C_B * (log1A + 1) + (800 * cCap + 16000) * (log1A + 1) +
        64 * C_B * (log1A + 1) + 4000 * (log1A + 1) ≤
        (100 * C_B + 800 * cCap + 20000) * (log1A + 1) := by
      rw [show 32 * C_B * (log1A + 1) + (800 * cCap + 16000) * (log1A + 1) +
          64 * C_B * (log1A + 1) + 4000 * (log1A + 1) =
          (96 * C_B + 800 * cCap + 20000) * (log1A + 1) by ring]
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (by decide)) _) _)
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4).trans h5
  set C_m := 4 * (cf + 1) * (C_B + 4) + 20 * (cHash + cCap + 4) + 200
  have hCB_Cm : C_B ≤ C_m := by
    have : 4 * (cf + 1) * (C_B + 4) = 4 * cf * C_B + 4 * C_B + 16 * cf + 16 := by ring
    dsimp only [C_m]; omega
  refine ⟨?_, hLogB.trans ((Nat.mul_le_mul_right L hCB_Cm).trans
    (Nat.mul_le_mul_left C_m (by omega)))⟩
  have h1 : 5328 * (C_m * (log1A + 1)) = 5328 * C_m * (log1A + 1) := by ring
  have h2 : 7328 ≤ 12000 * (log1A + 1) :=
    (by decide : 7328 ≤ 12000).trans (Nat.le_mul_of_pos_right 12000 (Nat.succ_pos _))
  have h3 : 8 * (32 * logB + 4 * (64 * logPos + 64 * (cCap * L + 22) + 128) +
      4 * (8 * logB + 8) + 32) ≤ (800 * C_m + 6400 * cCap + 160000) * (log1A + 1) := by
    have h3a : 8 * (32 * logB + 4 * (64 * logPos + 64 * (cCap * L + 22) + 128) +
        4 * (8 * logB + 8) + 32) ≤ (800 * C_B + 6400 * cCap + 160000) * (log1A + 1) :=
      (Nat.mul_le_mul_left 8 hSubI).trans (le_of_eq (by ring))
    exact h3a.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_left 800 hCB_Cm) _) _))
  have h4 : 5328 * C_m + 12000 + (800 * C_m + 6400 * cCap + 160000) ≤
      8000 * C_m + 50000 * (cCap + cHash + 2) + 50000 := by
    have hC200 : 200 ≤ C_m := Nat.le_add_left 200 _
    linarith
  have hEq : 2000 * (C_m * (log1A + 1) + 1) + 16 * (48 * (C_m * (log1A + 1)) + 48) +
      8 * (32 * logB + 4 * (64 * logPos + 64 * (cCap * L + 22) + 128) + 4 * (8 * logB + 8) + 32) +
      8 * (32 * (C_m * (log1A + 1)) + 32) +
      8 * (32 * (C_m * (log1A + 1)) + 4 * (48 * (C_m * (log1A + 1)) + 48) +
        4 * (16 * (C_m * (log1A + 1)) + 16) + 32) + 2000 =
      5328 * (C_m * (log1A + 1)) + 7328 +
        8 * (32 * logB + 4 * (64 * logPos + 64 * (cCap * L + 22) + 128) +
          4 * (8 * logB + 8) + 32) := by
    ring
  rw [hEq, h1]
  calc 5328 * C_m * (log1A + 1) + 7328 + _
      ≤ 5328 * C_m * (log1A + 1) + 12000 * (log1A + 1) +
          (800 * C_m + 6400 * cCap + 160000) * (log1A + 1) :=
        Nat.add_le_add (Nat.add_le_add_left h2 _) h3
    _ = (5328 * C_m + 12000 + (800 * C_m + 6400 * cCap + 160000)) * (log1A + 1) := by ring
    _ ≤ (8000 * C_m + 50000 * (cCap + cHash + 2) + 50000) * (log1A + 1) :=
        Nat.mul_le_mul_right _ h4

theorem reach_def_sz_bounds {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (D cHash cCap : ℕ) (ΔFn : ℕ → ℕ)
    (Bmax M0 Hmax Pmax subIMax Emax subEdMax subWrMax subWMax Smax : ℕ)
    (hB4 : 4 ≤ Bmax) (hM0_6 : 6 ≤ M0) (hH128 : 128 ≤ Hmax)
    (hPmax : 8 * (Nat.log2 Bmax + 1) + 8 ≤ Pmax)
    (hSubI : 32 * (Nat.log2 Bmax + 1) + 4 * Hmax + 4 * Pmax + 32 ≤ subIMax)
    (hLogB : Nat.log2 Bmax + 1 ≤ M0)
    (hEmax : 48 * M0 + 48 ≤ Emax) (hEdmax : 32 * M0 + 32 ≤ subEdMax)
    (hWrmax : 16 * M0 + 16 ≤ subWrMax) (hWmax : 32 * M0 + 4 * Emax + 4 * subWrMax + 32 ≤ subWMax)
    (hDC : 2000 * (M0 + 1) + 16 * Emax + 8 * subIMax + 8 * subEdMax + 8 * subWMax + 2000 ≤ Smax) :
    let B := reachBackend ntm D cHash cCap ΔFn
    let encS := encDCState encReachEnv encReachInitState encReachEdgeState encReachWeightState
    (encReachEnv B.defaultEnv).length ≤ Emax ∧
    (encReachEdgeState B.defaultEdge).length ≤ subEdMax ∧
    (encWordReadState wordReadDefault).length ≤ subWrMax ∧
    (encReachWeightState B.defaultWeight).length ≤ subWMax ∧
    (encReachInitState B.initState).length ≤ subIMax ∧
    (∀ si : ReachInitState, (encReachInitState si).length ≤ subIMax →
      (encS (defaultDCParams B.defaultEnv, (0, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
        (false, 0, true, false, 0, 0), si, B.defaultEdge, B.defaultWeight)).length ≤ Smax) ∧
    (encS (defaultDCParams B.defaultEnv, (19, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
      (false, 0, true, false, 0, 0), B.initState, B.defaultEdge, B.defaultWeight)).length ≤
      Smax := by
  intro B encS
  have hEncB : ∀ z ≤ Bmax, (encNat z).length ≤ M0 := fun z hz =>
    (length_encNat_le_of_le hz).trans ((length_encNat_le_log2_succ Bmax).trans hLogB)
  have hDefEnvSz : (encReachEnv B.defaultEnv).length ≤ Emax := by
    have h0 := hEncB 0 (Nat.zero_le _); have h1 := hEncB 1 (by omega)
    change (encReachEnv reachDefaultEnv).length ≤ Emax
    simp only [reachDefaultEnv_eq, encReachEnv_apply, length_encPair, encBool_apply,
      List.length_singleton]
    omega
  have hDefEdSz : (encReachEdgeState B.defaultEdge).length ≤ subEdMax := by
    have h0 := hEncB 0 (Nat.zero_le _)
    change (encReachEdgeState ((0, 0, 0, 0, 0), (true, false))).length ≤ subEdMax
    simp only [encReachEdgeState_apply, length_encPair, encBool_apply, List.length_singleton]
    omega
  have hDefWrSz : (encWordReadState wordReadDefault).length ≤ subWrMax := by
    have h0 := hEncB 0 (Nat.zero_le _); have h1 := hEncB 1 (by omega)
    simp only [wordReadDefault_eq, encWordReadState_eq, length_encPair]; omega
  have hDefWSz : (encReachWeightState B.defaultWeight).length ≤ subWMax := by
    have h0 := hEncB 0 (Nat.zero_le _); have h3 := hEncB 3 (by omega)
    change (encReachWeightState ((3, 0, 0, 0, 0, 0), reachDefaultEnv, wordReadDefault)).length ≤
      subWMax
    have hE0 : (encReachEnv reachDefaultEnv).length ≤ Emax := hDefEnvSz
    simp only [encReachWeightState_apply, length_encPair]; omega
  have hDefISz : (encReachInitState B.initState).length ≤ subIMax := by
    have hH0 : (encHCHdrReadState hcHdrInit).length ≤ Hmax :=
      (by decide : (encHCHdrReadState hcHdrInit).length ≤ 128).trans hH128
    have hP0 : (encPrimeSearchState (2, 2, false)).length ≤ Pmax :=
      (length_encPrimeSearchState_le (by omega) (by omega)).trans hPmax
    exact (length_encReachInitState_le (Nat.zero_le _) (Nat.zero_le _) (by omega) (by omega)
      (Nat.zero_le _) (by omega) (Nat.zero_le _) hH0 hP0).trans hSubI
  have hSz0 : ∀ si : ReachInitState, (encReachInitState si).length ≤ subIMax →
      (encS (defaultDCParams B.defaultEnv, (0, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
        (false, 0, true, false, 0, 0), si, B.defaultEdge, B.defaultWeight)).length ≤ Smax := by
    intro si hsi
    have hN0 : ∀ z ∈ ([0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ), (encNat z).length ≤ M0 := fun z hz => by
      have hle1 : z ≤ 1 := (by decide : ∀ y ∈ ([0, 0, 1, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ), y ≤ 1) z hz
      exact hEncB z (hle1.trans (by omega))
    exact (length_encDCState_le encReachEnv encReachInitState encReachEdgeState
      encReachWeightState
      (((0, 0, 1, 0, 0, 0, 0, 0, 0), B.defaultEnv), (0, 0, 0, 0, 0, 0, 0, 0),
        (0, 0, 0, 0, 0, 0, 0, 0), (false, 0, true, false, 0, 0), si,
        B.defaultEdge, B.defaultWeight)
      (M := M0) (Emax := Emax) (Imax := subIMax) (Edmax := subEdMax) (Wmax := subWMax)
      hN0 hDefEnvSz hsi hDefEdSz hDefWSz).trans hDC
  have hSz19 : (encS (defaultDCParams B.defaultEnv, (19, 0, 0, 0, 0, 0, 0, 0),
      (0, 0, 0, 0, 0, 0, 0, 0), (false, 0, true, false, 0, 0),
      B.initState, B.defaultEdge, B.defaultWeight)).length ≤ Smax := by
    have hN19 : ∀ z ∈ ([0, 0, 1, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ), (encNat z).length ≤ M0 := fun z hz => by
      have hle19 : z ≤ 19 := (by decide : ∀ y ∈ ([0, 0, 1, 0, 0, 0, 0, 0, 0, 19,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ), y ≤ 19) z hz
      have hlog19 : Nat.log2 z + 1 ≤ 6 := by
        have := nat_log2_mono hle19
        have : Nat.log2 19 = 4 := by decide
        omega
      exact (length_encNat_le_log2_succ z).trans (hlog19.trans hM0_6)
    exact (length_encDCState_le encReachEnv encReachInitState encReachEdgeState
      encReachWeightState
      (((0, 0, 1, 0, 0, 0, 0, 0, 0), B.defaultEnv), (19, 0, 0, 0, 0, 0, 0, 0),
        (0, 0, 0, 0, 0, 0, 0, 0), (false, 0, true, false, 0, 0), B.initState,
        B.defaultEdge, B.defaultWeight)
      (M := M0) (Emax := Emax) (Imax := subIMax) (Edmax := subEdMax) (Wmax := subWMax)
      hN19 hDefEnvSz hDefISz hDefEdSz hDefWSz).trans hDC
  exact ⟨hDefEnvSz, hDefEdSz, hDefWrSz, hDefWSz, hDefISz, hSz0, hSz19⟩

theorem reach_logW_le_M0 {α : ℝ} (hα0 : 0 ≤ α)
    (vB depth r Δ Bmax cf C_B mLen M0 : ℕ)
    (hr1 : 1 ≤ r) (hvB : vB ≤ Bmax) (hdep : depth ≤ Bmax) (hRB : r ≤ Bmax) (hB4 : 4 ≤ Bmax)
    (hLogB : Nat.log2 Bmax + 1 ≤ C_B * (Nat.log2 mLen + 1))
    (hΔ : Δ ≤ cf * ⌈((Nat.log2 mLen + 1 : ℕ) : ℝ) ^ α⌉₊)
    (hM0 : ((2 * cf + 3) * (C_B + 4) + 10) * (log1PlusAlpha α mLen + 1) ≤ M0) :
    Nat.log2 ((vB + 1 + 1) * (depth + 1) * (r * (8 * r + 1) ^ Δ + 1) + 20) + 1 ≤ M0 := by
  set L := Nat.log2 mLen + 1
  set Wmax := r * (8 * r + 1) ^ Δ
  have hL_le : L ≤ log1PlusAlpha α mLen := le_log1PlusAlpha hα0 mLen
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have h8r : 8 * r + 1 ≤ 16 * Bmax := by omega
  have h16B : 16 * Bmax < 2 ^ (Nat.log2 Bmax + 5) := by
    have h0 : Bmax < 2 ^ (Nat.log2 Bmax + 1) := Nat.lt_log2_self
    have h1 : 2 ^ (Nat.log2 Bmax + 5) = 16 * 2 ^ (Nat.log2 Bmax + 1) := by
      rw [pow_add]; norm_num; ring
    omega
  have hWlt : Wmax + 1 < 2 ^ ((Δ + 1) * (Nat.log2 Bmax + 5) + 1) := by
    have h1 : Wmax ≤ (16 * Bmax) ^ (Δ + 1) := by
      rw [pow_succ']; exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h8r Δ)
    have h2 : (16 * Bmax) ^ (Δ + 1) < (2 ^ (Nat.log2 Bmax + 5)) ^ (Δ + 1) :=
      Nat.pow_lt_pow_left h16B (Nat.succ_ne_zero Δ)
    have h3 : (2 ^ (Nat.log2 Bmax + 5)) ^ (Δ + 1) = 2 ^ ((Δ + 1) * (Nat.log2 Bmax + 5)) := by
      rw [← pow_mul, Nat.mul_comm]
    have h4 : 2 ^ ((Δ + 1) * (Nat.log2 Bmax + 5)) <
        2 ^ ((Δ + 1) * (Nat.log2 Bmax + 5) + 1) :=
      Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
    omega
  have hProd : (vB + 1 + 1) * (depth + 1) ≤ (16 * Bmax) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hTot : (vB + 1 + 1) * (depth + 1) * (Wmax + 1) + 20 <
      2 ^ ((Δ + 3) * (Nat.log2 Bmax + 5) + 3) := by
    have h1 : (16 * Bmax) ^ 2 < 2 ^ (2 * (Nat.log2 Bmax + 5)) := by
      calc (16 * Bmax) ^ 2 < (2 ^ (Nat.log2 Bmax + 5)) ^ 2 := Nat.pow_lt_pow_left h16B two_ne_zero
        _ = 2 ^ (2 * (Nat.log2 Bmax + 5)) := by rw [← pow_mul, Nat.mul_comm]
    have h2 : (vB + 1 + 1) * (depth + 1) * (Wmax + 1) <
        2 ^ ((Δ + 3) * (Nat.log2 Bmax + 5) + 1) := by
      calc (vB + 1 + 1) * (depth + 1) * (Wmax + 1)
          ≤ (16 * Bmax) ^ 2 * (Wmax + 1) := Nat.mul_le_mul_right _ hProd
        _ < 2 ^ (2 * (Nat.log2 Bmax + 5)) * 2 ^ ((Δ + 1) * (Nat.log2 Bmax + 5) + 1) :=
            Nat.mul_lt_mul'' h1 hWlt
        _ = 2 ^ ((Δ + 3) * (Nat.log2 Bmax + 5) + 1) := by rw [← pow_add]; congr 1; ring
    have h3 : 20 < 2 ^ ((Δ + 3) * (Nat.log2 Bmax + 5) + 1) := by
      have h15 : 15 ≤ (Δ + 3) * (Nat.log2 Bmax + 5) :=
        Nat.mul_le_mul (show 3 ≤ Δ + 3 by omega) (show 5 ≤ Nat.log2 Bmax + 5 by omega)
      exact (by decide : 20 < 2 ^ 5).trans_le (Nat.pow_le_pow_right two_pos (by omega))
    have h4 : 2 ^ ((Δ + 3) * (Nat.log2 Bmax + 5) + 3) =
        4 * 2 ^ ((Δ + 3) * (Nat.log2 Bmax + 5) + 1) := by rw [pow_add]; norm_num; ring
    omega
  have hlg : Nat.log2 ((vB + 1 + 1) * (depth + 1) * (Wmax + 1) + 20) ≤
      (Δ + 3) * (Nat.log2 Bmax + 5) + 2 := by
    rw [Nat.log2_eq_log_two]
    exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by positivity) hTot)
  have hmul1 : (Δ + 3) * (Nat.log2 Bmax + 5) ≤ (cf * ⌈(L : ℝ) ^ α⌉₊ + 3) * ((C_B + 4) * L) := by
    refine Nat.mul_le_mul (by omega) ?_
    rw [show (C_B + 4) * L = C_B * L + 4 * L by ring]; omega
  have hceilL : ⌈(L : ℝ) ^ α⌉₊ * L ≤ 2 * log1PlusAlpha α mLen :=
    ceil_rpow_mul_le_log1PlusAlpha hα0 mLen
  have hmul2 : (cf * ⌈(L : ℝ) ^ α⌉₊ + 3) * ((C_B + 4) * L) ≤
      (2 * cf + 3) * (C_B + 4) * (log1PlusAlpha α mLen + 1) := by
    have hexp : (cf * ⌈(L : ℝ) ^ α⌉₊ + 3) * ((C_B + 4) * L) =
        cf * (C_B + 4) * (⌈(L : ℝ) ^ α⌉₊ * L) + 3 * (C_B + 4) * L := by ring
    have hA : cf * (C_B + 4) * (⌈(L : ℝ) ^ α⌉₊ * L) ≤
        2 * cf * (C_B + 4) * (log1PlusAlpha α mLen + 1) := by
      calc cf * (C_B + 4) * (⌈(L : ℝ) ^ α⌉₊ * L)
          ≤ cf * (C_B + 4) * (2 * log1PlusAlpha α mLen) := Nat.mul_le_mul_left _ hceilL
        _ = 2 * cf * (C_B + 4) * log1PlusAlpha α mLen := by ring
        _ ≤ 2 * cf * (C_B + 4) * (log1PlusAlpha α mLen + 1) :=
            Nat.mul_le_mul_left _ (Nat.le_succ _)
    have hB' : 3 * (C_B + 4) * L ≤ 3 * (C_B + 4) * (log1PlusAlpha α mLen + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hsum : 2 * cf * (C_B + 4) * (log1PlusAlpha α mLen + 1) +
        3 * (C_B + 4) * (log1PlusAlpha α mLen + 1) =
        (2 * cf + 3) * (C_B + 4) * (log1PlusAlpha α mLen + 1) := by ring
    rw [hexp, ← hsum]; exact Nat.add_le_add hA hB'
  have h10 : 10 ≤ 10 * (log1PlusAlpha α mLen + 1) := Nat.le_mul_of_pos_right 10 (Nat.succ_pos _)
  have hfin : (2 * cf + 3) * (C_B + 4) * (log1PlusAlpha α mLen + 1) + 10 ≤ M0 := by
    rw [Nat.add_mul] at hM0; exact (Nat.add_le_add_left h10 _).trans hM0
  exact (Nat.add_le_add_right (hlg.trans (Nat.add_le_add_right (hmul1.trans hmul2) 2)) 1).trans
    (by omega)

theorem reach_init_fuel_le_T (cHash cCap cf C_m mLen Bmax : ℕ) (hB4 : 4 ≤ Bmax) :
    let L := Nat.log2 mLen + 1
    let cap := cCap * L + 20
    let tPrime := 4 * Bmax ^ 2 + 4
    let tI := (mLen + L + 24 * cap + 30) + 2 * Bmax + tPrime + 10
    tI + 2 ≤ 2000 * (cCap + cHash + cf + 2) * (mLen + 4) ^ 2 +
      4000 * (C_m + cf + cHash + 4) * (Bmax + 10) ^ 8 := by
  have hLleM : Nat.log2 mLen + 1 ≤ mLen + 1 := by have := Nat.log2_le_self mLen; omega
  have h1 : mLen + (Nat.log2 mLen + 1) + 24 * (cCap * (Nat.log2 mLen + 1) + 20) + 30 ≤
      (25 * cCap + 600) * (mLen + 4) := by
    have h24 : 24 * (cCap * (Nat.log2 mLen + 1)) ≤ 24 * cCap * (mLen + 4) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
    have hB : 24 * (cCap * (Nat.log2 mLen + 1)) ≤ 25 * cCap * (mLen + 4) :=
      h24.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
    rw [show mLen + (Nat.log2 mLen + 1) + 24 * (cCap * (Nat.log2 mLen + 1) + 20) + 30 =
        24 * (cCap * (Nat.log2 mLen + 1)) + (mLen + (Nat.log2 mLen + 1) + 510) by ring,
      show (25 * cCap + 600) * (mLen + 4) = 25 * cCap * (mLen + 4) + 600 * (mLen + 4) by ring]
    exact Nat.add_le_add hB (by omega)
  have h2 : (25 * cCap + 600) * (mLen + 4) ≤ 2000 * (cCap + cHash + cf + 2) * (mLen + 4) ^ 2 :=
    Nat.mul_le_mul (by linarith) (Nat.le_self_pow two_ne_zero _)
  have h3 : 2 * Bmax + (4 * Bmax ^ 2 + 4) + 12 ≤ 10 * (Bmax + 10) ^ 8 := by
    have hsq : (Bmax + 10) ^ 2 ≤ (Bmax + 10) ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
    have hlin : Bmax + 10 ≤ (Bmax + 10) ^ 2 := Nat.le_self_pow two_ne_zero _
    have hexp : 4 * Bmax ^ 2 ≤ 4 * (Bmax + 10) ^ 2 :=
      Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)
    have h10 : 10 ≤ (Bmax + 10) ^ 2 := (by omega : 10 ≤ Bmax + 10).trans hlin
    exact (by omega : 2 * Bmax + (4 * Bmax ^ 2 + 4) + 12 ≤ 10 * (Bmax + 10) ^ 2).trans
      (Nat.mul_le_mul_left 10 hsq)
  have h5 : 10 * (Bmax + 10) ^ 8 ≤ 4000 * (C_m + cf + cHash + 4) * (Bmax + 10) ^ 8 :=
    Nat.mul_le_mul_right _ (by omega)
  dsimp only
  rw [show mLen + (Nat.log2 mLen + 1) + 24 * (cCap * (Nat.log2 mLen + 1) + 20) + 30 +
      2 * Bmax + (4 * Bmax ^ 2 + 4) + 10 + 2 =
      (mLen + (Nat.log2 mLen + 1) + 24 * (cCap * (Nat.log2 mLen + 1) + 20) + 30) +
        (2 * Bmax + (4 * Bmax ^ 2 + 4) + 12) by ring]
  exact Nat.add_le_add (h1.trans h2) (h3.trans h5)

theorem reach_fuel_le_T {α : ℝ} (hα1 : α ≤ 1 / 2)
    (cHash cCap cf C_m mLen Bmax vB depth ℓ b Δ Wmax : ℕ)
    (hB4 : 4 ≤ Bmax) (hmB : mLen + 2 ≤ Bmax) (hvB : vB ≤ Bmax) (hdep : depth ≤ Bmax)
    (hℓB : ℓ ≤ Bmax) (hbLe : b ≤ cHash * (Nat.log2 mLen + 1))
    (hΔLe : Δ ≤ cf * (Nat.log2 mLen + 1))
    (hLogW : Nat.log2 ((vB + 1 + 1) * (depth + 1) * (Wmax + 1) + 20) + 1 ≤
      C_m * (log1PlusAlpha α mLen + 1)) :
    let L := Nat.log2 mLen + 1
    let cap := cCap * L + 20
    let tPrime := 4 * Bmax ^ 2 + 4
    let tI := (mLen + L + 24 * cap + 30) + 2 * Bmax + tPrime + 10
    let tW := ℓ + 1 + b + Δ + 4
    tI + 1 + dcBodyFuel (vB + 1) depth Wmax 1 tW ≤
      2000 * (cCap + cHash + cf + 2) * (mLen + 4) ^ 2 +
      4000 * (C_m + cf + cHash + 4) * (Bmax + 10) ^ 8 := by
  have hLleB : Nat.log2 mLen + 1 ≤ Bmax + 10 := by have := Nat.log2_le_self mLen; omega
  set C0 := C_m + cf + cHash + 2
  have htW_le : ℓ + 1 + b + Δ + 4 ≤ C0 * (Bmax + 10) := by
    have hbB : b ≤ cHash * (Bmax + 10) := hbLe.trans (Nat.mul_le_mul_left _ hLleB)
    have hΔB : Δ ≤ cf * (Bmax + 10) := hΔLe.trans (Nat.mul_le_mul_left _ hLleB)
    rw [show C0 * (Bmax + 10) = C_m * (Bmax + 10) + cf * (Bmax + 10) + cHash * (Bmax + 10) +
      2 * (Bmax + 10) by dsimp only [C0]; ring]
    omega
  have hlogW_le : Nat.log2 ((depth + 1) * Wmax) ≤ C0 * (Bmax + 10) ^ 2 := by
    have h1 : (depth + 1) * Wmax ≤ (vB + 1 + 1) * (depth + 1) * (Wmax + 1) + 20 := by
      have h2 : (depth + 1) * Wmax ≤ (vB + 1 + 1) * (depth + 1) * Wmax := by
        rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
      have h3 : (vB + 1 + 1) * (depth + 1) * Wmax ≤ (vB + 1 + 1) * (depth + 1) * (Wmax + 1) :=
        Nat.mul_le_mul_left _ (Nat.le_succ _)
      omega
    have h2 : Nat.log2 ((depth + 1) * Wmax) ≤ C_m * (log1PlusAlpha α mLen + 1) :=
      (nat_log2_mono h1).trans (by omega)
    have h3 : log1PlusAlpha α mLen + 1 ≤ (Bmax + 10) ^ 2 := by
      have hp := log1PlusAlpha_le_poly hα1 mLen
      have hsq : (mLen + 2) ^ 2 ≤ (Bmax + 8) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hstep : (Bmax + 8) ^ 2 + 1 ≤ (Bmax + 10) ^ 2 := by nlinarith
      omega
    exact h2.trans ((Nat.mul_le_mul_left C_m h3).trans
      (Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)))
  have hBody := dcBodyFuel_le_poly (w := vB + 1) (d := depth) (Wmax := Wmax)
    (tW := ℓ + 1 + b + Δ + 4) (K := Bmax + 10) (C0 := C0)
    (by omega) (by dsimp only [C0]; omega) (by omega) (by omega) htW_le hlogW_le
  have hLleM : Nat.log2 mLen + 1 ≤ mLen + 1 := by have := Nat.log2_le_self mLen; omega
  have h1 : mLen + (Nat.log2 mLen + 1) + 24 * (cCap * (Nat.log2 mLen + 1) + 20) + 30 ≤
      (25 * cCap + 600) * (mLen + 4) := by
    have h24 : 24 * (cCap * (Nat.log2 mLen + 1)) ≤ 24 * cCap * (mLen + 4) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
    have hB : 24 * (cCap * (Nat.log2 mLen + 1)) ≤ 25 * cCap * (mLen + 4) :=
      h24.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
    rw [show mLen + (Nat.log2 mLen + 1) + 24 * (cCap * (Nat.log2 mLen + 1) + 20) + 30 =
        24 * (cCap * (Nat.log2 mLen + 1)) + (mLen + (Nat.log2 mLen + 1) + 510) by ring,
      show (25 * cCap + 600) * (mLen + 4) = 25 * cCap * (mLen + 4) + 600 * (mLen + 4) by ring]
    exact Nat.add_le_add hB (by omega)
  have h2 : (25 * cCap + 600) * (mLen + 4) ≤ 2000 * (cCap + cHash + cf + 2) * (mLen + 4) ^ 2 :=
    Nat.mul_le_mul (by linarith) (Nat.le_self_pow two_ne_zero _)
  have h3 : 2 * Bmax + (4 * Bmax ^ 2 + 4) + 11 ≤ 10 * (Bmax + 10) ^ 8 := by
    have hsq : (Bmax + 10) ^ 2 ≤ (Bmax + 10) ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
    have hlin : Bmax + 10 ≤ (Bmax + 10) ^ 2 := Nat.le_self_pow two_ne_zero _
    have hexp : 4 * Bmax ^ 2 ≤ 4 * (Bmax + 10) ^ 2 :=
      Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)
    have h10 : 10 ≤ (Bmax + 10) ^ 2 := (by omega : 10 ≤ Bmax + 10).trans hlin
    exact (by omega : 2 * Bmax + (4 * Bmax ^ 2 + 4) + 11 ≤ 10 * (Bmax + 10) ^ 2).trans
      (Nat.mul_le_mul_left 10 hsq)
  have h4 : 10 + (4 * C0 + 20) ≤ 4000 * (C_m + cf + cHash + 4) := by dsimp only [C0]; omega
  have h5 : 10 * (Bmax + 10) ^ 8 + (4 * C0 + 20) * (Bmax + 10) ^ 8 ≤
      4000 * (C_m + cf + cHash + 4) * (Bmax + 10) ^ 8 := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ h4
  dsimp only
  rw [show mLen + (Nat.log2 mLen + 1) + 24 * (cCap * (Nat.log2 mLen + 1) + 20) + 30 +
      2 * Bmax + (4 * Bmax ^ 2 + 4) + 10 + 1 + _ =
      (mLen + (Nat.log2 mLen + 1) + 24 * (cCap * (Nat.log2 mLen + 1) + 20) + 30) +
        ((2 * Bmax + (4 * Bmax ^ 2 + 4) + 11) +
          dcBodyFuel (vB + 1) depth Wmax 1 (ℓ + 1 + b + Δ + 4)) by ring]
  exact Nat.add_le_add (h1.trans h2) ((Nat.add_le_add h3 hBody).trans h5)

end ReachBounds

end Papers.arxiv_2512_09374
