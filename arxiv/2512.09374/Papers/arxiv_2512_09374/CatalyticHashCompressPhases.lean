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

public import Papers.arxiv_2512_09374.CatalyticHashCompressSimBase

/-!
# Phase-Level Simulation Lemmas for `hashCompMachine`

This module factors the simulation context `HCCtx` and per-phase execution specifications
(`phase0_spec`, `phase4_spec`, `phase6_spec`, `phase9Read_spec`, `phase11_spec`,
`phase1Read_spec`) for the catalytic hash-compression machine `hashCompMachine`.
-/

public section

namespace Papers.arxiv_2512_09374

open Turing.MultiTapeTM

/-! ### 1. Bit-Level and Combinatorial Helpers -/

theorem writeBits_zero_m {catLen : ℕ} (τ : Fin catLen → Bool) (off val : ℕ) :
    writeBits τ off 0 val = τ := by
  funext i; dsimp only [writeBits_eq]; simp

theorem writeBits_succ_m {catLen : ℕ} (τ : Fin catLen → Bool) {off len val : ℕ}
    (h : off + len < catLen) :
    Function.update (writeBits τ off len val) ⟨off + len, h⟩ (val.testBit len) =
      writeBits τ off (len + 1) val := by
  funext i
  by_cases hi : i.val = off + len
  · have hfeq : i = ⟨off + len, h⟩ := Fin.ext hi
    subst hfeq
    rw [Function.update_self, writeBits_apply_mem τ (by dsimp; omega) (by dsimp; omega)]
    simp
  · rw [Function.update_of_ne (fun h' => hi (congrArg Fin.val h'))]
    dsimp only [writeBits_eq]
    by_cases h1 : off ≤ i.val ∧ i.val < off + len
    · have h2 : off ≤ i.val ∧ i.val < off + (len + 1) := ⟨h1.1, by omega⟩
      simp [h1, h2]
    · have h2 : ¬ (off ≤ i.val ∧ i.val < off + (len + 1)) := by omega
      simp [h1, h2]

theorem readBits_zero_m {catLen : ℕ} (τ : Fin catLen → Bool) (off : ℕ) :
    readBits τ off 0 = 0 := rfl

theorem readBits_succ_m {catLen : ℕ} (τ : Fin catLen → Bool) {off len : ℕ}
    (h : off + len < catLen) :
    (if τ ⟨off + len, h⟩ then readBits τ off len + 2 ^ len else readBits τ off len) =
      readBits τ off (len + 1) := by
  induction len generalizing off with
  | zero =>
    simp only [readBits_zero, readBits_succ]
    have h' : off < catLen := by omega
    simp only [h', ↓reduceDIte, Nat.add_zero, pow_zero]
    cases τ ⟨off, h'⟩ <;> rfl
  | succ len ih =>
    have h0 : off < catLen := by omega
    have h1 : (off + 1) + len < catLen := by omega
    have hrec := ih h1
    have hfin : (⟨off + (len + 1), h⟩ : Fin catLen) = ⟨off + 1 + len, h1⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hfin]
    conv_rhs => rw [readBits_succ]
    conv_lhs => rw [readBits_succ]
    simp only [h0, ↓reduceDIte]
    rw [← hrec]
    cases τ ⟨off + 1 + len, h1⟩
    · simp
    · simp only [↓reduceIte, pow_succ']; ring

theorem writeBits_readBits_at {catLen : ℕ} (τc τ : Fin catLen → Bool)
    {off len : ℕ} {i : Fin catLen} (h1 : off ≤ i.val) (h2 : i.val < off + len)
    (hbd : off + len ≤ catLen) :
    writeBits τc off len (readBits τ off len) i = τ i := by
  rw [writeBits_apply_mem τc h1 h2, testBit_readBits τ (by omega) hbd]
  exact congrArg τ (Fin.ext (by dsimp only; omega))

theorem isGoodHashPrefix_mem_lt {good : List ℕ → ℕ → Bool} {b : ℕ} {hs : List ℕ}
    (h : IsGoodHashPrefix good b hs) : ∀ v ∈ hs, v < 2 ^ b := by
  cases hs with
  | nil => simp
  | cons a as =>
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    exact (h i hi).1

theorem goodPrefix_congr_tau {c1 : ℕ} {τ τc : Fin c1 → Bool} {maskN : List ℕ} {b k : ℕ}
    (hk : k ≤ maskN.length)
    (hgood : ∀ j < k, (decodeMask maskN).getD j none ≠ some false →
      ∀ i : Fin c1, j * b ≤ i.val → i.val < (j + 1) * b → τc i = τ i) :
    goodPrefixFromTape τc (decodeMask maskN) b k = goodPrefixFromTape τ (decodeMask maskN) b k ∧
    (List.range (countGoodBefore maskN k)).map
        (fun slot => readBits τc (nthValIdx 2 maskN slot * b) b) =
      goodPrefixFromTape τ (decodeMask maskN) b k ∧
    countGoodBefore maskN k = (goodPrefixFromTape τ (decodeMask maskN) b k).length ∧
    (∀ slot < countGoodBefore maskN k, nthValIdx 2 maskN slot < maskN.length) := by
  have hgp : goodPrefixFromTape τc (decodeMask maskN) b k =
      goodPrefixFromTape τ (decodeMask maskN) b k := by
    dsimp only [goodPrefixFromTape_eq]
    refine List.map_congr_left fun j hj => ?_
    obtain ⟨hjr, hjt⟩ := List.mem_filter.mp hj
    have hjk : j < k := List.mem_range.mp hjr
    have hne : (decodeMask maskN).getD j none ≠ some false := by
      have heq : (decodeMask maskN).getD j none = some true := beq_iff_eq.mp hjt
      rw [heq]; decide
    refine readBits_congr fun i h1 h2 => hgood j hjk hne i h1 ?_
    rw [Nat.add_mul, one_mul]; exact h2
  have hmap : (List.range (countGoodBefore maskN k)).map
      (fun slot => readBits τc (nthValIdx 2 maskN slot * b) b) =
      goodPrefixFromTape τ (decodeMask maskN) b k :=
    (goodPrefixFromTape_eq_map_nthValIdx τc maskN b k hk).trans hgp
  have hlen : countGoodBefore maskN k = (goodPrefixFromTape τ (decodeMask maskN) b k).length := by
    have := congrArg List.length hmap
    simpa only [List.length_map, List.length_range] using this
  have hlt : ∀ slot < countGoodBefore maskN k, nthValIdx 2 maskN slot < maskN.length := by
    intro slot hsl
    rw [filter_good_take_getD hk hsl]
    set f := (List.range k).filter fun j => (decodeMask maskN).getD j none == some true
    have hsl' : slot < f.length := by rwa [← countGoodBefore_eq_good_filter hk]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsl', Option.getD_some]
    exact lt_of_lt_of_le (List.mem_range.mp (List.mem_filter.mp (List.getElem_mem hsl')).1) hk
  exact ⟨hgp, hmap, hlen, hlt⟩

theorem badRank_lt_of_lt_and_bad {p : ℕ → Bool} {u h : ℕ}
    (hu : u < h) (hpu : p u = true) :
    ((List.range u).filter p).length < badRank p h := by
  dsimp only [badRank_eq]
  have hsplit : List.range h = List.range u ++ (List.range (h - u)).map (· + u) := by
    conv_lhs => rw [show h = u + (h - u) by omega, List.range_add]
    congr 1; apply List.map_congr_left; intro a _; omega
  rw [hsplit, List.filter_append, List.length_append]
  have hmem : u ∈ ((List.range (h - u)).map (· + u)).filter p := by
    simp only [List.mem_filter, List.mem_map, List.mem_range, hpu, and_true]
    exact ⟨0, by omega, by omega⟩
  exact Nat.lt_add_of_pos_right (List.length_pos_of_mem hmem)

theorem exists_least_good {good : List ℕ → ℕ → Bool} {b s : ℕ} {hs : List ℕ}
    (hs_pos : 0 < s) (hsb : s < b)
    (hd : ((List.range (2 ^ b)).filter fun u => !good hs u).length ≤ 2 ^ (b - s)) :
    ∃ c < 2 ^ b, good hs c = true ∧ ∀ u < c, good hs u = false := by
  classical
  have hex : ∃ c, c < 2 ^ b ∧ good hs c = true := by
    by_contra hnone
    push Not at hnone
    have hflt : (List.range (2 ^ b)).filter (fun u => !good hs u) = List.range (2 ^ b) := by
      rw [List.filter_eq_self]
      intro u hu
      have hf := hnone u (List.mem_range.mp hu)
      simp [Bool.eq_false_iff.mpr hf]
    rw [hflt, List.length_range] at hd
    have hlt : 2 ^ (b - s) < 2 ^ b := Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega)
    omega
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun u hu => ?_⟩
  have hnot := Nat.find_min hex hu
  push Not at hnot
  exact Bool.eq_false_iff.mpr (hnot (lt_trans hu (Nat.find_spec hex).1))

/-! ### 2. Factored Phase-by-Phase Simulation Context (`HCCtx`) -/

/-- Bundled context for a catalytic hash-and-compress execution. -/
structure HCCtx where
  /-- Hash seed length factor `c` (so each seed has `c * L` bits). -/
  c : ℕ
  /-- Logarithmic depth multiplier for the layered target instance. -/
  dL : ℕ
  /-- Target number of layers as a function of input length. -/
  ℓFn : ℕ → ℕ
  /-- Block step size `Δ(n)` as a function of input length. -/
  ΔFn : ℕ → ℕ
  /-- Good-hash-extension predicate on prefixes and candidate seeds. -/
  good : List ℕ → ℕ → Bool
  /-- Evaluation predicate on a full sequence of good hash seeds. -/
  eval : List ℕ → Bool
  /-- Oracle language answering extension and evaluation queries. -/
  A : Set (List Bool)
  /-- Encoded input bitstring. -/
  x : List Bool
  /-- Available catalytic tape length. -/
  c1 : ℕ
  /-- Initial catalytic tape contents. -/
  τ : Fin c1 → Bool
  hc : 2 ≤ c
  hdL : 1 ≤ dL
  hℓ1 : 1 ≤ ℓFn x.length
  hℓle : ℓFn x.length ≤ dL * (Nat.log2 x.length + 1)
  hΔ1 : 1 ≤ ΔFn x.length
  hA_good : ∀ hs cand, hs.length < (ℓFn x.length + min (ℓFn x.length) (ΔFn x.length) - 1) /
      min (ℓFn x.length) (ΔFn x.length) →
    (∀ h ∈ hs, h < 2 ^ (c * (Nat.log2 x.length + 1))) →
    (hashCompQuery false x (min (ℓFn x.length) (ΔFn x.length))
      (c * (Nat.log2 x.length + 1)) hs cand ∈ A ↔ good hs cand = true)
  hA_eval : ∀ hs, hs.length = (ℓFn x.length + min (ℓFn x.length) (ΔFn x.length) - 1) /
      min (ℓFn x.length) (ΔFn x.length) →
    (∀ h ∈ hs, h < 2 ^ (c * (Nat.log2 x.length + 1))) →
    (hashCompQuery true x (min (ℓFn x.length) (ΔFn x.length))
      (c * (Nat.log2 x.length + 1)) hs 0 ∈ A ↔ eval hs = true)
  hcat : (c + 1) * ((ℓFn x.length + min (ℓFn x.length) (ΔFn x.length) - 1) /
      min (ℓFn x.length) (ΔFn x.length)) * (c * (Nat.log2 x.length + 1)) ≤ c1
  hdens : ∀ hs, hs.length < (ℓFn x.length + min (ℓFn x.length) (ΔFn x.length) - 1) /
      min (ℓFn x.length) (ΔFn x.length) →
    IsGoodHashPrefix good (c * (Nat.log2 x.length + 1)) hs →
    ((List.range (2 ^ (c * (Nat.log2 x.length + 1)))).filter fun h => !good hs h).length ≤
      2 ^ (c * (Nat.log2 x.length + 1) - (Nat.log2 x.length + 1))

namespace HCCtx

/-- Hash-and-compress catalytic oracle machine instantiated on `C`. -/
abbrev M (C : HCCtx) := hashCompMachine C.c C.ℓFn C.ΔFn
/-- Logarithmic scale `Nat.log2 C.x.length + 1`. -/
abbrev L (C : HCCtx) := Nat.log2 C.x.length + 1
/-- Bit-length `C.c * C.L` of each hash seed. -/
abbrev b (C : HCCtx) := C.c * C.L
/-- Block width `C.L` used for catalytic compression. -/
abbrev s (C : HCCtx) := C.L
/-- Clamped block step `min (C.ℓFn |x|) (C.ΔFn |x|)`. -/
abbrev Δ (C : HCCtx) := min (C.ℓFn C.x.length) (C.ΔFn C.x.length)
/-- Total number of hash-seed blocks `⌈ℓ / Δ⌉`. -/
abbrev q (C : HCCtx) := (C.ℓFn C.x.length + C.Δ - 1) / C.Δ
/-- Total number of catalytic register slots `(C.c + 1) * C.q`. -/
abbrev t (C : HCCtx) := (C.c + 1) * C.q
/-- Packed hash-and-compress parameter tuple for `C`. -/
abbrev P (C : HCCtx) : HCParams := (C.x.length, C.b, C.s, C.Δ, C.q, C.t)
/-- Workspace bound for the hash-and-compress execution. -/
abbrev Smax (C : HCCtx) := (4000 * (C.c + 2) * (C.dL + 1) + 4000) * C.L
/-- Maximum tape head position bound for `C`. -/
abbrev PosMax (C : HCCtx) := C.x.length + C.c1
/-- Maximum oracle query bitstring length bound for `C`. -/
abbrev QlenMax (C : HCCtx) :=
  (2 * (300 * (C.c + 2) * (C.dL + 1) * C.L) + 1) + C.x.length + C.q * C.b

/-- Bounded oracle-machine execution segment for `C`. -/
abbrev Seg (C : HCCtx) :=
  HCSeg C.M C.A (hcVirtualQuery (c1 := C.c1) C.x) C.x C.Smax C.PosMax C.QlenMax

theorem hL1 (C : HCCtx) : 1 ≤ C.L := Nat.succ_pos _
theorem hs_pos (C : HCCtx) : 0 < C.s := C.hL1
theorem hsb (C : HCCtx) : C.s < C.b := by have := C.hc; have := C.hL1; nlinarith
theorem hbpos (C : HCCtx) : 0 < C.b := lt_trans C.hs_pos C.hsb
theorem hΔ_pos (C : HCCtx) : 1 ≤ C.Δ := le_min C.hℓ1 C.hΔ1
theorem hΔ_le (C : HCCtx) : C.Δ ≤ C.dL * C.L := (min_le_left _ _).trans C.hℓle
theorem hq1 (C : HCCtx) : 1 ≤ C.q :=
  (Nat.le_div_iff_mul_le C.hΔ_pos).mpr (by have := C.hΔ_pos; have := C.hℓ1; omega)
theorem hq_le (C : HCCtx) : C.q ≤ C.dL * C.L := by
  have hmul : C.ℓFn C.x.length ≤ C.Δ * C.ℓFn C.x.length := Nat.le_mul_of_pos_left _ C.hΔ_pos
  have hqℓ : C.q ≤ C.ℓFn C.x.length :=
    (Nat.div_le_iff_le_mul_add_pred C.hΔ_pos).mpr (by have := C.hΔ_pos; omega)
  exact hqℓ.trans C.hℓle
theorem ht_le (C : HCCtx) : C.t ≤ (C.c + 1) * C.dL * C.L := by
  calc (C.c + 1) * C.q ≤ (C.c + 1) * (C.dL * C.L) := Nat.mul_le_mul_left _ C.hq_le
    _ = (C.c + 1) * C.dL * C.L := (Nat.mul_assoc ..).symm
theorem hq_le_t (C : HCCtx) : C.q ≤ C.t :=
  Nat.le_mul_of_pos_left C.q (by have := C.hc; omega)
theorem hfree_cap (C : HCCtx) : C.q * C.b ≤ (C.t - C.q) * C.s := by
  have hsub : C.t - C.q = C.c * C.q := by
    dsimp only [HCCtx.t]; rw [Nat.add_mul, one_mul, Nat.add_sub_cancel]
  rw [hsub, Nat.mul_comm C.c C.q, Nat.mul_assoc]
theorem hcat_tb (C : HCCtx) : C.t * C.b ≤ C.c1 := C.hcat

theorem hS_helper (C : HCCtx) (P0 : HCParams) (ph k mG bit val p2 cand cnt : ℕ)
    (mask : List ℕ) (ansB useF : Bool)
    (h1 : P0 = C.P ∨ (P0.1 ≤ C.x.length ∧ P0.2 = (0, 0, 0, 0, 0)))
    (h2 : ph ≤ 13) (h3 : k ≤ max C.t C.q) (h4 : mG ≤ C.q) (h5 : bit ≤ C.b)
    (h6 : val ≤ 2 ^ C.b) (h7 : p2 ≤ 2 ^ C.b) (h8 : cand ≤ 2 ^ C.b) (h9 : cnt ≤ 2 ^ C.b)
    (h10 : mask.length ≤ C.t) (h11 : ∀ v ∈ mask, v ≤ 2) :
    let st : HCState := (P0, (ph, k, mG, bit, val, p2, cand, cnt), mask, ansB, useF)
    (encHCState st).length ≤ C.Smax ∧
    (∀ pos ≤ C.QlenMax, (encHCQState (hcQInit (st, pos))).length ≤ C.Smax) ∧
    (encHCQState (true, none, none)).length ≤ C.Smax ∧
    (encHCQState (true, some false, none)).length ≤ C.Smax ∧
    (encHCQState (true, some true, none)).length ≤ C.Smax :=
  hc_state_size_bounds C.hc C.hdL rfl rfl C.hΔ_le C.hq_le C.ht_le h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11

theorem mkOpStep (C : HCCtx) (st : HCState) (τc : Fin C.c1 → Bool) (outc : List Bool)
    (op : CatOp) (hnh : C.M.halted st = false) (hop : C.M.stepOp st = some op)
    (hal : op.IsOuterAllowed C.c1) (hsp : op.scanPos ≤ C.PosMax)
    (hS1 : (encHCState st).length ≤ C.Smax)
    (hSq0 : (encHCQState (hcQInit (st, 0))).length ≤ C.Smax) :
    let res := execCatOpSem ∅ C.x τc [] outc op
    C.Seg ⟨st, τc, outc⟩ ⟨C.M.next (st, res.2.2.2), res.1, res.2.2.1⟩ 1 := by
  refine HCSeg.single ?_ hnh hS1 hSq0
    (fun op' h => by rw [hop] at h; cases h; exact ⟨hal, hsp⟩)
    (fun h => by rw [hop] at h; cases h)
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  rw [hnh, hop]; simp

theorem mkQueryStep (C : HCCtx) (ph k mG bit val p2 cand cnt : ℕ)
    (mask : List ℕ) (ansB useF : Bool) (τc : Fin C.c1 → Bool) (outc : List Bool)
    (hnh : C.M.halted (C.P, (ph, k, mG, bit, val, p2, cand, cnt), mask, ansB, useF) = false)
    (hop : C.M.stepOp (C.P, (ph, k, mG, bit, val, p2, cand, cnt), mask, ansB, useF) = none)
    (h2 : ph ≤ 13) (h3 : k ≤ max C.t C.q) (h4 : mG ≤ C.q) (h5 : bit ≤ C.b)
    (h6 : val ≤ 2 ^ C.b) (h7 : p2 ≤ 2 ^ C.b) (h8 : cand ≤ 2 ^ C.b) (h9 : cnt ≤ 2 ^ C.b)
    (h10 : mask.length ≤ C.t) (h11 : ∀ v ∈ mask, v ≤ 2)
    (hm_le :
      (hcQueryMeta (C.P, (ph, k, mG, bit, val, p2, cand, cnt), mask, ansB, useF)).2.2.1 ≤ C.q)
    (hcand_le :
      (hcQueryMeta (C.P, (ph, k, mG, bit, val, p2, cand, cnt), mask, ansB, useF)).2.2.2 ≤ 2 ^ C.b)
    (hreadOk :
      let qm := hcQueryMeta (C.P, (ph, k, mG, bit, val, p2, cand, cnt), mask, ansB, useF)
      if qm.2.1 then
        qm.2.2.1 * C.b ≤ ((List.range mask.length).filter fun j =>
          (decodeMask mask).getD j none == some false).length * C.s
      else ∀ slot < qm.2.2.1, nthValIdx 2 mask slot < mask.length) :
    C.Seg ⟨(C.P, (ph, k, mG, bit, val, p2, cand, cnt), mask, ansB, useF), τc, outc⟩
      ⟨C.M.next ((C.P, (ph, k, mG, bit, val, p2, cand, cnt), mask, ansB, useF),
        some (@decide (hcVirtualQuery C.x
          (C.P, (ph, k, mG, bit, val, p2, cand, cnt), mask, ansB, useF) τc ∈ C.A)
          (Classical.propDecidable _))),
        τc, outc⟩ 1 := by
  classical
  let st : HCState := (C.P, (ph, k, mG, bit, val, p2, cand, cnt), mask, ansB, useF)
  have hSb := C.hS_helper C.P ph k mG bit val p2 cand cnt mask ansB useF (Or.inl rfl)
    h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have hql : (hcVirtualQuery C.x st τc).length ≤ C.QlenMax :=
    hc_qlen_bound C.hc C.hdL rfl C.hΔ_le C.hq_le τc rfl hm_le hcand_le
  refine HCSeg.single ?_ hnh hSb.1 (hSb.2.1 0 (Nat.zero_le _))
    (fun op' h => by rw [hop] at h; cases h)
    (fun _ => ⟨hql, hcQReader_spec C.c C.ℓFn C.ΔFn C.x st τc rfl C.hs_pos C.hsb.le
      ((Nat.mul_le_mul_right C.b h10).trans C.hcat_tb)
      (Nat.le_add_right _ _) (Nat.le_add_left _ _) hreadOk
      (fun pos hpos => ⟨hSb.2.1 pos (hpos.trans hql), hSb.2.2⟩)⟩)
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  rw [hnh, hop]; simp

/-! ### 3. Phase 0, 1-Read, 4, 6, 9-Read, and 11 Sub-Lemmas -/

theorem phase0_spec (C : HCCtx) :
    C.Seg ⟨C.M.init, C.τ, []⟩
      ⟨(C.P, (1, 0, 0, 0, 0, 1, 0, 0), [], false, false), C.τ, []⟩ (C.x.length + 1) := by
  have h1pow : 1 ≤ 2 ^ C.b := Nat.one_le_two_pow
  have hscan : ∀ j ≤ C.x.length, C.Seg ⟨C.M.init, C.τ, []⟩
      ⟨((j, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 1, 0, 0), [], false, false), C.τ, []⟩ j := by
    intro j hj
    induction j with
    | zero => exact HCSeg.refl _
    | succ j ih =>
      have hprev := ih (by omega)
      have hSb := C.hS_helper (j, 0, 0, 0, 0, 0) 0 0 0 0 0 1 0 0 [] false false
        (Or.inr ⟨by omega, rfl⟩) (by omega) (by omega) (by omega) (by omega) (by omega)
        h1pow (by omega) (by omega) (by simp) (by simp)
      have hstep1 := C.mkOpStep ((j, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 1, 0, 0), [], false, false)
        C.τ [] (.readInput j) rfl rfl trivial
        (by dsimp only [CatOp.scanPos_eq, HCCtx.PosMax]; omega)
        hSb.1 (hSb.2.1 0 (Nat.zero_le _))
      have hxSome : (C.x[j]?).isSome = true := by rw [List.getElem?_eq_getElem (by omega)]; rfl
      have hnext_eq : C.M.next (((j, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 1, 0, 0), [], false, false),
          C.x[j]?) = ((j + 1, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 1, 0, 0), [], false, false) := by
        simp [hashCompMachine_eq, hcNext_eq, hxSome]
      simp only [execCatOpSem_eq, hnext_eq] at hstep1
      exact hprev.trans hstep1
  have hpre := hscan C.x.length le_rfl
  have hSb := C.hS_helper (C.x.length, 0, 0, 0, 0, 0) 0 0 0 0 0 1 0 0 [] false false
    (Or.inr ⟨le_rfl, rfl⟩) (by omega) (by omega) (by omega) (by omega) (by omega)
    h1pow (by omega) (by omega) (by simp) (by simp)
  have hstep1 := C.mkOpStep
    ((C.x.length, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 1, 0, 0), [], false, false)
    C.τ [] (.readInput C.x.length) rfl rfl trivial
    (by dsimp only [CatOp.scanPos_eq, HCCtx.PosMax]; omega)
    hSb.1 (hSb.2.1 0 (Nat.zero_le _))
  have hxNone : C.x[C.x.length]? = none := List.getElem?_eq_none le_rfl
  have hmin_eq : (if C.ℓFn C.x.length < C.ΔFn C.x.length then C.ℓFn C.x.length
      else C.ΔFn C.x.length) = C.Δ := by
    by_cases h : C.ℓFn C.x.length < C.ΔFn C.x.length
    · simp only [h, ↓reduceIte, min_eq_left h.le]
    · simp only [h, ↓reduceIte, min_eq_right (Nat.le_of_not_lt h)]
  have hnext_eq : C.M.next (((C.x.length, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 1, 0, 0),
      [], false, false), C.x[C.x.length]?) =
      (C.P, (1, 0, 0, 0, 0, 1, 0, 0), [], false, false) := by
    simp only [hashCompMachine_eq, hcNext_eq, hxNone, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte, hmin_eq]
  simp only [execCatOpSem_eq, hnext_eq] at hstep1
  exact hpre.trans hstep1

private theorem seg_loop_of_step (C : HCCtx) {N : ℕ}
    (f : ℕ → CatalyticImplicitOracleMachine.Cfg HCState C.c1)
    (hstep : ∀ j < N, C.Seg (f j) (f (j + 1)) 1) :
    ∀ j ≤ N, C.Seg (f 0) (f j) j := by
  intro j hj
  induction j with
  | zero => exact HCSeg.refl _
  | succ j ih => exact (ih (by omega)).trans (hstep j (by omega))

private theorem k_mul_b_add_lt (C : HCCtx) {k j : ℕ} (hk : k < C.t) (hj : j < C.b) :
    k * C.b + j < C.c1 := by
  have hctb := C.hcat_tb
  have h1 : (k + 1) * C.b ≤ C.t * C.b := Nat.mul_le_mul_right C.b hk
  rw [Nat.add_mul, one_mul] at h1; omega

theorem phase4_spec (C : HCCtx) (k mG val cnt : ℕ) (mask : List ℕ) (τc : Fin C.c1 → Bool)
    (hk : k < C.t) (hmG : mG ≤ C.q) (hval : val ≤ 2 ^ C.b) (hcnt : cnt ≤ 2 ^ C.b)
    (hml : mask.length ≤ C.t) (hmvs : ∀ v ∈ mask, v ≤ 2) :
    C.Seg ⟨(C.P, (4, k, mG, 0, val, 1, 0, cnt), mask, false, false), τc, []⟩
      ⟨(C.P, (1, k + 1, mG, 0, 0, 1, 0, 0), mask ++ [1], false, false),
        writeBits τc (k * C.b) (C.b - C.s) cnt, []⟩ (C.b - C.s + 1) := by
  have h1pow : 1 ≤ 2 ^ C.b := Nat.one_le_two_pow
  have hloop : C.Seg ⟨(C.P, (4, k, mG, 0, val, 1, 0, cnt), mask, false, false), τc, []⟩
      ⟨(C.P, (4, k, mG, C.b - C.s, val, 1, 0, cnt / 2 ^ (C.b - C.s)), mask, false, false),
        writeBits τc (k * C.b) (C.b - C.s) cnt, []⟩ (C.b - C.s) := by
    simpa [writeBits_zero_m] using C.seg_loop_of_step
      (fun j => ⟨(C.P, (4, k, mG, j, val, 1, 0, cnt / 2 ^ j), mask, false, false),
        writeBits τc (k * C.b) j cnt, []⟩) (fun j hj => by
      have hkbj : k * C.b + j < C.c1 := C.k_mul_b_add_lt hk (by omega)
      have hSb := C.hS_helper C.P 4 k mG j val 1 0 (cnt / 2 ^ j) mask false false (Or.inl rfl)
        (by omega) (by omega) hmG (by omega) hval h1pow (by omega)
        ((Nat.div_le_self cnt _).trans hcnt) hml hmvs
      have hstep1 := C.mkOpStep (C.P, (4, k, mG, j, val, 1, 0, cnt / 2 ^ j), mask, false, false)
        (writeBits τc (k * C.b) j cnt) []
        (.writeCat (k * C.b + j) (decide ((cnt / 2 ^ j) % 2 = 1)))
        rfl (by simp [hashCompMachine_eq, hcStepOp_eq, hj])
        hkbj (by
          dsimp only [CatOp.scanPos_eq, HCCtx.PosMax]; omega) hSb.1 (hSb.2.1 0 (Nat.zero_le _))
      have hdiv_step : cnt / 2 ^ j / 2 = cnt / 2 ^ (j + 1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ]
      have hnext_eq : C.M.next ((C.P, (4, k, mG, j, val, 1, 0, cnt / 2 ^ j), mask, false, false),
          none) = (C.P, (4, k, mG, j + 1, val, 1, 0, cnt / 2 ^ (j + 1)), mask, false, false) := by
        simp [hashCompMachine_eq, hcNext_eq, hj, hdiv_step]
      have hwb : Function.update (writeBits τc (k * C.b) j cnt) ⟨k * C.b + j, hkbj⟩
          (decide ((cnt / 2 ^ j) % 2 = 1)) = writeBits τc (k * C.b) (j + 1) cnt := by
        rw [← Nat.testBit_eq_decide_div_mod_eq]; exact writeBits_succ_m τc hkbj
      simpa only [execCatOpSem_eq, hkbj, ↓reduceDIte, hnext_eq, hwb] using hstep1) (C.b -
        C.s) le_rfl
  have hpre := hloop
  have hSb := C.hS_helper C.P 4 k mG (C.b - C.s) val 1 0 (cnt / 2 ^ (C.b - C.s)) mask false false
    (Or.inl rfl) (by omega) (by omega) hmG (by omega) hval h1pow (by omega)
    ((Nat.div_le_self cnt _).trans hcnt) hml hmvs
  have hstepE := C.mkOpStep
    (C.P, (4, k, mG, C.b - C.s, val, 1, 0, cnt / 2 ^ (C.b - C.s)), mask, false, false)
    (writeBits τc (k * C.b) (C.b - C.s) cnt) [] .nop
    rfl (by simp [hashCompMachine_eq, hcStepOp_eq]) trivial (Nat.zero_le _)
    hSb.1 (hSb.2.1 0 (Nat.zero_le _))
  have hnextE : C.M.next ((C.P, (4, k, mG, C.b - C.s, val, 1, 0, cnt / 2 ^ (C.b - C.s)),
      mask, false, false), none) =
      (C.P, (1, k + 1, mG, 0, 0, 1, 0, 0), mask ++ [1], false, false) := by
    simp [hashCompMachine_eq, hcNext_eq]
  simp only [execCatOpSem_eq, hnextE] at hstepE
  exact hpre.trans hstepE

theorem phase6_spec (C : HCCtx) (k mG val : ℕ) (mask : List ℕ) (τc : Fin C.c1 → Bool)
    (hk : k < C.q) (hmG : mG ≤ C.q) (hval : val ≤ 2 ^ C.b) (hml : mask.length = C.t)
    (hmvs : ∀ v ∈ mask, v ≤ 2)
    (hcap : (k + 1) * C.b ≤
      ((List.range mask.length).filter fun j =>
        (decodeMask mask).getD j none == some false).length * C.s) :
    C.Seg ⟨(C.P, (6, k, mG, 0, val, 1, 0, 0), mask, false, true), τc, []⟩
      ⟨(C.P, (5, k + 1, mG, 0, 0, 1, 0, 0), mask, false, true),
        writeFreeWord τc (decodeMask mask) C.b C.s k val, []⟩ (C.b + 1) := by
  have h1pow : 1 ≤ 2 ^ C.b := Nat.one_le_two_pow
  have hctb := C.hcat_tb
  let wStep := fun (acc : Fin C.c1 → Bool) (u : ℕ) =>
    let p := freeBitPos (decodeMask mask) C.b C.s (k * C.b + u)
    if hp : p < C.c1 then Function.update acc ⟨p, hp⟩ (val.testBit u) else acc
  have hloop : ∀ j ≤ C.b, C.Seg
      ⟨(C.P, (6, k, mG, 0, val, 1, 0, 0), mask, false, true), τc, []⟩
      ⟨(C.P, (6, k, mG, j, val / 2 ^ j, 1, 0, 0), mask, false, true),
        (List.range j).foldl wStep τc, []⟩ j := by
    intro j hj
    induction j with
    | zero => simpa using HCSeg.refl _
    | succ j ih =>
      have hprev := ih (by omega)
      have hdiv : (k * C.b + j) / C.s <
          ((List.range mask.length).filter fun u =>
            (decodeMask mask).getD u none == some false).length :=
        Nat.div_lt_of_lt_mul (by
          rw [Nat.mul_comm C.s]
          have : k * C.b + j < (k + 1) * C.b := by rw [Nat.add_mul, one_mul]; omega
          exact lt_of_lt_of_le this hcap)
      have hpos_eq : hcFreeBitPos mask C.b C.s (k * C.b + j) =
          freeBitPos (decodeMask mask) C.b C.s (k * C.b + j) := hcFreeBitPos_eq_freeBitPos hdiv
      have hpos_lt : freeBitPos (decodeMask mask) C.b C.s (k * C.b + j) < C.c1 := by
        have hlt := freeBitPos_lt C.hs_pos C.hsb.le (by rwa [decodeMask_length])
        rw [decodeMask_length, hml] at hlt; omega
      have hpos_lt' : hcFreeBitPos mask C.b C.s (k * C.b + j) < C.c1 := hpos_eq ▸ hpos_lt
      have hSb := C.hS_helper C.P 6 k mG j (val / 2 ^ j) 1 0 0 mask false true (Or.inl rfl)
        (by omega) (by omega) hmG (by omega) ((Nat.div_le_self val _).trans hval) h1pow
        (by omega) (by omega) (by omega) hmvs
      have hstep1 := C.mkOpStep (C.P, (6, k, mG, j, val / 2 ^ j, 1, 0, 0), mask, false, true)
        ((List.range j).foldl wStep τc) []
        (.writeCat (hcFreeBitPos mask C.b C.s (k * C.b + j)) (decide ((val / 2 ^ j) % 2 = 1)))
        rfl (by simp [hashCompMachine_eq, hcStepOp_eq, show j < C.b by omega])
        hpos_lt' (by dsimp only [CatOp.scanPos_eq, HCCtx.PosMax]; omega)
        hSb.1 (hSb.2.1 0 (Nat.zero_le _))
      have hdiv_step : val / 2 ^ j / 2 = val / 2 ^ (j + 1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ]
      have hnext_eq : C.M.next ((C.P, (6, k, mG, j, val / 2 ^ j, 1, 0, 0), mask, false, true),
          none) = (C.P, (6, k, mG, j + 1, val / 2 ^ (j + 1), 1, 0, 0), mask, false, true) := by
        simp [hashCompMachine_eq, hcNext_eq, show j < C.b by omega, hdiv_step]
      have hfold_succ : Function.update ((List.range j).foldl wStep τc)
          ⟨hcFreeBitPos mask C.b C.s (k * C.b + j), hpos_lt'⟩ (decide ((val / 2 ^ j) % 2 = 1)) =
          (List.range (j + 1)).foldl wStep τc := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only [wStep]
        rw [dite_eq_left hpos_lt, ← Nat.testBit_eq_decide_div_mod_eq]
        congr 1; exact Fin.ext hpos_eq
      simp only [execCatOpSem_eq, hpos_lt', ↓reduceDIte, hnext_eq, hfold_succ] at hstep1
      exact hprev.trans hstep1
  have hpre := hloop C.b le_rfl
  have hSb := C.hS_helper C.P 6 k mG C.b (val / 2 ^ C.b) 1 0 0 mask false true (Or.inl rfl)
    (by omega) (by omega) hmG (by omega) ((Nat.div_le_self val _).trans hval) h1pow
    (by omega) (by omega) (by omega) hmvs
  have hstepE := C.mkOpStep (C.P, (6, k, mG, C.b, val / 2 ^ C.b, 1, 0, 0), mask, false, true)
    ((List.range C.b).foldl wStep τc) [] .nop
    rfl (by simp [hashCompMachine_eq, hcStepOp_eq]) trivial (Nat.zero_le _)
    hSb.1 (hSb.2.1 0 (Nat.zero_le _))
  have hnextE : C.M.next ((C.P, (6, k, mG, C.b, val / 2 ^ C.b, 1, 0, 0), mask, false, true), none) =
      (C.P, (5, k + 1, mG, 0, 0, 1, 0, 0), mask, false, true) := by
    simp [hashCompMachine_eq, hcNext_eq]
  simp only [execCatOpSem_eq, hnextE] at hstepE
  exact hpre.trans hstepE

theorem phase9Read_spec (C : HCCtx) (k mG : ℕ) (mask : List ℕ) (ansBit useFree : Bool)
    (τc : Fin C.c1 → Bool) (hk : k < C.t) (hmG : mG ≤ C.q) (hml : mask.length ≤ C.t)
    (hmvs : ∀ v ∈ mask, v ≤ 2) :
    C.Seg ⟨(C.P, (9, k, mG, 0, 0, 1, 0, 0), mask, ansBit, useFree), τc, []⟩
      ⟨(C.P, (10, k, mG, 0, readBits τc (k * C.b) (C.b - C.s), 1, 0, 0), mask, ansBit, useFree),
        τc, []⟩ (C.b - C.s + 1) := by
  have hpre : C.Seg ⟨(C.P, (9, k, mG, 0, 0, 1, 0, 0), mask, ansBit, useFree), τc, []⟩
      ⟨(C.P, (9, k, mG, C.b - C.s, readBits τc (k * C.b) (C.b - C.s), 2 ^ (C.b - C.s), 0, 0),
        mask, ansBit, useFree), τc, []⟩ (C.b - C.s) := by
    simpa [readBits_zero_m] using C.seg_loop_of_step
      (fun j => ⟨(C.P, (9, k, mG, j, readBits τc (k * C.b) j, 2 ^ j, 0, 0),
        mask, ansBit, useFree), τc, []⟩) (fun j hj => by
      have hkbj : k * C.b + j < C.c1 := C.k_mul_b_add_lt hk (by omega)
      have hrb_le : readBits τc (k * C.b) j ≤ 2 ^ C.b :=
        (readBits_lt_pow τc (k * C.b) j).le.trans (Nat.pow_le_pow_right two_pos (by omega))
      have hp2_le : 2 ^ j ≤ 2 ^ C.b := Nat.pow_le_pow_right two_pos (by omega)
      have hSb := C.hS_helper C.P 9 k mG j (readBits τc (k * C.b) j) (2 ^ j) 0 0 mask ansBit useFree
        (Or.inl rfl) (by omega) (by omega) hmG (by omega) hrb_le hp2_le (by omega) (by omega)
        hml hmvs
      have hstep1 := C.mkOpStep
        (C.P, (9, k, mG, j, readBits τc (k * C.b) j, 2 ^ j, 0, 0), mask, ansBit, useFree)
        τc [] (.readCat (k * C.b + j))
        rfl (by simp [hashCompMachine_eq, hcStepOp_eq, hj])
        hkbj (by
          dsimp only [CatOp.scanPos_eq, HCCtx.PosMax]; omega) hSb.1 (hSb.2.1 0 (Nat.zero_le _))
      have hrb_succ : (if τc ⟨k * C.b + j, hkbj⟩ then readBits τc (k * C.b) j + 2 ^ j
          else readBits τc (k * C.b) j) = readBits τc (k * C.b) (j + 1) :=
        readBits_succ_m τc hkbj
      have hnext_eq : C.M.next ((C.P, (9, k, mG, j, readBits τc (k * C.b) j, 2 ^ j, 0, 0),
            mask, ansBit, useFree), some (τc ⟨k * C.b + j, hkbj⟩)) =
          (C.P, (9, k, mG, j + 1, readBits τc (k * C.b) (j + 1), 2 ^ (j + 1), 0, 0),
            mask, ansBit, useFree) := by
        simp only [hashCompMachine_eq, hcNext_eq, hj, ↓reduceIte,
          Option.getD_some, hrb_succ, show 2 ^ j + 2 ^ j = 2 ^ (j + 1) by rw [pow_succ']; omega]
        simp
      simpa only [execCatOpSem_eq, hkbj, ↓reduceDIte, hnext_eq] using hstep1) (C.b - C.s) le_rfl
  have hrb_le : readBits τc (k * C.b) (C.b - C.s) ≤ 2 ^ C.b :=
    (readBits_lt_pow τc (k * C.b) (C.b - C.s)).le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have hp2_le : 2 ^ (C.b - C.s) ≤ 2 ^ C.b := Nat.pow_le_pow_right two_pos (by omega)
  have hSb := C.hS_helper C.P 9 k mG (C.b - C.s) (readBits τc (k * C.b) (C.b - C.s))
    (2 ^ (C.b - C.s)) 0 0 mask ansBit useFree (Or.inl rfl) (by omega) (by omega) hmG (by omega)
    hrb_le hp2_le (by omega) (by omega) hml hmvs
  have hstepE := C.mkOpStep
    (C.P, (9, k, mG, C.b - C.s, readBits τc (k * C.b) (C.b - C.s), 2 ^ (C.b - C.s), 0, 0),
      mask, ansBit, useFree)
    τc [] .nop rfl (by simp [hashCompMachine_eq, hcStepOp_eq]) trivial (Nat.zero_le _)
    hSb.1 (hSb.2.1 0 (Nat.zero_le _))
  have hnextE : C.M.next ((C.P, (9, k, mG, C.b - C.s, readBits τc (k * C.b) (C.b - C.s),
        2 ^ (C.b - C.s), 0, 0), mask, ansBit, useFree), none) =
      (C.P, (10, k, mG, 0, readBits τc (k * C.b) (C.b - C.s), 1, 0, 0), mask, ansBit, useFree) := by
    simp [hashCompMachine_eq, hcNext_eq]
  simp only [execCatOpSem_eq, hnextE] at hstepE
  exact hpre.trans hstepE

theorem phase11_spec (C : HCCtx) (k mG val cand cnt : ℕ) (mask : List ℕ)
    (ansBit useFree : Bool) (τc : Fin C.c1 → Bool)
    (hk : k < C.t) (hmG : mG ≤ C.q) (hval : val ≤ 2 ^ C.b) (hcand : cand ≤ 2 ^ C.b)
    (hcnt : cnt ≤ 2 ^ C.b) (hml : mask.length ≤ C.t) (hmvs : ∀ v ∈ mask, v ≤ 2) :
    C.Seg ⟨(C.P, (11, k, mG, 0, val, 1, cand, cnt), mask, ansBit, useFree), τc, []⟩
      ⟨(C.P, (8, k, mG, 0, 0, 1, 0, 0), mask, ansBit, useFree),
        writeBits τc (k * C.b) C.b cand, []⟩ (C.b + 1) := by
  have h1pow : 1 ≤ 2 ^ C.b := Nat.one_le_two_pow
  have hpre : C.Seg ⟨(C.P, (11, k, mG, 0, val, 1, cand, cnt), mask, ansBit, useFree), τc, []⟩
      ⟨(C.P, (11, k, mG, C.b, val, 1, cand / 2 ^ C.b, cnt), mask, ansBit, useFree),
        writeBits τc (k * C.b) C.b cand, []⟩ C.b := by
    simpa [writeBits_zero_m] using C.seg_loop_of_step
      (fun j => ⟨(C.P, (11, k, mG, j, val, 1, cand / 2 ^ j, cnt), mask, ansBit, useFree),
        writeBits τc (k * C.b) j cand, []⟩) (fun j hj => by
      have hkbj : k * C.b + j < C.c1 := C.k_mul_b_add_lt hk hj
      have hSb := C.hS_helper C.P 11 k mG j val 1 (cand / 2 ^ j) cnt mask ansBit useFree
        (Or.inl rfl) (by omega) (by omega) hmG (by omega) hval h1pow
        ((Nat.div_le_self cand _).trans hcand) hcnt hml hmvs
      have hstep1 := C.mkOpStep
        (C.P, (11, k, mG, j, val, 1, cand / 2 ^ j, cnt), mask, ansBit, useFree)
        (writeBits τc (k * C.b) j cand) []
        (.writeCat (k * C.b + j) (decide ((cand / 2 ^ j) % 2 = 1)))
        rfl (by simp [hashCompMachine_eq, hcStepOp_eq, hj])
        hkbj (by
          dsimp only [CatOp.scanPos_eq, HCCtx.PosMax]; omega) hSb.1 (hSb.2.1 0 (Nat.zero_le _))
      have hdiv_step : cand / 2 ^ j / 2 = cand / 2 ^ (j + 1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ]
      have hnext_eq : C.M.next ((C.P, (11, k, mG, j, val, 1, cand / 2 ^ j, cnt),
            mask, ansBit, useFree), none) =
          (C.P, (11, k, mG, j + 1, val, 1, cand / 2 ^ (j + 1), cnt), mask, ansBit, useFree) := by
        simp [hashCompMachine_eq, hcNext_eq, hj, hdiv_step]
      have hwb : Function.update (writeBits τc (k * C.b) j cand) ⟨k * C.b + j, hkbj⟩
          (decide ((cand / 2 ^ j) % 2 = 1)) = writeBits τc (k * C.b) (j + 1) cand := by
        rw [← Nat.testBit_eq_decide_div_mod_eq]; exact writeBits_succ_m τc hkbj
      simpa only [execCatOpSem_eq, hkbj, ↓reduceDIte, hnext_eq, hwb] using hstep1) C.b le_rfl
  have hSb := C.hS_helper C.P 11 k mG C.b val 1 (cand / 2 ^ C.b) cnt mask ansBit useFree
    (Or.inl rfl)
    (by omega) (by omega) hmG (by omega) hval h1pow
    ((Nat.div_le_self cand _).trans hcand) hcnt hml hmvs
  have hstepE := C.mkOpStep
    (C.P, (11, k, mG, C.b, val, 1, cand / 2 ^ C.b, cnt), mask, ansBit, useFree)
    (writeBits τc (k * C.b) C.b cand) [] .nop
    rfl (by simp [hashCompMachine_eq, hcStepOp_eq]) trivial (Nat.zero_le _)
    hSb.1 (hSb.2.1 0 (Nat.zero_le _))
  have hnextE : C.M.next ((C.P, (11, k, mG, C.b, val, 1, cand / 2 ^ C.b, cnt),
      mask, ansBit, useFree), none) =
      (C.P, (8, k, mG, 0, 0, 1, 0, 0), mask, ansBit, useFree) := by
    simp [hashCompMachine_eq, hcNext_eq]
  simp only [execCatOpSem_eq, hnextE] at hstepE
  exact hpre.trans hstepE

theorem phase1Read_spec (C : HCCtx) (k mG : ℕ) (mask : List ℕ) (τc : Fin C.c1 → Bool)
    (hk : k < C.t) (hmG : mG < C.q) (hml : mask.length ≤ C.t) (hmvs : ∀ v ∈ mask, v ≤ 2) :
    C.Seg ⟨(C.P, (1, k, mG, 0, 0, 1, 0, 0), mask, false, false), τc, []⟩
      ⟨(C.P, (2, k, mG, 0, readBits τc (k * C.b) C.b, 1, 0, 0), mask, false, false),
        τc, []⟩ C.b := by
  have hctb := C.hcat_tb
  have hbpos := C.hbpos
  have hloop : ∀ j < C.b, C.Seg
      ⟨(C.P, (1, k, mG, 0, 0, 1, 0, 0), mask, false, false), τc, []⟩
      ⟨(C.P, (1, k, mG, j, readBits τc (k * C.b) j, 2 ^ j, 0, 0), mask, false, false),
        τc, []⟩ j := by
    intro j hj
    induction j with
    | zero => simpa [readBits_zero_m] using HCSeg.refl _
    | succ j ih =>
      have hprev := ih (by omega)
      have hkbj : k * C.b + j < C.c1 := by
        have h1 : (k + 1) * C.b ≤ C.t * C.b := Nat.mul_le_mul_right C.b hk
        rw [Nat.add_mul, one_mul] at h1; omega
      have hrb_le : readBits τc (k * C.b) j ≤ 2 ^ C.b :=
        (readBits_lt_pow τc (k * C.b) j).le.trans (Nat.pow_le_pow_right two_pos (by omega))
      have hp2_le : 2 ^ j ≤ 2 ^ C.b := Nat.pow_le_pow_right two_pos (by omega)
      have hSb := C.hS_helper C.P 1 k mG j (readBits τc (k * C.b) j) (2 ^ j) 0 0 mask false false
        (Or.inl rfl) (by omega) (by omega) hmG.le (by omega) hrb_le hp2_le (by omega) (by omega)
        hml hmvs
      have hstep1 := C.mkOpStep
        (C.P, (1, k, mG, j, readBits τc (k * C.b) j, 2 ^ j, 0, 0), mask, false, false)
        τc [] (.readCat (k * C.b + j))
        rfl (by simp [hashCompMachine_eq, hcStepOp_eq, hk, hmG, show j < C.b by omega])
        hkbj (by
          dsimp only [CatOp.scanPos_eq, HCCtx.PosMax]; omega) hSb.1 (hSb.2.1 0 (Nat.zero_le _))
      have hrb_succ : (if τc ⟨k * C.b + j, hkbj⟩ then readBits τc (k * C.b) j + 2 ^ j
          else readBits τc (k * C.b) j) = readBits τc (k * C.b) (j + 1) :=
        readBits_succ_m τc hkbj
      have hnext_eq : C.M.next ((C.P, (1, k, mG, j, readBits τc (k * C.b) j, 2 ^ j, 0, 0),
            mask, false, false), some (τc ⟨k * C.b + j, hkbj⟩)) =
          (C.P, (1, k, mG, j + 1, readBits τc (k * C.b) (j + 1), 2 ^ (j + 1), 0, 0),
            mask, false, false) := by
        simp only [hashCompMachine_eq, hcNext_eq, hk, hmG, show j < C.b by omega, hj,
          ↓reduceIte, Option.getD_some, hrb_succ, show 2 ^ j + 2 ^ j = 2 ^ (j + 1) by
            rw [pow_succ']; omega]
        simp
      simp only [execCatOpSem_eq, hkbj, ↓reduceDIte, hnext_eq] at hstep1
      exact hprev.trans hstep1
  have hpre := hloop (C.b - 1) (by omega)
  have hkb : k * C.b + (C.b - 1) < C.c1 := by
    have h1 : (k + 1) * C.b ≤ C.t * C.b := Nat.mul_le_mul_right C.b hk
    rw [Nat.add_mul, one_mul] at h1; omega
  have hrb_le : readBits τc (k * C.b) (C.b - 1) ≤ 2 ^ C.b :=
    (readBits_lt_pow τc (k * C.b) (C.b - 1)).le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have hp2_le : 2 ^ (C.b - 1) ≤ 2 ^ C.b := Nat.pow_le_pow_right two_pos (by omega)
  have hSb := C.hS_helper C.P 1 k mG (C.b - 1) (readBits τc (k * C.b) (C.b - 1))
    (2 ^ (C.b - 1)) 0 0 mask false false (Or.inl rfl) (by omega) (by omega) hmG.le (by omega)
    hrb_le hp2_le (by omega) (by omega) hml hmvs
  have hstepL := C.mkOpStep
    (C.P, (1, k, mG, C.b - 1, readBits τc (k * C.b) (C.b - 1), 2 ^ (C.b - 1), 0, 0),
      mask, false, false)
    τc [] (.readCat (k * C.b + (C.b - 1)))
    rfl (by simp [hashCompMachine_eq, hcStepOp_eq, hk, hmG, show C.b - 1 < C.b by omega])
    hkb (by dsimp only [CatOp.scanPos_eq, HCCtx.PosMax]; omega) hSb.1 (hSb.2.1 0 (Nat.zero_le _))
  have hrb_fin : (if τc ⟨k * C.b + (C.b - 1), hkb⟩ then
      readBits τc (k * C.b) (C.b - 1) + 2 ^ (C.b - 1)
      else readBits τc (k * C.b) (C.b - 1)) = readBits τc (k * C.b) C.b := by
    have hsucc := readBits_succ_m τc hkb
    rwa [show C.b - 1 + 1 = C.b by omega] at hsucc
  have hnextL : C.M.next ((C.P, (1, k, mG, C.b - 1, readBits τc (k * C.b) (C.b - 1),
        2 ^ (C.b - 1), 0, 0), mask, false, false), some (τc ⟨k * C.b + (C.b - 1), hkb⟩)) =
      (C.P, (2, k, mG, 0, readBits τc (k * C.b) C.b, 1, 0, 0), mask, false, false) := by
    simp only [hashCompMachine_eq, hcNext_eq, hk, hmG, show C.b - 1 < C.b by omega,
      show ¬ (C.b - 1 + 1 < C.b) by omega, ↓reduceIte, Option.getD_some, hrb_fin]
    simp
  simp only [execCatOpSem_eq, hkb, ↓reduceDIte, hnextL] at hstepL
  have htot := hpre.trans hstepL
  rwa [show C.b - 1 + 1 = C.b by omega] at htot


end HCCtx

/-! ### Semantic API Lemmas -/

theorem HCCtx.P_eq (C : HCCtx) : C.P = (C.x.length, C.b, C.s, C.Δ, C.q, C.t) := rfl

end Papers.arxiv_2512_09374
