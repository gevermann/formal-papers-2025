module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Nicolas Fröhlich, Teemu
   Hankala, Miika Hannula, Minna Hirvonen, Vivian Holzapfel, Juha Kontinen, Arne Meier, Laura
   Strieker, "Logic and Computation through the Lens of Semirings", arXiv:2502.12939v1,
   https://arxiv.org/abs/2502.12939v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12939.ModelCheckingOps
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Phase-0 5-Bit Header Decoder (`decode5BitPhase`)

This module implements and verifies the `K`-valued Phase-0 input decoder for Section 3 of
`arXiv:2502.12939`:

* `decode5BitWord`: decodes a single 5-bit `{0, 1} ⊆ K` codeword (`HdrTok.encodeBits K t`) in
  place, overwriting its first 4 cells with `.pad` and its 5th cell with `.tok t false` (or
  `.sym .piStart` when `t = .endHdr`), or writing `.sym .flagErr` on any malformed bit/codeword.
* `PostPhase0`: canonical post-Phase-0 work-tape invariant (`KStackAt T []`, `.pad` prefix,
  `.piStart`, untouched `π`, `.wSep`, compact decoded `toks`, `.hdrEnd`, trailing blanks).
* `decode5BitPhase`: runs `initOneReg`, decodes the 5-bit header prefix up to `.endHdr`, marks
  `.wSep` right after `π`, and compacts the decoded tokens densely into `[wSep + 1 .. hdrEnd - 1]`.
  Verified both for arbitrary inputs (`runs_decode5BitPhase_total`) and valid inputs
  (`runs_decode5BitPhase_valid`, a direct corollary under `[Nontrivial K]`).
-/

public section

namespace Papers.arxiv_2502_12939

universe u

section Decode5Bit

/-- Helper: value of the `k`-th bit of `v` as an element of `{0, 1} ⊆ K`. -/
@[expose] def bitVal (K : Type u) [Semiring K] (v k : ℕ) : K :=
  if (v / 2 ^ k) % 2 = 1 then 1 else 0

variable {K : Type u} [Semiring K] {bo : BranchOrder K}

/-- Shorthand for `FlowProg.iteCell .rZero` over `MCProg`. -/
abbrev mcIteCell (pred : MCAlpha ⊕ Unit → Bool) (P₁ P₂ : MCProg K bo) : MCProg K bo :=
  FlowProg.iteCell .rZero pred P₁ P₂

/-- Recursive 5-bit `{0, 1}` codeword reader (`rem` remaining bits, current LSB weight `w`,
accumulated value `acc`). Assumes `regs .rZero = 0` and `regs .rOne = 1`.
On the final bit (`rem = 1`), writes `.sym .piStart` (staying in place) if `acc' = 23` (`.endHdr`),
`.tok (HdrTok.ofFin ⟨acc', _⟩) false` (stepping right `+1`) if `acc' < 23`, or `.sym .flagErr`
(staying in place) if `acc' ≥ 24`. On any non-`K` or non-`{0, 1}` cell, writes `.sym .flagErr`
and stays in place. -/
def readBits : ℕ → ℕ → ℕ → MCProg K bo
  | 0, _, _ => FlowProg.nop
  | 1, w, acc =>
    let finish (v : ℕ) : MCProg K bo :=
      if h : v < 24 then
        let t := HdrTok.ofFin ⟨v, h⟩
        if t = .endHdr then mcWriteSym (.sym .piStart) .stay
        else mcWriteSym (.tok t false) .left
      else mcWriteSym (.sym .flagErr) .stay
    mcIteCell isK
      (mcIteK .eq bo.allowsOp_eq .rZero (finish acc)
        (mcIteK .eq bo.allowsOp_eq .rOne (finish (acc + w))
          (mcWriteSym (.sym .flagErr) .stay)))
      (mcWriteSym (.sym .flagErr) .stay)
  | r + 2, w, acc =>
    mcIteCell isK
      (mcIteK .eq bo.allowsOp_eq .rZero
        ((mcWriteSym (.sym .pad) .left).seq (readBits (r + 1) (2 * w) acc))
        (mcIteK .eq bo.allowsOp_eq .rOne
          ((mcWriteSym (.sym .pad) .left).seq (readBits (r + 1) (2 * w) (acc + w)))
          (mcWriteSym (.sym .flagErr) .stay)))
      (mcWriteSym (.sym .flagErr) .stay)

/-- Decode one 5-bit `{0, 1}` codeword at the head. -/
def decode5BitWord : MCProg K bo := readBits 5 1 0

private theorem bitVal_encodeBits (t : HdrTok) (k : ℕ) (hk : k < 5) :
    (t.encodeBits K)[k]'(by simp [hk]) = bitVal K t.toFin.val k := by
  interval_cases k <;> simp [HdrTok.encodeBits_eq, bitVal]

private theorem nat_mod_mul_two (n a : ℕ) : n % (a * 2) = n % a + a * ((n / a) % 2) := by
  have h1 := Nat.div_add_mod n (a * 2)
  have h2 := Nat.div_add_mod n a
  have h3 := Nat.div_add_mod (n / a) 2
  have hdiv : n / (a * 2) = (n / a) / 2 := Nat.div_div_eq_div_mul n a 2 |>.symm
  rw [hdiv] at h1
  have h4 : a * (2 * (n / a / 2) + n / a % 2) = a * 2 * (n / a / 2) + a * (n / a % 2) := by ring
  rw [h3] at h4
  omega

/-- Helper: `bitVal K v k = 0` iff `(v / 2^k) % 2 = 0` in any nontrivial semiring. -/
private theorem bitVal_eq_zero_iff [Nontrivial K] (v k : ℕ) :
    bitVal K v k = 0 ↔ (v / 2 ^ k) % 2 = 0 := by
  simp only [bitVal]
  split_ifs with h
  · exact ⟨fun h1 => False.elim (one_ne_zero h1), fun h0 => by omega⟩
  · exact ⟨fun _ => by omega, fun _ => rfl⟩

/-- Helper: `bitVal K v k = 1` iff `(v / 2^k) % 2 = 1` in any nontrivial semiring. -/
private theorem bitVal_eq_one_iff [Nontrivial K] (v k : ℕ) :
    bitVal K v k = 1 ↔ (v / 2 ^ k) % 2 = 1 := by
  simp only [bitVal]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h0 => False.elim (zero_ne_one h0), fun h1 => False.elim (h h1)⟩

/-- Totality, soundness, and completeness of `readBits`: on ANY tape `T`, `readBits (5 - j) (2^j)
acc` halts in `≤ 4 * (5 - j)` steps inside `[p, p + (5 - j)]`, preserving registers, cells outside
`[p, p + (5 - j) - 1]`, and never writing `.kSep`, and EITHER:
* halts on `.flagErr` (and under `[Nontrivial K]`, no valid `HdrTok` matches `[p .. p + rem - 1]`),
* OR decodes an exact `HdrTok` whose bits matched `T` at `[p .. p + rem - 1]`. -/
theorem runs_readBits_sound [Nontrivial K] (rem j acc : ℕ) (hrem : 1 ≤ rem) (hsum : j + rem = 5)
    (hacc : acc < 2 ^ j) (regs : MCReg → K) (hr0 : regs .rZero = 0) (hr1 : regs .rOne = 1)
    (T : ℤ → MCAlpha ⊕ K) (p : ℤ) :
    ∃ (TFin : ℤ → MCAlpha ⊕ K) (hFin : ℤ) (steps : ℕ),
      steps ≤ 4 * rem ∧
      p ≤ hFin ∧ hFin ≤ p + (rem : ℤ) ∧
      (∀ i : ℤ, i < p ∨ p + (rem : ℤ) ≤ i → TFin i = T i) ∧
      (∀ i : ℤ, T i ≠ .inl (.sym .kSep) → TFin i ≠ .inl (.sym .kSep)) ∧
      (readBits (K := K) (bo := bo) rem (2 ^ j) acc).Runs regs T p regs TFin hFin
        p (p + (rem : ℤ)) steps ∧
      ((hFin < p + (rem : ℤ) ∧ TFin hFin = .inl (.sym .flagErr) ∧
        ¬ ∃ t : HdrTok, t.toFin.val % 2 ^ j = acc ∧
          ∀ k : ℕ, k < rem → T (p + (k : ℤ)) = .inr (bitVal K t.toFin.val (j + k))) ∨
       (∃ (t : HdrTok), t.toFin.val % 2 ^ j = acc ∧
         (∀ k : ℕ, k < rem → T (p + (k : ℤ)) = .inr (bitVal K t.toFin.val (j + k))) ∧
         TFin = tapePatch T p
           ((List.replicate (rem - 1) (MCAlpha.sym .pad) ++
             [if t = HdrTok.endHdr then MCAlpha.sym .piStart else MCAlpha.tok t false]).map
             Sum.inl) ∧
         hFin = if t = HdrTok.endHdr then p + (rem : ℤ) - 1 else p + (rem : ℤ))) := by
  classical
  have hUpdNoK (T' : ℤ → MCAlpha ⊕ K) (q : ℤ) (g : MCAlpha) (hg : g ≠ .sym .kSep) :
      ∀ i : ℤ, T' i ≠ .inl (.sym .kSep) → Function.update T' q (.inl g) i ≠ .inl (.sym .kSep) := by
    intro i hi
    by_cases he : i = q
    · subst he; rw [Function.update_self]; intro h; exact hg (Sum.inl.inj h)
    · rw [Function.update_of_ne he]; exact hi
  induction rem generalizing j acc T p with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      have hj4 : j = 4 := by omega
      subst hj4
      rcases hcell : T p with g | a
      · have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
          .rZero (.sym .flagErr) .stay regs T p
        simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
        have hIC := FlowProg.runs_iteCell_false .rZero isK
          (mcIteK (K := K) (bo := bo) .eq bo.allowsOp_eq .rZero
            (if h : acc < 24 then
              let t := HdrTok.ofFin ⟨acc, h⟩
              if t = .endHdr then mcWriteSym (.sym .piStart) .stay
              else mcWriteSym (.tok t false) .left
            else mcWriteSym (.sym .flagErr) .stay)
            (mcIteK .eq bo.allowsOp_eq .rOne
              (if h : acc + 2 ^ 4 < 24 then
                let t := HdrTok.ofFin ⟨acc + 2 ^ 4, h⟩
                if t = .endHdr then mcWriteSym (.sym .piStart) .stay
                else mcWriteSym (.tok t false) .left
              else mcWriteSym (.sym .flagErr) .stay)
              (mcWriteSym (.sym .flagErr) .stay)))
          (mcWriteSym (.sym .flagErr) .stay)
          (by rw [hcell]; rfl) hw
        refine ⟨Function.update T p (.inl (.sym .flagErr)), p, 2, by omega, le_refl p, by omega,
          fun i hi => Function.update_of_ne (by omega) _ _,
          hUpdNoK T p (.sym .flagErr) (by simp),
          hIC.mono_band (by omega) (by omega),
          Or.inl ⟨by omega, Function.update_self p _ T, ?_⟩⟩
        rintro ⟨t, _, ht⟩
        have h0 := ht 0 (by decide)
        simp [hcell] at h0
      · have hfinish (v : ℕ) (hvmod : v % 16 = acc) (hbit : a = bitVal K v 4)
            (hvuniq : ∀ t : HdrTok, t.toFin.val % 16 = acc →
              a = bitVal K t.toFin.val 4 → t.toFin.val = v) :
            ∃ (TFin : ℤ → MCAlpha ⊕ K) (hFin : ℤ),
              p ≤ hFin ∧ hFin ≤ p + 1 ∧
              (∀ i : ℤ, i < p ∨ p + 1 ≤ i → TFin i = T i) ∧
              (∀ i : ℤ, T i ≠ .inl (.sym .kSep) → TFin i ≠ .inl (.sym .kSep)) ∧
              (if h : v < 24 then
                let t := HdrTok.ofFin ⟨v, h⟩
                if t = .endHdr then mcWriteSym (K := K) (bo := bo) (.sym .piStart) .stay
                else mcWriteSym (.tok t false) .left
              else mcWriteSym (.sym .flagErr) .stay).Runs regs T p regs TFin hFin p (p + 1) 1 ∧
              ((hFin < p + 1 ∧ TFin hFin = .inl (.sym .flagErr) ∧
                ¬ ∃ t : HdrTok, t.toFin.val % 16 = acc ∧
                  ∀ k : ℕ, k < 1 → T (p + (k : ℤ)) = .inr (bitVal K t.toFin.val (4 + k))) ∨
               (∃ (t : HdrTok), t.toFin.val % 16 = acc ∧
                 (∀ k : ℕ, k < 1 → T (p + (k : ℤ)) = .inr (bitVal K t.toFin.val (4 + k))) ∧
                 TFin = tapePatch T p
                   ((List.replicate 0 (MCAlpha.sym .pad) ++
                     [if t = HdrTok.endHdr then MCAlpha.sym .piStart
                      else MCAlpha.tok t false]).map Sum.inl) ∧
                 hFin = if t = HdrTok.endHdr then p + 1 - 1 else p + 1)) := by
          by_cases hv : v < 24
          · simp only [hv, ↓reduceDIte]
            set t := HdrTok.ofFin ⟨v, hv⟩
            have htVal : t.toFin.val = v := congrArg Fin.val (HdrTok.toFin_ofFin ⟨v, hv⟩)
            have hTbit : ∀ k : ℕ, k < 1 →
                T (p + (k : ℤ)) = .inr (bitVal K t.toFin.val (4 + k)) := by
              intro k hk
              have hk0 : k = 0 := by omega
              subst hk0
              simpa [htVal, hbit] using hcell
            by_cases he : t = .endHdr
            · simp only [he, ↓reduceIte]
              have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
                .rZero (.sym .piStart) .stay regs T p
              simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
              refine ⟨Function.update T p (.inl (.sym .piStart)), p, le_refl p, by omega,
                fun i hi => Function.update_of_ne (by omega) _ _,
                hUpdNoK T p (.sym .piStart) (by simp),
                hw.mono_band (le_refl p) (by omega),
                Or.inr ⟨t, by simpa [htVal] using hvmod, hTbit, ?_, ?_⟩⟩
              · simp [he, tapePatch_cons, tapePatch_nil]
              · simp [he]
            · simp only [he, ↓reduceIte]
              have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
                .rZero (.tok t false) .left regs T p
              simp only [KTMShift.delta_left] at hw
              refine ⟨Function.update T p (.inl (.tok t false)), p + 1, by omega, le_refl _,
                fun i hi => Function.update_of_ne (by omega) _ _,
                hUpdNoK T p (.tok t false) (by simp),
                hw.mono_band (by omega) (by omega),
                Or.inr ⟨t, by simpa [htVal] using hvmod, hTbit, ?_, ?_⟩⟩
              · simp [he, tapePatch_cons, tapePatch_nil]
              · simp [he]
          · simp only [hv, ↓reduceDIte]
            have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
              .rZero (.sym .flagErr) .stay regs T p
            simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
            refine ⟨Function.update T p (.inl (.sym .flagErr)), p, le_refl p, by omega,
              fun i hi => Function.update_of_ne (by omega) _ _,
              hUpdNoK T p (.sym .flagErr) (by simp),
              hw.mono_band (le_refl p) (by omega),
              Or.inl ⟨by omega, Function.update_self p _ T, ?_⟩⟩
            rintro ⟨t, hmod, ht⟩
            have h0 := ht 0 (by decide)
            simp only [Nat.cast_zero, add_zero, hcell, Sum.inr.injEq] at h0
            have heq := hvuniq t hmod h0
            exact hv (heq ▸ t.toFin.isLt)
        by_cases ha0 : a = regs .rZero
        · have hb0 : a = bitVal K acc 4 := by
            have hd0 : (acc / 16) % 2 = 0 := by omega
            simp [bitVal, hd0, ha0, hr0]
          have huniq0 : ∀ t : HdrTok, t.toFin.val % 16 = acc →
              a = bitVal K t.toFin.val 4 → t.toFin.val = acc := by
            intro t hmod hab
            have h0 : bitVal K t.toFin.val 4 = 0 := by rw [← hab, ha0, hr0]
            have hd := (bitVal_eq_zero_iff (K := K) t.toFin.val 4).mp h0
            have hlt24 := t.toFin.isLt
            norm_num at hd
            omega
          obtain ⟨TFin, hFin, h1, h2, hout, hnoK, hrun, hdisj⟩ := hfinish acc (by omega) hb0 huniq0
          have hI0 := FlowProg.runs_iteK_true .eq bo.allowsOp_eq .rZero _
            (mcIteK (K := K) (bo := bo) .eq bo.allowsOp_eq .rOne
              (if h : acc + 2 ^ 4 < 24 then
                let t := HdrTok.ofFin ⟨acc + 2 ^ 4, h⟩
                if t = .endHdr then mcWriteSym (.sym .piStart) .stay
                else mcWriteSym (.tok t false) .left
              else mcWriteSym (.sym .flagErr) .stay)
              (mcWriteSym (.sym .flagErr) .stay))
            hcell (by simp [ha0]) hrun
          have hIC := FlowProg.runs_iteCell_true .rZero isK _ (mcWriteSym (.sym .flagErr) .stay)
            (by rw [hcell]; rfl) hI0
          refine ⟨TFin, hFin, 3, by omega, h1, by simpa using h2, by simpa using hout, hnoK,
            hIC.mono_band (by omega) (by omega), by simpa using hdisj⟩
        · by_cases ha1 : a = regs .rOne
          · have hb1 : a = bitVal K (acc + 2 ^ 4) 4 := by
              have hd1 : ((acc + 2 ^ 4) / 2 ^ 4) % 2 = 1 := by omega
              simp only [bitVal, hd1, ↓reduceIte, ha1, hr1]
            have huniq1 : ∀ t : HdrTok, t.toFin.val % 16 = acc →
                a = bitVal K t.toFin.val 4 → t.toFin.val = acc + 2 ^ 4 := by
              intro t hmod hab
              have h1' : bitVal K t.toFin.val 4 = 1 := by rw [← hab, ha1, hr1]
              have hd := (bitVal_eq_one_iff (K := K) t.toFin.val 4).mp h1'
              have hlt24 := t.toFin.isLt
              norm_num at hd
              omega
            obtain ⟨TFin, hFin, h1, h2, hout, hnoK, hrun, hdisj⟩ :=
              hfinish (acc + 2 ^ 4) (by omega) hb1 huniq1
            have hI1 := FlowProg.runs_iteK_true .eq bo.allowsOp_eq .rOne _
              (mcWriteSym (.sym .flagErr) .stay) hcell (by simp [ha1]) hrun
            have hI0 := FlowProg.runs_iteK_false .eq bo.allowsOp_eq .rZero
              (if h : acc < 24 then
                let t := HdrTok.ofFin ⟨acc, h⟩
                if t = .endHdr then mcWriteSym (.sym .piStart) .stay
                else mcWriteSym (.tok t false) .left
              else mcWriteSym (.sym .flagErr) .stay)
              _ hcell (by simp [ha0]) hI1
            have hIC := FlowProg.runs_iteCell_true .rZero isK _ (mcWriteSym (.sym .flagErr) .stay)
              (by rw [hcell]; rfl) hI0
            refine ⟨TFin, hFin, 4, by omega, h1, by simpa using h2, by simpa using hout, hnoK,
              hIC.mono_band (by omega) (by omega), by simpa using hdisj⟩
          · have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
              .rZero (.sym .flagErr) .stay regs T p
            simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
            have hI1 := FlowProg.runs_iteK_false .eq bo.allowsOp_eq .rOne
              (if h : acc + 2 ^ 4 < 24 then
                let t := HdrTok.ofFin ⟨acc + 2 ^ 4, h⟩
                if t = .endHdr then mcWriteSym (.sym .piStart) .stay
                else mcWriteSym (.tok t false) .left
              else mcWriteSym (.sym .flagErr) .stay)
              _ hcell (by simp [ha1]) hw
            have hI0 := FlowProg.runs_iteK_false .eq bo.allowsOp_eq .rZero
              (if h : acc < 24 then
                let t := HdrTok.ofFin ⟨acc, h⟩
                if t = .endHdr then mcWriteSym (.sym .piStart) .stay
                else mcWriteSym (.tok t false) .left
              else mcWriteSym (.sym .flagErr) .stay)
              _ hcell (by simp [ha0]) hI1
            have hIC := FlowProg.runs_iteCell_true .rZero isK _ (mcWriteSym (.sym .flagErr) .stay)
              (by rw [hcell]; rfl) hI0
            refine ⟨Function.update T p (.inl (.sym .flagErr)), p, 4, by omega, le_refl p,
              by omega, fun i hi => Function.update_of_ne (by omega) _ _,
              hUpdNoK T p (.sym .flagErr) (by simp),
              hIC.mono_band (by omega) (by omega),
              Or.inl ⟨by omega, Function.update_self p _ T, ?_⟩⟩
            rintro ⟨t, _, ht⟩
            have h0 := ht 0 (by decide)
            simp only [Nat.cast_zero, add_zero, hcell, Sum.inr.injEq, bitVal] at h0
            split_ifs at h0
            · exact ha1 (h0.trans hr1.symm)
            · exact ha0 (h0.trans hr0.symm)
    | succ r' =>
      rcases hcell : T p with g | a
      · have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
          .rZero (.sym .flagErr) .stay regs T p
        simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
        have hIC := FlowProg.runs_iteCell_false .rZero isK
          (mcIteK (K := K) (bo := bo) .eq bo.allowsOp_eq .rZero
            ((mcWriteSym (.sym .pad) .left).seq (readBits (r' + 1) (2 * 2 ^ j) acc))
            (mcIteK .eq bo.allowsOp_eq .rOne
              ((mcWriteSym (.sym .pad) .left).seq (readBits (r' + 1) (2 * 2 ^ j) (acc + 2 ^ j)))
              (mcWriteSym (.sym .flagErr) .stay)))
          (mcWriteSym (.sym .flagErr) .stay)
          (by rw [hcell]; rfl) hw
        refine ⟨Function.update T p (.inl (.sym .flagErr)), p, 2, by omega, le_refl p, by omega,
          fun i hi => Function.update_of_ne (by omega) _ _,
          hUpdNoK T p (.sym .flagErr) (by simp),
          hIC.mono_band (by omega) (by omega),
          Or.inl ⟨by omega, Function.update_self p _ T, ?_⟩⟩
        rintro ⟨t, _, ht⟩
        have h0 := ht 0 (by omega)
        simp [hcell] at h0
      · set T1 := Function.update T p (.inl (.sym .pad))
        have hT1_noK := hUpdNoK T p (.sym .pad) (by simp)
        have h2j : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ, mul_comm]
        have hW : (mcWriteSym (K := K) (bo := bo) (.sym .pad) .left).Runs regs T p regs T1
            (p + 1) p (p + ((r' + 2 : ℕ) : ℤ)) 1 := by
          have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
            .rZero (.sym .pad) .left regs T p
          simp only [KTMShift.delta_left] at hw; exact hw.mono_band (by omega) (by omega)
        have hpos : p + 1 + ((r' + 1 : ℕ) : ℤ) = p + ((r' + 2 : ℕ) : ℤ) := by omega
        by_cases ha0 : a = regs .rZero
        · obtain ⟨TFin, hFin, tR, htR, h1, h2, hout, hnoK, hrun, hdisj⟩ :=
            ih (j + 1) acc (by omega) (by omega) (by rw [pow_succ]; omega) T1 (p + 1)
          rw [← h2j] at hrun
          rw [hpos] at h2 hout hrun
          have hSeq := hW.seq (hrun.mono_band (by omega) (le_refl _))
          have hI0 := FlowProg.runs_iteK_true .eq bo.allowsOp_eq .rZero _
            (mcIteK (K := K) (bo := bo) .eq bo.allowsOp_eq .rOne
              ((mcWriteSym (.sym .pad) .left).seq (readBits (r' + 1) (2 * 2 ^ j) (acc + 2 ^ j)))
              (mcWriteSym (.sym .flagErr) .stay))
            hcell (by simp [ha0]) hSeq
          have hIC := FlowProg.runs_iteCell_true .rZero isK _ (mcWriteSym (.sym .flagErr) .stay)
            (by rw [hcell]; rfl) hI0
          refine ⟨TFin, hFin, 1 + tR + 1 + 1, by omega, by omega, h2, fun i hi => ?_,
            fun i hi => hnoK i (hT1_noK i hi),
            hIC.mono_band (by omega) (by omega), ?_⟩
          · rcases hi with hlt | hge
            · rw [hout i (Or.inl (by omega))]; exact Function.update_of_ne (by omega) _ _
            · rw [hout i (Or.inr hge)]; exact Function.update_of_ne (by omega) _ _
          · rcases hdisj with ⟨hlt, herr, hnone⟩ | ⟨t, hmod, hbits, hTF, hhF⟩
            · refine Or.inl ⟨by omega, herr, ?_⟩
              rintro ⟨t, hmod, ht⟩
              have h0 := ht 0 (by omega)
              simp only [Nat.cast_zero, add_zero, hcell, Sum.inr.injEq] at h0
              have hdiv0 := (bitVal_eq_zero_iff (K := K) t.toFin.val j).mp
                (h0.symm.trans (ha0.trans hr0))
              apply hnone
              refine ⟨t, ?_, fun k hk => ?_⟩
              · rw [pow_succ, nat_mod_mul_two, hmod, hdiv0]; ring
              · dsimp only [T1]; rw [Function.update_of_ne (by omega)]
                have he1 : p + 1 + (k : ℤ) = p + ((k + 1 : ℕ) : ℤ) := by omega
                have he2 : j + 1 + k = j + (k + 1) := by omega
                rw [he1, he2]; exact ht (k + 1) (by omega)
            · refine Or.inr ⟨t, ?_, ?_, ?_, ?_⟩
              · rw [pow_succ] at hmod
                have hrem2 := nat_mod_mul_two t.toFin.val (2 ^ j)
                rw [hmod] at hrem2
                have hdiv0 : (t.toFin.val / 2 ^ j) % 2 = 0 := by
                  by_contra hne
                  have h1' : 1 ≤ (t.toFin.val / 2 ^ j) % 2 := by omega
                  have := Nat.mul_le_mul_left (2 ^ j) h1'
                  omega
                rw [hdiv0] at hrem2; omega
              · intro k hk
                cases k with
                | zero =>
                  rw [pow_succ] at hmod
                  have hrem2 := nat_mod_mul_two t.toFin.val (2 ^ j)
                  rw [hmod] at hrem2
                  have hdiv0 : (t.toFin.val / 2 ^ j) % 2 = 0 := by
                    by_contra hne
                    have h1' : 1 ≤ (t.toFin.val / 2 ^ j) % 2 := by omega
                    have := Nat.mul_le_mul_left (2 ^ j) h1'
                    omega
                  simp [bitVal, hdiv0, ← hr0, ← ha0, hcell]
                | succ k' =>
                  have hb' := hbits k' (by omega)
                  dsimp only [T1] at hb'
                  rw [Function.update_of_ne (by omega)] at hb'
                  have he1 : p + ((k' + 1 : ℕ) : ℤ) = p + 1 + (k' : ℤ) := by omega
                  have he2 : j + (k' + 1) = j + 1 + k' := by omega
                  rw [he1, he2]; exact hb'
              · rw [hTF]
                simp only [Nat.add_sub_cancel, List.replicate_succ, List.cons_append, List.map_cons,
                  tapePatch_cons]; rfl
              · rw [hhF]; split_ifs <;> omega
        · by_cases ha1 : a = regs .rOne
          · obtain ⟨TFin, hFin, tR, htR, h1, h2, hout, hnoK, hrun, hdisj⟩ :=
              ih (j + 1) (acc + 2 ^ j) (by omega) (by omega) (by rw [pow_succ]; omega) T1 (p + 1)
            rw [← h2j] at hrun
            rw [hpos] at h2 hout hrun
            have hSeq := hW.seq (hrun.mono_band (by omega) (le_refl _))
            have hI1 := FlowProg.runs_iteK_true .eq bo.allowsOp_eq .rOne _
              (mcWriteSym (.sym .flagErr) .stay) hcell (by simp [ha1]) hSeq
            have hI0 := FlowProg.runs_iteK_false .eq bo.allowsOp_eq .rZero
              ((mcWriteSym (.sym .pad) .left).seq (readBits (r' + 1) (2 * 2 ^ j) acc))
              _ hcell (by simp [ha0]) hI1
            have hIC := FlowProg.runs_iteCell_true .rZero isK _ (mcWriteSym (.sym .flagErr) .stay)
              (by rw [hcell]; rfl) hI0
            refine ⟨TFin, hFin, 1 + tR + 1 + 1 + 1, by omega, by omega, h2, fun i hi => ?_,
              fun i hi => hnoK i (hT1_noK i hi),
              hIC.mono_band (by omega) (by omega), ?_⟩
            · rcases hi with hlt | hge
              · rw [hout i (Or.inl (by omega))]; exact Function.update_of_ne (by omega) _ _
              · rw [hout i (Or.inr hge)]; exact Function.update_of_ne (by omega) _ _
            · rcases hdisj with ⟨hlt, herr, hnone⟩ | ⟨t, hmod, hbits, hTF, hhF⟩
              · refine Or.inl ⟨by omega, herr, ?_⟩
                rintro ⟨t, hmod, ht⟩
                have h0 := ht 0 (by omega)
                simp only [Nat.cast_zero, add_zero, hcell, Sum.inr.injEq] at h0
                have hdiv1 := (bitVal_eq_one_iff (K := K) t.toFin.val j).mp
                  (h0.symm.trans (ha1.trans hr1))
                apply hnone
                refine ⟨t, ?_, fun k hk => ?_⟩
                · rw [pow_succ, nat_mod_mul_two, hmod, hdiv1]; ring
                · dsimp only [T1]; rw [Function.update_of_ne (by omega)]
                  have he1 : p + 1 + (k : ℤ) = p + ((k + 1 : ℕ) : ℤ) := by omega
                  have he2 : j + 1 + k = j + (k + 1) := by omega
                  rw [he1, he2]; exact ht (k + 1) (by omega)
              · have hdiv1 : (t.toFin.val / 2 ^ j) % 2 = 1 ∧ t.toFin.val % 2 ^ j = acc := by
                  rw [pow_succ] at hmod
                  have hrem2 := nat_mod_mul_two t.toFin.val (2 ^ j)
                  rw [hmod] at hrem2
                  have hltm : t.toFin.val % 2 ^ j < 2 ^ j := Nat.mod_lt _ (by positivity)
                  have hlt2 : (t.toFin.val / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
                  interval_cases ((t.toFin.val / 2 ^ j) % 2)
                  · omega
                  · exact ⟨rfl, by omega⟩
                refine Or.inr ⟨t, hdiv1.2, ?_, ?_, ?_⟩
                · intro k hk
                  cases k with
                  | zero =>
                    simp [bitVal, hdiv1.1, ← hr1, ← ha1, hcell]
                  | succ k' =>
                    have hb' := hbits k' (by omega)
                    dsimp only [T1] at hb'
                    rw [Function.update_of_ne (by omega)] at hb'
                    have he1 : p + ((k' + 1 : ℕ) : ℤ) = p + 1 + (k' : ℤ) := by omega
                    have he2 : j + (k' + 1) = j + 1 + k' := by omega
                    rw [he1, he2]; exact hb'
                · rw [hTF]
                  simp only [Nat.add_sub_cancel, List.replicate_succ, List.cons_append,
                    List.map_cons, tapePatch_cons]; rfl
                · rw [hhF]; split_ifs <;> omega
          · have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
              .rZero (.sym .flagErr) .stay regs T p
            simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
            have hI1 := FlowProg.runs_iteK_false .eq bo.allowsOp_eq .rOne
              ((mcWriteSym (.sym .pad) .left).seq (readBits (r' + 1) (2 * 2 ^ j) (acc + 2 ^ j)))
              _ hcell (by simp [ha1]) hw
            have hI0 := FlowProg.runs_iteK_false .eq bo.allowsOp_eq .rZero
              ((mcWriteSym (.sym .pad) .left).seq (readBits (r' + 1) (2 * 2 ^ j) acc))
              _ hcell (by simp [ha0]) hI1
            have hIC := FlowProg.runs_iteCell_true .rZero isK _ (mcWriteSym (.sym .flagErr) .stay)
              (by rw [hcell]; rfl) hI0
            refine ⟨Function.update T p (.inl (.sym .flagErr)), p, 4, by omega, le_refl p,
              by omega, fun i hi => Function.update_of_ne (by omega) _ _,
              hUpdNoK T p (.sym .flagErr) (by simp),
              hIC.mono_band (by omega) (by omega),
              Or.inl ⟨by omega, Function.update_self p _ T, ?_⟩⟩
            rintro ⟨t, _, ht⟩
            have h0 := ht 0 (by omega)
            simp only [Nat.cast_zero, add_zero, hcell, Sum.inr.injEq, bitVal] at h0
            split_ifs at h0
            · exact ha1 (h0.trans hr1.symm)
            · exact ha0 (h0.trans hr0.symm)

/-- Specialized totality, soundness, and completeness of `decode5BitWord`. -/
theorem runs_decode5BitWord_sound [Nontrivial K] (regs : MCReg → K) (hr0 : regs .rZero = 0)
    (hr1 : regs .rOne = 1) (T : ℤ → MCAlpha ⊕ K) (p : ℤ) :
    ∃ (TFin : ℤ → MCAlpha ⊕ K) (hFin : ℤ) (steps : ℕ),
      steps ≤ 20 ∧ p ≤ hFin ∧ hFin ≤ p + 5 ∧
      (∀ i : ℤ, i < p ∨ p + 5 ≤ i → TFin i = T i) ∧
      (∀ i : ℤ, T i ≠ .inl (.sym .kSep) → TFin i ≠ .inl (.sym .kSep)) ∧
      (decode5BitWord (K := K) (bo := bo)).Runs regs T p regs TFin hFin p (p + 5) steps ∧
      ((hFin < p + 5 ∧ TFin hFin = .inl (.sym .flagErr) ∧
        ¬ ∃ t : HdrTok,
          ∀ k : ℕ, (hk : k < 5) → T (p + (k : ℤ)) = .inr ((t.encodeBits K)[k]'(by simp [hk]))) ∨
       (∃ (t : HdrTok),
         (∀ k : ℕ, (hk : k < 5) → T (p + (k : ℤ)) = .inr ((t.encodeBits K)[k]'(by simp [hk]))) ∧
         TFin = tapePatch T p
           (([MCAlpha.sym .pad, .sym .pad, .sym .pad, .sym .pad,
             if t = HdrTok.endHdr then MCAlpha.sym .piStart else MCAlpha.tok t false] :
             List MCAlpha).map Sum.inl) ∧
         hFin = if t = HdrTok.endHdr then p + 4 else p + 5)) := by
  obtain ⟨TFin, hFin, steps, hst, h1, h2, hout, hnoK, hrun, hdisj⟩ :=
    runs_readBits_sound (K := K) (bo := bo) 5 0 0 (by decide) rfl (by decide) regs hr0 hr1 T p
  refine ⟨TFin, hFin, steps, by omega, h1, h2, hout, hnoK, by simpa [decode5BitWord] using hrun, ?_⟩
  rcases hdisj with ⟨hlt, herr, hnone⟩ | ⟨t, _, hbits, hTF, hhF⟩
  · refine Or.inl ⟨hlt, herr, ?_⟩
    rintro ⟨t, ht⟩
    exact hnone ⟨t, by simp [Nat.mod_one],
      fun k hk => by simpa [bitVal_encodeBits t k hk] using ht k hk⟩
  · refine Or.inr ⟨t, fun k hk => ?_, ?_, ?_⟩
    · rw [bitVal_encodeBits t k hk]
      simpa using hbits k hk
    · simpa [List.replicate] using hTF
    · rw [hhF]; split_ifs <;> omega

/-! ### Part 2: Full Phase-0 Decoder (`decode5BitPhase`) and `PostPhase0` Invariant -/

/-- Canonical post-Phase-0 work-tape invariant:
* empty `K`-stack (`T 0 = .inl (.sym .kSep)`, blanks on `< 0`);
* `.pad` in `[1 .. piStartPos - 1]`;
* `.piStart` at `piStartPos`;
* `pi` untouched in `[piStartPos + 1 .. piStartPos + pi.length]`;
* `.wSep` at `wSepPos := piStartPos + pi.length + 1`;
* compact decoded tokens `toks` in `[wSepPos + 1 .. wSepPos + toks.length]`;
* `.hdrEnd` at `hdrEndPos := wSepPos + toks.length + 1`;
* blanks on every cell `> hdrEndPos`. -/
structure PostPhase0 {K : Type u} (T : ℤ → MCAlpha ⊕ K) (toks : List HdrTok) (pi : List K)
    (piStartPos : ℤ) : Prop where
  hpiStart_ge_one : 1 ≤ piStartPos
  hstk : KStackAt T []
  hpad : ∀ i : ℤ, 1 ≤ i → i < piStartPos → T i = .inl (.sym .pad)
  hpiStart : T piStartPos = .inl (.sym .piStart)
  hpi : ∀ k : ℕ, (hk : k < pi.length) → T (piStartPos + 1 + (k : ℤ)) = .inr (pi[k]'hk)
  hwSep : T (piStartPos + (pi.length : ℤ) + 1) = .inl (.sym .wSep)
  htoks : ∀ k : ℕ, (hk : k < toks.length) →
    T (piStartPos + (pi.length : ℤ) + 1 + 1 + (k : ℤ)) = .inl (.tok (toks[k]'hk) false)
  hhdrEnd : T (piStartPos + (pi.length : ℤ) + 1 + (toks.length : ℤ) + 1) = .inl (.sym .hdrEnd)
  hbl : ∀ i : ℤ, piStartPos + (pi.length : ℤ) + 1 + (toks.length : ℤ) + 1 < i →
    T i = .inl MCAlpha.blank

/-- Helper: test whether a cell is a decoded token `.tok _ false`. -/
@[expose] def isDecodedTok : MCAlpha ⊕ Unit → Bool
  | .inl (.tok _ false) => true
  | _ => false

/-- Copy one `.tok t false` from `[1 .. piStart - 1]` to the first `blank` right of `wSep`,
replacing the source cell with `.pad`, and step right `+1`. -/
def compactOneTok : MCProg K bo :=
  mcIteCell isDecodedTok
    (FlowProg.switchΓ .rZero
      (fun g => match g with | .tok t false => t | _ => .endHdr)
      (fun t =>
        (mcWriteSym (.sym .varMark) .left).seq <|
        (mcScanR (isSym (.sym .wSep))).seq <|
        (mcScanR (isSym MCAlpha.blank)).seq <|
        (mcWriteSym (.tok t false) .right).seq <|
        (mcScanL (isSym (.sym .varMark))).seq <|
        mcWriteSym (.sym .pad) .left))
    (mcMove .left)

/-- Full Phase-0 5-bit decoder: runs `initOneReg`, decodes 5-bit `{0, 1}` blocks until `.piStart`
or error; on `.piStart`, marks `.wSep` right after `π`, compacts all decoded tokens densely into
`[wSep + 1 .. hdrEnd - 1]`, writes `.hdrEnd`, and lands at `.wSep`. On any malformed input prefix,
writes `.flagErr` at the head and halts cleanly. -/
def decode5BitPhase : MCProg K bo :=
  initOneReg.seq <|
  (mcWhile isK decode5BitWord).seq <|
  mcIteCell (isSym (.sym .piStart))
    ((mcMove .left).seq <|
     (mcScanR isNotK).seq <|
     (mcWriteSym (.sym .wSep) .right).seq <|
     (mcScanL (isSym (.sym .kSep))).seq <|
     (mcMove .left).seq <|
     (mcWhile (fun x => !isSym (.sym .piStart) x) compactOneTok).seq <|
     (mcScanR (isSym (.sym .wSep))).seq <|
     (mcScanR (isSym MCAlpha.blank)).seq <|
     (mcWriteSym (.sym .hdrEnd) .right).seq <|
     mcScanL (isSym (.sym .wSep)))
    (mcWriteSym (.sym .flagErr) .stay)

/-- Helper: tape invariant during token compaction after `.piStart` and `.wSep` are placed. -/
private structure CompactInv {K : Type u} (T : ℤ → MCAlpha ⊕ K) (toks : List HdrTok) (pi : List K)
    (pos j : ℕ) : Prop where
  hpos : pos ≤ 5 * toks.length + 4
  hj : j ≤ toks.length
  hmod : pos = 5 * j + pos % 5
  hstk : KStackAt T []
  hpre : ∀ idx : ℕ, idx < pos → T (1 + (idx : ℤ)) = .inl (.sym .pad)
  hmid : ∀ (idx : ℕ), pos ≤ idx → (hidx : idx < 5 * toks.length + 4) →
    T (1 + (idx : ℤ)) =
      if h : idx % 5 = 4 then .inl (.tok (toks[idx / 5]'(by omega)) false) else .inl (.sym .pad)
  hpiS : T (5 * (toks.length + 1) : ℤ) = .inl (.sym .piStart)
  hpi : ∀ k : ℕ, (hk : k < pi.length) →
    T ((5 * (toks.length + 1) : ℤ) + 1 + (k : ℤ)) = .inr (pi[k]'hk)
  hwSep : T ((5 * (toks.length + 1) : ℤ) + (pi.length : ℤ) + 1) = .inl (.sym .wSep)
  hdst : ∀ k : ℕ, (hk : k < j) →
    T ((5 * (toks.length + 1) : ℤ) + (pi.length : ℤ) + 1 + 1 + (k : ℤ)) =
      .inl (.tok (toks[k]'(by have := hj; omega)) false)
  hbl : ∀ i : ℤ, (5 * (toks.length + 1) : ℤ) + (pi.length : ℤ) + 1 + (j : ℤ) < i →
    T i = .inl MCAlpha.blank

private theorem runs_compact_loop (regs : MCReg → K) (toks : List HdrTok) (pi : List K) :
    let piStartPos : ℤ := (5 * (toks.length + 1) : ℤ)
    let wSepPos : ℤ := piStartPos + (pi.length : ℤ) + 1
    let hi : ℤ := wSepPos + (toks.length : ℤ) + 1
    ∀ (rem : ℕ) (T : ℤ → MCAlpha ⊕ K),
      rem ≤ 5 * toks.length + 4 →
      CompactInv T toks pi (5 * toks.length + 4 - rem) ((5 * toks.length + 4 - rem) / 5) →
      ∃ (TFin : ℤ → MCAlpha ⊕ K) (t : ℕ),
        t ≤ rem * (2 * (wSepPos + (toks.length : ℤ)).toNat + 10) + 1 ∧
        CompactInv TFin toks pi (5 * toks.length + 4) toks.length ∧
        (mcWhile (K := K) (bo := bo) (fun x => !isSym (.sym .piStart) x) compactOneTok).Runs
          regs T (1 + ((5 * toks.length + 4 - rem : ℕ) : ℤ)) regs TFin piStartPos 1 hi t := by
  intro piStartPos wSepPos hi rem
  induction rem with
  | zero =>
    intro T _ hinv
    have hpos : 5 * toks.length + 4 - 0 = 5 * toks.length + 4 := by omega
    have hdiv : (5 * toks.length + 4) / 5 = toks.length := by omega
    have hpi : 1 + ((5 * toks.length + 4 : ℕ) : ℤ) = piStartPos := by omega
    have hs := FlowProg.runs_whileCell_stop (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (fun x => !isSym (.sym .piStart) x) compactOneTok regs T piStartPos
      (by rw [hinv.hpiS]; simp)
    refine ⟨T, 1, by omega, ?_, ?_⟩
    · rwa [hpos, hdiv] at hinv
    · rw [hpos, hpi]; exact hs.mono_band (by omega) (by omega)
  | succ rem ih =>
    intro T hrem hinv
    set pos := 5 * toks.length + 4 - (rem + 1)
    set j := pos / 5
    have hpos_lt : pos < 5 * toks.length + 4 := by omega
    have hpos1 : 5 * toks.length + 4 - rem = pos + 1 := by omega
    have hTpos := hinv.hmid pos (le_refl pos) hpos_lt
    by_cases hmod4 : pos % 5 = 4
    · have hj_lt : j < toks.length := by omega
      have hj1 : (pos + 1) / 5 = j + 1 := by omega
      set t := toks[j]'hj_lt
      have hcell : T (1 + (pos : ℤ)) = .inl (.tok t false) := by simpa [hmod4, t, j] using hTpos
      set p := 1 + (pos : ℤ)
      set T1 := Function.update T p (.inl (.sym .varMark))
      set T2 := Function.update T1 (wSepPos + 1 + (j : ℤ)) (.inl (.tok t false))
      set T3 := Function.update T2 p (.inl (.sym .pad))
      have hT3_eq : T3 = Function.update (Function.update T (wSepPos + 1 + (j : ℤ))
          (.inl (.tok t false))) p (.inl (.sym .pad)) := by
        funext i
        dsimp only [T3, T2, T1]
        by_cases hi1 : i = p
        · subst hi1; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hi1, Function.update_of_ne hi1]
          by_cases hi2 : i = wSepPos + 1 + (j : ℤ)
          · subst hi2; rw [Function.update_self, Function.update_self]
          · rw [Function.update_of_ne hi2, Function.update_of_ne hi2, Function.update_of_ne hi1]
      have hNoWSep : ∀ i : ℤ, 1 ≤ i → i < wSepPos → T i ≠ .inl (.sym .wSep) := by
        intro i h1 h2
        by_cases hlt : i < piStartPos
        · set idx := (i - 1).toNat
          have hidx : i = 1 + (idx : ℤ) := by omega
          rw [hidx]
          by_cases hlp : idx < pos
          · rw [hinv.hpre idx hlp]; simp
          · rw [hinv.hmid idx (by omega) (by omega)]; split_ifs <;> simp
        · by_cases heq : i = piStartPos
          · rw [heq, hinv.hpiS]; simp
          · set k := (i - (piStartPos + 1)).toNat
            have hk : i = piStartPos + 1 + (k : ℤ) := by omega
            rw [hk, hinv.hpi k (by omega)]; simp
      have hNoVarMark : ∀ i : ℤ, 1 ≤ i → i ≤ wSepPos + (j : ℤ) → T i ≠ .inl (.sym .varMark) := by
        intro i h1 h2
        by_cases hlt : i < piStartPos
        · set idx := (i - 1).toNat
          have hidx : i = 1 + (idx : ℤ) := by omega
          rw [hidx]
          by_cases hlp : idx < pos
          · rw [hinv.hpre idx hlp]; simp
          · rw [hinv.hmid idx (by omega) (by omega)]; split_ifs <;> simp
        · by_cases heq : i = piStartPos
          · rw [heq, hinv.hpiS]; simp
          · by_cases hltW : i < wSepPos
            · set k := (i - (piStartPos + 1)).toNat
              have hk : i = piStartPos + 1 + (k : ℤ) := by omega
              rw [hk, hinv.hpi k (by omega)]; simp
            · by_cases heqW : i = wSepPos
              · rw [heqW, hinv.hwSep]; simp
              · set k := (i - (wSepPos + 1)).toNat
                have hk : i = wSepPos + 1 + (k : ℤ) := by omega
                rw [hk, hinv.hdst k (by omega)]; simp
      have h1 : (mcWriteSym (K := K) (bo := bo) (.sym .varMark) .left).Runs regs T p regs T1
          (p + 1) 1 hi 1 := by
        have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
          .rZero (.sym .varMark) .left regs T p
        simp only [KTMShift.delta_left] at hw; exact hw.mono_band (by omega) (by omega)
      set d1 := (wSepPos - (p + 1)).toNat
      have hd1 : p + 1 + (d1 : ℤ) = wSepPos := by omega
      have h2 : (mcScanR (K := K) (bo := bo) (isSym (.sym .wSep))).Runs regs T1 (p + 1) regs T1
          wSepPos 1 hi (d1 + 1) := by
        have hsc := FlowProg.runs_scanRight (K := K) (bo := bo) (blank := MCAlpha.blank)
          .rZero (isSym (.sym .wSep)) regs T1 (p + 1) d1
          (fun k hk => by
            dsimp only [T1]; rw [Function.update_of_ne (by omega)]
            have hne := hNoWSep (p + 1 + (k : ℤ)) (by omega) (by omega)
            rcases h : T (p + 1 + (k : ℤ)) with g | a
            · rw [h] at hne; simp only [isSym_inl_decide, decide_eq_false_iff_not]
              intro he; exact hne (congrArg Sum.inl he)
            · rfl)
          (by rw [hd1]; dsimp only [T1]; rw [Function.update_of_ne (by omega), hinv.hwSep]
              simp)
        rw [hd1] at hsc; exact hsc.mono_band (by omega) (by omega)
      have h3 : (mcScanR (K := K) (bo := bo) (isSym MCAlpha.blank)).Runs regs T1 wSepPos regs T1
          (wSepPos + 1 + (j : ℤ)) 1 hi (j + 2) := by
        have hsc := FlowProg.runs_scanRight (K := K) (bo := bo) (blank := MCAlpha.blank)
          .rZero (isSym MCAlpha.blank) regs T1 wSepPos (j + 1)
          (fun k hk => by
            dsimp only [T1]; rw [Function.update_of_ne (by omega)]
            cases k with
            | zero =>
              simp only [Nat.cast_zero, add_zero]
              rw [hinv.hwSep]; simp
            | succ k' =>
              have heq : wSepPos + ((k' + 1 : ℕ) : ℤ) = wSepPos + 1 + (k' : ℤ) := by omega
              rw [heq, hinv.hdst k' (by omega)]; simp)
          (by
            have heq : wSepPos + ((j + 1 : ℕ) : ℤ) = wSepPos + 1 + (j : ℤ) := by omega
            rw [heq]; dsimp only [T1]; rw [Function.update_of_ne (by omega),
              hinv.hbl _ (by omega)]; simp)
        have heq : wSepPos + ((j + 1 : ℕ) : ℤ) = wSepPos + 1 + (j : ℤ) := by omega
        rw [heq] at hsc; exact hsc.mono_band (by omega) (by omega)
      have h4 : (mcWriteSym (K := K) (bo := bo) (.tok t false) .right).Runs regs T1
          (wSepPos + 1 + (j : ℤ)) regs T2 (wSepPos + (j : ℤ)) 1 hi 1 := by
        have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
          .rZero (.tok t false) .right regs T1 (wSepPos + 1 + (j : ℤ))
        have heq : wSepPos + 1 + (j : ℤ) + KTMShift.right.delta = wSepPos + (j : ℤ) := by
          simp; omega
        rw [heq] at hw; exact hw.mono_band (by omega) (by omega)
      set d2 := (wSepPos + (j : ℤ) - p).toNat
      have hd2 : wSepPos + (j : ℤ) - (d2 : ℤ) = p := by omega
      have h5 : (mcScanL (K := K) (bo := bo) (isSym (.sym .varMark))).Runs regs T2
          (wSepPos + (j : ℤ)) regs T2 p 1 hi (d2 + 1) := by
        have hsc := FlowProg.runs_scanLeft (K := K) (bo := bo) (blank := MCAlpha.blank)
          .rZero (isSym (.sym .varMark)) regs T2 (wSepPos + (j : ℤ)) d2
          (fun k hk => by
            dsimp only [T2, T1]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            have hne := hNoVarMark (wSepPos + (j : ℤ) - (k : ℤ)) (by omega) (by omega)
            rcases h : T (wSepPos + (j : ℤ) - (k : ℤ)) with g | a
            · rw [h] at hne; simp only [isSym_inl_decide, decide_eq_false_iff_not]
              intro he; exact hne (congrArg Sum.inl he)
            · rfl)
          (by rw [hd2]; dsimp only [T2, T1]; rw [Function.update_of_ne (by omega),
              Function.update_self]; simp)
        rw [hd2] at hsc; exact hsc.mono_band (by omega) (by omega)
      have h6 : (mcWriteSym (K := K) (bo := bo) (.sym .pad) .left).Runs regs T2 p regs T3
          (p + 1) 1 hi 1 := by
        have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
          .rZero (.sym .pad) .left regs T2 p
        simp only [KTMShift.delta_left] at hw; exact hw.mono_band (by omega) (by omega)
      have hbr := h1.seq (h2.seq (h3.seq (h4.seq (h5.seq h6))))
      have hsw := FlowProg.runs_switchΓ .rZero
        (fun g : MCAlpha => match g with | .tok t false => t | _ => .endHdr)
        (fun t : HdrTok =>
          (mcWriteSym (K := K) (bo := bo) (.sym .varMark) .left).seq <|
          (mcScanR (isSym (.sym .wSep))).seq <|
          (mcScanR (isSym MCAlpha.blank)).seq <|
          (mcWriteSym (.tok t false) .right).seq <|
          (mcScanL (isSym (.sym .varMark))).seq <|
          mcWriteSym (.sym .pad) .left)
        hcell hbr
      have hstep := FlowProg.runs_iteCell_true .rZero isDecodedTok _ (mcMove .left)
        (by rw [hcell]; rfl) hsw
      have hinv3 : CompactInv T3 toks pi (pos + 1) (j + 1) := by
        refine ⟨by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hT3_eq]
          exact (hinv.hstk.update_pos (by omega) _).update_pos (by omega) _
        · intro idx hidx
          rw [hT3_eq]
          by_cases he : idx = pos
          · subst he; rw [Function.update_self]
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hinv.hpre idx (by omega)
        · intro idx h1 h2
          rw [hT3_eq, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hinv.hmid idx (by omega) h2
        · rw [hT3_eq, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hinv.hpiS
        · intro k hk
          rw [hT3_eq, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hinv.hpi k hk
        · rw [hT3_eq, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hinv.hwSep
        · intro k hk
          rw [hT3_eq, Function.update_of_ne (by omega)]
          by_cases he : k = j
          · subst he; rw [Function.update_self]
          · rw [Function.update_of_ne (by omega)]
            exact hinv.hdst k (by omega)
        · intro i hi'
          rw [hT3_eq, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hinv.hbl i (by omega)
      obtain ⟨TFin, tR, htR, hinvF, hRest⟩ := ih T3 (by omega) (by rw [hpos1, hj1]; exact hinv3)
      rw [hpos1] at hRest
      have hp1 : 1 + ((pos + 1 : ℕ) : ℤ) = p + 1 := by omega
      rw [hp1] at hRest
      have hcomb := FlowProg.runs_whileCell_step (K := K) (bo := bo) (blank := MCAlpha.blank)
        (T := T) (h := p) .rZero (fun x => !isSym (.sym .piStart) x) compactOneTok
        (by rw [hcell]; simp)
        (hstep.mono_band (lo' := 1) (hi' := hi) (by omega) (by omega)) hRest
      refine ⟨TFin, (1 + (d1 + 1 + (j + 2 + (1 + (d2 + 1 + 1)))) + 1 + 1) + tR + 1, ?_,
        hinvF, hcomb.mono_band (by omega) (by omega)⟩
      set B := (wSepPos + (toks.length : ℤ)).toNat
      have hd1_le : d1 + j ≤ B := by omega
      have hd2_le : d2 ≤ B := by omega
      have hmul : (rem + 1) * (2 * B + 10) + 1 = (2 * B + 10) + (rem * (2 * B + 10) + 1) := by ring
      omega
    · have hj1 : (pos + 1) / 5 = j := by omega
      have hcell : T (1 + (pos : ℤ)) = .inl (.sym .pad) := by simpa [hmod4] using hTpos
      have hm := FlowProg.runs_move (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
        .rZero .left regs T (1 + (pos : ℤ))
      simp only [KTMShift.delta_left] at hm
      have hstep := FlowProg.runs_iteCell_false .rZero isDecodedTok
        (FlowProg.switchΓ (K := K) (bo := bo) .rZero
          (fun g => match g with | .tok t false => t | _ => .endHdr)
          (fun t =>
            (mcWriteSym (.sym .varMark) .left).seq <|
            (mcScanR (isSym (.sym .wSep))).seq <|
            (mcScanR (isSym MCAlpha.blank)).seq <|
            (mcWriteSym (.tok t false) .right).seq <|
            (mcScanL (isSym (.sym .varMark))).seq <|
            mcWriteSym (.sym .pad) .left))
        (mcMove .left) (by rw [hcell]; rfl) hm
      have hinv1 : CompactInv T toks pi (pos + 1) j := by
        refine ⟨by omega, hinv.hj, by omega, hinv.hstk, ?_, ?_, hinv.hpiS, hinv.hpi, hinv.hwSep,
          hinv.hdst, hinv.hbl⟩
        · intro idx hidx
          by_cases he : idx = pos
          · subst he; exact hcell
          · exact hinv.hpre idx (by omega)
        · intro idx h1 h2; exact hinv.hmid idx (by omega) h2
      obtain ⟨TFin, tR, htR, hinvF, hRest⟩ := ih T (by omega) (by rw [hpos1, hj1]; exact hinv1)
      rw [hpos1] at hRest
      have hp1 : 1 + ((pos + 1 : ℕ) : ℤ) = 1 + (pos : ℤ) + 1 := by omega
      rw [hp1] at hRest
      have hcomb := FlowProg.runs_whileCell_step (K := K) (bo := bo) (blank := MCAlpha.blank)
        (T := T) (h := 1 + (pos : ℤ)) .rZero (fun x => !isSym (.sym .piStart) x) compactOneTok
        (by rw [hcell]; simp)
        (hstep.mono_band (lo' := 1) (hi' := hi) (by omega) (by omega)) hRest
      refine ⟨TFin, (1 + 1) + tR + 1, ?_, hinvF, hcomb.mono_band (by omega) (by omega)⟩
      set B := (wSepPos + (toks.length : ℤ)).toNat
      have hmul : (rem + 1) * (2 * B + 10) + 1 = (2 * B + 10) + (rem * (2 * B + 10) + 1) := by ring
      omega

/-- Helper: given a post-word-decoding tape stopped at `.piStart`, run the `true` branch of
`decode5BitPhase` to establish `PostPhase0` in `O((N + 1)²)` steps. -/
private theorem runs_compact_phase (regs : MCReg → K) (T : ℤ → MCAlpha ⊕ K)
    (toks : List HdrTok) (pi : List K)
    (hstk : KStackAt T [])
    (hpad : ∀ (idx : ℕ) (hidx : idx < 5 * toks.length + 4),
      T (1 + (idx : ℤ)) =
        if h : idx % 5 = 4 then .inl (.tok (toks[idx / 5]'(by omega)) false) else .inl (.sym .pad))
    (hpiS : T (5 * (toks.length + 1) : ℤ) = .inl (.sym .piStart))
    (hpi : ∀ k : ℕ, (hk : k < pi.length) →
      T ((5 * (toks.length + 1) : ℤ) + 1 + (k : ℤ)) = .inr (pi[k]'hk))
    (hbl : ∀ i : ℤ, (5 * (toks.length + 1) : ℤ) + (pi.length : ℤ) < i →
      T i = .inl MCAlpha.blank) :
    let piStartPos : ℤ := (5 * (toks.length + 1) : ℤ)
    let wSepPos : ℤ := piStartPos + (pi.length : ℤ) + 1
    let N : ℕ := 5 * (toks.length + 1) + pi.length
    ∃ (TFin : ℤ → MCAlpha ⊕ K) (t : ℕ),
      t ≤ (5 * toks.length + 4) * (2 * (N + toks.length + 1) + 10) + 5 * N + 2 * toks.length + 25 ∧
      PostPhase0 TFin toks pi piStartPos ∧
      ((mcMove (K := K) (bo := bo) .left).seq <|
       (mcScanR isNotK).seq <|
       (mcWriteSym (.sym .wSep) .right).seq <|
       (mcScanL (isSym (.sym .kSep))).seq <|
       (mcMove .left).seq <|
       (mcWhile (fun x => !isSym (.sym .piStart) x) compactOneTok).seq <|
       (mcScanR (isSym (.sym .wSep))).seq <|
       (mcScanR (isSym MCAlpha.blank)).seq <|
       (mcWriteSym (.sym .hdrEnd) .right).seq <|
       mcScanL (isSym (.sym .wSep))).Runs regs T piStartPos regs TFin wSepPos
         0 (wSepPos + (toks.length : ℤ) + 1) t := by
  dsimp only
  set piStartPos : ℤ := (5 * (toks.length + 1) : ℤ)
  set wSepPos : ℤ := piStartPos + (pi.length : ℤ) + 1
  set hdrEndPos : ℤ := wSepPos + (toks.length : ℤ) + 1
  set N : ℕ := 5 * (toks.length + 1) + pi.length
  set T1 := Function.update T wSepPos (.inl (.sym .wSep))
  have h1 : (mcMove (K := K) (bo := bo) .left).Runs regs T piStartPos regs T (piStartPos + 1)
      0 hdrEndPos 1 := by
    have hm := FlowProg.runs_move (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
      .rZero .left regs T piStartPos
    simp only [KTMShift.delta_left] at hm; exact hm.mono_band (by omega) (by omega)
  have h2 : (mcScanR (K := K) (bo := bo) isNotK).Runs regs T (piStartPos + 1) regs T wSepPos
      0 hdrEndPos (pi.length + 1) := by
    have hsc := FlowProg.runs_scanRight (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero isNotK regs T (piStartPos + 1) pi.length
      (fun k hk => by rw [hpi k hk]; rfl)
      (by have heq : piStartPos + 1 + (pi.length : ℤ) = wSepPos := by omega
          rw [heq, hbl _ (by omega)]; rfl)
    have heq : piStartPos + 1 + (pi.length : ℤ) = wSepPos := by omega
    rw [heq] at hsc; exact hsc.mono_band (by omega) (by omega)
  have h3 : (mcWriteSym (K := K) (bo := bo) (.sym .wSep) .right).Runs regs T wSepPos regs T1
      (wSepPos - 1) 0 hdrEndPos 1 := by
    have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (.sym .wSep) .right regs T wSepPos
    have heq : wSepPos + KTMShift.right.delta = wSepPos - 1 := by simp; omega
    rw [heq] at hw; exact hw.mono_band (by omega) (by omega)
  set dK := (wSepPos - 1).toNat
  have hdK : wSepPos - 1 - (dK : ℤ) = 0 := by omega
  have h4 : (mcScanL (K := K) (bo := bo) (isSym (.sym .kSep))).Runs regs T1 (wSepPos - 1) regs T1 0
      0 hdrEndPos (dK + 1) := by
    have hsc := FlowProg.runs_scanLeft (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (isSym (.sym .kSep)) regs T1 (wSepPos - 1) dK
      (fun k hk => by
        dsimp only [T1]; rw [Function.update_of_ne (by omega)]
        set i := wSepPos - 1 - (k : ℤ)
        by_cases hlt : i < piStartPos
        · set idx := (i - 1).toNat
          have hidx : i = 1 + (idx : ℤ) := by omega
          rw [hidx, hpad idx (by omega)]; split_ifs <;> simp
        · by_cases heq : i = piStartPos
          · rw [heq, hpiS]; simp
          · set q := (i - (piStartPos + 1)).toNat
            have hq : i = piStartPos + 1 + (q : ℤ) := by omega
            rw [hq, hpi q (by omega)]; rfl)
      (by rw [hdK]; dsimp only [T1]; rw [Function.update_of_ne (by omega), hstk.sep]; simp)
    rw [hdK] at hsc; exact hsc.mono_band (by omega) (by omega)
  have h5 : (mcMove (K := K) (bo := bo) .left).Runs regs T1 0 regs T1 1 0 hdrEndPos 1 := by
    have hm := FlowProg.runs_move (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
      .rZero .left regs T1 0
    simp only [KTMShift.delta_left, zero_add] at hm; exact hm.mono_band (by omega) (by omega)
  have hinv0 : CompactInv T1 toks pi 0 0 := by
    refine ⟨by omega, by omega, by omega, hstk.update_pos (by omega) _,
      fun _ h => by omega, fun idx _ h2 => ?_, ?_, fun k hk => ?_, Function.update_self _ _ _,
      fun _ h => by omega, fun i hi => ?_⟩
    · dsimp only [T1]; rw [Function.update_of_ne (by omega)]; exact hpad idx h2
    · dsimp only [T1]; rw [Function.update_of_ne (by omega)]; exact hpiS
    · dsimp only [T1]; rw [Function.update_of_ne (by omega)]; exact hpi k hk
    · dsimp only [T1]; rw [Function.update_of_ne (by omega)]; exact hbl i (by omega)
  obtain ⟨T2, tC, htC, hinvF, h6⟩ :=
    runs_compact_loop (K := K) (bo := bo) regs toks pi (5 * toks.length + 4) T1 (le_refl _)
      (by simpa using hinv0)
  simp only [Nat.sub_self, Nat.cast_zero, add_zero] at h6
  have h6' := h6.mono_band (by omega : (0 : ℤ) ≤ 1) (le_refl _)
  have h7 : (mcScanR (K := K) (bo := bo) (isSym (.sym .wSep))).Runs regs T2 piStartPos regs T2
      wSepPos 0 hdrEndPos (pi.length + 2) := by
    have hsc := FlowProg.runs_scanRight (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (isSym (.sym .wSep)) regs T2 piStartPos (pi.length + 1)
      (fun k hk => by
        cases k with
        | zero =>
          simp only [Nat.cast_zero, add_zero]
          rw [hinvF.hpiS]; simp
        | succ k' =>
          have heq : piStartPos + ((k' + 1 : ℕ) : ℤ) = piStartPos + 1 + (k' : ℤ) := by omega
          rw [heq, hinvF.hpi k' (by omega)]; rfl)
      (by have heq : piStartPos + ((pi.length + 1 : ℕ) : ℤ) = wSepPos := by omega
          rw [heq, hinvF.hwSep]; simp)
    have heq : piStartPos + ((pi.length + 1 : ℕ) : ℤ) = wSepPos := by omega
    rw [heq] at hsc; exact hsc.mono_band (by omega) (by omega)
  have h8 : (mcScanR (K := K) (bo := bo) (isSym MCAlpha.blank)).Runs regs T2 wSepPos regs T2
      hdrEndPos 0 hdrEndPos (toks.length + 2) := by
    have hsc := FlowProg.runs_scanRight (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (isSym MCAlpha.blank) regs T2 wSepPos (toks.length + 1)
      (fun k hk => by
        cases k with
        | zero =>
          simp only [Nat.cast_zero, add_zero]
          rw [hinvF.hwSep]; simp
        | succ k' =>
          have heq : wSepPos + ((k' + 1 : ℕ) : ℤ) = wSepPos + 1 + (k' : ℤ) := by omega
          rw [heq, hinvF.hdst k' (by omega)]; simp)
      (by have heq : wSepPos + ((toks.length + 1 : ℕ) : ℤ) = hdrEndPos := by omega
          rw [heq, hinvF.hbl _ (by omega)]; simp)
    have heq : wSepPos + ((toks.length + 1 : ℕ) : ℤ) = hdrEndPos := by omega
    rw [heq] at hsc; exact hsc.mono_band (by omega) (by omega)
  set TFin := Function.update T2 hdrEndPos (.inl (.sym .hdrEnd))
  have h9 : (mcWriteSym (K := K) (bo := bo) (.sym .hdrEnd) .right).Runs regs T2 hdrEndPos regs TFin
      (hdrEndPos - 1) 0 hdrEndPos 1 := by
    have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (.sym .hdrEnd) .right regs T2 hdrEndPos
    have heq : hdrEndPos + KTMShift.right.delta = hdrEndPos - 1 := by simp; omega
    rw [heq] at hw; exact hw.mono_band (by omega) (by omega)
  have h10 : (mcScanL (K := K) (bo := bo) (isSym (.sym .wSep))).Runs regs TFin (hdrEndPos - 1)
      regs TFin wSepPos 0 hdrEndPos (toks.length + 1) := by
    have hsc := FlowProg.runs_scanLeft (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (isSym (.sym .wSep)) regs TFin (hdrEndPos - 1) toks.length
      (fun k hk => by
        dsimp only [TFin]; rw [Function.update_of_ne (by omega)]
        have heq : hdrEndPos - 1 - (k : ℤ) = wSepPos + 1 + ((toks.length - 1 - k : ℕ) : ℤ) := by
          omega
        rw [heq, hinvF.hdst (toks.length - 1 - k) (by omega)]; simp)
      (by have heq : hdrEndPos - 1 - (toks.length : ℤ) = wSepPos := by omega
          rw [heq]; dsimp only [TFin]; rw [Function.update_of_ne (by omega), hinvF.hwSep]
          simp)
    have heq : hdrEndPos - 1 - (toks.length : ℤ) = wSepPos := by omega
    rw [heq] at hsc; exact hsc.mono_band (by omega) (by omega)
  have hPost : PostPhase0 TFin toks pi piStartPos := by
    refine ⟨by omega, hinvF.hstk.update_pos (by omega) _, fun i h1 h2 => ?_, ?_,
      fun k hk => ?_, ?_, fun k hk => ?_, Function.update_self _ _ _, fun i hi => ?_⟩
    · dsimp only [TFin]; rw [Function.update_of_ne (by omega)]
      set idx := (i - 1).toNat
      have hidx : i = 1 + (idx : ℤ) := by omega
      rw [hidx]; exact hinvF.hpre idx (by omega)
    · dsimp only [TFin]; rw [Function.update_of_ne (by omega)]; exact hinvF.hpiS
    · dsimp only [TFin]; rw [Function.update_of_ne (by omega)]; exact hinvF.hpi k hk
    · dsimp only [TFin]; rw [Function.update_of_ne (by omega)]; exact hinvF.hwSep
    · dsimp only [TFin]; rw [Function.update_of_ne (by omega)]; exact hinvF.hdst k hk
    · dsimp only [TFin]; rw [Function.update_of_ne (by omega)]; exact hinvF.hbl i (by omega)
  have htot := h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6'.seq (h7.seq (h8.seq (h9.seq h10))))))))
  refine ⟨TFin, 1 + (pi.length + 1 + (1 + (dK + 1 + (1 + (tC + (pi.length + 2 +
      (toks.length + 2 + (1 + (toks.length + 1))))))))), ?_, hPost, htot⟩
  have htoNat : (wSepPos + (toks.length : ℤ)).toNat = N + toks.length + 1 := by omega
  have hdK_eq : dK = N := by omega
  rw [htoNat] at htC
  omega

/-- Arbitrary-input totality, soundness, and completeness of `decode5BitPhase`: on ANY input tape
`Tin` encoding `xs : List K`, `decode5BitPhase` halts in
`≤ 12 * (xs.length + 1)² + 40 * (xs.length + 1) + 40` steps inside `[-1, 2 * xs.length + 6]` with
`regs' = Function.update (fun _ => 0) .rOne 1`, `KStackAt TFin []`, and EITHER:
* **Error**: `1 ≤ hFin ≤ xs.length + 5`, `TFin hFin = .inl (.sym .flagErr)`,
  `∀ i ∈ [1 .. hFin], TFin i ≠ .inl (.sym .kSep)`, AND no valid decomposition
  `xs = encodeToks K (toks ++ [.endHdr]) ++ pi` (`∀ t ∈ toks, t ≠ .endHdr`) exists; OR
* **Valid decomposition**: `∃ toks pi, (∀ t ∈ toks, t ≠ .endHdr) ∧
  xs = encodeToks K (toks ++ [.endHdr]) ++ pi ∧
  PostPhase0 TFin toks pi (5 * (toks.length + 1)) ∧ hFin = (xs.length : ℤ) + 1`. -/
theorem runs_decode5BitPhase_total [Nontrivial K] (xs : List K) (Tin : ℤ → MCAlpha ⊕ K)
    (hTin_le0 : ∀ i : ℤ, i ≤ 0 → Tin i = .inl MCAlpha.blank)
    (hTin_xs : ∀ k : ℕ, (hk : k < xs.length) → Tin (1 + (k : ℤ)) = .inr (xs[k]'hk))
    (hTin_gt : ∀ i : ℤ, (xs.length : ℤ) < i → Tin i = .inl MCAlpha.blank) :
    let regs' := Function.update (fun _ : MCReg => (0 : K)) .rOne 1
    ∃ (TFin : ℤ → MCAlpha ⊕ K) (hFin : ℤ) (t : ℕ),
      t ≤ 12 * (xs.length + 1) ^ 2 + 40 * (xs.length + 1) + 40 ∧
      (decode5BitPhase (K := K) (bo := bo)).Runs (fun _ => 0)
        Tin 1 regs' TFin hFin (-1) (2 * (xs.length : ℤ) + 6) t ∧
      KStackAt TFin [] ∧
      ((1 ≤ hFin ∧ hFin ≤ (xs.length : ℤ) + 5 ∧ TFin hFin = .inl (.sym .flagErr) ∧
        (∀ i : ℤ, 1 ≤ i → i ≤ hFin → TFin i ≠ .inl (.sym .kSep)) ∧
        ¬ ∃ (toks : List HdrTok) (pi : List K),
          (∀ t ∈ toks, t ≠ .endHdr) ∧ xs = encodeToks K (toks ++ [.endHdr]) ++ pi) ∨
       (∃ (toks : List HdrTok) (pi : List K),
         (∀ t ∈ toks, t ≠ .endHdr) ∧
         xs = encodeToks K (toks ++ [.endHdr]) ++ pi ∧
         PostPhase0 TFin toks pi (5 * (toks.length + 1) : ℤ) ∧
         hFin = (xs.length : ℤ) + 1)) := by
  dsimp only
  set regs' := Function.update (fun _ : MCReg => (0 : K)) .rOne 1
  set N := xs.length
  obtain ⟨hInit, hr0, hr1, hstk0⟩ := runs_initOneReg (K := K) (bo := bo) Tin hTin_le0
  set T0 := Function.update Tin 0 (.inl (.sym .kSep))
  have hT0_xs (idx : ℕ) (hidx : idx < N) : T0 (1 + (idx : ℤ)) = .inr (xs[idx]'hidx) := by
    dsimp only [T0]; rw [Function.update_of_ne (by omega)]; exact hTin_xs idx hidx
  have hT0_bl (i : ℤ) (hi' : (N : ℤ) < i) : T0 i = .inl MCAlpha.blank := by
    dsimp only [T0]; rw [Function.update_of_ne (by omega)]; exact hTin_gt i hi'
  have hTakeAppend (toks : List HdrTok) (t : HdrTok)
      (htake : xs.take (5 * toks.length) = encodeToks K toks)
      (h5 : 5 * toks.length + 5 ≤ N)
      (hbits : ∀ k : ℕ, (hk : k < 5) →
        xs[5 * toks.length + k]'(by omega) = (t.encodeBits K)[k]'(by simp [hk])) :
      xs.take (5 * (toks ++ [t]).length) = encodeToks K (toks ++ [t]) := by
    refine List.ext_getElem (by rw [List.length_take, encodeToks_length]; simp; omega)
      fun idx h1 h2 => ?_
    rw [List.getElem_take]
    have hcat : encodeToks K (toks ++ [t]) = encodeToks K toks ++ t.encodeBits K := by
      simp [encodeToks_append, encodeToks_cons, encodeToks_nil]
    by_cases hlt : idx < 5 * toks.length
    · have hget := congrArg (fun l : List K => l[idx]?) htake
      have hl1 : idx < (xs.take (5 * toks.length)).length := by rw [List.length_take]; omega
      have hl2 : idx < (encodeToks K toks).length := by rw [encodeToks_length]; omega
      rw [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2, List.getElem_take] at hget
      have heq := Option.some.inj hget
      simp only [hcat]
      rw [List.getElem_append_left hl2]
      exact heq
    · set k := idx - 5 * toks.length
      have hk : k < 5 := by rw [List.length_take] at h1; simp at h1; omega
      simp only [hcat]
      rw [List.getElem_append_right (by rw [encodeToks_length]; omega)]
      have hsub : idx - (encodeToks K toks).length = k := by rw [encodeToks_length]
      have hidxEq : 5 * toks.length + k = idx := by omega
      calc
        xs[idx]'(by rw [List.length_take] at h1; omega)
          = xs[5 * toks.length + k]'(by omega) := by congr 1; exact hidxEq.symm
        _ = (t.encodeBits K)[k]'(by simp [hk]) := hbits k hk
        _ = (t.encodeBits K)[idx - (encodeToks K toks).length]'(by simp; omega) := by
            congr 1; exact hsub.symm
  -- Helper: prefix-matching uniqueness of `toks` against any valid decomposition
  have hinjToks : ∀ (a b : List HdrTok), encodeToks K a = encodeToks K b → a = b := by
    intro a
    induction a with
    | nil =>
      intro b hb
      cases b with
      | nil => rfl
      | cons _ _ =>
        have := congrArg List.length hb; simp [encodeToks_length] at this; omega
    | cons ha ta iha =>
      intro b hb
      cases b with
      | nil =>
        have := congrArg List.length hb; simp [encodeToks_length] at this
      | cons hb' tb =>
        simp only [encodeToks_cons] at hb
        have heqHead : ha.encodeBits K = hb'.encodeBits K := by
          have h1 := congrArg (List.take 5) hb
          rw [List.take_left' (HdrTok.encodeBits_length K ha),
              List.take_left' (HdrTok.encodeBits_length K hb')] at h1
          exact h1
        have heqTail : encodeToks K ta = encodeToks K tb := by
          have h1 := congrArg (List.drop 5) hb
          rw [List.drop_left' (HdrTok.encodeBits_length K ha),
              List.drop_left' (HdrTok.encodeBits_length K hb')] at h1
          exact h1
        rw [HdrTok.encodeBits_injective heqHead, iha tb heqTail]
  have hPrefixLe (toks toks₀ : List HdrTok) (pi₀ : List K)
      (hno : ∀ t ∈ toks, t ≠ .endHdr)
      (htake : xs.take (5 * toks.length) = encodeToks K toks)
      (hxsEq : xs = encodeToks K (toks₀ ++ [.endHdr]) ++ pi₀) :
      toks.length ≤ toks₀.length := by
    by_contra hgt
    have h5eq : encodeToks K (toks₀ ++ [.endHdr]) =
        encodeToks K (toks.take (toks₀.length + 1)) := by
      have ht1 : xs.take (5 * (toks₀.length + 1)) =
          (xs.take (5 * toks.length)).take (5 * (toks₀.length + 1)) := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      have ht2 : xs.take (5 * (toks₀.length + 1)) = encodeToks K (toks₀ ++ [.endHdr]) := by
        rw [hxsEq, List.take_left' (by rw [encodeToks_length]; simp)]
      rw [← ht2, ht1, htake]
      have hsp := List.take_append_drop (toks₀.length + 1) toks
      conv_lhs => rw [← hsp]
      rw [encodeToks_append, List.take_left' (by rw [encodeToks_length, List.length_take]; omega)]
    have hEqT := hinjToks _ _ h5eq
    have hmem : HdrTok.endHdr ∈ toks.take (toks₀.length + 1) := by rw [← hEqT]; simp
    exact hno .endHdr (List.mem_of_mem_take hmem) rfl
  have hPrefixMatch (toks toks₀ : List HdrTok) (pi₀ : List K)
      (hno : ∀ t ∈ toks, t ≠ .endHdr)
      (htake : xs.take (5 * toks.length) = encodeToks K toks)
      (hxsEq : xs = encodeToks K (toks₀ ++ [HdrTok.endHdr]) ++ pi₀)
      (hle : toks.length ≤ toks₀.length) :
      ∀ k : ℕ, (hk : k < 5) →
        xs[5 * toks.length + k]'(by
          have hL : xs.length = 5 * (toks₀.length + 1) + pi₀.length := by
            rw [hxsEq, List.length_append, encodeToks_length, List.length_append]; simp
          omega) =
        (((toks₀ ++ [HdrTok.endHdr])[toks.length]'(by simp; omega)).encodeBits K)[k]'(by
          simp [hk]) := by
    intro k hk
    have hL : xs.length = 5 * (toks₀.length + 1) + pi₀.length := by
      rw [hxsEq, List.length_append, encodeToks_length, List.length_append]; simp
    have hflat : ∀ (ts : List HdrTok) (j : ℕ) (hj : j < ts.length),
        (encodeToks K ts)[5 * j + k]'(by rw [encodeToks_length]; omega) =
          ((ts[j]'hj).encodeBits K)[k]'(by simp [hk]) := by
      intro ts
      induction ts with
      | nil => intro _ h; cases h
      | cons hd tl iht =>
        intro j hj
        simp only [encodeToks_cons]
        cases j with
        | zero =>
          simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
          exact List.getElem_append_left (by simp [hk])
        | succ j' =>
          rw [List.getElem_append_right (by simp; omega)]
          have hsub : 5 * (j' + 1) + k - (hd.encodeBits K).length = 5 * j' + k := by simp; omega
          simp only [List.getElem_cons_succ]
          convert iht j' (Nat.lt_of_succ_lt_succ hj) using 2
    have h1 : xs[5 * toks.length + k]'(by omega) =
        (encodeToks K (toks₀ ++ [.endHdr]) ++ pi₀)[5 * toks.length + k]'(by
          simp [encodeToks_length]; omega) := by simp only [hxsEq]
    rw [h1, List.getElem_append_left (by rw [encodeToks_length]; simp; omega)]
    exact hflat (toks₀ ++ [.endHdr]) toks.length (by simp; omega)
  have hLoop : ∀ (rem : ℕ) (toks : List HdrTok) (Tcur : ℤ → MCAlpha ⊕ K),
      5 * toks.length + rem = N + 1 →
      (∀ t ∈ toks, t ≠ .endHdr) →
      xs.take (5 * toks.length) = encodeToks K toks →
      KStackAt Tcur [] →
      (∀ (idx : ℕ) (hidx : idx < 5 * toks.length),
        Tcur (1 + (idx : ℤ)) =
          if h : idx % 5 = 4 then .inl (.tok (toks[idx / 5]'(by omega)) false)
          else .inl (.sym .pad)) →
      (∀ i : ℤ, 1 + (5 * toks.length : ℤ) ≤ i → Tcur i = T0 i) →
      ∃ (TMid : ℤ → MCAlpha ⊕ K) (hMid : ℤ) (tL : ℕ),
        tL ≤ 21 * rem + 1 ∧
        1 ≤ hMid ∧ hMid ≤ (N : ℤ) + 5 ∧
        KStackAt TMid [] ∧
        (∀ i : ℤ, 1 ≤ i → i ≤ hMid → TMid i ≠ .inl (.sym .kSep)) ∧
        (mcWhile (K := K) (bo := bo) isK decode5BitWord).Runs regs' Tcur
          (1 + (5 * toks.length : ℤ)) regs' TMid hMid 1 ((N : ℤ) + 5) tL ∧
        ((TMid hMid ≠ .inl (.sym .piStart) ∧
          ¬ ∃ (toks₀ : List HdrTok) (pi₀ : List K),
            (∀ t ∈ toks₀, t ≠ .endHdr) ∧ xs = encodeToks K (toks₀ ++ [.endHdr]) ++ pi₀) ∨
         (∃ (toks' : List HdrTok) (pi : List K),
           (∀ t ∈ toks', t ≠ .endHdr) ∧
           xs = encodeToks K (toks' ++ [.endHdr]) ++ pi ∧
           hMid = (5 * (toks'.length + 1) : ℤ) ∧
           (∀ (idx : ℕ) (hidx : idx < 5 * toks'.length + 4),
             TMid (1 + (idx : ℤ)) =
               if h : idx % 5 = 4 then .inl (.tok (toks'[idx / 5]'(by omega)) false)
               else .inl (.sym .pad)) ∧
           TMid hMid = .inl (.sym .piStart) ∧
           (∀ k : ℕ, (hk : k < pi.length) → TMid (hMid + 1 + (k : ℤ)) = .inr (pi[k]'hk)) ∧
           (∀ i : ℤ, hMid + (pi.length : ℤ) < i → TMid i = .inl MCAlpha.blank))) := by
    intro rem
    induction rem using Nat.strong_induction_on with
    | ind rem ih =>
      intro toks Tcur hsum hnoEnd htake hstk hpre hsuf
      set p : ℤ := 1 + (5 * toks.length : ℤ)
      have hNoK : ∀ i : ℤ, 1 ≤ i → i ≤ (N : ℤ) + 5 → Tcur i ≠ .inl (.sym .kSep) := by
        intro i h1 h2
        by_cases hlt : i < p
        · set idx := (i - 1).toNat
          have hidx : i = 1 + (idx : ℤ) := by omega
          rw [hidx, hpre idx (by omega)]; split_ifs <;> simp
        · rw [hsuf i (by omega)]
          by_cases hleN : i ≤ (N : ℤ)
          · set idx := (i - 1).toNat
            have hidx : i = 1 + (idx : ℤ) := by omega
            rw [hidx, hT0_xs idx (by omega)]; simp
          · rw [hT0_bl i (by omega)]; simp
      by_cases hrem1 : rem ≤ 1
      · have hblp : Tcur p = .inl MCAlpha.blank := by rw [hsuf p (le_refl _), hT0_bl p (by omega)]
        have hstop := FlowProg.runs_whileCell_stop (K := K) (bo := bo) (blank := MCAlpha.blank)
          .rZero isK decode5BitWord regs' Tcur p (by rw [hblp]; rfl)
        refine ⟨Tcur, p, 1, by omega, by omega, by omega, hstk,
          fun i h1 h2 => hNoK i h1 (by omega), hstop.mono_band (by omega) (by omega),
          Or.inl ⟨by rw [hblp]; simp, ?_⟩⟩
        rintro ⟨toks₀, pi₀, _, hxsEq⟩
        have hle := hPrefixLe toks toks₀ pi₀ hnoEnd htake hxsEq
        have hL : xs.length = 5 * (toks₀.length + 1) + pi₀.length := by
          rw [hxsEq, List.length_append, encodeToks_length, List.length_append]; simp
        omega
      · have hltN : 5 * toks.length < N := by omega
        have hcellp : Tcur p = .inr (xs[5 * toks.length]'hltN) := by
          rw [hsuf p (le_refl _)]
          exact hT0_xs (5 * toks.length) hltN
        obtain ⟨T1, h1, tW, htW, hh1_lo, hh1_hi, hout, hT1noK, hW, hdisj⟩ :=
          runs_decode5BitWord_sound (K := K) (bo := bo) regs' hr0 hr1 Tcur p
        have hT1_stk : KStackAt T1 [] := hstk.congr_nonpos fun i hi => hout i (Or.inl (by omega))
        rcases hdisj with ⟨hlt5, herr, hnone⟩ | ⟨t, hbits, hTF, hhF⟩
        · have hstop := FlowProg.runs_whileCell_stop (K := K) (bo := bo) (blank := MCAlpha.blank)
            .rZero isK decode5BitWord regs' T1 h1 (by rw [herr]; rfl)
          have hcomb := FlowProg.runs_whileCell_step (K := K) (bo := bo) (blank := MCAlpha.blank)
            (T := Tcur) (h := p) .rZero isK decode5BitWord (by rw [hcellp]; rfl)
            (hW.mono_band (lo' := 1) (hi' := (N : ℤ) + 5) (by omega) (by omega))
            (hstop.mono_band (lo' := 1) (hi' := (N : ℤ) + 5) (by omega) (by omega))
          refine ⟨T1, h1, tW + 1 + 1, by omega, by omega, by omega, hT1_stk,
            fun i hi1 hi2 => hT1noK i (hNoK i hi1 (by omega)),
            hcomb.mono_band (by omega) (by omega), Or.inl ⟨by rw [herr]; simp, ?_⟩⟩
          rintro ⟨toks₀, pi₀, _, hxsEq⟩
          have hle := hPrefixLe toks toks₀ pi₀ hnoEnd htake hxsEq
          have hmb := hPrefixMatch toks toks₀ pi₀ hnoEnd htake hxsEq hle
          have hL : xs.length = 5 * (toks₀.length + 1) + pi₀.length := by
            rw [hxsEq, List.length_append, encodeToks_length, List.length_append]; simp
          apply hnone
          refine ⟨(toks₀ ++ [.endHdr])[toks.length]'(by simp; omega), fun k hk => ?_⟩
          rw [hsuf _ (by omega)]
          have hpos : p + (k : ℤ) = 1 + ((5 * toks.length + k : ℕ) : ℤ) := by omega
          rw [hpos, hT0_xs (5 * toks.length + k) (by omega), hmb k hk]
        · have h5le : 5 * toks.length + 5 ≤ N := by
            by_contra hgt
            have h4 : (N : ℤ) < p + ((4 : ℕ) : ℤ) := by omega
            have hbl4 : Tcur (p + ((4 : ℕ) : ℤ)) = .inl MCAlpha.blank := by
              rw [hsuf _ (by omega), hT0_bl _ h4]
            rw [hbits 4 (by decide)] at hbl4
            cases hbl4
          have hxsBits (k : ℕ) (hk : k < 5) :
              xs[5 * toks.length + k]'(by omega) = (t.encodeBits K)[k]'(by simp [hk]) := by
            have hb := hbits k hk
            rw [hsuf _ (by omega)] at hb
            have hpos : p + (k : ℤ) = 1 + ((5 * toks.length + k : ℕ) : ℤ) := by omega
            rw [hpos, hT0_xs (5 * toks.length + k) (by omega)] at hb
            exact Sum.inr.inj hb
          have htake' := hTakeAppend toks t htake h5le hxsBits
          by_cases htEnd : t = .endHdr
          · subst htEnd
            simp only [↓reduceIte] at hTF hhF
            have hh1Eq : h1 = (5 * (toks.length + 1) : ℤ) := by omega
            have hT1pi : T1 h1 = .inl (.sym .piStart) := by
              rw [hTF, hhF]
              have hpos : p + 4 = p + ((4 : ℕ) : ℤ) := by omega
              rw [hpos, tapePatch_apply_of_mem _ _ _ (by simp)]; rfl
            have hstop := FlowProg.runs_whileCell_stop (K := K) (bo := bo) (blank := MCAlpha.blank)
              .rZero isK decode5BitWord regs' T1 h1 (by rw [hT1pi]; rfl)
            have hcomb := FlowProg.runs_whileCell_step (K := K) (bo := bo) (blank := MCAlpha.blank)
              (T := Tcur) (h := p) .rZero isK decode5BitWord (by rw [hcellp]; rfl)
              (hW.mono_band (lo' := 1) (hi' := (N : ℤ) + 5) (by omega) (by omega))
              (hstop.mono_band (lo' := 1) (hi' := (N : ℤ) + 5) (by omega) (by omega))
            set pi := xs.drop (5 * (toks.length + 1))
            have hpiLen : pi.length = N - 5 * (toks.length + 1) := by simp [pi, N]
            have hxsEq : xs = encodeToks K (toks ++ [.endHdr]) ++ pi := by
              have hsp := (List.take_append_drop (5 * (toks.length + 1)) xs).symm
              have hlenE : 5 * (toks ++ [HdrTok.endHdr]).length = 5 * (toks.length + 1) := by simp
              rw [hlenE] at htake'
              rw [← htake']
              exact hsp
            refine ⟨T1, h1, tW + 1 + 1, by omega, by omega, by omega, hT1_stk,
              fun i hi1 hi2 => hT1noK i (hNoK i hi1 (by omega)),
              hcomb.mono_band (by omega) (by omega),
              Or.inr ⟨toks, pi, hnoEnd, hxsEq, hh1Eq, ?_, hT1pi, ?_, ?_⟩⟩
            · intro idx hidx
              rw [hTF]
              by_cases hlt : idx < 5 * toks.length
              · rw [tapePatch_apply_of_lt _ _ _ (by omega)]; exact hpre idx hlt
              · have hmod : idx % 5 ≠ 4 := by omega
                simp only [hmod, ↓reduceDIte]
                set k := idx - 5 * toks.length
                have hpos : 1 + (idx : ℤ) = p + (k : ℤ) := by omega
                rw [hpos, tapePatch_apply_of_mem _ _ _ (by simp; omega)]
                have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
                rcases hk4 with hk | hk | hk | hk <;> simp [hk]
            · intro k hk
              rw [hout _ (Or.inr (by omega)), hsuf _ (by omega)]
              have hpos : h1 + 1 + (k : ℤ) = 1 + ((5 * (toks.length + 1) + k : ℕ) : ℤ) := by omega
              rw [hpos, hT0_xs (5 * (toks.length + 1) + k) (by omega)]
              congr 1; simp [pi]
            · intro i hi'
              rw [hout _ (Or.inr (by omega)), hsuf _ (by omega), hT0_bl _ (by omega)]
          · simp only [htEnd, ↓reduceIte] at hTF hhF
            set toks1 := toks ++ [t]
            have hlen1 : toks1.length = toks.length + 1 := by simp [toks1]
            have hh1Eq : h1 = 1 + (5 * toks1.length : ℤ) := by omega
            have hnoEnd1 : ∀ u ∈ toks1, u ≠ .endHdr := by
              intro u hu
              simp only [toks1, List.mem_append, List.mem_singleton] at hu
              rcases hu with hu | rfl
              · exact hnoEnd u hu
              · exact htEnd
            have hT1pre : ∀ (idx : ℕ) (hidx : idx < 5 * toks1.length),
                T1 (1 + (idx : ℤ)) =
                  if h : idx % 5 = 4 then .inl (.tok (toks1[idx / 5]'(by omega)) false)
                  else .inl (.sym .pad) := by
              intro idx hidx
              rw [hTF]
              by_cases hlt : idx < 5 * toks.length
              · rw [tapePatch_apply_of_lt _ _ _ (by omega), hpre idx hlt]
                split_ifs with hm
                · congr 2; dsimp only [toks1]; rw [List.getElem_append_left (by omega)]
                · rfl
              · set k := idx - 5 * toks.length
                have hpos : 1 + (idx : ℤ) = p + (k : ℤ) := by omega
                rw [hpos, tapePatch_apply_of_mem _ _ _ (by simp; omega)]
                have hdiv : idx / 5 = toks.length := by omega
                have hk5 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
                rcases hk5 with hk | hk | hk | hk | hk
                · have : idx % 5 = 0 := by omega
                  simp [hk, this]
                · have : idx % 5 = 1 := by omega
                  simp [hk, this]
                · have : idx % 5 = 2 := by omega
                  simp [hk, this]
                · have : idx % 5 = 3 := by omega
                  simp [hk, this]
                · have : idx % 5 = 4 := by omega
                  simp only [hk, this, ↓reduceDIte, hdiv, toks1]
                  rw [List.getElem_append_right (le_refl _)]
                  simp
            have hT1suf : ∀ i : ℤ, 1 + (5 * toks1.length : ℤ) ≤ i → T1 i = T0 i := by
              intro i hi'
              rw [hout i (Or.inr (by omega))]; exact hsuf i (by omega)
            obtain ⟨TMid, hMid, tR, htR, hMid1, hMid2, hstkM, hnoKM, hRest, hres⟩ :=
              ih (rem - 5) (by omega) toks1 T1 (by omega) hnoEnd1 htake' hT1_stk hT1pre hT1suf
            rw [← hh1Eq] at hRest
            have hcomb := FlowProg.runs_whileCell_step (K := K) (bo := bo) (blank := MCAlpha.blank)
              (T := Tcur) (h := p) .rZero isK decode5BitWord (by rw [hcellp]; rfl)
              (hW.mono_band (lo' := 1) (hi' := (N : ℤ) + 5) (by omega) (by omega)) hRest
            refine ⟨TMid, hMid, tW + tR + 1, by omega, hMid1, hMid2, hstkM, hnoKM,
              hcomb.mono_band (by omega) (by omega), hres⟩
  obtain ⟨TMid, hMid, tL, htL, hMid1, hMid2, hstkM, hnoKM, hDec, hdisj⟩ :=
    hLoop (N + 1) [] T0 (by simp) (fun _ h => by cases h) (by simp) hstk0
      (fun _ h => by simp at h) (fun _ _ => rfl)
  simp only [List.length_nil, mul_zero, Nat.cast_zero, add_zero] at hDec
  rcases hdisj with ⟨hne, hnoDecomp⟩ |
      ⟨toks', pi, hnoEnd, hxsEq, hhMid, hpadM, hpiM, hMidPi, hMidBl⟩
  · have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (.sym .flagErr) .stay regs' TMid hMid
    simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
    have hIte := FlowProg.runs_iteCell_false .rZero (isSym (.sym .piStart))
      ((mcMove (K := K) (bo := bo) .left).seq <|
       (mcScanR isNotK).seq <|
       (mcWriteSym (.sym .wSep) .right).seq <|
       (mcScanL (isSym (.sym .kSep))).seq <|
       (mcMove .left).seq <|
       (mcWhile (fun x => !isSym (.sym .piStart) x) compactOneTok).seq <|
       (mcScanR (isSym (.sym .wSep))).seq <|
       (mcScanR (isSym MCAlpha.blank)).seq <|
       (mcWriteSym (.sym .hdrEnd) .right).seq <|
       mcScanL (isSym (.sym .wSep)))
      (mcWriteSym (.sym .flagErr) .stay)
      (by
        rcases hcell : TMid hMid with g | a
        · rw [hcell] at hne
          simp only [isSym_inl_decide, decide_eq_false_iff_not]
          intro he; exact hne (congrArg Sum.inl he)
        · rfl)
      hw
    have hFull := (hInit.mono_band (lo' := -1) (hi' := 2 * (N : ℤ) + 6) (le_refl _) (by omega)).seq
      ((hDec.mono_band (lo' := -1) (hi' := 2 * (N : ℤ) + 6) (by omega) (by omega)).seq
        (hIte.mono_band (lo' := -1) (hi' := 2 * (N : ℤ) + 6) (by omega) (by omega)))
    refine ⟨Function.update TMid hMid (.inl (.sym .flagErr)), hMid, 6 + (tL + (1 + 1)), ?_, hFull,
      hstkM.update_pos (by omega) _,
      Or.inl ⟨hMid1, hMid2, Function.update_self _ _ _, fun i hi1 hi2 => ?_, hnoDecomp⟩⟩
    · have : 0 ≤ (N + 1) ^ 2 := Nat.zero_le _
      omega
    · by_cases he : i = hMid
      · subst he; rw [Function.update_self]; simp
      · rw [Function.update_of_ne he]; exact hnoKM i hi1 hi2
  · have hN : 5 * (toks'.length + 1) + pi.length = N := by
      have := congrArg List.length hxsEq
      simp [encodeToks_length] at this
      omega
    rw [hhMid] at hDec hpiM hMidPi hMidBl
    obtain ⟨TFin, tC, htC, hPost, hComp⟩ :=
      runs_compact_phase (K := K) (bo := bo) regs' TMid toks' pi hstkM hpadM hpiM hMidPi hMidBl
    have hIte := FlowProg.runs_iteCell_true .rZero (isSym (.sym .piStart)) _
      (mcWriteSym (.sym .flagErr) .stay) (by rw [hpiM]; simp) hComp
    have hFull := (hInit.mono_band (lo' := -1) (hi' := 2 * (N : ℤ) + 6) (le_refl _) (by omega)).seq
      ((hDec.mono_band (lo' := -1) (hi' := 2 * (N : ℤ) + 6) (by omega) (by omega)).seq
        (hIte.mono_band (lo' := -1) (hi' := 2 * (N : ℤ) + 6) (by omega) (by omega)))
    have hwSepEq : (5 * (toks'.length + 1) : ℤ) + (pi.length : ℤ) + 1 = (N : ℤ) + 1 := by omega
    rw [hwSepEq] at hFull
    refine ⟨TFin, (N : ℤ) + 1, 6 + (tL + (tC + 1)), ?_, hFull, hPost.hstk,
      Or.inr ⟨toks', pi, hnoEnd, hxsEq, hPost, rfl⟩⟩
    rw [hN] at htC
    have hmul : (5 * toks'.length + 4) * (2 * (N + toks'.length + 1) + 10) ≤
        (N + 1) * (4 * (N + 1) + 10) := by
      have h1 : 5 * toks'.length + 4 ≤ N + 1 := by omega
      have h2 : 2 * (N + toks'.length + 1) + 10 ≤ 4 * (N + 1) + 10 := by omega
      exact Nat.mul_le_mul h1 h2
    have hexp : (N + 1) * (4 * (N + 1) + 10) = 4 * (N + 1) ^ 2 + 10 * (N + 1) := by ring
    omega

/-- Valid-input correctness of `decode5BitPhase` (immediate corollary of
`runs_decode5BitPhase_total`). -/
theorem runs_decode5BitPhase_valid [Nontrivial K] (toks : List HdrTok)
    (hnoEnd : ∀ t ∈ toks, t ≠ .endHdr) (pi : List K) (Tin : ℤ → MCAlpha ⊕ K)
    (hTin_le0 : ∀ i : ℤ, i ≤ 0 → Tin i = .inl MCAlpha.blank)
    (hTin_xs : ∀ k : ℕ, (hk : k < (encodeToks K (toks ++ [.endHdr]) ++ pi).length) →
      Tin (1 + (k : ℤ)) = .inr ((encodeToks K (toks ++ [.endHdr]) ++ pi)[k]'hk))
    (hTin_gt : ∀ i : ℤ, ((encodeToks K (toks ++ [.endHdr]) ++ pi).length : ℤ) < i →
      Tin i = .inl MCAlpha.blank) :
    let xs := encodeToks K (toks ++ [.endHdr]) ++ pi
    let regs' := Function.update (fun _ : MCReg => (0 : K)) .rOne 1
    let piStartPos : ℤ := (5 * (toks.length + 1) : ℤ)
    let wSepPos : ℤ := (xs.length : ℤ) + 1
    ∃ (TFin : ℤ → MCAlpha ⊕ K) (t : ℕ),
      t ≤ 12 * (xs.length + 1) ^ 2 + 40 * (xs.length + 1) + 40 ∧
      PostPhase0 TFin toks pi piStartPos ∧
      (decode5BitPhase (K := K) (bo := bo)).Runs (fun _ => 0)
        Tin 1 regs' TFin wSepPos (-1) (2 * (xs.length : ℤ) + 6) t := by
  dsimp only
  set xs := encodeToks K (toks ++ [.endHdr]) ++ pi
  obtain ⟨TFin, hFin, t, ht, hrun, _, hdisj⟩ :=
    runs_decode5BitPhase_total (K := K) (bo := bo) xs Tin hTin_le0 hTin_xs hTin_gt
  rcases hdisj with ⟨_, _, _, _, hnone⟩ | ⟨toks', pi', hno', hxs', hPost, hhF⟩
  · exact False.elim (hnone ⟨toks, pi, hnoEnd, rfl⟩)
  · obtain ⟨htoks, hpi⟩ := encodeToks_prefix_eq hnoEnd hno' hxs'
    subst htoks; subst hpi; subst hhF
    exact ⟨TFin, t, ht, hPost, hrun⟩

end Decode5Bit

end Papers.arxiv_2502_12939
