module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Fischer, Marvin Künnemann, Mirza
   Redžić, Julian Stieß, "The Role of Regularity in (Hyper-)Clique Detection and Implications
   for Optimizing Boolean CSPs", arXiv:2505.17314, https://arxiv.org/abs/2505.17314, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2025.78. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17314.CSPHardness3Pad

import CslibFrontier.Computability.WordRAM.CountingLoop
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree-3 CSP `O(n^3)` Word-RAM Emitter (`deg3EmitCode`, `exec_deg3EmitCode`)

Constructs and certifies the deterministic `O(n^3)` `Cslib.WordRAM` emitter (`deg3EmitCode`,
`exec_deg3EmitCode`) transforming `encodePartiteHypergraph n G` into
`encodeCSPInstance (deg3TargetInstance φ G)` for **Theorem 4.2 (Part 2)** (`article.tex:469–471`)
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib PaperLib.BooleanFunction

private abbrev fin_ne := @reg_fin_ne
private abbrev exec_bin' := @reg_exec_bin
private abbrev exec_store' := @reg_exec_store

/-- Phase A loop body of `deg3EmitCode`. -/
def deg3PhaseABodyCode : Code .standard 26 :=
  let noop : Code .standard 26 := .op (.copy 0 0)
  let emit : Code .standard 26 :=
    .seq (storeTupleCode 7 10 deg3SrcReg 24) (.op (.bin .add 8 8 10))
  .seq (.op (.bin .mod 23 9 0)) <|
  .seq (.op (.bin .div 14 9 0)) <|
  .seq (.op (.bin .mod 24 14 0)) <|
  .seq (.op (.bin .div 25 14 0)) <|
  .seq (.op (.bin .div 20 23 4)) <|
  .seq (.op (.bin .div 21 24 4)) <|
  .seq (.op (.bin .div 22 25 4)) <|
  .seq (.branch (.lt 20 21)
    (.branch (.lt 21 22)
      (.seq (adjTableQueryCode 3) <|
       .branch (.eq 16 13) emit noop)
      noop)
    noop) <|
  .op (.bin .add 9 9 10)

/-- Phase B loop body of `deg3EmitCode`. -/
def deg3PhaseBBodyCode : Code .standard 26 :=
  let noop : Code .standard 26 := .op (.copy 0 0)
  let emit : Code .standard 26 :=
    .seq (storeTupleCode 7 10 deg3SrcReg 24) (.op (.bin .add 8 8 10))
  .seq (.op (.bin .mod 25 9 0)) <|
  .seq (.op (.bin .div 14 9 0)) <|
  .seq (.op (.bin .mod 21 14 4)) <|
  .seq (.op (.bin .div 23 14 4)) <|
  .seq (.op (.bin .mod 20 23 4)) <|
  .seq (.op (.bin .sub 15 23 20)) <|
  .seq (.op (.bin .add 24 15 21)) <|
  .seq (.branch (.lt 20 21)
    (.branch (.eq 25 23) noop
      (.branch (.eq 25 24) noop emit))
    noop) <|
  .op (.bin .add 9 9 10)

/-- Deterministic `O(n^3)` `Code .standard 26` routine transforming `encodePartiteHypergraph n G`
(`1 ≤ n`, `3 < k`) into `encodeCSPInstance (deg3TargetInstance φ G)` at `r6`, with clean memory
bound in `r19`. -/
noncomputable def deg3EmitCode (posAlpha needIntra : Bool) (k : ℕ) : Code .standard 26 :=
  let setupA : Code .standard 26 :=
    .seq (.op (.const 17 k)) <|
    .seq (.op (.bin .div 4 0 17)) <|
    .seq (.op (.const 13 (if posAlpha then 1 else 0))) <|
    .seq (.op (.bin .add 17 6 10)) <|
    .seq (.op (.store 17 0)) <|
    .seq (.op (.const 17 3)) <|
    .seq (.op (.bin .add 7 6 17)) <|
    .seq (.op (.const 8 0)) <|
    .op (.const 9 0)
  let phaseB : Code .standard 26 :=
    if needIntra then
      .seq (.op (.bin .mul 5 0 4)) <|
      .seq (.op (.bin .mul 5 5 0)) <|
      .seq (.op (.const 9 0)) <|
      .loop (.lt 9 5) deg3PhaseBBodyCode
    else .op (.copy 0 0)
  let finish : Code .standard 26 :=
    .seq (.op (.const 17 6)) <|
    .seq (.op (.bin .mul 13 17 8)) <|
    .seq (.op (.const 17 2)) <|
    .seq (.op (.bin .add 18 6 17)) <|
    .seq (.op (.store 18 13)) <|
    .seq (.op (.const 17 24)) <|
    .seq (.op (.bin .mul 17 17 8)) <|
    .seq (.op (.const 18 2)) <|
    .seq (.op (.bin .add 17 18 17)) <|
    .seq (.op (.store 6 17)) <|
    .op (.bin .add 19 7 18)
  .seq (adjTableLoadCode 3) <|
  .seq setupA <|
  .seq (.loop (.lt 9 3) deg3PhaseABodyCode) <|
  .seq phaseB finish

private lemma exec_deg3PhaseAStep (φ : (Fin 3 → Bool) → Bool) {k n w : ℕ}
    (hk : 3 < k) (hn : 1 ≤ n) (G : PartiteHypergraph 3 k (Fin n))
    (q0 : Data 26)
    (hq0_adj : ∀ u : Fin 3 → Fin (k * n),
      q0.mem (6 + 3 * (toFinUniform G).edges.card +
        listBaseCode (k * n) (List.ofFn fun r : Fin 3 ↦ (u r).val)) =
        if (Finset.univ.image u) ∈ (toFinUniform G).edges then 1 else 0)
    (hfit : Fits w (6 + 3 * (toFinUniform G).edges.card + (k * n) ^ 3 + 9 + 48 * (k * n) ^ 3)) :
    let _ := hk
    let posAlpha := decide (0 < symAlpha φ)
    let M_v := k * n
    have hMv : 0 < M_v := Nat.mul_pos (by omega) hn
    let H := toFinUniform G
    let baseTbl := 6 + 3 * H.edges.card
    let outBase := baseTbl + M_v ^ 3 + 4
    let prefA (c : ℕ) : List ℕ := (List.range c).filter (deg3PhaseAValid posAlpha hMv H)
    let wordsA (c : ℕ) : List ℕ :=
      (prefA c).flatMap fun code ↦
        deg3TripleWords φ ⟨code % M_v, Nat.mod_lt _ hMv⟩
          ⟨(code / M_v) % M_v, Nat.mod_lt _ hMv⟩
          ⟨(code / (M_v * M_v)) % M_v, Nat.mod_lt _ hMv⟩
    let PA (c : ℕ) (y : Data 26) : Prop :=
      c ≤ M_v ^ 3 ∧
      y.regs 0 = M_v ∧ y.regs 2 = baseTbl ∧
      y.regs 3 = M_v ^ 3 ∧ y.regs 4 = n ∧
      y.regs 6 = outBase ∧
      y.regs 7 = outBase + 3 + (wordsA c).length ∧
      y.regs 8 = (prefA c).length ∧
      y.regs 9 = c ∧ y.regs 10 = 1 ∧
      y.regs 11 = 0 ∧
      y.regs 13 = (if posAlpha then 1 else 0) ∧
      (∀ a < outBase, y.mem a = q0.mem a) ∧
      y.mem (outBase + 1) = M_v ∧
      (∀ (idx : ℕ) (hidx : idx < (wordsA c).length),
        y.mem (outBase + 3 + idx) = (wordsA c)[idx]'hidx) ∧
      ∀ a ≥ outBase + 3 + (wordsA c).length, y.mem a = 0
    ∀ y : Data 26, PA (y.regs 9) y → y.regs 9 < M_v ^ 3 →
      ∃ z : Data 26, ExecWithin w deg3PhaseABodyCode y z 75 ∧
        PA (y.regs 9 + 1) z ∧ z.regs 9 = y.regs 9 + 1 := by
  extract_lets _ posAlpha M_v hMv H baseTbl outBase prefA wordsA PA
  have hbd : ∀ v ≤ 6 + 3 * H.edges.card + M_v ^ 3 + 9 + 48 * M_v ^ 3, Fits w v :=
    fun _ hv ↦ hfit.of_le hv
  have hwordsA_len : ∀ c, (wordsA c).length = 24 * (prefA c).length := fun c ↦ by
    dsimp only [wordsA]
    rw [List.length_flatMap, List.map_congr_left (g := fun _ ↦ 24)
      (fun _ _ ↦ length_deg3TripleWords φ _ _ _),
      List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_comm]
  intro y hy hc_lt
  set c := y.regs 9
  obtain ⟨_, hy0, hy2, hy3, hy4, hy6, hy7, hy8, _, hy10, hy11, hy13, hymem_pre, hymem_1,
    hymem_words, hymem_zero⟩ := hy
  have hpa_lt : (prefA c).length < M_v ^ 3 :=
    lt_of_le_of_lt ((List.length_filter_le _ _).trans (by simp)) hc_lt
  have hMv_le_3 : M_v ≤ M_v ^ 3 := Nat.le_self_pow (by decide) M_v
  have hc_div2_lt : (c / M_v) / M_v < M_v := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (Nat.mul_pos hMv hMv)]
    simpa [pow_succ, Nat.mul_assoc] using hc_lt
  let u₀ : Fin M_v := ⟨c % M_v, Nat.mod_lt _ hMv⟩
  let u₁ : Fin M_v := ⟨(c / M_v) % M_v, Nat.mod_lt _ hMv⟩
  let u₂ : Fin M_v := ⟨(c / (M_v * M_v)) % M_v, Nat.mod_lt _ hMv⟩
  have hu₂_val : (c / M_v) / M_v = u₂.val := by
    dsimp only [u₂]
    rw [Nat.div_div_eq_div_mul, Nat.mod_eq_of_lt (by rwa [← Nat.div_div_eq_div_mul])]
  let y1 := y.set 23 u₀.val
  let y2 := y1.set 14 (c / M_v)
  let y3 := y2.set 24 u₁.val
  let y4 := y3.set 25 u₂.val
  let y5 := y4.set 20 (u₀.val / n)
  let y6 := y5.set 21 (u₁.val / n)
  let y7 := y6.set 22 (u₂.val / n)
  have ey1 : ExecWithin w (.op (.bin .mod 23 9 0)) y y1 1 :=
    exec_bin' .mod 23 9 0 y u₀.val (by simp [BinOp.eval, c, hy0, u₀])
      (hbd u₀.val (by have := u₀.isLt; omega))
  have ey2 : ExecWithin w (.op (.bin .div 14 9 0)) y1 y2 1 :=
    exec_bin' .div 14 9 0 y1 (c / M_v) (by simp [y1, BinOp.eval, c, hy0])
      (hbd (c / M_v) (by have := Nat.div_le_self c M_v; omega))
  have ey3 : ExecWithin w (.op (.bin .mod 24 14 0)) y2 y3 1 :=
    exec_bin' .mod 24 14 0 y2 u₁.val (by simp [y2, y1, BinOp.eval, hy0, u₁])
      (hbd u₁.val (by have := u₁.isLt; omega))
  have ey4 : ExecWithin w (.op (.bin .div 25 14 0)) y3 y4 1 :=
    exec_bin' .div 25 14 0 y3 u₂.val (by simp [y3, y2, y1, BinOp.eval, hy0, hu₂_val])
      (hbd u₂.val (by have := u₂.isLt; omega))
  have ey5 : ExecWithin w (.op (.bin .div 20 23 4)) y4 y5 1 :=
    exec_bin' .div 20 23 4 y4 (u₀.val / n) (by simp [y4, y3, y2, y1, BinOp.eval, hy4])
      (hbd _ (by have := (Nat.div_le_self u₀.val n).trans u₀.isLt.le; omega))
  have ey6 : ExecWithin w (.op (.bin .div 21 24 4)) y5 y6 1 :=
    exec_bin' .div 21 24 4 y5 (u₁.val / n) (by simp [y5, y4, y3, y2, y1, BinOp.eval, hy4])
      (hbd _ (by have := (Nat.div_le_self u₁.val n).trans u₁.isLt.le; omega))
  have ey7 : ExecWithin w (.op (.bin .div 22 25 4)) y6 y7 1 :=
    exec_bin' .div 22 25 4 y6 (u₂.val / n) (by simp [y6, y5, y4, y3, y2, y1, BinOp.eval, hy4])
      (hbd _ (by have := (Nat.div_le_self u₂.val n).trans u₂.isLt.le; omega))
  have hy7_low : ∀ (r : Fin 26), r.val < 14 → y7.regs r = y.regs r := fun r hr ↦ by
    have ne : ∀ (k0 : Fin 26), 14 ≤ k0.val → r ≠ k0 :=
      fun k0 hk0 e ↦ by subst e; omega
    simp [y7, y6, y5, y4, y3, y2, y1,
      Function.update_of_ne (ne 22 (by decide)),
      Function.update_of_ne (ne 21 (by decide)),
      Function.update_of_ne (ne 20 (by decide)),
      Function.update_of_ne (ne 25 (by decide)),
      Function.update_of_ne (ne 24 (by decide)),
      Function.update_of_ne (ne 14 (by decide)),
      Function.update_of_ne (ne 23 (by decide))]
  have hpreA : ∀ {z : Data 26} {nT : ℕ},
      ExecWithin w
        (.seq (.branch (.lt 20 21)
          (.branch (.lt 21 22)
            (.seq (adjTableQueryCode 3)
              (.branch (.eq 16 13)
                (.seq (storeTupleCode 7 10 deg3SrcReg 24) (.op (.bin .add 8 8 10)))
                (.op (.copy 0 0))))
            (.op (.copy 0 0)))
          (.op (.copy 0 0)))
          (.op (.bin .add 9 9 10))) y7 z nT →
      7 + nT ≤ 75 → ExecWithin w deg3PhaseABodyCode y z 75 :=
    fun hT hle ↦ by
      unfold deg3PhaseABodyCode
      exact ExecWithin.mono
        (ey1.seq (ey2.seq (ey3.seq (ey4.seq (ey5.seq (ey6.seq (ey7.seq hT)))))))
        (by omega)
  have hnoop_finish : ∀ (s : Data 26) {nBr : ℕ},
      ExecWithin w
        (.branch (.lt 20 21)
          (.branch (.lt 21 22)
            (.seq (adjTableQueryCode 3)
              (.branch (.eq 16 13)
                (.seq (storeTupleCode 7 10 deg3SrcReg 24) (.op (.bin .add 8 8 10)))
                (.op (.copy 0 0))))
            (.op (.copy 0 0)))
          (.op (.copy 0 0))) y7 s nBr →
      nBr ≤ 20 →
      deg3PhaseAValid posAlpha hMv H c = false →
      s.mem = y.mem →
      (∀ (r : Fin 26), r.val < 14 → r ≠ 12 → s.regs r = y.regs r) →
      ∃ z : Data 26, ExecWithin w deg3PhaseABodyCode y z 75 ∧
        PA (c + 1) z ∧ z.regs 9 = c + 1 := by
    intro s nBr eBr hnBr hval_f hsmem hs_low
    let z := s.set 9 (c + 1)
    have ez : ExecWithin w (.op (.bin .add 9 9 10)) s z 1 :=
      exec_bin' .add 9 9 10 s (c + 1)
        (by rw [BinOp.eval, hs_low 9 (by decide) (by decide),
              hs_low 10 (by decide) (by decide), hy10])
        (hbd (c + 1) (by omega))
    have hpa_next : prefA (c + 1) = prefA c := by
      dsimp only [prefA]; rw [List.range_succ, List.filter_append, List.filter_cons, hval_f]; simp
    have hwa_next : wordsA (c + 1) = wordsA c := by dsimp only [wordsA]; rw [hpa_next]
    have hz_low : ∀ (r : Fin 26), r.val < 14 → r ≠ 9 → r ≠ 12 → z.regs r = y.regs r :=
      fun r hr h9 h12 ↦ by simp [z, Function.update_of_ne h9, hs_low r hr h12]
    refine ⟨z, hpreA (eBr.seq ez) (by omega),
      ⟨Nat.succ_le_of_lt hc_lt,
        (hz_low 0 (by decide) (by decide) (by decide)).trans hy0,
        (hz_low 2 (by decide) (by decide) (by decide)).trans hy2,
        (hz_low 3 (by decide) (by decide) (by decide)).trans hy3,
        (hz_low 4 (by decide) (by decide) (by decide)).trans hy4,
        (hz_low 6 (by decide) (by decide) (by decide)).trans hy6,
        by rw [hwa_next]; exact (hz_low 7 (by decide) (by decide) (by decide)).trans hy7,
        by rw [hpa_next]; exact (hz_low 8 (by decide) (by decide) (by decide)).trans hy8,
        by simp [z],
        (hz_low 10 (by decide) (by decide) (by decide)).trans hy10,
        (hz_low 11 (by decide) (by decide) (by decide)).trans hy11,
        (hz_low 13 (by decide) (by decide) (by decide)).trans hy13,
        fun a ha ↦ by simp only [z, Data.set_mem]; rw [hsmem]; exact hymem_pre a ha,
        by simp only [z, Data.set_mem]; rw [hsmem]; exact hymem_1,
        fun idx hidx ↦ by
          simp only [z, Data.set_mem]; rw [hsmem]; simp only [hwa_next] at hidx ⊢
          exact hymem_words idx hidx,
        fun a ha ↦ by
          simp only [z, Data.set_mem]; rw [hsmem]; simp only [hwa_next] at ha
          exact hymem_zero a ha⟩,
      by simp [z]⟩
  by_cases hp01 : u₀.val / n < u₁.val / n
  · have hc01 : Cond.Holds (.lt 20 21) y7 := by
      simp [Cond.holds_lt, y7, y6, y5, hp01]
    by_cases hp12 : u₁.val / n < u₂.val / n
    · have hc12 : Cond.Holds (.lt 21 22) y7 := by
        simp [Cond.holds_lt, y7, y6, hp12]
      let uTup : Fin 3 → Fin M_v := ![u₀, u₁, u₂]
      have himg_u : Finset.univ.image uTup = ({u₀, u₁, u₂} : Finset (Fin M_v)) := by
        ext z; simp [uTup, Fin.exists_fin_succ, eq_comm]
      obtain ⟨y8, ey8, hy8_mem, hy8_16, hy8_f⟩ :=
        exec_adjTableQueryCode (h := 3) (w := w) (baseTbl := baseTbl) hMv H uTup y7
          ((hy7_low 0 (by decide)).trans hy0)
          ((hy7_low 2 (by decide)).trans hy2)
          (fun r ↦ by fin_cases r <;> simp [y7, y6, y5, y4, y3, y2, y1, uTup])
          (fun v ↦ by
            have hv_lt : listBaseCode M_v (List.ofFn fun r : Fin 3 ↦ (v r).val) < M_v ^ 3 := by
              have hl : (List.ofFn fun r : Fin 3 ↦ (v r).val).length = 3 := List.length_ofFn
              conv => rhs; rw [← hl]
              refine listBaseCode_lt_pow hMv fun d hd ↦ ?_
              obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hd; exact (v r).isLt
            simp only [y7, y6, y5, y4, y3, y2, y1, Data.set_mem]
            rw [hymem_pre _ (by dsimp only [outBase]; omega)]
            exact hq0_adj v)
          (hbd (baseTbl + M_v ^ 3) (by dsimp only [baseTbl]; omega))
      rw [himg_u] at hy8_16
      have hy8_low : ∀ (r : Fin 26), r.val < 14 → r ≠ 12 → y8.regs r = y.regs r :=
        fun r hr h12 ↦
          (hy8_f r h12
            (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega)
            (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega)).trans
            (hy7_low r hr)
      have hy8_13 : y8.regs 13 = (if posAlpha then 1 else 0) :=
        (hy8_low 13 (by decide) (by decide)).trans hy13
      by_cases hmatch : (({u₀, u₁, u₂} : Finset (Fin M_v)) ∈ H.edges ↔ posAlpha = true)
      · have hvalid_t : deg3PhaseAValid posAlpha hMv H c = true := by
          change (decide (u₀.val / n < u₁.val / n) && decide (u₁.val / n < u₂.val / n) &&
            (decide (({u₀, u₁, u₂} : Finset (Fin M_v)) ∈ H.edges) == posAlpha)) = true
          by_cases hpa : posAlpha = true
          · simp [hp01, hp12, hpa, hmatch.mpr hpa]
          · have hpa_f : posAlpha = false := Bool.eq_false_iff.mpr hpa
            have hnotE : ({u₀, u₁, u₂} : Finset (Fin M_v)) ∉ H.edges := fun hE ↦ hpa (hmatch.mp hE)
            simp [hp01, hp12, hpa_f, hnotE]
        have hc_eq16 : Cond.Holds (.eq 16 13) y8 := by
          have hm16 : y8.regs 16 = if ({u₀, u₁, u₂} : Finset (Fin M_v)) ∈ H.edges then 1 else 0 :=
            hy8_16
          rw [Cond.holds_eq, hm16, hy8_13]
          by_cases hpa : posAlpha = true
          · simp [hpa, hmatch.mpr hpa]
          · have hnotE : ({u₀, u₁, u₂} : Finset (Fin M_v)) ∉ H.edges := fun hE ↦ hpa (hmatch.mp hE)
            simp [hpa, hnotE]
        have hy8_7 : y8.regs 7 = outBase + 3 + (wordsA c).length :=
          (hy8_low 7 (by decide) (by decide)).trans hy7
        have hy8_10 : y8.regs 10 = 1 :=
          (hy8_low 10 (by decide) (by decide)).trans hy10
        have hsrc_ne7 : ∀ i < 24, (7 : Fin 26) ≠ deg3SrcReg i := fun i hi ↦ by
          have hall : ∀ idx : Fin 24, (7 : Fin 26) ≠ deg3SrcReg idx.val := by decide
          exact hall ⟨i, hi⟩
        obtain ⟨y9, ey9, hy9_7, hy9_in, hy9_out, hy9_f⟩ :=
          exec_storeTupleCode (w := w) 7 10 deg3SrcReg 24 y8
            (by decide) hsrc_ne7 hy8_10
            (by rw [hy8_7, hwordsA_len]
                have := Nat.mul_le_mul_left 24 (Nat.succ_le_of_lt hpa_lt)
                exact hbd _ (by dsimp only [outBase, baseTbl]; omega))
        have hy9_8 : y9.regs 8 = (prefA c).length :=
          (hy9_f 8 (by decide)).trans ((hy8_low 8 (by decide) (by decide)).trans hy8)
        have hy9_10 : y9.regs 10 = 1 :=
          (hy9_f 10 (by decide)).trans hy8_10
        let y10 := y9.set 8 ((prefA c).length + 1)
        have ey10 : ExecWithin w (.op (.bin .add 8 8 10)) y9 y10 1 :=
          exec_bin' .add 8 8 10 y9 ((prefA c).length + 1) (by simp [BinOp.eval, hy9_8, hy9_10])
            (hbd _ (by omega))
        let z := y10.set 9 (c + 1)
        have hy10_9 : y10.regs 9 = c := by
          simp only [y10, Data.set_regs, Function.update_of_ne (by decide : (9 : Fin 26) ≠ 8)]
          exact (hy9_f 9 (by decide)).trans (hy8_low 9 (by decide) (by decide))
        have ez : ExecWithin w (.op (.bin .add 9 9 10)) y10 z 1 :=
          exec_bin' .add 9 9 10 y10 (c + 1)
            (by rw [BinOp.eval, hy10_9]; simp [y10, hy9_10])
            (hbd (c + 1) (by omega))
        obtain ⟨nSt, hnSt, eSt⟩ := ey9.seq ey10
        obtain ⟨nQ, hnQ, eQ⟩ := ey8.seq ⟨nSt + 1, le_rfl, .branch_pos hc_eq16 eSt⟩
        have hpa_next : prefA (c + 1) = prefA c ++ [c] := by
          dsimp only [prefA]
          rw [List.range_succ, List.filter_append, List.filter_cons, ite_eq_left hvalid_t,
            List.filter_nil]
        have hwa_next : wordsA (c + 1) = wordsA c ++ deg3TripleWords φ u₀ u₁ u₂ := by
          dsimp only [wordsA]
          rw [hpa_next, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have hchunk_eq : (List.ofFn fun i : Fin 24 ↦ y8.regs (deg3SrcReg i.val)) =
            deg3TripleWords φ u₀ u₁ u₂ :=
          ofFn_deg3SrcReg_eq φ u₀ u₁ u₂ y8
            ((hy8_low 11 (by decide) (by decide)).trans hy11)
            ((hy8_f 23 (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e)).trans
              (by simp [y7, y6, y5, y4, y3, y2, y1]))
            ((hy8_f 24 (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e)).trans
              (by simp [y7, y6, y5, y4, y3]))
            ((hy8_f 25 (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e)).trans
              (by simp [y7, y6, y5, y4]))
        have hz_low : ∀ (r : Fin 26), r.val < 14 → r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 12 →
            z.regs r = y.regs r := fun r hr h7 h8 h9 h12 ↦ by
          simp only [z, y10, Data.set_regs, Function.update_of_ne h9, Function.update_of_ne h8]
          exact (hy9_f r h7).trans (hy8_low r hr h12)
        have hy8_mem_y : y8.mem = y.mem := by simp [hy8_mem, y7, y6, y5, y4, y3, y2, y1]
        refine ⟨z,
          hpreA
            (ExecWithin.seq ⟨(nQ + 1) + 1, le_rfl, .branch_pos hc01 (.branch_pos hc12 eQ)⟩ ez)
            (by omega),
          ⟨Nat.succ_le_of_lt hc_lt,
            (hz_low 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hy0,
            (hz_low 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hy2,
            (hz_low 3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hy3,
            (hz_low 4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hy4,
            (hz_low 6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hy6,
            by
              simp only [z, y10, Data.set_regs, Function.update_of_ne (by decide : (7 : Fin 26) ≠
                9), Function.update_of_ne (by decide : (7 : Fin 26) ≠ 8)]
              rw [hy9_7, hy8_7, hwa_next, List.length_append, length_deg3TripleWords,
                Nat.add_assoc],
            by simp [z, y10, hpa_next],
            by simp [z],
            (hz_low 10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hy10,
            (hz_low 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hy11,
            (hz_low 13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hy13,
            fun a ha ↦ by
              simp only [z, y10, Data.set_mem]
              rw [hy9_out a (by rw [hy8_7]; omega), hy8_mem_y]; exact hymem_pre a ha,
            by simp only [z, y10, Data.set_mem]
               rw [hy9_out _ (by rw [hy8_7]; omega), hy8_mem_y]; exact hymem_1,
            fun idx hidx ↦ ?_,
            fun a ha ↦ ?_⟩,
          by simp [z]⟩
        · simp only [z, y10, Data.set_mem]
          simp only [hwa_next, List.length_append, length_deg3TripleWords] at hidx
          by_cases hlt_old : idx < (wordsA c).length
          · rw [hy9_out _ (by rw [hy8_7]; omega), hy8_mem_y, hymem_words idx hlt_old]
            simp [hwa_next, List.getElem_append_left hlt_old]
          · have hj_lt : idx - (wordsA c).length < 24 := by omega
            have haddr : outBase + 3 + idx = y8.regs 7 + (idx - (wordsA c).length) :=
              by rw [hy8_7]; omega
            rw [haddr, hy9_in _ hj_lt]
            have hget := congrArg (fun L : List ℕ ↦ L[idx - (wordsA c).length]?) hchunk_eq
            rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hj_lt),
              List.getElem?_eq_getElem (by rw [length_deg3TripleWords]; exact hj_lt),
              List.getElem_ofFn] at hget
            simp only [hwa_next, List.getElem_append_right (Nat.le_of_not_lt hlt_old)]
            exact Option.some.inj hget
        · simp only [z, y10, Data.set_mem]
          simp only [hwa_next, List.length_append, length_deg3TripleWords] at ha
          rw [hy9_out a (by rw [hy8_7]; omega), hy8_mem_y]
          exact hymem_zero a (by omega)
      · have hval_f : deg3PhaseAValid posAlpha hMv H c = false := by
          change (decide (u₀.val / n < u₁.val / n) && decide (u₁.val / n < u₂.val / n) &&
            (decide (({u₀, u₁, u₂} : Finset (Fin M_v)) ∈ H.edges) == posAlpha)) = false
          by_cases hpa : posAlpha = true
          · have hnotE : ({u₀, u₁, u₂} : Finset (Fin M_v)) ∉ H.edges :=
              fun hE ↦ hmatch ⟨fun _ ↦ hpa, fun _ ↦ hE⟩
            simp [hp01, hp12, hpa, hnotE]
          · have hpa_f : posAlpha = false := Bool.eq_false_iff.mpr hpa
            have hE : ({u₀, u₁, u₂} : Finset (Fin M_v)) ∈ H.edges := by
              by_contra hnotE
              exact hmatch ⟨fun h ↦ absurd h hnotE, fun h ↦ absurd h hpa⟩
            simp [hp01, hp12, hpa_f, hE]
        have hc_eq16 : ¬Cond.Holds (.eq 16 13) y8 := by
          have hm16 : y8.regs 16 = if ({u₀, u₁, u₂} : Finset (Fin M_v)) ∈ H.edges then 1 else 0 :=
            hy8_16
          rw [Cond.holds_eq, hm16, hy8_13]
          by_cases hpa : posAlpha = true
          · have hnotE : ({u₀, u₁, u₂} : Finset (Fin M_v)) ∉ H.edges :=
              fun hE ↦ hmatch ⟨fun _ ↦ hpa, fun _ ↦ hE⟩
            simp [hpa, hnotE]
          · have hE : ({u₀, u₁, u₂} : Finset (Fin M_v)) ∈ H.edges := by
              by_contra hnotE
              exact hmatch ⟨fun h ↦ absurd h hnotE, fun h ↦ absurd h hpa⟩
            simp [hpa, hE]
        let s := y8.set 0 (y8.regs 0)
        obtain ⟨nQ, hnQ, eQ⟩ := ey8.seq ⟨1 + 2, le_rfl, .branch_neg hc_eq16 Exec.copy⟩
        exact hnoop_finish s
          ⟨(nQ + 1) + 1, le_rfl, .branch_pos hc01 (.branch_pos hc12 eQ)⟩
          (by omega) hval_f (by simp [s, hy8_mem, y7, y6, y5, y4, y3, y2, y1])
          (fun r hr h12 ↦ by
            by_cases hr0 : r = 0
            · subst hr0; simp [s, hy8_low 0 (by decide) (by decide)]
            · simp [s, Function.update_of_ne hr0, hy8_low r hr h12])
    · have hval_f : deg3PhaseAValid posAlpha hMv H c = false := by
        simp only [deg3PhaseAValid_eq]; rw [decide_eq_false hp12]; simp
      have hc12 : ¬Cond.Holds (.lt 21 22) y7 := by
        simp [Cond.holds_lt, y7, y6, hp12]
      let s := y7.set 0 (y7.regs 0)
      exact hnoop_finish s
        ⟨(1 + 2) + 1, le_rfl, .branch_pos hc01 (.branch_neg hc12 Exec.copy)⟩
        (by decide) hval_f (by simp [s, y7, y6, y5, y4, y3, y2, y1])
        (fun r hr _ ↦ by
          by_cases hr0 : r = 0
          · subst hr0; simp [s, hy7_low 0 (by decide)]
          · simp [s, Function.update_of_ne hr0, hy7_low r hr])
  · have hval_f : deg3PhaseAValid posAlpha hMv H c = false := by
      simp only [deg3PhaseAValid_eq]; rw [decide_eq_false hp01]; simp
    have hc01 : ¬Cond.Holds (.lt 20 21) y7 := by
      simp [Cond.holds_lt, y7, y6, y5, hp01]
    let s := y7.set 0 (y7.regs 0)
    exact hnoop_finish s ⟨1 + 2, le_rfl, .branch_neg hc01 Exec.copy⟩
      (by decide) hval_f (by simp [s, y7, y6, y5, y4, y3, y2, y1])
      (fun r hr _ ↦ by
        by_cases hr0 : r = 0
        · subst hr0; simp [s, hy7_low 0 (by decide)]
        · simp [s, Function.update_of_ne hr0, hy7_low r hr])

private lemma exec_deg3PhaseBStep (φ : (Fin 3 → Bool) → Bool) {k n w : ℕ}
    (hk : 3 < k) (hn : 1 ≤ n)
    (baseWords : List ℕ) (baseTriples outBase : ℕ) (qA : Data 26)
    (hbase_len : baseWords.length = 24 * baseTriples)
    (hbase_tr : baseTriples ≤ (k * n) ^ 3)
    (hout_le : outBase ≤ 6 + 4 * (k * n) ^ 3 + 4)
    (hfit : Fits w (6 + 4 * (k * n) ^ 3 + 9 + 48 * (k * n) ^ 3)) :
    let _ := hk
    let M_v := k * n
    have hn0 : 0 < n := hn
    have hMv : 0 < M_v := Nat.mul_pos (by omega) hn
    let limB := M_v * n * M_v
    let prefB (q : ℕ) : List ℕ := (List.range q).filter (deg3PhaseBValid hn0 hMv)
    let wordsB (q : ℕ) : List ℕ :=
      baseWords ++ ((prefB q).map (deg3PhaseBTriple hn0 hMv)).flatMap
        (fun t ↦ deg3TripleWords φ t.1 t.2.1 t.2.2)
    let PB (q : ℕ) (y : Data 26) : Prop :=
      q ≤ limB ∧
      y.regs 0 = M_v ∧ y.regs 4 = n ∧
      y.regs 5 = limB ∧ y.regs 6 = outBase ∧
      y.regs 7 = outBase + 3 + (wordsB q).length ∧
      y.regs 8 = baseTriples + (prefB q).length ∧
      y.regs 9 = q ∧ y.regs 10 = 1 ∧
      y.regs 11 = 0 ∧
      (∀ a < outBase, y.mem a = qA.mem a) ∧
      y.mem (outBase + 1) = M_v ∧
      (∀ (idx : ℕ) (hidx : idx < (wordsB q).length),
        y.mem (outBase + 3 + idx) = (wordsB q)[idx]'hidx) ∧
      ∀ a ≥ outBase + 3 + (wordsB q).length, y.mem a = 0
    ∀ y : Data 26, PB (y.regs 9) y → y.regs 9 < limB →
      ∃ z : Data 26, ExecWithin w deg3PhaseBBodyCode y z 65 ∧
        PB (y.regs 9 + 1) z ∧ z.regs 9 = y.regs 9 + 1 := by
  extract_lets _ M_v hn0 hMv limB prefB wordsB PB
  change baseTriples ≤ M_v ^ 3 at hbase_tr
  change outBase ≤ 6 + 4 * M_v ^ 3 + 4 at hout_le
  have hn_le_Mv : n ≤ M_v := Nat.le_mul_of_pos_left n (by omega)
  have hlim_le : limB ≤ M_v ^ 3 := by
    dsimp only [limB, M_v]
    calc (k * n) * n * (k * n) ≤ (k * n) * (k * n) * (k * n) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn_le_Mv)
      _ = (k * n) ^ 3 := by ring
  have hbd : ∀ v ≤ 6 + 4 * M_v ^ 3 + 9 + 48 * M_v ^ 3, Fits w v := fun _ hv ↦ hfit.of_le hv
  have hwordsB_len : ∀ q, (wordsB q).length = 24 * (baseTriples + (prefB q).length) := fun q ↦ by
    dsimp only [wordsB]
    rw [List.length_append, hbase_len, List.length_flatMap,
      List.map_congr_left (g := fun _ ↦ 24) (fun _ _ ↦ length_deg3TripleWords φ _ _ _),
      List.map_const', List.sum_replicate, List.length_map, smul_eq_mul]
    ring
  intro y hy hq_lt
  set q := y.regs 9
  obtain ⟨_, hy0, hy4, hy5, hy6, hy7, hy8, _, hy10, hy11, hymem_pre, hymem_1,
    hymem_words, hymem_zero⟩ := hy
  have hpb_lt : (prefB q).length < M_v ^ 3 :=
    lt_of_le_of_lt ((List.length_filter_le _ _).trans (by simp)) (lt_of_lt_of_le hq_lt hlim_le)
  have hMv_le3 : M_v ≤ M_v ^ 3 := Nat.le_self_pow (by decide) M_v
  let u₃ : Fin M_v := ⟨q % M_v, Nat.mod_lt _ hMv⟩
  let t₁ := q / M_v
  have ht₁_lt : t₁ < M_v * n := by
    dsimp only [t₁]; rw [Nat.div_lt_iff_lt_mul hMv]; exact hq_lt
  let v₂ := t₁ % n
  have hu₁_lt : t₁ / n < M_v := by rw [Nat.div_lt_iff_lt_mul hn0]; exact ht₁_lt
  let u₁ : Fin M_v := ⟨t₁ / n, hu₁_lt⟩
  let v₁ := u₁.val % n
  have hu₂_lt : (u₁.val - v₁) + v₂ < M_v := by
    have hdiv_eq : u₁.val - v₁ = (u₁.val / n) * n := by
      have := Nat.div_add_mod u₁.val n
      rw [Nat.mul_comm] at this
      dsimp only [v₁]; omega
    have hi_lt : u₁.val / n < k :=
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hu₁_lt (Nat.mul_comm k n))
    have hv₂_lt : v₂ < n := Nat.mod_lt t₁ hn0
    rw [hdiv_eq]
    calc (u₁.val / n) * n + v₂ < (u₁.val / n) * n + n := Nat.add_lt_add_left hv₂_lt _
      _ = (u₁.val / n + 1) * n := by ring
      _ ≤ k * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hi_lt)
  let u₂ : Fin M_v := ⟨(u₁.val - v₁) + v₂, hu₂_lt⟩
  have htr_eq : deg3PhaseBTriple hn0 hMv q = (u₁, u₂, u₃) :=
    Prod.ext
      (Fin.ext (by simp only [deg3PhaseBTriple_eq, u₁, t₁]; exact Nat.mod_eq_of_lt hu₁_lt))
      (Prod.ext
        (Fin.ext (by
          simp only [deg3PhaseBTriple_eq, u₂, u₁, t₁, v₁, v₂]
          rw [Nat.mod_eq_of_lt hu₁_lt, Nat.mod_eq_of_lt hu₂_lt]))
        rfl)
  let y1 := y.set 25 u₃.val
  let y2 := y1.set 14 t₁
  let y3 := y2.set 21 v₂
  let y4 := y3.set 23 u₁.val
  let y5 := y4.set 20 v₁
  let y6 := y5.set 15 (u₁.val - v₁)
  let y7 := y6.set 24 u₂.val
  have ey1 : ExecWithin w (.op (.bin .mod 25 9 0)) y y1 1 :=
    exec_bin' .mod 25 9 0 y u₃.val (by simp [BinOp.eval, q, hy0, u₃])
      (hbd u₃.val (by have := u₃.isLt; omega))
  have ey2 : ExecWithin w (.op (.bin .div 14 9 0)) y1 y2 1 :=
    exec_bin' .div 14 9 0 y1 t₁ (by simp [y1, BinOp.eval, q, hy0, t₁])
      (hbd t₁ (by have := (Nat.div_le_self q M_v).trans (hq_lt.le.trans hlim_le); omega))
  have ey3 : ExecWithin w (.op (.bin .mod 21 14 4)) y2 y3 1 :=
    exec_bin' .mod 21 14 4 y2 v₂ (by simp [y2, y1, BinOp.eval, hy4, v₂])
      (hbd v₂ (by have := Nat.mod_lt t₁ hn0; omega))
  have ey4 : ExecWithin w (.op (.bin .div 23 14 4)) y3 y4 1 :=
    exec_bin' .div 23 14 4 y3 u₁.val (by simp [y3, y2, y1, BinOp.eval, hy4, u₁])
      (hbd u₁.val (by omega))
  have ey5 : ExecWithin w (.op (.bin .mod 20 23 4)) y4 y5 1 :=
    exec_bin' .mod 20 23 4 y4 v₁ (by simp [y4, y3, y2, y1, BinOp.eval, hy4, v₁])
      (hbd v₁ (by have := Nat.mod_lt u₁.val hn0; omega))
  have ey6 : ExecWithin w (.op (.bin .sub 15 23 20)) y5 y6 1 :=
    exec_bin' .sub 15 23 20 y5 (u₁.val - v₁) (by simp [y5, y4, BinOp.eval])
      (hbd _ (by omega))
  have ey7 : ExecWithin w (.op (.bin .add 24 15 21)) y6 y7 1 :=
    exec_bin' .add 24 15 21 y6 u₂.val (by simp [y6, y5, y4, y3, BinOp.eval, u₂])
      (hbd u₂.val (by omega))
  have hy7_low : ∀ (r : Fin 26), r.val < 14 → y7.regs r = y.regs r := fun r hr ↦ by
    have ne : ∀ (k0 : Fin 26), 14 ≤ k0.val → r ≠ k0 :=
      fun k0 hk0 e ↦ by subst e; omega
    simp [y7, y6, y5, y4, y3, y2, y1,
      Function.update_of_ne (ne 24 (by decide)),
      Function.update_of_ne (ne 15 (by decide)),
      Function.update_of_ne (ne 20 (by decide)),
      Function.update_of_ne (ne 23 (by decide)),
      Function.update_of_ne (ne 21 (by decide)),
      Function.update_of_ne (ne 14 (by decide)),
      Function.update_of_ne (ne 25 (by decide))]
  have hpreB : ∀ {z : Data 26} {nT : ℕ},
      ExecWithin w
        (.seq (.branch (.lt 20 21)
          (.branch (.eq 25 23) (.op (.copy 0 0))
            (.branch (.eq 25 24)
              (.op (.copy 0 0))
              (.seq (storeTupleCode 7 10 deg3SrcReg 24)
                (.op (.bin .add 8 8 10)))))
          (.op (.copy 0 0)))
          (.op (.bin .add 9 9 10))) y7 z nT →
      7 + nT ≤ 65 → ExecWithin w deg3PhaseBBodyCode y z 65 :=
    fun hT hle ↦ by
      unfold deg3PhaseBBodyCode
      exact ExecWithin.mono
        (ey1.seq (ey2.seq (ey3.seq (ey4.seq (ey5.seq (ey6.seq (ey7.seq hT)))))))
        (by omega)
  let sNoop := y7.set 0 (y7.regs 0)
  have hnoop_B : ∀ {nBr : ℕ},
      ExecWithin w
        (.branch (.lt 20 21)
          (.branch (.eq 25 23) (.op (.copy 0 0))
            (.branch (.eq 25 24)
              (.op (.copy 0 0))
              (.seq (storeTupleCode 7 10 deg3SrcReg 24)
                (.op (.bin .add 8 8 10)))))
          (.op (.copy 0 0))) y7 sNoop nBr →
      nBr ≤ 10 →
      deg3PhaseBValid hn0 hMv q = false →
      ∃ z : Data 26, ExecWithin w deg3PhaseBBodyCode y z 65 ∧
        PB (q + 1) z ∧ z.regs 9 = q + 1 := by
    intro nBr eBr _ hval_f
    let z := sNoop.set 9 (q + 1)
    have hs_low : ∀ (r : Fin 26), r.val < 14 → sNoop.regs r = y.regs r := fun r hr ↦ by
      by_cases hr0 : r = 0
      · subst hr0; simp [sNoop, hy7_low 0 (by decide)]
      · simp [sNoop, Function.update_of_ne hr0, hy7_low r hr]
    have ez : ExecWithin w (.op (.bin .add 9 9 10)) sNoop z 1 :=
      exec_bin' .add 9 9 10 sNoop (q + 1)
        (by rw [BinOp.eval, hs_low 9 (by decide), hs_low 10 (by decide), hy10])
        (hbd (q + 1) (by have := (Nat.succ_le_of_lt hq_lt).trans hlim_le; omega))
    have hpb_next : prefB (q + 1) = prefB q := by
      dsimp only [prefB]; rw [List.range_succ, List.filter_append, List.filter_cons, hval_f]; simp
    have hwb_next : wordsB (q + 1) = wordsB q := by dsimp only [wordsB]; rw [hpb_next]
    have hz_low : ∀ (r : Fin 26), r.val < 14 → r ≠ 9 → z.regs r = y.regs r :=
      fun r hr h9 ↦ by simp [z, Function.update_of_ne h9, hs_low r hr]
    have hsmem : sNoop.mem = y.mem := by simp [sNoop, y7, y6, y5, y4, y3, y2, y1]
    refine ⟨z, hpreB (eBr.seq ez) (by omega),
      ⟨Nat.succ_le_of_lt hq_lt,
        (hz_low 0 (by decide) (by decide)).trans hy0,
        (hz_low 4 (by decide) (by decide)).trans hy4,
        (hz_low 5 (by decide) (by decide)).trans hy5,
        (hz_low 6 (by decide) (by decide)).trans hy6,
        by rw [hwb_next]; exact (hz_low 7 (by decide) (by decide)).trans hy7,
        by rw [hpb_next]; exact (hz_low 8 (by decide) (by decide)).trans hy8,
        by simp [z],
        (hz_low 10 (by decide) (by decide)).trans hy10,
        (hz_low 11 (by decide) (by decide)).trans hy11,
        fun a ha ↦ by simp only [z, Data.set_mem]; rw [hsmem]; exact hymem_pre a ha,
        by simp only [z, Data.set_mem]; rw [hsmem]; exact hymem_1,
        fun idx hidx ↦ by
          simp only [z, Data.set_mem]; rw [hsmem]; simp only [hwb_next] at hidx ⊢
          exact hymem_words idx hidx,
        fun a ha ↦ by
          simp only [z, Data.set_mem]; rw [hsmem]; simp only [hwb_next] at ha
          exact hymem_zero a ha⟩,
      by simp [z]⟩
  have hbvalid_eq : deg3PhaseBValid hn0 hMv q =
      (decide (v₁ < v₂) && decide (u₃.val ≠ u₁.val) && decide (u₃.val ≠ u₂.val)) := by
    rw [deg3PhaseBValid_eq, Nat.mod_eq_of_lt hu₁_lt, Nat.mod_eq_of_lt hu₂_lt]
  by_cases hv12 : v₁ < v₂
  · have hc12 : Cond.Holds (.lt 20 21) y7 := by
      simp [Cond.holds_lt, y7, y6, y5, y4, y3, hv12]
    by_cases h31 : u₃.val = u₁.val
    · have hc31 : Cond.Holds (.eq 25 23) y7 := by
        simp [Cond.holds_eq, y7, y6, y5, y4, y3, y2, y1, h31]
      have hval_f : deg3PhaseBValid hn0 hMv q = false := by rw [hbvalid_eq]; simp [h31]
      exact hnoop_B ⟨(1 + 1) + 1, le_rfl, .branch_pos hc12 (.branch_pos hc31 Exec.copy)⟩
        (by decide) hval_f
    · have hc31 : ¬Cond.Holds (.eq 25 23) y7 := by
        simp [Cond.holds_eq, y7, y6, y5, y4, y3, y2, y1, h31]
      by_cases h32 : u₃.val = u₂.val
      · have hc32 : Cond.Holds (.eq 25 24) y7 := by
          simp [Cond.holds_eq, y7, y6, y5, y4, y3, y2, y1, h32]
        have hval_f : deg3PhaseBValid hn0 hMv q = false := by rw [hbvalid_eq]; simp [h32]
        exact hnoop_B
          ⟨((1 + 1) + 2) + 1, le_rfl,
            .branch_pos hc12 (.branch_neg hc31 (.branch_pos hc32 Exec.copy))⟩
          (by decide) hval_f
      · have hc32 : ¬Cond.Holds (.eq 25 24) y7 := by
          simp [Cond.holds_eq, y7, y6, y5, y4, y3, y2, y1, h32]
        have hvalid_t : deg3PhaseBValid hn0 hMv q = true := by
          rw [hbvalid_eq]; simp [hv12, h31, h32]
        have hy7_7 : y7.regs 7 = outBase + 3 + (wordsB q).length :=
          (hy7_low 7 (by decide)).trans hy7
        have hy7_10 : y7.regs 10 = 1 :=
          (hy7_low 10 (by decide)).trans hy10
        have hsrc_ne7 : ∀ i < 24, (7 : Fin 26) ≠ deg3SrcReg i := fun i hi ↦ by
          have hall : ∀ idx : Fin 24, (7 : Fin 26) ≠ deg3SrcReg idx.val := by decide
          exact hall ⟨i, hi⟩
        obtain ⟨y8, ey8, hy8_7, hy8_in, hy8_out, hy8_f⟩ :=
          exec_storeTupleCode (w := w) 7 10 deg3SrcReg 24 y7
            (by decide) hsrc_ne7 hy7_10
            (by rw [hy7_7, hwordsB_len]
                have : 24 * (baseTriples + (prefB q).length + 1) ≤ 48 * M_v ^ 3 := by
                  have := hbase_tr; have := hpb_lt; omega
                exact hbd _ (by omega))
        have hy8_8 : y8.regs 8 = baseTriples + (prefB q).length :=
          (hy8_f 8 (by decide)).trans ((hy7_low 8 (by decide)).trans hy8)
        have hy8_10 : y8.regs 10 = 1 :=
          (hy8_f 10 (by decide)).trans hy7_10
        let y9 := y8.set 8 (baseTriples + (prefB q).length + 1)
        have ey9 : ExecWithin w (.op (.bin .add 8 8 10)) y8 y9 1 :=
          exec_bin' .add 8 8 10 y8 (baseTriples + (prefB q).length + 1)
            (by simp [BinOp.eval, hy8_8, hy8_10]) (hbd _ (by omega))
        let z := y9.set 9 (q + 1)
        have hy9_9 : y9.regs 9 = q := by
          simp only [y9, Data.set_regs, Function.update_of_ne (by decide : (9 : Fin 26) ≠ 8)]
          exact (hy8_f 9 (by decide)).trans (hy7_low 9 (by decide))
        have ez : ExecWithin w (.op (.bin .add 9 9 10)) y9 z 1 :=
          exec_bin' .add 9 9 10 y9 (q + 1)
            (by rw [BinOp.eval, hy9_9]; simp [y9, hy8_10])
            (hbd (q + 1) (by have := (Nat.succ_le_of_lt hq_lt).trans hlim_le; omega))
        obtain ⟨nSt, hnSt, eSt⟩ := ey8.seq ey9
        have hpb_next : prefB (q + 1) = prefB q ++ [q] := by
          dsimp only [prefB]
          rw [List.range_succ, List.filter_append, List.filter_cons, ite_eq_left hvalid_t,
            List.filter_nil]
        have hwb_next : wordsB (q + 1) = wordsB q ++ deg3TripleWords φ u₁ u₂ u₃ := by
          dsimp only [wordsB]
          rw [hpb_next, List.map_append, List.flatMap_append, List.map_cons, List.map_nil,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, htr_eq, List.append_assoc]
        have hchunk_eq : (List.ofFn fun i : Fin 24 ↦ y7.regs (deg3SrcReg i.val)) =
            deg3TripleWords φ u₁ u₂ u₃ :=
          ofFn_deg3SrcReg_eq φ u₁ u₂ u₃ y7
            ((hy7_low 11 (by decide)).trans hy11)
            (by simp [y7, y6, y5, y4])
            (by simp [y7])
            (by simp [y7, y6, y5, y4, y3, y2, y1])
        have hz_low : ∀ (r : Fin 26), r.val < 14 → r ≠ 7 → r ≠ 8 → r ≠ 9 →
            z.regs r = y.regs r := fun r hr h7 h8 h9 ↦ by
          simp only [z, y9, Data.set_regs, Function.update_of_ne h9, Function.update_of_ne h8]
          exact (hy8_f r h7).trans (hy7_low r hr)
        have hy7_mem_y : y7.mem = y.mem := by simp [y7, y6, y5, y4, y3, y2, y1]
        refine ⟨z,
          hpreB
            (ExecWithin.seq
              ⟨((nSt + 2) + 2) + 1, le_rfl,
                .branch_pos hc12 (.branch_neg hc31 (.branch_neg hc32 eSt))⟩ ez)
            (by omega),
          ⟨Nat.succ_le_of_lt hq_lt,
            (hz_low 0 (by decide) (by decide) (by decide) (by decide)).trans hy0,
            (hz_low 4 (by decide) (by decide) (by decide) (by decide)).trans hy4,
            (hz_low 5 (by decide) (by decide) (by decide) (by decide)).trans hy5,
            (hz_low 6 (by decide) (by decide) (by decide) (by decide)).trans hy6,
            by
              simp only [z, y9, Data.set_regs, Function.update_of_ne (by decide : (7 : Fin 26) ≠ 9),
                Function.update_of_ne (by decide : (7 : Fin 26) ≠ 8)]
              have hlen_next : (wordsB (q + 1)).length = (wordsB q).length + 24 := by
                rw [hwb_next, List.length_append, length_deg3TripleWords]
              rw [hy8_7, hy7_7, hlen_next, Nat.add_assoc],
            by simp [z, y9, hpb_next, Nat.add_assoc],
            by simp [z],
            (hz_low 10 (by decide) (by decide) (by decide) (by decide)).trans hy10,
            (hz_low 11 (by decide) (by decide) (by decide) (by decide)).trans hy11,
            fun a ha ↦ by
              simp only [z, y9, Data.set_mem]
              rw [hy8_out a (by rw [hy7_7]; omega), hy7_mem_y]; exact hymem_pre a ha,
            by simp only [z, y9, Data.set_mem]
               rw [hy8_out _ (by rw [hy7_7]; omega), hy7_mem_y]; exact hymem_1,
            fun idx hidx ↦ ?_,
            fun a ha ↦ ?_⟩,
          by simp [z]⟩
        · simp only [z, y9, Data.set_mem]
          simp only [hwb_next, List.length_append, length_deg3TripleWords] at hidx
          by_cases hlt_old : idx < (wordsB q).length
          · rw [hy8_out _ (by rw [hy7_7]; omega), hy7_mem_y, hymem_words idx hlt_old]
            simp [hwb_next, List.getElem_append_left hlt_old]
          · have hj_lt : idx - (wordsB q).length < 24 := by omega
            have haddr : outBase + 3 + idx = y7.regs 7 + (idx - (wordsB q).length) :=
              by rw [hy7_7]; omega
            rw [haddr, hy8_in _ hj_lt]
            have hget := congrArg (fun L : List ℕ ↦ L[idx - (wordsB q).length]?) hchunk_eq
            rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hj_lt),
              List.getElem?_eq_getElem (by rw [length_deg3TripleWords]; exact hj_lt),
              List.getElem_ofFn] at hget
            simp only [hwb_next, List.getElem_append_right (Nat.le_of_not_lt hlt_old)]
            exact Option.some.inj hget
        · simp only [z, y9, Data.set_mem]
          simp only [hwb_next, List.length_append, length_deg3TripleWords] at ha
          rw [hy8_out a (by rw [hy7_7]; omega), hy7_mem_y]
          exact hymem_zero a (by omega)
  · have hc12 : ¬Cond.Holds (.lt 20 21) y7 := by
      simp [Cond.holds_lt, y7, y6, y5, y4, y3, hv12]
    have hval_f : deg3PhaseBValid hn0 hMv q = false := by rw [hbvalid_eq]; simp [hv12]
    exact hnoop_B ⟨1 + 2, le_rfl, .branch_neg hc12 Exec.copy⟩ (by decide) hval_f

private lemma exec_deg3EmitFinish {w outBase totTriples : ℕ}
    (allWords : List ℕ) (rB : Data 26)
    (hall_len24 : allWords.length = 24 * totTriples)
    (hrB_6 : rB.regs 6 = outBase)
    (hrB_7 : rB.regs 7 = outBase + 3 + allWords.length)
    (hrB_8 : rB.regs 8 = totTriples)
    (hfit : Fits w (outBase + 5 + 24 * totTriples + 24)) :
    ∃ y : Data 26,
      ExecWithin w
        (.seq (.op (.const 17 6)) <|
         .seq (.op (.bin .mul 13 17 8)) <|
         .seq (.op (.const 17 2)) <|
         .seq (.op (.bin .add 18 6 17)) <|
         .seq (.op (.store 18 13)) <|
         .seq (.op (.const 17 24)) <|
         .seq (.op (.bin .mul 17 17 8)) <|
         .seq (.op (.const 18 2)) <|
         .seq (.op (.bin .add 17 18 17)) <|
         .seq (.op (.store 6 17)) <|
         .op (.bin .add 19 7 18)) rB y 11 ∧
      y.regs 6 = outBase ∧
      y.regs 19 = outBase + 3 + allWords.length + 2 ∧
      y.mem outBase = 2 + 24 * totTriples ∧
      y.mem (outBase + 2) = 6 * totTriples ∧
      ∀ a, a ≠ outBase → a ≠ outBase + 2 → y.mem a = rB.mem a := by
  have hbd : ∀ v ≤ outBase + 5 + 24 * totTriples + 24, Fits w v := fun _ hv ↦ hfit.of_le hv
  have hf2 : Fits w 2 := hbd 2 (by omega)
  have hf6 : Fits w 6 := hbd 6 (by omega)
  have hf24 : Fits w 24 := hbd 24 (by omega)
  let f1 := rB.set 17 6
  let f2 := f1.set 13 (6 * totTriples)
  let f3 := f2.set 17 2
  let f4 := f3.set 18 (outBase + 2)
  let f5 := f4.write (outBase + 2) (6 * totTriples)
  let f6 := f5.set 17 24
  let f7 := f6.set 17 (24 * totTriples)
  let f8 := f7.set 18 2
  let f9 := f8.set 17 (2 + 24 * totTriples)
  let f10 := f9.write outBase (2 + 24 * totTriples)
  let y := f10.set 19 (outBase + 3 + allWords.length + 2)
  have ef1 : ExecWithin (B := .standard) w (.op (.const 17 6)) rB f1 1 :=
    ExecWithin.const hf6
  have ef2 : ExecWithin w (.op (.bin .mul 13 17 8)) f1 f2 1 :=
    exec_bin' .mul 13 17 8 f1 (6 * totTriples) (by simp [f1, BinOp.eval, hrB_8])
      (hbd _ (by omega))
  have ef3 : ExecWithin (B := .standard) w (.op (.const 17 2)) f2 f3 1 :=
    ExecWithin.const hf2
  have ef4 : ExecWithin w (.op (.bin .add 18 6 17)) f3 f4 1 :=
    exec_bin' .add 18 6 17 f3 (outBase + 2) (by simp [f3, f2, f1, BinOp.eval, hrB_6])
      (hbd _ (by omega))
  have ef5 : ExecWithin (B := .standard) w (.op (.store 18 13)) f4 f5 1 :=
    exec_store' 18 13 f4 (outBase + 2) (6 * totTriples) (by simp [f4]) (by simp [f4, f3, f2])
  have ef6 : ExecWithin (B := .standard) w (.op (.const 17 24)) f5 f6 1 :=
    ExecWithin.const hf24
  have ef7 : ExecWithin w (.op (.bin .mul 17 17 8)) f6 f7 1 :=
    exec_bin' .mul 17 17 8 f6 (24 * totTriples)
      (by simp [f6, f5, f4, f3, f2, f1, BinOp.eval, hrB_8]) (hbd _ (by omega))
  have ef8 : ExecWithin (B := .standard) w (.op (.const 18 2)) f7 f8 1 :=
    ExecWithin.const hf2
  have ef9 : ExecWithin w (.op (.bin .add 17 18 17)) f8 f9 1 :=
    exec_bin' .add 17 18 17 f8 (2 + 24 * totTriples) (by simp [f8, f7, BinOp.eval])
      (hbd _ (by omega))
  have ef10 : ExecWithin (B := .standard) w (.op (.store 6 17)) f9 f10 1 :=
    exec_store' 6 17 f9 outBase (2 + 24 * totTriples)
      (by simp [f9, f8, f7, f6, f5, f4, f3, f2, f1, hrB_6]) (by simp [f9])
  have ef11 : ExecWithin w (.op (.bin .add 19 7 18)) f10 y 1 :=
    exec_bin' .add 19 7 18 f10 (outBase + 3 + allWords.length + 2)
      (by simp [f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, BinOp.eval, hrB_7])
      (hbd _ (by rw [hall_len24]; omega))
  have eFin := ef1.seq (ef2.seq (ef3.seq (ef4.seq (ef5.seq (ef6.seq (ef7.seq (ef8.seq
    (ef9.seq (ef10.seq ef11)))))))))
  refine ⟨y, eFin.mono (by omega),
    by simp [y, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, hrB_6],
    by simp [y],
    by simp [y, f10],
    by simp only [y, f10, f9, f8, f7, f6, f5, Data.set_mem, Data.write_mem]
       rw [Function.update_of_ne (by omega), Function.update_self],
    fun a ha0 ha2 ↦ by
      simp only [y, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne ha0, Function.update_of_ne ha2]⟩

private lemma exec_deg3EmitSetupA {w k n baseTbl outBase : ℕ} (posAlpha : Bool)
    (hk_pos : 0 < k) (q0 : Data 26)
    (hq0_0 : q0.regs 0 = k * n) (hq0_2 : q0.regs 2 = baseTbl)
    (hq0_3 : q0.regs 3 = (k * n) ^ 3) (hq0_6 : q0.regs 6 = outBase)
    (hq0_10 : q0.regs 10 = 1) (hq0_11 : q0.regs 11 = 0)
    (hbase_lt : baseTbl ≤ outBase)
    (hq0_zero : ∀ a ≥ outBase, q0.mem a = 0)
    (hfit : Fits w (outBase + 3 + k + n)) :
    ∃ q9 : Data 26,
      ExecWithin w
        (.seq (.op (.const 17 k)) <|
         .seq (.op (.bin .div 4 0 17)) <|
         .seq (.op (.const 13 (if posAlpha then 1 else 0))) <|
         .seq (.op (.bin .add 17 6 10)) <|
         .seq (.op (.store 17 0)) <|
         .seq (.op (.const 17 3)) <|
         .seq (.op (.bin .add 7 6 17)) <|
         .seq (.op (.const 8 0)) <|
         .op (.const 9 0)) q0 q9 9 ∧
      q9.regs 0 = k * n ∧ q9.regs 2 = baseTbl ∧ q9.regs 3 = (k * n) ^ 3 ∧
      q9.regs 4 = n ∧ q9.regs 6 = outBase ∧ q9.regs 7 = outBase + 3 ∧
      q9.regs 8 = 0 ∧ q9.regs 9 = 0 ∧ q9.regs 10 = 1 ∧ q9.regs 11 = 0 ∧
      q9.regs 13 = (if posAlpha then 1 else 0) ∧
      (∀ a < outBase, q9.mem a = q0.mem a) ∧
      q9.mem (outBase + 1) = k * n ∧
      ∀ a ≥ outBase + 3, q9.mem a = 0 := by
  have hbd : ∀ v ≤ outBase + 3 + k + n, Fits w v := fun _ hv ↦ hfit.of_le hv
  let q1 := q0.set 17 k
  let q2 := q1.set 4 n
  let q3 := q2.set 13 (if posAlpha then 1 else 0)
  let q4 := q3.set 17 (outBase + 1)
  let q5 := q4.write (outBase + 1) (k * n)
  let q6 := q5.set 17 3
  let q7 := q6.set 7 (outBase + 3)
  let q8 := q7.set 8 0
  let q9 := q8.set 9 0
  have eq1 : ExecWithin (B := .standard) w (.op (.const 17 k)) q0 q1 1 :=
    ExecWithin.const (hbd k (by omega))
  have eq2 : ExecWithin w (.op (.bin .div 4 0 17)) q1 q2 1 :=
    exec_bin' .div 4 0 17 q1 n
      (by simp [q1, BinOp.eval, hq0_0, Nat.mul_div_cancel_left n hk_pos])
      (hbd n (by omega))
  have eq3 : ExecWithin (B := .standard) w
      (.op (.const 13 (if posAlpha then 1 else 0))) q2 q3 1 :=
    ExecWithin.const (by split_ifs <;> [exact hbd 1 (by omega); exact fits_zero w])
  have eq4 : ExecWithin w (.op (.bin .add 17 6 10)) q3 q4 1 :=
    exec_bin' .add 17 6 10 q3 (outBase + 1)
      (by simp [q3, q2, q1, BinOp.eval, hq0_6, hq0_10]) (hbd (outBase + 1) (by omega))
  have eq5 : ExecWithin (B := .standard) w (.op (.store 17 0)) q4 q5 1 :=
    exec_store' 17 0 q4 (outBase + 1) (k * n) (by simp [q4]) (by simp [q4, q3, q2, q1, hq0_0])
  have eq6 : ExecWithin (B := .standard) w (.op (.const 17 3)) q5 q6 1 :=
    ExecWithin.const (hbd 3 (by omega))
  have eq7 : ExecWithin w (.op (.bin .add 7 6 17)) q6 q7 1 :=
    exec_bin' .add 7 6 17 q6 (outBase + 3)
      (by simp [q6, q5, q4, q3, q2, q1, BinOp.eval, hq0_6]) (hbd (outBase + 3) (by omega))
  have eq8 : ExecWithin (B := .standard) w (.op (.const 8 0)) q7 q8 1 :=
    ExecWithin.const (fits_zero w)
  have eq9 : ExecWithin (B := .standard) w (.op (.const 9 0)) q8 q9 1 :=
    ExecWithin.const (fits_zero w)
  have eSetupA := eq1.seq (eq2.seq (eq3.seq (eq4.seq (eq5.seq (eq6.seq (eq7.seq (eq8.seq eq9)))))))
  refine ⟨q9, eSetupA.mono (by decide),
    by simp [q9, q8, q7, q6, q5, q4, q3, q2, q1, hq0_0],
    by simp [q9, q8, q7, q6, q5, q4, q3, q2, q1, hq0_2],
    by simp [q9, q8, q7, q6, q5, q4, q3, q2, q1, hq0_3],
    by simp [q9, q8, q7, q6, q5, q4, q3, q2],
    by simp [q9, q8, q7, q6, q5, q4, q3, q2, q1, hq0_6],
    by simp [q9, q8, q7],
    by simp [q9, q8],
    by simp [q9],
    by simp [q9, q8, q7, q6, q5, q4, q3, q2, q1, hq0_10],
    by simp [q9, q8, q7, q6, q5, q4, q3, q2, q1, hq0_11],
    by simp [q9, q8, q7, q6, q5, q4, q3],
    fun a ha ↦ by
      simp only [q9, q8, q7, q6, q5, q4, q3, q2, q1, Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by omega)],
    by simp [q9, q8, q7, q6, q5],
    fun a ha ↦ by
      have _ := hbase_lt
      simp only [q9, q8, q7, q6, q5, q4, q3, q2, q1, Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by omega)]
      exact hq0_zero a (by omega)⟩

private lemma finish_emit3_outputList (y rB : Data 26)
    (outBase hdr1 hdr2 : ℕ) (words out : List ℕ)
    (hout_eq : out = hdr1 :: hdr2 :: words)
    (hy_6 : y.regs 6 = outBase)
    (hy_19 : y.regs 19 = outBase + 3 + words.length + 2)
    (hy_m0 : y.mem outBase = 2 + words.length)
    (hy_m2 : y.mem (outBase + 2) = hdr2)
    (hy_other : ∀ a, a ≠ outBase → a ≠ outBase + 2 → y.mem a = rB.mem a)
    (hrB_m1 : rB.mem (outBase + 1) = hdr1)
    (hrB_words : ∀ (idx : ℕ) (hidx : idx < words.length),
      rB.mem (outBase + 3 + idx) = words[idx]'hidx)
    (hrB_zero : ∀ a ≥ outBase + 3 + words.length, rB.mem a = 0) :
    outputList y.mem (y.regs 6) = out ∧
    y.regs 6 + out.length + 1 ≤ y.regs 19 ∧
    ∀ a, y.regs 19 ≤ a → y.mem a = 0 := by
  refine ⟨?_, ?_, fun a ha ↦ ?_⟩
  · rw [hy_6, hout_eq]
    refine outputList_eq_iff.mpr ⟨?_, fun idx ↦ ?_⟩
    · rw [hy_m0, List.length_cons, List.length_cons]; omega
    · change y.mem (outBase + 1 + idx.val) = (hdr1 :: hdr2 :: words)[idx.val]
      rcases idx with ⟨i, hi⟩
      simp only [List.length_cons] at hi
      cases i with
      | zero =>
        rw [Nat.add_zero, List.getElem_cons_zero,
          hy_other (outBase + 1) (by omega) (by omega)]
        exact hrB_m1
      | succ i =>
        cases i with
        | zero =>
          rw [show outBase + 1 + 1 = outBase + 2 from by omega,
            List.getElem_cons_succ, List.getElem_cons_zero]
          exact hy_m2
        | succ t =>
          have ht : t < words.length := by omega
          rw [show outBase + 1 + (t + 2) = outBase + 3 + t from by omega,
            List.getElem_cons_succ, List.getElem_cons_succ,
            hy_other (outBase + 3 + t) (by omega) (by omega)]
          exact hrB_words t ht
  · rw [hy_6, hy_19, hout_eq]; simp; omega
  · rw [hy_19] at ha
    rw [hy_other a (by omega) (by omega)]
    exact hrB_zero a (by omega)

/-- Execution certificate for `deg3EmitCode`: transforms `encodePartiteHypergraph n G` (`1 ≤ n`,
`3 < k`) into `encodeCSPInstance (deg3TargetInstance φ G)` in `O((k * n)^3)` steps. -/
theorem exec_deg3EmitCode (φ : (Fin 3 → Bool) → Bool) {k n w : ℕ}
    (hk : 3 < k) (hn : 1 ≤ n) (G : PartiteHypergraph 3 k (Fin n))
    (hfit : Fits w (60 * (k * n + 3) ^ 3)) :
    let posAlpha := decide (0 < symAlpha φ)
    let needIntra := deg3NeedIntra φ
    let out := encodeCSPInstance (deg3TargetInstance φ G)
    ∃ y : Data 26,
      ExecWithin w (deg3EmitCode posAlpha needIntra k) (.init (encodePartiteHypergraph n G)) y
        (250 * ((k * n) ^ 3 + 1)) ∧
      outputList y.mem (y.regs 6) = out ∧
      y.regs 6 + out.length + 1 ≤ y.regs 19 ∧
      y.regs 19 ≤ 55 * ((k * n) ^ 3 + 1) ∧
      y.regs 19 ≤ 60 * (k * n + 3) ^ 3 ∧
      ∀ a, y.regs 19 ≤ a → y.mem a = 0 := by
  intro posAlpha needIntra out_let
  generalize hout_def : out_let = out
  dsimp only [out_let] at hout_def
  clear out_let
  let M_v := k * n
  have hMv : 0 < M_v := Nat.mul_pos (by omega) hn
  let H := toFinUniform G
  let m_in := H.edges.card
  have hm_in_le : m_in ≤ M_v ^ 3 := card_edges_le_pow H
  let baseTbl := 6 + 3 * m_in
  let outBase := baseTbl + M_v ^ 3 + 4
  have hk_le_Mv : k ≤ M_v := Nat.le_mul_of_pos_right k hn
  have hn_le_Mv : n ≤ M_v := Nat.le_mul_of_pos_left n (by omega)
  have hMv_le3 : M_v ≤ M_v ^ 3 := Nat.le_self_pow (by decide) M_v
  have hmax_le : 6 + 4 * M_v ^ 3 + 45 + 48 * M_v ^ 3 ≤ 60 * (M_v + 3) ^ 3 := by
    have : 27 ≤ (M_v + 3) ^ 3 := by
      calc 27 = 3 ^ 3 := by decide
        _ ≤ (M_v + 3) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have : M_v ^ 3 ≤ (M_v + 3) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have h19_bounds : ∀ totTriples ≤ 2 * M_v ^ 3,
      outBase + 3 + 24 * totTriples + 2 ≤ 55 * (M_v ^ 3 + 1) ∧
      outBase + 3 + 24 * totTriples + 2 ≤ 60 * (M_v + 3) ^ 3 := by
    intro totTriples htot
    refine ⟨by dsimp only [outBase, baseTbl]; omega, ?_⟩
    refine le_trans ?_ hmax_le
    dsimp only [outBase, baseTbl]
    omega
  have htime_arith : ((12 + 3 * 3 + (2 * 3 + 4) * 6) * (m_in + 1) + 3 + 20) +
      (9 + ((M_v ^ 3 * (75 + 2) + 2) + ((67 * M_v ^ 3 + 6) + 11))) ≤
      250 * (M_v ^ 3 + 1) := by
    omega
  have hbd : ∀ v ≤ 6 + 4 * M_v ^ 3 + 45 + 48 * M_v ^ 3, Fits w v :=
    fun _ hv ↦ hfit.of_le (hv.trans hmax_le)
  have hfit_stepA :
      Fits w (6 + 3 * (toFinUniform G).edges.card + (k * n) ^ 3 + 9 + 48 * (k * n) ^ 3) :=
    hbd _ (by change 6 + 3 * m_in + M_v ^ 3 + 9 + 48 * M_v ^ 3 ≤ _; omega)
  have hfit_stepB : Fits w (outBase + 39 + 48 * M_v ^ 3) :=
    hbd _ (by dsimp only [outBase, baseTbl]; omega)
  have hfit_fin_all : ∀ totTriples ≤ 2 * M_v ^ 3,
      Fits w (outBase + 5 + 24 * totTriples + 24) :=
    fun totTriples htot ↦ hbd _ (by dsimp only [outBase, baseTbl]; omega)
  have houtBase_le : outBase ≤ 4 * M_v ^ 3 + 10 := by
    dsimp only [outBase, baseTbl]; omega
  obtain ⟨q0, eq0, hq0_0, _, hq0_2, hq0_3, hq0_6, hq0_10, hq0_11, hq0_zero, hq0_adj⟩ :=
    exec_adjTableLoadCode (h := 3) (w := w) (by decide) hMv H
      (hbd (6 + 3 + 3 * m_in + M_v ^ 3 + 4) (by omega))
  obtain ⟨q9, eSetupA, hq9_0, hq9_2, hq9_3, hq9_4, hq9_6, hq9_7, hq9_8, hq9_9, hq9_10, hq9_11,
    hq9_13, hq9_pre, hq9_m1, hq9_zero⟩ :=
    exec_deg3EmitSetupA posAlpha (by omega) q0 hq0_0 hq0_2 hq0_3 hq0_6 hq0_10 hq0_11
      (by omega) (fun a ha ↦ hq0_zero a (by omega))
      (hbd (outBase + 3 + k + n) (by dsimp only [outBase, baseTbl]; omega))
  let prefA (c : ℕ) : List ℕ := (List.range c).filter (deg3PhaseAValid posAlpha hMv H)
  let wordsA (c : ℕ) : List ℕ :=
    (prefA c).flatMap fun code ↦
      deg3TripleWords φ ⟨code % M_v, Nat.mod_lt _ hMv⟩
        ⟨(code / M_v) % M_v, Nat.mod_lt _ hMv⟩
        ⟨(code / (M_v * M_v)) % M_v, Nat.mod_lt _ hMv⟩
  have hwordsA_len : ∀ c, (wordsA c).length = 24 * (prefA c).length := fun c ↦ by
    dsimp only [wordsA]
    rw [List.length_flatMap, List.map_congr_left (g := fun _ ↦ 24)
      (fun _ _ ↦ length_deg3TripleWords φ _ _ _),
      List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_comm]
  let PA (c : ℕ) (y : Data 26) : Prop :=
    c ≤ M_v ^ 3 ∧
    y.regs 0 = M_v ∧ y.regs 2 = baseTbl ∧
    y.regs 3 = M_v ^ 3 ∧ y.regs 4 = n ∧
    y.regs 6 = outBase ∧
    y.regs 7 = outBase + 3 + (wordsA c).length ∧
    y.regs 8 = (prefA c).length ∧
    y.regs 9 = c ∧ y.regs 10 = 1 ∧
    y.regs 11 = 0 ∧
    y.regs 13 = (if posAlpha then 1 else 0) ∧
    (∀ a < outBase, y.mem a = q0.mem a) ∧
    y.mem (outBase + 1) = M_v ∧
    (∀ (idx : ℕ) (hidx : idx < (wordsA c).length),
      y.mem (outBase + 3 + idx) = (wordsA c)[idx]'hidx) ∧
    ∀ a ≥ outBase + 3 + (wordsA c).length, y.mem a = 0
  have hPA_init : PA 0 q9 := by
    have hp0 : prefA 0 = [] := rfl
    have hw0 : wordsA 0 = [] := rfl
    exact ⟨Nat.zero_le _, hq9_0, hq9_2, hq9_3, hq9_4, hq9_6,
      by simpa [hw0] using hq9_7,
      by simpa [hp0] using hq9_8,
      hq9_9, hq9_10, hq9_11, hq9_13, hq9_pre, hq9_m1,
      fun _ hi ↦ by simp [hw0] at hi,
      fun a ha ↦ hq9_zero a (by simpa [hw0] using ha)⟩
  obtain ⟨rA, erA, hrA_PA, _⟩ := ExecWithin.loop_count PA
    (fun y hy ↦ hy.2.2.2.1)
    (exec_deg3PhaseAStep φ hk hn G q0 hq0_adj hfit_stepA)
    (by rw [hq9_9]; exact Nat.zero_le _) (hq9_9.symm ▸ hPA_init)
  rw [hq9_9, Nat.sub_zero] at erA
  obtain ⟨_, hrA_0, _, _, hrA_4, hrA_6, hrA_7, hrA_8, _, hrA_10, hrA_11, _, _, hrA_m1,
    hrA_words, hrA_zero⟩ := hrA_PA
  clear PA hPA_init hq9_0 hq9_2 hq9_3 hq9_4 hq9_6 hq9_7 hq9_8 hq9_9 hq9_10 hq9_11 hq9_13
    hq9_pre hq9_m1 hq9_zero hq0_0 hq0_2 hq0_3 hq0_6 hq0_10 hq0_11 hq0_zero hq0_adj
  let cntA := (prefA (M_v ^ 3)).length
  have hcntA_le : cntA ≤ M_v ^ 3 := (List.length_filter_le _ _).trans (by simp)
  have hwordsA_eq : wordsA (M_v ^ 3) =
      ((hypergraphSymConstraints φ (targetGraph φ G)).flatMap fun c ↦
        c.predIdx.val :: List.ofFn (fun j : Fin (([ConstraintPred.mk 3 φ])[c.predIdx]).arity ↦
          (c.vars j).val)) ∧
      (hypergraphSymConstraints φ (targetGraph φ G)).length = 6 * cntA := by
    let S_tgt := (toFinUniform (targetGraph φ G)).edges.image
      fun e ↦ listBaseCode M_v (edgeSortedList e)
    have hprefA_sort : prefA (M_v ^ 3) = S_tgt.sort (· ≤ ·) := by
      have hfilt_eq : (List.range (M_v ^ 3)).filter (deg3PhaseAValid posAlpha hMv H) =
          (List.range (M_v ^ 3)).filter (· ∈ S_tgt) :=
        List.filter_congr fun c hc ↦ by
          have hc_lt : c < M_v ^ 3 := List.mem_range.mp hc
          have hiff := mem_targetGraph_codes_iff φ hn hk G hc_lt
          by_cases hm : c ∈ S_tgt
          · rw [decide_eq_true hm, hiff.mp hm]
          · rw [decide_eq_false hm]; exact Bool.eq_false_iff.mpr fun h ↦ hm (hiff.mpr h)
      dsimp only [prefA]
      rw [hfilt_eq]
      refine (sort_le_eq_filter_range S_tgt fun x hx ↦ ?_).symm
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hx
      have hlen_e : (edgeSortedList e').length = 3 :=
        (length_edgeSortedList e').trans ((toFinUniform (targetGraph φ G)).edge_card e' he')
      conv => rhs; rw [← hlen_e]
      exact listBaseCode_lt_pow hMv fun v hv ↦ mem_edgeSortedList_lt e' hv
    rw [hypergraphSymConstraints_eq, dite_eq_left hMv]
    refine ⟨?_, ?_⟩
    · dsimp only [wordsA]
      rw [hprefA_sort]
      have hfm_comp : ∀ (L : List ℕ)
          (f : ℕ → List (CSPConstraint [ConstraintPred.mk 3 φ] M_v))
          (g : CSPConstraint [ConstraintPred.mk 3 φ] M_v → List ℕ),
          (L.flatMap f).flatMap g = L.flatMap (fun x ↦ (f x).flatMap g) := by
        intro L f g
        induction L with
        | nil => rfl
        | cons x xs ih => simp [List.flatMap_cons, List.flatMap_append, ih]
      rw [hfm_comp]
      refine List.flatMap_congr fun c _ ↦ ?_
      simp only [Nat.div_div_eq_div_mul]; rfl
    · rw [List.length_flatMap]
      have h6 : ∀ u₀ u₁ u₂ : Fin M_v, (symTripleConstraints φ u₀ u₁ u₂).length = 6 :=
        fun _ _ _ ↦ rfl
      have hcnt_eq : S_tgt.card = cntA := by
        rw [← Finset.length_sort (· ≤ ·), ← hprefA_sort]
      simpa only [h6, List.map_const', List.sum_replicate, Finset.length_sort, smul_eq_mul,
        Nat.mul_comm] using congrArg (6 * ·) hcnt_eq
  let allWords : List ℕ := wordsA (M_v ^ 3) ++
    (if needIntra then
      (intraPartSymConstraints φ k n).flatMap fun c ↦
        c.predIdx.val :: List.ofFn (fun j : Fin (([ConstraintPred.mk 3 φ])[c.predIdx]).arity ↦
          (c.vars j).val)
     else [])
  have hemitB : ∃ (rB : Data 26) (totTriples : ℕ),
      ExecWithin w
        (if needIntra then
          .seq (.op (.bin .mul 5 0 4)) <|
          .seq (.op (.bin .mul 5 5 0)) <|
          .seq (.op (.const 9 0)) <|
          .loop (.lt 9 5) deg3PhaseBBodyCode
         else .op (.copy 0 0))
        rA rB (67 * M_v ^ 3 + 6) ∧
      totTriples ≤ 2 * M_v ^ 3 ∧
      allWords.length = 24 * totTriples ∧
      ((deg3TargetInstance φ G).constraints).length = 6 * totTriples ∧
      rB.regs 6 = outBase ∧
      rB.regs 7 = outBase + 3 + allWords.length ∧
      rB.regs 8 = totTriples ∧
      rB.mem (outBase + 1) = M_v ∧
      (∀ (idx : ℕ) (hidx : idx < allWords.length),
        rB.mem (outBase + 3 + idx) = allWords[idx]'hidx) ∧
      ∀ a ≥ outBase + 3 + allWords.length, rB.mem a = 0 := by
    cases hni : needIntra
    · simp only [Bool.false_eq_true, ↓reduceIte]
      let rB := rA.set 0 (rA.regs 0)
      have hall_eq : allWords = wordsA (M_v ^ 3) := by simp [allWords, hni]
      have hcon_len : (deg3TargetInstance φ G).constraints.length = 6 * cntA := by
        rw [(constraints_deg3TargetInstance_eq φ G).2]
        have hni_f : deg3NeedIntra φ = false := hni
        simp only [hni_f, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        exact hwordsA_eq.2
      refine ⟨rB, cntA, (ExecWithin.copy (B := .standard)).mono (Nat.le_add_left 1 _),
        le_trans hcntA_le (Nat.le_mul_of_pos_left _ (by decide)),
        by rw [hall_eq, hwordsA_len],
        hcon_len,
        by simp [rB, hrA_6],
        by simp [rB, hall_eq, hrA_7],
        by simp [rB, hrA_8, cntA],
        by simp [rB, hrA_m1],
        fun idx hidx ↦ by
          simp only [rB, Data.set_mem]; simp only [hall_eq] at hidx ⊢; exact hrA_words idx hidx,
        fun a ha ↦ by
          simp only [rB, Data.set_mem]; simp only [hall_eq] at ha; exact hrA_zero a ha⟩
    · simp only [↓reduceIte]
      let limB := M_v * n * M_v
      have hlim_le : limB ≤ M_v ^ 3 := by
        dsimp only [limB, M_v]
        have hn_le : n ≤ k * n := Nat.le_mul_of_pos_left n (by omega)
        calc (k * n) * n * (k * n) ≤ (k * n) * (k * n) * (k * n) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn_le)
          _ = (k * n) ^ 3 := by ring
      let b1 := rA.set 5 (M_v * n)
      let b2 := b1.set 5 limB
      let b3 := b2.set 9 0
      have eb1 : ExecWithin w (.op (.bin .mul 5 0 4)) rA b1 1 :=
        exec_bin' .mul 5 0 4 rA (M_v * n) (by simp [BinOp.eval, hrA_0, hrA_4])
          (hfit_stepB.of_le (le_trans (Nat.le_mul_of_pos_right _ hMv)
            (le_trans hlim_le (le_trans (Nat.le_mul_of_pos_left (M_v ^ 3) (by decide : 0 < 48))
              (Nat.le_add_left _ _)))))
      have eb2 : ExecWithin w (.op (.bin .mul 5 5 0)) b1 b2 1 :=
        exec_bin' .mul 5 5 0 b1 limB (by simp [b1, BinOp.eval, hrA_0, limB])
          (hfit_stepB.of_le (le_trans hlim_le
            (le_trans (Nat.le_mul_of_pos_left (M_v ^ 3) (by decide : 0 < 48))
              (Nat.le_add_left _ _))))
      have eb3 : ExecWithin (B := .standard) w (.op (.const 9 0)) b2 b3 1 :=
        ExecWithin.const (fits_zero w)
      let prefB (q : ℕ) : List ℕ := (List.range q).filter (deg3PhaseBValid hn hMv)
      let wordsB (q : ℕ) : List ℕ :=
        wordsA (M_v ^ 3) ++ ((prefB q).map (deg3PhaseBTriple hn hMv)).flatMap
          (fun t ↦ deg3TripleWords φ t.1 t.2.1 t.2.2)
      let PB (q : ℕ) (y : Data 26) : Prop :=
        q ≤ limB ∧
        y.regs 0 = M_v ∧ y.regs 4 = n ∧
        y.regs 5 = limB ∧ y.regs 6 = outBase ∧
        y.regs 7 = outBase + 3 + (wordsB q).length ∧
        y.regs 8 = cntA + (prefB q).length ∧
        y.regs 9 = q ∧ y.regs 10 = 1 ∧
        y.regs 11 = 0 ∧
        (∀ a < outBase, y.mem a = rA.mem a) ∧
        y.mem (outBase + 1) = M_v ∧
        (∀ (idx : ℕ) (hidx : idx < (wordsB q).length),
          y.mem (outBase + 3 + idx) = (wordsB q)[idx]'hidx) ∧
        ∀ a ≥ outBase + 3 + (wordsB q).length, y.mem a = 0
      have hPB_init : PB 0 b3 := by
        have hp0 : prefB 0 = [] := rfl
        have hw0 : wordsB 0 = wordsA (M_v ^ 3) := by simp [wordsB, hp0]
        refine ⟨Nat.zero_le _,
          by simp [b3, b2, b1, hrA_0],
          by simp [b3, b2, b1, hrA_4],
          by simp [b3, b2],
          by simp [b3, b2, b1, hrA_6],
          by simp [b3, b2, b1, hw0, hrA_7],
          by simp [b3, b2, b1, hp0, hrA_8, cntA],
          by simp [b3],
          by simp [b3, b2, b1, hrA_10],
          by simp [b3, b2, b1, hrA_11],
          fun _ _ ↦ rfl,
          hrA_m1,
          fun idx hidx ↦ by simp only [hw0] at hidx ⊢; exact hrA_words idx hidx,
          fun a ha ↦ by simp only [hw0] at ha; exact hrA_zero a ha⟩
      have hb3_9 : b3.regs 9 = 0 := by simp [b3]
      obtain ⟨rB, erB, hrB_PB, _⟩ := ExecWithin.loop_count PB
        (fun y hy ↦ hy.2.2.2.1)
        (exec_deg3PhaseBStep φ hk hn (wordsA (M_v ^ 3)) cntA outBase rA
          (hwordsA_len (M_v ^ 3)) hcntA_le
          (by dsimp only [M_v] at houtBase_le; omega)
          (hbd _ (by dsimp only [M_v]; omega)))
        (by rw [hb3_9]; exact Nat.zero_le _) (hb3_9.symm ▸ hPB_init)
      obtain ⟨_, _, _, _, hrB_6, hrB_7, hrB_8, _, _, _, _, hrB_m1, hrB_words, hrB_zero⟩ := hrB_PB
      clear PB hPB_init
      let cntB := (prefB limB).length
      have hcntB_le : cntB ≤ M_v ^ 3 :=
        ((List.length_filter_le _ _).trans (by simp)).trans hlim_le
      have hall_eq : allWords = wordsB limB := by
        dsimp only [allWords, wordsB]
        rw [ite_eq_left (by simp [hni]), intraPartSymConstraints_words_eq φ hn hMv]
      have hintra_len6 : 4 * (intraPartSymConstraints φ k n).length = 24 * cntB := by
        have hfl4 : ((intraPartSymConstraints φ k n).flatMap fun c ↦
            c.predIdx.val :: List.ofFn
              (fun j : Fin (([ConstraintPred.mk 3 φ])[c.predIdx]).arity ↦
                (c.vars j).val)).length = 4 * (intraPartSymConstraints φ k n).length := by
          rw [List.length_flatMap,
            List.map_congr_left (g := fun _ ↦ 4) (fun c _ ↦ by
              rcases c with ⟨⟨idx, hidx⟩, _⟩
              have h0 : idx = 0 := Nat.lt_one_iff.mp hidx
              subst h0; rfl),
            List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_comm]
        have hrhs24 : ((((List.range limB).filter (deg3PhaseBValid hn hMv)).map
            (deg3PhaseBTriple hn hMv)).flatMap
            (fun t ↦ deg3TripleWords φ t.1 t.2.1 t.2.2)).length = 24 * cntB := by
          rw [List.length_flatMap, List.map_congr_left (g := fun _ ↦ 24)
            (fun _ _ ↦ length_deg3TripleWords φ _ _ _),
            List.map_const', List.sum_replicate, List.length_map, smul_eq_mul, Nat.mul_comm]
        rw [← hfl4, intraPartSymConstraints_words_eq φ hn hMv]; exact hrhs24
      have hcon_len : (deg3TargetInstance φ G).constraints.length = 6 * (cntA + cntB) := by
        have hc_eq := (constraints_deg3TargetInstance_eq φ G).2
        have hni_t : deg3NeedIntra φ = true := hni
        have hlen_eq : (deg3TargetInstance φ G).constraints.length =
            (hypergraphSymConstraints φ (targetGraph φ G) ++
              intraPartSymConstraints φ k n).length :=
          (congrArg List.length hc_eq).trans
            (congrArg (fun l ↦ (hypergraphSymConstraints φ (targetGraph φ G) ++ l).length)
              (ite_eq_left (by simp [hni_t])))
        rw [hlen_eq, List.length_append, hwordsA_eq.2]
        have hdiv4 : (intraPartSymConstraints φ k n).length = 6 * cntB :=
          Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) (by rw [hintra_len6]; ring)
        rw [hdiv4, Nat.mul_add]
      have hall_len24 : allWords.length = 24 * (cntA + cntB) := by
        rw [hall_eq]; dsimp only [wordsB]
        rw [List.length_append, hwordsA_len, List.length_flatMap,
          List.map_congr_left (g := fun _ ↦ 24) (fun _ _ ↦ length_deg3TripleWords φ _ _ _),
          List.map_const', List.sum_replicate, List.length_map, smul_eq_mul]
        dsimp only [cntA, cntB]; ring
      have htimeB : 1 + (1 + (1 + ((limB - b3.regs 9) * (65 + 2) + 2))) ≤ 67 * M_v ^ 3 + 6 := by
        rw [hb3_9, Nat.sub_zero]
        have h67 := Nat.mul_le_mul_left 67 hlim_le
        calc 1 + (1 + (1 + (limB * (65 + 2) + 2))) = 67 * limB + 5 := by ring
          _ ≤ 67 * M_v ^ 3 + 6 := Nat.add_le_add h67 (by decide)
      have eTotB := eb1.seq (eb2.seq (eb3.seq erB))
      have hcnt_sum : cntA + cntB ≤ 2 * M_v ^ 3 := by
        calc cntA + cntB ≤ M_v ^ 3 + M_v ^ 3 := Nat.add_le_add hcntA_le hcntB_le
          _ = 2 * M_v ^ 3 := (two_mul _).symm
      refine ⟨rB, cntA + cntB, eTotB.mono htimeB,
        hcnt_sum, hall_len24, hcon_len, hrB_6,
        by rwa [hall_eq], hrB_8, hrB_m1,
        fun idx hidx ↦ by simp only [hall_eq] at hidx ⊢; exact hrB_words idx hidx,
        fun a ha ↦ by simp only [hall_eq] at ha; exact hrB_zero a ha⟩
  obtain ⟨rB, totTriples, ePhaseB, htot_le, hall_len24, hcon_len, hrB_6, hrB_7, hrB_8, hrB_m1,
    hrB_words, hrB_zero⟩ := hemitB
  obtain ⟨y, eFin, hy_6, hy_19, hy_m0, hy_m2, hy_mem_other⟩ :=
    exec_deg3EmitFinish allWords rB hall_len24 hrB_6 hrB_7 hrB_8
      (hfit_fin_all totTriples htot_le)
  have eAll : ExecWithin w (deg3EmitCode posAlpha needIntra k)
      (.init (encodePartiteHypergraph n G)) y (250 * (M_v ^ 3 + 1)) := by
    refine (eq0.seq (eSetupA.seq (erA.seq (ePhaseB.seq eFin)))).mono ?_
    have hfac : Nat.factorial 3 = 6 := rfl
    rw [hfac]
    exact htime_arith
  clear eq0 eSetupA erA ePhaseB eFin
  have hout_eq : out = M_v :: (6 * totTriples) :: allWords := by
    rw [← hout_def, encodeCSPInstance_eq]
    simp only [List.cons_append, List.nil_append]
    have hc_eq := (constraints_deg3TargetInstance_eq φ G).2
    have hflat_eq : ((deg3TargetInstance φ G).constraints.flatMap fun c ↦
        c.predIdx.val :: List.ofFn fun j ↦ (c.vars j).val) = allWords := by
      have h_rhs : ((hypergraphSymConstraints φ (targetGraph φ G) ++
          if deg3NeedIntra φ = true then intraPartSymConstraints φ k n else []).flatMap
            fun c : CSPConstraint [ConstraintPred.mk 3 φ] (k * n) ↦
              c.predIdx.val :: List.ofFn fun j ↦ (c.vars j).val) = allWords := by
        rw [List.flatMap_append, ← hwordsA_eq.1]
        dsimp only [allWords, needIntra]
        by_cases hb : deg3NeedIntra φ = true <;> simp [hb]
      exact (congrArg (List.flatMap fun c : CSPConstraint [ConstraintPred.mk 3 φ] (k * n) ↦
        c.predIdx.val :: List.ofFn fun j ↦ (c.vars j).val) hc_eq).trans h_rhs
    exact congrArg₂ List.cons rfl (congrArg₂ List.cons hcon_len hflat_eq)
  have hfin_out := finish_emit3_outputList y rB outBase M_v (6 * totTriples) allWords out
    hout_eq hy_6 hy_19 (by rwa [hall_len24]) hy_m2 hy_mem_other hrB_m1 hrB_words hrB_zero
  have hb19 := h19_bounds totTriples htot_le
  refine ⟨y, eAll, hfin_out.1, hfin_out.2.1, ?_, ?_, hfin_out.2.2⟩
  · rw [hy_19, hall_len24]; exact hb19.1
  · rw [hy_19, hall_len24]; exact hb19.2

end Papers.arxiv_2505_17314

end
