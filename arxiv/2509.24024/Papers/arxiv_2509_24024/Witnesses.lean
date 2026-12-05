module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony W. Lin, Pablo Barcelo, "The Role of
   Logic and Automata in Understanding Transformers", arXiv:2509.24024,
   https://arxiv.org/abs/2509.24024. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24024.AHATCircuits
public import Papers.arxiv_2509_24024.AHATCounting
public import Papers.arxiv_2509_24024.KtHashAndSMAT
public import Papers.arxiv_2509_24024.MaskingAndSMAT
public import Papers.arxiv_2509_24024.NoPEAHAT
public import Papers.arxiv_2509_24024.NoPEUndecidability
public import Papers.arxiv_2509_24024.Straubing
public import Papers.arxiv_2509_24024.UHATCircuits
public import Papers.arxiv_2509_24024.UHATDecidability
public import Papers.arxiv_2509_24024.UHATLeftDisproof
public import Papers.arxiv_2509_24024.UHATLogic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Computability.DFA
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-Vacuity Witnesses for `arXiv:2509.24024`

This module constructs unconditional, concrete, non-degenerate joint witnesses on non-trivial
alphabets (`Bool`, `Fin 2`, `Fin 3`) demonstrating that every transformer class, logic fragment,
complexity class, decidable/undecidable encoding, and disproof hypothesis formalized in
`Papers.arxiv_2509_24024` is inhabited by non-trivial languages (each with explicit accepted and
rejected words):

- `witness_palindrome`: `palindromeLang Bool` in `UHAT[PE]` and `AC0` (Thm 1, Cor 2).
- `witness_lastNonOneZero`: `lastNonOneZeroLang` over `Fin 3` in `FO`, `StarFree`, `FO[Mon]`,
  rightmost masked NoPE-UHAT, and `UHAT[PE]`, yet outside leftmost masked UHAT with finite-image
  PEs (Thm 2 and its Case-1 disproof).
- `witness_containsTrue_ratMaskedNoPE_UHAT`: concrete 1-layer `RatMaskedNoPE_UHAT Bool 1 1` and
  its equivalent DFA witnessing Cor 3.
- `witness_majority`: `majorityLang` in `K_t[#]`, `CountingLTL[Mon]`, masked NoPE-AHAT,
  `PLAHAT[PE]`, `SMAT`, and `TC0`, outside `UHAT[PE]` (Prop 1, Thm 1, Thm 3, Thm 4, Prop 3).
- `witness_parity_regular_TC0`: `parityLang` regular and in `ModPastDefinable`, `MixedAHAT[PE]`,
  `TC0`, outside `UHAT[PE]` (joint hypothesis witness for Cor 4).
- `witness_quadCount`: the paper's quadratic Parikh language
  `L_2 = { w ∈ Bool* | |w|_false^2 ≤ |w|_true }` (`main.tex:691-693`) in `NoPE-AHAT[U]`,
  `NoPE-AHAT`, `NoPE-SMAT`, and `SMAT` (Thm 5, Prop 2, Prop 4).
- `witness_equalCount_ratNoPE_AHAT`: concrete `RatNoPE_AHAT` compiled via `compileSparsePolyToNoPE`
  for `x_0 - x_1 = 0` over `Fin 2` witnessing Cor 5.
-/

public section

namespace Papers.arxiv_2509_24024

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.WordMSO PiecewiseLinear

/-! ### Witness 1: Palindrome in `UHAT[PE]` and `AC0` (Thm 1, Cor 2) -/

/-- Non-degenerate joint witness for `InUHAT_PE` and `AC0` via `palindromeLang Bool`. -/
theorem witness_palindrome :
    InUHAT_PE (palindromeLang Bool) ∧
    palindromeLang Bool ∈ AC0 ∧
    [true, false, true] ∈ palindromeLang Bool ∧
    [true, false] ∉ palindromeLang Bool := by
  refine ⟨palindrome_mem_uhat_PE, uhat_PE_subset_AC0 palindrome_mem_uhat_PE, ?_, ?_⟩
  · change [true, false, true] = [true, false, true].reverse
    rfl
  · intro h
    change [true, false] = [false, true] at h
    cases h

/-! ### Witness 2: `lastNonOneZeroLang` over `Fin 3` (Thm 2 & Case-1 disproof) -/

/-- Non-degenerate joint witness over `Fin 3` separating rightmost from leftmost masked UHAT
and jointly inhabiting `FODefinable`, `IsStarFree`, `FOMonDefinable`,
`InRightMaskedNoPE_UHAT`, `InRightMaskedUHAT_FinitePE`, and `InUHAT_PE`. -/
theorem witness_lastNonOneZero :
    FODefinable lastNonOneZeroLang ∧
    Cslib.Language.IsStarFree lastNonOneZeroLang ∧
    FOMonDefinable lastNonOneZeroLang ∧
    InRightMaskedNoPE_UHAT lastNonOneZeroLang ∧
    InRightMaskedUHAT_FinitePE lastNonOneZeroLang ∧
    InUHAT_PE lastNonOneZeroLang ∧
    ¬ InLeftMaskedNoPE_UHAT lastNonOneZeroLang ∧
    ¬ InLeftMaskedUHAT_FinitePE lastNonOneZeroLang ∧
    [(0 : Fin 3), 1] ∈ lastNonOneZeroLang ∧
    [(2 : Fin 3), 1] ∉ lastNonOneZeroLang := by
  refine ⟨lastNonOneZeroLang_foDefinable,
    lastNonOneZeroLang_isStarFree,
    lastNonOneZeroLang_foMonDefinable,
    foDefinable_imp_rightMaskedNoPE_UHAT lastNonOneZeroLang_foDefinable,
    foMon_subset_rightMaskedUHAT_finitePE lastNonOneZeroLang_foMonDefinable,
    foMon_subset_uhat_PE lastNonOneZeroLang_foMonDefinable,
    not_lastNonOneZeroLang_mem_leftMaskedNoPE_UHAT,
    not_lastNonOneZeroLang_mem_leftMaskedUHAT_finitePE, ?_, ?_⟩
  · refine ⟨⟨0, by decide⟩, by decide, ?_⟩
    intro j hj
    fin_cases j <;> simp_all
  · rintro ⟨i, hi, htail⟩
    fin_cases i
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)

/-! ### Witness 3: Concrete 1-layer `RatMaskedNoPE_UHAT` and DFA (Cor 3) -/

/-- Concrete 1-layer rational strict-future-masked NoPE-UHAT over `Bool` recognizing
`{ w : List Bool | true ∈ w }`. -/
@[expose]
def containsTrueRatUHAT : RatMaskedNoPE_UHAT Bool 1 1 where
  tokenEm := fun tok _ =>
    match tok with
    | some true => 1
    | some false => 0
    | none => 0
  layers := RatLayerStack.snoc (RatLayerStack.nil 1)
    { A := RatPiecewiseLinear.affine (RatPiecewiseLinear.id 1) (fun _ _ => 0) (fun _ => 1)
      B := RatPiecewiseLinear.id 1
      C := RatPiecewiseLinear.affine (RatPiecewiseLinear.id 2)
        (fun _ k => if k.val = 1 then 1 else 0) (fun _ => 0) }
  acceptVec := fun _ => 1

/-- Exact language characterization of `containsTrueRatUHAT` under rightmost UHAT: it accepts a
Boolean word `w` iff `true ∈ w`. -/
theorem containsTrueRatUHAT_accepts (w : List Bool) :
    w ∈ containsTrueRatUHAT.toTransformer.accepts uhaRight ↔ true ∈ w := by
  have hin : ∀ i : Fin (w.length + 1),
      containsTrueRatUHAT.toTransformer.inputSeq w i 0 =
        if h : i.val < w.length then if w[i.val]'h = true then 1 else 0 else 0 := by
    intro i
    simp only [containsTrueRatUHAT, RatMaskedNoPE_UHAT.toTransformer_tokenEm,
      RatMaskedNoPE_UHAT.toTransformer_noPE, Transformer.inputSeq_eq_add,
      noPE_eq_zero, Pi.zero_apply, add_zero, castVec_eq]
    split_ifs with h1 h2
    · simp [h2]
    · have hf : w[i.val]'h1 = false := by cases hw : w[i.val]'h1 <;> simp_all
      simp [hf]
    · simp
  set x := containsTrueRatUHAT.toTransformer.inputSeq w
  have hsc :
      containsTrueRatUHAT.layers.toLayerStack.eval uhaRight x (Fin.last w.length) 0 =
      ∑ j : Fin w.length,
        uhaRight (fun k : Fin w.length => x k.castSucc 0) j * x j.castSucc 0 := by
    simp only [containsTrueRatUHAT, RatLayerStack.toLayerStack_snoc, RatLayerStack.toLayerStack_nil,
      LayerStack.eval_snoc, LayerStack.eval_nil, AttentionLayer.eval_futureMasked,
      RatAttentionLayer.toAttentionLayer_A, RatAttentionLayer.toAttentionLayer_B,
      RatAttentionLayer.toAttentionLayer_C, RatPiecewiseLinear.toPiecewiseLinear_affine,
      RatPiecewiseLinear.toPiecewiseLinear_id, PiecewiseLinear.eval_affine, PiecewiseLinear.eval_id,
      AttentionLayer.score_eq_dot, dot_eq_sum, Fin.sum_univ_one, Fin.sum_univ_two, Fin.val_zero,
      Fin.val_one, zero_ne_one, ↓reduceIte, Rat.cast_zero, Rat.cast_one, zero_mul, one_mul,
      zero_add, add_zero, appendVec]
    rw [show (1 : Fin (1 + 1)) = Fin.natAdd 1 0 from rfl, Fin.addCases_right]
    rfl
  have hdot : dot containsTrueRatUHAT.toTransformer.acceptVec
      (containsTrueRatUHAT.toTransformer.eval uhaRight w (Fin.last w.length)) =
      ∑ j : Fin w.length,
        uhaRight (fun k : Fin w.length => x k.castSucc 0) j * x j.castSucc 0 := by
    simp only [dot_eq_sum, Fin.sum_univ_one, Transformer.eval_eq_layers]
    have h1 : containsTrueRatUHAT.toTransformer.acceptVec 0 = 1 := by
      simp [containsTrueRatUHAT, RatMaskedNoPE_UHAT.toTransformer_acceptVec, castVec_eq]
    rw [h1, one_mul]
    exact hsc
  change 0 < dot containsTrueRatUHAT.toTransformer.acceptVec
    (containsTrueRatUHAT.toTransformer.eval uhaRight w (Fin.last w.length)) ↔ true ∈ w
  rw [hdot]
  by_cases hlen : w.length = 0
  · have hw : w = [] := List.eq_nil_of_length_eq_zero hlen
    subst hw
    simp
  · let f : Fin w.length → ℝ := fun k => x k.castSucc 0
    have hf_val : ∀ k : Fin w.length, f k = if w[k] = true then 1 else 0 := fun k => by
      simpa [f, k.isLt] using hin k.castSucc
    obtain ⟨jStar, ⟨hjMax, hjStrict⟩, _⟩ :=
      existsUnique_rightmost_max (Nat.pos_of_ne_zero hlen) f
    have hsum_eq : (∑ j : Fin w.length, uhaRight f j * f j) = f jStar := by
      have h := congrFun (sum_uhaRight_smul f (fun j (_ : Fin 1) => f j) jStar hjMax hjStrict) 0
      simpa [smul_eq_mul, Finset.sum_apply] using h
    change 0 < (∑ j : Fin w.length, uhaRight f j * f j) ↔ true ∈ w
    rw [hsum_eq]
    constructor
    · intro hpos
      rw [hf_val] at hpos
      split_ifs at hpos with htr
      · exact htr ▸ List.getElem_mem jStar.isLt
      · linarith
    · intro hmem
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
      have hf1 : f ⟨idx, hidx⟩ = 1 := by rw [hf_val]; simp [hget]
      have hge : 1 ≤ f jStar := hf1 ▸ hjMax ⟨idx, hidx⟩
      linarith

/-- Non-degenerate joint witness for Corollary 3 (`RatMaskedNoPE_UHAT`, `toDFA`, and
`accepts_toDFA`). -/
theorem witness_containsTrue_ratMaskedNoPE_UHAT :
    [false, true] ∈ (containsTrueRatUHAT.toDFA true).accepts ∧
    [false, false] ∉ (containsTrueRatUHAT.toDFA true).accepts ∧
    containsTrueRatUHAT.toTransformer.layers.AllMode .futureMasked ∧
    containsTrueRatUHAT.toTransformer.pe = noPE 1 := by
  have heq := containsTrueRatUHAT.accepts_toDFA true
  have h1 : [false, true] ∈ containsTrueRatUHAT.toTransformer.accepts uhaRight :=
    (containsTrueRatUHAT_accepts [false, true]).mpr (by simp)
  have h2 : [false, false] ∉ containsTrueRatUHAT.toTransformer.accepts uhaRight := by
    rw [containsTrueRatUHAT_accepts]; decide
  refine ⟨?_, ?_, containsTrueRatUHAT.toTransformer_allFutureMasked,
    containsTrueRatUHAT.toTransformer_noPE⟩
  · simpa [heq] using h1
  · simpa [heq] using h2

/-! ### Witness 4: `majorityLang` across `K_t[#]`, `AHAT`, `SMAT`, `TC0` -/

private lemma card_filter_getElem_eq (w : List Bool) (b : Bool) :
    (Finset.univ.filter (fun i : Fin w.length => w[i] = b)).card = w.count b := by
  induction w with
  | nil => simp
  | cons a t ih =>
    simp only [List.count_cons, beq_iff_eq]
    change (Finset.univ.filter (fun i : Fin (t.length + 1) => (a :: t)[i] = b)).card = _
    rw [Fin.card_filter_univ_succ]
    simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ]
    simp only [Fin.getElem_fin] at ih
    split_ifs <;> omega

private lemma leftCount_letter_bool (w : List Bool) (b : Bool) :
    (CountingTerm.leftCount (.letter b)).eval w (Fin.last w.length) = (w.count b : ℤ) := by
  classical
  simp only [CountingTerm.eval_leftCount]
  norm_cast
  rw [← card_filter_getElem_eq w b]
  refine Finset.card_bij (fun j hj => ⟨j.val, by
      have h := (Finset.mem_filter.mp hj).2.1
      change j.val < w.length at h; exact h⟩) ?_ ?_ ?_
  · intro j hj
    have h := (Finset.mem_filter.mp hj).2
    simp only [CountingFormula.eval_letter] at h
    rcases h.2 with ⟨hlt, hget⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hget⟩
  · intro j₁ _ j₂ _ h
    exact Fin.ext (congrArg (Fin.val (n := w.length)) h)
  · intro i hi
    have hget := (Finset.mem_filter.mp hi).2
    refine ⟨i.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_last i, ?_⟩,
      Fin.ext rfl⟩
    exact ⟨i.isLt, hget⟩

/-- `majorityLang` is definable in `K_t[#]` (`KtHashDefinable`). -/
theorem majorityLang_ktHashDefinable : KtHashDefinable majorityLang := by
  refine ⟨CountingFormula.le (.leftCount (.letter false)) (.leftCount (.letter true)),
    ⟨trivial, trivial⟩, ?_⟩
  ext w
  change (CountingTerm.leftCount (.letter false)).eval w (Fin.last w.length) ≤
    (CountingTerm.leftCount (.letter true)).eval w (Fin.last w.length) ↔
    w.count false ≤ w.count true
  rw [leftCount_letter_bool w false, leftCount_letter_bool w true]
  exact Int.ofNat_le

/-- Non-degenerate joint witness for `KtHashDefinable`, `CountingLTLMonDefinable`,
`InMaskedNoPE_AHAT`, `InMixedAHAT_PE`, `InPLAHAT_PE`, `InSMAT`, `TC0`, and separation from
`InUHAT_PE` via `majorityLang`. -/
theorem witness_majority :
    KtHashDefinable majorityLang ∧
    CountingLTLMonDefinable majorityLang ∧
    InMaskedNoPE_AHAT majorityLang ∧
    InMixedAHAT_PE majorityLang ∧
    InPLAHAT_PE majorityLang ∧
    InSMAT majorityLang ∧
    majorityLang ∈ TC0 ∧
    ¬ InUHAT_PE majorityLang ∧
    [true, false, true] ∈ majorityLang ∧
    [true, false, false] ∉ majorityLang := by
  have hkt := majorityLang_ktHashDefinable
  have hcltl : CountingLTLMonDefinable majorityLang := by
    obtain ⟨φ, _, hφ⟩ := hkt; exact ⟨φ, hφ⟩
  have hmasked : InMaskedNoPE_AHAT majorityLang := ktHash_subset_maskedNoPE_AHAT hkt
  have hmixed : InMixedAHAT_PE majorityLang := countingLTLMon_subset_mixedAHAT_PE hcltl
  have hpl : InPLAHAT_PE majorityLang := mixedAHAT_PE_subset_plAHAT_PE hmixed
  have hsmat : InSMAT majorityLang := ktHash_subset_smat hkt
  have htc0 : majorityLang ∈ TC0 := inMixedAHAT_PE_subset_TC0 hmixed
  refine ⟨hkt, hcltl, hmasked, hmixed, hpl, hsmat, htc0, majority_notMem_uhat_PE, ?_, ?_⟩
  · change [true, false, true].count false ≤ [true, false, true].count true; decide
  · change ¬ ([true, false, false].count false ≤ [true, false, false].count true); decide

/-! ### Witness 5: Regular language in `TC0 \ UHAT[PE]` (`parityLang`, Cor 4 hypotheses) -/

/-- `parityLang` is regular (accepted by a 2-state parity DFA). -/
theorem parityLang_isRegular : parityLang.IsRegular := by
  refine ⟨Bool, inferInstance,
    { step := fun s b => xor s b, start := false, accept := {false} }, ?_⟩
  ext w
  have heval : ∀ (u : List Bool) (s : Bool),
      ({ step := fun s b => xor s b, start := false, accept := {false} } : DFA Bool Bool).evalFrom
        s u = xor s (decide (u.count true % 2 = 1)) := by
    intro u
    induction u with
    | nil => intro s; simp [DFA.evalFrom]
    | cons a t ih =>
      intro s
      rw [DFA.evalFrom_cons, ih]
      simp only [List.count_cons, beq_iff_eq]
      cases s <;> cases a <;> by_cases h : t.count true % 2 = 1 <;>
        simp [h, show (t.count true + 1) % 2 = 1 ↔ ¬ t.count true % 2 = 1 by omega]
  change ({ step := fun s b => xor s b, start := false, accept := {false} } : DFA Bool Bool).eval w
    = false ↔ w.count true % 2 = 0
  rw [DFA.eval, heval w false, Bool.false_xor]
  simp only [decide_eq_false_iff_not]
  omega

/-- `parityLang` is definable in `ModPastDefinable`. -/
theorem parityLang_modPastDefinable : PastLTLMod.ModPastDefinable parityLang := by
  let φ : PastLTLMod Bool :=
    PastLTLMod.or
      (PastLTLMod.and (.letter true) (.modCount 2 1 (.letter true)))
      (PastLTLMod.and (PastLTLMod.not (.letter true)) (.modCount 2 0 (.letter true)))
  refine ⟨true, φ, ?_, ?_⟩
  · exact PastLTLMod.isModValid_or
      (PastLTLMod.isModValid_and (PastLTLMod.isModValid_letter _)
        (PastLTLMod.isModValid_modCount (by omega) (PastLTLMod.isModValid_letter _)))
      (PastLTLMod.isModValid_and (PastLTLMod.isModValid_not (PastLTLMod.isModValid_letter _))
        (PastLTLMod.isModValid_modCount (by omega) (PastLTLMod.isModValid_letter _)))
  · ext w
    change (if h : w.length = 0 then true = true
      else PastLTLMod.eval w φ ⟨w.length - 1, by omega⟩) ↔ w.count true % 2 = 0
    by_cases h0 : w.length = 0
    · have hw : w = [] := List.eq_nil_of_length_eq_zero h0
      subst hw; simp
    · simp only [h0, ↓reduceDIte, φ, PastLTLMod.eval_or, PastLTLMod.eval_and,
        PastLTLMod.eval_not]
      set last : Fin w.length := ⟨w.length - 1, by omega⟩
      have hsplit : w.count true =
          (Finset.univ.filter (fun j : Fin w.length => j < last ∧ w[j] = true)).card +
            if w[last] = true then 1 else 0 := by
        rw [← card_filter_getElem_eq w true]
        have hunion : Finset.univ.filter (fun j : Fin w.length => w[j] = true) =
            Finset.univ.filter (fun j : Fin w.length => j < last ∧ w[j] = true) ∪
              if w[last] = true then {last} else ∅ := by
          ext j
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hj : j = last
          · subst hj
            split_ifs with htr <;> simp [htr]
          · have hlt : j < last := by
              have : j.val ≠ w.length - 1 := fun h => hj (Fin.ext h)
              change j.val < w.length - 1; omega
            split_ifs <;> simp [hlt, hj]
        have hdisj : Disjoint
            (Finset.univ.filter (fun j : Fin w.length => j < last ∧ w[j] = true))
            (if w[last] = true then {last} else ∅) := by
          split_ifs
          · simp
          · exact Finset.disjoint_empty_right _
        rw [hunion, Finset.card_union_of_disjoint hdisj]
        split_ifs <;> simp
      rw [hsplit]
      set c := (Finset.univ.filter (fun j : Fin w.length => j < last ∧ w[j] = true)).card
      have hmod : ∀ r : ℕ, PastLTLMod.eval w (.modCount 2 r (.letter true)) last ↔ c % 2 = r % 2 :=
        fun r => by
          have hcard : (by classical exact (Finset.univ.filter
              (fun j : Fin w.length => j < last ∧ PastLTLMod.eval w (.letter true) j)).card) =
              c := by
            classical
            refine Finset.card_bij (fun j _ => j) ?_ (fun _ _ _ _ h => h) ?_
            · intro j hj
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
            · intro j hj
              refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩,
                rfl⟩
          change (by classical exact (Finset.univ.filter
              (fun j : Fin w.length => j < last ∧ PastLTLMod.eval w (.letter true) j)).card) % 2 =
            r % 2 ↔ c % 2 = r % 2
          rw [hcard]
      have hlet : PastLTLMod.eval w (.letter true) last ↔ w[last] = true := Iff.rfl
      rw [hlet, hmod 1, hmod 0]
      cases htr : w[last] <;> simp; omega

/-- Non-degenerate joint witness for Corollary 4's hypotheses (`IsRegular` and `∈ TC0`) via
`parityLang`, which is regular, in `TC0`, and outside `UHAT[PE]`. -/
theorem witness_parity_regular_TC0 :
    parityLang.IsRegular ∧
    PastLTLMod.ModPastDefinable parityLang ∧
    InMixedAHAT_PE parityLang ∧
    parityLang ∈ TC0 ∧
    ¬ InUHAT_PE parityLang ∧
    [true, true] ∈ parityLang ∧
    [true] ∉ parityLang := by
  have hmod := parityLang_modPastDefinable
  have hmix := modPastDefinable_subset_mixedAHAT_PE hmod
  refine ⟨parityLang_isRegular, hmod, hmix, inMixedAHAT_PE_subset_TC0 hmix,
    parity_notMem_uhat_PE, ?_, ?_⟩
  · change [true, true].count true % 2 = 0; decide
  · change ¬ ([true].count true % 2 = 0); decide

/-! ### Witness 6: Paper's quadratic Parikh language `L_2` (Thm 5, Prop 2, Prop 4) -/

/-- The paper's concrete non-context-free semialgebraic language
`L_2 = { w ∈ Bool* | |w|_false^2 ≤ |w|_true }` (`main.tex:691-693`). -/
@[expose]
def quadCountLang : Language Bool :=
  { w | (w.count false) ^ 2 ≤ w.count true }

/-- Non-degenerate joint witness for Theorem 5, Proposition 2, and Proposition 4 via
`quadCountLang`. -/
theorem witness_quadCount :
    IsPermutationInvariant quadCountLang ∧
    HasSemialgebraicParikh quadCountLang ∧
    InNoPE_AHAT_U quadCountLang ∧
    InNoPE_AHAT quadCountLang ∧
    InNoPE_SMAT quadCountLang ∧
    InSMAT quadCountLang ∧
    [true, true, true, true, false, false] ∈ quadCountLang ∧
    [true, false, false] ∉ quadCountLang := by
  have hperm : IsPermutationInvariant quadCountLang := by
    intro w₁ w₂ hp
    change (w₁.count false) ^ 2 ≤ w₁.count true ↔ (w₂.count false) ^ 2 ≤ w₂.count true
    rw [hp.count_eq false, hp.count_eq true]
  have hsa : HasSemialgebraicParikh quadCountLang := by
    let p : MvPolynomial Bool ℝ := MvPolynomial.X true - MvPolynomial.X false ^ 2
    refine ⟨{ x : Bool → ℝ | 0 ≤ MvPolynomial.eval x p },
      TauCeti.isSemialgebraic_eval_nonneg p, fun v => ?_⟩
    constructor
    · rintro ⟨w, hw, rfl⟩
      change 0 ≤ MvPolynomial.eval (fun a => (parikh w a : ℝ)) p
      simp only [p, map_sub, map_pow, MvPolynomial.eval_X, parikh_eq_count, sub_nonneg]
      exact_mod_cast hw
    · intro hv
      change 0 ≤ MvPolynomial.eval (fun a => (v a : ℝ)) p at hv
      simp only [p, map_sub, map_pow, MvPolynomial.eval_X, sub_nonneg] at hv
      obtain ⟨w, hw⟩ := exists_word_parikh v
      refine ⟨w, ?_, hw⟩
      change (w.count false) ^ 2 ≤ w.count true
      have hf : w.count false = v false := congrFun hw false
      have ht : w.count true = v true := congrFun hw true
      rw [hf, ht]
      exact_mod_cast hv
  refine ⟨hperm, hsa,
    permInv_and_semialgebraic_subset_nope_ahatU hperm hsa,
    permInv_and_semialgebraic_subset_nope_ahat hperm hsa,
    permInv_and_semialgebraic_subset_nope_smat hperm hsa,
    permInv_and_semialgebraic_subset_smat hperm hsa, ?_, ?_⟩
  · change ([true, true, true, true, false, false].count false) ^ 2 ≤
      [true, true, true, true, false, false].count true
    decide
  · change ¬ (([true, false, false].count false) ^ 2 ≤ [true, false, false].count true)
    decide

/-! ### Witness 7: Concrete `RatNoPE_AHAT` and Proposition 1 disproof instance (Cor 5, Prop 1) -/

/-- Sparse polynomial `x_0 - x_1` over `Fin 2`. -/
@[expose]
def equalCountPoly : SparsePoly :=
  [((false, 1), [0]), ((true, 1), [1])]

/-- Non-degenerate witness for `RatNoPE_AHAT` and `compileSparsePolyToNoPE_accepts` (Cor 5):
the compiled rational uniform NoPE-AHAT for `x_0 - x_1 = 0` accepts `[0, 1]`, rejects `[0, 0]`,
and has all uniform attention layers. -/
theorem witness_equalCount_ratNoPE_AHAT :
    (([(0 : Fin 2), (1 : Fin 2)] : List (Fin 2)) ∈
      (compileSparsePolyToNoPE 2 equalCountPoly).toTransformer.accepts aha) ∧
    (([(0 : Fin 2), (0 : Fin 2)] : List (Fin 2)) ∉
      (compileSparsePolyToNoPE 2 equalCountPoly).toTransformer.accepts aha) ∧
    (compileSparsePolyToNoPE 2 equalCountPoly).toTransformer.layers.AllUniform ∧
    ((compileSparsePolyToNoPE 2 equalCountPoly).toTransformer.accepts aha).Nonempty := by
  have hlt : allVarsLt 2 equalCountPoly := by
    intro t ht
    simp only [equalCountPoly, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> intro v hv <;> simp at hv <;> omega
  have h1 := compileSparsePolyToNoPE_accepts hlt ([(0 : Fin 2), (1 : Fin 2)] : List (Fin 2))
  have h2 := compileSparsePolyToNoPE_accepts hlt ([(0 : Fin 2), (0 : Fin 2)] : List (Fin 2))
  have hacc : ([(0 : Fin 2), (1 : Fin 2)] : List (Fin 2)) ∈
      (compileSparsePolyToNoPE 2 equalCountPoly).toTransformer.accepts aha := by
    rw [h1.1]
    simp [equalCountPoly, evalSparse_eq_sum, evalMonom_cons, evalMonom_nil,
      IntCoeff.toInt_false, IntCoeff.toInt_true, parikh_eq_count]
  have hrej : ([(0 : Fin 2), (0 : Fin 2)] : List (Fin 2)) ∉
      (compileSparsePolyToNoPE 2 equalCountPoly).toTransformer.accepts aha := by
    rw [h2.1]
    simp [equalCountPoly, evalSparse_eq_sum, evalMonom_cons, evalMonom_nil,
      IntCoeff.toInt_false, IntCoeff.toInt_true, parikh_eq_count]
  exact ⟨hacc, hrej, h1.2, ⟨([(0 : Fin 2), (1 : Fin 2)] : List (Fin 2)), hacc⟩⟩

/-- Concrete non-vacuous instantiation of the Proposition 1 bilinear-masking impossibility
(`not_exists_bilinear_prefix_argmax`) at query/key dimension `r = 2` and sequence length `N = 5`. -/
theorem witness_bilinear_prefix_argmax_impossibility :
    ¬ ∃ (q k : Fin 5 → Fin 2 → ℝ) (m : Fin 5 → ℝ),
      ∀ i : Fin 5, 0 < i.val →
        (∀ j : Fin 5, j < i → dot (q i) (k j) = m i) ∧
        (∀ j : Fin 5, i ≤ j → dot (q i) (k j) < m i) :=
  not_exists_bilinear_prefix_argmax (r := 2) (N := 5) (by omega)

end Papers.arxiv_2509_24024
