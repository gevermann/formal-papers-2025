module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Nicol, Markus Frohme, "Deconstructing
   Subset Construction -- Reducing While Determinizing", arXiv:2505.10319,
   https://arxiv.org/abs/2505.10319. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.NA.Reverse
public import Papers.arxiv_2505_10319.CCLSRegistry

/-!
# Brzozowski-OTF Integration, Adaptive Threshold, and Modular NFAs

This module formalizes the remaining mathematical claims from Sections 1, 3.3, and 5 of Nicol and
Frohme, *"Deconstructing Subset Construction -- Reducing While Determinizing"* (`arXiv:2505.10319`,
`main.tex:135-137, 364, 505-545, 628-631`):

- **Brzozowski's Theorem & `BRZ-OTF(-S)`** (`main.tex:135-137, 364, 505-527`): proves
  `brzozowski_isMinimal` — for ANY reachable finite total DFA `D₁` accepting `L.reverse`, reversing
  `D₁` and taking the reachable subset-construction DFA yields a canonical minimal DFA accepting
  `L` without any minimization step in the second phase. Instantiates all 8 benchmark
  configurations from Table 1 (`SC`, `SC-S`, `OTF`, `OTF-S`, `BRZ`, `BRZ-S`, `BRZ-OTF`,
  `BRZ-OTF-S`).
- **Adaptive Minimization Threshold** (`main.tex:536-545`): defines `AdaptiveThresholdState`,
  `adaptiveThresholdUpdate`, and `adaptiveThreshold : ThresholdPred α` with initial value `5000`,
  floor `5000`, and maximum increase `5000`, proving bounds, monotonicity in `s_new` vs. `s_old`,
  and preservation of `5000 ≤ threshold ∧ 0 < prevSize` (preventing division by zero).
- **Modular Tabakov–Vardi NFA Structure** (`main.tex:628-631`): defines `IsModularNFA` for the
  `k`-class cyclic modular partition `C_i = {q | q % k = i}` and proves the multi-step modular
  invariance theorem `IsModularNFA.mtr_mod`.

## Main definitions

- `Papers.arxiv_2505_10319.brzozowskiPhase2`
- `Papers.arxiv_2505_10319.AdaptiveThresholdState`,
  `Papers.arxiv_2505_10319.adaptiveThresholdInit`,
  `Papers.arxiv_2505_10319.adaptiveThresholdUpdate`,
  `Papers.arxiv_2505_10319.adaptiveThreshold`
- `Papers.arxiv_2505_10319.IsModularNFA`

## Main results

- `Papers.arxiv_2505_10319.brzozowski_isMinimal`
- `Papers.arxiv_2505_10319.brz_classic_isMinimal`,
  `Papers.arxiv_2505_10319.brz_otf_isMinimal`,
  `Papers.arxiv_2505_10319.brz_ccl_isMinimal`,
  `Papers.arxiv_2505_10319.brz_ccls_isMinimal`,
  `Papers.arxiv_2505_10319.brz_sc_s_isMinimal`,
  `Papers.arxiv_2505_10319.sc_canonize_isMinimal`,
  `Papers.arxiv_2505_10319.sc_s_canonize_isMinimal`
- `Papers.arxiv_2505_10319.adaptiveThresholdUpdate_ge_floor`,
  `Papers.arxiv_2505_10319.adaptiveThresholdUpdate_le_cap`,
  `Papers.arxiv_2505_10319.adaptiveThresholdUpdate_mono_inc`,
  `Papers.arxiv_2505_10319.adaptiveThresholdUpdate_mono_dec`,
  `Papers.arxiv_2505_10319.adaptiveThreshold_preserves_inv`
- `Papers.arxiv_2505_10319.IsModularNFA.mtr_mod`,
  `Papers.arxiv_2505_10319.IsModularNFA.setImage_mod`
-/

public section

namespace Papers.arxiv_2505_10319

open Cslib Cslib.Automata Cslib.Automata.Acceptor Cslib.LTS

section Brzozowski

/-- Second phase of Brzozowski's canonization algorithm (`main.tex:135-137, 511-512`):
reverses a total DFA `D₁` (viewed as an NFA) and runs classic reachable subset construction
without any minimization step. -/
@[expose]
def brzozowskiPhase2 {S₁ α : Type*} (D₁ : DA.FinAcc S₁ α) :=
  reachableDA D₁.toNAFinAcc.reverse.toDAFinAcc

private lemma mem_toDAFinAcc_reverse_mtr {S₁ α : Type*} (D₁ : DA.FinAcc S₁ α)
    (Q : Set S₁) (w : List α) (s : S₁) :
    s ∈ D₁.toNAFinAcc.reverse.toDAFinAcc.mtr Q w ↔
      ∃ t ∈ Q, D₁.mtr s w.reverse = t := by
  induction w generalizing Q with
  | nil =>
    simp only [FLTS.mtr, List.foldl_nil, List.reverse_nil]
    exact ⟨fun h ↦ ⟨s, h, rfl⟩, fun ⟨t, ht, hEq⟩ ↦ hEq ▸ ht⟩
  | cons a xs ih =>
    change s ∈ D₁.toNAFinAcc.reverse.toDAFinAcc.mtr
      (D₁.toNAFinAcc.reverse.setImage Q a) xs ↔ _
    rw [ih (D₁.toNAFinAcc.reverse.setImage Q a)]
    constructor
    · rintro ⟨t, ht, hmtr⟩
      rcases LTS.mem_setImage.mp ht with ⟨u, huQ, hut⟩
      refine ⟨u, huQ, ?_⟩
      change D₁.tr t a = u at hut
      rw [List.reverse_cons, FLTS.mtr_concat_eq, hmtr]
      exact hut
    · rintro ⟨u, huQ, hmtr⟩
      rw [List.reverse_cons, FLTS.mtr_concat_eq] at hmtr
      refine ⟨D₁.mtr s xs.reverse, ?_, rfl⟩
      exact LTS.mem_setImage.mpr ⟨u, huQ, hmtr⟩

private lemma toNAFinAcc_language_eq_da {S₁ α : Type*} (D₁ : DA.FinAcc S₁ α) :
    language D₁.toNAFinAcc = language D₁ := by
  ext w
  simp only [Acceptor.mem_language, Acceptor.Accepts]
  change (∃ s ∈ ({D₁.start} : Set S₁), ∃ t ∈ D₁.accept, D₁.toLTS.MTr s w t) ↔
    D₁.mtr D₁.start w ∈ D₁.accept
  simp only [Set.mem_singleton_iff, exists_eq_left, FLTS.toLTS_mtr]
  exact ⟨fun ⟨t, ht, hEq⟩ ↦ hEq ▸ ht, fun h ↦ ⟨D₁.mtr D₁.start w, h, rfl⟩⟩

private lemma toDAFinAcc_mtr_of_mtr {α : Type*} (D : PartialDFA α)
    (hwf : D.WellFormed) (htot : D.states ⊆ D.explored)
    {q : {s : ℕ // s ∈ D.states}} {w : List α} {r : ℕ}
    (hmtr : D.toNAFinAcc.MTr q.val w r) :
    ((D.toDAFinAcc hwf htot).mtr q w).val = r := by
  induction w generalizing q with
  | nil => exact LTS.MTr.nil_eq D.toNAFinAcc.toLTS hmtr
  | cons i xs ih =>
    rcases LTS.MTr.cons_iff.mp hmtr with ⟨s, htr, hrest⟩
    change q.val ∈ D.states ∧ D.trans q.val i = some s at htr
    have hsmem : s ∈ D.states := hwf.trans_closed q.val htr.1 i s htr.2
    have hstep : (D.toDAFinAcc hwf htot).tr q i = ⟨s, hsmem⟩ :=
      Subtype.ext (PartialDFA.toDAFinAcc_tr_eq D hwf htot q i htr.2)
    change ((D.toDAFinAcc hwf htot).mtr ((D.toDAFinAcc hwf htot).tr q i) xs).val = r
    rw [hstep]
    exact ih hrest

private lemma mem_language_reverse_iff {α : Type*} (L : Language α) (w : List α) :
    w ∈ L.reverse ↔ w.reverse ∈ L :=
  Iff.rfl

/-- **Brzozowski's Theorem (general form)** (`main.tex:135-137, 364, 510-513`):
for ANY reachable finite total DFA `D₁` accepting `L.reverse` (for instance, the output of plain
subset construction, `SC-S`, `OTF`, or `OTF-S` on `A.reverse`, with or without minimization),
`brzozowskiPhase2 D₁` is a canonical minimal DFA accepting `L`. -/
theorem brzozowski_isMinimal {S₁ α : Type} [Finite S₁] (D₁ : DA.FinAcc S₁ α)
    (hreach : ∀ s : S₁, ∃ u : List α, D₁.mtr D₁.start u = s)
    {L : Language α} (hlang : language D₁ = L.reverse) :
    (brzozowskiPhase2 D₁).IsMinimalAutomaton L := by
  let M₂ := D₁.toNAFinAcc.reverse.toDAFinAcc
  have hL₂ : language (brzozowskiPhase2 D₁) = L := by
    change language (reachableDA M₂) = L
    rw [reachableDA_language_eq, NA.FinAcc.toDAFinAcc_language_eq, NA.FinAcc.reverse_language_eq,
      toNAFinAcc_language_eq_da, hlang]
    ext w
    simp only [mem_language_reverse_iff, List.reverse_reverse]
  refine ⟨hL₂, ?_⟩
  have hge : Nat.card L.NerodeQuotient ≤
      Nat.card {Q : Set S₁ // ∃ w : List α, M₂.mtr M₂.start w = Q} := by
    have hmin := Language.dfa_num_state_min (M := brzozowskiPhase2 D₁)
    rwa [hL₂] at hmin
  have hle : Nat.card {Q : Set S₁ // ∃ w : List α, M₂.mtr M₂.start w = Q} ≤
      Nat.card L.NerodeQuotient := by
    have hreg : L.IsRegular := by
      let hfin : Fintype {Q : Set S₁ // ∃ w : List α, M₂.mtr M₂.start w = Q} := Fintype.ofFinite _
      refine ⟨{Q : Set S₁ // ∃ w : List α, M₂.mtr M₂.start w = Q}, hfin,
        { step := (brzozowskiPhase2 D₁).tr
          start := (brzozowskiPhase2 D₁).start
          accept := (brzozowskiPhase2 D₁).accept }, ?_⟩
      have hfold : ∀ (s : {Q : Set S₁ // ∃ w : List α, M₂.mtr M₂.start w = Q}) (w : List α),
          List.foldl (brzozowskiPhase2 D₁).tr s w = (brzozowskiPhase2 D₁).mtr s w := fun _ _ ↦ rfl
      ext w
      change List.foldl (brzozowskiPhase2 D₁).tr (brzozowskiPhase2 D₁).start w ∈
        (brzozowskiPhase2 D₁).accept ↔ w ∈ L
      rw [hfold, ← hL₂]
      rfl
    have hfin_ner : Finite L.NerodeQuotient := Language.IsRegular.finite_nerodeQuotient hreg
    let φ : {Q : Set S₁ // ∃ w : List α, M₂.mtr M₂.start w = Q} → L.NerodeQuotient :=
      fun q ↦ ⟦Classical.choose q.prop⟧
    refine Nat.card_le_card_of_injective φ ?_
    rintro ⟨Q₁, h₁⟩ ⟨Q₂, h₂⟩ hφ
    apply Subtype.ext
    dsimp only
    let w₁ := Classical.choose h₁
    let w₂ := Classical.choose h₂
    have hw₁ : M₂.mtr M₂.start w₁ = Q₁ := Classical.choose_spec h₁
    have hw₂ : M₂.mtr M₂.start w₂ = Q₂ := Classical.choose_spec h₂
    have hner : (L.NerodeCongruence).r w₁ w₂ := Quotient.exact hφ
    have hmem_char : ∀ (w : List α) (s : S₁) (u : List α),
        D₁.mtr D₁.start u = s →
        (s ∈ M₂.mtr M₂.start w ↔ w ++ u.reverse ∈ L) := by
      intro w s u hu
      rw [mem_toDAFinAcc_reverse_mtr]
      have hstart : D₁.toNAFinAcc.reverse.start = D₁.accept := NA.FinAcc.reverse_start _
      change (∃ t ∈ D₁.toNAFinAcc.reverse.start, D₁.mtr s w.reverse = t) ↔ _
      rw [hstart]
      have hsimp : (∃ t ∈ D₁.accept, D₁.mtr s w.reverse = t) ↔ D₁.mtr s w.reverse ∈ D₁.accept :=
        ⟨fun ⟨t, ht, hEq⟩ ↦ hEq ▸ ht, fun h ↦ ⟨_, h, rfl⟩⟩
      rw [hsimp]
      have hcat : D₁.mtr s w.reverse = D₁.mtr D₁.start (u ++ w.reverse) := by
        simp only [FLTS.mtr, List.foldl_append]
        rw [← hu]
        rfl
      rw [hcat]
      have hacc : D₁.mtr D₁.start (u ++ w.reverse) ∈ D₁.accept ↔
          u ++ w.reverse ∈ language D₁ := Iff.rfl
      rw [hacc, hlang, mem_language_reverse_iff, List.reverse_append, List.reverse_reverse]
    ext s
    obtain ⟨u, hu⟩ := hreach s
    rw [← hw₁, ← hw₂, hmem_char w₁ s u hu, hmem_char w₂ s u hu]
    exact hner u.reverse
  exact Nat.le_antisymm hle hge

/-- **Classic Brzozowski (`BRZ`) Canonization Theorem** (`main.tex:135-137, 510-511`, Table 1):
reversing `A`, taking the reachable subset-construction DFA, and running `brzozowskiPhase2` yields
a canonical minimal DFA accepting `language A`. -/
theorem brz_classic_isMinimal {S α : Type} [Finite S] (A : NA.FinAcc S α) :
    (brzozowskiPhase2 (reachableDA A.reverse.toDAFinAcc)).IsMinimalAutomaton (language A) := by
  refine brzozowski_isMinimal (reachableDA A.reverse.toDAFinAcc)
    (reachableDA_all_reachable _) ?_
  rw [reachableDA_language_eq, NA.FinAcc.toDAFinAcc_language_eq, NA.FinAcc.reverse_language_eq]

/-- **General `BRZ-OTF` Canonization Theorem** (`main.tex:364, 510-513`, Table 1):
running OTF (Algorithm 1) with ANY `RegistryBindingPreserving` registry `reg` and ANY threshold
predicate `thresh` on `A.reverse` (phase 1, without final minimization), followed by
`brzozowskiPhase2` (phase 2, plain reachable subset construction with no minimization), yields a
canonical minimal DFA accepting `language A`. -/
theorem brz_otf_isMinimal {S α : Type} [Fintype S] [DecidableEq S] [Fintype α]
    (A : NA.FinAcc S α) (reg : EquivalenceRegistry S) (thresh : ThresholdPred α)
    (hbp : RegistryBindingPreserving A.reverse reg) (alphabet : List α)
    (hα : ∀ i : α, i ∈ alphabet) :
    let D₁ := (otfRun A.reverse reg thresh alphabet).dfa
    ∃ (hwf : D₁.WellFormed) (htot : D₁.states ⊆ D₁.explored),
      (brzozowskiPhase2 (D₁.toDAFinAcc hwf htot)).IsMinimalAutomaton (language A) := by
  obtain ⟨_, _, hwf, htot, hreach, hlang⟩ :=
    otfRun_terminates_and_correct A.reverse reg thresh hbp alphabet hα
  refine ⟨hwf, htot, brzozowski_isMinimal _ ?_ ?_⟩
  · intro q
    obtain ⟨w, hw⟩ := hreach q.val q.prop
    refine ⟨w, Subtype.ext ?_⟩
    exact toDAFinAcc_mtr_of_mtr _ hwf htot hw
  · rw [hlang, NA.FinAcc.reverse_language_eq]

/-- **Table 1 — `SC` Canonization** (`main.tex:507, 522`): classic subset construction via OTF with
`hashRegistryNoOp` and `neverThreshold`, followed by final minimization, yields a canonical
minimal DFA accepting `language A`. -/
theorem sc_canonize_isMinimal {S α : Type} [Fintype S] [DecidableEq S] [Fintype α]
    (A : NA.FinAcc S α) (alphabet : List α) (hα : ∀ i : α, i ∈ alphabet) :
    let D := (otfRun A (hashRegistryNoOp S) (neverThreshold α) alphabet).dfa
    ∃ (hwf' : (D.minimize).1.WellFormed)
      (htot' : (D.minimize).1.states ⊆ (D.minimize).1.explored),
      ((D.minimize).1.toDAFinAcc hwf' htot').IsMinimalAutomaton (language A) := by
  obtain ⟨hd, _, _⟩ := otfRun_hashRegistryNoOp_eq A alphabet
  dsimp only
  rw [hd]
  exact otfCanonize_isMinimal A (hashRegistry S) (neverThreshold α) (hashRegistrySpec A)
    alphabet hα

/-- **Table 1 — `SC-S` Canonization** (`main.tex:507-509, 524`): subset construction with
simulation pruning and saturation (`cclsRegistry pre` + `neverThreshold`, zero intermediate
minimizations) followed by final minimization yields a canonical minimal DFA. -/
theorem sc_s_canonize_isMinimal {S α : Type} [Fintype S] [DecidableEq S] [Fintype α]
    {A : NA.FinAcc S α} {pre : S → S → Prop} [DecidableRel pre]
    (hpo : IsSimPartialOrder A pre) (alphabet : List α) (hα : ∀ i : α, i ∈ alphabet) :
    let D := (otfRun A (cclsRegistry pre) (neverThreshold α) alphabet).dfa
    ∃ (hwf' : (D.minimize).1.WellFormed)
      (htot' : (D.minimize).1.states ⊆ (D.minimize).1.explored),
      ((D.minimize).1.toDAFinAcc hwf' htot').IsMinimalAutomaton (language A) :=
  otf_ccls_canonize_isMinimal hpo (neverThreshold α) alphabet hα

/-- **Table 1 — `BRZ-S` Canonization** (`main.tex:510-512, 525`): `SC-S` (`cclsRegistry pre` +
`neverThreshold`) on `A.reverse`, followed by `brzozowskiPhase2`, yields a canonical minimal
DFA. -/
theorem brz_sc_s_isMinimal {S α : Type} [Fintype S] [DecidableEq S] [Fintype α]
    {A : NA.FinAcc S α} {pre : S → S → Prop} [DecidableRel pre]
    (hpo : IsSimPartialOrder A.reverse pre) (alphabet : List α) (hα : ∀ i : α, i ∈ alphabet) :
    let D₁ := (otfRun A.reverse (cclsRegistry pre) (neverThreshold α) alphabet).dfa
    ∃ (hwf : D₁.WellFormed) (htot : D₁.states ⊆ D₁.explored),
      (brzozowskiPhase2 (D₁.toDAFinAcc hwf htot)).IsMinimalAutomaton (language A) :=
  brz_otf_isMinimal A (cclsRegistry pre) (neverThreshold α) (cclsRegistrySpec hpo) alphabet hα

/-- **Table 1 — `BRZ-OTF` (`OTF-BRZ`) Canonization** (`main.tex:513, 523`): OTF-CCL on
`A.reverse` with any threshold predicate, followed by `brzozowskiPhase2`, yields a canonical
minimal DFA. -/
theorem brz_ccl_isMinimal {S α : Type} [Fintype S] [DecidableEq S] [Fintype α]
    (A : NA.FinAcc S α) (thresh : ThresholdPred α) (alphabet : List α)
    (hα : ∀ i : α, i ∈ alphabet) :
    let D₁ := (otfRun A.reverse (cclRegistry S) thresh alphabet).dfa
    ∃ (hwf : D₁.WellFormed) (htot : D₁.states ⊆ D₁.explored),
      (brzozowskiPhase2 (D₁.toDAFinAcc hwf htot)).IsMinimalAutomaton (language A) :=
  brz_otf_isMinimal A (cclRegistry S) thresh (cclRegistrySpec A.reverse) alphabet hα

/-- **Table 1 — `BRZ-OTF-S` (`OTF-BRZ-S`) Canonization** (`main.tex:513, 525`): OTF-CCLS on
`A.reverse` with any threshold predicate, followed by `brzozowskiPhase2`, yields a canonical
minimal DFA. -/
theorem brz_ccls_isMinimal {S α : Type} [Fintype S] [DecidableEq S] [Fintype α]
    {A : NA.FinAcc S α} {pre : S → S → Prop} [DecidableRel pre]
    (hpo : IsSimPartialOrder A.reverse pre) (thresh : ThresholdPred α) (alphabet : List α)
    (hα : ∀ i : α, i ∈ alphabet) :
    let D₁ := (otfRun A.reverse (cclsRegistry pre) thresh alphabet).dfa
    ∃ (hwf : D₁.WellFormed) (htot : D₁.states ⊆ D₁.explored),
      (brzozowskiPhase2 (D₁.toDAFinAcc hwf htot)).IsMinimalAutomaton (language A) :=
  brz_otf_isMinimal A (cclsRegistry pre) thresh (cclsRegistrySpec hpo) alphabet hα

end Brzozowski

section AdaptiveThreshold

/-- Internal state of the adaptive minimization threshold (`main.tex:536-545`):
current trigger interval `threshold`, previous minimized DFA size `prevSize`, and invocation
`counter` since the last minimization. -/
@[ext]
structure AdaptiveThresholdState where
  /-- Current minimization interval `t` (initialized to `5000`). -/
  threshold : ℕ
  /-- Size `s_old` of the previously minimized DFA (initialized to `5000`). -/
  prevSize : ℕ
  /-- Number of `threshold` calls elapsed since the last minimization. -/
  counter : ℕ

/-- Initial adaptive threshold state: `t = 5000`, `s_old = 5000`, `counter = 0`
(`main.tex:537, 541`). -/
@[expose]
def adaptiveThresholdInit : AdaptiveThresholdState where
  threshold := 5000
  prevSize := 5000
  counter := 0

/-- Clamped adaptive threshold update rule (`main.tex:538-544`):
`t_new = max 5000 (min (t_old + 5000) (t_old * s_new / s_old))`,
bounding the minimum threshold and maximum single-step increase by `5000`. -/
@[expose]
def adaptiveThresholdUpdate (tOld sOld sNew : ℕ) : ℕ :=
  max 5000 (min (tOld + 5000) (tOld * sNew / sOld))

/-- The updated adaptive threshold is always at least the floor `5000` (`main.tex:544`). -/
theorem adaptiveThresholdUpdate_ge_floor (tOld sOld sNew : ℕ) :
    5000 ≤ adaptiveThresholdUpdate tOld sOld sNew :=
  le_max_left ..

/-- The updated adaptive threshold increases by at most `5000` (`main.tex:544`). -/
theorem adaptiveThresholdUpdate_le_cap (tOld sOld sNew : ℕ) :
    adaptiveThresholdUpdate tOld sOld sNew ≤ tOld + 5000 := by
  unfold adaptiveThresholdUpdate
  exact max_le (by omega) (min_le_left _ _)

/-- Monotonicity under poor compression (`main.tex:542`): when `sNew ≥ sOld > 0`, the adaptive
threshold does not decrease (`tOld ≤ tNew`). -/
theorem adaptiveThresholdUpdate_mono_inc {tOld sOld sNew : ℕ}
    (hs : 0 < sOld) (hgrow : sOld ≤ sNew) :
    tOld ≤ adaptiveThresholdUpdate tOld sOld sNew := by
  unfold adaptiveThresholdUpdate
  have hmul : tOld * sOld ≤ tOld * sNew := Nat.mul_le_mul_left tOld hgrow
  have hdiv : tOld ≤ tOld * sNew / sOld := by
    have hq : tOld * sOld / sOld ≤ tOld * sNew / sOld := Nat.div_le_div_right hmul
    rwa [Nat.mul_div_cancel tOld hs] at hq
  exact le_trans (le_min (by omega) hdiv) (le_max_right ..)

/-- Monotonicity under effective compression (`main.tex:543`): when `sNew ≤ sOld` with `sOld > 0`
and `5000 ≤ tOld`, the adaptive threshold does not increase (`tNew ≤ tOld`). -/
theorem adaptiveThresholdUpdate_mono_dec {tOld sOld sNew : ℕ} (ht : 5000 ≤ tOld)
    (hs : 0 < sOld) (hshrink : sNew ≤ sOld) :
    adaptiveThresholdUpdate tOld sOld sNew ≤ tOld := by
  unfold adaptiveThresholdUpdate
  have hmul : tOld * sNew ≤ tOld * sOld := Nat.mul_le_mul_left tOld hshrink
  have hdiv : tOld * sNew / sOld ≤ tOld := by
    have hq : tOld * sNew / sOld ≤ tOld * sOld / sOld := Nat.div_le_div_right hmul
    rwa [Nat.mul_div_cancel tOld hs] at hq
  exact max_le ht (le_trans (min_le_right _ _) hdiv)

/-- The adaptive minimization threshold predicate from Section 5.1.1 (`main.tex:536-545`),
packaged as a `ThresholdPred α` compatible with `otfRun`. -/
@[expose]
def adaptiveThreshold (α : Type*) [Fintype α] : ThresholdPred α where
  State := AdaptiveThresholdState
  init := adaptiveThresholdInit
  check st D :=
    if st.counter + 1 ≥ st.threshold then
      let sNew := (D.minimize).1.states.card
      (true,
        { threshold := adaptiveThresholdUpdate st.threshold st.prevSize sNew
          prevSize := max 1 sNew
          counter := 0 })
    else
      (false, { st with counter := st.counter + 1 })

/-- Safety invariant for `adaptiveThreshold` (`main.tex:541, 544`):
`5000 ≤ threshold ∧ 0 < prevSize` holds initially and is preserved across every `check` call,
preventing division by zero on every invocation. -/
theorem adaptiveThreshold_preserves_inv {α : Type*} [Fintype α] :
    (5000 ≤ adaptiveThresholdInit.threshold ∧ 0 < adaptiveThresholdInit.prevSize) ∧
    ∀ (st : AdaptiveThresholdState) (D : PartialDFA α),
      5000 ≤ st.threshold → 0 < st.prevSize →
      let st' := ((adaptiveThreshold α).check st D).2
      5000 ≤ st'.threshold ∧ 0 < st'.prevSize := by
  refine ⟨by decide, ?_⟩
  intro st D ht hs
  dsimp only [adaptiveThreshold]
  split_ifs
  · exact ⟨adaptiveThresholdUpdate_ge_floor ..,
      Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)⟩
  · exact ⟨ht, hs⟩

end AdaptiveThreshold

section ModularTabakovVardi

/-- Structural constraint of the modular Tabakov–Vardi synthetic NFA family (`main.tex:628-631`):
states `Fin n` are partitioned into `k` cyclic classes `C_i = {q | q % k = i}`, each class has an
initial and an accepting state, and every transition on symbol `a : Fin k` maps class `C_i` into
class `C_{(i + a) % k}`. -/
structure IsModularNFA {n k : ℕ} (hk : 0 < k) (A : NA.FinAcc (Fin n) (Fin k)) : Prop where
  /-- Every class `C_i` contains an initial state (`main.tex:629`). -/
  class_has_start : ∀ i : Fin k, ∃ q ∈ A.start, q.val % k = i.val
  /-- Every class `C_i` contains an accepting state (`main.tex:629`). -/
  class_has_accept : ∀ i : Fin k, ∃ q ∈ A.accept, q.val % k = i.val
  /-- Transitions couple symbols and classes modulo `k` (`main.tex:630`). -/
  tr_mod : ∀ (q : Fin n) (a : Fin k) (q' : Fin n),
    A.Tr q a q' → q'.val % k = (q.val + a.val) % k

/-- Single-step class preservation (`main.tex:630`): in a modular NFA, `setImage` of a subset of
class `C_i` on symbol `a` is contained in class `C_{(i + a) % k}`. -/
theorem IsModularNFA.setImage_mod {n k : ℕ} {hk : 0 < k} {A : NA.FinAcc (Fin n) (Fin k)}
    (hmod : IsModularNFA hk A) {Q : Set (Fin n)} {i : ℕ}
    (hQ : ∀ q ∈ Q, q.val % k = i % k) (a : Fin k) {q' : Fin n}
    (hq' : q' ∈ A.setImage Q a) :
    q'.val % k = (i + a.val) % k := by
  rcases LTS.mem_setImage.mp hq' with ⟨q, hqQ, htr⟩
  rw [hmod.tr_mod q a q' htr, Nat.add_mod, hQ q hqQ, ← Nat.add_mod]

/-- Multi-step modular class invariant (`main.tex:630`): reading any word `w : List (Fin k)` from
state `q` in a modular NFA only reaches states `q'` satisfying
`q' % k = (q + sum w) % k`. -/
theorem IsModularNFA.mtr_mod {n k : ℕ} {hk : 0 < k} {A : NA.FinAcc (Fin n) (Fin k)}
    (hmod : IsModularNFA hk A) {q q' : Fin n} {w : List (Fin k)}
    (hmtr : A.MTr q w q') :
    q'.val % k = (q.val + (w.map Fin.val).sum) % k := by
  induction w generalizing q with
  | nil =>
    have hEq := LTS.MTr.nil_eq A.toLTS hmtr
    subst hEq
    simp
  | cons a xs ih =>
    rcases LTS.MTr.cons_iff.mp hmtr with ⟨r, htr, hrest⟩
    have hr := ih hrest
    rw [hr, List.map_cons, List.sum_cons, Nat.add_mod, hmod.tr_mod q a r htr,
      ← Nat.add_mod, Nat.add_assoc]

end ModularTabakovVardi

end Papers.arxiv_2505_10319
