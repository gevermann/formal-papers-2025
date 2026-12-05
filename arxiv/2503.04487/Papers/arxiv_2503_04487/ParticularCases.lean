module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Savinien Kreczman, Sébastien Labbé, Manon
   Stipulanti, "Positionality of Dumont--Thomas numeration systems for integers",
   arXiv:2503.04487, https://arxiv.org/abs/2503.04487. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_04487/README.md.
-/
public import Papers.arxiv_2503_04487.NumerationSystems
public import Papers.arxiv_2503_04487.Simplification

import Mathlib.Tactic.FinCases

/-!
# Particular Cases of Positional Dumont–Thomas Numeration Systems and Fabre-Like Properties

This module formalizes the fixed-point characterization of positionality for Dumont–Thomas
numeration systems over `ℕ`, benchmark systems (Fabre-like, Tribonacci, Thue–Morse, and the
non-positional substitution `a ↦ abc, b ↦ c, c ↦ ac`), uniqueness of representations from the
weight sequence for Fabre-like substitutions together with the 7-letter period-3 counterexample
for general periodic systems, and the zero-extension and lexicographically greatest representation
prefix properties for Fabre-like systems, proved under standard Lean axioms following Kreczman,
Labbé, and Stipulanti (`arXiv:2503.04487`).

## Main declarations
* **Fixed-point positionality over `ℕ` and benchmarks**: `mem_nonFinalLetters_of_isRightFixedPt`,
  `evalPosNat_dtRepNat_of_const_length_on_nonFinalLetters`,
  `isPositionalNat_dtRepNat_of_const_length_on_nonFinalLetters`,
  `evalPosNat_admissibleDigits_of_evalPosNat_dtRepNat`,
  `IsMinimalAlphabetNat.eq_length_iterWord_of_evalPosNat_dtRepNat`,
  `IsMinimalAlphabetNat.eq_length_iterWord_seed_of_evalPosNat_dtRepNat`,
  `IsMinimalAlphabetNat.isPositionalNat_dtRepNat_iff`, `IsFabreLike.evalPosNat_dtRepNat`,
  `IsFabreLike.isPositionalNat_dtRepNat`, `evalPosNat_dtRepNat_fabreLikeSubst`,
  `isPositionalNat_dtRepNat_fabreLikeSubst`, `evalPosNat_dtRepNat_tribonacci`,
  `isPositionalNat_dtRepNat_tribonacci`, `evalPosNat_dtRepNat_thueMorse`,
  `isPositionalNat_dtRepNat_thueMorse`, `abcSubst`, `dtRepNat_abcSubst_table`,
  `dtRepInt_abcSubst_table`, `not_isPositionalNat_abcSubst`, `not_isPositionalInt_abcSubst`.
* **Unique decomposition for Fabre-like substitutions and periodic counterexample**:
  `exists_dtRepNat_eq_iff`, `TreeSameShape.dtRepNat_eq`,
  `IsFabreLike.dtRepNat_eq_of_length_iterWord_eq`, `IsFabreLike.dtRepNat_eq_of_same_weights`,
  `dtRepNatPeriodic`, `nonUniqueDecompSubst1`, `nonUniqueDecompSubst2`, `nonUniqueDecompWeight`,
  `evalPosNat_dtRepNatPeriodic_nonUniqueDecompSubst1`,
  `evalPosNat_dtRepNatPeriodic_nonUniqueDecompSubst2`,
  `exists_same_weights_dtRepNatPeriodic_nonUniqueDecomp`,
  `dtRepNatPeriodic_nonUniqueDecomp_values`, `dtRepNatPeriodic_nonUniqueDecomp_ne`.
* **Zero-extension and lexicographically greatest prefix properties**: `paddedLanguage`,
  `SatisfiesZeroExtension`, `satisfiesZeroExtension_iff_paddedLanguage`, `IsLexGreatestOfLength`,
  `SatisfiesLexGreatestPrefix`, `satisfiesZeroExtension_dtRepNat`,
  `mem_paddedLanguage_dtRepNat_append_zero_iff`, `IsFabreLike.satisfiesZeroExtension_dtRepNat`,
  `dtRepNat_fabreLikeSubst_length_iterWord_sub_one`,
  `isLexGreatestOfLength_dtRepNat_fabreLikeSubst`,
  `isLexGreatestOfLength_dtRepNat_fabreLikeSubst_iff`,
  `satisfiesLexGreatestPrefix_dtRepNat_fabreLikeSubst`,
  `IsFabreLike.satisfiesLexGreatestPrefix_dtRepNat`.

## Source correspondence
Corresponds to `paper-long.tex`:
* `\label{fig:DTNS-mu-u-table}` / `\label{fig:DTNS-mu-u}` (lines 487–586): `abcSubst`,
  `dtRepNat_abcSubst_table`, `dtRepInt_abcSubst_table`, `not_isPositionalNat_abcSubst`,
  `not_isPositionalInt_abcSubst`.
* `\label{cor: fixed point case}` (lines 1350–1368, 1534–1555):
  `mem_nonFinalLetters_of_isRightFixedPt`, `IsMinimalAlphabetNat.isPositionalNat_dtRepNat_iff`,
  and benchmarks for Fabre-like, Tribonacci, and Thue–Morse substitutions.
* `\label{pro: unique decomposition}` (lines 1560–1575) and the 7-letter period-3 counterexample
  (lines 1568–1571): `TreeSameShape.dtRepNat_eq`, `IsFabreLike.dtRepNat_eq_of_length_iterWord_eq`,
  `IsFabreLike.dtRepNat_eq_of_same_weights`, `dtRepNatPeriodic`, `nonUniqueDecompSubst1`,
  `nonUniqueDecompSubst2`, `dtRepNatPeriodic_nonUniqueDecomp_values`.
* `\label{property: extending with 0}` and `\label{property: lex greatest rep}` (lines 1591–1599,
  1647): `paddedLanguage`, `SatisfiesZeroExtension`, `satisfiesZeroExtension_iff_paddedLanguage`,
  `IsLexGreatestOfLength`, `SatisfiesLexGreatestPrefix`,
  `IsFabreLike.satisfiesZeroExtension_dtRepNat`, `IsFabreLike.satisfiesLexGreatestPrefix_dtRepNat`.

## Formalization Notes
None.
-/
@[expose] public section
namespace Papers.arxiv_2503_04487
/-! ### 1. Fixed-Point Case over `ℕ` and Benchmark Substitutions -/
section FixedPointCase
variable {A : Type*}

/-- If `u` is a right-infinite fixed point of `μ` with growing seed `u 0 = a`, then
`a ∈ nonFinalLetters μ`. -/
theorem mem_nonFinalLetters_of_isRightFixedPt {μ : WordMorphism A} (hμ : IsSubstitution μ)
    {a : A} (ha : IsGrowingLetter μ a) {u : ℕ → A} (hu : IsRightFixedPt μ u) (hu0 : u 0 = a) :
    a ∈ nonFinalLetters μ := by
  have hu1 : IsRightPeriodicPt μ 1 u := isRightFixedPt_iff_isRightPeriodicPt_one.1 hu
  obtain ⟨y, hy⟩ : [a] <+: μ.mapLetter a := by
    simpa only [WordMorphism.iterWord_one] using hu1.singleton_prefix_iterWord hμ.isNonerasing hu0
  have hy_ne : y ≠ [] := by
    rintro rfl; simp only [List.append_nil] at hy
    have hfix : ∀ m : ℕ, μ.iterWord a m = [a] := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [WordMorphism.iterWord_succ, ih, WordMorphism.expand_singleton, ← hy]
    obtain ⟨m, hm⟩ := ha.exists_gt 1; rw [hfix m] at hm; simp at hm
  exact ⟨a, [], y, hy_ne, by simpa using hy.symm⟩
private lemma mem_nonFinalLetters_of_prefix_append_singleton {μ : WordMorphism A}
    {m : List A} {b d : A} (h : m ++ [b] <+: μ.mapLetter d) {z : A} (hz : z ∈ m) :
    z ∈ nonFinalLetters μ := by
  obtain ⟨s, hs⟩ := h; obtain ⟨x₁, x₂, rfl⟩ := List.append_of_mem hz
  exact ⟨d, x₁, x₂ ++ [b] ++ s, by simp,
    by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hs.symm⟩
private lemma length_expand_pow_eq_mul_of_const {μ : WordMorphism A}
    (hconst : ∀ ℓ : ℕ, ∀ c ∈ nonFinalLetters μ, ∀ d ∈ nonFinalLetters μ,
      (μ.iterWord c ℓ).length = (μ.iterWord d ℓ).length)
    {c₀ : A} (hc₀ : c₀ ∈ nonFinalLetters μ) (ℓ : ℕ) {m : List A}
    (hm : ∀ z ∈ m, z ∈ nonFinalLetters μ) :
    ((μ.pow ℓ).expand m).length = m.length * (μ.iterWord c₀ ℓ).length := by
  induction m with
  | nil => simp
  | cons z zs ih =>
    rw [WordMorphism.expand_cons, List.length_append, List.length_cons,
      ← WordMorphism.iterWord_eq_mapLetter_pow, hconst ℓ z (hm z List.mem_cons_self) c₀ hc₀,
      ih (fun y hy ↦ hm y (List.mem_cons_of_mem z hy)), Nat.succ_mul,
      Nat.add_comm _ (μ.iterWord c₀ ℓ).length]
private lemma evalPosNat_admissibleDigits_of_const {μ : WordMorphism A}
    (hconst : ∀ ℓ : ℕ, ∀ c ∈ nonFinalLetters μ, ∀ d ∈ nonFinalLetters μ,
      (μ.iterWord c ℓ).length = (μ.iterWord d ℓ).length)
    {c₀ : A} (hc₀ : c₀ ∈ nonFinalLetters μ) {b : A} {seq : List (List A × A)}
    (hseq : IsLetterAdmissible μ b seq) :
    evalPosNat (fun ℓ ↦ (μ.iterWord c₀ ℓ).length) (admissibleDigits seq) =
      (admissibleEval μ seq).length := by
  induction seq using List.reverseRecOn generalizing b with
  | nil => simp
  | append_singleton rest p ih =>
    obtain ⟨m, b'⟩ := p; obtain ⟨hpref, hrest⟩ := (isLetterAdmissible_append_singleton _ _ _ _ _).1
      hseq
    have hm_nf := fun z hz ↦ mem_nonFinalLetters_of_prefix_append_singleton hpref (z := z) hz
    simp only [admissibleDigits_append_singleton, evalPosNat_cons, length_admissibleDigits,
      admissibleEval_append_singleton, List.length_append,
      length_expand_pow_eq_mul_of_const hconst hc₀ rest.length hm_nf, ih hrest]

/-- If `c ↦ |μ^ℓ(c)|` is constant on `nonFinalLetters μ` for every `ℓ : ℕ`, then `dtRepNat`
evaluates positionally with weights `ℓ ↦ |μ^ℓ(a)|`. -/
theorem evalPosNat_dtRepNat_of_const_length_on_nonFinalLetters {μ : WordMorphism A}
    (hμ : IsSubstitution μ) {a : A} (ha : IsGrowingLetter μ a) {u : ℕ → A}
    (hu : IsRightFixedPt μ u) (hu0 : u 0 = a)
    (hconst : ∀ ℓ : ℕ, ∀ c ∈ nonFinalLetters μ, ∀ d ∈ nonFinalLetters μ,
      (μ.iterWord c ℓ).length = (μ.iterWord d ℓ).length) (n : ℕ) :
    evalPosNat (fun ℓ ↦ (μ.iterWord a ℓ).length) (dtRepNat μ hμ a ha u hu hu0 n) = n := by
  have ha_nf := mem_nonFinalLetters_of_isRightFixedPt hμ ha hu hu0
  by_cases hn : n = 0; · subst hn; simp
  · obtain ⟨seq, hadm, _, heval, _, hrep⟩ :=
      dtRepNat_eq_admissibleDigits hμ ha hu hu0 (by omega : 1 ≤ n)
    rw [hrep, evalPosNat_admissibleDigits_of_const hconst ha_nf hadm]
    simpa only [List.length_infPrefix] using (congrArg List.length heval).symm
/-- If `c ↦ |μ^ℓ(c)|` is constant on `nonFinalLetters μ`, then `dtRepNat` is positional on `ℕ`. -/
theorem isPositionalNat_dtRepNat_of_const_length_on_nonFinalLetters {μ : WordMorphism A}
    (hμ : IsSubstitution μ) {a : A} (ha : IsGrowingLetter μ a) {u : ℕ → A}
    (hu : IsRightFixedPt μ u) (hu0 : u 0 = a)
    (hconst : ∀ ℓ : ℕ, ∀ c ∈ nonFinalLetters μ, ∀ d ∈ nonFinalLetters μ,
      (μ.iterWord c ℓ).length = (μ.iterWord d ℓ).length) :
    IsPositionalNat (dtRepNat μ hμ a ha u hu hu0) :=
  ⟨⟨maxSubstDigit μ hμ, dtRepNat_digit_le hμ ha hu hu0⟩, ⟨fun ℓ ↦ (μ.iterWord a ℓ).length,
    evalPosNat_dtRepNat_of_const_length_on_nonFinalLetters hμ ha hu hu0 hconst⟩⟩
private lemma infPrefix_eq_admissibleEval_of_isRightFixedPt {μ : WordMorphism A}
    (hne : IsNonerasing μ) {a : A} {u : ℕ → A} (hu : IsRightFixedPt μ u) (hu0 : u 0 = a)
    {seq : List (List A × A)} (hadm : IsLetterAdmissible μ a seq) :
    List.infPrefix u (admissibleEval μ seq).length = admissibleEval μ seq := by
  have hu1 : IsRightPeriodicPt μ 1 u := isRightFixedPt_iff_isRightPeriodicPt_one.1 hu
  have hinf : List.infPrefix u (μ.iterWord a seq.length).length = μ.iterWord a seq.length := by
    simpa only [Function.iterate_zero_apply] using
      hu1.infPrefix_iterWord_of_modEq hne hu0 (Nat.modEq_one : seq.length ≡ 0 [MOD 1])
  obtain ⟨s, hs⟩ := admissibleEval_append_singleton_prefix_iterWord μ a seq hadm
  have htake := congrArg (List.take (admissibleEval μ seq).length) (hinf.trans hs.symm)
  rwa [List.infPrefix_take, Nat.min_eq_left (admissibleEval_length_lt_iterWord μ a hadm).le,
    List.append_assoc, List.take_left] at htake

/-- If `U` positionally evaluates `dtRepNat` for every `n : ℕ`, then
`evalPosNat U (admissibleDigits seq) = (admissibleEval μ seq).length` for every `a`-admissible
`seq`. -/
theorem evalPosNat_admissibleDigits_of_evalPosNat_dtRepNat {μ : WordMorphism A}
    (hμ : IsSubstitution μ) {a : A} (ha : IsGrowingLetter μ a) {u : ℕ → A}
    (hu : IsRightFixedPt μ u) (hu0 : u 0 = a) {U : ℕ → ℕ}
    (hU : ∀ n : ℕ, evalPosNat U (dtRepNat μ hμ a ha u hu hu0 n) = n)
    {seq : List (List A × A)} (hseq : IsLetterAdmissible μ a seq) :
    evalPosNat U (admissibleDigits seq) = (admissibleEval μ seq).length := by
  have hne := hμ.isNonerasing
  have hu1 : IsRightPeriodicPt μ 1 u := isRightFixedPt_iff_isRightPeriodicPt_one.1 hu
  have hsing_a : [a] <+: μ.mapLetter a := by
    simpa only [WordMorphism.iterWord_one] using hu1.singleton_prefix_iterWord hne hu0
  suffices ∀ (k : ℕ) (s : List (List A × A)), s.length = k → IsLetterAdmissible μ a s →
      evalPosNat U (admissibleDigits s) = (admissibleEval μ s).length from
    this seq.length seq rfl hseq
  intro k; induction k with
  | zero => intro s hs _; rw [List.length_eq_zero_iff.1 hs]; simp
  | succ k ih =>
    intro s hs hadm; have hs_ne : s ≠ [] := List.ne_nil_of_length_pos (by omega)
    let init := s.dropLast; let top := s.getLast hs_ne
    have hsplit : s = init ++ [top] := (List.dropLast_append_getLast hs_ne).symm
    obtain ⟨m, b⟩ := top; have hinit_len : init.length = k := by simp [init, hs]
    have hadm' : m ++ [b] <+: μ.mapLetter a ∧ IsLetterAdmissible μ b init := by
      rwa [hsplit, isLetterAdmissible_append_singleton] at hadm
    by_cases hm : m = []
    · subst hm
      have hb_eq : b = a := by
        simpa using (hadm'.1.getElem (by simp : 0 < ([] ++ [b]).length)).trans
          (hsing_a.getElem (by simp : 0 < [a].length)).symm
      subst hb_eq
      rw [hsplit, admissibleDigits_append_singleton, List.length_nil, evalPosNat_cons,
        Nat.zero_mul, Nat.zero_add, admissibleEval_append_singleton, WordMorphism.expand_nil,
        List.nil_append]
      exact ih init hinit_len hadm'.2
    · have htop_ne : admissibleTopWord s ≠ [] := by
        rw [hsplit, admissibleTopWord_append_singleton]; exact hm
      have hpos : 1 ≤ (admissibleEval μ s).length := by
        rw [hsplit, admissibleEval_append_singleton, List.length_append]
        dsimp only; have := (hne.pow init.length).length_expand_pos_of_ne_nil hm; omega
      have hinf := infPrefix_eq_admissibleEval_of_isRightFixedPt hne hu hu0 hadm
      obtain ⟨seq₀, _, _, _, huniq, hrep⟩ := dtRepNat_eq_admissibleDigits hμ ha hu hu0 hpos
      have hrep_s : dtRepNat μ hμ a ha u hu hu0 (admissibleEval μ s).length =
          admissibleDigits s := by rw [hrep, ← huniq s hadm htop_ne hinf]
      simpa only [hrep_s] using hU (admissibleEval μ s).length
private lemma admissibleDigits_eq_replicate_zero_of_admissibleEval_eq_nil
    {μ : WordMorphism A} (hne : IsNonerasing μ) {bot : List (List A × A)}
    (heval : admissibleEval μ bot = []) :
    admissibleDigits bot = List.replicate bot.length 0 := by
  induction bot with
  | nil => simp
  | cons q rest ih =>
    rw [admissibleEval_cons, List.append_eq_nil_iff] at heval
    have hrest_nil : admissibleEval μ rest = [] := by
      by_contra hne_r; exact hne.expand_ne_nil hne_r heval.1
    rw [admissibleDigits_cons, heval.2, List.length_nil, ih hrest_nil, List.length_cons,
      List.replicate_succ']
private lemma exists_zero_bot_admissible {μ : WordMorphism A} (hμ : IsSubstitution μ)
    (z : A) (ℓ : ℕ) :
    ∃ bot : List (List A × A), bot.length = ℓ ∧ IsLetterAdmissible μ z bot ∧
      admissibleEval μ bot = [] ∧ admissibleDigits bot = List.replicate ℓ 0 := by
  have hne := hμ.isNonerasing
  have hnil_ne : ([] : List A) ≠ μ.iterWord z ℓ := fun h ↦ by
    have := hne.length_iterWord_pos z ℓ; rw [← h] at this; simp at this
  obtain ⟨bot, ⟨hlen, hadm, heval⟩, _⟩ :=
    hμ.existsUnique_letterAdmissible_of_properPrefix ℓ z List.nil_prefix hnil_ne
  exact ⟨bot, hlen, hadm, heval,
    hlen ▸ admissibleDigits_eq_replicate_zero_of_admissibleEval_eq_nil hne heval⟩

/-- Forward weight uniqueness in the fixed-point case: under `IsMinimalAlphabetNat μ a`, any
weight sequence `U` evaluating `dtRepNat` positionally satisfies `U ℓ = |μ^ℓ(c)|` for every
`c ∈ nonFinalLetters μ` and `ℓ : ℕ`. -/
theorem IsMinimalAlphabetNat.eq_length_iterWord_of_evalPosNat_dtRepNat {μ : WordMorphism A}
    (hμ : IsSubstitution μ) {a : A} (ha : IsGrowingLetter μ a) {u : ℕ → A}
    (hu : IsRightFixedPt μ u) (hu0 : u 0 = a) (hmin : IsMinimalAlphabetNat μ a) {U : ℕ → ℕ}
    (hU : ∀ n : ℕ, evalPosNat U (dtRepNat μ hμ a ha u hu hu0 n) = n) :
    ∀ c ∈ nonFinalLetters μ, ∀ ℓ : ℕ, U ℓ = (μ.iterWord c ℓ).length := by
  intro c ⟨d, x, y, hy, hd⟩ ℓ; cases y with
  | nil => contradiction
  | cons c' y' =>
    obtain ⟨k, hk⟩ := hmin d; obtain ⟨p, s, hps⟩ := List.append_of_mem hk
    have hp_pref : p <+: μ.iterWord a k := ⟨[d] ++ s, by simpa [List.append_assoc] using hps.symm⟩
    have hp_ne : p ≠ μ.iterWord a k := fun h ↦ by
      have := congrArg List.length (h.trans hps); simp at this
    obtain ⟨top, ⟨hlen_top, hadm_top, heval_top⟩, _⟩ :=
      hμ.existsUnique_letterAdmissible_of_properPrefix k a hp_pref hp_ne
    have hhead_top : admissibleHeadLetter a top = d := by
      have hpr := admissibleEval_append_singleton_prefix_iterWord μ a top hadm_top
      rw [heval_top, hlen_top, hps] at hpr
      have hg := hpr.getElem (by simp : p.length < (p ++ [admissibleHeadLetter a top]).length)
      simpa only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton,
        List.append_assoc, List.cons_append, List.getElem_cons_zero] using hg
    let seq₁ : List (List A × A) := (x, c) :: top
    let seq₂ : List (List A × A) := (x ++ [c], c') :: top
    have hadm₁ : IsLetterAdmissible μ a seq₁ :=
      (isLetterAdmissible_cons μ a (x, c) top).2
        ⟨hhead_top ▸ ⟨c' :: y', by simpa [List.append_assoc] using hd.symm⟩, hadm_top⟩
    have hadm₂ : IsLetterAdmissible μ a seq₂ :=
      (isLetterAdmissible_cons μ a (x ++ [c], c') top).2
        ⟨hhead_top ▸ ⟨y', by simpa [List.append_assoc] using hd.symm⟩, hadm_top⟩
    obtain ⟨bot₁, hlen₁, hbot₁, heval_b₁, hdig_b₁⟩ := exists_zero_bot_admissible hμ c ℓ
    obtain ⟨bot₂, hlen₂, hbot₂, heval_b₂, hdig_b₂⟩ := exists_zero_bot_admissible hμ c' ℓ
    have heq₁ := evalPosNat_admissibleDigits_of_evalPosNat_dtRepNat hμ ha hu hu0 hU
      ((isLetterAdmissible_append μ a bot₁ seq₁).2 ⟨hadm₁, hbot₁⟩)
    have heq₂ := evalPosNat_admissibleDigits_of_evalPosNat_dtRepNat hμ ha hu hu0 hU
      ((isLetterAdmissible_append μ a bot₂ seq₂).2 ⟨hadm₂, hbot₂⟩)
    have hdig₁ : evalPosNat U (admissibleDigits (bot₁ ++ seq₁)) =
        evalPosNat (fun i ↦ U (i + (ℓ + 1))) (admissibleDigits top) + x.length * U ℓ := by
      rw [admissibleDigits_append, hdig_b₁]
      simp only [seq₁, admissibleDigits_cons, List.append_assoc, List.singleton_append,
        evalPosNat_append, evalPosNat_cons, List.length_cons, List.length_replicate,
        evalPosNat_replicate_zero, Nat.add_zero]
    have hdig₂ : evalPosNat U (admissibleDigits (bot₂ ++ seq₂)) =
        evalPosNat (fun i ↦ U (i + (ℓ + 1))) (admissibleDigits top) + (x.length + 1) * U ℓ := by
      rw [admissibleDigits_append, hdig_b₂]
      simp only [seq₂, admissibleDigits_cons, List.length_append, List.length_cons,
        List.length_nil, Nat.zero_add, List.append_assoc, List.singleton_append, evalPosNat_append,
        evalPosNat_cons, List.length_replicate, evalPosNat_replicate_zero, Nat.add_zero]
    have hev₁ : (admissibleEval μ (bot₁ ++ seq₁)).length =
        ((μ.pow ℓ).expand (μ.expand p ++ x)).length := by
      simp [seq₁, admissibleEval_append, hlen₁, heval_b₁, heval_top]
    have hev₂ : (admissibleEval μ (bot₂ ++ seq₂)).length =
        ((μ.pow ℓ).expand (μ.expand p ++ x)).length + (μ.iterWord c ℓ).length := by
      rw [admissibleEval_append, hlen₂, heval_b₂, List.append_nil]
      simp only [seq₂, admissibleEval_cons, heval_top, ← List.append_assoc,
        WordMorphism.expand_append, WordMorphism.expand_singleton,
        ← WordMorphism.iterWord_eq_mapLetter_pow, List.length_append]
    rw [hdig₁, hev₁] at heq₁; rw [hdig₂, hev₂, Nat.add_mul, Nat.one_mul] at heq₂; omega
/-- Under `IsMinimalAlphabetNat μ a`, any weight sequence `U` evaluating `dtRepNat` positionally
equals `ℓ ↦ |μ^ℓ(a)|`. -/
theorem IsMinimalAlphabetNat.eq_length_iterWord_seed_of_evalPosNat_dtRepNat {μ : WordMorphism A}
    (hμ : IsSubstitution μ) {a : A} (ha : IsGrowingLetter μ a) {u : ℕ → A}
    (hu : IsRightFixedPt μ u) (hu0 : u 0 = a) (hmin : IsMinimalAlphabetNat μ a) {U : ℕ → ℕ}
    (hU : ∀ n : ℕ, evalPosNat U (dtRepNat μ hμ a ha u hu hu0 n) = n) (ℓ : ℕ) :
    U ℓ = (μ.iterWord a ℓ).length :=
  hmin.eq_length_iterWord_of_evalPosNat_dtRepNat hμ ha hu hu0 hU a
    (mem_nonFinalLetters_of_isRightFixedPt hμ ha hu hu0) ℓ
/-- Fixed-point positionality criterion over `ℕ`: under `IsMinimalAlphabetNat μ a`, `dtRepNat` is
positional over `ℕ` if and only if `c ↦ |μ^ℓ(c)|` is constant on `nonFinalLetters μ` for all `ℓ`. -/
theorem IsMinimalAlphabetNat.isPositionalNat_dtRepNat_iff {A : Type*} {μ : WordMorphism A}
    (hμ : IsSubstitution μ) {a : A} (ha : IsGrowingLetter μ a) {u : ℕ → A}
    (hu : IsRightFixedPt μ u) (hu0 : u 0 = a) (hmin : IsMinimalAlphabetNat μ a) :
    IsPositionalNat (dtRepNat μ hμ a ha u hu hu0) ↔
      ∀ ℓ : ℕ, ∀ c ∈ nonFinalLetters μ, ∀ d ∈ nonFinalLetters μ,
        (μ.iterWord c ℓ).length = (μ.iterWord d ℓ).length :=
  ⟨fun ⟨_, _, hU⟩ ℓ c hc d hd ↦
    (hmin.eq_length_iterWord_of_evalPosNat_dtRepNat hμ ha hu hu0 hU c hc ℓ).symm.trans
      (hmin.eq_length_iterWord_of_evalPosNat_dtRepNat hμ ha hu hu0 hU d hd ℓ),
   isPositionalNat_dtRepNat_of_const_length_on_nonFinalLetters hμ ha hu hu0⟩

/-! ### Fabre-Like, Tribonacci, Thue–Morse, and Non-Positional `abc` Benchmarks -/

/-- Every Fabre-like substitution evaluates positionally over `ℕ` with weights `ℓ ↦ |μ^ℓ(a)|`. -/
theorem IsFabreLike.evalPosNat_dtRepNat {μ : WordMorphism A} (hμ : IsSubstitution μ)
    {a : A} (ha : IsGrowingLetter μ a) {u : ℕ → A} (hu : IsRightFixedPt μ u) (hu0 : u 0 = a)
    (hf : IsFabreLike μ a) (n : ℕ) :
    evalPosNat (fun ℓ ↦ (μ.iterWord a ℓ).length) (dtRepNat μ hμ a ha u hu hu0 n) = n := by
  refine evalPosNat_dtRepNat_of_const_length_on_nonFinalLetters hμ ha hu hu0 ?_ n
  rw [hf.nonFinalLetters_eq_singleton]; rintro ℓ c rfl d rfl; rfl
/-- Every Fabre-like substitution generates a positional Dumont–Thomas numeration system on `ℕ`. -/
theorem IsFabreLike.isPositionalNat_dtRepNat {μ : WordMorphism A} (hμ : IsSubstitution μ)
    {a : A} (ha : IsGrowingLetter μ a) {u : ℕ → A} (hu : IsRightFixedPt μ u) (hu0 : u 0 = a)
    (hf : IsFabreLike μ a) : IsPositionalNat (dtRepNat μ hμ a ha u hu hu0) :=
  ⟨⟨maxSubstDigit μ hμ, dtRepNat_digit_le hμ ha hu hu0⟩,
    ⟨fun ℓ ↦ (μ.iterWord a ℓ).length, hf.evalPosNat_dtRepNat hμ ha hu hu0⟩⟩
/-- For a Fabre-like substitution, any weight sequence `U` evaluating `dtRepNat` positionally
must satisfy `U ℓ = |μ^ℓ(a)|`. -/
theorem IsFabreLike.eq_length_iterWord_of_evalPosNat_dtRepNat {μ : WordMorphism A}
    (hμ : IsSubstitution μ) {a : A} (ha : IsGrowingLetter μ a) {u : ℕ → A}
    (hu : IsRightFixedPt μ u) (hu0 : u 0 = a) (hf : IsFabreLike μ a) {U : ℕ → ℕ}
    (hU : ∀ n : ℕ, evalPosNat U (dtRepNat μ hμ a ha u hu hu0 n) = n) (ℓ : ℕ) :
    U ℓ = (μ.iterWord a ℓ).length :=
  hf.isMinimalAlphabetNat.eq_length_iterWord_seed_of_evalPosNat_dtRepNat hμ ha hu hu0 hU ℓ
/-- Canonical right-infinite fixed point of `fabreLikeSubst n hn k d` starting at `⟨0, hn⟩`. -/
noncomputable def fabreLikeFixedPoint {n : ℕ} (hn : 1 ≤ n) (k : Fin n) (d : Fin n → ℕ)
    (hd₀ : 0 < d ⟨0, hn⟩) : ℕ → Fin n :=
  (fabreLikeSubst n hn k d).fixedPoint (isProlongable_fabreLikeSubst_zero hn k d hd₀)
/-- `fabreLikeFixedPoint` is a right-infinite fixed point of `fabreLikeSubst`. -/
theorem isRightFixedPt_fabreLikeFixedPoint {n : ℕ} (hn : 1 ≤ n) (k : Fin n) (d : Fin n → ℕ)
    (hd₀ : 0 < d ⟨0, hn⟩) :
    IsRightFixedPt (fabreLikeSubst n hn k d) (fabreLikeFixedPoint hn k d hd₀) :=
  (isNonerasing_fabreLikeSubst n hn k d).isRightFixedPt_fixedPoint
    (isProlongable_fabreLikeSubst_zero hn k d hd₀)
/-- `fabreLikeFixedPoint` starts with `⟨0, hn⟩` at index `0`. -/
@[simp] theorem fabreLikeFixedPoint_zero {n : ℕ} (hn : 1 ≤ n) (k : Fin n) (d : Fin n → ℕ)
    (hd₀ : 0 < d ⟨0, hn⟩) : fabreLikeFixedPoint hn k d hd₀ 0 = ⟨0, hn⟩ :=
  WordMorphism.fixedPoint_zero (isProlongable_fabreLikeSubst_zero hn k d hd₀)
/-- Explicit positional evaluation formula for `fabreLikeSubst n hn k d`. -/
theorem evalPosNat_dtRepNat_fabreLikeSubst {n : ℕ} (hn : 1 ≤ n) (k : Fin n) (d : Fin n → ℕ)
    (hd₀ : 0 < d ⟨0, hn⟩) (hμ : IsSubstitution (fabreLikeSubst n hn k d))
    (ha : IsGrowingLetter (fabreLikeSubst n hn k d) ⟨0, hn⟩) {u : ℕ → Fin n}
    (hu : IsRightFixedPt (fabreLikeSubst n hn k d) u) (hu0 : u 0 = ⟨0, hn⟩) (m : ℕ) :
    evalPosNat (fun ℓ ↦ ((fabreLikeSubst n hn k d).iterWord ⟨0, hn⟩ ℓ).length)
      (dtRepNat (fabreLikeSubst n hn k d) hμ ⟨0, hn⟩ ha u hu hu0 m) = m :=
  (isFabreLike_fabreLikeSubst hn k d hd₀).evalPosNat_dtRepNat hμ ha hu hu0 m
/-- Positionality of `dtRepNat` for `fabreLikeSubst n hn k d`. -/
theorem isPositionalNat_dtRepNat_fabreLikeSubst {n : ℕ} (hn : 1 ≤ n) (k : Fin n) (d : Fin n → ℕ)
    (hd₀ : 0 < d ⟨0, hn⟩) (hμ : IsSubstitution (fabreLikeSubst n hn k d))
    (ha : IsGrowingLetter (fabreLikeSubst n hn k d) ⟨0, hn⟩) {u : ℕ → Fin n}
    (hu : IsRightFixedPt (fabreLikeSubst n hn k d) u) (hu0 : u 0 = ⟨0, hn⟩) :
    IsPositionalNat (dtRepNat (fabreLikeSubst n hn k d) hμ ⟨0, hn⟩ ha u hu hu0) :=
  (isFabreLike_fabreLikeSubst hn k d hd₀).isPositionalNat_dtRepNat hμ ha hu hu0
/-- Explicit positional evaluation of the Tribonacci Dumont–Thomas numeration system over `ℕ`. -/
theorem evalPosNat_dtRepNat_tribonacci (n : ℕ) :
    evalPosNat (fun ℓ ↦ (tribonacciSubst.iterWord 0 ℓ).length)
      (dtRepNat tribonacciSubst isSubstitution_tribonacciSubst 0
        isGrowingLetter_tribonacciSubst_zero tribonacciFixedPoint
        isRightFixedPt_tribonacciFixedPoint tribonacciFixedPoint_zero n) = n :=
  isFabreLike_tribonacciSubst.evalPosNat_dtRepNat isSubstitution_tribonacciSubst
    isGrowingLetter_tribonacciSubst_zero isRightFixedPt_tribonacciFixedPoint
    tribonacciFixedPoint_zero n
/-- The Tribonacci Dumont–Thomas numeration system over `ℕ` is positional. -/
theorem isPositionalNat_dtRepNat_tribonacci :
    IsPositionalNat (dtRepNat tribonacciSubst isSubstitution_tribonacciSubst 0
      isGrowingLetter_tribonacciSubst_zero tribonacciFixedPoint
      isRightFixedPt_tribonacciFixedPoint tribonacciFixedPoint_zero) :=
  isFabreLike_tribonacciSubst.isPositionalNat_dtRepNat isSubstitution_tribonacciSubst
    isGrowingLetter_tribonacciSubst_zero isRightFixedPt_tribonacciFixedPoint
    tribonacciFixedPoint_zero
/-- `thueMorseSubst` is prolongable on `false`. -/
theorem isProlongable_thueMorseSubst_false : thueMorseSubst.IsProlongable false :=
  isNonerasing_thueMorseSubst.isProlongable_iff.2
    ⟨⟨[true], rfl⟩, isGrowingLetter_thueMorseSubst false⟩
/-- The right-infinite Thue–Morse fixed point starting with `false`. -/
noncomputable def thueMorseFixedPoint : ℕ → Bool :=
  thueMorseSubst.fixedPoint isProlongable_thueMorseSubst_false
/-- `thueMorseFixedPoint` is a right-infinite fixed point of `thueMorseSubst`. -/
theorem isRightFixedPt_thueMorseFixedPoint : IsRightFixedPt thueMorseSubst thueMorseFixedPoint :=
  isNonerasing_thueMorseSubst.isRightFixedPt_fixedPoint isProlongable_thueMorseSubst_false
/-- `thueMorseFixedPoint` starts with `false` at index `0`. -/
@[simp] theorem thueMorseFixedPoint_zero : thueMorseFixedPoint 0 = false :=
  WordMorphism.fixedPoint_zero isProlongable_thueMorseSubst_false
/-- Explicit binary positional evaluation (`U ℓ = 2 ^ ℓ`) of `dtRepNat` for `thueMorseSubst`. -/
theorem evalPosNat_dtRepNat_thueMorse (hμ : IsSubstitution thueMorseSubst)
    (ha : IsGrowingLetter thueMorseSubst false) {u : ℕ → Bool}
    (hu : IsRightFixedPt thueMorseSubst u) (hu0 : u 0 = false) (n : ℕ) :
    evalPosNat (2 ^ ·) (dtRepNat thueMorseSubst hμ false ha u hu hu0 n) = n := by
  have hconst : ∀ ℓ : ℕ, ∀ c ∈ nonFinalLetters thueMorseSubst,
      ∀ d ∈ nonFinalLetters thueMorseSubst,
      (thueMorseSubst.iterWord c ℓ).length = (thueMorseSubst.iterWord d ℓ).length := by
    intro ℓ c _ d _; rw [length_iterWord_thueMorseSubst, length_iterWord_thueMorseSubst]
  simpa only [length_iterWord_thueMorseSubst] using
    evalPosNat_dtRepNat_of_const_length_on_nonFinalLetters hμ ha hu hu0 hconst n
/-- The Dumont–Thomas numeration system over `ℕ` for `thueMorseSubst` is positional. -/
theorem isPositionalNat_dtRepNat_thueMorse (hμ : IsSubstitution thueMorseSubst)
    (ha : IsGrowingLetter thueMorseSubst false) {u : ℕ → Bool}
    (hu : IsRightFixedPt thueMorseSubst u) (hu0 : u 0 = false) :
    IsPositionalNat (dtRepNat thueMorseSubst hμ false ha u hu hu0) :=
  ⟨⟨maxSubstDigit thueMorseSubst hμ, dtRepNat_digit_le hμ ha hu hu0⟩,
    ⟨(2 ^ ·), evalPosNat_dtRepNat_thueMorse hμ ha hu hu0⟩⟩

/-- Benchmark substitution `μ : 0 ↦ [0, 1, 2], 1 ↦ [2], 2 ↦ [0, 2]` (`a ↦ abc, b ↦ c, c ↦ ac`)
on `Fin 3` whose Dumont–Thomas numeration systems over `ℕ` and `ℤ` are not positional. -/
def abcSubst : WordMorphism (Fin 3) := ⟨fun | 0 => [0, 1, 2] | 1 => [2] | 2 => [0, 2]⟩
/-- Image of `0` under `abcSubst`. -/
@[simp, grind =] theorem abcSubst_mapLetter_zero : abcSubst.mapLetter 0 = [0, 1, 2] := rfl
/-- Image of `1` under `abcSubst`. -/
@[simp, grind =] theorem abcSubst_mapLetter_one : abcSubst.mapLetter 1 = [2] := rfl
/-- Image of `2` under `abcSubst`. -/
@[simp, grind =] theorem abcSubst_mapLetter_two : abcSubst.mapLetter 2 = [0, 2] := rfl
/-- `abcSubst` is nonerasing. -/
theorem isNonerasing_abcSubst : IsNonerasing abcSubst := fun c ↦ by fin_cases c <;> decide
/-- `abcSubst` is primitive (`k = 3`). -/
theorem isPrimitiveMorph_abcSubst : IsPrimitiveMorph abcSubst :=
  ⟨3, fun a b ↦ by fin_cases a <;> fin_cases b <;> decide⟩
/-- `0` is a growing letter for `abcSubst`. -/
theorem isGrowingLetter_abcSubst_zero : IsGrowingLetter abcSubst 0 := by
  refine isNonerasing_abcSubst.isGrowingLetter_iff.2 fun N ↦ ⟨N, ?_⟩
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : abcSubst.iterWord 0 (N + 1) =
        abcSubst.iterWord 0 N ++ abcSubst.iterWord 1 N ++ abcSubst.iterWord 2 N := by
      rw [iterWord_add, WordMorphism.iterWord_one, abcSubst_mapLetter_zero]
      simp [WordMorphism.iterWord_def, List.append_assoc]
    have h1 := isNonerasing_abcSubst.length_iterWord_pos 1 N
    have h2 := isNonerasing_abcSubst.length_iterWord_pos 2 N
    rw [hsplit, List.length_append, List.length_append]; omega
/-- `abcSubst` is a substitution. -/
theorem isSubstitution_abcSubst : IsSubstitution abcSubst :=
  ⟨inferInstance, isNonerasing_abcSubst, 0, isGrowingLetter_abcSubst_zero⟩
/-- Every letter of `Fin 3` is growing for `abcSubst`. -/
theorem isGrowingLetter_abcSubst (c : Fin 3) : IsGrowingLetter abcSubst c :=
  isSubstitution_abcSubst.isGrowingLetter_of_isPrimitiveMorph isPrimitiveMorph_abcSubst c
/-- `abcSubst` is prolongable on `0`. -/
theorem isProlongable_abcSubst_zero : abcSubst.IsProlongable 0 :=
  isNonerasing_abcSubst.isProlongable_iff.2 ⟨⟨[1, 2], rfl⟩, isGrowingLetter_abcSubst_zero⟩
/-- Right-infinite fixed point of `abcSubst` starting with `0`. -/
noncomputable def abcRightFixedPoint : ℕ → Fin 3 := abcSubst.fixedPoint isProlongable_abcSubst_zero
/-- `abcRightFixedPoint` is a right-infinite fixed point of `abcSubst`. -/
theorem isRightFixedPt_abcRightFixedPoint : IsRightFixedPt abcSubst abcRightFixedPoint :=
  isNonerasing_abcSubst.isRightFixedPt_fixedPoint isProlongable_abcSubst_zero
/-- `abcRightFixedPoint` starts with `0` at index `0`. -/
@[simp] theorem abcRightFixedPoint_zero : abcRightFixedPoint 0 = 0 :=
  WordMorphism.fixedPoint_zero isProlongable_abcSubst_zero
/-- Existence of a two-sided fixed point (period `1`) of `abcSubst` with growing seed `2 | 0`. -/
theorem exists_abcTwoSidedPoint :
    ∃ u : ℤ → Fin 3, IsTwoSidedPeriodicPt abcSubst 1 u ∧ IsGrowingSeed abcSubst u 2 0 :=
  exists_twoSidedPeriodicPt isNonerasing_abcSubst (isGrowingLetter_abcSubst 2)
    isGrowingLetter_abcSubst_zero le_rfl (by decide : [2] <:+ abcSubst.iterWord 2 1)
    (by decide : [0] <+: abcSubst.iterWord 0 1)
/-- Canonical two-sided fixed point of `abcSubst` with growing seed `2 | 0` (`c | a`). -/
noncomputable def abcTwoSidedPoint : ℤ → Fin 3 := Classical.choose exists_abcTwoSidedPoint
/-- `abcTwoSidedPoint` is two-sided periodic of period `1` with growing seed `2 | 0`. -/
theorem isTwoSidedPeriodicPt_abcTwoSidedPoint :
    IsTwoSidedPeriodicPt abcSubst 1 abcTwoSidedPoint ∧
      IsGrowingSeed abcSubst abcTwoSidedPoint 2 0 :=
  Classical.choose_spec exists_abcTwoSidedPoint
/-- Dumont–Thomas representation map `ℕ → List ℕ` for `abcSubst` and `abcRightFixedPoint`. -/
noncomputable abbrev abcRepNat : ℕ → List ℕ :=
  dtRepNat abcSubst isSubstitution_abcSubst 0 isGrowingLetter_abcSubst_zero
    abcRightFixedPoint isRightFixedPt_abcRightFixedPoint abcRightFixedPoint_zero
/-- Dumont–Thomas complement representation map `ℤ → List ℕ` (`r = 0`) for `abcTwoSidedPoint`. -/
noncomputable abbrev abcRepInt : ℤ → List ℕ :=
  dtRepInt abcSubst isSubstitution_abcSubst 2 0 1 abcTwoSidedPoint
    isTwoSidedPeriodicPt_abcTwoSidedPoint.1 isTwoSidedPeriodicPt_abcTwoSidedPoint.2 0 zero_lt_one

private lemma abcSubst_nat_entry {n : ℕ} (seq : List (List (Fin 3) × Fin 3))
    (hn1 : 1 ≤ n := by decide) (hn5 : n ≤ 5 := by decide)
    (hadm : IsLetterAdmissible abcSubst 0 seq := by simp)
    (htop : admissibleTopWord seq ≠ [] := by decide)
    (heval : (abcSubst.iterWord 0 2).take n = admissibleEval abcSubst seq := by decide) :
    abcRepNat n = admissibleDigits seq := by
  have ht := congrArg (List.take n)
    (abcSubst.infPrefix_fixedPoint_iterWord isProlongable_abcSubst_zero 2)
  have hlen6 : (abcSubst.iterWord 0 2).length = 6 := by decide
  rw [List.infPrefix_take, Nat.min_eq_left (by omega)] at ht
  obtain ⟨_, _, _, _, huniq, hrep⟩ := dtRepNat_eq_admissibleDigits isSubstitution_abcSubst
    isGrowingLetter_abcSubst_zero isRightFixedPt_abcRightFixedPoint abcRightFixedPoint_zero hn1
  dsimp only [abcRepNat]; rw [hrep, huniq seq hadm htop (ht.trans heval)]
/-- Concrete representations of `0 ≤ n ≤ 5` in `dtRepNat` for `abcSubst`. -/
theorem dtRepNat_abcSubst_table :
    abcRepNat 0 = [] ∧ abcRepNat 1 = [1] ∧ abcRepNat 2 = [2] ∧ abcRepNat 3 = [1, 0] ∧
      abcRepNat 4 = [2, 0] ∧ abcRepNat 5 = [2, 1] :=
  ⟨dtRepNat_zero _ _ _ _ _ _ _, abcSubst_nat_entry [([0], 1)], abcSubst_nat_entry [([0, 1], 2)],
   abcSubst_nat_entry [([], 2), ([0], 1)], abcSubst_nat_entry [([], 0), ([0, 1], 2)],
   abcSubst_nat_entry [([0], 2), ([0, 1], 2)]⟩
private lemma abcSubst_int_nonneg_entry {k : ℕ} (seq : List (List (Fin 3) × Fin 3))
    (hk : k ≤ 5 := by decide) (hadm : IsLetterAdmissible abcSubst 0 seq := by simp)
    (htop : 1 ≤ seq.length → admissibleTopConcat 1 seq ≠ [] := by decide)
    (heval : (abcSubst.iterWord 0 2).take k = admissibleEval abcSubst seq := by decide) :
    abcRepInt k = 0 :: admissibleDigits seq := by
  have huR := (isTwoSidedPeriodicPt_iff_halves.1 isTwoSidedPeriodicPt_abcTwoSidedPoint.1).2
  have hinf := huR.infPrefix_iterWord_of_modEq isNonerasing_abcSubst
    isTwoSidedPeriodicPt_abcTwoSidedPoint.2.2.1 (by simp [Nat.ModEq] : 2 ≡ 0 [MOD 1])
  have hlen6 : (abcSubst.iterWord 0 2).length = 6 := by decide
  have ht := congrArg (List.take k) hinf
  rw [List.infPrefix_take, Nat.min_eq_left (by omega)] at ht
  have heq := dtRepRightSeq_unique isSubstitution_abcSubst isTwoSidedPeriodicPt_abcTwoSidedPoint.1
    isTwoSidedPeriodicPt_abcTwoSidedPoint.2 zero_lt_one (by simp [Nat.ModEq, Nat.mod_one]) hadm
    htop (ht.trans heval)
  dsimp only [abcRepInt]
  rw [dtRepInt_nonneg _ _ _ _ _ _ _ _ _ _ (Int.natCast_nonneg k), Int.toNat_natCast, ← heq]
private lemma abcSubst_int_neg_entry {n : ℤ} (seq : List (List (Fin 3) × Fin 3))
    (hn : n ≤ -1 := by decide) (hadm : IsLetterAdmissible abcSubst 2 seq := by simp)
    (htop : 1 ≤ seq.length → admissibleEval abcSubst (admissibleTopBlock 1 seq) ++
      [admissibleHeadLetter 2 (admissibleTopBlock 1 seq)] ≠ abcSubst.iterWord 2 1 := by decide)
    (hbound : -((abcSubst.iterWord 2 seq.length).length : ℤ) ≤ n := by decide)
    (heval : (abcSubst.iterWord 2 seq.length).take
      (((abcSubst.iterWord 2 seq.length).length : ℤ) + n).toNat =
      admissibleEval abcSubst seq := by decide) :
    abcRepInt n = 1 :: admissibleDigits seq := by
  have huL := (isTwoSidedPeriodicPt_iff_halves.1 isTwoSidedPeriodicPt_abcTwoSidedPoint.1).1
  have hmod1 : seq.length ≡ 0 [MOD 1] := by simp [Nat.ModEq, Nat.mod_one]
  have hsuff := huL.leftSuffix_iterWord_of_modEq isNonerasing_abcSubst
    isTwoSidedPeriodicPt_abcTwoSidedPoint.2.1 hmod1
  have hint : leftInterval ((expandLeftInf abcSubst)^[0] (leftHalf abcTwoSidedPoint))
      (-((abcSubst.iterWord 2 seq.length).length : ℤ)) (n - 1) (by omega) =
      admissibleEval abcSubst seq := by
    simp only [Function.iterate_zero_apply] at hsuff ⊢
    rw [leftInterval_neg_eq_take_leftSuffix (leftHalf abcTwoSidedPoint) _ hn hbound, hsuff, heval]
  have heq := dtRepLeftSeq_unique isSubstitution_abcSubst isTwoSidedPeriodicPt_abcTwoSidedPoint.1
    isTwoSidedPeriodicPt_abcTwoSidedPoint.2 zero_lt_one hn hmod1 hadm htop ⟨hbound, hint⟩
  dsimp only [abcRepInt]; rw [dtRepInt_neg _ _ _ _ _ _ _ _ _ _ (by omega : n < 0), ← heq]
/-- Complete benchmark table of representations `-5 ≤ n ≤ 5` in `dtRepInt` for `abcSubst`. -/
theorem dtRepInt_abcSubst_table :
    abcRepInt (-5) = [1, 0, 0] ∧ abcRepInt (-4) = [1, 0, 1] ∧ abcRepInt (-3) = [1, 0, 2] ∧
      abcRepInt (-2) = [1, 0] ∧ abcRepInt (-1) = [1] ∧ abcRepInt 0 = [0] ∧
      abcRepInt 1 = [0, 1] ∧ abcRepInt 2 = [0, 2] ∧ abcRepInt 3 = [0, 1, 0] ∧
      abcRepInt 4 = [0, 2, 0] ∧ abcRepInt 5 = [0, 2, 1] :=
  ⟨abcSubst_int_neg_entry [([], 0), ([], 0)], abcSubst_int_neg_entry [([0], 1), ([], 0)],
   abcSubst_int_neg_entry [([0, 1], 2), ([], 0)], abcSubst_int_neg_entry [([], 0)],
   abcSubst_int_neg_entry [] (htop := fun h ↦ by simp at h),
   abcSubst_int_nonneg_entry [] (htop := fun h ↦ by simp at h),
   abcSubst_int_nonneg_entry [([0], 1)], abcSubst_int_nonneg_entry [([0, 1], 2)],
   abcSubst_int_nonneg_entry [([], 2), ([0], 1)], abcSubst_int_nonneg_entry [([], 0), ([0, 1], 2)],
   abcSubst_int_nonneg_entry [([0], 2), ([0, 1], 2)]⟩
/-- The Dumont–Thomas numeration system over `ℕ` associated with `abcSubst` is not positional. -/
theorem not_isPositionalNat_abcSubst : ¬ IsPositionalNat abcRepNat := by
  rw [(isPrimitiveMorph_abcSubst.isMinimalAlphabetNat 0).isPositionalNat_dtRepNat_iff
    isSubstitution_abcSubst isGrowingLetter_abcSubst_zero
    isRightFixedPt_abcRightFixedPoint abcRightFixedPoint_zero]
  intro hconst
  have heq := hconst 1 0 ⟨0, [], [1, 2], by decide, rfl⟩ 1 ⟨0, [0], [2], by decide, rfl⟩
  revert heq; decide
/-- The Dumont–Thomas complement numeration system over `ℤ` for `abcSubst` is not positional. -/
theorem not_isPositionalInt_abcSubst : ¬ IsPositionalInt abcRepInt := by
  rintro ⟨_, U, V, hUV⟩; have h3 := hUV 3; have h4 := hUV 4
  rcases dtRepInt_abcSubst_table with ⟨_, _, _, _, _, _, _, _, heq3, heq4, _⟩
  rw [heq3] at h3; rw [heq4] at h4
  simp only [evalPosInt_zero_cons, evalPosNat_cons, evalPosNat_nil, List.length_singleton,
    List.length_nil] at h3 h4; omega

end FixedPointCase

/-! ### 2. Unique Decomposition for Fabre-Like Substitutions and Period-3 Counterexample -/

section UniqueDecomposition

private lemma exists_admissible_of_treeNode_isSome {A : Type*} (μ : WordMorphism A) (a : A)
    (w : List ℕ) (hw : (treeNode μ a w).isSome = true) :
    ∃ seq : List (List A × A), IsLetterAdmissible μ a seq ∧ admissibleDigits seq = w ∧
      (w.head? ≠ some 0 → w ≠ [] → admissibleTopWord seq ≠ []) := by
  induction w generalizing a with
  | nil => exact ⟨[], trivial, rfl, fun _ hne ↦ absurd rfl hne⟩
  | cons d u ih =>
    simp only [treeNode_cons] at hw; obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hw
    obtain ⟨b, hb, hcu⟩ := Option.bind_eq_some_iff.1 hc
    obtain ⟨hd_lt, rfl⟩ := List.getElem?_eq_some_iff.1 hb
    obtain ⟨rest, hrest_adm, hrest_dig, _⟩ :=
      ih (μ.mapLetter a)[d] (Option.isSome_iff_exists.2 ⟨c, hcu⟩)
    let m := (μ.mapLetter a).take d; have hm_len : m.length = d := List.length_take_of_le hd_lt.le
    have hm_pref : m ++ [(μ.mapLetter a)[d]] <+: μ.mapLetter a := by
      have htake : (μ.mapLetter a).take (d + 1) = m ++ [(μ.mapLetter a)[d]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hd_lt, Option.toList_some]
      rw [← htake]; exact List.take_prefix _ _
    refine ⟨rest ++ [(m, (μ.mapLetter a)[d])],
      (isLetterAdmissible_append_singleton μ a rest m _).2 ⟨hm_pref, hrest_adm⟩,
      by rw [admissibleDigits_append_singleton, hm_len, hrest_dig], fun hhead _ ↦ ?_⟩
    rw [admissibleTopWord_append_singleton]; dsimp only
    intro hm_nil; rw [hm_nil, List.length_nil] at hm_len; exact hhead (by simp [hm_len])

/-- A digit word `w : List ℕ` lies in the range of `dtRepNat` iff `w` is a valid path in `𝒯_{μ,a}`
and `w` does not begin with `0`. -/
theorem exists_dtRepNat_eq_iff {A : Type*} {μ : WordMorphism A} (hμ : IsSubstitution μ)
    {a : A} (ha : IsGrowingLetter μ a) {u : ℕ → A} (hu : IsRightFixedPt μ u) (hu0 : u 0 = a)
    (w : List ℕ) : (∃ n : ℕ, dtRepNat μ hμ a ha u hu hu0 n = w) ↔
      (treeNode μ a w).isSome = true ∧ w.head? ≠ some 0 := by
  constructor
  · rintro ⟨n, rfl⟩; by_cases hn : n = 0; · subst hn; simp
    · obtain ⟨seq, hadm, htop, _, _, hrep⟩ :=
        dtRepNat_eq_admissibleDigits hμ ha hu hu0 (by omega : 1 ≤ n)
      rw [hrep]; refine ⟨by rw [treeNode_admissibleDigits hadm]; rfl, ?_⟩
      have hseq_ne := ne_nil_of_admissibleTopWord_ne_nil htop
      rw [← List.dropLast_append_getLast hseq_ne] at htop ⊢
      rw [admissibleTopWord_append_singleton] at htop
      rw [admissibleDigits_append_singleton]; simp [List.length_eq_zero_iff.not.2 htop]
  · rintro ⟨hsome, hhead⟩; cases w with
    | nil => exact ⟨0, dtRepNat_zero μ hμ a ha u hu hu0⟩
    | cons d v =>
      obtain ⟨seq, hadm, hdig, htop_imp⟩ := exists_admissible_of_treeNode_isSome μ a (d :: v) hsome
      have htop := htop_imp hhead (List.cons_ne_nil d v)
      have hseq_ne := ne_nil_of_admissibleTopWord_ne_nil htop
      have hpos : 1 ≤ (admissibleEval μ seq).length := by
        rw [← List.dropLast_append_getLast hseq_ne] at htop ⊢
        rw [admissibleTopWord_append_singleton] at htop
        rw [admissibleEval_append_singleton, List.length_append]
        have := (hμ.isNonerasing.pow seq.dropLast.length).length_expand_pos_of_ne_nil htop; omega
      have hinf := infPrefix_eq_admissibleEval_of_isRightFixedPt hμ.isNonerasing hu hu0 hadm
      obtain ⟨seq₀, _, _, _, huniq, hrep⟩ := dtRepNat_eq_admissibleDigits hμ ha hu hu0 hpos
      exact ⟨(admissibleEval μ seq).length, by rw [hrep, ← huniq seq hadm htop hinf, hdig]⟩
/-- If `TreeSameShape μ a μ' a'`, then the `dtRepNat` systems of `(μ, a)` and `(μ', a')` assign
the exact same digit word to every `n : ℕ`. -/
theorem TreeSameShape.dtRepNat_eq {A B : Type*} {μ : WordMorphism A} (hμ : IsSubstitution μ)
    {a : A} (ha : IsGrowingLetter μ a) {u : ℕ → A} (hu : IsRightFixedPt μ u) (hu0 : u 0 = a)
    {μ' : WordMorphism B} (hμ' : IsSubstitution μ') {a' : B} (ha' : IsGrowingLetter μ' a')
    {u' : ℕ → B} (hu' : IsRightFixedPt μ' u') (hu0' : u' 0 = a')
    (hshape : TreeSameShape μ a μ' a') (n : ℕ) :
    dtRepNat μ hμ a ha u hu hu0 n = dtRepNat μ' hμ' a' ha' u' hu' hu0' n := by
  by_cases hn : n = 0; · subst hn; simp
  · obtain ⟨seq, hadm, htop, heval, _, hrep⟩ :=
      dtRepNat_eq_admissibleDigits hμ ha hu hu0 (by omega : 1 ≤ n)
    let w := admissibleDigits seq
    have hsome : (treeNode μ a w).isSome = true := by
      dsimp only [w]; rw [treeNode_admissibleDigits hadm]; rfl
    have hhead := ((exists_dtRepNat_eq_iff hμ ha hu hu0 w).1 ⟨n, hrep⟩).2
    have hw_ne : w ≠ [] := fun hnil ↦ ne_nil_of_admissibleTopWord_ne_nil htop
      (List.length_eq_zero_iff.1 (by simpa [w] using congrArg List.length hnil))
    obtain ⟨seq', hadm', hdig', htop_imp'⟩ :=
      exists_admissible_of_treeNode_isSome μ' a' w ((hshape w).1 hsome)
    have hcol_eq : (admissibleEval μ' seq').length = n := by
      calc (admissibleEval μ' seq').length
          = treeColumn μ' a' (admissibleDigits seq') := (treeColumn_admissibleDigits hadm').symm
        _ = treeColumn μ a w := by rw [hdig', ← hshape.treeColumn_eq w]
        _ = (admissibleEval μ seq).length := treeColumn_admissibleDigits hadm
        _ = n := by rw [← heval, List.length_infPrefix]
    have hinf' : List.infPrefix u' n = admissibleEval μ' seq' :=
      hcol_eq ▸ infPrefix_eq_admissibleEval_of_isRightFixedPt hμ'.isNonerasing hu' hu0' hadm'
    obtain ⟨seq₀', _, _, _, huniq', hrep'⟩ :=
      dtRepNat_eq_admissibleDigits hμ' ha' hu' hu0' (by omega : 1 ≤ n)
    rw [hrep, hrep', ← huniq' seq' hadm' (htop_imp' hhead hw_ne) hinf', hdig']
/-- If two Fabre-like substitutions `(μ, a)` and `(μ', a')` satisfy `|μ^ℓ(a)| = |μ'^ℓ(a')|` for all
`ℓ : ℕ`, then their `dtRepNat` systems represent every `n : ℕ` by the same digit word. -/
theorem IsFabreLike.dtRepNat_eq_of_length_iterWord_eq {A B : Type*}
    {μ : WordMorphism A} (hμ : IsSubstitution μ) {a : A} (ha : IsGrowingLetter μ a)
    {u : ℕ → A} (hu : IsRightFixedPt μ u) (hu0 : u 0 = a)
    {μ' : WordMorphism B} (hμ' : IsSubstitution μ') {a' : B} (ha' : IsGrowingLetter μ' a')
    {u' : ℕ → B} (hu' : IsRightFixedPt μ' u') (hu0' : u' 0 = a')
    (hf : IsFabreLike μ a) (hf' : IsFabreLike μ' a')
    (hlen : ∀ ℓ : ℕ, (μ.iterWord a ℓ).length = (μ'.iterWord a' ℓ).length) (n : ℕ) :
    dtRepNat μ hμ a ha u hu hu0 n = dtRepNat μ' hμ' a' ha' u' hu' hu0' n :=
  ((hf.treeSameShape_iff_length_iterWord_eq hf').2 hlen).dtRepNat_eq hμ ha hu hu0 hμ' ha' hu'
    hu0' n
/-- Unique decomposition for Fabre-like substitutions: if two Fabre-like Dumont–Thomas numeration
systems over `ℕ` share a common positional weight sequence `U`, then their representation maps
coincide for every `n : ℕ`. -/
theorem IsFabreLike.dtRepNat_eq_of_same_weights {A B : Type*}
    {μ : WordMorphism A} (hμ : IsSubstitution μ) {a : A} (ha : IsGrowingLetter μ a)
    {u : ℕ → A} (hu : IsRightFixedPt μ u) (hu0 : u 0 = a)
    {μ' : WordMorphism B} (hμ' : IsSubstitution μ') {a' : B} (ha' : IsGrowingLetter μ' a')
    {u' : ℕ → B} (hu' : IsRightFixedPt μ' u') (hu0' : u' 0 = a')
    (hf : IsFabreLike μ a) (hf' : IsFabreLike μ' a')
    (hU : ∃ U : ℕ → ℕ,
      (∀ n : ℕ, evalPosNat U (dtRepNat μ hμ a ha u hu hu0 n) = n) ∧
      (∀ n : ℕ, evalPosNat U (dtRepNat μ' hμ' a' ha' u' hu' hu0' n) = n)) (n : ℕ) :
    dtRepNat μ hμ a ha u hu hu0 n = dtRepNat μ' hμ' a' ha' u' hu' hu0' n := by
  obtain ⟨U, hU₁, hU₂⟩ := hU
  refine hf.dtRepNat_eq_of_length_iterWord_eq hμ ha hu hu0 hμ' ha' hu' hu0' hf' (fun ℓ ↦ ?_) n
  rw [← hf.eq_length_iterWord_of_evalPosNat_dtRepNat hμ ha hu hu0 hU₁ ℓ,
    ← hf'.eq_length_iterWord_of_evalPosNat_dtRepNat hμ' ha' hu' hu0' hU₂ ℓ]

/-! ### Periodic Dumont–Thomas Numeration over `ℕ` and the 7-Letter Counterexample -/

/-- The Dumont–Thomas representation map `ℕ → List ℕ` associated with a substitution `μ`, a
right-infinite periodic point `u` of period `p` with growing seed `u 0 = a`, and residue `r < p`. -/
noncomputable def dtRepNatPeriodic {A : Type*} (μ : WordMorphism A) (hμ : IsSubstitution μ)
    (a : A) (ha : IsGrowingLetter μ a) (p : ℕ) (u : ℕ → A) (hu : IsRightPeriodicPt μ p u)
    (hu0 : u 0 = a) (r : ℕ) (hr : r < p) (n : ℕ) : List ℕ :=
  admissibleDigits (Classical.choose
    (existsUnique_letterAdmissible_rightPeriodic_modEq hμ ha hu hu0 hr n))
/-- Definitional unfolding of `dtRepNatPeriodic`. -/
theorem dtRepNatPeriodic_def {A : Type*} (μ : WordMorphism A) (hμ : IsSubstitution μ)
    (a : A) (ha : IsGrowingLetter μ a) (p : ℕ) (u : ℕ → A) (hu : IsRightPeriodicPt μ p u)
    (hu0 : u 0 = a) (r : ℕ) (hr : r < p) (n : ℕ) :
    dtRepNatPeriodic μ hμ a ha p u hu hu0 r hr n =
      admissibleDigits (Classical.choose
        (existsUnique_letterAdmissible_rightPeriodic_modEq hμ ha hu hu0 hr n)) := rfl
/-- Existence specification for the `a`-admissible sequence underlying `dtRepNatPeriodic`. -/
theorem dtRepNatPeriodic_exists_admissible {A : Type*} {μ : WordMorphism A}
    (hμ : IsSubstitution μ) {a : A} (ha : IsGrowingLetter μ a) {p : ℕ} {u : ℕ → A}
    (hu : IsRightPeriodicPt μ p u) (hu0 : u 0 = a) {r : ℕ} (hr : r < p) (n : ℕ) :
    ∃ seq : List (List A × A),
      seq.length ≡ r [MOD p] ∧ IsLetterAdmissible μ a seq ∧
        (p ≤ seq.length → admissibleTopConcat p seq ≠ []) ∧
        List.infPrefix ((expandRightInf μ)^[r] u) n = admissibleEval μ seq ∧
        dtRepNatPeriodic μ hμ a ha p u hu hu0 r hr n = admissibleDigits seq :=
  let hex := existsUnique_letterAdmissible_rightPeriodic_modEq hμ ha hu hu0 hr n
  ⟨Classical.choose hex, (Classical.choose_spec hex).1.1, (Classical.choose_spec hex).1.2.1,
    (Classical.choose_spec hex).1.2.2.1, (Classical.choose_spec hex).1.2.2.2, rfl⟩
/-- Uniqueness characterization of `dtRepNatPeriodic`. -/
theorem dtRepNatPeriodic_eq_of_admissible {A : Type*} {μ : WordMorphism A} (hμ : IsSubstitution μ)
    {a : A} (ha : IsGrowingLetter μ a) {p : ℕ} {u : ℕ → A} (hu : IsRightPeriodicPt μ p u)
    (hu0 : u 0 = a) {r : ℕ} (hr : r < p) {n : ℕ} {seq : List (List A × A)}
    (hmod : seq.length ≡ r [MOD p]) (hadm : IsLetterAdmissible μ a seq)
    (htop : p ≤ seq.length → admissibleTopConcat p seq ≠ [])
    (heval : List.infPrefix ((expandRightInf μ)^[r] u) n = admissibleEval μ seq) :
    dtRepNatPeriodic μ hμ a ha p u hu hu0 r hr n = admissibleDigits seq := by
  have hex := existsUnique_letterAdmissible_rightPeriodic_modEq hμ ha hu hu0 hr n
  rw [dtRepNatPeriodic_def, ← (Classical.choose_spec hex).2 seq ⟨hmod, hadm, htop, heval⟩]
/-- At `r = 0`, `dtRepNatPeriodic` represents `0` by the empty word `[]`. -/
@[simp] theorem dtRepNatPeriodic_zero_zero {A : Type*} (μ : WordMorphism A) (hμ : IsSubstitution μ)
    (a : A) (ha : IsGrowingLetter μ a) (p : ℕ) (u : ℕ → A) (hu : IsRightPeriodicPt μ p u)
    (hu0 : u 0 = a) : dtRepNatPeriodic μ hμ a ha p u hu hu0 0 hu.1 0 = [] :=
  dtRepNatPeriodic_eq_of_admissible (seq := []) hμ ha hu hu0 hu.1 (by simp [Nat.ModEq]) trivial
    (fun h ↦ by have := hu.1; simp at h; omega)
    (by simp only [Function.iterate_zero_apply, List.infPrefix_zero, admissibleEval_nil])
private lemma admissibleDigits_le_maxSubstDigit {A : Type*} {μ : WordMorphism A}
    (hμ : IsSubstitution μ) {a : A} {seq : List (List A × A)} (hadm : IsLetterAdmissible μ a seq) :
    ∀ d ∈ admissibleDigits seq, d ≤ maxSubstDigit μ hμ := by
  induction seq with
  | nil => simp
  | cons q rest ih =>
    rw [isLetterAdmissible_cons] at hadm
    simp only [admissibleDigits_cons, List.mem_append, List.mem_singleton]
    rintro d (hd | rfl)
    · exact ih hadm.2 d hd
    · have hlen := hadm.1.length_le; simp only [List.length_append, List.length_singleton] at hlen
      exact le_trans (by omega) (le_maxSubstDigit hμ (admissibleHeadLetter a rest))
/-- Every digit in `dtRepNatPeriodic` is bounded above by `maxSubstDigit μ hμ`. -/
theorem dtRepNatPeriodic_digit_le {A : Type*} {μ : WordMorphism A} (hμ : IsSubstitution μ)
    {a : A} (ha : IsGrowingLetter μ a) {p : ℕ} {u : ℕ → A} (hu : IsRightPeriodicPt μ p u)
    (hu0 : u 0 = a) {r : ℕ} (hr : r < p) (n : ℕ) :
    ∀ d ∈ dtRepNatPeriodic μ hμ a ha p u hu hu0 r hr n, d ≤ maxSubstDigit μ hμ := by
  obtain ⟨seq, _, hadm, _, _, hrep⟩ := dtRepNatPeriodic_exists_admissible hμ ha hu hu0 hr n
  rw [hrep]; exact admissibleDigits_le_maxSubstDigit hμ hadm

/-- Parameterized 7-letter substitution family on `Fin 7` (`swap = false` gives `a ↦ bcd`,
`swap = true` gives `a ↦ cbd`, with `b ↦ ef, c ↦ eeg, d ↦ d, e ↦ ad, f ↦ aad, g ↦ a`). -/
def nonUniqueDecompSubst (swap : Bool) : WordMorphism (Fin 7) :=
  ⟨fun
    | 0 => if swap then [2, 1, 3] else [1, 2, 3]
    | 1 => [4, 5] | 2 => [4, 4, 6] | 3 => [3] | 4 => [0, 3] | 5 => [0, 0, 3] | 6 => [0]⟩
/-- First 7-letter substitution `μ` (`a ↦ bcd, b ↦ ef, c ↦ eeg, d ↦ d, e ↦ ad, f ↦ aad, g ↦ a`). -/
abbrev nonUniqueDecompSubst1 : WordMorphism (Fin 7) := nonUniqueDecompSubst false
/-- Second 7-letter substitution `μ'` (`a ↦ cbd`, agreeing with `μ` on `b, c, d, e, f, g`). -/
abbrev nonUniqueDecompSubst2 : WordMorphism (Fin 7) := nonUniqueDecompSubst true
/-- Common positional weight sequence `U` (`1, 2, 5, 11, 12, 35, 71, 72, 215, ...`) shared by the
period-3 Dumont–Thomas numeration systems of `nonUniqueDecompSubst1` and `nonUniqueDecompSubst2`. -/
def nonUniqueDecompWeight (ℓ : ℕ) : ℕ :=
  match ℓ % 3 with
  | 0 => 2 * 6 ^ (ℓ / 3) - 1 | 1 => 2 * 6 ^ (ℓ / 3) | _ => 6 ^ (ℓ / 3 + 1) - 1
private lemma nonUniqueDecompWeight_steps (m : ℕ) :
    nonUniqueDecompWeight (3 * m) = 2 * 6 ^ m - 1 ∧
      nonUniqueDecompWeight (3 * m + 1) = 2 * 6 ^ m ∧
      nonUniqueDecompWeight (3 * m + 2) = 6 ^ (m + 1) - 1 := by
  have hm0 : (3 * m) % 3 = 0 ∧ (3 * m) / 3 = m := ⟨by omega, by omega⟩
  have hm1 : (3 * m + 1) % 3 = 1 ∧ (3 * m + 1) / 3 = m := ⟨by omega, by omega⟩
  have hm2 : (3 * m + 2) % 3 = 2 ∧ (3 * m + 2) / 3 = m := ⟨by omega, by omega⟩
  simp [nonUniqueDecompWeight, hm0.1, hm0.2, hm1.1, hm1.2, hm2.1, hm2.2]
private lemma isNonerasing_nonUniqueDecompSubst (swap : Bool) :
    IsNonerasing (nonUniqueDecompSubst swap) := fun x ↦ by cases swap <;> fin_cases x <;> decide
private lemma length_expand_count_zero_three {μ : WordMorphism (Fin 7)}
    (h3 : ∀ k : ℕ, (μ.iterWord 3 k).length = 1) (k : ℕ) (w : List (Fin 7))
    (hw : ∀ x ∈ w, x = 0 ∨ x = 3) :
    ((μ.pow k).expand w).length = w.count 0 * (μ.iterWord 0 k).length + w.count 3 := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    have hxs := ih fun y hy ↦ hw y (List.mem_cons_of_mem x hy)
    rcases hw x List.mem_cons_self with rfl | rfl
    · simp only [WordMorphism.expand_cons, List.length_append,
        ← WordMorphism.iterWord_eq_mapLetter_pow, hxs, List.count_cons_self,
        List.count_cons_of_ne (by decide : (0 : Fin 7) ≠ 3), Nat.succ_mul]; omega
    · simp only [WordMorphism.expand_cons, List.length_append,
        ← WordMorphism.iterWord_eq_mapLetter_pow, h3 k, hxs,
        List.count_cons_of_ne (by decide : (3 : Fin 7) ≠ 0), List.count_cons_self]; omega
private lemma nonUniqueDecomp_lengths (swap : Bool) (m : ℕ) :
    let μ := nonUniqueDecompSubst swap
    (μ.iterWord 0 (3 * m)).length = nonUniqueDecompWeight (3 * m) ∧
      (μ.iterWord 4 (3 * m + 1)).length = nonUniqueDecompWeight (3 * m + 1) ∧
      (μ.iterWord 1 (3 * m + 2)).length = nonUniqueDecompWeight (3 * m + 2) ∧
      (μ.iterWord 2 (3 * m + 2)).length = nonUniqueDecompWeight (3 * m + 2) := by
  let μ := nonUniqueDecompSubst swap
  have hlen3 : ∀ k : ℕ, (μ.iterWord 3 k).length = 1 := fun k ↦ by
    have h3 : μ.iterWord 3 k = [3] := by
      induction k with | zero => simp | succ k ih => rw [WordMorphism.iterWord_succ, ih]; rfl
    rw [h3]; rfl
  have hpos6 : ∀ k : ℕ, 1 ≤ 6 ^ k := fun k ↦ Nat.one_le_pow k 6 (by decide)
  have hw3 : (∀ x ∈ μ.iterWord 0 3, x = 0 ∨ x = 3) ∧
      (μ.iterWord 0 3).count 0 = 6 ∧ (μ.iterWord 0 3).count 3 = 5 := by
    dsimp only [μ]; cases swap <;> decide
  have hb2 : (∀ x ∈ μ.iterWord 1 2, x = 0 ∨ x = 3) ∧
      (μ.iterWord 1 2).count 0 = 3 ∧ (μ.iterWord 1 2).count 3 = 2 := by
    dsimp only [μ]; cases swap <;> decide
  have hc2 : (∀ x ∈ μ.iterWord 2 2, x = 0 ∨ x = 3) ∧
      (μ.iterWord 2 2).count 0 = 3 ∧ (μ.iterWord 2 2).count 3 = 2 := by
    dsimp only [μ]; cases swap <;> decide
  have h0 : ∀ k : ℕ, (μ.iterWord 0 (3 * k)).length = 2 * 6 ^ k - 1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, iterWord_add, length_expand_count_zero_three hlen3 (3 * k) _ hw3.1,
        hw3.2.1, hw3.2.2, ih, pow_succ']; have := hpos6 k; omega
  obtain ⟨hs0, hs1, hs2⟩ := nonUniqueDecompWeight_steps m; have hm := hpos6 m
  refine ⟨by rw [h0 m, hs0], ?_, ?_, ?_⟩
  · have h4 : μ.mapLetter 4 = [0, 3] := rfl
    rw [iterWord_add, WordMorphism.iterWord_one, h4, WordMorphism.expand_cons,
      WordMorphism.expand_singleton, List.length_append, ← WordMorphism.iterWord_eq_mapLetter_pow,
      ← WordMorphism.iterWord_eq_mapLetter_pow, h0 m, hlen3 (3 * m), hs1]; omega
  · rw [iterWord_add, length_expand_count_zero_three hlen3 (3 * m) _ hb2.1, hb2.2.1, hb2.2.2,
      h0 m, hs2, pow_succ']; omega
  · rw [iterWord_add, length_expand_count_zero_three hlen3 (3 * m) _ hc2.1, hc2.2.1, hc2.2.2,
      h0 m, hs2, pow_succ']; omega
private lemma isGrowingLetter_nonUniqueDecompSubst_zero (swap : Bool) :
    IsGrowingLetter (nonUniqueDecompSubst swap) 0 := by
  refine (isNonerasing_nonUniqueDecompSubst swap).isGrowingLetter_iff.2 fun N ↦ ⟨3 * (N + 1), ?_⟩
  rw [(nonUniqueDecomp_lengths swap (N + 1)).1, (nonUniqueDecompWeight_steps (N + 1)).1]
  have := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 6) (N + 1)); omega
/-- `0` is a growing letter for `nonUniqueDecompSubst1`. -/
theorem isGrowingLetter_nonUniqueDecompSubst1_zero :
    IsGrowingLetter nonUniqueDecompSubst1 0 := isGrowingLetter_nonUniqueDecompSubst_zero false
/-- `0` is a growing letter for `nonUniqueDecompSubst2`. -/
theorem isGrowingLetter_nonUniqueDecompSubst2_zero :
    IsGrowingLetter nonUniqueDecompSubst2 0 := isGrowingLetter_nonUniqueDecompSubst_zero true
/-- `nonUniqueDecompSubst1` is a substitution. -/
theorem isSubstitution_nonUniqueDecompSubst1 : IsSubstitution nonUniqueDecompSubst1 :=
  ⟨inferInstance, isNonerasing_nonUniqueDecompSubst false, 0,
    isGrowingLetter_nonUniqueDecompSubst1_zero⟩
/-- `nonUniqueDecompSubst2` is a substitution. -/
theorem isSubstitution_nonUniqueDecompSubst2 : IsSubstitution nonUniqueDecompSubst2 :=
  ⟨inferInstance, isNonerasing_nonUniqueDecompSubst true, 0,
    isGrowingLetter_nonUniqueDecompSubst2_zero⟩
/-- Existence of the right-infinite periodic point of period `3` starting at `0` for
`nonUniqueDecompSubst1`. -/
theorem exists_nonUniqueDecompPoint1 :
    ∃ u : ℕ → Fin 7, IsRightPeriodicPt nonUniqueDecompSubst1 3 u ∧ u 0 = 0 :=
  (isNonerasing_nonUniqueDecompSubst false).exists_isRightPeriodicPt
    isGrowingLetter_nonUniqueDecompSubst1_zero (by decide)
    (by decide : [0] <+: nonUniqueDecompSubst1.iterWord 0 3)
/-- Right-infinite periodic point `u` of period `3` starting at `0` for `nonUniqueDecompSubst1`. -/
noncomputable def nonUniqueDecompPoint1 : ℕ → Fin 7 :=
  Classical.choose exists_nonUniqueDecompPoint1
/-- `nonUniqueDecompPoint1` has period `3` and starts at `0`. -/
theorem isRightPeriodicPt_nonUniqueDecompPoint1 :
    IsRightPeriodicPt nonUniqueDecompSubst1 3 nonUniqueDecompPoint1 ∧
      nonUniqueDecompPoint1 0 = 0 := Classical.choose_spec exists_nonUniqueDecompPoint1
/-- Existence of the right-infinite periodic point of period `3` starting at `0` for
`nonUniqueDecompSubst2`. -/
theorem exists_nonUniqueDecompPoint2 :
    ∃ u : ℕ → Fin 7, IsRightPeriodicPt nonUniqueDecompSubst2 3 u ∧ u 0 = 0 :=
  (isNonerasing_nonUniqueDecompSubst true).exists_isRightPeriodicPt
    isGrowingLetter_nonUniqueDecompSubst2_zero (by decide)
    (by decide : [0] <+: nonUniqueDecompSubst2.iterWord 0 3)
/-- Right-infinite periodic point `u'` of period `3` starting at `0` for `nonUniqueDecompSubst2`. -/
noncomputable def nonUniqueDecompPoint2 : ℕ → Fin 7 :=
  Classical.choose exists_nonUniqueDecompPoint2
/-- `nonUniqueDecompPoint2` has period `3` and starts at `0`. -/
theorem isRightPeriodicPt_nonUniqueDecompPoint2 :
    IsRightPeriodicPt nonUniqueDecompSubst2 3 nonUniqueDecompPoint2 ∧
      nonUniqueDecompPoint2 0 = 0 := Classical.choose_spec exists_nonUniqueDecompPoint2
/-- Period-3 (`r = 0`) Dumont–Thomas representation map `ℕ → List ℕ` for `nonUniqueDecompSubst1`. -/
noncomputable abbrev nonUniqueDecompRep1 : ℕ → List ℕ :=
  dtRepNatPeriodic nonUniqueDecompSubst1 isSubstitution_nonUniqueDecompSubst1 0
    isGrowingLetter_nonUniqueDecompSubst1_zero 3 nonUniqueDecompPoint1
    isRightPeriodicPt_nonUniqueDecompPoint1.1 isRightPeriodicPt_nonUniqueDecompPoint1.2
    0 (by decide)
/-- Period-3 (`r = 0`) Dumont–Thomas representation map `ℕ → List ℕ` for `nonUniqueDecompSubst2`. -/
noncomputable abbrev nonUniqueDecompRep2 : ℕ → List ℕ :=
  dtRepNatPeriodic nonUniqueDecompSubst2 isSubstitution_nonUniqueDecompSubst2 0
    isGrowingLetter_nonUniqueDecompSubst2_zero 3 nonUniqueDecompPoint2
    isRightPeriodicPt_nonUniqueDecompPoint2.1 isRightPeriodicPt_nonUniqueDecompPoint2.2
    0 (by decide)

private lemma prefix_singleton_eq_take_getElem {X : Type*} {m l : List X} {a : X}
    (h : m ++ [a] <+: l) : ∃ d : Fin l.length, m = l.take d.1 ∧ a = l[d.1] := by
  have hlt : m.length < l.length := by have := h.length_le; simp at this; omega
  have hm_eq : m = l.take m.length := by
    rcases h with ⟨t, ht⟩; rw [← ht, List.append_assoc, List.take_left]
  have ha_eq : a = l[m.length] := by simpa using h.getElem (by simp : m.length < (m ++ [a]).length)
  exact ⟨⟨m.length, hlt⟩, hm_eq, ha_eq⟩
private lemma nonUniqueDecomp_layer_steps (swap : Bool) :
    (∀ x : Fin 7, x ∈ ([0, 3] : List (Fin 7)) →
      ∀ d : Fin ((nonUniqueDecompSubst swap).mapLetter x).length,
        (∀ z ∈ ((nonUniqueDecompSubst swap).mapLetter x).take d.1, z = 1 ∨ z = 2) ∧
          ((nonUniqueDecompSubst swap).mapLetter x)[d.1] ∈ ([1, 2, 3] : List (Fin 7))) ∧
    (∀ x : Fin 7, x ∈ ([1, 2, 3] : List (Fin 7)) →
      ∀ d : Fin ((nonUniqueDecompSubst swap).mapLetter x).length,
        (∀ z ∈ ((nonUniqueDecompSubst swap).mapLetter x).take d.1, z = 4) ∧
          ((nonUniqueDecompSubst swap).mapLetter x)[d.1] ∈ ([3, 4, 5, 6] : List (Fin 7))) ∧
    (∀ x : Fin 7, x ∈ ([3, 4, 5, 6] : List (Fin 7)) →
      ∀ d : Fin ((nonUniqueDecompSubst swap).mapLetter x).length,
        (∀ z ∈ ((nonUniqueDecompSubst swap).mapLetter x).take d.1, z = 0) ∧
          ((nonUniqueDecompSubst swap).mapLetter x)[d.1] ∈ ([0, 3] : List (Fin 7))) := by
  refine ⟨fun x hx d ↦ ?_, fun x hx d ↦ ?_, fun x hx d ↦ ?_⟩ <;>
    revert hx d <;> fin_cases x <;> cases swap <;> decide
private lemma length_expand_eq_mul_of_forall {μ : WordMorphism (Fin 7)} (ℓ W : ℕ)
    (P : Fin 7 → Prop) (hW : ∀ z : Fin 7, P z → (μ.iterWord z ℓ).length = W)
    {m : List (Fin 7)} (hm : ∀ z ∈ m, P z) :
    ((μ.pow ℓ).expand m).length = m.length * W := by
  induction m with
  | nil => simp
  | cons z zs ih =>
    rw [WordMorphism.expand_cons, List.length_append, List.length_cons,
      ← WordMorphism.iterWord_eq_mapLetter_pow, hW z (hm z List.mem_cons_self),
      ih (fun y hy ↦ hm y (List.mem_cons_of_mem z hy)), Nat.succ_mul, Nat.add_comm _ W]
private lemma evalPosNat_nonUniqueDecomp_aux (swap : Bool) (K : ℕ) {s : Fin 7}
    (hs : s ∈ ([0, 3] : List (Fin 7))) {seq : List (List (Fin 7) × Fin 7)}
    (hlen : seq.length = 3 * K) (hadm : IsLetterAdmissible (nonUniqueDecompSubst swap) s seq) :
    evalPosNat nonUniqueDecompWeight (admissibleDigits seq) =
      (admissibleEval (nonUniqueDecompSubst swap) seq).length := by
  let μ := nonUniqueDecompSubst swap
  obtain ⟨hL2_step, hL1_step, hL0_step⟩ := nonUniqueDecomp_layer_steps swap
  induction K generalizing s seq with
  | zero => rw [List.length_eq_zero_iff.1 hlen]; simp
  | succ K ih =>
    let rest := seq.take (3 * K); let top := seq.drop (3 * K)
    have hsplit : rest ++ top = seq := List.take_append_drop (3 * K) seq
    have hrest_len : rest.length = 3 * K := by simp [rest, hlen]
    have htop_len : top.length = 3 := by simp [top, hlen]; omega
    rcases top with _ | ⟨⟨m₀, a₀⟩, _ | ⟨⟨m₁, a₁⟩, _ | ⟨⟨m₂, a₂⟩, _ | _⟩⟩⟩
    · simp at htop_len
    · simp at htop_len
    · simp at htop_len
    · have hseq_eq : seq = ((rest ++ [(m₀, a₀)]) ++ [(m₁, a₁)]) ++ [(m₂, a₂)] := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using hsplit.symm
      rw [← hsplit, isLetterAdmissible_append] at hadm; obtain ⟨htop_adm, hrest_adm⟩ := hadm
      simp only [admissibleHeadLetter_cons] at hrest_adm
      simp only [isLetterAdmissible_cons, admissibleHeadLetter_cons, admissibleHeadLetter_nil,
        isLetterAdmissible_nil, and_true] at htop_adm
      obtain ⟨hm₀_pr, hm₁_pr, hm₂_pr⟩ := htop_adm
      obtain ⟨d₂, hm₂_eq, ha₂_eq⟩ := prefix_singleton_eq_take_getElem hm₂_pr
      obtain ⟨d₁, hm₁_eq, ha₁_eq⟩ := prefix_singleton_eq_take_getElem hm₁_pr
      obtain ⟨d₀, hm₀_eq, ha₀_eq⟩ := prefix_singleton_eq_take_getElem hm₀_pr
      obtain ⟨hm₂_mem, ha₂_mem⟩ := hL2_step s hs d₂
      rw [← hm₂_eq] at hm₂_mem; rw [← ha₂_eq] at ha₂_mem
      obtain ⟨hm₁_mem, ha₁_mem⟩ := hL1_step a₂ ha₂_mem d₁
      rw [← hm₁_eq] at hm₁_mem; rw [← ha₁_eq] at ha₁_mem
      obtain ⟨hm₀_mem, ha₀_mem⟩ := hL0_step a₁ ha₁_mem d₀
      rw [← hm₀_eq] at hm₀_mem; rw [← ha₀_eq] at ha₀_mem
      obtain ⟨hL0, hL1, hL2b, hL2c⟩ := nonUniqueDecomp_lengths swap K
      have hexp₂ := length_expand_eq_mul_of_forall (μ := μ) (3 * K + 2) _ (fun z ↦ z = 1 ∨ z = 2)
        (by rintro z (rfl | rfl) <;> assumption) hm₂_mem
      have hexp₁ := length_expand_eq_mul_of_forall (μ := μ) (3 * K + 1) _ (fun z ↦ z = 4)
        (by rintro z rfl; exact hL1) hm₁_mem
      have hexp₀ := length_expand_eq_mul_of_forall (μ := μ) (3 * K) _ (fun z ↦ z = 0)
        (by rintro z rfl; exact hL0) hm₀_mem
      have hih := ih ha₀_mem hrest_len hrest_adm; rw [hseq_eq]
      simp only [admissibleDigits_append_singleton, evalPosNat_cons, List.length_cons,
        length_admissibleDigits, admissibleEval_append_singleton, List.length_append,
        List.length_nil, Nat.zero_add, hrest_len, Nat.add_assoc, hih]
      change _ = (((μ.pow (3 * K + 2)).expand m₂).length + (((μ.pow (3 * K + 1)).expand m₁).length +
        (((μ.pow (3 * K)).expand m₀).length + _)))
      rw [hexp₂, hexp₁, hexp₀]
    · simp at htop_len

/-- Positional evaluation of `nonUniqueDecompRep1` using `nonUniqueDecompWeight`. -/
theorem evalPosNat_dtRepNatPeriodic_nonUniqueDecompSubst1 (n : ℕ) :
    evalPosNat nonUniqueDecompWeight (nonUniqueDecompRep1 n) = n := by
  obtain ⟨seq, hmod, hadm, _, heval, hrep⟩ := dtRepNatPeriodic_exists_admissible
    isSubstitution_nonUniqueDecompSubst1 isGrowingLetter_nonUniqueDecompSubst1_zero
    isRightPeriodicPt_nonUniqueDecompPoint1.1 isRightPeriodicPt_nonUniqueDecompPoint1.2
    (by decide : 0 < 3) n
  obtain ⟨K, hK⟩ := Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hmod)
  dsimp only [nonUniqueDecompRep1]
  rw [hrep, evalPosNat_nonUniqueDecomp_aux false K (by decide) hK hadm]
  simpa only [Function.iterate_zero_apply, List.length_infPrefix] using
    (congrArg List.length heval).symm
/-- Positional evaluation of `nonUniqueDecompRep2` using `nonUniqueDecompWeight`. -/
theorem evalPosNat_dtRepNatPeriodic_nonUniqueDecompSubst2 (n : ℕ) :
    evalPosNat nonUniqueDecompWeight (nonUniqueDecompRep2 n) = n := by
  obtain ⟨seq, hmod, hadm, _, heval, hrep⟩ := dtRepNatPeriodic_exists_admissible
    isSubstitution_nonUniqueDecompSubst2 isGrowingLetter_nonUniqueDecompSubst2_zero
    isRightPeriodicPt_nonUniqueDecompPoint2.1 isRightPeriodicPt_nonUniqueDecompPoint2.2
    (by decide : 0 < 3) n
  obtain ⟨K, hK⟩ := Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hmod)
  dsimp only [nonUniqueDecompRep2]
  rw [hrep, evalPosNat_nonUniqueDecomp_aux true K (by decide) hK hadm]
  simpa only [Function.iterate_zero_apply, List.length_infPrefix] using
    (congrArg List.length heval).symm
/-- The `p = 3, r = 0` Dumont–Thomas system `nonUniqueDecompRep1` is positional over `ℕ`. -/
theorem isPositionalNat_dtRepNatPeriodic_nonUniqueDecompSubst1 :
    IsPositionalNat nonUniqueDecompRep1 :=
  ⟨⟨maxSubstDigit _ isSubstitution_nonUniqueDecompSubst1, dtRepNatPeriodic_digit_le _ _ _ _ _⟩,
   ⟨nonUniqueDecompWeight, evalPosNat_dtRepNatPeriodic_nonUniqueDecompSubst1⟩⟩
/-- The `p = 3, r = 0` Dumont–Thomas system `nonUniqueDecompRep2` is positional over `ℕ`. -/
theorem isPositionalNat_dtRepNatPeriodic_nonUniqueDecompSubst2 :
    IsPositionalNat nonUniqueDecompRep2 :=
  ⟨⟨maxSubstDigit _ isSubstitution_nonUniqueDecompSubst2, dtRepNatPeriodic_digit_le _ _ _ _ _⟩,
   ⟨nonUniqueDecompWeight, evalPosNat_dtRepNatPeriodic_nonUniqueDecompSubst2⟩⟩
/-- Existence of a common weight sequence evaluating both `nonUniqueDecompRep1` and
`nonUniqueDecompRep2` for all `n : ℕ`. -/
theorem exists_same_weights_dtRepNatPeriodic_nonUniqueDecomp :
    ∃ U : ℕ → ℕ, (∀ n : ℕ, evalPosNat U (nonUniqueDecompRep1 n) = n) ∧
      (∀ n : ℕ, evalPosNat U (nonUniqueDecompRep2 n) = n) :=
  ⟨nonUniqueDecompWeight, evalPosNat_dtRepNatPeriodic_nonUniqueDecompSubst1,
    evalPosNat_dtRepNatPeriodic_nonUniqueDecompSubst2⟩
private lemma nonUniqueDecomp_entry {μ : WordMorphism (Fin 7)} (hμ : IsSubstitution μ)
    (ha : IsGrowingLetter μ 0) {u : ℕ → Fin 7} (hu : IsRightPeriodicPt μ 3 u) (hu0 : u 0 = 0)
    {n : ℕ} (seq : List (List (Fin 7) × Fin 7)) (hn10 : n ≤ 10 := by decide)
    (hlen11 : (μ.iterWord 0 3).length = 11 := by decide)
    (hmod : seq.length ≡ 0 [MOD 3] := by decide)
    (hadm : IsLetterAdmissible μ 0 seq := by simp [nonUniqueDecompSubst])
    (htop : 3 ≤ seq.length → admissibleTopConcat 3 seq ≠ [] := by decide)
    (heval : (μ.iterWord 0 3).take n = admissibleEval μ seq := by decide) :
    dtRepNatPeriodic μ hμ 0 ha 3 u hu hu0 0 (by decide) n = admissibleDigits seq := by
  have ht := congrArg (List.take n)
    (hu.infPrefix_iterWord_of_modEq hμ.isNonerasing hu0 (by simp [Nat.ModEq] : 3 ≡ 0 [MOD 3]))
  rw [List.infPrefix_take, Nat.min_eq_left (by omega)] at ht
  exact dtRepNatPeriodic_eq_of_admissible hμ ha hu hu0 (by decide) hmod hadm htop (ht.trans heval)
/-- Explicit differing representations `rep 4 = [0, 1, 2]`, `rep' 4 = [0, 2, 0]`,
`rep 9 = [1, 2, 0]`, and `rep' 9 = [1, 1, 2]` in `nonUniqueDecompRep1` and `nonUniqueDecompRep2`. -/
theorem dtRepNatPeriodic_nonUniqueDecomp_values :
    nonUniqueDecompRep1 4 = [0, 1, 2] ∧ nonUniqueDecompRep2 4 = [0, 2, 0] ∧
      nonUniqueDecompRep1 9 = [1, 2, 0] ∧ nonUniqueDecompRep2 9 = [1, 1, 2] :=
  ⟨nonUniqueDecomp_entry isSubstitution_nonUniqueDecompSubst1
      isGrowingLetter_nonUniqueDecompSubst1_zero isRightPeriodicPt_nonUniqueDecompPoint1.1
      isRightPeriodicPt_nonUniqueDecompPoint1.2 [([0, 0], 3), ([4], 5), ([], 1)],
   nonUniqueDecomp_entry isSubstitution_nonUniqueDecompSubst2
      isGrowingLetter_nonUniqueDecompSubst2_zero isRightPeriodicPt_nonUniqueDecompPoint2.1
      isRightPeriodicPt_nonUniqueDecompPoint2.2 [([], 0), ([4, 4], 6), ([], 2)],
   nonUniqueDecomp_entry isSubstitution_nonUniqueDecompSubst1
      isGrowingLetter_nonUniqueDecompSubst1_zero isRightPeriodicPt_nonUniqueDecompPoint1.1
      isRightPeriodicPt_nonUniqueDecompPoint1.2 [([], 0), ([4, 4], 6), ([1], 2)],
   nonUniqueDecomp_entry isSubstitution_nonUniqueDecompSubst2
      isGrowingLetter_nonUniqueDecompSubst2_zero isRightPeriodicPt_nonUniqueDecompPoint2.1
      isRightPeriodicPt_nonUniqueDecompPoint2.2 [([0, 0], 3), ([4], 5), ([2], 1)]⟩
/-- `nonUniqueDecompRep1` and `nonUniqueDecompRep2` share `nonUniqueDecompWeight` yet differ. -/
theorem dtRepNatPeriodic_nonUniqueDecomp_ne : nonUniqueDecompRep1 ≠ nonUniqueDecompRep2 := by
  intro heq; rcases dtRepNatPeriodic_nonUniqueDecomp_values with ⟨h1, h2, _, _⟩
  have h4 := congrFun heq 4; rw [h1, h2] at h4; revert h4; decide
end UniqueDecomposition

/-! ### 3. Zero-Extension and Lexicographically Greatest Prefix Properties -/
section BertrandProperties
/-- The zero-padded numeration language `{0^k · rep n | k, n ∈ ℕ}` of `rep : ℕ → List ℕ`. -/
def paddedLanguage (rep : ℕ → List ℕ) : Set (List ℕ) :=
  {w : List ℕ | ∃ k n : ℕ, w = List.replicate k 0 ++ rep n}
/-- Definitional expansion of `paddedLanguage`. -/
theorem paddedLanguage_def (rep : ℕ → List ℕ) :
    paddedLanguage rep = {w : List ℕ | ∃ k n : ℕ, w = List.replicate k 0 ++ rep n} := rfl
/-- Membership characterization for `paddedLanguage`. -/
@[simp, grind =] theorem mem_paddedLanguage_iff {rep : ℕ → List ℕ} {w : List ℕ} :
    w ∈ paddedLanguage rep ↔ ∃ k n : ℕ, w = List.replicate k 0 ++ rep n := Iff.rfl
/-- Zero-extension property on nonempty representations. -/
def SatisfiesZeroExtension (rep : ℕ → List ℕ) : Prop :=
  ∀ w : List ℕ, w ≠ [] → ((∃ n : ℕ, rep n = w) ↔ (∃ m : ℕ, rep m = w ++ [0]))
/-- Definitional expansion of `SatisfiesZeroExtension`. -/
theorem satisfiesZeroExtension_def (rep : ℕ → List ℕ) : SatisfiesZeroExtension rep =
    (∀ w : List ℕ, w ≠ [] → ((∃ n : ℕ, rep n = w) ↔ (∃ m : ℕ, rep m = w ++ [0]))) := rfl
/-- Equivalence characterizing `SatisfiesZeroExtension`. -/
@[simp, grind =] theorem satisfiesZeroExtension_iff {rep : ℕ → List ℕ} :
    SatisfiesZeroExtension rep ↔
      ∀ w : List ℕ, w ≠ [] → ((∃ n : ℕ, rep n = w) ↔ (∃ m : ℕ, rep m = w ++ [0])) := Iff.rfl
/-- Equivalence between `SatisfiesZeroExtension` and zero-extension on `paddedLanguage rep`. -/
theorem satisfiesZeroExtension_iff_paddedLanguage {rep : ℕ → List ℕ}
    (h0 : rep 0 = []) (hlead : ∀ n : ℕ, 1 ≤ n → (rep n).head? ≠ some 0) :
    SatisfiesZeroExtension rep ↔
      ∀ w : List ℕ, (w ∈ paddedLanguage rep ↔ w ++ [0] ∈ paddedLanguage rep) := by
  have hhead_all : ∀ n : ℕ, (rep n).head? ≠ some 0 := fun n ↦ by
    by_cases hn : n = 0; · subst hn; simp [h0]
    · exact hlead n (by omega)
  have hmem_of_head : ∀ u : List ℕ, u.head? ≠ some 0 →
      (u ∈ paddedLanguage rep ↔ ∃ n : ℕ, rep n = u) := fun u hu ↦ by
    refine ⟨fun ⟨k, n, hkn⟩ ↦ ?_, fun ⟨n, hn⟩ ↦ ⟨0, n, by simp [hn]⟩⟩; subst hkn
    cases k with | zero => exact ⟨n, by simp⟩ | succ k => simp [List.replicate_succ] at hu
  constructor
  · intro hze w; constructor
    · rintro ⟨k, n, rfl⟩; by_cases hnil : rep n = []
      · exact ⟨k + 1, 0, by rw [hnil, h0, List.append_nil, List.append_nil, List.replicate_succ']⟩
      · obtain ⟨m, hm⟩ := (hze (rep n) hnil).1 ⟨n, rfl⟩; exact ⟨k, m, by rw [hm, List.append_assoc]⟩
    · rintro ⟨k, m, hwm⟩; by_cases hnil : rep m = []
      · rw [hnil, List.append_nil] at hwm
        have hk_ne : k ≠ 0 := by
          have := congrArg List.length hwm
          simp only [List.length_append, List.length_singleton, List.length_replicate] at this
          omega
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne; rw [List.replicate_succ'] at hwm
        have hw_eq : w = List.replicate k' 0 := by
          simpa [List.dropLast_concat] using congrArg List.dropLast hwm
        exact ⟨k', 0, by rw [h0, List.append_nil, hw_eq]⟩
      · let v := (rep m).dropLast; let z := (rep m).getLast hnil
        have hsplit : rep m = v ++ [z] := (List.dropLast_append_getLast hnil).symm
        rw [hsplit, ← List.append_assoc] at hwm
        have hw_eq : w = List.replicate k 0 ++ v := by
          simpa only [List.dropLast_concat] using congrArg List.dropLast hwm
        have hz_eq : z = 0 := by
          simpa only [List.getLast?_concat, Option.some.injEq] using
            (congrArg List.getLast? hwm).symm
        have hm_v : rep m = v ++ [0] := by rw [hsplit, hz_eq]
        have hv_ne : v ≠ [] := fun hvnil ↦ by
          rw [hvnil, List.nil_append] at hm_v; exact hhead_all m (by simp [hm_v])
        obtain ⟨n, hn⟩ := (hze v hv_ne).2 ⟨m, hm_v⟩; exact ⟨k, n, by rw [hw_eq, hn]⟩
  · intro hpad w hw; cases w with
    | nil => contradiction
    | cons d u =>
      by_cases hd : d = 0
      · subst hd; exact ⟨fun ⟨n, hn⟩ ↦ absurd (by simp [hn]) (hhead_all n),
          fun ⟨m, hm⟩ ↦ absurd (by simp [hm]) (hhead_all m)⟩
      · rw [← hmem_of_head (d :: u) (by simp [hd]), ← hmem_of_head (d :: u ++ [0]) (by simp [hd])]
        exact hpad (d :: u)

/-- A word `g : List ℕ` is the lexicographically greatest representation of length `m` in `rep`. -/
def IsLexGreatestOfLength (rep : ℕ → List ℕ) (m : ℕ) (g : List ℕ) : Prop :=
  (∃ n : ℕ, rep n = g) ∧ g.length = m ∧
    ∀ w : List ℕ, (∃ n : ℕ, rep n = w) → w.length = m → ¬ List.Lex (· < ·) g w
/-- Definitional expansion of `IsLexGreatestOfLength`. -/
theorem isLexGreatestOfLength_def (rep : ℕ → List ℕ) (m : ℕ) (g : List ℕ) :
    IsLexGreatestOfLength rep m g =
      ((∃ n : ℕ, rep n = g) ∧ g.length = m ∧
        ∀ w : List ℕ, (∃ n : ℕ, rep n = w) → w.length = m → ¬ List.Lex (· < ·) g w) := rfl
/-- Equivalence characterizing `IsLexGreatestOfLength`. -/
@[simp, grind =] theorem isLexGreatestOfLength_iff {rep : ℕ → List ℕ} {m : ℕ} {g : List ℕ} :
    IsLexGreatestOfLength rep m g ↔
      (∃ n : ℕ, rep n = g) ∧ g.length = m ∧
        ∀ w : List ℕ, (∃ n : ℕ, rep n = w) → w.length = m → ¬ List.Lex (· < ·) g w := Iff.rfl
private lemma eq_or_lex_of_length_eq :
    ∀ {u v : List ℕ}, u.length = v.length → u = v ∨ List.Lex (· < ·) u v ∨ List.Lex (· < ·) v u
  | [], [], _ => Or.inl rfl | _ :: _, [], h => by simp at h | [], _ :: _, h => by simp at h
  | x :: xs, y :: ys, h => by
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact Or.inr (Or.inl (List.Lex.rel hlt))
    · rcases eq_or_lex_of_length_eq (Nat.succ.inj h) with rfl | h₁ | h₂
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (List.Lex.cons h₁))
      · exact Or.inr (Or.inr (List.Lex.cons h₂))
    · exact Or.inr (Or.inr (List.Lex.rel hgt))
/-- At most one word `g` can be the lexicographically greatest representation of length `m`. -/
theorem IsLexGreatestOfLength.unique {rep : ℕ → List ℕ} {m : ℕ} {g₁ g₂ : List ℕ}
    (h₁ : IsLexGreatestOfLength rep m g₁) (h₂ : IsLexGreatestOfLength rep m g₂) : g₁ = g₂ := by
  rcases eq_or_lex_of_length_eq (h₁.2.1.trans h₂.2.1.symm) with heq | hlex₁ | hlex₂
  · exact heq
  · exact absurd hlex₁ (h₁.2.2 g₂ h₂.1 h₂.2.1)
  · exact absurd hlex₂ (h₂.2.2 g₁ h₁.1 h₁.2.1)

/-- Lexicographically greatest representation prefix property across lengths `m₁ ≤ m₂`. -/
def SatisfiesLexGreatestPrefix (rep : ℕ → List ℕ) : Prop :=
  (∀ m : ℕ, ∃ g : List ℕ, IsLexGreatestOfLength rep m g) ∧
    ∀ ⦃m₁ m₂ : ℕ⦄, m₁ ≤ m₂ → ∀ ⦃g₁ g₂ : List ℕ⦄,
      IsLexGreatestOfLength rep m₁ g₁ → IsLexGreatestOfLength rep m₂ g₂ → g₁ <+: g₂
/-- Definitional expansion of `SatisfiesLexGreatestPrefix`. -/
theorem satisfiesLexGreatestPrefix_def (rep : ℕ → List ℕ) :
    SatisfiesLexGreatestPrefix rep =
      ((∀ m : ℕ, ∃ g : List ℕ, IsLexGreatestOfLength rep m g) ∧
        ∀ ⦃m₁ m₂ : ℕ⦄, m₁ ≤ m₂ → ∀ ⦃g₁ g₂ : List ℕ⦄,
          IsLexGreatestOfLength rep m₁ g₁ → IsLexGreatestOfLength rep m₂ g₂ → g₁ <+: g₂) := rfl
/-- Equivalence characterizing `SatisfiesLexGreatestPrefix`. -/
@[simp, grind =] theorem satisfiesLexGreatestPrefix_iff {rep : ℕ → List ℕ} :
    SatisfiesLexGreatestPrefix rep ↔
      (∀ m : ℕ, ∃ g : List ℕ, IsLexGreatestOfLength rep m g) ∧
        ∀ ⦃m₁ m₂ : ℕ⦄, m₁ ≤ m₂ → ∀ ⦃g₁ g₂ : List ℕ⦄,
          IsLexGreatestOfLength rep m₁ g₁ → IsLexGreatestOfLength rep m₂ g₂ → g₁ <+: g₂ := Iff.rfl

/-- For `n ≥ 1`, `dtRepNat` never starts with the digit `0`. -/
theorem dtRepNat_head_ne_zero {A : Type*} {μ : WordMorphism A} (hμ : IsSubstitution μ)
    {a : A} (ha : IsGrowingLetter μ a) {u : ℕ → A} (hu : IsRightFixedPt μ u) (hu0 : u 0 = a)
    {n : ℕ} (_hn : 1 ≤ n) : (dtRepNat μ hμ a ha u hu hu0 n).head? ≠ some 0 :=
  ((exists_dtRepNat_eq_iff hμ ha hu hu0 _).1 ⟨n, rfl⟩).2
/-- Every fixed-point Dumont–Thomas system `dtRepNat` satisfies `SatisfiesZeroExtension`. -/
theorem satisfiesZeroExtension_dtRepNat {A : Type*} {μ : WordMorphism A} (hμ : IsSubstitution μ)
    {a : A} (ha : IsGrowingLetter μ a) {u : ℕ → A} (hu : IsRightFixedPt μ u) (hu0 : u 0 = a) :
    SatisfiesZeroExtension (dtRepNat μ hμ a ha u hu hu0) := by
  intro w hw; cases w with
  | nil => contradiction
  | cons d v =>
    rw [exists_dtRepNat_eq_iff, exists_dtRepNat_eq_iff]
    have hhead : ((d :: v) ++ [0]).head? = (d :: v).head? := rfl
    have hnode : (treeNode μ a ((d :: v) ++ [0])).isSome = (treeNode μ a (d :: v)).isSome := by
      rw [treeNode_append]; rcases treeNode μ a (d :: v) with _ | z; · rfl
      · simp only [Option.bind_some, treeNode_cons, treeNode_nil]
        rw [List.getElem?_eq_getElem (hμ.isNonerasing.length_mapLetter_pos z)]; rfl
    rw [hhead, hnode]
/-- Zero-extension holds on the full `paddedLanguage` of any fixed-point `dtRepNat`. -/
theorem mem_paddedLanguage_dtRepNat_append_zero_iff {A : Type*} {μ : WordMorphism A}
    (hμ : IsSubstitution μ) {a : A} (ha : IsGrowingLetter μ a) {u : ℕ → A}
    (hu : IsRightFixedPt μ u) (hu0 : u 0 = a) (w : List ℕ) :
    w ∈ paddedLanguage (dtRepNat μ hμ a ha u hu hu0) ↔
      w ++ [0] ∈ paddedLanguage (dtRepNat μ hμ a ha u hu hu0) :=
  (satisfiesZeroExtension_iff_paddedLanguage (dtRepNat_zero μ hμ a ha u hu hu0)
    (fun _ hn ↦ dtRepNat_head_ne_zero hμ ha hu hu0 hn)).1
    (satisfiesZeroExtension_dtRepNat hμ ha hu hu0) w
/-- `dtRepNat` for `fabreLikeSubst n hn k d` satisfies `SatisfiesZeroExtension`. -/
theorem satisfiesZeroExtension_dtRepNat_fabreLikeSubst {n : ℕ} (hn : 1 ≤ n) (k : Fin n)
    (d : Fin n → ℕ) (hμ : IsSubstitution (fabreLikeSubst n hn k d))
    (ha : IsGrowingLetter (fabreLikeSubst n hn k d) ⟨0, hn⟩) {u : ℕ → Fin n}
    (hu : IsRightFixedPt (fabreLikeSubst n hn k d) u) (hu0 : u 0 = ⟨0, hn⟩) :
    SatisfiesZeroExtension (dtRepNat (fabreLikeSubst n hn k d) hμ ⟨0, hn⟩ ha u hu hu0) :=
  satisfiesZeroExtension_dtRepNat hμ ha hu hu0
/-- Every Fabre-like substitution's `dtRepNat` system satisfies `SatisfiesZeroExtension`. -/
theorem IsFabreLike.satisfiesZeroExtension_dtRepNat {A : Type*} {μ : WordMorphism A}
    (hμ : IsSubstitution μ) {a : A} (ha : IsGrowingLetter μ a) {u : ℕ → A}
    (hu : IsRightFixedPt μ u) (hu0 : u 0 = a) (_hf : IsFabreLike μ a) :
    SatisfiesZeroExtension (dtRepNat μ hμ a ha u hu hu0) :=
  Papers.arxiv_2503_04487.satisfiesZeroExtension_dtRepNat hμ ha hu hu0
/-- Zero-extension on `paddedLanguage` for every Fabre-like substitution. -/
theorem IsFabreLike.mem_paddedLanguage_dtRepNat_append_zero_iff {A : Type*} {μ : WordMorphism A}
    (hμ : IsSubstitution μ) {a : A} (ha : IsGrowingLetter μ a) {u : ℕ → A}
    (hu : IsRightFixedPt μ u) (hu0 : u 0 = a) (_hf : IsFabreLike μ a) (w : List ℕ) :
    w ∈ paddedLanguage (dtRepNat μ hμ a ha u hu hu0) ↔
      w ++ [0] ∈ paddedLanguage (dtRepNat μ hμ a ha u hu hu0) :=
  Papers.arxiv_2503_04487.mem_paddedLanguage_dtRepNat_append_zero_iff hμ ha hu hu0 w

private def fabreSpineWord (n : ℕ) (hn : 1 ≤ n) (k : Fin n) (d : Fin n → ℕ) : ℕ → ℕ → List ℕ
  | _, 0 => [] | s, r + 1 => fabreLikeDigits n hn k d s :: fabreSpineWord n hn k d (s + 1) r
private lemma fabreSpineWord_succ_append (n : ℕ) (hn : 1 ≤ n) (k : Fin n) (d : Fin n → ℕ)
    (s r : ℕ) : fabreSpineWord n hn k d s (r + 1) =
      fabreSpineWord n hn k d s r ++ [fabreLikeDigits n hn k d (s + r)] := by
  induction r generalizing s with
  | zero => simp [fabreSpineWord]
  | succ r ih =>
    conv_lhs => rw [fabreSpineWord]
    conv_rhs => rw [fabreSpineWord, List.cons_append]
    rw [ih (s + 1), show s + 1 + r = s + (r + 1) by omega]
private lemma fabreSpineWord_zero_eq_map_range (n : ℕ) (hn : 1 ≤ n) (k : Fin n) (d : Fin n → ℕ)
    (m : ℕ) : fabreSpineWord n hn k d 0 m = (List.range m).map (fabreLikeDigits n hn k d) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [fabreSpineWord_succ_append, ih, Nat.zero_add, List.range_succ,
      List.map_append, List.map_singleton]
private lemma treeNode_fabreSpineWord (n : ℕ) (hn : 1 ≤ n) (k : Fin n) (d : Fin n → ℕ) (s r : ℕ) :
    treeNode (fabreLikeSubst n hn k d) (fabreLikeChain n hn k s)
      (fabreSpineWord n hn k d s r) = some (fabreLikeChain n hn k (s + r)) := by
  induction r generalizing s with
  | zero => simp [fabreSpineWord]
  | succ r ih =>
    simp only [fabreSpineWord, treeNode_cons, fabreLikeSubst_mapLetter]
    have hidx : (List.replicate (d (fabreLikeChain n hn k s)) (⟨0, hn⟩ : Fin n) ++
        [fabreLikeNext n hn k (fabreLikeChain n hn k s)])[fabreLikeDigits n hn k d s]? =
        some (fabreLikeChain n hn k (s + 1)) := by
      rw [fabreLikeDigits_def, List.getElem?_append_right (by rw [List.length_replicate]),
        List.length_replicate, Nat.sub_self, List.getElem?_singleton]; rfl
    rw [hidx, Option.bind_some, ih (s + 1), show s + 1 + r = s + (r + 1) by omega]
private lemma length_fabreSpineWord (n : ℕ) (hn : 1 ≤ n) (k : Fin n) (d : Fin n → ℕ) (s r : ℕ) :
    (fabreSpineWord n hn k d s r).length = r := by
  induction r generalizing s with | zero => rfl | succ r ih => simp [fabreSpineWord, ih]
private lemma treeColumn_fabreSpineWord (n : ℕ) (hn : 1 ≤ n) (k : Fin n) (d : Fin n → ℕ)
    (s r : ℕ) : treeColumn (fabreLikeSubst n hn k d) (fabreLikeChain n hn k s)
      (fabreSpineWord n hn k d s r) =
      ((fabreLikeSubst n hn k d).iterWord (fabreLikeChain n hn k s) r).length - 1 := by
  induction r generalizing s with
  | zero => simp [fabreSpineWord]
  | succ r ih =>
    simp only [fabreSpineWord, treeColumn_cons, length_fabreSpineWord]
    have htake : ((fabreLikeSubst n hn k d).mapLetter (fabreLikeChain n hn k s)).take
        (fabreLikeDigits n hn k d s) = List.replicate (d (fabreLikeChain n hn k s)) ⟨0, hn⟩ := by
      simp [fabreLikeSubst_mapLetter, fabreLikeDigits_def]
    have hidx : ((fabreLikeSubst n hn k d).mapLetter (fabreLikeChain n hn k s))[
        fabreLikeDigits n hn k d s]? = some (fabreLikeChain n hn k (s + 1)) := by
      simp only [fabreLikeSubst_mapLetter, fabreLikeDigits_def]
      rw [List.getElem?_append_right (by rw [List.length_replicate]), List.length_replicate,
        Nat.sub_self, List.getElem?_singleton]; rfl
    have hiter : (fabreLikeSubst n hn k d).iterWord (fabreLikeChain n hn k s) (r + 1) =
        ((fabreLikeSubst n hn k d).pow r).expand
          (List.replicate (d (fabreLikeChain n hn k s)) ⟨0, hn⟩) ++
          (fabreLikeSubst n hn k d).iterWord (fabreLikeChain n hn k (s + 1)) r := by
      rw [iterWord_add, WordMorphism.iterWord_one, fabreLikeSubst_mapLetter,
        WordMorphism.expand_append, WordMorphism.expand_singleton,
        ← WordMorphism.iterWord_eq_mapLetter_pow, fabreLikeChain_succ]
    have hpos := (isNonerasing_fabreLikeSubst n hn k d).length_iterWord_pos
      (fabreLikeChain n hn k (s + 1)) r
    rw [htake, hidx]; dsimp only; rw [ih (s + 1), hiter, List.length_append]; omega
private lemma not_lex_fabreSpineWord (n : ℕ) (hn : 1 ≤ n) (k : Fin n) (d : Fin n → ℕ) (s r : ℕ)
    {w : List ℕ} (hw_len : w.length = r)
    (hw_some : (treeNode (fabreLikeSubst n hn k d) (fabreLikeChain n hn k s) w).isSome = true) :
    ¬ List.Lex (· < ·) (fabreSpineWord n hn k d s r) w := by
  induction r generalizing s w with
  | zero => rw [List.length_eq_zero_iff.1 hw_len]; simp [fabreSpineWord]
  | succ r ih =>
    cases w with
    | nil => simp at hw_len
    | cons e u =>
      simp only [fabreSpineWord]; simp only [treeNode_cons] at hw_some
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hw_some
      obtain ⟨b, hb, hcu⟩ := Option.bind_eq_some_iff.1 hc
      obtain ⟨he_lt, _⟩ := List.getElem?_eq_some_iff.1 hb
      have hmap_len : ((fabreLikeSubst n hn k d).mapLetter (fabreLikeChain n hn k s)).length =
          fabreLikeDigits n hn k d s + 1 := by simp [fabreLikeSubst_mapLetter, fabreLikeDigits_def]
      intro hlex; cases hlex with
      | rel hlt => omega
      | cons htail =>
        have hb_eq : b = fabreLikeChain n hn k (s + 1) := by
          simp only [fabreLikeSubst_mapLetter, fabreLikeDigits_def] at hb
          rw [List.getElem?_append_right (by rw [List.length_replicate]), List.length_replicate,
            Nat.sub_self] at hb
          simp only [List.getElem?_singleton, ↓reduceIte, Option.some.injEq] at hb; exact hb.symm
        subst hb_eq
        exact ih (s + 1) (Nat.succ.inj hw_len) (Option.isSome_iff_exists.2 ⟨c, hcu⟩) htail

/-- For `fabreLikeSubst n hn k d` (`0 < d ⟨0, hn⟩`), `|μ^m(0)| - 1` has representation
`(List.range m).map (fabreLikeDigits n hn k d)`. -/
theorem dtRepNat_fabreLikeSubst_length_iterWord_sub_one {n : ℕ} (hn : 1 ≤ n) (k : Fin n)
    (d : Fin n → ℕ) (hd₀ : 0 < d ⟨0, hn⟩) (hμ : IsSubstitution (fabreLikeSubst n hn k d))
    (ha : IsGrowingLetter (fabreLikeSubst n hn k d) ⟨0, hn⟩) {u : ℕ → Fin n}
    (hu : IsRightFixedPt (fabreLikeSubst n hn k d) u) (hu0 : u 0 = ⟨0, hn⟩) (m : ℕ) :
    dtRepNat (fabreLikeSubst n hn k d) hμ ⟨0, hn⟩ ha u hu hu0
      (((fabreLikeSubst n hn k d).iterWord ⟨0, hn⟩ m).length - 1) =
      (List.range m).map (fabreLikeDigits n hn k d) := by
  rw [← fabreSpineWord_zero_eq_map_range]; cases m with
  | zero => simp [fabreSpineWord]
  | succ m =>
    let w := fabreSpineWord n hn k d 0 (m + 1)
    have hsome : (treeNode (fabreLikeSubst n hn k d) ⟨0, hn⟩ w).isSome = true := by
      change (treeNode (fabreLikeSubst n hn k d) (fabreLikeChain n hn k 0) w).isSome = true
      rw [treeNode_fabreSpineWord]; rfl
    have hhead : w.head? ≠ some 0 := by
      simp only [w, fabreSpineWord, List.head?_cons, ne_eq, Option.some.injEq,
        fabreLikeDigits_def, fabreLikeChain_zero]; omega
    obtain ⟨N, hN⟩ := (exists_dtRepNat_eq_iff hμ ha hu hu0 w).2 ⟨hsome, hhead⟩
    have hN_pos : 1 ≤ N := by
      by_contra hN0; rw [show N = 0 by omega, dtRepNat_zero] at hN; simp [w, fabreSpineWord] at hN
    obtain ⟨seq, hadm, _, heval, _, hrep⟩ := dtRepNat_eq_admissibleDigits hμ ha hu hu0 hN_pos
    have hN_eq : N = ((fabreLikeSubst n hn k d).iterWord ⟨0, hn⟩ (m + 1)).length - 1 := by
      calc N = (admissibleEval (fabreLikeSubst n hn k d) seq).length := by
            rw [← heval, List.length_infPrefix]
        _ = treeColumn (fabreLikeSubst n hn k d) (fabreLikeChain n hn k 0) w := by
            rw [← treeColumn_admissibleDigits hadm, ← hrep, hN, fabreLikeChain_zero]
        _ = ((fabreLikeSubst n hn k d).iterWord ⟨0, hn⟩ (m + 1)).length - 1 := by
            rw [treeColumn_fabreSpineWord, fabreLikeChain_zero]
    rwa [← hN_eq]
/-- `(List.range m).map (fabreLikeDigits n hn k d)` is the lexicographically greatest
representation of length `m` for `fabreLikeSubst n hn k d`. -/
theorem isLexGreatestOfLength_dtRepNat_fabreLikeSubst {n : ℕ} (hn : 1 ≤ n) (k : Fin n)
    (d : Fin n → ℕ) (hd₀ : 0 < d ⟨0, hn⟩) (hμ : IsSubstitution (fabreLikeSubst n hn k d))
    (ha : IsGrowingLetter (fabreLikeSubst n hn k d) ⟨0, hn⟩) {u : ℕ → Fin n}
    (hu : IsRightFixedPt (fabreLikeSubst n hn k d) u) (hu0 : u 0 = ⟨0, hn⟩) (m : ℕ) :
    IsLexGreatestOfLength (dtRepNat (fabreLikeSubst n hn k d) hμ ⟨0, hn⟩ ha u hu hu0) m
      ((List.range m).map (fabreLikeDigits n hn k d)) := by
  refine ⟨⟨_, dtRepNat_fabreLikeSubst_length_iterWord_sub_one hn k d hd₀ hμ ha hu hu0 m⟩,
    by simp, fun w hw hw_len ↦ ?_⟩
  rw [← fabreSpineWord_zero_eq_map_range]
  exact not_lex_fabreSpineWord n hn k d 0 m hw_len
    (fabreLikeChain_zero n hn k ▸ ((exists_dtRepNat_eq_iff hμ ha hu hu0 w).1 hw).1)
/-- Characterization of the unique lexicographically greatest representation of length `m` for
`fabreLikeSubst n hn k d`. -/
theorem isLexGreatestOfLength_dtRepNat_fabreLikeSubst_iff {n : ℕ} (hn : 1 ≤ n) (k : Fin n)
    (d : Fin n → ℕ) (hd₀ : 0 < d ⟨0, hn⟩) (hμ : IsSubstitution (fabreLikeSubst n hn k d))
    (ha : IsGrowingLetter (fabreLikeSubst n hn k d) ⟨0, hn⟩) {u : ℕ → Fin n}
    (hu : IsRightFixedPt (fabreLikeSubst n hn k d) u) (hu0 : u 0 = ⟨0, hn⟩) (m : ℕ) (g : List ℕ) :
    IsLexGreatestOfLength (dtRepNat (fabreLikeSubst n hn k d) hμ ⟨0, hn⟩ ha u hu hu0) m g ↔
      g = (List.range m).map (fabreLikeDigits n hn k d) :=
  ⟨fun hg ↦ hg.unique (isLexGreatestOfLength_dtRepNat_fabreLikeSubst hn k d hd₀ hμ ha hu hu0 m),
   fun h ↦ h ▸ isLexGreatestOfLength_dtRepNat_fabreLikeSubst hn k d hd₀ hμ ha hu hu0 m⟩
private lemma range_prefix_of_le {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) : List.range m₁ <+: List.range m₂ := by
  induction m₂, hle using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ k _ ih => rw [List.range_succ]; exact ih.trans (List.prefix_append _ _)
/-- `dtRepNat` for `fabreLikeSubst n hn k d` (`0 < d ⟨0, hn⟩`) satisfies
`SatisfiesLexGreatestPrefix`. -/
theorem satisfiesLexGreatestPrefix_dtRepNat_fabreLikeSubst {n : ℕ} (hn : 1 ≤ n) (k : Fin n)
    (d : Fin n → ℕ) (hd₀ : 0 < d ⟨0, hn⟩) (hμ : IsSubstitution (fabreLikeSubst n hn k d))
    (ha : IsGrowingLetter (fabreLikeSubst n hn k d) ⟨0, hn⟩) {u : ℕ → Fin n}
    (hu : IsRightFixedPt (fabreLikeSubst n hn k d) u) (hu0 : u 0 = ⟨0, hn⟩) :
    SatisfiesLexGreatestPrefix (dtRepNat (fabreLikeSubst n hn k d) hμ ⟨0, hn⟩ ha u hu hu0) := by
  refine ⟨fun m ↦ ⟨_, isLexGreatestOfLength_dtRepNat_fabreLikeSubst hn k d hd₀ hμ ha hu hu0 m⟩,
    fun m₁ m₂ hle g₁ g₂ hg₁ hg₂ ↦ ?_⟩
  rw [(isLexGreatestOfLength_dtRepNat_fabreLikeSubst_iff hn k d hd₀ hμ ha hu hu0 m₁ g₁).1 hg₁,
    (isLexGreatestOfLength_dtRepNat_fabreLikeSubst_iff hn k d hd₀ hμ ha hu hu0 m₂ g₂).1 hg₂]
  exact (range_prefix_of_le hle).map (fabreLikeDigits n hn k d)
/-- Every Fabre-like substitution's `dtRepNat` system satisfies `SatisfiesLexGreatestPrefix`. -/
theorem IsFabreLike.satisfiesLexGreatestPrefix_dtRepNat {A : Type*} {μ : WordMorphism A}
    (hμ : IsSubstitution μ) {a : A} (ha : IsGrowingLetter μ a) {u : ℕ → A}
    (hu : IsRightFixedPt μ u) (hu0 : u 0 = a) (hf : IsFabreLike μ a) :
    SatisfiesLexGreatestPrefix (dtRepNat μ hμ a ha u hu hu0) := by
  obtain ⟨n, hn, e, k, d, hd₀, rfl, rfl⟩ := hf
  have hshape := treeSameShape_reindex e (fabreLikeSubst n hn k d) ⟨0, hn⟩
  rw [funext fun m ↦ hshape.dtRepNat_eq hμ ha hu hu0 (isSubstitution_fabreLikeSubst hn k d hd₀)
    (isGrowingLetter_fabreLikeSubst_zero hn k d hd₀)
    (isRightFixedPt_fabreLikeFixedPoint hn k d hd₀) (fabreLikeFixedPoint_zero hn k d hd₀) m]
  exact satisfiesLexGreatestPrefix_dtRepNat_fabreLikeSubst hn k d hd₀
    (isSubstitution_fabreLikeSubst hn k d hd₀) (isGrowingLetter_fabreLikeSubst_zero hn k d hd₀)
    (isRightFixedPt_fabreLikeFixedPoint hn k d hd₀) (fabreLikeFixedPoint_zero hn k d hd₀)

end BertrandProperties

end Papers.arxiv_2503_04487
