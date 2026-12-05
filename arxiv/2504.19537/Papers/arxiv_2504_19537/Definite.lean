module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Becker, Giuseppa Castiglione,
   Giovanna D'Agostino, Alberto Policriti, Nicola Prezza, Antonio Restivo, Brian Riccardi,
   "Universally Wheeler Languages", arXiv:2504.19537, https://arxiv.org/abs/2504.19537. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19537.StrictlyLocallyTestable
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Logic.Embedding.Set
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.FinCases

/-!
# Definite and Reverse Definite Languages Meet Wheelerness (Section 3 and Appendix B)

This module proves the main characterization theorems of Section 3 (`main.tex:345-402, 660-733`)
and the concrete finite automata examples of Appendix B (`main.tex:736-849`) of `arXiv:2504.19537`
directly under standard Lean axioms:

* **Lemma 5 (`lem:Sigma^*`, `main.tex:346-348, 660-697`)**:
  `L ∈ DEF` iff `L` is finite or (`L ∈ UW` and `Pref(L) = Σ*`).
* **Unary alphabet (`main.tex:351-352`)**:
  For `|Σ| = 1`, `UW = EW = Fin ∪ CoFin = DEF = RDEF`.
* **Lemma 6 (`lemma:esiste`, `main.tex:355-359, 700-733`)**:
  For `|Σ| ≥ 2`, `L ∈ UW`, `Pref(L) ≠ Σ*`: `(∃ ≤, Lᶜ ∉ W(≤)) ↔ (Pref(L) ∩ Pref(Lᶜ)).Infinite`.
* **Corollary 1 (`cor:nonSigma^*`, `main.tex:363-388`)**:
  For `|Σ| ≥ 2`, `L` regular, `Pref(L) ≠ Σ*`: `L ∈ UW ∧ Lᶜ ∈ UW ↔ L ∈ RDEF`.
* **Theorem 1 (`th:antonio`, `main.tex:393-402`)**:
  For `L` regular: `L ∈ UW ∧ Lᶜ ∈ UW ↔ L ∈ DEF ∨ L ∈ RDEF`.
* **Example 1 (`ap:ex`)** and **Example 2 (`ex`)**: Concrete DFAs illustrating Remark 1 and
  showing that `UW` is not closed under complement.

## Main results

* `Papers.arxiv_2504_19537.isDefinite_iff_finite_or_uw_prefixes_univ` (Lemma 5)
* `Papers.arxiv_2504_19537.exists_not_isWheelerLanguage_compl_iff_inter_prefixes_infinite`
  (Lemma 6)
* `Papers.arxiv_2504_19537.isUniversallyWheeler_and_compl_iff_isReverseDefinite` (Corollary 1)
* `Papers.arxiv_2504_19537.isUniversallyWheeler_and_compl_iff_definite_or_reverseDefinite`
  (Theorem 1)
* `Papers.arxiv_2504_19537.not_closed_under_compl_isUniversallyWheeler` (Example 2)
-/

public section

namespace Papers.arxiv_2504_19537

open scoped Computability

universe u v

private theorem exists_linearOrder_colexLt {α : Type u} {x y : List α}
    (h1 : ¬ x <:+ y) (h2 : ¬ y <:+ x) :
    ∃ le : LinearOrder α, colexLt le x y := by
  obtain ⟨x', y', z, a, b, hx, hy, hab⟩ := exists_rightmost_diff_of_not_suffix h1 h2
  obtain ⟨le, hlt⟩ := exists_linearOrder_lt hab
  exact ⟨le, (colexLt_iff_suffix_or_diff le x y).mpr (Or.inr ⟨x', y', z, a, b, hx, hy, hlt⟩)⟩

private theorem subsingleton_of_nat_card_le_one {α : Type u} [Finite α] (h : Nat.card α ≤ 1) :
    Subsingleton α := by
  have _ : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card] at h
  exact Fintype.card_le_one_iff_subsingleton.mp h

private theorem nat_card_le_one_of_subsingleton {α : Type u} [Finite α] [Subsingleton α] :
    Nat.card α ≤ 1 := by
  have _ : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance

private theorem isEmpty_of_nat_card_eq_zero {α : Type u} [Finite α] (h : Nat.card α = 0) :
    IsEmpty α := by
  have _ : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card] at h
  exact Fintype.card_eq_zero_iff.mp h

/-! ### Lemma 5 (`lem:Sigma^*`, `main.tex:346-348, 660-697`) -/

/-- **Lemma 5 (`lem:Sigma^*`, `main.tex:346-348, 660-697`)**: A language `L` over a finite
alphabet is definite if and only if `L` is finite, or `L ∈ UW` and `Pref(L) = Σ*`. -/
theorem isDefinite_iff_finite_or_uw_prefixes_univ {α : Type u} [Finite α] (L : Language α) :
    IsDefinite L ↔ L.Finite ∨ (IsUniversallyWheeler L ∧ prefixes L = Set.univ) := by
  classical
  constructor
  · intro hdef
    by_cases hfin : L.Finite
    · exact Or.inl hfin
    · right
      refine ⟨hdef.isUniversallyWheeler, ?_⟩
      rw [isDefinite_iff] at hdef
      rcases hdef with ⟨F, G, hF, _, hL⟩
      have hGne : ∃ g, g ∈ G := by
        by_contra hempty
        push Not at hempty
        apply hfin
        have hEq : L = F := by
          ext w
          rw [hL]
          change (w ∈ F ∨ w ∈ (⊤ : Language α) * G) ↔ w ∈ F
          rw [mem_top_mul_iff]
          constructor
          · rintro (hw | ⟨g, hg, _⟩)
            · exact hw
            · exact absurd hg (hempty g)
          · exact Or.inl
        exact hEq ▸ hF
      rcases hGne with ⟨g, hg⟩
      ext w
      simp only [Set.mem_univ, iff_true, mem_prefixes]
      refine ⟨g, ?_⟩
      rw [hL]
      exact Or.inr (mem_top_mul_iff.mpr ⟨g, hg, List.suffix_append w g⟩)
  · rintro (hfin | ⟨hUW, hpref⟩)
    · exact isDefinite_of_finite hfin
    · by_cases hα : IsEmpty α
      · apply isDefinite_of_finite
        refine (finite_set_length_le 0).subset fun w _ => ?_
        cases w with
        | nil => simp
        | cons a _ => exact (IsEmpty.false a).elim
      · rw [not_isEmpty_iff] at hα
        obtain ⟨le₀⟩ := exists_linearOrder α
        have hreg : L.IsRegular := hUW.isRegular
        have hSLT : IsStrictlyLocallyTestable L := by
          by_contra hnotSLT
          obtain ⟨p, q, hpq, δ, hδ, hp_cyc, hq_cyc⟩ :=
            (not_isStrictlyLocallyTestable_iff_two_cycles hreg).mp hnotSLT
          obtain ⟨aWord, haWord⟩ := (isTrimmed_minTrimmedDFA L).reachable p
          obtain ⟨bWord, hbWord⟩ := (isTrimmed_minTrimmedDFA L).reachable q
          let k := max aWord.length bWord.length + 1
          let γ := wordPow δ k
          have hγ_ne : γ ≠ [] := wordPow_ne_nil hδ (by omega)
          have hγ_len : max aWord.length bWord.length < γ.length := by
            rw [wordPow_length]
            have hpos : 0 < δ.length := List.length_pos_of_ne_nil hδ
            have : k ≤ k * δ.length := Nat.le_mul_of_pos_right k hpos
            omega
          have hp_γ : (minTrimmedDFA L).evalFrom p γ = some p :=
            (minTrimmedDFA L).evalFrom_wordPow hp_cyc k
          have hq_γ : (minTrimmedDFA L).evalFrom q γ = some q :=
            (minTrimmedDFA L).evalFrom_wordPow hq_cyc k
          have hfinQ : Finite (MinTrimmedState L) := finite_minTrimmedState_of_isRegular hreg
          let _ : Fintype (MinTrimmedState L) := Fintype.ofFinite _
          let n := Fintype.card (MinTrimmedState L)
          have hpow_eval : ∀ m : ℕ, ∃ r : MinTrimmedState L,
              (minTrimmedDFA L).eval (wordPow γ m) = some r := fun m => by
            have hm : wordPow γ m ∈ prefixes (minTrimmedDFA L).accepts := by
              rw [accepts_minTrimmedDFA, hpref]; trivial
            exact Option.isSome_iff_exists.mp (mem_prefixes_eval_isSome hm)
          let st : Fin (n + 1) → MinTrimmedState L := fun m => (hpow_eval m.val).choose
          have hnot_inj : ¬ Function.Injective st := by
            intro hinj
            have hle := Fintype.card_le_of_injective st hinj
            rw [Fintype.card_fin] at hle
            omega
          unfold Function.Injective at hnot_inj
          push Not at hnot_inj
          rcases hnot_inj with ⟨i₀, j₀, hEq, hne⟩
          obtain ⟨i, j, hij, hijEq⟩ : ∃ i j : Fin (n + 1), i < j ∧ st i = st j := by
            rcases lt_trichotomy i₀ j₀ with hlt | heq | hgt
            · exact ⟨i₀, j₀, hlt, hEq⟩
            · exact absurd heq hne
            · exact ⟨j₀, i₀, hgt, hEq.symm⟩
          let r := st i
          have hr_reach : (minTrimmedDFA L).eval (wordPow γ i.val) = some r :=
            (hpow_eval i.val).choose_spec
          have hr_cyc0 : (minTrimmedDFA L).evalFrom r (wordPow γ (j.val - i.val)) = some r := by
            have hj_eval : (minTrimmedDFA L).eval (wordPow γ j.val) = some (st j) :=
              (hpow_eval j.val).choose_spec
            rw [← hijEq] at hj_eval
            have hsum : i.val + (j.val - i.val) = j.val := by omega
            rw [← hsum, wordPow_add, PDFA.eval_append_eq_some] at hj_eval
            rcases hj_eval with ⟨r', hr', hcyc⟩
            have : r' = r := Option.some.inj (hr'.symm.trans hr_reach)
            rwa [this] at hcyc
          let m := i.val + 1
          let ρ := wordPow γ (m * (j.val - i.val))
          have hm_pos : 0 < m * (j.val - i.val) := Nat.mul_pos (by omega) (by omega)
          have hρ_ne : ρ ≠ [] := wordPow_ne_nil hγ_ne hm_pos
          have hp_ρ : (minTrimmedDFA L).evalFrom p ρ = some p :=
            (minTrimmedDFA L).evalFrom_wordPow hp_γ _
          have hq_ρ : (minTrimmedDFA L).evalFrom q ρ = some q :=
            (minTrimmedDFA L).evalFrom_wordPow hq_γ _
          have hr_ρ : (minTrimmedDFA L).evalFrom r ρ = some r := by
            have hEqρ : ρ = wordPow (wordPow γ (j.val - i.val)) m := by
              change wordPow γ (m * (j.val - i.val)) = wordPow (wordPow γ (j.val - i.val)) m
              rw [wordPow_mul γ (j.val - i.val) m, Nat.mul_comm]
            rw [hEqρ]
            exact (minTrimmedDFA L).evalFrom_wordPow hr_cyc0 m
          by_cases hrp : r = p
          · let ν := wordPow γ i.val
            have hν_reach : ν ∈ (minTrimmedDFA L).reaching p := by
              rw [PDFA.mem_reaching, ← hrp]; exact hr_reach
            have hν_len : ν.length < ρ.length := by
              change (wordPow γ i.val).length < (wordPow γ (m * (j.val - i.val))).length
              rw [wordPow_length γ i.val, wordPow_length γ (m * (j.val - i.val))]
              have hpos : 0 < γ.length := List.length_pos_of_ne_nil hγ_ne
              have hlt1 : i.val < m * (j.val - i.val) := by
                have : 1 ≤ j.val - i.val := by omega
                have : m ≤ m * (j.val - i.val) := Nat.le_mul_of_pos_right m (by omega)
                omega
              exact Nat.mul_lt_mul_of_pos_right hlt1 hpos
            have hν_suf : ν <:+ ρ := by
              change wordPow γ i.val <:+ wordPow γ (m * (j.val - i.val))
              have hle : i.val ≤ m * (j.val - i.val) := by
                have : m ≤ m * (j.val - i.val) := Nat.le_mul_of_pos_right m (by omega)
                omega
              have hsum : (m * (j.val - i.val) - i.val) + i.val = m * (j.val - i.val) := by omega
              rw [← hsum, wordPow_add]
              exact List.suffix_append _ _
            have hns_ν : ¬ ρ <:+ ν := fun hs => by have := hs.length_le; omega
            have hb_len : bWord.length < ρ.length := by
              change bWord.length < (wordPow γ (m * (j.val - i.val))).length
              rw [wordPow_length γ (m * (j.val - i.val))]
              have : γ.length ≤ m * (j.val - i.val) * γ.length :=
                Nat.le_mul_of_pos_left _ hm_pos
              omega
            have hns_b : ¬ ρ <:+ bWord := fun hs => by have := hs.length_le; omega
            obtain ⟨le, hble⟩ : ∃ le : LinearOrder α, colexLt le bWord ρ := by
              by_cases hbsuf : bWord <:+ ρ
              · exact ⟨le₀, (colexLt_iff_suffix_or_diff le₀ bWord ρ).mpr
                  (Or.inl ⟨hbsuf, fun heq => by rw [heq] at hb_len; omega⟩)⟩
              · exact exists_linearOrder_colexLt hbsuf hns_b
            have hνle : colexLt le ν ρ :=
              (colexLt_iff_suffix_or_diff le ν ρ).mpr
                (Or.inl ⟨hν_suf, fun heq => by rw [heq] at hν_len; omega⟩)
            exact (not_isWheelerLanguage_iff_alanko_cycles le hreg).mpr
              ⟨p, q, hpq, ρ, hρ_ne, hp_ρ, hq_ρ, ν, hν_reach, bWord, hbWord, hns_ν, hns_b,
                Or.inl ⟨hνle, hble⟩⟩ (((isUniversallyWheeler_iff L).mp hUW).2 le)
          · by_cases hrq : r = q
            · let ν := wordPow γ i.val
              have hν_reach : ν ∈ (minTrimmedDFA L).reaching q := by
                rw [PDFA.mem_reaching, ← hrq]; exact hr_reach
              have hν_len : ν.length < ρ.length := by
                change (wordPow γ i.val).length < (wordPow γ (m * (j.val - i.val))).length
                rw [wordPow_length γ i.val, wordPow_length γ (m * (j.val - i.val))]
                have hpos : 0 < γ.length := List.length_pos_of_ne_nil hγ_ne
                have hlt1 : i.val < m * (j.val - i.val) := by
                  have : m ≤ m * (j.val - i.val) := Nat.le_mul_of_pos_right m (by omega)
                  omega
                exact Nat.mul_lt_mul_of_pos_right hlt1 hpos
              have hν_suf : ν <:+ ρ := by
                change wordPow γ i.val <:+ wordPow γ (m * (j.val - i.val))
                have hsum : (m * (j.val - i.val) - i.val) + i.val = m * (j.val - i.val) := by
                  have : m ≤ m * (j.val - i.val) := Nat.le_mul_of_pos_right m (by omega)
                  omega
                rw [← hsum, wordPow_add]
                exact List.suffix_append _ _
              have hns_ν : ¬ ρ <:+ ν := fun hs => by have := hs.length_le; omega
              have ha_len : aWord.length < ρ.length := by
                change aWord.length < (wordPow γ (m * (j.val - i.val))).length
                rw [wordPow_length γ (m * (j.val - i.val))]
                have : γ.length ≤ m * (j.val - i.val) * γ.length :=
                  Nat.le_mul_of_pos_left _ hm_pos
                omega
              have hns_a : ¬ ρ <:+ aWord := fun hs => by have := hs.length_le; omega
              obtain ⟨le, hale⟩ : ∃ le : LinearOrder α, colexLt le aWord ρ := by
                by_cases hasuf : aWord <:+ ρ
                · exact ⟨le₀, (colexLt_iff_suffix_or_diff le₀ aWord ρ).mpr
                    (Or.inl ⟨hasuf, fun heq => by rw [heq] at ha_len; omega⟩)⟩
                · exact exists_linearOrder_colexLt hasuf hns_a
              have hνle : colexLt le ν ρ :=
                (colexLt_iff_suffix_or_diff le ν ρ).mpr
                  (Or.inl ⟨hν_suf, fun heq => by rw [heq] at hν_len; omega⟩)
              exact (not_isWheelerLanguage_iff_alanko_cycles le hreg).mpr
                ⟨p, q, hpq, ρ, hρ_ne, hp_ρ, hq_ρ, aWord, haWord, ν, hν_reach, hns_a, hns_ν,
                  Or.inl ⟨hale, hνle⟩⟩ (((isUniversallyWheeler_iff L).mp hUW).2 le)
            · have hnotEW := not_isExistentiallyWheeler_of_three_cycles hreg
                ⟨p, q, r, hpq, Ne.symm hrp, Ne.symm hrq, ρ, hρ_ne, hp_ρ, hq_ρ, hr_ρ⟩
              exact hnotEW ((isExistentiallyWheeler_iff L).mpr
                ⟨le₀, ((isUniversallyWheeler_iff L).mp hUW).2 le₀⟩)
        rw [isStrictlyLocallyTestable_iff] at hSLT
        rcases hSLT with ⟨H, K, W, F, hH, hK, hW, hF, hL⟩
        obtain ⟨M, hltH, hltK, hltW, hltF⟩ := exists_length_bound₄ hH hK hW hF
        let F' : Language α := {w ∈ L | w.length < M}
        let G' : Language α := {u : List α | u.length = M ∧ u ∈ (⊤ : Language α) * K}
        rw [isDefinite_iff]
        refine ⟨F', G', (finite_set_length_lt M).subset fun _ hw => hw.2,
          (finite_set_length_eq M).subset fun _ hw => hw.1, ?_⟩
        ext w
        change w ∈ L ↔ w ∈ F' ∨ w ∈ (⊤ : Language α) * G'
        rw [mem_top_mul_iff]
        by_cases hlen : w.length < M
        · constructor
          · intro hwL; exact Or.inl ⟨hwL, hlen⟩
          · rintro (⟨hwL, _⟩ | ⟨u, hu, hs⟩)
            · exact hwL
            · have := hs.length_le; have := hu.1; omega
        · have hge : M ≤ w.length := by omega
          constructor
          · intro hwL
            right
            rw [hL] at hwL
            change w ∈ F ∨ ((w ∈ H * (⊤ : Language α) ∧ w ∈ (⊤ : Language α) * K) ∧
              w ∉ (⊤ : Language α) * W * (⊤ : Language α)) at hwL
            rcases hwL with hwF | ⟨⟨_, hwK⟩, _⟩
            · exact absurd (hltF w hwF) (by omega)
            · rw [mem_top_mul_iff] at hwK
              rcases hwK with ⟨k, hk, s, rfl⟩
              have hkl : k.length ≤ M := (hltK k hk).le
              simp only [List.length_append] at hge
              refine ⟨(s ++ k).drop ((s ++ k).length - M), ⟨by simp; omega, ?_⟩,
                List.drop_suffix _ _⟩
              rw [mem_top_mul_iff, List.drop_append_of_le_length (by simp; omega)]
              exact ⟨k, hk, List.suffix_append _ _⟩
          · rintro (⟨_, hlt'⟩ | ⟨u, ⟨huLen, huK⟩, s, rfl⟩)
            · omega
            · have hpref_w : s ++ u ∈ prefixes L := by rw [hpref]; trivial
              rcases mem_prefixes.mp hpref_w with ⟨δ, hδ⟩
              rw [hL] at hδ
              change s ++ u ++ δ ∈ F ∨
                ((s ++ u ++ δ ∈ H * (⊤ : Language α) ∧ s ++ u ++ δ ∈ (⊤ : Language α) * K) ∧
                  s ++ u ++ δ ∉ (⊤ : Language α) * W * (⊤ : Language α)) at hδ
              rcases hδ with hFδ | ⟨⟨hHδ, _⟩, hWδ⟩
              · exact absurd (hltF _ hFδ) (by simp [huLen]; omega)
              · rw [hL]
                change s ++ u ∈ F ∨
                  ((s ++ u ∈ H * (⊤ : Language α) ∧ s ++ u ∈ (⊤ : Language α) * K) ∧
                    s ++ u ∉ (⊤ : Language α) * W * (⊤ : Language α))
                right
                refine ⟨⟨?_, ?_⟩, ?_⟩
                · rw [mem_mul_top_iff] at hHδ ⊢
                  rcases hHδ with ⟨h, hh, hp⟩
                  have hhl : h.length ≤ (s ++ u).length := by
                    have := hltH h hh; simp [huLen]; omega
                  exact ⟨h, hh, prefix_of_prefix_append hp hhl⟩
                · rw [mem_top_mul_iff] at huK ⊢
                  rcases huK with ⟨k, hk, hs'⟩
                  exact ⟨k, hk, hs'.trans (List.suffix_append s u)⟩
                · intro hwW
                  apply hWδ
                  rw [mem_top_mul_top_iff] at hwW ⊢
                  rcases hwW with ⟨v, hv, hi⟩
                  exact ⟨v, hv, hi.trans (List.prefix_append _ _).isInfix⟩

/-! ### Unary alphabet characterization (`main.tex:351-352`) -/

private theorem prefixes_eq_univ_of_infinite_of_card_eq_one {α : Type u} [Finite α]
    (h1 : Nat.card α = 1) {L : Language α} (hinf : L.Infinite) :
    prefixes L = Set.univ := by
  have _ : Subsingleton α := subsingleton_of_nat_card_le_one (le_of_eq h1)
  ext w
  simp only [Set.mem_univ, iff_true, mem_prefixes]
  have hnot_sub : ¬ ∀ u ∈ L, u.length ≤ w.length := fun hall =>
    hinf ((finite_set_length_le w.length).subset hall)
  push Not at hnot_sub
  rcases hnot_sub with ⟨u, huL, huGt⟩
  have hle : w.length ≤ u.length := Nat.le_of_lt huGt
  have hpref : w <+: u := by
    refine ⟨u.drop w.length, ?_⟩
    have htake : u.take w.length = w := by
      refine List.ext_getElem (by simp [hle]) fun i hi₁ hi₂ => Subsingleton.elim _ _
    calc w ++ u.drop w.length = u.take w.length ++ u.drop w.length := by rw [htake]
      _ = u := List.take_append_drop _ _
  rcases hpref with ⟨t, rfl⟩
  exact ⟨t, huL⟩

/-- Unary alphabet (`main.tex:351-352`): for `|Σ| = 1`, `UW = EW = Fin ∪ CoFin = DEF = RDEF`. -/
theorem isDefinite_iff_finite_or_cofinite_of_card_eq_one {α : Type u} [Finite α]
    (h1 : Nat.card α = 1) (L : Language α) :
    IsDefinite L ↔ L.Finite ∨ Lᶜ.Finite := by
  have _ : Subsingleton α := subsingleton_of_nat_card_le_one (le_of_eq h1)
  have hne : Nonempty α := (Nat.card_pos_iff.mp (by omega)).1
  rcases hne with ⟨a₀⟩
  constructor
  · intro hdef
    rw [isDefinite_iff] at hdef
    rcases hdef with ⟨F, G, hF, _, hL⟩
    by_cases hG : ∃ g, g ∈ G
    · right
      rcases hG with ⟨g, hg⟩
      refine (finite_set_length_lt g.length).subset fun w hwc => ?_
      by_contra hge
      have hge' : g.length ≤ w.length := by simp only [Set.mem_ofPred_eq] at hge; omega
      have hsuf : g <:+ w := by
        refine ⟨w.take (w.length - g.length), ?_⟩
        have hdrop : w.drop (w.length - g.length) = g :=
          List.ext_getElem (by simp; omega) fun i hi₁ hi₂ => Subsingleton.elim _ _
        calc w.take (w.length - g.length) ++ g
            = w.take (w.length - g.length) ++ w.drop (w.length - g.length) := by rw [hdrop]
          _ = w := List.take_append_drop _ _
      apply hwc
      rw [hL]
      exact Or.inr (mem_top_mul_iff.mpr ⟨g, hg, hsuf⟩)
    · left
      push Not at hG
      have hEq : L = F := by
        ext w; rw [hL]
        change (w ∈ F ∨ w ∈ (⊤ : Language α) * G) ↔ w ∈ F
        rw [mem_top_mul_iff]
        constructor
        · rintro (hw | ⟨g, hg, _⟩)
          · exact hw
          · exact absurd hg (hG g)
        · exact Or.inl
      exact hEq ▸ hF
  · rintro (hfin | hcofin)
    · exact isDefinite_of_finite hfin
    · obtain ⟨M, hM⟩ := exists_length_bound hcofin
      rw [isDefinite_iff]
      refine ⟨{w ∈ L | w.length < M}, {List.replicate M a₀},
        (finite_set_length_lt M).subset fun _ hw => hw.2, Set.finite_singleton _, ?_⟩
      ext w
      change w ∈ L ↔ (w ∈ L ∧ w.length < M) ∨ w ∈ (⊤ : Language α) * {List.replicate M a₀}
      rw [mem_top_mul_iff]
      by_cases hlt : w.length < M
      · constructor
        · intro hw; exact Or.inl ⟨hw, hlt⟩
        · rintro (⟨hw, _⟩ | ⟨g, hg, hs⟩)
          · exact hw
          · change g ∈ ({List.replicate M a₀} : Set (List α)) at hg
            rw [Set.mem_singleton_iff] at hg
            have := hs.length_le; rw [hg, List.length_replicate] at this; omega
      · have hge : M ≤ w.length := by omega
        constructor
        · intro _
          right
          refine ⟨List.replicate M a₀, Set.mem_singleton _, w.take (w.length - M), ?_⟩
          have hdrop : w.drop (w.length - M) = List.replicate M a₀ :=
            List.ext_getElem (by simp; omega) fun i hi₁ hi₂ => Subsingleton.elim _ _
          calc w.take (w.length - M) ++ List.replicate M a₀
              = w.take (w.length - M) ++ w.drop (w.length - M) := by rw [hdrop]
            _ = w := List.take_append_drop _ _
        · intro _
          by_contra hwc
          exact absurd (hM w hwc) (by omega)

theorem isReverseDefinite_iff_finite_or_cofinite_of_card_eq_one {α : Type u} [Finite α]
    (h1 : Nat.card α = 1) (L : Language α) :
    IsReverseDefinite L ↔ L.Finite ∨ Lᶜ.Finite := by
  have _ : Subsingleton α := subsingleton_of_nat_card_le_one (le_of_eq h1)
  have hne : Nonempty α := (Nat.card_pos_iff.mp (by omega)).1
  rcases hne with ⟨a₀⟩
  constructor
  · intro hrdef
    rw [isReverseDefinite_iff] at hrdef
    rcases hrdef with ⟨F, G, hF, _, hL⟩
    by_cases hG : ∃ g, g ∈ G
    · right
      rcases hG with ⟨g, hg⟩
      refine (finite_set_length_lt g.length).subset fun w hwc => ?_
      by_contra hge
      have hge' : g.length ≤ w.length := by simp only [Set.mem_ofPred_eq] at hge; omega
      have hpref : g <+: w := by
        refine ⟨w.drop g.length, ?_⟩
        have htake : w.take g.length = g :=
          List.ext_getElem (by simp [hge']) fun i hi₁ hi₂ => Subsingleton.elim _ _
        calc g ++ w.drop g.length = w.take g.length ++ w.drop g.length := by rw [htake]
          _ = w := List.take_append_drop _ _
      apply hwc
      rw [hL]
      exact Or.inr (mem_mul_top_iff.mpr ⟨g, hg, hpref⟩)
    · left
      push Not at hG
      have hEq : L = F := by
        ext w; rw [hL]
        change (w ∈ F ∨ w ∈ G * (⊤ : Language α)) ↔ w ∈ F
        rw [mem_mul_top_iff]
        constructor
        · rintro (hw | ⟨g, hg, _⟩)
          · exact hw
          · exact absurd hg (hG g)
        · exact Or.inl
      exact hEq ▸ hF
  · rintro (hfin | hcofin)
    · exact isReverseDefinite_of_finite hfin
    · obtain ⟨M, hM⟩ := exists_length_bound hcofin
      rw [isReverseDefinite_iff]
      refine ⟨{w ∈ L | w.length < M}, {List.replicate M a₀},
        (finite_set_length_lt M).subset fun _ hw => hw.2, Set.finite_singleton _, ?_⟩
      ext w
      change w ∈ L ↔ (w ∈ L ∧ w.length < M) ∨ w ∈ {List.replicate M a₀} * (⊤ : Language α)
      rw [mem_mul_top_iff]
      by_cases hlt : w.length < M
      · constructor
        · intro hw; exact Or.inl ⟨hw, hlt⟩
        · rintro (⟨hw, _⟩ | ⟨g, hg, hp⟩)
          · exact hw
          · change g ∈ ({List.replicate M a₀} : Set (List α)) at hg
            rw [Set.mem_singleton_iff] at hg
            have := hp.length_le; rw [hg, List.length_replicate] at this; omega
      · have hge : M ≤ w.length := by omega
        constructor
        · intro _
          right
          refine ⟨List.replicate M a₀, Set.mem_singleton _, w.drop M, ?_⟩
          have htake : w.take M = List.replicate M a₀ :=
            List.ext_getElem (by simp [hge]) fun i hi₁ hi₂ => Subsingleton.elim _ _
          calc List.replicate M a₀ ++ w.drop M = w.take M ++ w.drop M := by rw [htake]
            _ = w := List.take_append_drop _ _
        · intro _
          by_contra hwc
          exact absurd (hM w hwc) (by omega)

theorem isUniversallyWheeler_iff_finite_or_cofinite_of_card_eq_one {α : Type u} [Finite α]
    (h1 : Nat.card α = 1) (L : Language α) :
    IsUniversallyWheeler L ↔ L.Finite ∨ Lᶜ.Finite := by
  constructor
  · intro hUW
    rw [← isDefinite_iff_finite_or_cofinite_of_card_eq_one h1,
      isDefinite_iff_finite_or_uw_prefixes_univ]
    by_cases hfin : L.Finite
    · exact Or.inl hfin
    · exact Or.inr ⟨hUW, prefixes_eq_univ_of_infinite_of_card_eq_one h1 hfin⟩
  · intro h
    exact ((isDefinite_iff_finite_or_cofinite_of_card_eq_one h1 L).mpr h).isUniversallyWheeler

theorem isUniversallyWheeler_iff_isExistentiallyWheeler_of_card_eq_one {α : Type u} [Finite α]
    (h1 : Nat.card α = 1) (L : Language α) :
    IsUniversallyWheeler L ↔ IsExistentiallyWheeler L := by
  have _ : Subsingleton α := subsingleton_of_nat_card_le_one (le_of_eq h1)
  obtain ⟨le₀⟩ := exists_linearOrder α
  constructor
  · intro hUW
    exact (isExistentiallyWheeler_iff L).mpr ⟨le₀, ((isUniversallyWheeler_iff L).mp hUW).2 le₀⟩
  · intro hEW
    rw [isExistentiallyWheeler_iff] at hEW
    rcases hEW with ⟨le, hW⟩
    rw [isUniversallyWheeler_iff]
    refine ⟨hW.isRegular, fun le' => ?_⟩
    rw [isWheelerLanguage_iff] at hW ⊢
    rcases hW with ⟨Q, hF, M, hMW, hacc⟩
    rw [PDFA.isWheelerDFA_iff] at hMW
    rcases hMW with ⟨ord, hord⟩
    refine ⟨Q, hF, M, (PDFA.isWheelerDFA_iff M le').mpr ⟨ord, ?_⟩, hacc⟩
    refine ⟨hord.isTrimmed, hord.start_no_incoming, hord.start_min, ?_, hord.w2⟩
    intro p q p' q' a b _ _ hab
    have hEq : a = b := Subsingleton.elim a b
    exact absurd (hEq ▸ hab) (@lt_irrefl α le'.toPreorder b)

/-! ### Lemma 6 (`lemma:esiste`), Corollary 1 (`cor:nonSigma^*`), and Theorem 1 (`th:antonio`) -/

/-- **Lemma 6 (`lemma:esiste`, `main.tex:355-359, 700-733`)**: Let `|Σ| ≥ 2` and `L ∈ UW` with
`Pref(L) ≠ Σ*`. Then `(∃ ≤, Lᶜ ∉ W(≤))` if and only if `(Pref(L) ∩ Pref(Lᶜ)).Infinite`. -/
theorem exists_not_isWheelerLanguage_compl_iff_inter_prefixes_infinite {α : Type u} [Finite α]
    (hcard : 2 ≤ Nat.card α) {L : Language α} (hUW : IsUniversallyWheeler L)
    (hpref : prefixes L ≠ Set.univ) :
    (∃ le : LinearOrder α, ¬ IsWheelerLanguage le Lᶜ) ↔
      (prefixes L ∩ prefixes Lᶜ).Infinite := by
  classical
  have hneα : Nonempty α := (Nat.card_pos_iff.mp (by omega)).1
  have hreg : L.IsRegular := hUW.isRegular
  have hregC : Lᶜ.IsRegular := hreg.compl
  constructor
  · rintro ⟨le, hnotW⟩
    have hnotSLT : ¬ IsStrictlyLocallyTestable Lᶜ := fun hSLT =>
      hnotW (((isUniversallyWheeler_iff Lᶜ).mp hSLT.isUniversallyWheeler).2 le)
    obtain ⟨p, q, hpq, γ, hγ, hp_cyc, hq_cyc⟩ :=
      (not_isStrictlyLocallyTestable_iff_two_cycles hregC).mp hnotSLT
    obtain ⟨r, hr_ntop, hr_cyc⟩ : ∃ r : MinTrimmedState Lᶜ, r.val.val ≠ ⊤ ∧
        (minTrimmedDFA Lᶜ).evalFrom r γ = some r := by
      by_cases hptop : p.val.val = ⊤
      · refine ⟨q, fun hqtop => hpq (Subtype.ext (Subtype.ext (hptop.trans hqtop.symm))), hq_cyc⟩
      · exact ⟨p, hptop, hp_cyc⟩
    obtain ⟨u, hu⟩ := (isTrimmed_minTrimmedDFA Lᶜ).reachable r
    have hu' : (minTrimmedDFA Lᶜ).eval u = some r := ((minTrimmedDFA Lᶜ).mem_reaching).mp hu
    have hf_inj : Function.Injective (fun k : ℕ => u ++ wordPow γ k) := by
      intro k₁ k₂ hEq
      have hlen := congrArg List.length hEq
      simp only [List.length_append, wordPow_length] at hlen
      have hpos : 0 < γ.length := List.length_pos_of_ne_nil hγ
      exact Nat.eq_of_mul_eq_mul_right hpos (by omega)
    refine (Set.infinite_range_of_injective hf_inj).mono ?_
    rintro _ ⟨k, rfl⟩
    have hev : (minTrimmedDFA Lᶜ).eval (u ++ wordPow γ k) = some r :=
      (minTrimmedDFA Lᶜ).eval_append_eq_some.mpr
        ⟨r, hu', (minTrimmedDFA Lᶜ).evalFrom_wordPow hr_cyc k⟩
    have hq_eq : Lᶜ.leftQuotient (u ++ wordPow γ k) = r.val.val :=
      ((eval_minTrimmedDFA_eq_some Lᶜ r _).mp hev).symm
    refine ⟨?_, ?_⟩
    · by_contra hnot
      apply hr_ntop
      ext z
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      rw [← hq_eq, Language.mem_leftQuotient]
      intro hmem
      exact hnot (mem_prefixes.mpr ⟨z, hmem⟩)
    · have hmem : u ++ wordPow γ k ∈ prefixes (minTrimmedDFA Lᶜ).accepts :=
        eval_isSome_mem_prefixes (isTrimmed_minTrimmedDFA Lᶜ) hev
      rwa [accepts_minTrimmedDFA] at hmem
  · intro hinf
    have hnot_all : ∃ β : List α, β ∉ prefixes L := by
      by_contra hall
      push Not at hall
      apply hpref
      ext w; simp only [Set.mem_univ, iff_true]; exact hall w
    rcases hnot_all with ⟨β₀, hβ₀⟩
    have hβ₀_top : Lᶜ.leftQuotient β₀ = ⊤ := by
      ext z
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      rw [Language.mem_leftQuotient]
      intro hz; exact hβ₀ (mem_prefixes.mpr ⟨z, hz⟩)
    let qBar : MinTrimmedState Lᶜ := ⟨⟨⊤, ⟨β₀, hβ₀_top⟩⟩, ⟨[], trivial⟩⟩
    have hqBar_evalFrom : ∀ w : List α, (minTrimmedDFA Lᶜ).evalFrom qBar w = some qBar := by
      intro w
      rw [evalFrom_minTrimmedDFA_eq_some]
      ext z
      change z ∈ (⊤ : Language α) ↔ w ++ z ∈ (⊤ : Language α)
      exact ⟨fun _ => trivial, fun _ => trivial⟩
    obtain ⟨a₀⟩ := hneα
    let β := β₀ ++ [a₀]
    have hβ_ne : β ≠ [] := by simp [β]
    have hβ_reach : (minTrimmedDFA Lᶜ).eval β = some qBar := by
      have h0 : (minTrimmedDFA Lᶜ).eval β₀ = some qBar :=
        (eval_minTrimmedDFA_eq_some Lᶜ qBar β₀).mpr hβ₀_top.symm
      exact (minTrimmedDFA Lᶜ).eval_append_eq_some.mpr ⟨qBar, h0, hqBar_evalFrom [a₀]⟩
    have hfinQ : Finite (MinTrimmedState Lᶜ) := finite_minTrimmedState_of_isRegular hregC
    let _ : Fintype (MinTrimmedState Lᶜ) := Fintype.ofFinite _
    let n := Fintype.card (MinTrimmedState Lᶜ)
    have hnot_sub : ¬ (prefixes L ∩ prefixes Lᶜ) ⊆ {w : List α | w.length < n} := fun hsub =>
      hinf ((finite_set_length_lt n).subset hsub)
    rw [Set.not_subset] at hnot_sub
    rcases hnot_sub with ⟨w, ⟨hwL, hwLc⟩, hwGe⟩
    have hw_len : n ≤ w.length := by simp only [Set.mem_ofPred_eq] at hwGe; omega
    have hw_eval : ∃ r : MinTrimmedState Lᶜ, (minTrimmedDFA Lᶜ).eval w = some r := by
      have : w ∈ prefixes (minTrimmedDFA Lᶜ).accepts := by rwa [accepts_minTrimmedDFA]
      exact Option.isSome_iff_exists.mp (mem_prefixes_eval_isSome this)
    rcases hw_eval with ⟨rEnd, hrEnd⟩
    have hrEnd_ne : rEnd ≠ qBar := by
      intro hEq
      rcases mem_prefixes.mp hwL with ⟨z, hz⟩
      have h1 : rEnd.val.val = Lᶜ.leftQuotient w :=
        (eval_minTrimmedDFA_eq_some Lᶜ rEnd w).mp hrEnd
      have htop : Lᶜ.leftQuotient w = ⊤ := h1.symm.trans (congrArg (fun t => t.val.val) hEq)
      have : z ∈ Lᶜ.leftQuotient w := by rw [htop]; trivial
      exact this hz
    have hpref_eval : ∀ k : Fin (n + 1), ∃ r : MinTrimmedState Lᶜ,
        (minTrimmedDFA Lᶜ).eval (w.take k.val) = some r ∧
        (minTrimmedDFA Lᶜ).evalFrom r (w.drop k.val) = some rEnd := fun k => by
      have h := hrEnd
      rw [← List.take_append_drop k.val w, PDFA.eval_append_eq_some] at h
      exact h
    let path : Fin (n + 1) → MinTrimmedState Lᶜ := fun k => (hpref_eval k).choose
    have hnot_inj : ¬ Function.Injective path := by
      intro hinj
      have hle := Fintype.card_le_of_injective path hinj
      rw [Fintype.card_fin] at hle
      omega
    unfold Function.Injective at hnot_inj
    push Not at hnot_inj
    rcases hnot_inj with ⟨i₀, j₀, hEq, hne⟩
    obtain ⟨i, j, hij, hijEq⟩ : ∃ i j : Fin (n + 1), i < j ∧ path i = path j := by
      rcases lt_trichotomy i₀ j₀ with hlt | heq | hgt
      · exact ⟨i₀, j₀, hlt, hEq⟩
      · exact absurd heq hne
      · exact ⟨j₀, i₀, hgt, hEq.symm⟩
    let p := path i
    have hp_ne : p ≠ qBar := by
      intro hEqp
      have hd : (minTrimmedDFA Lᶜ).evalFrom p (w.drop i.val) = some rEnd :=
        (hpref_eval i).choose_spec.2
      rw [hEqp, hqBar_evalFrom] at hd
      exact hrEnd_ne (Option.some.inj hd).symm
    let α₀ := w.take i.val
    let γ₀ := (w.take j.val).drop i.val
    have hγ₀_ne : γ₀ ≠ [] := by
      intro h0
      have hlen : γ₀.length = j.val - i.val := by
        simp only [γ₀, List.length_drop, List.length_take]
        rw [min_eq_left (by omega)]
      rw [h0, List.length_nil] at hlen
      have : i.val < j.val := hij
      omega
    have hsplit : α₀ ++ γ₀ = w.take j.val := by
      dsimp only [α₀, γ₀]
      have hle_ij : i.val ≤ j.val := hij.le
      have ht : (w.take j.val).take i.val = w.take i.val := by
        rw [List.take_take, min_eq_left hle_ij]
      rw [← ht, List.take_append_drop]
    have hp_reach : (minTrimmedDFA Lᶜ).eval α₀ = some p := (hpref_eval i).choose_spec.1
    have hp_cyc0 : (minTrimmedDFA Lᶜ).evalFrom p γ₀ = some p := by
      have hj : (minTrimmedDFA Lᶜ).eval (w.take j.val) = some (path j) :=
        (hpref_eval j).choose_spec.1
      rw [← hsplit, PDFA.eval_append_eq_some] at hj
      rcases hj with ⟨r', hr', hγ'⟩
      have hrEq : r' = p := Option.some.inj (hr'.symm.trans hp_reach)
      rw [hrEq, ← hijEq] at hγ'
      exact hγ'
    let γ := wordPow γ₀ (α₀.length + 1)
    have hγ_ne : γ ≠ [] := wordPow_ne_nil hγ₀_ne (by omega)
    have hγ_len : α₀.length < γ.length := by
      rw [wordPow_length]
      have hpos : 0 < γ₀.length := List.length_pos_of_ne_nil hγ₀_ne
      have : α₀.length + 1 ≤ (α₀.length + 1) * γ₀.length := Nat.le_mul_of_pos_right _ hpos
      omega
    have hns_γα : ¬ γ <:+ α₀ := fun hs => by have := hs.length_le; omega
    have hp_cyc : (minTrimmedDFA Lᶜ).evalFrom p γ = some p :=
      (minTrimmedDFA Lᶜ).evalFrom_wordPow hp_cyc0 _
    have hq_cyc : (minTrimmedDFA Lᶜ).evalFrom qBar γ = some qBar := hqBar_evalFrom γ
    obtain ⟨le, hint⟩ : ∃ le : LinearOrder α, (minTrimmedDFA Lᶜ).IntertwinedAt le p qBar := by
      by_cases hasuf : α₀ <:+ γ
      · let g := γ.getLast hγ_ne
        have hex_x : ∃ x : α, x ≠ g := by
          by_contra hall
          push Not at hall
          have _ : Subsingleton α := ⟨fun a b => (hall a).trans (hall b).symm⟩
          have hle1 : Nat.card α ≤ 1 := nat_card_le_one_of_subsingleton
          omega
        rcases hex_x with ⟨x, hxg⟩
        obtain ⟨le, hlt_xg⟩ := exists_linearOrder_lt hxg
        refine ⟨le, ?_⟩
        rw [PDFA.intertwinedAt_iff]
        have hβx_reach : β ++ [x] ∈ (minTrimmedDFA Lᶜ).reaching qBar := by
          rw [PDFA.mem_reaching]
          exact (minTrimmedDFA Lᶜ).eval_append_eq_some.mpr ⟨qBar, hβ_reach, hqBar_evalFrom [x]⟩
        have hα_reach : α₀ ∈ (minTrimmedDFA Lᶜ).reaching p :=
          ((minTrimmedDFA Lᶜ).mem_reaching).mpr hp_reach
        have hαγ_reach : α₀ ++ γ ∈ (minTrimmedDFA Lᶜ).reaching p := by
          rw [PDFA.mem_reaching]
          exact (minTrimmedDFA Lᶜ).eval_append_eq_some.mpr ⟨p, hp_reach, hp_cyc⟩
        have hβxγ_reach : β ++ [x] ++ γ ∈ (minTrimmedDFA Lᶜ).reaching qBar := by
          rw [PDFA.mem_reaching]
          exact (minTrimmedDFA Lᶜ).eval_append_eq_some.mpr
            ⟨qBar, ((minTrimmedDFA Lᶜ).mem_reaching).mp hβx_reach, hq_cyc⟩
        have hne_αβx : α₀ ≠ β ++ [x] := fun hEq =>
          hp_ne (Option.some.inj
            (hp_reach.symm.trans (hEq ▸ ((minTrimmedDFA Lᶜ).mem_reaching).mp hβx_reach)))
        rcases colexLt_trichotomous le α₀ (β ++ [x]) with h1 | hEq | h2
        · have hlt2 : colexLt le (β ++ [x]) (α₀ ++ γ) := by
            have hγ_split : γ = γ.dropLast ++ [g] := (List.dropLast_append_getLast hγ_ne).symm
            rw [hγ_split, ← List.append_assoc]
            exact colexLt_concat_of_lt le _ _ hlt_xg
          exact ⟨α₀, hα_reach, α₀ ++ γ, hαγ_reach, β ++ [x], hβx_reach, β ++ [x], hβx_reach,
            h1, hlt2⟩
        · exact absurd hEq hne_αβx
        · have hlt2 : colexLt le α₀ (β ++ [x] ++ γ) :=
            (colexLt_iff_suffix_or_diff le α₀ (β ++ [x] ++ γ)).mpr
              (Or.inl ⟨hasuf.trans (List.suffix_append (β ++ [x]) γ),
                fun hEq => by have := congrArg List.length hEq; simp at this; omega⟩)
          exact ⟨α₀, hα_reach, α₀, hα_reach, β ++ [x] ++ γ, hβxγ_reach, β ++ [x], hβx_reach,
            hlt2, h2⟩
      · obtain ⟨le, hγα⟩ := exists_linearOrder_colexLt hns_γα hasuf
        refine ⟨le, ?_⟩
        rw [PDFA.intertwinedAt_iff]
        have hα_reach : α₀ ∈ (minTrimmedDFA Lᶜ).reaching p :=
          ((minTrimmedDFA Lᶜ).mem_reaching).mpr hp_reach
        have hβγ_reach : β ++ γ ∈ (minTrimmedDFA Lᶜ).reaching qBar := by
          rw [PDFA.mem_reaching]
          exact (minTrimmedDFA Lᶜ).eval_append_eq_some.mpr ⟨qBar, hβ_reach, hq_cyc⟩
        have hβα_reach : β ++ α₀ ∈ (minTrimmedDFA Lᶜ).reaching qBar := by
          rw [PDFA.mem_reaching]
          exact (minTrimmedDFA Lᶜ).eval_append_eq_some.mpr ⟨qBar, hβ_reach, hqBar_evalFrom α₀⟩
        have h1 : colexLt le (β ++ γ) α₀ := colexLt_of_append_of_gt_not_suffix le hγα hns_γα
        have h2 : colexLt le α₀ (β ++ α₀) :=
          (colexLt_iff_suffix_or_diff le α₀ (β ++ α₀)).mpr
            (Or.inl ⟨List.suffix_append β α₀, fun hEq => by
              have hlen := congrArg List.length hEq
              have hβ_pos : 0 < β.length := List.length_pos_of_ne_nil hβ_ne
              simp only [List.length_append] at hlen
              omega⟩)
        exact ⟨α₀, hα_reach, α₀, hα_reach, β ++ α₀, hβα_reach, β ++ γ, hβγ_reach, h2, h1⟩
    exact ⟨le, (not_isWheelerLanguage_iff_prod_cycle le hregC).mpr
      ⟨p, qBar, hp_ne, hint, γ, hγ_ne,
        (minTrimmedDFA Lᶜ).evalFrom_prod_eq_some.mpr ⟨hp_cyc, hq_cyc⟩⟩⟩

/-- **Corollary 1 (`cor:nonSigma^*`, `main.tex:363-388`)**: Let `|Σ| ≥ 2` and let `L` be a
regular language with `Pref(L) ≠ Σ*`. Then `L ∈ UW ∧ Lᶜ ∈ UW` iff `L ∈ RDEF`. -/
theorem isUniversallyWheeler_and_compl_iff_isReverseDefinite {α : Type u} [Finite α]
    (hcard : 2 ≤ Nat.card α) {L : Language α} (_hreg : L.IsRegular)
    (hpref : prefixes L ≠ Set.univ) :
    IsUniversallyWheeler L ∧ IsUniversallyWheeler Lᶜ ↔ IsReverseDefinite L := by
  constructor
  · rintro ⟨hUW, hUWc⟩
    have hfin : (prefixes L ∩ prefixes Lᶜ).Finite := by
      by_contra hinf
      obtain ⟨le, hnotW⟩ :=
        (exists_not_isWheelerLanguage_compl_iff_inter_prefixes_infinite hcard hUW hpref).mpr hinf
      exact hnotW (((isUniversallyWheeler_iff Lᶜ).mp hUWc).2 le)
    let F : Set (List α) := prefixes L ∩ prefixes Lᶜ
    let FL : Language α := {w | w ∈ F ∧ w ∈ L}
    let G : Set (List α) :=
      {w : List α | w ∈ prefixes L \ prefixes Lᶜ ∧ ∃ u ∈ F, ∃ a : α, w = u ++ [a]}
    have hG_fin : G.Finite := by
      have hprod : (F ×ˢ (Set.univ : Set α)).Finite := hfin.prod Set.finite_univ
      refine (hprod.image (fun p : List α × α => p.1 ++ [p.2])).subset ?_
      rintro w ⟨_, u, hu, a, rfl⟩
      exact ⟨(u, a), ⟨hu, trivial⟩, rfl⟩
    let GL : Language α := G
    rw [isReverseDefinite_iff]
    refine ⟨FL, GL, hfin.subset fun _ hw => hw.1, hG_fin, ?_⟩
    ext w
    change w ∈ L ↔ (w ∈ F ∧ w ∈ L) ∨ w ∈ GL * (⊤ : Language α)
    rw [mem_mul_top_iff]
    constructor
    · intro hwL
      by_cases hwc : w ∈ prefixes Lᶜ
      · exact Or.inl ⟨⟨mem_prefixes_of_mem hwL, hwc⟩, hwL⟩
      · right
        have hnil_F : [] ∈ F := by
          refine ⟨mem_prefixes.mpr ⟨w, by simpa using hwL⟩, ?_⟩
          by_contra hnil_c
          apply hpref
          ext u
          simp only [Set.mem_univ, iff_true, mem_prefixes]
          refine ⟨[], ?_⟩
          by_contra hu_notL
          exact hnil_c (mem_prefixes.mpr ⟨u ++ [], hu_notL⟩)
        let S := {k : ℕ | k ≤ w.length ∧ w.take k ∈ F}
        have hS_ne : S.Nonempty := ⟨0, Nat.zero_le _, by simpa using hnil_F⟩
        have hS_fin : S.Finite := (Set.finite_le_nat w.length).subset fun _ hk => hk.1
        let kMax := hS_fin.toFinset.max' (hS_fin.toFinset_nonempty.mpr hS_ne)
        have hkMax_mem : kMax ∈ S := hS_fin.mem_toFinset.mp (Finset.max'_mem _ _)
        have hkMax_lt : kMax < w.length := by
          rcases lt_or_eq_of_le hkMax_mem.1 with hlt | hEq
          · exact hlt
          · exfalso
            have : w ∈ F := by simpa [hEq] using hkMax_mem.2
            exact hwc this.2
        let u := w.take kMax
        let a := w[kMax]'hkMax_lt
        have hua_pref : u ++ [a] <+: w := by
          have : w.take (kMax + 1) = u ++ [a] := List.take_succ_eq_append_getElem hkMax_lt
          rw [← this]
          exact List.take_prefix _ _
        have hua_L : u ++ [a] ∈ prefixes L := by
          rcases hua_pref with ⟨t, ht⟩
          exact mem_prefixes.mpr ⟨t, ht.symm ▸ hwL⟩
        have hua_notLc : u ++ [a] ∉ prefixes Lᶜ := by
          intro hua_Lc
          have hk1 : kMax + 1 ∈ S := by
            refine ⟨by omega, ?_⟩
            rw [List.take_succ_eq_append_getElem hkMax_lt]
            exact ⟨hua_L, hua_Lc⟩
          have hle := Finset.le_max' hS_fin.toFinset (kMax + 1) (hS_fin.mem_toFinset.mpr hk1)
          omega
        exact ⟨u ++ [a], ⟨⟨hua_L, hua_notLc⟩, u, hkMax_mem.2, a, rfl⟩, hua_pref⟩
    · rintro (⟨_, hwL⟩ | ⟨g, ⟨⟨_, hg_notLc⟩, _⟩, t, rfl⟩)
      · exact hwL
      · by_contra hnot
        exact hg_notLc (mem_prefixes.mpr ⟨t, hnot⟩)
  · intro hrdef
    exact ⟨hrdef.isUniversallyWheeler, hrdef.compl.isUniversallyWheeler⟩

/-- **Theorem 1 (`th:antonio`, `main.tex:393-402`)**: For a regular language `L` over a finite
alphabet, both `L` and `Lᶜ` are universally Wheeler if and only if `L` is definite or reverse
definite (`L, Lᶜ ∈ UW ↔ L ∈ DEF ∪ RDEF`). -/
theorem isUniversallyWheeler_and_compl_iff_definite_or_reverseDefinite {α : Type u} [Finite α]
    {L : Language α} (hreg : L.IsRegular) :
    IsUniversallyWheeler L ∧ IsUniversallyWheeler Lᶜ ↔ IsDefinite L ∨ IsReverseDefinite L := by
  constructor
  · rintro ⟨hUW, hUWc⟩
    by_cases h0 : Nat.card α = 0
    · left
      have _ : IsEmpty α := isEmpty_of_nat_card_eq_zero h0
      apply isDefinite_of_finite
      refine (finite_set_length_le 0).subset fun w _ => ?_
      cases w with
      | nil => simp
      | cons a _ => exact (IsEmpty.false a).elim
    · by_cases h1 : Nat.card α = 1
      · left
        rw [isDefinite_iff_finite_or_cofinite_of_card_eq_one h1]
        exact (isUniversallyWheeler_iff_finite_or_cofinite_of_card_eq_one h1 L).mp hUW
      · have hcard2 : 2 ≤ Nat.card α := by omega
        by_cases hpref : prefixes L = Set.univ
        · left
          exact (isDefinite_iff_finite_or_uw_prefixes_univ L).mpr (Or.inr ⟨hUW, hpref⟩)
        · right
          exact (isUniversallyWheeler_and_compl_iff_isReverseDefinite hcard2 hreg hpref).mp
            ⟨hUW, hUWc⟩
  · rintro (hdef | hrdef)
    · exact ⟨hdef.isUniversallyWheeler, hdef.compl.isUniversallyWheeler⟩
    · exact ⟨hrdef.isUniversallyWheeler, hrdef.compl.isUniversallyWheeler⟩

/-! ### Example 1 (`ap:ex`) and Example 2 (`ex`, `main.tex:738-849`) -/

/-- The 2-letter alphabet `{a, b}` for Example 1 (`ap:ex`, `main.tex:738-812`). -/
inductive Ex1Alpha : Type
  | a
  | b
  deriving DecidableEq

instance : Fintype Ex1Alpha :=
  ⟨{.a, .b}, by rintro (_ | _) <;> simp⟩

/-- The minimum complete 6-state DFA `D_L^c` of Example 1 (`ap:ex`, `main.tex:743-761`):
`0 = s`, `1 = s_a`, `2 = s_b`, `3 = middle accepting`, `4 = q̄` (absorbing non-accepting),
`5 = q` (absorbing accepting). -/
@[expose]
def ex1CompleteDFA : PDFA Ex1Alpha (Fin 6) where
  start := some 0
  step q x :=
    match q, x with
    | 0, .a => some 1
    | 0, .b => some 2
    | 1, .a => some 4
    | 1, .b => some 3
    | 2, .a => some 3
    | 2, .b => some 5
    | 3, .a => some 3
    | 3, .b => some 4
    | 4, _ => some 4
    | 5, _ => some 5
  accept := {3, 5}

/-- Example 1 (`ap:ex`, `main.tex:738-812`): `ex1CompleteDFA` has both a nonempty `Q₁` (absorbing
accepting state `5`) and a nonempty `Q₂` (absorbing non-accepting state `4`). -/
theorem ex1CompleteDFA_has_both_absorbing :
    (minCompleteQ₁ ex1CompleteDFA.accepts).Nonempty ∧
    (minCompleteQ₂ ex1CompleteDFA.accepts).Nonempty := by
  have h5_all : ∀ w : List Ex1Alpha, ex1CompleteDFA.evalFrom 5 w = some 5 := by
    intro w; induction w with
    | nil => rfl
    | cons x ws ih => cases x <;> simpa [ex1CompleteDFA] using ih
  have h4_all : ∀ w : List Ex1Alpha, ex1CompleteDFA.evalFrom 4 w = some 4 := by
    intro w; induction w with
    | nil => rfl
    | cons x ws ih => cases x <;> simpa [ex1CompleteDFA] using ih
  constructor
  · rw [(remark_careful_Q₁ ex1CompleteDFA.accepts).2.1]
    refine ⟨[Ex1Alpha.b, Ex1Alpha.b], mem_prefixes.mpr ⟨[], ?_⟩, fun hmem => ?_⟩
    · rw [List.append_nil, PDFA.mem_accepts]
      exact ⟨5, rfl, by simp [ex1CompleteDFA]⟩
    · rcases mem_prefixes.mp hmem with ⟨z, hz⟩
      apply hz
      exact ex1CompleteDFA.mem_accepts.mpr
        ⟨5, ex1CompleteDFA.eval_append_eq_some.mpr ⟨5, rfl, h5_all z⟩, by simp [ex1CompleteDFA]⟩
  · rw [(remark_careful_Q₂ ex1CompleteDFA.accepts).2.1]
    refine ⟨[Ex1Alpha.a, Ex1Alpha.a], mem_prefixes.mpr ⟨[], ?_⟩, fun hmem => ?_⟩
    · rw [List.append_nil]
      intro hw
      have hw' : [Ex1Alpha.a, Ex1Alpha.a] ∈ ex1CompleteDFA.accepts := hw
      rcases ex1CompleteDFA.mem_accepts.mp hw' with ⟨q, hq, hacc⟩
      have : q = 4 := Option.some.inj hq.symm
      subst this
      simp [ex1CompleteDFA] at hacc
    · rcases mem_prefixes.mp hmem with ⟨z, hz⟩
      have hz' : [Ex1Alpha.a, Ex1Alpha.a] ++ z ∈ ex1CompleteDFA.accepts := hz
      rcases ex1CompleteDFA.mem_accepts.mp hz' with ⟨q, hq, hacc⟩
      rw [PDFA.eval_append_eq_some] at hq
      rcases hq with ⟨r, hr, hrz⟩
      have hr4 : r = 4 := Option.some.inj hr.symm
      rw [hr4, h4_all z] at hrz
      have hq4 : q = 4 := Option.some.inj hrz.symm
      subst hq4
      simp [ex1CompleteDFA] at hacc

/-- The 3-letter alphabet `{a, b, c}` for Example 2 (`ex`, `main.tex:814-849`). -/
inductive Ex2Alpha : Type
  | a
  | b
  | c
  deriving DecidableEq

instance : Fintype Ex2Alpha :=
  ⟨{.a, .b, .c}, by rintro (_ | _ | _) <;> simp⟩

/-- The standard alphabet order `a < b < c` on `Ex2Alpha`. -/
@[expose, instance_reducible]
def ex2AlphaOrder : LinearOrder Ex2Alpha :=
  LinearOrder.lift' (fun | .a => (0 : Fin 3) | .b => 1 | .c => 2)
    (fun x y h => by cases x <;> cases y <;> simp_all)

/-- The 4-state minimum trimmed (and complete) DFA of Example 2 (`ex`, `main.tex:821-835`):
states `0, 1, 2, 3` correspond to `1, 2, 3, 4` in Figure `barLinUW`. -/
@[expose]
def ex2DFA : PDFA Ex2Alpha (Fin 4) where
  start := some 0
  step q x :=
    match q, x with
    | 0, .a => some 1
    | 0, .b => some 3
    | 0, .c => some 3
    | 1, .a => some 2
    | 1, .b => some 3
    | 1, .c => some 3
    | 2, .a => some 3
    | 2, .b => some 1
    | 2, .c => some 2
    | 3, _ => some 3
  accept := {2, 3}

/-- The 3-state trimmed DFA for the complement language of Example 2 (`main.tex:837-845`). -/
@[expose]
def ex2ComplDFA : PDFA Ex2Alpha (Fin 3) where
  start := some 0
  step q x :=
    match q, x with
    | 0, .a => some 1
    | 1, .a => some 2
    | 2, .b => some 1
    | 2, .c => some 2
    | _, _ => none
  accept := {0, 1}

theorem ex2DFA_isMinimalTrimmed : ex2DFA.IsMinimalTrimmed := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro q
    fin_cases q
    · exact ⟨[], (ex2DFA.mem_reaching).mpr rfl⟩
    · exact ⟨[.a], (ex2DFA.mem_reaching).mpr rfl⟩
    · exact ⟨[.a, .a], (ex2DFA.mem_reaching).mpr rfl⟩
    · exact ⟨[.b], (ex2DFA.mem_reaching).mpr rfl⟩
  · intro q
    fin_cases q
    · exact ⟨[.b], (ex2DFA.mem_acceptsFrom).mpr ⟨3, rfl, by simp [ex2DFA]⟩⟩
    · exact ⟨[.a], (ex2DFA.mem_acceptsFrom).mpr ⟨2, rfl, by simp [ex2DFA]⟩⟩
    · exact ⟨[], (ex2DFA.mem_acceptsFrom).mpr ⟨2, rfl, by simp [ex2DFA]⟩⟩
    · exact ⟨[], (ex2DFA.mem_acceptsFrom).mpr ⟨3, rfl, by simp [ex2DFA]⟩⟩
  · intro p q hEq
    have h0 : ∀ s : Fin 4, ([] ∈ ex2DFA.acceptsFrom s) ↔ (s = 2 ∨ s = 3) := by
      intro s; fin_cases s <;> simp [ex2DFA, PDFA.mem_acceptsFrom]
    have ha : ∀ s : Fin 4, ([.a] ∈ ex2DFA.acceptsFrom s) ↔ (s = 1 ∨ s = 2 ∨ s = 3) := by
      intro s; fin_cases s <;> simp [ex2DFA, PDFA.mem_acceptsFrom]
    have hb : ∀ s : Fin 4, ([.b] ∈ ex2DFA.acceptsFrom s) ↔ (s = 0 ∨ s = 1 ∨ s = 3) := by
      intro s; fin_cases s <;> simp [ex2DFA, PDFA.mem_acceptsFrom]
    have h0' : [] ∈ ex2DFA.acceptsFrom p ↔ [] ∈ ex2DFA.acceptsFrom q := by rw [hEq]
    have ha' : [.a] ∈ ex2DFA.acceptsFrom p ↔ [.a] ∈ ex2DFA.acceptsFrom q := by rw [hEq]
    have hb' : [.b] ∈ ex2DFA.acceptsFrom p ↔ [.b] ∈ ex2DFA.acceptsFrom q := by rw [hEq]
    rw [h0 p, h0 q] at h0'
    rw [ha p, ha q] at ha'
    rw [hb p, hb q] at hb'
    fin_cases p <;> fin_cases q <;> simp_all

theorem ex2DFA_prefixes_eq_univ : prefixes ex2DFA.accepts = Set.univ := by
  have hcomp : ex2DFA.IsComplete := ⟨rfl, fun q x => by fin_cases q <;> cases x <;> rfl⟩
  ext w
  simp only [Set.mem_univ, iff_true]
  obtain ⟨r, hr⟩ := hcomp.evalFrom_exists 0 w
  have hev : ex2DFA.eval w = some r := hr
  exact eval_isSome_mem_prefixes ex2DFA_isMinimalTrimmed.isTrimmed hev

theorem ex2ComplDFA_accepts : ex2ComplDFA.accepts = ex2DFA.acceptsᶜ := by
  have h3_all : ∀ w : List Ex2Alpha, ex2DFA.evalFrom 3 w = some 3 := by
    intro w; induction w with
    | nil => rfl
    | cons x ws ih => cases x <;> simpa [ex2DFA] using ih
  have hrel : ∀ (q : Fin 3) (w : List Ex2Alpha),
      (ex2ComplDFA.evalFrom q w).map Fin.castSucc =
        match ex2DFA.evalFrom q.castSucc w with
        | some 3 => none
        | other => other := by
    intro q w
    induction w generalizing q with
    | nil =>
      fin_cases q <;> rfl
    | cons x ws ih =>
      fin_cases q <;> cases x
      · simpa [ex2ComplDFA, ex2DFA, PDFA.evalFrom_cons] using ih 1
      · change none = match ex2DFA.evalFrom 3 ws with | some 3 => none | other => other
        rw [h3_all]; rfl
      · change none = match ex2DFA.evalFrom 3 ws with | some 3 => none | other => other
        rw [h3_all]; rfl
      · simpa [ex2ComplDFA, ex2DFA, PDFA.evalFrom_cons] using ih 2
      · change none = match ex2DFA.evalFrom 3 ws with | some 3 => none | other => other
        rw [h3_all]; rfl
      · change none = match ex2DFA.evalFrom 3 ws with | some 3 => none | other => other
        rw [h3_all]; rfl
      · change none = match ex2DFA.evalFrom 3 ws with | some 3 => none | other => other
        rw [h3_all]; rfl
      · simpa [ex2ComplDFA, ex2DFA, PDFA.evalFrom_cons] using ih 1
      · simpa [ex2ComplDFA, ex2DFA, PDFA.evalFrom_cons] using ih 2
  ext w
  rw [PDFA.mem_accepts]
  have hw := hrel 0 w
  change (ex2ComplDFA.eval w).map Fin.castSucc =
    match ex2DFA.eval w with | some 3 => none | other => other at hw
  have hcomp : ex2DFA.IsComplete := ⟨rfl, fun q x => by fin_cases q <;> cases x <;> rfl⟩
  obtain ⟨r, hr⟩ := hcomp.evalFrom_exists 0 w
  have hev : ex2DFA.eval w = some r := hr
  rw [hev] at hw
  constructor
  · rintro ⟨q, hq, hqAcc⟩ hwL
    have hwL' : w ∈ ex2DFA.accepts := hwL
    rcases ex2DFA.mem_accepts.mp hwL' with ⟨r', hr', hr'Acc⟩
    have hrEq : r = r' := Option.some.inj (hev.symm.trans hr')
    subst hrEq
    rw [hq] at hw
    fin_cases r
    · simp [ex2DFA] at hr'Acc
    · simp [ex2DFA] at hr'Acc
    · simp only [Option.map_some, Option.some.injEq] at hw
      have hq2 : q = 2 := by fin_cases q <;> simp_all
      subst hq2
      simp [ex2ComplDFA] at hqAcc
    · simp at hw
  · intro hwc
    have hrNot : r ∉ ex2DFA.accept := fun hacc => hwc (ex2DFA.mem_accepts.mpr ⟨r, hev, hacc⟩)
    fin_cases r
    · cases h : ex2ComplDFA.eval w with
      | none => rw [h] at hw; simp at hw
      | some q =>
        rw [h] at hw
        have hq0 : q = 0 := by fin_cases q <;> simp_all
        exact ⟨q, rfl, by rw [hq0]; simp [ex2ComplDFA]⟩
    · cases h : ex2ComplDFA.eval w with
      | none => rw [h] at hw; simp at hw
      | some q =>
        rw [h] at hw
        have hq1 : q = 1 := by fin_cases q <;> simp_all
        exact ⟨q, rfl, by rw [hq1]; simp [ex2ComplDFA]⟩
    · exact absurd (by simp [ex2DFA]) hrNot
    · exact absurd (by simp [ex2DFA]) hrNot

theorem ex2ComplDFA_isMinimalTrimmed : ex2ComplDFA.IsMinimalTrimmed := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro q
    fin_cases q
    · exact ⟨[], (ex2ComplDFA.mem_reaching).mpr rfl⟩
    · exact ⟨[.a], (ex2ComplDFA.mem_reaching).mpr rfl⟩
    · exact ⟨[.a, .a], (ex2ComplDFA.mem_reaching).mpr rfl⟩
  · intro q
    fin_cases q
    · exact ⟨[], (ex2ComplDFA.mem_acceptsFrom).mpr ⟨0, rfl, by simp [ex2ComplDFA]⟩⟩
    · exact ⟨[], (ex2ComplDFA.mem_acceptsFrom).mpr ⟨1, rfl, by simp [ex2ComplDFA]⟩⟩
    · exact ⟨[.b], (ex2ComplDFA.mem_acceptsFrom).mpr ⟨1, rfl, by simp [ex2ComplDFA]⟩⟩
  · intro p q hEq
    have h0 : ∀ s : Fin 3, ([] ∈ ex2ComplDFA.acceptsFrom s) ↔ (s = 0 ∨ s = 1) := by
      intro s; fin_cases s <;> simp [ex2ComplDFA, PDFA.mem_acceptsFrom]
    have ha : ∀ s : Fin 3, ([.a] ∈ ex2ComplDFA.acceptsFrom s) ↔ (s = 0) := by
      intro s; fin_cases s <;> simp [ex2ComplDFA, PDFA.mem_acceptsFrom]
    have h0' : [] ∈ ex2ComplDFA.acceptsFrom p ↔ [] ∈ ex2ComplDFA.acceptsFrom q := by rw [hEq]
    have ha' : [.a] ∈ ex2ComplDFA.acceptsFrom p ↔ [.a] ∈ ex2ComplDFA.acceptsFrom q := by rw [hEq]
    rw [h0 p, h0 q] at h0'
    rw [ha p, ha q] at ha'
    fin_cases p <;> fin_cases q <;> simp_all

/-- **Example 2 (`ex`, `main.tex:814-849`)**: There exists a regular language `L` with
`Pref(L) = Σ*` such that `Lᶜ ∈ UW` while `L ∉ UW`. In particular, `UW` is not closed under
complement and the converse of Remark 2 fails. -/
theorem not_closed_under_compl_isUniversallyWheeler :
    ex2DFA.accepts.IsRegular ∧
    prefixes ex2DFA.accepts = Set.univ ∧
    IsUniversallyWheeler ex2DFA.acceptsᶜ ∧
    ¬ IsUniversallyWheeler ex2DFA.accepts := by
  refine ⟨ex2DFA.isRegular_accepts, ex2DFA_prefixes_eq_univ, ?_, ?_⟩
  · rw [← ex2ComplDFA_accepts]
    have hSLT : IsStrictlyLocallyTestable ex2ComplDFA.accepts := by
      by_contra hnotSLT
      obtain ⟨p', q', hp'q', γ, hγ, hp', hq'⟩ :=
        (not_isStrictlyLocallyTestable_iff_two_cycles ex2ComplDFA.isRegular_accepts).mp hnotSLT
      let e := isoMinTrimmedDFA ex2ComplDFA ex2ComplDFA_isMinimalTrimmed
      let p := e.toEquiv.symm p'
      let q := e.toEquiv.symm q'
      have hpq : p ≠ q := fun h => hp'q' (by simpa [p, q] using congrArg e.toEquiv h)
      have hcyc : ∀ (s' : MinTrimmedState ex2ComplDFA.accepts),
          (minTrimmedDFA ex2ComplDFA.accepts).evalFrom s' γ = some s' →
          ex2ComplDFA.evalFrom (e.toEquiv.symm s') γ = some (e.toEquiv.symm s') := by
        intro s' hs'
        have hm := e.map_evalFrom (e.toEquiv.symm s') γ
        simp only [Equiv.apply_symm_apply] at hm
        rw [hs'] at hm
        rcases Option.map_eq_some_iff.mp hm with ⟨r, hr, hrEq⟩
        have hEq : r = e.toEquiv.symm s' :=
          e.toEquiv.injective (hrEq.trans (Equiv.apply_symm_apply e.toEquiv s').symm)
        rw [hEq] at hr
        exact hr
      have hp_c := hcyc p' hp'
      have hq_c := hcyc q' hq'
      have hsplit : γ = γ.dropLast ++ [γ.getLast hγ] := (List.dropLast_append_getLast hγ).symm
      let la := γ.getLast hγ
      have hp_c_orig := hp_c
      have hq_c_orig := hq_c
      rw [hsplit, PDFA.evalFrom_concat_eq_some] at hp_c hq_c
      rcases hp_c with ⟨rp, _, hrp⟩
      rcases hq_c with ⟨rq, _, hrq⟩
      have h0_no_in : ∀ (u : Fin 3) (x : Ex2Alpha), ex2ComplDFA.step u x ≠ some 0 := by
        intro u x; fin_cases u <;> cases x <;> simp [ex2ComplDFA]
      have h1_a : ∀ (u : Fin 3), ex2ComplDFA.step u .a = some 1 → u = 0 := by
        intro u hu; fin_cases u <;> simp [ex2ComplDFA] at hu ⊢
      have hp0 : p ≠ 0 := fun h => h0_no_in rp la (h ▸ hrp)
      have hq0 : q ≠ 0 := fun h => h0_no_in rq la (h ▸ hrq)
      have hfin3 : ∀ u v : Fin 3, u ≠ v → u ≠ 0 → v ≠ 0 → (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by
        decide
      have hpq_12 : (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) := hfin3 p q hpq hp0 hq0
      have hcontra_12 :
          ex2ComplDFA.evalFrom 1 γ = some 1 → ex2ComplDFA.evalFrom 2 γ = some 2 → False := by
        intro h1 h2
        let γ₂ := wordPow γ 2
        have h1' : ex2ComplDFA.evalFrom 1 γ₂ = some 1 := ex2ComplDFA.evalFrom_wordPow h1 2
        have h2' : ex2ComplDFA.evalFrom 2 γ₂ = some 2 := ex2ComplDFA.evalFrom_wordPow h2 2
        have hγ₂_ne : γ₂ ≠ [] := wordPow_ne_nil hγ (by omega)
        have hγ₂_len : 2 ≤ γ₂.length := by
          rw [wordPow_length]
          have := List.length_pos_of_ne_nil hγ
          omega
        let lb := γ₂.getLast hγ₂_ne
        have hsp2 : γ₂ = γ₂.dropLast ++ [lb] := (List.dropLast_append_getLast hγ₂_ne).symm
        rw [hsp2, PDFA.evalFrom_concat_eq_some] at h1' h2'
        rcases h1' with ⟨u₁, hu₁, hu₁b⟩
        rcases h2' with ⟨u₂, hu₂, hu₂b⟩
        have hb_eq : lb = .a := by
          have hdec : ∀ (v₁ v₂ : Fin 3) (x : Ex2Alpha),
              ex2ComplDFA.step v₁ x = some 1 → ex2ComplDFA.step v₂ x = some 2 → x = .a := by
            decide
          exact hdec u₁ u₂ lb hu₁b hu₂b
        rw [hb_eq] at hu₁b
        have hu₁0 : u₁ = 0 := h1_a u₁ hu₁b
        rw [hu₁0] at hu₁
        have hdl_ne : γ₂.dropLast ≠ [] := by
          intro hnil
          have hlen := congrArg List.length hsp2
          rw [hnil] at hlen; simp only [List.nil_append, List.length_singleton] at hlen; omega
        have hsp3 : γ₂.dropLast = γ₂.dropLast.dropLast ++ [γ₂.dropLast.getLast hdl_ne] :=
          (List.dropLast_append_getLast hdl_ne).symm
        rw [hsp3, PDFA.evalFrom_concat_eq_some] at hu₁
        rcases hu₁ with ⟨w, _, hw0⟩
        exact h0_no_in w _ hw0
      rcases hpq_12 with ⟨hp1, hq2⟩ | ⟨hp2, hq1⟩
      · exact hcontra_12 (hp1 ▸ hp_c_orig) (hq2 ▸ hq_c_orig)
      · exact hcontra_12 (hq1 ▸ hq_c_orig) (hp2 ▸ hp_c_orig)
    exact hSLT.isUniversallyWheeler
  · intro hUW
    have hW := ((isUniversallyWheeler_iff _).mp hUW).2 ex2AlphaOrder
    refine (not_isWheelerLanguage_iff_prod_cycle_of_minimal ex2DFA ex2DFA_isMinimalTrimmed
      ex2AlphaOrder).mpr ?_ hW
    refine ⟨2, 3, by decide, ?_, [.c], by decide, rfl⟩
    rw [PDFA.intertwinedAt_iff]
    refine ⟨[.a, .a], (ex2DFA.mem_reaching).mpr rfl, [.a, .a, .c], (ex2DFA.mem_reaching).mpr rfl,
      [.b], (ex2DFA.mem_reaching).mpr rfl, [.b], (ex2DFA.mem_reaching).mpr rfl, ?_, ?_⟩
    · rw [colexLt_iff_lex_reverse]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append]
      exact List.Lex.rel (by decide)
    · rw [colexLt_iff_lex_reverse]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append]
      exact List.Lex.rel (by decide)

end Papers.arxiv_2504_19537
