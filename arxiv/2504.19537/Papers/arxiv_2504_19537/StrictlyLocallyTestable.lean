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

public import Papers.arxiv_2504_19537.Wheeler
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Logic.Embedding.Set
import Mathlib.Order.WellFoundedSet

/-!
# Strictly Locally Testable Languages, Caron's Theorem, and Complement Remarks

This module formalizes Section 3 and Appendix B (`main.tex:285-402, 660-849`) of
`arXiv:2504.19537` directly under standard Lean axioms:

* **Lemma 3 (`lem:caron`, Caron 1998, `main.tex:303-304`)**:
  `L ∉ SLT` iff `D_L` contains two equally labeled nonempty cycles from distinct states `p ≠ q`.
* **Lemma 4 (`lem:slt_are_uw`, `main.tex:309-310`)**:
  `SLT ⊆ UW`, and in particular `DEF ∪ RDEF ⊆ UW`.
* **Remark 1 (`rem:careful`, `main.tex:317-332`)**:
  Partition `Q₁, Q₂, Q₃` of `D_L^c` and absorbing states `q`, `q̄`.
* **Remark 2 (`rem:complement`, `main.tex:338-343`)**:
  If `Pref(L) = Σ*` and `L ∈ W(≤)` (resp. `L ∈ UW`), then `Lᶜ ∈ W(≤)` (resp. `Lᶜ ∈ UW`).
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
* **Example 1 (`ap:ex`, `main.tex:738-812`)** and **Example 2 (`ex`, `main.tex:814-849`)**:
  Concrete finite automata illustrating Remark 1 and showing that `UW` is not closed under
  complement (even when `Pref(L) = Σ*` and `Lᶜ ∈ UW`).

## Main results

* `Papers.arxiv_2504_19537.not_isStrictlyLocallyTestable_iff_two_cycles` (Lemma 3)
* `Papers.arxiv_2504_19537.IsStrictlyLocallyTestable.isUniversallyWheeler` (Lemma 4)
* `Papers.arxiv_2504_19537.isWheelerLanguage_compl_of_prefixes_eq_univ` (Remark 2)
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

/-! ### Finite word sets, regularity, and complement closure of `DEF` and `RDEF` -/

/-- Words of length at most `N` over a finite alphabet form a finite set. -/
theorem finite_set_length_le {α : Type u} [Finite α] (N : ℕ) :
    ({w : List α | w.length ≤ N}).Finite := by
  let f : {w : List α // w.length ≤ N} → (Fin N → Option α) := fun w i => w.val[i.val]?
  have hfin : Finite {w : List α // w.length ≤ N} := by
    refine Finite.of_injective f ?_
    intro x y hxy
    apply Subtype.ext
    refine List.ext_getElem? fun i => ?_
    by_cases hi : i < N
    · exact congrFun hxy ⟨i, hi⟩
    · have hx : x.val.length ≤ i := le_trans x.property (by omega)
      have hy : y.val.length ≤ i := le_trans y.property (by omega)
      rw [List.getElem?_eq_none hx, List.getElem?_eq_none hy]
  exact Set.finite_coe_iff.mp hfin

theorem finite_set_length_lt {α : Type u} [Finite α] (N : ℕ) :
    ({w : List α | w.length < N}).Finite :=
  (finite_set_length_le N).subset fun _ hw => Nat.le_of_lt hw

theorem finite_set_length_eq {α : Type u} [Finite α] (N : ℕ) :
    ({w : List α | w.length = N}).Finite :=
  (finite_set_length_le N).subset fun _ hw => le_of_eq hw

theorem exists_length_bound {α : Type u} {S : Set (List α)} (hS : S.Finite) :
    ∃ M : ℕ, ∀ w ∈ S, w.length < M := by
  classical
  refine ⟨hS.toFinset.sup List.length + 1, fun w hw => ?_⟩
  have hle : w.length ≤ hS.toFinset.sup List.length :=
    Finset.le_sup (f := List.length) (hS.mem_toFinset.mpr hw)
  omega

theorem exists_length_bound₄ {α : Type u} {A B C D : Language α}
    (hA : (A : Set (List α)).Finite) (hB : (B : Set (List α)).Finite)
    (hC : (C : Set (List α)).Finite) (hD : (D : Set (List α)).Finite) :
    ∃ M : ℕ, (∀ w ∈ A, w.length < M) ∧ (∀ w ∈ B, w.length < M) ∧
      (∀ w ∈ C, w.length < M) ∧ (∀ w ∈ D, w.length < M) := by
  obtain ⟨MA, hMA⟩ := exists_length_bound hA
  obtain ⟨MB, hMB⟩ := exists_length_bound hB
  obtain ⟨MC, hMC⟩ := exists_length_bound hC
  obtain ⟨MD, hMD⟩ := exists_length_bound hD
  refine ⟨max (max MA MB) (max MC MD), fun w hw => lt_of_lt_of_le (hMA w hw) (by omega),
    fun w hw => lt_of_lt_of_le (hMB w hw) (by omega),
    fun w hw => lt_of_lt_of_le (hMC w hw) (by omega),
    fun w hw => lt_of_lt_of_le (hMD w hw) (by omega)⟩

theorem prefix_of_prefix_append {α : Type u} {h a b : List α}
    (hp : h <+: a ++ b) (hlen : h.length ≤ a.length) : h <+: a := by
  rcases hp with ⟨t, ht⟩
  have htake := congrArg (List.take h.length) ht
  rw [List.take_left, List.take_append_of_le_length hlen] at htake
  rw [htake]
  exact List.take_prefix _ _

theorem suffix_of_suffix_append {α : Type u} {k a b : List α}
    (hs : k <:+ a ++ b) (hlen : k.length ≤ b.length) : k <:+ b := by
  rw [← List.reverse_prefix] at hs ⊢
  rw [List.reverse_append] at hs
  exact prefix_of_prefix_append hs (by simpa using hlen)

theorem infix_left_or_right_of_append_three {α : Type u} {v a b c : List α}
    (hi : v <:+: a ++ b ++ c) (hlen : v.length ≤ b.length) :
    v <:+: a ++ b ∨ v <:+: b ++ c := by
  rcases hi with ⟨s, t, hst⟩
  by_cases hpos : s.length + v.length ≤ (a ++ b).length
  · left
    have hp : s ++ v <+: a ++ b :=
      prefix_of_prefix_append ⟨t, hst⟩ (by simpa using hpos)
    exact (List.suffix_append s v).isInfix.trans hp.isInfix
  · right
    have hsuf : v ++ t <:+ b ++ c := by
      refine suffix_of_suffix_append ⟨s, by simpa [List.append_assoc] using hst⟩ ?_
      have hl := congrArg List.length hst
      simp only [List.length_append] at hl hpos ⊢
      omega
    exact (List.prefix_append v t).isInfix.trans hsuf.isInfix

theorem eval_minCompleteDFA_eq_some {α : Type u} (L : Language α)
    (q : MinCompleteState L) (w : List α) :
    (minCompleteDFA L).eval w = some q ↔ q.val = L.leftQuotient w := by
  obtain ⟨r, hr, hrVal⟩ := eval_minCompleteDFA_val L w
  rw [hr, Option.some.injEq]
  constructor
  · rintro rfl; exact hrVal
  · intro h; exact Subtype.ext (hrVal.trans h.symm)

theorem PDFA.IsComplete.evalFrom_exists {α : Type u} {Q : Type v} {M : PDFA α Q}
    (hC : M.IsComplete) (q : Q) (w : List α) : ∃ r : Q, M.evalFrom q w = some r := by
  induction w generalizing q with
  | nil => exact ⟨q, rfl⟩
  | cons a ws ih =>
    obtain ⟨q₁, hq₁⟩ := Option.isSome_iff_exists.mp (hC.step_isSome q a)
    obtain ⟨r, hr⟩ := ih q₁
    exact ⟨r, by rw [PDFA.evalFrom_cons, hq₁]; exact hr⟩

theorem mem_mul_top_iff {α : Type u} {H : Language α} {w : List α} :
    w ∈ H * (⊤ : Language α) ↔ ∃ h ∈ H, h <+: w := by
  rw [Language.mem_mul]
  constructor
  · rintro ⟨a, ha, b, _, rfl⟩
    exact ⟨a, ha, b, rfl⟩
  · rintro ⟨a, ha, b, rfl⟩
    exact ⟨a, ha, b, trivial, rfl⟩

theorem mem_top_mul_iff {α : Type u} {K : Language α} {w : List α} :
    w ∈ (⊤ : Language α) * K ↔ ∃ k ∈ K, k <:+ w := by
  rw [Language.mem_mul]
  constructor
  · rintro ⟨a, _, b, hb, rfl⟩
    exact ⟨b, hb, a, rfl⟩
  · rintro ⟨b, hb, a, rfl⟩
    exact ⟨a, trivial, b, hb, rfl⟩

theorem mem_top_mul_top_iff {α : Type u} {W : Language α} {w : List α} :
    w ∈ (⊤ : Language α) * W * (⊤ : Language α) ↔ ∃ u ∈ W, u <:+: w := by
  rw [Language.mem_mul]
  constructor
  · rintro ⟨ab, hab, c, _, rfl⟩
    rw [Language.mem_mul] at hab
    rcases hab with ⟨a, _, b, hb, rfl⟩
    exact ⟨b, hb, a, c, rfl⟩
  · rintro ⟨b, hb, a, c, rfl⟩
    exact ⟨a ++ b, Language.mem_mul.mpr ⟨a, trivial, b, hb, rfl⟩, c, trivial, rfl⟩

private def sltStepPref {α : Type u} (M : ℕ) (u : {l : List α // l.length ≤ M}) (a : α) :
    {l : List α // l.length ≤ M} :=
  if hlen : u.val.length < M then ⟨u.val ++ [a], by simp; omega⟩ else u

private def sltStepSuff {α : Type u} (M : ℕ) (v : {l : List α // l.length ≤ M}) (a : α) :
    {l : List α // l.length ≤ M} :=
  ⟨(v.val ++ [a]).drop ((v.val ++ [a]).length - M), by simp; omega⟩

/-- Every strictly locally testable language over a finite alphabet is regular. -/
theorem IsStrictlyLocallyTestable.isRegular {α : Type u} [Finite α] {L : Language α}
    (h : IsStrictlyLocallyTestable L) : L.IsRegular := by
  classical
  rw [isStrictlyLocallyTestable_iff] at h
  rcases h with ⟨H, K, W, F, hH, hK, hW, hF, hL⟩
  obtain ⟨M₁, hltH, hltK, hltW, hltF⟩ := exists_length_bound₄ hH hK hW hF
  let M := M₁ + 1
  have hltH' : ∀ w ∈ H, w.length < M := fun w hw => Nat.lt_succ_of_lt (hltH w hw)
  have hltK' : ∀ w ∈ K, w.length < M := fun w hw => Nat.lt_succ_of_lt (hltK w hw)
  have hltW' : ∀ w ∈ W, w.length < M := fun w hw => Nat.lt_succ_of_lt (hltW w hw)
  have hltF' : ∀ w ∈ F, w.length < M := fun w hw => Nat.lt_succ_of_lt (hltF w hw)
  let Q := {u : List α // u.length ≤ M} × {v : List α // v.length ≤ M} × Bool
  have hQ_fin : Finite {u : List α // u.length ≤ M} :=
    Set.finite_coe_iff.mpr (finite_set_length_le M)
  let hasWSuff : List α → Bool := fun v => decide (∃ u ∈ W, u <:+ v)
  let D : DFA α Q :=
    { step := fun s a =>
        let p' := sltStepPref M s.1 a
        let q' := sltStepSuff M s.2.1 a
        (p', q', s.2.2 || hasWSuff q'.val)
      start := (⟨[], Nat.zero_le _⟩, ⟨[], Nat.zero_le _⟩, hasWSuff [])
      accept := {s | (s.1.val.length < M ∧ s.1.val ∈ F) ∨
        ((∃ h ∈ H, h <+: s.1.val) ∧ (∃ k ∈ K, k <:+ s.2.1.val) ∧ s.2.2 = false)} }
  have heval : ∀ w : List α,
      (D.eval w).1.val = w.take M ∧
      (D.eval w).2.1.val = w.drop (w.length - M) ∧
      ((D.eval w).2.2 = true ↔ ∃ u ∈ W, u <:+: w) := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      refine ⟨rfl, by simp [D], ?_⟩
      simp only [DFA.eval_nil, D, hasWSuff, decide_eq_true_eq]
      constructor
      · rintro ⟨u, hu, hs⟩; exact ⟨u, hu, hs.isInfix⟩
      · rintro ⟨u, hu, hi⟩
        have hu0 : u = [] := by
          rcases hi with ⟨s, t, hst⟩
          have hlen := congrArg List.length hst
          simp only [List.length_append, List.length_nil] at hlen
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst hu0
        exact ⟨[], hu, List.suffix_refl []⟩
    | append_singleton w a ih =>
      rcases ih with ⟨hp, hs, hw⟩
      rw [DFA.eval_append_singleton]
      have h1 : (sltStepPref M (D.eval w).1 a).val = (w ++ [a]).take M := by
        unfold sltStepPref
        split_ifs with hlen
        · have hwl : w.length < M := by
            rw [hp, List.length_take] at hlen; omega
          change (D.eval w).1.val ++ [a] = (w ++ [a]).take M
          rw [hp, List.take_of_length_le hwl.le, List.take_of_length_le (by simp; omega)]
        · have hwl : M ≤ w.length := by
            rw [hp, List.length_take] at hlen; omega
          rw [hp, List.take_append_of_le_length hwl]
      have h2 : (sltStepSuff M (D.eval w).2.1 a).val = (w ++ [a]).drop ((w ++ [a]).length - M) := by
        unfold sltStepSuff
        change ((D.eval w).2.1.val ++ [a]).drop (((D.eval w).2.1.val ++ [a]).length - M) = _
        rw [hs]
        by_cases hwl : w.length < M
        · have h0 : w.length - M = 0 := by omega
          have h1' : (w ++ [a]).length - M = 0 := by simp; omega
          rw [h0, List.drop_zero, h1', List.drop_zero]
        · have hwl' : M ≤ w.length := by omega
          have hlen_d : (w.drop (w.length - M)).length = M := by simp; omega
          have hlen_da : (w.drop (w.length - M) ++ [a]).length - M = 1 := by simp [hlen_d]
          rw [hlen_da]
          have hdrop1 : (w.drop (w.length - M) ++ [a]).drop 1 =
              w.drop (w.length - M + 1) ++ [a] := by
            rw [List.drop_append_of_le_length (by omega), List.drop_drop]
          rw [hdrop1]
          have hwa : (w ++ [a]).length - M = w.length - M + 1 := by simp; omega
          rw [hwa, List.drop_append_of_le_length (by omega)]
      refine ⟨h1, h2, ?_⟩
      change ((D.eval w).2.2 || hasWSuff (sltStepSuff M (D.eval w).2.1 a).val) = true ↔
        ∃ u ∈ W, u <:+: w ++ [a]
      rw [Bool.or_eq_true, hw, h2]
      simp only [hasWSuff, decide_eq_true_eq]
      constructor
      · rintro (⟨u, hu, hi⟩ | ⟨u, hu, hsuf⟩)
        · exact ⟨u, hu, hi.trans (List.prefix_append w [a]).isInfix⟩
        · exact ⟨u, hu, (hsuf.trans (List.drop_suffix _ _)).isInfix⟩
      · rintro ⟨u, hu, s, t, hst⟩
        cases t using List.reverseRecOn with
        | nil =>
          right
          have hulen : u.length ≤ M := (hltW' u hu).le
          refine ⟨u, hu, ?_⟩
          rw [List.append_nil] at hst
          have hsub : (s ++ u).drop ((s ++ u).length - M) =
              s.drop ((s ++ u).length - M) ++ u := by
            have hle : (s ++ u).length - M ≤ s.length := by simp; omega
            exact List.drop_append_of_le_length hle
          rw [← hst, hsub]
          exact List.suffix_append _ _
        | append_singleton t' b =>
          left
          rw [← List.append_assoc, List.append_assoc s u t'] at hst
          have hst' := List.append_inj_left' hst rfl
          exact ⟨u, hu, s, t', by simpa [List.append_assoc] using hst'⟩
  rw [Language.isRegular_iff]
  refine ⟨Q, Fintype.ofFinite Q, D, ?_⟩
  ext w
  rw [DFA.mem_accepts, hL]
  obtain ⟨hp, hs, hw⟩ := heval w
  change ((D.eval w).1.val.length < M ∧ (D.eval w).1.val ∈ F) ∨
      ((∃ h ∈ H, h <+: (D.eval w).1.val) ∧ (∃ k ∈ K, k <:+ (D.eval w).2.1.val) ∧
        (D.eval w).2.2 = false) ↔
    w ∈ F ∨ ((w ∈ H * (⊤ : Language α) ∧ w ∈ (⊤ : Language α) * K) ∧
      w ∉ (⊤ : Language α) * W * (⊤ : Language α))
  rw [hp, hs, mem_mul_top_iff, mem_top_mul_iff, mem_top_mul_top_iff]
  have hF_iff : (w.take M).length < M ∧ w.take M ∈ F ↔ w ∈ F := by
    constructor
    · rintro ⟨hlt', hmem⟩
      rw [List.length_take] at hlt'
      have hwl : w.length < M := by omega
      rwa [List.take_of_length_le hwl.le] at hmem
    · intro hmem
      have hwl : w.length < M := hltF' w hmem
      rw [List.take_of_length_le hwl.le]
      exact ⟨hwl, hmem⟩
  have hH_iff : (∃ h ∈ H, h <+: w.take M) ↔ (∃ h ∈ H, h <+: w) := by
    constructor
    · rintro ⟨h, hh, hp'⟩; exact ⟨h, hh, hp'.trans (List.take_prefix M w)⟩
    · rintro ⟨h, hh, t, rfl⟩
      have hhl : h.length ≤ M := (hltH' h hh).le
      refine ⟨h, hh, t.take (M - h.length), ?_⟩
      rw [List.take_append, List.take_of_length_le hhl]
  have hK_iff : (∃ k ∈ K, k <:+ w.drop (w.length - M)) ↔ (∃ k ∈ K, k <:+ w) := by
    constructor
    · rintro ⟨k, hk, hs'⟩; exact ⟨k, hk, hs'.trans (List.drop_suffix _ _)⟩
    · rintro ⟨k, hk, s, rfl⟩
      have hkl : k.length ≤ M := (hltK' k hk).le
      refine ⟨k, hk, ?_⟩
      rw [List.drop_append_of_le_length (by simp; omega)]
      exact List.suffix_append _ _
  have hW_iff : (D.eval w).2.2 = false ↔ ¬ ∃ u ∈ W, u <:+: w := by
    rw [← hw, Bool.eq_false_iff]
  rw [hF_iff, hH_iff, hK_iff, hW_iff, and_assoc]

theorem IsDefinite.isRegular {α : Type u} [Finite α] {L : Language α} (h : IsDefinite L) :
    L.IsRegular :=
  h.isStrictlyLocallyTestable.isRegular

theorem IsReverseDefinite.isRegular {α : Type u} [Finite α] {L : Language α}
    (h : IsReverseDefinite L) : L.IsRegular :=
  h.isStrictlyLocallyTestable.isRegular

/-- Definite languages over a finite alphabet are closed under complement. -/
theorem IsDefinite.compl {α : Type u} [Finite α] {L : Language α} (h : IsDefinite L) :
    IsDefinite Lᶜ := by
  rw [isDefinite_iff] at h ⊢
  rcases h with ⟨F, G, hF, hG, hL⟩
  obtain ⟨M, hM⟩ := exists_length_bound (hF.union hG)
  let F' : Language α := {w ∈ Lᶜ | w.length < M}
  let G' : Language α := {u : List α | u.length = M ∧ u ∉ (⊤ : Language α) * G}
  have hF'_fin : F'.Finite := (finite_set_length_lt M).subset fun _ hw => hw.2
  have hG'_fin : G'.Finite := (finite_set_length_eq M).subset fun _ hw => hw.1
  refine ⟨F', G', hF'_fin, hG'_fin, ?_⟩
  ext w
  change w ∈ Lᶜ ↔ w ∈ F' ∨ w ∈ (⊤ : Language α) * G'
  rw [mem_top_mul_iff]
  by_cases hlen : w.length < M
  · constructor
    · intro hw; exact Or.inl ⟨hw, hlen⟩
    · rintro (⟨hw, _⟩ | ⟨u, hu, hs⟩)
      · exact hw
      · have := hs.length_le; have := hu.1; omega
  · have hge : M ≤ w.length := by omega
    have hw_iff : w ∈ L ↔ w.drop (w.length - M) ∈ (⊤ : Language α) * G := by
      rw [hL, mem_top_mul_iff]
      change (w ∈ F ∨ w ∈ (⊤ : Language α) * G) ↔ ∃ k ∈ G, k <:+ w.drop (w.length - M)
      rw [mem_top_mul_iff]
      constructor
      · rintro (hwF | ⟨g, hg, s, rfl⟩)
        · exact absurd (hM w (Or.inl hwF)) (by omega)
        · have hgl : g.length ≤ M := (hM g (Or.inr hg)).le
          refine ⟨g, hg, ?_⟩
          rw [List.drop_append_of_le_length (by simp; omega)]
          exact List.suffix_append _ _
      · rintro ⟨g, hg, hs⟩
        exact Or.inr ⟨g, hg, hs.trans (List.drop_suffix _ _)⟩
    constructor
    · intro hwc
      right
      refine ⟨w.drop (w.length - M), ⟨by simp; omega, fun hm => hwc (hw_iff.mpr hm)⟩,
        List.drop_suffix _ _⟩
    · rintro (⟨_, hlt'⟩ | ⟨u, ⟨huLen, huNot⟩, s, rfl⟩)
      · omega
      · intro hwL
        have hdrop : (s ++ u).drop ((s ++ u).length - M) = u := by
          have : (s ++ u).length - M = s.length := by simp [huLen]
          rw [this, List.drop_left]
        exact huNot (hdrop ▸ hw_iff.mp hwL)

/-- Reverse definite languages over a finite alphabet are closed under complement. -/
theorem IsReverseDefinite.compl {α : Type u} [Finite α] {L : Language α}
    (h : IsReverseDefinite L) : IsReverseDefinite Lᶜ := by
  rw [isReverseDefinite_iff] at h ⊢
  rcases h with ⟨F, G, hF, hG, hL⟩
  obtain ⟨M, hM⟩ := exists_length_bound (hF.union hG)
  let F' : Language α := {w ∈ Lᶜ | w.length < M}
  let G' : Language α := {u : List α | u.length = M ∧ u ∉ G * (⊤ : Language α)}
  have hF'_fin : F'.Finite := (finite_set_length_lt M).subset fun _ hw => hw.2
  have hG'_fin : G'.Finite := (finite_set_length_eq M).subset fun _ hw => hw.1
  refine ⟨F', G', hF'_fin, hG'_fin, ?_⟩
  ext w
  change w ∈ Lᶜ ↔ w ∈ F' ∨ w ∈ G' * (⊤ : Language α)
  rw [mem_mul_top_iff]
  by_cases hlen : w.length < M
  · constructor
    · intro hw; exact Or.inl ⟨hw, hlen⟩
    · rintro (⟨hw, _⟩ | ⟨u, hu, hp⟩)
      · exact hw
      · have := hp.length_le; have := hu.1; omega
  · have hge : M ≤ w.length := by omega
    have hw_iff : w ∈ L ↔ w.take M ∈ G * (⊤ : Language α) := by
      rw [hL, mem_mul_top_iff]
      change (w ∈ F ∨ w ∈ G * (⊤ : Language α)) ↔ ∃ g ∈ G, g <+: w.take M
      rw [mem_mul_top_iff]
      constructor
      · rintro (hwF | ⟨g, hg, t, rfl⟩)
        · exact absurd (hM w (Or.inl hwF)) (by omega)
        · have hgl : g.length ≤ M := (hM g (Or.inr hg)).le
          refine ⟨g, hg, t.take (M - g.length), ?_⟩
          rw [List.take_append, List.take_of_length_le hgl]
      · rintro ⟨g, hg, hp⟩
        exact Or.inr ⟨g, hg, hp.trans (List.take_prefix M w)⟩
    constructor
    · intro hwc
      right
      refine ⟨w.take M, ⟨by simp [hge], fun hm => hwc (hw_iff.mpr hm)⟩, List.take_prefix M w⟩
    · rintro (⟨_, hlt'⟩ | ⟨u, ⟨huLen, huNot⟩, t, rfl⟩)
      · omega
      · intro hwL
        have htake : (u ++ t).take M = u := by
          rw [List.take_append_of_le_length (le_of_eq huLen.symm),
            List.take_of_length_le (le_of_eq huLen)]
        exact huNot (htake ▸ hw_iff.mp hwL)

/-! ### Lemma 3 (`lem:caron`, Caron 1998) and Lemma 4 (`lem:slt_are_uw`) -/

/-- **Lemma 3 (`lem:caron`, Caron 1998, `main.tex:303-304`)**: For a regular language `L` over a
finite alphabet, `L ∉ SLT` if and only if its minimum trimmed DFA `D_L` contains two equally
labeled nonempty cycles starting from distinct states `p ≠ q`. -/
theorem not_isStrictlyLocallyTestable_iff_two_cycles {α : Type u} [Finite α]
    {L : Language α} (hreg : L.IsRegular) :
    ¬ IsStrictlyLocallyTestable L ↔
      ∃ p q : MinTrimmedState L, p ≠ q ∧ ∃ γ : List α, γ ≠ [] ∧
        (minTrimmedDFA L).evalFrom p γ = some p ∧
        (minTrimmedDFA L).evalFrom q γ = some q := by
  classical
  constructor
  · intro hnotSLT
    by_contra hno
    apply hnotSLT
    let M := minTrimmedDFA L
    have hfin : Finite (MinTrimmedState L) := finite_minTrimmedState_of_isRegular hreg
    let _ : Fintype (MinTrimmedState L) := Fintype.ofFinite _
    let n := Fintype.card (MinTrimmedState L)
    let N := n * n
    have hsync : ∀ {u : List α} {p₁ p₂ q₁ q₂ : MinTrimmedState L},
        N ≤ u.length → M.evalFrom p₁ u = some q₁ → M.evalFrom p₂ u = some q₂ → q₁ = q₂ := by
      intro u p₁ p₂ q₁ q₂ huLen h1 h2
      by_contra hne
      have hpr1 : ∀ k : Fin (N + 1), ∃ r, M.evalFrom p₁ (u.take k.val) = some r ∧
          M.evalFrom r (u.drop k.val) = some q₁ := fun k => by
        have h := h1; rw [← List.take_append_drop k.val u, PDFA.evalFrom_append_eq_some] at h
        exact h
      have hpr2 : ∀ k : Fin (N + 1), ∃ r, M.evalFrom p₂ (u.take k.val) = some r ∧
          M.evalFrom r (u.drop k.val) = some q₂ := fun k => by
        have h := h2; rw [← List.take_append_drop k.val u, PDFA.evalFrom_append_eq_some] at h
        exact h
      let f : Fin (N + 1) → MinTrimmedState L × MinTrimmedState L :=
        fun k => ((hpr1 k).choose, (hpr2 k).choose)
      have hnot_inj : ¬ Function.Injective f := by
        intro hinj
        have hle := Fintype.card_le_of_injective f hinj
        rw [Fintype.card_fin, Fintype.card_prod] at hle
        dsimp only [N, n] at hle
        omega
      unfold Function.Injective at hnot_inj
      push Not at hnot_inj
      rcases hnot_inj with ⟨i, j, hijEq, hijNe⟩
      obtain ⟨a, b, hab, haEq⟩ :
          ∃ a b : Fin (N + 1), a < b ∧ f a = f b := by
        rcases lt_trichotomy i j with hlt | heq | hgt
        · exact ⟨i, j, hlt, hijEq⟩
        · exact absurd heq hijNe
        · exact ⟨j, i, hgt, hijEq.symm⟩
      let γ := (u.take b.val).drop a.val
      have hγ_ne : γ ≠ [] := by
        intro h0
        have hlen : γ.length = b.val - a.val := by
          simp only [γ, List.length_drop, List.length_take]
          rw [min_eq_left (by omega)]
        rw [h0, List.length_nil] at hlen
        have : a.val < b.val := hab
        omega
      have hsplit : u.take a.val ++ γ = u.take b.val := by
        dsimp only [γ]
        have hle : a.val ≤ b.val := hab.le
        have ht : (u.take b.val).take a.val = u.take a.val := by
          rw [List.take_take, min_eq_left hle]
        rw [← ht, List.take_append_drop]
      let r1 := (hpr1 a).choose
      let r1b := (hpr1 b).choose
      let r2 := (hpr2 a).choose
      let r2b := (hpr2 b).choose
      have hcyc1 : M.evalFrom r1 γ = some r1 := by
        have hb : M.evalFrom p₁ (u.take b.val) = some r1b := (hpr1 b).choose_spec.1
        rw [← hsplit, PDFA.evalFrom_append_eq_some] at hb
        rcases hb with ⟨r, hr, hγr⟩
        have hrEq : r = r1 := Option.some.inj (hr.symm.trans (hpr1 a).choose_spec.1)
        have hf1 : r1 = r1b := congrArg Prod.fst haEq
        rw [hrEq, ← hf1] at hγr
        exact hγr
      have hcyc2 : M.evalFrom r2 γ = some r2 := by
        have hb : M.evalFrom p₂ (u.take b.val) = some r2b := (hpr2 b).choose_spec.1
        rw [← hsplit, PDFA.evalFrom_append_eq_some] at hb
        rcases hb with ⟨r, hr, hγr⟩
        have hrEq : r = r2 := Option.some.inj (hr.symm.trans (hpr2 a).choose_spec.1)
        have hf2 : r2 = r2b := congrArg Prod.snd haEq
        rw [hrEq, ← hf2] at hγr
        exact hγr
      have hab_ne : r1 ≠ r2 := by
        intro heq
        have hd1 : M.evalFrom r1 (u.drop a.val) = some q₁ := (hpr1 a).choose_spec.2
        have hd2 : M.evalFrom r2 (u.drop a.val) = some q₂ := (hpr2 a).choose_spec.2
        rw [heq] at hd1
        exact hne (Option.some.inj (hd1.symm.trans hd2))
      exact hno ⟨r1, r2, hab_ne, γ, hγ_ne, hcyc1, hcyc2⟩
    let F : Language α := {w ∈ L | w.length < N}
    let H : Language α := {w : List α | w.length = N ∧ (M.eval w).isSome}
    let K : Language α :=
      {w : List α | w.length = N ∧ ∃ p q, M.evalFrom p w = some q ∧ q ∈ M.accept}
    let W : Language α :=
      {w : List α | w.length = N + 1 ∧ ∀ p, M.evalFrom p w = none}
    rw [isStrictlyLocallyTestable_iff]
    refine ⟨H, K, W, F,
      (finite_set_length_eq N).subset fun _ hw => hw.1,
      (finite_set_length_eq N).subset fun _ hw => hw.1,
      (finite_set_length_eq (N + 1)).subset fun _ hw => hw.1,
      (finite_set_length_lt N).subset fun _ hw => hw.2, ?_⟩
    ext w
    change w ∈ L ↔ w ∈ F ∨ ((w ∈ H * (⊤ : Language α) ∧ w ∈ (⊤ : Language α) * K) ∧
      w ∉ (⊤ : Language α) * W * (⊤ : Language α))
    rw [mem_mul_top_iff, mem_top_mul_iff, mem_top_mul_top_iff]
    by_cases hlen : w.length < N
    · constructor
      · intro hwL; exact Or.inl ⟨hwL, hlen⟩
      · rintro (⟨hwL, _⟩ | ⟨⟨⟨h, hh, hp⟩, _⟩, _⟩)
        · exact hwL
        · have := hp.length_le; have := hh.1; omega
    · have hge : N ≤ w.length := by omega
      constructor
      · intro hwL
        right
        rw [← accepts_minTrimmedDFA L] at hwL
        rcases (M.mem_accepts.mp hwL) with ⟨qEnd, hqEnd, hqAcc⟩
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · refine ⟨w.take N, ⟨by simp [hge], ?_⟩, List.take_prefix N w⟩
          rw [← List.take_append_drop N w, PDFA.eval_append_eq_some] at hqEnd
          rcases hqEnd with ⟨r, hr, _⟩
          simp [hr]
        · refine ⟨w.drop (w.length - N), ⟨by simp; omega, ?_⟩, List.drop_suffix _ _⟩
          rw [← List.take_append_drop (w.length - N) w, PDFA.eval_append_eq_some] at hqEnd
          rcases hqEnd with ⟨r, _, hr⟩
          exact ⟨r, qEnd, hr, hqAcc⟩
        · rintro ⟨u, ⟨_, huNone⟩, s, t, rfl⟩
          rw [PDFA.eval_append_eq_some] at hqEnd
          rcases hqEnd with ⟨r₁, hr₁, _⟩
          rw [PDFA.eval_append_eq_some] at hr₁
          rcases hr₁ with ⟨r₀, _, hr₀u⟩
          rw [huNone r₀] at hr₀u
          cases hr₀u
      · rintro (⟨_, hlt'⟩ | ⟨⟨⟨h, ⟨hhLen, hhSome⟩, hp⟩, ⟨k, ⟨hkLen, pK, qK, hpk, hqK⟩, hs⟩⟩, hnoW⟩)
        · omega
        · have htakeN : w.take N = h := by
            rcases hp with ⟨t, rfl⟩
            rw [List.take_append_of_le_length (le_of_eq hhLen.symm),
              List.take_of_length_le (le_of_eq hhLen)]
          have hstep_all : ∀ j, N ≤ j → j ≤ w.length → (M.eval (w.take j)).isSome := by
            intro j hNj hjw
            induction j with
            | zero =>
              have hN0 : N = 0 := by omega
              rw [hN0] at htakeN
              simpa [htakeN] using hhSome
            | succ j ih =>
              by_cases hj : N ≤ j
              · obtain ⟨qj, hqj⟩ := Option.isSome_iff_exists.mp (ih hj (by omega))
                let t := (w.take (j + 1)).drop (j - N)
                have ht_len : t.length = N + 1 := by
                  simp only [t, List.length_drop, List.length_take]
                  rw [min_eq_left hjw]
                  omega
                have ht_inf : t <:+: w := (List.drop_suffix _ _).isInfix.trans
                  (List.take_prefix _ _).isInfix
                have ht_notW : t ∉ W := fun htW => hnoW ⟨t, htW, ht_inf⟩
                have ht_some : ∃ p₀, (M.evalFrom p₀ t).isSome := by
                  by_contra hnone
                  push Not at hnone
                  apply ht_notW
                  refine ⟨ht_len, fun p₀ => ?_⟩
                  exact Option.not_isSome_iff_eq_none.mp (hnone p₀)
                rcases ht_some with ⟨p₀, hp₀⟩
                obtain ⟨q₀, hq₀⟩ := Option.isSome_iff_exists.mp hp₀
                have htake_succ : w.take (j + 1) = w.take j ++ [w[j]'(by omega)] :=
                  List.take_succ_eq_append_getElem (by omega)
                have ht_split : t = (w.take j).drop (j - N) ++ [w[j]'(by omega)] := by
                  dsimp only [t]
                  rw [htake_succ, List.drop_append_of_le_length (by simp; omega)]
                rw [ht_split, PDFA.evalFrom_concat_eq_some] at hq₀
                rcases hq₀ with ⟨r₀, hr₀, hr₀Step⟩
                have hqj_split : w.take (j - N) ++ (w.take j).drop (j - N) = w.take j := by
                  have ht' : (w.take j).take (j - N) = w.take (j - N) := by
                    rw [List.take_take, min_eq_left (by omega)]
                  rw [← ht', List.take_append_drop]
                have hqj_orig := hqj
                rw [← hqj_split, PDFA.eval_append_eq_some] at hqj
                rcases hqj with ⟨p₁, _, hp₁u⟩
                have hu_len : ((w.take j).drop (j - N)).length = N := by
                  simp only [List.length_drop, List.length_take]
                  rw [min_eq_left (by omega)]
                  omega
                have hrEq : r₀ = qj := hsync (le_of_eq hu_len.symm) hr₀ hp₁u
                rw [htake_succ, Option.isSome_iff_exists]
                rw [hrEq] at hr₀Step
                exact ⟨q₀, M.eval_concat_eq_some.mpr ⟨qj, hqj_orig, hr₀Step⟩⟩
              · have hEq : j + 1 = N := by omega
                rw [hEq, htakeN]
                exact hhSome
          obtain ⟨qEnd, hqEnd⟩ := Option.isSome_iff_exists.mp (hstep_all w.length hge le_rfl)
          rw [List.take_length] at hqEnd
          rcases hs with ⟨s, rfl⟩
          rw [PDFA.eval_append_eq_some] at hqEnd
          rcases hqEnd with ⟨r, hr, hrk⟩
          have hqEq : qEnd = qK := hsync (le_of_eq hkLen.symm) hrk hpk
          rw [← accepts_minTrimmedDFA L, PDFA.mem_accepts]
          exact ⟨qEnd, M.eval_append_eq_some.mpr ⟨r, hr, hrk⟩, hqEq ▸ hqK⟩
  · rintro ⟨p, q, hpq, γ, hγ, hp_cyc, hq_cyc⟩ hSLT
    rw [isStrictlyLocallyTestable_iff] at hSLT
    rcases hSLT with ⟨H, K, W, F, hH, hK, hW, hF, hL⟩
    obtain ⟨M, hltH, hltK, hltW, hltF⟩ := exists_length_bound₄ hH hK hW hF
    let γ' := wordPow γ M
    have hγ'_len : M ≤ γ'.length := by
      rw [wordPow_length]
      exact Nat.le_mul_of_pos_right M (List.length_pos_of_ne_nil hγ)
    have hp_cyc' : (minTrimmedDFA L).evalFrom p γ' = some p :=
      (minTrimmedDFA L).evalFrom_wordPow hp_cyc M
    have hq_cyc' : (minTrimmedDFA L).evalFrom q γ' = some q :=
      (minTrimmedDFA L).evalFrom_wordPow hq_cyc M
    obtain ⟨x, hx⟩ := (isTrimmed_minTrimmedDFA L).reachable p
    obtain ⟨y, hy⟩ := (isTrimmed_minTrimmedDFA L).reachable q
    have hx' : (minTrimmedDFA L).eval x = some p := ((minTrimmedDFA L).mem_reaching).mp hx
    have hy' : (minTrimmedDFA L).eval y = some q := ((minTrimmedDFA L).mem_reaching).mp hy
    have hq_ne : L.leftQuotient x ≠ L.leftQuotient y := by
      intro hEq
      have hpx := (eval_minTrimmedDFA_eq_some L p x).mp hx'
      have hqy := (eval_minTrimmedDFA_eq_some L q y).mp hy'
      exact hpq (Subtype.ext (Subtype.ext (hpx.trans (hEq.trans hqy.symm))))
    have hsep : ∃ p₁ q₁ : MinTrimmedState L, ∃ x₁ y₁ z : List α,
        (minTrimmedDFA L).eval x₁ = some p₁ ∧
        (minTrimmedDFA L).eval y₁ = some q₁ ∧
        (minTrimmedDFA L).evalFrom p₁ γ' = some p₁ ∧
        (minTrimmedDFA L).evalFrom q₁ γ' = some q₁ ∧
        x₁ ++ z ∈ L ∧ y₁ ++ z ∉ L := by
      by_cases h1 : ∃ z, x ++ z ∈ L ∧ y ++ z ∉ L
      · rcases h1 with ⟨z, hz1, hz2⟩
        exact ⟨p, q, x, y, z, hx', hy', hp_cyc', hq_cyc', hz1, hz2⟩
      · push Not at h1
        have h2 : ∃ z, y ++ z ∈ L ∧ x ++ z ∉ L := by
          by_contra h2'
          push Not at h2'
          apply hq_ne
          ext z
          simp only [Language.mem_leftQuotient]
          exact ⟨fun hxz => h1 z hxz, fun hyz => h2' z hyz⟩
        rcases h2 with ⟨z, hz1, hz2⟩
        exact ⟨q, p, y, x, z, hy', hx', hq_cyc', hp_cyc', hz1, hz2⟩
    rcases hsep with ⟨p₁, q₁, x₁, y₁, z, hx₁, hy₁, hp₁c, hq₁c, hxz, hyz⟩
    have hx₁γ : (minTrimmedDFA L).eval (x₁ ++ γ') = some p₁ :=
      (minTrimmedDFA L).eval_append_eq_some.mpr ⟨p₁, hx₁, hp₁c⟩
    have hy₁γ : (minTrimmedDFA L).eval (y₁ ++ γ') = some q₁ :=
      (minTrimmedDFA L).eval_append_eq_some.mpr ⟨q₁, hy₁, hq₁c⟩
    have hqEq_x : L.leftQuotient (x₁ ++ γ') = L.leftQuotient x₁ := by
      have h1 := (eval_minTrimmedDFA_eq_some L p₁ (x₁ ++ γ')).mp hx₁γ
      have h2 := (eval_minTrimmedDFA_eq_some L p₁ x₁).mp hx₁
      exact h1.symm.trans h2
    have hqEq_y : L.leftQuotient (y₁ ++ γ') = L.leftQuotient y₁ := by
      have h1 := (eval_minTrimmedDFA_eq_some L q₁ (y₁ ++ γ')).mp hy₁γ
      have h2 := (eval_minTrimmedDFA_eq_some L q₁ y₁).mp hy₁
      exact h1.symm.trans h2
    have hw1_in : x₁ ++ γ' ++ z ∈ L := by
      have : z ∈ L.leftQuotient (x₁ ++ γ') := by rw [hqEq_x]; exact hxz
      exact this
    have hw2_out : y₁ ++ γ' ++ z ∉ L := by
      intro hmem
      have : z ∈ L.leftQuotient (y₁ ++ γ') := hmem
      rw [hqEq_y] at this
      exact hyz this
    obtain ⟨u, hu⟩ := (isTrimmed_minTrimmedDFA L).coreachable q₁
    have hw3_in : y₁ ++ γ' ++ u ∈ L := by
      rw [← accepts_minTrimmedDFA L]
      have hq' := (minTrimmedDFA L).leftQuotient_accepts_of_eval hy₁γ
      have : u ∈ (minTrimmedDFA L).accepts.leftQuotient (y₁ ++ γ') := by rw [hq']; exact hu
      exact this
    have hnotF : ∀ w : List α, M ≤ w.length → w ∉ F := fun w hge hwF =>
      absurd (hltF w hwF) (by omega)
    have hw1_slt : (x₁ ++ γ' ++ z ∈ H * (⊤ : Language α) ∧ x₁ ++ γ' ++ z ∈ (⊤ : Language α) * K) ∧
        x₁ ++ γ' ++ z ∉ (⊤ : Language α) * W * (⊤ : Language α) := by
      rw [hL] at hw1_in
      rcases hw1_in with hF1 | hRest
      · exact absurd hF1 (hnotF _ (by simp; omega))
      · exact hRest
    have hw3_slt : (y₁ ++ γ' ++ u ∈ H * (⊤ : Language α) ∧ y₁ ++ γ' ++ u ∈ (⊤ : Language α) * K) ∧
        y₁ ++ γ' ++ u ∉ (⊤ : Language α) * W * (⊤ : Language α) := by
      rw [hL] at hw3_in
      rcases hw3_in with hF3 | hRest
      · exact absurd hF3 (hnotF _ (by simp; omega))
      · exact hRest
    have hw2_H : y₁ ++ γ' ++ z ∈ H * (⊤ : Language α) := by
      rw [mem_mul_top_iff] at hw3_slt ⊢
      rcases hw3_slt.1.1 with ⟨h, hh, hp⟩
      have hhl : h.length ≤ (y₁ ++ γ').length := by
        have := hltH h hh; simp; omega
      exact ⟨h, hh, (prefix_of_prefix_append hp hhl).trans (List.prefix_append _ _)⟩
    have hw2_K : y₁ ++ γ' ++ z ∈ (⊤ : Language α) * K := by
      rw [mem_top_mul_iff] at hw1_slt ⊢
      rcases hw1_slt.1.2 with ⟨k, hk, hs⟩
      have hkl : k.length ≤ (γ' ++ z).length := by
        have := hltK k hk; simp; omega
      rw [List.append_assoc] at hs ⊢
      exact ⟨k, hk, (suffix_of_suffix_append hs hkl).trans (List.suffix_append _ _)⟩
    have hw2_W : y₁ ++ γ' ++ z ∉ (⊤ : Language α) * W * (⊤ : Language α) := by
      rw [mem_top_mul_top_iff]
      rintro ⟨v, hv, hi⟩
      have hvl : v.length ≤ γ'.length := le_trans (hltW v hv).le hγ'_len
      rcases infix_left_or_right_of_append_three hi hvl with hL_inf | hR_inf
      · apply hw3_slt.2
        rw [mem_top_mul_top_iff]
        exact ⟨v, hv, hL_inf.trans (List.prefix_append _ _).isInfix⟩
      · apply hw1_slt.2
        rw [mem_top_mul_top_iff]
        refine ⟨v, hv, hR_inf.trans ?_⟩
        rw [List.append_assoc]
        exact (List.suffix_append x₁ (γ' ++ z)).isInfix
    apply hw2_out
    rw [hL]
    exact Or.inr ⟨⟨hw2_H, hw2_K⟩, hw2_W⟩

/-- **Lemma 4 (`lem:slt_are_uw`, `main.tex:309-310`)**: Every strictly locally testable language
over a finite alphabet is universally Wheeler (`SLT ⊆ UW`). -/
theorem IsStrictlyLocallyTestable.isUniversallyWheeler {α : Type u} [Finite α] {L : Language α}
    (h : IsStrictlyLocallyTestable L) : IsUniversallyWheeler L := by
  rw [isUniversallyWheeler_iff]
  refine ⟨h.isRegular, fun le => ?_⟩
  by_contra hnotW
  obtain ⟨p, q, hpq, _, γ, hγ, hcyc⟩ :=
    (not_isWheelerLanguage_iff_prod_cycle le h.isRegular).mp hnotW
  rw [PDFA.evalFrom_prod_eq_some] at hcyc
  exact (not_isStrictlyLocallyTestable_iff_two_cycles h.isRegular).mpr
    ⟨p, q, hpq, γ, hγ, hcyc.1, hcyc.2⟩ h

/-- Corollary of Lemma 4 (`lem:slt_are_uw`): every definite language is universally Wheeler. -/
theorem IsDefinite.isUniversallyWheeler {α : Type u} [Finite α] {L : Language α}
    (h : IsDefinite L) : IsUniversallyWheeler L :=
  h.isStrictlyLocallyTestable.isUniversallyWheeler

/-- Corollary of Lemma 4 (`lem:slt_are_uw`): every reverse definite language is universally
Wheeler. -/
theorem IsReverseDefinite.isUniversallyWheeler {α : Type u} [Finite α] {L : Language α}
    (h : IsReverseDefinite L) : IsUniversallyWheeler L :=
  h.isStrictlyLocallyTestable.isUniversallyWheeler

/-! ### Remark 1 (`rem:careful`, `main.tex:317-332`): Partition of `D_L^c` and absorbing states -/

/-- The subset `Q₁` of states of `D_L^c` reached by some word in `Pref(L) \ Pref(Lᶜ)`. -/
def minCompleteQ₁ {α : Type u} (L : Language α) : Set (MinCompleteState L) :=
  {q | ((minCompleteDFA L).reaching q ∩ (prefixes L \ prefixes Lᶜ)).Nonempty}

/-- The subset `Q₂` of states of `D_L^c` reached by some word in `Pref(Lᶜ) \ Pref(L)`. -/
def minCompleteQ₂ {α : Type u} (L : Language α) : Set (MinCompleteState L) :=
  {q | ((minCompleteDFA L).reaching q ∩ (prefixes Lᶜ \ prefixes L)).Nonempty}

/-- The subset `Q₃` of states of `D_L^c` reached by some word in `Pref(Lᶜ) ∩ Pref(L)`. -/
def minCompleteQ₃ {α : Type u} (L : Language α) : Set (MinCompleteState L) :=
  {q | ((minCompleteDFA L).reaching q ∩ (prefixes Lᶜ ∩ prefixes L)).Nonempty}

theorem mem_minCompleteQ₁_iff {α : Type u} (L : Language α) (q : MinCompleteState L) :
    q ∈ minCompleteQ₁ L ↔ q.val = ⊤ := by
  constructor
  · rintro ⟨w, hwq, _, hwnot⟩
    rw [PDFA.mem_reaching, eval_minCompleteDFA_eq_some] at hwq
    ext z
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    rw [hwq, Language.mem_leftQuotient]
    by_contra hnot
    exact hwnot (mem_prefixes.mpr ⟨z, hnot⟩)
  · intro htop
    rcases q.property with ⟨w, hw⟩
    refine ⟨w, (PDFA.mem_reaching _).mpr ((eval_minCompleteDFA_eq_some L q w).mpr hw.symm),
      mem_prefixes.mpr ⟨[], ?_⟩, fun hmem => ?_⟩
    · have : [] ∈ L.leftQuotient w := by rw [hw, htop]; trivial
      simpa [Language.mem_leftQuotient] using this
    · rcases mem_prefixes.mp hmem with ⟨z, hz⟩
      have : z ∈ L.leftQuotient w := by rw [hw, htop]; trivial
      exact hz this

theorem mem_minCompleteQ₂_iff {α : Type u} (L : Language α) (q : MinCompleteState L) :
    q ∈ minCompleteQ₂ L ↔ q.val = ⊥ := by
  constructor
  · rintro ⟨w, hwq, _, hwnot⟩
    rw [PDFA.mem_reaching, eval_minCompleteDFA_eq_some] at hwq
    ext z
    refine ⟨fun hz => ?_, False.elim⟩
    rw [hwq, Language.mem_leftQuotient] at hz
    exact hwnot (mem_prefixes.mpr ⟨z, hz⟩)
  · intro hbot
    rcases q.property with ⟨w, hw⟩
    refine ⟨w, (PDFA.mem_reaching _).mpr ((eval_minCompleteDFA_eq_some L q w).mpr hw.symm),
      mem_prefixes.mpr ⟨[], ?_⟩, fun hmem => ?_⟩
    · intro hmem
      have : [] ∈ L.leftQuotient w := by
        rw [Language.mem_leftQuotient]
        exact hmem
      rw [hw, hbot] at this
      exact this
    · rcases mem_prefixes.mp hmem with ⟨z, hz⟩
      have : z ∈ L.leftQuotient w := hz
      rw [hw, hbot] at this
      exact this

theorem mem_minCompleteQ₃_iff {α : Type u} (L : Language α) (q : MinCompleteState L) :
    q ∈ minCompleteQ₃ L ↔ q.val ≠ ⊤ ∧ q.val ≠ ⊥ := by
  constructor
  · rintro ⟨w, hwq, hwLc, hwL⟩
    rw [PDFA.mem_reaching, eval_minCompleteDFA_eq_some] at hwq
    rcases mem_prefixes.mp hwLc with ⟨z₁, hz₁⟩
    rcases mem_prefixes.mp hwL with ⟨z₂, hz₂⟩
    constructor
    · intro htop
      have : z₁ ∈ L.leftQuotient w := by rw [← hwq, htop]; trivial
      exact hz₁ this
    · intro hbot
      have : z₂ ∈ L.leftQuotient w := hz₂
      rw [← hwq, hbot] at this
      exact this
  · rintro ⟨hntop, hnbot⟩
    rcases q.property with ⟨w, hw⟩
    have h1 : ∃ z₁, z₁ ∉ L.leftQuotient w := by
      by_contra hall
      push Not at hall
      apply hntop
      ext z
      exact ⟨fun _ => trivial, fun _ => by rw [← hw]; exact hall z⟩
    have h2 : ∃ z₂, z₂ ∈ L.leftQuotient w := by
      by_contra hall
      push Not at hall
      apply hnbot
      ext z
      exact ⟨fun hz => by rw [← hw] at hz; exact hall z hz, False.elim⟩
    rcases h1 with ⟨z₁, hz₁⟩
    rcases h2 with ⟨z₂, hz₂⟩
    exact ⟨w, (PDFA.mem_reaching _).mpr ((eval_minCompleteDFA_eq_some L q w).mpr hw.symm),
      mem_prefixes.mpr ⟨z₁, hz₁⟩, mem_prefixes.mpr ⟨z₂, hz₂⟩⟩

/-- **Remark 1 (`rem:careful`, `main.tex:317-332`)**: `Q₁` and `Q₂` each have size at most 1; any
state in `Q₁` is absorbing and accepting in `D_L^c`, and any state in `Q₂` is absorbing and
non-accepting in `D_L^c`. -/
theorem remark_careful_Q₁ {α : Type u} (L : Language α) :
    (minCompleteQ₁ L).Subsingleton ∧
    ((minCompleteQ₁ L).Nonempty ↔ (prefixes L \ prefixes Lᶜ).Nonempty) ∧
    (∀ q ∈ minCompleteQ₁ L, q ∈ (minCompleteDFA L).accept ∧
      ∀ a : α, (minCompleteDFA L).step q a = some q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp q hq
    rw [mem_minCompleteQ₁_iff] at hp hq
    exact Subtype.ext (hp.trans hq.symm)
  · constructor
    · rintro ⟨q, w, _, hw⟩; exact ⟨w, hw⟩
    · rintro ⟨w, hw1, hw2⟩
      refine ⟨⟨L.leftQuotient w, ⟨w, rfl⟩⟩, w, ?_, hw1, hw2⟩
      rw [PDFA.mem_reaching, eval_minCompleteDFA_eq_some]
  · intro q hq
    rw [mem_minCompleteQ₁_iff] at hq
    refine ⟨?_, fun a => ?_⟩
    · change [] ∈ q.val; rw [hq]; trivial
    · change some (L.toDFA.step q a) = some q
      congr 1
      apply Subtype.ext
      ext z
      change (a :: z) ∈ q.val ↔ z ∈ q.val
      rw [hq]
      exact ⟨fun _ => trivial, fun _ => trivial⟩

theorem remark_careful_Q₂ {α : Type u} (L : Language α) :
    (minCompleteQ₂ L).Subsingleton ∧
    ((minCompleteQ₂ L).Nonempty ↔ (prefixes Lᶜ \ prefixes L).Nonempty) ∧
    (∀ q ∈ minCompleteQ₂ L, q ∉ (minCompleteDFA L).accept ∧
      ∀ a : α, (minCompleteDFA L).step q a = some q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp q hq
    rw [mem_minCompleteQ₂_iff] at hp hq
    exact Subtype.ext (hp.trans hq.symm)
  · constructor
    · rintro ⟨q, w, _, hw⟩; exact ⟨w, hw⟩
    · rintro ⟨w, hw1, hw2⟩
      refine ⟨⟨L.leftQuotient w, ⟨w, rfl⟩⟩, w, ?_, hw1, hw2⟩
      rw [PDFA.mem_reaching, eval_minCompleteDFA_eq_some]
  · intro q hq
    rw [mem_minCompleteQ₂_iff] at hq
    refine ⟨?_, fun a => ?_⟩
    · change [] ∉ q.val; rw [hq]; exact False.elim
    · change some (L.toDFA.step q a) = some q
      congr 1
      apply Subtype.ext
      ext z
      change (a :: z) ∈ q.val ↔ z ∈ q.val
      rw [hq]
      exact ⟨False.elim, False.elim⟩

/-! ### Remark 2 (`rem:complement`, `main.tex:338-343`) -/

/-- **Remark 2 (`rem:complement`, `main.tex:338-343`)**: If `Pref(L) = Σ*` and `L ∈ W(≤)`, then
`Lᶜ ∈ W(≤)`. -/
theorem isWheelerLanguage_compl_of_prefixes_eq_univ {α : Type u} (le : LinearOrder α)
    {L : Language α} (hpref : prefixes L = Set.univ) (hW : IsWheelerLanguage le L) :
    IsWheelerLanguage le Lᶜ := by
  classical
  by_cases hempty : Lᶜ = (0 : Language α)
  · rw [hempty]; exact isWheelerLanguage_empty le
  rw [isWheelerLanguage_iff] at hW ⊢
  rcases hW with ⟨Q, hFin, M, hMW, hacc⟩
  rw [PDFA.isWheelerDFA_iff] at hMW
  rcases hMW with ⟨ord, hord⟩
  have hs₀ : ∃ s₀, M.start = some s₀ := by
    have hnil : [] ∈ prefixes M.accepts := by rw [hacc, hpref]; trivial
    obtain ⟨s₀, hs⟩ := Option.isSome_iff_exists.mp (mem_prefixes_eval_isSome hnil)
    rw [PDFA.eval_nil] at hs
    exact ⟨s₀, hs⟩
  rcases hs₀ with ⟨s₀, hs₀⟩
  have hcomp : M.IsComplete := by
    refine ⟨by simp [hs₀], fun q a => ?_⟩
    obtain ⟨u, hu⟩ := hord.isTrimmed.reachable q
    have hua : u ++ [a] ∈ prefixes M.accepts := by rw [hacc, hpref]; trivial
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (mem_prefixes_eval_isSome hua)
    rw [PDFA.eval_concat_eq_some] at hr
    rcases hr with ⟨q', hq', hstep⟩
    have hEq : q' = q := Option.some.inj (hq'.symm.trans ((M.mem_reaching).mp hu))
    rw [hEq] at hstep
    simp [hstep]
  let alive : Set Q := {q | ∃ w : List α, ∃ r : Q, M.evalFrom q w = some r ∧ r ∉ M.accept}
  have halive_back : ∀ {p q : Q} {a : α}, M.step p a = some q → q ∈ alive → p ∈ alive := by
    rintro p q a hstep ⟨w, r, hr, haccr⟩
    exact ⟨a :: w, r, by rw [PDFA.evalFrom_cons, hstep]; exact hr, haccr⟩
  have halive_back_word : ∀ {p q : Q} {w : List α},
      M.evalFrom p w = some q → q ∈ alive → p ∈ alive := by
    intro p q w
    induction w generalizing p with
    | nil =>
      intro h hq
      have : p = q := Option.some.inj (by simpa using h)
      exact this ▸ hq
    | cons a ws ih =>
      intro h hq
      rw [PDFA.evalFrom_cons] at h
      rcases Option.bind_eq_some_iff.mp h with ⟨r, hr, hws⟩
      exact halive_back hr (ih hws hq)
  have hs₀_alive : s₀ ∈ alive := by
    have hne : ∃ w, w ∈ Lᶜ := by
      by_contra hnone
      push Not at hnone
      apply hempty
      ext w
      exact ⟨fun hw => absurd hw (hnone w), False.elim⟩
    rcases hne with ⟨w, hw⟩
    obtain ⟨r, hr⟩ := hcomp.evalFrom_exists s₀ w
    refine ⟨w, r, hr, fun haccr => hw ?_⟩
    rw [← hacc]
    exact M.mem_accepts.mpr ⟨r, M.eval_eq_some_iff.mpr ⟨s₀, hs₀, hr⟩, haccr⟩
  let Q' := {q : Q // q ∈ alive}
  let _ : Fintype Q' := Fintype.ofFinite Q'
  let M' : PDFA α Q' :=
    { start := some ⟨s₀, hs₀_alive⟩
      step := fun q a =>
        match h : M.step q.val a with
        | none => none
        | some r => if hr : r ∈ alive then some ⟨r, hr⟩ else none
      accept := {q : Q' | q.val ∉ M.accept} }
  have hstep_M' : ∀ (p q : Q') (a : α),
      M'.step p a = some q ↔ M.step p.val a = some q.val := by
    intro p q a
    dsimp only [M']
    cases h : M.step p.val a with
    | none => simp
    | some r =>
      by_cases hr : r ∈ alive
      · simp only [hr, dite_true, Option.some.injEq]
        exact ⟨fun hEq => congrArg Subtype.val hEq, fun hEq => Subtype.ext hEq⟩
      · simp only [hr, dite_false, reduceCtorEq, false_iff, Option.some.injEq]
        intro hEq
        exact absurd (hEq ▸ q.property) hr
  have hevalFrom_M' : ∀ (p q : Q') (w : List α),
      M'.evalFrom p w = some q ↔ M.evalFrom p.val w = some q.val := by
    intro p q w
    induction w generalizing p with
    | nil =>
      simp only [PDFA.evalFrom_nil, Option.some.injEq]
      exact ⟨fun hEq => congrArg Subtype.val hEq, fun hEq => Subtype.ext hEq⟩
    | cons a ws ih =>
      simp only [PDFA.evalFrom_cons, Option.bind_eq_some_iff]
      constructor
      · rintro ⟨r, hr, hws⟩
        exact ⟨r.val, (hstep_M' p r a).mp hr, (ih r).mp hws⟩
      · rintro ⟨r, hr, hws⟩
        have hr_alive : r ∈ alive := halive_back_word hws q.property
        exact ⟨⟨r, hr_alive⟩, (hstep_M' p ⟨r, hr_alive⟩ a).mpr hr, (ih ⟨r, hr_alive⟩).mpr hws⟩
  have heval_M' : ∀ (q : Q') (w : List α), M'.eval w = some q ↔ M.eval w = some q.val := by
    intro q w
    rw [PDFA.eval_eq_some_iff, PDFA.eval_eq_some_iff]
    simp only [M', Option.some.injEq, exists_eq_left', hs₀]
    exact hevalFrom_M' ⟨s₀, hs₀_alive⟩ q w
  have hacc_M' : M'.accepts = Lᶜ := by
    ext w
    rw [PDFA.mem_accepts]
    constructor
    · rintro ⟨q, hq, hqAcc⟩
      have hm := (heval_M' q w).mp hq
      intro hwL
      have hwM : w ∈ M.accepts := hacc.symm ▸ hwL
      rcases M.mem_accepts.mp hwM with ⟨q', hq', hq'Acc⟩
      have hEq : q.val = q' := Option.some.inj (hm.symm.trans hq')
      exact hqAcc (hEq ▸ hq'Acc)
    · intro hwc
      obtain ⟨r, hr⟩ := hcomp.evalFrom_exists s₀ w
      have hrm : M.eval w = some r := M.eval_eq_some_iff.mpr ⟨s₀, hs₀, hr⟩
      have hrNot : r ∉ M.accept := fun haccr => hwc (by
        have hwM : w ∈ M.accepts := M.mem_accepts.mpr ⟨r, hrm, haccr⟩
        exact hacc ▸ hwM)
      have hrAlive : r ∈ alive := ⟨[], r, rfl, hrNot⟩
      exact ⟨⟨r, hrAlive⟩, (heval_M' ⟨r, hrAlive⟩ w).mpr hrm, hrNot⟩
  let ord' : LinearOrder Q' :=
    LinearOrder.lift' Subtype.val Subtype.val_injective
  have hord' : M'.IsWheelerOrder le ord' := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro q
        obtain ⟨w, hw⟩ := hord.isTrimmed.reachable q.val
        exact ⟨w, (M'.mem_reaching).mpr ((heval_M' q w).mpr ((M.mem_reaching).mp hw))⟩
      · intro q
        rcases q.property with ⟨w, r, hr, hrNot⟩
        have hrAlive : r ∈ alive := ⟨[], r, rfl, hrNot⟩
        refine ⟨w, ?_⟩
        rw [PDFA.mem_acceptsFrom]
        exact ⟨⟨r, hrAlive⟩, (hevalFrom_M' q ⟨r, hrAlive⟩ w).mpr hr, hrNot⟩
    · intro s hs p a hstep
      have hsEq : s = ⟨s₀, hs₀_alive⟩ := Option.some.inj hs.symm
      rw [hsEq, hstep_M'] at hstep
      exact hord.start_no_incoming s₀ hs₀ p.val a hstep
    · intro s hs q
      have hsEq : s = ⟨s₀, hs₀_alive⟩ := Option.some.inj hs.symm
      rw [hsEq]
      exact hord.start_min s₀ hs₀ q.val
    · intro p₁ p₂ q₁ q₂ a b h1 h2 hab
      exact hord.w1 p₁.val p₂.val q₁.val q₂.val a b
        ((hstep_M' p₁ q₁ a).mp h1) ((hstep_M' p₂ q₂ b).mp h2) hab
    · intro p₁ p₂ q₁ q₂ a h1 h2 hp hne
      exact hord.w2 p₁.val p₂.val q₁.val q₂.val a
        ((hstep_M' p₁ q₁ a).mp h1) ((hstep_M' p₂ q₂ a).mp h2) hp
        (fun h => hne (Subtype.ext h))
  exact ⟨Q', inferInstance, M', (PDFA.isWheelerDFA_iff M' le).mpr ⟨ord', hord'⟩, hacc_M'⟩

theorem isUniversallyWheeler_compl_of_prefixes_eq_univ {α : Type u} {L : Language α}
    (hpref : prefixes L = Set.univ) (hUW : IsUniversallyWheeler L) :
    IsUniversallyWheeler Lᶜ := by
  rw [isUniversallyWheeler_iff] at hUW ⊢
  exact ⟨hUW.1.compl, fun le => isWheelerLanguage_compl_of_prefixes_eq_univ le hpref (hUW.2 le)⟩


end Papers.arxiv_2504_19537
