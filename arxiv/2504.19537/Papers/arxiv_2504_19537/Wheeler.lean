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

public import Papers.arxiv_2504_19537.WheelerAutomata
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Embedding.Set

/-!
# Cycle Characterizations of Wheeler Languages (Theorem A.1, Lemma 1, and Lemma 2)

This module proves the cycle characterizations of Wheeler languages from Section 2 and
Appendix A (`main.tex:248-280, 614-658`) of `arXiv:2504.19537` directly under standard Lean axioms:

* **Theorem A.1 (`th:Wheeler`, Alanko et al. Theorem 4.3, `main.tex:614-620`)**:
  `L ∉ W(≤)` iff `D_L` has equally labeled nonempty cycles from distinct states `p ≠ q` with
  `x ∈ I_p`, `y ∈ I_q` not having the cycle label `γ` as a suffix and either `x, y ≺ γ` or
  `γ ≺ x, y`.
* **Lemma 1 (`lem:wcycle`, Becker et al. Theorem 3, `main.tex:248-253, 622-648`)**:
  `L ∉ W(≤)` iff `D_L²` contains a nonempty cycle from `(p, q)` with `p ≠ q` and `p ⋈_≤ q`.
* **Lemma 2 (`lem:3cycles`, `main.tex:278-280, 651-658`)**:
  If `D_L` has three equally labeled nonempty cycles from three distinct states, then `L ∉ EW`.

## Main results

* `Papers.arxiv_2504_19537.not_isWheelerLanguage_iff_alanko_cycles` (Theorem A.1)
* `Papers.arxiv_2504_19537.not_isWheelerLanguage_iff_prod_cycle` (Lemma 1)
* `Papers.arxiv_2504_19537.not_isWheelerLanguage_iff_prod_cycle_of_minimal`
* `Papers.arxiv_2504_19537.not_isExistentiallyWheeler_of_three_cycles` (Lemma 2)
-/

public section

namespace Papers.arxiv_2504_19537

open scoped Computability

universe u v

/-! ### Suffix truncation and pigeonhole extraction of intertwined cycles -/

/-- The suffix of `w` of length `min w.length N`. -/
private def suffixTrunc {α : Type u} (N : ℕ) (w : List α) : List α :=
  w.drop (w.length - N)

private theorem suffixTrunc_length {α : Type u} (N : ℕ) (w : List α) :
    (suffixTrunc N w).length = min w.length N := by
  simp only [suffixTrunc, List.length_drop]
  omega

private theorem suffixTrunc_eq_self_of_le {α : Type u} {N : ℕ} {w : List α} (h : w.length ≤ N) :
    suffixTrunc N w = w := by
  rw [suffixTrunc, Nat.sub_eq_zero_of_le h, List.drop_zero]

private theorem suffixTrunc_reverse {α : Type u} (N : ℕ) (w : List α) :
    (suffixTrunc N w).reverse = w.reverse.take N := by
  unfold suffixTrunc
  rw [List.reverse_drop]
  have h : w.length - (w.length - N) = min N w.length := by omega
  rw [h, List.take_eq_take_iff]
  simp only [List.length_reverse]
  omega

private theorem list_lex_take_le {α : Type u} (le : LinearOrder α) (N : ℕ) {x y : List α}
    (h : @List.Lex α le.lt x y) :
    x.take N = y.take N ∨ @List.Lex α le.lt (x.take N) (y.take N) := by
  induction N generalizing x y with
  | zero => exact Or.inl rfl
  | succ N ih =>
    cases h with
    | nil => exact Or.inr List.Lex.nil
    | rel hab => exact Or.inr (List.Lex.rel hab)
    | cons hxy =>
      rcases ih hxy with heq | hlt
      · exact Or.inl (by simp [heq])
      · exact Or.inr (List.Lex.cons hlt)

private theorem colexLe_suffixTrunc {α : Type u} (le : LinearOrder α) (N : ℕ) {x y : List α}
    (h : colexLe le x y) : colexLe le (suffixTrunc N x) (suffixTrunc N y) := by
  rcases h with rfl | hlt
  · exact colexLe_refl le _
  · rcases list_lex_take_le le N hlt with heq | hlt'
    · left
      apply List.reverse_injective
      rw [suffixTrunc_reverse, suffixTrunc_reverse, heq]
    · right
      rw [colexLt_iff_lex_reverse, suffixTrunc_reverse, suffixTrunc_reverse]
      exact hlt'

/-- Extract an arbitrarily long strictly colex-increasing sequence of prefixes with adjacent
elements in distinct Myhill–Nerode classes whenever `convSetoid` has infinitely many classes. -/
private theorem exists_strict_chain_of_infinite_conv {α : Type u} (le : LinearOrder α)
    (L : Language α) (hinf : Infinite (Quotient (convSetoid le L))) (K : ℕ) :
    ∃ f : Fin (K + 1) → List α,
      (∀ i, f i ∈ prefixes L) ∧
      (∀ i j : Fin (K + 1), i < j → colexLt le (f i) (f j)) ∧
      (∀ i : Fin K, L.leftQuotient (f i.castSucc) ≠ L.leftQuotient (f i.succ)) := by
  classical
  let S₀ := convSetoid le L
  let g := Infinite.natEmbedding (Quotient S₀)
  let rep : Fin (K + 1) → {w : List α // w ∈ prefixes L} := fun i => (g i.val).out
  have hrep_inj : Function.Injective (fun i : Fin (K + 1) => (rep i).val) := by
    intro i j hij
    have hsub : rep i = rep j := Subtype.ext hij
    have hq : g i.val = g j.val := by
      rw [← Quotient.out_eq (g i.val), ← Quotient.out_eq (g j.val)]
      exact congrArg (Quotient.mk S₀) hsub
    exact Fin.ext (g.injective hq)
  have : IsTrans (List α) (colexLe le) := ⟨fun _ _ _ => colexLe_trans le⟩
  have : Std.Antisymm (colexLe le) := ⟨fun _ _ => colexLe_antisymm le⟩
  have : Std.Total (colexLe le) := ⟨colexLe_total le⟩
  let sFin : Finset (List α) := Finset.univ.image (fun i : Fin (K + 1) => (rep i).val)
  have hcard : sFin.card = K + 1 := by
    rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_fin]
  let sorted : List (List α) := sFin.sort (colexLe le)
  have hlen : sorted.length = K + 1 := by rw [Finset.length_sort, hcard]
  let c : Fin (K + 1) → List α := fun i => sorted[i.val]'(by omega)
  have hc_mem : ∀ i, c i ∈ sFin := fun i =>
    (Finset.mem_sort (colexLe le)).mp (List.getElem_mem _)
  have hc_pref : ∀ i, c i ∈ prefixes L := fun i => by
    rcases Finset.mem_image.mp (hc_mem i) with ⟨j, _, hj⟩
    rw [← hj]; exact (rep j).property
  have hc_strict : ∀ i j : Fin (K + 1), i < j → colexLt le (c i) (c j) := by
    intro i j hij
    have hlen' : (sFin.sort (colexLe le)).length = K + 1 := hlen
    have hle_ij : colexLe le (c i) (c j) :=
      (List.pairwise_iff_getElem.mp (Finset.pairwise_sort sFin (colexLe le)))
        i.val j.val (by omega) (by omega) hij
    have hne_ij : c i ≠ c j := by
      intro hEq
      have hnodup := sFin.sort_nodup (colexLe le)
      have hidx : (⟨i.val, by omega⟩ : Fin sorted.length) = ⟨j.val, by omega⟩ :=
        (List.nodup_iff_injective_getElem.mp hnodup) hEq
      have hval : i.val = j.val := Fin.mk.inj hidx
      exact ne_of_lt hij (Fin.ext hval)
    rcases hle_ij with hEq | hlt
    · exact absurd hEq hne_ij
    · exact hlt
  have hc_not_conv : ∀ i : Fin K,
      ¬ convEquiv le L ⟨c i.castSucc, hc_pref _⟩ ⟨c i.succ, hc_pref _⟩ := by
    intro i hconv
    rcases Finset.mem_image.mp (hc_mem i.castSucc) with ⟨a, _, ha⟩
    rcases Finset.mem_image.mp (hc_mem i.succ) with ⟨b, _, hb⟩
    have hne_ab : a ≠ b := by
      rintro rfl
      have hEq : c i.castSucc = c i.succ := ha.symm.trans hb
      exact colexLt_irrefl le _ (hEq ▸ hc_strict i.castSucc i.succ Fin.castSucc_lt_succ)
    have hqa : Quotient.mk S₀ (rep a) = g a.val := Quotient.out_eq (g a.val)
    have hqb : Quotient.mk S₀ (rep b) = g b.val := Quotient.out_eq (g b.val)
    have hconv_ab : convEquiv le L (rep a) (rep b) := by
      have hra : rep a = ⟨c i.castSucc, hc_pref _⟩ := Subtype.ext ha
      have hrb : rep b = ⟨c i.succ, hc_pref _⟩ := Subtype.ext hb
      rwa [hra, hrb]
    have hgEq : g a.val = g b.val := hqa.symm.trans ((Quotient.sound hconv_ab).trans hqb)
    exact hne_ab (Fin.ext (g.injective hgEq))
  have hsep : ∀ i : Fin K,
      ∃ w ∈ prefixes L, colexLe le (c i.castSucc) w ∧ colexLt le w (c i.succ) ∧
        L.leftQuotient w ≠ L.leftQuotient (c i.succ) := by
    intro i
    by_cases hq : L.leftQuotient (c i.castSucc) = L.leftQuotient (c i.succ)
    · have hnc := hc_not_conv i
      rw [convEquiv_iff] at hnc
      push Not at hnc
      rcases hnc with ⟨w, hw, hbet, hne⟩
      have hlt_ci : colexLt le (c i.castSucc) (c i.succ) :=
        hc_strict i.castSucc i.succ Fin.castSucc_lt_succ
      have hle1 : colexLe le (c i.castSucc) w ∧ colexLe le w (c i.succ) := by
        rcases hbet with h | ⟨h1, h2⟩
        · exact h
        · exact absurd (colexLe_trans le h1 h2)
            ((colexLt_iff_colexLe_not_colexLe le _ _).mp hlt_ci).2
      have hw_ne_succ : w ≠ c i.succ := fun heq => hne (by rw [heq, hq])
      have hlt2 : colexLt le w (c i.succ) := by
        rcases hle1.2 with rfl | hlt
        · exact absurd rfl hw_ne_succ
        · exact hlt
      exact ⟨w, hw, hle1.1, hlt2, by rwa [← hq]⟩
    · exact ⟨c i.castSucc, hc_pref _, colexLe_refl le _,
        hc_strict i.castSucc i.succ Fin.castSucc_lt_succ, hq⟩
  suffices ∀ m (hm : m ≤ K),
      ∃ (l : List (List α)) (hne : l ≠ []), l.length = m + 1 ∧
        (∀ x ∈ l, x ∈ prefixes L) ∧
        l.Pairwise (colexLt le) ∧
        l.IsChain (fun a b => L.leftQuotient a ≠ L.leftQuotient b) ∧
        l.getLast hne = c ⟨m, by omega⟩ by
    obtain ⟨l, _, hllen, hlpref, hlpw, hlch, _⟩ := this K le_rfl
    refine ⟨fun i => l[i.val]'(by omega),
      fun i => hlpref _ (List.getElem_mem _),
      fun i j hij => List.pairwise_iff_getElem.mp hlpw i.val j.val (by omega) (by omega) hij,
      fun i => List.isChain_iff_getElem.mp hlch i.val (by omega)⟩
  intro m hm
  induction m with
  | zero =>
    refine ⟨[c ⟨0, Nat.zero_lt_succ K⟩], List.cons_ne_nil _ _, rfl, ?_, by simp, by simp, rfl⟩
    intro x hx
    simp only [List.mem_singleton] at hx
    rw [hx]
    exact hc_pref _
  | succ m ih =>
    obtain ⟨l, hne, hllen, hlpref, hlpw, hlch, hlast⟩ := ih (by omega)
    let i : Fin K := ⟨m, by omega⟩
    have hlast_eq : l.getLast hne = c i.castSucc := hlast
    by_cases hq : L.leftQuotient (c i.castSucc) = L.leftQuotient (c i.succ)
    · obtain ⟨w, hwp, hcw, hwc, hwq⟩ := hsep i
      have hcw_lt : colexLt le (c i.castSucc) w := by
        rcases hcw with rfl | hlt
        · exact absurd hq hwq
        · exact hlt
      let l' := (l ++ [w, c i.succ]).tail
      have hlt_all_w : ∀ x ∈ l, colexLt le x w := by
        intro x hx
        rcases List.getElem_of_mem hx with ⟨idx, hidx, rfl⟩
        by_cases hidx_last : idx = m
        · have hEq : l[idx]'hidx = l.getLast hne := by
            rw [List.getLast_eq_getElem]; congr 1; omega
          rw [hEq, hlast_eq]; exact hcw_lt
        · have hlt_last : colexLt le (l[idx]'hidx) (l.getLast hne) := by
            rw [List.getLast_eq_getElem]
            exact List.pairwise_iff_getElem.mp hlpw idx (l.length - 1) hidx (by omega) (by omega)
          rw [hlast_eq] at hlt_last
          exact colexLt_trans le hlt_last hcw_lt
      have hlt_all_c : ∀ x ∈ l, colexLt le x (c i.succ) :=
        fun x hx => colexLt_trans le (hlt_all_w x hx) hwc
      have hpw_big : (l ++ [w, c i.succ]).Pairwise (colexLt le) := by
        rw [List.pairwise_append]
        refine ⟨hlpw, by simp [hwc], fun x hx y hy => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact hlt_all_w x hx
        · exact hlt_all_c x hx
      have hch_big :
          (l ++ [w, c i.succ]).IsChain (fun a b => L.leftQuotient a ≠ L.leftQuotient b) := by
        rw [List.isChain_append]
        refine ⟨hlch, ?_, ?_⟩
        · simp [hwq]
        · intro x hx y hy
          simp only [Option.mem_def, List.getLast?_eq_some_iff] at hx
          rcases hx with ⟨xs, hxs⟩
          have hx_last : x = l.getLast hne := by
            have := congrArg (fun u => u.getLast?) hxs
            simp [List.getLast?_eq_some_getLast hne] at this
            exact this.symm
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          rw [hx_last, hlast_eq, ← hy, hq]
          exact Ne.symm hwq
      have hllen' : l'.length = m + 2 := by simp [l', hllen]
      have hne' : l' ≠ [] := by intro h; simp [h] at hllen'
      refine ⟨l', hne', hllen', ?_, hpw_big.tail, hch_big.tail, ?_⟩
      · intro x hx
        have hmem := List.mem_of_mem_tail hx
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h1 | rfl | rfl
        · exact hlpref x h1
        · exact hwp
        · exact hc_pref _
      · cases l with
        | nil => simp at hllen
        | cons a tl => simp [l', i]
    · have hlt_all_c : ∀ x ∈ l, colexLt le x (c i.succ) := by
        intro x hx
        rcases List.getElem_of_mem hx with ⟨idx, hidx, rfl⟩
        have hci : colexLt le (c i.castSucc) (c i.succ) :=
          hc_strict i.castSucc i.succ Fin.castSucc_lt_succ
        by_cases hidx_last : idx = m
        · have hEq : l[idx]'hidx = l.getLast hne := by
            rw [List.getLast_eq_getElem]; congr 1; omega
          rw [hEq, hlast_eq]; exact hci
        · have hlt_last : colexLt le (l[idx]'hidx) (l.getLast hne) := by
            rw [List.getLast_eq_getElem]
            exact List.pairwise_iff_getElem.mp hlpw idx (l.length - 1) hidx (by omega) (by omega)
          rw [hlast_eq] at hlt_last
          exact colexLt_trans le hlt_last hci
      refine ⟨l ++ [c i.succ], by simp, by simp [hllen], ?_, ?_, ?_, by simp [i]⟩
      · intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with h1 | rfl
        · exact hlpref x h1
        · exact hc_pref _
      · rw [List.pairwise_append]
        exact ⟨hlpw, by simp, fun x hx y hy => by
          simp only [List.mem_singleton] at hy; subst hy; exact hlt_all_c x hx⟩
      · rw [List.isChain_append]
        refine ⟨hlch, by simp, fun x hx y hy => ?_⟩
        simp only [Option.mem_def, List.getLast?_eq_some_iff] at hx
        rcases hx with ⟨xs, hxs⟩
        have hx_last : x = l.getLast hne := by
          have := congrArg (fun u => u.getLast?) hxs
          simp [List.getLast?_eq_some_getLast hne] at this
          exact this.symm
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        rw [hx_last, hlast_eq, ← hy]
        exact hq

/-- Generic pigeonhole: a function from `Fin (m * card β + 1)` to `β` has a fiber of size
at least `m + 1`. -/
private theorem exists_fiber_ge {β : Type*} [Fintype β] [DecidableEq β] {m : ℕ}
    (f : Fin (m * Fintype.card β + 1) → β) :
    ∃ b : β, m + 1 ≤ (Finset.univ.filter fun i => f i = b).card := by
  by_contra h
  push Not at h
  have hsum_eq : (Finset.univ : Finset (Fin (m * Fintype.card β + 1))).card =
      ∑ b : β, (Finset.univ.filter fun i => f i = b).card :=
    Finset.card_eq_sum_card_fiberwise (f := f) (fun _ _ => Finset.mem_univ _)
  have hsum_le : ∑ b : β, (Finset.univ.filter fun i => f i = b).card ≤ ∑ _b : β, m :=
    Finset.sum_le_sum fun b _ => Nat.lt_succ_iff.mp (h b)
  rw [Finset.card_univ, Fintype.card_fin] at hsum_eq
  rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ] at hsum_le
  have hmul : Fintype.card β * m = m * Fintype.card β := Nat.mul_comm _ _
  omega

/-- Extract a strictly increasing sequence of `k` elements from a finset of `Fin N` with
size `≥ k`. -/
private theorem exists_strictMono_of_card_ge {N k : ℕ} {s : Finset (Fin N)} (h : k ≤ s.card) :
    ∃ idx : Fin k → Fin N, StrictMono idx ∧ ∀ j, idx j ∈ s := by
  let l := s.sort (· ≤ ·)
  have hlen : k ≤ l.length := by rwa [Finset.length_sort]
  refine ⟨fun j => l[j.val]'(lt_of_lt_of_le j.isLt hlen), ?_, fun j =>
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)⟩
  intro a b hab
  have hle : l[a.val]'(lt_of_lt_of_le a.isLt hlen) ≤ l[b.val]'(lt_of_lt_of_le b.isLt hlen) :=
    (List.pairwise_iff_getElem.mp (Finset.pairwise_sort s (· ≤ ·)))
      a.val b.val (lt_of_lt_of_le a.isLt hlen) (lt_of_lt_of_le b.isLt hlen) hab
  have hne : l[a.val]'(lt_of_lt_of_le a.isLt hlen) ≠ l[b.val]'(lt_of_lt_of_le b.isLt hlen) := by
    intro hEq
    have hidx : (⟨a.val, lt_of_lt_of_le a.isLt hlen⟩ : Fin l.length) =
        ⟨b.val, lt_of_lt_of_le b.isLt hlen⟩ :=
      (List.nodup_iff_injective_getElem.mp (s.sort_nodup (· ≤ ·))) hEq
    have hval : a.val = b.val := Fin.mk.inj hidx
    exact ne_of_lt hab (Fin.ext hval)
  exact lt_of_le_of_ne hle hne

/-- The set of words of length at most `N` over a finite alphabet is finite. -/
private theorem finite_list_length_le {α : Type u} [Finite α] (N : ℕ) :
    Finite {w : List α // w.length ≤ N} := by
  let f : {w : List α // w.length ≤ N} → (Fin N → Option α) := fun w i => w.val[i.val]?
  refine Finite.of_injective f ?_
  intro x y hxy
  apply Subtype.ext
  refine List.ext_getElem? fun i => ?_
  by_cases hi : i < N
  · exact congrFun hxy ⟨i, hi⟩
  · have hx : x.val.length ≤ i := le_trans x.property (by omega)
    have hy : y.val.length ≤ i := le_trans y.property (by omega)
    rw [List.getElem?_eq_none hx, List.getElem?_eq_none hy]

/-- Core backward direction of Becker et al. / Alanko et al.: if `L` is regular and not Wheeler
w.r.t. `le`, then `D_L` has distinct states `p ≠ q` with an equally labeled nonempty cycle `γ`
and `p ⋈_≤ q`. -/
private theorem exists_intertwined_cycle_of_not_isWheelerLanguage {α : Type u} [Finite α]
    (le : LinearOrder α) {L : Language α} (hreg : L.IsRegular)
    (hnotW : ¬ IsWheelerLanguage le L) :
    ∃ p q : MinTrimmedState L, p ≠ q ∧ ∃ γ : List α, γ ≠ [] ∧
      (minTrimmedDFA L).evalFrom p γ = some p ∧
      (minTrimmedDFA L).evalFrom q γ = some q ∧
      (minTrimmedDFA L).IntertwinedAt le p q := by
  classical
  have hinf : Infinite (Quotient (convSetoid le L)) := by
    by_contra hnot
    rw [not_infinite_iff_finite] at hnot
    exact hnotW (isWheelerLanguage_of_finite_convQuotient le L hnot)
  have : Finite (MinTrimmedState L) := finite_minTrimmedState_of_isRegular hreg
  let _ : Fintype (MinTrimmedState L) := Fintype.ofFinite _
  let n := Fintype.card (MinTrimmedState L)
  have : Finite {w : List α // w.length ≤ n * n} := finite_list_length_le (n * n)
  let _ : Fintype {w : List α // w.length ≤ n * n} := Fintype.ofFinite _
  let M := Fintype.card {w : List α // w.length ≤ n * n}
  let L₁ := (n * n + 2) * M + 1
  let L₂ := L₁ * n + 1
  let K := L₂ * n
  have hK_eq : K = L₂ * Fintype.card (MinTrimmedState L) := rfl
  have hL₁_eq : L₁ = (n * n + 2) * Fintype.card {w : List α // w.length ≤ n * n} + 1 := rfl
  obtain ⟨v, hv_pref, hv_lt, hv_neq⟩ := exists_strict_chain_of_infinite_conv le L hinf K
  let stateOf : ∀ i : Fin (K + 1), MinTrimmedState L := fun i =>
    ⟨⟨L.leftQuotient (v i), ⟨v i, rfl⟩⟩,
      mem_prefixes_iff_exists_mem_leftQuotient.mp (hv_pref i)⟩
  have hstate_eval : ∀ i, (minTrimmedDFA L).eval (v i) = some (stateOf i) := fun i =>
    (eval_minTrimmedDFA_eq_some L (stateOf i) (v i)).mpr rfl
  obtain ⟨p, hp_card⟩ := exists_fiber_ge (m := L₂) stateOf
  obtain ⟨idx, hidx_mono, hidx_mem⟩ := exists_strictMono_of_card_ge hp_card
  have hidx_p : ∀ r : Fin (L₂ + 1), stateOf (idx r) = p := fun r =>
    (Finset.mem_filter.mp (hidx_mem r)).2
  have hidx_gap : ∀ r : Fin L₂, (idx r.castSucc).val + 1 < (idx r.succ).val := by
    intro r
    have hlt : (idx r.castSucc).val < (idx r.succ).val := hidx_mono Fin.castSucc_lt_succ
    by_contra hge
    have hEq : (idx r.castSucc).val + 1 = (idx r.succ).val := by omega
    have hltK : (idx r.castSucc).val < K := by
      have h1 := (idx r.succ).isLt
      omega
    have hneq := hv_neq ⟨(idx r.castSucc).val, hltK⟩
    have h1 : L.leftQuotient (v (idx r.castSucc)) = p.val.val :=
      congrArg (fun t => t.val.val) (hidx_p r.castSucc)
    have h2 : L.leftQuotient (v (idx r.succ)) = p.val.val :=
      congrArg (fun t => t.val.val) (hidx_p r.succ)
    have hEq1 : (⟨(idx r.castSucc).val, hltK⟩ : Fin K).castSucc = idx r.castSucc := Fin.ext rfl
    have hEq2 : (⟨(idx r.castSucc).val, hltK⟩ : Fin K).succ = idx r.succ := Fin.ext hEq
    rw [hEq1, hEq2, h1, h2] at hneq
    exact hneq rfl
  let midIdx : Fin L₂ → Fin (K + 1) := fun r =>
    ⟨(idx r.castSucc).val + 1, by have := hidx_gap r; have := (idx r.succ).isLt; omega⟩
  have hmid_ne_p : ∀ r : Fin L₂, stateOf (midIdx r) ≠ p := by
    intro r hEq
    have hltK : (idx r.castSucc).val < K := by have := hidx_gap r; have := (idx r.succ).isLt; omega
    have hneq := hv_neq ⟨(idx r.castSucc).val, hltK⟩
    have hEq1 : (⟨(idx r.castSucc).val, hltK⟩ : Fin K).castSucc = idx r.castSucc := Fin.ext rfl
    have hEq2 : (⟨(idx r.castSucc).val, hltK⟩ : Fin K).succ = midIdx r := Fin.ext rfl
    rw [hEq1, hEq2] at hneq
    have h1 : L.leftQuotient (v (idx r.castSucc)) = p.val.val :=
      congrArg (fun t => t.val.val) (hidx_p r.castSucc)
    have h2 : L.leftQuotient (v (midIdx r)) = p.val.val :=
      congrArg (fun t => t.val.val) hEq
    exact hneq (h1.trans h2.symm)
  obtain ⟨q, hq_card⟩ := exists_fiber_ge (m := L₁) (fun r : Fin L₂ => stateOf (midIdx r))
  obtain ⟨ridx, hridx_mono, hridx_mem⟩ := exists_strictMono_of_card_ge hq_card
  have hridx_q : ∀ j : Fin (L₁ + 1), stateOf (midIdx (ridx j)) = q := fun j =>
    (Finset.mem_filter.mp (hridx_mem j)).2
  have hpq : p ≠ q := by
    have h0 := hmid_ne_p (ridx ⟨0, Nat.zero_lt_succ L₁⟩)
    rw [hridx_q ⟨0, Nat.zero_lt_succ L₁⟩] at h0
    exact h0.symm
  let x : Fin (L₁ + 1) → List α := fun j => v (idx (ridx j).castSucc)
  let y : Fin (L₁ + 1) → List α := fun j => v (midIdx (ridx j))
  have hx_eval : ∀ j, (minTrimmedDFA L).eval (x j) = some p := fun j => by
    rw [← hidx_p (ridx j).castSucc]; exact hstate_eval _
  have hy_eval : ∀ j, (minTrimmedDFA L).eval (y j) = some q := fun j => by
    rw [← hridx_q j]; exact hstate_eval _
  have hxy_lt : ∀ j : Fin (L₁ + 1), colexLt le (x j) (y j) := fun j =>
    hv_lt _ _ (by change (idx (ridx j).castSucc).val < (idx (ridx j).castSucc).val + 1; omega)
  have hyx_lt : ∀ j₁ j₂ : Fin (L₁ + 1), j₁ < j₂ → colexLt le (y j₁) (x j₂) := by
    intro j₁ j₂ hj
    apply hv_lt
    have hr1 : (ridx j₁).val < (ridx j₂).val := hridx_mono hj
    have hgap := hidx_gap (ridx j₁)
    have hle_idx : (idx (ridx j₁).succ).val ≤ (idx (ridx j₂).castSucc).val := by
      have hle_r : (ridx j₁).succ ≤ (ridx j₂).castSucc := by
        change (ridx j₁).val + 1 ≤ (ridx j₂).val; omega
      rcases eq_or_lt_of_le hle_r with heq | hlt
      · rw [heq]
      · exact (hidx_mono hlt).le
    change (idx (ridx j₁).castSucc).val + 1 < (idx (ridx j₂).castSucc).val
    omega
  let truncX : Fin (L₁ + 1) → {w : List α // w.length ≤ n * n} := fun j =>
    ⟨suffixTrunc (n * n) (x j), by rw [suffixTrunc_length]; exact min_le_right _ _⟩
  obtain ⟨sSub, hs_card⟩ := exists_fiber_ge (m := n * n + 2)
    (fun j : Fin ((n * n + 2) * M + 1) => truncX ⟨j.val, by omega⟩)
  obtain ⟨jidx, hjidx_mono, hjidx_mem⟩ := exists_strictMono_of_card_ge hs_card
  let liftJ : Fin (n * n + 3) → Fin (L₁ + 1) := fun t =>
    ⟨(jidx t).val, by have := (jidx t).isLt; omega⟩
  have hliftJ_mono : StrictMono liftJ := fun a b hab => hjidx_mono hab
  have hs_x : ∀ t : Fin (n * n + 3), suffixTrunc (n * n) (x (liftJ t)) = sSub.val :=
    fun t => congrArg Subtype.val (Finset.mem_filter.mp (hjidx_mem t)).2
  have hs_y : ∀ t : Fin (n * n + 2),
      suffixTrunc (n * n) (y (liftJ t.castSucc)) = sSub.val := by
    intro t
    have h1 := colexLe_suffixTrunc le (n * n) (Or.inr (hxy_lt (liftJ t.castSucc)))
    have h2 := colexLe_suffixTrunc le (n * n)
      (Or.inr (hyx_lt (liftJ t.castSucc) (liftJ t.succ) (hliftJ_mono Fin.castSucc_lt_succ)))
    rw [hs_x t.castSucc] at h1
    rw [hs_x t.succ] at h2
    exact colexLe_antisymm le h2 h1
  have hs_len : sSub.val.length = n * n := by
    by_contra hne
    have hlt : sSub.val.length < n * n := lt_of_le_of_ne sSub.property hne
    let t0 : Fin (n * n + 2) := ⟨0, by omega⟩
    have hx_len : (x (liftJ t0.castSucc)).length < n * n := by
      have := suffixTrunc_length (n * n) (x (liftJ t0.castSucc))
      rw [hs_x t0.castSucc] at this
      omega
    have hy_len : (y (liftJ t0.castSucc)).length < n * n := by
      have := suffixTrunc_length (n * n) (y (liftJ t0.castSucc))
      rw [hs_y t0] at this
      omega
    have hx_eq : x (liftJ t0.castSucc) = sSub.val := by
      rw [← hs_x t0.castSucc, suffixTrunc_eq_self_of_le hx_len.le]
    have hy_eq : y (liftJ t0.castSucc) = sSub.val := by
      rw [← hs_y t0, suffixTrunc_eq_self_of_le hy_len.le]
    have hxy0 := hxy_lt (liftJ t0.castSucc)
    rw [hx_eq, hy_eq] at hxy0
    exact colexLt_irrefl le sSub.val hxy0
  let s := sSub.val
  let x' : Fin (n * n + 1) → List α := fun t =>
    (x (liftJ ⟨t.val, by omega⟩)).take ((x (liftJ ⟨t.val, by omega⟩)).length - n * n)
  let y' : Fin (n * n + 1) → List α := fun t =>
    (y (liftJ ⟨t.val, by omega⟩)).take ((y (liftJ ⟨t.val, by omega⟩)).length - n * n)
  have hx_split : ∀ t : Fin (n * n + 1), x' t ++ s = x (liftJ ⟨t.val, by omega⟩) := fun t => by
    dsimp only [x', s]
    rw [← hs_x ⟨t.val, by omega⟩]
    exact List.take_append_drop _ _
  have hy_split : ∀ t : Fin (n * n + 1), y' t ++ s = y (liftJ ⟨t.val, by omega⟩) := fun t => by
    dsimp only [y', s]
    rw [← hs_y ⟨t.val, by omega⟩]
    exact List.take_append_drop _ _
  have hx'_eval : ∀ t : Fin (n * n + 1),
      ∃ u : MinTrimmedState L,
        (minTrimmedDFA L).eval (x' t) = some u ∧ (minTrimmedDFA L).evalFrom u s = some p := by
    intro t
    have h := hx_eval (liftJ ⟨t.val, by omega⟩)
    rw [← hx_split t, PDFA.eval_append_eq_some] at h
    exact h
  have hy'_eval : ∀ t : Fin (n * n + 1),
      ∃ u : MinTrimmedState L,
        (minTrimmedDFA L).eval (y' t) = some u ∧ (minTrimmedDFA L).evalFrom u s = some q := by
    intro t
    have h := hy_eval (liftJ ⟨t.val, by omega⟩)
    rw [← hy_split t, PDFA.eval_append_eq_some] at h
    exact h
  let uState : Fin (n * n + 1) → MinTrimmedState L := fun t => (hx'_eval t).choose
  let vState : Fin (n * n + 1) → MinTrimmedState L := fun t => (hy'_eval t).choose
  have hcard_prod : Fintype.card (MinTrimmedState L × MinTrimmedState L) = n * n :=
    Fintype.card_prod _ _
  have hnot_inj : ¬ Function.Injective (fun t : Fin (n * n + 1) => (uState t, vState t)) := by
    intro hinj
    have hle := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin, hcard_prod] at hle
    omega
  unfold Function.Injective at hnot_inj
  push Not at hnot_inj
  rcases hnot_inj with ⟨t₁, t₂, hEq, hne⟩
  obtain ⟨a, b, hab, huEq, hvEq⟩ :
      ∃ a b : Fin (n * n + 1), a < b ∧ uState a = uState b ∧ vState a = vState b := by
    rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
    · exact ⟨t₁, t₂, hlt, congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩
    · exact absurd heq hne
    · exact ⟨t₂, t₁, hgt, (congrArg Prod.fst hEq).symm, (congrArg Prod.snd hEq).symm⟩
  let r₀ := uState a
  let w₀ := vState a
  have hr₀_eval_a : (minTrimmedDFA L).eval (x' a) = some r₀ := (hx'_eval a).choose_spec.1
  have hr₀_eval_b : (minTrimmedDFA L).eval (x' b) = some r₀ := by
    have hb : (minTrimmedDFA L).eval (x' b) = some (uState b) := (hx'_eval b).choose_spec.1
    rw [← huEq] at hb
    exact hb
  have hw₀_eval_a : (minTrimmedDFA L).eval (y' a) = some w₀ := (hy'_eval a).choose_spec.1
  have hr₀_s : (minTrimmedDFA L).evalFrom r₀ s = some p := (hx'_eval a).choose_spec.2
  have hw₀_s : (minTrimmedDFA L).evalFrom w₀ s = some q := (hy'_eval a).choose_spec.2
  have hrw_int : (minTrimmedDFA L).IntertwinedAt le r₀ w₀ := by
    have h1 : colexLt le (x' a) (y' a) := by
      rw [← colexLt_append_right_iff le (x' a) (y' a) s, hx_split a, hy_split a]
      exact hxy_lt _
    have h2 : colexLt le (y' a) (x' b) := by
      rw [← colexLt_append_right_iff le (y' a) (x' b) s, hy_split a, hx_split b]
      exact hyx_lt _ _ (hliftJ_mono (show (⟨a.val, by omega⟩ : Fin (n * n + 3)) <
        ⟨b.val, by omega⟩ from hab))
    rw [PDFA.intertwinedAt_iff]
    exact ⟨x' a, ((minTrimmedDFA L).mem_reaching).mpr hr₀_eval_a,
      x' b, ((minTrimmedDFA L).mem_reaching).mpr hr₀_eval_b,
      y' a, ((minTrimmedDFA L).mem_reaching).mpr hw₀_eval_a,
      y' a, ((minTrimmedDFA L).mem_reaching).mpr hw₀_eval_a, h1, h2⟩
  have hprefix_r : ∀ k : Fin (n * n + 1),
      ∃ rk, (minTrimmedDFA L).evalFrom r₀ (s.take k.val) = some rk ∧
        (minTrimmedDFA L).evalFrom rk (s.drop k.val) = some p := by
    intro k
    have h := hr₀_s
    rw [← List.take_append_drop k.val s, PDFA.evalFrom_append_eq_some] at h
    exact h
  have hprefix_w : ∀ k : Fin (n * n + 1),
      ∃ wk, (minTrimmedDFA L).evalFrom w₀ (s.take k.val) = some wk ∧
        (minTrimmedDFA L).evalFrom wk (s.drop k.val) = some q := by
    intro k
    have h := hw₀_s
    rw [← List.take_append_drop k.val s, PDFA.evalFrom_append_eq_some] at h
    exact h
  let rPath : Fin (n * n + 1) → MinTrimmedState L := fun k => (hprefix_r k).choose
  let wPath : Fin (n * n + 1) → MinTrimmedState L := fun k => (hprefix_w k).choose
  have hnot_inj2 : ¬ Function.Injective (fun k : Fin (n * n + 1) => (rPath k, wPath k)) := by
    intro hinj
    have hle := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin, hcard_prod] at hle
    omega
  unfold Function.Injective at hnot_inj2
  push Not at hnot_inj2
  rcases hnot_inj2 with ⟨k₁, k₂, hkEq, hkne⟩
  obtain ⟨c₁, c₂, hc_lt, hrEq, hwEq⟩ :
      ∃ c₁ c₂ : Fin (n * n + 1), c₁ < c₂ ∧ rPath c₁ = rPath c₂ ∧ wPath c₁ = wPath c₂ := by
    rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
    · exact ⟨k₁, k₂, hlt, congrArg Prod.fst hkEq, congrArg Prod.snd hkEq⟩
    · exact absurd heq hkne
    · exact ⟨k₂, k₁, hgt, (congrArg Prod.fst hkEq).symm, (congrArg Prod.snd hkEq).symm⟩
  let γ : List α := (s.take c₂.val).drop c₁.val
  have hγ_ne : γ ≠ [] := by
    intro h0
    have hlen_γ : γ.length = c₂.val - c₁.val := by
      simp only [γ, List.length_drop, List.length_take]
      have : c₂.val ≤ s.length := by rw [hs_len]; omega
      rw [min_eq_left this]
    rw [h0, List.length_nil] at hlen_γ
    have : c₁.val < c₂.val := hc_lt
    omega
  have htake_split : s.take c₁.val ++ γ = s.take c₂.val := by
    dsimp only [γ]
    have hle : c₁.val ≤ c₂.val := hc_lt.le
    have h1 : (s.take c₂.val).take c₁.val = s.take c₁.val := by
      rw [List.take_take, min_eq_left hle]
    rw [← h1, List.take_append_drop]
  have hr_cyc : (minTrimmedDFA L).evalFrom (rPath c₁) γ = some (rPath c₁) := by
    have h2 : (minTrimmedDFA L).evalFrom r₀ (s.take c₂.val) = some (rPath c₂) :=
      (hprefix_r c₂).choose_spec.1
    rw [← htake_split, PDFA.evalFrom_append_eq_some] at h2
    rcases h2 with ⟨r', hr', hγ'⟩
    have hr1 : r' = rPath c₁ := Option.some.inj (hr'.symm.trans (hprefix_r c₁).choose_spec.1)
    rw [hr1] at hγ'
    exact hrEq ▸ hγ'
  have hw_cyc : (minTrimmedDFA L).evalFrom (wPath c₁) γ = some (wPath c₁) := by
    have h2 : (minTrimmedDFA L).evalFrom w₀ (s.take c₂.val) = some (wPath c₂) :=
      (hprefix_w c₂).choose_spec.1
    rw [← htake_split, PDFA.evalFrom_append_eq_some] at h2
    rcases h2 with ⟨w', hw', hγ'⟩
    have hw1 : w' = wPath c₁ := Option.some.inj (hw'.symm.trans (hprefix_w c₁).choose_spec.1)
    rw [hw1] at hγ'
    exact hwEq ▸ hγ'
  have hrw_ne : rPath c₁ ≠ wPath c₁ := by
    intro heq
    have h1 : (minTrimmedDFA L).evalFrom (rPath c₁) (s.drop c₁.val) = some p :=
      (hprefix_r c₁).choose_spec.2
    have h2 : (minTrimmedDFA L).evalFrom (wPath c₁) (s.drop c₁.val) = some q :=
      (hprefix_w c₁).choose_spec.2
    rw [heq] at h1
    exact hpq (Option.some.inj (h1.symm.trans h2))
  have hrw_int' : (minTrimmedDFA L).IntertwinedAt le (rPath c₁) (wPath c₁) :=
    hrw_int.step (hprefix_r c₁).choose_spec.1 (hprefix_w c₁).choose_spec.1
  exact ⟨rPath c₁, wPath c₁, hrw_ne, γ, hγ_ne, hr_cyc, hw_cyc, hrw_int'⟩

/-! ### Forward direction and combinatorial equivalence (Theorem A.1 and Lemma 1) -/

/-- Forward direction of Theorem A.1 (`AlankoDPP21` Theorem 4.3): if `D_L` satisfies conditions
(1)–(3) of `main.tex:615-619`, then `L ∉ W(≤)`. -/
private theorem not_isWheelerLanguage_of_alanko_cycles {α : Type u} (le : LinearOrder α)
    {L : Language α}
    (h : ∃ p q : MinTrimmedState L, p ≠ q ∧ ∃ γ : List α, γ ≠ [] ∧
      (minTrimmedDFA L).evalFrom p γ = some p ∧
      (minTrimmedDFA L).evalFrom q γ = some q ∧
      ∃ x ∈ (minTrimmedDFA L).reaching p, ∃ y ∈ (minTrimmedDFA L).reaching q,
        ¬ γ <:+ x ∧ ¬ γ <:+ y ∧
        ((colexLt le x γ ∧ colexLt le y γ) ∨ (colexLt le γ x ∧ colexLt le γ y))) :
    ¬ IsWheelerLanguage le L := by
  classical
  rw [isWheelerLanguage_iff]
  rintro ⟨Q, hFintype, M, hW, hacc⟩
  rw [PDFA.isWheelerDFA_iff] at hW
  rcases hW with ⟨ord, hord⟩
  rcases h with ⟨p, q, hpq, γ, hγ, hp_cyc, hq_cyc, x, hx, y, hy, hnsx, hnsy, hord_case⟩
  have hx' : (minTrimmedDFA L).eval x = some p := ((minTrimmedDFA L).mem_reaching).mp hx
  have hy' : (minTrimmedDFA L).eval y = some q := ((minTrimmedDFA L).mem_reaching).mp hy
  have hxy_ne : x ≠ y := fun hEq => hpq (Option.some.inj (hx'.symm.trans (hEq ▸ hy')))
  have hdisj_M : ∀ u ∈ (minTrimmedDFA L).reaching p, ∀ v ∈ (minTrimmedDFA L).reaching q,
      M.eval u ≠ M.eval v := by
    intro u hu v hv hEq
    have hu_pref : u ∈ prefixes M.accepts := by
      rw [hacc, ← accepts_minTrimmedDFA L]
      exact eval_isSome_mem_prefixes (isTrimmed_minTrimmedDFA L)
        (((minTrimmedDFA L).mem_reaching).mp hu)
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (mem_prefixes_eval_isSome hu_pref)
    have hr' : M.eval v = some r := hEq.symm.trans hr
    have hq_u : L.leftQuotient u = M.acceptsFrom r := by
      rw [← hacc]; exact M.leftQuotient_accepts_of_eval hr
    have hq_v : L.leftQuotient v = M.acceptsFrom r := by
      rw [← hacc]; exact M.leftQuotient_accepts_of_eval hr'
    rw [PDFA.mem_reaching, eval_minTrimmedDFA_eq_some] at hu hv
    exact hpq (Subtype.ext (Subtype.ext (hu.trans (hq_u.trans (hq_v.symm.trans hv.symm)))))
  have hxp : ∀ k : ℕ, x ++ wordPow γ k ∈ (minTrimmedDFA L).reaching p := fun k =>
    ((minTrimmedDFA L).mem_reaching).mpr ((minTrimmedDFA L).eval_append_eq_some.mpr
      ⟨p, hx', (minTrimmedDFA L).evalFrom_wordPow hp_cyc k⟩)
  have hyq : ∀ k : ℕ, y ++ wordPow γ k ∈ (minTrimmedDFA L).reaching q := fun k =>
    ((minTrimmedDFA L).mem_reaching).mpr ((minTrimmedDFA L).eval_append_eq_some.mpr
      ⟨q, hy', (minTrimmedDFA L).evalFrom_wordPow hq_cyc k⟩)
  have hM_some_x : ∀ k : ℕ, ∃ s : Q, M.eval (x ++ wordPow γ k) = some s := fun k =>
    Option.isSome_iff_exists.mp (mem_prefixes_eval_isSome (by
      rw [hacc, ← accepts_minTrimmedDFA L]
      exact eval_isSome_mem_prefixes (isTrimmed_minTrimmedDFA L)
        (((minTrimmedDFA L).mem_reaching).mp (hxp k))))
  have hM_some_y : ∀ k : ℕ, ∃ s : Q, M.eval (y ++ wordPow γ k) = some s := fun k =>
    Option.isSome_iff_exists.mp (mem_prefixes_eval_isSome (by
      rw [hacc, ← accepts_minTrimmedDFA L]
      exact eval_isSome_mem_prefixes (isTrimmed_minTrimmedDFA L)
        (((minTrimmedDFA L).mem_reaching).mp (hyq k))))
  have hcontra_inc : ∀ (u v : ℕ → List α),
      (∀ k, M.eval (u k) ≠ M.eval (v k)) →
      (∀ k, ∃ s : Q, M.eval (u k) = some s) →
      (∀ k, ∃ s : Q, M.eval (v k) = some s) →
      (∀ k, colexLt le (u k) (v k)) →
      (∀ k, colexLt le (v k) (u (k + 1))) → False := by
    intro u v hne huM hvM huv hvu
    have hu_strict : ∀ i j : ℕ, i < j → colexLt le (u i) (u j) := by
      intro i j hij
      induction j with
      | zero => omega
      | succ j ih =>
        have hstep : colexLt le (u j) (u (j + 1)) := colexLt_trans le (huv j) (hvu j)
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
        · exact hstep
        · exact colexLt_trans le (ih hlt) hstep
    let st : Fin (Fintype.card Q + 1) → Q := fun k => (huM k.val).choose
    have hnot_inj : ¬ Function.Injective st := by
      intro hinj
      have := Fintype.card_le_of_injective st hinj
      rw [Fintype.card_fin] at this
      omega
    unfold Function.Injective at hnot_inj
    push Not at hnot_inj
    rcases hnot_inj with ⟨i, j, hEq, hij_ne⟩
    obtain ⟨a, b, hab, habEq⟩ : ∃ a b : Fin (Fintype.card Q + 1), a < b ∧ st a = st b := by
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact ⟨i, j, hlt, hEq⟩
      · exact absurd rfl hij_ne
      · exact ⟨j, i, hgt, hEq.symm⟩
    have h1 : colexLt le (u a.val) (v a.val) := huv a.val
    have h2 : colexLt le (v a.val) (u b.val) := by
      have ha1 : a.val + 1 ≤ b.val := hab
      rcases eq_or_lt_of_le ha1 with heq | hlt
      · rw [← heq]; exact hvu a.val
      · exact colexLt_trans le (hvu a.val) (hu_strict (a.val + 1) b.val hlt)
    obtain ⟨sv, hsv⟩ := hvM a.val
    have hsa : M.eval (u a.val) = some (st a) := (huM a.val).choose_spec
    have hsb : M.eval (u b.val) = some (st a) := habEq ▸ (huM b.val).choose_spec
    have hEq_st : st a = sv :=
      hord.convex (M.mem_reaching.mpr hsa) (M.mem_reaching.mpr hsb)
        (M.mem_reaching.mpr hsv) h1 h2
    exact hne a.val (hsa.trans (by rw [hEq_st, hsv]))
  have hcontra_dec : ∀ (u v : ℕ → List α),
      (∀ k, M.eval (u k) ≠ M.eval (v k)) →
      (∀ k, ∃ s : Q, M.eval (u k) = some s) →
      (∀ k, ∃ s : Q, M.eval (v k) = some s) →
      (∀ k, colexLt le (v k) (u k)) →
      (∀ k, colexLt le (u (k + 1)) (v k)) → False := by
    intro u v hne huM hvM hvu huv
    have hu_strict : ∀ i j : ℕ, i < j → colexLt le (u j) (u i) := by
      intro i j hij
      induction j with
      | zero => omega
      | succ j ih =>
        have hstep : colexLt le (u (j + 1)) (u j) := colexLt_trans le (huv j) (hvu j)
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
        · exact hstep
        · exact colexLt_trans le hstep (ih hlt)
    let st : Fin (Fintype.card Q + 1) → Q := fun k => (huM k.val).choose
    have hnot_inj : ¬ Function.Injective st := by
      intro hinj
      have := Fintype.card_le_of_injective st hinj
      rw [Fintype.card_fin] at this
      omega
    unfold Function.Injective at hnot_inj
    push Not at hnot_inj
    rcases hnot_inj with ⟨i, j, hEq, hij_ne⟩
    obtain ⟨a, b, hab, habEq⟩ : ∃ a b : Fin (Fintype.card Q + 1), a < b ∧ st a = st b := by
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact ⟨i, j, hlt, hEq⟩
      · exact absurd rfl hij_ne
      · exact ⟨j, i, hgt, hEq.symm⟩
    have h1 : colexLt le (u b.val) (v a.val) := by
      have ha1 : a.val + 1 ≤ b.val := hab
      rcases eq_or_lt_of_le ha1 with heq | hlt
      · rw [← heq]; exact huv a.val
      · exact colexLt_trans le (hu_strict (a.val + 1) b.val hlt) (huv a.val)
    have h2 : colexLt le (v a.val) (u a.val) := hvu a.val
    obtain ⟨sv, hsv⟩ := hvM a.val
    have hsa : M.eval (u a.val) = some (st a) := (huM a.val).choose_spec
    have hsb : M.eval (u b.val) = some (st a) := habEq ▸ (huM b.val).choose_spec
    have hEq_st : st a = sv :=
      hord.convex (M.mem_reaching.mpr hsb) (M.mem_reaching.mpr hsa)
        (M.mem_reaching.mpr hsv) h1 h2
    exact hne a.val (hsa.trans (by rw [hEq_st, hsv]))
  rcases hord_case with ⟨hxγ, hyγ⟩ | ⟨hγx, hγy⟩
  · rcases colexLt_trichotomous le x y with hxy | hEq | hyx
    · refine hcontra_inc (fun k => x ++ wordPow γ k) (fun k => y ++ wordPow γ k)
        (fun k => hdisj_M _ (hxp k) _ (hyq k)) hM_some_x hM_some_y
        (fun k => (colexLt_append_right_iff le x y _).mpr hxy) (fun k => ?_)
      rw [wordPow_succ, ← List.append_assoc]
      exact (colexLt_append_right_iff le y (x ++ γ) _).mpr (colexLt_append_of_lt le hyγ)
    · exact absurd hEq hxy_ne
    · refine hcontra_inc (fun k => y ++ wordPow γ k) (fun k => x ++ wordPow γ k)
        (fun k => (hdisj_M _ (hxp k) _ (hyq k)).symm) hM_some_y hM_some_x
        (fun k => (colexLt_append_right_iff le y x _).mpr hyx) (fun k => ?_)
      rw [wordPow_succ, ← List.append_assoc]
      exact (colexLt_append_right_iff le x (y ++ γ) _).mpr (colexLt_append_of_lt le hxγ)
  · rcases colexLt_trichotomous le x y with hxy | hEq | hyx
    · refine hcontra_dec (fun k => y ++ wordPow γ k) (fun k => x ++ wordPow γ k)
        (fun k => (hdisj_M _ (hxp k) _ (hyq k)).symm) hM_some_y hM_some_x
        (fun k => (colexLt_append_right_iff le x y _).mpr hxy) (fun k => ?_)
      rw [wordPow_succ, ← List.append_assoc]
      exact (colexLt_append_right_iff le (y ++ γ) x _).mpr
        (colexLt_of_append_of_gt_not_suffix le hγx hnsx)
    · exact absurd hEq hxy_ne
    · refine hcontra_dec (fun k => x ++ wordPow γ k) (fun k => y ++ wordPow γ k)
        (fun k => hdisj_M _ (hxp k) _ (hyq k)) hM_some_x hM_some_y
        (fun k => (colexLt_append_right_iff le y x _).mpr hyx) (fun k => ?_)
      rw [wordPow_succ, ← List.append_assoc]
      exact (colexLt_append_right_iff le (x ++ γ) y _).mpr
        (colexLt_of_append_of_gt_not_suffix le hγy hnsy)

/-- Combinatorial bridge from Becker et al.'s intertwined cycle condition to Alanko et al.'s
condition (`main.tex:646-648`). -/
private theorem alanko_cycles_of_intertwined_cycle {α : Type u} {Q : Type v} (M : PDFA α Q)
    (le : LinearOrder α) {p q : Q} {γ : List α} (hγ : γ ≠ [])
    (hp_cyc : M.evalFrom p γ = some p) (hq_cyc : M.evalFrom q γ = some q)
    (hint : M.IntertwinedAt le p q) :
    ∃ γ' : List α, γ' ≠ [] ∧ M.evalFrom p γ' = some p ∧ M.evalFrom q γ' = some q ∧
      ∃ x ∈ M.reaching p, ∃ y ∈ M.reaching q, ¬ γ' <:+ x ∧ ¬ γ' <:+ y ∧
        ((colexLt le x γ' ∧ colexLt le y γ') ∨ (colexLt le γ' x ∧ colexLt le γ' y)) := by
  rw [PDFA.intertwinedAt_iff] at hint
  rcases hint with ⟨x, hx, x', hx', y, hy, y', hy', hxy, hy'x'⟩
  let k := max (max x.length x'.length) (max y.length y'.length) + 1
  let γ' := wordPow γ k
  have hγ'_ne : γ' ≠ [] := wordPow_ne_nil hγ (by omega)
  have hγ'_len : max (max x.length x'.length) (max y.length y'.length) < γ'.length := by
    rw [wordPow_length]
    have hpos : 0 < γ.length := List.length_pos_of_ne_nil hγ
    have : k ≤ k * γ.length := Nat.le_mul_of_pos_right k hpos
    omega
  have hns : ∀ w : List α, w.length < γ'.length → ¬ γ' <:+ w := fun w hlt hs => by
    have := hs.length_le; omega
  have hnsx : ¬ γ' <:+ x := hns x (by omega)
  have hnsx' : ¬ γ' <:+ x' := hns x' (by omega)
  have hnsy : ¬ γ' <:+ y := hns y (by omega)
  have hnsy' : ¬ γ' <:+ y' := hns y' (by omega)
  have hp' : M.evalFrom p γ' = some p := M.evalFrom_wordPow hp_cyc k
  have hq' : M.evalFrom q γ' = some q := M.evalFrom_wordPow hq_cyc k
  refine ⟨γ', hγ'_ne, hp', hq', ?_⟩
  rcases colexLt_trichotomous le γ' x with hγx | hEq | hxγ
  · exact ⟨x, hx, y, hy, hnsx, hnsy, Or.inr ⟨hγx, colexLt_trans le hγx hxy⟩⟩
  · exact absurd (hEq ▸ List.suffix_refl x) hnsx
  · rcases colexLt_trichotomous le x' γ' with hx'γ | hEq | hγx'
    · exact ⟨x', hx', y', hy', hnsx', hnsy', Or.inl ⟨hx'γ, colexLt_trans le hy'x' hx'γ⟩⟩
    · exact absurd (hEq ▸ List.suffix_refl x') hnsx'
    · rcases colexLt_trichotomous le y γ' with hyγ | hEq | hγy
      · exact ⟨x, hx, y, hy, hnsx, hnsy, Or.inl ⟨hxγ, hyγ⟩⟩
      · exact absurd (hEq ▸ List.suffix_refl y) hnsy
      · exact ⟨x', hx', y, hy, hnsx', hnsy, Or.inr ⟨hγx', hγy⟩⟩

/-- **Theorem A.1 (`th:Wheeler`, Alanko et al. Theorem 4.3, `main.tex:614-620`)**:
For a regular language `L` over a finite alphabet and a total order `le` on the alphabet,
`L ∉ W(≤)` if and only if its minimum trimmed DFA `D_L` contains two distinct states `p ≠ q`
with equally labeled nonempty cycles `γ ∈ Σ⁺` and words `x ∈ I_p`, `y ∈ I_q` not having `γ` as
a suffix such that either `x, y ≺ γ` or `γ ≺ x, y`. -/
theorem not_isWheelerLanguage_iff_alanko_cycles {α : Type u} [Finite α]
    (le : LinearOrder α) {L : Language α} (hreg : L.IsRegular) :
    ¬ IsWheelerLanguage le L ↔
      ∃ p q : MinTrimmedState L, p ≠ q ∧ ∃ γ : List α, γ ≠ [] ∧
        (minTrimmedDFA L).evalFrom p γ = some p ∧
        (minTrimmedDFA L).evalFrom q γ = some q ∧
        ∃ x ∈ (minTrimmedDFA L).reaching p, ∃ y ∈ (minTrimmedDFA L).reaching q,
          ¬ γ <:+ x ∧ ¬ γ <:+ y ∧
          ((colexLt le x γ ∧ colexLt le y γ) ∨ (colexLt le γ x ∧ colexLt le γ y)) := by
  constructor
  · intro hnotW
    obtain ⟨p, q, hpq, γ, hγ, hp, hq, hint⟩ :=
      exists_intertwined_cycle_of_not_isWheelerLanguage le hreg hnotW
    obtain ⟨γ', hγ', hp', hq', rest⟩ :=
      alanko_cycles_of_intertwined_cycle (minTrimmedDFA L) le hγ hp hq hint
    exact ⟨p, q, hpq, γ', hγ', hp', hq', rest⟩
  · exact not_isWheelerLanguage_of_alanko_cycles le

/-- **Lemma 1 (`lem:wcycle`, Becker et al. Theorem 3, `main.tex:248-253, 622-648`)**:
For a regular language `L` over a finite alphabet and a total order `le` on the alphabet,
`L ∉ W(≤)` if and only if the product automaton `D_L²` contains a nonempty cycle starting at
`(p, q)` with `p ≠ q` and `p ⋈_≤ q`. -/
theorem not_isWheelerLanguage_iff_prod_cycle {α : Type u} [Finite α]
    (le : LinearOrder α) {L : Language α} (hreg : L.IsRegular) :
    ¬ IsWheelerLanguage le L ↔
      ∃ p q : MinTrimmedState L, p ≠ q ∧ (minTrimmedDFA L).IntertwinedAt le p q ∧
        ∃ γ : List α, γ ≠ [] ∧ (minTrimmedDFA L).prod.evalFrom (p, q) γ = some (p, q) := by
  constructor
  · intro hnotW
    obtain ⟨p, q, hpq, γ, hγ, hp, hq, hint⟩ :=
      exists_intertwined_cycle_of_not_isWheelerLanguage le hreg hnotW
    exact ⟨p, q, hpq, hint, γ, hγ, (minTrimmedDFA L).evalFrom_prod_eq_some.mpr ⟨hp, hq⟩⟩
  · rintro ⟨p, q, hpq, hint, γ, hγ, hcyc⟩
    rw [(minTrimmedDFA L).evalFrom_prod_eq_some] at hcyc
    obtain ⟨γ', hγ', hp', hq', rest⟩ :=
      alanko_cycles_of_intertwined_cycle (minTrimmedDFA L) le hγ hcyc.1 hcyc.2 hint
    exact not_isWheelerLanguage_of_alanko_cycles le ⟨p, q, hpq, γ', hγ', hp', hq', rest⟩

/-- Lemma 1 (`lem:wcycle`) transferred to any finite minimum trimmed DFA `M` recognizing `L`. -/
theorem not_isWheelerLanguage_iff_prod_cycle_of_minimal {α : Type u} [Finite α]
    {Q : Type v} [Finite Q] (M : PDFA α Q) (hM : M.IsMinimalTrimmed) (le : LinearOrder α) :
    ¬ IsWheelerLanguage le M.accepts ↔
      ∃ p q : Q, p ≠ q ∧ M.IntertwinedAt le p q ∧
        ∃ γ : List α, γ ≠ [] ∧ M.prod.evalFrom (p, q) γ = some (p, q) := by
  let e := isoMinTrimmedDFA M hM
  rw [not_isWheelerLanguage_iff_prod_cycle le M.isRegular_accepts]
  constructor
  · rintro ⟨p', q', hp'q', hint', γ, hγ, hcyc⟩
    let p := e.toEquiv.symm p'
    let q := e.toEquiv.symm q'
    have hpq : p ≠ q := fun h => hp'q' (by simpa [p, q] using congrArg e.toEquiv h)
    have hint : M.IntertwinedAt le p q := by
      rw [← e.intertwinedAt_iff le p q]
      simpa [p, q] using hint'
    rw [PDFA.evalFrom_prod_eq_some] at hcyc
    have hp_cyc : M.evalFrom p γ = some p := by
      have hm := e.map_evalFrom p γ
      simp only [p, Equiv.apply_symm_apply] at hm
      rw [hcyc.1] at hm
      rcases Option.map_eq_some_iff.mp hm with ⟨r, hr, hrEq⟩
      have hEq : r = p :=
        e.toEquiv.injective (hrEq.trans (Equiv.apply_symm_apply e.toEquiv p').symm)
      rw [hEq] at hr
      exact hr
    have hq_cyc : M.evalFrom q γ = some q := by
      have hm := e.map_evalFrom q γ
      simp only [q, Equiv.apply_symm_apply] at hm
      rw [hcyc.2] at hm
      rcases Option.map_eq_some_iff.mp hm with ⟨r, hr, hrEq⟩
      have hEq : r = q :=
        e.toEquiv.injective (hrEq.trans (Equiv.apply_symm_apply e.toEquiv q').symm)
      rw [hEq] at hr
      exact hr
    exact ⟨p, q, hpq, hint, γ, hγ, M.evalFrom_prod_eq_some.mpr ⟨hp_cyc, hq_cyc⟩⟩
  · rintro ⟨p, q, hpq, hint, γ, hγ, hcyc⟩
    rw [PDFA.evalFrom_prod_eq_some] at hcyc
    refine ⟨e.toEquiv p, e.toEquiv q, fun h => hpq (e.toEquiv.injective h),
      (e.intertwinedAt_iff le p q).mpr hint, γ, hγ, ?_⟩
    rw [PDFA.evalFrom_prod_eq_some]
    have hp' : (minTrimmedDFA M.accepts).evalFrom (e.toEquiv p) γ = some (e.toEquiv p) := by
      have hm := e.map_evalFrom p γ
      rw [hcyc.1] at hm
      simpa using hm.symm
    have hq' : (minTrimmedDFA M.accepts).evalFrom (e.toEquiv q) γ = some (e.toEquiv q) := by
      have hm := e.map_evalFrom q γ
      rw [hcyc.2] at hm
      simpa using hm.symm
    exact ⟨hp', hq'⟩

/-! ### Lemma 2 (`lem:3cycles`, `main.tex:278-280, 651-658`) -/

/-- **Lemma 2 (`lem:3cycles`, `main.tex:278-280, 651-658`)**: If the minimum trimmed automaton
`D_L` of a regular language `L` contains three equally labeled nonempty cycles starting from
three pairwise distinct states, then `L ∉ EW`. -/
theorem not_isExistentiallyWheeler_of_three_cycles {α : Type u} [Finite α]
    {L : Language α} (hreg : L.IsRegular)
    (h : ∃ p q r : MinTrimmedState L, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ ∃ γ : List α, γ ≠ [] ∧
      (minTrimmedDFA L).evalFrom p γ = some p ∧
      (minTrimmedDFA L).evalFrom q γ = some q ∧
      (minTrimmedDFA L).evalFrom r γ = some r) :
    ¬ IsExistentiallyWheeler L := by
  rw [isExistentiallyWheeler_iff]
  rintro ⟨le, hW⟩
  rcases h with ⟨p, q, r, hpq, hpr, hqr, γ, hγ, hp_cyc, hq_cyc, hr_cyc⟩
  obtain ⟨z₁, hz₁⟩ := (isTrimmed_minTrimmedDFA L).reachable p
  obtain ⟨z₂, hz₂⟩ := (isTrimmed_minTrimmedDFA L).reachable q
  obtain ⟨z₃, hz₃⟩ := (isTrimmed_minTrimmedDFA L).reachable r
  let k := max (max z₁.length z₂.length) z₃.length + 1
  let γ' := wordPow γ k
  have hγ'_ne : γ' ≠ [] := wordPow_ne_nil hγ (by omega)
  have hγ'_len : max (max z₁.length z₂.length) z₃.length < γ'.length := by
    rw [wordPow_length]
    have hpos : 0 < γ.length := List.length_pos_of_ne_nil hγ
    have : k ≤ k * γ.length := Nat.le_mul_of_pos_right k hpos
    omega
  have hns : ∀ w : List α, w.length < γ'.length → ¬ γ' <:+ w := fun w hlt hs => by
    have := hs.length_le; omega
  have hns₁ : ¬ γ' <:+ z₁ := hns z₁ (by omega)
  have hns₂ : ¬ γ' <:+ z₂ := hns z₂ (by omega)
  have hns₃ : ¬ γ' <:+ z₃ := hns z₃ (by omega)
  have hp' : (minTrimmedDFA L).evalFrom p γ' = some p := (minTrimmedDFA L).evalFrom_wordPow hp_cyc k
  have hq' : (minTrimmedDFA L).evalFrom q γ' = some q := (minTrimmedDFA L).evalFrom_wordPow hq_cyc k
  have hr' : (minTrimmedDFA L).evalFrom r γ' = some r := (minTrimmedDFA L).evalFrom_wordPow hr_cyc k
  have hnotW := (not_isWheelerLanguage_iff_alanko_cycles le hreg).mpr
  have hne₁ : z₁ ≠ γ' := fun heq => hns₁ (heq ▸ List.suffix_refl z₁)
  have hne₂ : z₂ ≠ γ' := fun heq => hns₂ (heq ▸ List.suffix_refl z₂)
  have hne₃ : z₃ ≠ γ' := fun heq => hns₃ (heq ▸ List.suffix_refl z₃)
  rcases colexLt_trichotomous le z₁ γ' with h1 | h1 | h1
  · rcases colexLt_trichotomous le z₂ γ' with h2 | h2 | h2
    · exact hnotW ⟨p, q, hpq, γ', hγ'_ne, hp', hq',
        z₁, hz₁, z₂, hz₂, hns₁, hns₂, Or.inl ⟨h1, h2⟩⟩ hW
    · exact absurd h2 hne₂
    · rcases colexLt_trichotomous le z₃ γ' with h3 | h3 | h3
      · exact hnotW ⟨p, r, hpr, γ', hγ'_ne, hp', hr',
          z₁, hz₁, z₃, hz₃, hns₁, hns₃, Or.inl ⟨h1, h3⟩⟩ hW
      · exact absurd h3 hne₃
      · exact hnotW ⟨q, r, hqr, γ', hγ'_ne, hq', hr',
          z₂, hz₂, z₃, hz₃, hns₂, hns₃, Or.inr ⟨h2, h3⟩⟩ hW
  · exact absurd h1 hne₁
  · rcases colexLt_trichotomous le z₂ γ' with h2 | h2 | h2
    · rcases colexLt_trichotomous le z₃ γ' with h3 | h3 | h3
      · exact hnotW ⟨q, r, hqr, γ', hγ'_ne, hq', hr',
          z₂, hz₂, z₃, hz₃, hns₂, hns₃, Or.inl ⟨h2, h3⟩⟩ hW
      · exact absurd h3 hne₃
      · exact hnotW ⟨p, r, hpr, γ', hγ'_ne, hp', hr',
          z₁, hz₁, z₃, hz₃, hns₁, hns₃, Or.inr ⟨h1, h3⟩⟩ hW
    · exact absurd h2 hne₂
    · exact hnotW ⟨p, q, hpq, γ', hγ'_ne, hp', hq',
        z₁, hz₁, z₂, hz₂, hns₁, hns₂, Or.inr ⟨h1, h2⟩⟩ hW

end Papers.arxiv_2504_19537
