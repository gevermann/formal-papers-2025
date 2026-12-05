module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander S. Kulikov, Ivan Mikhailin, Andrey
   Mokhov, and Vladimir V. Podolskii, "Complexity of Linear Operators", toc-v021a009, DOI:
   https://doi.org/10.4086/toc.2025.v021a009. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Cslib.Algorithms.Lean.TimeM
public import Papers.toc_v021a009.BinaryConversion
public import Papers.toc_v021a009.Defs
public import Papers.toc_v021a009.IntervalProg
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange

/-!
# One-Zero Linear Operators and Alon–Schieber Range Circuits (Lemmas 3.3 and 3.5)

This module formalizes Lemmas 3.3 and 3.5 of Kulikov–Mikhailin–Mokhov–Podolskii (*Complexity of
Linear Operators*, Theory of Computing, Vol. 21, Article 9, 2025,
`doi:10.4086/toc.2025.v021a009`):

- **Lemma 3.3** (`lemma_3_3_dag`, `lemma_3_3`): every `0/1`-matrix with at most one zero per row
  admits a binary regular circuit of wire size at most `4 * n + 2 * m` (`O(n)` for `n × n`) over
  any (not necessarily commutative) semigroup;
- **Lemma 3.5** (`alonSchieberBuild`, `lemma_3_5`, `alonSchieberRangesDAG`,
  `alonSchieberMatrixDAG`): Alon–Schieber divide-and-conquer binary regular circuit of size
  `≤ n * Nat.clog 2 n` generated in `TimeM ℕ` time `≤ n * Nat.clog 2 n` such that every range
  `[l, r]` is computed using at most one additional binary gate.
-/

public section

namespace Papers.toc_v021a009

open Cslib.Circuits Cslib.Algorithms.Lean

/-! ## Lemma 3.3: Matrices with at Most One Zero per Row -/

private theorem rowTrueList_eq_range_of_all_true {n : ℕ} (hn : 0 < n) (f : Fin n → Bool)
    (hall : ∀ j, f j = true) :
    (List.finRange n).filter (fun j ↦ f j) =
      (⟨⟨0, hn⟩, ⟨n - 1, by omega⟩, by change 0 ≤ n - 1; omega⟩ : Range n).toList := by
  rw [Range.toList_eq]
  refine List.filter_congr fun j _ ↦ ?_
  have hj := j.isLt
  have h1 : (⟨0, hn⟩ : Fin n) ≤ j := Nat.zero_le _
  have h2 : j ≤ ⟨n - 1, by omega⟩ := by change j.val ≤ n - 1; omega
  simp [hall j, h1, h2]

private theorem rowTrueList_eq_suffix_of_zero_zero {n : ℕ} (hn : 1 < n) (f : Fin n → Bool)
    (h0 : f ⟨0, by omega⟩ = false) (hother : ∀ j : Fin n, j.val ≠ 0 → f j = true) :
    (List.finRange n).filter (fun j ↦ f j) =
      (⟨⟨1, hn⟩, ⟨n - 1, by omega⟩, by change 1 ≤ n - 1; omega⟩ : Range n).toList := by
  rw [Range.toList_eq]
  refine List.filter_congr fun j _ ↦ ?_
  have hj := j.isLt
  by_cases hj0 : j.val = 0
  · have hfj : f j = false := by
      have : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [this]; exact h0
    have hnot : ¬ ((⟨1, hn⟩ : Fin n) ≤ j) := by
      change ¬ (1 ≤ j.val); omega
    simp [hfj, hnot]
  · have h1 : (⟨1, hn⟩ : Fin n) ≤ j := by change 1 ≤ j.val; omega
    have h2 : j ≤ ⟨n - 1, by omega⟩ := by change j.val ≤ n - 1; omega
    simp [hother j hj0, h1, h2]

private theorem rowTrueList_eq_prefix_of_zero_last {n : ℕ} (hn : 1 < n) (f : Fin n → Bool)
    (hlast : f ⟨n - 1, by omega⟩ = false) (hother : ∀ j : Fin n, j.val ≠ n - 1 → f j = true) :
    (List.finRange n).filter (fun j ↦ f j) =
      (⟨⟨0, by omega⟩, ⟨n - 2, by omega⟩, by change 0 ≤ n - 2; omega⟩ : Range n).toList := by
  rw [Range.toList_eq]
  refine List.filter_congr fun j _ ↦ ?_
  have hj := j.isLt
  by_cases hjl : j.val = n - 1
  · have hfj : f j = false := by
      have : j = ⟨n - 1, by omega⟩ := Fin.ext hjl
      rw [this]; exact hlast
    have hnot : ¬ (j ≤ ⟨n - 2, by omega⟩) := by
      change ¬ (j.val ≤ n - 2); omega
    simp [hfj, hnot]
  · have h1 : (⟨0, by omega⟩ : Fin n) ≤ j := Nat.zero_le _
    have h2 : j ≤ ⟨n - 2, by omega⟩ := by change j.val ≤ n - 2; omega
    simp [hother j hjl, h1, h2]

private theorem rowTrueList_eq_prefix_append_suffix {n : ℕ} (f : Fin n → Bool) (z : Fin n)
    (hz0 : 0 < z.val) (hzn : z.val + 1 < n) (hz : f z = false)
    (hother : ∀ j : Fin n, j ≠ z → f j = true) :
    (List.finRange n).filter (fun j ↦ f j) =
      (⟨⟨0, by omega⟩, ⟨z.val - 1, by omega⟩, by change 0 ≤ z.val - 1; omega⟩ : Range n).toList ++
      (⟨⟨z.val + 1, hzn⟩, ⟨n - 1, by omega⟩,
        by change z.val + 1 ≤ n - 1; omega⟩ : Range n).toList := by
  have hsplit : ∀ (l : List (Fin n)), l.Pairwise (· < ·) →
      l.filter (fun j ↦ f j) =
        l.filter (fun j ↦ j.val ≤ z.val - 1) ++ l.filter (fun j ↦ z.val + 1 ≤ j.val) := by
    intro l hpw
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.pairwise_cons] at hpw
      have iht := ih hpw.2
      by_cases haz : a.val < z.val
      · have hne : a ≠ z := fun h ↦ by subst h; omega
        have hfa : f a = true := hother a hne
        have h1 : a.val ≤ z.val - 1 := by omega
        have h2 : ¬ (z.val + 1 ≤ a.val) := by omega
        simp only [List.filter_cons, hfa, h1, h2, decide_true, decide_false, Bool.false_eq_true,
          ↓reduceIte, List.cons_append, iht]
      · by_cases haeq : a = z
        · subst haeq
          have h1 : ¬ (a.val ≤ a.val - 1) := by omega
          have h2 : ¬ (a.val + 1 ≤ a.val) := by omega
          simp only [List.filter_cons, hz, h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte,
            iht]
        · have hgt : z.val < a.val := by
            have : a.val ≠ z.val := fun h ↦ haeq (Fin.ext h)
            omega
          have hfa : f a = true := hother a haeq
          have h1 : ¬ (a.val ≤ z.val - 1) := by omega
          have h2 : z.val + 1 ≤ a.val := by omega
          have hleft_nil : t.filter (fun j ↦ j.val ≤ z.val - 1) = [] := by
            rw [List.filter_eq_nil_iff]
            intro b hb
            have hab : a < b := hpw.1 b hb
            change a.val < b.val at hab
            simp only [decide_eq_true_eq]
            omega
          simp only [List.filter_cons, hfa, h1, h2, decide_true, decide_false, Bool.false_eq_true,
            ↓reduceIte, iht, hleft_nil, List.nil_append]
  have hfin : (List.finRange n).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simpa [List.getElem_finRange] using hab
  rw [hsplit (List.finRange n) hfin, Range.toList_eq, Range.toList_eq]
  refine congrArg₂ (· ++ ·) (List.filter_congr fun j _ ↦ ?_) (List.filter_congr fun j _ ↦ ?_)
  · have h0 : (⟨0, by omega⟩ : Fin n) ≤ j := Nat.zero_le _
    dsimp only
    by_cases hj : j.val ≤ z.val - 1
    · have h2 : j ≤ ⟨z.val - 1, by omega⟩ := hj
      simp [hj, h0, h2]
    · have h2 : ¬ (j ≤ ⟨z.val - 1, by omega⟩) := hj
      simp [hj, h2]
  · have hjlt := j.isLt
    have htop : j ≤ ⟨n - 1, by omega⟩ := by change j.val ≤ n - 1; omega
    dsimp only
    by_cases hj : z.val + 1 ≤ j.val
    · have h1 : (⟨z.val + 1, hzn⟩ : Fin n) ≤ j := hj
      simp [hj, h1, htop]
    · have h1 : ¬ ((⟨z.val + 1, hzn⟩ : Fin n) ≤ j) := hj
      simp [hj, h1]

private theorem rowTrueList_eq_filter {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (i : Fin m) :
    rowTrueList A i = (List.finRange n).filter (fun j ↦ A i j) := by
  have h1 : (rowTrueList A i).Pairwise (· < ·) := rowTrueList_pairwise_lt A i
  have h2 : ((List.finRange n).filter (fun j ↦ A i j)).Pairwise (· < ·) := by
    have hfin : (List.finRange n).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      simpa [List.getElem_finRange] using hab
    exact hfin.filter _
  have hmem : ∀ j : Fin n, j ∈ rowTrueList A i ↔ j ∈ (List.finRange n).filter (fun j ↦ A i j) := by
    intro j
    simp [mem_rowTrueList]
  have heq : ∀ (l₁ l₂ : List (Fin n)), l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ _ _ hm
      cases l₂ with
      | nil => rfl
      | cons b t => exact absurd ((hm b).2 List.mem_cons_self) List.not_mem_nil
    | cons a t₁ ih =>
      intro l₂ hp1 hp2 hm
      cases l₂ with
      | nil => exact absurd ((hm a).1 List.mem_cons_self) List.not_mem_nil
      | cons b t₂ =>
        rw [List.pairwise_cons] at hp1 hp2
        have hab : a = b := by
          rcases lt_trichotomy a b with hlt | heq | hgt
          · have ha2 : a ∈ b :: t₂ := (hm a).1 List.mem_cons_self
            rcases List.mem_cons.mp ha2 with rfl | hat2
            · exact absurd hlt (lt_irrefl _)
            · exact absurd (lt_trans hlt (hp2.1 a hat2)) (lt_irrefl _)
          · exact heq
          · have hb1 : b ∈ a :: t₁ := (hm b).2 List.mem_cons_self
            rcases List.mem_cons.mp hb1 with rfl | hbt1
            · exact absurd hgt (lt_irrefl _)
            · exact absurd (lt_trans hgt (hp1.1 b hbt1)) (lt_irrefl _)
        subst hab
        congr 1
        refine ih t₂ hp1.2 hp2.2 fun x ↦ ?_
        constructor
        · intro hx
          have hx2 := (hm x).1 (List.mem_cons_of_mem a hx)
          exact (List.mem_cons.mp hx2).resolve_left (ne_of_gt (hp1.1 x hx))
        · intro hx
          have hx1 := (hm x).2 (List.mem_cons_of_mem a hx)
          exact (List.mem_cons.mp hx1).resolve_left (ne_of_gt (hp2.1 x hx))
  exact heq _ _ h1 h2 hmem

private theorem listProd_map_eval_eq_lift {n : ℕ} {S : Type*} [Semigroup S] (x : Fin n → S)
    {α : Type*} (f : α → Range n) :
    ∀ (ws : List α) (hws : ws ≠ []),
      listProd (ws.map fun w ↦ (f w).eval x) (by simpa using hws) =
        FreeSemigroup.lift x (listProd (ws.map fun w ↦ (f w).word) (by simpa using hws))
  | [], hws => absurd rfl hws
  | [w], _ => by
    change listProd [(f w).eval x] _ = FreeSemigroup.lift x (listProd [(f w).word] _)
    rw [listProd_singleton, listProd_singleton, Range.eval_eq]
  | w :: w' :: t, _ => by
    change listProd ((f w).eval x :: (f w').eval x :: t.map fun u ↦ (f u).eval x) _ =
      FreeSemigroup.lift x (listProd ((f w).word :: (f w').word :: t.map fun u ↦ (f u).word) _)
    rw [listProd_cons_cons, listProd_cons_cons, map_mul, Range.eval_eq]
    congr 1
    exact listProd_map_eval_eq_lift x f (w' :: t) (List.cons_ne_nil _ _)

/-- **Lemma 3.3 (explicit binary regular DAG)**: any `m × n` `0/1`-matrix with nonempty rows and
at most one zero in every row admits a binary regular `SemigroupDAGCircuit` of wire size at most
`4 * n + 2 * m` that computes `A x` over every (not necessarily commutative) semigroup `S`. -/
theorem lemma_3_3_dag {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (hA : HasNonemptyRows A)
    (hz : ∀ i : Fin m, rowZeroCount A i ≤ 1) :
    ∃ C : SemigroupDAGCircuit n m,
      C.IsBinary ∧
      C.IsRegularFor A ∧
      C.wireSize ≤ 4 * n + 2 * m ∧
      ∀ (S : Type*) [Semigroup S], C.ComputesMatrix (S := S) A hA := by
  classical
  by_cases hm : m = 0
  · subst hm
    let C0 : SemigroupDAGCircuit n 0 :=
      { numInternal := 0
        gateInputs := fun g ↦ g.elim0
        gateInputs_ne_nil := fun g ↦ g.elim0
        outInputs := fun i ↦ i.elim0
        outInputs_ne_nil := fun i ↦ i.elim0 }
    refine ⟨C0, ⟨fun g ↦ g.elim0, fun i ↦ i.elim0⟩, fun i ↦ i.elim0, ?_, fun S _ x ↦ by
      funext i; exact i.elim0⟩
    rw [SemigroupDAGCircuit.wireSize_eq]
    simp [C0]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    obtain ⟨j₀, _⟩ := hA ⟨0, hm_pos⟩
    have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; subst h; exact j₀.elim0)
    let pRes := IntervalProg.buildPrefixes ⟨0, hn⟩ (n - 1) (by change 0 + (n - 1) < n; omega)
      (.empty n)
    let sRes := IntervalProg.buildSuffixes ⟨n - 1, by omega⟩ (n - 1)
      (by change n - 1 ≤ n - 1; omega) pRes.ret.prog
    let ip : IntervalProg n := sRes.ret.prog
    have hip_size : ip.size = 2 * (n - 1) := by
      change sRes.ret.prog.size = 2 * (n - 1)
      rw [IntervalProg.buildSuffixes_size, IntervalProg.buildPrefixes_size, IntervalProg.size_empty]
      omega
    have hpre : ∀ r : Fin n, ip.HasRange ⟨⟨0, hn⟩, r, Nat.zero_le _⟩ := fun r ↦
      (IntervalProg.buildPrefixes_hasRange ⟨0, hn⟩ (n - 1) (by change 0 + (n - 1) < n; omega)
        (.empty n) r (Nat.zero_le _) (by change r.val ≤ 0 + (n - 1); have := r.isLt; omega)).mono
        (IntervalProg.buildSuffixes_extends ⟨n - 1, by omega⟩ (n - 1)
          (by change n - 1 ≤ n - 1; omega) pRes.ret.prog)
    have hsuf : ∀ l : Fin n, ip.HasRange ⟨l, ⟨n - 1, by omega⟩, by
        change l.val ≤ n - 1; have := l.isLt; omega⟩ := fun l ↦
      IntervalProg.buildSuffixes_hasRange ⟨n - 1, by omega⟩ (n - 1)
        (by change n - 1 ≤ n - 1; omega) pRes.ret.prog l
        (by change (n - 1) - (n - 1) ≤ l.val; omega)
        (by change l.val ≤ n - 1; have := l.isLt; omega)
    have hrow : ∀ i : Fin m,
        ∃ ws : List (Wire n ip.size),
          ∃ hne : ws ≠ [],
          ws.length ≤ 2 ∧
          (∀ j : Fin n,
            (ws.map fun w ↦
              if (ip.wireRange w).left ≤ j ∧ j ≤ (ip.wireRange w).right then 1 else 0).sum =
            if A i j then 1 else 0) ∧
          listProd (ws.map fun w ↦ (ip.wireRange w).word) (by simpa using hne) =
            rowWord A i (hA i) := by
      intro i
      by_cases hall : ∀ j : Fin n, A i j = true
      · obtain ⟨w, hw⟩ := hpre ⟨n - 1, by omega⟩
        refine ⟨[w], List.cons_ne_nil _ _, by simp, fun j ↦ ?_, ?_⟩
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hw,
            hall j, ↓reduceIte]
          have hj := j.isLt
          have hcond : (⟨0, hn⟩ : Fin n) ≤ j ∧ j ≤ ⟨n - 1, by omega⟩ :=
            ⟨Nat.zero_le _, by change j.val ≤ n - 1; omega⟩
          simp [hcond]
        · change listProd [(ip.wireRange w).word] _ = rowWord A i (hA i)
          rw [listProd_singleton, hw, rowWord_eq, Range.word_eq]
          have htl : rowTrueList A i =
              (⟨⟨0, hn⟩, ⟨n - 1, by omega⟩, Nat.zero_le _⟩ : Range n).toList :=
            (rowTrueList_eq_filter A i).trans
              (rowTrueList_eq_range_of_all_true hn (fun j ↦ A i j) hall)
          have haux : ∀ (l₁ l₂ : List (Fin n)) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []), l₁ = l₂ →
              freeSemigroupOfList l₁ h₁ = freeSemigroupOfList l₂ h₂ := by
            rintro _ _ _ _ rfl; rfl
          exact haux _ _ _ _ htl.symm
      · push Not at hall
        obtain ⟨z, hz_false⟩ := hall
        have hz_f : A i z = false := Bool.eq_false_iff.mpr hz_false
        have hother : ∀ j : Fin n, j ≠ z → A i j = true := by
          intro j hjne
          by_contra hne
          have hj_f : A i j = false := Bool.eq_false_iff.mpr hne
          have hcard : 2 ≤ rowZeroCount A i := by
            rw [rowZeroCount_eq]
            have hsub : ({z, j} : Finset (Fin n)) ⊆
                Finset.univ.filter (fun k ↦ A i k = false) := by
              intro k hk
              simp only [Finset.mem_insert, Finset.mem_singleton] at hk
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rcases hk with rfl | rfl <;> assumption
            have h2 : ({z, j} : Finset (Fin n)).card = 2 := Finset.card_pair hjne.symm
            exact h2 ▸ Finset.card_le_card hsub
          have := hz i
          omega
        obtain ⟨j1, hj1⟩ := hA i
        have hn1 : 1 < n := by
          have hj1ne : j1 ≠ z := fun h ↦ by subst h; rw [hz_f] at hj1; cases hj1
          have := z.isLt
          have := j1.isLt
          by_contra hle
          have : z.val = j1.val := by omega
          exact hj1ne (Fin.ext this.symm)
        by_cases hz0 : z.val = 0
        · obtain ⟨w, hw⟩ := hsuf ⟨1, hn1⟩
          refine ⟨[w], List.cons_ne_nil _ _, by simp, fun j ↦ ?_, ?_⟩
          · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hw]
            have hj := j.isLt
            by_cases hjz : j = z
            · subst hjz
              have hnot : ¬ ((⟨1, hn1⟩ : Fin n) ≤ j ∧ j ≤ ⟨n - 1, by omega⟩) := by
                rintro ⟨h1, _⟩
                change 1 ≤ j.val at h1; omega
              simp [hz_f, hnot]
            · have hcond : (⟨1, hn1⟩ : Fin n) ≤ j ∧ j ≤ ⟨n - 1, by omega⟩ := by
                have : j.val ≠ 0 := fun h ↦ hjz (Fin.ext (by omega))
                exact ⟨by change 1 ≤ j.val; omega, by change j.val ≤ n - 1; omega⟩
              simp [hother j hjz, hcond]
          · change listProd [(ip.wireRange w).word] _ = rowWord A i (hA i)
            rw [listProd_singleton, hw, rowWord_eq, Range.word_eq]
            have hz0' : A i ⟨0, by omega⟩ = false := by
              have : (⟨0, by omega⟩ : Fin n) = z := Fin.ext hz0.symm
              rw [this]; exact hz_f
            have hother0 : ∀ j : Fin n, j.val ≠ 0 → A i j = true := fun j hj0 ↦
              hother j (fun h ↦ hj0 (by rw [h, hz0]))
            have htl := (rowTrueList_eq_filter A i).trans
              (rowTrueList_eq_suffix_of_zero_zero hn1 (fun j ↦ A i j) hz0' hother0)
            have haux : ∀ (l₁ l₂ : List (Fin n)) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []), l₁ = l₂ →
                freeSemigroupOfList l₁ h₁ = freeSemigroupOfList l₂ h₂ := by
              rintro _ _ _ _ rfl; rfl
            exact haux _ _ _ _ htl.symm
        · by_cases hzl : z.val = n - 1
          · obtain ⟨w, hw⟩ := hpre ⟨n - 2, by omega⟩
            refine ⟨[w], List.cons_ne_nil _ _, by simp, fun j ↦ ?_, ?_⟩
            · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hw]
              have hj := j.isLt
              by_cases hjz : j = z
              · subst hjz
                have hnot : ¬ ((⟨0, hn⟩ : Fin n) ≤ j ∧ j ≤ ⟨n - 2, by omega⟩) := by
                  rintro ⟨_, h2⟩
                  change j.val ≤ n - 2 at h2; omega
                simp [hz_f, hnot]
              · have hcond : (⟨0, hn⟩ : Fin n) ≤ j ∧ j ≤ ⟨n - 2, by omega⟩ := by
                  have : j.val ≠ n - 1 := fun h ↦ hjz (Fin.ext (by omega))
                  exact ⟨Nat.zero_le _, by change j.val ≤ n - 2; omega⟩
                simp [hother j hjz, hcond]
            · change listProd [(ip.wireRange w).word] _ = rowWord A i (hA i)
              rw [listProd_singleton, hw, rowWord_eq, Range.word_eq]
              have hzl' : A i ⟨n - 1, by omega⟩ = false := by
                have : (⟨n - 1, by omega⟩ : Fin n) = z := Fin.ext hzl.symm
                rw [this]; exact hz_f
              have hotherl : ∀ j : Fin n, j.val ≠ n - 1 → A i j = true := fun j hjl ↦
                hother j (fun h ↦ hjl (by rw [h, hzl]))
              have htl := (rowTrueList_eq_filter A i).trans
                (rowTrueList_eq_prefix_of_zero_last hn1 (fun j ↦ A i j) hzl' hotherl)
              have haux : ∀ (l₁ l₂ : List (Fin n)) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []), l₁ = l₂ →
                  freeSemigroupOfList l₁ h₁ = freeSemigroupOfList l₂ h₂ := by
                rintro _ _ _ _ rfl; rfl
              exact haux _ _ _ _ htl.symm
          · have hzpos : 0 < z.val := by omega
            have hzn : z.val + 1 < n := by have := z.isLt; omega
            obtain ⟨w₁, hw₁⟩ := hpre ⟨z.val - 1, by omega⟩
            obtain ⟨w₂, hw₂⟩ := hsuf ⟨z.val + 1, hzn⟩
            refine ⟨[w₁, w₂], List.cons_ne_nil _ _, by simp, fun j ↦ ?_, ?_⟩
            · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                hw₁, hw₂]
              have hj := j.isLt
              by_cases hjz : j = z
              · subst hjz
                have h1 : ¬ ((⟨0, hn⟩ : Fin n) ≤ j ∧ j ≤ ⟨j.val - 1, by omega⟩) := by
                  rintro ⟨_, h2⟩; change j.val ≤ j.val - 1 at h2; omega
                have h2 : ¬ ((⟨j.val + 1, hzn⟩ : Fin n) ≤ j ∧ j ≤ ⟨n - 1, by omega⟩) := by
                  rintro ⟨h1', _⟩; change j.val + 1 ≤ j.val at h1'; omega
                simp [hz_f, h1, h2]
              · have hneval : j.val ≠ z.val := fun h ↦ hjz (Fin.ext h)
                simp only [hother j hjz, ↓reduceIte]
                by_cases hlt : j.val < z.val
                · have h1 : (⟨0, hn⟩ : Fin n) ≤ j ∧ j ≤ ⟨z.val - 1, by omega⟩ :=
                    ⟨Nat.zero_le _, by change j.val ≤ z.val - 1; omega⟩
                  have h2 : ¬ ((⟨z.val + 1, hzn⟩ : Fin n) ≤ j ∧ j ≤ ⟨n - 1, by omega⟩) := by
                    rintro ⟨h1', _⟩; change z.val + 1 ≤ j.val at h1'; omega
                  simp [h1, h2]
                · have h1 : ¬ ((⟨0, hn⟩ : Fin n) ≤ j ∧ j ≤ ⟨z.val - 1, by omega⟩) := by
                    rintro ⟨_, h2'⟩; change j.val ≤ z.val - 1 at h2'; omega
                  have h2 : (⟨z.val + 1, hzn⟩ : Fin n) ≤ j ∧ j ≤ ⟨n - 1, by omega⟩ :=
                    ⟨by change z.val + 1 ≤ j.val; omega, by change j.val ≤ n - 1; omega⟩
                  simp [h1, h2]
            · change listProd [(ip.wireRange w₁).word, (ip.wireRange w₂).word] _ =
                rowWord A i (hA i)
              rw [listProd_cons_cons, listProd_singleton, hw₁, hw₂, rowWord_eq, Range.word_eq,
                Range.word_eq, ← freeSemigroupOfList_append]
              have htl := (rowTrueList_eq_filter A i).trans
                (rowTrueList_eq_prefix_append_suffix (fun j ↦ A i j) z hzpos hzn hz_f hother)
              have haux : ∀ (l₁ l₂ : List (Fin n)) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []), l₁ = l₂ →
                  freeSemigroupOfList l₁ h₁ = freeSemigroupOfList l₂ h₂ := by
                rintro _ _ _ _ rfl; rfl
              exact haux _ _ _ _ htl.symm
    choose outWires hne hlen hpath hword using hrow
    refine ⟨ip.toDAG outWires hne, ip.isBinary_toDAG outWires hne hlen, ?_, ?_, ?_⟩
    · intro i j
      rw [ip.outPathCount_toDAG outWires hne i j]
      exact hpath i j
    · rw [ip.wireSize_toDAG outWires hne]
      have hsum : ∑ i : Fin m, (outWires i).length ≤ ∑ _ : Fin m, 2 :=
        Finset.sum_le_sum fun i _ ↦ hlen i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
      omega
    · intro S _ x
      funext i
      rw [ip.eval_toDAG outWires hne x i, linearOp_apply]
      rw [listProd_map_eval_eq_lift x ip.wireRange (outWires i) (hne i), hword i]

/-- **Lemma 3.3**: for any (not necessarily commutative) semigroup `S` and any `m × n` `0/1`-matrix
`A` with at most one zero in every row, `linearOpComplexity S A hA ≤ 4 * n + 2 * m` (in particular
`≤ 6 * n` for square `n × n` matrices). -/
theorem lemma_3_3 (S : Type*) [Semigroup S] {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool)
    (hA : HasNonemptyRows A) (hz : ∀ i : Fin m, rowZeroCount A i ≤ 1) :
    linearOpComplexity S A hA ≤ 4 * n + 2 * m := by
  obtain ⟨C, _, _, hsz, hcomp⟩ := lemma_3_3_dag A hA hz
  exact (linearOpComplexity_le_of_circuit C (hcomp S)).trans hsz


/-! ## Lemma 3.5: Alon–Schieber Divide-and-Conquer Range Circuit -/

private theorem clog_two_div_two_le {len : ℕ} (hlen : 2 ≤ len) :
    Nat.clog 2 (len / 2) + 1 ≤ Nat.clog 2 len := by
  have hk : 1 ≤ Nat.clog 2 len := Nat.clog_pos (by omega) (by omega)
  have hle : len ≤ 2 ^ Nat.clog 2 len := Nat.le_pow_clog (by omega) len
  have hdiv : len / 2 ≤ 2 ^ (Nat.clog 2 len - 1) := by
    have hpow : 2 ^ Nat.clog 2 len = 2 * 2 ^ (Nat.clog 2 len - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, Nat.pow_succ, mul_comm]
    omega
  have hclog : Nat.clog 2 (len / 2) ≤ Nat.clog 2 len - 1 :=
    (Nat.clog_le_iff_le_pow (by omega)).2 hdiv
  omega

private theorem clog_two_sub_div_two_le {len : ℕ} (hlen : 2 ≤ len) :
    Nat.clog 2 (len - len / 2) + 1 ≤ Nat.clog 2 len := by
  have hk : 1 ≤ Nat.clog 2 len := Nat.clog_pos (by omega) (by omega)
  have hle : len ≤ 2 ^ Nat.clog 2 len := Nat.le_pow_clog (by omega) len
  have hpow : 2 ^ Nat.clog 2 len = 2 * 2 ^ (Nat.clog 2 len - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, Nat.pow_succ, mul_comm]
  have hsub : len - len / 2 ≤ 2 ^ (Nat.clog 2 len - 1) := by omega
  have hclog : Nat.clog 2 (len - len / 2) ≤ Nat.clog 2 len - 1 :=
    (Nat.clog_le_iff_le_pow (by omega)).2 hsub
  omega

/-- Recursive Alon–Schieber divide-and-conquer builder on subarray `[lo, lo + len)` inside `Fin n`,
tracking time in `TimeM ℕ`. Charges `1` tick per binary gate added plus `2` ticks per split. -/
def alonSchieberAux (n lo : ℕ) :
    (len : ℕ) → (hhi : lo + len ≤ n) → IntervalProg n → TimeM ℕ (IntervalProg n)
  | len, hhi, ip =>
    if hlen : len ≤ 1 then
      pure ip
    else
      let mid := len / 2
      have hmid_lt : mid < len := by omega
      have hr_lt : len - mid < len := by omega
      do
        let sRes ← IntervalProg.buildSuffixes ⟨lo + mid - 1, by omega⟩ (mid - 1)
          (by change mid - 1 ≤ lo + mid - 1; omega) ip
        let pRes ← IntervalProg.buildPrefixes ⟨lo + mid, by omega⟩ (len - mid - 1)
          (by change (lo + mid) + (len - mid - 1) < n; omega) sRes.prog
        TimeM.tick 2
        let ipL ← alonSchieberAux n lo mid (by omega) pRes.prog
        alonSchieberAux n (lo + mid) (len - mid) (by omega) ipL
termination_by len _ _ => len

/-- **Lemma 3.5 builder (`TimeM ℕ`)**: constructs the Alon–Schieber binary regular `IntervalProg n`
on `Fin n` in `≤ n * Nat.clog 2 n` gates and `≤ n * Nat.clog 2 n` ticks. -/
def alonSchieberBuild (n : ℕ) : TimeM ℕ (IntervalProg n) :=
  alonSchieberAux n 0 n (by omega) (.empty n)

theorem alonSchieberAux_size (n : ℕ) :
    ∀ (len lo : ℕ) (hhi : lo + len ≤ n) (ip : IntervalProg n),
      (alonSchieberAux n lo len hhi ip).ret.size ≤ ip.size + len * Nat.clog 2 len := by
  intro len
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro lo hhi ip
    rw [alonSchieberAux]
    split_ifs with hlen
    · simp
    · dsimp only [TimeM.ret_bind, TimeM.ret_pure]
      have hge2 : 2 ≤ len := by omega
      set mid := len / 2
      have hmid_lt : mid < len := by omega
      have hr_lt : len - mid < len := by omega
      set sRes := (IntervalProg.buildSuffixes ⟨lo + mid - 1, by omega⟩ (mid - 1)
        (by change mid - 1 ≤ lo + mid - 1; omega) ip).ret
      set pRes := (IntervalProg.buildPrefixes ⟨lo + mid, by omega⟩ (len - mid - 1)
        (by change (lo + mid) + (len - mid - 1) < n; omega) sRes.prog).ret
      set ipL := (alonSchieberAux n lo mid (by omega) pRes.prog).ret
      have hL : ipL.size ≤ pRes.prog.size + mid * Nat.clog 2 mid :=
        ih mid hmid_lt lo (by omega) pRes.prog
      have hR := ih (len - mid) hr_lt (lo + mid) (by omega) ipL
      have hs : sRes.prog.size = ip.size + (mid - 1) :=
        IntervalProg.buildSuffixes_size ⟨lo + mid - 1, by omega⟩ (mid - 1)
          (by change mid - 1 ≤ lo + mid - 1; omega) ip
      have hp : pRes.prog.size = sRes.prog.size + (len - mid - 1) :=
        IntervalProg.buildPrefixes_size ⟨lo + mid, by omega⟩ (len - mid - 1)
          (by change (lo + mid) + (len - mid - 1) < n; omega) sRes.prog
      have hclog1 : Nat.clog 2 mid + 1 ≤ Nat.clog 2 len := clog_two_div_two_le hge2
      have hclog2 : Nat.clog 2 (len - mid) + 1 ≤ Nat.clog 2 len := clog_two_sub_div_two_le hge2
      have hm1 : mid * Nat.clog 2 mid ≤ mid * (Nat.clog 2 len - 1) :=
        Nat.mul_le_mul_left mid (by omega)
      have hm2 : (len - mid) * Nat.clog 2 (len - mid) ≤ (len - mid) * (Nat.clog 2 len - 1) :=
        Nat.mul_le_mul_left (len - mid) (by omega)
      have hsum_mul :
          mid * (Nat.clog 2 len - 1) + (len - mid) * (Nat.clog 2 len - 1) =
            len * (Nat.clog 2 len - 1) := by
        rw [← Nat.add_mul]
        congr 1; omega
      have hk1 : 1 ≤ Nat.clog 2 len := Nat.clog_pos (by omega) (by omega)
      have hlen_mul : len + len * (Nat.clog 2 len - 1) = len * Nat.clog 2 len := by
        conv_rhs => rw [← Nat.sub_add_cancel hk1, Nat.mul_add, Nat.mul_one]
        omega
      change (alonSchieberAux n (lo + mid) (len - mid) (by omega) ipL).ret.size ≤
        ip.size + len * Nat.clog 2 len
      omega

theorem alonSchieberAux_time (n : ℕ) :
    ∀ (len lo : ℕ) (hhi : lo + len ≤ n) (ip : IntervalProg n),
      (alonSchieberAux n lo len hhi ip).time ≤ len * Nat.clog 2 len := by
  intro len
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro lo hhi ip
    rw [alonSchieberAux]
    split_ifs with hlen
    · simp
    · simp only [TimeM.time_bind, TimeM.time_tick]
      have hge2 : 2 ≤ len := by omega
      set mid := len / 2
      have hmid_lt : mid < len := by omega
      have hr_lt : len - mid < len := by omega
      set sRes := (IntervalProg.buildSuffixes ⟨lo + mid - 1, by omega⟩ (mid - 1)
        (by change mid - 1 ≤ lo + mid - 1; omega) ip).ret
      set pRes := (IntervalProg.buildPrefixes ⟨lo + mid, by omega⟩ (len - mid - 1)
        (by change (lo + mid) + (len - mid - 1) < n; omega) sRes.prog).ret
      set ipL := (alonSchieberAux n lo mid (by omega) pRes.prog).ret
      have hL := ih mid hmid_lt lo (by omega) pRes.prog
      have hR := ih (len - mid) hr_lt (lo + mid) (by omega) ipL
      have hs := IntervalProg.buildSuffixes_time ⟨lo + mid - 1, by omega⟩ (mid - 1)
        (by change mid - 1 ≤ lo + mid - 1; omega) ip
      have hp := IntervalProg.buildPrefixes_time ⟨lo + mid, by omega⟩ (len - mid - 1)
        (by change (lo + mid) + (len - mid - 1) < n; omega) sRes.prog
      have hclog1 : Nat.clog 2 mid + 1 ≤ Nat.clog 2 len := clog_two_div_two_le hge2
      have hclog2 : Nat.clog 2 (len - mid) + 1 ≤ Nat.clog 2 len := clog_two_sub_div_two_le hge2
      have hm1 : mid * Nat.clog 2 mid ≤ mid * (Nat.clog 2 len - 1) :=
        Nat.mul_le_mul_left mid (by omega)
      have hm2 : (len - mid) * Nat.clog 2 (len - mid) ≤ (len - mid) * (Nat.clog 2 len - 1) :=
        Nat.mul_le_mul_left (len - mid) (by omega)
      have hsum_mul :
          mid * (Nat.clog 2 len - 1) + (len - mid) * (Nat.clog 2 len - 1) =
            len * (Nat.clog 2 len - 1) := by
        rw [← Nat.add_mul]
        congr 1; omega
      have hk1 : 1 ≤ Nat.clog 2 len := Nat.clog_pos (by omega) (by omega)
      have hlen_mul : len + len * (Nat.clog 2 len - 1) = len * Nat.clog 2 len := by
        conv_rhs => rw [← Nat.sub_add_cancel hk1, Nat.mul_add, Nat.mul_one]
        omega
      change (IntervalProg.buildSuffixes ⟨lo + mid - 1, by omega⟩ (mid - 1)
          (by change mid - 1 ≤ lo + mid - 1; omega) ip).time +
        ((IntervalProg.buildPrefixes ⟨lo + mid, by omega⟩ (len - mid - 1)
          (by change (lo + mid) + (len - mid - 1) < n; omega) sRes.prog).time +
        (2 + ((alonSchieberAux n lo mid (by omega) pRes.prog).time +
          (alonSchieberAux n (lo + mid) (len - mid) (by omega) ipL).time))) ≤
        len * Nat.clog 2 len
      omega

theorem alonSchieberAux_extends (n : ℕ) :
    ∀ (len lo : ℕ) (hhi : lo + len ≤ n) (ip : IntervalProg n),
      ip.Extends (alonSchieberAux n lo len hhi ip).ret := by
  intro len
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro lo hhi ip
    rw [alonSchieberAux]
    split_ifs with hlen
    · exact IntervalProg.extends_refl ip
    · dsimp only [TimeM.ret_bind]
      let mid := len / 2
      let sRes := (IntervalProg.buildSuffixes ⟨lo + mid - 1, by omega⟩ (mid - 1)
        (by change mid - 1 ≤ lo + mid - 1; omega) ip).ret
      let pRes := (IntervalProg.buildPrefixes ⟨lo + mid, by omega⟩ (len - mid - 1)
        (by change (lo + mid) + (len - mid - 1) < n; omega) sRes.prog).ret
      let ipL := (alonSchieberAux n lo mid (by omega) pRes.prog).ret
      have h1 := IntervalProg.buildSuffixes_extends ⟨lo + mid - 1, by omega⟩ (mid - 1)
        (by change mid - 1 ≤ lo + mid - 1; omega) ip
      have h2 := IntervalProg.buildPrefixes_extends ⟨lo + mid, by omega⟩ (len - mid - 1)
        (by change (lo + mid) + (len - mid - 1) < n; omega) sRes.prog
      have h3 := ih mid (by omega) lo (by omega) pRes.prog
      have h4 := ih (len - mid) (by omega) (lo + mid) (by omega) ipL
      exact IntervalProg.extends_trans h1
        (IntervalProg.extends_trans h2 (IntervalProg.extends_trans h3 h4))

theorem alonSchieberAux_answerable (n : ℕ) :
    ∀ (len lo : ℕ) (hhi : lo + len ≤ n) (ip : IntervalProg n) (q : Range n),
      lo ≤ q.left.val → q.right.val < lo + len →
      (alonSchieberAux n lo len hhi ip).ret.AnswerableInOneGate q := by
  intro len
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro lo hhi ip q hlo hhi_q
    rw [alonSchieberAux]
    split_ifs with hlen
    · have heq : q.left = q.right := Fin.ext (by
        have hle : q.left.val ≤ q.right.val := q.le
        omega)
      left
      refine ⟨.input q.left, ?_⟩
      rw [TimeM.ret_pure, IntervalProg.wireRange_input]
      ext
      · rfl
      · exact congrArg Fin.val heq
    · dsimp only [TimeM.ret_bind]
      let mid := len / 2
      let sRes := (IntervalProg.buildSuffixes ⟨lo + mid - 1, by omega⟩ (mid - 1)
        (by change mid - 1 ≤ lo + mid - 1; omega) ip).ret
      let pRes := (IntervalProg.buildPrefixes ⟨lo + mid, by omega⟩ (len - mid - 1)
        (by change (lo + mid) + (len - mid - 1) < n; omega) sRes.prog).ret
      let ipL := (alonSchieberAux n lo mid (by omega) pRes.prog).ret
      let ipR := (alonSchieberAux n (lo + mid) (len - mid) (by omega) ipL).ret
      have hextL : pRes.prog.Extends ipR :=
        IntervalProg.extends_trans (alonSchieberAux_extends n mid lo (by omega) pRes.prog)
          (alonSchieberAux_extends n (len - mid) (lo + mid) (by omega) ipL)
      by_cases hleft : q.right.val < lo + mid
      · have hL := ih mid (by omega) lo (by omega) pRes.prog q hlo hleft
        exact hL.mono (alonSchieberAux_extends n (len - mid) (lo + mid) (by omega) ipL)
      · by_cases hright : lo + mid ≤ q.left.val
        · exact ih (len - mid) (by omega) (lo + mid) (by omega) ipL q hright (by omega)
        · have h1 : q.left ≤ ⟨lo + mid - 1, by omega⟩ := by change q.left.val ≤ lo + mid - 1; omega
          have h2 : ⟨lo + mid, by omega⟩ ≤ q.right := by change lo + mid ≤ q.right.val; omega
          have hsuf : sRes.prog.HasRange ⟨q.left, ⟨lo + mid - 1, by omega⟩, h1⟩ :=
            IntervalProg.buildSuffixes_hasRange ⟨lo + mid - 1, by omega⟩ (mid - 1)
              (by change mid - 1 ≤ lo + mid - 1; omega) ip
              q.left (by change (lo + mid - 1) - (mid - 1) ≤ q.left.val; omega) h1
          have hpre : pRes.prog.HasRange ⟨⟨lo + mid, by omega⟩, q.right, h2⟩ :=
            IntervalProg.buildPrefixes_hasRange ⟨lo + mid, by omega⟩ (len - mid - 1)
              (by change (lo + mid) + (len - mid - 1) < n; omega)
              sRes.prog q.right h2 (by change q.right.val ≤ (lo + mid) + (len - mid - 1); omega)
          have hsuf' : pRes.prog.HasRange ⟨q.left, ⟨lo + mid - 1, by omega⟩, h1⟩ :=
            hsuf.mono (IntervalProg.buildPrefixes_extends ⟨lo + mid, by omega⟩ (len - mid - 1)
              (by change (lo + mid) + (len - mid - 1) < n; omega) sRes.prog)
          obtain ⟨w₁, hw₁⟩ := hsuf'.mono hextL
          obtain ⟨w₂, hw₂⟩ := hpre.mono hextL
          refine Or.inr ⟨w₁, w₂, ?_, ?_, ?_⟩
          · rw [hw₁]
          · rw [hw₂]
          · rw [hw₁, hw₂]; change (lo + mid - 1) + 1 = lo + mid; omega

theorem alonSchieberBuild_size (n : ℕ) :
    (alonSchieberBuild n).ret.size ≤ n * Nat.clog 2 n := by
  have h := alonSchieberAux_size n n 0 (by omega) (.empty n)
  simpa [alonSchieberBuild, IntervalProg.size_empty] using h

theorem alonSchieberBuild_time (n : ℕ) :
    (alonSchieberBuild n).time ≤ n * Nat.clog 2 n :=
  alonSchieberAux_time n n 0 (by omega) (.empty n)

theorem alonSchieberBuild_answerable (n : ℕ) (q : Range n) :
    (alonSchieberBuild n).ret.AnswerableInOneGate q :=
  alonSchieberAux_answerable n n 0 (by omega) (.empty n) q (Nat.zero_le _) (by simp)

/-- **Lemma 3.5**: `alonSchieberBuild n` runs in `TimeM ℕ` time `≤ n * Nat.clog 2 n` and outputs
a binary regular `IntervalProg n` of size `≤ n * Nat.clog 2 n` in which every range query
`q : Range n` is computable in at most one additional binary gate. -/
theorem lemma_3_5 (n : ℕ) :
    (alonSchieberBuild n).time ≤ n * Nat.clog 2 n ∧
    (alonSchieberBuild n).ret.size ≤ n * Nat.clog 2 n ∧
    ∀ q : Range n, (alonSchieberBuild n).ret.AnswerableInOneGate q :=
  ⟨alonSchieberBuild_time n, alonSchieberBuild_size n, alonSchieberBuild_answerable n⟩

private theorem answerableInOneGate_to_wires {n : ℕ} (ip : IntervalProg n) (q : Range n)
    (hans : ip.AnswerableInOneGate q) :
    ∃ ws : List (Wire n ip.size),
      ∃ hne : ws ≠ [],
      ws.length ≤ 2 ∧
      (∀ j : Fin n,
        (ws.map fun w ↦
          if (ip.wireRange w).left ≤ j ∧ j ≤ (ip.wireRange w).right then 1 else 0).sum =
        if q.left ≤ j ∧ j ≤ q.right then 1 else 0) ∧
      listProd (ws.map fun w ↦ (ip.wireRange w).word) (by simpa using hne) = q.word := by
  rcases hans with ⟨w, hw⟩ | ⟨w₁, w₂, hl, hr, hadj⟩
  · refine ⟨[w], List.cons_ne_nil _ _, by simp, fun j ↦ by simp [hw], ?_⟩
    change listProd [(ip.wireRange w).word] _ = q.word
    rw [listProd_singleton, hw]
  · refine ⟨[w₁, w₂], List.cons_ne_nil _ _, by simp, fun j ↦ ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have h1 := (ip.wireRange w₁).le
      have h2 := (ip.wireRange w₂).le
      change (if (ip.wireRange w₁).left.val ≤ j.val ∧ j.val ≤ (ip.wireRange w₁).right.val
          then 1 else 0) +
        (if (ip.wireRange w₂).left.val ≤ j.val ∧ j.val ≤ (ip.wireRange w₂).right.val
          then 1 else 0) =
        if q.left.val ≤ j.val ∧ j.val ≤ q.right.val then 1 else 0
      rw [← hl, ← hr]
      split_ifs <;> omega
    · change listProd [(ip.wireRange w₁).word, (ip.wireRange w₂).word] _ = q.word
      rw [listProd_cons_cons, listProd_singleton]
      exact Range.word_append_adjacent (ip.wireRange w₁) (ip.wireRange w₂) q
        hl.symm hr.symm hadj

/-- Given any `m` range queries `qs : Fin m → Range n`, construct a binary regular
`SemigroupDAGCircuit n m` of wire size `≤ 2 * n * Nat.clog 2 n + 2 * m` computing all `qs` over
every semigroup `S` simultaneously. -/
theorem alonSchieberRangesDAG {m n : ℕ} (qs : Fin m → Range n) :
    ∃ C : SemigroupDAGCircuit n m,
      C.IsBinary ∧
      C.wireSize ≤ 2 * n * Nat.clog 2 n + 2 * m ∧
      (∀ i j, C.outPathCount i j = if (qs i).left ≤ j ∧ j ≤ (qs i).right then 1 else 0) ∧
      ∀ (S : Type*) [Semigroup S], C.ComputesRanges (S := S) qs := by
  classical
  let ip := (alonSchieberBuild n).ret
  choose outWires hne hlen hpath hword using
    fun i : Fin m ↦ answerableInOneGate_to_wires ip (qs i) (alonSchieberBuild_answerable n (qs i))
  refine ⟨ip.toDAG outWires hne, ip.isBinary_toDAG outWires hne hlen, ?_, ?_, ?_⟩
  · rw [ip.wireSize_toDAG outWires hne]
    have hs : ip.size ≤ n * Nat.clog 2 n := alonSchieberBuild_size n
    have hmul : 2 * (n * Nat.clog 2 n) = 2 * n * Nat.clog 2 n := (Nat.mul_assoc 2 n _).symm
    have hsum : ∑ i : Fin m, (outWires i).length ≤ ∑ _ : Fin m, 2 :=
      Finset.sum_le_sum fun i _ ↦ hlen i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    omega
  · intro i j
    rw [ip.outPathCount_toDAG outWires hne i j]
    exact hpath i j
  · intro S _ x
    funext i
    rw [ip.eval_toDAG outWires hne x i,
      listProd_map_eval_eq_lift x ip.wireRange (outWires i) (hne i), hword i, Range.eval_eq]

/-- Combining `alonSchieberBuild` with the maximal contiguous ranges `rowRanges A i` yields a
regular `SemigroupDAGCircuit n m` of wire size `≤ 2 * n * Nat.clog 2 n + 2 * (zeroCount A + m)`
computing `A x` over every semigroup `S`. -/
theorem alonSchieberMatrixDAG {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool)
    (hA : HasNonemptyRows A) :
    ∃ C : SemigroupDAGCircuit n m,
      C.IsRegularFor A ∧
      C.wireSize ≤ 2 * n * Nat.clog 2 n + 2 * (zeroCount A + m) ∧
      ∀ (S : Type*) [Semigroup S], C.ComputesMatrix (S := S) A hA := by
  classical
  let ip := (alonSchieberBuild n).ret
  choose wOf hw_ne hw_len hw_path hw_word using
    fun q : Range n ↦ answerableInOneGate_to_wires ip q (alonSchieberBuild_answerable n q)
  let outWires : Fin m → List (Wire n ip.size) := fun i ↦ (rowRanges A i).flatMap wOf
  have hne_out : ∀ i, outWires i ≠ [] := by
    intro i h
    have hrr_ne : rowRanges A i ≠ [] := rowRanges_ne_nil (hA i)
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ hrr_ne
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (hw_ne q)
    have : w ∈ outWires i := List.mem_flatMap.mpr ⟨q, hq, hw⟩
    rw [h] at this
    cases this
  have hsum_flatMap : ∀ {α : Type} (l : List α) (f : α → List ℕ),
      (l.flatMap f).sum = (l.map fun a ↦ (f a).sum).sum := by
    intro α l f
    induction l with
    | nil => simp
    | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]
  refine ⟨ip.toDAG outWires hne_out, ?_, ?_, ?_⟩
  · intro i j
    rw [ip.outPathCount_toDAG outWires hne_out i j]
    dsimp only [outWires]
    rw [List.map_flatMap, hsum_flatMap]
    have h1 : ((rowRanges A i).map fun q ↦
        ((wOf q).map fun w ↦
          if (ip.wireRange w).left ≤ j ∧ j ≤ (ip.wireRange w).right then 1 else 0).sum).sum =
        ((rowRanges A i).map fun q ↦ if q.left ≤ j ∧ j ≤ q.right then 1 else 0).sum := by
      congr 1
      exact List.map_congr_left fun q _ ↦ hw_path q j
    rw [h1]
    have hcnt : ∀ (q : Range n),
        (if q.left ≤ j ∧ j ≤ q.right then 1 else 0) = q.toList.count j := by
      intro q
      have hnd : q.toList.Nodup := by
        rw [Range.toList_eq]
        exact (List.nodup_finRange n).filter _
      rw [List.Nodup.count hnd]
      by_cases h : q.left ≤ j ∧ j ≤ q.right <;> simp [h, Range.mem_toList]
    have h2 : ((rowRanges A i).map fun q ↦ if q.left ≤ j ∧ j ≤ q.right then 1 else 0).sum =
        ((rowRanges A i).flatMap Range.toList).count j := by
      have hcf : ∀ (qs : List (Range n)),
          (qs.flatMap Range.toList).count j = (qs.map fun q ↦ q.toList.count j).sum := by
        intro qs
        induction qs with
        | nil => simp
        | cons q t ih => simp [List.flatMap_cons, List.count_append, ih]
      rw [hcf]
      congr 1
      exact List.map_congr_left fun q _ ↦ hcnt q
    rw [h2, rowRanges_flatMap_toList A i, List.Nodup.count (rowTrueList_nodup A i)]
    by_cases hij : A i j = true
    · simp [hij, mem_rowTrueList]
    · have hij' : A i j = false := Bool.eq_false_iff.mpr hij
      simp [hij', mem_rowTrueList]
  · rw [ip.wireSize_toDAG outWires hne_out]
    have hs : ip.size ≤ n * Nat.clog 2 n := alonSchieberBuild_size n
    have hmul : 2 * (n * Nat.clog 2 n) = 2 * n * Nat.clog 2 n := (Nat.mul_assoc 2 n _).symm
    have hrow_len : ∀ i : Fin m, (outWires i).length ≤ 2 * (rowZeroCount A i + 1) := by
      intro i
      have hf : ∀ (qs : List (Range n)), (qs.flatMap wOf).length ≤ 2 * qs.length := by
        intro qs
        induction qs with
        | nil => simp
        | cons q t ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have := hw_len q
          omega
      have hle := hf (rowRanges A i)
      have hrr := length_rowRanges_le A i
      change ((rowRanges A i).flatMap wOf).length ≤ 2 * (rowZeroCount A i + 1)
      omega
    have hsum : ∑ i : Fin m, (outWires i).length ≤ 2 * (zeroCount A + m) := by
      calc
        ∑ i : Fin m, (outWires i).length
            ≤ ∑ i : Fin m, 2 * (rowZeroCount A i + 1) :=
              Finset.sum_le_sum fun i _ ↦ hrow_len i
        _ = 2 * ∑ i : Fin m, (rowZeroCount A i + 1) := (Finset.mul_sum _ _ _).symm
        _ = 2 * ((∑ i : Fin m, rowZeroCount A i) + m) := by
              rw [Finset.sum_add_distrib]
              simp
        _ = 2 * (zeroCount A + m) := by rw [zeroCount_eq_sum_rowZeroCount]
    omega
  · intro S _ x
    funext i
    rw [ip.eval_toDAG outWires hne_out x i,
      listProd_map_eval_eq_lift x ip.wireRange (outWires i) (hne_out i)]
    have hrr_ne : rowRanges A i ≠ [] := rowRanges_ne_nil (hA i)
    have hflat_word : ∀ (qs : List (Range n)) (hqs : qs ≠ []),
        listProd ((qs.flatMap wOf).map fun w ↦ (ip.wireRange w).word)
          (by
            intro h
            rw [List.map_eq_nil_iff] at h
            obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ hqs
            obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (hw_ne q)
            have : w ∈ qs.flatMap wOf := List.mem_flatMap.mpr ⟨q, hq, hw⟩
            rw [h] at this; cases this) =
        listProd (qs.map Range.word) (by simpa using hqs) := by
      intro qs
      induction qs with
      | nil => intro h; exact absurd rfl h
      | cons q t ih =>
        intro _
        cases t with
        | nil =>
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons,
            List.map_nil, listProd_singleton]
          exact hw_word q
        | cons q' t' =>
          have htne : (q' :: t') ≠ [] := List.cons_ne_nil _ _
          have h1 :
              ((q :: q' :: t').flatMap wOf).map (fun w ↦ (ip.wireRange w).word) =
                (wOf q).map (fun w ↦ (ip.wireRange w).word) ++
                ((q' :: t').flatMap wOf).map (fun w ↦ (ip.wireRange w).word) := by
            simp [List.flatMap_cons, List.map_append]
          have hcongr : ∀ {l₁ l₂ : List (FreeSemigroup (Fin n))} (h : l₁ = l₂)
              (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []), listProd l₁ h₁ = listProd l₂ h₂ := by
            rintro _ _ rfl _ _; rfl
          have hneL : (wOf q).map (fun w ↦ (ip.wireRange w).word) ≠ [] := by simpa using hw_ne q
          have hneR : ((q' :: t').flatMap wOf).map (fun w ↦ (ip.wireRange w).word) ≠ [] := by
            intro h
            rw [List.map_eq_nil_iff] at h
            obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (hw_ne q')
            have : w ∈ (q' :: t').flatMap wOf := List.mem_flatMap.mpr ⟨q', List.mem_cons_self, hw⟩
            rw [h] at this; cases this
          refine (hcongr h1 _ (List.append_ne_nil_of_left_ne_nil hneL _)).trans ?_
          rw [listProd_append _ _ hneL hneR, hw_word q, ih htne]
          change q.word * listProd (q'.word :: t'.map Range.word) _ =
            listProd (q.word :: q'.word :: t'.map Range.word) _
          rw [listProd_cons_cons]
    rw [hflat_word (rowRanges A i) hrr_ne, listProd_rowRanges_word A i (hA i), linearOp_apply]

end Papers.toc_v021a009
