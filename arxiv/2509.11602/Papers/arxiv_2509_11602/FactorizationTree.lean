module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soichiro Migita, Kyotaro Uehata, Tomohiro
   I, "On the Smallest Size of Internal Collage Systems", arXiv:2509.11602,
   https://arxiv.org/abs/2509.11602. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11602.FactorizationForward

import Mathlib.Tactic.Linarith

/-!
# Laminar Tree Construction and Depth-Key Helpers for Lemma 4

This module provides the laminar binary tree construction (`LTree`, `buildLTree`, `LTree.findInt`),
the maximum-depth helper (`maxDepth`), the canonical nonterminal identifier type (`NTId`,
`resolveSpan`, `ntKey`), and the minimal-depth character lemma (`exists_len_one_factor_of_mem`)
used in the backward direction (`⇐`) of Lemma 4 in `Factorization.lean`.
-/

public section

namespace Papers.arxiv_2509_11602

section LaminarTreeHelpers

variable {α : Type*}

theorem foldl_max_spec (l : List ℕ) (init : ℕ) :
    init ≤ l.foldl max init ∧
    (l.foldl max init = init ∨ l.foldl max init ∈ l) ∧
    (∀ x ∈ l, x ≤ l.foldl max init) := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := ih (max init a)
    refine ⟨le_trans (le_max_left _ _) h1, ?_, ?_⟩
    · rcases h2 with heq | hmem
      · by_cases h : init ≤ a
        · right; rw [heq, max_eq_right h]; exact List.mem_cons_self
        · left; rw [heq, max_eq_left (by omega)]
      · right; exact List.mem_cons_of_mem _ hmem
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | htl
      · exact le_trans (le_max_right _ _) h1
      · exact h3 x htl

/-- Largest `x ∈ [a + 1, b - 1]` with `(a, x) ∈ S_all` (assuming `(a, a + 1) ∈ S_all`). -/
def maxPrefix (S_all : Finset (ℕ × ℕ)) (a b : ℕ) : ℕ :=
  ((List.range b).filter (fun x => decide (a < x) && decide ((a, x) ∈ S_all))).foldl max (a + 1)

theorem maxPrefix_spec (S_all : Finset (ℕ × ℕ)) {a b : ℕ}
    (hab : a + 1 < b) (h1 : (a, a + 1) ∈ S_all) :
    let m := maxPrefix S_all a b
    a < m ∧ m < b ∧ (a, m) ∈ S_all ∧
      ∀ x, a < x → x < b → (a, x) ∈ S_all → x ≤ m := by
  dsimp only [maxPrefix]
  set L := (List.range b).filter (fun x => decide (a < x) && decide ((a, x) ∈ S_all))
  obtain ⟨hge, hmem, hmax⟩ := foldl_max_spec L (a + 1)
  have hmem_L : ∀ x, x ∈ L ↔ a < x ∧ x < b ∧ (a, x) ∈ S_all := by
    intro x; simp only [L, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    tauto
  refine ⟨by omega, ?_, ?_, fun x hx1 hx2 hx3 => hmax x ((hmem_L x).mpr ⟨hx1, hx2, hx3⟩)⟩
  · rcases hmem with heq | hm
    · rw [heq]; omega
    · exact ((hmem_L _).mp hm).2.1
  · rcases hmem with heq | hm
    · rw [heq]; exact h1
    · exact ((hmem_L _).mp hm).2.2

/-- Binary laminar tree over leaf indices `[0, h)` produced by maximal-prefix splitting. -/
inductive LTree : Type
  /-- Single non-Type-B factor leaf `k`. -/
  | leaf (k : ℕ)
  /-- Repetition internal node spanning `[a, b)` with right Type-B leaf `k = b - 1`. -/
  | rep (a b : ℕ) (left : LTree) (k : ℕ)
  /-- Concatenation internal node spanning `[a, b)`. -/
  | concat (a b : ℕ) (left right : LTree)
  deriving DecidableEq

/-- Build the laminar binary tree for half-open leaf-index interval `[a, b)`. -/
def buildLTree (S_all I₃ : Finset (ℕ × ℕ)) (a b : ℕ) : LTree :=
  if h1 : a + 1 < b then
    if (a, b) ∈ I₃ then
      .rep a b (buildLTree S_all I₃ a (b - 1)) (b - 1)
    else
      let m := maxPrefix S_all a b
      if _hm : a < m ∧ m < b then
        .concat a b (buildLTree S_all I₃ a m) (buildLTree S_all I₃ m b)
      else
        .leaf a
  else
    .leaf a
termination_by b - a

/-- All internal (`.rep`/`.concat`) node spans `(u, v)` in an `LTree`. -/
@[expose] def LTree.intSpans : LTree → List (ℕ × ℕ)
  | .leaf _ => []
  | .rep a b l _ => (a, b) :: l.intSpans
  | .concat a b l r => (a, b) :: (l.intSpans ++ r.intSpans)

@[simp] theorem LTree.intSpans_leaf (k : ℕ) : (LTree.leaf k).intSpans = [] := rfl
@[simp] theorem LTree.intSpans_rep (a b : ℕ) (l : LTree) (k : ℕ) :
    (LTree.rep a b l k).intSpans = (a, b) :: l.intSpans := rfl
@[simp] theorem LTree.intSpans_concat (a b : ℕ) (l r : LTree) :
    (LTree.concat a b l r).intSpans = (a, b) :: (l.intSpans ++ r.intSpans) := rfl

/-- All `.leaf k` indices in an `LTree` (Type-B right children of `.rep` are excluded). -/
@[expose] def LTree.leafIndices : LTree → List ℕ
  | .leaf k => [k]
  | .rep _ _ l _ => l.leafIndices
  | .concat _ _ l r => l.leafIndices ++ r.leafIndices

@[simp] theorem LTree.leafIndices_leaf (k : ℕ) : (LTree.leaf k).leafIndices = [k] := rfl
@[simp] theorem LTree.leafIndices_rep (a b : ℕ) (l : LTree) (k : ℕ) :
    (LTree.rep a b l k).leafIndices = l.leafIndices := rfl
@[simp] theorem LTree.leafIndices_concat (a b : ℕ) (l r : LTree) :
    (LTree.concat a b l r).leafIndices = l.leafIndices ++ r.leafIndices := rfl

/-- Half-open span `(a, b)` of an `LTree`. -/
@[expose] def LTree.span : LTree → ℕ × ℕ
  | .leaf k => (k, k + 1)
  | .rep a b _ _ => (a, b)
  | .concat a b _ _ => (a, b)

@[simp] theorem LTree.span_leaf (k : ℕ) : (LTree.leaf k).span = (k, k + 1) := rfl
@[simp] theorem LTree.span_rep (a b : ℕ) (l : LTree) (k : ℕ) :
    (LTree.rep a b l k).span = (a, b) := rfl
@[simp] theorem LTree.span_concat (a b : ℕ) (l r : LTree) :
    (LTree.concat a b l r).span = (a, b) := rfl

/-- Structural well-formedness of an `LTree` relative to `I₃`. -/
@[expose] def LTree.WF (I₃ : Finset (ℕ × ℕ)) : LTree → Prop
  | .leaf _ => True
  | .rep a b l k => a < k ∧ b = k + 1 ∧ (a, b) ∈ I₃ ∧ l.span = (a, k) ∧ l.WF I₃
  | .concat a b l r =>
      ∃ m, a < m ∧ m < b ∧ l.span = (a, m) ∧ r.span = (m, b) ∧ l.WF I₃ ∧ r.WF I₃

/-- Compatibility of `[a, b)` with a laminar interval set `S_all` and Type-B intervals `I₃`. -/
def IntervalCompat (S_all I₃ : Finset (ℕ × ℕ)) (a b : ℕ) : Prop :=
  a < b ∧
  (∀ p ∈ S_all, ParseTree.NonCrossing a b p.1 p.2) ∧
  (∀ a' b', (a', b') ∈ I₃ → a < b' → b' ≤ b → a ≤ a')

theorem intervalCompat_iff (S_all I₃ : Finset (ℕ × ℕ)) (a b : ℕ) :
    IntervalCompat S_all I₃ a b ↔
      a < b ∧ (∀ p ∈ S_all, ParseTree.NonCrossing a b p.1 p.2) ∧
      (∀ a' b', (a', b') ∈ I₃ → a < b' → b' ≤ b → a ≤ a') := by rfl

theorem buildLTree_spec (S_all I₃ : Finset (ℕ × ℕ)) (h : ℕ)
    (hlaminar : ∀ p₁ ∈ S_all, ∀ p₂ ∈ S_all, ParseTree.NonCrossing p₁.1 p₁.2 p₂.1 p₂.2)
    (hsing : ∀ k < h, (k, k + 1) ∈ S_all)
    (hI₃_sub : ∀ p ∈ I₃, p ∈ S_all ∧ p.1 + 1 < p.2 ∧ (p.1, p.2 - 1) ∈ S_all) :
    ∀ (d a b : ℕ), b - a = d → b ≤ h → IntervalCompat S_all I₃ a b →
      let t := buildLTree S_all I₃ a b
      t.span = (a, b) ∧
      t.WF I₃ ∧
      t.intSpans.Nodup ∧
      t.intSpans.length = b - a - 1 ∧
      (∀ p ∈ t.intSpans, a ≤ p.1 ∧ p.1 + 1 < p.2 ∧ p.2 ≤ b) ∧
      (∀ k ∈ t.leafIndices, a ≤ k ∧ k < b ∧ ∀ a', (a', k + 1) ∉ I₃) ∧
      (∀ p ∈ S_all, a ≤ p.1 → p.2 ≤ b → p.1 + 1 < p.2 → p ∈ t.intSpans) ∧
      (∀ k, a ≤ k → k < b → (∀ a', (a', k + 1) ∉ I₃) → k ∈ t.leafIndices) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a b hd hb hcomp
    rcases hcomp with ⟨hab, hnc, hI₃_in⟩
    by_cases h1 : a + 1 < b
    · by_cases hrep : (a, b) ∈ I₃
      · have ht : buildLTree S_all I₃ a b = .rep a b (buildLTree S_all I₃ a (b - 1)) (b - 1) := by
          rw [buildLTree]; simp only [h1, ↓reduceDIte, hrep, ↓reduceIte]
        have hI := hI₃_sub (a, b) hrep
        have hcomp_l : IntervalCompat S_all I₃ a (b - 1) :=
          ⟨by omega, fun p hp => hlaminar (a, b - 1) hI.2.2 p hp,
           fun a' b' hm h1' h2' => hI₃_in a' b' hm h1' (by omega)⟩
        obtain ⟨hsp, hwf, hnd, hlen, hint_b, hlf_b, hcov_int, hcov_lf⟩ :=
          ih (b - 1 - a) (by omega) a (b - 1) rfl (by omega) hcomp_l
        dsimp only; rw [ht]
        refine ⟨rfl, ⟨by omega, by omega, hrep, hsp, hwf⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [LTree.intSpans, List.nodup_cons]
          refine ⟨fun hm => ?_, hnd⟩
          have := hint_b (a, b) hm; omega
        · simp only [LTree.intSpans, List.length_cons, hlen]; omega
        · intro p hp
          simp only [LTree.intSpans, List.mem_cons] at hp
          rcases hp with rfl | hp'
          · omega
          · have := hint_b p hp'; omega
        · intro k hk
          have := hlf_b k hk
          exact ⟨this.1, by omega, this.2.2⟩
        · intro p hp hp1 hp2 hp3
          simp only [LTree.intSpans, List.mem_cons]
          by_cases heq : p = (a, b)
          · exact Or.inl heq
          · right
            have hp_b : p.2 ≤ b - 1 := by
              by_contra hgt; push Not at hgt
              have hp2eq : p.2 = b := by omega
              have hpa : a < p.1 := by
                have hne : p.1 ≠ a := fun h => heq (Prod.ext h hp2eq)
                omega
              have hcross := hlaminar (a, b - 1) hI.2.2 p hp
              rw [ParseTree.nonCrossing_iff] at hcross
              exact hcross.1 ⟨hpa, by omega, by omega⟩
            exact hcov_int p hp hp1 hp_b hp3
        · intro k hk1 hk2 hnoI₃
          have hklt : k < b - 1 := by
            by_contra hge; push Not at hge
            have hkeq : k + 1 = b := by omega
            exact hnoI₃ a (hkeq ▸ hrep)
          exact hcov_lf k hk1 hklt hnoI₃
      · obtain ⟨hm1, hm2, hm_mem, hm_max⟩ := maxPrefix_spec S_all h1 (hsing a (by omega))
        set m := maxPrefix S_all a b
        have ht : buildLTree S_all I₃ a b =
            .concat a b (buildLTree S_all I₃ a m) (buildLTree S_all I₃ m b) := by
          rw [buildLTree]; simp only [h1, ↓reduceDIte, hrep, ↓reduceIte]
          have hcond : a < m ∧ m < b := ⟨hm1, hm2⟩
          simp only [m] at hcond ⊢
          split_ifs; rfl
        have hcomp_l : IntervalCompat S_all I₃ a m :=
          ⟨hm1, fun p hp => hlaminar (a, m) hm_mem p hp,
           fun a' b' hm h1' h2' => hI₃_in a' b' hm h1' (by omega)⟩
        have hcomp_r : IntervalCompat S_all I₃ m b := by
          refine ⟨hm2, fun p hp => ?_, fun a' b' hm h1' h2' => ?_⟩
          · rw [ParseTree.nonCrossing_iff]
            constructor
            · rintro ⟨h1', h2', h3'⟩
              have hc := hnc p hp; rw [ParseTree.nonCrossing_iff] at hc
              exact hc.1 ⟨by omega, h2', h3'⟩
            · rintro ⟨h1', h2', h3'⟩
              rcases lt_trichotomy p.1 a with hlt | heq | hgt
              · have hc := hnc p hp; rw [ParseTree.nonCrossing_iff] at hc
                exact hc.2 ⟨hlt, by omega, h3'⟩
              · have hp_mem : (a, p.2) ∈ S_all := by rwa [← heq]
                have := hm_max p.2 (by omega) h3' hp_mem
                omega
              · have hc := hlaminar (a, m) hm_mem p hp; rw [ParseTree.nonCrossing_iff] at hc
                exact hc.1 ⟨hgt, h1', h2'⟩
          · have ha_le : a ≤ a' := hI₃_in a' b' hm (by omega) h2'
            by_contra hlt; push Not at hlt
            rcases Nat.eq_or_lt_of_le ha_le with rfl | hgt
            · rcases Nat.eq_or_lt_of_le h2' with rfl | hb_lt
              · exact hrep hm
              · have := hm_max b' (by omega) hb_lt (hI₃_sub (a, b') hm).1; omega
            · have hc := hlaminar (a, m) hm_mem (a', b') (hI₃_sub (a', b') hm).1
              rw [ParseTree.nonCrossing_iff] at hc
              exact hc.1 ⟨hgt, hlt, h1'⟩
        obtain ⟨hspl, hwfl, hndl, hlenl, hintl, hlfl, hcov_intl, hcov_lfl⟩ :=
          ih (m - a) (by omega) a m rfl (by omega) hcomp_l
        obtain ⟨hspr, hwfr, hndr, hlenr, hintr, hlfr, hcov_intr, hcov_lfr⟩ :=
          ih (b - m) (by omega) m b rfl hb hcomp_r
        dsimp only; rw [ht]
        refine ⟨rfl, ⟨m, hm1, hm2, hspl, hspr, hwfl, hwfr⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [LTree.intSpans, List.nodup_cons, List.mem_append, List.nodup_append]
          refine ⟨?_, hndl, hndr, ?_⟩
          · rintro (hl' | hr')
            · have := hintl (a, b) hl'; omega
            · have := hintr (a, b) hr'; omega
          · intro p₁ hp₁ p₂ hp₂ heq
            subst heq
            have := hintl p₁ hp₁; have := hintr p₁ hp₂; omega
        · simp only [LTree.intSpans, List.length_cons, List.length_append, hlenl, hlenr]; omega
        · intro p hp
          simp only [LTree.intSpans, List.mem_cons, List.mem_append] at hp
          rcases hp with rfl | hl' | hr'
          · omega
          · have := hintl p hl'; omega
          · have := hintr p hr'; omega
        · intro k hk
          simp only [LTree.leafIndices, List.mem_append] at hk
          rcases hk with hl' | hr'
          · have := hlfl k hl'; exact ⟨this.1, by omega, this.2.2⟩
          · have := hlfr k hr'; exact ⟨by omega, this.2.1, this.2.2⟩
        · intro p hp hp1 hp2 hp3
          simp only [LTree.intSpans, List.mem_cons, List.mem_append]
          by_cases heq : p = (a, b)
          · exact Or.inl heq
          · right
            by_cases hdm : p.2 ≤ m
            · exact Or.inl (hcov_intl p hp hp1 hdm hp3)
            · right
              have hcm : m ≤ p.1 := by
                by_contra hlt; push Not at hlt
                by_cases hdb : p.2 < b
                · have hc := hcomp_r.2.1 p hp; rw [ParseTree.nonCrossing_iff] at hc
                  exact hc.2 ⟨hlt, by omega, hdb⟩
                · have hp2eq : p.2 = b := by omega
                  have hpa : a < p.1 := by
                    have hne : p.1 ≠ a := fun h => heq (Prod.ext h hp2eq)
                    omega
                  have hc := hlaminar (a, m) hm_mem p hp; rw [ParseTree.nonCrossing_iff] at hc
                  exact hc.1 ⟨hpa, hlt, by omega⟩
              exact hcov_intr p hp hcm hp2 hp3
        · intro k hk1 hk2 hnoI₃
          simp only [LTree.leafIndices, List.mem_append]
          by_cases hkm : k < m
          · exact Or.inl (hcov_lfl k hk1 hkm hnoI₃)
          · exact Or.inr (hcov_lfr k (by omega) hk2 hnoI₃)
    · have hbeq : b = a + 1 := by omega
      subst hbeq
      have ht : buildLTree S_all I₃ a (a + 1) = .leaf a := by
        rw [buildLTree]; simp only [h1, ↓reduceDIte]
      dsimp only; rw [ht]
      refine ⟨rfl, trivial, List.nodup_nil, by simp,
        fun _ hm => by simp at hm, ?_, ?_, ?_⟩
      · intro k hk
        simp only [LTree.leafIndices, List.mem_singleton] at hk
        rw [hk]
        refine ⟨le_rfl, Nat.lt_succ_self _, fun a' ha' => ?_⟩
        have hI := hI₃_sub (a', a + 1) ha'
        have hge := hI₃_in a' (a + 1) ha' (by omega) le_rfl
        omega
      · intro p _ hp1 hp2 hp3; omega
      · intro k hk1 hk2 _; simp; omega

/-- Look up the child specification of an internal span `(a, b)` inside a well-formed `LTree`. -/
@[expose] def LTree.findInt (a b : ℕ) : LTree → Option (Sum ℕ ℕ)
  | .leaf _ => none
  | .rep u v l k => if u = a ∧ v = b then some (Sum.inl k) else l.findInt a b
  | .concat u v l r =>
      if u = a ∧ v = b then some (Sum.inr l.span.2)
      else (l.findInt a b).or (r.findInt a b)

@[simp] theorem LTree.findInt_leaf (a b k : ℕ) : (LTree.leaf k).findInt a b = none := rfl
@[simp] theorem LTree.findInt_rep (a b u v : ℕ) (l : LTree) (k : ℕ) :
    (LTree.rep u v l k).findInt a b =
      if u = a ∧ v = b then some (Sum.inl k) else l.findInt a b := rfl
@[simp] theorem LTree.findInt_concat (a b u v : ℕ) (l r : LTree) :
    (LTree.concat u v l r).findInt a b =
      if u = a ∧ v = b then some (Sum.inr l.span.2)
      else (l.findInt a b).or (r.findInt a b) := rfl

theorem LTree.wf_intSpans_bounds {I₃ : Finset (ℕ × ℕ)} :
    ∀ {t : LTree}, t.WF I₃ → ∀ q ∈ t.intSpans,
      t.span.1 ≤ q.1 ∧ q.1 + 1 < q.2 ∧ q.2 ≤ t.span.2
  | .leaf _, _, _, hm => by simp at hm
  | .rep u v l k, ⟨h1, h2, _, hsp, hwl⟩, q, hq => by
    simp only [LTree.intSpans, List.mem_cons] at hq
    rcases hq with rfl | hq'
    · simp; omega
    · have := LTree.wf_intSpans_bounds hwl q hq'; rw [hsp] at this; simp; omega
  | .concat u v l r, ⟨m, h1, h2, hspl, hspr, hwl, hwr⟩, q, hq => by
    simp only [LTree.intSpans, List.mem_cons, List.mem_append] at hq
    rcases hq with rfl | hql | hqr
    · simp; omega
    · have := LTree.wf_intSpans_bounds hwl q hql; rw [hspl] at this; simp; omega
    · have := LTree.wf_intSpans_bounds hwr q hqr; rw [hspr] at this; simp; omega

theorem LTree.wf_leafIndices_bounds {I₃ : Finset (ℕ × ℕ)} :
    ∀ {t : LTree}, t.WF I₃ → ∀ k ∈ t.leafIndices, t.span.1 ≤ k ∧ k < t.span.2
  | .leaf k', _, k, hk => by
    simp only [LTree.leafIndices, List.mem_singleton] at hk; subst hk; simp [LTree.span]
  | .rep u v l k', ⟨h1, h2, _, hsp, hwl⟩, k, hk => by
    have := LTree.wf_leafIndices_bounds hwl k hk; rw [hsp] at this; simp; omega
  | .concat u v l r, ⟨m, h1, h2, hspl, hspr, hwl, hwr⟩, k, hk => by
    simp only [LTree.leafIndices, List.mem_append] at hk
    rcases hk with hkl | hkr
    · have := LTree.wf_leafIndices_bounds hwl k hkl; rw [hspl] at this; simp; omega
    · have := LTree.wf_leafIndices_bounds hwr k hkr; rw [hspr] at this; simp; omega

private theorem LTree.wf_span_mem {I₃ : Finset (ℕ × ℕ)} {t : LTree} (hwf : t.WF I₃) {a b : ℕ}
    (hsp : t.span = (a, b)) :
    (a + 1 < b → (a, b) ∈ t.intSpans) ∧ (b = a + 1 → a ∈ t.leafIndices) := by
  cases t with
  | leaf k =>
    simp only [LTree.span, Prod.mk.injEq] at hsp
    exact ⟨fun h => by omega, fun _ => by simp [hsp.1]⟩
  | rep u v l k =>
    rcases hwf with ⟨h1, h2, _, _, _⟩
    simp only [LTree.span, Prod.mk.injEq] at hsp; rcases hsp with ⟨rfl, rfl⟩
    exact ⟨fun _ => by simp, fun h => by omega⟩
  | concat u v l r =>
    rcases hwf with ⟨m, h1, h2, _, _, _, _⟩
    simp only [LTree.span, Prod.mk.injEq] at hsp; rcases hsp with ⟨rfl, rfl⟩
    exact ⟨fun _ => by simp, fun h => by omega⟩

theorem LTree.findInt_none_of_not_mem {I₃ : Finset (ℕ × ℕ)} :
    ∀ {t : LTree}, t.WF I₃ → ∀ p, p ∉ t.intSpans → t.findInt p.1 p.2 = none
  | .leaf _, _, _, _ => rfl
  | .rep u v l k, ⟨_, _, _, _, hwl⟩, p, hp => by
    simp only [LTree.intSpans, List.mem_cons, not_or] at hp
    have hne : ¬ (u = p.1 ∧ v = p.2) := fun ⟨h1, h2⟩ => hp.1 (Prod.ext h1.symm h2.symm)
    simp only [LTree.findInt, hne, ↓reduceIte]
    exact LTree.findInt_none_of_not_mem hwl p hp.2
  | .concat u v l r, ⟨_, _, _, _, _, hwl, hwr⟩, p, hp => by
    simp only [LTree.intSpans, List.mem_cons, List.mem_append, not_or] at hp
    have hne : ¬ (u = p.1 ∧ v = p.2) := fun ⟨h1, h2⟩ => hp.1 (Prod.ext h1.symm h2.symm)
    simp only [LTree.findInt, hne, ↓reduceIte, LTree.findInt_none_of_not_mem hwl p hp.2.1,
      LTree.findInt_none_of_not_mem hwr p hp.2.2]
    rfl

theorem LTree.findInt_of_wf {I₃ : Finset (ℕ × ℕ)} :
    ∀ {t : LTree}, t.WF I₃ → t.intSpans.Nodup →
      ∀ a b, (a, b) ∈ t.intSpans →
        (∃ k, t.findInt a b = some (Sum.inl k) ∧ a < k ∧ b = k + 1 ∧ (a, b) ∈ I₃ ∧
          (a + 1 < k → (a, k) ∈ t.intSpans) ∧ (k = a + 1 → a ∈ t.leafIndices)) ∨
        (∃ m, t.findInt a b = some (Sum.inr m) ∧ a < m ∧ m < b ∧
          (a + 1 < m → (a, m) ∈ t.intSpans) ∧ (m = a + 1 → a ∈ t.leafIndices) ∧
          (m + 1 < b → (m, b) ∈ t.intSpans) ∧ (b = m + 1 → m ∈ t.leafIndices))
  | .leaf _, _, _, _, _, h => by simp at h
  | .rep u v l k, ⟨huk, hv, hI₃, hspl, hwfl⟩, hnd, a, b, hmem => by
    simp only [LTree.intSpans, List.nodup_cons, List.mem_cons] at hnd hmem
    rcases hmem with hEq | hl_mem
    · injection hEq with ha hb; subst ha hb
      left
      have hsm := LTree.wf_span_mem hwfl hspl
      exact ⟨k, by simp, huk, hv, hI₃,
        fun hgt => List.mem_cons_of_mem _ (hsm.1 hgt), hsm.2⟩
    · have hne : ¬ (u = a ∧ v = b) := by rintro ⟨rfl, rfl⟩; exact hnd.1 hl_mem
      have ih := LTree.findInt_of_wf hwfl hnd.2 a b hl_mem
      simp only [LTree.findInt, hne, ↓reduceIte]
      rcases ih with ⟨k', hf, h1, h2, h3, h4, h5⟩ | ⟨m', hf, h1, h2, h3, h4, h5, h6⟩
      · left; exact ⟨k', hf, h1, h2, h3, fun hgt => List.mem_cons_of_mem _ (h4 hgt), h5⟩
      · right; exact ⟨m', hf, h1, h2, fun hgt => List.mem_cons_of_mem _ (h3 hgt), h4,
          fun hgt => List.mem_cons_of_mem _ (h5 hgt), h6⟩
  | .concat u v l r, ⟨m, hum, hmv, hspl, hspr, hwfl, hwfr⟩, hnd, a, b, hmem => by
    simp only [LTree.intSpans, List.nodup_cons, List.mem_append, List.nodup_append,
      List.mem_cons] at hnd hmem
    obtain ⟨hnot, hndl, hndr, hdisj⟩ := hnd
    rcases hmem with hEq | hl_mem | hr_mem
    · injection hEq with ha hb; subst ha hb
      right
      have hsml := LTree.wf_span_mem hwfl hspl
      have hsmr := LTree.wf_span_mem hwfr hspr
      exact ⟨m, by simp [hspl], hum, hmv,
        fun hgt => List.mem_cons_of_mem _ (List.mem_append_left _ (hsml.1 hgt)),
        fun h1 => List.mem_append_left _ (hsml.2 h1),
        fun hgt => List.mem_cons_of_mem _ (List.mem_append_right _ (hsmr.1 hgt)),
        fun h1 => List.mem_append_right _ (hsmr.2 h1)⟩
    · have hne : ¬ (u = a ∧ v = b) := fun ⟨h1, h2⟩ => hnot (Or.inl (by rwa [h1, h2]))
      have ih := LTree.findInt_of_wf hwfl hndl a b hl_mem
      simp only [LTree.findInt, hne, ↓reduceIte]
      rcases ih with ⟨k', hf, h1, h2, h3, h4, h5⟩ | ⟨m', hf, h1, h2, h3, h4, h5, h6⟩
      · left; rw [hf]
        exact ⟨k', rfl, h1, h2, h3,
          fun hgt => List.mem_cons_of_mem _ (List.mem_append_left _ (h4 hgt)),
          fun h1' => List.mem_append_left _ (h5 h1')⟩
      · right; rw [hf]
        exact ⟨m', rfl, h1, h2,
          fun hgt => List.mem_cons_of_mem _ (List.mem_append_left _ (h3 hgt)),
          fun h1' => List.mem_append_left _ (h4 h1'),
          fun hgt => List.mem_cons_of_mem _ (List.mem_append_left _ (h5 hgt)),
          fun h1' => List.mem_append_left _ (h6 h1')⟩
    · have hne : ¬ (u = a ∧ v = b) := fun ⟨h1, h2⟩ => hnot (Or.inr (by rwa [h1, h2]))
      have hnotl : (a, b) ∉ l.intSpans := fun hl => hdisj _ hl _ hr_mem rfl
      have hfl_none : l.findInt a b = none := LTree.findInt_none_of_not_mem hwfl (a, b) hnotl
      have ih := LTree.findInt_of_wf hwfr hndr a b hr_mem
      simp only [LTree.findInt, hne, ↓reduceIte, hfl_none, Option.none_or]
      rcases ih with ⟨k', hf, h1, h2, h3, h4, h5⟩ | ⟨m', hf, h1, h2, h3, h4, h5, h6⟩
      · left; exact ⟨k', hf, h1, h2, h3,
          fun hgt => List.mem_cons_of_mem _ (List.mem_append_right _ (h4 hgt)),
          fun h1' => List.mem_append_right _ (h5 h1')⟩
      · right; exact ⟨m', hf, h1, h2,
          fun hgt => List.mem_cons_of_mem _ (List.mem_append_right _ (h3 hgt)),
          fun h1' => List.mem_append_right _ (h4 h1'),
          fun hgt => List.mem_cons_of_mem _ (List.mem_append_right _ (h5 hgt)),
          fun h1' => List.mem_append_right _ (h6 h1')⟩

/-- Any two internal spans of a well-formed `LTree` are non-crossing (laminar). -/
theorem LTree.wf_intSpans_nonCrossing {I₃ : Finset (ℕ × ℕ)} :
    ∀ {t : LTree}, t.WF I₃ → ∀ p₁ ∈ t.intSpans, ∀ p₂ ∈ t.intSpans,
      ParseTree.NonCrossing p₁.1 p₁.2 p₂.1 p₂.2
  | .leaf _, _, _, hm, _, _ => by simp at hm
  | .rep u v l k, ⟨h1, h2, _, hsp, hwl⟩, p₁, hp₁, p₂, hp₂ => by
    simp only [LTree.intSpans, List.mem_cons] at hp₁ hp₂
    rcases hp₁ with rfl | h1' <;> rcases hp₂ with rfl | h2'
    · rw [ParseTree.nonCrossing_iff]; omega
    · have := LTree.wf_intSpans_bounds hwl p₂ h2'; rw [hsp] at this
      rw [ParseTree.nonCrossing_iff]; omega
    · have := LTree.wf_intSpans_bounds hwl p₁ h1'; rw [hsp] at this
      rw [ParseTree.nonCrossing_iff]; omega
    · exact LTree.wf_intSpans_nonCrossing hwl p₁ h1' p₂ h2'
  | .concat u v l r, ⟨m, h1, h2, hspl, hspr, hwl, hwr⟩, p₁, hp₁, p₂, hp₂ => by
    simp only [LTree.intSpans, List.mem_cons, List.mem_append] at hp₁ hp₂
    rcases hp₁ with rfl | hl₁ | hr₁ <;> rcases hp₂ with rfl | hl₂ | hr₂
    · rw [ParseTree.nonCrossing_iff]; omega
    · have := LTree.wf_intSpans_bounds hwl p₂ hl₂; rw [hspl] at this
      rw [ParseTree.nonCrossing_iff]; omega
    · have := LTree.wf_intSpans_bounds hwr p₂ hr₂; rw [hspr] at this
      rw [ParseTree.nonCrossing_iff]; omega
    · have := LTree.wf_intSpans_bounds hwl p₁ hl₁; rw [hspl] at this
      rw [ParseTree.nonCrossing_iff]; omega
    · exact LTree.wf_intSpans_nonCrossing hwl p₁ hl₁ p₂ hl₂
    · have b1 := LTree.wf_intSpans_bounds hwl p₁ hl₁; rw [hspl] at b1
      have b2 := LTree.wf_intSpans_bounds hwr p₂ hr₂; rw [hspr] at b2
      rw [ParseTree.nonCrossing_iff]; omega
    · have := LTree.wf_intSpans_bounds hwr p₁ hr₁; rw [hspr] at this
      rw [ParseTree.nonCrossing_iff]; omega
    · have b1 := LTree.wf_intSpans_bounds hwr p₁ hr₁; rw [hspr] at b1
      have b2 := LTree.wf_intSpans_bounds hwl p₂ hl₂; rw [hspl] at b2
      rw [ParseTree.nonCrossing_iff]; omega
    · exact LTree.wf_intSpans_nonCrossing hwr p₁ hr₁ p₂ hr₂

/-- Maximum factor depth `max_{a ≤ t < b} S.depth t`. -/
def maxDepth {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) (a b : ℕ) : ℕ :=
  ((List.range b).filter (fun t => decide (a ≤ t ∧ t < F.length))).foldl
    (fun acc t => if ht : t < F.length then max acc (S.depth ⟨t, ht⟩) else acc) 0

theorem maxDepth_ge {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) {a b : ℕ} {t : Fin F.length}
    (ha : a ≤ t.1) (hb : t.1 < b) : S.depth t ≤ maxDepth S a b := by
  have hgen : ∀ (l : List ℕ) (init : ℕ),
      init ≤ l.foldl (fun acc i => if hi : i < F.length then max acc (S.depth ⟨i, hi⟩) else acc)
        init ∧
      (∀ i ∈ l, ∀ hi : i < F.length, S.depth ⟨i, hi⟩ ≤
        l.foldl (fun acc j => if hj : j < F.length then max acc (S.depth ⟨j, hj⟩) else acc)
          init) := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons]
      have ⟨h1, h2⟩ := ih (if hx : x < F.length then max init (S.depth ⟨x, hx⟩) else init)
      constructor
      · split_ifs at h1 ⊢ with hx
        · exact le_trans (le_max_left _ _) h1
        · exact h1
      · intro i hi hilt
        simp only [List.mem_cons] at hi
        rcases hi with rfl | hxs
        · simp only [hilt, ↓reduceDIte] at h1 ⊢
          exact le_trans (le_max_right _ _) h1
        · exact h2 i hxs hilt
  exact (hgen _ 0).2 t.1 (by simp [ha, hb, t.2]) t.2

theorem maxDepth_lt {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) {a b d : ℕ} (hd : 0 < d)
    (hlt : ∀ t : Fin F.length, a ≤ t.1 → t.1 < b → S.depth t < d) :
    maxDepth S a b < d := by
  have hgen : ∀ (l : List ℕ) (init : ℕ), init < d →
      (∀ i ∈ l, ∀ hi : i < F.length, S.depth ⟨i, hi⟩ < d) →
      l.foldl (fun acc i => if hi : i < F.length then max acc (S.depth ⟨i, hi⟩) else acc)
        init < d := by
    intro l
    induction l with
    | nil => intro init hi _; exact hi
    | cons x xs ih =>
      intro init hi hall
      simp only [List.foldl_cons]
      apply ih
      · split_ifs with hx
        · exact max_lt hi (hall x List.mem_cons_self hx)
        · exact hi
      · intro i hm hilt; exact hall i (List.mem_cons_of_mem _ hm) hilt
  apply hgen _ 0 hd
  intro i hi hilt
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hi
  exact hlt ⟨i, hilt⟩ hi.2.1 hi.1

theorem maxDepth_mono {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) {a₁ b₁ a₂ b₂ : ℕ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    maxDepth S a₁ b₁ ≤ maxDepth S a₂ b₂ := by
  by_cases h0 : maxDepth S a₁ b₁ = 0
  · omega
  · have hlt : maxDepth S a₁ b₁ < maxDepth S a₂ b₂ + 1 :=
      maxDepth_lt S (by omega) fun t h1 h2 =>
        Nat.lt_succ_of_le (maxDepth_ge S (by omega) (by omega))
    omega

theorem maxDepth_singleton {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) (k : Fin F.length) :
    maxDepth S k.1 (k.1 + 1) = S.depth k := by
  apply le_antisymm
  · have hlt := maxDepth_lt S (d := S.depth k + 1) (by omega) (a := k.1) (b := k.1 + 1)
      fun t h1 h2 => by
        have : t = k := Fin.ext (by omega)
        subst this; omega
    omega
  · exact maxDepth_ge S le_rfl (Nat.lt_succ_self _)

/-- Canonical nonterminal identifiers created in the `⇐` construction of Lemma 4. -/
inductive NTId (α : Type*) : Type _
  /-- Shared atomic nonterminal for symbol `a`. -/
  | atom (a : α)
  /-- Unary truncation nonterminal for Type-C leaf `k`. -/
  | trunc (k : ℕ)
  /-- Binary concatenation or repetition nonterminal for internal laminar span `[a, b)`. -/
  | internal (a b : ℕ)
  deriving DecidableEq

/-- Resolve any valid leaf-index span `(a, b)` (with `b = a + 1` not Type-B) to a created
nonterminal identifier, following Type-A single-factor chains strictly to the left. -/
def resolveSpan {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) (a b : ℕ) : NTId α :=
  if a + 1 < b then
    .internal a b
  else if ha : a < F.length then
    if h1 : F[a].length = 1 then
      .atom (F[a][0]'(by omega))
    else
      match S.ref ⟨a, ha⟩ with
      | .typeC _ _ _ => .trunc a
      | .typeA i j =>
          if i < j then .internal i (j + 1)
          else if hi : i < a then resolveSpan S i (i + 1)
          else .internal 0 F.length
      | .typeB _ _ => .internal 0 F.length
  else .internal 0 F.length
termination_by a

theorem resolveSpan_gt {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) {a b : ℕ} (h : a + 1 < b) :
    resolveSpan S a b = .internal a b := by
  rw [resolveSpan]; simp only [h, ↓reduceIte]

theorem resolveSpan_atom {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) {a : ℕ} (ha : a < F.length) (h1 : F[a].length = 1) :
    resolveSpan S a (a + 1) = .atom (F[a][0]'(by omega)) := by
  rw [resolveSpan]; simp [ha, h1]

theorem resolveSpan_trunc {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) {a : ℕ} (ha : a < F.length) (hne : F[a].length ≠ 1)
    {i j c : ℕ} (hr : S.ref ⟨a, ha⟩ = .typeC i j c) :
    resolveSpan S a (a + 1) = .trunc a := by
  rw [resolveSpan]; simp [ha, hne, hr]

theorem resolveSpan_typeA_lt {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) {a : ℕ} (ha : a < F.length) (hne : F[a].length ≠ 1)
    {i j : ℕ} (hr : S.ref ⟨a, ha⟩ = .typeA i j) (hij : i < j) :
    resolveSpan S a (a + 1) = .internal i (j + 1) := by
  rw [resolveSpan]; simp [ha, hne, hr, hij]

theorem resolveSpan_typeA_eq {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) {a : ℕ} (ha : a < F.length) (hne : F[a].length ≠ 1)
    {i : ℕ} (hr : S.ref ⟨a, ha⟩ = .typeA i i) (hi : i < a) :
    resolveSpan S a (a + 1) = resolveSpan S i (i + 1) := by
  rw [resolveSpan]; simp [ha, hne, hr, hi]

/-- Topological sort key `maxDepth * (h + 1) + spanLen` guaranteeing strict acyclicity. -/
@[expose] def ntKey {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) : NTId α → ℕ
  | .atom _ => 0
  | .trunc k =>
      if hk : k < F.length then S.depth ⟨k, hk⟩ * (F.length + 1) + 1 else 0
  | .internal a b => maxDepth S a b * (F.length + 1) + (b - a)

@[simp] theorem ntKey_atom {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) (a : α) : ntKey S (.atom a) = 0 := rfl
@[simp] theorem ntKey_trunc {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) (k : ℕ) :
    ntKey S (.trunc k) =
      if hk : k < F.length then S.depth ⟨k, hk⟩ * (F.length + 1) + 1 else 0 := rfl
@[simp] theorem ntKey_internal {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) (a b : ℕ) :
    ntKey S (.internal a b) = maxDepth S a b * (F.length + 1) + (b - a) := rfl

/-- Rightmost leaf boundary of a non-atomic `NTId`. -/
@[expose] def ntEnd : NTId α → ℕ
  | .atom _ => 0
  | .trunc k => k + 1
  | .internal _ b => b

@[simp] theorem ntEnd_atom (a : α) : ntEnd (.atom a) = 0 := rfl
@[simp] theorem ntEnd_trunc (k : ℕ) : ntEnd (.trunc k : NTId α) = k + 1 := rfl
@[simp] theorem ntEnd_internal (a b : ℕ) : ntEnd (.internal a b : NTId α) = b := rfl

/-- Expected expanded string of a created `NTId`. -/
@[expose] def ntExpected (T : List α) (F : List (List α)) : NTId α → List α
  | .atom a => [a]
  | .trunc k => slice T (factorStarts F k) (factorStarts F (k + 1))
  | .internal a b => slice T (factorStarts F a) (factorStarts F b)

@[simp] theorem ntExpected_atom (T : List α) (F : List (List α)) (a : α) :
    ntExpected T F (.atom a) = [a] := rfl
@[simp] theorem ntExpected_trunc (T : List α) (F : List (List α)) (k : ℕ) :
    ntExpected T F (.trunc k) = slice T (factorStarts F k) (factorStarts F (k + 1)) := rfl
@[simp] theorem ntExpected_internal (T : List α) (F : List (List α)) (a b : ℕ) :
    ntExpected T F (.internal a b) = slice T (factorStarts F a) (factorStarts F b) := rfl

theorem idxOf_getElem_nodup {β : Type*} [DecidableEq β] {L : List β}
    (hnd : L.Nodup) (i : ℕ) (hi : i < L.length) : L.idxOf L[i] = i := by
  have hlt : L.idxOf L[i] < L.length := List.idxOf_lt_length_iff.mpr (List.getElem_mem hi)
  exact (hnd.getElem_inj_iff (i := L.idxOf L[i]) (j := i) (hi := hlt) (hj := hi)).mp
    (List.getElem_idxOf hlt)

/-- Every character occurring in `T` occurs as a length-1 factor in any valid reference structure
(by taking a factor containing `c` of minimum reference depth `D_k`). -/
theorem exists_len_one_factor_of_mem {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) {c : α} (hc : c ∈ T) :
    ∃ k : Fin F.length, F[k.1] = [c] := by
  have hfac := (isFactorization_iff T F).mp S.isFac
  have hmemF : ∃ k : Fin F.length, c ∈ F[k.1] := by
    rw [← hfac.1, List.mem_flatten] at hc
    obtain ⟨w, hw, hcw⟩ := hc
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
    exact ⟨⟨k, hk⟩, hcw⟩
  suffices ∀ d (k : Fin F.length), S.depth k = d → c ∈ F[k.1] →
      ∃ k' : Fin F.length, F[k'.1] = [c] by
    obtain ⟨k, hk⟩ := hmemF
    exact this (S.depth k) k rfl hk
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro k hdk hck
    have hne : F[k.1] ≠ [] := hfac.2.2 _ (List.getElem_mem k.2)
    have hpos : 0 < F[k.1].length := List.length_pos_iff.mpr hne
    by_cases h1 : F[k.1].length = 1
    · refine ⟨k, ?_⟩
      cases hfk : F[k.1] with
      | nil => exact False.elim (hne hfk)
      | cons a tl =>
        rw [hfk] at h1 hck
        have htl : tl = [] := List.eq_nil_of_length_eq_zero (by simpa using h1)
        subst htl
        simp only [List.mem_singleton] at hck
        subst hck; rfl
    · have hgt : 1 < F[k.1].length := by omega
      have hv := S.ref_valid k hgt
      have hslice_mem : ∀ i j, i ≤ j → j < F.length →
          c ∈ slice T (factorStarts F i) (factorStarts F (j + 1)) →
          ∃ t : Fin F.length, i ≤ t.1 ∧ t.1 ≤ j ∧ c ∈ F[t.1] := by
        intro i j hij hj hcm
        rw [slice_factorStarts_eq S.isFac (by omega), List.mem_flatten] at hcm
        obtain ⟨w, hw, hcw⟩ := hcm
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hw
        simp only [List.length_take, List.length_drop] at hidx
        have hlt : i + idx < F.length := by omega
        refine ⟨⟨i + idx, hlt⟩, by dsimp; omega, by dsimp; omega, ?_⟩
        simpa [List.getElem_take, List.getElem_drop] using hcw
      cases hr : S.ref k with
      | typeA i j =>
        rw [hr] at hv
        rw [hv.2.2] at hck
        obtain ⟨t, ht1, ht2, hct⟩ := hslice_mem i j hv.1 (by omega) hck
        have hdlt : S.depth t < d := by
          rw [← hdk]; exact S.depth_gt k hgt t (by simp [hr]; omega)
            (by simp [hr]; omega)
        exact ih (S.depth t) hdlt t rfl hct
      | typeB i r =>
        rw [hr] at hv
        rw [hv.2.2.2] at hck
        have hcm := (mem_repeatStr.mp hck).2
        have hsub : k.1 - 1 + 1 = k.1 := by omega
        rw [← hsub] at hcm
        obtain ⟨t, ht1, ht2, hct⟩ := hslice_mem i (k.1 - 1) hv.2.1 (by omega) hcm
        have hdlt : S.depth t < d := by
          rw [← hdk]; exact S.depth_gt k hgt t (by simp [hr]; omega)
            (by simp [hr]; omega)
        exact ih (S.depth t) hdlt t rfl hct
      | typeC i j b =>
        rw [hr] at hv
        rw [hv.2.2.2.2] at hck
        have hcm := mem_of_mem_slice hck
        obtain ⟨t, ht1, ht2, hct⟩ := hslice_mem i j hv.1 hv.2.1 hcm
        have hdlt : S.depth t < d := by
          rw [← hdk]; exact S.depth_gt k hgt t (by simp [hr]; omega)
            (by simp [hr]; omega)
        exact ih (S.depth t) hdlt t rfl hct

/-! ### Backward Construction Data and Specifications -/

/-- Factor interval list contributed by factor `k` in the `⇐` construction of Lemma 4. -/
def backFactorIntList {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) (k : Fin F.length) : List (ℕ × ℕ) :=
  if 1 < F[k.1].length then
    match S.ref k with
    | .typeA i j => [(i, j + 1)]
    | .typeB i _ => [(i, k.1), (i, k.1 + 1)]
    | .typeC i j _ => [(i, j + 1)]
  else []

/-- Finite set of leaf-index intervals `I_idx` from a valid reference structure. -/
def backIIdx {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) : Finset (ℕ × ℕ) :=
  Finset.univ.biUnion fun k : Fin F.length => (backFactorIntList S k).toFinset

/-- Finite set of Type-B repetition intervals `I₃`. -/
def backI₃ {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) : Finset (ℕ × ℕ) :=
  Finset.univ.biUnion fun k : Fin F.length =>
    if 1 < F[k.1].length then
      match S.ref k with
      | .typeB i _ => {(i, k.1 + 1)}
      | _ => ∅
    else ∅

/-- Augmented laminar interval set `I_idx ∪ {(0, h)} ∪ {(k, k+1)}`. -/
def backSAll {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) : Finset (ℕ × ℕ) :=
  backIIdx S ∪ {(0, F.length)} ∪ (Finset.range F.length).image (fun k => (k, k + 1))

/-- Root laminar binary tree built for `[0, F.length)`. -/
def backRootTree {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) : LTree :=
  buildLTree (backSAll S) (backI₃ S) 0 F.length

/-- Deduplicated atomic nonterminal identifiers for `T`. -/
def backAtomNTs [DecidableEq α] (T : List α) : List (NTId α) :=
  T.dedup.map .atom

/-- Deduplicated truncation nonterminal identifiers for Type-C factors of `S`. -/
def backTruncNTs {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) : List (NTId α) :=
  ((List.range F.length).filter (fun k =>
    if hk : k < F.length then decide (1 < F[k].length) && (S.ref ⟨k, hk⟩).isTypeC else false)).map
    .trunc

/-- Deduplicated internal nonterminal identifiers for `backRootTree S`. -/
def backIntNTs {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) : List (NTId α) :=
  (backRootTree S).intSpans.map (fun p => .internal p.1 p.2)

/-- Unsorted deduplicated list of all nonterminals created in the `⇐` construction. -/
def backRawNTs [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) : List (NTId α) :=
  backAtomNTs T ++ backTruncNTs S ++ backIntNTs S

/-- Topologically sorted list of created nonterminals (ordered by `ntKey S`). -/
def backOrderedNTs [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) : List (NTId α) :=
  let raw := backRawNTs S
  let maxKey := (raw.map (ntKey S)).foldl max 0 + 1
  (List.range maxKey).flatMap (fun r => raw.filter (fun u => decide (ntKey S u = r)))

theorem backT_pos {T : List α} {F : List (List α)} (S : ValidReferenceStructure T F) :
    0 < T.length := by
  have hfac := (isFactorization_iff T F).mp S.isFac
  apply List.length_pos_iff.mpr
  intro hT
  cases hF : F with
  | nil => exact hfac.2.1 hF
  | cons w ws =>
    have hf1 := hfac.1
    rw [hF, hT] at hf1
    simp only [List.flatten_cons, List.append_eq_nil_iff] at hf1
    exact hfac.2.2 w (by rw [hF]; exact List.mem_cons_self) hf1.1

/-- Production rule table of the constructed internal collage system. -/
def backRule [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) : Fin (backOrderedNTs S).length → CollageRule α := fun idx =>
  let L := backOrderedNTs S
  match L[idx.1] with
  | .atom a => .atomic a
  | .trunc k =>
      if hk : k < F.length then
        match S.ref ⟨k, hk⟩ with
        | .typeC i j b => .trunc (L.idxOf (resolveSpan S i (j + 1))) b (b + F[k].length)
        | _ => .atomic (T[0]'(backT_pos S))
      else .atomic (T[0]'(backT_pos S))
  | .internal a b =>
      match (backRootTree S).findInt a b with
      | some (Sum.inl k) =>
          if hk : k < F.length then
            match S.ref ⟨k, hk⟩ with
            | .typeB _ r => .rep (L.idxOf (resolveSpan S a k)) r
            | _ => .concat 0 0
          else .concat 0 0
      | some (Sum.inr m) =>
          .concat (L.idxOf (resolveSpan S a m)) (L.idxOf (resolveSpan S m b))
      | none => .concat 0 0

theorem backRule_atom [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) {idx : Fin (backOrderedNTs S).length} {a : α}
    (hu : (backOrderedNTs S)[idx.1] = .atom a) :
    backRule S idx = .atomic a := by
  unfold backRule; dsimp only; rw [hu]

theorem backRule_trunc [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) {idx : Fin (backOrderedNTs S).length}
    {k i j b : ℕ} (hk : k < F.length) (hu : (backOrderedNTs S)[idx.1] = .trunc k)
    (hr : S.ref ⟨k, hk⟩ = .typeC i j b) :
    backRule S idx =
      .trunc ((backOrderedNTs S).idxOf (resolveSpan S i (j + 1))) b (b + F[k].length) := by
  unfold backRule; dsimp only; rw [hu]; simp only [hk, ↓reduceDIte, hr]

theorem backRule_rep [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) {idx : Fin (backOrderedNTs S).length}
    {a b k i r : ℕ} (hk : k < F.length) (hu : (backOrderedNTs S)[idx.1] = .internal a b)
    (hfi : (backRootTree S).findInt a b = some (Sum.inl k))
    (hr : S.ref ⟨k, hk⟩ = .typeB i r) :
    backRule S idx = .rep ((backOrderedNTs S).idxOf (resolveSpan S a k)) r := by
  unfold backRule; dsimp only; rw [hu]; dsimp only; rw [hfi]; simp only [hk, ↓reduceDIte, hr]

theorem backRule_concat [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) {idx : Fin (backOrderedNTs S).length}
    {a b m : ℕ} (hu : (backOrderedNTs S)[idx.1] = .internal a b)
    (hfi : (backRootTree S).findInt a b = some (Sum.inr m)) :
    backRule S idx =
      .concat ((backOrderedNTs S).idxOf (resolveSpan S a m))
        ((backOrderedNTs S).idxOf (resolveSpan S m b)) := by
  unfold backRule; dsimp only; rw [hu]; dsimp only; rw [hfi]

theorem mem_backIIdx_iff {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) (a b : ℕ) :
    (a, b) ∈ backIIdx S ↔ refLeafIntervals F S.ref a b := by
  simp only [backIIdx, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset,
    refLeafIntervals_iff]
  constructor
  · rintro ⟨k, hk⟩
    dsimp only [backFactorIntList] at hk
    split_ifs at hk with hlen
    · refine ⟨k, hlen, ?_⟩
      cases hr : S.ref k <;> rw [hr] at hk <;> simpa using hk
    · simp at hk
  · rintro ⟨k, hlen, hm⟩
    refine ⟨k, ?_⟩
    dsimp only [backFactorIntList]
    simp only [hlen, ↓reduceIte]
    cases hr : S.ref k <;> rw [hr] at hm <;> simpa using hm

theorem mem_backI₃_iff {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) (a b : ℕ) :
    (a, b) ∈ backI₃ S ↔
      ∃ k : Fin F.length, 1 < F[k.1].length ∧ ∃ r, S.ref k = .typeB a r ∧ b = k.1 + 1 := by
  simp only [backI₃, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk⟩
    split_ifs at hk with hlen
    · cases hr : S.ref k with
      | typeB i r =>
        rw [hr] at hk; simp only [Finset.mem_singleton, Prod.mk.injEq] at hk
        exact ⟨k, hlen, r, by rw [hr, hk.1], hk.2⟩
      | typeA _ _ => rw [hr] at hk; simp at hk
      | typeC _ _ _ => rw [hr] at hk; simp at hk
    · simp at hk
  · rintro ⟨k, hlen, r, hr, rfl⟩
    refine ⟨k, ?_⟩; simp only [hlen, ↓reduceIte, hr, Finset.mem_singleton]

theorem backRootTree_spec {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) :
    let t := backRootTree S
    t.span = (0, F.length) ∧
    t.WF (backI₃ S) ∧
    t.intSpans.Nodup ∧
    t.intSpans.length = F.length - 1 ∧
    (∀ p ∈ t.intSpans, 0 ≤ p.1 ∧ p.1 + 1 < p.2 ∧ p.2 ≤ F.length) ∧
    (∀ k ∈ t.leafIndices, 0 ≤ k ∧ k < F.length ∧ ∀ a', (a', k + 1) ∉ backI₃ S) ∧
    (∀ p ∈ backSAll S, 0 ≤ p.1 → p.2 ≤ F.length → p.1 + 1 < p.2 → p ∈ t.intSpans) ∧
    (∀ k, 0 ≤ k → k < F.length → (∀ a', (a', k + 1) ∉ backI₃ S) → k ∈ t.leafIndices) := by
  have hfac := (isFactorization_iff T F).mp S.isFac
  have hh_pos : 0 < F.length := List.length_pos_iff.mpr hfac.2.1
  have hS_bounds : ∀ p ∈ backSAll S, p.1 < p.2 ∧ p.2 ≤ F.length := by
    intro p hp
    simp only [backSAll, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_range] at hp
    rcases hp with (hI | rfl) | ⟨k, hk, rfl⟩
    · exact S.leafInterval_bounds ((mem_backIIdx_iff S p.1 p.2).mp hI)
    · exact ⟨hh_pos, le_rfl⟩
    · omega
  have hS_laminar : ∀ p₁ ∈ backSAll S, ∀ p₂ ∈ backSAll S,
      ParseTree.NonCrossing p₁.1 p₁.2 p₂.1 p₂.2 := by
    intro p₁ hp₁ p₂ hp₂
    have hb₁ := hS_bounds p₁ hp₁
    have hb₂ := hS_bounds p₂ hp₂
    simp only [backSAll, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_range] at hp₁ hp₂
    rcases hp₁ with (h1 | rfl) | ⟨_, _, rfl⟩
    · rcases hp₂ with (h2 | rfl) | ⟨_, _, rfl⟩
      · exact S.laminar_leaf ((mem_backIIdx_iff S p₁.1 p₁.2).mp h1)
          ((mem_backIIdx_iff S p₂.1 p₂.2).mp h2)
      · rw [ParseTree.nonCrossing_iff]; omega
      · rw [ParseTree.nonCrossing_iff]; omega
    · rw [ParseTree.nonCrossing_iff]; omega
    · rw [ParseTree.nonCrossing_iff]; omega
  have hsing : ∀ k < F.length, (k, k + 1) ∈ backSAll S := by
    intro k hk; simp only [backSAll, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    right; exact ⟨k, hk, rfl⟩
  have hI₃_sub : ∀ p ∈ backI₃ S, p ∈ backSAll S ∧ p.1 + 1 < p.2 ∧ (p.1, p.2 - 1) ∈ backSAll S := by
    intro p hp
    obtain ⟨k, hlen, r, hr, hpb⟩ := (mem_backI₃_iff S p.1 p.2).mp hp
    have hv := S.ref_valid k hlen; rw [hr] at hv
    have hp1 : p ∈ backIIdx S := (mem_backIIdx_iff S p.1 p.2).mpr
      ((refLeafIntervals_iff _ _ _ _).mpr ⟨k, hlen, by rw [hr]; right; exact ⟨rfl, hpb⟩⟩)
    have hp2 : (p.1, p.2 - 1) ∈ backIIdx S := (mem_backIIdx_iff S p.1 (p.2 - 1)).mpr
      ((refLeafIntervals_iff _ _ _ _).mpr ⟨k, hlen, by rw [hr]; left; exact ⟨rfl, by omega⟩⟩)
    refine ⟨by simp [backSAll, hp1], by omega, by simp [backSAll, hp2]⟩
  have hcomp0 : IntervalCompat (backSAll S) (backI₃ S) 0 F.length :=
    (intervalCompat_iff _ _ _ _).mpr
      ⟨hh_pos, fun p hp => by have := hS_bounds p hp; rw [ParseTree.nonCrossing_iff]; omega,
       fun _ _ _ _ _ => Nat.zero_le _⟩
  simpa only [backRootTree, Nat.sub_zero] using
    buildLTree_spec (backSAll S) (backI₃ S) F.length hS_laminar hsing hI₃_sub
      F.length 0 F.length rfl le_rfl hcomp0

theorem not_mem_backI₃_iff {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) (k : Fin F.length) :
    (∀ a', (a', k.1 + 1) ∉ backI₃ S) ↔ ¬ (1 < F[k.1].length ∧ (S.ref k).isTypeB = true) := by
  constructor
  · rintro hno ⟨hlen, hB⟩
    cases hr : S.ref k with
    | typeB i r => exact hno i ((mem_backI₃_iff S i (k.1 + 1)).mpr ⟨k, hlen, r, hr, rfl⟩)
    | typeA _ _ => rw [hr] at hB; simp at hB
    | typeC _ _ _ => rw [hr] at hB; simp at hB
  · intro hnot a' ha'
    obtain ⟨k', hlen', r, hr', heq⟩ := (mem_backI₃_iff S a' (k.1 + 1)).mp ha'
    have hk_eq : k' = k := Fin.ext (by omega)
    subst hk_eq
    exact hnot ⟨hlen', by simp [hr']⟩

theorem backAtomNTs_nodup [DecidableEq α] (T : List α) : (backAtomNTs T).Nodup :=
  (List.nodup_dedup T).map (fun _ _ h => by injection h)

theorem backTruncNTs_nodup {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) : (backTruncNTs S).Nodup :=
  (List.nodup_range.filter _).map (fun _ _ h => by injection h)

theorem mem_backSAll_of_mem_backIIdx {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) {p : ℕ × ℕ} (hp : p ∈ backIIdx S) :
    p ∈ backSAll S := by
  simp [backSAll, hp]

theorem zero_len_mem_backSAll {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) : (0, F.length) ∈ backSAll S := by
  simp [backSAll]

theorem mem_backAtomNTs_iff [DecidableEq α] (T : List α) (u : NTId α) :
    u ∈ backAtomNTs T ↔ ∃ c ∈ T, u = .atom c := by
  simp only [backAtomNTs, List.mem_map, List.mem_dedup]
  exact ⟨fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩, fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩⟩

theorem mem_backTruncNTs_iff {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) (u : NTId α) :
    u ∈ backTruncNTs S ↔
      ∃ k, ∃ hk : k < F.length, 1 < F[k].length ∧ (S.ref ⟨k, hk⟩).isTypeC = true ∧
        u = .trunc k := by
  simp only [backTruncNTs, List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨k, ⟨hk, hcond⟩, rfl⟩
    simp only [hk, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact ⟨k, hk, hcond.1, hcond.2, rfl⟩
  · rintro ⟨k, hk, h1, h2, rfl⟩
    exact ⟨k, ⟨hk, by simp [hk, h1, h2]⟩, rfl⟩

theorem backOrderedNTs_spec [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) :
    (∀ a, NTId.atom a ∈ backRawNTs S ↔ a ∈ T) ∧
    (∀ k, NTId.trunc k ∈ backRawNTs S ↔
      ∃ hk : k < F.length, 1 < F[k].length ∧ (S.ref ⟨k, hk⟩).isTypeC = true) ∧
    (∀ a b, NTId.internal a b ∈ backRawNTs S ↔ (a, b) ∈ (backRootTree S).intSpans) ∧
    (backAtomNTs T).length = T.toFinset.card ∧
    (backTruncNTs S).length = S.numTypeC ∧
    (backOrderedNTs S).length = F.length + S.numTypeC + T.toFinset.card - 1 ∧
    (backOrderedNTs S).Nodup ∧
    (∀ u, u ∈ backOrderedNTs S ↔ u ∈ backRawNTs S) ∧
    (∀ u v, u ∈ backRawNTs S → v ∈ backRawNTs S →
      (backOrderedNTs S).idxOf u = (backOrderedNTs S).idxOf v → u = v) ∧
    (∀ u v, u ∈ backRawNTs S → v ∈ backRawNTs S →
      ntKey S u < ntKey S v → (backOrderedNTs S).idxOf u < (backOrderedNTs S).idxOf v) := by
  have hfac := (isFactorization_iff T F).mp S.isFac
  have hh_pos : 0 < F.length := List.length_pos_iff.mpr hfac.2.1
  obtain ⟨_, _, hroot_nd, hroot_len, _⟩ := backRootTree_spec S
  have hmem_atom : ∀ a, NTId.atom a ∈ backRawNTs S ↔ a ∈ T := by
    intro a; simp [backRawNTs, backAtomNTs, backTruncNTs, backIntNTs]
  have hmem_trunc : ∀ k, NTId.trunc k ∈ backRawNTs S ↔
      ∃ hk : k < F.length, 1 < F[k].length ∧ (S.ref ⟨k, hk⟩).isTypeC = true := by
    intro k
    simp only [backRawNTs, backAtomNTs, backTruncNTs, backIntNTs, List.mem_append, List.mem_map,
      List.mem_filter, List.mem_range, reduceCtorEq, and_false, exists_false, or_false, false_or,
      NTId.trunc.injEq, exists_eq_right]
    constructor
    · rintro ⟨hk, hcond⟩
      simp only [hk, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨hk, hcond⟩
    · rintro ⟨hk, h1, h2⟩; exact ⟨hk, by simp [hk, h1, h2]⟩
  have hmem_int : ∀ a b, NTId.internal a b ∈ backRawNTs S ↔ (a, b) ∈ (backRootTree S).intSpans := by
    intro a b
    simp only [backRawNTs, backAtomNTs, backTruncNTs, backIntNTs, List.mem_append, List.mem_map,
      reduceCtorEq, and_false, exists_false, false_or, NTId.internal.injEq]
    exact ⟨fun ⟨_, hm, h1, h2⟩ => h1 ▸ h2 ▸ hm, fun hm => ⟨(a, b), hm, rfl, rfl⟩⟩
  have hraw_nd : (backRawNTs S).Nodup := by
    have hnd_i : (backIntNTs S).Nodup :=
      hroot_nd.map (fun p₁ p₂ h => by injection h with h1 h2; exact Prod.ext h1 h2)
    simp only [backRawNTs, List.nodup_append]
    refine ⟨⟨backAtomNTs_nodup T, backTruncNTs_nodup S, fun u hu v hv heq => ?_⟩, hnd_i,
      fun u hu v hv heq => ?_⟩
    · subst heq; simp only [backAtomNTs, backTruncNTs, List.mem_map] at hu hv
      rcases hu with ⟨_, _, rfl⟩; rcases hv with ⟨_, _, hEq⟩; cases hEq
    · subst heq
      simp only [List.mem_append, backAtomNTs, backTruncNTs, backIntNTs, List.mem_map] at hu hv
      rcases hu with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rcases hv with ⟨_, _, hEq⟩ <;> cases hEq
  have ha_len : (backAtomNTs T).length = T.toFinset.card := by
    simp only [backAtomNTs, List.length_map]
    rw [← List.toFinset_card_of_nodup (List.nodup_dedup T)]; congr 1; ext a; simp
  have ht_len : (backTruncNTs S).length = S.numTypeC := by
    rw [S.numTypeC_eq_card]; simp only [backTruncNTs, List.length_map]
    have hnd_f : ((List.range F.length).filter (fun k =>
        if hk : k < F.length then decide (1 < F[k].length) && (S.ref ⟨k, hk⟩).isTypeC
        else false)).Nodup := List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnd_f]
    refine Finset.card_bij (fun k hk => ⟨k, by
        rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hk; exact hk.1⟩) ?_ ?_ ?_
    · intro k hk
      rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; simpa [hk.1] using hk.2
    · intro _ _ _ _ heq; exact congrArg Fin.val heq
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        decide_eq_true_eq] at hk
      refine ⟨k.1, ?_, Fin.ext rfl⟩
      rw [List.mem_toFinset, List.mem_filter, List.mem_range]
      exact ⟨k.2, by simp [hk.1, hk.2]⟩
  have hraw_len : (backRawNTs S).length = F.length + S.numTypeC + T.toFinset.card - 1 := by
    have hi_len : (backIntNTs S).length = F.length - 1 := by simp [backIntNTs, hroot_len]
    simp only [backRawNTs, List.length_append, ha_len, ht_len, hi_len]; omega
  have hkey_lt : ∀ u ∈ backRawNTs S,
      ntKey S u < ((backRawNTs S).map (ntKey S)).foldl max 0 + 1 := by
    intro u hu
    have hmax := (foldl_max_spec ((backRawNTs S).map (ntKey S)) 0).2.2 (ntKey S u)
      (List.mem_map.mpr ⟨u, hu, rfl⟩)
    omega
  have hL_mem : ∀ u, u ∈ backOrderedNTs S ↔ u ∈ backRawNTs S := by
    intro u
    simp only [backOrderedNTs, List.mem_flatMap, List.mem_range, List.mem_filter,
      decide_eq_true_eq]
    exact ⟨fun ⟨_, _, hm, _⟩ => hm, fun hm => ⟨ntKey S u, hkey_lt u hm, hm, rfl⟩⟩
  have hL_nd : (backOrderedNTs S).Nodup := by
    unfold backOrderedNTs; dsimp only
    rw [List.nodup_flatMap]
    refine ⟨fun _ _ => hraw_nd.filter _, ?_⟩
    exact List.Pairwise.imp_of_mem (fun {r₁ r₂} _ _ hne u hu1 hu2 => by
      simp only [List.mem_filter, decide_eq_true_eq] at hu1 hu2
      exact hne (hu1.2.symm.trans hu2.2)) List.nodup_range
  have hL_len : (backOrderedNTs S).length = (backRawNTs S).length := by
    rw [← List.toFinset_card_of_nodup hL_nd, ← List.toFinset_card_of_nodup hraw_nd]
    congr 1; ext u; simp [hL_mem]
  have hL_sort : ∀ i j (hi : i < (backOrderedNTs S).length) (hj : j < (backOrderedNTs S).length),
      i < j → ntKey S (backOrderedNTs S)[i] ≤ ntKey S (backOrderedNTs S)[j] := by
    have hpw : (backOrderedNTs S).Pairwise (fun u v => ntKey S u ≤ ntKey S v) := by
      unfold backOrderedNTs; dsimp only; rw [List.pairwise_flatMap]
      refine ⟨fun _ _ => ?_, ?_⟩
      · refine List.Pairwise.imp_of_mem (fun {u v} hu hv _ => ?_) (hraw_nd.filter _)
        simp only [List.mem_filter, decide_eq_true_eq] at hu hv; omega
      · refine List.Pairwise.imp_of_mem (fun {r₁ r₂} _ _ hlt u hu v hv => ?_)
          List.pairwise_lt_range
        simp only [List.mem_filter, decide_eq_true_eq] at hu hv; omega
    exact fun i j hi hj hij => List.pairwise_iff_getElem.mp hpw i j hi hj hij
  have hidx_inj : ∀ u v, u ∈ backRawNTs S → v ∈ backRawNTs S →
      (backOrderedNTs S).idxOf u = (backOrderedNTs S).idxOf v → u = v := by
    intro u v hu hv heq
    have hiu : (backOrderedNTs S).idxOf u < (backOrderedNTs S).length :=
      List.idxOf_lt_length_iff.mpr ((hL_mem u).mpr hu)
    have hiv : (backOrderedNTs S).idxOf v < (backOrderedNTs S).length :=
      List.idxOf_lt_length_iff.mpr ((hL_mem v).mpr hv)
    rw [← List.getElem_idxOf hiu, ← List.getElem_idxOf hiv]
    exact congrArg (fun k : Fin (backOrderedNTs S).length => (backOrderedNTs S)[k.1]'k.2)
      (Fin.ext (a := ⟨(backOrderedNTs S).idxOf u, hiu⟩)
        (b := ⟨(backOrderedNTs S).idxOf v, hiv⟩) heq)
  have hidx_lt : ∀ u v, u ∈ backRawNTs S → v ∈ backRawNTs S →
      ntKey S u < ntKey S v → (backOrderedNTs S).idxOf u < (backOrderedNTs S).idxOf v := by
    intro u v hu hv hlt
    have hiu : (backOrderedNTs S).idxOf u < (backOrderedNTs S).length :=
      List.idxOf_lt_length_iff.mpr ((hL_mem u).mpr hu)
    have hiv : (backOrderedNTs S).idxOf v < (backOrderedNTs S).length :=
      List.idxOf_lt_length_iff.mpr ((hL_mem v).mpr hv)
    by_contra hge; push Not at hge
    rcases Nat.lt_or_eq_of_le hge with hlt' | heq
    · have := hL_sort _ _ hiv hiu hlt'
      rw [List.getElem_idxOf hiu, List.getElem_idxOf hiv] at this; omega
    · have huv := hidx_inj u v hu hv heq.symm
      subst huv; exact Nat.lt_irrefl _ hlt
  exact ⟨hmem_atom, hmem_trunc, hmem_int, ha_len, ht_len, hL_len.trans hraw_len, hL_nd, hL_mem,
    hidx_inj, hidx_lt⟩

theorem backResolve_spec [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) :
    ∀ a b, a < b → b ≤ F.length →
      (a + 1 < b → (a, b) ∈ (backRootTree S).intSpans) →
      (b = a + 1 → ∀ hk : a < F.length, ¬ (1 < F[a].length ∧ (S.ref ⟨a, hk⟩).isTypeB = true)) →
      let u := resolveSpan S a b
      u ∈ backRawNTs S ∧
      ntExpected T F u = slice T (factorStarts F a) (factorStarts F b) ∧
      ntKey S u ≤ maxDepth S a b * (F.length + 1) + (b - a) ∧
      (b = a + 1 → ∀ (ha : a < F.length), 1 < F[a].length → ∀ (i j : ℕ),
        S.ref ⟨a, ha⟩ = .typeA i j →
        ntKey S u < S.depth ⟨a, ha⟩ * (F.length + 1) + 1 ∧
        (∀ c, u ≠ .atom c) ∧ ntEnd u ≤ a) := by
  have hfac := (isFactorization_iff T F).mp S.isFac
  obtain ⟨_, _, _, _, _, _, hroot_cov_int, _⟩ := backRootTree_spec S
  obtain ⟨hmem_atom, hmem_trunc, hmem_int, _⟩ := backOrderedNTs_spec S
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b hab hb hint_mem hnotB
    by_cases hgt1 : a + 1 < b
    · dsimp only; rw [resolveSpan_gt S hgt1]
      exact ⟨(hmem_int a b).mpr (hint_mem hgt1), rfl, le_rfl, fun hb1 => by omega⟩
    · have hbeq : b = a + 1 := by omega
      subst hbeq
      have ha : a < F.length := by omega
      have hnotB' := hnotB rfl ha
      have hne : F[a] ≠ [] := hfac.2.2 _ (List.getElem_mem ha)
      have hpos : 0 < F[a].length := List.length_pos_iff.mpr hne
      by_cases hlen1 : F[a].length = 1
      · dsimp only; rw [resolveSpan_atom S ha hlen1]
        have hFa_eq : F[a] = [F[a][0]'(by omega)] := by
          apply List.ext_getElem
          · simp [hlen1]
          · intro j _ hj2
            have hj0 : j = 0 := by simpa using hj2
            subst hj0; rfl
        have hc_mem : F[a][0]'(by omega) ∈ T := by
          rw [← hfac.1, List.mem_flatten]
          exact ⟨F[a], List.getElem_mem ha, List.getElem_mem (by omega)⟩
        refine ⟨(hmem_atom _).mpr hc_mem, ?_, by simp, fun _ _ hgt => by omega⟩
        rw [ntExpected, slice_factorStarts_single S.isFac ha, ← hFa_eq]
      · have hlen_gt : 1 < F[a].length := by omega
        have hv := S.ref_valid ⟨a, ha⟩ hlen_gt
        cases hr : S.ref ⟨a, ha⟩ with
        | typeB _ _ => exact False.elim (hnotB' ⟨hlen_gt, by simp [hr]⟩)
        | typeC _ _ _ =>
          dsimp only; rw [resolveSpan_trunc S ha hlen1 hr]
          refine ⟨(hmem_trunc a).mpr ⟨ha, hlen_gt, by simp [hr]⟩, rfl, ?_,
            fun _ _ _ _ _ hr' => by rw [hr] at hr'; cases hr'⟩
          simp only [ntKey, ha, ↓reduceDIte, maxDepth_singleton S ⟨a, ha⟩]; omega
        | typeA i j =>
          rw [hr] at hv; dsimp only at hv
          have hI_mem : (i, j + 1) ∈ backSAll S := by
            have : (i, j + 1) ∈ backIIdx S := (mem_backIIdx_iff S i (j + 1)).mpr
              ((refLeafIntervals_iff _ _ _ _).mpr ⟨⟨a, ha⟩, hlen_gt, by rw [hr]; exact ⟨rfl, rfl⟩⟩)
            simp [backSAll, this]
          have hdp_pos : 0 < S.depth ⟨a, ha⟩ := by
            have := S.depth_gt ⟨a, ha⟩ hlen_gt ⟨i, by omega⟩
              (by simp [hr])
              (by simp only [hr]; exact hv.1)
            omega
          have hmd_lt : maxDepth S i (j + 1) < S.depth ⟨a, ha⟩ :=
            maxDepth_lt S hdp_pos fun t ht1 ht2 =>
              S.depth_gt ⟨a, ha⟩ hlen_gt t (by simp [hr]; omega)
                (by simp [hr]; omega)
          by_cases hij : i < j
          · dsimp only; rw [resolveSpan_typeA_lt S ha hlen1 hr hij]
            have hkey_lt' : ntKey S (.internal i (j + 1)) <
                S.depth ⟨a, ha⟩ * (F.length + 1) + 1 := by
              simp only [ntKey]
              have hmul : (maxDepth S i (j + 1) + 1) * (F.length + 1) ≤
                  S.depth ⟨a, ha⟩ * (F.length + 1) :=
                Nat.mul_le_mul_right (F.length + 1) hmd_lt
              rw [Nat.add_mul, one_mul] at hmul; omega
            refine ⟨(hmem_int i (j + 1)).mpr (hroot_cov_int (i, j + 1) hI_mem
              (Nat.zero_le _) (by omega) (by omega)), ?_, ?_, ?_⟩
            · rw [ntExpected, slice_factorStarts_single S.isFac ha, hv.2.2]
            · rw [maxDepth_singleton S ⟨a, ha⟩]; omega
            · intro _ _ _ _ _ _
              exact ⟨hkey_lt', (fun _ hEq => by cases hEq), by simp; omega⟩
          · have hije : i = j := by omega
            subst hije
            have hi_lt_a : i < a := hv.2.1
            have hnotBi : ∀ hk : i < F.length,
                ¬ (1 < F[i].length ∧ (S.ref ⟨i, hk⟩).isTypeB = true) := by
              rintro hk ⟨hleni, hBi⟩
              exact S.typeB_not_mem_leaf (k := ⟨i, hk⟩) hleni hBi
                ((refLeafIntervals_iff _ _ _ _).mpr
                  ⟨⟨a, ha⟩, hlen_gt, by rw [hr]; exact ⟨rfl, rfl⟩⟩)
            obtain ⟨hm_i, hexp_i, hkey_i, hA_i⟩ :=
              ih i hi_lt_a (i + 1) (Nat.lt_succ_self _) (by omega) (fun _ => by omega)
                (fun _ => hnotBi)
            have hkey_lt' : ntKey S (resolveSpan S i (i + 1)) <
                S.depth ⟨a, ha⟩ * (F.length + 1) + 1 := by
              have hmul : (maxDepth S i (i + 1) + 1) * (F.length + 1) ≤
                  S.depth ⟨a, ha⟩ * (F.length + 1) :=
                Nat.mul_le_mul_right (F.length + 1) hmd_lt
              rw [Nat.add_mul, one_mul] at hmul; omega
            have hFi_eq : F[i]'(by omega) = F[a] := by
              rw [hv.2.2, slice_factorStarts_single S.isFac (by omega)]
            have hnot_atom : ∀ c, resolveSpan S i (i + 1) ≠ .atom c := by
              intro c heq
              have hlen_exp := congrArg List.length hexp_i
              rw [heq, ntExpected, slice_factorStarts_single S.isFac (by omega),
                hFi_eq] at hlen_exp
              simp at hlen_exp; omega
            have hend_le : ntEnd (resolveSpan S i (i + 1)) ≤ a := by
              have hFi_len : 1 < (F[i]'(by omega)).length := by rw [hFi_eq]; exact hlen_gt
              have hne1 : (F[i]'(by omega)).length ≠ 1 := by omega
              have hlti : i < F.length := by omega
              cases hri : S.ref ⟨i, hlti⟩ with
              | typeB _ _ =>
                exact False.elim (hnotBi hlti ⟨hFi_len, by simp [hri]⟩)
              | typeC _ _ _ =>
                rw [resolveSpan_trunc S hlti hne1 hri]; simp; omega
              | typeA i' j' =>
                have := hA_i rfl hlti hFi_len i' j' hri; omega
            dsimp only; rw [resolveSpan_typeA_eq S ha hlen1 hr hi_lt_a]
            refine ⟨hm_i, ?_, ?_, fun _ _ _ _ _ _ => ⟨hkey_lt', hnot_atom, hend_le⟩⟩
            · rw [hexp_i, slice_factorStarts_single S.isFac ha, hv.2.2]
            · rw [maxDepth_singleton S ⟨a, ha⟩]; omega

theorem backSub_lt [DecidableEq α] {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) {a b u v : ℕ}
    (hau : a ≤ u) (huv : u < v) (hvb : v ≤ b) (hb : b ≤ F.length) (hlt : v - u < b - a)
    (hcov : u + 1 < v → (u, v) ∈ (backRootTree S).intSpans)
    (hlf : v = u + 1 → u ∈ (backRootTree S).leafIndices) :
    resolveSpan S u v ∈ backRawNTs S ∧
    ntExpected T F (resolveSpan S u v) = slice T (factorStarts F u) (factorStarts F v) ∧
    ntKey S (resolveSpan S u v) < ntKey S (.internal a b) := by
  obtain ⟨_, _, _, _, _, hroot_lf_b, _, _⟩ := backRootTree_spec S
  have hnotB : v = u + 1 → ∀ hu : u < F.length,
      ¬ (1 < F[u].length ∧ (S.ref ⟨u, hu⟩).isTypeB = true) := fun h1 hu =>
    (not_mem_backI₃_iff S ⟨u, hu⟩).mp (hroot_lf_b u (hlf h1)).2.2
  obtain ⟨hmem, hexp, hkey, _⟩ := backResolve_spec S u v huv (by omega) hcov hnotB
  refine ⟨hmem, hexp, ?_⟩
  have hmul : maxDepth S u v * (F.length + 1) ≤ maxDepth S a b * (F.length + 1) :=
    Nat.mul_le_mul_right (F.length + 1) (maxDepth_mono S hau hvb)
  simp only [ntKey] at hkey ⊢; omega

end LaminarTreeHelpers

end Papers.arxiv_2509_11602
