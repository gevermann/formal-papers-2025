module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johanna Elena Schmitz, Jens Zentgraf, Sven
   Rahmann, "Blocked Bloom Filters with Choices", arXiv:2501.18977,
   https://arxiv.org/abs/2501.18977, DOI: https://doi.org/10.4230/LIPIcs.SEA.2025.25. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Product
public import Papers.arxiv_2501_18977.Defs

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Blocked Bloom Filters with Choices: Distinct Bit-Address Selection

Complete mathematical verification of the dynamic insertion-sort distinct bit-address selection
algorithm from Section 3.3 and Appendix B (`app:distinct`, `fig:distinct`) of
*Blocked Bloom Filters with Choices* (`arXiv:2501.18977`, `main.tex:357-360,648-678`).

## Main results

* `distinctInsertStep_pairwise_lt`, `distinctInsertStep_not_mem`,
  `distinctInsertStep_offset`: sortedness, distinctness, and exact occupied-slot offset identity
  `x = r + |{a ∈ F | a ≤ x}|` (`main.tex:653-656,675`).
* `distinctBitList_pairwise_lt`, `distinctBitFin_injective`, `distinctBitSet_card`: the output
  of the Appendix B algorithm consists of `k` strictly sorted, pairwise distinct bit addresses in
  `[B]` (`main.tex:654-656`).
* `distinctBitEquiv`: explicit bijection between shrinking-range hash tuples
  `(i : Fin k) → Fin (B - i)` and injective `k`-tuples `Fin k ↪ Fin B` (`main.tex:656`).
* `distinctBitSet_uniform_pushforward`: under independent uniform draws
  `fᵢ(x) ~ Uniform([B - i])`, the resulting bit-address set `F(x)` is **exactly uniformly
  distributed** over all `Nat.choose B k` subsets of size `k` of `[B]` (`main.tex:358,651-656`).
* `distinctBitSet_subset_prob`, `distinctFPR_le_randomFPR`, `distinctFPR_lt_randomFPR`: exact
  local FPR `choose j k / choose B k` under distinct bit selection and strict dominance over
  random bit selection `(j / B)^k` for `2 ≤ k ≤ B` and `1 ≤ j < B` (`main.tex:352-358,719`).
* `fig_distinct_example`: verification of the worked `B = 512` example in Figure 6
  (`main.tex:665-676`).
-/

public section

namespace Papers.arxiv_2501_18977

open Cslib.Probability.PMF

/-! ### Step-level invariants and offset characterization (Appendix B, `main.tex:653-656,675`) -/

/-- Adjusting `r` past occupied slots never decreases its value. -/
theorem distinctInsertStep_ge_input (r : ℕ) (l : List ℕ) :
    r ≤ (distinctInsertStep r l).2 := by
  induction l generalizing r with
  | nil => simp
  | cons a rest ih =>
    by_cases h : a ≤ r
    · rw [distinctInsertStep_cons_of_le _ h]
      exact Nat.le_trans (Nat.le_succ r) (ih (r + 1))
    · rw [distinctInsertStep_cons_of_lt _ (lt_of_not_ge h)]

/-- The elements of the updated list are precisely the adjusted value together with the previous
elements of `l`. -/
theorem distinctInsertStep_mem_iff (r : ℕ) (l : List ℕ) (x : ℕ) :
    x ∈ (distinctInsertStep r l).1 ↔ x = (distinctInsertStep r l).2 ∨ x ∈ l := by
  induction l generalizing r with
  | nil => simp
  | cons a rest ih =>
    by_cases h : a ≤ r
    · rw [distinctInsertStep_cons_of_le _ h]
      simp only [List.mem_cons, ih (r + 1)]
      tauto
    · rw [distinctInsertStep_cons_of_lt _ (lt_of_not_ge h)]
      simp

/-- For a strictly ascending list `l`, the adjusted bit address returned by `distinctInsertStep`
is strictly new (not already in `l`). -/
theorem distinctInsertStep_not_mem (r : ℕ) {l : List ℕ} (hl : l.Pairwise (· < ·)) :
    (distinctInsertStep r l).2 ∉ l := by
  induction l generalizing r with
  | nil => simp
  | cons a rest ih =>
    rw [List.pairwise_cons] at hl
    by_cases h : a ≤ r
    · rw [distinctInsertStep_cons_of_le _ h, List.mem_cons]
      push Not
      refine ⟨?_, ih (r + 1) hl.2⟩
      have hge := distinctInsertStep_ge_input (r + 1) rest
      omega
    · have hlt : r < a := lt_of_not_ge h
      rw [distinctInsertStep_cons_of_lt _ hlt, List.mem_cons]
      push Not
      refine ⟨hlt.ne, fun hmem => ?_⟩
      exact (hlt.trans (hl.1 r hmem)).ne rfl

/-- `distinctInsertStep` preserves strict ascending order (`List.Pairwise (· < ·)`)
(`main.tex:654`). -/
theorem distinctInsertStep_pairwise_lt (r : ℕ) {l : List ℕ} (hl : l.Pairwise (· < ·)) :
    (distinctInsertStep r l).1.Pairwise (· < ·) := by
  induction l generalizing r with
  | nil => simp
  | cons a rest ih =>
    rw [List.pairwise_cons] at hl
    by_cases h : a ≤ r
    · rw [distinctInsertStep_cons_of_le _ h, List.pairwise_cons]
      refine ⟨fun x hx => ?_, ih (r + 1) hl.2⟩
      rw [distinctInsertStep_mem_iff] at hx
      rcases hx with rfl | hmem
      · have hge := distinctInsertStep_ge_input (r + 1) rest
        omega
      · exact hl.1 x hmem
    · have hlt : r < a := lt_of_not_ge h
      rw [distinctInsertStep_cons_of_lt _ hlt, List.pairwise_cons]
      refine ⟨fun x hx => ?_, List.pairwise_cons.mpr hl⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hlt
      · exact hlt.trans (hl.1 x hmem)

/-- Exact occupied-slot offset identity (`main.tex:675`): the adjusted bit address `x` equals the
initial hash value `r` plus the number of previously occupied slots `≤ x`. -/
theorem distinctInsertStep_offset (r : ℕ) {l : List ℕ} (hl : l.Pairwise (· < ·)) :
    (distinctInsertStep r l).2 =
      r + (l.filter (fun a => decide (a ≤ (distinctInsertStep r l).2))).length := by
  induction l generalizing r with
  | nil => simp
  | cons a rest ih =>
    rw [List.pairwise_cons] at hl
    by_cases h : a ≤ r
    · rw [distinctInsertStep_cons_of_le _ h]
      dsimp only
      have hge := distinctInsertStep_ge_input (r + 1) rest
      have hle : a ≤ (distinctInsertStep (r + 1) rest).2 := by omega
      simp only [List.filter_cons, hle, decide_true, ↓reduceIte, List.length_cons]
      have hrec := ih (r + 1) hl.2
      omega
    · have hlt : r < a := lt_of_not_ge h
      rw [distinctInsertStep_cons_of_lt _ hlt]
      dsimp only
      have hnil : (a :: rest).filter (fun b => decide (b ≤ r)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        simp only [decide_eq_true_eq, not_le]
        rcases List.mem_cons.mp hb with rfl | hmem
        · exact hlt
        · exact hlt.trans (hl.1 b hmem)
      rw [hnil]
      simp

/-- Equivalent strict-inequality form of the offset identity: since the adjusted value `x` is
absent from `l`, `x = r + |{a ∈ l | a < x}|`. -/
theorem distinctInsertStep_offset_lt (r : ℕ) {l : List ℕ} (hl : l.Pairwise (· < ·)) :
    (distinctInsertStep r l).2 =
      r + (l.filter (fun a => decide (a < (distinctInsertStep r l).2))).length := by
  have hnot := distinctInsertStep_not_mem r hl
  have hfilt :
      l.filter (fun a => decide (a ≤ (distinctInsertStep r l).2)) =
        l.filter (fun a => decide (a < (distinctInsertStep r l).2)) := by
    refine List.filter_congr fun a ha => ?_
    have hne : a ≠ (distinctInsertStep r l).2 := fun heq => hnot (heq ▸ ha)
    simp [Nat.lt_iff_le_and_ne, hne]
  rw [← hfilt]
  exact distinctInsertStep_offset r hl

private theorem filter_lt_length_add_lt {a x : ℕ} {l : List ℕ}
    (hl : l.Pairwise (· < ·)) (ha : ∀ b ∈ l, a < b) (hax : a < x) :
    (l.filter (fun b => decide (b < x))).length + a < x := by
  induction l generalizing a with
  | nil => simpa using hax
  | cons b rest ih =>
    rw [List.pairwise_cons] at hl
    have hab : a < b := ha b List.mem_cons_self
    by_cases hbx : b < x
    · simp only [List.filter_cons, hbx, decide_true, ↓reduceIte, List.length_cons]
      have hrec := ih hl.2 hl.1 hbx
      omega
    · have hnil : (b :: rest).filter (fun c => decide (c < x)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro c hc
        simp only [decide_eq_true_eq, not_lt]
        rcases List.mem_cons.mp hc with rfl | hmem
        · exact le_of_not_gt hbx
        · exact (le_of_not_gt hbx).trans (hl.1 c hmem).le
      rw [hnil]
      simpa using hax

/-- Exact inversion of `distinctInsertStep`: any unoccupied bit position `x ∉ l` is produced by
passing its rank `r = x - |{a ∈ l | a < x}|` among unoccupied positions (`main.tex:656`). -/
theorem distinctInsertStep_inv {x : ℕ} {l : List ℕ} (hl : l.Pairwise (· < ·)) (hx : x ∉ l) :
    (distinctInsertStep (x - (l.filter (fun a => decide (a < x))).length) l).2 = x := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.pairwise_cons] at hl
    rw [List.mem_cons] at hx
    push Not at hx
    rcases lt_or_gt_of_ne hx.1 with hxa | hax
    · have hnil : (a :: rest).filter (fun b => decide (b < x)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        simp only [decide_eq_true_eq, not_lt]
        rcases List.mem_cons.mp hb with rfl | hmem
        · exact hxa.le
        · exact (hxa.trans (hl.1 b hmem)).le
      rw [hnil, List.length_nil, Nat.sub_zero, distinctInsertStep_cons_of_lt _ hxa]
    · simp only [List.filter_cons, hax, decide_true, ↓reduceIte, List.length_cons]
      have hbound := filter_lt_length_add_lt hl.2 hl.1 hax
      have hale : a ≤ x - ((rest.filter (fun b => decide (b < x))).length + 1) := by omega
      rw [distinctInsertStep_cons_of_le _ hale]
      dsimp only
      have hsucc :
          x - ((rest.filter (fun b => decide (b < x))).length + 1) + 1 =
            x - (rest.filter (fun b => decide (b < x))).length := by omega
      rw [hsucc]
      exact ih hl.2 hx.2

/-- `distinctInsertStep` is strictly injective in the raw input `r` for any strictly sorted `l`. -/
theorem distinctInsertStep_injective {l : List ℕ} (hl : l.Pairwise (· < ·)) {r₁ r₂ : ℕ}
    (heq : (distinctInsertStep r₁ l).2 = (distinctInsertStep r₂ l).2) : r₁ = r₂ := by
  have h1 := distinctInsertStep_offset_lt r₁ hl
  have h2 := distinctInsertStep_offset_lt r₂ hl
  rw [heq] at h1
  omega

/-! ### Multi-step distinctness & bijection with injective `k`-tuples (`main.tex:654-656`) -/

private theorem distinctBitAux_props :
    ∀ {k : ℕ} (v : Fin k → ℕ),
      (distinctBitAux v).1.Pairwise (· < ·) ∧
      (∀ x, x ∈ (distinctBitAux v).1 ↔ ∃ i : Fin k, (distinctBitAux v).2 i = x) ∧
      Function.Injective (distinctBitAux v).2
  | 0, v => by
    rw [distinctBitAux_zero]
    exact ⟨List.Pairwise.nil, fun _ => by simp, fun i => i.elim0⟩
  | k + 1, v => by
    obtain ⟨hpw, hmem, hinj⟩ := distinctBitAux_props (fun i : Fin k => v i.castSucc)
    rw [distinctBitAux_succ]
    dsimp only
    set prev := distinctBitAux (fun i : Fin k => v i.castSucc)
    refine ⟨distinctInsertStep_pairwise_lt _ hpw, ?_, ?_⟩
    · intro x
      rw [distinctInsertStep_mem_iff]
      constructor
      · rintro (rfl | hx)
        · exact ⟨Fin.last k, by simp [Fin.snoc]⟩
        · obtain ⟨i, rfl⟩ := (hmem x).mp hx
          exact ⟨i.castSucc, by simp [Fin.snoc]⟩
      · rintro ⟨i, rfl⟩
        refine Fin.lastCases ?_ ?_ i
        · left; simp [Fin.snoc]
        · intro j; right; exact (hmem _).mpr ⟨j, by simp [Fin.snoc]⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases (fun _ => rfl) (fun j' h => ?_) j
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
        exact absurd ((hmem _).mpr ⟨j', h.symm⟩) (distinctInsertStep_not_mem _ hpw)
      · refine Fin.lastCases (fun h => ?_) (fun j' h => ?_) j
        · simp only [Fin.snoc_castSucc, Fin.snoc_last] at h
          exact absurd ((hmem _).mpr ⟨i', h⟩) (distinctInsertStep_not_mem _ hpw)
        · simp only [Fin.snoc_castSucc] at h
          exact congrArg Fin.castSucc (hinj h)

/-- The list of bit addresses returned by Appendix B is strictly sorted (`main.tex:654`). -/
theorem distinctBitList_pairwise_lt {B k : ℕ} (v : (i : Fin k) → Fin (B - i)) :
    (distinctBitList v).Pairwise (· < ·) := by
  rw [distinctBitList_eq]
  exact (distinctBitAux_props _).1

/-- The list of bit addresses returned by Appendix B has exact length `k`. -/
theorem distinctBitList_length {B k : ℕ} (v : (i : Fin k) → Fin (B - i)) :
    (distinctBitList v).length = k := by
  rw [distinctBitList_eq]
  exact distinctBitAux_fst_length _

/-- The `k` adjusted bit addresses returned by Appendix B are pairwise distinct
(`main.tex:655`). -/
theorem distinctBitFin_injective {B k : ℕ} (v : (i : Fin k) → Fin (B - i)) :
    Function.Injective (distinctBitFin v) := by
  intro i j hij
  exact (distinctBitAux_props (fun t => (v t).val)).2.2 (by
    simpa [distinctBitFin_val] using congrArg Fin.val hij)

/-- The set `F(x)` returned by Appendix B has exact cardinality `k` (`main.tex:358,655`). -/
theorem distinctBitSet_card {B k : ℕ} (v : (i : Fin k) → Fin (B - i)) :
    (distinctBitSet v).card = k := by
  rw [distinctBitSet_eq_image, Finset.card_image_of_injective _ (distinctBitFin_injective v),
    Finset.card_univ, Fintype.card_fin]

private theorem distinctBitAux_ext_of_snd_eq :
    ∀ {k : ℕ} {v₁ v₂ : Fin k → ℕ},
      (distinctBitAux v₁).2 = (distinctBitAux v₂).2 → v₁ = v₂
  | 0, v₁, v₂, _ => funext fun i => i.elim0
  | k + 1, v₁, v₂, h => by
    have hprev_snd :
        (distinctBitAux (fun i : Fin k => v₁ i.castSucc)).2 =
          (distinctBitAux (fun i : Fin k => v₂ i.castSucc)).2 := by
      funext i
      have hi := congrFun h i.castSucc
      simpa [distinctBitAux_succ, Fin.snoc_castSucc] using hi
    have hprev_eq : (fun i : Fin k => v₁ i.castSucc) = (fun i : Fin k => v₂ i.castSucc) :=
      distinctBitAux_ext_of_snd_eq hprev_snd
    have hlast_snd :
        (distinctInsertStep (v₁ (Fin.last k))
            (distinctBitAux (fun i : Fin k => v₁ i.castSucc)).1).2 =
          (distinctInsertStep (v₂ (Fin.last k))
            (distinctBitAux (fun i : Fin k => v₂ i.castSucc)).1).2 := by
      have hlast := congrFun h (Fin.last k)
      simpa [distinctBitAux_succ, Fin.snoc_last] using hlast
    rw [hprev_eq] at hlast_snd
    have hlast_eq : v₁ (Fin.last k) = v₂ (Fin.last k) :=
      distinctInsertStep_injective (distinctBitAux_props _).1 hlast_snd
    funext i
    refine Fin.lastCases hlast_eq (fun j => congrFun hprev_eq j) i

private theorem distinctBitAux_surj {B : ℕ} :
    ∀ {k : ℕ} (g : Fin k ↪ Fin B),
      ∃ v : (i : Fin k) → Fin (B - i), ∀ i : Fin k, (distinctBitAux (fun j => (v j).val)).2 i =
        (g i).val
  | 0, _ => ⟨fun i => i.elim0, fun i => i.elim0⟩
  | k + 1, g => by
    let gPrev : Fin k ↪ Fin B := ⟨fun i => g i.castSucc, fun i j h => by
      have := g.injective h
      exact Fin.castSucc_injective k this⟩
    obtain ⟨vPrev, hvPrev⟩ := distinctBitAux_surj gPrev
    set prev := distinctBitAux (fun i : Fin k => (vPrev i).val)
    have hpw : prev.1.Pairwise (· < ·) := (distinctBitAux_props _).1
    have hmem : ∀ x, x ∈ prev.1 ↔ ∃ i : Fin k, prev.2 i = x := (distinctBitAux_props _).2.1
    have hlen : prev.1.length = k := distinctBitAux_fst_length _
    set x := (g (Fin.last k)).val
    have hx_not_mem : x ∉ prev.1 := by
      intro hx
      obtain ⟨i, hi⟩ := (hmem x).mp hx
      have heq : g i.castSucc = g (Fin.last k) := by
        apply Fin.ext
        have hgi : (g i.castSucc).val = (gPrev i).val := rfl
        rw [hgi, ← hvPrev i]
        exact hi
      exact (Fin.castSucc_lt_last i).ne (g.injective heq)
    set ltCnt := (prev.1.filter (fun a => decide (a < x))).length
    set gtCnt := (prev.1.filter (fun a => decide (x < a))).length
    have hpart : ltCnt + gtCnt = k := by
      have hsum : ∀ l : List ℕ, x ∉ l →
          (l.filter (fun a => decide (a < x))).length +
            (l.filter (fun a => decide (x < a))).length = l.length := by
        intro l hxl
        induction l with
        | nil => simp
        | cons a rest ih =>
          rw [List.mem_cons] at hxl
          push Not at hxl
          have hrec := ih hxl.2
          rcases lt_or_gt_of_ne hxl.1 with hxa | hax
          · simp [hxa, not_lt.mpr hxa.le]
            omega
          · simp [hax, not_lt.mpr hax.le]
            omega
      rw [← hlen]
      exact hsum prev.1 hx_not_mem
    have hgt_bound : x + gtCnt < B := by
      have hgt_aux : ∀ (y : ℕ) (l : List ℕ), y < B → l.Pairwise (· < ·) → (∀ a ∈ l, a < B) →
          y + (l.filter (fun a => decide (y < a))).length < B := by
        intro y l hyB hl hlB
        induction l with
        | nil => simpa using hyB
        | cons a rest ih =>
          rw [List.pairwise_cons] at hl
          have haB : a < B := hlB a List.mem_cons_self
          have hrestB : ∀ b ∈ rest, b < B := fun b hb => hlB b (List.mem_cons_of_mem a hb)
          by_cases hya : y < a
          · simp only [List.filter_cons, hya, decide_true, ↓reduceIte, List.length_cons]
            have hrec := filter_lt_length_add_lt (a := a) (x := B) hl.2 hl.1 haB
            have hsub : (rest.filter (fun b => decide (y < b))).length ≤
                (rest.filter (fun b => decide (b < B))).length := by
              have hall : rest.filter (fun b => decide (b < B)) = rest :=
                List.filter_eq_self.mpr fun b hb => decide_eq_true (hrestB b hb)
              rw [hall]
              exact List.length_filter_le _ _
            omega
          · simp only [List.filter_cons, hya, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact ih hl.2 hrestB
      have hprevB : ∀ a ∈ prev.1, a < B := by
        intro a ha
        obtain ⟨i, rfl⟩ := (hmem a).mp ha
        rw [hvPrev i]
        exact (g i.castSucc).isLt
      exact hgt_aux x prev.1 (g (Fin.last k)).isLt hpw hprevB
    have hlt_le_x : ltCnt ≤ x := by
      have hle_aux : ∀ l : List ℕ, l.Pairwise (· < ·) →
          (l.filter (fun a => decide (a < x))).length ≤ x := by
        intro l hl
        induction l with
        | nil => simp
        | cons a rest ih =>
          rw [List.pairwise_cons] at hl
          by_cases hax : a < x
          · simp only [List.filter_cons, hax, decide_true, ↓reduceIte, List.length_cons]
            have hbound := filter_lt_length_add_lt hl.2 hl.1 hax
            omega
          · simp only [List.filter_cons, hax, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact ih hl.2
      exact hle_aux prev.1 hpw
    have hr_lt : x - ltCnt < B - k := by omega
    let rFin : Fin (B - k) := ⟨x - ltCnt, hr_lt⟩
    let v : (i : Fin (k + 1)) → Fin (B - i) :=
      Fin.lastCases rFin (fun i => vPrev i)
    refine ⟨v, fun i => ?_⟩
    have hv_cast : (fun j : Fin k => (v j.castSucc).val) = (fun j : Fin k => (vPrev j).val) := by
      funext j
      simp [v]
    rw [distinctBitAux_succ]
    dsimp only
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.snoc_last, hv_cast]
      have hlastv : (v (Fin.last k)).val = x - ltCnt := by simp [v, rFin]
      rw [hlastv]
      exact distinctInsertStep_inv hpw hx_not_mem
    · intro j
      simp only [Fin.snoc_castSucc, hv_cast]
      exact hvPrev j

/-- Exact bijection between shrinking-range hash tuples `(i : Fin k) → Fin (B - i)` and injective
`k`-tuples `Fin k ↪ Fin B` (Appendix B, `main.tex:651-656`). -/
noncomputable def distinctBitEquiv (B k : ℕ) :
    ((i : Fin k) → Fin (B - i)) ≃ (Fin k ↪ Fin B) :=
  Equiv.ofBijective (fun v => ⟨distinctBitFin v, distinctBitFin_injective v⟩) ⟨
    fun v₁ v₂ h => by
      have hsnd : (distinctBitAux (fun i => (v₁ i).val)).2 =
          (distinctBitAux (fun i => (v₂ i).val)).2 := by
        funext i
        have hi := congrFun (congrArg DFunLike.coe h) i
        simpa [distinctBitFin_val] using congrArg Fin.val hi
      have hval := distinctBitAux_ext_of_snd_eq hsnd
      funext i
      exact Fin.ext (congrFun hval i),
    fun g => by
      obtain ⟨v, hv⟩ := distinctBitAux_surj g
      refine ⟨v, ?_⟩
      ext i
      simpa [distinctBitFin_val] using hv i⟩

/-- Underlying value of `distinctBitEquiv` on input `v` at index `i` is `distinctBitFin v i`. -/
theorem distinctBitEquiv_apply {B k : ℕ} (v : (i : Fin k) → Fin (B - i)) (i : Fin k) :
    distinctBitEquiv B k v i = distinctBitFin v i := by
  rfl

/-! ### Exact uniformity over `choose B k` subsets of size `k` (Section 3.3 & Appendix B) -/

/-- Independent product of uniform distributions on the shrinking hash ranges `[B - i]`
(`i = 0, ..., k - 1`) used by the Appendix B distinct bit-selection algorithm (`main.tex:652`). -/
noncomputable def shrinkingUniform (B k : ℕ) (hk : k ≤ B) : PMF ((i : Fin k) → Fin (B - i)) :=
  let _ : ∀ i : Fin k, Nonempty (Fin (B - i)) := fun i => ⟨⟨0, by omega⟩⟩
  Cslib.Probability.PMF.pi (fun i : Fin k =>
    Cslib.Probability.PMF.uniformOfFintype (Fin (B - i)))

/-- Pointwise mass of `shrinkingUniform B k hk`: product of independent uniform masses
`(B - i)⁻¹` over `i = 0, ..., k - 1` (`main.tex:652`). -/
theorem shrinkingUniform_apply (B k : ℕ) (hk : k ≤ B) (v : (i : Fin k) → Fin (B - i)) :
    shrinkingUniform B k hk v = ∏ i : Fin k, (((B - i.val : ℕ) : ENNReal)⁻¹) := by
  let _ : ∀ i : Fin k, Nonempty (Fin (B - i)) := fun i => ⟨⟨0, by omega⟩⟩
  unfold shrinkingUniform
  dsimp only
  rw [Cslib.Probability.PMF.pi_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]

/-- For any `k`-element subset `S ⊆ [B]`, exactly `k!` input tuples in `(i : Fin k) → Fin (B - i)`
produce `distinctBitSet v = S`. -/
theorem distinctBitSet_fiber_card {B k : ℕ} {S : Finset (Fin B)} (hS : S.card = k) :
    Nat.card {v : (i : Fin k) → Fin (B - i) // distinctBitSet v = S} = k.factorial := by
  have heq_set :
      ∀ v : (i : Fin k) → Fin (B - i),
        distinctBitSet v = S ↔ Finset.univ.image (distinctBitEquiv B k v) = S := by
    intro v
    rw [distinctBitSet_eq_image]
    rfl
  let e₁ : {v : (i : Fin k) → Fin (B - i) // distinctBitSet v = S} ≃
      {g : Fin k ↪ Fin B // Finset.univ.image g = S} :=
    Equiv.subtypeEquiv (distinctBitEquiv B k) (fun v => heq_set v)
  let e₂ : {g : Fin k ↪ Fin B // Finset.univ.image g = S} ≃ (Fin k ≃ S) :=
    { toFun := fun g =>
        Equiv.ofBijective
          (fun i => ⟨g.1 i,
            Finset.mem_of_subset (Eq.subset g.2) (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩)
          ⟨fun i j hij => g.1.injective (congrArg Subtype.val hij),
           fun y => by
             have hy : y.1 ∈ Finset.univ.image g.1 := g.2.symm ▸ y.2
             obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy
             exact ⟨i, Subtype.ext hi⟩⟩
      invFun := fun f =>
        ⟨⟨fun i => (f i).1, fun i j h => f.injective (Subtype.ext h)⟩, by
          ext b
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, rfl⟩
            exact (f i).2
          · intro hb
            exact ⟨f.symm ⟨b, hb⟩, congrArg Subtype.val (f.apply_symm_apply ⟨b, hb⟩)⟩⟩
      left_inv := fun g => by
        apply Subtype.ext
        ext i
        rfl
      right_inv := fun f => by
        ext i
        rfl }
  rw [Nat.card_congr (e₁.trans e₂), Nat.card_eq_fintype_card]
  have hcardS : Fintype.card S = Fintype.card (Fin k) := by
    rw [Fintype.card_coe, Fintype.card_fin, hS]
  let eS : S ≃ Fin k := Fintype.equivOfCardEq hcardS
  rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin k)) eS), Fintype.card_perm,
    Fintype.card_fin]

/-- Exact uniformity of the Appendix B distinct bit-selection algorithm
(Section 3.3, `main.tex:358`; Appendix B, `main.tex:651-656`): when `fᵢ(x)` are drawn
independently and uniformly from `[B - i]` (`i = 0, ..., k - 1`, `k ≤ B`), the resulting set
`F(x) = distinctBitSet v` is **exactly uniformly distributed** over all `Nat.choose B k`
subsets of size `k` of `[B]`. -/
theorem distinctBitSet_uniform_pushforward (B k : ℕ) (hk : k ≤ B) :
    (shrinkingUniform B k hk).map distinctBitSet =
      Cslib.Probability.PMF.uniformOfFinset
        (Finset.powersetCard k (Finset.univ : Finset (Fin B)))
        (by
          rw [Finset.powersetCard_nonempty]
          simpa using hk) := by
  let _ : ∀ i : Fin k, Nonempty (Fin (B - i)) := fun i => ⟨⟨0, by omega⟩⟩
  have hpi : shrinkingUniform B k hk =
      Cslib.Probability.PMF.uniformOfFintype ((i : Fin k) → Fin (B - i)) := by
    unfold shrinkingUniform
    dsimp only
    exact Cslib.Probability.PMF.pi_uniformOfFintype
  rw [hpi]
  ext S
  rw [Cslib.Probability.PMF.uniformOfFintype_map_apply,
    Cslib.Probability.PMF.uniformOfFinset_apply]
  have hmem : S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin B)) ↔ S.card = k := by
    simp [Finset.mem_powersetCard]
  by_cases hS : S.card = k
  · simp only [hmem.mpr hS, ↓reduceIte, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
    rw [distinctBitSet_fiber_card hS]
    have hcard_dom :
        Fintype.card ((i : Fin k) → Fin (B - i)) = B.choose k * k.factorial := by
      rw [Fintype.card_congr (distinctBitEquiv B k), Fintype.card_embedding_eq,
        Fintype.card_fin, Fintype.card_fin, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    rw [hcard_dom, Nat.cast_mul, div_eq_mul_inv]
    have hfac_ne : (k.factorial : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hfac_top : (k.factorial : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hch_ne : (B.choose k : ENNReal) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
    have hch_top : (B.choose k : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [ENNReal.mul_inv (Or.inl hch_ne) (Or.inl hch_top)]
    calc (k.factorial : ENNReal) * ((B.choose k : ENNReal)⁻¹ * (k.factorial : ENNReal)⁻¹)
        = (k.factorial : ENNReal) * (k.factorial : ENNReal)⁻¹ * (B.choose k : ENNReal)⁻¹ := by
          ring
      _ = 1 * (B.choose k : ENNReal)⁻¹ := by rw [ENNReal.mul_inv_cancel hfac_ne hfac_top]
      _ = (B.choose k : ENNReal)⁻¹ := one_mul _
  · simp only [hmem, hS, ↓reduceIte]
    have hempty : IsEmpty {v : (i : Fin k) → Fin (B - i) // distinctBitSet v = S} :=
      ⟨fun ⟨v, hv⟩ => hS (hv ▸ distinctBitSet_card v)⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
    simp

/-! ### Exact local FPR under distinct selection & strict dominance over random selection -/

/-- Exact local false-positive probability under distinct bit selection (`main.tex:358`):
for a block with `j = |block|` set bits out of `B` (`k ≤ B`), the probability that all `k`
distinct queried bits are set equals `Nat.choose j k / Nat.choose B k`. -/
theorem distinctBitSet_subset_prob (B k : ℕ) (hk : k ≤ B) (block : Finset (Fin B)) :
    (((shrinkingUniform B k hk).map distinctBitSet).toOuterMeasure
        {S : Finset (Fin B) | S ⊆ block}).toReal =
      (block.card.choose k : ℝ) / (B.choose k : ℝ) := by
  rw [distinctBitSet_uniform_pushforward B k hk]
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset]
  have hfilt :
      (Finset.powersetCard k (Finset.univ : Finset (Fin B))).filter
          (fun x => x ∈ ({S : Finset (Fin B) | S ⊆ block} : Set (Finset (Fin B)))) =
        Finset.powersetCard k block := by
    ext S
    simp [Finset.mem_powersetCard, and_comm]
  rw [hfilt, Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    div_eq_mul_inv]

/-- Distinct bit selection never has higher local FPR than random bit selection at any block load
`j ≤ B` (`main.tex:352-358,719`): `choose j k / choose B k ≤ (j / B)^k`. -/
theorem distinctFPR_le_randomFPR {B j k : ℕ} (hB : 0 < B) (hj : j ≤ B) (hk : k ≤ B) :
    (j.choose k : ℝ) / (B.choose k : ℝ) ≤ ((j : ℝ) / (B : ℝ)) ^ k := by
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  by_cases hjk : j < k
  · rw [Nat.choose_eq_zero_of_lt hjk, Nat.cast_zero, zero_div]
    positivity
  · have hkj : k ≤ j := le_of_not_gt hjk
    have hch_eq : (j.choose k : ℝ) / (B.choose k : ℝ) =
        (j.descFactorial k : ℝ) / (B.descFactorial k : ℝ) := by
      have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hjf : (j.descFactorial k : ℝ) = (k.factorial : ℝ) * (j.choose k : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose j k
      have hBf : (B.descFactorial k : ℝ) = (k.factorial : ℝ) * (B.choose k : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose B k
      rw [hjf, hBf, mul_div_mul_left _ _ hfac_ne]
    rw [hch_eq, div_pow]
    have hdesc_pos : (0 : ℝ) < (B.descFactorial k : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr hk
    rw [div_le_div_iff₀ hdesc_pos (pow_pos hBpos k)]
    have hprod : ∀ n : ℕ, n ≤ j → n ≤ B →
        (j.descFactorial n : ℝ) * (B : ℝ) ^ n ≤ (j : ℝ) ^ n * (B.descFactorial n : ℝ) := by
      intro n hnj hnB
      induction n with
      | zero => simp
      | succ n ih =>
        have hrec := ih (by omega) (by omega)
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
          pow_succ, pow_succ]
        have hstep : ((j - n : ℕ) : ℝ) * (B : ℝ) ≤ (j : ℝ) * ((B - n : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          have hjB : (j : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr hj
          have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith
        have hstep0 : 0 ≤ ((j - n : ℕ) : ℝ) * (B : ℝ) := by positivity
        have hdesc0 : 0 ≤ (j.descFactorial n : ℝ) * (B : ℝ) ^ n := by positivity
        calc ((j - n : ℕ) : ℝ) * (j.descFactorial n : ℝ) * ((B : ℝ) ^ n * (B : ℝ))
            = ((j - n : ℕ) : ℝ) * (B : ℝ) * ((j.descFactorial n : ℝ) * (B : ℝ) ^ n) := by ring
          _ ≤ ((j : ℝ) * ((B - n : ℕ) : ℝ)) * ((j : ℝ) ^ n * (B.descFactorial n : ℝ)) :=
              mul_le_mul hstep hrec hdesc0 (by positivity)
          _ = (j : ℝ) ^ n * (j : ℝ) * (((B - n : ℕ) : ℝ) * (B.descFactorial n : ℝ)) := by ring
    exact hprod k hkj hk

/-- Distinct bit selection achieves a **strictly lower** local FPR than random bit selection for
every nontrivial block load `1 ≤ j < B` and `2 ≤ k ≤ B` (`main.tex:352-358,719`). -/
theorem distinctFPR_lt_randomFPR {B j k : ℕ} (hj1 : 1 ≤ j) (hjB : j < B) (hk2 : 2 ≤ k)
    (hkB : k ≤ B) :
    (j.choose k : ℝ) / (B.choose k : ℝ) < ((j : ℝ) / (B : ℝ)) ^ k := by
  have hB : 0 < B := by omega
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hjk : j < k
  · rw [Nat.choose_eq_zero_of_lt hjk, Nat.cast_zero, zero_div]
    positivity
  · have hkj : k ≤ j := le_of_not_gt hjk
    have hch_eq : (j.choose k : ℝ) / (B.choose k : ℝ) =
        (j.descFactorial k : ℝ) / (B.descFactorial k : ℝ) := by
      have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hjf : (j.descFactorial k : ℝ) = (k.factorial : ℝ) * (j.choose k : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose j k
      have hBf : (B.descFactorial k : ℝ) = (k.factorial : ℝ) * (B.choose k : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose B k
      rw [hjf, hBf, mul_div_mul_left _ _ hfac_ne]
    rw [hch_eq, div_pow]
    have hdesc_pos : (0 : ℝ) < (B.descFactorial k : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr hkB
    rw [div_lt_div_iff₀ hdesc_pos (pow_pos hBpos k)]
    have hprod_lt : ∀ n : ℕ, 2 ≤ n → n ≤ j → n ≤ B →
        (j.descFactorial n : ℝ) * (B : ℝ) ^ n < (j : ℝ) ^ n * (B.descFactorial n : ℝ) := by
      intro n hn2 hnj hnB
      induction n with
      | zero => omega
      | succ n ih =>
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
          pow_succ, pow_succ]
        by_cases hn1 : n = 1
        · subst hn1
          simp only [Nat.descFactorial_one, pow_one, Nat.cast_sub (by omega : 1 ≤ j),
            Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one]
          have hjB' : (j : ℝ) < (B : ℝ) := Nat.cast_lt.mpr hjB
          have hpos : 0 < (j : ℝ) * (B : ℝ) * ((B : ℝ) - (j : ℝ)) := by
            have hdiff : 0 < (B : ℝ) - (j : ℝ) := sub_pos.mpr hjB'
            positivity
          linarith
        · have hrec := ih (by omega) (by omega) (by omega)
          have hstep : ((j - n : ℕ) : ℝ) * (B : ℝ) < (j : ℝ) * ((B - n : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
            have hjB' : (j : ℝ) < (B : ℝ) := Nat.cast_lt.mpr hjB
            have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
            nlinarith
          have hpos_lhs : 0 < (j.descFactorial n : ℝ) * (B : ℝ) ^ n := by
            have hd : (0 : ℝ) < (j.descFactorial n : ℝ) := by
              exact_mod_cast Nat.descFactorial_pos.mpr (by omega : n ≤ j)
            positivity
          have hpos_step : 0 < ((j - n : ℕ) : ℝ) * (B : ℝ) := by
            have hjn : (0 : ℝ) < ((j - n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            positivity
          calc ((j - n : ℕ) : ℝ) * (j.descFactorial n : ℝ) * ((B : ℝ) ^ n * (B : ℝ))
              = ((j - n : ℕ) : ℝ) * (B : ℝ) * ((j.descFactorial n : ℝ) * (B : ℝ) ^ n) := by ring
            _ < ((j : ℝ) * ((B - n : ℕ) : ℝ)) * ((j : ℝ) ^ n * (B.descFactorial n : ℝ)) :=
                mul_lt_mul'' hstep hrec hpos_step.le hpos_lhs.le
            _ = (j : ℝ) ^ n * (j : ℝ) * (((B - n : ℕ) : ℝ) * (B.descFactorial n : ℝ)) := by ring
    exact hprod_lt k hk2 hkj hkB

/-! ### Worked example from Figure 6 (`fig:distinct`, `main.tex:665-676`) -/

/-- Verification of the worked `B = 512` example in Figure 6 (`main.tex:665-676`):
first hash `f₁ = 316` yields `{316}`; second hash `f₂ = 27 < 316` remains unmodified giving
`[27, 316]`; any `f₂ ≥ 316` receives offset `+1`. -/
theorem fig_distinct_example :
    distinctInsertStep 316 [] = ([316], 316) ∧
    distinctInsertStep 27 [316] = ([27, 316], 27) ∧
    ∀ r : ℕ, 316 ≤ r → distinctInsertStep r [316] = ([316, r + 1], r + 1) := by
  refine ⟨distinctInsertStep_nil 316, by rw [distinctInsertStep_cons_of_lt _ (by omega)],
    fun r hr => ?_⟩
  rw [distinctInsertStep_cons_of_le _ hr, distinctInsertStep_nil]

end Papers.arxiv_2501_18977
