module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, "Near-Feasible Solutions to
   Complex Stable Matching Problems", arXiv:2502.02503, https://arxiv.org/abs/2502.02503.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2502_02503.Polyhedra

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Scarf's Lemma (Unconditional Proof via Finite Pivoting)

This module proves **Scarf's Lemma** ([Scarf1967], stated in Section 2.4 of `arXiv:2502.02503`,
`main.tex:299-300`) completely unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), via Scarf's finite lexicographic cardinal/ordinal pivoting
and parity argument.

## Main definitions

- `ScarfDominates`: a nonnegative vector `x` dominates column `j` in row `i` when `Q i j > 0`,
  `(Q *ᵥ x) i = d i`, and every column `k` with `Q i k * x k > 0` is weakly preferred to `j`
  under row `i`'s ordering.
- `IsScarfDominating`: `x` dominates every column in at least one row.

## Main results

- `scarf_lemma`: for every nonnegative matrix `Q : Matrix m n ℝ` with a positive entry in every
  column, nonnegative vector `d : m → ℝ`, and row orderings strict on positive entries of `Q`,
  there exists an extreme point `x` of `{x | Q *ᵥ x ≤ d ∧ 0 ≤ x}` that is Scarf-dominating.
-/

public section

namespace Papers.arxiv_2502_02503

open Finset Matrix Set

/-! ## Public Definitions -/

/-- A vector `x : n → ℝ` *dominates* column `j` in row `i` with respect to `(Q, d, pref)` when
`Q i j > 0`, row `i` is tight (`(Q *ᵥ x) i = d i`), and every column `k` with `Q i k * x k > 0`
satisfies `k ≽_i j` (`main.tex:299-300`). -/
def ScarfDominates {m n : Type*} [Fintype n] (Q : Matrix m n ℝ) (d : m → ℝ)
    (pref : m → WeakPref n) (x : n → ℝ) (j : n) (i : m) : Prop :=
  0 < Q i j ∧ (Q *ᵥ x) i = d i ∧ ∀ k, 0 < Q i k * x k → (pref i).ge k j

/-- A vector `x : n → ℝ` is *Scarf-dominating* if it dominates every column `j` in at least one
row `i` (`main.tex:299-300`). -/
def IsScarfDominating {m n : Type*} [Fintype n] (Q : Matrix m n ℝ) (d : m → ℝ)
    (pref : m → WeakPref n) (x : n → ℝ) : Prop :=
  ∀ j, ∃ i, ScarfDominates Q d pref x j i

theorem scarfDominates_iff {m n : Type*} [Fintype n] (Q : Matrix m n ℝ) (d : m → ℝ)
    (pref : m → WeakPref n) (x : n → ℝ) (j : n) (i : m) :
    ScarfDominates Q d pref x j i ↔
      0 < Q i j ∧ (Q *ᵥ x) i = d i ∧ ∀ k, 0 < Q i k * x k → (pref i).ge k j :=
  Iff.rfl

theorem isScarfDominating_iff {m n : Type*} [Fintype n] (Q : Matrix m n ℝ) (d : m → ℝ)
    (pref : m → WeakPref n) (x : n → ℝ) :
    IsScarfDominating Q d pref x ↔
      ∀ j, ∃ i, 0 < Q i j ∧ (Q *ᵥ x) i = d i ∧ ∀ k, 0 < Q i k * x k → (pref i).ge k j :=
  Iff.rfl

/-! ## Internal Lexicographic & Combinatorial Pivoting Proof -/

section ScarfPivoting

private theorem even_card_of_involution {α : Type*} :
    ∀ (k : ℕ) (S : Finset α), S.card = k →
      ∀ (f : α → α), (∀ x ∈ S, f x ∈ S) → (∀ x ∈ S, f (f x) = x) → (∀ x ∈ S, f x ≠ x) →
        Even S.card := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hcard f hmem hinv hne
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨0, by simp⟩
    · have hfx : f x ∈ S := hmem x hx
      have hne_x : f x ≠ x := hne x hx
      let S' : Finset α := (S.erase x).erase (f x)
      have hfx_er : f x ∈ S.erase x := Finset.mem_erase.2 ⟨hne_x, hfx⟩
      have hcard' : S'.card + 2 = S.card := by
        have h1 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one hfx_er
        have h2 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
        omega
      have hmem' : ∀ y ∈ S', f y ∈ S' := by
        intro y hy
        have hy1 := Finset.mem_erase.1 hy
        have hy2 := Finset.mem_erase.1 hy1.2
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, hmem y hy2.2⟩⟩
        · intro heq; exact hy2.1 (by rw [← hinv y hy2.2, heq, hinv x hx])
        · intro heq; exact hy1.1 (by rw [← hinv y hy2.2, heq])
      have hev' := ih S'.card (by omega) S' rfl f hmem'
        (fun y hy => hinv y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)))
        (fun y hy => hne y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)))
      rcases hev' with ⟨t, ht⟩
      exact ⟨t + 1, by omega⟩

/-! ### Lexicographic order on `Fin p → ℝ` -/

private def lexLt {p : ℕ} (u v : Fin p → ℝ) : Prop :=
  ∃ t : Fin p, (∀ s : Fin p, s < t → u s = v s) ∧ u t < v t

private def lexLe {p : ℕ} (u v : Fin p → ℝ) : Prop :=
  u = v ∨ lexLt u v

private theorem lexLt_irrefl {p : ℕ} (u : Fin p → ℝ) : ¬ lexLt u u :=
  fun ⟨_, _, hlt⟩ => lt_irrefl _ hlt

private theorem lexLt_asymm {p : ℕ} {u v : Fin p → ℝ} (h : lexLt u v) : ¬ lexLt v u := by
  rintro ⟨t2, h2, hlt2⟩
  rcases h with ⟨t1, h1, hlt1⟩
  rcases lt_trichotomy t1 t2 with hlt | rfl | hgt
  · linarith [h2 t1 hlt]
  · linarith
  · linarith [h1 t2 hgt]

private theorem lexLt_trans {p : ℕ} {u v w : Fin p → ℝ} (h1 : lexLt u v) (h2 : lexLt v w) :
    lexLt u w := by
  rcases h1 with ⟨t1, heq1, hlt1⟩
  rcases h2 with ⟨t2, heq2, hlt2⟩
  rcases le_total t1 t2 with hle | hle
  · refine ⟨t1, fun s hs => (heq1 s hs).trans (heq2 s (hs.trans_le hle)), ?_⟩
    rcases hle.lt_or_eq with hlt | rfl
    · exact hlt1.trans_eq (heq2 t1 hlt)
    · exact hlt1.trans hlt2
  · refine ⟨t2, fun s hs => (heq1 s (hs.trans_le hle)).trans (heq2 s hs), ?_⟩
    rcases hle.lt_or_eq with hlt | rfl
    · exact (heq1 t2 hlt).trans_lt hlt2
    · exact hlt1.trans hlt2

private theorem lexLe_trans {p : ℕ} {u v w : Fin p → ℝ} (h1 : lexLe u v) (h2 : lexLe v w) :
    lexLe u w := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (lexLt_trans h1 h2)

private theorem lexLt_or_eq_or_gt {p : ℕ} (u v : Fin p → ℝ) :
    lexLt u v ∨ u = v ∨ lexLt v u := by
  classical
  by_cases h : u = v
  · exact Or.inr (Or.inl h)
  · have hne : (Finset.univ.filter fun t : Fin p => u t ≠ v t).Nonempty := by
      rcases Function.ne_iff.1 h with ⟨t, ht⟩
      exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ t, ht⟩⟩
    let t := (Finset.univ.filter fun s : Fin p => u s ≠ v s).min' hne
    have ht_mem : u t ≠ v t := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
    have ht_min : ∀ s : Fin p, s < t → u s = v s := fun s hs => by
      by_contra hne_s
      exact not_lt_of_ge (Finset.min'_le _ s (Finset.mem_filter.2 ⟨Finset.mem_univ s, hne_s⟩)) hs
    rcases lt_or_gt_of_ne ht_mem with hlt | hgt
    · exact Or.inl ⟨t, ht_min, hlt⟩
    · exact Or.inr (Or.inr ⟨t, fun s hs => (ht_min s hs).symm, hgt⟩)

private theorem lexLe_total {p : ℕ} (u v : Fin p → ℝ) : lexLe u v ∨ lexLe v u := by
  rcases lexLt_or_eq_or_gt u v with h | rfl | h
  · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inr (Or.inr h)

private theorem lexLe_antisymm {p : ℕ} {u v : Fin p → ℝ} (h1 : lexLe u v) (h2 : lexLe v u) :
    u = v := by
  rcases h1 with rfl | h1
  · rfl
  · rcases h2 with rfl | h2
    · rfl
    · exact absurd h2 (lexLt_asymm h1)

private theorem lexLt_add_left {p : ℕ} {u v : Fin p → ℝ} (w : Fin p → ℝ) (h : lexLt u v) :
    lexLt (u + w) (v + w) := by
  rcases h with ⟨t, heq, hlt⟩
  exact ⟨t, fun s hs => by simp [heq s hs], by simp [hlt]⟩

private theorem lexLe_add_of_lexLe {p : ℕ} {u₁ v₁ u₂ v₂ : Fin p → ℝ}
    (h1 : lexLe u₁ v₁) (h2 : lexLe u₂ v₂) : lexLe (u₁ + u₂) (v₁ + v₂) := by
  have step1 : lexLe (u₁ + u₂) (v₁ + u₂) := by
    rcases h1 with rfl | h1
    · exact Or.inl rfl
    · exact Or.inr (lexLt_add_left u₂ h1)
  have step2 : lexLe (v₁ + u₂) (v₁ + v₂) := by
    rw [add_comm v₁ u₂, add_comm v₁ v₂]
    rcases h2 with rfl | h2
    · exact Or.inl rfl
    · exact Or.inr (lexLt_add_left v₁ h2)
  exact lexLe_trans step1 step2

private theorem lexLe_smul_of_nonneg {p : ℕ} {α : ℝ} (hα : 0 ≤ α) {u v : Fin p → ℝ}
    (h : lexLe u v) : lexLe (α • u) (α • v) := by
  rcases hα.eq_or_lt with rfl | hpos
  · simp [lexLe]
  · rcases h with rfl | ⟨t, heq, hlt⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨t, fun s hs => by simp [heq s hs], by
        simpa only [Pi.smul_apply, smul_eq_mul] using mul_lt_mul_of_pos_left hlt hpos⟩

private theorem lexLe_sub_iff {p : ℕ} {u v : Fin p → ℝ} : lexLe 0 (u - v) ↔ lexLe v u :=
  ⟨fun h => by simpa [sub_add_cancel] using lexLe_add_of_lexLe h (Or.inl (rfl : v = v)),
   fun h => by simpa [sub_eq_add_neg] using lexLe_add_of_lexLe h (Or.inl (rfl : -v = -v))⟩

private theorem lexLe_zero_head_nonneg {r : ℕ} {v : Fin (r + 1) → ℝ} (h : lexLe 0 v) :
    0 ≤ v 0 := by
  rcases h with rfl | ⟨t, heq, hlt⟩
  · exact le_rfl
  · rcases eq_or_ne t 0 with rfl | hne
    · exact hlt.le
    · have h0 := heq 0 (Fin.pos_of_ne_zero hne)
      simp only [Pi.zero_apply] at h0
      linarith

private theorem exists_lexMin {α : Type*} {p : ℕ} (S : Finset α) (hS : S.Nonempty)
    (f : α → Fin p → ℝ) :
    ∃ a ∈ S, ∀ b ∈ S, lexLe (f a) (f b) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert x s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨x, Finset.mem_singleton_self x, fun b hb => by
        rw [Finset.mem_singleton.1 hb]; exact Or.inl rfl⟩
    · obtain ⟨a, ha, hamin⟩ := ih hs
      rcases lexLe_total (f x) (f a) with hxa | hax
      · exact ⟨x, Finset.mem_insert_self x s, fun b hb =>
          (Finset.mem_insert.1 hb).elim (fun h => h ▸ Or.inl rfl)
            (fun hbs => lexLe_trans hxa (hamin b hbs))⟩
      · exact ⟨a, Finset.mem_insert_of_mem ha, fun b hb =>
          (Finset.mem_insert.1 hb).elim (fun h => h ▸ hax) (hamin b)⟩

/-! ### Cardinal (Feasible) Bases and Pivoting -/

section Cardinal

variable {r c : ℕ}

private abbrev ScarfCol (r c : ℕ) := Fin r ⊕ Fin c

private def augMatrix (Q : Matrix (Fin r) (Fin c) ℝ) : Matrix (Fin r) (ScarfCol r c) ℝ :=
  Matrix.of fun i col =>
    match col with
    | Sum.inl s => if i = s then 1 else 0
    | Sum.inr j => Q i j

private def rhsMatrix (d : Fin r → ℝ) : Matrix (Fin r) (Fin (r + 1)) ℝ :=
  Matrix.of fun i t => Fin.cases (d i) (fun s => if i = s then 1 else 0) t

private def IsFeasBasis (A : Matrix (Fin r) (ScarfCol r c) ℝ)
    (D : Matrix (Fin r) (Fin (r + 1)) ℝ) (B : Finset (ScarfCol r c)) : Prop :=
  B.card = r ∧
    (∀ w : ScarfCol r c → ℝ, (∀ k, k ∉ B → w k = 0) → A *ᵥ w = 0 → w = 0) ∧
    ∃ X : Matrix (ScarfCol r c) (Fin (r + 1)) ℝ,
      (∀ k, k ∉ B → X k = 0) ∧ A * X = D ∧ ∀ k ∈ B, lexLe 0 (X k)

private theorem isFeasBasis_allSlacks (Q : Matrix (Fin r) (Fin c) ℝ) (d : Fin r → ℝ)
    (hd : ∀ i, 0 ≤ d i) :
    IsFeasBasis (augMatrix Q) (rhsMatrix d) (Finset.univ.image Sum.inl) := by
  classical
  refine ⟨by rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
      Fintype.card_fin], ?_, ?_⟩
  · intro w hw hAw
    ext col
    cases col with
    | inl i =>
      have hi := congrFun hAw i
      simp only [mulVec, dotProduct, augMatrix, Matrix.of_apply, Pi.zero_apply] at hi
      rw [Fintype.sum_sum_type] at hi
      have hright : ∑ j : Fin c, Q i j * w (Sum.inr j) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hw (Sum.inr j) (by simp), mul_zero]
      rw [hright, add_zero] at hi
      simpa using hi
    | inr j => exact hw (Sum.inr j) (by simp)
  · let X0 : Matrix (ScarfCol r c) (Fin (r + 1)) ℝ := Matrix.of fun col t =>
      match col with
      | Sum.inl s => rhsMatrix d s t
      | Sum.inr _ => 0
    refine ⟨X0, fun col hcol => ?_, ?_, fun col hcol => ?_⟩
    · cases col with
      | inl s => exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ s)) hcol
      | inr j => ext t; simp [X0]
    · ext i t
      simp only [Matrix.mul_apply, augMatrix, X0, Matrix.of_apply]
      rw [Fintype.sum_sum_type]
      simp [Finset.sum_ite_eq]
    · rcases Finset.mem_image.1 hcol with ⟨s, _, rfl⟩
      rcases (hd s).lt_or_eq with hpos | h0
      · exact Or.inr ⟨0, fun u hu => absurd hu (Fin.not_lt_zero u), by
          simpa [X0, rhsMatrix] using hpos⟩
      · refine Or.inr ⟨Fin.succ s, fun u hu => ?_, by simp [X0, rhsMatrix]⟩
        refine Fin.cases ?_ (fun u' hlt => ?_) u hu
        · simp [X0, rhsMatrix, h0]
        · have hne : s ≠ u' := ne_of_gt (Fin.succ_lt_succ_iff.1 hlt)
          simp [X0, rhsMatrix, hne]

private theorem feasBasis_left_inv {Q : Matrix (Fin r) (Fin c) ℝ} {d : Fin r → ℝ}
    {B : Finset (ScarfCol r c)} (hcard : B.card = r)
    {X : Matrix (ScarfCol r c) (Fin (r + 1)) ℝ}
    (hsupp : ∀ k, k ∉ B → X k = 0) (hAX : augMatrix Q * X = rhsMatrix d) :
    ∀ k₁ ∈ B, ∀ k₂ ∈ B,
      ∑ s : Fin r, X k₁ (Fin.succ s) * augMatrix Q s k₂ = if k₁ = k₂ then 1 else 0 := by
  classical
  let AB : Matrix (Fin r) B ℝ := Matrix.of fun i k => augMatrix Q i k.1
  let YB : Matrix B (Fin r) ℝ := Matrix.of fun k s => X k.1 (Fin.succ s)
  have hmul : AB * YB = 1 := by
    ext i s
    have h := congrFun (congrFun hAX i) (Fin.succ s)
    simp only [Matrix.mul_apply, AB, YB, Matrix.of_apply, Matrix.one_apply]
    simp only [Matrix.mul_apply, rhsMatrix, Matrix.of_apply, Fin.cases_succ] at h
    rw [← h, Finset.sum_coe_sort B (fun k => augMatrix Q i k * X k (Fin.succ s))]
    exact Finset.sum_subset (Finset.subset_univ B) fun k _ hk => by
      rw [congrFun (hsupp k hk) (Fin.succ s), Pi.zero_apply, mul_zero]
  have hmul' : YB * AB = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq (Fin r) B ℝ (by simp [hcard])).1 hmul
  intro k₁ hk₁ k₂ hk₂
  have h := congrFun (congrFun hmul' ⟨k₁, hk₁⟩) ⟨k₂, hk₂⟩
  simpa [Matrix.mul_apply, AB, YB, Matrix.one_apply] using h

private theorem feasBasis_row_lexPos {Q : Matrix (Fin r) (Fin c) ℝ} {d : Fin r → ℝ}
    {B : Finset (ScarfCol r c)} (hcard : B.card = r)
    {X : Matrix (ScarfCol r c) (Fin (r + 1)) ℝ}
    (hsupp : ∀ k, k ∉ B → X k = 0) (hAX : augMatrix Q * X = rhsMatrix d)
    (hlex : ∀ k ∈ B, lexLe 0 (X k)) {k : ScarfCol r c} (hk : k ∈ B) :
    lexLt 0 (X k) := by
  have hne : X k ≠ 0 := fun h0 => by
    have h := feasBasis_left_inv hcard hsupp hAX k hk k hk
    simp [h0] at h
  exact (hlex k hk).resolve_left hne.symm

private theorem feasBasis_rows_not_prop {Q : Matrix (Fin r) (Fin c) ℝ} {d : Fin r → ℝ}
    {B : Finset (ScarfCol r c)} (hcard : B.card = r)
    {X : Matrix (ScarfCol r c) (Fin (r + 1)) ℝ}
    (hsupp : ∀ k, k ∉ B → X k = 0) (hAX : augMatrix Q * X = rhsMatrix d)
    {k₁ k₂ : ScarfCol r c} (hk₁ : k₁ ∈ B) (hk₂ : k₂ ∈ B) (hne : k₁ ≠ k₂)
    {α β : ℝ} (hα : α ≠ 0) : α • X k₁ ≠ β • X k₂ := by
  intro heq
  have h1 := feasBasis_left_inv hcard hsupp hAX k₁ hk₁ k₁ hk₁
  have h2 := feasBasis_left_inv hcard hsupp hAX k₂ hk₂ k₁ hk₁
  simp only [↓reduceIte, hne.symm] at h1 h2
  have hsum : ∑ s : Fin r, (α * X k₁ (Fin.succ s)) * augMatrix Q s k₁ =
      ∑ s : Fin r, (β * X k₂ (Fin.succ s)) * augMatrix Q s k₁ :=
    Finset.sum_congr rfl fun s _ => by
      have hs := congrFun heq (Fin.succ s)
      simp only [Pi.smul_apply, smul_eq_mul] at hs
      rw [hs]
  simp only [mul_assoc, ← Finset.mul_sum, h1, h2, mul_one, mul_zero] at hsum
  exact hα hsum

private theorem augMatrix_nonneg {Q : Matrix (Fin r) (Fin c) ℝ} (hQ : ∀ i j, 0 ≤ Q i j)
    (i : Fin r) (col : ScarfCol r c) : 0 ≤ augMatrix Q i col := by
  cases col with
  | inl s => simp only [augMatrix, Matrix.of_apply]; split_ifs <;> norm_num
  | inr j => exact hQ i j

private theorem augMatrix_col_pos {Q : Matrix (Fin r) (Fin c) ℝ}
    (hcol : ∀ j, ∃ i, 0 < Q i j) (col : ScarfCol r c) :
    ∃ i : Fin r, 0 < augMatrix Q i col := by
  cases col with
  | inl s => exact ⟨s, by simp [augMatrix]⟩
  | inr j => exact hcol j

/-- **Cardinal Pivot Theorem**: Given a lex-feasible basis `B` and an entering column `col ∉ B`,
the `(r + 1)`-set `insert col B` contains a unique other lex-feasible basis `B' ≠ B`. -/
private theorem cardinal_pivot {Q : Matrix (Fin r) (Fin c) ℝ} {d : Fin r → ℝ}
    (hQ : ∀ i j, 0 ≤ Q i j) (hcol : ∀ j, ∃ i, 0 < Q i j)
    {B : Finset (ScarfCol r c)} (hB : IsFeasBasis (augMatrix Q) (rhsMatrix d) B)
    {col : ScarfCol r c} (hcolB : col ∉ B) :
    ∃! B' : Finset (ScarfCol r c),
      IsFeasBasis (augMatrix Q) (rhsMatrix d) B' ∧ B' ⊆ insert col B ∧ B' ≠ B := by
  classical
  set A := augMatrix Q
  set D := rhsMatrix d
  rcases hB with ⟨hcard, hli, X, hXsupp, hAX, hXlex⟩
  let y : ScarfCol r c → ℝ := fun k =>
    if k ∈ B then ∑ s : Fin r, X k (Fin.succ s) * A s col else 0
  have hysupp : ∀ k, k ∉ B → y k = 0 := fun k hk => by simp [y, hk]
  have hAy : A *ᵥ y = fun i => A i col := by
    ext i
    simp only [mulVec, dotProduct, y]
    rw [← Finset.sum_subset (Finset.subset_univ B) (fun k _ hk => by simp [hk])]
    calc
      ∑ k ∈ B, A i k * (if k ∈ B then ∑ s : Fin r, X k (Fin.succ s) * A s col else 0)
          = ∑ k ∈ B, ∑ s : Fin r, (A i k * X k (Fin.succ s)) * A s col :=
            Finset.sum_congr rfl fun k hk => by
              rw [ite_eq_left hk, Finset.mul_sum]
              exact Finset.sum_congr rfl fun s _ => (mul_assoc _ _ _).symm
      _ = ∑ s : Fin r, (∑ k ∈ B, A i k * X k (Fin.succ s)) * A s col := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun s _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ s : Fin r, (if i = s then 1 else 0) * A s col := by
            refine Finset.sum_congr rfl fun s _ => ?_
            have h := congrFun (congrFun hAX i) (Fin.succ s)
            simp only [Matrix.mul_apply, D, rhsMatrix, Matrix.of_apply, Fin.cases_succ] at h
            rw [← h]
            congr 1
            exact Finset.sum_subset (Finset.subset_univ B) fun k _ hk => by
              rw [congrFun (hXsupp k hk) (Fin.succ s), Pi.zero_apply, mul_zero]
      _ = A i col := by simp
  have hPne : (B.filter fun k => 0 < y k).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hyle : ∀ k ∈ B, y k ≤ 0 := fun k hk => by
      by_contra hlt
      exact Finset.notMem_empty k (hemp ▸ Finset.mem_filter.2 ⟨hk, not_le.1 hlt⟩)
    obtain ⟨i₀, hi₀⟩ := augMatrix_col_pos hcol col
    have hsum_nonpos : (A *ᵥ y) i₀ ≤ 0 := by
      simp only [mulVec, dotProduct]
      rw [← Finset.sum_subset (Finset.subset_univ B) (fun k _ hk => by simp [hysupp k hk])]
      exact Finset.sum_nonpos fun k hk =>
        mul_nonpos_of_nonneg_of_nonpos (augMatrix_nonneg hQ i₀ k) (hyle k hk)
    linarith [congrFun hAy i₀]
  set P : Finset (ScarfCol r c) := B.filter fun k => 0 < y k
  obtain ⟨k₀, hk₀P, hk₀min⟩ := exists_lexMin P hPne (fun k => (y k)⁻¹ • X k)
  have hk₀B : k₀ ∈ B := (Finset.mem_filter.1 hk₀P).1
  have hyk₀ : 0 < y k₀ := (Finset.mem_filter.1 hk₀P).2
  let B' : Finset (ScarfCol r c) := insert col (B.erase k₀)
  let r₀ : Fin (r + 1) → ℝ := (y k₀)⁻¹ • X k₀
  let X' : Matrix (ScarfCol r c) (Fin (r + 1)) ℝ := fun k =>
    if k = col then r₀ else if k ∈ B.erase k₀ then X k - y k • r₀ else 0
  have hcol_not_er : col ∉ B.erase k₀ := fun h => hcolB (Finset.mem_of_mem_erase h)
  have hB'card : B'.card = r := by
    rw [Finset.card_insert_of_notMem hcol_not_er, Finset.card_erase_of_mem hk₀B, hcard]
    have hpos : 0 < r := hcard ▸ Finset.card_pos.2 ⟨k₀, hk₀B⟩
    omega
  have hB'sub : B' ⊆ insert col B := Finset.insert_subset_insert col (Finset.erase_subset k₀ B)
  have hB'ne : B' ≠ B := fun h => hcolB (h ▸ Finset.mem_insert_self col _)
  have hB'li : ∀ w : ScarfCol r c → ℝ, (∀ k, k ∉ B' → w k = 0) → A *ᵥ w = 0 → w = 0 := by
    intro w hw hAw
    let u : ScarfCol r c → ℝ := fun k => (if k = col then 0 else w k) + w col * y k
    have husupp : ∀ k, k ∉ B → u k = 0 := by
      intro k hk
      by_cases hkc : k = col
      · simp [u, hkc, hysupp col hcolB]
      · have hkB' : k ∉ B' := fun h =>
          (Finset.mem_insert.1 h).elim hkc fun h' => hk (Finset.mem_of_mem_erase h')
        simp [u, hkc, hw k hkB', hysupp k hk]
    have hAu : A *ᵥ u = 0 := by
      ext i
      have h1 := congrFun hAw i
      have h2 := congrFun hAy i
      simp only [mulVec, dotProduct, Pi.zero_apply] at h1 h2 ⊢
      have hsplit : ∑ k, A i k * u k =
          (∑ k, A i k * (if k = col then 0 else w k)) + w col * (∑ k, A i k * y k) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by dsimp only [u]; ring
      rw [hsplit, h2]
      have hsum_w : (∑ k, A i k * (if k = col then 0 else w k)) + w col * A i col =
          ∑ k, A i k * w k := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ col),
          ← Finset.add_sum_erase _ (fun k => A i k * w k) (Finset.mem_univ col)]
        simp only [↓reduceIte, mul_zero, zero_add]
        rw [add_comm, mul_comm (w col) (A i col)]
        congr 1
        exact Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_erase.1 hk).1]
      linarith
    have hu0 : u = 0 := hli u husupp hAu
    have hk₀_ne_col : k₀ ≠ col := fun h => hcolB (h ▸ hk₀B)
    have hk₀_not_B' : k₀ ∉ B' := by simp [B', hk₀_ne_col]
    have huk₀ := congrFun hu0 k₀
    simp only [u, hk₀_ne_col, ↓reduceIte, hw k₀ hk₀_not_B', zero_add, Pi.zero_apply] at huk₀
    have hwcol0 : w col = 0 := (mul_eq_zero.1 huk₀).resolve_right hyk₀.ne'
    ext k
    by_cases hkc : k = col
    · simp [hkc, hwcol0]
    · have huk := congrFun hu0 k
      simp only [u, hkc, ↓reduceIte, hwcol0, zero_mul, add_zero, Pi.zero_apply] at huk
      exact huk
  have hX'supp : ∀ k, k ∉ B' → X' k = 0 := by
    intro k hk
    have h1 : k ≠ col := fun h => hk (h ▸ Finset.mem_insert_self col _)
    have h2 : k ∉ B.erase k₀ := fun h => hk (Finset.mem_insert_of_mem h)
    simp only [X', h1, h2, ↓reduceIte]
  have hAX' : A * X' = D := by
    ext i t
    have h1 := congrFun (congrFun hAX i) t
    have h2 := congrFun hAy i
    simp only [Matrix.mul_apply] at h1 ⊢
    simp only [mulVec, dotProduct] at h2
    have hX'_on_B (k : ScarfCol r c) (hk : k ∈ B) : X' k t = X k t - y k * r₀ t := by
      have hne : k ≠ col := fun h => hcolB (h ▸ hk)
      by_cases hkk₀ : k = k₀
      · subst hkk₀
        have hnot : k ∉ B.erase k := Finset.notMem_erase k B
        simp only [X', hne, hnot, ↓reduceIte, Pi.zero_apply, r₀, Pi.smul_apply, smul_eq_mul]
        rw [mul_inv_cancel_left₀ hyk₀.ne', sub_self]
      · have hker : k ∈ B.erase k₀ := Finset.mem_erase.2 ⟨hkk₀, hk⟩
        simp only [X', hne, hker, ↓reduceIte, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hsum_univ : ∑ k, A i k * X' k t = A i col * r₀ t + ∑ k ∈ B, A i k * X' k t := by
      rw [← Finset.sum_subset (Finset.subset_univ (insert col B))]
      · rw [Finset.sum_insert hcolB]; simp [X']
      · intro k _ hk
        have hkB' : k ∉ B' := fun h => hk (hB'sub h)
        rw [congrFun (hX'supp k hkB') t, Pi.zero_apply, mul_zero]
    rw [hsum_univ]
    have hsumB : ∑ k ∈ B, A i k * X' k t =
        (∑ k ∈ B, A i k * X k t) - (∑ k ∈ B, A i k * y k) * r₀ t := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k hk => by rw [hX'_on_B k hk]; ring
    rw [hsumB]
    have hAXB : ∑ k ∈ B, A i k * X k t = D i t := by
      rw [← h1]
      exact Finset.sum_subset (Finset.subset_univ B) fun k _ hk => by
        rw [congrFun (hXsupp k hk) t, Pi.zero_apply, mul_zero]
    have hAyB : ∑ k ∈ B, A i k * y k = A i col := by
      rw [← h2]
      exact Finset.sum_subset (Finset.subset_univ B) fun k _ hk => by
        rw [hysupp k hk, mul_zero]
    rw [hAXB, hAyB]; ring
  have hX'lex : ∀ k ∈ B', lexLe 0 (X' k) := by
    intro k hk
    rcases Finset.mem_insert.1 hk with rfl | hker
    · simp only [X', ↓reduceIte]
      simpa only [smul_zero] using lexLe_smul_of_nonneg (inv_nonneg.2 hyk₀.le) (hXlex k₀ hk₀B)
    · have hne : k ≠ col := fun h => hcol_not_er (h ▸ hker)
      have hkB : k ∈ B := Finset.mem_of_mem_erase hker
      simp only [X', hne, ↓reduceIte, hker]
      rcases le_or_gt (y k) 0 with hyle | hypos
      · rw [sub_eq_add_neg, ← neg_smul]
        have hr0 : lexLe 0 r₀ := by
          simpa only [smul_zero] using lexLe_smul_of_nonneg (inv_nonneg.2 hyk₀.le) (hXlex k₀ hk₀B)
        have h2 : lexLe 0 ((-y k) • r₀) := by
          simpa only [smul_zero] using lexLe_smul_of_nonneg (neg_nonneg.2 hyle) hr0
        simpa using lexLe_add_of_lexLe (hXlex k hkB) h2
      · rw [lexLe_sub_iff]
        have hkP : k ∈ P := Finset.mem_filter.2 ⟨hkB, hypos⟩
        have hle := lexLe_smul_of_nonneg hypos.le (hk₀min k hkP)
        simpa [r₀, smul_smul, mul_inv_cancel₀ hypos.ne'] using hle
  refine ⟨B', ⟨⟨hB'card, hB'li, X', hX'supp, hAX', hX'lex⟩, hB'sub, hB'ne⟩, ?_⟩
  rintro B'' ⟨⟨hB''card, _, X'', hX''supp, hAX'', hX''lex⟩, hB''sub, hB''ne⟩
  have hcol_mem : col ∈ B'' := by
    by_contra hnot
    have hsubB : B'' ⊆ B := fun k hk =>
      (Finset.mem_insert.1 (hB''sub hk)).resolve_left fun heq => hnot (heq ▸ hk)
    exact hB''ne (Finset.eq_of_subset_of_card_le hsubB (by omega))
  have hex_drop : ∃ k₂ ∈ B, k₂ ∉ B'' := by
    by_contra hall
    push Not at hall
    have hle := Finset.card_le_card (Finset.insert_subset hcol_mem hall)
    rw [Finset.card_insert_of_notMem hcolB, hcard, hB''card] at hle
    omega
  obtain ⟨k₂, hk₂B, hk₂not⟩ := hex_drop
  have hrel : ∀ k ∈ B, X'' k = X k - y k • X'' col := by
    intro k hk
    ext t
    let v : ScarfCol r c → ℝ := fun j =>
      (X'' j t - X j t) + (if j = col then -X'' col t else y j * X'' col t)
    have hvsupp : ∀ j, j ∉ B → v j = 0 := by
      intro j hj
      by_cases hjc : j = col
      · subst hjc; simp [v, congrFun (hXsupp j hcolB) t]
      · have hjB'' : j ∉ B'' := fun h =>
          hj ((Finset.mem_insert.1 (hB''sub h)).resolve_left hjc)
        simp [v, hjc, congrFun (hX''supp j hjB'') t, congrFun (hXsupp j hj) t, hysupp j hj]
    have hAv : A *ᵥ v = 0 := by
      ext i
      have h1 := congrFun (congrFun hAX'' i) t
      have h2 := congrFun (congrFun hAX i) t
      have h3 := congrFun hAy i
      simp only [Matrix.mul_apply] at h1 h2
      simp only [mulVec, dotProduct, Pi.zero_apply] at h3 ⊢
      have hsum : ∑ j, A i j * v j =
          (∑ j, A i j * X'' j t) - (∑ j, A i j * X j t) - A i col * X'' col t +
          (∑ j, A i j * y j) * X'' col t := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        have hcol_term : A i col * X'' col t =
            ∑ j, A i j * (if j = col then X'' col t else 0) := by simp
        rw [hcol_term, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hjc : j = col
        · subst hjc; simp only [v, ↓reduceIte, hysupp j hcolB, zero_mul, mul_zero]; ring
        · simp only [v, hjc, ↓reduceIte, mul_zero]; ring
      rw [hsum, h1, h2, h3]; ring
    have hvk := congrFun (hli v hvsupp hAv) k
    have hkne : k ≠ col := fun h => hcolB (h ▸ hk)
    simp only [v, hkne, ↓reduceIte, Pi.zero_apply] at hvk
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hXk₂_eq : X k₂ = y k₂ • X'' col := by
    have h := hrel k₂ hk₂B
    rw [hX''supp k₂ hk₂not] at h
    exact sub_eq_zero.1 h.symm
  have hXk₂_pos : lexLt 0 (X k₂) := feasBasis_row_lexPos hcard hXsupp hAX hXlex hk₂B
  have hX''col_pos : lexLt 0 (X'' col) :=
    feasBasis_row_lexPos hB''card hX''supp hAX'' hX''lex hcol_mem
  have hyk₂_pos : 0 < y k₂ := by
    by_contra hle
    have hneg : lexLe (y k₂ • X'' col) 0 := by
      have h1 := lexLe_smul_of_nonneg (neg_nonneg.2 (not_lt.1 hle)) (Or.inr hX''col_pos)
      rw [smul_zero, neg_smul] at h1
      simpa using lexLe_add_of_lexLe h1 (Or.inl (rfl : y k₂ • X'' col = y k₂ • X'' col))
    rw [← hXk₂_eq] at hneg
    rcases hneg with h0 | hlt
    · exact (lexLt_irrefl 0) (h0 ▸ hXk₂_pos)
    · exact lexLt_asymm hXk₂_pos hlt
  have hX''col_eq : X'' col = (y k₂)⁻¹ • X k₂ := by
    rw [hXk₂_eq, smul_smul, inv_mul_cancel₀ hyk₂_pos.ne', one_smul]
  have hk₂P : k₂ ∈ P := Finset.mem_filter.2 ⟨hk₂B, hyk₂_pos⟩
  have hle1 : lexLe ((y k₀)⁻¹ • X k₀) ((y k₂)⁻¹ • X k₂) := hk₀min k₂ hk₂P
  have hle2 : lexLe ((y k₂)⁻¹ • X k₂) ((y k₀)⁻¹ • X k₀) := by
    have h0 : lexLe 0 (X'' k₀) := by
      by_cases hk₀in : k₀ ∈ B''
      · exact hX''lex k₀ hk₀in
      · rw [hX''supp k₀ hk₀in]; exact Or.inl rfl
    rw [hrel k₀ hk₀B, hX''col_eq, lexLe_sub_iff] at h0
    have h1 := lexLe_smul_of_nonneg (inv_nonneg.2 hyk₀.le) h0
    simpa [smul_smul, ← mul_assoc, inv_mul_cancel₀ hyk₀.ne'] using h1
  have hrat_eq := lexLe_antisymm hle1 hle2
  have hk₂_eq_k₀ : k₂ = k₀ := by
    by_contra hne
    exact feasBasis_rows_not_prop hcard hXsupp hAX hk₀B hk₂B (Ne.symm hne)
      (inv_ne_zero hyk₀.ne') hrat_eq
  subst hk₂_eq_k₀
  have hsubB' : B'' ⊆ B' := fun k hk => by
    rcases Finset.mem_insert.1 (hB''sub hk) with heq | hkB
    · subst heq; exact Finset.mem_insert_self k _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun h => hk₂not (h ▸ hk), hkB⟩)
  exact Finset.eq_of_subset_of_card_le hsubB' (by rw [hB'card, hB''card])

end Cardinal

/-! ### Ordinal (Dominating) Bases and Pivoting -/

section Ordinal

variable {r c : ℕ}

private noncomputable def scarfRank (Q : Matrix (Fin r) (Fin c) ℝ) (pref : Fin r → WeakPref (Fin c))
    (i : Fin r) : ScarfCol r c → ℕ
  | Sum.inl s => if s = i then 0 else 2 * c + 1 + s.val
  | Sum.inr j => by
      classical
      exact if 0 < Q i j then
        1 + (Finset.univ.filter fun k : Fin c => 0 < Q i k ∧ (pref i).gt j k).card
      else c + 1 + j.val

private theorem posRank_lt_card {Q : Matrix (Fin r) (Fin c) ℝ} (pref : Fin r → WeakPref (Fin c))
    (i : Fin r) (j : Fin c) [DecidablePred fun k : Fin c => 0 < Q i k ∧ (pref i).gt j k] :
    (Finset.univ.filter fun k : Fin c => 0 < Q i k ∧ (pref i).gt j k).card < c := by
  have hnot : j ∉ Finset.univ.filter fun k : Fin c => 0 < Q i k ∧ (pref i).gt j k := by
    simp [WeakPref.gt_irrefl]
  have hne : (Finset.univ.filter fun k : Fin c => 0 < Q i k ∧ (pref i).gt j k) ≠ Finset.univ :=
    fun heq => hnot (heq.symm ▸ Finset.mem_univ j)
  simpa [Fintype.card_fin] using Finset.card_lt_card (Finset.ssubset_univ_iff.2 hne)

private theorem scarfRank_pos_lt_le {Q : Matrix (Fin r) (Fin c) ℝ} (pref : Fin r → WeakPref (Fin c))
    (hstrict : ∀ i j k, 0 < Q i j → 0 < Q i k → (pref i).ge j k → (pref i).ge k j → j = k)
    (i : Fin r) {j₁ j₂ : Fin c} (h1 : 0 < Q i j₁) (h2 : 0 < Q i j₂) :
    scarfRank Q pref i (Sum.inr j₁) ≤ scarfRank Q pref i (Sum.inr j₂) ↔ (pref i).ge j₂ j₁ := by
  classical
  have hsub_of_gt : ∀ {a b : Fin c}, 0 < Q i a → 0 < Q i b → (pref i).gt b a →
      scarfRank Q pref i (Sum.inr a) < scarfRank Q pref i (Sum.inr b) := by
    intro a b ha hb hgt
    simp only [scarfRank, ha, hb, ↓reduceIte]
    refine Nat.add_lt_add_left (Finset.card_lt_card ⟨fun k hk => ?_, fun hsub => ?_⟩) 1
    · rcases Finset.mem_filter.1 hk with ⟨_, hkpos, hkgt⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ k, hkpos, (pref i).gt_trans hgt hkgt⟩
    · have ha_mem : a ∈ Finset.univ.filter fun k : Fin c => 0 < Q i k ∧ (pref i).gt b k :=
        Finset.mem_filter.2 ⟨Finset.mem_univ a, ha, hgt⟩
      exact (pref i).gt_irrefl a (Finset.mem_filter.1 (hsub ha_mem)).2.2
  constructor
  · intro hle
    by_contra hnot
    exact not_lt_of_ge hle (hsub_of_gt h2 h1 ((pref i).not_ge_iff_gt.1 hnot))
  · intro hge
    by_cases hrev : (pref i).ge j₁ j₂
    · rw [hstrict i j₂ j₁ h2 h1 hge hrev]
    · exact (hsub_of_gt h1 h2 (((pref i).gt_iff j₂ j₁).2 ⟨hge, hrev⟩)).le

private theorem scarfRank_injective {Q : Matrix (Fin r) (Fin c) ℝ} (pref : Fin r → WeakPref (Fin c))
    (hstrict : ∀ i j k, 0 < Q i j → 0 < Q i k → (pref i).ge j k → (pref i).ge k j → j = k)
    (i : Fin r) : Function.Injective (scarfRank Q pref i) := by
  classical
  intro a b hab
  cases a with
  | inl s1 =>
    cases b with
    | inl s2 =>
      by_cases h1 : s1 = i <;> by_cases h2 : s2 = i
      · simp [h1, h2]
      · simp only [scarfRank, h1, h2, ↓reduceIte] at hab; omega
      · simp only [scarfRank, h1, h2, ↓reduceIte] at hab; omega
      · simp only [scarfRank, h1, h2, ↓reduceIte] at hab
        exact congrArg Sum.inl (Fin.ext (by omega))
    | inr j2 =>
      have := posRank_lt_card (Q := Q) pref i j2; have := j2.isLt
      by_cases h1 : s1 = i <;> by_cases h2 : 0 < Q i j2 <;>
        (simp only [scarfRank, h1, h2, ↓reduceIte] at hab; omega)
  | inr j1 =>
    cases b with
    | inl s2 =>
      have := posRank_lt_card (Q := Q) pref i j1; have := j1.isLt
      by_cases h1 : 0 < Q i j1 <;> by_cases h2 : s2 = i <;>
        (simp only [scarfRank, h1, h2, ↓reduceIte] at hab; omega)
    | inr j2 =>
      have := posRank_lt_card (Q := Q) pref i j1; have := posRank_lt_card (Q := Q) pref i j2
      by_cases h1 : 0 < Q i j1 <;> by_cases h2 : 0 < Q i j2
      · exact congrArg Sum.inr (hstrict i j1 j2 h1 h2
          ((scarfRank_pos_lt_le pref hstrict i h2 h1).1 (le_of_eq hab.symm))
          ((scarfRank_pos_lt_le pref hstrict i h1 h2).1 (le_of_eq hab)))
      · simp only [scarfRank, h1, h2, ↓reduceIte] at hab; omega
      · simp only [scarfRank, h1, h2, ↓reduceIte] at hab; omega
      · simp only [scarfRank, h1, h2, ↓reduceIte] at hab
        exact congrArg Sum.inr (Fin.ext (by omega))

private theorem scarfRank_inl_self {Q : Matrix (Fin r) (Fin c) ℝ}
    (pref : Fin r → WeakPref (Fin c)) (i : Fin r) :
    scarfRank Q pref i (Sum.inl i) = 0 := by
  simp [scarfRank]

private theorem scarfRank_inr_lt_inl_ne {Q : Matrix (Fin r) (Fin c) ℝ}
    (pref : Fin r → WeakPref (Fin c)) (i s : Fin r) (hne : s ≠ i) (j : Fin c) :
    scarfRank Q pref i (Sum.inr j) < scarfRank Q pref i (Sum.inl s) := by
  classical
  have := posRank_lt_card (Q := Q) pref i j; have := j.isLt
  simp only [scarfRank, hne, ↓reduceIte]
  split_ifs <;> omega

private theorem scarfRank_inr_zero_ge {Q : Matrix (Fin r) (Fin c) ℝ}
    (pref : Fin r → WeakPref (Fin c)) (i : Fin r) (j : Fin c) (h0 : ¬ 0 < Q i j) :
    c + 1 ≤ scarfRank Q pref i (Sum.inr j) := by
  simp only [scarfRank, h0, ↓reduceIte]; omega

private theorem scarfRank_pos_lt_c_add_one {Q : Matrix (Fin r) (Fin c) ℝ}
    (pref : Fin r → WeakPref (Fin c)) (i : Fin r) (j : Fin c) (hpos : 0 < Q i j) :
    scarfRank Q pref i (Sum.inr j) < c + 1 := by
  classical
  have := posRank_lt_card (Q := Q) pref i j
  simp only [scarfRank, hpos, ↓reduceIte]; omega

private def IsDomSet (rank : Fin r → ScarfCol r c → ℕ) (U : Finset (ScarfCol r c)) : Prop :=
  U.card = r ∧ ∀ col : ScarfCol r c, ∃ i : Fin r, ∀ u ∈ U, rank i col ≤ rank i u

private noncomputable def rowMin (rank : Fin r → ScarfCol r c → ℕ)
    (U : Finset (ScarfCol r c)) (hU : U.Nonempty) (i : Fin r) : ScarfCol r c :=
  (Finset.exists_min_image U (rank i) hU).choose

private theorem rowMin_mem (rank : Fin r → ScarfCol r c → ℕ)
    (U : Finset (ScarfCol r c)) (hU : U.Nonempty) (i : Fin r) :
    rowMin rank U hU i ∈ U :=
  (Finset.exists_min_image U (rank i) hU).choose_spec.1

private theorem rowMin_le (rank : Fin r → ScarfCol r c → ℕ)
    (U : Finset (ScarfCol r c)) (hU : U.Nonempty) (i : Fin r) {u : ScarfCol r c} (hu : u ∈ U) :
    rank i (rowMin rank U hU i) ≤ rank i u :=
  (Finset.exists_min_image U (rank i) hU).choose_spec.2 u hu

private theorem rowMin_eq_of_le (rank : Fin r → ScarfCol r c → ℕ)
    (hinj : ∀ i, Function.Injective (rank i))
    (U : Finset (ScarfCol r c)) (hU : U.Nonempty) (i : Fin r) {u : ScarfCol r c} (hu : u ∈ U)
    (hle : ∀ v ∈ U, rank i u ≤ rank i v) : rowMin rank U hU i = u :=
  hinj i (le_antisymm (rowMin_le rank U hU i hu) (hle _ (rowMin_mem rank U hU i)))

private theorem isDomSet_rowMin_bijective {rank : Fin r → ScarfCol r c → ℕ}
    (hinj : ∀ i, Function.Injective (rank i))
    {U : Finset (ScarfCol r c)} (hU : IsDomSet rank U) (hne : U.Nonempty) :
    Function.Bijective (fun i : Fin r => (⟨rowMin rank U hne i, rowMin_mem rank U hne i⟩ : U)) := by
  have hsurj : Function.Surjective (fun i : Fin r =>
      (⟨rowMin rank U hne i, rowMin_mem rank U hne i⟩ : U)) := by
    rintro ⟨u, hu⟩
    obtain ⟨i, hi⟩ := hU.2 u
    exact ⟨i, Subtype.ext (rowMin_eq_of_le rank hinj U hne i hu hi)⟩
  exact (Fintype.bijective_iff_surjective_and_card _).2 ⟨hsurj, by simp [hU.1]⟩

/-- For `U' = allSlacks \ {inl s0}` (assuming `0 < c`), there is a unique dominating `r`-set
containing `U'`. -/
private theorem domSet_unique_of_slacks_erase {Q : Matrix (Fin r) (Fin c) ℝ}
    (pref : Fin r → WeakPref (Fin c))
    (hstrict : ∀ i j k, 0 < Q i j → 0 < Q i k → (pref i).ge j k → (pref i).ge k j → j = k)
    (hc : 0 < c) (s0 : Fin r) :
    let U' : Finset (ScarfCol r c) := (Finset.univ.image Sum.inl).erase (Sum.inl s0)
    ∃! U : Finset (ScarfCol r c), IsDomSet (scarfRank Q pref) U ∧ U' ⊆ U := by
  classical
  intro U'
  have hinj := scarfRank_injective pref hstrict
  have hneC : (Finset.univ : Finset (Fin c)).Nonempty :=
    Finset.univ_nonempty_iff.2 ⟨⟨0, hc⟩⟩
  obtain ⟨jstar, _, hjmax⟩ :=
    Finset.exists_max_image Finset.univ (fun j : Fin c => scarfRank Q pref s0 (Sum.inr j)) hneC
  let U1 : Finset (ScarfCol r c) := insert (Sum.inr jstar) U'
  have hinr_not_U' : Sum.inr jstar ∉ U' := by simp [U']
  have hU1_card : U1.card = r := by
    rw [Finset.card_insert_of_notMem hinr_not_U', Finset.card_erase_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ s0)),
      Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
    have : 0 < r := Fin.pos s0
    omega
  have hU1_dom : IsDomSet (scarfRank Q pref) U1 := by
    refine ⟨hU1_card, fun col => ?_⟩
    cases col with
    | inl s => exact ⟨s, fun u _ => by rw [scarfRank_inl_self]; exact Nat.zero_le _⟩
    | inr j =>
      refine ⟨s0, fun u hu => ?_⟩
      rcases Finset.mem_insert.1 hu with rfl | hu'
      · exact hjmax j (Finset.mem_univ j)
      · rcases Finset.mem_image.1 (Finset.mem_erase.1 hu').2 with ⟨s, _, rfl⟩
        have hsne : s ≠ s0 := fun h => (Finset.mem_erase.1 hu').1 (congrArg Sum.inl h)
        exact (scarfRank_inr_lt_inl_ne pref s0 s hsne j).le
  refine ⟨U1, ⟨hU1_dom, Finset.subset_insert _ _⟩, ?_⟩
  rintro U ⟨hUdom, hU'sub⟩
  have hUne : U.Nonempty := Finset.card_pos.1 (by rw [hUdom.1]; exact Fin.pos s0)
  have hbij := isDomSet_rowMin_bijective hinj hUdom hUne
  have hmin_ne : ∀ s : Fin r, s ≠ s0 → rowMin (scarfRank Q pref) U hUne s = Sum.inl s := by
    intro s hs
    have hmem : Sum.inl s ∈ U := hU'sub (Finset.mem_erase.2
      ⟨fun h => hs (Sum.inl.inj h), Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩)
    exact rowMin_eq_of_le (scarfRank Q pref) hinj U hUne s hmem fun v _ => by
      rw [scarfRank_inl_self]; exact Nat.zero_le _
  let u := rowMin (scarfRank Q pref) U hUne s0
  have huU : u ∈ U := rowMin_mem (scarfRank Q pref) U hUne s0
  have hu_not_U' : u ∉ U' := by
    intro hu'
    rcases Finset.mem_image.1 (Finset.mem_erase.1 hu').2 with ⟨s, _, hs_eq⟩
    have hsne : s ≠ s0 := fun h => (Finset.mem_erase.1 hu').1 (hs_eq ▸ congrArg Sum.inl h)
    have hval : rowMin (scarfRank Q pref) U hUne s0 = rowMin (scarfRank Q pref) U hUne s := by
      rw [hmin_ne s hsne]; exact hs_eq.symm
    exact hsne (hbij.1 (Subtype.ext hval)).symm
  have hinr_dom_s0 : ∀ j : Fin c, scarfRank Q pref s0 (Sum.inr j) ≤ scarfRank Q pref s0 u := by
    intro j
    obtain ⟨i, hi⟩ := hUdom.2 (Sum.inr j)
    by_cases his : i = s0
    · subst his; exact hi u huU
    · have hle := hi (Sum.inl i) (hU'sub (Finset.mem_erase.2
        ⟨fun h => his (Sum.inl.inj h), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩))
      rw [scarfRank_inl_self] at hle
      have hpos : 0 < scarfRank Q pref i (Sum.inr j) := by
        simp only [scarfRank]; split_ifs <;> omega
      omega
  have hu_eq : u = Sum.inr jstar := by
    cases hu_case : u with
    | inl s =>
      by_cases hs : s = s0
      · subst hs
        have hle := hinr_dom_s0 jstar
        rw [hu_case, scarfRank_inl_self] at hle
        have hpos : 0 < scarfRank Q pref s (Sum.inr jstar) := by
          simp only [scarfRank]; split_ifs <;> omega
        omega
      · exact absurd (hu_case ▸ Finset.mem_erase.2
          ⟨fun h => hs (Sum.inl.inj h), Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩) hu_not_U'
    | inr j =>
      have h1 : scarfRank Q pref s0 (Sum.inr jstar) ≤ scarfRank Q pref s0 (Sum.inr j) :=
        hu_case ▸ hinr_dom_s0 jstar
      have h2 := hjmax j (Finset.mem_univ j)
      exact congrArg Sum.inr (Sum.inr.inj (hinj s0 (le_antisymm h2 h1)))
  have hsub : U1 ⊆ U := Finset.insert_subset (hu_eq ▸ huU) hU'sub
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hU1_card, hUdom.1])).symm

/-- **Ordinal Pivot Theorem**: Given a dominating `r`-set `U` and `u0 ∈ U`, if `U.erase u0`
contains at least one non-slack column `Sum.inr j`, then there exists a UNIQUE other dominating
`r`-set `U'' ≠ U` containing `U.erase u0`. -/
private theorem ordinal_pivot {Q : Matrix (Fin r) (Fin c) ℝ} (pref : Fin r → WeakPref (Fin c))
    (hstrict : ∀ i j k, 0 < Q i j → 0 < Q i k → (pref i).ge j k → (pref i).ge k j → j = k)
    {U : Finset (ScarfCol r c)} (hU : IsDomSet (scarfRank Q pref) U)
    {u0 : ScarfCol r c} (hu0 : u0 ∈ U)
    (hnotSlacks : ∃ j : Fin c, Sum.inr j ∈ U.erase u0) :
    ∃! U'' : Finset (ScarfCol r c),
      IsDomSet (scarfRank Q pref) U'' ∧ U.erase u0 ⊆ U'' ∧ U'' ≠ U := by
  classical
  set rank := scarfRank Q pref
  set U' := U.erase u0
  have hinj : ∀ i, Function.Injective (rank i) := scarfRank_injective pref hstrict
  have hUne : U.Nonempty := ⟨u0, hu0⟩
  obtain ⟨j0, hj0⟩ := hnotSlacks
  have hU'ne : U'.Nonempty := ⟨Sum.inr j0, hj0⟩
  have hbij := isDomSet_rowMin_bijective hinj hU hUne
  obtain ⟨i2, hi2_eq⟩ := hbij.2 ⟨u0, hu0⟩
  have hi2 : rowMin rank U hUne i2 = u0 := congrArg Subtype.val hi2_eq
  have hmin_eq_ne : ∀ i : Fin r, i ≠ i2 → rowMin rank U' hU'ne i = rowMin rank U hUne i := by
    intro i hi
    have hmemU' : rowMin rank U hUne i ∈ U' := Finset.mem_erase.2
      ⟨fun heq => hi (hbij.1 (Subtype.ext (heq.trans hi2.symm))), rowMin_mem rank U hUne i⟩
    exact rowMin_eq_of_le rank hinj U' hU'ne i hmemU' fun v hv =>
      rowMin_le rank U hUne i (Finset.mem_of_mem_erase hv)
  let w := rowMin rank U' hU'ne i2
  have hwU' : w ∈ U' := rowMin_mem rank U' hU'ne i2
  have hwU : w ∈ U := Finset.mem_of_mem_erase hwU'
  obtain ⟨i1, hi1_eq⟩ := hbij.2 ⟨w, hwU⟩
  have hi1_U : rowMin rank U hUne i1 = w := congrArg Subtype.val hi1_eq
  have hi1_ne_i2 : i1 ≠ i2 := fun heq =>
    (Finset.mem_erase.1 hwU').1 (hi1_U.symm.trans (heq ▸ hi2))
  have hi1_U' : rowMin rank U' hU'ne i1 = w := (hmin_eq_ne i1 hi1_ne_i2).trans hi1_U
  let R1 : Finset (ScarfCol r c) := Finset.univ.filter fun col =>
    ∀ i : Fin r, i ≠ i1 → rank i (rowMin rank U' hU'ne i) < rank i col
  have hR1ne : R1.Nonempty := by
    refine ⟨Sum.inl i1, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i hi => ?_⟩⟩
    exact lt_of_le_of_lt (rowMin_le rank U' hU'ne i hj0)
      (scarfRank_inr_lt_inl_ne pref i i1 hi.symm j0)
  obtain ⟨u1, hu1R1, hu1max⟩ := Finset.exists_max_image R1 (rank i1) hR1ne
  have hu1_gt : ∀ i : Fin r, i ≠ i1 → rank i (rowMin rank U' hU'ne i) < rank i u1 :=
    (Finset.mem_filter.1 hu1R1).2
  have hu1_not_U' : u1 ∉ U' := by
    intro hu1U'
    obtain ⟨i, hi⟩ := hbij.2 ⟨u1, Finset.mem_of_mem_erase hu1U'⟩
    have hi_val : rowMin rank U hUne i = u1 := congrArg Subtype.val hi
    have hi_ne_i2 : i ≠ i2 := fun heq =>
      (Finset.mem_erase.1 hu1U').1 (hi_val.symm.trans (heq ▸ hi2))
    by_cases hi_i1 : i = i1
    · have hw_eq : w = u1 := hi1_U.symm.trans (hi_i1 ▸ hi_val)
      have hlt : rank i2 w < rank i2 u1 := hu1_gt i2 hi1_ne_i2.symm
      rw [hw_eq] at hlt
      exact lt_irrefl _ hlt
    · have hlt := hu1_gt i hi_i1
      rw [hmin_eq_ne i hi_ne_i2, hi_val] at hlt
      exact lt_irrefl _ hlt
  have hu1_lt_w : rank i1 u1 < rank i1 w := by
    obtain ⟨i, hi⟩ := hU.2 u1
    have hle := hi (rowMin rank U hUne i) (rowMin_mem rank U hUne i)
    by_cases hi_i1 : i = i1
    · subst hi_i1
      rw [hi1_U] at hle
      exact lt_of_le_of_ne hle fun heq => hu1_not_U' (hinj i heq ▸ hwU')
    · by_cases hi_i2 : i = i2
      · subst hi_i2
        have hlt1 : rank i u0 < rank i w := by
          have h1 : rank i u0 ≤ rank i w := hi2 ▸ rowMin_le rank U hUne i hwU
          exact lt_of_le_of_ne h1 fun heq => (Finset.mem_erase.1 hwU').1 (hinj i heq).symm
        have hlt2 : rank i w < rank i u1 := hu1_gt i hi1_ne_i2.symm
        rw [hi2] at hle; omega
      · have hlt := hu1_gt i hi_i1
        rw [hmin_eq_ne i hi_i2] at hlt; omega
  let U'' : Finset (ScarfCol r c) := insert u1 U'
  have hU''card : U''.card = r := by
    rw [Finset.card_insert_of_notMem hu1_not_U', Finset.card_erase_of_mem hu0, hU.1]
    have : 0 < r := hU.1 ▸ Finset.card_pos.2 hUne; omega
  have hU''ne : U'' ≠ U := by
    intro heq
    have hu1_eq_u0 : u1 = u0 := by
      have hu1U : u1 ∈ U := heq ▸ Finset.mem_insert_self u1 U'
      by_contra hne; exact hu1_not_U' (Finset.mem_erase.2 ⟨hne, hu1U⟩)
    have h1 : rank i2 u0 ≤ rank i2 w := hi2 ▸ rowMin_le rank U hUne i2 hwU
    have h2 : rank i2 w < rank i2 u1 := hu1_gt i2 hi1_ne_i2.symm
    rw [hu1_eq_u0] at h2; omega
  have hU''dom : IsDomSet rank U'' := by
    refine ⟨hU''card, fun col => ?_⟩
    by_cases hR : col ∈ R1
    · refine ⟨i1, fun v hv => ?_⟩
      rcases Finset.mem_insert.1 hv with rfl | hv'
      · exact hu1max col hR
      · exact (hu1max col hR).trans (hu1_lt_w.le.trans (hi1_U' ▸ rowMin_le rank U' hU'ne i1 hv'))
    · simp only [R1, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_lt] at hR
      obtain ⟨i, hi_ne, hle⟩ := hR
      refine ⟨i, fun v hv => ?_⟩
      rcases Finset.mem_insert.1 hv with rfl | hv'
      · exact hle.trans (hu1_gt i hi_ne).le
      · exact hle.trans (rowMin_le rank U' hU'ne i hv')
  refine ⟨U'', ⟨hU''dom, Finset.subset_insert _ _, hU''ne⟩, ?_⟩
  rintro V ⟨hVdom, hU'subV, hVne⟩
  have hVne_set : V.Nonempty := hU'ne.mono hU'subV
  have hVbij := isDomSet_rowMin_bijective hinj hVdom hVne_set
  have hex_v : ∃ v ∈ V, v ∉ U' := by
    by_contra hall
    push Not at hall
    have hle := Finset.card_le_card (show V ⊆ U' from fun x hx => hall x hx)
    rw [hVdom.1, Finset.card_erase_of_mem hu0, hU.1] at hle
    have : 0 < r := hU.1 ▸ Finset.card_pos.2 hUne; omega
  obtain ⟨v, hvV, hv_not_U'⟩ := hex_v
  have hV_eq : V = insert v U' := by
    have hcard_ins : (insert v U').card = r := by
      rw [Finset.card_insert_of_notMem hv_not_U', Finset.card_erase_of_mem hu0, hU.1]
      have : 0 < r := hU.1 ▸ Finset.card_pos.2 hUne; omega
    exact (Finset.eq_of_subset_of_card_le (Finset.insert_subset hvV hU'subV)
      (by rw [hcard_ins, hVdom.1])).symm
  obtain ⟨iv, hiv_eq⟩ := hVbij.2 ⟨v, hvV⟩
  have hiv : rowMin rank V hVne_set iv = v := congrArg Subtype.val hiv_eq
  have hVmin_ne : ∀ i : Fin r, i ≠ iv → rowMin rank V hVne_set i = rowMin rank U' hU'ne i := by
    intro i hi
    have hmemV : rowMin rank V hVne_set i ∈ insert v U' := by
      rw [← hV_eq]; exact rowMin_mem rank V hVne_set i
    have hmemU' : rowMin rank V hVne_set i ∈ U' :=
      (Finset.mem_insert.1 hmemV).resolve_left fun heq =>
        hi (hVbij.1 (Subtype.ext (heq.trans hiv.symm)))
    exact (rowMin_eq_of_le rank hinj U' hU'ne i hmemU' fun x hx =>
      rowMin_le rank V hVne_set i (hU'subV hx)).symm
  have hiv_cases : iv = i1 ∨ iv = i2 := by
    by_contra hneither
    push Not at hneither
    have hval : rowMin rank V hVne_set i1 = rowMin rank V hVne_set i2 := by
      rw [hVmin_ne i1 hneither.1.symm, hVmin_ne i2 hneither.2.symm, hi1_U']
    exact hi1_ne_i2 (hVbij.1 (Subtype.ext hval))
  have hv_gt : ∀ i : Fin r, i ≠ iv → rank i (rowMin rank U' hU'ne i) < rank i v := by
    intro i hi
    have hle : rank i (rowMin rank V hVne_set i) ≤ rank i v := rowMin_le rank V hVne_set i hvV
    rw [hVmin_ne i hi] at hle
    exact lt_of_le_of_ne hle fun heq => hv_not_U' (hinj i heq ▸ rowMin_mem rank U' hU'ne i)
  rcases hiv_cases with rfl | rfl
  · have hvR1 : v ∈ R1 := Finset.mem_filter.2 ⟨Finset.mem_univ v, hv_gt⟩
    have hle1 : rank iv v ≤ rank iv u1 := hu1max v hvR1
    have hle2 : rank iv u1 ≤ rank iv v := by
      obtain ⟨i, hi⟩ := hVdom.2 u1
      by_cases hi_iv : i = iv
      · subst hi_iv; exact hi v hvV
      · have h1 := hi (rowMin rank U' hU'ne i) (hU'subV (rowMin_mem rank U' hU'ne i))
        have h2 := hu1_gt i hi_iv; omega
    rw [hV_eq, hinj iv (le_antisymm hle1 hle2)]
  · exfalso
    have hle1 : rank iv u0 ≤ rank iv v := by
      obtain ⟨i, hi⟩ := hVdom.2 u0
      by_cases hi_iv : i = iv
      · subst hi_iv; exact hi v hvV
      · have h1 := hi (rowMin rank U hUne i) (hU'subV (Finset.mem_erase.2
          ⟨fun h => hi_iv (hbij.1 (Subtype.ext (h.trans hi2.symm))), rowMin_mem _ _ _ i⟩))
        have h2 : rank i (rowMin rank U hUne i) < rank i u0 :=
          lt_of_le_of_ne (rowMin_le rank U hUne i hu0) fun heq =>
            hi_iv (hbij.1 (Subtype.ext ((hinj i heq).trans hi2.symm)))
        omega
    have hle2 : rank iv v ≤ rank iv u0 := by
      obtain ⟨i, hi⟩ := hU.2 v
      by_cases hi_iv : i = iv
      · subst hi_iv; exact hi u0 hu0
      · have h1 := hi (rowMin rank U hUne i) (rowMin_mem rank U hUne i)
        have h2 := hv_gt i hi_iv
        rw [hmin_eq_ne i hi_iv] at h2; omega
    apply hVne
    rw [hV_eq, hinj iv (le_antisymm hle2 hle1), Finset.insert_erase hu0]

end Ordinal

/-! ### Main Scarf Parity Theorem and Extraction -/

private theorem scarf_exists_common_basis {r c : ℕ} (Q : Matrix (Fin r) (Fin c) ℝ)
    (d : Fin r → ℝ) (pref : Fin r → WeakPref (Fin c))
    (hQ : ∀ i j, 0 ≤ Q i j) (hcol : ∀ j, ∃ i, 0 < Q i j) (hd : ∀ i, 0 ≤ d i)
    (hstrict : ∀ i j k, 0 < Q i j → 0 < Q i k → (pref i).ge j k → (pref i).ge k j → j = k)
    (hc : 0 < c) :
    ∃ B : Finset (ScarfCol r c),
      IsFeasBasis (augMatrix Q) (rhsMatrix d) B ∧ IsDomSet (scarfRank Q pref) B := by
  classical
  obtain ⟨i0, _⟩ := hcol ⟨0, hc⟩
  let s0 : Fin r := ⟨0, Fin.pos i0⟩
  set A := augMatrix Q
  set D := rhsMatrix d
  set rank := scarfRank Q pref
  by_contra hnone
  push Not at hnone
  let V : Finset (Finset (ScarfCol r c) × Finset (ScarfCol r c)) :=
    Finset.univ.filter fun p =>
      IsFeasBasis A D p.1 ∧ IsDomSet rank p.2 ∧
        Sum.inl s0 ∈ p.1 ∧ Sum.inl s0 ∉ p.2 ∧ p.1.erase (Sum.inl s0) ⊆ p.2
  have hcard_next : ∀ p ∈ V, ∃! B', IsFeasBasis A D B' ∧ (B', p.2) ∈ V ∧ B' ≠ p.1 := by
    intro p hp
    rcases (Finset.mem_filter.1 hp).2 with ⟨hBp, hUp, hs0B, hs0U, herSub⟩
    have hex_u : ∃ u ∈ p.2, u ∉ p.1 := by
      by_contra hall; push Not at hall
      exact hs0U ((Finset.eq_of_subset_of_card_le hall (by rw [hUp.1, hBp.1])) ▸ hs0B)
    obtain ⟨u, huU, huB⟩ := hex_u
    have hU_eq : p.2 = insert u (p.1.erase (Sum.inl s0)) := by
      have hcard_ins : (insert u (p.1.erase (Sum.inl s0))).card = r := by
        rw [Finset.card_insert_of_notMem (fun h => huB (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem hs0B, hBp.1]
        have := Fin.pos i0; omega
      exact (Finset.eq_of_subset_of_card_le (Finset.insert_subset huU herSub)
        (by rw [hcard_ins, hUp.1])).symm
    obtain ⟨B', ⟨hB'feas, hB'sub, hB'ne⟩, hB'uniq⟩ := cardinal_pivot hQ hcol hBp huB
    have hB'neU : B' ≠ p.2 := fun heq => hnone B' hB'feas (heq ▸ hUp)
    have hs0B' : Sum.inl s0 ∈ B' := by
      by_contra hnot
      have hsub : B' ⊆ p.2 := fun x hx =>
        (Finset.mem_insert.1 (hB'sub hx)).elim (fun h => h ▸ huU) fun hxB =>
          herSub (Finset.mem_erase.2 ⟨fun h => hnot (h ▸ hx), hxB⟩)
      exact hB'neU (Finset.eq_of_subset_of_card_le hsub (by rw [hB'feas.1, hUp.1]))
    have hB'er : B'.erase (Sum.inl s0) ⊆ p.2 := fun x hx =>
      (Finset.mem_insert.1 (hB'sub (Finset.mem_erase.1 hx).2)).elim (fun h => h ▸ huU) fun hxB =>
        herSub (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hx).1, hxB⟩)
    refine ⟨B', ⟨hB'feas, Finset.mem_filter.2 ⟨Finset.mem_univ _, hB'feas, hUp, hs0B', hs0U, hB'er⟩,
      hB'ne⟩, ?_⟩
    rintro B'' ⟨hB''feas, hB''V, hB''ne⟩
    have hB''er := (Finset.mem_filter.1 hB''V).2.2.2.2.2
    have hB''sub : B'' ⊆ insert u p.1 := fun x hx => by
      by_cases hx0 : x = Sum.inl s0
      · exact Finset.mem_insert_of_mem (hx0 ▸ hs0B)
      · have hxU : x ∈ insert u (p.1.erase (Sum.inl s0)) :=
          hU_eq ▸ hB''er (Finset.mem_erase.2 ⟨hx0, hx⟩)
        rcases Finset.mem_insert.1 hxU with rfl | hx1
        · exact Finset.mem_insert_self x p.1
        · exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hx1)
    exact hB'uniq B'' ⟨hB''feas, hB''sub, hB''ne⟩
  let fCard : Finset (ScarfCol r c) × Finset (ScarfCol r c) →
      Finset (ScarfCol r c) × Finset (ScarfCol r c) := fun p =>
    if h : p ∈ V then ((hcard_next p h).choose, p.2) else p
  have hfCard_mem : ∀ p ∈ V, fCard p ∈ V := fun p hp => by
    simp only [fCard, hp, ↓reduceDIte]; exact (hcard_next p hp).choose_spec.1.2.1
  have hfCard_ne : ∀ p ∈ V, fCard p ≠ p := fun p hp heq => by
    simp only [fCard, hp, ↓reduceDIte] at heq
    exact (hcard_next p hp).choose_spec.1.2.2 (congrArg Prod.fst heq)
  have hfCard_inv : ∀ p ∈ V, fCard (fCard p) = p := by
    intro p hp
    have hfp : ((hcard_next p hp).choose, p.2) ∈ V := (hcard_next p hp).choose_spec.1.2.1
    have hspec := (hcard_next p hp).choose_spec.1
    have huniq := (hcard_next ((hcard_next p hp).choose, p.2) hfp).choose_spec.2
      p.1 ⟨(Finset.mem_filter.1 hp).2.1, hp, hspec.2.2.symm⟩
    simp only [fCard, hp, hfp, ↓reduceDIte]
    exact Prod.ext huniq.symm rfl
  have heven_V : Even V.card :=
    even_card_of_involution V.card V rfl fCard hfCard_mem hfCard_inv hfCard_ne
  let B0 : Finset (ScarfCol r c) := Finset.univ.image Sum.inl
  let U0' : Finset (ScarfCol r c) := B0.erase (Sum.inl s0)
  obtain ⟨U1, ⟨hU1dom, hU0'sub⟩, hU1uniq⟩ := domSet_unique_of_slacks_erase pref hstrict hc s0
  have hB0feas : IsFeasBasis A D B0 := isFeasBasis_allSlacks Q d hd
  have hs0B0 : Sum.inl s0 ∈ B0 := Finset.mem_image_of_mem _ (Finset.mem_univ s0)
  have hs0U1 : Sum.inl s0 ∉ U1 := by
    intro hs0in
    have hsub : B0 ⊆ U1 := by
      rw [← Finset.insert_erase hs0B0]
      exact Finset.insert_subset hs0in hU0'sub
    exact hnone B0 hB0feas
      ((Finset.eq_of_subset_of_card_le hsub (by rw [hB0feas.1, hU1dom.1])) ▸ hU1dom)
  let p0 : Finset (ScarfCol r c) × Finset (ScarfCol r c) := (B0, U1)
  have hp0V : p0 ∈ V :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hB0feas, hU1dom, hs0B0, hs0U1, hU0'sub⟩
  have hord_next : ∀ p ∈ V.erase p0,
      ∃! U'', IsDomSet rank U'' ∧ (p.1, U'') ∈ V.erase p0 ∧ U'' ≠ p.2 := by
    intro p hp
    have hp_ne : p ≠ p0 := (Finset.mem_erase.1 hp).1
    have hpV : p ∈ V := (Finset.mem_erase.1 hp).2
    rcases (Finset.mem_filter.1 hpV).2 with ⟨hBp, hUp, hs0B, hs0U, herSub⟩
    have hnotSlacks : ∃ j : Fin c, Sum.inr j ∈ p.1.erase (Sum.inl s0) := by
      by_contra hall; push Not at hall
      have hsubU0' : p.1.erase (Sum.inl s0) ⊆ U0' := by
        intro x hx
        cases x with
        | inl s =>
          exact Finset.mem_erase.2
            ⟨(Finset.mem_erase.1 hx).1, Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩
        | inr j => exact absurd hx (hall j)
      have her_eq : p.1.erase (Sum.inl s0) = U0' := Finset.eq_of_subset_of_card_le hsubU0' (by
        rw [Finset.card_erase_of_mem hs0B, hBp.1, Finset.card_erase_of_mem hs0B0, hB0feas.1])
      have hB_eq : p.1 = B0 := by
        rw [← Finset.insert_erase hs0B, her_eq, Finset.insert_erase hs0B0]
      have hU0'sub_p2 : (Finset.univ.image Sum.inl).erase (Sum.inl s0) ⊆ p.2 := by
        change U0' ⊆ p.2
        rw [← her_eq]; exact herSub
      exact hp_ne (Prod.ext hB_eq (hU1uniq p.2 ⟨hUp, hU0'sub_p2⟩))
    have hex_u0 : ∃ u0 ∈ p.2, u0 ∉ p.1 := by
      by_contra hall; push Not at hall
      exact hs0U ((Finset.eq_of_subset_of_card_le hall (by rw [hUp.1, hBp.1])) ▸ hs0B)
    obtain ⟨u0, hu0U, hu0B⟩ := hex_u0
    have hUer_eq : p.2.erase u0 = p.1.erase (Sum.inl s0) := by
      have hsub : p.1.erase (Sum.inl s0) ⊆ p.2.erase u0 := fun x hx =>
        Finset.mem_erase.2 ⟨fun h => hu0B (h ▸ Finset.mem_of_mem_erase hx), herSub hx⟩
      exact (Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_erase_of_mem hs0B, hBp.1, Finset.card_erase_of_mem hu0U, hUp.1])).symm
    obtain ⟨U'', ⟨hU''dom, hU''sub, hU''ne⟩, hU''uniq⟩ :=
      ordinal_pivot pref hstrict hUp hu0U (hUer_eq ▸ hnotSlacks)
    have hU''sub' : p.1.erase (Sum.inl s0) ⊆ U'' := hUer_eq ▸ hU''sub
    have hs0U'' : Sum.inl s0 ∉ U'' := by
      intro hs0in
      have hsub : p.1 ⊆ U'' := by
        rw [← Finset.insert_erase hs0B]; exact Finset.insert_subset hs0in hU''sub'
      exact hnone p.1 hBp
        ((Finset.eq_of_subset_of_card_le hsub (by rw [hBp.1, hU''dom.1])) ▸ hU''dom)
    have hne_p0 : (p.1, U'') ≠ p0 := fun heq => by
      obtain ⟨j, hj⟩ := hnotSlacks
      rw [congrArg Prod.fst heq] at hj
      rcases Finset.mem_image.1 (Finset.mem_of_mem_erase hj) with ⟨_, _, h⟩
      cases h
    refine ⟨U'', ⟨hU''dom, Finset.mem_erase.2 ⟨hne_p0, Finset.mem_filter.2
      ⟨Finset.mem_univ _, hBp, hU''dom, hs0B, hs0U'', hU''sub'⟩⟩, hU''ne⟩, ?_⟩
    rintro W ⟨hWdom, hWV, hWne⟩
    have hWer := (Finset.mem_filter.1 (Finset.mem_erase.1 hWV).2).2.2.2.2.2
    exact hU''uniq W ⟨hWdom, hUer_eq ▸ hWer, hWne⟩
  let fOrd : Finset (ScarfCol r c) × Finset (ScarfCol r c) →
      Finset (ScarfCol r c) × Finset (ScarfCol r c) := fun p =>
    if h : p ∈ V.erase p0 then (p.1, (hord_next p h).choose) else p
  have hfOrd_mem : ∀ p ∈ V.erase p0, fOrd p ∈ V.erase p0 := fun p hp => by
    simp only [fOrd, hp, ↓reduceDIte]; exact (hord_next p hp).choose_spec.1.2.1
  have hfOrd_ne : ∀ p ∈ V.erase p0, fOrd p ≠ p := fun p hp heq => by
    simp only [fOrd, hp, ↓reduceDIte] at heq
    exact (hord_next p hp).choose_spec.1.2.2 (congrArg Prod.snd heq)
  have hfOrd_inv : ∀ p ∈ V.erase p0, fOrd (fOrd p) = p := by
    intro p hp
    have hfp : (p.1, (hord_next p hp).choose) ∈ V.erase p0 := (hord_next p hp).choose_spec.1.2.1
    have hspec := (hord_next p hp).choose_spec.1
    have huniq := (hord_next (p.1, (hord_next p hp).choose) hfp).choose_spec.2
      p.2 ⟨(Finset.mem_filter.1 (Finset.mem_of_mem_erase hp)).2.2.1, hp, hspec.2.2.symm⟩
    simp only [fOrd, hp, hfp, ↓reduceDIte]
    exact Prod.ext rfl huniq.symm
  have heven_er : Even (V.erase p0).card :=
    even_card_of_involution (V.erase p0).card (V.erase p0) rfl fOrd hfOrd_mem hfOrd_inv hfOrd_ne
  have hcard_er : (V.erase p0).card + 1 = V.card := Finset.card_erase_add_one hp0V
  rcases heven_V with ⟨a, ha⟩
  rcases heven_er with ⟨b, hb⟩
  omega

private theorem scarf_lemma_fin {r c : ℕ} (Q : Matrix (Fin r) (Fin c) ℝ) (d : Fin r → ℝ)
    (pref : Fin r → WeakPref (Fin c)) (hQ : ∀ i j, 0 ≤ Q i j) (hcol : ∀ j, ∃ i, 0 < Q i j)
    (hd : ∀ i, 0 ≤ d i)
    (hstrict : ∀ i j k, 0 < Q i j → 0 < Q i k → (pref i).ge j k → (pref i).ge k j → j = k) :
    ∃ x ∈ (nonnegPolyhedron Q d).extremePoints ℝ, IsScarfDominating Q d pref x := by
  classical
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · refine ⟨0, ?_, fun j => Fin.elim0 j⟩
    rw [mem_extremePoints_nonnegPolyhedron_iff, mem_nonnegPolyhedron_iff]
    exact ⟨⟨fun i => by simp [hd i], fun j => Fin.elim0 j⟩,
      fun _ _ _ => funext fun j => Fin.elim0 j⟩
  · obtain ⟨B, ⟨_, hli, X, hXsupp, hAX, hXlex⟩, hdom⟩ :=
      scarf_exists_common_basis Q d pref hQ hcol hd hstrict hc
    let x : Fin c → ℝ := fun j => X (Sum.inr j) 0
    have hx_nonneg : 0 ≤ x := fun j => by
      by_cases hj : Sum.inr j ∈ B
      · exact lexLe_zero_head_nonneg (hXlex _ hj)
      · simp [x, congrFun (hXsupp _ hj) 0]
    have hslack_nonneg : ∀ i : Fin r, 0 ≤ X (Sum.inl i) 0 := fun i => by
      by_cases hi : Sum.inl i ∈ B
      · exact lexLe_zero_head_nonneg (hXlex _ hi)
      · simp [congrFun (hXsupp _ hi) 0]
    have hrow_eq : ∀ i : Fin r, X (Sum.inl i) 0 + (Q *ᵥ x) i = d i := fun i => by
      have h := congrFun (congrFun hAX i) 0
      simp only [Matrix.mul_apply, augMatrix, rhsMatrix, Matrix.of_apply, Fin.cases_zero] at h
      rw [Fintype.sum_sum_type] at h
      simpa [mulVec, dotProduct, x] using h
    have hx_le : Q *ᵥ x ≤ d := fun i => by linarith [hrow_eq i, hslack_nonneg i]
    have hx_ext : x ∈ (nonnegPolyhedron Q d).extremePoints ℝ := by
      rw [mem_extremePoints_nonnegPolyhedron_iff, mem_nonnegPolyhedron_iff]
      refine ⟨⟨hx_le, hx_nonneg⟩, fun w hwQ hw0 => ?_⟩
      let wExt : ScarfCol r c → ℝ := fun col =>
        match col with
        | Sum.inl i => -((Q *ᵥ w) i)
        | Sum.inr j => w j
      have hwExt_supp : ∀ col, col ∉ B → wExt col = 0 := by
        intro col hcolB
        cases col with
        | inl i =>
          have hXi0 : X (Sum.inl i) 0 = 0 := congrFun (hXsupp _ hcolB) 0
          have htight : i ∈ tightRows Q d x := mem_tightRows_iff.2 (by linarith [hrow_eq i, hXi0])
          simp [wExt, hwQ i htight]
        | inr j =>
          have hxj0 : x j = 0 := congrFun (hXsupp _ hcolB) 0
          simp [wExt, hw0 j hxj0]
      have hAwExt : augMatrix Q *ᵥ wExt = 0 := by
        ext i
        simp only [mulVec, dotProduct, augMatrix, Matrix.of_apply, Pi.zero_apply]
        rw [Fintype.sum_sum_type]
        simp [wExt, mulVec, dotProduct]
      ext j
      exact congrFun (hli wExt hwExt_supp hAwExt) (Sum.inr j)
    refine ⟨x, hx_ext, fun j => ?_⟩
    obtain ⟨i, hi⟩ := hdom.2 (Sum.inr j)
    have hQij : 0 < Q i j := by
      by_contra hnot
      have hge := scarfRank_inr_zero_ge pref i j hnot
      have hA_zero : ∀ k ∈ B, augMatrix Q i k = 0 := by
        intro k hk
        have hrk : c + 1 ≤ scarfRank Q pref i k := hge.trans (hi k hk)
        cases k with
        | inl s =>
          by_cases hsi : s = i
          · subst hsi; rw [scarfRank_inl_self] at hrk; omega
          · simp [augMatrix, Ne.symm hsi]
        | inr j' =>
          by_cases hpos : 0 < Q i j'
          · have := scarfRank_pos_lt_c_add_one pref i j' hpos; omega
          · exact le_antisymm (not_lt.1 hpos) (hQ i j')
      have h1 := congrFun (congrFun hAX i) (Fin.succ i)
      simp only [Matrix.mul_apply, rhsMatrix, Matrix.of_apply, Fin.cases_succ, ↓reduceIte] at h1
      have h0 : ∑ k : ScarfCol r c, augMatrix Q i k * X k (Fin.succ i) = 0 :=
        Finset.sum_eq_zero fun k _ => by
          by_cases hkB : k ∈ B
          · rw [hA_zero k hkB, zero_mul]
          · rw [congrFun (hXsupp k hkB) (Fin.succ i), Pi.zero_apply, mul_zero]
      linarith
    have hinl_not_B : Sum.inl i ∉ B := by
      intro hin
      have hle := hi (Sum.inl i) hin
      rw [scarfRank_inl_self] at hle
      simp only [scarfRank, hQij, ↓reduceIte] at hle
      omega
    have htight : (Q *ᵥ x) i = d i := by
      have h0 : X (Sum.inl i) 0 = 0 := congrFun (hXsupp _ hinl_not_B) 0
      linarith [hrow_eq i]
    refine ⟨i, hQij, htight, fun k hk => ?_⟩
    have hQik : 0 < Q i k := by
      by_contra hnot
      have h0 : Q i k = 0 := le_antisymm (not_lt.1 hnot) (hQ i k)
      simp [h0] at hk
    have hxk : 0 < x k := pos_of_mul_pos_right hk hQik.le
    have hkB : Sum.inr k ∈ B := by
      by_contra hnot
      have : x k = 0 := congrFun (hXsupp _ hnot) 0
      linarith
    exact (scarfRank_pos_lt_le pref hstrict i hQij hQik).1 (hi (Sum.inr k) hkB)

end ScarfPivoting

/-! ## Generic-Index Scarf's Lemma -/

/-- **Scarf's Lemma** ([Scarf1967], `main.tex:299-300`):
Let `Q` be an `m × n` nonnegative matrix such that every column of `Q` has a positive entry,
let `d : m → ℝ` be nonnegative, and suppose every row `i` has a weak preference order `pref i`
that is strict on `{j | 0 < Q i j}`. Then there exists an extreme point `x` of
`{x | Q *ᵥ x ≤ d ∧ 0 ≤ x}` that dominates every column in at least one row. -/
theorem scarf_lemma {m n : Type*} [Finite m] [Fintype n]
    (Q : Matrix m n ℝ) (d : m → ℝ) (pref : m → WeakPref n)
    (hQ : ∀ i j, 0 ≤ Q i j) (hcol : ∀ j, ∃ i, 0 < Q i j) (hd : ∀ i, 0 ≤ d i)
    (hstrict : ∀ i j k, 0 < Q i j → 0 < Q i k → (pref i).ge j k → (pref i).ge k j → j = k) :
    ∃ x ∈ (nonnegPolyhedron Q d).extremePoints ℝ, IsScarfDominating Q d pref x := by
  classical
  have := Fintype.ofFinite m
  let em : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
  let en : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let Q' : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) ℝ :=
    Matrix.of fun i j => Q (em.symm i) (en.symm j)
  let d' : Fin (Fintype.card m) → ℝ := fun i => d (em.symm i)
  let pref' : Fin (Fintype.card m) → WeakPref (Fin (Fintype.card n)) :=
    fun i => (pref (em.symm i)).comap en.symm
  have hQ' : ∀ i j, 0 ≤ Q' i j := fun i j => hQ _ _
  have hcol' : ∀ j, ∃ i, 0 < Q' i j := fun j => by
    obtain ⟨i, hi⟩ := hcol (en.symm j)
    exact ⟨em i, by simpa [Q'] using hi⟩
  have hd' : ∀ i, 0 ≤ d' i := fun i => hd _
  have hstrict' : ∀ i j k, 0 < Q' i j → 0 < Q' i k →
      (pref' i).ge j k → (pref' i).ge k j → j = k := fun i j k h1 h2 h3 h4 =>
    en.symm.injective (hstrict (em.symm i) (en.symm j) (en.symm k) h1 h2
      ((WeakPref.comap_ge _ _ _ _).1 h3) ((WeakPref.comap_ge _ _ _ _).1 h4))
  obtain ⟨x', hx'ext, hx'dom⟩ := scarf_lemma_fin Q' d' pref' hQ' hcol' hd' hstrict'
  let x : n → ℝ := fun j => x' (en j)
  have hmul : ∀ i : m, (Q *ᵥ x) i = (Q' *ᵥ x') (em i) := fun i => by
    simp only [mulVec, dotProduct, Q', Matrix.of_apply, Equiv.symm_apply_apply, x]
    exact (Equiv.sum_comp en.symm fun j => Q i j * x' (en j)).symm.trans
      (Finset.sum_congr rfl fun j _ => by simp)
  have hmem_iff : ∀ z : n → ℝ, z ∈ nonnegPolyhedron Q d ↔
      (fun j => z (en.symm j)) ∈ nonnegPolyhedron Q' d' := fun z => by
    simp only [mem_nonnegPolyhedron_iff]
    constructor
    · rintro ⟨hQz, hz0⟩
      refine ⟨fun i => ?_, fun j => hz0 (en.symm j)⟩
      have h1 := hQz (em.symm i)
      simp only [mulVec, dotProduct, Q', Matrix.of_apply, d'] at h1 ⊢
      rwa [Equiv.sum_comp en.symm fun j => Q (em.symm i) j * z j]
    · rintro ⟨hQz, hz0⟩
      refine ⟨fun i => ?_, fun j => by simpa using hz0 (en j)⟩
      have h1 := hQz (em i)
      simp only [mulVec, dotProduct, Q', Matrix.of_apply, Equiv.symm_apply_apply, d'] at h1 ⊢
      rwa [← Equiv.sum_comp en.symm fun j => Q i j * z j]
  have hx_ext : x ∈ (nonnegPolyhedron Q d).extremePoints ℝ := by
    refine ⟨(hmem_iff x).2 (by simpa [x] using hx'ext.1), fun y hy z hz hseg => ?_⟩
    have hseg' : x' ∈ openSegment ℝ (fun j => y (en.symm j)) (fun j => z (en.symm j)) := by
      rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
      refine ⟨a, b, ha, hb, hab, funext fun j => ?_⟩
      simpa [x] using congrFun hcomb (en.symm j)
    have heq := hx'ext.2 ((hmem_iff y).1 hy) ((hmem_iff z).1 hz) hseg'
    ext j
    simpa [x] using congrFun heq (en j)
  refine ⟨x, hx_ext, fun j => ?_⟩
  obtain ⟨i', hQpos, htight, hdom⟩ := hx'dom (en j)
  refine ⟨em.symm i', by simpa [Q'] using hQpos, ?_, fun k hk => ?_⟩
  · rw [hmul, Equiv.apply_symm_apply, htight]
  · have hk' : 0 < Q' i' (en k) * x' (en k) := by simpa [Q', x] using hk
    have h1 := (WeakPref.comap_ge _ _ _ _).1 (hdom (en k) hk')
    simpa using h1

end Papers.arxiv_2502_02503
