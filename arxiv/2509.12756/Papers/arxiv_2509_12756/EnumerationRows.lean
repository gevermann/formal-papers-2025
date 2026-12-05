module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mehdi Mehiri, Mohammed L. Nadji, "The
   Power Contamination Problem on Grids Revisited: Optimality, Combinatorics, and Links to
   Integer Sequences", arXiv:2509.12756, https://arxiv.org/abs/2509.12756. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12756.Defs

/-!
# Sections 5.1 & 5.2: Enumeration on One-, Two-, and Three-Row Grids

This module formalizes Subsections 5.1 and 5.2 of Section 5 (`\label{sec:enumeration}`) of
El-Mehdi Mehiri and Mohammed L. Nadji, *"The Power Contamination Problem on Grids Revisited:
Optimality, Combinatorics, and Links to Integer Sequences"* (`arXiv:2509.12756`), under standard
Lean axioms.

## Source correspondence (`main.tex`, lines 3094–3516)

- `\label{proposition_nmbr_opt_solution}` — `optimalPowerContamCount_one` ($\alpha_{1, m}$).
- `\label{prop:a_2_2k}` & recurrence corollary — `optimalPowerContamCount_two_even`,
  `optimalPowerContamCount_two_even_rec`, `optimalPowerContamCount_two_even_rec_with_zero`.
- `\label{lem:nbr_clean_cols_odd_m}` — `cleanColCount_two_odd_eq`.
- `\label{prop:nbr_optimal_solutions_whit_k_clean_cols}` — `card_optimal_two_odd_clean_eq_k`.
- `\label{coro:alpha2odd-decomposition}` & conditional observation under
  `\label{conj:alpha2odd-total}` — `optimalPowerContamCount_two_odd_decomp`,
  `twoRowSuboptimalCleanCount_eq_of_conjecture`.
- `\label{lem:3row-avoid}` — `closure_oddColWordSet_eq_evenBridgeSet`,
  `card_col_le_one_of_avoids`, `not_contaminating_oddColWordSet_of_avoids`.
- `\label{lem:3row-factor}` — `isPowerContaminatingSet_oddColWordSet_iff`,
  `isPowerContaminatingSet_oddColWordSet_iff_exists_infix`.
- `\label{prop:alpha-3-odd}` & complementary remark — `optimalPowerContamCount_three_odd`,
  `optimalPowerContamCount_three_odd_eq_sub_avoids`.
-/

public section

namespace Papers.arxiv_2509_12756

open Combinatorics.Grid

/-! ### 1. Shared Propagation, Obstruction, and Clean-Column Helpers -/

private lemma rule_horiz {n m : ℕ} {S : Set (Fin n × Fin m)} {r : Fin n} {c : ℕ} (hc : c + 2 < m)
    (hl : (r, ⟨c, by omega⟩) ∈ powerContamClosure n m S)
    (hr : (r, ⟨c + 2, hc⟩) ∈ powerContamClosure n m S) :
    (r, ⟨c + 1, by omega⟩) ∈ powerContamClosure n m S :=
  mem_powerContamClosure_of_rulePair hl hr <| (isPowerContamRulePair_def _ _ _).mpr <|
    Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, by simp, rfl, by simp; omega⟩

private lemma full_col_step_right {n m : ℕ} {S : Set (Fin n × Fin m)} {c : ℕ} (hc : c + 1 < m)
    (hfull : ∀ i : Fin n, (i, ⟨c, by omega⟩) ∈ powerContamClosure n m S)
    {i₀ : Fin n} (hseed : (i₀, ⟨c + 1, hc⟩) ∈ powerContamClosure n m S) :
    ∀ i : Fin n, (i, ⟨c + 1, hc⟩) ∈ powerContamClosure n m S := by
  have up : ∀ d : ℕ, (hd : i₀.val - d < n) →
      (⟨i₀.val - d, hd⟩, ⟨c + 1, hc⟩) ∈ powerContamClosure n m S := fun d ↦ by
    induction d with
    | zero => intro _; simpa using hseed
    | succ d ih =>
      intro hd
      by_cases hle : d < i₀.val
      · exact mem_powerContamClosure_of_rulePair (hfull ⟨i₀.val - (d + 1), hd⟩) (ih (by omega)) <|
          (isPowerContamRulePair_def _ _ _).mpr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
            Or.inr <| Or.inl ⟨rfl, by simp, by simp; omega, rfl⟩
      · exact (Fin.ext (by dsimp; omega) :
            (⟨i₀.val - d, by omega⟩ : Fin n) = ⟨i₀.val - (d + 1), hd⟩) ▸ ih (by omega)
  have down : ∀ d : ℕ, (hd : i₀.val + d < n) →
      (⟨i₀.val + d, hd⟩, ⟨c + 1, hc⟩) ∈ powerContamClosure n m S := fun d ↦ by
    induction d with
    | zero => intro _; simpa using hseed
    | succ d ih =>
      intro hd
      exact mem_powerContamClosure_of_rulePair (hfull ⟨i₀.val + (d + 1), hd⟩) (ih (by omega)) <|
        (isPowerContamRulePair_def _ _ _).mpr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
          Or.inl ⟨rfl, by simp, by simp; omega, rfl⟩
  intro i
  by_cases hi : i.val ≤ i₀.val
  · exact (Fin.ext (by dsimp; omega) : (⟨i₀.val - (i₀.val - i.val), by omega⟩ : Fin n) = i) ▸
      up (i₀.val - i.val) (by omega)
  · exact (Fin.ext (by dsimp; omega) : (⟨i₀.val + (i.val - i₀.val), by omega⟩ : Fin n) = i) ▸
      down (i.val - i₀.val) (by omega)

private lemma full_col_step_left {n m : ℕ} {S : Set (Fin n × Fin m)} {c : ℕ} (hc : c + 1 < m)
    (hfull : ∀ i : Fin n, (i, ⟨c + 1, hc⟩) ∈ powerContamClosure n m S)
    {i₀ : Fin n} (hseed : (i₀, ⟨c, by omega⟩) ∈ powerContamClosure n m S) :
    ∀ i : Fin n, (i, ⟨c, by omega⟩) ∈ powerContamClosure n m S := by
  have hrev := full_col_step_right (c := m - 1 - (c + 1)) (i₀ := i₀) (S := gridRevCol '' S)
    (by omega)
    (fun i ↦ by
      rw [powerContamClosure_image_revCol]
      exact ⟨(i, ⟨c + 1, hc⟩), hfull i, Prod.ext (gridRevCol_fst _)
        (Fin.ext (by simp only [gridRevCol_snd, Fin.val_rev]; omega))⟩)
    (by
      rw [powerContamClosure_image_revCol]
      exact ⟨(i₀, ⟨c, by omega⟩), hseed, Prod.ext (gridRevCol_fst _)
        (Fin.ext (by simp only [gridRevCol_snd, Fin.val_rev]; omega))⟩)
  intro i
  rcases (powerContamClosure_image_revCol S ▸ hrev i) with ⟨⟨i', j'⟩, hmem, heq⟩
  have hi_eq : i' = i := by simpa only [gridRevCol_fst] using (Prod.mk.inj heq).1
  have hj_eq : j' = ⟨c, by omega⟩ := Fin.ext (by
    have h2 := congrArg Fin.val (Prod.mk.inj heq).2
    simp only [gridRevCol_snd, Fin.val_rev] at h2; have := j'.isLt; dsimp at h2 ⊢; omega)
  rwa [← hi_eq, ← hj_eq]

private lemma full_col_jump_right {n m : ℕ} {S : Set (Fin n × Fin m)} {c : ℕ} (hc : c + 2 < m)
    (hfull : ∀ i : Fin n, (i, ⟨c, by omega⟩) ∈ powerContamClosure n m S)
    {r : Fin n} (hr : (r, ⟨c + 2, hc⟩) ∈ powerContamClosure n m S) :
    (∀ i : Fin n, (i, ⟨c + 1, by omega⟩) ∈ powerContamClosure n m S) ∧
      (∀ i : Fin n, (i, ⟨c + 2, hc⟩) ∈ powerContamClosure n m S) :=
  let hc1 := full_col_step_right (by omega : c + 1 < m) hfull (rule_horiz hc (hfull r) hr)
  ⟨hc1, full_col_step_right hc hc1 hr⟩

private lemma full_col_jump_left {n m : ℕ} {S : Set (Fin n × Fin m)} {c : ℕ} (hc : c + 2 < m)
    (hfull : ∀ i : Fin n, (i, ⟨c + 2, hc⟩) ∈ powerContamClosure n m S)
    {r : Fin n} (hl : (r, ⟨c, by omega⟩) ∈ powerContamClosure n m S) :
    (∀ i : Fin n, (i, ⟨c + 1, by omega⟩) ∈ powerContamClosure n m S) ∧
      (∀ i : Fin n, (i, ⟨c, by omega⟩) ∈ powerContamClosure n m S) :=
  let hc1 := full_col_step_left (c := c + 1) hc hfull (rule_horiz hc hl (hfull r))
  ⟨hc1, full_col_step_left (c := c) (by omega) hc1 hl⟩

private lemma full_grid_of_full_even_col {n k : ℕ} {S : Set (Fin n × Fin (2 * k + 1))}
    (t₀ : Fin (k + 1))
    (hfull : ∀ i : Fin n, (i, ⟨2 * t₀.val, by omega⟩) ∈ powerContamClosure n (2 * k + 1) S)
    (hseed : ∀ s : Fin (k + 1), ∃ r : Fin n, (r, ⟨2 * s.val, by omega⟩) ∈ S) :
    IsPowerContaminatingSet S := by
  have hright : ∀ d : ℕ, (hd : t₀.val + d ≤ k) → ∀ i : Fin n,
      (i, ⟨2 * (t₀.val + d), by omega⟩) ∈ powerContamClosure n (2 * k + 1) S ∧
        (d ≠ 0 → (i, ⟨2 * (t₀.val + d) - 1, by omega⟩) ∈
          powerContamClosure n (2 * k + 1) S) := fun d ↦ by
    induction d with
    | zero => intro _ i; exact ⟨hfull i, fun h ↦ (h rfl).elim⟩
    | succ d ih =>
      intro hd; obtain ⟨r, hr⟩ := hseed ⟨t₀.val + d + 1, by omega⟩
      have hr' : (r, ⟨2 * (t₀.val + d) + 2, by omega⟩) ∈ S := by
        simpa [show 2 * (t₀.val + d + 1) = 2 * (t₀.val + d) + 2 by omega] using hr
      have hj := full_col_jump_right (c := 2 * (t₀.val + d)) (by omega)
        (fun i ↦ (ih (by omega) i).1) (subset_powerContamClosure S hr')
      intro i
      exact ⟨by simpa [show 2 * (t₀.val + (d + 1)) = 2 * (t₀.val + d) + 2 by omega] using hj.2 i,
        fun _ ↦ by
          simpa [show 2 * (t₀.val + (d + 1)) - 1 = 2 * (t₀.val + d) + 1 by omega] using hj.1 i⟩
  have hleft : ∀ d : ℕ, (hd : d ≤ t₀.val) → ∀ i : Fin n,
      (i, ⟨2 * (t₀.val - d), by have := t₀.isLt; omega⟩) ∈ powerContamClosure n (2 * k + 1) S ∧
        (∀ _ : d ≠ 0, (i, ⟨2 * (t₀.val - d) + 1, by have := t₀.isLt; omega⟩) ∈
          powerContamClosure n (2 * k + 1) S) := fun d ↦ by
    induction d with
    | zero => intro _ i; exact ⟨hfull i, fun h ↦ (h rfl).elim⟩
    | succ d ih =>
      intro hd; obtain ⟨r, hr⟩ := hseed ⟨t₀.val - (d + 1), by have := t₀.isLt; omega⟩
      have hj := full_col_jump_left (c := 2 * (t₀.val - (d + 1))) (by have := t₀.isLt; omega)
        (fun i ↦ by simpa [show 2 * (t₀.val - (d + 1)) + 2 = 2 * (t₀.val - d) by omega] using
          (ih (by omega) i).1)
        (subset_powerContamClosure S hr)
      intro i; exact ⟨hj.2 i, fun _ ↦ hj.1 i⟩
  rw [isPowerContaminatingSet_iff_forall]; rintro ⟨i, j⟩
  by_cases hj : 2 * t₀.val ≤ j.val
  · by_cases hm : j.val % 2 = 0
    · let d := j.val / 2 - t₀.val
      rw [(Fin.ext (by dsimp [d]; omega) : j = ⟨2 * (t₀.val + d), by have := j.isLt; omega⟩)]
      exact (hright d (by have := j.isLt; omega) i).1
    · let d := (j.val + 1) / 2 - t₀.val
      rw [(Fin.ext (by dsimp [d]; omega) : j = ⟨2 * (t₀.val + d) - 1, by have := j.isLt; omega⟩)]
      exact (hright d (by have := j.isLt; omega) i).2 (by dsimp [d]; omega)
  · let d := t₀.val - j.val / 2
    by_cases hm : j.val % 2 = 0
    · rw [(Fin.ext (by dsimp [d]; omega) : j = ⟨2 * (t₀.val - d), by have := t₀.isLt; omega⟩)]
      exact (hleft d (by dsimp [d]; omega) i).1
    · rw [(Fin.ext (by dsimp [d]; omega) :
        j = ⟨2 * (t₀.val - d) + 1, by have := t₀.isLt; have := j.isLt; omega⟩)]
      exact (hleft d (by dsimp [d]; omega) i).2 (by dsimp [d]; omega)

private lemma not_isCleanCol_zero {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {S : Set (Fin n × Fin m)} (hS : IsPowerContaminatingSet S) :
    ¬ IsCleanCol S ⟨0, hm⟩ := fun hclean ↦
  powerContamClosure_minimal (T := { u : Fin n × Fin m | u.2.val ≠ 0 })
    (fun u hu h0 ↦ isCleanCol_iff.mp hclean u.1 ((Fin.ext h0 : u.2 = ⟨0, hm⟩) ▸ hu))
    ((isPowerContamClosed_def _).mpr fun _ _ _ hv hw hth ↦ by
      have := isPowerThreatenedBy_bounding_box hth; dsimp at hv hw ⊢; omega)
    (isPowerContaminatingSet_iff_forall.mp hS (⟨0, hn⟩, ⟨0, hm⟩)) rfl

private lemma not_isCleanCol_last {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {S : Set (Fin n × Fin m)} (hS : IsPowerContaminatingSet S) :
    ¬ IsCleanCol S ⟨m - 1, by omega⟩ := fun hclean ↦
  powerContamClosure_minimal (T := { u : Fin n × Fin m | u.2.val ≠ m - 1 })
    (fun u hu hl ↦ isCleanCol_iff.mp hclean u.1 ((Fin.ext hl : u.2 = ⟨m - 1, by omega⟩) ▸ hu))
    ((isPowerContamClosed_def _).mpr fun _ v w hv hw hth ↦ by
      have := isPowerThreatenedBy_bounding_box hth
      have := v.2.isLt; have := w.2.isLt; dsimp at hv hw ⊢; omega)
    (isPowerContaminatingSet_iff_forall.mp hS (⟨0, hn⟩, ⟨m - 1, by omega⟩)) rfl

private lemma not_consecutive_clean_cols {n m : ℕ} (hn : 1 ≤ n) {j : ℕ} (hj : j + 1 < m)
    {S : Set (Fin n × Fin m)} (hS : IsPowerContaminatingSet S) :
    ¬ (IsCleanCol S ⟨j, by omega⟩ ∧ IsCleanCol S ⟨j + 1, hj⟩) := by
  rintro ⟨hc1, hc2⟩
  have hclosed : IsPowerContamClosed { u : Fin n × Fin m | u.2.val ≠ j ∧ u.2.val ≠ j + 1 } := by
    rw [isPowerContamClosed_def]
    intro u v w hv hw hth
    have check : ∀ {a b : Fin n × Fin m}, (a.2.val ≠ j ∧ a.2.val ≠ j + 1) →
        (b.2.val ≠ j ∧ b.2.val ≠ j + 1) → IsPowerContamRulePair u a b →
        u.2.val ≠ j ∧ u.2.val ≠ j + 1 := fun ha hb hr ↦ by
      rw [isPowerContamRulePair_def] at hr
      rcases hr with h | h | h | h | h | h | h | h <;> omega
    exact (isPowerThreatenedBy_iff_rulePair.mp hth).elim (check hv hw) (check hw hv)
  have hsub : S ⊆ { u : Fin n × Fin m | u.2.val ≠ j ∧ u.2.val ≠ j + 1 } := fun u hu ↦
    ⟨fun h1 ↦ isCleanCol_iff.mp hc1 u.1 ((Fin.ext h1 : u.2 = ⟨j, by omega⟩) ▸ hu),
     fun h2 ↦ isCleanCol_iff.mp hc2 u.1 ((Fin.ext h2 : u.2 = ⟨j + 1, hj⟩) ▸ hu)⟩
  exact (powerContamClosure_minimal hsub hclosed
    (isPowerContaminatingSet_iff_forall.mp hS (⟨0, hn⟩, ⟨j, by omega⟩))).1 rfl

private lemma isPowerContamClosed_of_colOption {n m : ℕ} (rowAt : Fin m → Option (Fin n))
    (hadj : ∀ (j : ℕ) (hj : j + 1 < m) (r₁ r₂ : Fin n),
      rowAt ⟨j, by omega⟩ = some r₁ → rowAt ⟨j + 1, hj⟩ = some r₂ → r₁ = r₂)
    (hdist2 : ∀ (j : ℕ) (hj : j + 2 < m) (r₁ r₂ : Fin n),
      rowAt ⟨j, by omega⟩ = some r₁ → rowAt ⟨j + 2, hj⟩ = some r₂ →
        ((r₁ : ℤ) - r₂).natAbs ≤ 1)
    (hbridge : ∀ (j : ℕ) (hj : j + 2 < m) (r : Fin n),
      rowAt ⟨j, by omega⟩ = some r → rowAt ⟨j + 2, hj⟩ = some r →
        rowAt ⟨j + 1, by omega⟩ = some r) :
    IsPowerContamClosed { u : Fin n × Fin m | rowAt u.2 = some u.1 } := by
  have step : ∀ {u a b : Fin n × Fin m}, rowAt a.2 = some a.1 → rowAt b.2 = some b.1 →
      IsPowerContamRulePair u a b → rowAt u.2 = some u.1 := by
    intro u a b ha hb hr
    have hu2 := u.2.isLt; have ha2 := a.2.isLt; have hb2 := b.2.isLt
    rw [isPowerContamRulePair_def] at hr
    rcases hr with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
        ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
        ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exfalso
      have hb' : rowAt ⟨a.2.val + 2, by omega⟩ = some b.1 :=
        (Fin.ext (by dsimp; omega) : b.2 = ⟨a.2.val + 2, by omega⟩) ▸ hb
      have hd := hdist2 a.2.val (by omega) a.1 b.1 ha hb'
      omega
    · exfalso
      have hb' : rowAt ⟨a.2.val + 2, by omega⟩ = some b.1 :=
        (Fin.ext (by dsimp; omega) : b.2 = ⟨a.2.val + 2, by omega⟩) ▸ hb
      have hd := hdist2 a.2.val (by omega) a.1 b.1 ha hb'
      omega
    · exfalso
      have hab1 : a.1 = b.1 :=
        Option.some.inj (((Fin.ext (by omega) : a.2 = b.2) ▸ ha).symm.trans hb)
      have : (a.1 : ℤ) = b.1 := by rw [hab1]
      omega
    · have hu_eq : u.2 = ⟨a.2.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hb' : rowAt ⟨a.2.val + 2, by omega⟩ = some u.1 :=
        (Fin.ext (by dsimp; omega) : b.2 = ⟨a.2.val + 2, by omega⟩) ▸
          (Fin.ext (by omega) : b.1 = u.1) ▸ hb
      rw [hu_eq]
      exact hbridge a.2.val (by omega) u.1 ((Fin.ext (by omega) : a.1 = u.1) ▸ ha) hb'
    all_goals
      exfalso
      have hb' : rowAt ⟨a.2.val + 1, by omega⟩ = some b.1 :=
        (Fin.ext (by dsimp; omega) : b.2 = ⟨a.2.val + 1, by omega⟩) ▸ hb
      have hab1 := hadj a.2.val (by omega) a.1 b.1 ha hb'
      have : (a.1 : ℤ) = b.1 := by rw [hab1]
      omega
  rw [isPowerContamClosed_def]
  intro u v w hv hw hth
  exact (isPowerThreatenedBy_iff_rulePair.mp hth).elim (step hv hw) (step hw hv)

private lemma isPowerContamClosed_oddBridge {n k : ℕ} (w : Fin (k + 1) → Fin n)
    (hadj : ∀ t : Fin k, ((w ⟨t.val, by omega⟩ : ℤ) - (w ⟨t.val + 1, by omega⟩ : ℤ)).natAbs ≤ 1) :
    let wVal (a : ℕ) : Option (Fin n) := if h : a < k + 1 then some (w ⟨a, h⟩) else none
    let rowAt (j : Fin (2 * k + 1)) : Option (Fin n) :=
      if j.val % 2 = 0 then wVal (j.val / 2)
      else if wVal (j.val / 2) = wVal (j.val / 2 + 1) then wVal (j.val / 2) else none
    IsPowerContamClosed { u : Fin n × Fin (2 * k + 1) | rowAt u.2 = some u.1 } := by
  intro wVal rowAt
  have hwVal : ∀ (a : ℕ) (ha : a < k + 1), wVal a = some (w ⟨a, ha⟩) := fun a ha ↦ by
    simp only [wVal, ha, ↓reduceDIte]
  refine isPowerContamClosed_of_colOption rowAt ?_ ?_ ?_
  · intro j hj r₁ r₂ h1 h2; dsimp only [rowAt] at h1 h2
    split_ifs at h1 h2 <;>
      first
      | omega
      | (rw [show (j + 1) / 2 = j / 2 by omega] at h2
         exact Option.some.inj (h1.symm.trans h2))
      | (rw [show (j + 1) / 2 = j / 2 + 1 by omega, ← ‹wVal (j / 2) = wVal (j / 2 + 1)›] at h2
         exact Option.some.inj (h1.symm.trans h2))
  · intro j hj r₁ r₂ h1 h2; dsimp only [rowAt] at h1 h2
    split_ifs at h1 h2 <;>
      first
      | omega
      | (rw [show (j + 2) / 2 = j / 2 + 1 by omega, hwVal (j / 2 + 1) (by omega)] at h2
         rw [hwVal (j / 2) (by omega)] at h1
         rw [← Option.some.inj h1, ← Option.some.inj h2]; exact hadj ⟨j / 2, by omega⟩)
  · intro j hj r₀ h1 h2; dsimp only [rowAt] at h1 h2 ⊢
    split_ifs at h1 h2 ⊢ <;>
      first
      | omega
      | (rw [show (j + 1) / 2 = j / 2 by omega]; exact h1)
      | (exfalso; apply ‹_ ≠ _›
         rw [show (j + 1) / 2 = j / 2 by omega]
         rw [show (j + 2) / 2 = j / 2 + 1 by omega] at h2; exact h1.trans h2.symm)
      | (rw [show (j + 1) / 2 = j / 2 + 1 by omega, ← ‹wVal (j / 2) = wVal (j / 2 + 1)›]
         exact h1)

private lemma card_odd_cols_fin (k : ℕ) :
    (Finset.univ.filter (fun j : Fin (2 * k + 1) ↦ Odd j.val)).card = k := by
  simpa using (Finset.card_bij (s := (Finset.univ : Finset (Fin k)))
    (fun i _ ↦ (⟨2 * i.val + 1, by omega⟩ : Fin (2 * k + 1)))
    (fun i _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨i.val, rfl⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega))
    (fun j hj ↦ by
      rcases (Finset.mem_filter.mp hj).2 with ⟨i, hi⟩
      exact ⟨⟨i, by have := j.isLt; omega⟩, Finset.mem_univ _, Fin.ext hi.symm⟩)).symm

private lemma card_even_cols_fin (k : ℕ) :
    (Finset.univ.filter (fun j : Fin (2 * k + 1) ↦ j.val % 2 = 0)).card = k + 1 := by
  simpa using (Finset.card_bij (s := (Finset.univ : Finset (Fin (k + 1))))
    (fun t _ ↦ (⟨2 * t.val, by omega⟩ : Fin (2 * k + 1)))
    (fun t _ ↦ by simp) (fun _ _ _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega))
    (fun j hj ↦ ⟨⟨j.val / 2, by have := j.isLt; omega⟩, Finset.mem_univ _,
      Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩)).symm

private lemma cleanColFinset_injOn_half {n k' : ℕ} (hn : 1 ≤ n)
    {S : Finset (Fin n × Fin (2 * (k' + 1) + 1))} (hS : IsPowerContaminatingFinset S) :
    Set.InjOn
      (fun j : Fin (2 * (k' + 1) + 1) ↦
        (⟨(j.val - 1) / 2, by have := j.isLt; omega⟩ : Fin (k' + 1)))
      (cleanColFinset S) := by
  have hSset := (isPowerContaminatingFinset_iff_coe S).mp hS
  intro j₁ hj₁ j₂ hj₂ hfeq
  rw [Finset.mem_coe, mem_cleanColFinset] at hj₁ hj₂
  have hj0 : ∀ {j : Fin (2 * (k' + 1) + 1)},
      IsCleanCol (S : Set (Fin n × Fin (2 * (k' + 1) + 1))) j → j.val ≠ 0 :=
    fun {j} hj h0 ↦ not_isCleanCol_zero hn (by omega) hSset
      ((Fin.ext h0 : j = (⟨0, by omega⟩ : Fin (2 * (k' + 1) + 1))) ▸ hj)
  have hj₁0 := hj0 hj₁; have hj₂0 := hj0 hj₂
  have hdiv : (j₁.val - 1) / 2 = (j₂.val - 1) / 2 := Fin.mk.inj hfeq
  by_contra hne
  rcases (show j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val by
      have := Fin.val_ne_of_ne hne; omega) with h12 | h21
  · exact not_consecutive_clean_cols hn (j := j₁.val) (by have := j₂.isLt; omega) hSset
      ⟨hj₁, (Fin.ext h12 : (⟨j₁.val + 1, by have := j₂.isLt; omega⟩ : Fin _) = j₂) ▸ hj₂⟩
  · exact not_consecutive_clean_cols hn (j := j₂.val) (by have := j₁.isLt; omega) hSset
      ⟨hj₂, (Fin.ext h21 : (⟨j₂.val + 1, by have := j₁.isLt; omega⟩ : Fin _) = j₁) ▸ hj₁⟩

private lemma cleanColFinset_card_le_odd {n k : ℕ} (hn : 1 ≤ n)
    {S : Finset (Fin n × Fin (2 * k + 1))} (hS : IsPowerContaminatingFinset S) :
    (cleanColFinset S).card ≤ k := by
  have hSset := (isPowerContaminatingFinset_iff_coe S).mp hS
  rcases k with _ | k'
  · suffices cleanColFinset S = ∅ by simp [this]
    ext j; simp only [mem_cleanColFinset, Finset.notMem_empty, iff_false]
    rw [(Fin.ext (by have := j.isLt; omega) : j = ⟨0, by omega⟩)]
    exact not_isCleanCol_zero hn (by omega) hSset
  · simpa using Finset.card_le_card_of_injOn _ (fun _ _ ↦ Finset.mem_univ _)
      (cleanColFinset_injOn_half hn hS)

private lemma cleanColFinset_eq_odd_of_card_eq {n k : ℕ} (hn : 1 ≤ n)
    {S : Finset (Fin n × Fin (2 * k + 1))} (hS : IsPowerContaminatingFinset S)
    (hcard : (cleanColFinset S).card = k) :
    cleanColFinset S = Finset.univ.filter (fun j : Fin (2 * k + 1) ↦ Odd j.val) := by
  have hSset := (isPowerContaminatingFinset_iff_coe S).mp hS
  rcases k with _ | k'
  · exact (Finset.card_eq_zero.mp hcard).trans (Finset.card_eq_zero.mp (card_odd_cols_fin 0)).symm
  · let f : Fin (2 * (k' + 1) + 1) → Fin (k' + 1) :=
      fun j ↦ ⟨(j.val - 1) / 2, by have := j.isLt; omega⟩
    have himg_univ : (cleanColFinset S).image f = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_image_of_injOn (cleanColFinset_injOn_half hn hS), hcard,
          Finset.card_univ, Fintype.card_fin])
    have hj0 : ∀ {j : Fin (2 * (k' + 1) + 1)}, j ∈ cleanColFinset S → j.val ≠ 0 := fun {j} hj h0 ↦
      not_isCleanCol_zero hn (by omega) hSset
        ((Fin.ext h0 : j = (⟨0, by omega⟩ : Fin (2 * (k' + 1) + 1))) ▸ mem_cleanColFinset.mp hj)
    have hmem_odd : ∀ d : ℕ, (hd : d ≤ k') →
        (⟨2 * (k' - d) + 1, by omega⟩ : Fin (2 * (k' + 1) + 1)) ∈ cleanColFinset S := fun d ↦ by
      induction d with
      | zero =>
        intro _
        rcases Finset.mem_image.mp (himg_univ ▸ Finset.mem_univ (⟨k', by omega⟩ : Fin (k' + 1)))
          with ⟨j, hjC, hjf⟩
        have hjlast : j.val ≠ 2 * (k' + 1) := fun hl ↦
          not_isCleanCol_last hn (by omega) hSset
            ((Fin.ext (by dsimp; omega) :
              j = (⟨2 * (k' + 1) + 1 - 1, by omega⟩ : Fin (2 * (k' + 1) + 1))) ▸
              mem_cleanColFinset.mp hjC)
        have := hj0 hjC; have := Fin.mk.inj hjf; have := j.isLt
        rwa [(Fin.ext (by dsimp; omega) :
          (⟨2 * (k' - 0) + 1, by omega⟩ : Fin (2 * (k' + 1) + 1)) = j)]
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        rcases Finset.mem_image.mp (himg_univ ▸ Finset.mem_univ
          (⟨k' - (d + 1), by omega⟩ : Fin (k' + 1))) with ⟨j, hjC, hjf⟩
        have := hj0 hjC; have := Fin.mk.inj hjf
        have hjnot_even : j.val ≠ 2 * (k' - d) := fun hev ↦
          not_consecutive_clean_cols hn (j := 2 * (k' - d)) (by omega) hSset
            ⟨(Fin.ext hev.symm : (⟨2 * (k' - d), by omega⟩ : Fin _) = j) ▸
                mem_cleanColFinset.mp hjC, mem_cleanColFinset.mp hprev⟩
        rwa [(Fin.ext (by dsimp; omega) :
          (⟨2 * (k' - (d + 1)) + 1, by omega⟩ : Fin (2 * (k' + 1) + 1)) = j)]
    refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hcard, card_odd_cols_fin])).symm
    intro j hj
    rcases (Finset.mem_filter.mp hj).2 with ⟨i, hi⟩
    have hi_le : i ≤ k' := by have := j.isLt; omega
    have h := hmem_odd (k' - i) (by omega)
    rwa [(Fin.ext (by dsimp; omega) :
      (⟨2 * (k' - (k' - i)) + 1, by omega⟩ : Fin (2 * (k' + 1) + 1)) = j)] at h

private lemma card_add_cleanColCount_ge {n m : ℕ} (S : Finset (Fin n × Fin m)) :
    m ≤ S.card + cleanColCount S := by
  rw [cleanColCount_def]
  have hunion : S.image Prod.snd ∪ cleanColFinset S = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_image, mem_cleanColFinset, isCleanCol_iff,
      Finset.mem_coe, Finset.mem_univ, iff_true]
    by_cases hex : ∃ i : Fin n, (i, j) ∈ S
    · rcases hex with ⟨i, hi⟩; exact Or.inl ⟨(i, j), hi, rfl⟩
    · push Not at hex; exact Or.inr hex
  have hdisj : Disjoint (S.image Prod.snd) (cleanColFinset S) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      rcases Finset.mem_image.mp hj1 with ⟨⟨i, _⟩, hmem, rfl⟩
      exact isCleanCol_iff.mp (mem_cleanColFinset.mp hj2) i hmem
  have hpart : (S.image Prod.snd).card + (cleanColFinset S).card = m := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have himg : (S.image Prod.snd).card ≤ S.card := Finset.card_image_le
  omega

private lemma exists_word_of_odd_card_eq {n k : ℕ} (hn : 1 ≤ n)
    {S : Finset (Fin n × Fin (2 * k + 1))} (hS : IsPowerContaminatingFinset S)
    (hcard : S.card = k + 1) :
    ∃ w : Fin (k + 1) → Fin n, oddColWordFinset w = S := by
  have hcle := cleanColFinset_card_le_odd hn hS
  have hge := card_add_cleanColCount_ge S
  rw [cleanColCount_def] at hge
  have hclean_eq := cleanColFinset_eq_odd_of_card_eq hn hS (by omega)
  have hcol_nonempty : ∀ t : Fin (k + 1), ∃ i : Fin n, (i, ⟨2 * t.val, by omega⟩) ∈ S := by
    intro t
    have hnc : (⟨2 * t.val, by omega⟩ : Fin (2 * k + 1)) ∉ cleanColFinset S := by
      rw [hclean_eq]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rintro ⟨m, hm⟩; omega
    rw [mem_cleanColFinset, isCleanCol_iff] at hnc; push Not at hnc; exact hnc
  choose w hw using hcol_nonempty
  refine ⟨w, Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) (by rw [card_oddColWordFinset, hcard])⟩
  rcases mem_oddColWordFinset.mp hu with ⟨t, rfl⟩; exact hw t

/-! ### 2. Even-Width Non-Clean Column Parameterization -/

private def evenNoncleanCol {k : ℕ} (_ : 1 ≤ k) (t : Fin k) (s : Fin (k + 1)) : Fin (2 * k) :=
  ⟨if s.val ≤ t.val then 2 * s.val else 2 * s.val - 1, by
    have := t.isLt; have := s.isLt; split_ifs <;> omega⟩

private lemma evenNoncleanCol_injective {k : ℕ} (hk : 1 ≤ k) (t : Fin k) :
    Function.Injective (evenNoncleanCol hk t) := fun s₁ s₂ h ↦ by
  have hval := congrArg Fin.val h; simp only [evenNoncleanCol] at hval
  have := t.isLt; have := s₁.isLt; have := s₂.isLt
  apply Fin.ext; split_ifs at hval <;> omega

private lemma evenNoncleanCol_image_inj {k : ℕ} (hk : 1 ≤ k) {t₁ t₂ : Fin k}
    (heq : Finset.univ.image (evenNoncleanCol hk t₁) =
      Finset.univ.image (evenNoncleanCol hk t₂)) :
    t₁ = t₂ := by
  have half : ∀ {a b : Fin k}, a.val < b.val →
      Finset.univ.image (evenNoncleanCol hk a) ≠ Finset.univ.image (evenNoncleanCol hk b) := by
    intro a b hab h
    have hmem : (⟨2 * a.val + 1, by have := a.isLt; omega⟩ : Fin (2 * k)) ∈
        Finset.univ.image (evenNoncleanCol hk a) :=
      Finset.mem_image.mpr ⟨⟨a.val + 1, by have := a.isLt; omega⟩, Finset.mem_univ _,
        Fin.ext (by dsimp [evenNoncleanCol]; split_ifs <;> omega)⟩
    rw [h] at hmem; rcases Finset.mem_image.mp hmem with ⟨s, _, hs⟩
    have hsval := Fin.mk.inj hs; split_ifs at hsval <;> omega
  by_contra hne
  exact (Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim (fun h ↦ half h heq)
    (fun h ↦ half h heq.symm)

private lemma exists_evenNoncleanCol_of_contaminating {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {S : Finset (Fin n × Fin (2 * k))} (hS : IsPowerContaminatingFinset S) :
    k + 1 ≤ (S.image Prod.snd).card ∧
      ((S.image Prod.snd).card = k + 1 →
        ∃ t : Fin k, S.image Prod.snd = Finset.univ.image (evenNoncleanCol hk t)) := by
  have hSset := (isPowerContaminatingFinset_iff_coe S).mp hS
  let D := S.image Prod.snd
  have memD_iff : ∀ j : Fin (2 * k), j ∈ D ↔ ¬ IsCleanCol (S : Set (Fin n × Fin (2 * k))) j := by
    intro j; simp only [D, Finset.mem_image, isCleanCol_iff, Finset.mem_coe, Prod.exists]; push Not
    exact ⟨fun ⟨i, _, hi, heq⟩ ↦ ⟨i, heq ▸ hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, j, hi, rfl⟩⟩
  have h0D : (⟨0, by omega⟩ : Fin (2 * k)) ∈ D :=
    (memD_iff _).mpr (not_isCleanCol_zero hn (by omega) hSset)
  have hlastD : (⟨2 * k - 1, by omega⟩ : Fin (2 * k)) ∈ D :=
    (memD_iff _).mpr (not_isCleanCol_last hn (by omega) hSset)
  have hpairD : ∀ j : ℕ, (hj : j + 1 < 2 * k) →
      (⟨j, by omega⟩ : Fin (2 * k)) ∈ D ∨ (⟨j + 1, hj⟩ : Fin (2 * k)) ∈ D := fun j hj ↦ by
    by_contra hboth; push Not at hboth
    exact not_consecutive_clean_cols hn hj hSset
      ⟨not_not.mp (mt (memD_iff _).mpr hboth.1), not_not.mp (mt (memD_iff _).mpr hboth.2)⟩
  let blk : Fin (2 * k) → Fin (k + 1) := fun j ↦ ⟨(j.val + 1) / 2, by have := j.isLt; omega⟩
  have hblk_surj : Finset.univ ⊆ D.image blk := by
    intro s _
    by_cases hs0 : s.val = 0
    · exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, h0D, Fin.ext (by dsimp [blk]; omega)⟩
    · by_cases hsk : s.val = k
      · exact Finset.mem_image.mpr ⟨⟨2 * k - 1, by omega⟩, hlastD, Fin.ext (by dsimp [blk]; omega)⟩
      · have hs_lt : s.val < k := by have := s.isLt; omega
        rcases hpairD (2 * s.val - 1) (by omega) with h1 | h2 <;>
          exact Finset.mem_image.mpr ⟨_, by assumption, Fin.ext (by dsimp [blk]; omega)⟩
  have hcard_ge : k + 1 ≤ D.card := by
    have h1 := Finset.card_le_card hblk_surj; have h2 : (D.image blk).card ≤ D.card :=
      Finset.card_image_le
    simp only [Finset.card_univ, Fintype.card_fin] at h1; omega
  refine ⟨hcard_ge, fun hDcard ↦ ?_⟩
  have hinj_blk : Set.InjOn blk D := by
    have h1 := Finset.card_le_card hblk_surj; simp only [Finset.card_univ, Fintype.card_fin] at h1
    exact Finset.injOn_of_card_image_eq (le_antisymm Finset.card_image_le (hDcard.symm ▸ h1))
  have mono_even : ∀ s : ℕ, (_ : 0 < s) → (hsk : s + 1 < k) →
      (⟨2 * (s + 1), by omega⟩ : Fin (2 * k)) ∈ D →
        (⟨2 * s, by omega⟩ : Fin (2 * k)) ∈ D := fun s _ hsk hnext ↦ by
    by_contra hnot
    rcases hpairD (2 * s) (by omega) with hev | hodd
    · exact hnot hev
    · have := Fin.mk.inj (hinj_blk hodd hnext (Fin.ext (by dsimp [blk]; omega))); omega
  let evSet := (Finset.univ : Finset (Fin (k - 1))).filter
    fun i ↦ (⟨2 * (i.val + 1), by have := i.isLt; omega⟩ : Fin (2 * k)) ∈ D
  let t : Fin k := ⟨evSet.card, by
    have hle := Finset.card_le_univ evSet; simp only [Fintype.card_fin] at hle; omega⟩
  have hevSet_eq : evSet = Finset.univ.filter (fun i : Fin (k - 1) ↦ i.val < t.val) := by
    have hdown : ∀ i₁ i₂ : Fin (k - 1), i₁.val ≤ i₂.val → i₂ ∈ evSet → i₁ ∈ evSet := by
      intro i₁ i₂ hle hi₂
      suffices ∀ d : ℕ, (hd : i₂.val - d < k - 1) → (⟨i₂.val - d, hd⟩ : Fin (k - 1)) ∈ evSet from
        (Fin.ext (by dsimp; omega) : (⟨i₂.val - (i₂.val - i₁.val), by omega⟩ : Fin (k - 1)) = i₁) ▸
          this (i₂.val - i₁.val) (by omega)
      intro d; induction d with
      | zero => intro _; simpa using hi₂
      | succ d ih =>
        intro hd
        by_cases hlt_d : d < i₂.val
        · have hprev := ih (by omega)
          simp only [evSet, Finset.mem_filter, Finset.mem_univ, true_and] at hprev ⊢
          exact mono_even (i₂.val - (d + 1) + 1) (by omega) (by have := i₂.isLt; omega)
            (by simpa [show 2 * (i₂.val - (d + 1) + 1 + 1) = 2 * (i₂.val - d + 1) by omega] using
              hprev)
        · exact (Fin.ext (by dsimp; omega) :
            (⟨i₂.val - d, by omega⟩ : Fin (k - 1)) = ⟨i₂.val - (d + 1), hd⟩) ▸ ih (by omega)
    have card_lt : ∀ m : ℕ, m ≤ k - 1 →
        (Finset.univ.filter (fun j : Fin (k - 1) ↦ j.val < m)).card = m := fun m hm ↦ by
      simpa using (Finset.card_bij (s := (Finset.univ : Finset (Fin m)))
        (fun a _ ↦ (⟨a.val, by omega⟩ : Fin (k - 1))) (fun a _ ↦ by simp [a.isLt])
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)).symm
    refine Finset.eq_of_subset_of_card_le (fun i hi ↦ ?_)
      (by rw [card_lt t.val (by have := t.isLt; omega)])
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hle := Finset.card_le_card
      (show Finset.univ.filter (fun j : Fin (k - 1) ↦ j.val < i.val + 1) ⊆ evSet from
        fun j hj ↦ hdown j i (by have := (Finset.mem_filter.mp hj).2; omega) hi)
    rw [card_lt (i.val + 1) (by have := i.isLt; omega)] at hle; dsimp [t]; omega
  refine ⟨t, (Finset.eq_of_subset_of_card_le ?_ (by
    rw [hDcard, Finset.card_image_of_injective _ (evenNoncleanCol_injective hk t),
      Finset.card_univ, Fintype.card_fin])).symm⟩
  intro j hj
  rcases Finset.mem_image.mp hj with ⟨s, _, rfl⟩
  by_cases hs0 : s.val = 0
  · rwa [(Fin.ext (by dsimp [evenNoncleanCol]; simp [hs0]) :
      evenNoncleanCol hk t s = ⟨0, by omega⟩)]
  · by_cases hsk : s.val = k
    · rwa [(Fin.ext (by dsimp [evenNoncleanCol]; have := t.isLt; split_ifs <;> omega) :
        evenNoncleanCol hk t s = ⟨2 * k - 1, by omega⟩)]
    · have hs_lt : s.val < k := by have := s.isLt; omega
      let idx : Fin (k - 1) := ⟨s.val - 1, by omega⟩
      by_cases hst : s.val ≤ t.val
      · have hmem_ev : idx ∈ evSet := by
          rw [hevSet_eq]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx]; omega
        simp only [evSet, Finset.mem_filter, Finset.mem_univ, true_and, idx] at hmem_ev
        rwa [(Fin.ext (by dsimp [evenNoncleanCol]; simp [hst]; omega) :
          evenNoncleanCol hk t s = ⟨2 * (s.val - 1 + 1), by omega⟩)]
      · have hnot_ev : idx ∉ evSet := by
          rw [hevSet_eq]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx]; omega
        simp only [evSet, Finset.mem_filter, Finset.mem_univ, true_and, idx] at hnot_ev
        rcases hpairD (2 * s.val - 1) (by omega) with hodd | hev
        · rwa [(Fin.ext (by dsimp [evenNoncleanCol]; simp [hst]) :
            evenNoncleanCol hk t s = ⟨2 * s.val - 1, by omega⟩)]
        · exact (hnot_ev ((Fin.ext (by dsimp; omega) :
            (⟨2 * s.val - 1 + 1, by omega⟩ : Fin (2 * k)) =
              ⟨2 * (s.val - 1 + 1), by omega⟩) ▸ hev)).elim

/-! ### 3. Subsection 5.1: Families $G(1, m)$ and $G(2, m)$ -/

private lemma isPowerContaminatingFinset_one_iff {m : ℕ} (hm : 1 ≤ m)
    (S : Finset (Fin 1 × Fin m)) :
    IsPowerContaminatingFinset S ↔
      (0, ⟨0, hm⟩) ∈ S ∧ (0, ⟨m - 1, by omega⟩) ∈ S ∧
        ∀ j : ℕ, (hj : j + 1 < m) →
          (0, ⟨j, by omega⟩) ∈ S ∨ (0, ⟨j + 1, hj⟩) ∈ S := by
  have fin1_eq : ∀ i : Fin 1, i = 0 := fun i ↦ Fin.ext (by have := i.isLt; omega)
  constructor
  · intro hS; have hSset := (isPowerContaminatingFinset_iff_coe S).mp hS
    have clean_of : ∀ {c : Fin m}, (0, c) ∉ S → IsCleanCol (S : Set _) c :=
      fun h ↦ isCleanCol_iff.mpr fun i hi ↦ h (fin1_eq i ▸ hi)
    exact ⟨by_contra fun h ↦ not_isCleanCol_zero (by omega) hm hSset (clean_of h),
      by_contra fun h ↦ not_isCleanCol_last (by omega) hm hSset (clean_of h),
      fun j hj ↦ by_contra fun hb ↦ by
        push Not at hb
        exact not_consecutive_clean_cols (by omega) hj hSset ⟨clean_of hb.1, clean_of hb.2⟩⟩
  · rintro ⟨h0, hlast, hpair⟩
    rw [isPowerContaminatingFinset_iff_coe, isPowerContaminatingSet_iff_forall]
    rintro ⟨i, j⟩; rw [fin1_eq i]
    by_cases hmem : (0, j) ∈ S
    · exact subset_powerContamClosure _ hmem
    · have hj0 : j.val ≠ 0 := fun heq ↦ hmem ((Fin.ext heq : j = ⟨0, hm⟩) ▸ h0)
      have hjlast : j.val ≠ m - 1 := fun heq ↦ hmem ((Fin.ext heq : j = ⟨m - 1, by omega⟩) ▸ hlast)
      have hl : (0, ⟨j.val - 1, by omega⟩) ∈ S :=
        (hpair (j.val - 1) (by have := j.isLt; omega)).resolve_right fun hr ↦
          hmem ((Fin.ext (by dsimp; omega) :
            (⟨j.val - 1 + 1, by have := j.isLt; omega⟩ : Fin m) = j) ▸ hr)
      have hr : (0, ⟨j.val + 1, by have := j.isLt; omega⟩) ∈ S :=
        (hpair j.val (by have := j.isLt; omega)).resolve_left fun hl' ↦
          hmem ((Fin.ext rfl : (⟨j.val, by omega⟩ : Fin m) = j) ▸ hl')
      have hmid := rule_horiz (c := j.val - 1) (by have := j.isLt; omega)
        (subset_powerContamClosure _ hl)
        (subset_powerContamClosure _
          (by simpa [show j.val - 1 + 2 = j.val + 1 by omega] using hr))
      rwa [(Fin.ext (by dsimp; omega) :
        (⟨j.val - 1 + 1, by have := j.isLt; omega⟩ : Fin m) = j)] at hmid

/-- For every integer $m \ge 1$, the number $\alpha_{1, m}$ of optimal power contaminating sets on
the path grid $G(1, m)$ equals $1$ when $m$ is odd and $m / 2$ when $m$ is even. -/
theorem optimalPowerContamCount_one {m : ℕ} (hm : 1 ≤ m) :
    optimalPowerContamCount 1 m = if Odd m then 1 else m / 2 := by
  have fin1_eq : ∀ i : Fin 1, i = 0 := fun i ↦ Fin.ext (by have := i.isLt; omega)
  split_ifs with hodd
  · rcases hodd with ⟨k, rfl⟩
    let S₀ : Finset (Fin 1 × Fin (2 * k + 1)) := oddColWordFinset (fun _ ↦ 0)
    have hS₀_cont : IsPowerContaminatingFinset S₀ := by
      rw [isPowerContaminatingFinset_one_iff (by omega)]
      refine ⟨mem_oddColWordFinset.mpr ⟨⟨0, by omega⟩, rfl⟩,
        mem_oddColWordFinset.mpr ⟨⟨k, by omega⟩, Prod.ext rfl (Fin.ext (by dsimp))⟩,
        fun j hj ↦ ?_⟩
      by_cases hm2 : j % 2 = 0
      · exact Or.inl (mem_oddColWordFinset.mpr
          ⟨⟨j / 2, by omega⟩, Prod.ext rfl (Fin.ext (by dsimp; omega))⟩)
      · exact Or.inr (mem_oddColWordFinset.mpr
          ⟨⟨(j + 1) / 2, by omega⟩, Prod.ext rfl (Fin.ext (by dsimp; omega))⟩)
    have hpcn : powerContamNumber 1 (2 * k + 1) = k + 1 := by
      rw [powerContamNumber_eq_iff]
      refine ⟨⟨S₀, hS₀_cont, card_oddColWordFinset _⟩, fun S hS ↦ ?_⟩
      have hle := cleanColFinset_card_le_odd (by omega) hS
      have hge := card_add_cleanColCount_ge S; rw [cleanColCount_def] at hge; omega
    rw [optimalPowerContamCount_def, hpcn]
    have heq_sing : (Finset.univ.powersetCard (k + 1)).filter
        (@IsPowerContaminatingFinset 1 (2 * k + 1)) = {S₀} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_singleton]
      refine ⟨fun ⟨hcard, hcont⟩ ↦ ?_,
        fun h ↦ by subst h; exact ⟨card_oddColWordFinset _, hS₀_cont⟩⟩
      obtain ⟨w, hw⟩ := exists_word_of_odd_card_eq (by omega) hcont hcard
      rw [← hw]; congr 1; funext t; exact fin1_eq (w t)
    rw [heq_sing, Finset.card_singleton]
  · rw [Nat.not_odd_iff_even] at hodd
    rcases hodd with ⟨k, hk_eq⟩
    have hk : 1 ≤ k := by omega
    obtain rfl : m = 2 * k := by omega
    let cfg (t : Fin k) : Finset (Fin 1 × Fin (2 * k)) :=
      Finset.univ.image fun s : Fin (k + 1) ↦ (0, evenNoncleanCol hk t s)
    have hcfg_card : ∀ t : Fin k, (cfg t).card = k + 1 := fun t ↦ by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦
        evenNoncleanCol_injective hk t (Prod.mk.inj h).2), Finset.card_univ, Fintype.card_fin]
    have hcfg_cont : ∀ t : Fin k, IsPowerContaminatingFinset (cfg t) := fun t ↦ by
      rw [isPowerContaminatingFinset_one_iff (by omega)]
      have mem_cfg : ∀ (s : ℕ) (hs : s < k + 1) (c : ℕ) (hc : c < 2 * k),
          (if s ≤ t.val then 2 * s else 2 * s - 1) = c → (0, ⟨c, hc⟩) ∈ cfg t := fun s hs c hc h ↦
        Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_univ _, Prod.ext rfl (Fin.ext h)⟩
      refine ⟨mem_cfg 0 (by omega) 0 (by omega) (by simp),
        mem_cfg k (by omega) (2 * k - 1) (by omega) (by have := t.isLt; split_ifs <;> omega),
        fun j hj ↦ ?_⟩
      by_cases hle : j ≤ 2 * t.val
      · by_cases hm2 : j % 2 = 0
        · exact Or.inl (mem_cfg (j / 2) (by omega) j (by omega) (by split_ifs <;> omega))
        · exact Or.inr (mem_cfg (j / 2 + 1) (by omega) (j + 1) hj (by split_ifs <;> omega))
      · by_cases hm2 : j % 2 = 1
        · exact Or.inl (mem_cfg ((j + 1) / 2) (by omega) j (by omega) (by split_ifs <;> omega))
        · exact Or.inr (mem_cfg (j / 2 + 1) (by omega) (j + 1) hj (by split_ifs <;> omega))
    have hpcn : powerContamNumber 1 (2 * k) = k + 1 :=
      powerContamNumber_eq_iff.mpr ⟨⟨cfg ⟨0, hk⟩, hcfg_cont _, hcfg_card _⟩, fun S hS ↦
        (exists_evenNoncleanCol_of_contaminating (by omega) hk hS).1.trans Finset.card_image_le⟩
    rw [optimalPowerContamCount_def, hpcn, show 2 * k / 2 = k by omega]
    simpa using (Finset.card_bij (s := (Finset.univ : Finset (Fin k))) (fun t _ ↦ cfg t)
      (fun t _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcfg_card t⟩, hcfg_cont t⟩)
      (fun t₁ _ t₂ _ heq ↦ by
        have hsnd : (cfg t₁).image Prod.snd = (cfg t₂).image Prod.snd := by rw [heq]
        have hsimp : ∀ t : Fin k,
            (cfg t).image Prod.snd = Finset.univ.image (evenNoncleanCol hk t) :=
          fun t ↦ by ext j; simp [cfg]
        rw [hsimp, hsimp] at hsnd; exact evenNoncleanCol_image_inj hk hsnd)
      (fun S hS ↦ by
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
        have hinj_snd : Set.InjOn Prod.snd (S : Set (Fin 1 × Fin (2 * k))) :=
          fun u₁ _ u₂ _ h2 ↦ Prod.ext ((fin1_eq u₁.1).trans (fin1_eq u₂.1).symm) h2
        obtain ⟨t, ht⟩ := (exists_evenNoncleanCol_of_contaminating (by omega) hk hS.2).2
          (by rw [Finset.card_image_of_injOn hinj_snd, hS.1.2])
        refine ⟨t, Finset.mem_univ _, ?_⟩
        ext ⟨i, j⟩; rw [fin1_eq i]
        have hmem_snd : (0, j) ∈ S ↔ j ∈ S.image Prod.snd := by
          simp only [Finset.mem_image, Prod.exists]
          exact ⟨fun h ↦ ⟨_, _, h, rfl⟩, fun ⟨i', _, h, heq⟩ ↦ heq ▸ (fin1_eq i' ▸ h)⟩
        rw [hmem_snd, ht]; simp [cfg])).symm

private def evenTwoRowConfig {k : ℕ} (hk : 1 ≤ k) (t : Fin k) (r : Fin (k + 1) → Fin 2) :
    Finset (Fin 2 × Fin (2 * k)) :=
  Finset.univ.image fun s : Fin (k + 1) ↦ (r s, evenNoncleanCol hk t s)

private lemma card_evenTwoRowConfig {k : ℕ} (hk : 1 ≤ k) (t : Fin k)
    (r : Fin (k + 1) → Fin 2) : (evenTwoRowConfig hk t r).card = k + 1 := by
  rw [evenTwoRowConfig, Finset.card_image_of_injective _ (fun _ _ h ↦
    evenNoncleanCol_injective hk t (Prod.mk.inj h).2), Finset.card_univ, Fintype.card_fin]

private lemma isPowerContaminatingFinset_evenTwoRowConfig_iff {k : ℕ} (hk : 1 ≤ k)
    (t : Fin k) (r : Fin (k + 1) → Fin 2) :
    IsPowerContaminatingFinset (evenTwoRowConfig hk t r) ↔
      r ⟨t.val, by have := t.isLt; omega⟩ ≠ r ⟨t.val + 1, by have := t.isLt; omega⟩ := by
  let S : Set (Fin 2 × Fin (2 * k)) := (evenTwoRowConfig hk t r : Set (Fin 2 × Fin (2 * k)))
  have hmemS : ∀ s : Fin (k + 1), (r s, evenNoncleanCol hk t s) ∈ S := fun s ↦
    Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩)
  constructor
  · intro hcont heq
    let rVal (a : ℕ) : Fin 2 := if h : a < k + 1 then r ⟨a, h⟩ else 0
    have hrVal : ∀ (a : ℕ) (ha : a < k + 1), rVal a = r ⟨a, ha⟩ := fun a ha ↦ by
      simp only [rVal, ha, ↓reduceDIte]
    have heqV : rVal t.val = rVal (t.val + 1) := by
      rw [hrVal t.val (by have := t.isLt; omega), hrVal (t.val + 1) (by have := t.isLt; omega)]
      exact heq
    let rowAt (j : Fin (2 * k)) : Option (Fin 2) :=
      if j.val ≤ 2 * t.val then
        if j.val % 2 = 0 then some (rVal (j.val / 2))
        else if rVal (j.val / 2) = rVal (j.val / 2 + 1) then some (rVal (j.val / 2)) else none
      else
        if j.val % 2 = 1 then some (rVal ((j.val + 1) / 2))
        else if rVal (j.val / 2) = rVal (j.val / 2 + 1) then some (rVal (j.val / 2)) else none
    have hclosed : IsPowerContamClosed { u : Fin 2 × Fin (2 * k) | rowAt u.2 = some u.1 } := by
      refine isPowerContamClosed_of_colOption rowAt ?_
        (fun _ _ r₁ r₂ _ _ ↦ by have := r₁.isLt; have := r₂.isLt; omega) ?_
      · intro j hj r₁ r₂ h1 h2; dsimp only [rowAt] at h1 h2
        split_ifs at h1 h2 <;>
          first
          | omega
          | exact (Option.some.inj h1).symm.trans (Option.some.inj h2)
          | (rw [← Option.some.inj h1, ← Option.some.inj h2]
             first
             | (congr 1; omega)
             | (have hq : j / 2 = t.val ∧ (j + 1 + 1) / 2 = t.val + 1 := (by omega)
                rw [hq.1, hq.2]; exact heqV)
             | (have hq : (j + 1) / 2 = j / 2 + 1 := (by omega); rwa [hq])
             | (have hq : (j + 1 + 1) / 2 = j / 2 + 1 := (by omega); rwa [hq]))
      · intro j hj r₀ h1 h2; dsimp only [rowAt] at h1 h2 ⊢
        split_ifs at h1 h2 ⊢ <;>
          first
          | omega
          | (have h1' := Option.some.inj h1; have h2' := Option.some.inj h2
             first
             | (exfalso; apply ‹_ ≠ _›
                first
                | (rw [show (j + 1) / 2 = j / 2 by omega]
                   rw [show (j + 2) / 2 = j / 2 + 1 by omega] at h2'; exact h1'.trans h2'.symm)
                | (rw [show (j + 2 + 1) / 2 = (j + 1) / 2 + 1 by omega] at h2'
                   exact h1'.trans h2'.symm))
             | (congr 1
                first
                | (rw [show (j + 1) / 2 = j / 2 by omega]; exact h1')
                | (rw [show (j + 1) / 2 = j / 2 + 1 by omega,
                       ← ‹rVal (j / 2) = rVal (j / 2 + 1)›]; exact h1')))
    have hsub : S ⊆ { u : Fin 2 × Fin (2 * k) | rowAt u.2 = some u.1 } := by
      intro u hu
      simp only [S, evenTwoRowConfig, Finset.coe_image, Finset.coe_univ, Set.image_univ] at hu
      rcases hu with ⟨s, rfl⟩; dsimp [rowAt, evenNoncleanCol]
      by_cases hst : s.val ≤ t.val
      · simp only [hst, ↓reduceIte, show 2 * s.val ≤ 2 * t.val by omega,
          show 2 * s.val % 2 = 0 by omega, show 2 * s.val / 2 = s.val by omega, hrVal s.val s.isLt]
      · simp only [hst, ↓reduceIte, show ¬ (2 * s.val - 1 ≤ 2 * t.val) by omega,
          show (2 * s.val - 1) % 2 = 1 by omega, show (2 * s.val - 1 + 1) / 2 = s.val by omega,
          hrVal s.val s.isLt]
    let other : Fin 2 := ⟨1 - (r ⟨0, by omega⟩).val, by have := (r ⟨0, by omega⟩).isLt; omega⟩
    have hrow := powerContamClosure_minimal hsub hclosed
      (isPowerContaminatingSet_iff_forall.mp ((isPowerContaminatingFinset_iff_coe _).mp hcont)
        (other, ⟨0, by omega⟩))
    change rowAt ⟨0, by omega⟩ = some other at hrow
    simp only [rowAt, Nat.zero_le, ↓reduceIte, Nat.zero_mod, Nat.zero_div,
      hrVal 0 (by omega)] at hrow
    have hval := congrArg Fin.val (Option.some.inj hrow)
    dsimp [other] at hval; have := (r ⟨0, by omega⟩).isLt; omega
  · intro hne
    rw [isPowerContaminatingFinset_iff_coe, isPowerContaminatingSet_iff_forall]
    let st : Fin (k + 1) := ⟨t.val, by have := t.isLt; omega⟩
    let st1 : Fin (k + 1) := ⟨t.val + 1, by have := t.isLt; omega⟩
    change r st ≠ r st1 at hne
    have h1 : (r st, ⟨2 * t.val, by have := t.isLt; omega⟩) ∈ powerContamClosure 2 (2 * k) S :=
      subset_powerContamClosure S
        ((Fin.ext (by dsimp [evenNoncleanCol, st]; split_ifs <;> omega) :
          evenNoncleanCol hk t st = ⟨2 * t.val, by have := t.isLt; omega⟩) ▸ hmemS st)
    have h2 : (r st1, ⟨2 * t.val + 1, by have := t.isLt; omega⟩) ∈
        powerContamClosure 2 (2 * k) S :=
      subset_powerContamClosure S
        ((Fin.ext (by dsimp [evenNoncleanCol, st1]; split_ifs <;> omega) :
          evenNoncleanCol hk t st1 = ⟨2 * t.val + 1, by have := t.isLt; omega⟩) ▸ hmemS st1)
    have hcol_2t : ∀ i : Fin 2,
        (i, ⟨2 * t.val, by have := t.isLt; omega⟩) ∈ powerContamClosure 2 (2 * k) S := by
      have hother : (r st1, ⟨2 * t.val, by have := t.isLt; omega⟩) ∈
          powerContamClosure 2 (2 * k) S := by
        refine mem_powerContamClosure_of_rulePair h1 h2 ((isPowerContamRulePair_def _ _ _).mpr ?_)
        have := (r st).isLt; have := (r st1).isLt; have := Fin.val_ne_of_ne hne
        by_cases h0 : (r st).val = 0
        · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
            ⟨by simp; omega, rfl, rfl, by simp⟩
        · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
            ⟨by simp; omega, rfl, rfl, by simp⟩
      intro i
      by_cases hi : i = r st
      · rwa [hi]
      · exact (Fin.ext (by
          have := i.isLt; have := (r st).isLt; have := (r st1).isLt
          have := Fin.val_ne_of_ne hi; have := Fin.val_ne_of_ne hne; omega) : r st1 = i) ▸ hother
    have hcol_2t1 := full_col_step_right (by have := t.isLt; omega) hcol_2t h2
    have hright : ∀ d : ℕ, (hd : t.val + d < k) → ∀ i : Fin 2,
        (i, ⟨2 * (t.val + d), by omega⟩) ∈ powerContamClosure 2 (2 * k) S ∧
          (i, ⟨2 * (t.val + d) + 1, by omega⟩) ∈ powerContamClosure 2 (2 * k) S := fun d ↦ by
      induction d with
      | zero => intro _ i; exact ⟨hcol_2t i, hcol_2t1 i⟩
      | succ d ih =>
        intro hd; let sn : Fin (k + 1) := ⟨t.val + d + 2, by omega⟩
        have hseed : (r sn, ⟨2 * (t.val + d) + 3, by omega⟩) ∈ powerContamClosure 2 (2 * k) S :=
          subset_powerContamClosure S
            ((Fin.ext (by dsimp [evenNoncleanCol, sn]; split_ifs <;> omega) :
              evenNoncleanCol hk t sn = ⟨2 * (t.val + d) + 3, by omega⟩) ▸ hmemS sn)
        have hj := full_col_jump_right (c := 2 * (t.val + d) + 1) (by omega)
          (fun i ↦ (ih (by omega) i).2) hseed
        intro i
        exact ⟨by simpa [show 2 * (t.val + (d + 1)) = 2 * (t.val + d) + 1 + 1 by omega]
            using hj.1 i,
          by simpa [show 2 * (t.val + (d + 1)) + 1 = 2 * (t.val + d) + 1 + 2 by omega]
            using hj.2 i⟩
    have hleft : ∀ d : ℕ, (hd : d ≤ t.val) → ∀ i : Fin 2,
        (i, ⟨2 * (t.val - d), by have := t.isLt; omega⟩) ∈ powerContamClosure 2 (2 * k) S ∧
          (∀ _ : d ≠ 0, (i, ⟨2 * (t.val - d) + 1, by have := t.isLt; omega⟩) ∈
            powerContamClosure 2 (2 * k) S) := fun d ↦ by
      induction d with
      | zero => intro _ i; exact ⟨hcol_2t i, fun h0 ↦ (h0 rfl).elim⟩
      | succ d ih =>
        intro hd; let sp : Fin (k + 1) := ⟨t.val - (d + 1), by have := t.isLt; omega⟩
        have hseed : (r sp, ⟨2 * (t.val - (d + 1)), by have := t.isLt; omega⟩) ∈
            powerContamClosure 2 (2 * k) S :=
          subset_powerContamClosure S
            ((Fin.ext (by dsimp [evenNoncleanCol, sp]; split_ifs <;> omega) :
              evenNoncleanCol hk t sp = ⟨2 * (t.val - (d + 1)), by have := t.isLt; omega⟩) ▸
              hmemS sp)
        have hj := full_col_jump_left (c := 2 * (t.val - (d + 1))) (by have := t.isLt; omega)
          (fun i ↦ by simpa [show 2 * (t.val - (d + 1)) + 2 = 2 * (t.val - d) by omega] using
            (ih (by omega) i).1) hseed
        intro i; exact ⟨hj.2 i, fun _ ↦ hj.1 i⟩
    rintro ⟨i, j⟩
    by_cases hj : 2 * t.val ≤ j.val
    · let d := j.val / 2 - t.val
      by_cases hm : j.val % 2 = 0
      · rw [(Fin.ext (by dsimp [d]; omega) : j = ⟨2 * (t.val + d), by have := j.isLt; omega⟩)]
        exact (hright d (by have := j.isLt; omega) i).1
      · rw [(Fin.ext (by dsimp [d]; omega) : j = ⟨2 * (t.val + d) + 1, by have := j.isLt; omega⟩)]
        exact (hright d (by have := j.isLt; omega) i).2
    · let d := t.val - j.val / 2
      by_cases hm : j.val % 2 = 0
      · rw [(Fin.ext (by dsimp [d]; omega) : j = ⟨2 * (t.val - d), by have := t.isLt; omega⟩)]
        exact (hleft d (by dsimp [d]; omega) i).1
      · rw [(Fin.ext (by dsimp [d]; omega) :
          j = ⟨2 * (t.val - d) + 1, by have := t.isLt; have := j.isLt; omega⟩)]
        exact (hleft d (by dsimp [d]; omega) i).2 (by dsimp [d]; omega)

/-- For every integer $k \ge 1$, the number $\alpha_{2, 2k}$ of optimal power contaminating sets on
the two-row even-width grid $G(2, 2k)$ equals $k 2^k$. -/
theorem optimalPowerContamCount_two_even {k : ℕ} (hk : 1 ≤ k) :
    optimalPowerContamCount 2 (2 * k) = k * 2 ^ k := by
  let expandRow (t : Fin k) (f : Fin k → Fin 2) (s : Fin (k + 1)) : Fin 2 :=
    if h1 : s.val ≤ t.val then f ⟨s.val, by have := t.isLt; omega⟩
    else if s.val = t.val + 1 then ⟨1 - (f t).val, by have := (f t).isLt; omega⟩
    else f ⟨s.val - 1, by have := s.isLt; omega⟩
  have hexpand_ne : ∀ (t : Fin k) (f : Fin k → Fin 2),
      expandRow t f ⟨t.val, by have := t.isLt; omega⟩ ≠
        expandRow t f ⟨t.val + 1, by have := t.isLt; omega⟩ := fun t f h ↦ by
    have hval := congrArg Fin.val h
    rw [show (expandRow t f ⟨t.val, by have := t.isLt; omega⟩).val = (f t).val by simp [expandRow],
      show (expandRow t f ⟨t.val + 1, by have := t.isLt; omega⟩).val = 1 - (f t).val by
        simp [expandRow]] at hval
    have := (f t).isLt; omega
  have hpcn : powerContamNumber 2 (2 * k) = k + 1 := powerContamNumber_eq_iff.mpr
    ⟨⟨evenTwoRowConfig hk ⟨0, hk⟩ (expandRow ⟨0, hk⟩ (fun _ ↦ 0)),
      (isPowerContaminatingFinset_evenTwoRowConfig_iff hk _ _).mpr (hexpand_ne ⟨0, hk⟩ (fun _ ↦ 0)),
      card_evenTwoRowConfig hk _ _⟩, fun S hS ↦
        (exists_evenNoncleanCol_of_contaminating (by omega) hk hS).1.trans Finset.card_image_le⟩
  rw [optimalPowerContamCount_def, hpcn]
  have huniv_card : (Finset.univ : Finset (Fin k × (Fin k → Fin 2))).card = k * 2 ^ k := by simp
  rw [← huniv_card]
  refine (Finset.card_bij (fun (p : Fin k × (Fin k → Fin 2)) _ ↦
      evenTwoRowConfig hk p.1 (expandRow p.1 p.2))
    (fun p _ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_evenTwoRowConfig hk _ _⟩,
        (isPowerContaminatingFinset_evenTwoRowConfig_iff hk p.1 _).mpr (hexpand_ne p.1 p.2)⟩)
    ?_ ?_).symm
  · rintro ⟨t₁, f₁⟩ _ ⟨t₂, f₂⟩ _ heq
    have hsnd : (evenTwoRowConfig hk t₁ (expandRow t₁ f₁)).image Prod.snd =
        (evenTwoRowConfig hk t₂ (expandRow t₂ f₂)).image Prod.snd := by rw [heq]
    have himg : ∀ (t : Fin k) (r : Fin (k + 1) → Fin 2),
        (evenTwoRowConfig hk t r).image Prod.snd = Finset.univ.image (evenNoncleanCol hk t) :=
      fun t r ↦ by ext j; simp [evenTwoRowConfig]
    rw [himg, himg] at hsnd
    have ht : t₁ = t₂ := evenNoncleanCol_image_inj hk hsnd; subst ht
    have hrow_eq : expandRow t₁ f₁ = expandRow t₁ f₂ := funext fun s ↦ by
      have hmem : (expandRow t₁ f₁ s, evenNoncleanCol hk t₁ s) ∈
          evenTwoRowConfig hk t₁ (expandRow t₁ f₂) :=
        heq ▸ Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩
      rcases Finset.mem_image.mp hmem with ⟨s', _, hs'⟩
      exact (evenNoncleanCol_injective hk t₁ (Prod.mk.inj hs').2) ▸ (Prod.mk.inj hs').1.symm
    refine Prod.ext rfl (funext fun i ↦ ?_)
    by_cases hit : i.val ≤ t₁.val
    · simpa only [expandRow, hit, ↓reduceDIte] using
        congrFun hrow_eq ⟨i.val, by have := i.isLt; omega⟩
    · simpa only [expandRow, show ¬ (i.val + 1 ≤ t₁.val) by omega, ↓reduceDIte,
        show i.val + 1 ≠ t₁.val + 1 by omega, ↓reduceIte, Nat.add_sub_cancel] using
        congrFun hrow_eq ⟨i.val + 1, by have := i.isLt; omega⟩
  · intro S hS; rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    obtain ⟨⟨_, hcard⟩, hcont⟩ := hS
    obtain ⟨hge, hex_t⟩ := exists_evenNoncleanCol_of_contaminating (by omega) hk hcont
    have himg_le : (S.image Prod.snd).card ≤ S.card := Finset.card_image_le
    obtain ⟨t, ht⟩ := hex_t (by omega)
    have hinj_snd : Set.InjOn Prod.snd (S : Set (Fin 2 × Fin (2 * k))) :=
      Finset.injOn_of_card_image_eq (by omega)
    have hex_row : ∀ s : Fin (k + 1), ∃ i : Fin 2, (i, evenNoncleanCol hk t s) ∈ S := fun s ↦ by
      rcases Finset.mem_image.mp
        (ht ▸ Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩) with ⟨⟨i, _⟩, hij, rfl⟩
      exact ⟨i, hij⟩
    choose r hr using hex_row
    have hS_eq : S = evenTwoRowConfig hk t r := Finset.eq_of_subset_of_card_le
      (fun ⟨i, j⟩ hij ↦ by
        rcases Finset.mem_image.mp
          (ht ▸ Finset.mem_image.mpr ⟨(i, j), hij, rfl⟩) with ⟨s, _, rfl⟩
        rw [hinj_snd hij (hr s) rfl]; exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩)
      (by rw [hcard, card_evenTwoRowConfig hk t r])
    have hr_ne := (isPowerContaminatingFinset_evenTwoRowConfig_iff hk t r).mp (hS_eq ▸ hcont)
    let f : Fin k → Fin 2 := fun i ↦
      if i.val ≤ t.val then r ⟨i.val, by have := i.isLt; omega⟩
      else r ⟨i.val + 1, by have := i.isLt; omega⟩
    refine ⟨(t, f), Finset.mem_univ _, ?_⟩
    rw [hS_eq]; congr 1; funext s; dsimp [expandRow, f]
    by_cases h1 : s.val ≤ t.val
    · simp only [h1, ↓reduceDIte, ↓reduceIte]
    · by_cases h2 : s.val = t.val + 1
      · rw [(Fin.ext h2 : s = ⟨t.val + 1, by have := t.isLt; omega⟩)]
        simp only [show ¬ (t.val + 1 ≤ t.val) by omega, ↓reduceDIte, ↓reduceIte, le_rfl]
        have := (r ⟨t.val, by have := t.isLt; omega⟩).isLt
        have := (r ⟨t.val + 1, by have := t.isLt; omega⟩).isLt
        have := Fin.val_ne_of_ne hr_ne; exact Fin.ext (by dsimp; omega)
      · simp only [h1, ↓reduceDIte, h2, ↓reduceIte, show ¬ (s.val - 1 ≤ t.val) by omega]
        exact congrArg r (Fin.ext (by dsimp; omega))

/-- For every integer $k \ge 2$, the sequence $\alpha_{2, 2k}$ satisfies the linear recurrence
$\alpha_{2, 2k} = 2 \alpha_{2, 2k - 2} + 2^k$. -/
theorem optimalPowerContamCount_two_even_rec {k : ℕ} (hk : 2 ≤ k) :
    optimalPowerContamCount 2 (2 * k) =
      2 * optimalPowerContamCount 2 (2 * k - 2) + 2 ^ k := by
  rw [optimalPowerContamCount_two_even (by omega), show 2 * k - 2 = 2 * (k - 1) by omega,
    optimalPowerContamCount_two_even (by omega)]
  rcases k with _ | _ | k'
  · omega
  · omega
  · simp only [Nat.add_sub_cancel]; rw [pow_succ']; ring

/-- For every integer $k \ge 1$, $\alpha_{2, 2k}$ satisfies the recurrence
$\alpha_{2, 2k} = 2 \alpha'_{2, 2(k - 1)} + 2^k$ under the convention $\alpha'_{2, 0} = 0$. -/
theorem optimalPowerContamCount_two_even_rec_with_zero {k : ℕ} (hk : 1 ≤ k) :
    optimalPowerContamCount 2 (2 * k) =
      2 * (if k - 1 = 0 then 0 else optimalPowerContamCount 2 (2 * (k - 1))) + 2 ^ k := by
  split_ifs with hk1
  · obtain rfl : k = 1 := by omega
    rw [optimalPowerContamCount_two_even le_rfl]; norm_num
  · rw [show 2 * (k - 1) = 2 * k - 2 by omega]
    exact optimalPowerContamCount_two_even_rec (by omega)

private def twoRowOddFullConfig {k : ℕ} (t₀ : Fin (k + 1)) (r : Fin (k + 1) → Fin 2) :
    Finset (Fin 2 × Fin (2 * k + 1)) :=
  oddColWordFinset r ∪
    {(⟨1 - (r t₀).val, by have := (r t₀).isLt; omega⟩, ⟨2 * t₀.val, by omega⟩)}

private lemma card_twoRowOddFullConfig {k : ℕ} (t₀ : Fin (k + 1)) (r : Fin (k + 1) → Fin 2) :
    (twoRowOddFullConfig t₀ r).card = k + 2 := by
  have hnot_mem : (⟨1 - (r t₀).val, by have := (r t₀).isLt; omega⟩,
      (⟨2 * t₀.val, by omega⟩ : Fin (2 * k + 1))) ∉ oddColWordFinset r := by
    intro hm; rcases mem_oddColWordFinset.mp hm with ⟨s, hs⟩
    have hst : s = t₀ := Fin.ext (by have := Fin.mk.inj (Prod.mk.inj hs).2; omega)
    subst hst; have hval := congrArg Fin.val (Prod.mk.inj hs).1
    have := (r s).isLt; dsimp at hval; omega
  rw [twoRowOddFullConfig, Finset.union_comm, Finset.singleton_union,
    Finset.card_insert_of_notMem hnot_mem, card_oddColWordFinset]

private lemma isPowerContaminatingFinset_twoRowOddFullConfig {k : ℕ}
    (t₀ : Fin (k + 1)) (r : Fin (k + 1) → Fin 2) :
    IsPowerContaminatingFinset (twoRowOddFullConfig t₀ r) := by
  rw [isPowerContaminatingFinset_iff_coe]
  refine full_grid_of_full_even_col t₀ ?_ fun s ↦ ⟨r s,
    Finset.mem_coe.mpr (Finset.mem_union_left _ (mem_oddColWordFinset.mpr ⟨s, rfl⟩))⟩
  intro i
  by_cases hi : i = r t₀
  · exact hi ▸ subset_powerContamClosure _
      (Finset.mem_coe.mpr (Finset.mem_union_left _ (mem_oddColWordFinset.mpr ⟨t₀, rfl⟩)))
  · exact (Fin.ext (by
      have := i.isLt; have := (r t₀).isLt; have := Fin.val_ne_of_ne hi; dsimp; omega) :
      (⟨1 - (r t₀).val, by have := (r t₀).isLt; omega⟩ : Fin 2) = i) ▸ subset_powerContamClosure _
      (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_singleton_self _)))

private lemma powerContamNumber_two_odd {k : ℕ} : powerContamNumber 2 (2 * k + 1) = k + 2 := by
  rw [powerContamNumber_eq_iff]
  refine ⟨⟨twoRowOddFullConfig ⟨0, by omega⟩ (fun _ ↦ 0),
    isPowerContaminatingFinset_twoRowOddFullConfig _ _,
    card_twoRowOddFullConfig _ _⟩, fun S hS ↦ ?_⟩
  by_contra hlt
  have hcle := cleanColFinset_card_le_odd (by omega) hS
  have hge := card_add_cleanColCount_ge S; rw [cleanColCount_def] at hge
  obtain ⟨r, hr⟩ := exists_word_of_odd_card_eq (by omega) hS (by omega)
  let wVal (a : ℕ) : Option (Fin 2) := if h : a < k + 1 then some (r ⟨a, h⟩) else none
  let rowAt (j : Fin (2 * k + 1)) : Option (Fin 2) :=
    if j.val % 2 = 0 then wVal (j.val / 2)
    else if wVal (j.val / 2) = wVal (j.val / 2 + 1) then wVal (j.val / 2) else none
  have hclosed := isPowerContamClosed_oddBridge r (fun t ↦ by
    have := (r ⟨t.val, by omega⟩).isLt; have := (r ⟨t.val + 1, by omega⟩).isLt; omega)
  have hsub : (S : Set (Fin 2 × Fin (2 * k + 1))) ⊆
      { u : Fin 2 × Fin (2 * k + 1) | rowAt u.2 = some u.1 } := by
    intro u hu; rw [← hr] at hu; rcases mem_oddColWordFinset.mp hu with ⟨t, rfl⟩
    change rowAt ⟨2 * t.val, by omega⟩ = some (r t)
    simp only [rowAt, Nat.mul_mod_right, ↓reduceIte, show 2 * t.val / 2 = t.val by omega,
      wVal, t.isLt, ↓reduceDIte]
  let other : Fin 2 := ⟨1 - (r ⟨0, by omega⟩).val, by have := (r ⟨0, by omega⟩).isLt; omega⟩
  have hrow := powerContamClosure_minimal hsub hclosed
    (isPowerContaminatingSet_iff_forall.mp ((isPowerContaminatingFinset_iff_coe S).mp hS)
      (other, ⟨0, by omega⟩))
  change rowAt ⟨0, by omega⟩ = some other at hrow
  simp only [rowAt, Nat.zero_mod, ↓reduceIte, Nat.zero_div, wVal,
    show 0 < k + 1 by omega, ↓reduceDIte] at hrow
  have hval := congrArg Fin.val (Option.some.inj hrow)
  dsimp [other] at hval; have := (r ⟨0, by omega⟩).isLt; omega

/-- Every optimal power contaminating set of the two-row odd-width grid $G(2, 2k + 1)$ ($k \ge 0$)
has either $k$ clean columns or (when $k \ge 1$) $k - 1$ clean columns. -/
theorem cleanColCount_two_odd_eq {k : ℕ} {S : Finset (Fin 2 × Fin (2 * k + 1))}
    (hS : IsOptimalPowerContamFinset S) :
    cleanColCount S = k ∨ (1 ≤ k ∧ cleanColCount S = k - 1) := by
  obtain ⟨hcont, hcard⟩ := (isOptimalPowerContamFinset_def S).mp hS
  rw [powerContamNumber_two_odd] at hcard
  have hle : cleanColCount S ≤ k := by
    rw [cleanColCount_def]; exact cleanColFinset_card_le_odd (by omega) hcont
  have hge := card_add_cleanColCount_ge S; omega

/-- For every integer $k \ge 1$, the number of optimal power contaminating sets of $G(2, 2k + 1)$
having exactly $k$ clean columns equals $(k + 1) 2^k$. -/
theorem card_optimal_two_odd_clean_eq_k {k : ℕ} (hk : 1 ≤ k) :
    ((Finset.univ.powersetCard (powerContamNumber 2 (2 * k + 1))).filter
      (fun S : Finset (Fin 2 × Fin (2 * k + 1)) ↦
        IsPowerContaminatingFinset S ∧ cleanColCount S = k)).card = (k + 1) * 2 ^ k := by
  rw [powerContamNumber_two_odd]
  let mkRow (t₀ : Fin (k + 1)) (f : Fin k → Fin 2) (s : Fin (k + 1)) : Fin 2 :=
    if h1 : s.val < t₀.val then f ⟨s.val, by have := t₀.isLt; omega⟩
    else if s.val = t₀.val then 0
    else f ⟨s.val - 1, by have := s.isLt; omega⟩
  have hclean_cfg : ∀ (t₀ : Fin (k + 1)) (r : Fin (k + 1) → Fin 2),
      cleanColCount (twoRowOddFullConfig t₀ r) = k := fun t₀ r ↦ by
    rw [cleanColCount_def]
    refine le_antisymm (cleanColFinset_card_le_odd (by omega)
      (isPowerContaminatingFinset_twoRowOddFullConfig t₀ r))
      ((card_odd_cols_fin k).symm.trans_le (Finset.card_le_card fun j hj ↦ ?_))
    rw [mem_cleanColFinset, isCleanCol_iff]
    intro i hmem
    simp only [twoRowOddFullConfig, Finset.mem_coe, Finset.mem_union, mem_oddColWordFinset,
      Finset.mem_singleton] at hmem
    rcases (Finset.mem_filter.mp hj).2 with ⟨m, hm⟩
    rcases hmem with ⟨s, hs⟩ | hs <;> (have := Fin.mk.inj (Prod.mk.inj hs).2; omega)
  have huniv_card : (Finset.univ : Finset (Fin (k + 1) × (Fin k → Fin 2))).card =
      (k + 1) * 2 ^ k := by simp
  rw [← huniv_card]
  refine (Finset.card_bij (fun (p : Fin (k + 1) × (Fin k → Fin 2)) _ ↦
      twoRowOddFullConfig p.1 (mkRow p.1 p.2)) ?_ ?_ ?_).symm
  · intro p _
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_twoRowOddFullConfig p.1 _⟩,
        isPowerContaminatingFinset_twoRowOddFullConfig p.1 _, hclean_cfg p.1 _⟩
  · rintro ⟨t₁, f₁⟩ _ ⟨t₂, f₂⟩ _ heq; dsimp only at heq
    have hboth : ∀ (t₀ : Fin (k + 1)) (f : Fin k → Fin 2) (s : Fin (k + 1)),
        ((0, ⟨2 * s.val, by omega⟩) ∈ twoRowOddFullConfig t₀ (mkRow t₀ f) ∧
          (1, ⟨2 * s.val, by omega⟩) ∈ twoRowOddFullConfig t₀ (mkRow t₀ f)) ↔ s = t₀ := by
      intro t₀ f s
      refine ⟨fun ⟨h0, h1⟩ ↦ by_contra fun hne ↦ ?_, ?_⟩
      · have hmem_col : ∀ i : Fin 2,
            (i, (⟨2 * s.val, by omega⟩ : Fin (2 * k + 1))) ∈ twoRowOddFullConfig t₀ (mkRow t₀ f) →
            i = mkRow t₀ f s := fun i hm ↦ by
          simp only [twoRowOddFullConfig, Finset.mem_union, mem_oddColWordFinset,
            Finset.mem_singleton] at hm
          rcases hm with ⟨s', hs'⟩ | hs'
          · exact (Fin.ext (by have := Fin.mk.inj (Prod.mk.inj hs').2; omega) : s' = s) ▸
              (Prod.mk.inj hs').1
          · exact (hne (Fin.ext (by have := Fin.mk.inj (Prod.mk.inj hs').2; omega))).elim
        exact absurd ((hmem_col 0 h0).trans (hmem_col 1 h1).symm) (by decide)
      · rintro rfl
        have hmk0 : (mkRow s f s).val = 0 := congrArg Fin.val (by simp [mkRow] : mkRow s f s = 0)
        exact ⟨Finset.mem_union_left _ (mem_oddColWordFinset.mpr
            ⟨s, Prod.ext (Fin.ext hmk0.symm) rfl⟩),
          Finset.mem_union_right _ (Finset.mem_singleton.mpr
            (Prod.ext (Fin.ext (by dsimp; omega)) rfl))⟩
    have ht : t₁ = t₂ := (hboth t₂ f₂ t₁).mp (heq ▸ (hboth t₁ f₁ t₁).mpr rfl); subst ht
    refine Prod.ext rfl (funext fun i ↦ ?_); dsimp only
    let s : Fin (k + 1) :=
      if i.val < t₁.val then ⟨i.val, by have := i.isLt; omega⟩
      else ⟨i.val + 1, by have := i.isLt; omega⟩
    have hs_ne : s.val ≠ t₁.val := by
      by_cases hi : i.val < t₁.val <;> simp only [s, hi, ↓reduceIte] <;> dsimp <;> omega
    have hmk_eq : ∀ f : Fin k → Fin 2, mkRow t₁ f s = f i := fun f ↦ by
      by_cases hi : i.val < t₁.val
      · simp only [s, hi, ↓reduceIte, mkRow, ↓reduceDIte]
      · simp only [s, hi, ↓reduceIte, mkRow, show ¬ (i.val + 1 < t₁.val) by omega, ↓reduceDIte,
          show i.val + 1 ≠ t₁.val by omega, Nat.add_sub_cancel]
    have hmem : (f₁ i, (⟨2 * s.val, by omega⟩ : Fin (2 * k + 1))) ∈
        twoRowOddFullConfig t₁ (mkRow t₁ f₂) := by
      rw [← heq]
      exact Finset.mem_union_left _ (mem_oddColWordFinset.mpr ⟨s, Prod.ext (hmk_eq f₁).symm rfl⟩)
    simp only [twoRowOddFullConfig, Finset.mem_union, mem_oddColWordFinset,
      Finset.mem_singleton] at hmem
    rcases hmem with ⟨s', hs'⟩ | hs'
    · have hs_eq : s' = s := Fin.ext (by have := Fin.mk.inj (Prod.mk.inj hs').2; omega)
      rw [← hmk_eq f₂, ← hs_eq]; exact (Prod.mk.inj hs').1
    · exfalso; have := Fin.mk.inj (Prod.mk.inj hs').2; omega
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    obtain ⟨⟨_, hcard⟩, hcont, hclean⟩ := hS; rw [cleanColCount_def] at hclean
    have hclean_eq := cleanColFinset_eq_odd_of_card_eq (by omega) hcont hclean
    have hsub_even : ∀ u ∈ S, u.2.val % 2 = 0 := fun u hu ↦ by
      have hnc : u.2 ∉ cleanColFinset S :=
        fun hc ↦ isCleanCol_iff.mp (mem_cleanColFinset.mp hc) u.1 hu
      rw [hclean_eq] at hnc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.not_odd_iff_even] at hnc
      rcases hnc with ⟨t, ht⟩; omega
    have hcol_nonempty : ∀ s : Fin (k + 1), ∃ i : Fin 2, (i, ⟨2 * s.val, by omega⟩) ∈ S := by
      intro s
      have hnc : (⟨2 * s.val, by omega⟩ : Fin (2 * k + 1)) ∉ cleanColFinset S := by
        rw [hclean_eq]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rintro ⟨m, hm⟩; omega
      rw [mem_cleanColFinset, isCleanCol_iff] at hnc; push Not at hnc; exact hnc
    have hnot_inj : ¬ Set.InjOn Prod.snd (S : Set (Fin 2 × Fin (2 * k + 1))) := fun hinj ↦ by
      have hle := Finset.card_le_card (show S.image Prod.snd ⊆
          Finset.univ.filter (fun j : Fin (2 * k + 1) ↦ j.val % 2 = 0) from fun j hj ↦ by
        rcases Finset.mem_image.mp hj with ⟨u, hu, rfl⟩; simp [hsub_even u hu])
      rw [Finset.card_image_of_injOn hinj, hcard, card_even_cols_fin k] at hle; omega
    have hex_full : ∃ t₀ : Fin (k + 1),
        (0, ⟨2 * t₀.val, by omega⟩) ∈ S ∧ (1, ⟨2 * t₀.val, by omega⟩) ∈ S := by
      rw [Set.InjOn] at hnot_inj; push Not at hnot_inj
      rcases hnot_inj with ⟨⟨i₁, j₁⟩, h₁, ⟨i₂, j₂⟩, h₂, hj_eq, hne⟩
      dsimp at hj_eq; subst hj_eq
      have hm : j₁.val % 2 = 0 := hsub_even (i₁, j₁) h₁
      let t₀ : Fin (k + 1) := ⟨j₁.val / 2, by have := j₁.isLt; omega⟩
      rw [(Fin.ext (by dsimp [t₀]; omega) : j₁ = ⟨2 * t₀.val, by omega⟩)] at h₁ h₂
      have hi_ne : i₁ ≠ i₂ := fun hi ↦ hne (Prod.ext hi rfl)
      have := i₁.isLt; have := i₂.isLt; have := Fin.val_ne_of_ne hi_ne
      refine ⟨t₀, ?_, ?_⟩
      · by_cases h0 : i₁ = 0
        · exact h0 ▸ h₁
        · exact (Fin.ext (by have := Fin.val_ne_of_ne h0; omega) : i₂ = 0) ▸ h₂
      · by_cases h1 : i₁ = 1
        · exact h1 ▸ h₁
        · exact (Fin.ext (by have := Fin.val_ne_of_ne h1; omega) : i₂ = 1) ▸ h₂
    rcases hex_full with ⟨t₀, ht₀0, ht₀1⟩; choose r₀ hr₀ using hcol_nonempty
    let f : Fin k → Fin 2 := fun i ↦
      if i.val < t₀.val then r₀ ⟨i.val, by have := i.isLt; omega⟩
      else r₀ ⟨i.val + 1, by have := i.isLt; omega⟩
    refine ⟨(t₀, f), Finset.mem_univ _, Finset.eq_of_subset_of_card_le ?_
      (by rw [card_twoRowOddFullConfig, hcard])⟩
    intro u hu
    simp only [twoRowOddFullConfig, Finset.mem_union, mem_oddColWordFinset,
      Finset.mem_singleton] at hu
    rcases hu with ⟨s, rfl⟩ | rfl
    · by_cases h1 : s.val < t₀.val
      · simp only [mkRow, h1, ↓reduceDIte, f, ↓reduceIte]; exact hr₀ s
      · by_cases h2 : s.val = t₀.val
        · obtain rfl : s = t₀ := Fin.ext h2
          simp only [mkRow, lt_irrefl, ↓reduceDIte, ↓reduceIte]; exact ht₀0
        · have hmk : mkRow t₀ f s = r₀ s := by
            simp only [mkRow, h1, ↓reduceDIte, h2, ↓reduceIte, f,
              show ¬ (s.val - 1 < t₀.val) by omega]
            exact congrArg r₀ (Fin.ext (by dsimp; omega))
          rw [hmk]; exact hr₀ s
    · have hmk0 : (mkRow t₀ f t₀).val = 0 :=
        congrArg Fin.val (by simp [mkRow] : mkRow t₀ f t₀ = 0)
      rw [(Fin.ext (by dsimp; omega) :
        (⟨1 - (mkRow t₀ f t₀).val, by have := (mkRow t₀ f t₀).isLt; omega⟩ : Fin 2) = 1)]
      exact ht₀1

/-- For every integer $k \ge 1$, the optimal solution count on $G(2, 2k + 1)$ decomposes as
$\alpha_{2, 2k + 1} = (k + 1) 2^k + \beta_k$. -/
theorem optimalPowerContamCount_two_odd_decomp {k : ℕ} (hk : 1 ≤ k) :
    optimalPowerContamCount 2 (2 * k + 1) = (k + 1) * 2 ^ k + twoRowSuboptimalCleanCount k := by
  rw [optimalPowerContamCount_def, twoRowSuboptimalCleanCount_def,
    ← card_optimal_two_odd_clean_eq_k hk]
  let A := (Finset.univ.powersetCard (powerContamNumber 2 (2 * k + 1))).filter
    (@IsPowerContaminatingFinset 2 (2 * k + 1))
  let B := (Finset.univ.powersetCard (powerContamNumber 2 (2 * k + 1))).filter
    (fun S : Finset (Fin 2 × Fin (2 * k + 1)) ↦
      IsPowerContaminatingFinset S ∧ cleanColCount S = k)
  let C := (Finset.univ.powersetCard (powerContamNumber 2 (2 * k + 1))).filter
    (fun S : Finset (Fin 2 × Fin (2 * k + 1)) ↦
      IsPowerContaminatingFinset S ∧ cleanColCount S = k - 1)
  have hdisj : Disjoint B C := Finset.disjoint_left.mpr fun S hSB hSC ↦ by
    have := (Finset.mem_filter.mp hSB).2.2; have := (Finset.mem_filter.mp hSC).2.2; omega
  have hunion : A = B ∪ C := by
    ext S
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    refine ⟨fun ⟨hcard, hcont⟩ ↦ ?_,
      fun h ↦ by rcases h with ⟨a, b, _⟩ | ⟨a, b, _⟩ <;> exact ⟨a, b⟩⟩
    rcases cleanColCount_two_odd_eq ((isOptimalPowerContamFinset_def S).mpr ⟨hcont, hcard⟩)
      with hk_eq | ⟨_, hkm1⟩
    · exact Or.inl ⟨hcard, hcont, hk_eq⟩
    · exact Or.inr ⟨hcard, hcont, hkm1⟩
  rw [show ((Finset.univ.powersetCard (powerContamNumber 2 (2 * k + 1))).filter
      (@IsPowerContaminatingFinset 2 (2 * k + 1))).card = A.card from rfl,
    hunion, Finset.card_union_of_disjoint hdisj]

/-- Assuming `PowerContamTwoRowOddCountConjecture`, the number $\beta_k$ of optimal power
contaminating sets of $G(2, 2k + 1)$ with $k - 1$ clean columns satisfies
$\beta_k = 3 k (k + 1) 2^{k - 1}$ for every integer $k \ge 1$. -/
theorem twoRowSuboptimalCleanCount_eq_of_conjecture
    (hconj : PowerContamTwoRowOddCountConjecture) {k : ℕ} (hk : 1 ≤ k) :
    twoRowSuboptimalCleanCount k = 3 * k * (k + 1) * 2 ^ (k - 1) := by
  have htot := (powerContamTwoRowOddCountConjecture_def.mp hconj) k hk
  have hdec := optimalPowerContamCount_two_odd_decomp hk
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rcases k with _ | k'
    · omega
    · simp [pow_succ']
  rw [htot, hpow] at hdec
  have hlin : (k + 1) * (3 * k + 2) * 2 ^ (k - 1) =
      (k + 1) * (2 * 2 ^ (k - 1)) + 3 * k * (k + 1) * 2 ^ (k - 1) := by ring
  omega

/-! ### 4. Subsection 5.2: Family $G(3, 2k + 1)$ and Ternary Words -/

/-- A ternary word `oddColWordList w` avoids `{[0, 2], [2, 0]}` if and only if consecutive entries
of `w` differ by at most `1`. -/
lemma avoids_ternary13_iff_adj_natAbs_le_one {k : ℕ} (w : Fin (k + 1) → Fin 3) :
    (oddColWordList w).AvoidsFactorSet ternary13FactorSet ↔
      ∀ t : Fin k, ((w ⟨t.val, by omega⟩ : ℤ) - (w ⟨t.val + 1, by omega⟩ : ℤ)).natAbs ≤ 1 := by
  rw [oddColWordList_def, List.avoidsFactorSet_iff]
  constructor
  · intro havoid t
    have h1 := (w ⟨t.val, by omega⟩).isLt; have h2 := (w ⟨t.val + 1, by omega⟩).isLt
    by_contra hgt
    have hpair : [w ⟨t.val, by omega⟩, w ⟨t.val + 1, by omega⟩] ∈ ternary13FactorSet := by
      rw [mem_ternary13FactorSet]
      rcases (show ((w ⟨t.val, by omega⟩).val = 0 ∧ (w ⟨t.val + 1, by omega⟩).val = 2) ∨
          ((w ⟨t.val, by omega⟩).val = 2 ∧ (w ⟨t.val + 1, by omega⟩).val = 0) by omega) with
        ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl (by rw [(Fin.ext ha : w ⟨t.val, by omega⟩ = 0),
          (Fin.ext hb : w ⟨t.val + 1, by omega⟩ = 2)])
      · exact Or.inr (by rw [(Fin.ext ha : w ⟨t.val, by omega⟩ = 2),
          (Fin.ext hb : w ⟨t.val + 1, by omega⟩ = 0)])
    have hinf : [w ⟨t.val, by omega⟩, w ⟨t.val + 1, by omega⟩] <:+: List.ofFn w := by
      let L := List.ofFn w
      have hdt : (L.drop t.val).take 2 = [w ⟨t.val, by omega⟩, w ⟨t.val + 1, by omega⟩] := by
        apply List.ext_getElem (by simp [L]; omega)
        intro i hi1 hi2
        rw [List.getElem_take, List.getElem_drop]; simp only [L, List.getElem_ofFn]
        rcases i with _ | _ | i' <;> first | rfl | simp at hi2
      rw [← hdt]
      exact (List.take_prefix 2 (L.drop t.val)).isInfix.trans (List.drop_suffix t.val L).isInfix
    exact havoid _ hpair hinf
  · intro hadj u hu ⟨l, r, hlr⟩
    have hulen : u.length = 2 := by
      rw [mem_ternary13FactorSet] at hu; rcases hu with rfl | rfl <;> rfl
    have hllen : l.length + 2 + r.length = k + 1 := by
      have h := congrArg List.length hlr
      simp only [List.length_append, hulen, List.length_ofFn] at h; omega
    have hget : ∀ (j : ℕ) (hj : j < 2), w ⟨l.length + j, by omega⟩ = u[j]'(by omega) :=
      fun j hj ↦ by
        have hopt := congrArg (fun L : List (Fin 3) ↦ L[l.length + j]?) hlr.symm
        rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_ofFn,
          List.getElem?_eq_getElem (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)] at hopt
        simpa using Option.some.inj hopt
    have hd := hadj ⟨l.length, by omega⟩; dsimp only at hd
    rw [show w ⟨l.length, by omega⟩ = u[0]'(by omega) from by simpa using hget 0 (by omega),
      hget 1 (by omega)] at hd
    rw [mem_ternary13FactorSet] at hu; rcases hu with rfl | rfl <;> simp at hd

/-- Computable decidability of avoiding `{[0, 2], [2, 0]}` in `oddColWordList w`. -/
scoped instance instDecidableAvoidsTernary13 {k : ℕ} (w : Fin (k + 1) → Fin 3) :
    Decidable ((oddColWordList w).AvoidsFactorSet ternary13FactorSet) :=
  decidable_of_iff' _ (avoids_ternary13_iff_adj_natAbs_le_one w)

/-- For any odd-column configuration `oddColWordSet w` on $G(3, 2k + 1)$ whose ternary word
`oddColWordList w` avoids `{[0, 2], [2, 0]}`, its power contamination closure equals the
even-column bridge set `evenBridgeSet w`. -/
theorem closure_oddColWordSet_eq_evenBridgeSet {k : ℕ} (w : Fin (k + 1) → Fin 3)
    (havoid : (oddColWordList w).AvoidsFactorSet ternary13FactorSet) :
    powerContamClosure 3 (2 * k + 1) (oddColWordSet w) = evenBridgeSet w := by
  let wVal (a : ℕ) : Option (Fin 3) := if h : a < k + 1 then some (w ⟨a, h⟩) else none
  have hwVal : ∀ (a : ℕ) (ha : a < k + 1), wVal a = some (w ⟨a, ha⟩) := fun a ha ↦ by
    simp only [wVal, ha, ↓reduceDIte]
  let rowAt (j : Fin (2 * k + 1)) : Option (Fin 3) :=
    if j.val % 2 = 0 then wVal (j.val / 2)
    else if wVal (j.val / 2) = wVal (j.val / 2 + 1) then wVal (j.val / 2) else none
  have heq_set : evenBridgeSet w = { u : Fin 3 × Fin (2 * k + 1) | rowAt u.2 = some u.1 } := by
    ext ⟨r, j⟩; rw [mem_evenBridgeSet]; change _ ↔ rowAt j = some r; dsimp [rowAt]
    by_cases hm : j.val % 2 = 0
    · simp only [hm, ↓reduceIte]
      refine ⟨?_, fun hr ↦ ?_⟩
      · rintro (⟨t, ht⟩ | ⟨t, _, ht⟩)
        · rw [show j.val / 2 = t.val by have := Fin.mk.inj (Prod.mk.inj ht).2; omega,
            hwVal t.val t.isLt, (Prod.mk.inj ht).1]
        · exfalso; have := Fin.mk.inj (Prod.mk.inj ht).2; omega
      · let t : Fin (k + 1) := ⟨j.val / 2, by have := j.isLt; omega⟩
        rw [hwVal t.val t.isLt] at hr
        exact Or.inl ⟨t, Prod.ext (Option.some.inj hr).symm (Fin.ext (by dsimp [t]; omega))⟩
    · simp only [hm, ↓reduceIte]
      refine ⟨?_, fun hrow ↦ ?_⟩
      · rintro (⟨t, ht⟩ | ⟨t, hweq, ht⟩)
        · exfalso; have := Fin.mk.inj (Prod.mk.inj ht).2; omega
        · rw [show j.val / 2 = t.val by have := Fin.mk.inj (Prod.mk.inj ht).2; omega,
            hwVal t.val (by omega), hwVal (t.val + 1) (by omega)]
          simp only [Option.some.injEq, hweq, ↓reduceIte]; exact (Prod.mk.inj ht).1.symm
      · split_ifs at hrow with hweq
        let t : Fin k := ⟨j.val / 2, by have := j.isLt; omega⟩
        rw [hwVal t.val (by omega), hwVal (t.val + 1) (by omega)] at hweq
        rw [hwVal t.val (by omega)] at hrow
        exact Or.inr ⟨t, Option.some.inj hweq,
          Prod.ext ((Option.some.inj hrow).symm.trans (Option.some.inj hweq))
            (Fin.ext (by dsimp [t]; omega))⟩
  have hclosed : IsPowerContamClosed (evenBridgeSet w) := by
    rw [heq_set]
    exact isPowerContamClosed_oddBridge w ((avoids_ternary13_iff_adj_natAbs_le_one w).mp havoid)
  apply Set.Subset.antisymm
  · exact powerContamClosure_minimal
      (fun u hu ↦ mem_evenBridgeSet.mpr (Or.inl (mem_oddColWordSet.mp hu))) hclosed
  · intro u hu; rw [mem_evenBridgeSet] at hu
    rcases hu with ⟨t, rfl⟩ | ⟨t, hweq, rfl⟩
    · exact subset_powerContamClosure _ (mem_oddColWordSet.mpr ⟨t, rfl⟩)
    · exact rule_horiz (c := 2 * t.val) (by omega)
        (subset_powerContamClosure _
          (mem_oddColWordSet.mpr ⟨⟨t.val, by omega⟩, Prod.ext hweq.symm rfl⟩))
        (subset_powerContamClosure _
          (mem_oddColWordSet.mpr ⟨⟨t.val + 1, by omega⟩,
            Prod.ext rfl (Fin.ext (by dsimp; omega))⟩))

/-- When `oddColWordList w` avoids `{[0, 2], [2, 0]}`, every column of the closure of
`oddColWordSet w` in $G(3, 2k + 1)$ contains at most one contaminated cell. -/
theorem card_col_le_one_of_avoids {k : ℕ} (w : Fin (k + 1) → Fin 3)
    (havoid : (oddColWordList w).AvoidsFactorSet ternary13FactorSet)
    (j : Fin (2 * k + 1)) :
    (Finset.univ.filter (fun i : Fin 3 ↦
      (i, j) ∈ powerContamClosureFinset (oddColWordFinset w))).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun i₁ h₁ i₂ h₂ ↦ ?_
  have toB : ∀ i : Fin 3, (i, j) ∈ powerContamClosureFinset (oddColWordFinset w) →
      (i, j) ∈ evenBridgeSet w := fun i hi ↦ by
    rw [← closure_oddColWordSet_eq_evenBridgeSet w havoid, oddColWordSet_def,
      ← coe_powerContamClosureFinset]; exact hi
  have hm₁ := mem_evenBridgeSet.mp (toB i₁ (Finset.mem_filter.mp h₁).2)
  have hm₂ := mem_evenBridgeSet.mp (toB i₂ (Finset.mem_filter.mp h₂).2)
  rcases hm₁ with ⟨t₁, ht₁⟩ | ⟨t₁, _, ht₁⟩ <;> rcases hm₂ with ⟨t₂, ht₂⟩ | ⟨t₂, _, ht₂⟩ <;>
    first
    | (exfalso; have := Fin.mk.inj (Prod.mk.inj ht₁).2; have := Fin.mk.inj (Prod.mk.inj ht₂).2
       omega)
    | (have ht : t₁ = t₂ := Fin.ext (by
         have := Fin.mk.inj (Prod.mk.inj ht₁).2; have := Fin.mk.inj (Prod.mk.inj ht₂).2; omega)
       exact (Prod.mk.inj ht₁).1.trans (ht ▸ (Prod.mk.inj ht₂).1.symm))

/-- When `oddColWordList w` avoids `{[0, 2], [2, 0]}`, the odd-column configuration
`oddColWordSet w` does not contaminate $G(3, 2k + 1)$. -/
theorem not_contaminating_oddColWordSet_of_avoids {k : ℕ} (w : Fin (k + 1) → Fin 3)
    (havoid : (oddColWordList w).AvoidsFactorSet ternary13FactorSet) :
    ¬ IsPowerContaminatingSet (oddColWordSet w) := by
  intro hcont; rw [oddColWordSet_def] at hcont
  have hfin := (isPowerContaminatingFinset_iff_coe _).mpr hcont
  have hle := card_col_le_one_of_avoids w havoid ⟨0, by omega⟩
  have huniv : Finset.univ.filter (fun i : Fin 3 ↦
      (i, (⟨0, by omega⟩ : Fin (2 * k + 1))) ∈ powerContamClosureFinset (oddColWordFinset w)) =
      Finset.univ := by ext i; simp [(isPowerContaminatingFinset_def _).mp hfin]
  rw [huniv] at hle; simp at hle

private lemma three_by_three_diag_contaminates :
    IsPowerContaminatingSet ({(0, 0), (2, 2)} : Set (Fin 3 × Fin 3)) ∧
      IsPowerContaminatingSet ({(2, 0), (0, 2)} : Set (Fin 3 × Fin 3)) := by
  have h1 : IsPowerContaminatingFinset ({(0, 0), (2, 2)} : Finset (Fin 3 × Fin 3)) := by
    rw [← gridContaminatesBool_finset_iff]; decide
  have h2 : IsPowerContaminatingFinset ({(2, 0), (0, 2)} : Finset (Fin 3 × Fin 3)) := by
    rw [← gridContaminatesBool_finset_iff]; decide
  exact ⟨by simpa using (isPowerContaminatingFinset_iff_coe _).mp h1,
    by simpa using (isPowerContaminatingFinset_iff_coe _).mp h2⟩

/-- An odd-column configuration `oddColWordSet w` on $G(3, 2k + 1)$ fully contaminates the grid if
and only if its ternary word `oddColWordList w` does not avoid `{[0, 2], [2, 0]}`. -/
theorem isPowerContaminatingSet_oddColWordSet_iff {k : ℕ} (w : Fin (k + 1) → Fin 3) :
    IsPowerContaminatingSet (oddColWordSet w) ↔
      ¬ (oddColWordList w).AvoidsFactorSet ternary13FactorSet := by
  refine ⟨fun hcont havoid ↦ not_contaminating_oddColWordSet_of_avoids w havoid hcont,
    fun hnot ↦ ?_⟩
  rw [avoids_ternary13_iff_adj_natAbs_le_one] at hnot; push Not at hnot
  rcases hnot with ⟨t, ht⟩
  have hw1 := (w ⟨t.val, by omega⟩).isLt; have hw2 := (w ⟨t.val + 1, by omega⟩).isLt
  let emb := gridSubgridEmbed (n := 3) (m := 2 * k + 1) (n' := 3) (m' := 3) 0 (2 * t.val)
    (by omega) (by have := t.isLt; omega)
  have hblock : Set.range emb ⊆ powerContamClosure 3 (2 * k + 1) (oddColWordSet w) := by
    let a := w ⟨t.val, by omega⟩; let b := w ⟨t.val + 1, by omega⟩
    have hcont_ab : IsPowerContaminatingSet ({(a, 0), (b, 2)} : Set (Fin 3 × Fin 3)) := by
      rcases (show (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) by dsimp [a, b]; omega) with
        ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [(Fin.ext ha : a = 0), (Fin.ext hb : b = 2)]; exact three_by_three_diag_contaminates.1
      · rw [(Fin.ext ha : a = 2), (Fin.ext hb : b = 0)]; exact three_by_three_diag_contaminates.2
    refine range_subgridEmbed_subset_powerContamClosure 0 (2 * t.val) (by omega)
      (by have := t.isLt; omega) hcont_ab ?_
    rintro _ ⟨u, rfl | rfl, rfl⟩
    · exact subset_powerContamClosure _ (mem_oddColWordSet.mpr ⟨⟨t.val, by omega⟩,
        Prod.ext (Fin.ext (by simp [a])) (Fin.ext (by simp))⟩)
    · exact subset_powerContamClosure _ (mem_oddColWordSet.mpr ⟨⟨t.val + 1, by omega⟩,
        Prod.ext (Fin.ext (by simp [b])) (Fin.ext (by simp; omega))⟩)
  exact full_grid_of_full_even_col ⟨t.val, by omega⟩ (fun i ↦
    hblock ⟨(i, 0), Prod.ext (Fin.ext (by simp [emb])) (Fin.ext (by simp [emb]))⟩)
    (fun s ↦ ⟨w s, mem_oddColWordSet.mpr ⟨s, rfl⟩⟩)

/-- Equivalent existential-factor formulation of `isPowerContaminatingSet_oddColWordSet_iff`:
`oddColWordSet w` contaminates $G(3, 2k + 1)$ iff some factor in `ternary13FactorSet` is an infix
of `oddColWordList w`. -/
theorem isPowerContaminatingSet_oddColWordSet_iff_exists_infix {k : ℕ} (w : Fin (k + 1) → Fin 3) :
    IsPowerContaminatingSet (oddColWordSet w) ↔
      ∃ f ∈ ternary13FactorSet, f <:+: oddColWordList w := by
  rw [isPowerContaminatingSet_oddColWordSet_iff, List.avoidsFactorSet_iff]; push Not; rfl

/-- For every integer $k \ge 1$, the optimal solution count $\alpha_{3, 2k + 1}$ equals the number
of ternary words of length $k + 1$ over `Fin 3` containing a factor in `{[0, 2], [2, 0]}`. -/
theorem optimalPowerContamCount_three_odd {k : ℕ} (hk : 1 ≤ k) :
    optimalPowerContamCount 3 (2 * k + 1) =
      (Finset.univ.filter fun w : Fin (k + 1) → Fin 3 ↦
        ¬ (oddColWordList w).AvoidsFactorSet ternary13FactorSet).card := by
  let w₀ : Fin (k + 1) → Fin 3 := fun t ↦ if t.val = 0 then 0 else 2
  have hw₀_cont : IsPowerContaminatingFinset (oddColWordFinset w₀) := by
    rw [isPowerContaminatingFinset_iff_coe, ← oddColWordSet_def,
      isPowerContaminatingSet_oddColWordSet_iff, avoids_ternary13_iff_adj_natAbs_le_one]
    push Not; exact ⟨⟨0, hk⟩, by simp [w₀]⟩
  have hpcn : powerContamNumber 3 (2 * k + 1) = k + 1 := by
    rw [powerContamNumber_eq_iff]
    refine ⟨⟨oddColWordFinset w₀, hw₀_cont, card_oddColWordFinset w₀⟩, fun S hS ↦ ?_⟩
    have hle := cleanColFinset_card_le_odd (by omega) hS
    have hge := card_add_cleanColCount_ge S; rw [cleanColCount_def] at hge; omega
  rw [optimalPowerContamCount_def, hpcn]
  refine (Finset.card_bij (fun (w : Fin (k + 1) → Fin 3) _ ↦ oddColWordFinset w)
    (fun w hw ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_oddColWordFinset w⟩, by
        rw [isPowerContaminatingFinset_iff_coe, ← oddColWordSet_def,
          isPowerContaminatingSet_oddColWordSet_iff]
        exact (Finset.mem_filter.mp hw).2⟩)
    (fun w₁ _ w₂ _ heq ↦ funext fun t ↦ by
      have hmem : (w₁ t, (⟨2 * t.val, by omega⟩ : Fin (2 * k + 1))) ∈ oddColWordFinset w₂ :=
        heq ▸ mem_oddColWordFinset.mpr ⟨t, rfl⟩
      rcases mem_oddColWordFinset.mp hmem with ⟨t', ht'⟩
      exact (Prod.mk.inj ht').1.trans
        (congrArg w₂ (Fin.ext (by have := Fin.mk.inj (Prod.mk.inj ht').2; omega))))
    (fun S hS ↦ by
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
      obtain ⟨w, hS_eq⟩ := exists_word_of_odd_card_eq (by omega) hS.2 hS.1.2
      exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← isPowerContaminatingSet_oddColWordSet_iff, oddColWordSet_def, hS_eq]
        exact (isPowerContaminatingFinset_iff_coe S).mp hS.2⟩, hS_eq⟩)).symm

/-- Complementary counting identity for $G(3, 2k + 1)$ ($k \ge 1$): $\alpha_{3, 2k + 1}$ equals
$3^{k + 1}$ minus the number of ternary words of length $k + 1$ avoiding `{[0, 2], [2, 0]}`. -/
theorem optimalPowerContamCount_three_odd_eq_sub_avoids {k : ℕ} (hk : 1 ≤ k) :
    optimalPowerContamCount 3 (2 * k + 1) =
      3 ^ (k + 1) - (Finset.univ.filter fun w : Fin (k + 1) → Fin 3 ↦
        (oddColWordList w).AvoidsFactorSet ternary13FactorSet).card := by
  rw [optimalPowerContamCount_three_odd hk]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (k + 1) → Fin 3)))
    (p := fun w : Fin (k + 1) → Fin 3 ↦ (oddColWordList w).AvoidsFactorSet ternary13FactorSet)
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hsum; omega

end Papers.arxiv_2509_12756
