module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aurora Hiveley, "Experimenting with Permutation Wordle", arXiv:2506.23452,
https://arxiv.org/abs/2506.23452 (published in Journal of Integer Sequences, Vol. 29 (2026),
Article 26.1.7). Original paper copyright (c) 2025 Aurora Hiveley, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2506_23452.RhoOne

import Mathlib.Data.Fin.Rev

/-!
# Strict Optimality of Cyclic Shift at Cubic Order (`[x³] f_S(x)`)

Formalization of Conjecture 4.2 (`\label{conj:bestcubic}`), Theorem 4.3
(`\label{thm:indbestcubic}`), and Theorem 4.8 (`\label{thm:bestrho2}`) from Aurora Hiveley,
*Experimenting with Permutation Wordle* (`main.tex`,
`arXiv:2506.23452`), together with index-reversal symmetry for the all-leftward cyclic shift
strategy and the resulting disproof and symmetry-corrected formulation of Conjecture 4.2.

## Main declarations

- `firstHitWinCount_two_lt_cyclicShift`, `firstHitWinCount_two_lt_two_pow_sub`: Theorem 4.8
  (`|{\pi \mid \rho_S(\pi) = 2}| < 2^n - 2n - 2` for every inductive strategy `S ≠ CS` of length
  `n ≥ 4`).
- `allCyclicShiftLeft`, `allCyclicShiftLeft_component`, `allCyclicShiftLeft_isCyclic`,
  `allCyclicShiftLeft_isDeranged`, `allCyclicShiftLeft_ne_cyclicShift`,
  `genPoly_allCyclicShiftLeft`: all-leftward cyclic shift strategy and index-reversal symmetry
  `f_{allCyclicShiftLeft}(x) = f_{CS}(x)`.
- `BestCubicConjecture`, `bestCubicConjecture_iff`, `not_bestCubicConjecture`: Conjecture 4.2
  (Kutin–Smithline cubic optimality conjecture over deranged strategies) and its unconditional
  disproof via `allCyclicShiftLeft 4`.
- `BestCubicConjectureUpToReversal`, `bestCubicConjectureUpToReversal_iff`: symmetry-corrected
  Conjecture 4.2 excluding both `cyclicShift n` and `allCyclicShiftLeft n`.
- `coeff_three_genPoly_lt_cyclicShift`, `exists_inductive_ne_cyclicShift`: Theorem 4.3
  (`[x³] f_S(x) < [x³] f_{CS}(x)` for every inductive strategy `S ≠ CS` of length `n ≥ 4`) and a
  non-vacuity witness at `n = 4`.

## Source correspondence (`main.tex`)

- `\label{conj:bestcubic}` (`main.tex:231-233`): `BestCubicConjecture`, `bestCubicConjecture_iff`,
  `not_bestCubicConjecture`, `BestCubicConjectureUpToReversal`,
  `bestCubicConjectureUpToReversal_iff`.
- `\label{thm:indbestcubic}` (`main.tex:238-240`): `coeff_three_genPoly_lt_cyclicShift`,
  `exists_inductive_ne_cyclicShift`.
- `\label{thm:bestrho2}` (`main.tex:320-322`): `firstHitWinCount_two_lt_cyclicShift`,
  `firstHitWinCount_two_lt_two_pow_sub`.
-/

@[expose] public section

namespace Papers.arxiv_2506_23452

/-! ### Theorem 4.8 & Theorem 4.3: Strict cubic optimality of `cyclicShift` -/

section Optimality

private lemma two_mul_add_three_le_two_pow {n : ℕ} (hn : 4 ≤ n) : 2 * n + 3 ≤ 2 ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => decide
  | succ m ih =>
    have h1 : 1 ≤ 2 ^ (m + 4) := Nat.one_le_two_pow
    have hstep : 2 ^ (m + 1 + 4) = 2 * 2 ^ (m + 4) := by
      rw [show m + 1 + 4 = (m + 4) + 1 by omega, pow_succ]; ring
    rw [hstep]
    omega

/-- Theorem 4.8: for `n ≥ 4` and any inductive strategy `S ≠ cyclicShift n`,
`|\{\pi \mid \rho_S(\pi) = 2\}| < 2^n - 2n - 2`. -/
theorem firstHitWinCount_two_lt_cyclicShift {n : ℕ} (hn : 4 ≤ n) (S : Strategy n)
    (hS : S.IsInductive) (hne : S ≠ cyclicShift n) :
    S.firstHitWinCount 2 < (cyclicShift n).firstHitWinCount 2 := by
  classical
  rw [firstHitWinCount_two_eq_card_legal (by omega) S hS,
    firstHitWinCount_two_cyclicShift hn]
  let σ : Equiv.Perm (Fin n) := S.component n (by omega) le_rfl
  let A : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun I : Finset (Fin n) ↦ 2 ≤ I.card ∧ I.card ≤ n - 1
  let Bad : Finset (Finset (Fin n)) :=
    A.filter fun I ↦ ¬ ∀ y ∈ I, σ y ≠ cyclePred I y
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := A) (p := fun I : Finset (Fin n) ↦ ∀ y ∈ I, σ y ≠ cyclePred I y)
  have hgood : (A.filter fun I ↦ ∀ y ∈ I, σ y ≠ cyclePred I y) =
      Finset.univ.filter fun I : Finset (Fin n) ↦
        2 ≤ I.card ∧ I.card ≤ n - 1 ∧
          ∀ y ∈ I, S.component n (by omega) le_rfl y ≠ cyclePred I y := by
    ext I; simp only [A, σ, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hσ_ne_rot : σ ≠ finRotate n := fun htop ↦
    hne (S.eq_cyclicShift_of_isInductive_of_component_eq hS (by omega) htop)
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Fin n, σ y₀ ≠ finRotate n y₀ := by
    by_contra hall; push Not at hall; exact hσ_ne_rot (Equiv.ext hall)
  have hσ_der : σ ∈ derangements (Fin n) := hS.1.isDeranged n (by omega) le_rfl
  let Pairs : Finset (Finset (Fin n)) :=
    Finset.univ.image fun y : Fin n ↦ ({y, σ y} : Finset (Fin n))
  let Istar : Finset (Fin n) := {y₀, finRotate n y₀, σ y₀}
  have hPairs_sub : Pairs ⊆ Bad := by
    intro I hI
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hI
    have hcard : ({y, σ y} : Finset (Fin n)).card = 2 := Finset.card_pair (hσ_der y).symm
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩, ?_⟩
    simp only [not_forall, not_not]
    refine ⟨y, Finset.mem_insert_self _ _, ?_⟩
    have hmem := cyclePred_mem (I := {y, σ y}) (Finset.mem_insert_self _ _)
    have hne_self := cyclePred_ne_self (by rw [hcard]) (Finset.mem_insert_self y _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact absurd h1 hne_self
    · exact h2.symm
  have hPairs_card : Pairs.card = n := by
    rw [Finset.card_image_of_injective _ ?_, Finset.card_univ, Fintype.card_fin]
    intro y₁ y₂ heq
    dsimp only at heq
    by_contra hne_y
    have hmem : y₁ ∈ ({y₂, σ y₂} : Finset (Fin n)) := by
      rw [← heq]; exact Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact hne_y rfl
    · have hmem2 : σ (σ y₂) ∈ ({y₂, σ y₂} : Finset (Fin n)) := by
        rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2
      rcases hmem2 with hsq | hfix
      · exact hS.1.component_sq_ne_self (by omega) le_rfl y₂ hsq
      · exact hσ_der _ hfix
  have hrot_ne_y₀ : finRotate n y₀ ≠ y₀ :=
    (cyclicShift_isCyclic n).isDeranged n (by omega) le_rfl y₀
  have hIstar_card : Istar.card = 3 := by
    have hnot_mem : y₀ ∉ ({finRotate n y₀, σ y₀} : Finset (Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hrot_ne_y₀.symm, (hσ_der y₀).symm⟩
    rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_pair hy₀.symm]
  have hIstar_mem : Istar ∈ Bad := by
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩, ?_⟩
    simp only [not_forall, not_not]
    refine ⟨y₀, Finset.mem_insert_self _ _, ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rcases eq_or_ne y₀ (Fin.last (m + 3)) with rfl | hylast
    · rw [finRotate_last] at hy₀
      have h0_lt : (0 : Fin (m + 4)) < Fin.last (m + 3) := Fin.last_pos
      have h0_mem : (0 : Fin (m + 4)) ∈ Istar := by simp [Istar]
      have hpred_lt : cyclePred Istar (Fin.last (m + 3)) < Fin.last (m + 3) :=
        cyclePred_lt_of_exists_lt (by omega) (Finset.mem_insert_self _ _) ⟨0, h0_mem, h0_lt⟩
      have hmem := cyclePred_mem (I := Istar) (Finset.mem_insert_self (Fin.last (m + 3)) _)
      have hmem' : cyclePred Istar (Fin.last (m + 3)) ∈
          ({Fin.last (m + 3), 0, σ (Fin.last (m + 3))} : Finset (Fin (m + 4))) := by
        simpa [Istar, finRotate_last] using hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem'
      rcases hmem' with hlast | h0 | hσ_eq
      · rw [hlast] at hpred_lt; exact absurd hpred_lt (lt_irrefl _)
      · exfalso
        have hIstar3 : 2 ≤ Istar.card := by omega
        have h0_lt_σ : (0 : Fin (m + 4)) < σ (Fin.last (m + 3)) :=
          Nat.pos_of_ne_zero fun hv ↦ hy₀ (Fin.ext hv)
        have hσ_lt_last : σ (Fin.last (m + 3)) < Fin.last (m + 3) :=
          lt_of_le_of_ne (Fin.le_last _) (hσ_der (Fin.last (m + 3)))
        have hσ_le := le_cyclePred_of_lt hIstar3 (Finset.mem_insert_self (Fin.last (m + 3)) _)
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          hσ_lt_last
        rw [h0] at hσ_le
        exact not_lt_of_ge hσ_le h0_lt_σ
      · exact hσ_eq.symm
    · have hy_lt : y₀.val < m + 3 := by
        have := y₀.isLt
        have : y₀.val ≠ m + 3 := fun h ↦ hylast (Fin.ext h)
        omega
      have hrot_val : (finRotate (m + 4) y₀).val = y₀.val + 1 := by
        rw [coe_finRotate, ite_eq_right hylast]
      rcases lt_or_gt_of_ne (hσ_der y₀) with hσ_lt | hy_lt_σ
      · have hpred_lt : cyclePred Istar y₀ < y₀ :=
          cyclePred_lt_of_exists_lt (by omega) (Finset.mem_insert_self _ _)
            ⟨σ y₀, Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hσ_lt⟩
        have hmem := cyclePred_mem (I := Istar) (Finset.mem_insert_self y₀ _)
        simp only [Istar, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h1 | h2 | h3
        · rw [h1] at hpred_lt; exact absurd hpred_lt (lt_irrefl _)
        · rw [h2, Fin.lt_def, hrot_val] at hpred_lt; omega
        · exact h3.symm
      · have hmin : ∀ w ∈ Istar, y₀ ≤ w := by
          intro w hw
          simp only [Istar, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact le_rfl
          · rw [Fin.le_def, hrot_val]; omega
          · exact le_of_lt hy_lt_σ
        have hle_σ : σ y₀ ≤ cyclePred Istar y₀ :=
          le_cyclePred_of_min (by omega) (Finset.mem_insert_self _ _) hmin
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        have hmem := cyclePred_mem (I := Istar) (Finset.mem_insert_self y₀ _)
        simp only [Istar, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h1 | h2 | h3
        · exact absurd h1 (cyclePred_ne_self
            (by dsimp only [Istar] at hIstar_card; omega) (Finset.mem_insert_self y₀ _))
        · rw [h2, Fin.le_def, hrot_val] at hle_σ
          have hne_val : (σ y₀).val ≠ y₀.val + 1 := fun hv ↦
            hy₀ (Fin.ext (hv.trans hrot_val.symm))
          have := Fin.lt_def.mp hy_lt_σ
          omega
        · exact h3.symm
  have hIstar_not_Pairs : Istar ∉ Pairs := by
    intro hmem
    obtain ⟨y, _, hy_eq⟩ := Finset.mem_image.mp hmem
    have hc := congrArg Finset.card hy_eq
    rw [Finset.card_pair (hσ_der y).symm, hIstar_card] at hc
    omega
  have hins_sub : insert Istar Pairs ⊆ Bad :=
    Finset.insert_subset_iff.mpr ⟨hIstar_mem, hPairs_sub⟩
  have hBad_ge : n + 1 ≤ Bad.card := by
    have hle := Finset.card_le_card hins_sub
    rw [Finset.card_insert_of_notMem hIstar_not_Pairs, hPairs_card] at hle
    exact hle
  have hpow : 2 * n + 3 ≤ 2 ^ n := two_mul_add_three_le_two_pow hn
  rw [hgood, card_filter_card_between_two_and_pred n] at hsplit
  dsimp only [Bad] at hBad_ge hsplit
  omega

/-- Literal Theorem 4.8: for `n ≥ 4` and any inductive strategy `S ≠ cyclicShift n`,
`|\{\pi \mid \rho_S(\pi) = 2\}| < 2^n - 2n - 2`. -/
theorem firstHitWinCount_two_lt_two_pow_sub {n : ℕ} (hn : 4 ≤ n) (S : Strategy n)
    (hS : S.IsInductive) (hne : S ≠ cyclicShift n) :
    S.firstHitWinCount 2 < 2 ^ n - 2 * n - 2 := by
  rw [← firstHitWinCount_two_cyclicShift hn]
  exact firstHitWinCount_two_lt_cyclicShift hn S hS hne

/-- Conjecture 4.2 (Kutin–Smithline cubic optimality conjecture for deranged strategies): for every
strategy length `n ≥ 4`, `[x³] f_{CS}(x) > [x³] f_S(x)` for every deranged strategy `S ≠ CS`. -/
def BestCubicConjecture : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ S : Strategy n, S.IsDeranged → S ≠ cyclicShift n →
    S.genPoly.coeff 3 < (cyclicShift n).genPoly.coeff 3

theorem bestCubicConjecture_iff :
    BestCubicConjecture ↔
      ∀ n : ℕ, 4 ≤ n → ∀ S : Strategy n, S.IsDeranged → S ≠ cyclicShift n →
        S.genPoly.coeff 3 < (cyclicShift n).genPoly.coeff 3 :=
  Iff.rfl

/-- Theorem 4.3: for every strategy length `n ≥ 4` and every inductive strategy `S ≠ cyclicShift n`,
`[x³] f_S(x) < [x³] f_{CS}(x)`. -/
theorem coeff_three_genPoly_lt_cyclicShift {n : ℕ} (hn : 4 ≤ n) (S : Strategy n)
    (hS : S.IsInductive) (hne : S ≠ cyclicShift n) :
    S.genPoly.coeff 3 < (cyclicShift n).genPoly.coeff 3 := by
  rw [S.coeff_genPoly_eq_winningCount 3, (cyclicShift n).coeff_genPoly_eq_winningCount 3,
    S.winningCount_three_eq_sum_firstHitWinCount (by omega),
    (cyclicShift n).winningCount_three_eq_sum_firstHitWinCount (by omega)]
  have h1S := firstHitWinCount_one_eq hn S hS
  have h1CS := firstHitWinCount_one_eq hn (cyclicShift n) (cyclicShift_isInductive n)
  have h1_eq : S.firstHitWinCount 1 = (cyclicShift n).firstHitWinCount 1 := by omega
  have h2_lt := firstHitWinCount_two_lt_cyclicShift hn S hS hne
  have h3_eq : S.firstHitWinCount 3 = (cyclicShift n).firstHitWinCount 3 := by
    rw [firstHitWinCount_three_eq_one (by omega) S hS.1,
      firstHitWinCount_three_eq_one (by omega) (cyclicShift n) (cyclicShift_isCyclic n)]
  omega

/-- Non-vacuity witness for Theorems 4.3 and 4.8 at `n = 4`: `cyclicShiftLeft 4` is an inductive
strategy distinct from `cyclicShift 4`. -/
theorem exists_inductive_ne_cyclicShift :
    ∃ S : Strategy 4, S.IsInductive ∧ S ≠ cyclicShift 4 := by
  refine ⟨cyclicShiftLeft 4, cyclicShiftLeft_isInductive 4, fun heq ↦ ?_⟩
  have h := congrArg (fun S : Strategy 4 ↦ S.component 4 (by decide) le_rfl) heq
  rw [cyclicShiftLeft_component_self, cyclicShift_component] at h
  exact absurd h (by decide)

end Optimality

/-! ### All-leftward cyclic shift, reversal symmetry, and disproof of Conjecture 4.2 -/

section ReversalSymmetry

/-- The all-leftward cyclic shift strategy, shifting left by one position on `Fin k` for every
incorrect-set size `1 ≤ k ≤ n`. -/
def allCyclicShiftLeft (n : ℕ) : Strategy n where component k _ _ := (finRotate k)⁻¹

@[simp] theorem allCyclicShiftLeft_component {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (allCyclicShiftLeft n).component k hk1 hkn = (finRotate k)⁻¹ := rfl

/-- `allCyclicShiftLeft n` is a cyclic strategy for every `n : ℕ`. -/
theorem allCyclicShiftLeft_isCyclic (n : ℕ) : (allCyclicShiftLeft n).IsCyclic := by
  intro k hk1 _
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  rw [allCyclicShiftLeft_component, Equiv.Perm.isCycle_inv, Equiv.Perm.support_inv]
  exact ⟨isCycle_finRotate, support_finRotate⟩

/-- `allCyclicShiftLeft n` is a deranged strategy for every `n : ℕ`. -/
theorem allCyclicShiftLeft_isDeranged (n : ℕ) : (allCyclicShiftLeft n).IsDeranged :=
  (allCyclicShiftLeft_isCyclic n).isDeranged

/-- For `n ≥ 3`, `allCyclicShiftLeft n` is distinct from `cyclicShift n`. -/
theorem allCyclicShiftLeft_ne_cyclicShift {n : ℕ} (hn : 3 ≤ n) :
    allCyclicShiftLeft n ≠ cyclicShift n := by
  intro heq
  have h := congrArg (fun S : Strategy n ↦ S.component n (by omega) le_rfl) heq
  rw [allCyclicShiftLeft_component, cyclicShift_component] at h
  have h0 := congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ ⟨0, by omega⟩) h
  refine (cyclicShift_isCyclic n).component_sq_ne_self hn le_rfl ⟨0, by omega⟩ ?_
  change finRotate n (finRotate n ⟨0, by omega⟩) = ⟨0, by omega⟩
  rw [← h0, Equiv.Perm.inv_def, Equiv.apply_symm_apply]

private lemma revPerm_apply {n : ℕ} (i : Fin n) :
    (Fin.revPerm : Equiv.Perm (Fin n)) i = Fin.rev i := rfl

private lemma revPerm_mul_self (n : ℕ) :
    (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by
  ext i
  rw [Equiv.Perm.mul_apply, revPerm_apply, revPerm_apply, Fin.rev_rev, Equiv.Perm.one_apply]

private lemma finRotate_rev_finRotate (k : ℕ) (j : Fin k) :
    finRotate k (Fin.rev (finRotate k j)) = Fin.rev j := by
  rcases k with _ | m
  · exact j.elim0
  · rcases eq_or_ne j (Fin.last m) with rfl | hj
    · rw [finRotate_last, Fin.rev_zero, finRotate_last, Fin.rev_last]
    · have hj_lt : j.val < m := lt_of_le_of_ne (Fin.is_le j) (fun h ↦ hj (Fin.ext h))
      have h1 : (finRotate (m + 1) j).val = j.val + 1 := by
        rw [coe_finRotate, ite_eq_right hj]
      have hrev_ne : Fin.rev (finRotate (m + 1) j) ≠ Fin.last m := by
        intro heq
        have hv := congrArg Fin.val heq
        rw [Fin.val_rev, h1, Fin.val_last] at hv
        omega
      ext
      rw [coe_finRotate, ite_eq_right hrev_ne, Fin.val_rev, h1, Fin.val_rev]
      omega

private lemma rev_finRotate (k : ℕ) (j : Fin k) :
    Fin.rev (finRotate k j) = (finRotate k)⁻¹ (Fin.rev j) :=
  ((finRotate k).symm_apply_eq.mpr (finRotate_rev_finRotate k j).symm).symm

private lemma finRotate_cast {k₁ k₂ : ℕ} (h : k₁ = k₂) (j : Fin k₁) :
    Fin.cast h (finRotate k₁ j) = finRotate k₂ (Fin.cast h j) := by
  subst h; rfl

private lemma coe_orderIsoOfFin_map_revPerm {n : ℕ} (I : Finset (Fin n))
    (j : Fin (I.map Fin.revPerm.toEmbedding).card) :
    (((I.map Fin.revPerm.toEmbedding).orderIsoOfFin rfl j :
        {x : Fin n // x ∈ I.map Fin.revPerm.toEmbedding}) : Fin n) =
      Fin.rev ((I.orderIsoOfFin rfl
        (Fin.rev (Fin.cast (Finset.card_map Fin.revPerm.toEmbedding) j)) :
          {x : Fin n // x ∈ I}) : Fin n) := by
  let I' := I.map Fin.revPerm.toEmbedding
  have hcard : I'.card = I.card := Finset.card_map Fin.revPerm.toEmbedding
  let f : Fin I'.card → Fin n := fun idx ↦
    Fin.rev ((I.orderIsoOfFin rfl (Fin.rev (Fin.cast hcard idx)) : {x : Fin n // x ∈ I}) : Fin n)
  have hf_mem : ∀ idx : Fin I'.card, f idx ∈ I' := fun idx ↦
    Finset.mem_map.mpr ⟨_, Subtype.prop _, rfl⟩
  have hf_strict : StrictMono f := by
    intro a b hab
    have hab1 : Fin.cast hcard a < Fin.cast hcard b := hab
    have hab2 : Fin.rev (Fin.cast hcard b) < Fin.rev (Fin.cast hcard a) := by
      rw [Fin.rev_lt_iff, Fin.rev_rev]; exact hab1
    have hab3 : (I.orderIsoOfFin rfl (Fin.rev (Fin.cast hcard b)) : Fin n) <
        (I.orderIsoOfFin rfl (Fin.rev (Fin.cast hcard a)) : Fin n) :=
      Subtype.mk_lt_mk.mp ((I.orderIsoOfFin rfl).strictMono hab2)
    rw [Fin.rev_lt_iff, Fin.rev_rev]; exact hab3
  have hfun : f = I'.orderEmbOfFin rfl :=
    Finset.orderEmbOfFin_unique rfl hf_mem hf_strict
  rw [Finset.coe_orderIsoOfFin_apply]
  exact (congrFun hfun j).symm

private lemma allCyclicShiftLeft_stepBy_conj {n : ℕ} (I : Finset (Fin n))
    (guess : Equiv.Perm (Fin n)) :
    (allCyclicShiftLeft n).stepBy (I.map Fin.revPerm.toEmbedding)
        (Fin.revPerm * guess * Fin.revPerm) =
      Fin.revPerm * ((cyclicShift n).stepBy I guess) * Fin.revPerm := by
  let R : Equiv.Perm (Fin n) := Fin.revPerm
  let I' : Finset (Fin n) := I.map R.toEmbedding
  have hcard : I'.card = I.card := Finset.card_map R.toEmbedding
  have hRR : ∀ x : Fin n, R (R x) = x := Fin.rev_rev
  by_cases hI : 1 ≤ I.card
  · have hI' : 1 ≤ I'.card := hcard.symm ▸ hI
    refine Equiv.ext fun x ↦ ?_
    let y : Fin n := R x
    have hyx : R y = x := hRR x
    by_cases hy : y ∈ I
    · let e : Fin I.card ≃o {z : Fin n // z ∈ I} := I.orderIsoOfFin rfl
      let e' : Fin I'.card ≃o {z : Fin n // z ∈ I'} := I'.orderIsoOfFin rfl
      let j : Fin I.card := e.symm ⟨y, hy⟩
      have hej : (e j : Fin n) = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
      let j' : Fin I'.card := Fin.cast hcard.symm (Fin.rev j)
      have hcast_eq : Fin.cast hcard (Fin.cast hcard.symm (Fin.rev j)) = Fin.rev j :=
        Fin.ext rfl
      have he'j' : (e' j' : Fin n) = x := by
        dsimp only [e', j']
        rw [coe_orderIsoOfFin_map_revPerm I, hcast_eq, Fin.rev_rev]
        exact (congrArg Fin.rev hej).trans hyx
      have hLHS : ((allCyclicShiftLeft n).stepBy I' (R * guess * R)) x =
          R (guess (e ((finRotate I.card)⁻¹ j) : Fin n)) := by
        conv_lhs => rw [← he'j']
        rw [Strategy.stepBy_apply_orderIsoOfFin (allCyclicShiftLeft n) I' (R * guess * R) hI' j',
          allCyclicShiftLeft_component, inv_inv]
        have harg : (e' (finRotate I'.card j') : Fin n) =
            R (e ((finRotate I.card)⁻¹ j) : Fin n) := by
          dsimp only [e', j']
          rw [coe_orderIsoOfFin_map_revPerm I, finRotate_cast hcard, hcast_eq, rev_finRotate,
            Fin.rev_rev]
          rfl
        change (R * guess * R) (e' (finRotate I'.card j') : Fin n) = _
        rw [harg, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hRR]
      have hRHS : (R * ((cyclicShift n).stepBy I guess) * R) x =
          R (guess (e ((finRotate I.card)⁻¹ j) : Fin n)) := by
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        change R (((cyclicShift n).stepBy I guess) y) = _
        conv_lhs => rw [← hej]
        rw [Strategy.stepBy_apply_orderIsoOfFin (cyclicShift n) I guess hI j, cyclicShift_component]
      exact hLHS.trans hRHS.symm
    · have hx : x ∉ I' := by
        intro hx'
        obtain ⟨z, hz, hzx⟩ := Finset.mem_map.mp hx'
        have hzy : z = y := (hRR z).symm.trans (congrArg R hzx)
        exact hy (hzy ▸ hz)
      rw [Strategy.stepBy_apply_of_notMem _ I' _ hx, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      change _ = R (((cyclicShift n).stepBy I guess) y)
      rw [Strategy.stepBy_apply_of_notMem _ I _ hy]
  · have hI' : ¬ (1 ≤ I'.card) := by omega
    rw [Strategy.stepBy_eq_self_of_not_one_le_card _ _ _ hI',
      Strategy.stepBy_eq_self_of_not_one_le_card _ _ _ hI]

private lemma incorrectPositions_conj_revPerm {n : ℕ} (guess secret : Equiv.Perm (Fin n)) :
    incorrectPositions (Fin.revPerm * guess * Fin.revPerm)
        (Fin.revPerm * secret * Fin.revPerm) =
      (incorrectPositions guess secret).map Fin.revPerm.toEmbedding := by
  ext i
  rw [mem_incorrectPositions_iff, Finset.mem_map]
  simp only [Equiv.Perm.mul_apply, revPerm_apply, Equiv.coe_toEmbedding]
  constructor
  · intro hne
    refine ⟨Fin.rev i, mem_incorrectPositions_iff.mpr (fun heq ↦ hne (congrArg Fin.rev heq)),
      Fin.rev_rev i⟩
  · rintro ⟨y, hy, rfl⟩ heq
    rw [Fin.rev_rev] at heq
    exact (mem_incorrectPositions_iff.mp hy) (Fin.rev_injective heq)

private lemma allCyclicShiftLeft_step_conj {n : ℕ} (secret guess : Equiv.Perm (Fin n)) :
    (allCyclicShiftLeft n).step (Fin.revPerm * secret * Fin.revPerm)
        (Fin.revPerm * guess * Fin.revPerm) =
      Fin.revPerm * ((cyclicShift n).step secret guess) * Fin.revPerm := by
  rw [Strategy.step_eq_stepBy, Strategy.step_eq_stepBy, incorrectPositions_conj_revPerm]
  exact allCyclicShiftLeft_stepBy_conj (incorrectPositions guess secret) guess

private lemma allCyclicShiftLeft_iterGuess_conj {n : ℕ} (secret : Equiv.Perm (Fin n)) (k : ℕ) :
    (allCyclicShiftLeft n).iterGuess (Fin.revPerm * secret * Fin.revPerm) k =
      Fin.revPerm * ((cyclicShift n).iterGuess secret k) * Fin.revPerm := by
  induction k with
  | zero =>
    rw [Strategy.iterGuess_zero, Strategy.iterGuess_zero, mul_one, revPerm_mul_self]
  | succ k ih =>
    rw [Strategy.iterGuess_succ, Strategy.iterGuess_succ, ih, allCyclicShiftLeft_step_conj]

private lemma allCyclicShiftLeft_guess_conj {n : ℕ} (secret : Equiv.Perm (Fin n)) (r : ℕ) :
    (allCyclicShiftLeft n).guess (Fin.revPerm * secret * Fin.revPerm) r =
      Fin.revPerm * ((cyclicShift n).guess secret r) * Fin.revPerm :=
  allCyclicShiftLeft_iterGuess_conj secret (r - 1)

private lemma conj_revPerm_inj {n : ℕ} {σ₁ σ₂ : Equiv.Perm (Fin n)} :
    (Fin.revPerm : Equiv.Perm (Fin n)) * σ₁ * Fin.revPerm =
        Fin.revPerm * σ₂ * Fin.revPerm ↔ σ₁ = σ₂ :=
  ⟨fun h ↦ mul_left_cancel (mul_right_cancel h), fun h ↦ h ▸ rfl⟩

private lemma conj_revPerm_invol {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Fin.revPerm : Equiv.Perm (Fin n)) * (Fin.revPerm * σ * Fin.revPerm) * Fin.revPerm = σ := by
  rw [← mul_assoc, ← mul_assoc, revPerm_mul_self, one_mul, mul_assoc, revPerm_mul_self, mul_one]

private lemma allCyclicShiftLeft_winsIn_conj_iff {n : ℕ} (secret : Equiv.Perm (Fin n)) (r : ℕ) :
    (allCyclicShiftLeft n).WinsIn (Fin.revPerm * secret * Fin.revPerm) r ↔
      (cyclicShift n).WinsIn secret r := by
  simp only [Strategy.winsIn_iff, allCyclicShiftLeft_guess_conj, ne_eq, conj_revPerm_inj]

/-- Reversal symmetry: for every `n : ℕ`, `allCyclicShiftLeft n` has the exact same generating
polynomial as `cyclicShift n`. -/
theorem genPoly_allCyclicShiftLeft (n : ℕ) :
    (allCyclicShiftLeft n).genPoly = (cyclicShift n).genPoly := by
  classical
  ext r
  rw [Strategy.coeff_genPoly_eq_winningCount, Strategy.coeff_genPoly_eq_winningCount,
    Strategy.winningCount_eq_card_filter, Strategy.winningCount_eq_card_filter]
  symm
  refine Finset.card_bij
    (fun π _ ↦ (Fin.revPerm : Equiv.Perm (Fin n)) * π * Fin.revPerm) ?_ ?_ ?_
  · intro π hπ
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (allCyclicShiftLeft_winsIn_conj_iff π r).mpr (Finset.mem_filter.mp hπ).2⟩
  · intro π₁ _ π₂ _ h
    exact conj_revPerm_inj.mp h
  · intro π' hπ'
    refine ⟨Fin.revPerm * π' * Fin.revPerm,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, conj_revPerm_invol π'⟩
    rw [← allCyclicShiftLeft_winsIn_conj_iff, conj_revPerm_invol]
    exact (Finset.mem_filter.mp hπ').2

/-- Unconditional disproof of literal Conjecture 4.2: for `n = 4`, `allCyclicShiftLeft 4` is a
deranged strategy distinct from `cyclicShift 4` whose generating polynomial has the same cubic
coefficient as `cyclicShift 4`. -/
theorem not_bestCubicConjecture : ¬ BestCubicConjecture := by
  intro hconj
  have hlt := hconj 4 (by decide) (allCyclicShiftLeft 4) (allCyclicShiftLeft_isDeranged 4)
    (allCyclicShiftLeft_ne_cyclicShift (by decide))
  have heq : (allCyclicShiftLeft 4).genPoly.coeff 3 = (cyclicShift 4).genPoly.coeff 3 :=
    congrArg (fun p : Polynomial ℕ ↦ p.coeff 3) (genPoly_allCyclicShiftLeft 4)
  omega

/-- Symmetry-corrected Conjecture 4.2: for every strategy length `n ≥ 4`,
`[x³] f_S(x) < [x³] f_{CS}(x)` for every deranged strategy `S` other than `cyclicShift n` and
its reversal `allCyclicShiftLeft n`. -/
def BestCubicConjectureUpToReversal : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ S : Strategy n, S.IsDeranged → S ≠ cyclicShift n →
    S ≠ allCyclicShiftLeft n → S.genPoly.coeff 3 < (cyclicShift n).genPoly.coeff 3

theorem bestCubicConjectureUpToReversal_iff :
    BestCubicConjectureUpToReversal ↔
      ∀ n : ℕ, 4 ≤ n → ∀ S : Strategy n, S.IsDeranged → S ≠ cyclicShift n →
        S ≠ allCyclicShiftLeft n → S.genPoly.coeff 3 < (cyclicShift n).genPoly.coeff 3 :=
  Iff.rfl

end ReversalSymmetry

end Papers.arxiv_2506_23452
