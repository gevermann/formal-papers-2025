module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Marchwicki, Błażej Żmija, "Bounded
   ranges of cardinal functions", arXiv:2508.13016, https://arxiv.org/abs/2508.13016. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13016.General

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Interval-Filling Sequences, Lockers, and Two-Element Ranges

This module formalizes Section 3 of Jacek Marchwicki and Błażej Żmija's *Bounded ranges of
cardinal functions* (`arXiv:2508.13016`), inside `namespace Papers.arxiv_2508_13016`, under
standard Lean axioms:

1. **Symmetry at the midpoint**: `even_or_infinite_cardinalFun_half_tsum`,
   `exists_even_mem_of_mem_I1Class_of_isBoundedRange`, and `notMem_I1Class_of_bounded_odd`.
2. **Kakeya criterion**: `isIntervalFilling_iff_le_tailSum`, `IsIntervalFilling.tailSeq`, and
   `achievementSet_tailSeq_of_isIntervalFilling`.
3. **Impossibility of `{1, m} ∈ I1Class` (`m ≥ 3`)**: `le_half_tailSum_of_cardinalRange_eq_pair`,
   `isLocker_of_le_half_tailSum`, `two_le_cardinalFun_of_isLocker`,
   `cardinalFun_eq_one_or_m_of_cardinalRange_eq_pair`, and `pair_notMem_I1Class_of_three_le`.
4. **Characterization of `{1, 2}`**: `exists_ge_three_of_lt_tailSum` and
   `cardinalRange_eq_one_two_iff_geometric`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped Cardinal

namespace Papers.arxiv_2508_13016

/-! ### Private Finset, tsum, tail-sequence, and Cardinal utilities -/

private lemma subsum_eq_tsum_of_ne_zero {x : ℕ → ℝ} (hx : ∀ n, x n ≠ 0)
    (ε : {n : ℕ // x n ≠ 0} → Bool) :
    subsum x ε = ∑' m : ℕ, if ε ⟨m, hx m⟩ then x m else 0 := by
  let e : ℕ ≃ {n : ℕ // x n ≠ 0} :=
    ⟨fun m ↦ ⟨m, hx m⟩, fun i ↦ i.1, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [subsum_def, ← e.tsum_eq]; rfl

private lemma summable_if_bool {x : ℕ → ℝ} (hx0 : ∀ n, 0 ≤ x n) (hxs : Summable x)
    (p : ℕ → Bool) : Summable (fun n ↦ if p n then x n else 0) :=
  hxs.of_nonneg_of_le (fun n ↦ by cases p n <;> simp [hx0 n])
    (fun n ↦ by cases p n <;> simp [hx0 n])

private lemma tsum_add_succ_eq_tailSum (x : ℕ → ℝ) (k : ℕ) :
    (∑' n, x (n + (k + 1))) = tailSum x k := by
  rw [tailSum_eq_tsum_tailSeq]; simp [tailSeq_apply]

private lemma tailSeq_tailSeq (a b : ℕ) (x : ℕ → ℝ) :
    tailSeq a (tailSeq b x) = tailSeq (a + b) x := by
  ext n; simp only [tailSeq_apply]; congr 1; omega

private lemma eq_prependFin_tailSeq (x : ℕ → ℝ) (k : ℕ) :
    x = prependFin (fun i : Fin k ↦ x i.1) (tailSeq k x) := by
  ext n; by_cases hn : n < k
  · simp [prependFin_lt, hn]
  · rw [prependFin_ge _ _ (not_lt.mp hn), tailSeq_apply]; congr 1; omega

private lemma not_aleph0_le_nat (N : ℕ) : ¬ (ℵ₀ ≤ (N : Cardinal)) :=
  (Cardinal.natCast_lt_aleph0 (n := N)).not_ge

private lemma not_continuum_le_nat (N : ℕ) : ¬ (𝔠 ≤ (N : Cardinal)) :=
  ((Cardinal.natCast_lt_aleph0 (n := N)).trans Cardinal.aleph0_lt_continuum).not_ge

private lemma eq_of_mem_pair_of_two_le {c : Cardinal} {m : ℕ}
    (hc : c ∈ ({1, (m : Cardinal)} : Set Cardinal)) (h2 : 2 ≤ c) : c = m := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  exact hc.resolve_left fun h1 ↦ by rw [h1] at h2; norm_num at h2

private lemma le_of_mem_pair {c : Cardinal} {m : ℕ} (hm : 1 ≤ m)
    (hc : c ∈ ({1, (m : Cardinal)} : Set Cardinal)) : c ≤ m := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl <;> [exact_mod_cast hm; exact le_rfl]

private lemma cardinalFun_eq_nat_of_le {x : ℕ → ℝ} (hx_sum : Summable x)
    {t : ℝ} (ht : t ∈ achievementSet x) {M : ℕ} (hle : cardinalFun x t ≤ M) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ M ∧ cardinalFun x t = n := by
  obtain ⟨n, hn1, hcn⟩ | hinf | hcont := cardinalFun_mem_range_values hx_sum ht
  · exact ⟨n, hn1, by exact_mod_cast hcn ▸ hle, hcn⟩
  · exact absurd (hinf ▸ hle) (not_aleph0_le_nat M)
  · exact absurd (hcont ▸ hle) (not_continuum_le_nat M)

private lemma cardinalFun_tailSeq_succ {x : ℕ → ℝ} (hx : IsPositiveAntitone x) (k : ℕ)
    (t : ℝ) :
    cardinalFun (tailSeq k x) t =
      cardinalFun (tailSeq (k + 1) x) t + cardinalFun (tailSeq (k + 1) x) (t - x k) := by
  rw [tailSeq_succ k x]; exact cardinalFun_consSeq (hx.ne_zero k) (summable_tailSeq hx.summable) t

private lemma cardinalFun_eq_add_tailSeq1 {x : ℕ → ℝ} (hx : IsPositiveAntitone x) (t : ℝ) :
    cardinalFun x t = cardinalFun (tailSeq 1 x) t + cardinalFun (tailSeq 1 x) (t - x 0) := by
  simpa [tailSeq_zero] using cardinalFun_tailSeq_succ hx 0 t

private lemma cardinalFun_tailSeq_le {x : ℕ → ℝ} (hx : IsPositiveAntitone x) (k : ℕ) (t : ℝ) :
    cardinalFun (tailSeq (k + 1) x) t + cardinalFun (tailSeq (k + 1) x) (t - x k) ≤
      cardinalFun x t := by
  rw [← cardinalFun_tailSeq_succ hx k t]
  induction k with
  | zero => rw [tailSeq_zero]
  | succ k ih => exact (le_self_add.trans_eq (cardinalFun_tailSeq_succ hx k t).symm).trans ih

private lemma cardinalFun_ge_tailSeq_sub {x : ℕ → ℝ} (hx : IsPositiveAntitone x) (s : Finset ℕ)
    (t : ℝ) (n : ℕ) :
    cardinalFun (tailSeq n x) (t - ∑ i ∈ s ∩ Finset.range n, x i) ≤ cardinalFun x t := by
  induction n with
  | zero => simp [tailSeq_zero]
  | succ n ih =>
    rw [Finset.range_add_one]
    by_cases hn : n ∈ s
    · rw [Finset.inter_insert_of_mem hn, Finset.sum_insert (by simp), add_comm (x n),
        sub_add_eq_sub_sub]
      exact (le_add_self.trans_eq (cardinalFun_tailSeq_succ hx n _).symm).trans ih
    · rw [Finset.inter_insert_of_notMem hn]
      exact (le_self_add.trans_eq (cardinalFun_tailSeq_succ hx n _).symm).trans ih

private lemma cardinalFun_eq_tailSeq_of_lt {x : ℕ → ℝ} (hx : IsPositiveAntitone x) {k : ℕ}
    (hlt : ∀ j < k, x k < x j) : cardinalFun x (x k) = cardinalFun (tailSeq k x) (x k) := by
  suffices h : ∀ n ≤ k, cardinalFun x (x k) = cardinalFun (tailSeq n x) (x k) from h k le_rfl
  intro n hn; induction n with
  | zero => rw [tailSeq_zero]
  | succ n ih =>
    rw [ih (Nat.le_of_succ_le hn), cardinalFun_tailSeq_succ hx n (x k)]
    have h0 : cardinalFun (tailSeq (n + 1) x) (x k - x n) = 0 :=
      cardinalFun_eq_zero_of_notMem fun hm ↦ by
        have := (achievementSet_subset_Icc (hx.tailSeq (n + 1)).nonneg
          (hx.tailSeq (n + 1)).summable hm).1
        linarith [hlt n hn]
    rw [h0, add_zero]

/-! ### Symmetry at the midpoint and odd bounded ranges -/

private lemma even_card_of_involutive_ne {α : Type*} [Fintype α]
    (σ : α → α) (hinv : Function.Involutive σ) (hne : ∀ a, σ a ≠ a) :
    Even (Fintype.card α) := by
  classical
  have haux : ∀ s : Finset α, (∀ a ∈ s, σ a ∈ s) → Even s.card := by
    intro s; induction s using Finset.strongInduction with
    | H s ih =>
      intro hs; rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · exact ⟨0, by simp⟩
      · let s' := (s.erase a).erase (σ a)
        have hsub : s' ⊂ s := Finset.ssubset_iff_subset_ne.mpr
          ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _), fun h ↦
            Finset.notMem_erase a s (Finset.erase_subset _ _ (h ▸ ha))⟩
        obtain ⟨r, hr⟩ := ih s' hsub fun b hb ↦ by
          obtain ⟨hb1, hb2⟩ := Finset.mem_erase.mp hb
          obtain ⟨hb3, hb4⟩ := Finset.mem_erase.mp hb2
          exact Finset.mem_erase.mpr
            ⟨fun h ↦ hb3 (by simpa [hinv b, hinv a] using congrArg σ h), Finset.mem_erase.mpr
              ⟨fun h ↦ hb1 (by simpa [hinv b] using congrArg σ h), hs b hb4⟩⟩
        have hcard : s.card = s'.card + 2 := by
          rw [← Finset.card_erase_add_one ha,
            ← Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hne a, hs a ha⟩)]
        exact ⟨r + 1, by omega⟩
  exact haux Finset.univ fun a _ ↦ Finset.mem_univ _

/-- At the midpoint `(∑' n, x n) / 2` of a summable sequence with `0 < ∑' n, x n`, the cardinal
function is either a positive even integer, `ℵ₀`, or `𝔠`. -/
theorem even_or_infinite_cardinalFun_half_tsum {x : ℕ → ℝ} (hx_sum : Summable x)
    (hS : 0 < ∑' n, x n) (ht : (∑' n, x n) / 2 ∈ achievementSet x) :
    (∃ k : ℕ, 1 ≤ k ∧ cardinalFun x ((∑' n, x n) / 2) = ((2 * k : ℕ) : Cardinal)) ∨
      cardinalFun x ((∑' n, x n) / 2) = ℵ₀ ∨ cardinalFun x ((∑' n, x n) / 2) = 𝔠 := by
  classical
  have hne_supp : Nonempty {n : ℕ // x n ≠ 0} := by
    by_contra hnone; rw [not_nonempty_iff] at hnone
    have hx0 : ∀ n, x n = 0 := fun n ↦ by_contra fun hn ↦ hnone.false ⟨n, hn⟩
    simp [hx0] at hS
  rcases cardinalFun_mem_range_values hx_sum ht with ⟨n, hn1, hcn⟩ | hinf | hcont
  · left; let S := {ε : {n : ℕ // x n ≠ 0} → Bool // subsum x ε = (∑' n, x n) / 2}
    have : Finite S := Cardinal.lt_aleph0_iff_finite.mp
      (by rw [← cardinalFun_def, hcn]; exact Cardinal.natCast_lt_aleph0)
    let _instS : Fintype S := Fintype.ofFinite S
    let σ : S → S := fun ⟨ε, hε⟩ ↦
      ⟨fun i ↦ !(ε i), by rw [subsum_neg_complement hx_sum, hε]; ring⟩
    obtain ⟨k, hk⟩ := even_card_of_involutive_ne σ
      (fun ⟨ε, _⟩ ↦ by ext1; ext i; simp [σ]) fun ⟨ε, _⟩ heq ↦ by
      obtain ⟨i₀⟩ := hne_supp; have := congrFun (congrArg Subtype.val heq) i₀
      cases h : ε i₀ <;> simp_all [σ]
    have hnk : n = 2 * k := Nat.cast_inj (R := Cardinal).mp
      (by rw [← hcn, cardinalFun_def, Cardinal.mk_fintype S, hk, ← two_mul])
    exact ⟨k, by omega, by rwa [hnk] at hcn⟩
  · exact Or.inr (Or.inl hinf)
  · exact Or.inr (Or.inr hcont)

/-- Every bounded range in `I1Class` contains a positive even natural number. -/
theorem exists_even_mem_of_mem_I1Class_of_isBoundedRange {M : Set Cardinal}
    (hM : M ∈ I1Class) (hB : IsBoundedRange M) :
    ∃ c ∈ M, ∃ k : ℕ, 1 ≤ k ∧ c = ((2 * k : ℕ) : Cardinal) := by
  rw [mem_I1Class_iff] at hM; obtain ⟨x, hx0, hxs, hI, rfl⟩ := hM
  have hA := achievementSet_eq_Icc_of_isSingleInterval hx0 hxs hI
  have hS : 0 < ∑' n, x n := by
    rw [isSingleInterval_def] at hI; obtain ⟨a, b, hab, heq⟩ := hI; rw [heq] at hA
    linarith [(hA ▸ ⟨le_rfl, hab.le⟩ : a ∈ Set.Icc 0 (∑' n, x n)).1,
      (hA ▸ ⟨hab.le, le_rfl⟩ : b ∈ Set.Icc 0 (∑' n, x n)).2]
  have hmid : (∑' n, x n) / 2 ∈ achievementSet x := by rw [hA]; exact ⟨by linarith, by linarith⟩
  have hc_mem : cardinalFun x ((∑' n, x n) / 2) ∈ cardinalRange x :=
    mem_cardinalRange_iff.mpr ⟨_, hmid, rfl⟩
  rw [isBoundedRange_iff] at hB; obtain ⟨N, hN⟩ := hB; have hc_le := hN _ hc_mem
  rcases even_or_infinite_cardinalFun_half_tsum hxs hS hmid with ⟨k, hk1, hck⟩ | hinf | hcont
  · exact ⟨_, hc_mem, k, hk1, hck⟩
  · exact absurd (hinf ▸ hc_le) (not_aleph0_le_nat N)
  · exact absurd (hcont ▸ hc_le) (not_continuum_le_nat N)

/-- No bounded set containing no positive even natural number belongs to `I1Class`. -/
theorem notMem_I1Class_of_bounded_odd {M : Set Cardinal} (hB : IsBoundedRange M)
    (hodd : ∀ c ∈ M, ∀ k : ℕ, c ≠ ((2 * k : ℕ) : Cardinal)) :
    M ∉ I1Class := fun hM ↦ by
  obtain ⟨c, hc, k, _, hck⟩ := exists_even_mem_of_mem_I1Class_of_isBoundedRange hM hB
  exact hodd c hc k hck

private lemma odd_finset_notMem_I1Class {s : Finset ℕ} (hs : ∀ n ∈ s, Odd n)
    {M : Set Cardinal} (hM : M = (s : Set ℕ).image Nat.cast) : M ∉ I1Class := by
  subst hM; refine notMem_I1Class_of_bounded_odd (isBoundedRange_iff.mpr ⟨s.sup id, ?_⟩) ?_
  · rintro _ ⟨n, hn, rfl⟩; exact_mod_cast Finset.le_sup (f := id) hn
  · rintro _ ⟨n, hn, rfl⟩ k hk
    have := Nat.cast_inj (R := Cardinal).mp hk; obtain ⟨m, hm⟩ := hs n hn; omega

/-- `{1, 3, 5}` does not belong to `I1Class`. -/
theorem set_135_notMem_I1Class : ({1, 3, 5} : Set Cardinal) ∉ I1Class :=
  odd_finset_notMem_I1Class (s := {1, 3, 5}) (by decide) (by ext c; simp)

/-- `{1, 3, 7}` does not belong to `I1Class`. -/
theorem set_137_notMem_I1Class : ({1, 3, 7} : Set Cardinal) ∉ I1Class :=
  odd_finset_notMem_I1Class (s := {1, 3, 7}) (by decide) (by ext c; simp)

/-- `{1, 5, 7}` does not belong to `I1Class`. -/
theorem set_157_notMem_I1Class : ({1, 5, 7} : Set Cardinal) ∉ I1Class :=
  odd_finset_notMem_I1Class (s := {1, 5, 7}) (by decide) (by ext c; simp)

/-- `{1, 3, 5, 7}` does not belong to `I1Class`. -/
theorem set_1357_notMem_I1Class : ({1, 3, 5, 7} : Set Cardinal) ∉ I1Class :=
  odd_finset_notMem_I1Class (s := {1, 3, 5, 7}) (by decide) (by ext c; simp)

/-! ### Kakeya criterion and tail achievement sets -/

private noncomputable def greedySum (x : ℕ → ℝ) (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => if greedySum x t n + x n ≤ t then greedySum x t n + x n else greedySum x t n

private noncomputable def greedyBit (x : ℕ → ℝ) (t : ℝ) (n : ℕ) : Bool :=
  decide (greedySum x t n + x n ≤ t)

private lemma greedySum_eq_sum_range (x : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    greedySum x t n = ∑ i ∈ Finset.range n, (if greedyBit x t i then x i else 0) := by
  induction n with
  | zero => simp [greedySum]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]; simp only [greedySum, greedyBit, decide_eq_true_eq]
    split_ifs <;> ring

private lemma greedySum_bounds {x : ℕ → ℝ} (hx : IsPositiveAntitone x)
    (hle : ∀ n, x n ≤ tailSum x n) {t : ℝ} (ht0 : 0 ≤ t) (htS : t ≤ ∑' n, x n) (n : ℕ) :
    greedySum x t n ≤ t ∧ t ≤ greedySum x t n + x n + tailSum x n := by
  induction n with
  | zero =>
    simp only [greedySum, zero_add]; exact ⟨ht0, htS.trans_eq (tsum_eq_x_add_tailSum hx.summable)⟩
  | succ n ih =>
    have htail := tailSum_eq_x_add_tailSum hx.summable n; simp only [greedySum]
    split_ifs with h
    · exact ⟨h, by linarith [ih.2, htail]⟩
    · exact ⟨ih.1, by linarith [hle n, htail, lt_of_not_ge h]⟩

/-- For a positive nonincreasing summable sequence, `IsIntervalFilling x` holds if and only if
every term is bounded above by its tail sum. -/
theorem IsPositiveAntitone.isIntervalFilling_iff_le_tailSum {x : ℕ → ℝ}
    (hx : IsPositiveAntitone x) :
    IsIntervalFilling x ↔ ∀ n, x n ≤ tailSum x n := by
  constructor
  · intro hIF n; by_contra hlt; have htail_lt : tailSum x n < x n := lt_of_not_ge hlt
    let t : ℝ := (tailSum x n + x n) / 2
    obtain ⟨ε, hε⟩ := (mem_achievementSet_iff).mp (by
      rw [hIF.achievementSet_eq]; exact ⟨by dsimp [t]; linarith [tailSum_nonneg hx.nonneg n],
        by dsimp [t]; linarith [hx.summable.le_tsum n fun k _ ↦ hx.nonneg k]⟩ :
      t ∈ achievementSet x)
    have hfalse_le : ∀ i ≤ n, ε ⟨i, hx.ne_zero i⟩ = false := fun i hi ↦ by
      by_contra htrue
      have hxi_le : x i ≤ subsum x ε := by
        rw [subsum_def]; simpa [Bool.eq_true_of_not_eq_false htrue] using
          (summable_subsum_terms hx.summable ε).le_tsum ⟨i, hx.ne_zero i⟩
            fun j _ ↦ by cases ε j <;> simp [hx.nonneg]
      dsimp [t] at hε; linarith [hx.antitone hi]
    have hle_tail : subsum x ε ≤ tailSum x n := by
      have hsumm := summable_if_bool hx.nonneg hx.summable fun m ↦ ε ⟨m, hx.ne_zero m⟩
      rw [subsum_eq_tsum_of_ne_zero hx.ne_zero ε, ← hsumm.sum_add_tsum_nat_add (n + 1),
        Finset.sum_eq_zero fun m hm ↦ by
          rw [hfalse_le m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]; simp,
        zero_add, ← tsum_add_succ_eq_tailSum x n]
      exact ((summable_nat_add_iff (n + 1)).mpr hsumm).tsum_le_tsum
        (fun m ↦ by cases ε ⟨m + (n + 1), hx.ne_zero _⟩ <;> simp [hx.nonneg])
        ((summable_nat_add_iff (n + 1)).mpr hx.summable)
    dsimp [t] at hε; linarith
  · intro hle; rw [Papers.arxiv_2508_13016.isIntervalFilling_iff]; refine ⟨hx, ?_⟩
    have hA_eq : achievementSet x = Set.Icc 0 (∑' n, x n) := by
      refine subset_antisymm (achievementSet_subset_Icc hx.nonneg hx.summable) fun t ht ↦ ?_
      have hsumm := summable_if_bool hx.nonneg hx.summable (greedyBit x t)
      have htend_part : Tendsto (greedySum x t) atTop
          (nhds (∑' n, if greedyBit x t n then x n else 0)) :=
        hsumm.hasSum.tendsto_sum_nat.congr fun n ↦ (greedySum_eq_sum_range x t n).symm
      have hdiff : Tendsto (fun n ↦ t - greedySum x t n) atTop (nhds 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using hx.summable.tendsto_atTop_zero.add (tailSum_tendsto_zero hx.summable))
          (fun n ↦ by linarith [(greedySum_bounds hx hle ht.1 ht.2 n).1])
          (fun n ↦ by linarith [(greedySum_bounds hx hle ht.1 ht.2 n).2])
      have htend_t : Tendsto (greedySum x t) atTop (nhds t) := by
        simpa using (tendsto_const_nhds (x := t)).sub hdiff
      rw [mem_achievementSet_iff]
      exact ⟨fun i ↦ greedyBit x t i.1,
        (subsum_eq_tsum_of_ne_zero hx.ne_zero _).trans (tendsto_nhds_unique htend_part htend_t)⟩
    rw [hA_eq]; exact isSingleInterval_Icc_zero
      (lt_of_lt_of_le (hx.pos 0) (hx.summable.le_tsum 0 fun k _ ↦ hx.nonneg k))

/-- Characterization of interval-filling sequences via the Kakeya tail-sum inequalities. -/
theorem isIntervalFilling_iff_le_tailSum {x : ℕ → ℝ} :
    IsIntervalFilling x ↔ IsPositiveAntitone x ∧ ∀ n, x n ≤ tailSum x n :=
  ⟨fun hx ↦ ⟨(isIntervalFilling_iff.mp hx).1,
      ((isIntervalFilling_iff.mp hx).1.isIntervalFilling_iff_le_tailSum).mp hx⟩,
   fun ⟨hx, hle⟩ ↦ (hx.isIntervalFilling_iff_le_tailSum).mpr hle⟩

/-- Every tail of an interval-filling sequence is interval-filling. -/
theorem IsIntervalFilling.tailSeq {x : ℕ → ℝ} (hx : IsIntervalFilling x) (k : ℕ) :
    IsIntervalFilling (Papers.arxiv_2508_13016.tailSeq k x) := by
  rw [isIntervalFilling_iff_le_tailSum]
  refine ⟨(isIntervalFilling_iff.mp hx).1.tailSeq k, fun n ↦ ?_⟩
  have htail : tailSum (Papers.arxiv_2508_13016.tailSeq k x) n = tailSum x (n + k) := by
    rw [tailSum_def, tailSum_def]
    exact tsum_congr fun m ↦ by simp only [tailSeq_apply]; congr 1; omega
  rw [htail, tailSeq_apply]; exact (isIntervalFilling_iff_le_tailSum.mp hx).2 (n + k)

/-- The achievement set of `(x_n)_{n > k}` for an interval-filling sequence `x` equals
`[0, tailSum x k]`. -/
theorem achievementSet_tailSeq_of_isIntervalFilling {x : ℕ → ℝ} (hx : IsIntervalFilling x)
    (k : ℕ) :
    achievementSet (tailSeq (k + 1) x) = Set.Icc 0 (tailSum x k) := by
  rw [(hx.tailSeq (k + 1)).achievementSet_eq, tailSum_eq_tsum_tailSeq]

/-! ### Impossibility of `{1, m} ∈ I1Class` for `m ≥ 3` -/

private lemma tailSeq_cardinalFun_eq_pred {x : ℕ → ℝ} (hx : IsIntervalFilling x)
    {m : ℕ} (hm : 3 ≤ m) (hrng : cardinalRange x = {1, (m : Cardinal)})
    (k : ℕ) (hlt : ∀ j < k, x k < x j) :
    cardinalFun (tailSeq (k + 1) x) (x k) = ((m - 1 : ℕ) : Cardinal) := by
  have hxPA := (isIntervalFilling_iff.mp hx).1
  have hxk_mem : x k ∈ achievementSet (tailSeq (k + 1) x) := by
    rw [achievementSet_tailSeq_of_isIntervalFilling hx k]
    exact ⟨(hxPA.pos k).le, (isIntervalFilling_iff_le_tailSum.mp hx).2 k⟩
  have hsplit : cardinalFun x (x k) = 1 + cardinalFun (tailSeq (k + 1) x) (x k) := by
    rw [cardinalFun_eq_tailSeq_of_lt hxPA hlt, cardinalFun_tailSeq_succ hxPA k (x k), sub_self,
      cardinalFun_zero_eq_one (hxPA.tailSeq (k + 1)).nonneg (hxPA.tailSeq (k + 1)).summable,
      add_comm]
  have hmem : cardinalFun x (x k) ∈ ({1, (m : Cardinal)} : Set Cardinal) := by
    rw [← hrng]; refine mem_cardinalRange_iff.mpr ⟨x k, ?_, rfl⟩
    rw [hx.achievementSet_eq]
    exact ⟨(hxPA.pos k).le, hxPA.summable.le_tsum k fun j _ ↦ hxPA.nonneg j⟩
  have hadd : (1 : Cardinal) + cardinalFun (tailSeq (k + 1) x) (x k) = (m : Cardinal) :=
    hsplit.symm.trans (eq_of_mem_pair_of_two_le hmem (hsplit ▸
      (by norm_num : (2 : Cardinal) = 1 + 1).trans_le
        (add_le_add_right (one_le_cardinalFun_of_mem hxk_mem) 1)))
  obtain ⟨gN, _, _, hgn⟩ := cardinalFun_eq_nat_of_le (hxPA.tailSeq (k + 1)).summable hxk_mem
    (le_add_self.trans_eq hadd)
  rw [hgn] at hadd ⊢
  have hnat : 1 + gN = m :=
    Nat.cast_inj (R := Cardinal).mp (by simpa [Nat.cast_add] using hadd)
  congr 1; omega

private lemma cardinalFun_const_prefix_and_double {z : ℕ → ℝ} (hz : IsPositiveAntitone z)
    {v : ℝ} (c : ℕ) (hc : ∀ i < c, z i = v) :
    cardinalFun z v = (c : Cardinal) + cardinalFun (tailSeq c z) v ∧
      (Nat.choose c 2 : Cardinal) + (c : Cardinal) * cardinalFun (tailSeq c z) v ≤
        cardinalFun z (2 * v) := by
  induction c generalizing z with
  | zero => simp [tailSeq_zero]
  | succ c ih =>
    have hz0 : z 0 = v := hc 0 (Nat.zero_lt_succ c)
    obtain ⟨h1, h2⟩ := ih (hz.tailSeq 1) fun i hi ↦ by
      rw [tailSeq_apply]; exact hc (i + 1) (by omega)
    rw [tailSeq_tailSeq] at h1 h2
    refine ⟨?_, ?_⟩
    · rw [cardinalFun_eq_add_tailSeq1 hz v, hz0, sub_self,
        cardinalFun_zero_eq_one (hz.tailSeq 1).nonneg (hz.tailSeq 1).summable, h1]
      rw [Nat.cast_add, Nat.cast_one]; ring
    · rw [cardinalFun_eq_add_tailSeq1 hz (2 * v), hz0, show 2 * v - v = v by ring]
      calc (Nat.choose (c + 1) 2 : Cardinal) +
            ((c + 1 : ℕ) : Cardinal) * cardinalFun (tailSeq (c + 1) z) v
          = ((Nat.choose c 2 : Cardinal) + (c : Cardinal) * cardinalFun (tailSeq (c + 1) z) v) +
              ((c : Cardinal) + cardinalFun (tailSeq (c + 1) z) v) := by
            rw [Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; ring
        _ ≤ cardinalFun (tailSeq 1 z) (2 * v) + cardinalFun (tailSeq 1 z) v :=
            add_le_add h2 h1.symm.le

private lemma strictAnti_of_cardinalRange_eq_pair {x : ℕ → ℝ} (hx : IsIntervalFilling x)
    {m : ℕ} (hm : 3 ≤ m) (hrng : cardinalRange x = {1, (m : Cardinal)}) : StrictAnti x := by
  have hxPA := (isIntervalFilling_iff.mp hx).1
  have hm4 : 4 ≤ m := by
    have hS : 0 < ∑' n, x n :=
      lt_of_lt_of_le (hxPA.pos 0) (hxPA.summable.le_tsum 0 fun k _ ↦ hxPA.nonneg k)
    have hmid : (∑' n, x n) / 2 ∈ achievementSet x := by
      rw [hx.achievementSet_eq]; exact ⟨by linarith, by linarith⟩
    have hmem : cardinalFun x ((∑' n, x n) / 2) ∈ ({1, (m : Cardinal)} : Set Cardinal) :=
      hrng ▸ mem_cardinalRange_iff.mpr ⟨_, hmid, rfl⟩
    rcases even_or_infinite_cardinalFun_half_tsum hxPA.summable hS hmid with ⟨r, hr1, hcr⟩ | h | h
    · have hge2 : (2 : Cardinal) ≤ cardinalFun x ((∑' n, x n) / 2) := by
        rw [hcr]; exact_mod_cast (by omega : 2 ≤ 2 * r)
      have : m = 2 * r := Nat.cast_inj (R := Cardinal).mp
        ((eq_of_mem_pair_of_two_le hmem hge2).symm.trans hcr)
      omega
    · exact absurd (h ▸ le_of_mem_pair (by omega) hmem) (not_aleph0_le_nat m)
    · exact absurd (h ▸ le_of_mem_pair (by omega) hmem) (not_continuum_le_nat m)
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_; by_contra hge
  have hxk_eq : x (k + 1) = x k := le_antisymm (hxPA.antitone (Nat.le_succ k)) (not_lt.mp hge)
  have hex_a : ∃ a ≤ k + 1, x a = x (k + 1) := ⟨k + 1, le_rfl, rfl⟩; classical
  let a : ℕ := Nat.find hex_a
  have ha_le : a ≤ k + 1 := (Nat.find_spec hex_a).1
  have ha_eq : x a = x (k + 1) := (Nat.find_spec hex_a).2
  have ha_lt : a < k + 1 := by
    by_contra hnot; have heq : Nat.find hex_a = k + 1 := le_antisymm ha_le (not_lt.mp hnot)
    exact Nat.find_min hex_a (by rw [heq]; exact Nat.lt_succ_self k) ⟨Nat.le_succ k, hxk_eq.symm⟩
  have hgt_a : ∀ j < a, x a < x j := fun j hj ↦ ha_eq ▸ lt_of_le_of_ne
    (hxPA.antitone (hj.le.trans ha_le))
    (Ne.symm fun h ↦ Nat.find_min hex_a hj ⟨hj.le.trans ha_le, h⟩)
  let c : ℕ := k + 2 - a; have hc2 : 2 ≤ c := by omega
  have hsame : ∀ i < c, tailSeq a x i = x (k + 1) := fun i hi ↦ by
    rw [tailSeq_apply]
    exact le_antisymm (ha_eq ▸ hxPA.antitone (by omega)) (hxPA.antitone (by omega))
  have htail_ca : tailSeq c (tailSeq a x) = tailSeq (k + 2) x := by
    rw [tailSeq_tailSeq]; congr 1; omega
  let g := cardinalFun (tailSeq (k + 2) x)
  have hxk_mem_tail : x (k + 1) ∈ achievementSet (tailSeq (k + 2) x) := by
    rw [achievementSet_tailSeq_of_isIntervalFilling hx (k + 1)]
    exact ⟨(hxPA.pos (k + 1)).le, (isIntervalFilling_iff_le_tailSum.mp hx).2 (k + 1)⟩
  have hg_pos : 1 ≤ g (x (k + 1)) := one_le_cardinalFun_of_mem hxk_mem_tail
  obtain ⟨hpref1, hpref2⟩ := cardinalFun_const_prefix_and_double (hxPA.tailSeq a) c hsame
  rw [htail_ca] at hpref1 hpref2
  have hfxk_eq : cardinalFun x (x (k + 1)) = (c : Cardinal) + g (x (k + 1)) := by
    rw [← ha_eq, cardinalFun_eq_tailSeq_of_lt hxPA hgt_a, ha_eq, hpref1]
  have hfxk_eq_m : (c : Cardinal) + g (x (k + 1)) = (m : Cardinal) := by
    have hmem : cardinalFun x (x (k + 1)) ∈ ({1, (m : Cardinal)} : Set Cardinal) := by
      rw [← hrng]; refine mem_cardinalRange_iff.mpr ⟨x (k + 1), ?_, rfl⟩
      rw [hx.achievementSet_eq]
      exact ⟨(hxPA.pos (k + 1)).le, hxPA.summable.le_tsum (k + 1) fun j _ ↦ hxPA.nonneg j⟩
    rw [hfxk_eq] at hmem
    exact eq_of_mem_pair_of_two_le hmem ((by norm_num : (2 : Cardinal) = 1 + 1).trans_le
      (add_le_add (by exact_mod_cast (by omega : 1 ≤ c) : (1 : Cardinal) ≤ c) hg_pos))
  let T : ℝ := (∑ i ∈ Finset.range a, x i) + 2 * x (k + 1)
  have hT_mem : T ∈ achievementSet x := by
    have hsum2 : T = ∑ i ∈ Finset.range (a + 2), x i := by
      have ha0 := hsame 0 (by omega); have ha1 := hsame 1 (by omega)
      simp only [tailSeq_apply, zero_add, add_comm 1 a] at ha0 ha1
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ha0, ha1]; dsimp [T]; ring
    rw [hx.achievementSet_eq, hsum2]
    exact ⟨Finset.sum_nonneg fun _ _ ↦ hxPA.nonneg _,
      hxPA.summable.sum_le_tsum _ fun _ _ ↦ hxPA.nonneg _⟩
  have hlower : (Nat.choose c 2 : Cardinal) + (c : Cardinal) * g (x (k + 1)) ≤
      cardinalFun x T := by
    have h2 := cardinalFun_ge_tailSeq_sub hxPA (Finset.range a) T a
    rw [Finset.inter_self, show T - ∑ i ∈ Finset.range a, x i = 2 * x (k + 1) by
      dsimp [T]; ring] at h2
    exact hpref2.trans h2
  have hT_eq_m : cardinalFun x T = (m : Cardinal) :=
    eq_of_mem_pair_of_two_le (hrng ▸ mem_cardinalRange_iff.mpr ⟨T, hT_mem, rfl⟩)
      ((by norm_num : (2 : Cardinal) ≤ 1 + 2 * 1).trans ((add_le_add
        (by exact_mod_cast (by simpa using Nat.choose_le_choose 2 hc2 : 1 ≤ Nat.choose c 2) :
          (1 : Cardinal) ≤ Nat.choose c 2)
        (mul_le_mul' (by exact_mod_cast hc2 : (2 : Cardinal) ≤ c) hg_pos)).trans hlower))
  rw [hT_eq_m, ← hfxk_eq_m] at hlower
  obtain ⟨gN, _, _, hgn⟩ := cardinalFun_eq_nat_of_le (hxPA.tailSeq (k + 2)).summable hxk_mem_tail
    (le_add_self.trans_eq hfxk_eq_m)
  change g (x (k + 1)) = (gN : Cardinal) at hgn; rw [hgn] at hlower hfxk_eq_m
  have hle_nat : Nat.choose c 2 + c * gN ≤ c + gN := by exact_mod_cast hlower
  have hm_nat : c + gN = m := by exact_mod_cast hfxk_eq_m
  rcases eq_or_lt_of_le hc2 with hc2_eq | hc3
  · rw [← hc2_eq] at hle_nat hm_nat; have : Nat.choose 2 2 = 1 := rfl; omega
  · rw [Nat.choose_two_right] at hle_nat; have : 2 ≤ c - 1 := by omega
    have : c ≤ c * (c - 1) / 2 := (Nat.le_div_iff_mul_le zero_lt_two).mpr (by nlinarith)
    nlinarith

/-- If an interval-filling sequence `x` has cardinal range `{1, m}` with `m ≥ 3`, then
`x k ≤ (1 / 2) * tailSum x k` for every `k`. -/
theorem le_half_tailSum_of_cardinalRange_eq_pair {x : ℕ → ℝ} (hx : IsIntervalFilling x)
    {m : ℕ} (hm : 3 ≤ m) (hrng : cardinalRange x = {1, (m : Cardinal)}) (k : ℕ) :
    x k ≤ (1 / 2 : ℝ) * tailSum x k := by
  have hxPA := (isIntervalFilling_iff.mp hx).1
  have hsa := strictAnti_of_cardinalRange_eq_pair hx hm hrng
  let g := cardinalFun (tailSeq (k + 1) x)
  have hg_eq : g (x k) = ((m - 1 : ℕ) : Cardinal) :=
    tailSeq_cardinalFun_eq_pred hx hm hrng k fun j hj ↦ hsa hj
  have hg0 : g 0 = 1 :=
    cardinalFun_zero_eq_one (hxPA.tailSeq (k + 1)).nonneg (hxPA.tailSeq (k + 1)).summable
  let P : ℝ := ∑ i ∈ Finset.range k, x i; let T : ℝ := P + 2 * x k
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun _ _ ↦ hxPA.nonneg _
  have hsum_tail_tsum : ∑' n, x n = P + x k + tailSum x k := by
    have hsplit := hxPA.summable.sum_add_tsum_nat_add (k + 1)
    rw [Finset.sum_range_succ, tsum_add_succ_eq_tailSum x k] at hsplit; linarith
  have hxk_le_tail : x k ≤ tailSum x k := (isIntervalFilling_iff_le_tailSum.mp hx).2 k
  have hT_mem : T ∈ achievementSet x := by
    rw [hx.achievementSet_eq]
    exact ⟨by dsimp [T]; linarith [hxPA.pos k, hP0], by dsimp [T]; linarith⟩
  have hT_sub_mem : T - x k ∈ achievementSet x := by
    rw [hx.achievementSet_eq]; exact ⟨by dsimp [T]; linarith [hxPA.pos k, hP0],
      by dsimp [T]; linarith [tailSum_nonneg hxPA.nonneg k]⟩
  let s : (Fin k → Bool) → ℝ := fun η ↦ ∑ i : Fin k, if η i then x i.1 else 0
  let ηAll : Fin k → Bool := fun _ ↦ true
  have hs_all : s ηAll = P := by simp [s, ηAll, Fin.sum_univ_eq_sum_range, P]
  have hs_le : ∀ η, s η ≤ P := fun η ↦
    (Finset.sum_le_sum fun i _ ↦ by cases η i <;> simp [ηAll, hxPA.nonneg]).trans_eq hs_all
  have hsplit_fun : ∀ t : ℝ, cardinalFun x t =
      (∑ η : Fin k → Bool, g (t - s η)) + (∑ η : Fin k → Bool, g (t - s η - x k)) := by
    intro t; conv_lhs => rw [eq_prependFin_tailSeq x k]
    rw [cardinalFun_prependFin (fun i ↦ hxPA.ne_zero i.1) (summable_tailSeq hxPA.summable) t,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun η _ ↦ cardinalFun_tailSeq_succ hxPA k _
  have hT_eq_m : cardinalFun x T = (m : Cardinal) := by
    refine eq_of_mem_pair_of_two_le (hrng ▸ mem_cardinalRange_iff.mpr ⟨T, hT_mem, rfl⟩) ?_
    have hle := Finset.single_le_sum (f := fun η ↦ g (T - s η - x k))
      (fun _ _ ↦ zero_le) (Finset.mem_univ ηAll)
    rw [hs_all, show T - P - x k = x k by dsimp [T]; ring, hg_eq] at hle
    exact (by exact_mod_cast (by omega : 2 ≤ m - 1) : (2 : Cardinal) ≤ _).trans
      (hle.trans (le_add_self.trans_eq (hsplit_fun T).symm))
  have hT_sub_le_m : cardinalFun x (T - x k) ≤ (m : Cardinal) :=
    le_of_mem_pair (by omega) (hrng ▸ mem_cardinalRange_iff.mpr ⟨T - x k, hT_sub_mem, rfl⟩)
  have hA_ne : (∑ η : Fin k → Bool, g (T - s η)) ≠ 0 := by
    intro h0
    have hB := Finset.add_sum_erase Finset.univ (fun η ↦ g (T - s η - x k)) (Finset.mem_univ ηAll)
    rw [hs_all, show T - P - x k = x k by dsimp [T]; ring, hg_eq] at hB
    have hm_eq := hT_eq_m.symm.trans (hsplit_fun T); rw [h0, zero_add, ← hB] at hm_eq
    have hA' := Finset.add_sum_erase Finset.univ (fun η ↦ g ((T - x k) - s η))
      (Finset.mem_univ ηAll)
    rw [hs_all, show (T - x k) - P = x k by dsimp [T]; ring, hg_eq,
      Finset.sum_congr rfl fun η _ ↦ by rw [show (T - x k) - s η = T - s η - x k by ring]] at hA'
    have hB' := Finset.single_le_sum (f := fun η ↦ g ((T - x k) - s η - x k))
      (fun _ _ ↦ zero_le) (Finset.mem_univ ηAll)
    rw [hs_all, show (T - x k) - P - x k = 0 by dsimp [T]; ring, hg0] at hB'
    have hnat : m + 1 ≤ m := by
      exact_mod_cast (add_le_add (le_of_eq (hm_eq.trans hA')) hB').trans
        ((hsplit_fun (T - x k)).symm ▸ hT_sub_le_m)
    omega
  obtain ⟨η, _, hη_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA_ne
  have hmem := cardinalFun_ne_zero_iff.mp hη_ne
  rw [achievementSet_tailSeq_of_isIntervalFilling hx k] at hmem; linarith [hmem.2, hs_le η]

/-- Any interval-filling sequence satisfying `x k ≤ (1 / 2) * tailSum x k` for all `k` is a
locker (`x k ≤ tailSum x (k + 1)` for all `k`). -/
theorem isLocker_of_le_half_tailSum {x : ℕ → ℝ} (hx : IsIntervalFilling x)
    (h : ∀ k, x k ≤ (1 / 2 : ℝ) * tailSum x k) (k : ℕ) :
    x k ≤ tailSum x (k + 1) := by
  have hxPA := (isIntervalFilling_iff.mp hx).1
  have htail := tailSum_eq_x_add_tailSum hxPA.summable k
  have hle := (isIntervalFilling_iff_le_tailSum.mp hx).2 (k + 1); linarith [h k]

private lemma two_le_cardinalFun_of_le_x_le_tailSum {x : ℕ → ℝ} (hx : IsIntervalFilling x)
    {k : ℕ} {t : ℝ} (ht0 : 0 < t) (hxk : x k ≤ t) (htail : t ≤ tailSum x k) :
    (2 : Cardinal) ≤ cardinalFun x t := by
  have hxPA := (isIntervalFilling_iff.mp hx).1
  have h1 : 1 ≤ cardinalFun (tailSeq (k + 1) x) t := one_le_cardinalFun_of_mem
    ((achievementSet_tailSeq_of_isIntervalFilling hx k).symm ▸ ⟨ht0.le, htail⟩)
  have h2 : 1 ≤ cardinalFun (tailSeq (k + 1) x) (t - x k) := one_le_cardinalFun_of_mem
    ((achievementSet_tailSeq_of_isIntervalFilling hx k).symm ▸
      ⟨by linarith, by linarith [hxPA.pos k]⟩)
  exact (by norm_num : (2 : Cardinal) = 1 + 1).trans_le
    ((add_le_add h1 h2).trans (cardinalFun_tailSeq_le hxPA k t))

/-- Every interior point `t ∈ (0, ∑' n, x n)` of an interval-filling locker has at least `2`
representations as a subsum. -/
theorem two_le_cardinalFun_of_isLocker {x : ℕ → ℝ} (hx : IsIntervalFilling x)
    (hlocker : ∀ k, x k ≤ tailSum x (k + 1)) {t : ℝ} (ht0 : 0 < t) (htS : t < ∑' n, x n) :
    (2 : Cardinal) ≤ cardinalFun x t := by
  have hxPA := (isIntervalFilling_iff.mp hx).1
  have hfind : ∀ u : ℝ, 0 < u → u < x 0 → ∃ k : ℕ, x k ≤ u ∧ u ≤ tailSum x k := by
    intro u hu0 hux0
    have hex : ∃ n : ℕ, x n ≤ u := by
      have htend := hxPA.summable.tendsto_atTop_zero; rw [Metric.tendsto_atTop] at htend
      obtain ⟨N, hN⟩ := htend u hu0; have hdist := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hxPA.nonneg N)] at hdist; exact ⟨N, hdist.le⟩
    classical
    let k := Nat.find hex; have hk_le : x k ≤ u := Nat.find_spec hex
    have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by linarith [hk0 ▸ hk_le]
    obtain ⟨j, hk_eq⟩ := Nat.exists_eq_add_of_le' hk_pos
    exact ⟨k, hk_le, le_trans (lt_of_not_ge (Nat.find_min hex (by omega : j < k))).le
      (hk_eq ▸ hlocker j)⟩
  rcases le_or_gt t (tailSum x 0) with ht_tail | ht_gt
  · rcases le_or_gt (x 0) t with hx0_le | hx0_gt
    · exact two_le_cardinalFun_of_le_x_le_tailSum hx ht0 hx0_le ht_tail
    · obtain ⟨k, hxk, htail⟩ := hfind t ht0 hx0_gt
      exact two_le_cardinalFun_of_le_x_le_tailSum hx ht0 hxk htail
  · have hsplit := tsum_eq_x_add_tailSum hxPA.summable
    let t' : ℝ := (∑' n, x n) - t
    have ht'0 : 0 < t' := by dsimp [t']; linarith
    obtain ⟨k, hxk, htail⟩ := hfind t' ht'0 (by dsimp [t']; linarith)
    rw [← cardinalFun_symm hxPA.summable t]
    exact two_le_cardinalFun_of_le_x_le_tailSum hx ht'0 hxk htail

/-- If an interval-filling sequence has cardinal range `{1, m}` with `m ≥ 3`, then its cardinal
function equals `1` at the endpoints `0, ∑' n, x n` and `m` on `(0, ∑' n, x n)`. -/
theorem cardinalFun_eq_one_or_m_of_cardinalRange_eq_pair {x : ℕ → ℝ} (hx : IsIntervalFilling x)
    {m : ℕ} (hm : 3 ≤ m) (hrng : cardinalRange x = {1, (m : Cardinal)}) :
    (∀ t, t = 0 ∨ t = ∑' n, x n → cardinalFun x t = 1) ∧
      (∀ t ∈ Set.Ioo 0 (∑' n, x n), cardinalFun x t = (m : Cardinal)) := by
  have hxPA := (isIntervalFilling_iff.mp hx).1
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rcases ht with rfl | rfl
    · exact cardinalFun_zero_eq_one hxPA.nonneg hxPA.summable
    · exact cardinalFun_tsum_eq_one hxPA.nonneg hxPA.summable
  · have hlocker := isLocker_of_le_half_tailSum hx
      (le_half_tailSum_of_cardinalRange_eq_pair hx hm hrng)
    exact eq_of_mem_pair_of_two_le (hrng ▸ mem_cardinalRange_iff.mpr
      ⟨t, (hx.achievementSet_eq).symm ▸ ⟨ht.1.le, ht.2.le⟩, rfl⟩)
      (two_le_cardinalFun_of_isLocker hx hlocker ht.1 ht.2)

/-- For every `m ≥ 3`, `{1, m} ∉ I1Class`. -/
theorem pair_notMem_I1Class_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    ({1, (m : Cardinal)} : Set Cardinal) ∉ I1Class := by
  intro hM
  obtain ⟨x, hx_pos, hx_anti, hx_sum, hx_I, hrng⟩ := exists_antitone_pos_of_mem_I1Class hM
  have hx : IsIntervalFilling x := isIntervalFilling_iff.mpr
    ⟨isPositiveAntitone_iff.mpr ⟨hx_pos, hx_anti, hx_sum⟩, hx_I⟩
  have hxPA := (isIntervalFilling_iff.mp hx).1
  have hsa := strictAnti_of_cardinalRange_eq_pair hx hm hrng
  have hlocker := isLocker_of_le_half_tailSum hx
    (le_half_tailSum_of_cardinalRange_eq_pair hx hm hrng)
  have hg_x1 := tailSeq_cardinalFun_eq_pred hx hm hrng 1 fun j hj ↦ hsa hj
  have hg_x0 : 1 ≤ cardinalFun (tailSeq 2 x) (x 0) := one_le_cardinalFun_of_mem
    ((achievementSet_tailSeq_of_isIntervalFilling hx 1).symm ▸ ⟨(hx_pos 0).le, hlocker 0⟩)
  have hg_0 : cardinalFun (tailSeq 2 x) 0 = 1 :=
    cardinalFun_zero_eq_one (hxPA.tailSeq 2).nonneg (hxPA.tailSeq 2).summable
  have hsum_x01 : (m : Cardinal) + 1 ≤ cardinalFun x (x 0 + x 1) := by
    rw [cardinalFun_eq_add_tailSeq1 hxPA (x 0 + x 1), add_sub_cancel_left,
      cardinalFun_tailSeq_succ hxPA 1 (x 0 + x 1), cardinalFun_tailSeq_succ hxPA 1 (x 1),
      add_sub_cancel_right, sub_self, hg_x1, hg_0]
    rw [show (m : Cardinal) + 1 = 1 + (((m - 1 : ℕ) : Cardinal) + 1) by
      exact_mod_cast (by omega : m + 1 = 1 + (m - 1 + 1))]
    gcongr; exact hg_x0.trans le_add_self
  have hx01_mem : x 0 + x 1 ∈ achievementSet x := by
    rw [hx.achievementSet_eq]; have := tsum_eq_x_add_tailSum hx_sum
    have := tailSum_eq_x_add_tailSum hx_sum 0
    exact ⟨by linarith [hx_pos 0, hx_pos 1], by linarith [tailSum_nonneg hxPA.nonneg 1]⟩
  have hle_m := le_of_mem_pair (by omega)
    (hrng ▸ mem_cardinalRange_iff.mpr ⟨x 0 + x 1, hx01_mem, rfl⟩)
  have hnat : m + 1 ≤ m := by exact_mod_cast hsum_x01.trans hle_m
  omega

/-! ### Characterization of `{1, 2}` -/

/-- If `x` is interval-filling and `x k < tailSum x k` for some `k`, then `cardinalRange x`
contains a cardinal at least `3`. -/
theorem exists_ge_three_of_lt_tailSum {x : ℕ → ℝ} (hx : IsIntervalFilling x)
    {k : ℕ} (hk : x k < tailSum x k) :
    ∃ c ∈ cardinalRange x, (3 : Cardinal) ≤ c := by
  have hxPA := (isIntervalFilling_iff.mp hx).1
  let y := tailSeq (k + 1) x; have hy := hx.tailSeq (k + 1)
  have hyPA := (isIntervalFilling_iff.mp hy).1
  let mid : ℝ := (x k + tailSum x k) / 2
  obtain ⟨ε, hε⟩ := (mem_achievementSet_iff).mp (by
    rw [achievementSet_tailSeq_of_isIntervalFilling hx k]
    exact ⟨by dsimp [mid]; linarith [hxPA.pos k], by dsimp [mid]; linarith⟩ :
    mid ∈ achievementSet y)
  let f : ℕ → ℝ := fun n ↦ if ε ⟨n, hyPA.ne_zero n⟩ then y n else 0
  have hf_sum := summable_if_bool hyPA.nonneg hyPA.summable fun n ↦ ε ⟨n, hyPA.ne_zero n⟩
  have htend := hf_sum.hasSum.tendsto_sum_nat; rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend ((tailSum x k - x k) / 2) (by linarith)
  let t : ℝ := ∑ n ∈ Finset.range N, f n
  have hdist : dist t mid < (tailSum x k - x k) / 2 := by
    rw [← hε, subsum_eq_tsum_of_ne_zero hyPA.ne_zero]; exact hN N le_rfl
  rw [Real.dist_eq, abs_lt] at hdist
  have ht_gt : x k < t := by dsimp [mid] at hdist; linarith [hdist.1]
  have ht_lt : t < tailSum x k := by dsimp [mid] at hdist; linarith [hdist.2]
  let B : Finset ℕ := (Finset.range N).filter fun n ↦ ε ⟨n, hyPA.ne_zero n⟩ = true
  have ht_eq_B : ∑ n ∈ B, y n = t := by dsimp [t, f, B]; rw [← Finset.sum_filter]
  have hB_ne : B.Nonempty := by
    by_contra hnone; rw [Finset.not_nonempty_iff_eq_empty.mp hnone, Finset.sum_empty] at ht_eq_B
    linarith [hxPA.pos k]
  let m₀ : ℕ := B.max' hB_ne; have hm₀_mem : m₀ ∈ B := Finset.max'_mem B hB_ne
  have h2_tail : (2 : Cardinal) ≤ cardinalFun y t := by
    have hge := cardinalFun_ge_tailSeq_sub hyPA (B.erase m₀) t m₀
    have hinter : (B.erase m₀) ∩ Finset.range m₀ = B.erase m₀ :=
      Finset.inter_eq_left.mpr fun b hb ↦ Finset.mem_range.mpr (lt_of_le_of_ne
        (Finset.le_max' B b (Finset.erase_subset _ _ hb)) (Finset.mem_erase.mp hb).1)
    have hsub : t - ∑ i ∈ B.erase m₀, y i = y m₀ := by
      rw [← ht_eq_B, ← Finset.add_sum_erase B y hm₀_mem]; ring
    rw [hinter, hsub, cardinalFun_tailSeq_succ hyPA m₀ (y m₀), sub_self,
      cardinalFun_zero_eq_one (hyPA.tailSeq (m₀ + 1)).nonneg
        (hyPA.tailSeq (m₀ + 1)).summable] at hge
    have hy1 : 1 ≤ cardinalFun (tailSeq (m₀ + 1) y) (y m₀) := one_le_cardinalFun_of_mem (by
      rw [achievementSet_tailSeq_of_isIntervalFilling hy m₀]
      exact ⟨(hyPA.pos m₀).le, (isIntervalFilling_iff_le_tailSum.mp hy).2 m₀⟩)
    exact (by norm_num : (2 : Cardinal) = 1 + 1).trans_le ((add_le_add hy1 le_rfl).trans hge)
  have ht_A : t ∈ achievementSet x := by
    rw [hx.achievementSet_eq]; have := hxPA.summable.sum_add_tsum_nat_add (k + 1)
    rw [tsum_add_succ_eq_tailSum x k] at this
    have : 0 ≤ ∑ n ∈ Finset.range (k + 1), x n := Finset.sum_nonneg fun n _ ↦ hxPA.nonneg n
    exact ⟨by linarith [hxPA.pos k], by linarith⟩
  refine ⟨cardinalFun x t, mem_cardinalRange_iff.mpr ⟨t, ht_A, rfl⟩, ?_⟩
  have hsub : 1 ≤ cardinalFun y (t - x k) := one_le_cardinalFun_of_mem (by
    rw [achievementSet_tailSeq_of_isIntervalFilling hx k]
    exact ⟨by linarith, by linarith [hxPA.pos k]⟩)
  exact (by norm_num : (3 : Cardinal) = 2 + 1).trans_le
    ((add_le_add h2_tail hsub).trans (cardinalFun_tailSeq_le hxPA k t))

private lemma dyadicSeq_summable : Summable (fun n : ℕ ↦ 1 / (2 : ℝ) ^ (n + 1)) :=
  ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left
    (1 / 2)).congr fun n ↦ by simp [pow_succ', mul_comm]

private lemma tailSum_dyadicSeq (n : ℕ) :
    tailSum (fun m : ℕ ↦ 1 / (2 : ℝ) ^ (m + 1)) n = 1 / (2 : ℝ) ^ (n + 1) := by
  rw [tailSum_def]
  have hs : (∑' m : ℕ, (1 / 2 : ℝ) ^ m) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have heq : (fun m : ℕ ↦ 1 / (2 : ℝ) ^ (n + m + 1 + 1)) =
      fun m ↦ ((1 / (2 : ℝ) ^ (n + 1)) / 2) * (1 / 2 : ℝ) ^ m := by
    ext m; simp only [pow_add, pow_one, one_div_pow]; ring
  rw [heq, tsum_mul_left, hs]; ring

private lemma dyadicSeq_first_diff {ε₁ ε₂ : {n : ℕ // (1 / (2 : ℝ) ^ (n + 1)) ≠ 0} → Bool}
    (hsum : subsum (fun n ↦ 1 / (2 : ℝ) ^ (n + 1)) ε₁ =
      subsum (fun n ↦ 1 / (2 : ℝ) ^ (n + 1)) ε₂)
    {k : ℕ} (hagree : ∀ i < k, ε₁ ⟨i, by positivity⟩ = ε₂ ⟨i, by positivity⟩)
    (h1 : ε₁ ⟨k, by positivity⟩ = true) (h2 : ε₂ ⟨k, by positivity⟩ = false) :
    (∀ m, k < m → ε₁ ⟨m, by positivity⟩ = false) ∧
      (∀ m, k < m → ε₂ ⟨m, by positivity⟩ = true) := by
  let d : ℕ → ℝ := fun n ↦ 1 / (2 : ℝ) ^ (n + 1)
  have hd_pos : ∀ n, 0 < d n := fun n ↦ by positivity
  have hd_ne : ∀ n, d n ≠ 0 := fun n ↦ (hd_pos n).ne'
  have hf1 := summable_if_bool (fun n ↦ (hd_pos n).le) dyadicSeq_summable fun n ↦ ε₁ ⟨n, hd_ne n⟩
  have hf2 := summable_if_bool (fun n ↦ (hd_pos n).le) dyadicSeq_summable fun n ↦ ε₂ ⟨n, hd_ne n⟩
  rw [subsum_eq_tsum_of_ne_zero hd_ne ε₁, subsum_eq_tsum_of_ne_zero hd_ne ε₂,
    ← hf1.sum_add_tsum_nat_add (k + 1), ← hf2.sum_add_tsum_nat_add (k + 1)] at hsum
  have hp1 : ∑ i ∈ Finset.range (k + 1), (if ε₁ ⟨i, hd_ne i⟩ then d i else 0) =
      (∑ i ∈ Finset.range k, (if ε₂ ⟨i, hd_ne i⟩ then d i else 0)) + d k := by
    rw [Finset.sum_range_succ, h1, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    congr 1; exact Finset.sum_congr rfl fun i hi ↦ by rw [hagree i (Finset.mem_range.mp hi)]
  have hp2 : ∑ i ∈ Finset.range (k + 1), (if ε₂ ⟨i, hd_ne i⟩ then d i else 0) =
      ∑ i ∈ Finset.range k, (if ε₂ ⟨i, hd_ne i⟩ then d i else 0) := by
    rw [Finset.sum_range_succ, h2]; simp
  rw [hp1, hp2] at hsum
  let sa : ℝ := ∑' m, if ε₁ ⟨m + (k + 1), hd_ne _⟩ then d (m + (k + 1)) else 0
  let sb : ℝ := ∑' m, if ε₂ ⟨m + (k + 1), hd_ne _⟩ then d (m + (k + 1)) else 0
  have hsa_nn : 0 ≤ sa := tsum_nonneg fun m ↦ by cases ε₁ _ <;> simp [(hd_pos _).le]
  have htail_eq : ∑' m : ℕ, d (m + (k + 1)) = tailSum d k := tsum_add_succ_eq_tailSum d k
  have hsb_le : sb ≤ tailSum d k := htail_eq ▸
    ((summable_nat_add_iff (k + 1)).mpr hf2).tsum_le_tsum
      (fun m ↦ by cases ε₂ _ <;> simp [(hd_pos _).le])
      ((summable_nat_add_iff (k + 1)).mpr dyadicSeq_summable)
  have hsa0 : sa = 0 := by linarith [tailSum_dyadicSeq k]
  have hsb_eq : sb = tailSum d k := by linarith [tailSum_dyadicSeq k]
  constructor
  · intro m hm; obtain ⟨r, rfl⟩ : ∃ r, m = r + (k + 1) := ⟨m - (k + 1), by omega⟩
    by_contra htrue
    have hle := ((summable_nat_add_iff (k + 1)).mpr hf1).le_tsum r
      fun j _ ↦ by cases ε₁ _ <;> simp [(hd_pos _).le]
    change (if ε₁ ⟨r + (k + 1), hd_ne _⟩ then d (r + (k + 1)) else 0) ≤ sa at hle
    simp [Bool.eq_true_of_not_eq_false htrue, hsa0] at hle; linarith [hd_pos (r + (k + 1))]
  · intro m hm; obtain ⟨r, rfl⟩ : ∃ r, m = r + (k + 1) := ⟨m - (k + 1), by omega⟩
    by_contra hfalse; have hbi : ε₂ ⟨r + (k + 1), hd_ne _⟩ = false := Bool.eq_false_iff.mpr hfalse
    have hlt := Summable.tsum_lt_tsum_of_nonneg (i := r)
      (f := fun j ↦ if ε₂ ⟨j + (k + 1), hd_ne _⟩ then d (j + (k + 1)) else 0)
      (g := fun j ↦ d (j + (k + 1))) (fun j ↦ by cases ε₂ _ <;> simp [(hd_pos _).le])
      (fun j ↦ by cases ε₂ _ <;> simp [(hd_pos _).le]) (by simp [hbi, hd_pos (r + (k + 1))])
      ((summable_nat_add_iff (k + 1)).mpr dyadicSeq_summable)
    change sb < _ at hlt; rw [htail_eq] at hlt; linarith

private lemma dyadicSeq_tail_const {ε₁ ε₂ : {n : ℕ // (1 / (2 : ℝ) ^ (n + 1)) ≠ 0} → Bool}
    (hsum : subsum (fun n ↦ 1 / (2 : ℝ) ^ (n + 1)) ε₁ =
      subsum (fun n ↦ 1 / (2 : ℝ) ^ (n + 1)) ε₂)
    {k : ℕ} (hagree : ∀ i < k, ε₁ ⟨i, by positivity⟩ = ε₂ ⟨i, by positivity⟩)
    (hne : ε₁ ⟨k, by positivity⟩ ≠ ε₂ ⟨k, by positivity⟩) :
    ∀ m, k < m → ε₁ ⟨m, by positivity⟩ = !(ε₁ ⟨k, by positivity⟩) := by
  cases h1 : ε₁ ⟨k, by positivity⟩
  · exact (dyadicSeq_first_diff hsum.symm (fun i hi ↦ (hagree i hi).symm)
      (Bool.eq_true_of_not_eq_false fun h ↦ hne (h1.trans h.symm)) h1).2
  · exact (dyadicSeq_first_diff hsum hagree h1
      (Bool.eq_false_iff.mpr fun h ↦ hne (h1.trans h.symm))).1

private lemma dyadicSeq_at_most_two {t : ℝ}
    (a b c : {ε : {n : ℕ // (1 / (2 : ℝ) ^ (n + 1)) ≠ 0} → Bool //
      subsum (fun n ↦ 1 / (2 : ℝ) ^ (n + 1)) ε = t}) :
    a = b ∨ a = c ∨ b = c := by
  by_contra hnot; push Not at hnot; obtain ⟨hab, hac, hbc⟩ := hnot; classical
  have hex : ∃ n : ℕ, ¬ (a.1 ⟨n, by positivity⟩ = b.1 ⟨n, by positivity⟩ ∧
      a.1 ⟨n, by positivity⟩ = c.1 ⟨n, by positivity⟩) := by
    by_contra hall; push Not at hall; apply hab; ext ⟨n, _⟩; exact (hall n).1
  let k := Nat.find hex
  have hagree : ∀ i < k, a.1 ⟨i, by positivity⟩ = b.1 ⟨i, by positivity⟩ ∧
      a.1 ⟨i, by positivity⟩ = c.1 ⟨i, by positivity⟩ :=
    fun i hi ↦ not_not.mp (Nat.find_min hex hi)
  have hpair : ∀ u v w : {ε : {n : ℕ // (1 / (2 : ℝ) ^ (n + 1)) ≠ 0} → Bool //
      subsum (fun n ↦ 1 / (2 : ℝ) ^ (n + 1)) ε = t},
      (∀ i < k, u.1 ⟨i, by positivity⟩ = w.1 ⟨i, by positivity⟩) →
      (∀ i < k, v.1 ⟨i, by positivity⟩ = w.1 ⟨i, by positivity⟩) →
      u.1 ⟨k, by positivity⟩ = v.1 ⟨k, by positivity⟩ →
      u.1 ⟨k, by positivity⟩ ≠ w.1 ⟨k, by positivity⟩ → u = v := fun u v w huw hvw huv huw_k ↦ by
    ext ⟨n, _⟩; rcases lt_trichotomy n k with hlt | rfl | hgt
    · exact (huw n hlt).trans (hvw n hlt).symm
    · exact huv
    · exact (dyadicSeq_tail_const (u.2.trans w.2.symm) huw huw_k n hgt).trans
        (by rw [huv]; exact (dyadicSeq_tail_const (v.2.trans w.2.symm) hvw
          (huv ▸ huw_k) n hgt).symm)
  have hspec : ¬ (a.1 ⟨k, by positivity⟩ = b.1 ⟨k, by positivity⟩ ∧
      a.1 ⟨k, by positivity⟩ = c.1 ⟨k, by positivity⟩) := Nat.find_spec hex
  by_cases hab_k : a.1 ⟨k, by positivity⟩ = b.1 ⟨k, by positivity⟩
  · exact hab (hpair a b c (fun i hi ↦ (hagree i hi).2)
      (fun i hi ↦ (hagree i hi).1.symm.trans (hagree i hi).2) hab_k fun h ↦ hspec ⟨hab_k, h⟩)
  · by_cases hac_k : a.1 ⟨k, by positivity⟩ = c.1 ⟨k, by positivity⟩
    · exact hac (hpair a c b (fun i hi ↦ (hagree i hi).1)
        (fun i hi ↦ (hagree i hi).2.symm.trans (hagree i hi).1) hac_k hab_k)
    · have hbool : ∀ x₁ x₂ x₃ : Bool, x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ = x₃ := by decide
      exact hbc (hpair b c a (fun i hi ↦ (hagree i hi).1.symm)
        (fun i hi ↦ (hagree i hi).2.symm) (hbool _ _ _ hab_k hac_k) fun h ↦ hab_k h.symm)

private lemma cardinalRange_half_pow :
    cardinalRange (fun n : ℕ ↦ 1 / (2 : ℝ) ^ (n + 1)) = {1, 2} := by
  let d : ℕ → ℝ := fun n ↦ 1 / (2 : ℝ) ^ (n + 1)
  have hd_pos : ∀ n, 0 < d n := fun n ↦ by positivity
  have hd_ne : ∀ n, d n ≠ 0 := fun n ↦ (hd_pos n).ne'
  have hcard_le_2 : ∀ t : ℝ, cardinalFun d t ≤ 2 := fun t ↦ by
    let S := {ε : {n : ℕ // d n ≠ 0} → Bool // subsum d ε = t}
    rw [cardinalFun_def]; change #S ≤ 2
    by_cases hsub : ∀ a b : S, a = b
    · exact (Cardinal.mk_le_of_injective (f := fun _ : S ↦ (false : Bool))
        fun a b _ ↦ hsub a b).trans (by simp)
    · push Not at hsub; obtain ⟨a, b, hab⟩ := hsub; classical
      have hinj : Function.Injective (fun c : S ↦ decide (c = a)) := fun x y hxy ↦ by
        by_cases hxa : x = a <;> by_cases hya : y = a <;>
          first | exact hxa.trans hya.symm | (simp [hxa, hya] at hxy; done) |
          exact ((dyadicSeq_at_most_two a b x).resolve_left hab |>.resolve_left
            (Ne.symm hxa)).symm.trans ((dyadicSeq_at_most_two a b y).resolve_left
            hab |>.resolve_left (Ne.symm hya))
      exact (Cardinal.mk_le_of_injective hinj).trans (by simp)
  have h1_mem := one_mem_cardinalRange (fun n ↦ (hd_pos n).le) dyadicSeq_summable
  have h2_mem : (2 : Cardinal) ∈ cardinalRange d := by
    let ε₁ : {n : ℕ // d n ≠ 0} → Bool := fun i ↦ decide (i.1 = 0)
    let ε₂ : {n : ℕ // d n ≠ 0} → Bool := fun i ↦ decide (i.1 ≠ 0)
    have hε₁ : subsum d ε₁ = 1 / 2 := by
      rw [subsum_eq_tsum_of_ne_zero hd_ne]
      change ∑' n : ℕ, (if decide (n = 0) then d n else 0) = 1 / 2
      rw [tsum_eq_single 0 (fun b hb ↦ by simp [hb])]; simp [d]
    have hε₂ : subsum d ε₂ = 1 / 2 := by
      rw [subsum_eq_tsum_of_ne_zero hd_ne]
      have hs := summable_if_bool (fun n ↦ (hd_pos n).le) dyadicSeq_summable
        fun n ↦ decide (n ≠ 0)
      change ∑' n : ℕ, (if decide (n ≠ 0) then d n else 0) = 1 / 2
      rw [hs.tsum_eq_zero_add]
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [show (∑' n : ℕ, if decide (n + 1 ≠ 0) then d (n + 1) else 0) = tailSum d 0 from by
        rw [tailSum_def]; exact tsum_congr fun n ↦ by simp [add_comm], tailSum_dyadicSeq 0]
      norm_num
    have hinj : Function.Injective (fun b : Bool ↦ if b then (⟨ε₁, hε₁⟩ :
        {ε : {n : ℕ // d n ≠ 0} → Bool // subsum d ε = 1 / 2}) else ⟨ε₂, hε₂⟩) :=
      fun b₁ b₂ hb ↦ by
        have hne12 : ε₁ ≠ ε₂ := fun h ↦ by have := congrFun h ⟨0, hd_ne 0⟩; simp [ε₁, ε₂] at this
        cases b₁ <;> cases b₂ <;> simp_all
    have h2_le : (2 : Cardinal) ≤ cardinalFun d (1 / 2) :=
      (by simp : (2 : Cardinal) = #Bool).trans_le
        (cardinalFun_def d (1 / 2) ▸ Cardinal.mk_le_of_injective hinj)
    exact mem_cardinalRange_iff.mpr
      ⟨1 / 2, mem_achievementSet_iff.mpr ⟨ε₁, hε₁⟩, le_antisymm (hcard_le_2 (1 / 2)) h2_le⟩
  ext c; simp only [mem_cardinalRange_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨t, ht, hct⟩ ↦ ?_, ?_⟩
  · obtain ⟨n, hn1, hn2, hcn⟩ := cardinalFun_eq_nat_of_le dyadicSeq_summable ht (M := 2)
      (by simpa only [Nat.cast_ofNat] using hcard_le_2 t)
    change cardinalFun d t = (n : Cardinal) at hcn; rw [← hct, hcn]
    rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl <;> simp
  · rintro (rfl | rfl) <;> exact mem_cardinalRange_iff.mp (by assumption)

/-- An interval-filling sequence has cardinal range `{1, 2}` if and only if it is geometric
with ratio `1 / 2`. -/
theorem cardinalRange_eq_one_two_iff_geometric {x : ℕ → ℝ} (hx : IsIntervalFilling x) :
    cardinalRange x = {1, 2} ↔ ∃ c : ℝ, c ≠ 0 ∧ ∀ n, x n = c / (2 : ℝ) ^ (n + 1) := by
  have hxPA := (isIntervalFilling_iff.mp hx).1
  constructor
  · intro hrng
    have heq_tail : ∀ n, x n = tailSum x n := fun n ↦ by
      refine le_antisymm ((isIntervalFilling_iff_le_tailSum.mp hx).2 n) ?_
      by_contra hlt
      obtain ⟨c, hc_mem, hc3⟩ := exists_ge_three_of_lt_tailSum hx (lt_of_not_ge hlt)
      rw [hrng] at hc_mem; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc_mem
      rcases hc_mem with rfl | rfl <;> norm_num at hc3
    have hstep : ∀ n, x (n + 1) = x n / 2 := fun n ↦ by
      have h1 := heq_tail n; have h2 := heq_tail (n + 1)
      have h3 := tailSum_eq_x_add_tailSum hxPA.summable n; linarith
    refine ⟨2 * x 0, by linarith [hxPA.pos 0], fun n ↦ ?_⟩
    induction n with | zero => simp | succ n ih => rw [hstep n, ih, pow_succ]; ring
  · rintro ⟨c, hc, hxn⟩
    have heq : x = fun n ↦ c * (1 / (2 : ℝ) ^ (n + 1)) := by ext n; rw [hxn n]; ring
    rw [heq, cardinalRange_smul hc, cardinalRange_half_pow]

end Papers.arxiv_2508_13016
