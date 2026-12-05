module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raju Kumar Gupta, Sourav Sarkar, Samir
   Shukla, "On the Vietoris-Rips Complexes of Integer Lattices", arXiv:2511.04238 (v1),
   https://arxiv.org/abs/2511.04238v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04238.StepLink

import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.BigOperators

/-!
# Maximal Simplices of $\mathcal{VR}(\mathbb{Z}^n; 2)$

Distance-two classification, shift-pair metric identities, and the characterization of maximal
simplices of $\mathcal{VR}(\mathbb{Z}^n; 2)$ (Lemma 4.1) for `arXiv:2511.04238 (v1)` (*On the
Vietoris-Rips Complexes of Integer Lattices*), proved under standard Lean axioms.

## Main declarations
- Distance-two classification and metric identities:
  `eq_shiftStep_two_or_shiftPair_of_intL1Dist_eq_two`, `intL1Dist_shiftOne_shiftStep_two`,
  `intL1Dist_shiftPair_shiftStep_two`, `intL1Dist_shiftOne_shiftPair_of_ne`,
  `intL1Dist_shiftPair_shiftPair_of_ne`.
- Maximal simplices of `intRipsComplex n 2`:
  `isMaximal_pairSquare_intRipsComplex_two`, `maximal_simplex_intRipsComplex_two`.

## Source correspondence
- `Rips_Complexes_of_Integer_Lattices.tex` (`arXiv:2511.04238v1`):
  Lemma 4.1 (`\label{thm:maximal2}`, L1120–1197).
-/

public section

namespace Papers.arxiv_2511_04238

open Set Combinatorics.Grid SimpleGraph

/-! ### 1. Distance-Two Classification and Metric Identities -/

private lemma natAbs_signVal_sub_of_fst_eq {n : ℕ} {u v : SignedCoord n} (h : u.1 = v.1) :
    (SignedCoord.signVal u - SignedCoord.signVal v).natAbs = if u = v then 0 else 2 := by
  rcases u with ⟨i, b₁⟩; rcases v with ⟨j, b₂⟩; dsimp only at h; subst h
  cases b₁ <;> cases b₂ <;> simp

private lemma natAbs_signVal_sub_two_mul_of_fst_eq {n : ℕ} {u v : SignedCoord n}
    (h : u.1 = v.1) :
    (SignedCoord.signVal u - 2 * SignedCoord.signVal v).natAbs = if u = v then 1 else 3 := by
  rcases u with ⟨i, b₁⟩; rcases v with ⟨j, b₂⟩; dsimp only at h; subst h
  cases b₁ <;> cases b₂ <;> simp

private lemma sum_natAbs_eq_pair {n : ℕ} {f : Fin n → ℤ} {i j : Fin n} (hij : i ≠ j)
    (hf : ∀ k : Fin n, k ≠ i → k ≠ j → f k = 0) :
    ∑ k : Fin n, (f k).natAbs = (f i).natAbs + (f j).natAbs := by
  rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin n))) fun k _ hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [hf k hk.1 hk.2], Finset.sum_pair hij]

private lemma sum_natAbs_eq_triple {n : ℕ} {f : Fin n → ℤ} {i j l : Fin n}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hf : ∀ k : Fin n, k ≠ i → k ≠ j → k ≠ l → f k = 0) :
    ∑ k : Fin n, (f k).natAbs = (f i).natAbs + (f j).natAbs + (f l).natAbs := by
  have hi : i ∉ ({j, l} : Finset (Fin n)) := by simp [hij, hil]
  rw [← Finset.sum_subset (Finset.subset_univ ({i, j, l} : Finset (Fin n))) fun k _ hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [hf k hk.1 hk.2.1 hk.2.2], Finset.sum_insert hi, Finset.sum_pair hjl, add_assoc]

/-- Any point at $\ell_1$-distance `2` from `x` is either a `±2` single-axis step `shiftStep` or
a two-axis unit shift `shiftPair x u v` with `u.1 ≠ v.1`. -/
theorem eq_shiftStep_two_or_shiftPair_of_intL1Dist_eq_two {n : ℕ} {x y : Fin n → ℤ}
    (h : intL1Dist x y = 2) :
    (∃ i : Fin n, y = shiftStep x i 2 ∨ y = shiftStep x i (-2)) ∨
      (∃ u v : SignedCoord n, u.1 ≠ v.1 ∧ y = shiftPair x u v) := by
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ x i ≠ y i
  have hsumS : ∑ i ∈ S, (x i - y i).natAbs = 2 := by
    rw [intL1Dist_def, intL1Norm_def] at h; rw [← h, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hxy : x i = y i <;> simp [hxy]
  have hposS : ∀ i ∈ S, 1 ≤ (x i - y i).natAbs := fun i hi ↦
    Int.natAbs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hi).2)
  have hcard_le : S.card ≤ 2 := by
    calc S.card = ∑ _i ∈ S, 1 := by simp
      _ ≤ ∑ i ∈ S, (x i - y i).natAbs := Finset.sum_le_sum hposS
      _ = 2 := hsumS
  have hcard_pos : 1 ≤ S.card := Finset.card_pos.mpr <|
    Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ by simp [h0] at hsumS
  rcases (show S.card = 1 ∨ S.card = 2 by omega) with h1 | h2
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    rw [hi, Finset.sum_singleton] at hsumS
    have hrest : ∀ j : Fin n, j ≠ i → y j = x j := fun j hj ↦ by
      by_contra hne
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Ne.symm hne⟩
      rw [hi, Finset.mem_singleton] at hjS; exact hj hjS
    refine Or.inl ⟨i, ?_⟩
    rcases (show y i = x i + 2 ∨ y i = x i - 2 by omega) with hp | hn
    · exact Or.inl (funext fun j ↦ by by_cases hj : j = i <;> simp [hj, hp, hrest])
    · exact Or.inr (funext fun j ↦ by by_cases hj : j = i <;> simp [hj, hn, hrest]; omega)
  · obtain ⟨i, j, hij, hS⟩ := Finset.card_eq_two.mp h2
    have h1 : (x i - y i).natAbs = 1 ∧ (x j - y j).natAbs = 1 := by
      have := hposS i (hS ▸ Finset.mem_insert_self i {j})
      have := hposS j (hS ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
      rw [hS, Finset.sum_pair hij] at hsumS; omega
    have hrest : ∀ k : Fin n, k ≠ i → k ≠ j → y k = x k := fun k hki hkj ↦ by
      by_contra hne
      have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, Ne.symm hne⟩
      rw [hS, Finset.mem_insert, Finset.mem_singleton] at hkS; exact hkS.elim hki hkj
    let u : SignedCoord n := (i, decide (x i < y i))
    let v : SignedCoord n := (j, decide (x j < y j))
    refine Or.inr ⟨u, v, hij, funext fun k ↦ ?_⟩
    rw [shiftPair_apply_of_ne x hij k]
    by_cases hki : k = i
    · subst hki
      have hsign : SignedCoord.signVal u = y k - x k := by
        rw [SignedCoord.signVal_def]; dsimp only [u]; split_ifs <;> simp_all <;> omega
      simp [u, hsign]
    · by_cases hkj : k = j
      · subst hkj
        have hsign : SignedCoord.signVal v = y k - x k := by
          rw [SignedCoord.signVal_def]; dsimp only [v]; split_ifs <;> simp_all <;> omega
        simp [u, v, hki, hsign]
      · simp [u, v, hki, hkj, hrest k hki hkj]

private lemma eq_shiftStep_signed_or_shiftPair_of_intL1Dist_eq_two {n : ℕ} {x y : Fin n → ℤ}
    (h : intL1Dist x y = 2) :
    (∃ l : SignedCoord n, y = shiftStep x l.1 (2 * SignedCoord.signVal l)) ∨
      (∃ u v : SignedCoord n, u.1 ≠ v.1 ∧ y = shiftPair x u v) := by
  rcases eq_shiftStep_two_or_shiftPair_of_intL1Dist_eq_two h with ⟨i, hi | hi⟩ | hpair
  · exact Or.inl ⟨(i, true), by simpa using hi⟩
  · exact Or.inl ⟨(i, false), by simpa using hi⟩
  · exact Or.inr hpair

/-- Exact $\ell_1$-distance between `shiftOne x u` and `shiftStep x v.1 (2 * v.signVal)`. -/
theorem intL1Dist_shiftOne_shiftStep_two {n : ℕ} (x : Fin n → ℤ) (u v : SignedCoord n) :
    intL1Dist (shiftOne x u) (shiftStep x v.1 (2 * SignedCoord.signVal v)) =
      if u = v then 1 else 3 := by
  rw [shiftOne_eq_add_intAxisPoint, shiftStep_eq_add_intAxisPoint, intL1Dist_add_left,
    intL1Dist_def, intL1Norm_def]
  simp only [Pi.sub_apply]
  by_cases huv : u.1 = v.1
  · rw [Finset.sum_eq_single u.1 (fun k _ hk ↦ by simp [← huv, hk])
      fun hu ↦ (hu (Finset.mem_univ _)).elim]
    simp [huv, natAbs_signVal_sub_two_mul_of_fst_eq huv]
  · have hne : u ≠ v := fun h ↦ huv (congrArg Prod.fst h)
    rw [sum_natAbs_eq_pair huv fun k hku hkv ↦ by simp [hku, hkv]]
    simp [hne, huv, Ne.symm huv, Int.natAbs_mul]

/-- Exact $\ell_1$-distance between `shiftPair x u w` (`u.1 ≠ w.1`) and
`shiftStep x v.1 (2 * v.signVal)`. -/
theorem intL1Dist_shiftPair_shiftStep_two {n : ℕ} (x : Fin n → ℤ) {u w : SignedCoord n}
    (huw : u.1 ≠ w.1) (v : SignedCoord n) :
    intL1Dist (shiftPair x u w) (shiftStep x v.1 (2 * SignedCoord.signVal v)) =
      if v = u ∨ v = w then 2 else 4 := by
  have hcase : ∀ {a b : SignedCoord n}, a.1 ≠ b.1 → v.1 = a.1 →
      intL1Dist (shiftPair x a b) (shiftStep x v.1 (2 * SignedCoord.signVal v)) =
        if v = a ∨ v = b then 2 else 4 := fun {a b} hab hva ↦ by
    have hvb : v ≠ b := fun h ↦ hab (hva.symm.trans (congrArg Prod.fst h))
    rw [shiftPair_eq_add_intAxisPoint, shiftStep_eq_add_intAxisPoint, add_assoc,
      intL1Dist_add_left, intL1Dist_def, intL1Norm_def]
    simp only [Pi.sub_apply, Pi.add_apply]
    rw [sum_natAbs_eq_pair hab fun k hka hkb ↦ by simp [hka, hkb, hva]]
    simp only [intAxisPoint_apply, ↓reduceIte, hab, hab.symm, hva, add_zero, zero_add, sub_zero,
      SignedCoord.natAbs_signVal, natAbs_signVal_sub_two_mul_of_fst_eq hva.symm, hvb, or_false]
    by_cases h : v = a
    · simp [h]
    · simp [h, Ne.symm h]
  by_cases hvu : v.1 = u.1
  · exact hcase huw hvu
  · by_cases hvw : v.1 = w.1
    · rw [shiftPair_comm, show (if v = u ∨ v = w then 2 else 4) = if v = w ∨ v = u then 2 else 4
        by split_ifs <;> simp_all]
      exact hcase huw.symm hvw
    · have hne : ¬ (v = u ∨ v = w) :=
        fun h ↦ h.elim (fun h1 ↦ hvu (congrArg Prod.fst h1)) fun h2 ↦ hvw (congrArg Prod.fst h2)
      rw [shiftPair_eq_add_intAxisPoint, shiftStep_eq_add_intAxisPoint, add_assoc,
        intL1Dist_add_left, intL1Dist_def, intL1Norm_def]
      simp only [Pi.sub_apply, Pi.add_apply]
      rw [sum_natAbs_eq_triple huw (Ne.symm hvu) (Ne.symm hvw) fun k hku hkw hkv ↦ by
        simp [hku, hkw, hkv]]
      simp [hne, huw, huw.symm, hvu, Ne.symm hvu, hvw, Ne.symm hvw, Int.natAbs_mul]

/-- Exact $\ell_1$-distance between `shiftOne x a` and `shiftPair x b c` for `b.1 ≠ c.1`. -/
theorem intL1Dist_shiftOne_shiftPair_of_ne {n : ℕ} (x : Fin n → ℤ) {a b c : SignedCoord n}
    (hbc : b.1 ≠ c.1) :
    intL1Dist (shiftOne x a) (shiftPair x b c) = if a = b ∨ a = c then 1 else 3 := by
  have hcase : ∀ {p q : SignedCoord n}, p.1 ≠ q.1 → a.1 = p.1 →
      intL1Dist (shiftOne x a) (shiftPair x p q) = if a = p ∨ a = q then 1 else 3 :=
    fun {p q} hpq hap ↦ by
      have haq : a ≠ q := fun h ↦ hpq (hap.symm.trans (congrArg Prod.fst h))
      rw [shiftOne_eq_add_intAxisPoint, shiftPair_eq_add_intAxisPoint, add_assoc,
        intL1Dist_add_left, intL1Dist_def, intL1Norm_def]
      simp only [Pi.sub_apply, Pi.add_apply]
      rw [sum_natAbs_eq_pair hpq fun k hkp hkq ↦ by simp [hkp, hkq, hap]]
      simp only [intAxisPoint_apply, ↓reduceIte, hpq, hpq.symm, hap, add_zero, zero_add,
        zero_sub, Int.natAbs_neg, SignedCoord.natAbs_signVal,
        natAbs_signVal_sub_of_fst_eq hap, haq, or_false]
      by_cases h : a = p <;> simp [h]
  by_cases hab1 : a.1 = b.1
  · exact hcase hbc hab1
  · by_cases hac1 : a.1 = c.1
    · rw [shiftPair_comm, show (if a = b ∨ a = c then 1 else 3) =
        if a = c ∨ a = b then 1 else 3 by split_ifs <;> simp_all]
      exact hcase hbc.symm hac1
    · have hne : ¬ (a = b ∨ a = c) :=
        fun h ↦ h.elim (fun h1 ↦ hab1 (congrArg Prod.fst h1)) fun h2 ↦ hac1 (congrArg Prod.fst h2)
      rw [shiftOne_eq_add_intAxisPoint, shiftPair_eq_add_intAxisPoint, add_assoc,
        intL1Dist_add_left, intL1Dist_def, intL1Norm_def]
      simp only [Pi.sub_apply, Pi.add_apply]
      rw [sum_natAbs_eq_triple hbc (Ne.symm hab1) (Ne.symm hac1) fun k hkb hkc hka ↦ by
        simp [hkb, hkc, hka]]
      simp [hne, hbc, hbc.symm, hab1, Ne.symm hab1, hac1, Ne.symm hac1]

private lemma intL1Dist_shiftStep_two_shiftStep_two {n : ℕ} (x : Fin n → ℤ)
    (u v : SignedCoord n) :
    intL1Dist (shiftStep x u.1 (2 * SignedCoord.signVal u))
      (shiftStep x v.1 (2 * SignedCoord.signVal v)) = if u = v then 0 else 4 := by
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ↓reduceIte]
    rw [shiftStep_eq_add_intAxisPoint, shiftStep_eq_add_intAxisPoint, intL1Dist_add_left,
      intL1Dist_def, intL1Norm_def]
    simp only [Pi.sub_apply]
    by_cases h1 : u.1 = v.1
    · rcases (SignedCoord.eq_or_eq_neg_of_fst_eq h1).resolve_left huv with rfl
      rw [Finset.sum_eq_single v.1 (fun k _ hk ↦ by simp [hk, SignedCoord.neg_def])
        fun hv ↦ (hv (Finset.mem_univ _)).elim, SignedCoord.signVal_neg]
      simp only [intAxisPoint_apply, SignedCoord.neg_def, ↓reduceIte]
      rw [show 2 * -SignedCoord.signVal v - 2 * SignedCoord.signVal v =
        -(4 * SignedCoord.signVal v) by ring, Int.natAbs_neg, Int.natAbs_mul,
        SignedCoord.natAbs_signVal]
      norm_num
    · rw [sum_natAbs_eq_pair h1 fun k hku hkv ↦ by simp [hku, hkv]]
      simp [h1, Ne.symm h1, Int.natAbs_mul]

/-- Disjoint two-axis shifts `shiftPair x a b` and `shiftPair x c d` have distance `4`. -/
theorem intL1Dist_shiftPair_shiftPair_of_ne {n : ℕ} (x : Fin n → ℤ) {a b c d : SignedCoord n}
    (hab : a.1 ≠ b.1) (hcd : c.1 ≠ d.1) (hdisj : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) :
    intL1Dist (shiftPair x a b) (shiftPair x c d) = 4 := by
  rw [shiftPair_eq_add_intAxisPoint, shiftPair_eq_add_intAxisPoint, add_assoc, add_assoc,
    intL1Dist_add_left, intL1Dist_def, intL1Norm_def]
  simp only [Pi.sub_apply, Pi.add_apply]
  let p : Fin n → ℤ := fun k ↦
    intAxisPoint n a.1 (SignedCoord.signVal a) k + intAxisPoint n b.1 (SignedCoord.signVal b) k
  let q : Fin n → ℤ := fun k ↦
    intAxisPoint n c.1 (SignedCoord.signVal c) k + intAxisPoint n d.1 (SignedCoord.signVal d) k
  have hpick : ∀ (k : Fin n) {u v : SignedCoord n}, u.1 ≠ v.1 →
      intAxisPoint n u.1 (SignedCoord.signVal u) k +
        intAxisPoint n v.1 (SignedCoord.signVal v) k ≠ 0 →
      ∃ s : SignedCoord n, (s = u ∨ s = v) ∧ k = s.1 ∧
        intAxisPoint n u.1 (SignedCoord.signVal u) k +
          intAxisPoint n v.1 (SignedCoord.signVal v) k = SignedCoord.signVal s := by
    intro k u v huv hnz
    by_cases hku : k = u.1
    · exact ⟨u, Or.inl rfl, hku, by subst hku; simp [huv]⟩
    · by_cases hkv : k = v.1
      · exact ⟨v, Or.inr rfl, hkv, by subst hkv; simp [huv.symm]⟩
      · exact absurd (by simp [hku, hkv]) hnz
  have hterm : ∀ k : Fin n, (p k - q k).natAbs = (p k).natAbs + (q k).natAbs := fun k ↦ by
    by_cases hpz : p k = 0
    · simp [hpz]
    · by_cases hqz : q k = 0
      · simp [hqz]
      · obtain ⟨u, hu, hku, hpu⟩ := hpick k hab hpz
        obtain ⟨v, hv, hkv, hqv⟩ := hpick k hcd hqz
        have huv_ne : u ≠ v := by rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> tauto
        change (p k - q k).natAbs = (p k).natAbs + (q k).natAbs
        dsimp only [p, q] at hpu hqv ⊢
        rw [hpu, hqv, natAbs_signVal_sub_of_fst_eq (hku.symm.trans hkv)]
        simp [huv_ne]
  have hnorm_p : ∑ k : Fin n, (p k).natAbs = 2 := by
    have hp : (∑ k : Fin n, (p k).natAbs) = intL1Dist x (shiftPair x a b) := by
      rw [shiftPair_eq_add_intAxisPoint, add_assoc, intL1Dist_def, sub_add_cancel_left,
        intL1Norm_neg, intL1Norm_def]; rfl
    rw [hp, intL1Dist_self_shiftPair_of_ne x hab]
  have hnorm_q : ∑ k : Fin n, (q k).natAbs = 2 := by
    have hq : (∑ k : Fin n, (q k).natAbs) = intL1Dist x (shiftPair x c d) := by
      rw [shiftPair_eq_add_intAxisPoint, add_assoc, intL1Dist_def, sub_add_cancel_left,
        intL1Norm_neg, intL1Norm_def]; rfl
    rw [hq, intL1Dist_self_shiftPair_of_ne x hcd]
  change ∑ k : Fin n, (p k - q k).natAbs = 4
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, hnorm_p, hnorm_q]

private lemma mem_pair_of_intL1Dist_shiftPair_le_two {n : ℕ} (x : Fin n → ℤ)
    {a b c d : SignedCoord n} (hab : a.1 ≠ b.1) (hcd : c.1 ≠ d.1)
    (h : intL1Dist (shiftPair x a b) (shiftPair x c d) ≤ 2) :
    a = c ∨ a = d ∨ b = c ∨ b = d := by
  by_contra hnot
  have h4 := intL1Dist_shiftPair_shiftPair_of_ne x hab hcd (by tauto)
  omega

/-! ### 2. Maximal Simplices of $\mathcal{VR}(\mathbb{Z}^n; 2)$ -/

private lemma exists_dist_ge_three_of_notMem_maximal_intRips {n : ℕ} {τ : Finset (Fin n → ℤ)}
    (hτ : Maximal (· ∈ (intRipsComplex n 2).faces) τ) {z : Fin n → ℤ} (hz : z ∉ τ) :
    ∃ v ∈ τ, 3 ≤ intL1Dist v z := by
  by_contra hall; push Not at hall
  have hmem : insert z τ ∈ (intRipsComplex n 2).faces := by
    refine mem_intRipsComplex_iff.mpr ⟨Finset.insert_nonempty z τ, fun a ha b hb ↦ ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | haτ <;>
      rcases Finset.mem_insert.mp hb with rfl | hbτ
    · simp
    · rw [intL1Dist_comm]; exact Nat.lt_succ_iff.mp (hall b hbτ)
    · exact Nat.lt_succ_iff.mp (hall a haτ)
    · exact (mem_intRipsComplex_iff.mp hτ.1).2 a haτ b hbτ
  exact hz (hτ.2 hmem (Finset.subset_insert z τ) (Finset.mem_insert_self z τ))

private lemma eq_closedGridNbhd_of_card_openGridNbhd_inter_eq_one {n : ℕ} (hn : 2 ≤ n)
    {τ : Finset (Fin n → ℤ)} (hτ : Maximal (· ∈ (intRipsComplex n 2).faces) τ)
    {x y : Fin n → ℤ} (hy : y ∈ τ) (hcard : (openGridNbhd y ∩ τ).card = 1)
    (hxy : x ∈ openGridNbhd y ∩ τ) : τ = closedGridNbhd x := by
  have hxτ : x ∈ τ := (Finset.mem_inter.mp hxy).2
  have hyx_nbhd : y ∈ openGridNbhd x := mem_openGridNbhd_iff.mpr <| by
    rw [intL1Dist_comm]; exact mem_openGridNbhd_iff.mp (Finset.mem_inter.mp hxy).1
  obtain ⟨l, _, hyl⟩ := Finset.mem_image.mp (openGridNbhd_eq_image_shiftOne x ▸ hyx_nbhd)
  have hyl' : y = shiftOne x l := hyl.symm
  have huniq : ∀ z ∈ τ, intL1Dist y z = 1 → z = x := fun z hzτ hdz ↦
    Finset.card_le_one.mp hcard.le _ (Finset.mem_inter.mpr ⟨mem_openGridNbhd_iff.mpr hdz, hzτ⟩)
      _ hxy
  have hsub : closedGridNbhd x ⊆ τ := by
    intro z hz
    rcases mem_closedGridNbhd_iff_eq_or_exists_shiftOne.mp hz with rfl | ⟨s, rfl⟩
    · exact hxτ
    · by_contra hz_not
      obtain ⟨v, hvτ, hv_dist⟩ := exists_dist_ge_three_of_notMem_maximal_intRips hτ hz_not
      have hxv : intL1Dist x v ≤ 2 := (mem_intRipsComplex_iff.mp hτ.1).2 x hxτ v hvτ
      have hyv : intL1Dist y v ≤ 2 := (mem_intRipsComplex_iff.mp hτ.1).2 y hy v hvτ
      rcases (show intL1Dist x v = 0 ∨ intL1Dist x v = 1 ∨ intL1Dist x v = 2 by omega) with
        h0 | h1 | h2
      · rw [intL1Dist_eq_zero_iff] at h0; subst h0; simp at hv_dist
      · obtain ⟨t, _, hvt⟩ := Finset.mem_image.mp
          (openGridNbhd_eq_image_shiftOne x ▸ mem_openGridNbhd_iff.mpr h1)
        rw [← hvt, intL1Dist_shiftOne_shiftOne] at hv_dist; split_ifs at hv_dist <;> omega
      · have hne1 : intL1Dist y v ≠ 1 := fun h1 ↦ by
          have := huniq v hvτ h1; subst this; simp at h2
        rcases eq_shiftStep_signed_or_shiftPair_of_intL1Dist_eq_two h2 with
          ⟨w, hw⟩ | ⟨a, b, hab, hw⟩
        · rw [hyl', hw, intL1Dist_shiftOne_shiftStep_two] at hyv hne1
          split_ifs at hyv hne1 <;> omega
        · rw [hyl', hw, intL1Dist_shiftOne_shiftPair_of_ne x hab] at hyv hne1
          split_ifs at hyv hne1 <;> omega
  refine Finset.Subset.antisymm (fun w hwτ ↦ ?_) hsub
  by_contra hw_not
  have hxw : intL1Dist x w ≤ 2 := (mem_intRipsComplex_iff.mp hτ.1).2 x hxτ w hwτ
  have hxwn : ¬ intL1Dist x w ≤ 1 := fun hle ↦ hw_not (mem_closedGridNbhd_iff.mpr hle)
  rcases eq_shiftStep_signed_or_shiftPair_of_intL1Dist_eq_two (by omega : intL1Dist x w = 2) with
    ⟨v, hwv⟩ | ⟨p, q, hpq, hwpq⟩
  · have ⟨k, hk⟩ : ∃ k : Fin n, k ≠ v.1 :=
      ⟨⟨if v.1.1 = 0 then 1 else 0, by split_ifs <;> omega⟩, fun h ↦ by
        simp only [Fin.ext_iff] at h; split_ifs at h <;> omega⟩
    have hβτ : shiftOne x (k, true) ∈ τ := hsub (mem_closedGridNbhd_iff.mpr (by simp))
    have hd := (mem_intRipsComplex_iff.mp hτ.1).2 _ hβτ w hwτ
    have hne : (k, true) ≠ v := fun h ↦ hk (congrArg Prod.fst h)
    rw [hwv, intL1Dist_shiftOne_shiftStep_two] at hd; simp only [hne, ↓reduceIte] at hd; omega
  · have hατ : shiftOne x (SignedCoord.neg p) ∈ τ := hsub (mem_closedGridNbhd_iff.mpr (by simp))
    have hd := (mem_intRipsComplex_iff.mp hτ.1).2 _ hατ w hwτ
    have hne1 : SignedCoord.neg p ≠ p := by rcases p with ⟨i, b⟩; cases b <;> simp
    have hne2 : SignedCoord.neg p ≠ q := fun h ↦ hpq (by
      have h1 := congrArg Prod.fst h; rwa [SignedCoord.neg_def] at h1)
    rw [hwpq, intL1Dist_shiftOne_shiftPair_of_ne x hpq] at hd
    simp only [hne1, hne2, or_self, ↓reduceIte] at hd; omega

private lemma mem_pairSquare_of_forall_dist_le_two {n : ℕ} (x : Fin n → ℤ)
    {u v : SignedCoord n} (huv : u.1 ≠ v.1) {z : Fin n → ℤ}
    (hz : ∀ w ∈ ({x, shiftOne x u, shiftOne x v, shiftPair x u v} : Finset (Fin n → ℤ)),
      intL1Dist z w ≤ 2) :
    z ∈ ({x, shiftOne x u, shiftOne x v, shiftPair x u v} : Finset (Fin n → ℤ)) := by
  have hd : ∀ w ∈ ({x, shiftOne x u, shiftOne x v, shiftPair x u v} : Finset (Fin n → ℤ)),
      intL1Dist w z ≤ 2 := fun w hw ↦ by rw [intL1Dist_comm]; exact hz w hw
  have hdx := hd x (by simp); have hdu := hd (shiftOne x u) (by simp)
  have hdv := hd (shiftOne x v) (by simp); have hduv := hd (shiftPair x u v) (by simp)
  rcases (show intL1Dist x z = 0 ∨ intL1Dist x z = 1 ∨ intL1Dist x z = 2 by omega) with
    h0 | h1 | h2
  · rw [intL1Dist_eq_zero_iff] at h0; subst h0; exact Finset.mem_insert_self _ _
  · obtain ⟨t, _, hzt⟩ := Finset.mem_image.mp
      (openGridNbhd_eq_image_shiftOne x ▸ mem_openGridNbhd_iff.mpr h1)
    rw [← hzt, intL1Dist_comm, intL1Dist_shiftOne_shiftPair_of_ne x huv] at hduv
    split_ifs at hduv with ht
    · rcases ht with rfl | rfl <;> rw [← hzt] <;> simp
    · omega
  · have hunev : u ≠ v := fun h ↦ huv (congrArg Prod.fst h)
    rcases eq_shiftStep_signed_or_shiftPair_of_intL1Dist_eq_two h2 with ⟨l, hzl⟩ | ⟨p, q, hpq, hzpq⟩
    · by_cases hlu : l = u
      · have hlv : l ≠ v := fun h ↦ hunev (hlu.symm.trans h)
        rw [hzl, intL1Dist_shiftOne_shiftStep_two] at hdv
        simp only [hlv.symm, ↓reduceIte] at hdv; omega
      · rw [hzl, intL1Dist_shiftOne_shiftStep_two] at hdu
        simp only [Ne.symm hlu, ↓reduceIte] at hdu; omega
    · rw [hzpq] at hdu hdv ⊢
      have hu_mem : u = p ∨ u = q := by
        rw [intL1Dist_shiftOne_shiftPair_of_ne x hpq] at hdu
        split_ifs at hdu with h <;> [exact h; omega]
      have hv_mem : v = p ∨ v = q := by
        rw [intL1Dist_shiftOne_shiftPair_of_ne x hpq] at hdv
        split_ifs at hdv with h <;> [exact h; omega]
      rcases hu_mem with rfl | rfl <;> rcases hv_mem with hv' | hv'
      · exact absurd hv'.symm hunev
      · subst hv'; simp
      · subst hv'; simp [shiftPair_comm]
      · exact absurd hv'.symm hunev

/-- Any square `{x, shiftOne x u, shiftOne x v, shiftPair x u v}` with `u.1 ≠ v.1` is a maximal
simplex of `intRipsComplex n 2`. -/
theorem isMaximal_pairSquare_intRipsComplex_two {n : ℕ} (x : Fin n → ℤ) {u v : SignedCoord n}
    (huv : u.1 ≠ v.1) :
    Maximal (· ∈ (intRipsComplex n 2).faces)
      ({x, shiftOne x u, shiftOne x v, shiftPair x u v} : Finset (Fin n → ℤ)) := by
  let S : Finset (Fin n → ℤ) := {x, shiftOne x u, shiftOne x v, shiftPair x u v}
  have hS_mem : S ∈ (intRipsComplex n 2).faces := by
    refine mem_intRipsComplex_iff.mpr ⟨Finset.insert_nonempty _ _, fun a ha b hb ↦ ?_⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      first
      | simp
      | rw [intL1Dist_self_shiftPair_of_ne _ huv]
      | rw [intL1Dist_comm, intL1Dist_self_shiftPair_of_ne _ huv]
      | (rw [intL1Dist_shiftOne_shiftOne]; split_ifs <;> decide)
      | (rw [intL1Dist_comm, intL1Dist_shiftOne_shiftPair]; decide)
      | (rw [shiftPair_comm, intL1Dist_shiftOne_shiftPair]; decide)
      | (rw [intL1Dist_comm, shiftPair_comm, intL1Dist_shiftOne_shiftPair]; decide)
  exact ⟨hS_mem, fun τ hτ hSτ z hzτ ↦
    mem_pairSquare_of_forall_dist_le_two x huv fun w hw ↦
      (mem_intRipsComplex_iff.mp hτ).2 z hzτ w (hSτ hw)⟩

private lemma not_shiftStep_two_mem_of_disjoint_openGridNbhd {n : ℕ} {τ : Finset (Fin n → ℤ)}
    (hτ : Maximal (· ∈ (intRipsComplex n 2).faces) τ)
    (hdisj : ∀ z ∈ τ, Disjoint (openGridNbhd z) τ)
    {a : Fin n → ℤ} (ha : a ∈ τ) (l : SignedCoord n) :
    shiftStep a l.1 (2 * SignedCoord.signVal l) ∉ τ := by
  intro hb
  let b := shiftStep a l.1 (2 * SignedCoord.signVal l)
  have hc_not : shiftOne a l ∉ τ :=
    Finset.disjoint_left.mp (hdisj a ha) (mem_openGridNbhd_iff.mpr (by simp))
  obtain ⟨z, hzτ, hzc⟩ := exists_dist_ge_three_of_notMem_maximal_intRips hτ hc_not
  have haz : intL1Dist a z ≤ 2 := (mem_intRipsComplex_iff.mp hτ.1).2 a ha z hzτ
  have hbz : intL1Dist b z ≤ 2 := (mem_intRipsComplex_iff.mp hτ.1).2 b hb z hzτ
  have haz0 : intL1Dist a z ≠ 0 := fun h0 ↦ by simp [intL1Dist_eq_zero_iff.mp h0] at hzc
  have haz1 : intL1Dist a z ≠ 1 := fun h1 ↦
    Finset.disjoint_left.mp (hdisj a ha) (mem_openGridNbhd_iff.mpr h1) hzτ
  rcases eq_shiftStep_signed_or_shiftPair_of_intL1Dist_eq_two (by omega : intL1Dist a z = 2) with
    ⟨l', hzl'⟩ | ⟨p, q, hpq, hzpq⟩
  · rw [hzl', intL1Dist_shiftStep_two_shiftStep_two] at hbz
    split_ifs at hbz with hll'
    · rw [hzl', ← hll'] at hzc; change intL1Dist b (shiftOne a l) ≥ 3 at hzc
      rw [intL1Dist_comm, intL1Dist_shiftOne_shiftStep_two] at hzc
      simp only [↓reduceIte] at hzc; omega
    · omega
  · rw [hzpq, intL1Dist_comm, intL1Dist_shiftPair_shiftStep_two a hpq l] at hbz
    split_ifs at hbz with hlpq
    · rw [hzpq, intL1Dist_comm, intL1Dist_shiftOne_shiftPair_of_ne a hpq] at hzc
      simp only [hlpq, ↓reduceIte] at hzc; omega
    · omega

/-- Every maximal simplex of `intRipsComplex n 2` for `2 ≤ n` is either a closed unit neighborhood
`closedGridNbhd x`, a unit square `{x, shiftOne x u, shiftOne x v, shiftPair x u v}` (`u.1 ≠ v.1`),
or a regular tetrahedron `{x, shiftPair x u v, shiftPair x v w, shiftPair x u w}` (`u.1, v.1, w.1`
pairwise distinct). -/
theorem maximal_simplex_intRipsComplex_two {n : ℕ} (hn : 2 ≤ n) {τ : Finset (Fin n → ℤ)}
    (hτ : Maximal (· ∈ (intRipsComplex n 2).faces) τ) :
    (∃ x : Fin n → ℤ, τ = closedGridNbhd x) ∨
      (∃ (x : Fin n → ℤ) (u v : SignedCoord n),
        u.1 ≠ v.1 ∧ τ = {x, shiftOne x u, shiftOne x v, shiftPair x u v}) ∨
      (∃ (x : Fin n → ℤ) (u v w : SignedCoord n),
        u.1 ≠ v.1 ∧ v.1 ≠ w.1 ∧ u.1 ≠ w.1 ∧
        τ = {x, shiftPair x u v, shiftPair x v w, shiftPair x u w}) := by
  have hdist := (mem_intRipsComplex_iff.mp hτ.1).2
  by_cases hcase : ∃ y ∈ τ, (openGridNbhd y ∩ τ).Nonempty
  · obtain ⟨y, hyτ, hne⟩ := hcase
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Finset.card_pos.mpr hne)) with h1 | hge2
    · obtain ⟨x, hx⟩ := hne
      exact Or.inl ⟨x, eq_closedGridNbhd_of_card_openGridNbhd_inter_eq_one hn hτ hyτ h1.symm hx⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hge2
      rcases Finset.mem_inter.mp ha with ⟨ha_nbhd, haτ⟩
      rcases Finset.mem_inter.mp hb with ⟨hb_nbhd, hbτ⟩
      obtain ⟨u, _, hau⟩ := Finset.mem_image.mp (openGridNbhd_eq_image_shiftOne y ▸ ha_nbhd)
      obtain ⟨v, _, hbv⟩ := Finset.mem_image.mp (openGridNbhd_eq_image_shiftOne y ▸ hb_nbhd)
      subst hau hbv
      have huv_ne : u ≠ v := fun h ↦ hab (h ▸ rfl)
      have hy_inter : y ∈ openGridNbhd (shiftOne y u) ∩ τ :=
        Finset.mem_inter.mpr ⟨mem_openGridNbhd_iff.mpr (by simp), hyτ⟩
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨y, hy_inter⟩)) with
          h1 | hge2u
      · exact Or.inl ⟨y, eq_closedGridNbhd_of_card_openGridNbhd_inter_eq_one
          hn hτ haτ h1.symm hy_inter⟩
      · obtain ⟨w, hw, hwy⟩ := Finset.exists_mem_ne hge2u y
        rcases Finset.mem_inter.mp hw with ⟨hw_nbhd, hwτ⟩
        obtain ⟨k, _, hkw⟩ := Finset.mem_image.mp
          (openGridNbhd_eq_image_shiftOne (shiftOne y u) ▸ hw_nbhd)
        have hkw' : w = shiftPair y u k := by rw [shiftPair_def, hkw]
        have hkne_neg : k ≠ SignedCoord.neg u := fun h ↦ hwy (by rw [hkw', h, shiftPair_def]; simp)
        have hkne_u : k ≠ u := fun h ↦ by
          have hstep : w = shiftStep y u.1 (2 * SignedCoord.signVal u) := by
            rw [hkw', h]; ext j; rcases u with ⟨i, bu⟩
            by_cases hj : j = i <;> cases bu <;> simp [shiftPair_def, hj] <;> omega
          have hdv := hdist _ hbτ w hwτ
          rw [hstep, intL1Dist_shiftOne_shiftStep_two] at hdv
          simp only [huv_ne.symm, ↓reduceIte] at hdv; omega
        have huk1 : u.1 ≠ k.1 := fun h ↦
          (SignedCoord.eq_or_eq_neg_of_fst_eq h.symm).elim hkne_u hkne_neg
        have hdv := hdist _ hbτ w hwτ
        rw [hkw', intL1Dist_shiftOne_shiftPair_of_ne y huk1] at hdv
        have hvk : v = k := by split_ifs at hdv with h <;> [exact h.resolve_left huv_ne.symm; omega]
        subst hvk
        refine Or.inr (Or.inl ⟨y, u, v, huk1, Finset.Subset.antisymm (fun z hzτ ↦ ?_) ?_⟩)
        · refine mem_pairSquare_of_forall_dist_le_two y huk1 fun s hs ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl | rfl | rfl <;>
            [exact hdist z hzτ _ hyτ; exact hdist z hzτ _ haτ;
              exact hdist z hzτ _ hbτ; exact hdist z hzτ _ (hkw' ▸ hwτ)]
        · intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl | rfl | rfl <;>
            [exact hyτ; exact haτ; exact hbτ; exact hkw' ▸ hwτ]
  · push Not at hcase
    have hdisj : ∀ y ∈ τ, Disjoint (openGridNbhd y) τ := fun y hy ↦
      Finset.disjoint_iff_inter_eq_empty.mpr (hcase y hy)
    obtain ⟨y, hyτ⟩ := (mem_intRipsComplex_iff.mp hτ.1).1
    have hnot_step : ∀ l : SignedCoord n, shiftStep y l.1 (2 * SignedCoord.signVal l) ∉ τ :=
      not_shiftStep_two_mem_of_disjoint_openGridNbhd hτ hdisj hyτ
    have classify : ∀ {a : Fin n → ℤ}, a ∈ τ → a ≠ y →
        ∃ s t : SignedCoord n, s.1 ≠ t.1 ∧ a = shiftPair y s t := fun {a} haτ hay ↦ by
      have hle := hdist y hyτ a haτ
      have h0 : intL1Dist y a ≠ 0 := fun h ↦ hay (intL1Dist_eq_zero_iff.mp h).symm
      have h1 : intL1Dist y a ≠ 1 := fun h ↦
        Finset.disjoint_left.mp (hdisj y hyτ) (mem_openGridNbhd_iff.mpr h) haτ
      exact (eq_shiftStep_signed_or_shiftPair_of_intL1Dist_eq_two (by omega)).resolve_left
        fun ⟨l, hl⟩ ↦ hnot_step l (hl ▸ haτ)
    have pickPair : ∀ c : SignedCoord n, ∃ a b : SignedCoord n,
        a.1 ≠ b.1 ∧ c ≠ a ∧ c ≠ b ∧ shiftPair y a b ∈ τ := fun c ↦ by
      have hc_not : shiftOne y c ∉ τ :=
        Finset.disjoint_left.mp (hdisj y hyτ) (mem_openGridNbhd_iff.mpr (by simp))
      obtain ⟨r, hrτ, hrc⟩ := exists_dist_ge_three_of_notMem_maximal_intRips hτ hc_not
      have hry : r ≠ y := fun h ↦ by subst h; simp at hrc
      obtain ⟨a, b, hab, hr_eq⟩ := classify hrτ hry
      rw [hr_eq, intL1Dist_comm, intL1Dist_shiftOne_shiftPair_of_ne y hab] at hrc
      have hc_ab : c ≠ a ∧ c ≠ b := by split_ifs at hrc with h <;> [omega; exact not_or.mp h]
      exact ⟨a, b, hab, hc_ab.1, hc_ab.2, hr_eq ▸ hrτ⟩
    have hn0 : 0 < n := by omega
    obtain ⟨i₀, j₀, hij0, _, _, hvτ⟩ := pickPair (⟨0, hn0⟩, true)
    obtain ⟨k, l, hkl, hi₀k, hi₀l, hzτ⟩ := pickPair i₀
    obtain ⟨w, hjw, hw_ne, hz'τ⟩ :
        ∃ w : SignedCoord n, j₀.1 ≠ w.1 ∧ w ≠ i₀ ∧ shiftPair y j₀ w ∈ τ := by
      rcases mem_pair_of_intL1Dist_shiftPair_le_two y hij0 hkl (hdist _ hvτ _ hzτ) with
        rfl | rfl | rfl | rfl
      · exact absurd rfl hi₀k
      · exact absurd rfl hi₀l
      · exact ⟨l, hkl, hi₀l.symm, hzτ⟩
      · exact ⟨k, hkl.symm, hi₀k.symm, shiftPair_comm y k j₀ ▸ hzτ⟩
    obtain ⟨s, t, hst, hj₀s, hj₀t, hqτ⟩ := pickPair j₀
    have hq_i₀ : s = i₀ ∨ t = i₀ := by
      rcases mem_pair_of_intL1Dist_shiftPair_le_two y hij0 hst (hdist _ hvτ _ hqτ) with
        rfl | rfl | rfl | rfl <;> simp_all
    have hq_w : s = w ∨ t = w := by
      rcases mem_pair_of_intL1Dist_shiftPair_le_two y hjw hst (hdist _ hz'τ _ hqτ) with
        rfl | rfl | rfl | rfl <;> simp_all
    have hiw1 : i₀.1 ≠ w.1 ∧ shiftPair y i₀ w ∈ τ := by
      rcases hq_i₀ with hsi | hti <;> rcases hq_w with hsw | htw
      · exact absurd (hsi.symm.trans hsw) hw_ne.symm
      · rw [← hsi, ← htw]; exact ⟨hst, hqτ⟩
      · rw [← hti, ← hsw]; exact ⟨hst.symm, shiftPair_comm y s t ▸ hqτ⟩
      · exact absurd (hti.symm.trans htw) hw_ne.symm
    refine Or.inr (Or.inr
      ⟨y, i₀, j₀, w, hij0, hjw, hiw1.1, Finset.Subset.antisymm (fun r hrτ ↦ ?_) ?_⟩)
    · by_cases hry : r = y
      · subst hry; simp
      · obtain ⟨a, b, hab, hr_eq⟩ := classify hrτ hry
        subst hr_eq
        have h1 := mem_pair_of_intL1Dist_shiftPair_le_two y hij0 hab (hdist _ hvτ _ hrτ)
        have h2 := mem_pair_of_intL1Dist_shiftPair_le_two y hjw hab (hdist _ hz'τ _ hrτ)
        have h3 := mem_pair_of_intL1Dist_shiftPair_le_two y hiw1.1 hab (hdist _ hiw1.2 _ hrτ)
        have hij_ne : i₀ ≠ j₀ := fun h ↦ hij0 (congrArg Prod.fst h)
        have hjw_ne : j₀ ≠ w := fun h ↦ hjw (congrArg Prod.fst h)
        have hiw_ne : i₀ ≠ w := fun h ↦ hiw1.1 (congrArg Prod.fst h)
        have hasPair : ∀ {p q : SignedCoord n}, p ≠ q → (p = a ∨ p = b) → (q = a ∨ q = b) →
            shiftPair y a b = shiftPair y p q := fun {p q} hpq hp hq ↦ by
          rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp_all [shiftPair_comm]
        by_cases hi_ab : i₀ = a ∨ i₀ = b
        · by_cases hj_ab : j₀ = a ∨ j₀ = b
          · rw [hasPair hij_ne hi_ab hj_ab]; simp
          · have hw_ab : w = a ∨ w = b := (h2.resolve_left fun h ↦ hj_ab (Or.inl h)).resolve_left
              fun h ↦ hj_ab (Or.inr h)
            rw [hasPair hiw_ne hi_ab hw_ab]; simp
        · have hj_ab : j₀ = a ∨ j₀ = b := (h1.resolve_left fun h ↦ hi_ab (Or.inl h)).resolve_left
            fun h ↦ hi_ab (Or.inr h)
          have hw_ab : w = a ∨ w = b := (h3.resolve_left fun h ↦ hi_ab (Or.inl h)).resolve_left
            fun h ↦ hi_ab (Or.inr h)
          rw [hasPair hjw_ne hj_ab hw_ab]; simp
    · intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> [exact hyτ; exact hvτ; exact hz'τ; exact hiw1.2]

end Papers.arxiv_2511_04238
