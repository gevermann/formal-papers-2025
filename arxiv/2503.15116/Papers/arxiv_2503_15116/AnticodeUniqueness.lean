module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan Wang, Tuvi Etzion, Denis S. Krotov,
   Minjia Shi, "Maximum Size $t$-Intersecting Families and Anticodes", arXiv:2503.15116,
   https://arxiv.org/abs/2503.15116, DOI: https://doi.org/10.37236/14074. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15116.AsymptoticAnticodes

import PaperLib.Combinatorics.SetFamily.WilsonRigidity

/-!
# Asymptotic Uniqueness of Maximum-Size Constant-Weight Anticodes

This module formalizes the asymptotic uniqueness results (up to zero-preserving monomial code
equivalence `AreCodesEquiv`) for maximum-size constant-weight anticodes of even and odd diameter in
Section 2 of Xuan Wang, Tuvi Etzion, Denis S. Krotov, and Minjia Shi, *Maximum Size
$t$-Intersecting Families and Anticodes* (`arXiv:2503.15116`,
`main.tex`, lines 652–736), under standard Lean axioms:

1. **Uniqueness of the even-diameter anticode $\mathcal{A}'_q(t, k, n)$**:
   `anticodeA'_unique_maximum_of_gt`, `areCodesEquiv_of_isMaxSizeCWAnticode_even`, and
   `anticodeA'_eventually_unique_maximum` prove that for `2 < q`, `t < k`, and
   `n > (q - 1) ^ t * (k - t) ^ 2 * k.choose (k / 2) + 2 * k - t - 1`, every maximum-size
   `(n, 2 * (k - t), k)_q` constant-weight anticode is monomially equivalent to
   `anticodeA' q t k n`.
2. **Uniqueness of the odd-diameter anticode $\mathcal{A}_q(t, k, n)$ for all `q > 2`
   (unifying `q > 3` and `q = 3`)**: `anticodeA_unique_maximum_of_gt`,
   `anticodeA_unique_maximum_of_gt_three`, `areCodesEquiv_of_isMaxSizeCWAnticode_odd`, and
   `anticodeA_eventually_unique_maximum` prove that for `2 < q`, `t < k`, and
   `n > (q - 1) ^ t * (k - t - 1) ^ 2 * k.choose (k / 2) + 2 * k - t - 2`, every maximum-size
   `(n, 2 * (k - t) - 1, k)_q` constant-weight anticode is monomially equivalent to
   `anticodeA q t k n`.
3. **Joint `[Nontrivial]` non-vacuity witness**: `anticode_uniqueness_nonvacuity_witness`.

## Main declarations

- `Papers.arxiv_2503_15116.anticodeA'_unique_maximum_of_gt`,
  `Papers.arxiv_2503_15116.areCodesEquiv_of_isMaxSizeCWAnticode_even`,
  `Papers.arxiv_2503_15116.anticodeA'_eventually_unique_maximum`: uniqueness of maximum-size
  even-diameter constant-weight anticodes.
- `Papers.arxiv_2503_15116.anticodeA_unique_maximum_of_gt`,
  `Papers.arxiv_2503_15116.anticodeA_unique_maximum_of_gt_three`,
  `Papers.arxiv_2503_15116.areCodesEquiv_of_isMaxSizeCWAnticode_odd`,
  `Papers.arxiv_2503_15116.anticodeA_eventually_unique_maximum`: uniqueness of maximum-size
  odd-diameter constant-weight anticodes for all `2 < q` (including both `3 < q` and `q = 3`).
- `Papers.arxiv_2503_15116.anticode_uniqueness_nonvacuity_witness`: concrete witness.

## Source correspondence

- `main.tex`:
  - `\label{thm:uniqueAnti1}` (lines 656–679): `anticodeA'_unique_maximum_of_gt`,
    `areCodesEquiv_of_isMaxSizeCWAnticode_even`, `anticodeA'_eventually_unique_maximum`.
  - `\label{thm:uniqueAnti2}` and `q = 3` proof (lines 682–736): `anticodeA_unique_maximum_of_gt`,
    `anticodeA_unique_maximum_of_gt_three`, `areCodesEquiv_of_isMaxSizeCWAnticode_odd`,
    `anticodeA_eventually_unique_maximum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_15116

open Finset Function TauCeti InformationTheory

/-! ### 1. Private arithmetic, disjoint-tail star, and coordinate-line helpers -/

section Helpers

private lemma self_le_choose {k r : ℕ} (hr1 : 1 ≤ r) (hr2 : r + 1 ≤ k) : k ≤ k.choose r := by
  induction k generalizing r with
  | zero => omega
  | succ k ih =>
    by_cases h1 : r = 1
    · subst h1; simp
    · by_cases hk : r = k
      · subst hk; rw [← Nat.choose_symm (Nat.le_succ r), show r.succ - r = 1 by omega]; simp
      · rw [show r = (r - 1) + 1 by omega, Nat.choose_succ_succ k (r - 1),
          show (r - 1).succ = r by omega]
        have := ih (r := r - 1) (by omega) (by omega)
        have := ih (r := r) (by omega) (by omega)
        omega

private lemma add_one_le_pow {b t : ℕ} (hb : 2 ≤ b) : t + 1 ≤ b ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    exact (by omega : t + 1 + 1 ≤ 2 * (t + 1)).trans
      ((Nat.mul_le_mul hb ih).trans_eq (pow_succ' b t).symm)

private lemma even_unique_thresholds {q t k n : ℕ} (hq : 2 < q) (htk : t < k)
    (hn : (q - 1) ^ t * (k - t) ^ 2 * k.choose (k / 2) + 2 * k - t - 1 < n) :
    (t + 1) * (k - t + 1) < n ∧ 2 * k - t ≤ n ∧ 3 * k - 2 * t ≤ n := by
  set s := k - t
  have hs : 1 ≤ s := by omega
  have hs_le : s ≤ (q - 1) ^ t * s ^ 2 * k.choose (k / 2) := by
    calc s = 1 * s * 1 := by ring
      _ ≤ (q - 1) ^ t * (s * s) * k.choose (k / 2) := Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.one_le_pow t (q - 1) (by omega)) (Nat.le_mul_of_pos_left s hs))
          (Nat.choose_pos (Nat.div_le_self k 2))
      _ = (q - 1) ^ t * s ^ 2 * k.choose (k / 2) := by rw [sq]
  have hassoc : (q - 1) ^ t * s ^ 2 * k.choose (k / 2) + 2 * k - t - 1 =
      (q - 1) ^ t * s ^ 2 * k.choose (k / 2) + (2 * k - t - 1) := by omega
  refine ⟨?_, by omega, by omega⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp only [zero_add, pow_zero, one_mul, Nat.sub_zero] at hn hs_le hassoc ⊢; omega
  · have hk2 : 2 ≤ k := by omega
    have hprod : (t + 1) * s * 2 ≤ (q - 1) ^ t * s ^ 2 * k.choose (k / 2) := by
      calc (t + 1) * s * 2 ≤ (q - 1) ^ t * (s * s) * k.choose (k / 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul (add_one_le_pow (by omega))
              (Nat.le_mul_of_pos_left s hs)) (hk2.trans (self_le_choose (by omega) (by omega)))
        _ = (q - 1) ^ t * s ^ 2 * k.choose (k / 2) := by rw [sq]
    have hlin : (t + 1) * (s + 1) ≤ (t + 1) * s * 2 + (2 * k - t - 1) := by
      rw [show 2 * k - t - 1 = t + 2 * s - 1 by omega]; nlinarith
    change (t + 1) * (s + 1) < n; omega

private lemma odd_unique_thresholds {q t k n : ℕ} (hq : 2 < q) (htk : t + 2 ≤ k)
    (hn : (q - 1) ^ t * (k - t - 1) ^ 2 * k.choose (k / 2) + 2 * k - t - 2 < n) :
    (t + 2) * (k - t) < n ∧ 2 * k - t - 1 ≤ n ∧ 3 * k - 2 * t - 2 ≤ n := by
  set s := k - t - 1
  have hs : 1 ≤ s := by omega
  have hk2 : 2 ≤ k := by omega
  have hmid : k ≤ k.choose (k / 2) := self_le_choose (by omega) (by omega)
  have hprod : (t + 1) * s * k ≤ (q - 1) ^ t * s ^ 2 * k.choose (k / 2) := by
    calc (t + 1) * s * k ≤ (q - 1) ^ t * (s * s) * k.choose (k / 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (add_one_le_pow (by omega))
            (Nat.le_mul_of_pos_left s hs)) hmid
      _ = (q - 1) ^ t * s ^ 2 * k.choose (k / 2) := by rw [sq]
  have hs_le : s ≤ (t + 1) * s * k := by
    calc s = 1 * s * 1 := by ring
      _ ≤ (t + 1) * s * k := Nat.mul_le_mul (Nat.mul_le_mul_right s (by omega)) (by omega)
  have hts : t * s + 2 ≤ (t + 1) * s * k :=
    (show t * s + 2 ≤ (t + 1) * s * 2 by nlinarith).trans (Nat.mul_le_mul_left _ hk2)
  have hlin : (t + 2) * (k - t) = t * s + 2 + (2 * k - t - 2) := by
    rw [show k - t = s + 1 by omega, show 2 * k - t - 2 = t + 2 * s by omega]; ring
  have hassoc : (q - 1) ^ t * s ^ 2 * k.choose (k / 2) + 2 * k - t - 2 =
      (q - 1) ^ t * s ^ 2 * k.choose (k / 2) + (2 * k - t - 2) := by omega
  exact ⟨by omega, by omega, by omega⟩

private def suppOf {n q : ℕ} (x : Fin n → ZMod q) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ x i ≠ 0

private lemma mem_suppOf {n q : ℕ} {x : Fin n → ZMod q} {i : Fin n} :
    i ∈ suppOf x ↔ x i ≠ 0 := by simp [suppOf]

private def restrictTo {ι α : Type*} (S : Finset ι) (x : ι → α) : S → α := fun i ↦ x i.1

private lemma card_eq_sum_fibers {n q : ℕ} (B : Finset (Fin n → ZMod q)) :
    #B = ∑ u ∈ B.image suppOf, #(B.filter fun x ↦ suppOf x = u) := by
  rw [← Finset.card_biUnion]
  · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun hx ↦ ⟨suppOf x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
  · intro u _ v _ huv
    exact Finset.disjoint_left.mpr fun x h1 h2 ↦
      huv ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

private lemma eq_of_sum_eq_mul_of_le {α : Type*} {s : Finset α} {f : α → ℕ} {K M : ℕ}
    (hM : 0 < M) (hs : #s ≤ K) (hf : ∀ u ∈ s, f u ≤ M) (hsum : ∑ u ∈ s, f u = K * M) :
    #s = K ∧ ∀ u ∈ s, f u = M := by
  have hle_tot : ∑ u ∈ s, f u ≤ #s * M :=
    (Finset.sum_le_sum hf).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
  have hs_eq : #s = K := by
    by_contra hne
    have hlt : #s * M < K * M := Nat.mul_lt_mul_of_pos_right (by omega) hM
    omega
  refine ⟨hs_eq, fun u hu ↦ ?_⟩
  by_contra hne
  have hlt := Finset.sum_lt_sum hf ⟨u, hu, lt_of_le_of_ne (hf u hu) hne⟩
  rw [Finset.sum_const, smul_eq_mul, hs_eq] at hlt
  omega

private lemma exists_star_member_disjoint {n k : ℕ} {S U : Finset (Fin n)}
    (hSU : S ⊆ U) (hSk : #S ≤ k) (hcard : #U + (k - #S) ≤ n) :
    ∃ w ∈ Finset.trivialIntersectingStar S k,
      ∀ v : Finset (Fin n), S ⊆ v → v ⊆ U → v ∩ w = S := by
  have hcompl : k - #S ≤ #(Finset.univ \ U) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hcompl
  have hdisjUR : Disjoint U R := Finset.disjoint_left.mpr fun i hiU hiR ↦
    (Finset.mem_sdiff.mp (hRsub hiR)).2 hiU
  have hdisjSR : Disjoint S R := Disjoint.mono_left hSU hdisjUR
  refine ⟨S ∪ R, Finset.mem_trivialIntersectingStar.mpr
    ⟨by rw [Finset.card_union_of_disjoint hdisjSR, hRcard]; omega, Finset.subset_union_left⟩,
    fun v hSv hvU ↦ ?_⟩
  ext i; simp only [Finset.mem_inter, Finset.mem_union]
  refine ⟨fun ⟨hiv, hiSR⟩ ↦ hiSR.elim id fun hiR ↦ ?_, fun hiS ↦ ⟨hSv hiS, Or.inl hiS⟩⟩
  exact absurd hiR (Finset.disjoint_left.mp hdisjUR (hvU hiv))

private lemma card_fiber_le_proj_mul {n q k : ℕ} [NeZero q]
    {B : Finset (Fin n → ZMod q)} {u S : Finset (Fin n)} (hSu : S ⊆ u) (huk : #u = k) :
    #(B.filter fun x ↦ suppOf x = u) ≤
      #((B.filter fun x ↦ suppOf x = u).image (restrictTo S)) * (q - 1) ^ (k - #S) := by
  let Bu := B.filter fun x ↦ suppOf x = u
  let P := Bu.image (restrictTo S)
  let T : Finset (↥(u \ S) → ZMod q) := Fintype.piFinset fun _ : ↥(u \ S) ↦ Finset.univ.erase 0
  have hinj : Set.InjOn (fun x : Fin n → ZMod q ↦ (restrictTo S x, restrictTo (u \ S) x))
      (Bu : Set (Fin n → ZMod q)) := fun x hx y hy hxy ↦ by
    have hxu : suppOf x = u := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hyu : suppOf y = u := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    ext i
    by_cases hiS : i ∈ S
    · exact congrFun ((Prod.mk.injEq ..).mp hxy).1 ⟨i, hiS⟩
    · by_cases hiu : i ∈ u
      · exact congrFun ((Prod.mk.injEq ..).mp hxy).2 ⟨i, Finset.mem_sdiff.mpr ⟨hiu, hiS⟩⟩
      · exact (Decidable.byContradiction fun h0 ↦ hiu (hxu ▸ mem_suppOf.mpr h0)).trans
          (Decidable.byContradiction fun h0 ↦ hiu (hyu ▸ mem_suppOf.mpr h0)).symm
  have hsub : Bu.image (fun x ↦ (restrictTo S x, restrictTo (u \ S) x)) ⊆ P ×ˢ T := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    have hxu : suppOf x = u := (Finset.mem_filter.mp hx).2
    refine Finset.mem_product.mpr ⟨Finset.mem_image_of_mem (restrictTo S) hx,
      Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_erase.mpr
        ⟨mem_suppOf.mp (hxu.symm ▸ (Finset.mem_sdiff.mp j.2).1), Finset.mem_univ _⟩⟩
  have hTcard : #T = (q - 1) ^ (k - #S) := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      Finset.card_sdiff_of_subset hSu, huk]
    simp [ZMod.card]
  calc #Bu = #(Bu.image fun x ↦ (restrictTo S x, restrictTo (u \ S) x)) :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ #(P ×ˢ T) := Finset.card_le_card hsub
    _ = #P * (q - 1) ^ (k - #S) := by rw [Finset.card_product, hTcard]

private lemma eq_of_hammingDist_le_one_of_ne {ι α : Type*} [Fintype ι] [DecidableEq α]
    {a b : ι → α} (hd : hammingDist a b ≤ 1) {i₀ : ι} (hne : a i₀ ≠ b i₀) {j : ι} (hj : j ≠ i₀) :
    a j = b j := by
  classical
  by_contra hne_j
  have hsub : ({j, i₀} : Finset ι) ⊆ Finset.univ.filter fun k : ι ↦ a k ≠ b k := fun k hk ↦ by
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_j⟩
    · exact Finset.mem_singleton.mp hk' ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
  have h2 : 2 ≤ hammingDist a b := (Finset.card_pair hj).symm ▸ Finset.card_le_card hsub
  omega

private def nonzeroLine {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℕ) [NeZero q]
    (j₀ : ι) (c : ι → ZMod q) : Finset (ι → ZMod q) :=
  Finset.univ.filter fun a : ι → ZMod q ↦ (∀ j ≠ j₀, a j = c j) ∧ a j₀ ≠ 0

private lemma mem_nonzeroLine {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q]
    {j₀ : ι} {c a : ι → ZMod q} :
    a ∈ nonzeroLine q j₀ c ↔ (∀ j ≠ j₀, a j = c j) ∧ a j₀ ≠ 0 := by
  simp [nonzeroLine]

private lemma card_nonzeroLine {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℕ) [NeZero q]
    (j₀ : ι) (c : ι → ZMod q) : #(nonzeroLine q j₀ c) = q - 1 := by
  have hbij : #(nonzeroLine q j₀ c) = #(Finset.univ.erase (0 : ZMod q)) := by
    refine Finset.card_bij (fun a _ ↦ a j₀)
      (fun a ha ↦ Finset.mem_erase.mpr ⟨(mem_nonzeroLine.mp ha).2, Finset.mem_univ _⟩)
      (fun a₁ ha₁ a₂ ha₂ h12 ↦ funext fun j ↦
        if hj : j = j₀ then hj ▸ h12
        else (mem_nonzeroLine.mp ha₁).1 j hj |>.trans ((mem_nonzeroLine.mp ha₂).1 j hj).symm)
      (fun v hv ↦ ⟨Function.update c j₀ v, mem_nonzeroLine.mpr
        ⟨fun j hj ↦ Function.update_of_ne hj v c, by simp [(Finset.mem_erase.mp hv).1]⟩,
        by simp⟩)
  rw [hbij]; simp [ZMod.card]

private lemma eq_nonzeroLine_of_isAnticode_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} [NeZero q] (hq : 2 < q) {P : Finset (ι → ZMod q)}
    (hP0 : ∀ a ∈ P, ∀ i, a i ≠ 0) (hP1 : IsAnticode P 1) (hPcard : q - 1 ≤ #P) :
    ∃ j₀ : ι, ∃ c ∈ P, P = nonzeroLine q j₀ c := by
  obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := Finset.one_lt_card.mp (show 1 < #P by omega)
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hne
  have hsub : P ⊆ nonzeroLine q j₀ a₁ := fun a ha ↦ mem_nonzeroLine.mpr ⟨fun j hj ↦ ?_, hP0 a ha j₀⟩
  · exact ⟨j₀, a₁, ha₁,
      Finset.eq_of_subset_of_card_le hsub ((card_nonzeroLine q j₀ a₁).trans_le hPcard)⟩
  · by_contra hne_j
    have haj₀ := eq_of_hammingDist_le_one_of_ne (isAnticode_iff.mp hP1 a ha a₁ ha₁) hne_j hj.symm
    have haj_2 := eq_of_hammingDist_le_one_of_ne (isAnticode_iff.mp hP1 a ha a₂ ha₂) (haj₀ ▸ hj₀) hj
    have ha12 := eq_of_hammingDist_le_one_of_ne (isAnticode_iff.mp hP1 a₁ ha₁ a₂ ha₂) hj₀ hj
    exact hne_j (haj_2.trans ha12.symm)

private lemma isAnticode_one_of_three_cross_le_one {ι : Type*} [Fintype ι]
    {q : ℕ} (hq : 2 < q) {P Q R : Finset (ι → ZMod q)}
    (hQ : q - 1 ≤ #Q) (hR : R.Nonempty)
    (hPQ : ∀ a ∈ P, ∀ b ∈ Q, hammingDist a b ≤ 1)
    (hPR : ∀ a ∈ P, ∀ c ∈ R, hammingDist a c ≤ 1)
    (hQR : ∀ b ∈ Q, ∀ c ∈ R, hammingDist b c ≤ 1) :
    IsAnticode P 1 := by
  classical
  rw [isAnticode_iff]
  intro a₁ ha₁ a₂ ha₂
  by_contra hgt1
  obtain ⟨j₁, hj₁_mem, j₂, hj₂_mem, hj12⟩ :=
    Finset.one_lt_card.mp (show 1 < #(Finset.univ.filter fun j : ι ↦ a₁ j ≠ a₂ j) by
      change 1 < hammingDist a₁ a₂; omega)
  have hne1 : a₁ j₁ ≠ a₂ j₁ := (Finset.mem_filter.mp hj₁_mem).2
  have hne2 : a₁ j₂ ≠ a₂ j₂ := (Finset.mem_filter.mp hj₂_mem).2
  let b₁ := Function.update a₂ j₁ (a₁ j₁)
  let b₂ := Function.update a₁ j₁ (a₂ j₁)
  have hpair : ∀ d : ι → ZMod q, hammingDist a₁ d ≤ 1 → hammingDist a₂ d ≤ 1 →
      d ∈ ({b₁, b₂} : Finset (ι → ZMod q)) := fun d hd1 hd2 ↦ by
    rw [hammingDist_comm] at hd1 hd2
    rw [Finset.mem_insert, Finset.mem_singleton]
    by_cases hd_j1 : d j₁ = a₁ j₁
    · left; ext j
      by_cases hj : j = j₁
      · subst hj; simpa [b₁] using hd_j1
      · simp only [b₁, Function.update_of_ne hj]
        exact eq_of_hammingDist_le_one_of_ne hd2 (hd_j1 ▸ hne1) hj
    · right; ext j
      have hall1 : ∀ l ≠ j₁, d l = a₁ l :=
        fun l hl ↦ eq_of_hammingDist_le_one_of_ne hd1 hd_j1 hl
      by_cases hj : j = j₁
      · subst hj; simp only [b₂, Function.update_self]
        exact eq_of_hammingDist_le_one_of_ne hd2 ((hall1 j₂ hj12.symm) ▸ hne2) hj12
      · simp only [b₂, Function.update_of_ne hj]; exact hall1 j hj
  have hQsub : Q ⊆ {b₁, b₂} := fun b hb ↦ hpair b (hPQ a₁ ha₁ b hb) (hPQ a₂ ha₂ b hb)
  have hQcard_le : #Q ≤ #({b₁, b₂} : Finset (ι → ZMod q)) := Finset.card_le_card hQsub
  have hpair_le : #({b₁, b₂} : Finset (ι → ZMod q)) ≤ 2 := Finset.card_le_two
  have hQeq : Q = {b₁, b₂} := Finset.eq_of_subset_of_card_le hQsub (by omega)
  have hd_b12 : 2 ≤ hammingDist b₁ b₂ := by
    have hsub : ({j₁, j₂} : Finset ι) ⊆ Finset.univ.filter fun j : ι ↦ b₁ j ≠ b₂ j := fun j hj ↦ by
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [b₁, b₂] using hne1⟩
      · rw [Finset.mem_singleton.mp hj']
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa [b₁, b₂, hj12.symm] using hne2.symm⟩
    exact (Finset.card_pair hj12).symm ▸ Finset.card_le_card hsub
  obtain ⟨z, hz⟩ := hR
  have hz_mem := hpair z (hPR a₁ ha₁ z hz) (hPR a₂ ha₂ z hz)
  rcases Finset.mem_insert.mp hz_mem with rfl | hz2
  · have hle := hQR b₂ (hQeq ▸ by simp) b₁ hz
    rw [hammingDist_comm] at hle; omega
  · rw [Finset.mem_singleton.mp hz2] at hz
    have hle := hQR b₁ (hQeq ▸ by simp) b₂ hz
    omega

private lemma mem_nonzeroLine_of_cross_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} [NeZero q] (hq : 2 < q) {j₀ : ι} {c b : ι → ZMod q} (hb0 : ∀ j, b j ≠ 0)
    (hcross : ∀ a ∈ nonzeroLine q j₀ c, hammingDist a b ≤ 1) :
    b ∈ nonzeroLine q j₀ c := by
  refine mem_nonzeroLine.mpr ⟨fun j hj ↦ ?_, hb0 j₀⟩
  by_contra hne_j
  have hcard_er : 0 < #((Finset.univ.erase (0 : ZMod q)).erase (b j₀)) := by
    have h1 : #(Finset.univ.erase (0 : ZMod q)) = q - 1 := by simp [ZMod.card]
    have h2 : #((Finset.univ.erase (0 : ZMod q)).erase (b j₀)) =
        #(Finset.univ.erase (0 : ZMod q)) - 1 :=
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hb0 j₀, Finset.mem_univ _⟩)
    omega
  obtain ⟨α, hα⟩ := Finset.card_pos.mp hcard_er
  obtain ⟨hα_ne_b, hα_er0⟩ := Finset.mem_erase.mp hα
  have hα0 : α ≠ 0 := (Finset.mem_erase.mp hα_er0).1
  let a := Function.update c j₀ α
  have ha : a ∈ nonzeroLine q j₀ c := mem_nonzeroLine.mpr
    ⟨fun l hl ↦ Function.update_of_ne hl α c, by simpa [a] using hα0⟩
  have heq := eq_of_hammingDist_le_one_of_ne (hcross a ha) (by simpa [a] using hα_ne_b) hj
  simp only [a, Function.update_of_ne hj] at heq
  exact hne_j heq.symm

private lemma cross_dist_le_one_of_inter_eq {q t k n : ℕ} [NeZero q]
    {B : Finset (Fin n → ZMod q)} (hB : IsCWAnticode B (2 * (k - t) - 1) k) (htk : t < k)
    {S₀ : Finset (Fin n)} (hS₀ : #S₀ = t + 1) {u v : Finset (Fin n)} (huv : u ∩ v = S₀)
    {a b : ↥S₀ → ZMod q}
    (ha : a ∈ (B.filter fun x ↦ suppOf x = u).image (restrictTo S₀))
    (hb : b ∈ (B.filter fun x ↦ suppOf x = v).image (restrictTo S₀)) :
    hammingDist a b ≤ 1 := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨hxB, hxu⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyB, hyw⟩ := Finset.mem_filter.mp hy
  have hsub : (Finset.univ.filter fun j : ↥S₀ ↦ x j.1 ≠ y j.1).map
      ⟨Subtype.val, Subtype.val_injective⟩ ⊆
      Finset.univ.filter fun i : Fin n ↦ x i ≠ 0 ∧ y i ≠ 0 ∧ x i ≠ y i := fun i hi ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    have hj_uv : j.1 ∈ suppOf x ∩ suppOf y := hxu.symm ▸ hyw.symm ▸ huv.symm ▸ j.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      mem_suppOf.mp (Finset.mem_inter.mp hj_uv).1,
      mem_suppOf.mp (Finset.mem_inter.mp hj_uv).2, (Finset.mem_filter.mp hj).2⟩
  have hinter : #((Finset.univ.filter fun i : Fin n ↦ x i ≠ 0) ∩
      (Finset.univ.filter fun i : Fin n ↦ y i ≠ 0)) = t + 1 := by
    change #(suppOf x ∩ suppOf y) = t + 1; rw [hxu, hyw, huv, hS₀]
  calc hammingDist (restrictTo S₀ x) (restrictTo S₀ y)
      = #((Finset.univ.filter fun j : ↥S₀ ↦ x j.1 ≠ y j.1).map
          ⟨Subtype.val, Subtype.val_injective⟩) := (Finset.card_map _).symm
    _ ≤ #(Finset.univ.filter fun i : Fin n ↦ x i ≠ 0 ∧ y i ≠ 0 ∧ x i ≠ y i) :=
        Finset.card_le_card hsub
    _ ≤ 1 := card_disagree_inter_le_one_of_cwAnticode_odd hB htk hxB hyB hinter

private lemma areCodesEquiv_anticodeA_of_forall_restrict_mem_nonzeroLine {q t k n : ℕ} [NeZero q]
    (hq : 2 < q) (htk : t < k) (ht1n : t + 1 ≤ n)
    {B : Finset (Fin n → ZMod q)} (hB : IsCWAnticode B (2 * (k - t) - 1) k)
    (hcard : #B = #(anticodeA q t k n)) {S₀ : Finset (Fin n)} (hS₀ : #S₀ = t + 1)
    {j₀ : ↥S₀} {c₀ : Fin n → ZMod q} (hc₀_supp : ∀ i ∈ S₀, c₀ i ≠ 0)
    (hall : ∀ x ∈ B, restrictTo S₀ x ∈ nonzeroLine q j₀ (restrictTo S₀ c₀)) :
    AreCodesEquiv (anticodeA q t k n) B := by
  let T := S₀.erase j₀.1
  have hT : #T = t := by rw [Finset.card_erase_of_mem j₀.2, hS₀]; omega
  have hj₀T : j₀.1 ∉ T := Finset.notMem_erase j₀.1 S₀
  have hc₀T : ∀ i ∈ T, c₀ i ≠ 0 := fun i hi ↦ hc₀_supp i (Finset.mem_of_mem_erase hi)
  let Slice := (weightShell (Fin n) (ZMod q) k).filter fun x ↦
    (∀ i ∈ T, x i = c₀ i) ∧ x j₀.1 ≠ 0
  have hsub : B ⊆ Slice := fun x hx ↦ by
    have hmem := mem_nonzeroLine.mp (hall x hx)
    refine Finset.mem_filter.mpr ⟨hB.subset_weightShell hx, fun i hi ↦ ?_, hmem.2⟩
    obtain ⟨hne, hiS₀⟩ := Finset.mem_erase.mp hi
    exact hmem.1 ⟨i, hiS₀⟩ (Subtype.coe_ne_coe.mp hne)
  have hSlice_card : #Slice = #(anticodeA q t k n) := by
    have hdisj : Disjoint T ({j₀.1} : Finset (Fin n)) := Finset.disjoint_singleton_right.mpr hj₀T
    have hk_le : #T + #({j₀.1} : Finset (Fin n)) ≤ k := by simp [hT]; omega
    have hc := card_filter_weightShell_fixed_and_nonzero hdisj c₀ hc₀T (k := k) hk_le
    refine (congrArg Finset.card ?_).trans (hc.trans ?_)
    · ext x; simp [Slice]
    · rw [hT, Finset.card_singleton, Fintype.card_fin, ZMod.card,
        card_anticodeA (by omega) htk ht1n]
  have hBeq : B = Slice := Finset.eq_of_subset_of_card_le hsub (hSlice_card.trans hcard.symm).le
  rw [hBeq]
  exact areCodesEquiv_anticodeA_of_fixed_core (by omega) ht1n hT hj₀T hc₀T

end Helpers

/-! ### 2. Uniqueness of the even-diameter anticode $\mathcal{A}'_q(t, k, n)$ -/

section EvenAnticodeUniqueness

/-- Explicit-threshold uniqueness of `anticodeA' q t k n`: for `2 < q`, `t < k`, and
`n > (q - 1) ^ t * (k - t) ^ 2 * k.choose (k / 2) + 2 * k - t - 1`, every
`(n, 2 * (k - t), k)_q` constant-weight anticode `B` with `#B = #(anticodeA' q t k n)` is
monomially equivalent (`AreCodesEquiv`) to `anticodeA' q t k n`. -/
theorem anticodeA'_unique_maximum_of_gt {q t k n : ℕ} [NeZero q]
    (hq : 2 < q) (htk : t < k)
    (hn : (q - 1) ^ t * (k - t) ^ 2 * k.choose (k / 2) + 2 * k - t - 1 < n)
    {B : Finset (Fin n → ZMod q)} (hB : IsCWAnticode B (2 * (k - t)) k)
    (hcard : #B = #(anticodeA' q t k n)) :
    AreCodesEquiv (anticodeA' q t k n) B := by
  have ⟨hwil, h2kn, h3kn⟩ := even_unique_thresholds hq htk hn
  have hnotC₂ : ¬ ∃ u₀ ∈ B.image (fun x ↦ Finset.univ.filter fun i : Fin n ↦ x i ≠ 0),
      ∀ v ∈ B.image (fun x ↦ Finset.univ.filter fun i : Fin n ↦ x i ≠ 0), t + 1 ≤ #(u₀ ∩ v) :=
    fun hC₂ ↦ absurd hcard (ne_of_lt (card_lt_anticodeA'_of_exists_inter_ge_succ hq htk hn hB hC₂))
  push Not at hnotC₂
  have ⟨hsz, hint⟩ := support_family_of_cwAnticode_even_isTIntersecting hB htk.le
  change (B.image suppOf : Set (Finset (Fin n))).Sized k at hsz
  change (B.image suppOf : Set (Finset (Fin n))).IsTIntersecting t at hint
  let C := B.image suppOf
  have hfib_le : ∀ u ∈ C, #(B.filter fun x ↦ suppOf x = u) ≤ (q - 1) ^ (k - t) := fun u hu ↦ by
    obtain ⟨v, hv, hlt⟩ := hnotC₂ u hu
    have hge : t ≤ #(u ∩ v) := hint hu hv
    exact card_fiber_le_of_exists_inter_eq hB htk.le hu hv (by omega)
  have hC_le : #C ≤ (n - t).choose (k - t) := by
    simpa [Fintype.card_fin] using Finset.card_le_choose_sub_of_sized_isTIntersecting htk.le
      (by simpa [Fintype.card_fin] using hwil.le) hsz hint
  have hsum : ∑ u ∈ C, #(B.filter fun x ↦ suppOf x = u) =
      (n - t).choose (k - t) * (q - 1) ^ (k - t) := by
    rw [← card_eq_sum_fibers B, hcard, card_anticodeA' (by omega) htk.le (by omega)]
  have ⟨hC_eq, _⟩ := eq_of_sum_eq_mul_of_le (pow_pos (by omega) _) hC_le hfib_le hsum
  obtain ⟨T, hT, hC_star⟩ :=
    (Finset.card_eq_choose_sub_iff_exists_trivialIntersectingStar htk.le
      (by simpa [Fintype.card_fin] using hwil) hsz hint).mp
      (by simpa [Fintype.card_fin] using hC_eq)
  change C = Finset.trivialIntersectingStar T k at hC_star
  have hB_pos : 0 < #B := by
    rw [hcard, card_anticodeA' (by omega) htk.le (by omega)]
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (pow_pos (by omega) _)
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hB_pos
  have he₀_star : suppOf e₀ ∈ Finset.trivialIntersectingStar T k :=
    hC_star ▸ (Finset.mem_image_of_mem suppOf he₀ : suppOf e₀ ∈ C)
  obtain ⟨he₀_card, hTe₀⟩ := Finset.mem_trivialIntersectingStar.mp he₀_star
  have hc_ne : ∀ i ∈ T, e₀ i ≠ 0 := fun i hi ↦ mem_suppOf.mp (hTe₀ hi)
  let Slice := (weightShell (Fin n) (ZMod q) k).filter fun x ↦ ∀ i ∈ T, x i = e₀ i
  have hB_sub : B ⊆ Slice := fun x hx ↦ by
    have hx_star : suppOf x ∈ Finset.trivialIntersectingStar T k :=
      hC_star ▸ (Finset.mem_image_of_mem suppOf hx : suppOf x ∈ C)
    obtain ⟨hx_card, hTx⟩ := Finset.mem_trivialIntersectingStar.mp hx_star
    refine Finset.mem_filter.mpr ⟨hB.subset_weightShell hx, fun i hiT ↦ ?_⟩
    have hU_card : #(suppOf e₀ ∪ suppOf x) + (k - #T) ≤ n := by
      have hadd := Finset.card_union_add_card_inter (suppOf e₀) (suppOf x)
      have hTsub : T ⊆ suppOf e₀ ∩ suppOf x := Finset.subset_inter hTe₀ hTx
      have hinter_ge : t ≤ #(suppOf e₀ ∩ suppOf x) := hT ▸ Finset.card_le_card hTsub
      rw [he₀_card, hx_card] at hadd; rw [hT]; omega
    obtain ⟨w, hw_star, hw_inter⟩ := exists_star_member_disjoint
      (hTe₀.trans Finset.subset_union_left) (hT ▸ htk.le) hU_card
    have hwC : w ∈ C := hC_star.symm ▸ hw_star
    obtain ⟨v, hvB, hvw⟩ := Finset.mem_image.mp hwC
    have hev : suppOf e₀ ∩ suppOf v = T := hvw ▸ hw_inter (suppOf e₀) hTe₀ Finset.subset_union_left
    have hxv : suppOf x ∩ suppOf v = T := hvw ▸ hw_inter (suppOf x) hTx Finset.subset_union_right
    have h1 := eq_on_inter_of_cwAnticode_even hB htk.le hx hvB
      (by change #(suppOf x ∩ suppOf v) = t; rw [hxv, hT]) i
      (by change i ∈ suppOf x ∩ suppOf v; rw [hxv]; exact hiT)
    have h2 := eq_on_inter_of_cwAnticode_even hB htk.le he₀ hvB
      (by change #(suppOf e₀ ∩ suppOf v) = t; rw [hev, hT]) i
      (by change i ∈ suppOf e₀ ∩ suppOf v; rw [hev]; exact hiT)
    exact h1.trans h2.symm
  have hSlice_card : #Slice = #(anticodeA' q t k n) := by
    have hc := card_filter_weightShell_fixed (k := k) T e₀ hc_ne (hT ▸ htk.le)
    refine (congrArg Finset.card ?_).trans (hc.trans ?_)
    · ext x; simp [Slice]
    · rw [hT, Fintype.card_fin, ZMod.card, card_anticodeA' (by omega) htk.le (by omega)]
  have hBeq : B = Slice :=
    Finset.eq_of_subset_of_card_le hB_sub (hSlice_card.trans hcard.symm).le
  rw [anticodeA'_eq_wordTStar, hBeq]
  exact areCodesEquiv_wordTStar_of_fixed_core (by omega) (by omega) hT hc_ne

/-- Pairwise monomial equivalence of maximum-size even-diameter constant-weight anticodes above the
explicit threshold `n > (q - 1) ^ t * (k - t) ^ 2 * k.choose (k / 2) + 2 * k - t - 1`. -/
theorem areCodesEquiv_of_isMaxSizeCWAnticode_even {q t k n : ℕ} [NeZero q]
    (hq : 2 < q) (htk : t < k)
    (hn : (q - 1) ^ t * (k - t) ^ 2 * k.choose (k / 2) + 2 * k - t - 1 < n)
    {B₁ B₂ : Finset (Fin n → ZMod q)}
    (hB₁ : IsMaxSizeCWAnticode B₁ (2 * (k - t)) k)
    (hB₂ : IsMaxSizeCWAnticode B₂ (2 * (k - t)) k) :
    AreCodesEquiv B₁ B₂ := by
  have hA := anticodeA'_maximum_size_of_gt hq htk hn
  have hc₁ : #B₁ = #(anticodeA' q t k n) :=
    le_antisymm (hA.card_le hB₁.isCWAnticode) (hB₁.card_le hA.isCWAnticode)
  have hc₂ : #B₂ = #(anticodeA' q t k n) :=
    le_antisymm (hA.card_le hB₂.isCWAnticode) (hB₂.card_le hA.isCWAnticode)
  exact areCodesEquiv_trans
    (areCodesEquiv_symm (anticodeA'_unique_maximum_of_gt hq htk hn hB₁.isCWAnticode hc₁))
    (anticodeA'_unique_maximum_of_gt hq htk hn hB₂.isCWAnticode hc₂)

/-- Asymptotic uniqueness of `anticodeA' q t k n`: for every `2 < q` and `t < k`, there exists `N`
such that for all `n ≥ N`, `anticodeA' q t k n` has maximum size among `(n, 2 * (k - t), k)_q`
constant-weight anticodes and every maximum-size `(n, 2 * (k - t), k)_q` anticode is monomially
equivalent to `anticodeA' q t k n`. -/
theorem anticodeA'_eventually_unique_maximum {q t k : ℕ} [NeZero q]
    (hq : 2 < q) (htk : t < k) :
    ∃ N : ℕ, ∀ n ≥ N, IsMaxSizeCWAnticode (anticodeA' q t k n) (2 * (k - t)) k ∧
      ∀ B : Finset (Fin n → ZMod q), IsMaxSizeCWAnticode B (2 * (k - t)) k →
        AreCodesEquiv (anticodeA' q t k n) B := by
  refine ⟨(q - 1) ^ t * (k - t) ^ 2 * k.choose (k / 2) + 2 * k - t - 1 + 1, fun n hn ↦ ?_⟩
  have hgt : (q - 1) ^ t * (k - t) ^ 2 * k.choose (k / 2) + 2 * k - t - 1 < n := by omega
  have hmax := anticodeA'_maximum_size_of_gt hq htk hgt
  exact ⟨hmax, fun B hB ↦ anticodeA'_unique_maximum_of_gt hq htk hgt hB.isCWAnticode
    (le_antisymm (hmax.card_le hB.isCWAnticode) (hB.card_le hmax.isCWAnticode))⟩

end EvenAnticodeUniqueness

/-! ### 3. Uniqueness of the odd-diameter anticode $\mathcal{A}_q(t, k, n)$ for all `q > 2` -/

section OddAnticodeUniqueness

/-- Unified explicit-threshold uniqueness of `anticodeA q t k n` for all `2 < q` (simultaneously
covering both `3 < q` and `q = 3`): for `2 < q`, `t < k`, and
`n > (q - 1) ^ t * (k - t - 1) ^ 2 * k.choose (k / 2) + 2 * k - t - 2`, every
`(n, 2 * (k - t) - 1, k)_q` constant-weight anticode `B` with `#B = #(anticodeA q t k n)` is
monomially equivalent (`AreCodesEquiv`) to `anticodeA q t k n`. -/
theorem anticodeA_unique_maximum_of_gt {q t k n : ℕ} [NeZero q]
    (hq : 2 < q) (htk : t < k)
    (hn : (q - 1) ^ t * (k - t - 1) ^ 2 * k.choose (k / 2) + 2 * k - t - 2 < n)
    {B : Finset (Fin n → ZMod q)} (hB : IsCWAnticode B (2 * (k - t) - 1) k)
    (hcard : #B = #(anticodeA q t k n)) :
    AreCodesEquiv (anticodeA q t k n) B := by
  have ht1n : t + 1 ≤ n := by omega
  have ⟨hsz, hint⟩ := support_family_of_cwAnticode_odd_isTIntersecting hB htk
  change (B.image suppOf : Set (Finset (Fin n))).Sized k at hsz
  change (B.image suppOf : Set (Finset (Fin n))).IsTIntersecting (t + 1) at hint
  rcases eq_or_lt_of_le (show t + 1 ≤ k from htk) with hkt1 | htk2
  · subst hkt1
    have hBcard : #B = q - 1 := by
      rw [hcard, card_anticodeA (by omega) htk ht1n, show t + 1 - t - 1 = 0 by omega,
        show t + 1 - t = 1 by omega, Nat.choose_zero_right, one_mul, pow_one]
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (show 0 < #B by omega)
    let S₀ := suppOf x₀
    have hS₀ : #S₀ = t + 1 := hsz (Finset.mem_image_of_mem suppOf hx₀)
    have hsupp_eq : ∀ x ∈ B, suppOf x = S₀ := fun x hx ↦ by
      have huv := hint (Finset.mem_image_of_mem suppOf hx₀) (Finset.mem_image_of_mem suppOf hx)
      have hxk : #(suppOf x) = t + 1 := hsz (Finset.mem_image_of_mem suppOf hx)
      exact (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (hxk ▸ huv)).symm.trans
        (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (hS₀ ▸ huv))
    have hfib_all : B.filter (fun x ↦ suppOf x = S₀) = B :=
      Finset.filter_true_of_mem hsupp_eq
    let P := B.image (restrictTo S₀)
    have hP0 : ∀ a ∈ P, ∀ j : ↥S₀, a j ≠ 0 := fun a ha j ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      exact mem_suppOf.mp ((hsupp_eq x hx).symm ▸ j.2)
    have hP1 : IsAnticode P 1 := isAnticode_iff.mpr fun a ha b hb ↦ by
      have ha' : a ∈ (B.filter fun x ↦ suppOf x = S₀).image (restrictTo S₀) := hfib_all.symm ▸ ha
      have hb' : b ∈ (B.filter fun x ↦ suppOf x = S₀).image (restrictTo S₀) := hfib_all.symm ▸ hb
      exact cross_dist_le_one_of_inter_eq hB htk hS₀ (Finset.inter_self S₀) ha' hb'
    have hPcard : q - 1 ≤ #P := by
      have hfb := card_fiber_le_proj_mul (B := B) Subset.rfl hS₀
      rw [hfib_all, hBcard, hS₀, Nat.sub_self, pow_zero, mul_one] at hfb
      exact hfb
    obtain ⟨j₀, c, hcP, hP_line⟩ := eq_nonzeroLine_of_isAnticode_one hq hP0 hP1 hPcard
    obtain ⟨c₀, hc₀B, rfl⟩ := Finset.mem_image.mp hcP
    exact areCodesEquiv_anticodeA_of_forall_restrict_mem_nonzeroLine hq htk ht1n hB hcard hS₀
      (fun i hi ↦ mem_suppOf.mp ((hsupp_eq c₀ hc₀B).symm ▸ hi))
      (fun x hx ↦ by rw [← hP_line]; exact Finset.mem_image_of_mem (restrictTo S₀) hx)
  · have ⟨hwil, h2kn, h3kn⟩ := odd_unique_thresholds hq htk2 hn
    have hnot_gt : ¬ ∃ u₀ ∈ B.image (fun x ↦ Finset.univ.filter fun i : Fin n ↦ x i ≠ 0),
        (q - 1) ^ (k - t) <
          #(B.filter fun x ↦ (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0) = u₀) :=
      fun hgt ↦ absurd hcard (ne_of_lt (card_lt_anticodeA_of_exists_fiber_gt hq htk hn hB hgt))
    push Not at hnot_gt
    let C := B.image suppOf
    change ∀ u ∈ C, #(B.filter fun x ↦ suppOf x = u) ≤ (q - 1) ^ (k - t) at hnot_gt
    have hC_le : #C ≤ (n - t - 1).choose (k - t - 1) := by
      simpa [Fintype.card_fin, show n - (t + 1) = n - t - 1 by omega,
        show k - (t + 1) = k - t - 1 by omega] using
        Finset.card_le_choose_sub_of_sized_isTIntersecting (t := t + 1) (k := k) (by omega)
          (by simpa [Fintype.card_fin, show t + 1 + 1 = t + 2 by omega,
            show k - (t + 1) + 1 = k - t by omega] using hwil.le) hsz hint
    have hsum : ∑ u ∈ C, #(B.filter fun x ↦ suppOf x = u) =
        (n - t - 1).choose (k - t - 1) * (q - 1) ^ (k - t) := by
      rw [← card_eq_sum_fibers B, hcard, card_anticodeA (by omega) htk ht1n]
    have ⟨hC_eq, hfib_eq⟩ := eq_of_sum_eq_mul_of_le (pow_pos (by omega) _) hC_le hnot_gt hsum
    obtain ⟨S₀, hS₀, hC_star⟩ :=
      (Finset.card_eq_choose_sub_iff_exists_trivialIntersectingStar (t := t + 1) (k := k)
        (by omega) (by simpa [Fintype.card_fin, show t + 1 + 1 = t + 2 by omega,
          show k - (t + 1) + 1 = k - t by omega] using hwil) hsz hint).mp
        (by simpa [Fintype.card_fin, show n - (t + 1) = n - t - 1 by omega,
          show k - (t + 1) = k - t - 1 by omega] using hC_eq)
    change C = Finset.trivialIntersectingStar S₀ k at hC_star
    have hproj_ge : ∀ u ∈ C,
        q - 1 ≤ #((B.filter fun x ↦ suppOf x = u).image (restrictTo S₀)) := fun u hu ↦ by
      obtain ⟨huk, hS₀u⟩ := Finset.mem_trivialIntersectingStar.mp (hC_star ▸ hu)
      have hfb := card_fiber_le_proj_mul (B := B) hS₀u huk
      rw [hfib_eq u hu, hS₀, show k - (t + 1) = k - t - 1 by omega,
        show (q - 1) ^ (k - t) = (q - 1) * (q - 1) ^ (k - t - 1) by
          rw [← pow_succ', show k - t - 1 + 1 = k - t by omega]] at hfb
      exact Nat.le_of_mul_le_mul_right hfb (pow_pos (by omega) _)
    have hproj_nz : ∀ u ∈ C, ∀ a ∈ (B.filter fun x ↦ suppOf x = u).image (restrictTo S₀),
        ∀ j : ↥S₀, a j ≠ 0 := fun u hu a ha j ↦ by
      obtain ⟨_, hS₀u⟩ := Finset.mem_trivialIntersectingStar.mp (hC_star ▸ hu)
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      exact mem_suppOf.mp ((Finset.mem_filter.mp hx).2.symm ▸ hS₀u j.2)
    have hC_pos : 0 < #C := by rw [hC_eq]; exact Nat.choose_pos (by omega)
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hC_pos
    obtain ⟨hu₀k, hS₀u₀⟩ := Finset.mem_trivialIntersectingStar.mp (hC_star ▸ hu₀)
    obtain ⟨v₀, hv₀_star, hv₀_inter⟩ := exists_star_member_disjoint (k := k) hS₀u₀
      (by rw [hS₀]; omega) (by rw [hu₀k, hS₀]; omega)
    have hv₀ : v₀ ∈ C := hC_star.symm ▸ hv₀_star
    obtain ⟨hv₀k, hS₀v₀⟩ := Finset.mem_trivialIntersectingStar.mp hv₀_star
    have huv₀ : u₀ ∩ v₀ = S₀ := hv₀_inter u₀ hS₀u₀ Subset.rfl
    have hcard_uv₀ : #(u₀ ∪ v₀) + (k - #S₀) ≤ n := by
      have hadd := Finset.card_union_add_card_inter u₀ v₀
      rw [hu₀k, hv₀k, huv₀, hS₀] at hadd; rw [hS₀]; omega
    obtain ⟨w₀, hw₀_star, hw₀_inter⟩ := exists_star_member_disjoint
      (hS₀u₀.trans Finset.subset_union_left) (by rw [hS₀]; omega) hcard_uv₀
    have hw₀ : w₀ ∈ C := hC_star.symm ▸ hw₀_star
    have huw₀ : u₀ ∩ w₀ = S₀ := hw₀_inter u₀ hS₀u₀ Finset.subset_union_left
    have hvw₀ : v₀ ∩ w₀ = S₀ := hw₀_inter v₀ hS₀v₀ Finset.subset_union_right
    let Pu₀ := (B.filter fun x ↦ suppOf x = u₀).image (restrictTo S₀)
    have hPu₀_1 : IsAnticode Pu₀ 1 := isAnticode_one_of_three_cross_le_one hq
      (hproj_ge v₀ hv₀) (Finset.card_pos.mp (lt_of_lt_of_le (by omega) (hproj_ge w₀ hw₀)))
      (fun a ha b hb ↦ cross_dist_le_one_of_inter_eq hB htk hS₀ huv₀ ha hb)
      (fun a ha c hc ↦ cross_dist_le_one_of_inter_eq hB htk hS₀ huw₀ ha hc)
      (fun b hb c hc ↦ cross_dist_le_one_of_inter_eq hB htk hS₀ hvw₀ hb hc)
    obtain ⟨j₀, c, hcP, hPu₀_line⟩ :=
      eq_nonzeroLine_of_isAnticode_one hq (hproj_nz u₀ hu₀) hPu₀_1 (hproj_ge u₀ hu₀)
    obtain ⟨c₀, hc₀_filt, rfl⟩ := Finset.mem_image.mp hcP
    have hc₀_supp : ∀ i ∈ S₀, c₀ i ≠ 0 := fun i hi ↦
      mem_suppOf.mp ((Finset.mem_filter.mp hc₀_filt).2.symm ▸ hS₀u₀ hi)
    have hPw_eq : ∀ w ∈ C, u₀ ∩ w = S₀ →
        (B.filter fun x ↦ suppOf x = w).image (restrictTo S₀) =
          nonzeroLine q j₀ (restrictTo S₀ c₀) := fun w hw huw ↦ by
      have hsub : (B.filter fun x ↦ suppOf x = w).image (restrictTo S₀) ⊆
          nonzeroLine q j₀ (restrictTo S₀ c₀) := fun b hb ↦
        mem_nonzeroLine_of_cross_le_one hq (hproj_nz w hw b hb) fun a ha ↦
          cross_dist_le_one_of_inter_eq hB htk hS₀ huw (by rw [← hPu₀_line] at ha; exact ha) hb
      exact Finset.eq_of_subset_of_card_le hsub
        ((card_nonzeroLine q j₀ (restrictTo S₀ c₀)).trans_le (hproj_ge w hw))
    refine areCodesEquiv_anticodeA_of_forall_restrict_mem_nonzeroLine (j₀ := j₀) hq htk ht1n hB
      hcard hS₀ hc₀_supp fun x hx ↦ ?_
    have hux : suppOf x ∈ C := Finset.mem_image_of_mem suppOf hx
    obtain ⟨hxk, hS₀x⟩ := Finset.mem_trivialIntersectingStar.mp (hC_star ▸ hux)
    have hU_card : #(u₀ ∪ suppOf x) + (k - #S₀) ≤ n := by
      have hadd := Finset.card_union_add_card_inter u₀ (suppOf x)
      have hinter_ge : t + 1 ≤ #(u₀ ∩ suppOf x) :=
        hS₀ ▸ Finset.card_le_card (Finset.subset_inter hS₀u₀ hS₀x)
      rw [hu₀k, hxk] at hadd; rw [hS₀]; omega
    obtain ⟨w, hw_star, hw_inter⟩ := exists_star_member_disjoint
      (hS₀u₀.trans Finset.subset_union_left) (by rw [hS₀]; omega) hU_card
    have hw : w ∈ C := hC_star.symm ▸ hw_star
    have huw : u₀ ∩ w = S₀ := hw_inter u₀ hS₀u₀ Finset.subset_union_left
    have hwx : w ∩ suppOf x = S₀ := by
      rw [Finset.inter_comm]; exact hw_inter (suppOf x) hS₀x Finset.subset_union_right
    have hx_proj : restrictTo S₀ x ∈ (B.filter fun y ↦ suppOf y = suppOf x).image (restrictTo S₀) :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, rfl⟩)
    exact mem_nonzeroLine_of_cross_le_one hq (hproj_nz (suppOf x) hux _ hx_proj) fun a ha ↦
      cross_dist_le_one_of_inter_eq hB htk hS₀ hwx
        (by rw [← hPw_eq w hw huw] at ha; exact ha) hx_proj

/-- Explicit-threshold uniqueness of `anticodeA q t k n` specialized to `3 < q`: for `3 < q`,
`t < k`, and `n > (q - 1) ^ t * (k - t - 1) ^ 2 * k.choose (k / 2) + 2 * k - t - 2`, every
`(n, 2 * (k - t) - 1, k)_q` constant-weight anticode `B` with `#B = #(anticodeA q t k n)` is
monomially equivalent (`AreCodesEquiv`) to `anticodeA q t k n`. -/
theorem anticodeA_unique_maximum_of_gt_three {q t k n : ℕ} [NeZero q]
    (hq : 3 < q) (htk : t < k)
    (hn : (q - 1) ^ t * (k - t - 1) ^ 2 * k.choose (k / 2) + 2 * k - t - 2 < n)
    {B : Finset (Fin n → ZMod q)} (hB : IsCWAnticode B (2 * (k - t) - 1) k)
    (hcard : #B = #(anticodeA q t k n)) :
    AreCodesEquiv (anticodeA q t k n) B :=
  anticodeA_unique_maximum_of_gt (by omega) htk hn hB hcard

/-- Pairwise monomial equivalence of maximum-size odd-diameter constant-weight anticodes above the
explicit threshold `n > (q - 1) ^ t * (k - t - 1) ^ 2 * k.choose (k / 2) + 2 * k - t - 2`. -/
theorem areCodesEquiv_of_isMaxSizeCWAnticode_odd {q t k n : ℕ} [NeZero q]
    (hq : 2 < q) (htk : t < k)
    (hn : (q - 1) ^ t * (k - t - 1) ^ 2 * k.choose (k / 2) + 2 * k - t - 2 < n)
    {B₁ B₂ : Finset (Fin n → ZMod q)}
    (hB₁ : IsMaxSizeCWAnticode B₁ (2 * (k - t) - 1) k)
    (hB₂ : IsMaxSizeCWAnticode B₂ (2 * (k - t) - 1) k) :
    AreCodesEquiv B₁ B₂ := by
  have hA := anticodeA_maximum_size_of_gt hq htk hn
  have hc₁ : #B₁ = #(anticodeA q t k n) :=
    le_antisymm (hA.card_le hB₁.isCWAnticode) (hB₁.card_le hA.isCWAnticode)
  have hc₂ : #B₂ = #(anticodeA q t k n) :=
    le_antisymm (hA.card_le hB₂.isCWAnticode) (hB₂.card_le hA.isCWAnticode)
  exact areCodesEquiv_trans
    (areCodesEquiv_symm (anticodeA_unique_maximum_of_gt hq htk hn hB₁.isCWAnticode hc₁))
    (anticodeA_unique_maximum_of_gt hq htk hn hB₂.isCWAnticode hc₂)

/-- Asymptotic uniqueness of `anticodeA q t k n`: for every `2 < q` and `t < k`, there exists `N`
such that for all `n ≥ N`, `anticodeA q t k n` has maximum size among `(n, 2 * (k - t) - 1, k)_q`
constant-weight anticodes and every maximum-size `(n, 2 * (k - t) - 1, k)_q` anticode is monomially
equivalent to `anticodeA q t k n`. -/
theorem anticodeA_eventually_unique_maximum {q t k : ℕ} [NeZero q]
    (hq : 2 < q) (htk : t < k) :
    ∃ N : ℕ, ∀ n ≥ N, IsMaxSizeCWAnticode (anticodeA q t k n) (2 * (k - t) - 1) k ∧
      ∀ B : Finset (Fin n → ZMod q), IsMaxSizeCWAnticode B (2 * (k - t) - 1) k →
        AreCodesEquiv (anticodeA q t k n) B := by
  refine ⟨(q - 1) ^ t * (k - t - 1) ^ 2 * k.choose (k / 2) + 2 * k - t - 2 + 1, fun n hn ↦ ?_⟩
  have hgt : (q - 1) ^ t * (k - t - 1) ^ 2 * k.choose (k / 2) + 2 * k - t - 2 < n := by omega
  have hmax := anticodeA_maximum_size_of_gt hq htk hgt
  exact ⟨hmax, fun B hB ↦ anticodeA_unique_maximum_of_gt hq htk hgt hB.isCWAnticode
    (le_antisymm (hmax.card_le hB.isCWAnticode) (hB.card_le hmax.isCWAnticode))⟩

end OddAnticodeUniqueness

/-! ### 4. Joint `[Nontrivial]` non-vacuity witness -/

section Witnesses

/-- Concrete `[Nontrivial]` witness certifying `anticodeA'_unique_maximum_of_gt` on
`Fin 7 → ZMod 3` (`q = 3, t = 1, k = 2, n = 7`), `anticodeA_unique_maximum_of_gt` at `q = 3` on
`Fin 5 → ZMod 3` (`t = 0, k = 2, n = 5`), and `anticodeA_unique_maximum_of_gt_three` at `q = 4` on
`Fin 5 → ZMod 4` (`t = 0, k = 2, n = 5`). -/
theorem anticode_uniqueness_nonvacuity_witness :
    let B₇ := (weightShell (Fin 7) (ZMod 3) 2).filter
      fun x ↦ ∀ i ∈ ({4} : Finset (Fin 7)), x i = (2 : ZMod 3)
    let B₅_3 := (weightShell (Fin 5) (ZMod 3) 2).filter
      fun x ↦ (∀ i ∈ (∅ : Finset (Fin 5)), x i = 1) ∧ x 3 ≠ 0
    let B₅_4 := (weightShell (Fin 5) (ZMod 4) 2).filter
      fun x ↦ (∀ i ∈ (∅ : Finset (Fin 5)), x i = 1) ∧ x 2 ≠ 0
    Nontrivial (Fin 7 → ZMod 3) ∧ Nontrivial (Fin 5 → ZMod 3) ∧ Nontrivial (Fin 5 → ZMod 4) ∧
      IsMaxSizeCWAnticode B₇ 2 2 ∧ AreCodesEquiv (anticodeA' 3 1 2 7) B₇ ∧
      (∀ C : Finset (Fin 7 → ZMod 3), IsMaxSizeCWAnticode C 2 2 → AreCodesEquiv B₇ C) ∧
      IsMaxSizeCWAnticode B₅_3 3 2 ∧ AreCodesEquiv (anticodeA 3 0 2 5) B₅_3 ∧
      (∀ C : Finset (Fin 5 → ZMod 3), IsMaxSizeCWAnticode C 3 2 → AreCodesEquiv B₅_3 C) ∧
      IsMaxSizeCWAnticode B₅_4 3 2 ∧ AreCodesEquiv (anticodeA 4 0 2 5) B₅_4 ∧
      (∀ C : Finset (Fin 5 → ZMod 4), IsMaxSizeCWAnticode C 3 2 → AreCodesEquiv B₅_4 C) := by
  dsimp only
  have heq7 := areCodesEquiv_wordTStar_of_fixed_core (q := 3) (t := 1) (k := 2) (n := 7)
    (by decide) (by decide) (T := ({4} : Finset (Fin 7))) (by decide)
    (c := fun _ ↦ (2 : ZMod 3)) (fun _ _ ↦ by decide)
  have hmax7_A' := anticodeA'_maximum_size_of_gt (q := 3) (t := 1) (k := 2) (n := 7)
    (by decide) (by decide) (by decide)
  have hmax7_B := heq7.isMaxSizeCWAnticode (anticodeA'_eq_wordTStar 3 1 2 7 ▸ hmax7_A')
  have huniq7 := anticodeA'_unique_maximum_of_gt (q := 3) (t := 1) (k := 2) (n := 7)
    (by decide) (by decide) (by decide) hmax7_B.isCWAnticode
    (heq7.card_eq.symm.trans (by rw [anticodeA'_eq_wordTStar]))
  have heq5_3 := areCodesEquiv_anticodeA_of_fixed_core (q := 3) (t := 0) (k := 2) (n := 5)
    (by decide) (by decide) (T := (∅ : Finset (Fin 5))) (by decide) (j₀ := 3) (by decide)
    (c := fun _ ↦ (1 : ZMod 3)) (fun _ h ↦ absurd h (Finset.notMem_empty _))
  have hmax5_3_A := anticodeA_maximum_size_of_gt (q := 3) (t := 0) (k := 2) (n := 5)
    (by decide) (by decide) (by decide)
  have hmax5_3_B := heq5_3.isMaxSizeCWAnticode hmax5_3_A
  have huniq5_3 := anticodeA_unique_maximum_of_gt (q := 3) (t := 0) (k := 2) (n := 5)
    (by decide) (by decide) (by decide) hmax5_3_B.isCWAnticode heq5_3.card_eq.symm
  have heq5_4 := areCodesEquiv_anticodeA_of_fixed_core (q := 4) (t := 0) (k := 2) (n := 5)
    (by decide) (by decide) (T := (∅ : Finset (Fin 5))) (by decide) (j₀ := 2) (by decide)
    (c := fun _ ↦ (1 : ZMod 4)) (fun _ h ↦ absurd h (Finset.notMem_empty _))
  have hmax5_4_A := anticodeA_maximum_size_of_gt (q := 4) (t := 0) (k := 2) (n := 5)
    (by decide) (by decide) (by decide)
  have hmax5_4_B := heq5_4.isMaxSizeCWAnticode hmax5_4_A
  have huniq5_4 := anticodeA_unique_maximum_of_gt_three (q := 4) (t := 0) (k := 2) (n := 5)
    (by decide) (by decide) (by decide) hmax5_4_B.isCWAnticode heq5_4.card_eq.symm
  have : Fact (1 < 4) := ⟨by decide⟩
  exact ⟨inferInstance, inferInstance, inferInstance,
    hmax7_B, huniq7, fun C hC ↦ areCodesEquiv_of_isMaxSizeCWAnticode_even
      (by decide) (by decide) (by decide) hmax7_B hC,
    hmax5_3_B, huniq5_3, fun C hC ↦ areCodesEquiv_of_isMaxSizeCWAnticode_odd
      (by decide) (by decide) (by decide) hmax5_3_B hC,
    hmax5_4_B, huniq5_4, fun C hC ↦ areCodesEquiv_of_isMaxSizeCWAnticode_odd
      (by decide) (by decide) (by decide) hmax5_4_B hC⟩

end Witnesses

end Papers.arxiv_2503_15116
