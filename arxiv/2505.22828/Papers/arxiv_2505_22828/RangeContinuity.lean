module

public import Papers.arxiv_2505_22828.CoxeterStep
public import Papers.arxiv_2505_22828.CyclicRotation
public import Papers.arxiv_2505_22828.FinRotateStep
public import Papers.arxiv_2505_22828.MinimumDescent

import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Continuity of the Descent Statistic on Conjugacy Classes

This module formalizes Section 3.3 (`\ref{aa}`), the gap-closing lemma, and the main range
theorem (`\ref{bigthm}`) from Yisca Kares, *The Range of The Des Statistic for Conjugacy Classes in
$S_n$*, `arXiv:2505.22828` (`main.tex`, lines 265–280 and 545–616),
working directly on `Equiv.Perm (Fin n)` and `ConjClasses (Equiv.Perm (Fin n))`, under the paper's
standing conventions ($1 \le i \le n - 1$ for Coxeter generators `transposition i` and
$C \ne \{e\}$ for non-identity classes, with the identity class covered separately as $\{0\}$).

## Main declarations

* `Papers.arxiv_2505_22828.apply_last_lt_apply_zero_of_conj_descentCount_add_two`: preservation
  of `σ (Fin.last _) < σ 0` under a conjugation step by `transposition i` that increases
  `descentCount` by `2`.
* `Papers.arxiv_2505_22828.exists_conj_descentCount_eq_succ_of_add_two`: gap-closing algorithm
  producing a conjugate `σ₁` with `σ₁.descentCount = σ₀.descentCount + 1` whenever conjugating
  `σ₀` by `transposition i` increases `descentCount` by `2`.
* `Papers.arxiv_2505_22828.descentCount_image_conjClass_of_ne_one`,
  `Papers.arxiv_2505_22828.descentCount_image_conjClass_eq_Icc`,
  `Papers.arxiv_2505_22828.descentCount_finsetImage_conjClass_eq_Icc`,
  `Papers.arxiv_2505_22828.descentCount_image_conjClass`: main range theorem proving that for
  every non-identity conjugacy class `C` in `Equiv.Perm (Fin n)` with maximum descent count `M`,
  the image `Equiv.Perm.descentCount '' C.carrier` equals `Set.Icc 1 M` (and `Finset.Icc 1 M` in
  finset form), while the identity class has image `{0}`.
* `Papers.arxiv_2505_22828.conjClass_3_2_fin5_range`: intended-domain witness on
  `Equiv.Perm (Fin 5)` for the cycle-type `{3, 2}` conjugacy class, exhibiting `M = 3`,
  `descentCount '' C.carrier = Set.Icc 1 3`, a gap-2 conjugation step `1 → 3`, and its
  gap-closing witness attaining `2`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2505.22828`), Section 3.3 and
Section 3 (`\ref{bigthm}`):

- : `Papers.arxiv_2505_22828.apply_last_lt_apply_zero_of_conj_descentCount_add_two`.
- : `Papers.arxiv_2505_22828.exists_conj_descentCount_eq_succ_of_add_two`,
  `Papers.arxiv_2505_22828.descentCount_image_conjClass_of_ne_one`,
  `Papers.arxiv_2505_22828.descentCount_image_conjClass_eq_Icc`,
  `Papers.arxiv_2505_22828.descentCount_finsetImage_conjClass_eq_Icc`,
  `Papers.arxiv_2505_22828.descentCount_image_conjClass`, and
  `Papers.arxiv_2505_22828.conjClass_3_2_fin5_range`.

## Formalization Notes

None (the index and degree repairs to  and  are established in
`Papers.arxiv_2505_22828.FinRotateStep` and `Papers.arxiv_2505_22828.CoxeterStep`).
-/

public section

namespace Papers.arxiv_2505_22828

open Equiv Equiv.Perm TauCeti.BraidGroup

section GapClosing

open Fin.NatCast

@[local simp]
private lemma transposition_inv {n : ℕ} (i : Fin (n - 1)) :
    (transposition i)⁻¹ = transposition i :=
  inv_eq_of_mul_eq_one_right (transposition_mul_self i)

private lemma finRotate_pow_apply {m : ℕ} (k : ℕ) (x : Fin (m + 1)) :
    ((finRotate (m + 1)) ^ k) x = x + (k : Fin (m + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih, finRotate_apply, Nat.cast_add, Nat.cast_one, add_assoc]

private lemma finRotate_zpow_apply {m : ℕ} (k : ℕ) (x : Fin (m + 1)) :
    ((finRotate (m + 1)) ^ (k : ℤ)) x = x + (k : Fin (m + 1)) := by
  rw [zpow_natCast, finRotate_pow_apply]

private lemma finRotate_neg_zpow_apply {m : ℕ} (k : ℕ) (x : Fin (m + 1)) :
    ((finRotate (m + 1)) ^ (-(k : ℤ))) x = x - (k : Fin (m + 1)) := by
  rw [zpow_neg, zpow_natCast, Perm.inv_eq_iff_eq, finRotate_pow_apply, sub_add_cancel]

private lemma finRotate_zpow_conj_apply {m : ℕ} (π : Perm (Fin (m + 1))) (k : ℕ)
    (x : Fin (m + 1)) :
    ((finRotate (m + 1)) ^ (-(k : ℤ)) * π * (finRotate (m + 1)) ^ (k : ℤ)) x =
      π (x + (k : Fin (m + 1))) - (k : Fin (m + 1)) := by
  rw [Perm.mul_apply, Perm.mul_apply, finRotate_zpow_apply, finRotate_neg_zpow_apply]

/-- If `σ ⟨n - 1, _⟩ < σ ⟨0, _⟩` and conjugating `σ` by `transposition i` increases
`descentCount` by `2`, then the conjugate satisfies the same endpoint inequality. -/
theorem apply_last_lt_apply_zero_of_conj_descentCount_add_two {n : ℕ} (hn : 2 ≤ n)
    (σ : Perm (Fin n)) (i : Fin (n - 1))
    (hlast : σ ⟨n - 1, by omega⟩ < σ ⟨0, by omega⟩)
    (h : ((transposition i)⁻¹ * σ * transposition i).descentCount = σ.descentCount + 2) :
    ((transposition i)⁻¹ * σ * transposition i) ⟨n - 1, by omega⟩ <
      ((transposition i)⁻¹ * σ * transposition i) ⟨0, by omega⟩ := by
  let σᵢ : Perm (Fin n) := (transposition i)⁻¹ * σ * transposition i
  let zero : Fin n := ⟨0, by omega⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  obtain ⟨hD0, hsucc, hinv_lt⟩ :=
    conjSwapOverlap_eq_zero_and_inv_succ_of_descentCount_add_two σ i h
  have hzero_lt_last : zero < last := Fin.lt_def.mpr (by dsimp [zero, last]; omega)
  by_cases hi0 : (i : ℕ) = 0
  · have hn3 : 3 ≤ n := by
      have hle := descentCount_le_pred σᵢ
      change σᵢ.descentCount = σ.descentCount + 2 at h
      omega
    have hlast_ne1 : last ≠ strand i := by
      rw [ne_eq, Fin.ext_iff, val_strand]
      dsimp [last]; omega
    have hlast_ne2 : last ≠ strandSucc i := by
      rw [ne_eq, Fin.ext_iff, val_strandSucc]
      dsimp [last]; omega
    have hσᵢ_last : σᵢ last = transposition i (σ last) := by
      change ((transposition i)⁻¹ * σ * transposition i) last = transposition i (σ last)
      rw [transposition_inv, Perm.mul_apply, Perm.mul_apply, transposition_eq_swap,
        Equiv.swap_apply_of_ne_of_ne hlast_ne1 hlast_ne2]
    have hσlast_ne : σ last ≠ strand i := by
      intro heq
      have hinv : σ⁻¹ (strand i) = last := σ.symm_apply_eq.mpr heq.symm
      have hlt_n := (σ⁻¹ (strandSucc i)).isLt
      have hlast_val : (last : ℕ) = n - 1 := rfl
      rw [hinv, hlast_val] at hsucc
      omega
    have hle_last : σᵢ last ≤ σ last := by
      rw [hσᵢ_last, Fin.le_def, val_transposition_apply]
      have hne_val : (σ last : ℕ) ≠ (i : ℕ) := fun hval ↦
        hσlast_ne (Fin.ext (by rw [val_strand]; exact hval))
      rw [ite_eq_right hne_val]
      split_ifs <;> omega
    have h_ab : σ (strand i) < σ (strandSucc i) :=
      apply_strand_lt_apply_strandSucc_of_descentCount_add_two_of_endpoint σ i h (Or.inl hi0)
    have hzero_eq : zero = strand i := Fin.ext (by dsimp [zero]; rw [val_strand, hi0])
    have hσᵢ_zero : σᵢ zero = σ (strandSucc i) := by
      have hconj_eq : σᵢ = transposition i * σ * (transposition i)⁻¹ := by
        dsimp [σᵢ]; rw [transposition_inv]
      rw [hconj_eq, hzero_eq]
      exact (conj_transposition_card_zero σ i hD0).1
    have h_zero_lt : σ zero < σ (strandSucc i) := by
      rw [hzero_eq]
      exact h_ab
    exact lt_of_le_of_lt hle_last ((hlast.trans h_zero_lt).trans_eq hσᵢ_zero.symm)
  · by_cases hin : (i : ℕ) + 2 = n
    · have hn3 : 3 ≤ n := by
        have hle := descentCount_le_pred σᵢ
        change σᵢ.descentCount = σ.descentCount + 2 at h
        omega
      have hzero_ne1 : zero ≠ strand i := by
        rw [ne_eq, Fin.ext_iff, val_strand]
        dsimp [zero]; omega
      have hzero_ne2 : zero ≠ strandSucc i := by
        rw [ne_eq, Fin.ext_iff, val_strandSucc]
        dsimp [zero]; omega
      have hσᵢ_zero : σᵢ zero = transposition i (σ zero) := by
        change ((transposition i)⁻¹ * σ * transposition i) zero = transposition i (σ zero)
        rw [transposition_inv, Perm.mul_apply, Perm.mul_apply, transposition_eq_swap,
          Equiv.swap_apply_of_ne_of_ne hzero_ne1 hzero_ne2]
      have hσzero_ne : σ zero ≠ strandSucc i := by
        intro heq
        have hinv : σ⁻¹ (strandSucc i) = zero := σ.symm_apply_eq.mpr heq.symm
        have hzero_val : (zero : ℕ) = 0 := rfl
        rw [hinv, hzero_val] at hsucc
        omega
      have hle_zero : σ zero ≤ σᵢ zero := by
        rw [hσᵢ_zero, Fin.le_def, val_transposition_apply]
        have hne_val : (σ zero : ℕ) ≠ (i : ℕ) + 1 := fun hval ↦
          hσzero_ne (Fin.ext (by rw [val_strandSucc]; exact hval))
        split_ifs with h1
        · omega
        · rfl
      have h_ab : σ (strand i) < σ (strandSucc i) :=
        apply_strand_lt_apply_strandSucc_of_descentCount_add_two_of_endpoint σ i h (Or.inr hin)
      have hlast_eq : last = strandSucc i :=
        Fin.ext (by dsimp [last]; rw [val_strandSucc]; omega)
      have hσᵢ_last : σᵢ last = σ (strand i) := by
        have hconj_eq : σᵢ = transposition i * σ * (transposition i)⁻¹ := by
          dsimp [σᵢ]; rw [transposition_inv]
        rw [hconj_eq, hlast_eq]
        exact (conj_transposition_card_zero σ i hD0).2.1
      have h_last_lt : σ (strand i) < σ last := by
        rw [hlast_eq]
        exact h_ab
      exact lt_of_lt_of_le (hσᵢ_last ▸ h_last_lt.trans hlast) hle_zero
    · have hi_pos : 0 < (i : ℕ) := Nat.pos_of_ne_zero hi0
      have hi_lt : (i : ℕ) + 2 < n := by have := i.isLt; omega
      have hzero_ne1 : zero ≠ strand i := by
        rw [ne_eq, Fin.ext_iff, val_strand]; dsimp [zero]; omega
      have hzero_ne2 : zero ≠ strandSucc i := by
        rw [ne_eq, Fin.ext_iff, val_strandSucc]; dsimp [zero]; omega
      have hlast_ne1 : last ≠ strand i := by
        rw [ne_eq, Fin.ext_iff, val_strand]; dsimp [last]; omega
      have hlast_ne2 : last ≠ strandSucc i := by
        rw [ne_eq, Fin.ext_iff, val_strandSucc]; dsimp [last]; omega
      have hσᵢ_zero : σᵢ zero = transposition i (σ zero) := by
        change ((transposition i)⁻¹ * σ * transposition i) zero = transposition i (σ zero)
        rw [transposition_inv, Perm.mul_apply, Perm.mul_apply, transposition_eq_swap,
          Equiv.swap_apply_of_ne_of_ne hzero_ne1 hzero_ne2]
      have hσᵢ_last : σᵢ last = transposition i (σ last) := by
        change ((transposition i)⁻¹ * σ * transposition i) last = transposition i (σ last)
        rw [transposition_inv, Perm.mul_apply, Perm.mul_apply, transposition_eq_swap,
          Equiv.swap_apply_of_ne_of_ne hlast_ne1 hlast_ne2]
      by_contra hnotlt
      have hne_vals : σᵢ last ≠ σᵢ zero := σᵢ.injective.ne hzero_lt_last.ne'
      have hrev_lt : σᵢ zero < σᵢ last := lt_of_le_of_ne (not_lt.mp hnotlt) hne_vals.symm
      rw [hσᵢ_zero, hσᵢ_last] at hrev_lt
      obtain ⟨hlast_s, hzero_s⟩ := eq_strand_of_transposition_lt hlast hrev_lt
      have hinv1 : σ⁻¹ (strand i) = last := σ.symm_apply_eq.mpr hlast_s.symm
      have hinv2 : σ⁻¹ (strandSucc i) = zero := σ.symm_apply_eq.mpr hzero_s.symm
      rw [hinv1, hinv2] at hinv_lt
      exact lt_asymm hinv_lt hzero_lt_last

/-- Gap-closing lemma: if `2 ≤ n` and conjugating `σ₀ : Perm (Fin n)` by `transposition i`
increases `descentCount` by `2`, then there exists a permutation `σ₁` conjugate to `σ₀` with
`σ₁.descentCount = σ₀.descentCount + 1`. -/
theorem exists_conj_descentCount_eq_succ_of_add_two {n : ℕ} (hn : 2 ≤ n)
    (σ₀ : Perm (Fin n)) (i : Fin (n - 1))
    (h : ((transposition i)⁻¹ * σ₀ * transposition i).descentCount = σ₀.descentCount + 2) :
    ∃ σ₁ : Perm (Fin n), IsConj σ₀ σ₁ ∧ σ₁.descentCount = σ₀.descentCount + 1 := by
  by_cases hwt : ∃ t : Fin (n - 1), σ₀ = (finRotate n) ^ ((t : ℕ) + 1)
  · obtain ⟨t, rfl⟩ := hwt
    have hdes1 : ((finRotate n) ^ ((t : ℕ) + 1)).descentCount = 1 :=
      descentCount_finRotate_pow hn (by omega) (by have := t.isLt; omega)
    have hle := descentCount_le_pred
      ((transposition i)⁻¹ * ((finRotate n) ^ ((t : ℕ) + 1)) * transposition i)
    have hn4 : 4 ≤ n := by omega
    refine ⟨(transposition t)⁻¹ * ((finRotate n) ^ ((t : ℕ) + 1)) * transposition t, ?_, ?_⟩
    · exact isConj_iff.mpr ⟨(transposition t)⁻¹, by rw [inv_inv]⟩
    · exact descentCount_conj_transposition_finRotate_pow hn4 t
  · obtain ⟨hD0, hsucc, hinv_lt⟩ :=
      conjSwapOverlap_eq_zero_and_inv_succ_of_descentCount_add_two σ₀ i h
    have hcon₀ : AreConsecutiveFin (σ₀⁻¹ (strand i)) (σ₀⁻¹ (strandSucc i)) :=
      (areConsecutiveFin_iff _ _).mpr (Or.inl hsucc.symm)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hne_end : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by
      rw [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last]
      omega
    rcases (σ₀.injective.ne hne_end).lt_or_gt with hlt | hgt
    · let k : ℕ := min (σ₀⁻¹ (strand i) : ℕ) (σ₀⁻¹ (strandSucc i) : ℕ) + 1
      let σ₁ : Perm (Fin (m + 2)) :=
        (finRotate (m + 2)) ^ (-(k : ℤ)) * σ₀ * (finRotate (m + 2)) ^ (k : ℤ)
      have hcdes_eq : σ₁.circDescentCount = σ₁.descentCount :=
        circDescentCount_conj_finRotate_min_eq_descentCount σ₀ i hD0 hcon₀ hinv_lt
      have hcdes_inv : σ₁.circDescentCount = σ₀.circDescentCount :=
        circDescentCount_conj_finRotate_zpow σ₀ k
      have hcdes₀ : σ₀.circDescentCount = σ₀.descentCount + 1 := by
        rw [circDescentCount_eq_descentCount_add, ite_eq_left hlt]
      refine ⟨σ₁, isConj_iff.mpr ⟨(finRotate (m + 2)) ^ (-(k : ℤ)), ?_⟩, ?_⟩
      · rw [← zpow_neg, neg_neg]
      · linarith
    · let σ₂ : Perm (Fin (m + 2)) := (transposition i)⁻¹ * σ₀ * transposition i
      have hσ₂_last : σ₂ (Fin.last (m + 1)) < σ₂ 0 := by
        have hgt' : σ₀ ⟨m + 2 - 1, by omega⟩ < σ₀ ⟨0, by omega⟩ := hgt
        exact apply_last_lt_apply_zero_of_conj_descentCount_add_two (by omega) σ₀ i hgt' h
      have hswap := conj_transposition_card_zero σ₀ i hD0
      have hσ₂_eq : σ₂ = transposition i * σ₀ * (transposition i)⁻¹ := by
        dsimp [σ₂]
        rw [transposition_inv]
      have heq1 : σ₂ (strand i) = σ₀ (strandSucc i) := hσ₂_eq ▸ hswap.1
      have heq2 : σ₂ (strandSucc i) = σ₀ (strand i) := hσ₂_eq ▸ hswap.2.1
      have hD₂ : (conjSwapOverlap σ₂ i).card = 0 := by
        have heq_set : conjSwapOverlap σ₂ i = conjSwapOverlap σ₀ i := by
          ext x
          rw [mem_conjSwapOverlap_iff, mem_conjSwapOverlap_iff, heq1, heq2,
            or_comm (a := x = σ₀ (strandSucc i))]
        rw [heq_set, hD0]
      have hinv₂_a : σ₂⁻¹ (strand i) = σ₀⁻¹ (strandSucc i) := by
        have hact : σ₂ (σ₀⁻¹ (strandSucc i)) = strand i := hσ₂_eq ▸ hswap.2.2.2.1
        exact σ₂.symm_apply_eq.mpr hact.symm
      have hinv₂_b : σ₂⁻¹ (strandSucc i) = σ₀⁻¹ (strand i) := by
        have hact : σ₂ (σ₀⁻¹ (strand i)) = strandSucc i := hσ₂_eq ▸ hswap.2.2.1
        exact σ₂.symm_apply_eq.mpr hact.symm
      have hcon₂ : AreConsecutiveFin (σ₂⁻¹ (strand i)) (σ₂⁻¹ (strandSucc i)) := by
        rw [hinv₂_a, hinv₂_b, areConsecutiveFin_comm]
        exact hcon₀
      have hinv₂_lt : σ₂⁻¹ (strandSucc i) < σ₂⁻¹ (strand i) := by
        rw [hinv₂_a, hinv₂_b]
        exact hinv_lt
      let k : ℕ := min (σ₂⁻¹ (strand i) : ℕ) (σ₂⁻¹ (strandSucc i) : ℕ) + 1
      let σ₁ : Perm (Fin (m + 2)) :=
        (finRotate (m + 2)) ^ (-(k : ℤ)) * σ₂ * (finRotate (m + 2)) ^ (k : ℤ)
      have hcdes_eq : σ₁.circDescentCount = σ₁.descentCount + 1 :=
        circDescentCount_conj_finRotate_min_eq_descentCount_add_one σ₂ i hD₂ hcon₂ hinv₂_lt
      have hcdes_inv : σ₁.circDescentCount = σ₂.circDescentCount :=
        circDescentCount_conj_finRotate_zpow σ₂ k
      have hcdes₂ : σ₂.circDescentCount = σ₂.descentCount := by
        rw [circDescentCount_eq_descentCount_add, ite_eq_right (not_lt_of_gt hσ₂_last), add_zero]
      have hconj₀₂ : IsConj σ₀ σ₂ :=
        isConj_iff.mpr ⟨(transposition i)⁻¹, by rw [inv_inv]⟩
      have hconj₂₁ : IsConj σ₂ σ₁ :=
        isConj_iff.mpr ⟨(finRotate (m + 2)) ^ (-(k : ℤ)), by rw [← zpow_neg, neg_neg]⟩
      refine ⟨σ₁, hconj₀₂.trans hconj₂₁, ?_⟩
      change σ₂.descentCount = σ₀.descentCount + 2 at h
      omega

end GapClosing

/-! ### Full range of `descentCount` on conjugacy classes -/

section MainTheorem

private lemma exists_descentCount_eq_of_conj_wordProd {n : ℕ} (ω : List (Fin (n - 1)))
    (π : Perm (Fin n)) {d : ℕ} (hd1 : π.descentCount ≤ d)
    (hd2 : d ≤ ((ω.map transposition).prod * π * ((ω.map transposition).prod)⁻¹).descentCount) :
    ∃ ρ : Perm (Fin n), IsConj π ρ ∧ ρ.descentCount = d := by
  induction ω with
  | nil =>
    simp only [List.map_nil, List.prod_nil, inv_one, one_mul, mul_one] at hd2
    exact ⟨π, IsConj.refl π, le_antisymm hd1 hd2⟩
  | cons a ω ih =>
    let g' : Perm (Fin n) := (ω.map transposition).prod
    let π' : Perm (Fin n) := g' * π * g'⁻¹
    let τ' : Perm (Fin n) := (transposition a)⁻¹ * π' * transposition a
    have hτ'_eq :
        (((a :: ω).map transposition).prod * π * (((a :: ω).map transposition).prod)⁻¹) = τ' := by
      dsimp [τ', π', g']
      rw [List.map_cons, List.prod_cons, mul_inv_rev, transposition_inv]
      simp only [mul_assoc]
    rw [hτ'_eq] at hd2
    by_cases hd_le : d ≤ π'.descentCount
    · exact ih hd_le
    · have hlt : π'.descentCount < d := lt_of_not_ge hd_le
      have hstep : Int.natAbs ((τ'.descentCount : ℤ) - π'.descentCount) ≤ 2 :=
        natAbs_sub_descentCount_conj_transposition_le_two π' a
      have hτ'_le : τ'.descentCount ≤ π'.descentCount + 2 := by omega
      have hconj_π' : IsConj π π' := isConj_iff.mpr ⟨g', rfl⟩
      have hconj_τ' : IsConj π' τ' :=
        isConj_iff.mpr ⟨(transposition a)⁻¹, by rw [inv_inv]⟩
      rcases (show d = π'.descentCount + 1 ∨ d = π'.descentCount + 2 by omega) with rfl | rfl
      · by_cases hτ'2 : τ'.descentCount = π'.descentCount + 2
        · have hn2 : 2 ≤ n := by have := a.isLt; omega
          obtain ⟨ρ, hconj_ρ, hdes_ρ⟩ :=
            exists_conj_descentCount_eq_succ_of_add_two hn2 π' a hτ'2
          exact ⟨ρ, hconj_π'.trans hconj_ρ, hdes_ρ⟩
        · refine ⟨τ', hconj_π'.trans hconj_τ', by omega⟩
      · exact ⟨τ', hconj_π'.trans hconj_τ', by omega⟩

/-- For every non-identity conjugacy class `C` in `Equiv.Perm (Fin n)`, letting
`M := sSup (Equiv.Perm.descentCount '' C.carrier)`, we have `1 ≤ M`,
`M ∈ Equiv.Perm.descentCount '' C.carrier`, and
`Equiv.Perm.descentCount '' C.carrier = Set.Icc 1 M`. -/
theorem descentCount_image_conjClass_of_ne_one {n : ℕ} {C : ConjClasses (Perm (Fin n))}
    (hC : C ≠ ConjClasses.mk 1) :
    let M : ℕ := sSup (Equiv.Perm.descentCount '' C.carrier)
    1 ≤ M ∧ M ∈ Equiv.Perm.descentCount '' C.carrier ∧
      Equiv.Perm.descentCount '' C.carrier = Set.Icc 1 M := by
  intro M
  obtain ⟨hge1, π₀, hπ₀_mem, hπ₀_des⟩ := min_descentCount_eq_one hC
  have hne : (Equiv.Perm.descentCount '' C.carrier).Nonempty := ⟨1, π₀, hπ₀_mem, hπ₀_des⟩
  have hbdd : BddAbove (Equiv.Perm.descentCount '' C.carrier) := by
    refine ⟨n - 1, ?_⟩
    rintro _ ⟨σ, _, rfl⟩
    exact descentCount_le_pred σ
  have hM_mem : M ∈ Equiv.Perm.descentCount '' C.carrier := Nat.sSup_mem hne hbdd
  have h1_le_M : 1 ≤ M := le_csSup hbdd ⟨π₀, hπ₀_mem, hπ₀_des⟩
  obtain ⟨σ, hσ_mem, hσ_des⟩ := Nat.sSup_mem hne hbdd
  have hconj : IsConj π₀ σ := by
    rw [ConjClasses.mem_carrier_iff_mk_eq] at hπ₀_mem hσ_mem
    exact ConjClasses.mk_eq_mk_iff_isConj.mp (hπ₀_mem.trans hσ_mem.symm)
  obtain ⟨α, hα⟩ := isConj_iff.mp hconj
  obtain ⟨ω, _, hω⟩ := (TauCeti.permCoxeterSystem n).exists_isReduced α
  rw [TauCeti.permCoxeterSystem_wordProd] at hω
  have himg : Equiv.Perm.descentCount '' C.carrier = Set.Icc 1 M := by
    ext d
    rw [Set.mem_Icc]
    constructor
    · rintro ⟨τ, hτ_mem, rfl⟩
      exact ⟨hge1 τ hτ_mem, le_csSup hbdd ⟨τ, hτ_mem, rfl⟩⟩
    · rintro ⟨hd1, hd2⟩
      have hd1' : π₀.descentCount ≤ d := hπ₀_des ▸ hd1
      have hd2' :
          d ≤ ((ω.map transposition).prod * π₀ * ((ω.map transposition).prod)⁻¹).descentCount := by
        rw [← hω, hα, hσ_des]
        exact hd2
      obtain ⟨ρ, hconj_ρ, hdes_ρ⟩ := exists_descentCount_eq_of_conj_wordProd ω π₀ hd1' hd2'
      have hρ_mem : ρ ∈ C.carrier := by
        rw [ConjClasses.mem_carrier_iff_mk_eq] at hπ₀_mem ⊢
        exact (ConjClasses.mk_eq_mk_iff_isConj.mpr hconj_ρ.symm).trans hπ₀_mem
      exact ⟨ρ, hρ_mem, hdes_ρ⟩
  exact ⟨h1_le_M, hM_mem, himg⟩

/-- For every non-identity conjugacy class `C` in `Equiv.Perm (Fin n)`, the image of `C.carrier`
under `descentCount` equals `Set.Icc 1 (sSup (Equiv.Perm.descentCount '' C.carrier))`. -/
theorem descentCount_image_conjClass_eq_Icc {n : ℕ} {C : ConjClasses (Perm (Fin n))}
    (hC : C ≠ ConjClasses.mk 1) :
    Equiv.Perm.descentCount '' C.carrier =
      Set.Icc 1 (sSup (Equiv.Perm.descentCount '' C.carrier)) :=
  (descentCount_image_conjClass_of_ne_one hC).2.2

/-- Finset form of the conjugacy-class descent range theorem: for every non-identity
`π : Perm (Fin n)`, the image under `descentCount` of all permutations sharing the cycle type of
`π` equals `Finset.Icc 1 (S.sup Equiv.Perm.descentCount)`. -/
theorem descentCount_finsetImage_conjClass_eq_Icc {n : ℕ} {π : Perm (Fin n)} (hπ : π ≠ 1) :
    let S : Finset (Perm (Fin n)) := Finset.univ.filter fun σ ↦ σ.cycleType = π.cycleType
    S.image Equiv.Perm.descentCount = Finset.Icc 1 (S.sup Equiv.Perm.descentCount) := by
  intro S
  have hC : ConjClasses.mk π ≠ ConjClasses.mk 1 := by
    intro h
    exact hπ (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h))
  obtain ⟨_, hM_mem, himg⟩ := descentCount_image_conjClass_of_ne_one hC
  obtain ⟨σmax, hσmax_mem, hσmax_des⟩ := hM_mem
  have hS_iff : ∀ σ : Perm (Fin n), σ ∈ S ↔ σ ∈ (ConjClasses.mk π).carrier := by
    intro σ
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ σ),
      ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff_cycleType_eq]
  have hsup_eq : S.sup Equiv.Perm.descentCount =
      sSup (Equiv.Perm.descentCount '' (ConjClasses.mk π).carrier) := by
    refine le_antisymm ?_ ?_
    · rw [Finset.sup_le_iff]
      intro σ hσ
      have hmem : σ.descentCount ∈ Equiv.Perm.descentCount '' (ConjClasses.mk π).carrier :=
        ⟨σ, (hS_iff σ).mp hσ, rfl⟩
      rw [himg, Set.mem_Icc] at hmem
      exact hmem.2
    · rw [← hσmax_des]
      exact Finset.le_sup ((hS_iff σmax).mpr hσmax_mem)
  rw [hsup_eq]
  ext d
  rw [Finset.mem_image, Finset.mem_Icc, ← Set.mem_Icc, ← himg]
  refine ⟨?_, ?_⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨σ, (hS_iff σ).mp hσ, rfl⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨σ, (hS_iff σ).mpr hσ, rfl⟩

/-- Complete dichotomy for the `descentCount` image of any conjugacy class `C` in
`Equiv.Perm (Fin n)`: the identity class has image `{0}`, while every non-identity class has image
`Set.Icc 1 M` with `M := sSup (Equiv.Perm.descentCount '' C.carrier)`. -/
theorem descentCount_image_conjClass {n : ℕ} (C : ConjClasses (Perm (Fin n))) :
    (C = ConjClasses.mk 1 ∧ Equiv.Perm.descentCount '' C.carrier = {0}) ∨
      (C ≠ ConjClasses.mk 1 ∧
        Equiv.Perm.descentCount '' C.carrier =
          Set.Icc 1 (sSup (Equiv.Perm.descentCount '' C.carrier))) := by
  by_cases hC : C = ConjClasses.mk 1
  · exact Or.inl ⟨hC, hC ▸ image_descentCount_carrier_mk_one n⟩
  · exact Or.inr ⟨hC, descentCount_image_conjClass_eq_Icc hC⟩

end MainTheorem

/-! ### Intended-domain non-vacuity check on `Equiv.Perm (Fin 5)` -/

section NonVacuity

/-- Intended-domain witness on `Equiv.Perm (Fin 5)` for the conjugacy class `C` of
`(0 1 2) * (3 4)` (cycle type `{3, 2}`): verifies `M = 3`, `descentCount '' C.carrier =
Set.Icc 1 3`, an explicit gap-2 conjugation step `σ₀ → σ₂` (`1 → 3`) inside `C`, and its
gap-closing witness `σ₁ ∈ C.carrier` attaining `descentCount = 2`. -/
theorem conjClass_3_2_fin5_range :
    let c3 : Perm (Fin 5) := ([0, 1, 2] : List (Fin 5)).formPerm
    let c2 : Perm (Fin 5) := Equiv.swap 3 4
    let gen : Perm (Fin 5) := c3 * c2
    let C : ConjClasses (Perm (Fin 5)) := ConjClasses.mk gen
    let σ₀ : Perm (Fin 5) := ([0, 2] : List (Fin 5)).formPerm * ([1, 4, 3] : List (Fin 5)).formPerm
    let σ₂ : Perm (Fin 5) := (transposition (n := 5) 0)⁻¹ * σ₀ * transposition (n := 5) 0
    let σ₁ : Perm (Fin 5) := (finRotate 5) ^ (-3 : ℤ) * σ₀ * (finRotate 5) ^ (3 : ℤ)
    gen.cycleType = {3, 2} ∧
      C ≠ ConjClasses.mk 1 ∧
      sSup (Equiv.Perm.descentCount '' C.carrier) = 3 ∧
      Equiv.Perm.descentCount '' C.carrier = Set.Icc 1 3 ∧
      σ₀ ∈ C.carrier ∧ σ₂ ∈ C.carrier ∧ σ₁ ∈ C.carrier ∧
      σ₀.descentCount = 1 ∧ σ₂.descentCount = 3 ∧ σ₁.descentCount = 2 := by
  intro c3 c2 gen C σ₀ σ₂ σ₁
  have hc3_cyc : c3.IsCycle := List.isCycle_formPerm (by decide) (by decide)
  have hc3_supp : c3.support = {0, 1, 2} := by
    rw [List.support_formPerm_of_nodup _ (by decide) (by intro x h; simp at h)]
    decide
  have hc3_type : c3.cycleType = {3} := by
    rw [hc3_cyc.cycleType, hc3_supp]
    decide
  have hc2_cyc : c2.IsCycle := isCycle_swap (by decide)
  have hc2_type : c2.cycleType = {2} := by
    rw [hc2_cyc.cycleType, card_support_swap (by decide)]
  have hdisj : Perm.Disjoint c3 c2 := by
    rw [Perm.disjoint_iff_eq_or_eq]
    intro x
    fin_cases x <;> decide
  have hgen_type : gen.cycleType = {3, 2} := by
    dsimp [gen]
    rw [Perm.Disjoint.cycleType_mul hdisj, hc3_type, hc2_type]
    rfl
  have hC_ne : C ≠ ConjClasses.mk 1 := by
    intro h
    have hconj : IsConj gen 1 := ConjClasses.mk_eq_mk_iff_isConj.mp h
    rw [isConj_one_left.mp hconj, cycleType_one] at hgen_type
    simp at hgen_type
  have hσ₀_vals : ∀ x : Fin 5, σ₀ x = ![2, 4, 0, 1, 3] x := by decide
  have hσ₀_des : σ₀.descentCount = 1 := by
    rw [descentCount_succ_eq_card_filter]
    decide
  have hσ₂_des : σ₂.descentCount = 3 := by
    rw [descentCount_succ_eq_card_filter]
    dsimp [σ₂]
    simp only [transposition_eq_swap_castSucc_succ]
    decide
  have hσ₁_des : σ₁.descentCount = 2 := by
    have hσ₁_vals : ∀ x : Fin 5, σ₁ x = ![3, 0, 4, 1, 2] x := by
      intro x
      change ((finRotate 5) ^ (-(3 : ℕ) : ℤ) * σ₀ * (finRotate 5) ^ ((3 : ℕ) : ℤ)) x =
        ![3, 0, 4, 1, 2] x
      rw [finRotate_zpow_conj_apply σ₀ 3 x]
      fin_cases x <;> decide
    rw [descentCount_succ_eq_card_filter]
    simp only [hσ₁_vals]
    decide
  have hconj_gen_σ₀ : IsConj gen σ₀ := by
    let g : Perm (Fin 5) := ([0, 1, 4, 2, 3] : List (Fin 5)).formPerm
    refine isConj_iff.mpr ⟨g, ?_⟩
    ext x
    fin_cases x <;> decide
  have hσ₀_mem : σ₀ ∈ C.carrier := by
    rw [ConjClasses.mem_carrier_iff_mk_eq]
    exact (ConjClasses.mk_eq_mk_iff_isConj.mpr hconj_gen_σ₀.symm)
  have hσ₂_mem : σ₂ ∈ C.carrier := by
    rw [ConjClasses.mem_carrier_iff_mk_eq]
    have h02 : IsConj σ₀ σ₂ := isConj_iff.mpr ⟨(transposition 0)⁻¹, by rw [inv_inv]⟩
    exact (ConjClasses.mk_eq_mk_iff_isConj.mpr (hconj_gen_σ₀.trans h02).symm)
  have hσ₁_mem : σ₁ ∈ C.carrier := by
    rw [ConjClasses.mem_carrier_iff_mk_eq]
    have h01 : IsConj σ₀ σ₁ :=
      isConj_iff.mpr ⟨(finRotate 5) ^ (-3 : ℤ), by rw [← zpow_neg, neg_neg]⟩
    exact (ConjClasses.mk_eq_mk_iff_isConj.mpr (hconj_gen_σ₀.trans h01).symm)
  have hle3 : ∀ τ ∈ C.carrier, τ.descentCount ≤ 3 := by
    intro τ hτ
    have hτ_le4 : τ.descentCount ≤ 4 := descentCount_le_pred τ
    by_contra hgt3
    have hτ_eq4 : τ.descentCount = 4 := by omega
    have hrev_des : (τ * Fin.revPerm).descentCount = 0 := by
      have hsum := descentCount_mul_revPerm_add τ
      omega
    have hτ_rev : τ = Fin.revPerm := by
      have hmul : τ * Fin.revPerm = 1 := Equiv.Perm.descentCount_eq_zero_iff.mp hrev_des
      calc τ = (τ * Fin.revPerm) * Fin.revPerm := by
            rw [mul_assoc]
            ext x
            simp [Fin.revPerm_apply]
        _ = Fin.revPerm := by rw [hmul, one_mul]
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hτ
    have hτ_type : τ.cycleType = {3, 2} :=
      (isConj_iff_cycleType_eq.mp hτ).trans hgen_type
    have hsupp_card : τ.support.card = 5 := by
      rw [← sum_cycleType, hτ_type]
      decide
    have hsupp_univ : τ.support = Finset.univ := Finset.eq_univ_of_card _ hsupp_card
    have h2_mem : (2 : Fin 5) ∈ τ.support := hsupp_univ ▸ Finset.mem_univ 2
    rw [mem_support, hτ_rev] at h2_mem
    exact h2_mem (by decide)
  have hM_eq : sSup (Equiv.Perm.descentCount '' C.carrier) = 3 := by
    refine le_antisymm (csSup_le ⟨3, σ₂, hσ₂_mem, hσ₂_des⟩ ?_) ?_
    · rintro _ ⟨τ, hτ, rfl⟩
      exact hle3 τ hτ
    · exact le_csSup ⟨3, by rintro _ ⟨τ, hτ, rfl⟩; exact hle3 τ hτ⟩ ⟨σ₂, hσ₂_mem, hσ₂_des⟩
  have himg_eq : Equiv.Perm.descentCount '' C.carrier = Set.Icc 1 3 := by
    rw [descentCount_image_conjClass_eq_Icc hC_ne, hM_eq]
  exact ⟨hgen_type, hC_ne, hM_eq, himg_eq, hσ₀_mem, hσ₂_mem, hσ₁_mem,
    hσ₀_des, hσ₂_des, hσ₁_des⟩

end NonVacuity

end Papers.arxiv_2505_22828
