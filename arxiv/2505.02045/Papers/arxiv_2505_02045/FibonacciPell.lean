module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyao Pan, "On two conjectures about
   pattern avoidance of cyclic permutations", arXiv:2505.02045,
   https://arxiv.org/abs/2505.02045. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02045.TwoAtSecond
public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Section 3: Enumeration of $\mathcal{A}_n(\tau, 4321; 213)$ (Fibonacci, Powers of Two, and Pell)

This module formalizes Section 3 of Junyao Pan's *On two conjectures about pattern avoidance of
cyclic permutations* (`arXiv:2505.02045`), including the first half of Conjecture
`\label{pan1-1}`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_02045.stdCyclePerm_after_two_eq_of_avoids_perm4321`:
  increasing suffix property after $2$ when avoiding $4321$ in one-line form and $213$ in standard
  cycle form.
- `Papers.arxiv_2505_02045.cyclicAvoidsCount_endsWith21_4321_213`:
  for any pattern $\tau = \tau_1 \cdots \tau_{k-2} 2 1$ ($k \ge 4$) and $n \ge 2$,
  $a_n(\tau, 4321; 213) = a_n(\tau^{-1}, 4321; 312) = F_{2n-3}$.
- `Papers.arxiv_2505_02045.cyclicAvoidsCount_3421_4321_213`:
  $a_n(3421, 4321; 213) = a_n(4312, 4321; 312) = F_{2n-3}$ ($n \ge 2$).
- `Papers.arxiv_2505_02045.cyclicAvoidsCount_4321_213`:
  $a_n(4321; 213) = a_n(4321; 312) = F_{2n-3}$ ($n \ge 2$).
- `Papers.arxiv_2505_02045.cyclicAvoidsCount_4312_4321_213`:
  $a_n(4312, 4321; 213) = a_n(3421, 4321; 312) = 2^{n-2}$ ($n \ge 2$).
- `Papers.arxiv_2505_02045.cyclicAvoidsCount_3412_4321_213`:
  $a_n(3412, 4321; 312) = a_n(3412, 4321; 213) = P_{n-1}$ (`Nat.pell (n - 1)`) for $n \ge 2$.
- `Papers.arxiv_2505_02045.cyclicAvoidsCount_3412_4321_213_one`:
  boundary evaluation $a_1(3412, 4321; 213) = a_1(3412, 4321; 312) = 1 \ne 0 = P_0$.
- `Papers.arxiv_2505_02045.perm45321`, `cyclicAvoidsCount_perm45321_4321_213_six`:
  concrete length-$5$ witness ($k = 5 > 4$, $n = 6$) giving $a_6(45321, 4321; 213) = 34$.

## Source correspondence

- Section 2 (Fibonacci and Pell numbers): `Nat.fib` and `Nat.pell`.
- Lemma `\label{pan3-1}`: `stdCyclePerm_after_two_eq_of_avoids_perm4321`.
- Lemma `\label{pan3-2}`: `card_cyclicAvoidsSlice_endsWith21_4321_213_ge_three`.
- Lemma `\label{pan3-3}`: `card_cyclicAvoidsSlice_endsWith21_4321_213_two`.
- Theorem `\label{pan3-4}`: `cyclicAvoidsCount_endsWith21_4321_213`.
- Corollary `\label{pan3-5}`: `cyclicAvoidsCount_3421_4321_213`.
- Corollary `\label{pan3-6}`: `cyclicAvoidsCount_4321_213`.
- Theorem `\label{pan3-7}`: `cyclicAvoidsCount_4312_4321_213`.
- Theorem `\label{pan3-8}`: `cyclicAvoidsCount_3412_4321_213`,
  `cyclicAvoidsCount_3412_4321_213_one`.

## Formalization Notes

- In `arXiv:2505.02045`, Section 1 (line 176) and Section 3 (`\label{pan3-8}`, line 300) state
  $a_n(3412, 4321; 213) = a_n(3412, 4321; 312) = P_{n-1}$ for $n \ge 1$, while the proof
  verifies base cases starting at $n = 2, 3, 4$. Under Section 1's definition of cyclic
  permutations as single $n$-cycles (`(1)` in $S_1$) and Section 2's definition $P_0 = 0$,
  $a_1(3412, 4321; 213) = a_1(3412, 4321; 312) = 1 \ne 0 = P_0$
  (`cyclicAvoidsCount_3412_4321_213_one`), and the identity holds for all $n \ge 2$
  (`cyclicAvoidsCount_3412_4321_213`).
-/

@[expose] public section

namespace Papers.arxiv_2505_02045

section Section3

/-- If a cyclic permutation `π` in the `r`-slice of `213`-cycle-avoiding permutations (`3 ≤ r ≤ n`)
avoids `4321` in one-line form, then the elements after `2` in standard cycle form appear in
consecutive increasing order `c_{r+1} = 3, c_{r+2} = 4, ..., c_n = n - r + 2`. -/
theorem stdCyclePerm_after_two_eq_of_avoids_perm4321 {n r : ℕ} {S : Finset PatternPerm}
    (hr3 : 3 ≤ r) {π : Equiv.Perm (Fin n)}
    (hπ : π ∈ cyclicAvoidsSlice n S PatternPerm.perm213 r)
    (h4321 : π.AvoidsPattern perm4321) :
    ∀ k : Fin n, r - 1 < k.val → (stdCyclePerm π k).val = k.val - r + 2 := by
  rcases mem_cyclicAvoidsSlice.mp hπ with ⟨hfin, _, hrn, hrval⟩
  have hcyc : IsCyclicPerm π := (mem_cyclicAvoidsFinset.mp hfin).1
  have hind : ∀ (t : ℕ) (hrt : r + t < n),
      (stdCyclePerm π ⟨r + t, hrt⟩).val = t + 2 := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro hrt
      let target := t + 2
      have hmem : target ∈ Finset.Icc 2 (n - r + 1) :=
        Finset.mem_Icc.mpr ⟨by dsimp [target]; omega, by dsimp [target]; omega⟩
      have him := image_stdCyclePerm_after_two_eq hπ
      rw [← him] at hmem
      rcases Finset.mem_image.mp hmem with ⟨q, hq, hqval⟩
      have hqr : r - 1 < q.val := (Finset.mem_filter.mp hq).2
      have hq_ge : r + t ≤ q.val := by
        by_contra hlt
        have hqs : q.val - r < t := by omega
        have hq_eq : q = ⟨r + (q.val - r), by omega⟩ := Fin.ext (by dsimp; omega)
        have hval := ih (q.val - r) hqs (by omega)
        rw [← hq_eq] at hval; dsimp [target] at hqval; omega
      by_contra hne
      have hq_gt : r + t < q.val := by
        rcases eq_or_lt_of_le hq_ge with heq | hgt
        · exfalso; apply hne
          have hq_eq : q = ⟨r + t, hrt⟩ := Fin.ext heq.symm
          rw [← hq_eq, hqval]
        · exact hgt
      have h_prev_t : ∃ p_prev : Fin n,
          p_prev.val = t + 1 ∧ π p_prev = stdCyclePerm π ⟨r + t, hrt⟩ := by
        rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht_pos
        · refine ⟨⟨1, by omega⟩, rfl, ?_⟩
          have hr1_eq : stdCyclePerm π ⟨r - 1, by omega⟩ = ⟨1, by omega⟩ := Fin.ext hrval
          rw [← hr1_eq, apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
          exact congrArg (stdCyclePerm π) (Fin.ext (by dsimp; omega))
        · have ht1_lt : r + (t - 1) < n := by omega
          have h_ih := ih (t - 1) (by omega) ht1_lt
          refine ⟨⟨t + 1, by omega⟩, rfl, ?_⟩
          have heq_p : stdCyclePerm π ⟨r + (t - 1), ht1_lt⟩ = ⟨t + 1, by omega⟩ :=
            Fin.ext (by rw [h_ih]; dsimp; omega)
          rw [← heq_p, apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
          exact congrArg (stdCyclePerm π) (Fin.ext (by dsimp; omega))
      rcases h_prev_t with ⟨i2, hi2_val, hπ_i2⟩
      let i1 : Fin n := ⟨0, by omega⟩
      let i3 : Fin n := stdCyclePerm π ⟨q.val - 1, by have := q.isLt; omega⟩
      let i4 : Fin n := stdCyclePerm π ⟨r - 2, by omega⟩
      have hi2_pos : 0 < i2.val := by omega
      have h_a3_bounds : 2 ≤ i3.val ∧ i3.val ≤ n - r + 1 :=
        val_stdCyclePerm_after_two_mem hπ (q := ⟨q.val - 1, by have := q.isLt; omega⟩)
          (by dsimp; omega)
      have h_a3_ne_prev : ∀ s : ℕ, s < t → i3.val ≠ s + 2 := fun s hs heq ↦ by
        have hs_eq := ih s hs (by omega)
        have hinj := (stdCyclePerm π).injective (Fin.ext (heq.trans hs_eq.symm))
        have hv := congrArg Fin.val hinj; dsimp at hv; omega
      have h_i2_lt_i3 : i2 < i3 := by
        apply Fin.lt_def.mpr
        rw [hi2_val]
        rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht_pos
        · omega
        · have hne_t1 : i3.val ≠ t + 1 := by
            have h := h_a3_ne_prev (t - 1) (by omega); omega
          have h_ge : t + 1 ≤ i3.val := by
            by_contra hlt
            exact h_a3_ne_prev (i3.val - 2) (by omega) (by omega)
          omega
      have h_a4_bounds := val_stdCyclePerm_before_two_mem hπ (p := ⟨r - 2, by omega⟩)
        (by dsimp; omega) (by dsimp; omega)
      have h_i3_lt_i4 : i3 < i4 := Fin.lt_def.mpr (by omega)
      have hπ_i1_ge : n - r + 2 ≤ (π i1).val := by
        dsimp [i1]; rw [← stdCyclePerm_one_apply hcyc (by omega)]
        exact (val_stdCyclePerm_before_two_mem hπ (p := ⟨1, by omega⟩)
          (by dsimp; omega) (by dsimp; omega)).1
      have hπ_i2_bounds := val_stdCyclePerm_after_two_mem hπ (q := ⟨r + t, hrt⟩) (by dsimp; omega)
      have hπ_i2_gt : target < (π i2).val := by
        rw [hπ_i2]
        have hnot : ∀ s : ℕ, s < t →
            (stdCyclePerm π ⟨r + t, hrt⟩).val ≠ s + 2 := fun s hs heq ↦ by
          have hs_eq := ih s hs (by omega)
          have hinj := (stdCyclePerm π).injective (Fin.ext (heq.trans hs_eq.symm))
          have hv := congrArg Fin.val hinj; dsimp at hv; omega
        by_contra hle
        rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
        · exact hne heq
        · exact hnot ((stdCyclePerm π ⟨r + t, hrt⟩).val - 2) (by dsimp [target] at hlt; omega)
            (by omega)
      have hπ_i2_le : (π i2).val ≤ n - r + 1 := by
        rw [hπ_i2]; exact hπ_i2_bounds.2
      have hπ_i3 : (π i3).val = target := by
        dsimp [i3]; rw [apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
        have heq_q : (⟨q.val - 1 + 1, by have := q.isLt; omega⟩ : Fin n) = q :=
          Fin.ext (by dsimp; omega)
        rw [heq_q, hqval]
      have hπ_i4 : (π i4).val = 1 := by
        dsimp [i4]; rw [apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
        have heq_r : (⟨r - 2 + 1, by omega⟩ : Fin n) = ⟨r - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq_r, hrval]
      exact (avoidsPattern_perm4321_iff π).mp h4321 i1 i2 i3 i4
        (Fin.lt_def.mpr hi2_pos) h_i2_lt_i3 h_i3_lt_i4
        ⟨Fin.lt_def.mpr (by rw [hπ_i4, hπ_i3]; dsimp [target]; omega),
         Fin.lt_def.mpr (by rw [hπ_i3]; exact hπ_i2_gt),
         Fin.lt_def.mpr (by omega)⟩
  intro k hk
  have hk_lt : r + (k.val - r) < n := by have := k.isLt; omega
  have h1 := hind (k.val - r) hk_lt
  have heq : (⟨r + (k.val - r), hk_lt⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
  rw [← heq]; exact h1.trans (by dsimp; omega)

/-- Slice cardinality identity for $3 \le j \le n$ and any pattern $\tau$ with `IsEndingWith21 τ`:
$|\mathcal{A}_n(\tau, 4321; 213)\big|_2^j| = a_{j-1}(\tau, 4321; 213)$. -/
theorem card_cyclicAvoidsSlice_endsWith21_4321_213_ge_three
    {n j : ℕ} (hj3 : 3 ≤ j) (hjn : j ≤ n) {τ : PatternPerm} (hτ : IsEndingWith21 τ) :
    (cyclicAvoidsSlice n {τ, perm4321} PatternPerm.perm213 j).card =
      cyclicAvoidsCount (j - 1) {τ, perm4321} PatternPerm.perm213 := by
  have hj2 : 2 < j := by omega
  have h_sub : ∀ π : Equiv.Perm (Fin n),
      π ∈ cyclicAvoidsSlice n {τ, perm4321} PatternPerm.perm213 j →
      HasIncreasingTailAfterTwo j π := fun π hπ ↦ by
    rcases mem_cyclicAvoidsSlice.mp hπ with ⟨hfin, _, _, hjval⟩
    rcases mem_cyclicAvoidsFinset.mp hfin with ⟨hcyc, havS, _⟩
    have h4321 : π.AvoidsPattern perm4321 := havS perm4321 (by simp)
    have hafter := stdCyclePerm_after_two_eq_of_avoids_perm4321 hj3 hπ h4321
    refine ⟨hcyc, fun t ht ↦ ?_⟩
    rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht_pos
    · have heq : (⟨j - 1 + 0, ht⟩ : Fin n) = ⟨j - 1, by omega⟩ := Fin.ext (by dsimp)
      rw [heq]; exact hjval
    · rw [hafter ⟨j - 1 + t, ht⟩ (by dsimp; omega)]; dsimp; omega
  have h_inv_mem : ∀ π' : Equiv.Perm (Fin (j - 1)),
      π' ∈ cyclicAvoidsFinset (j - 1) {τ, perm4321} PatternPerm.perm213 →
      expandTailAfterTwo hj2 hjn π' ∈
        cyclicAvoidsSlice n {τ, perm4321} PatternPerm.perm213 j := fun π' hπ' ↦ by
    rcases mem_cyclicAvoidsFinset.mp hπ' with ⟨hcyc', hav', h213'⟩
    have hsuf := hasIncreasingTailAfterTwo_expandTailAfterTwo hj2 hjn π'
    have hright : contractTailAfterTwo hj2 hjn hsuf = π' :=
      Subtype.mk_eq_mk.mp ((tailAfterTwoEquiv hj2 hjn).right_inv ⟨π', hcyc'⟩)
    have h213 :
        (stdCyclePerm (expandTailAfterTwo hj2 hjn π')).AvoidsPattern PatternPerm.perm213 :=
      (avoidsPattern_perm213_stdCyclePerm_contractTailAfterTwo_iff hj2 hjn hsuf).mp
        (by rw [hright]; exact h213')
    have hpair : (expandTailAfterTwo hj2 hjn π').AvoidsPattern τ ∧
        (expandTailAfterTwo hj2 hjn π').AvoidsPattern perm4321 :=
      (avoidsPattern_pair_contractTailAfterTwo_iff hj2 hjn hsuf hτ).mp
        ⟨by rw [hright]; exact hav' τ (by simp),
         by rw [hright]; exact hav' perm4321 (by simp)⟩
    have hj_val : (stdCyclePerm (expandTailAfterTwo hj2 hjn π') ⟨j - 1, by omega⟩).val = 1 := by
      have h0 := hsuf.2 0 (by omega)
      have heq : (⟨j - 1 + 0, by omega⟩ : Fin n) = ⟨j - 1, by omega⟩ := Fin.ext (by dsimp)
      rw [heq] at h0; exact h0
    refine (mem_cyclicAvoidsSlice_of_bounds (by omega) hjn).mpr
      ⟨mem_cyclicAvoidsFinset.mpr ⟨hsuf.1, fun σ hσ ↦ ?_, h213⟩, hj_val⟩
    rcases Finset.mem_insert.mp hσ with hστ | hσ'
    · rw [hστ]; exact hpair.1
    · rw [Finset.mem_singleton.mp hσ']; exact hpair.2
  have h_fwd_mem : ∀ π : Equiv.Perm (Fin n),
      (hπ : π ∈ cyclicAvoidsSlice n {τ, perm4321} PatternPerm.perm213 j) →
      contractTailAfterTwo hj2 hjn (h_sub π hπ) ∈
        cyclicAvoidsFinset (j - 1) {τ, perm4321} PatternPerm.perm213 := fun π hπ ↦ by
    have hsuf := h_sub π hπ
    rcases mem_cyclicAvoidsFinset.mp (mem_cyclicAvoidsSlice.mp hπ).1 with ⟨_, hav, h213⟩
    have hpair := (avoidsPattern_pair_contractTailAfterTwo_iff hj2 hjn hsuf hτ).mpr
      ⟨hav τ (by simp), hav perm4321 (by simp)⟩
    refine mem_cyclicAvoidsFinset.mpr
      ⟨isCyclicPerm_contractTailAfterTwo hj2 hjn hsuf, fun σ hσ ↦ ?_,
        (avoidsPattern_perm213_stdCyclePerm_contractTailAfterTwo_iff hj2 hjn hsuf).mpr h213⟩
    rcases Finset.mem_insert.mp hσ with hστ | hσ'
    · rw [hστ]; exact hpair.1
    · rw [Finset.mem_singleton.mp hσ']; exact hpair.2
  rw [cyclicAvoidsCount_def]
  refine Finset.card_bij (fun π hπ ↦ contractTailAfterTwo hj2 hjn (h_sub π hπ))
    (fun π hπ ↦ h_fwd_mem π hπ) ?_ ?_
  · intro π1 hπ1 π2 hπ2 heq
    have h1 : expandTailAfterTwo hj2 hjn (contractTailAfterTwo hj2 hjn (h_sub π1 hπ1)) = π1 :=
      Subtype.mk_eq_mk.mp ((tailAfterTwoEquiv hj2 hjn).left_inv ⟨π1, h_sub π1 hπ1⟩)
    have h2 : expandTailAfterTwo hj2 hjn (contractTailAfterTwo hj2 hjn (h_sub π2 hπ2)) = π2 :=
      Subtype.mk_eq_mk.mp ((tailAfterTwoEquiv hj2 hjn).left_inv ⟨π2, h_sub π2 hπ2⟩)
    rw [← h1, ← h2, heq]
  · intro π' hπ'
    refine ⟨expandTailAfterTwo hj2 hjn π', h_inv_mem π' hπ', ?_⟩
    exact Subtype.mk_eq_mk.mp
      ((tailAfterTwoEquiv hj2 hjn).right_inv ⟨π', (mem_cyclicAvoidsFinset.mp hπ').1⟩)

/-- Slice cardinality identity at $j = 2$ for $n \ge 2$ and any pattern $\tau$ with
`IsEndingWith21 τ`: $|\mathcal{A}_n(\tau, 4321; 213)\big|_2^2| = a_{n-1}(\tau, 4321; 213)$. -/
theorem card_cyclicAvoidsSlice_endsWith21_4321_213_two
    {n : ℕ} (hn2 : 2 ≤ n) {τ : PatternPerm} (hτ : IsEndingWith21 τ) :
    (cyclicAvoidsSlice n {τ, perm4321} PatternPerm.perm213 2).card =
      cyclicAvoidsCount (n - 1) {τ, perm4321} PatternPerm.perm213 := by
  have h_sub : ∀ π : Equiv.Perm (Fin n),
      π ∈ cyclicAvoidsSlice n {τ, perm4321} PatternPerm.perm213 2 →
      HasTwoAtSecond π := fun π hπ ↦ by
    rcases mem_cyclicAvoidsSlice.mp hπ with ⟨hfin, _, _, hval⟩
    exact ⟨(mem_cyclicAvoidsFinset.mp hfin).1, hn2, hval⟩
  have h_inv_mem : ∀ π' : Equiv.Perm (Fin (n - 1)),
      π' ∈ cyclicAvoidsFinset (n - 1) {τ, perm4321} PatternPerm.perm213 →
      expandAtTwo n hn2 π' ∈
        cyclicAvoidsSlice n {τ, perm4321} PatternPerm.perm213 2 := fun π' hπ' ↦ by
    rcases mem_cyclicAvoidsFinset.mp hπ' with ⟨hcyc', hav', h213'⟩
    have h2 := hasTwoAtSecond_expandAtTwo hn2 π'
    have hright : contractAtTwo h2 = π' :=
      Subtype.mk_eq_mk.mp ((contractAtTwoEquiv n hn2).right_inv ⟨π', hcyc'⟩)
    have h213 : (stdCyclePerm (expandAtTwo n hn2 π')).AvoidsPattern PatternPerm.perm213 :=
      (avoidsPattern_perm213_stdCyclePerm_contractAtTwo_iff h2).mp (by rw [hright]; exact h213')
    have hpair : (expandAtTwo n hn2 π').AvoidsPattern τ ∧
        (expandAtTwo n hn2 π').AvoidsPattern perm4321 :=
      (avoidsPattern_pair_contractAtTwo_iff h2 hτ).mp
        ⟨by rw [hright]; exact hav' τ (by simp),
         by rw [hright]; exact hav' perm4321 (by simp)⟩
    refine (mem_cyclicAvoidsSlice_of_bounds le_rfl hn2).mpr
      ⟨mem_cyclicAvoidsFinset.mpr ⟨h2.1, fun σ hσ ↦ ?_, h213⟩, h2.stdCyclePerm_one_val⟩
    rcases Finset.mem_insert.mp hσ with hστ | hσ'
    · rw [hστ]; exact hpair.1
    · rw [Finset.mem_singleton.mp hσ']; exact hpair.2
  have h_fwd_mem : ∀ π : Equiv.Perm (Fin n),
      (hπ : π ∈ cyclicAvoidsSlice n {τ, perm4321} PatternPerm.perm213 2) →
      contractAtTwo (h_sub π hπ) ∈
        cyclicAvoidsFinset (n - 1) {τ, perm4321} PatternPerm.perm213 := fun π hπ ↦ by
    have h2 := h_sub π hπ
    rcases mem_cyclicAvoidsFinset.mp (mem_cyclicAvoidsSlice.mp hπ).1 with ⟨_, hav, h213⟩
    have hpair := (avoidsPattern_pair_contractAtTwo_iff h2 hτ).mpr
      ⟨hav τ (by simp), hav perm4321 (by simp)⟩
    refine mem_cyclicAvoidsFinset.mpr ⟨isCyclicPerm_contractAtTwo h2, fun σ hσ ↦ ?_,
      (avoidsPattern_perm213_stdCyclePerm_contractAtTwo_iff h2).mpr h213⟩
    rcases Finset.mem_insert.mp hσ with hστ | hσ'
    · rw [hστ]; exact hpair.1
    · rw [Finset.mem_singleton.mp hσ']; exact hpair.2
  rw [cyclicAvoidsCount_def]
  refine Finset.card_bij (fun π hπ ↦ contractAtTwo (h_sub π hπ))
    (fun π hπ ↦ h_fwd_mem π hπ) ?_ ?_
  · intro π1 hπ1 π2 hπ2 heq
    have h1 : expandAtTwo n hn2 (contractAtTwo (h_sub π1 hπ1)) = π1 :=
      Subtype.mk_eq_mk.mp ((contractAtTwoEquiv n hn2).left_inv ⟨π1, h_sub π1 hπ1⟩)
    have h2 : expandAtTwo n hn2 (contractAtTwo (h_sub π2 hπ2)) = π2 :=
      Subtype.mk_eq_mk.mp ((contractAtTwoEquiv n hn2).left_inv ⟨π2, h_sub π2 hπ2⟩)
    rw [← h1, ← h2, heq]
  · intro π' hπ'
    refine ⟨expandAtTwo n hn2 π', h_inv_mem π' hπ', ?_⟩
    exact Subtype.mk_eq_mk.mp
      ((contractAtTwoEquiv n hn2).right_inv ⟨π', (mem_cyclicAvoidsFinset.mp hπ').1⟩)

private lemma sum_Icc_fib_odd {m : ℕ} (hm : 2 ≤ m) :
    ∑ j ∈ Finset.Icc 2 m, Nat.fib (2 * j - 3) = Nat.fib (2 * m - 2) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have h1 : 2 * (m + 1) - 3 = (2 * m - 2) + 1 := by omega
    have h2 : 2 * (m + 1) - 2 = (2 * m - 2) + 2 := by omega
    rw [h1, h2, Nat.fib_add_two]

private lemma avoidsPattern_of_card_lt {n : ℕ} {ω : Equiv.Perm (Fin n)} {σ : PatternPerm}
    (hlt : n < σ.size) : ω.AvoidsPattern σ := by
  rw [Equiv.Perm.avoidsPattern_iff, Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
  rintro ⟨e, _⟩
  have hle := Fintype.card_le_of_injective e e.injective
  simp only [Fintype.card_fin] at hle; omega

private lemma avoids_endsWith21_of_perm_fin_four {τ : PatternPerm} (hτ : IsEndingWith21 τ)
    (π : Equiv.Perm (Fin 4)) (hcyc : IsCyclicPerm π)
    (h213 : (stdCyclePerm π).AvoidsPattern PatternPerm.perm213) :
    π.AvoidsPattern τ := by
  have hk4 : 4 ≤ τ.size := hτ.four_le_size
  by_cases hsz : τ.size = 4
  · rw [Equiv.Perm.avoidsPattern_iff, Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
    rintro ⟨e, hord⟩
    have hf_bij : Function.Bijective e := (Fintype.bijective_iff_injective_and_card e).mpr
      ⟨e.injective, by simp [hsz]⟩
    let i : Fin τ.size := ⟨τ.size - 2, by omega⟩
    let j : Fin τ.size := ⟨τ.size - 1, by omega⟩
    have hij : i < j := Fin.lt_def.mpr (by dsimp [i, j]; omega)
    have hfj : e j = ⟨3, by decide⟩ := by
      have hf3 : ∀ x : Fin τ.size, e x ≤ e j := fun x ↦ by
        rcases eq_or_lt_of_le (show x.val ≤ τ.size - 1 by have := x.isLt; omega) with hxm | hxl
        · exact le_of_eq (congrArg e (Fin.ext hxm))
        · exact le_of_lt (e.strictMono (Fin.lt_def.mpr hxl))
      obtain ⟨u, hu⟩ := hf_bij.surjective ⟨3, by decide⟩
      exact le_antisymm (Fin.le_def.mpr (by have := (e j).isLt; dsimp; omega)) (hu ▸ hf3 u)
    have hfi : e i = ⟨2, by decide⟩ := by
      have hf2 : ∀ x : Fin τ.size, x ≠ j → e x ≤ e i := fun x hxj ↦ by
        have hxv : x.val < τ.size - 1 := by
          have : x.val ≠ τ.size - 1 := fun h ↦ hxj (Fin.ext h)
          have := x.isLt; omega
        rcases eq_or_lt_of_le (show x.val ≤ τ.size - 2 by omega) with hxm | hxl
        · exact le_of_eq (congrArg e (Fin.ext hxm))
        · exact le_of_lt (e.strictMono (Fin.lt_def.mpr hxl))
      obtain ⟨u, hu⟩ := hf_bij.surjective ⟨2, by decide⟩
      have huj : u ≠ j := fun h ↦ by
        rw [h, hfj] at hu; have := congrArg Fin.val hu; contradiction
      have h2_le : 2 ≤ (e i).val := by
        have hle : (⟨2, by decide⟩ : Fin 4) ≤ e i := hu ▸ hf2 u huj
        exact hle
      have hfi_lt : (e i).val < 3 := by
        have hlt := e.strictMono hij
        rw [hfj] at hlt
        exact hlt
      exact Fin.ext (by dsimp; omega)
    have hπ_j : (π ⟨3, by decide⟩).val = 0 := by
      have hmin : ∀ y : Fin 4, y ≠ ⟨3, by decide⟩ → π ⟨3, by decide⟩ < π y := by
        intro y hy
        obtain ⟨u, rfl⟩ := hf_bij.surjective y
        have huj : u ≠ j := fun h ↦ hy (by rw [h, hfj])
        have hlt_perm : τ.perm j < τ.perm u := by
          by_cases hui : u = i
          · rw [hui]; exact hτ.last_lt_penult
          · have huv : u.val < τ.size - 2 := by
              have : u.val ≠ τ.size - 2 := fun h ↦ hui (Fin.ext h)
              have : u.val ≠ τ.size - 1 := fun h ↦ huj (Fin.ext h)
              have := u.isLt; omega
            exact hτ.last_lt_penult.trans (hτ.lt_of_lt_sub_two huv)
        rw [← hfj]; exact (hord j u).mpr hlt_perm
      by_contra hne0
      obtain ⟨u, hu⟩ := π.surjective ⟨0, by decide⟩
      have hu3 : u ≠ ⟨3, by decide⟩ := fun h ↦ hne0 (by rw [← h]; exact congrArg Fin.val hu)
      have hlt := hmin u hu3
      rw [hu] at hlt; exact Nat.not_lt_zero _ hlt
    have hπ_i : (π ⟨2, by decide⟩).val = 1 := by
      have hmin : ∀ y : Fin 4, y ≠ ⟨2, by decide⟩ → y ≠ ⟨3, by decide⟩ →
          π ⟨2, by decide⟩ < π y := by
        intro y hy2 hy3
        obtain ⟨u, rfl⟩ := hf_bij.surjective y
        have hui : u ≠ i := fun h ↦ hy2 (by rw [h, hfi])
        have huj : u ≠ j := fun h ↦ hy3 (by rw [h, hfj])
        have huv : u.val < τ.size - 2 := by
          have : u.val ≠ τ.size - 2 := fun h ↦ hui (Fin.ext h)
          have : u.val ≠ τ.size - 1 := fun h ↦ huj (Fin.ext h)
          have := u.isLt; omega
        rw [← hfi]; exact (hord i u).mpr (hτ.lt_of_lt_sub_two huv)
      have hne0 : (π ⟨2, by decide⟩).val ≠ 0 := fun h0 ↦ by
        have := congrArg Fin.val (π.injective (Fin.ext (h0.trans hπ_j.symm)))
        contradiction
      by_contra hne1
      obtain ⟨u, hu⟩ := π.surjective ⟨1, by decide⟩
      have hu2 : u ≠ ⟨2, by decide⟩ := fun h ↦ hne1 (by rw [← h]; exact congrArg Fin.val hu)
      have hu3 : u ≠ ⟨3, by decide⟩ := fun h ↦ by
        rw [h] at hu; have hv : (π ⟨3, by decide⟩).val = 1 := congrArg Fin.val hu; omega
      have hlt := hmin u hu2 hu3
      rw [hu] at hlt
      have : (π ⟨2, by decide⟩).val < 1 := hlt; omega
    have hcheck : ∀ ω : Equiv.Perm (Fin 4), IsCyclicPerm ω →
        (stdCyclePerm ω).AvoidsPattern PatternPerm.perm213 →
        ¬ ((ω ⟨3, by decide⟩).val = 0 ∧ (ω ⟨2, by decide⟩).val = 1) := by decide
    exact hcheck π hcyc h213 ⟨hπ_j, hπ_i⟩
  · exact avoidsPattern_of_card_lt (by omega)

private lemma count_cyclicAvoids_two {τ : PatternPerm} (hτ : IsEndingWith21 τ) :
    cyclicAvoidsCount 2 {τ, perm4321} PatternPerm.perm213 = 1 := by
  have hk4 := hτ.four_le_size
  rw [cyclicAvoidsCount_def]
  have hsing : cyclicAvoidsFinset 2 {τ, perm4321} PatternPerm.perm213 = {finRotate 2} := by
    ext π
    rw [Finset.mem_singleton, mem_cyclicAvoidsFinset]
    constructor
    · rintro ⟨hcyc, _, _⟩
      ext i
      fin_cases i
      · have h0 : π ⟨0, by decide⟩ ≠ ⟨0, by decide⟩ := fun hfix ↦ by
          have := (hcyc ⟨0, by decide⟩ ⟨1, by decide⟩).eq_of_left hfix; contradiction
        have := (π ⟨0, by decide⟩).isLt
        have : (π ⟨0, by decide⟩).val ≠ 0 := fun h ↦ h0 (Fin.ext h)
        change (π ⟨0, by decide⟩).val = 1; omega
      · have h1 : π ⟨1, by decide⟩ ≠ ⟨1, by decide⟩ := fun hfix ↦ by
          have := (hcyc ⟨1, by decide⟩ ⟨0, by decide⟩).eq_of_left hfix; contradiction
        have := (π ⟨1, by decide⟩).isLt
        have : (π ⟨1, by decide⟩).val ≠ 1 := fun h ↦ h1 (Fin.ext h)
        change (π ⟨1, by decide⟩).val = 0; omega
    · intro h; subst h
      refine ⟨isCyclicPerm_finRotate 2, fun σ hσ ↦ ?_, avoidsPattern_of_card_lt (by decide)⟩
      rcases Finset.mem_insert.mp hσ with hστ | hσ'
      · rw [hστ]; exact avoidsPattern_of_card_lt (by omega)
      · rw [Finset.mem_singleton.mp hσ']; exact avoidsPattern_of_card_lt (by decide)
  rw [hsing, Finset.card_singleton]

private lemma count_cyclicAvoids_three {τ : PatternPerm} (hτ : IsEndingWith21 τ) :
    cyclicAvoidsCount 3 {τ, perm4321} PatternPerm.perm213 = 2 := by
  have hk4 := hτ.four_le_size
  rw [cyclicAvoidsCount_def]
  have hall : cyclicAvoidsFinset 3 {τ, perm4321} PatternPerm.perm213 =
      Finset.univ.filter (fun π : Equiv.Perm (Fin 3) ↦ IsCyclicPerm π) := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_cyclicAvoidsFinset]
    refine ⟨fun h ↦ h.1, fun hcyc ↦ ⟨hcyc, fun σ hσ ↦ ?_, ?_⟩⟩
    · rcases Finset.mem_insert.mp hσ with hστ | hσ'
      · rw [hστ]; exact avoidsPattern_of_card_lt (by omega)
      · rw [Finset.mem_singleton.mp hσ']; exact avoidsPattern_of_card_lt (by decide)
    · revert π hcyc; decide
  rw [hall]
  decide

private lemma count_cyclicAvoids_four {τ : PatternPerm} (hτ : IsEndingWith21 τ) :
    cyclicAvoidsCount 4 {τ, perm4321} PatternPerm.perm213 = 5 := by
  rw [cyclicAvoidsCount_def]
  have hall : cyclicAvoidsFinset 4 {τ, perm4321} PatternPerm.perm213 =
      Finset.univ.filter (fun π : Equiv.Perm (Fin 4) ↦
        IsCyclicPerm π ∧ (stdCyclePerm π).AvoidsPattern PatternPerm.perm213) := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_cyclicAvoidsFinset]
    refine ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun ⟨hcyc, h213⟩ ↦ ⟨hcyc, fun σ hσ ↦ ?_, h213⟩⟩
    rcases Finset.mem_insert.mp hσ with hστ | hσ'
    · rw [hστ]; exact avoids_endsWith21_of_perm_fin_four hτ π hcyc h213
    · rw [Finset.mem_singleton.mp hσ']
      exact avoids_endsWith21_of_perm_fin_four isEndingWith21_perm4321 π hcyc h213
  rw [hall]
  decide

/-- For any pattern $\tau = \tau_1 \cdots \tau_{k-2} 2 1$ ($k \ge 4$) and any integer $n \ge 2$,
$a_n(\tau, 4321; 213) = a_n(\tau^{-1}, 4321; 312) = F_{2n-3}$. -/
theorem cyclicAvoidsCount_endsWith21_4321_213 {τ : PatternPerm} (hτ : IsEndingWith21 τ)
    {n : ℕ} (hn : 2 ≤ n) :
    cyclicAvoidsCount n {τ, perm4321} PatternPerm.perm213 = Nat.fib (2 * n - 3) ∧
      cyclicAvoidsCount n {τ.inv, perm4321} PatternPerm.perm312 = Nat.fib (2 * n - 3) := by
  suffices hmain : ∀ m : ℕ, 2 ≤ m →
      cyclicAvoidsCount m {τ, perm4321} PatternPerm.perm213 = Nat.fib (2 * m - 3) by
    have h213 := hmain n hn
    refine ⟨h213, ?_⟩
    have hsym := cyclicAvoidsCount_pair_perm213_eq_perm312 n τ perm4321
    rw [inv_perm4321] at hsym
    rw [← hsym, h213]
  intro m hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases le_or_gt m 4 with hm4 | hm5
    · interval_cases m
      · exact count_cyclicAvoids_two hτ
      · exact count_cyclicAvoids_three hτ
      · exact count_cyclicAvoids_four hτ
    · have hIcc : Finset.Icc 2 m = Finset.Ico 2 (m + 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      have hsplit_bot : ∑ j ∈ Finset.Ico 2 (m + 1),
          (cyclicAvoidsSlice m {τ, perm4321} PatternPerm.perm213 j).card =
          (cyclicAvoidsSlice m {τ, perm4321} PatternPerm.perm213 2).card +
            ∑ j ∈ Finset.Ico 3 (m + 1),
              (cyclicAvoidsSlice m {τ, perm4321} PatternPerm.perm213 j).card := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      rw [cyclicAvoidsCount_eq_sum_slice (by omega), hIcc, hsplit_bot,
        card_cyclicAvoidsSlice_endsWith21_4321_213_two (by omega) hτ]
      have h_eq : ∑ j ∈ Finset.Ico 3 (m + 1),
          (cyclicAvoidsSlice m {τ, perm4321} PatternPerm.perm213 j).card =
          ∑ j ∈ Finset.Icc 2 (m - 1),
            cyclicAvoidsCount j {τ, perm4321} PatternPerm.perm213 := by
        refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_Icc]; omega
        · intro j1 hj1 j2 hj2 heq; rw [Finset.mem_Ico] at hj1 hj2; omega
        · intro k hk
          rw [Finset.mem_Icc] at hk
          exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj
          rw [Finset.mem_Ico] at hj
          exact card_cyclicAvoidsSlice_endsWith21_4321_213_ge_three (by omega) (by omega) hτ
      have h_sum_eq : ∑ j ∈ Finset.Icc 2 (m - 1),
          cyclicAvoidsCount j {τ, perm4321} PatternPerm.perm213 =
          ∑ j ∈ Finset.Icc 2 (m - 1), Nat.fib (2 * j - 3) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rcases Finset.mem_Icc.mp hj with ⟨hj2, hjm⟩
        exact ih j (by omega) hj2
      rw [h_eq, h_sum_eq, ih (m - 1) (by omega) (by omega),
        sum_Icc_fib_odd (by omega)]
      have h1 : 2 * m - 3 = (2 * (m - 1) - 3) + 2 := by omega
      have h2 : 2 * (m - 1) - 2 = (2 * (m - 1) - 3) + 1 := by omega
      have hfib_pos : 1 ≤ Nat.fib (2 * (m - 1) - 3) := Nat.fib_pos.mpr (by omega)
      rw [h1, h2, Nat.fib_add_two]

/-- Resolution of the first conjecture: $a_n(3421, 4321; 213) = a_n(4312, 4321; 312) = F_{2n-3}$
for every integer $n \ge 2$. -/
theorem cyclicAvoidsCount_3421_4321_213 {n : ℕ} (hn : 2 ≤ n) :
    cyclicAvoidsCount n {PatternPerm.perm3421, perm4321} PatternPerm.perm213 = Nat.fib (2 * n - 3) ∧
      cyclicAvoidsCount n {perm4312, perm4321} PatternPerm.perm312 = Nat.fib (2 * n - 3) := by
  simpa only [inv_perm3421] using
    cyclicAvoidsCount_endsWith21_4321_213 isEndingWith21_perm3421 hn

/-- Single-pattern Fibonacci enumeration: $a_n(4321; 213) = a_n(4321; 312) = F_{2n-3}$
for every integer $n \ge 2$. -/
theorem cyclicAvoidsCount_4321_213 {n : ℕ} (hn : 2 ≤ n) :
    cyclicAvoidsCount n {perm4321} PatternPerm.perm213 = Nat.fib (2 * n - 3) ∧
      cyclicAvoidsCount n {perm4321} PatternPerm.perm312 = Nat.fib (2 * n - 3) := by
  simpa only [Finset.pair_eq_singleton, inv_perm4321] using
    cyclicAvoidsCount_endsWith21_4321_213 isEndingWith21_perm4321 hn

private lemma avoidsPattern_contractAtTwo_of_two_below_first {n : ℕ} (hn3 : 3 ≤ n)
    {π : Equiv.Perm (Fin n)} (hπ : HasTwoAtSecond π) {σ : PatternPerm}
    (hno0 : ∀ (e : Fin σ.size ↪o Fin n), IsOrderIsomorphic (fun s ↦ π (e s)) σ.perm →
      ∀ s : Fin σ.size, (e s).val ≠ 0) :
    (contractAtTwo hπ).AvoidsPattern σ ↔ π.AvoidsPattern σ := by
  let π' := contractAtTwo hπ
  rcases oneLine_of_hasTwoAtSecond hπ with ⟨h0, hcn, hu⟩
  let cj := (stdCyclePerm π ⟨n - 1, by omega⟩).val
  have hrel : ∀ u : Fin (n - 1),
      (π ⟨u.val + 1, by have := u.isLt; omega⟩).val =
        if (π' u).val = 0 then 0 else (π' u).val + 1 := fun u ↦ by
    have hu_eq := hu u.val u.isLt
    have hu_cast : (⟨u.val, u.isLt⟩ : Fin (n - 1)) = u := rfl
    rw [hu_cast] at hu_eq
    by_cases heq_cj : u.val + 1 = cj
    · rw [ite_eq_left heq_cj] at hu_eq
      have hpt : (⟨u.val + 1, by have := u.isLt; omega⟩ : Fin n) =
          stdCyclePerm π ⟨n - 1, by omega⟩ := Fin.ext heq_cj
      rw [ite_eq_left hu_eq, hpt, hcn]
    · rw [ite_eq_right heq_cj] at hu_eq
      have hne0 : (π ⟨u.val + 1, by have := u.isLt; omega⟩).val ≠ 0 := fun hv0 ↦ by
        have heq := congrArg Fin.val (π.injective (Fin.ext (hv0.trans hcn.symm)))
        exact heq_cj (by dsimp [cj]; exact heq)
      have hne1 : (π ⟨u.val + 1, by have := u.isLt; omega⟩).val ≠ 1 := fun hv1 ↦ by
        have : u.val + 1 = 0 := congrArg Fin.val (π.injective (Fin.ext (hv1.trans h0.symm)))
        omega
      have hu_eq' : (π' u).val = (π ⟨u.val + 1, by have := u.isLt; omega⟩).val - 1 := hu_eq
      have hne0' : (π' u).val ≠ 0 := by omega
      rw [ite_eq_right hne0']; omega
  let embPos : Fin (n - 1) ↪o Fin n := OrderEmbedding.ofStrictMono
    (fun u ↦ ⟨u.val + 1, by have := u.isLt; omega⟩)
    (fun a b hab ↦ Fin.lt_def.mpr (by dsimp; have : a.val < b.val := hab; omega))
  have hiso_emb : IsOrderIsomorphic (fun u ↦ π (embPos u)) π' := fun a b ↦ by
    change π ⟨a.val + 1, by have := a.isLt; omega⟩ < π ⟨b.val + 1, by have := b.isLt; omega⟩ ↔
      π' a < π' b
    rw [Fin.lt_def, Fin.lt_def, hrel a, hrel b]
    by_cases ha0 : (π' a).val = 0 <;> by_cases hb0 : (π' b).val = 0
    · rw [ite_eq_left ha0, ite_eq_left hb0]; omega
    · rw [ite_eq_left ha0, ite_eq_right hb0]; omega
    · rw [ite_eq_right ha0, ite_eq_left hb0]; omega
    · rw [ite_eq_right ha0, ite_eq_right hb0]; omega
  rw [Equiv.Perm.avoidsPattern_iff, Equiv.Perm.avoidsPattern_iff, not_iff_not,
    Equiv.Perm.containsPattern_iff_exists_orderEmbedding,
    Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
  refine ⟨fun ⟨e, he⟩ ↦ ⟨e.trans embPos, fun s t ↦ (hiso_emb (e s) (e t)).trans (he s t)⟩, ?_⟩
  rintro ⟨e, he⟩
  have hnz := hno0 e he
  let e' : Fin σ.size → Fin (n - 1) := fun s ↦ ⟨(e s).val - 1, by have := (e s).isLt; omega⟩
  have he'_comp : ∀ s : Fin σ.size, embPos (e' s) = e s := fun s ↦ by
    have := hnz s; exact Fin.ext (by change (e s).val - 1 + 1 = (e s).val; omega)
  have he'_sm : StrictMono e' := fun a b hab ↦ by
    have := hnz a; have := hnz b
    have hab' : (e a).val < (e b).val := e.strictMono hab
    exact Fin.lt_def.mpr (by dsimp [e']; omega)
  refine ⟨OrderEmbedding.ofStrictMono e' he'_sm, fun a b ↦ ?_⟩
  refine (hiso_emb (e' a) (e' b)).symm.trans ?_
  change π (embPos (e' a)) < π (embPos (e' b)) ↔ σ.perm a < σ.perm b
  rw [he'_comp a, he'_comp b]; exact he a b

private lemma avoidsPattern_perm4312_contractAtTwo_iff {n : ℕ} (hn3 : 3 ≤ n)
    {π : Equiv.Perm (Fin n)} (hπ : HasTwoAtSecond π) :
    (contractAtTwo hπ).AvoidsPattern perm4312 ↔ π.AvoidsPattern perm4312 := by
  refine avoidsPattern_contractAtTwo_of_two_below_first hn3 hπ fun e he s hs0 ↦ ?_
  have h0_val := (oneLine_of_hasTwoAtSecond hπ).1
  by_cases hs_zero : s.val = 0
  · have hs_eq : s = ⟨0, by decide⟩ := Fin.ext hs_zero
    have he0 : e ⟨0, by decide⟩ = ⟨0, by omega⟩ := Fin.ext (hs_eq ▸ hs0)
    have hlt1 : π (e ⟨2, by decide⟩) < π (e ⟨3, by decide⟩) :=
      (he ⟨2, by decide⟩ ⟨3, by decide⟩).mpr (by decide)
    have hlt2 : π (e ⟨3, by decide⟩) < π (e ⟨0, by decide⟩) :=
      (he ⟨3, by decide⟩ ⟨0, by decide⟩).mpr (by decide)
    have hv0 : (π (e ⟨0, by decide⟩)).val = 1 := by rw [he0, h0_val]
    have h1' : (π (e ⟨2, by decide⟩)).val < (π (e ⟨3, by decide⟩)).val := hlt1
    have h2' : (π (e ⟨3, by decide⟩)).val < (π (e ⟨0, by decide⟩)).val := hlt2
    omega
  · have hlt : (⟨0, by decide⟩ : Fin perm4312.size) < s :=
      Fin.lt_def.mpr (Nat.pos_of_ne_zero hs_zero)
    have : (e ⟨0, by decide⟩).val < (e s).val := e.strictMono hlt; omega

private lemma avoidsPattern_perm3412_contractAtTwo_iff {n : ℕ} (hn3 : 3 ≤ n)
    {π : Equiv.Perm (Fin n)} (hπ : HasTwoAtSecond π) :
    (contractAtTwo hπ).AvoidsPattern PatternPerm.perm3412 ↔
      π.AvoidsPattern PatternPerm.perm3412 := by
  refine avoidsPattern_contractAtTwo_of_two_below_first hn3 hπ fun e he s hs0 ↦ ?_
  have h0_val := (oneLine_of_hasTwoAtSecond hπ).1
  by_cases hs_zero : s.val = 0
  · have hs_eq : s = ⟨0, by decide⟩ := Fin.ext hs_zero
    have he0 : e ⟨0, by decide⟩ = ⟨0, by omega⟩ := Fin.ext (hs_eq ▸ hs0)
    have hlt1 : π (e ⟨2, by decide⟩) < π (e ⟨3, by decide⟩) :=
      (he ⟨2, by decide⟩ ⟨3, by decide⟩).mpr (by decide)
    have hlt2 : π (e ⟨3, by decide⟩) < π (e ⟨0, by decide⟩) :=
      (he ⟨3, by decide⟩ ⟨0, by decide⟩).mpr (by decide)
    have hv0 : (π (e ⟨0, by decide⟩)).val = 1 := by rw [he0, h0_val]
    have h1' : (π (e ⟨2, by decide⟩)).val < (π (e ⟨3, by decide⟩)).val := hlt1
    have h2' : (π (e ⟨3, by decide⟩)).val < (π (e ⟨0, by decide⟩)).val := hlt2
    omega
  · have hlt : (⟨0, by decide⟩ : Fin PatternPerm.perm3412.size) < s :=
      Fin.lt_def.mpr (Nat.pos_of_ne_zero hs_zero)
    have : (e ⟨0, by decide⟩).val < (e s).val := e.strictMono hlt; omega

private lemma avoidsPattern_contractTail_of_no_mid {n j : ℕ} (hj : 2 < j) (hjn : j ≤ n)
    {π : Equiv.Perm (Fin n)} (hπ : HasIncreasingTailAfterTwo j π) {σ : PatternPerm}
    (hno_mid : ∀ (e : Fin σ.size ↪o Fin n), IsOrderIsomorphic (fun s ↦ π (e s)) σ.perm →
      ∀ s : Fin σ.size, (e s).val = 0 ∨ n - j + 1 < (e s).val) :
    (contractTailAfterTwo hj hjn hπ).AvoidsPattern σ ↔ π.AvoidsPattern σ := by
  let m := n - j + 1
  let π' := contractTailAfterTwo hj hjn hπ
  rcases oneLine_of_hasIncreasingTailAfterTwo hj hjn hπ with ⟨hstep, hlast, hcj2, h0, hu⟩
  let cj := (stdCyclePerm π ⟨j - 2, by omega⟩).val
  have htaken : ∀ x : Fin n, (x.val = 0 ∨ (m < x.val ∧ x.val ≠ cj)) → m + 1 ≤ (π x).val := by
    intro x hx; by_contra hlt
    rcases eq_or_lt_of_le (Nat.zero_le (π x).val) with hv0 | hpos
    · have : x.val = m := congrArg Fin.val (π.injective (Fin.ext (hv0.symm.trans hlast.symm)))
      rcases hx with hx0 | ⟨hxm, _⟩ <;> omega
    · by_cases hv1 : (π x).val = 1
      · have : x.val = cj := congrArg Fin.val (π.injective (Fin.ext (hv1.trans hcj2.symm)))
        rcases hx with hx0 | ⟨_, hne⟩
        · have hcj_gt := hπ.val_before hj hjn (i := ⟨j - 2, by omega⟩) (by dsimp; omega)
            (by dsimp; omega)
          dsimp [cj, m] at *; omega
        · exact hne this
      · have hy : (π ⟨(π x).val - 1, by omega⟩).val = (π x).val := by
          rw [hstep ((π x).val - 1) (by omega) (by omega)]; omega
        have : x.val = (π x).val - 1 := congrArg Fin.val (π.injective (Fin.ext hy.symm))
        rcases hx with hx0 | ⟨hxm, _⟩ <;> omega
  let embF : Fin (j - 1) → Fin n := fun u ↦
    if u.val = 0 then ⟨0, by omega⟩ else ⟨u.val + m, by have := u.isLt; dsimp [m]; omega⟩
  have hemb_sm : StrictMono embF := fun a b hab ↦ by
    have hab' : a.val < b.val := hab
    have hb0 : b.val ≠ 0 := by omega
    by_cases ha0 : a.val = 0
    · rw [Fin.lt_def]; dsimp [embF]; rw [ite_eq_left ha0, ite_eq_right hb0]; dsimp; omega
    · rw [Fin.lt_def]; dsimp [embF]; rw [ite_eq_right ha0, ite_eq_right hb0]; dsimp; omega
  let embPos : Fin (j - 1) ↪o Fin n := OrderEmbedding.ofStrictMono embF hemb_sm
  have hiso_emb : IsOrderIsomorphic (fun u ↦ π (embPos u)) π' := by
    have hrel : ∀ u : Fin (j - 1),
        (π (embPos u)).val = if (π' u).val = 0 then 1 else (π' u).val + m := fun u ↦ by
      change (π (embF u)).val = _
      by_cases hu0 : u.val = 0
      · have hu_eq : u = ⟨0, by omega⟩ := Fin.ext hu0
        have hlt_emb : embF u = ⟨0, by omega⟩ := ite_eq_left hu0
        have hge := htaken ⟨0, by omega⟩ (Or.inl rfl)
        have h0_eq : (π' u).val = (π ⟨0, by omega⟩).val - m :=
          (congrArg Fin.val (congrArg π' hu_eq)).trans h0
        rw [hlt_emb, ite_eq_right (by omega)]; omega
      · have hemb : embF u = ⟨u.val + m, by have := u.isLt; dsimp [m]; omega⟩ := ite_eq_right hu0
        have hu_π := hu u.val (by omega) u.isLt
        rw [hemb]
        by_cases heq_cj : u.val + m = cj
        · rw [ite_eq_left heq_cj] at hu_π
          have hpt : (⟨u.val + m, by have := u.isLt; dsimp [m]; omega⟩ : Fin n) =
              stdCyclePerm π ⟨j - 2, by omega⟩ := Fin.ext heq_cj
          have hu_eq : (⟨u.val, u.isLt⟩ : Fin (j - 1)) = u := rfl
          rw [hu_eq] at hu_π
          rw [ite_eq_left hu_π, hpt, hcj2]
        · rw [ite_eq_right heq_cj] at hu_π
          have hge := htaken ⟨u.val + m, by have := u.isLt; dsimp [m]; omega⟩
            (Or.inr ⟨by change m < u.val + m; omega, heq_cj⟩)
          have hu_eq : (⟨u.val, u.isLt⟩ : Fin (j - 1)) = u := rfl
          rw [hu_eq] at hu_π
          have hpi_eq : (π ⟨u.val + m, by have := u.isLt; dsimp [m]; omega⟩).val =
              (π ⟨u.val + (n - j + 1), by have := u.isLt; omega⟩).val := rfl
          rw [← hpi_eq] at hu_π
          dsimp [π', m] at hu_π hge ⊢
          have hu_ne0 : (contractTailAfterTwo hj hjn hπ u).val ≠ 0 := by omega
          rw [ite_eq_right hu_ne0]; omega
    intro a b
    rw [Fin.lt_def, Fin.lt_def, hrel a, hrel b]
    by_cases ha0 : (π' a).val = 0 <;> by_cases hb0 : (π' b).val = 0
    · rw [ite_eq_left ha0, ite_eq_left hb0]; omega
    · rw [ite_eq_left ha0, ite_eq_right hb0]; omega
    · rw [ite_eq_right ha0, ite_eq_left hb0]; omega
    · rw [ite_eq_right ha0, ite_eq_right hb0]; omega
  rw [Equiv.Perm.avoidsPattern_iff, Equiv.Perm.avoidsPattern_iff, not_iff_not,
    Equiv.Perm.containsPattern_iff_exists_orderEmbedding,
    Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
  refine ⟨fun ⟨e, he⟩ ↦ ⟨e.trans embPos, fun s t ↦ (hiso_emb (e s) (e t)).trans (he s t)⟩, ?_⟩
  rintro ⟨e, he⟩
  have hnm := hno_mid e he
  let e' : Fin σ.size → Fin (j - 1) := fun s ↦
    if (e s).val = 0 then ⟨0, by omega⟩
    else ⟨(e s).val - m, by have := (e s).isLt; dsimp [m]; omega⟩
  have he'_comp : ∀ s : Fin σ.size, embPos (e' s) = e s := fun s ↦ by
    change embF (e' s) = e s
    rcases hnm s with hs0 | hsm
    · have hs_e : e' s = ⟨0, by omega⟩ := ite_eq_left hs0
      rw [hs_e]; change (if (⟨0, by omega⟩ : Fin (j - 1)).val = 0 then ⟨0, by omega⟩ else _) = e s
      rw [ite_eq_left rfl]; exact Fin.ext hs0.symm
    · have hne0 : (e s).val ≠ 0 := by omega
      have hsub_ne0 : (e s).val - m ≠ 0 := by dsimp [m]; omega
      have hs_e : e' s = ⟨(e s).val - m, by have := (e s).isLt; dsimp [m]; omega⟩ :=
        ite_eq_right hne0
      rw [hs_e]
      change (if (⟨(e s).val - m, _⟩ : Fin (j - 1)).val = 0 then _ else _) = e s
      rw [ite_eq_right hsub_ne0]; exact Fin.ext (by dsimp [m]; omega)
  have he'_sm : StrictMono e' := fun a b hab ↦ by
    by_contra hge
    have hemb_le : embPos (e' b) ≤ embPos (e' a) := embPos.monotone (not_lt.mp hge)
    rw [he'_comp b, he'_comp a] at hemb_le
    exact not_lt_of_ge hemb_le (e.strictMono hab)
  refine ⟨OrderEmbedding.ofStrictMono e' he'_sm, fun a b ↦ ?_⟩
  refine (hiso_emb (e' a) (e' b)).symm.trans ?_
  change π (embPos (e' a)) < π (embPos (e' b)) ↔ σ.perm a < σ.perm b
  rw [he'_comp a, he'_comp b]; exact he a b

private lemma avoidsPattern_perm4312_contractTail_top_iff {n : ℕ} (hn3 : 3 ≤ n)
    {π : Equiv.Perm (Fin n)} (hπ : HasIncreasingTailAfterTwo n π) :
    (contractTailAfterTwo (by omega) le_rfl hπ).AvoidsPattern perm4312 ↔
      π.AvoidsPattern perm4312 := by
  refine avoidsPattern_contractTail_of_no_mid (by omega) le_rfl hπ fun e he s ↦ ?_
  have hlast := (oneLine_of_hasIncreasingTailAfterTwo (by omega) le_rfl hπ).2.1
  have hlast' : (π ⟨1, by omega⟩).val = 0 := by
    have heq : (⟨n - n + 1, by omega⟩ : Fin n) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [← heq]; exact hlast
  change (e s).val = 0 ∨ n - n + 1 < (e s).val
  have hm_eq : n - n + 1 = 1 := by omega
  rw [hm_eq]
  by_cases hs0 : (e s).val = 0
  · exact Or.inl hs0
  · refine Or.inr ?_
    by_contra hle
    have hes1 : (e s).val = 1 := by omega
    fin_cases s
    · dsimp at hes1
      have he1 : e ⟨0, by decide⟩ = ⟨1, by omega⟩ := Fin.ext hes1
      have hv0 : (π (e ⟨0, by decide⟩)).val = 0 := by rw [he1, hlast']
      have hlt : (π (e ⟨2, by decide⟩)).val < (π (e ⟨0, by decide⟩)).val :=
        (he ⟨2, by decide⟩ ⟨0, by decide⟩).mpr (by decide)
      omega
    · dsimp at hes1
      have he1 : e ⟨1, by decide⟩ = ⟨1, by omega⟩ := Fin.ext hes1
      have hv0 : (π (e ⟨1, by decide⟩)).val = 0 := by rw [he1, hlast']
      have hlt : (π (e ⟨2, by decide⟩)).val < (π (e ⟨1, by decide⟩)).val :=
        (he ⟨2, by decide⟩ ⟨1, by decide⟩).mpr (by decide)
      omega
    · change (e ⟨2, by decide⟩).val = 1 at hes1
      have h1 : (e ⟨0, by decide⟩).val < (e ⟨1, by decide⟩).val := e.strictMono (by decide)
      have h2 : (e ⟨1, by decide⟩).val < (e ⟨2, by decide⟩).val := e.strictMono (by decide)
      omega
    · change (e ⟨3, by decide⟩).val = 1 at hes1
      have h1 : (e ⟨0, by decide⟩).val < (e ⟨1, by decide⟩).val := e.strictMono (by decide)
      have h2 : (e ⟨1, by decide⟩).val < (e ⟨3, by decide⟩).val := e.strictMono (by decide)
      omega

private lemma avoidsPattern_perm3412_contractTail_top_iff {n : ℕ} (hn3 : 3 ≤ n)
    {π : Equiv.Perm (Fin n)} (hπ : HasIncreasingTailAfterTwo n π) :
    (contractTailAfterTwo (by omega) le_rfl hπ).AvoidsPattern PatternPerm.perm3412 ↔
      π.AvoidsPattern PatternPerm.perm3412 := by
  refine avoidsPattern_contractTail_of_no_mid (by omega) le_rfl hπ fun e he s ↦ ?_
  have hlast := (oneLine_of_hasIncreasingTailAfterTwo (by omega) le_rfl hπ).2.1
  have hlast' : (π ⟨1, by omega⟩).val = 0 := by
    have heq : (⟨n - n + 1, by omega⟩ : Fin n) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [← heq]; exact hlast
  change (e s).val = 0 ∨ n - n + 1 < (e s).val
  have hm_eq : n - n + 1 = 1 := by omega
  rw [hm_eq]
  by_cases hs0 : (e s).val = 0
  · exact Or.inl hs0
  · refine Or.inr ?_
    by_contra hle
    have hes1 : (e s).val = 1 := by omega
    fin_cases s
    · dsimp at hes1
      have he1 : e ⟨0, by decide⟩ = ⟨1, by omega⟩ := Fin.ext hes1
      have hv0 : (π (e ⟨0, by decide⟩)).val = 0 := by rw [he1, hlast']
      have hlt : (π (e ⟨2, by decide⟩)).val < (π (e ⟨0, by decide⟩)).val :=
        (he ⟨2, by decide⟩ ⟨0, by decide⟩).mpr (by decide)
      omega
    · dsimp at hes1
      have he1 : e ⟨1, by decide⟩ = ⟨1, by omega⟩ := Fin.ext hes1
      have hv0 : (π (e ⟨1, by decide⟩)).val = 0 := by rw [he1, hlast']
      have hlt : (π (e ⟨2, by decide⟩)).val < (π (e ⟨1, by decide⟩)).val :=
        (he ⟨2, by decide⟩ ⟨1, by decide⟩).mpr (by decide)
      omega
    · change (e ⟨2, by decide⟩).val = 1 at hes1
      have h1 : (e ⟨0, by decide⟩).val < (e ⟨1, by decide⟩).val := e.strictMono (by decide)
      have h2 : (e ⟨1, by decide⟩).val < (e ⟨2, by decide⟩).val := e.strictMono (by decide)
      omega
    · change (e ⟨3, by decide⟩).val = 1 at hes1
      have h1 : (e ⟨0, by decide⟩).val < (e ⟨1, by decide⟩).val := e.strictMono (by decide)
      have h2 : (e ⟨1, by decide⟩).val < (e ⟨3, by decide⟩).val := e.strictMono (by decide)
      omega

private lemma avoidsPattern_perm3412_contractTail_penult_iff {n : ℕ} (hn5 : 5 ≤ n)
    {π : Equiv.Perm (Fin n)} (hπ : HasIncreasingTailAfterTwo (n - 1) π) :
    (contractTailAfterTwo (by omega) (by omega) hπ).AvoidsPattern PatternPerm.perm3412 ↔
      π.AvoidsPattern PatternPerm.perm3412 := by
  have hj : 2 < n - 1 := by omega
  have hjn : n - 1 ≤ n := by omega
  refine avoidsPattern_contractTail_of_no_mid hj hjn hπ fun e he s ↦ ?_
  rcases oneLine_of_hasIncreasingTailAfterTwo hj hjn hπ with ⟨hstep, hlast, _, _, _⟩
  have hm_eq : n - (n - 1) + 1 = 2 := by omega
  have hv1 : (π ⟨1, by omega⟩).val = 2 := hstep 1 le_rfl (by omega)
  have hv2 : (π ⟨2, by omega⟩).val = 0 := by
    have heq : (⟨n - (n - 1) + 1, by omega⟩ : Fin n) = ⟨2, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [← heq]; exact hlast
  have hv0_ge : 3 ≤ (π ⟨0, by omega⟩).val := by
    have h0_eq : π ⟨0, by omega⟩ = stdCyclePerm π ⟨1, by omega⟩ :=
      (stdCyclePerm_one_apply hπ.1 (by omega)).symm
    have hge := hπ.val_before hj hjn (i := ⟨1, by omega⟩) (by dsimp; omega) (by dsimp; omega)
    rw [h0_eq]; omega
  change (e s).val = 0 ∨ n - (n - 1) + 1 < (e s).val
  rw [hm_eq]
  by_cases hs0 : (e s).val = 0
  · exact Or.inl hs0
  · refine Or.inr ?_
    by_contra hle
    have h12 : (e s).val = 1 ∨ (e s).val = 2 := by omega
    have hpos_01 : (e ⟨0, by decide⟩).val < (e ⟨1, by decide⟩).val := e.strictMono (by decide)
    have hpos_12 : (e ⟨1, by decide⟩).val < (e ⟨2, by decide⟩).val := e.strictMono (by decide)
    have hpos_23 : (e ⟨2, by decide⟩).val < (e ⟨3, by decide⟩).val := e.strictMono (by decide)
    fin_cases s
    · change (e ⟨0, by decide⟩).val = 1 ∨ (e ⟨0, by decide⟩).val = 2 at h12
      rcases h12 with he1 | he2
      · have he_0 : e ⟨0, by decide⟩ = ⟨1, by omega⟩ := Fin.ext he1
        have hp_e0 : (π (e ⟨0, by decide⟩)).val = 2 := by rw [he_0, hv1]
        have hlt_23 : (π (e ⟨2, by decide⟩)).val < (π (e ⟨3, by decide⟩)).val :=
          (he ⟨2, by decide⟩ ⟨3, by decide⟩).mpr (by decide)
        have hlt_30 : (π (e ⟨3, by decide⟩)).val < (π (e ⟨0, by decide⟩)).val :=
          (he ⟨3, by decide⟩ ⟨0, by decide⟩).mpr (by decide)
        have he2_val : (π (e ⟨2, by decide⟩)).val = 0 := by omega
        have he2_eq : e ⟨2, by decide⟩ = ⟨2, by omega⟩ :=
          π.injective (Fin.ext (he2_val.trans hv2.symm))
        have he2_v : (e ⟨2, by decide⟩).val = 2 := congrArg Fin.val he2_eq
        omega
      · have he_0 : e ⟨0, by decide⟩ = ⟨2, by omega⟩ := Fin.ext he2
        have hp_e0 : (π (e ⟨0, by decide⟩)).val = 0 := by rw [he_0, hv2]
        have hlt : (π (e ⟨2, by decide⟩)).val < (π (e ⟨0, by decide⟩)).val :=
          (he ⟨2, by decide⟩ ⟨0, by decide⟩).mpr (by decide)
        omega
    · change (e ⟨1, by decide⟩).val = 1 ∨ (e ⟨1, by decide⟩).val = 2 at h12
      rcases h12 with he1 | he2
      · have he_1 : e ⟨1, by decide⟩ = ⟨1, by omega⟩ := Fin.ext he1
        have he_0 : e ⟨0, by decide⟩ = ⟨0, by omega⟩ :=
          Fin.ext (show (e ⟨0, by decide⟩).val = 0 by omega)
        have hp_0 : 3 ≤ (π (e ⟨0, by decide⟩)).val := by rw [he_0]; exact hv0_ge
        have hp_1 : (π (e ⟨1, by decide⟩)).val = 2 := by rw [he_1, hv1]
        have hlt : (π (e ⟨0, by decide⟩)).val < (π (e ⟨1, by decide⟩)).val :=
          (he ⟨0, by decide⟩ ⟨1, by decide⟩).mpr (by decide)
        omega
      · have he_1 : e ⟨1, by decide⟩ = ⟨2, by omega⟩ := Fin.ext he2
        have hp_1 : (π (e ⟨1, by decide⟩)).val = 0 := by rw [he_1, hv2]
        have hlt : (π (e ⟨2, by decide⟩)).val < (π (e ⟨1, by decide⟩)).val :=
          (he ⟨2, by decide⟩ ⟨1, by decide⟩).mpr (by decide)
        omega
    · change (e ⟨2, by decide⟩).val = 1 ∨ (e ⟨2, by decide⟩).val = 2 at h12
      rcases h12 with he1 | he2
      · omega
      · have he_0 : e ⟨0, by decide⟩ = ⟨0, by omega⟩ :=
          Fin.ext (show (e ⟨0, by decide⟩).val = 0 by omega)
        have he_1 : e ⟨1, by decide⟩ = ⟨1, by omega⟩ :=
          Fin.ext (show (e ⟨1, by decide⟩).val = 1 by omega)
        have hp_0 : 3 ≤ (π (e ⟨0, by decide⟩)).val := by rw [he_0]; exact hv0_ge
        have hp_1 : (π (e ⟨1, by decide⟩)).val = 2 := by rw [he_1, hv1]
        have hlt : (π (e ⟨0, by decide⟩)).val < (π (e ⟨1, by decide⟩)).val :=
          (he ⟨0, by decide⟩ ⟨1, by decide⟩).mpr (by decide)
        omega
    · change (e ⟨3, by decide⟩).val = 1 ∨ (e ⟨3, by decide⟩).val = 2 at h12
      omega

private lemma card_cyclicAvoidsSlice_two_of_iff {n : ℕ} (hn2 : 2 ≤ n) {τ : PatternPerm}
    (hav : ∀ {π : Equiv.Perm (Fin n)} (hπ : HasTwoAtSecond π),
      (contractAtTwo hπ).AvoidsPattern τ ↔ π.AvoidsPattern τ) :
    (cyclicAvoidsSlice n {τ, perm4321} PatternPerm.perm213 2).card =
      cyclicAvoidsCount (n - 1) {τ, perm4321} PatternPerm.perm213 := by
  have h_sub : ∀ π : Equiv.Perm (Fin n),
      π ∈ cyclicAvoidsSlice n {τ, perm4321} PatternPerm.perm213 2 →
      HasTwoAtSecond π := fun π hπ ↦ by
    rcases mem_cyclicAvoidsSlice.mp hπ with ⟨hfin, _, _, hval⟩
    exact ⟨(mem_cyclicAvoidsFinset.mp hfin).1, hn2, hval⟩
  have h_inv_mem : ∀ π' : Equiv.Perm (Fin (n - 1)),
      π' ∈ cyclicAvoidsFinset (n - 1) {τ, perm4321} PatternPerm.perm213 →
      expandAtTwo n hn2 π' ∈
        cyclicAvoidsSlice n {τ, perm4321} PatternPerm.perm213 2 := fun π' hπ' ↦ by
    rcases mem_cyclicAvoidsFinset.mp hπ' with ⟨hcyc', hav', h213'⟩
    have h2 := hasTwoAtSecond_expandAtTwo hn2 π'
    have hright : contractAtTwo h2 = π' :=
      Subtype.mk_eq_mk.mp ((contractAtTwoEquiv n hn2).right_inv ⟨π', hcyc'⟩)
    have h213 : (stdCyclePerm (expandAtTwo n hn2 π')).AvoidsPattern PatternPerm.perm213 :=
      (avoidsPattern_perm213_stdCyclePerm_contractAtTwo_iff h2).mp (by rw [hright]; exact h213')
    have h4321 : (expandAtTwo n hn2 π').AvoidsPattern perm4321 :=
      (avoidsPattern_contractAtTwo_iff_of_isEndingWith21 h2 isEndingWith21_perm4321).mp
        (by rw [hright]; exact hav' perm4321 (by simp))
    have hτ : (expandAtTwo n hn2 π').AvoidsPattern τ :=
      (hav h2).mp (by rw [hright]; exact hav' τ (by simp))
    refine (mem_cyclicAvoidsSlice_of_bounds le_rfl hn2).mpr
      ⟨mem_cyclicAvoidsFinset.mpr ⟨h2.1, fun σ hσ ↦ ?_, h213⟩, h2.stdCyclePerm_one_val⟩
    rcases Finset.mem_insert.mp hσ with hστ | hσ'
    · rw [hστ]; exact hτ
    · rw [Finset.mem_singleton.mp hσ']; exact h4321
  have h_fwd_mem : ∀ π : Equiv.Perm (Fin n),
      (hπ : π ∈ cyclicAvoidsSlice n {τ, perm4321} PatternPerm.perm213 2) →
      contractAtTwo (h_sub π hπ) ∈
        cyclicAvoidsFinset (n - 1) {τ, perm4321} PatternPerm.perm213 := fun π hπ ↦ by
    have h2 := h_sub π hπ
    rcases mem_cyclicAvoidsFinset.mp (mem_cyclicAvoidsSlice.mp hπ).1 with ⟨_, hav_π, h213⟩
    refine mem_cyclicAvoidsFinset.mpr ⟨isCyclicPerm_contractAtTwo h2, fun σ hσ ↦ ?_,
      (avoidsPattern_perm213_stdCyclePerm_contractAtTwo_iff h2).mpr h213⟩
    rcases Finset.mem_insert.mp hσ with hστ | hσ'
    · rw [hστ]; exact (hav h2).mpr (hav_π τ (by simp))
    · rw [Finset.mem_singleton.mp hσ']
      exact (avoidsPattern_contractAtTwo_iff_of_isEndingWith21 h2 isEndingWith21_perm4321).mpr
        (hav_π perm4321 (by simp))
  rw [cyclicAvoidsCount_def]
  refine Finset.card_bij (fun π hπ ↦ contractAtTwo (h_sub π hπ))
    (fun π hπ ↦ h_fwd_mem π hπ) ?_ ?_
  · intro π1 hπ1 π2 hπ2 heq
    have h1 : expandAtTwo n hn2 (contractAtTwo (h_sub π1 hπ1)) = π1 :=
      Subtype.mk_eq_mk.mp ((contractAtTwoEquiv n hn2).left_inv ⟨π1, h_sub π1 hπ1⟩)
    have h2 : expandAtTwo n hn2 (contractAtTwo (h_sub π2 hπ2)) = π2 :=
      Subtype.mk_eq_mk.mp ((contractAtTwoEquiv n hn2).left_inv ⟨π2, h_sub π2 hπ2⟩)
    rw [← h1, ← h2, heq]
  · intro π' hπ'
    refine ⟨expandAtTwo n hn2 π', h_inv_mem π' hπ', ?_⟩
    exact Subtype.mk_eq_mk.mp
      ((contractAtTwoEquiv n hn2).right_inv ⟨π', (mem_cyclicAvoidsFinset.mp hπ').1⟩)

private lemma card_cyclicAvoidsSlice_tail_of_iff {n j : ℕ} (hj3 : 3 ≤ j) (hjn : j ≤ n)
    {τ : PatternPerm}
    (hav : ∀ {π : Equiv.Perm (Fin n)} (hπ : HasIncreasingTailAfterTwo j π),
      (contractTailAfterTwo (by omega) hjn hπ).AvoidsPattern τ ↔ π.AvoidsPattern τ) :
    (cyclicAvoidsSlice n {τ, perm4321} PatternPerm.perm213 j).card =
      cyclicAvoidsCount (j - 1) {τ, perm4321} PatternPerm.perm213 := by
  have hj2 : 2 < j := by omega
  have h_sub : ∀ π : Equiv.Perm (Fin n),
      π ∈ cyclicAvoidsSlice n {τ, perm4321} PatternPerm.perm213 j →
      HasIncreasingTailAfterTwo j π := fun π hπ ↦ by
    rcases mem_cyclicAvoidsSlice.mp hπ with ⟨hfin, _, _, hjval⟩
    rcases mem_cyclicAvoidsFinset.mp hfin with ⟨hcyc, havS, _⟩
    have h4321 : π.AvoidsPattern perm4321 := havS perm4321 (by simp)
    have hafter := stdCyclePerm_after_two_eq_of_avoids_perm4321 hj3 hπ h4321
    refine ⟨hcyc, fun t ht ↦ ?_⟩
    rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht_pos
    · have heq : (⟨j - 1 + 0, ht⟩ : Fin n) = ⟨j - 1, by omega⟩ := Fin.ext (by dsimp)
      rw [heq]; exact hjval
    · rw [hafter ⟨j - 1 + t, ht⟩ (by dsimp; omega)]; dsimp; omega
  have h_inv_mem : ∀ π' : Equiv.Perm (Fin (j - 1)),
      π' ∈ cyclicAvoidsFinset (j - 1) {τ, perm4321} PatternPerm.perm213 →
      expandTailAfterTwo hj2 hjn π' ∈
        cyclicAvoidsSlice n {τ, perm4321} PatternPerm.perm213 j := fun π' hπ' ↦ by
    rcases mem_cyclicAvoidsFinset.mp hπ' with ⟨hcyc', hav', h213'⟩
    have hsuf := hasIncreasingTailAfterTwo_expandTailAfterTwo hj2 hjn π'
    have hright : contractTailAfterTwo hj2 hjn hsuf = π' :=
      Subtype.mk_eq_mk.mp ((tailAfterTwoEquiv hj2 hjn).right_inv ⟨π', hcyc'⟩)
    have h213 :
        (stdCyclePerm (expandTailAfterTwo hj2 hjn π')).AvoidsPattern PatternPerm.perm213 :=
      (avoidsPattern_perm213_stdCyclePerm_contractTailAfterTwo_iff hj2 hjn hsuf).mp
        (by rw [hright]; exact h213')
    have h4321 : (expandTailAfterTwo hj2 hjn π').AvoidsPattern perm4321 :=
      (avoidsPattern_contractTailAfterTwo_iff_of_isEndingWith21 hj2 hjn hsuf
        isEndingWith21_perm4321).mp (by rw [hright]; exact hav' perm4321 (by simp))
    have hτ : (expandTailAfterTwo hj2 hjn π').AvoidsPattern τ :=
      (hav hsuf).mp (by rw [hright]; exact hav' τ (by simp))
    have hj_val : (stdCyclePerm (expandTailAfterTwo hj2 hjn π') ⟨j - 1, by omega⟩).val = 1 := by
      have h0 := hsuf.2 0 (by omega)
      have heq : (⟨j - 1 + 0, by omega⟩ : Fin n) = ⟨j - 1, by omega⟩ := Fin.ext (by dsimp)
      rw [heq] at h0; exact h0
    refine (mem_cyclicAvoidsSlice_of_bounds (by omega) hjn).mpr
      ⟨mem_cyclicAvoidsFinset.mpr ⟨hsuf.1, fun σ hσ ↦ ?_, h213⟩, hj_val⟩
    rcases Finset.mem_insert.mp hσ with hστ | hσ'
    · rw [hστ]; exact hτ
    · rw [Finset.mem_singleton.mp hσ']; exact h4321
  have h_fwd_mem : ∀ π : Equiv.Perm (Fin n),
      (hπ : π ∈ cyclicAvoidsSlice n {τ, perm4321} PatternPerm.perm213 j) →
      contractTailAfterTwo hj2 hjn (h_sub π hπ) ∈
        cyclicAvoidsFinset (j - 1) {τ, perm4321} PatternPerm.perm213 := fun π hπ ↦ by
    have hsuf := h_sub π hπ
    rcases mem_cyclicAvoidsFinset.mp (mem_cyclicAvoidsSlice.mp hπ).1 with ⟨_, hav_π, h213⟩
    refine mem_cyclicAvoidsFinset.mpr
      ⟨isCyclicPerm_contractTailAfterTwo hj2 hjn hsuf, fun σ hσ ↦ ?_,
        (avoidsPattern_perm213_stdCyclePerm_contractTailAfterTwo_iff hj2 hjn hsuf).mpr h213⟩
    rcases Finset.mem_insert.mp hσ with hστ | hσ'
    · rw [hστ]; exact (hav hsuf).mpr (hav_π τ (by simp))
    · rw [Finset.mem_singleton.mp hσ']
      exact (avoidsPattern_contractTailAfterTwo_iff_of_isEndingWith21 hj2 hjn hsuf
        isEndingWith21_perm4321).mpr (hav_π perm4321 (by simp))
  rw [cyclicAvoidsCount_def]
  refine Finset.card_bij (fun π hπ ↦ contractTailAfterTwo hj2 hjn (h_sub π hπ))
    (fun π hπ ↦ h_fwd_mem π hπ) ?_ ?_
  · intro π1 hπ1 π2 hπ2 heq
    have h1 : expandTailAfterTwo hj2 hjn (contractTailAfterTwo hj2 hjn (h_sub π1 hπ1)) = π1 :=
      Subtype.mk_eq_mk.mp ((tailAfterTwoEquiv hj2 hjn).left_inv ⟨π1, h_sub π1 hπ1⟩)
    have h2 : expandTailAfterTwo hj2 hjn (contractTailAfterTwo hj2 hjn (h_sub π2 hπ2)) = π2 :=
      Subtype.mk_eq_mk.mp ((tailAfterTwoEquiv hj2 hjn).left_inv ⟨π2, h_sub π2 hπ2⟩)
    rw [← h1, ← h2, heq]
  · intro π' hπ'
    refine ⟨expandTailAfterTwo hj2 hjn π', h_inv_mem π' hπ', ?_⟩
    exact Subtype.mk_eq_mk.mp
      ((tailAfterTwoEquiv hj2 hjn).right_inv ⟨π', (mem_cyclicAvoidsFinset.mp hπ').1⟩)

/-- Power-of-two enumeration: $a_n(4312, 4321; 213) = a_n(3421, 4321; 312) = 2^{n-2}$
for every integer $n \ge 2$. -/
theorem cyclicAvoidsCount_4312_4321_213 {n : ℕ} (hn : 2 ≤ n) :
    cyclicAvoidsCount n {perm4312, perm4321} PatternPerm.perm213 = 2 ^ (n - 2) ∧
      cyclicAvoidsCount n {PatternPerm.perm3421, perm4321} PatternPerm.perm312 = 2 ^ (n - 2) := by
  suffices hmain : ∀ m : ℕ, 2 ≤ m →
      cyclicAvoidsCount m {perm4312, perm4321} PatternPerm.perm213 = 2 ^ (m - 2) by
    have h213 := hmain n hn
    refine ⟨h213, ?_⟩
    have hsym := cyclicAvoidsCount_pair_perm213_eq_perm312 n perm4312 perm4321
    rw [inv_perm4312, inv_perm4321] at hsym
    rw [← hsym, h213]
  intro m hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases le_or_gt m 4 with hm4 | hm5
    · interval_cases m <;> decide
    · have hslice_mid : ∀ j : ℕ, 2 < j → j < m →
          cyclicAvoidsSlice m {perm4312, perm4321} PatternPerm.perm213 j = ∅ := by
        intro j hj2 hjm
        ext π
        simp only [Finset.notMem_empty, iff_false]
        intro hπ
        rcases mem_cyclicAvoidsSlice.mp hπ with ⟨hfin, _, _, hjval⟩
        rcases mem_cyclicAvoidsFinset.mp hfin with ⟨hcyc, havS, _⟩
        have h4312 : π.AvoidsPattern perm4312 := havS perm4312 (by simp)
        have h4321 : π.AvoidsPattern perm4321 := havS perm4321 (by simp)
        have hafter := stdCyclePerm_after_two_eq_of_avoids_perm4321 (by omega) hπ h4321
        let i1 : Fin m := ⟨0, by omega⟩
        let i2 : Fin m := ⟨1, by omega⟩
        let i3 : Fin m := ⟨m - j + 1, by omega⟩
        let i4 : Fin m := stdCyclePerm π ⟨j - 2, by omega⟩
        have hπ_i1 : m - j + 2 ≤ (π i1).val := by
          dsimp [i1]; rw [← stdCyclePerm_one_apply hcyc (by omega)]
          exact (val_stdCyclePerm_before_two_mem hπ (p := ⟨1, by omega⟩) (by dsimp; omega)
            (by dsimp; omega)).1
        have hπ_i2 : (π i2).val = 2 := by
          have hr1_eq : stdCyclePerm π ⟨j - 1, by omega⟩ = ⟨1, by omega⟩ := Fin.ext hjval
          dsimp [i2]
          rw [← hr1_eq, apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
          have heq_j : (⟨j - 1 + 1, by omega⟩ : Fin m) = ⟨j, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq_j, hafter ⟨j, by omega⟩ (by dsimp; omega)]; dsimp; omega
        have hπ_i3 : (π i3).val = 0 := by
          have hm_last := hafter ⟨m - 1, by omega⟩ (by dsimp; omega)
          dsimp at hm_last
          have hm_eq : stdCyclePerm π ⟨m - 1, by omega⟩ = i3 := Fin.ext (by dsimp [i3]; omega)
          rw [← hm_eq, apply_stdCyclePerm hcyc, finRotate_of_val_last (by dsimp; omega),
            stdCyclePerm_zero_apply]
        have hi4_bounds := val_stdCyclePerm_before_two_mem hπ (p := ⟨j - 2, by omega⟩)
          (by dsimp; omega) (by dsimp; omega)
        have hπ_i4 : (π i4).val = 1 := by
          dsimp [i4]; rw [apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
          have heq_j : (⟨j - 2 + 1, by omega⟩ : Fin m) = ⟨j - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq_j, hjval]
        exact (avoidsPattern_perm4312_iff π).mp h4312 i1 i2 i3 i4
          (Fin.lt_def.mpr (by dsimp [i1, i2]; omega))
          (Fin.lt_def.mpr (by dsimp [i2, i3]; omega))
          (Fin.lt_def.mpr (by dsimp [i3]; omega))
          ⟨Fin.lt_def.mpr (by rw [hπ_i3, hπ_i4]; decide),
           Fin.lt_def.mpr (by rw [hπ_i4, hπ_i2]; decide),
           Fin.lt_def.mpr (by rw [hπ_i2]; omega)⟩
      have hIcc : Finset.Icc 2 m = Finset.Ico 2 (m + 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      have hsplit_bot : ∑ j ∈ Finset.Ico 2 (m + 1),
          (cyclicAvoidsSlice m {perm4312, perm4321} PatternPerm.perm213 j).card =
          (cyclicAvoidsSlice m {perm4312, perm4321} PatternPerm.perm213 2).card +
            ((∑ j ∈ Finset.Ico 3 m,
              (cyclicAvoidsSlice m {perm4312, perm4321} PatternPerm.perm213 j).card) +
              (cyclicAvoidsSlice m {perm4312, perm4321} PatternPerm.perm213 m).card) := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), show 2 + 1 = 3 from rfl,
          Finset.sum_Ico_succ_top (by omega)]
      rw [cyclicAvoidsCount_eq_sum_slice (by omega), hIcc, hsplit_bot]
      have hmid : ∑ j ∈ Finset.Ico 3 m,
          (cyclicAvoidsSlice m {perm4312, perm4321} PatternPerm.perm213 j).card = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [Finset.mem_Ico] at hj
          rw [hslice_mid j (by omega) hj.2, Finset.card_empty]
      rw [hmid, zero_add,
        card_cyclicAvoidsSlice_two_of_iff (by omega)
          (fun hπ ↦ avoidsPattern_perm4312_contractAtTwo_iff (by omega) hπ),
        card_cyclicAvoidsSlice_tail_of_iff (by omega) le_rfl
          (fun hπ ↦ avoidsPattern_perm4312_contractTail_top_iff (by omega) hπ),
        ih (m - 1) (by omega) (by omega)]
      have hpow : m - 2 = (m - 1 - 2) + 1 := by omega
      rw [hpow, pow_succ, mul_two]

/-- Boundary evaluation at $n = 1$: the unique $1$-cycle $(1) \in S_1$ avoids all length-$3$ and
length-$4$ patterns, so $a_1(3412, 4321; 213) = a_1(3412, 4321; 312) = 1$, whereas $P_{1-1} = P_0
= 0$. -/
theorem cyclicAvoidsCount_3412_4321_213_one :
    cyclicAvoidsCount 1 {PatternPerm.perm3412, perm4321} PatternPerm.perm213 = 1 ∧
      cyclicAvoidsCount 1 {PatternPerm.perm3412, perm4321} PatternPerm.perm312 = 1 ∧
      Nat.pell (1 - 1) = 0 ∧
      cyclicAvoidsCount 1 {PatternPerm.perm3412, perm4321} PatternPerm.perm213 ≠
        Nat.pell (1 - 1) := by
  decide

/-- Pell-number enumeration: $a_n(3412, 4321; 213) = a_n(3412, 4321; 312) = P_{n-1}$
for every integer $n \ge 2$. -/
theorem cyclicAvoidsCount_3412_4321_213 {n : ℕ} (hn : 2 ≤ n) :
    cyclicAvoidsCount n {PatternPerm.perm3412, perm4321} PatternPerm.perm213 =
        Nat.pell (n - 1) ∧
      cyclicAvoidsCount n {PatternPerm.perm3412, perm4321} PatternPerm.perm312 =
        Nat.pell (n - 1) := by
  suffices hmain : ∀ m : ℕ, 2 ≤ m →
      cyclicAvoidsCount m {PatternPerm.perm3412, perm4321} PatternPerm.perm213 =
        Nat.pell (m - 1) by
    have h213 := hmain n hn
    refine ⟨h213, ?_⟩
    have hsym := cyclicAvoidsCount_pair_perm213_eq_perm312 n PatternPerm.perm3412 perm4321
    rw [PatternPerm.inv_perm3412, inv_perm4321] at hsym
    rw [← hsym, h213]
  intro m hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases le_or_gt m 4 with hm4 | hm5
    · interval_cases m <;> decide
    · have hslice_mid : ∀ j : ℕ, 2 < j → j < m - 1 →
          cyclicAvoidsSlice m {PatternPerm.perm3412, perm4321} PatternPerm.perm213 j = ∅ := by
        intro j hj2 hjm1
        ext π
        simp only [Finset.notMem_empty, iff_false]
        intro hπ
        rcases mem_cyclicAvoidsSlice.mp hπ with ⟨hfin, _, _, hjval⟩
        rcases mem_cyclicAvoidsFinset.mp hfin with ⟨hcyc, havS, _⟩
        have h3412 : π.AvoidsPattern PatternPerm.perm3412 := havS PatternPerm.perm3412 (by simp)
        have h4321 : π.AvoidsPattern perm4321 := havS perm4321 (by simp)
        have hafter := stdCyclePerm_after_two_eq_of_avoids_perm4321 (by omega) hπ h4321
        let i1 : Fin m := ⟨1, by omega⟩
        let i2 : Fin m := ⟨2, by omega⟩
        let i3 : Fin m := ⟨m - j + 1, by omega⟩
        let i4 : Fin m := stdCyclePerm π ⟨j - 2, by omega⟩
        have hπ_i1 : (π i1).val = 2 := by
          have hr1_eq : stdCyclePerm π ⟨j - 1, by omega⟩ = ⟨1, by omega⟩ := Fin.ext hjval
          dsimp [i1]
          rw [← hr1_eq, apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
          have heq_j : (⟨j - 1 + 1, by omega⟩ : Fin m) = ⟨j, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq_j, hafter ⟨j, by omega⟩ (by dsimp; omega)]; dsimp; omega
        have hπ_i2 : (π i2).val = 3 := by
          have hj_eq : stdCyclePerm π ⟨j, by omega⟩ = ⟨2, by omega⟩ :=
            Fin.ext (by rw [hafter ⟨j, by omega⟩ (by dsimp; omega)]; dsimp; omega)
          dsimp [i2]
          rw [← hj_eq, apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
          rw [hafter ⟨j + 1, by omega⟩ (by dsimp; omega)]; dsimp; omega
        have hπ_i3 : (π i3).val = 0 := by
          have hm_last := hafter ⟨m - 1, by omega⟩ (by dsimp; omega)
          dsimp at hm_last
          have hm_eq : stdCyclePerm π ⟨m - 1, by omega⟩ = i3 := Fin.ext (by dsimp [i3]; omega)
          rw [← hm_eq, apply_stdCyclePerm hcyc, finRotate_of_val_last (by dsimp; omega),
            stdCyclePerm_zero_apply]
        have hi4_bounds := val_stdCyclePerm_before_two_mem hπ (p := ⟨j - 2, by omega⟩)
          (by dsimp; omega) (by dsimp; omega)
        have hπ_i4 : (π i4).val = 1 := by
          dsimp [i4]; rw [apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
          have heq_j : (⟨j - 2 + 1, by omega⟩ : Fin m) = ⟨j - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq_j, hjval]
        exact (Equiv.Perm.avoidsPattern_perm3412_iff π).mp h3412 i1 i2 i3 i4
          (Fin.lt_def.mpr (by dsimp [i1, i2]; omega))
          (Fin.lt_def.mpr (by dsimp [i2, i3]; omega))
          (Fin.lt_def.mpr (by dsimp [i3]; omega))
          ⟨Fin.lt_def.mpr (by rw [hπ_i3, hπ_i4]; decide),
           Fin.lt_def.mpr (by rw [hπ_i4, hπ_i1]; decide),
           Fin.lt_def.mpr (by rw [hπ_i1, hπ_i2]; decide)⟩
      have hIcc : Finset.Icc 2 m = Finset.Ico 2 (m + 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      have hsplit_top : ∑ k ∈ Finset.Ico 2 (m + 1),
          (cyclicAvoidsSlice m {PatternPerm.perm3412, perm4321} PatternPerm.perm213 k).card =
          (cyclicAvoidsSlice m {PatternPerm.perm3412, perm4321} PatternPerm.perm213 2).card +
            ((∑ k ∈ Finset.Ico 3 (m - 1),
              (cyclicAvoidsSlice m {PatternPerm.perm3412, perm4321} PatternPerm.perm213 k).card) +
              (cyclicAvoidsSlice m {PatternPerm.perm3412, perm4321}
                PatternPerm.perm213 (m - 1)).card +
              (cyclicAvoidsSlice m {PatternPerm.perm3412, perm4321}
                PatternPerm.perm213 m).card) := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), show 2 + 1 = 3 from rfl,
          Finset.sum_Ico_succ_top (by omega), show m = (m - 1) + 1 by omega,
          Finset.sum_Ico_succ_top (by omega), show (m - 1) + 1 = m by omega]
      rw [cyclicAvoidsCount_eq_sum_slice (by omega), hIcc, hsplit_top]
      have hmid : ∑ j ∈ Finset.Ico 3 (m - 1),
          (cyclicAvoidsSlice m {PatternPerm.perm3412, perm4321} PatternPerm.perm213 j).card = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [Finset.mem_Ico] at hj
          rw [hslice_mid j (by omega) hj.2, Finset.card_empty]
      rw [hmid, zero_add,
        card_cyclicAvoidsSlice_two_of_iff (by omega)
          (fun hπ ↦ avoidsPattern_perm3412_contractAtTwo_iff (by omega) hπ),
        card_cyclicAvoidsSlice_tail_of_iff (by omega) (by omega)
          (fun hπ ↦ avoidsPattern_perm3412_contractTail_penult_iff (by omega) hπ),
        card_cyclicAvoidsSlice_tail_of_iff (by omega) le_rfl
          (fun hπ ↦ avoidsPattern_perm3412_contractTail_top_iff (by omega) hπ),
        ih (m - 1) (by omega) (by omega),
        show m - 1 - 1 = m - 2 by omega,
        ih (m - 2) (by omega) (by omega)]
      have hpell : m - 1 = (m - 3) + 2 := by omega
      have hp2 : m - 2 - 1 = m - 3 := by omega
      rw [hpell, hp2, Nat.pell_add_two]
      have hp1' : m - 2 = (m - 3) + 1 := by omega
      rw [hp1']; omega

/-- Concrete length-`5` pattern `45321` ending in `2, 1` (`k = 5 > 4`). -/
def perm45321 : PatternPerm :=
  PatternPerm.ofList [4, 5, 3, 2, 1] (by decide) (by decide) (by decide)

@[simp, grind =] theorem size_perm45321 : perm45321.size = 5 := rfl

@[simp] theorem isEndingWith21_perm45321 : IsEndingWith21 perm45321 := by decide

/-- Non-degenerate intended-domain witness (`k = 5 > 4`, `n = 6`): `perm45321` has length `5`,
satisfies `IsEndingWith21`, and $a_6(45321, 4321; 213) = F_9 = 34$. -/
theorem cyclicAvoidsCount_perm45321_4321_213_six :
    IsEndingWith21 perm45321 ∧ perm45321.size = 5 ∧
      cyclicAvoidsCount 6 {perm45321, perm4321} PatternPerm.perm213 = 34 := by
  refine ⟨isEndingWith21_perm45321, rfl, ?_⟩
  simpa [show Nat.fib (2 * 6 - 3) = 34 by decide] using
    (cyclicAvoidsCount_endsWith21_4321_213 isEndingWith21_perm45321 (n := 6) (by decide)).1

end Section3

end Papers.arxiv_2505_02045
