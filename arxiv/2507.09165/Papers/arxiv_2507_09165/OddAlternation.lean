module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shucheng Kang, Haoyu Han, Antoine Groudiev, and Heng Yang, "Factorization-free Orthogonal
Projection onto the Positive Semidefinite Cone with Composite Polynomial Filtering",
arXiv:2507.09165 (2025), https://arxiv.org/abs/2507.09165. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2507_09165.OddPolynomials

/-!
# Odd Chebyshev Alternation Theorem and Global Uniqueness

Chebyshev alternation characterization and global uniqueness for best uniform odd polynomial
approximation on positive compact intervals `Set.Icc a b` (`0 < a < b`), supporting Appendix A and
Stage I of `arXiv:2507.09165`:
1. **Alternating mesh sign-block decomposition and separating odd perturbation**: uniform continuity
   mesh partitioning `Set.Icc a b`, alternating sign blocks, and construction of an improved odd
   approximant whenever `IsOddEquioscillatingOn` fails.
2. **Odd Chebyshev alternation theorem**: `bestOddError_eq_norm_iff_isOddEquioscillatingOn`.
3. **Global uniqueness and canonical approximant**: `eq_of_norm_sub_eq_bestOddError`,
   `existsUnique_bestOddApproximant`, and the `bestOddApproximant` API.

## Main declarations

`Papers.arxiv_2507_09165.bestOddError_eq_norm_iff_isOddEquioscillatingOn`,
`Papers.arxiv_2507_09165.eq_of_norm_sub_eq_bestOddError`,
`Papers.arxiv_2507_09165.existsUnique_bestOddApproximant`,
`Papers.arxiv_2507_09165.bestOddApproximant`,
`Papers.arxiv_2507_09165.bestOddApproximant_mem`,
`Papers.arxiv_2507_09165.norm_sub_bestOddApproximant`,
`Papers.arxiv_2507_09165.bestOddApproximant_eq_of_norm_eq`,
`Papers.arxiv_2507_09165.bestOddApproximant_eq_of_isOddEquioscillatingOn`.

## Source correspondence

Compiled TeX in `arXiv:2507.09165`:
- `sections/appendix.tex`: existence and uniqueness of the odd minimax polynomial in
  `\label{app:eq:minimax}`.
- `sections/method_new.tex`: uniqueness of the odd minimax solution in `\label{eq:comp:remez-2}`
  used in `\label{thm:comp:minimax}`.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2507_09165

/-! ### 1. Separating Odd Perturbations and Mesh Alternation Decomposition -/

section AlternationHelpers

private lemma abs_sign_mul_negOnePow' {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ) :
    |σ * (-1) ^ k| = 1 := by
  rcases hσ with rfl | rfl <;> simp

private lemma sign_mul_negOnePow_sq' {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ) :
    (σ * (-1) ^ k) ^ 2 = 1 := by
  rw [← sq_abs, abs_sign_mul_negOnePow' hσ k, one_pow]

private lemma sign_mul_negOnePow_cases {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ) :
    σ * (-1) ^ k = 1 ∨ σ * (-1) ^ k = -1 := by
  rcases hσ with rfl | rfl <;> rcases neg_one_pow_eq_or ℝ k with h | h <;> simp [h]

private lemma sign_mul_negOnePow_ne_zero {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ) :
    σ * (-1) ^ k ≠ 0 := by
  rcases sign_mul_negOnePow_cases hσ k with h | h <;> rw [h] <;> norm_num

private lemma opp_of_sign_ne {s u : ℝ} (hs : s = 1 ∨ s = -1) (hu : u = 1 ∨ u = -1) (hne : s ≠ u) :
    s = -u := by
  rcases hs with rfl | rfl <;> rcases hu with rfl | rfl <;>
    first | exact absurd rfl hne | norm_num

private lemma sign_negOnePow_mul_eq_abs' {σ y : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ)
    (hpos : 0 < σ * (-1) ^ k * y) : σ * (-1) ^ k * y = |y| := by
  rw [← abs_of_pos hpos, abs_mul, abs_sign_mul_negOnePow' hσ k, one_mul]

private lemma signed_res_le_norm' {a b σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ)
    (f : C(Set.Icc a b, ℝ)) (q : ℝ[X]) (x : ℝ) (hx : x ∈ Set.Icc a b) :
    σ * (-1) ^ k * (f ⟨x, hx⟩ - q.eval x) ≤ ‖f - q.toContinuousMapOn (Set.Icc a b)‖ :=
  (le_abs_self _).trans (by
    rw [abs_mul, abs_sign_mul_negOnePow' hσ k, one_mul]
    simpa [Real.norm_eq_abs] using
      ContinuousMap.norm_coe_le_norm (f - q.toContinuousMapOn (Set.Icc a b)) ⟨x, hx⟩)

private lemma exists_subinterval_mem {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ∃ j < N, x ∈ Set.Icc (a + (j : ℝ) / N * (b - a)) (a + ((j + 1 : ℕ) : ℝ) / N * (b - a)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hba : 0 < b - a := sub_pos.mpr hab
  by_cases hxb : x = b
  · refine ⟨N - 1, Nat.sub_lt hN zero_lt_one, ?_, ?_⟩
    · rw [hxb]
      have hle : ((N - 1 : ℕ) : ℝ) / N ≤ 1 :=
        (div_le_one hN_pos).mpr (by exact_mod_cast Nat.sub_le N 1)
      nlinarith
    · rw [hxb, show N - 1 + 1 = N by omega, div_self hN_pos.ne']; linarith
  · set t : ℝ := (x - a) / (b - a) * N
    have ht_nonneg : 0 ≤ t := by have := sub_nonneg.mpr hx.1; positivity
    let j : ℕ := ⌊t⌋₊
    have hj_le : (j : ℝ) ≤ t := Nat.floor_le ht_nonneg
    have ht_lt : t < (j : ℝ) + 1 := Nat.lt_floor_add_one t
    have ht_lt_N : t < N := by
      simpa using mul_lt_mul_of_pos_right
        ((div_lt_one hba).mpr (by linarith [lt_of_le_of_ne hx.2 hxb])) hN_pos
    refine ⟨j, by exact_mod_cast hj_le.trans_lt ht_lt_N, ?_, ?_⟩
    · linarith [(le_div_iff₀ hba).mp ((div_le_iff₀ hN_pos).mpr hj_le)]
    · have h2 : (x - a) / (b - a) ≤ ((j + 1 : ℕ) : ℝ) / N := by
        rw [le_div_iff₀ hN_pos]; push_cast; exact ht_lt.le
      linarith [(div_le_iff₀ hba).mp h2]

private lemma subinterval_subset_Icc {a b : ℝ} (hab : a ≤ b) {N j : ℕ} (hj : j < N) :
    Set.Icc (a + (j : ℝ) / N * (b - a)) (a + ((j + 1 : ℕ) : ℝ) / N * (b - a)) ⊆ Set.Icc a b := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj)
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  intro x hx
  refine ⟨?_, ?_⟩
  · have hnonneg : 0 ≤ (j : ℝ) / N * (b - a) := by positivity
    linarith [hx.1]
  · have hle1 : ((j + 1 : ℕ) : ℝ) / N ≤ 1 := by rw [div_le_one hN_pos]; exact_mod_cast hj
    nlinarith [hx.2]

private lemma exists_alternating_blocks_of_no_adj_opp :
    ∀ (N : ℕ) (τ : ℕ → ℝ),
      (∀ j < N, τ j = 0 ∨ τ j = 1 ∨ τ j = -1) →
      (∃ j < N, τ j ≠ 0) →
      (∀ j, j + 1 < N → τ j ≠ 0 → τ (j + 1) ≠ 0 → τ j = τ (j + 1)) →
      ∃ (m : ℕ) (σ : ℝ) (rep : Fin (m + 1) → ℕ) (sep : Fin m → ℕ),
        (σ = 1 ∨ σ = -1) ∧
        StrictMono rep ∧
        (∀ q : Fin (m + 1), rep q < N ∧ τ (rep q) = σ * (-1) ^ (q : ℕ)) ∧
        (∀ q : Fin m, sep q + 1 < N ∧ τ (sep q + 1) = 0) ∧
        (∀ j < N, τ j ≠ 0 →
          ∃ k : Fin (m + 1),
            τ j = σ * (-1) ^ (k : ℕ) ∧
            (∀ q : Fin m, (q : ℕ) < (k : ℕ) → sep q + 1 < j) ∧
            (∀ q : Fin m, (k : ℕ) ≤ (q : ℕ) → j ≤ sep q)) := by
  intro N
  induction N with
  | zero => rintro τ - ⟨j, hj, -⟩ -; exact absurd hj (Nat.not_lt_zero j)
  | succ N ih =>
    intro τ hτ hne hadj
    by_cases hprev : ∃ j < N, τ j ≠ 0
    · obtain ⟨m, σ, rep, sep, hσ, hrep_mono, hrep, hsep, hcov⟩ :=
        ih τ (fun j hj ↦ hτ j (Nat.lt_succ_of_lt hj)) hprev
          (fun j hj ↦ hadj j (Nat.lt_succ_of_lt hj))
      by_cases hkeep : τ N = 0 ∨ τ N = σ * (-1) ^ m
      · refine ⟨m, σ, rep, sep, hσ, hrep_mono,
          fun q ↦ ⟨Nat.lt_succ_of_lt (hrep q).1, (hrep q).2⟩,
          fun q ↦ ⟨Nat.lt_succ_of_lt (hsep q).1, (hsep q).2⟩, fun j hj hτj ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjN | rfl
        · exact hcov j hjN hτj
        · exact ⟨Fin.last m, by simpa using hkeep.resolve_left hτj, fun q _ ↦ (hsep q).1,
            fun q hle ↦ absurd (lt_of_lt_of_le q.isLt (by simpa using hle)) (lt_irrefl _)⟩
      · push Not at hkeep
        rcases hkeep with ⟨hlast, hsame⟩
        have hN_pos : 0 < N := by rcases hprev with ⟨j, hj, _⟩; exact Nat.zero_lt_of_lt hj
        have hprev_zero : τ (N - 1) = 0 := by
          by_contra hprev_ne
          obtain ⟨k, hk_sign, _, hk_le⟩ :=
            hcov (N - 1) (Nat.sub_lt hN_pos zero_lt_one) hprev_ne
          have hk_last : k = Fin.last m := by
            by_contra hk_ne
            have hk_lt : (k : ℕ) < m := lt_of_le_of_ne (Fin.is_le k) fun h ↦ hk_ne (Fin.ext h)
            have hle1 := hk_le ⟨k, hk_lt⟩ le_rfl
            have hlt1 := (hsep ⟨k, hk_lt⟩).1
            omega
          have hlast' : τ (N - 1 + 1) ≠ 0 := by rwa [Nat.sub_add_cancel hN_pos]
          have heq_adj : τ (N - 1) = τ N := by
            simpa [Nat.sub_add_cancel hN_pos] using hadj (N - 1) (by omega) hprev_ne hlast'
          rw [heq_adj, hk_last] at hk_sign
          exact hsame (by simpa using hk_sign)
        have hN_opp : τ N = σ * (-1) ^ (m + 1) := by
          have hopp := opp_of_sign_ne ((hτ N (Nat.lt_succ_self N)).resolve_left hlast)
            (sign_mul_negOnePow_cases hσ m) hsame
          rw [pow_succ, hopp]; ring
        have hN_ge2 : 2 ≤ N := by
          rcases hprev with ⟨j, hj, hτj⟩
          by_contra hlt2; exact hτj (by rwa [show j = N - 1 by omega])
        let rep' : Fin (m + 2) → ℕ := Fin.snoc rep N
        let sep' : Fin (m + 1) → ℕ := Fin.snoc sep (N - 2)
        refine ⟨m + 1, σ, rep', sep', hσ, ?_, ?_, ?_, fun j hj hτj ↦ ?_⟩
        · intro a b hab
          rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl
          · rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
            · simpa [rep'] using hrep_mono (Fin.castSucc_lt_castSucc_iff.mp hab)
            · simpa [rep'] using (hrep a').1
          · exact absurd hab (not_lt_of_ge (Fin.le_last b))
        · intro q; rcases Fin.eq_castSucc_or_eq_last q with ⟨q', rfl⟩ | rfl
          · simpa [rep', Fin.val_castSucc] using
              And.intro (Nat.lt_succ_of_lt (hrep q').1) (hrep q').2
          · simpa [rep'] using And.intro (Nat.lt_succ_self N) hN_opp
        · intro q; rcases Fin.eq_castSucc_or_eq_last q with ⟨q', rfl⟩ | rfl
          · simpa [sep'] using And.intro (Nat.lt_succ_of_lt (hsep q').1) (hsep q').2
          · simp only [sep', Fin.snoc_last]
            exact ⟨by omega, by rwa [show N - 2 + 1 = N - 1 by omega]⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjN | rfl
          · have hj_lt_N1 : j < N - 1 := by
              by_contra hge; exact hτj (by rwa [show j = N - 1 by omega])
            obtain ⟨k, hk_sign, hk_gt, hk_le⟩ := hcov j hjN hτj
            refine ⟨k.castSucc, by simpa [Fin.val_castSucc] using hk_sign,
              fun q hq ↦ ?_, fun q hq ↦ ?_⟩
            · rcases Fin.eq_castSucc_or_eq_last q with ⟨q', rfl⟩ | rfl
              · simpa [sep'] using hk_gt q' (by simpa [Fin.val_castSucc] using hq)
              · simp only [Fin.val_last, Fin.val_castSucc] at hq
                exact absurd (lt_of_le_of_lt (Fin.is_le k) hq) (lt_irrefl _)
            · rcases Fin.eq_castSucc_or_eq_last q with ⟨q', rfl⟩ | rfl
              · simpa [sep'] using hk_le q' (by simpa [Fin.val_castSucc] using hq)
              · simp only [sep', Fin.snoc_last]; omega
          · refine ⟨Fin.last (m + 1), by simpa using hN_opp, fun q _ ↦ ?_, fun q hq ↦ ?_⟩
            · rcases Fin.eq_castSucc_or_eq_last q with ⟨q', rfl⟩ | rfl
              · simpa [sep'] using (hsep q').1
              · simp only [sep', Fin.snoc_last]; omega
            · simp only [Fin.val_last] at hq
              exact absurd (lt_of_lt_of_le q.isLt hq) (lt_irrefl _)
    · push Not at hprev
      have hlast_ne : τ N ≠ 0 := by
        rcases hne with ⟨j, hj, hτj⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjN | rfl
        · exact absurd (hprev j hjN) hτj
        · exact hτj
      have hσ : τ N = 1 ∨ τ N = -1 := (hτ N (Nat.lt_succ_self N)).resolve_left hlast_ne
      refine ⟨0, τ N, fun _ ↦ N, Fin.elim0, hσ, fun a b hab ↦ by omega,
        fun q ↦ by rw [show (q : ℕ) = 0 by omega]; simp,
        fun q ↦ q.elim0, fun j hj hτj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjN | rfl
      · exact absurd (hprev j hjN) hτj
      · exact ⟨0, by simp, fun q ↦ q.elim0, fun q ↦ q.elim0⟩

private lemma card_filter_lt_eq {m : ℕ} (k : ℕ) (hk : k ≤ m) :
    (Finset.univ.filter fun q : Fin m ↦ (q : ℕ) < k).card = k := by
  have heq : (Finset.univ.filter fun q : Fin m ↦ (q : ℕ) < k) =
      Finset.univ.map (Fin.castLEEmb hk) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply]
    exact ⟨fun hq ↦ ⟨⟨q.1, hq⟩, rfl⟩, by rintro ⟨i, rfl⟩; exact i.2⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma odd_sign_and_bound_prod_sep {m : ℕ} {a σ δ x : ℝ} (ha : 0 < a)
    (hax : a ≤ x) (hσ : σ = 1 ∨ σ = -1) (hδ : 0 < δ) {z : Fin m → ℝ}
    (haz : ∀ q, a ≤ z q) {k : Fin (m + 1)}
    (hlt : ∀ q : Fin m, (q : ℕ) < (k : ℕ) → δ ≤ x - z q)
    (hgt : ∀ q : Fin m, (k : ℕ) ≤ (q : ℕ) → δ ≤ z q - x) :
    0 < σ * (-1) ^ (k : ℕ) * (x * (σ * ∏ q : Fin m, (z q ^ 2 - x ^ 2))) ∧
      a * (2 * a * δ) ^ m ≤ |x * (σ * ∏ q : Fin m, (z q ^ 2 - x ^ 2))| := by
  have habs_σ : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hx_pos : 0 < x := ha.trans_le hax
  have hbound : a * (2 * a * δ) ^ m ≤ |x * (σ * ∏ q : Fin m, (z q ^ 2 - x ^ 2))| := by
    rw [abs_mul, abs_of_pos hx_pos, abs_mul, habs_σ, one_mul, Finset.abs_prod]
    refine mul_le_mul hax ?_ (by positivity) hx_pos.le
    calc (2 * a * δ) ^ m
        = ∏ _q : Fin m, (2 * a * δ) := by simp
      _ ≤ ∏ q : Fin m, |z q ^ 2 - x ^ 2| := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun q _ ↦ ?_
          have hsum : 2 * a ≤ z q + x := by linarith [haz q]
          have hfac : z q ^ 2 - x ^ 2 = (z q - x) * (z q + x) := by ring
          by_cases hqk : (q : ℕ) < (k : ℕ)
          · rw [abs_sub_comm]
            have hfac' : (x - z q) * (z q + x) = x ^ 2 - z q ^ 2 := by ring
            have hmul : 2 * a * δ ≤ (x - z q) * (z q + x) :=
              (show 2 * a * δ = δ * (2 * a) by ring) ▸
                mul_le_mul (hlt q hqk) hsum (by positivity) (by linarith [hlt q hqk])
            exact (hmul.trans_eq hfac').trans (le_abs_self _)
          · rw [hfac]
            exact ((mul_le_mul hsum (hgt q (Nat.le_of_not_lt hqk)) hδ.le (by linarith)).trans_eq
              (by ring)).trans (le_abs_self _)
  refine ⟨?_, hbound⟩
  let S₁ : Finset (Fin m) := Finset.univ.filter fun q : Fin m ↦ (q : ℕ) < (k : ℕ)
  let S₂ : Finset (Fin m) := Finset.univ.filter fun q : Fin m ↦ ¬ ((q : ℕ) < (k : ℕ))
  have hunion : S₁ ∪ S₂ = Finset.univ := Finset.filter_union_filter_not_eq _ _
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter_filter_not _ _ _
  have hcard : S₁.card = (k : ℕ) := card_filter_lt_eq k (Fin.is_le k)
  have hprod1 : 0 < ∏ q ∈ S₁, -(z q ^ 2 - x ^ 2) := Finset.prod_pos fun q hq ↦ by
    have hdiff := hlt q (Finset.mem_filter.mp hq).2
    have hsum : 0 < z q + x := by linarith [haz q]
    have heq : -(z q ^ 2 - x ^ 2) = (x - z q) * (z q + x) := by ring
    rw [heq]; exact mul_pos (hδ.trans_le hdiff) hsum
  have hprod2 : 0 < ∏ q ∈ S₂, (z q ^ 2 - x ^ 2) := Finset.prod_pos fun q hq ↦ by
    have hdiff := hgt q (Nat.le_of_not_lt (Finset.mem_filter.mp hq).2)
    have hsum : 0 < z q + x := by linarith [haz q]
    have heq : z q ^ 2 - x ^ 2 = (z q - x) * (z q + x) := by ring
    rw [heq]; exact mul_pos (hδ.trans_le hdiff) hsum
  have hprod_split : (∏ q : Fin m, (z q ^ 2 - x ^ 2)) =
      (-1) ^ (k : ℕ) * ((∏ q ∈ S₁, -(z q ^ 2 - x ^ 2)) * ∏ q ∈ S₂, (z q ^ 2 - x ^ 2)) := by
    rw [← hunion, Finset.prod_union hdisj]
    have hS1_eq : (∏ q ∈ S₁, (z q ^ 2 - x ^ 2)) =
        (-1) ^ (k : ℕ) * ∏ q ∈ S₁, -(z q ^ 2 - x ^ 2) := by
      have htmp : (∏ q ∈ S₁, (z q ^ 2 - x ^ 2)) = ∏ q ∈ S₁, (-1 : ℝ) * -(z q ^ 2 - x ^ 2) :=
        Finset.prod_congr rfl fun q _ ↦ by ring
      rw [htmp, Finset.prod_mul_distrib, Finset.prod_const, hcard]
    rw [hS1_eq, mul_assoc]
  rw [show σ * (-1) ^ (k : ℕ) * (x * (σ * ∏ q : Fin m, (z q ^ 2 - x ^ 2))) =
      x * ((σ * (-1) ^ (k : ℕ)) ^ 2 *
        ((∏ q ∈ S₁, -(z q ^ 2 - x ^ 2)) * ∏ q ∈ S₂, (z q ^ 2 - x ^ 2))) by rw [hprod_split]; ring,
    sign_mul_negOnePow_sq' hσ k, one_mul]
  exact mul_pos hx_pos (mul_pos hprod1 hprod2)

private lemma not_bestOddError_of_sep_polynomial {a b : ℝ} (ha : 0 < a) {d m : ℕ}
    (hm : m < (d + 1) / 2) (f : C(Set.Icc a b, ℝ)) {p : ℝ[X]} (hp : p ∈ oddDegreeLE d)
    (hE_pos : 0 < ‖f - p.toContinuousMapOn (Set.Icc a b)‖)
    {σ δ M₀ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hδ : 0 < δ) (hM₀_nonneg : 0 ≤ M₀)
    (hM₀_lt : M₀ < ‖f - p.toContinuousMapOn (Set.Icc a b)‖) {z : Fin m → ℝ}
    (hz_mem : ∀ q, z q ∈ Set.Icc a b)
    (hcover : ∀ t : Set.Icc a b,
      |(f - p.toContinuousMapOn (Set.Icc a b)) t| ≤ M₀ ∨
        (‖f - p.toContinuousMapOn (Set.Icc a b)‖ / 2 <
            |(f - p.toContinuousMapOn (Set.Icc a b)) t| ∧
          ∃ k : Fin (m + 1),
            0 < σ * (-1) ^ (k : ℕ) * (f - p.toContinuousMapOn (Set.Icc a b)) t ∧
            (∀ q : Fin m, (q : ℕ) < (k : ℕ) → δ ≤ t.1 - z q) ∧
            (∀ q : Fin m, (k : ℕ) ≤ (q : ℕ) → δ ≤ z q - t.1))) :
    ‖f - p.toContinuousMapOn (Set.Icc a b)‖ ≠ bestOddError a b d f := by
  set r : C(Set.Icc a b, ℝ) := f - p.toContinuousMapOn (Set.Icc a b)
  set E : ℝ := ‖r‖
  let sq : ℝ[X] := Polynomial.C σ * ∏ q : Fin m, (Polynomial.C (z q ^ 2) - Polynomial.X)
  let s : ℝ[X] := oddMulXCompSq sq
  have hs_eval : ∀ x : ℝ, s.eval x = x * (σ * ∏ q : Fin m, (z q ^ 2 - x ^ 2)) := fun x ↦ by
    simp [s, sq, Polynomial.eval_prod]
  have hs_mem : s ∈ oddDegreeLE d := by
    rw [oddMulXCompSq_mem_oddDegreeLE_iff, Polynomial.mem_degreeLT]
    have hsq_deg : sq.degree ≤ (m : WithBot ℕ) := by
      have hC_deg : (Polynomial.C σ : ℝ[X]).degree ≤ 0 := Polynomial.degree_C_le
      have hprod_deg : (∏ q : Fin m, (Polynomial.C (z q ^ 2) - Polynomial.X)).degree ≤
          (m : WithBot ℕ) := by
        calc (∏ q : Fin m, (Polynomial.C (z q ^ 2) - Polynomial.X)).degree
            ≤ ∑ _q : Fin m, (1 : WithBot ℕ) := by
                refine (Polynomial.degree_prod_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
                have hsub : Polynomial.C (z q ^ 2) - (Polynomial.X : ℝ[X]) =
                    -(Polynomial.X - Polynomial.C (z q ^ 2)) := by ring
                rw [hsub, Polynomial.degree_neg, Polynomial.degree_X_sub_C]
          _ = (m : WithBot ℕ) := by simp
      calc sq.degree ≤ (Polynomial.C σ : ℝ[X]).degree +
              (∏ q : Fin m, (Polynomial.C (z q ^ 2) - Polynomial.X)).degree :=
            Polynomial.degree_mul_le _ _
        _ ≤ 0 + (m : WithBot ℕ) := add_le_add hC_deg hprod_deg
        _ = (m : WithBot ℕ) := zero_add _
    exact hsq_deg.trans_lt (Nat.cast_lt.mpr hm)
  let S_map : C(Set.Icc a b, ℝ) := s.toContinuousMapOn (Set.Icc a b)
  let ε : ℝ := min (E / 4) ((E - M₀) / 4) / (‖S_map‖ + 1)
  have hS_pos : 0 < ‖S_map‖ + 1 := by positivity
  have hε_pos : 0 < ε := div_pos (lt_min (by linarith) (by linarith)) hS_pos
  have hε_mul : ε * (‖S_map‖ + 1) = min (E / 4) ((E - M₀) / 4) := div_mul_cancel₀ _ hS_pos.ne'
  have hε_lt1 : ε * ‖S_map‖ < E / 4 := by
    nlinarith [min_le_left (E / 4) ((E - M₀) / 4), norm_nonneg S_map]
  have hε_lt2 : ε * ‖S_map‖ < (E - M₀) / 4 := by
    nlinarith [min_le_right (E / 4) ((E - M₀) / 4), norm_nonneg S_map]
  let c₀ : ℝ := a * (2 * a * δ) ^ m
  let B : ℝ := max ((E + M₀) / 2) (E - ε * c₀)
  have hc₀_pos : 0 < c₀ := by positivity
  have hB_lt_E : B < E := max_lt (by linarith) (by nlinarith)
  have hB_nonneg : 0 ≤ B := le_trans (by linarith) (le_max_left _ _)
  let p_new : ℝ[X] := p + ε • s
  have hp_new_mem : p_new ∈ oddDegreeLE d := add_mem hp (Submodule.smul_mem _ ε hs_mem)
  have hp_new_map : p_new.toContinuousMapOn (Set.Icc a b) =
      p.toContinuousMapOn (Set.Icc a b) + ε • S_map := by
    change Polynomial.toContinuousMapOnAlgHom (Set.Icc a b) (p + ε • s) = _
    rw [map_add, map_smul]; rfl
  have hp_new_norm : ‖f - p_new.toContinuousMapOn (Set.Icc a b)‖ ≤ B := by
    refine (ContinuousMap.norm_le _ hB_nonneg).mpr fun t ↦ ?_
    have ht_eq : (f - p_new.toContinuousMapOn (Set.Icc a b)) t = r t - ε * s.eval t.1 := by
      have hs_t : S_map t = s.eval t.1 := by simp [S_map]
      rw [hp_new_map]
      simp only [r, ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
        smul_eq_mul, hs_t]; ring
    rw [ht_eq, Real.norm_eq_abs]
    have hs_le_norm : |s.eval t.1| ≤ ‖S_map‖ := by
      simpa [S_map, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm S_map t
    have hεs_le : ε * |s.eval t.1| ≤ ε * ‖S_map‖ := mul_le_mul_of_nonneg_left hs_le_norm hε_pos.le
    rcases hcover t with hlow | ⟨hhigh, k, hr_sign, hlt, hgt⟩
    · have htri : |r t - ε * s.eval t.1| ≤ |r t| + ε * |s.eval t.1| := by
        simpa [abs_mul, abs_of_pos hε_pos] using abs_sub (r t) (ε * s.eval t.1)
      exact (by linarith : |r t - ε * s.eval t.1| ≤ (E + M₀) / 2).trans (le_max_left _ _)
    · obtain ⟨hs_sign, hs_low⟩ :=
        odd_sign_and_bound_prod_sep ha t.2.1 hσ hδ (fun q ↦ (hz_mem q).1) hlt hgt
      rw [← hs_eval t.1] at hs_sign hs_low
      have hr_abs := sign_negOnePow_mul_eq_abs' hσ k hr_sign
      have hs_abs := sign_negOnePow_mul_eq_abs' hσ k hs_sign
      have hdiff_sign : σ * (-1) ^ (k : ℕ) * (r t - ε * s.eval t.1) =
          |r t| - ε * |s.eval t.1| := by
        calc σ * (-1) ^ (k : ℕ) * (r t - ε * s.eval t.1)
            = σ * (-1) ^ (k : ℕ) * r t - ε * (σ * (-1) ^ (k : ℕ) * s.eval t.1) := by ring
          _ = |r t| - ε * |s.eval t.1| := by rw [hr_abs, hs_abs]
      have habs_eq : |r t - ε * s.eval t.1| = |r t| - ε * |s.eval t.1| :=
        (sign_negOnePow_mul_eq_abs' hσ k (by linarith)).symm.trans hdiff_sign
      have hr_le_E : |r t| ≤ E := by
        simpa [E, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm r t
      have hεc_le : ε * c₀ ≤ ε * |s.eval t.1| := mul_le_mul_of_nonneg_left hs_low hε_pos.le
      exact (by linarith : |r t - ε * s.eval t.1| ≤ E - ε * c₀).trans (le_max_right _ _)
  intro hopt
  linarith [bestOddError_le_of_mem_oddDegreeLE f hp_new_mem]

private lemma exists_uniform_mesh_osc {a b : ℝ} (hab : a < b) (r : C(Set.Icc a b, ℝ))
    (hE_pos : 0 < ‖r‖) :
    ∃ N : ℕ, 0 < N ∧ ∀ {j : ℕ} {u v : Set.Icc a b},
      u.1 ∈ Set.Icc (a + (j : ℝ) / N * (b - a)) (a + ((j + 1 : ℕ) : ℝ) / N * (b - a)) →
      v.1 ∈ Set.Icc (a + (j : ℝ) / N * (b - a)) (a + ((j + 1 : ℕ) : ℝ) / N * (b - a)) →
      |r u - r v| < ‖r‖ / 2 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous r.continuous) (‖r‖ / 2) (half_pos hE_pos)
  let N : ℕ := ⌊(b - a) / δ₀⌋₊ + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hmesh_lt : (b - a) / N < δ₀ := by
    have hgt : (b - a) / δ₀ < N := by simpa [N] using Nat.lt_floor_add_one ((b - a) / δ₀)
    exact (div_lt_iff₀ hN_real_pos).mpr ((div_lt_iff₀ hδ₀_pos).mp hgt |>.trans_eq (mul_comm _ _))
  refine ⟨N, hN_pos, fun {j u v} hu hv ↦ ?_⟩
  have hdist : dist u v < δ₀ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    have hlen : (a + ((j + 1 : ℕ) : ℝ) / N * (b - a)) - (a + (j : ℝ) / N * (b - a)) =
        (b - a) / N := by simp only [Nat.cast_add, Nat.cast_one]; ring
    exact (abs_sub_le_iff.mpr ⟨by linarith [hu.1, hu.2, hv.1, hv.2],
      by linarith [hu.1, hu.2, hv.1, hv.2]⟩).trans_lt (hlen ▸ hmesh_lt)
  simpa [Real.dist_eq] using hδ₀ hdist

private lemma strictMono_uniform_grid {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) :
    StrictMono (fun j : ℕ ↦ a + (j : ℝ) / N * (b - a)) := fun i j hij ↦ by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdiv := div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hN_pos
  nlinarith

private lemma isOddEquioscillatingOn_of_norm_eq_bestOddError_pos {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (d : ℕ) (f : C(Set.Icc a b, ℝ)) {p : ℝ[X]} (hp : p ∈ oddDegreeLE d)
    (hopt : ‖f - p.toContinuousMapOn (Set.Icc a b)‖ = bestOddError a b d f)
    (hE_pos : 0 < ‖f - p.toContinuousMapOn (Set.Icc a b)‖) :
    IsOddEquioscillatingOn a b d f p := by
  classical
  set r : C(Set.Icc a b, ℝ) := f - p.toContinuousMapOn (Set.Icc a b)
  set E : ℝ := ‖r‖
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨N, hN_pos, hI_osc⟩ := exists_uniform_mesh_osc hab r hE_pos
  let y : ℕ → ℝ := fun j ↦ a + (j : ℝ) / N * (b - a)
  let I_set : ℕ → Set ℝ := fun j ↦ Set.Icc (y j) (y (j + 1))
  have hy_mono : StrictMono y := strictMono_uniform_grid hab hN_pos
  let posAtt : ℕ → Prop := fun j ↦ j < N ∧ ∃ u : Set.Icc a b, u.1 ∈ I_set j ∧ r u = E
  let negAtt : ℕ → Prop := fun j ↦ j < N ∧ ∃ u : Set.Icc a b, u.1 ∈ I_set j ∧ r u = -E
  have hnot_both : ∀ j, ¬ (posAtt j ∧ negAtt j) := by
    rintro j ⟨⟨_, u, hu, hru⟩, ⟨_, v, hv, hrv⟩⟩
    have hosc := hI_osc hu hv
    rw [hru, hrv, show E - -E = 2 * E by ring, abs_of_pos (by linarith)] at hosc; linarith
  let τ : ℕ → ℝ := fun j ↦ if posAtt j then 1 else if negAtt j then -1 else 0
  have hτ_ne : ∃ j < N, τ j ≠ 0 := by
    obtain ⟨t₀, -, ht₀_max⟩ := isCompact_univ.exists_isMaxOn
      ⟨⟨a, Set.left_mem_Icc.mpr hab.le⟩, trivial⟩ (continuous_abs.comp r.continuous).continuousOn
    have ht₀_abs : |r t₀| = E := le_antisymm
      (by simpa [E, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm r t₀)
      ((ContinuousMap.norm_le r (abs_nonneg (r t₀))).mpr fun t ↦ by
        simpa [Real.norm_eq_abs] using ht₀_max (Set.mem_univ t))
    obtain ⟨j, hj, hj_mem⟩ := exists_subinterval_mem hab hN_pos t₀.2
    refine ⟨j, hj, ?_⟩
    rcases abs_eq hE_pos.le |>.mp ht₀_abs with hpos | hneg
    · simp [τ, show posAtt j from ⟨hj, t₀, hj_mem, hpos⟩]
    · have hnj : negAtt j := ⟨hj, t₀, hj_mem, hneg⟩
      simp [τ, show ¬ posAtt j from fun hpj ↦ hnot_both j ⟨hpj, hnj⟩, hnj]
  have hτ_adj : ∀ j, j + 1 < N → τ j ≠ 0 → τ (j + 1) ≠ 0 → τ j = τ (j + 1) := by
    intro j hj1 hne1 hne2
    have hj : j < N := Nat.lt_of_succ_lt hj1
    let mid : Set.Icc a b :=
      ⟨y (j + 1), subinterval_subset_Icc hab.le hj ⟨(hy_mono (Nat.lt_succ_self j)).le, le_rfl⟩⟩
    have hmid_L : mid.1 ∈ I_set j := ⟨(hy_mono (Nat.lt_succ_self j)).le, le_rfl⟩
    have hmid_R : mid.1 ∈ I_set (j + 1) := ⟨le_rfl, (hy_mono (Nat.lt_succ_self (j + 1))).le⟩
    have hpm : ∀ {i}, mid.1 ∈ I_set i → posAtt i → 0 < r mid := fun hmid ⟨_, u, hu, hru⟩ ↦ by
      have hosc := hI_osc hu hmid; rw [hru] at hosc; linarith [(abs_lt.mp hosc).2]
    have hnm : ∀ {i}, mid.1 ∈ I_set i → negAtt i → r mid < 0 := fun hmid ⟨_, u, hu, hru⟩ ↦ by
      have hosc := hI_osc hu hmid; rw [hru] at hosc; linarith [(abs_lt.mp hosc).1]
    by_cases hp1 : posAtt j
    · by_cases hp2 : posAtt (j + 1); · simp [τ, hp1, hp2]
      by_cases hn2 : negAtt (j + 1); · linarith [hpm hmid_L hp1, hnm hmid_R hn2]
      exact absurd (by simp [τ, hp2, hn2]) hne2
    · by_cases hn1 : negAtt j
      · by_cases hp2 : posAtt (j + 1); · linarith [hnm hmid_L hn1, hpm hmid_R hp2]
        by_cases hn2 : negAtt (j + 1); · simp [τ, hp1, hn1, hp2, hn2]
        exact absurd (by simp [τ, hp2, hn2]) hne2
      · exact absurd (by simp [τ, hp1, hn1]) hne1
  obtain ⟨m, σ, rep, sep, hσ, hrep_mono, hrep, hsep, hcov⟩ :=
    exists_alternating_blocks_of_no_adj_opp N τ
      (fun j _ ↦ by simp only [τ]; split_ifs <;> simp) hτ_ne hτ_adj
  by_cases hmk : (d + 1) / 2 ≤ m
  · have hex_pt : ∀ k : Fin ((d + 1) / 2 + 1),
        ∃ u : Set.Icc a b, u.1 ∈ I_set (rep ⟨k.1, k.2.trans_le (Nat.succ_le_succ hmk)⟩) ∧
          r u = σ * (-1) ^ (k : ℕ) * E := fun k ↦ by
      let k' : Fin (m + 1) := ⟨k.1, k.2.trans_le (Nat.succ_le_succ hmk)⟩
      have hτk := (hrep k').2
      rcases sign_mul_negOnePow_cases hσ k with h1 | hm1
      · have hτ1 : τ (rep k') = 1 := by simpa [k', h1] using hτk
        have hpj : posAtt (rep k') := by
          by_contra hnp; simp only [τ, hnp, ↓reduceIte] at hτ1; split_ifs at hτ1 <;> norm_num at hτ1
        obtain ⟨_, u, hu, hru⟩ := hpj; exact ⟨u, hu, by rw [hru, h1, one_mul]⟩
      · have hτm1 : τ (rep k') = -1 := by simpa [k', hm1] using hτk
        have hnj : negAtt (rep k') := by
          by_contra hnn; simp only [τ, hnn, ↓reduceIte] at hτm1
          split_ifs at hτm1 <;> norm_num at hτm1
        obtain ⟨_, u, hu, hru⟩ := hnj; exact ⟨u, hu, by rw [hru, hm1, neg_one_mul]⟩
    choose u hu_mem hu_val using hex_pt
    refine isOddEquioscillatingOn_iff.mpr ⟨hp, fun k ↦ (u k).1, fun k ↦ (u k).2, σ,
      Fin.strictMono_iff_lt_succ.mpr fun k ↦ ?_, hσ, fun k ↦ hu_val k⟩
    let k0 : Fin (m + 1) := ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_succ_of_le hmk)⟩
    let k1 : Fin (m + 1) := ⟨k.1 + 1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le k.2 hmk)⟩
    have hlt_rep : rep k0 < rep k1 := hrep_mono (Fin.lt_def.mpr (Nat.lt_succ_self k.1))
    have hne_succ : rep k0 + 1 ≠ rep k1 := fun heq ↦ by
      have heq_τ := hτ_adj (rep k0) (heq ▸ (hrep k1).1)
        ((hrep k0).2 ▸ sign_mul_negOnePow_ne_zero hσ k0)
        (heq ▸ (hrep k1).2 ▸ sign_mul_negOnePow_ne_zero hσ k1)
      rw [heq, (hrep k0).2, (hrep k1).2] at heq_τ
      change σ * (-1) ^ k.1 = σ * (-1) ^ (k.1 + 1) at heq_τ
      rw [pow_succ] at heq_τ; exact sign_mul_negOnePow_ne_zero hσ k.1 (by linarith)
    exact ((hu_mem k.castSucc).2.trans_lt (hy_mono (lt_of_le_of_ne hlt_rep hne_succ))).trans_le
      (hu_mem k.succ).1
  · push Not at hmk
    let z : Fin m → ℝ := fun q ↦ (y (sep q + 1) + y (sep q + 2)) / 2
    have hz_mem : ∀ q : Fin m, z q ∈ Set.Icc a b := fun q ↦ by
      have hsub := subinterval_subset_Icc hab.le (hsep q).1
      have h1 : y (sep q + 1) ∈ Set.Icc a b := hsub ⟨le_rfl, (hy_mono (Nat.lt_succ_self _)).le⟩
      have h2 : y (sep q + 2) ∈ Set.Icc a b := hsub ⟨(hy_mono (Nat.lt_succ_self _)).le, le_rfl⟩
      dsimp only [z]
      exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
    let δ : ℝ := (b - a) / (2 * N)
    let K₀ : Set (Set.Icc a b) :=
      ⋃ j ∈ Finset.filter (fun j ↦ τ j = 0) (Finset.range N), {t : Set.Icc a b | t.1 ∈ I_set j}
    have hK₀_closed : IsClosed K₀ :=
      isClosed_biUnion_finset fun _ _ ↦ isClosed_Icc.preimage continuous_subtype_val
    have hK₀_lt_E : ∀ t ∈ K₀, |r t| < E := by
      intro t ht; simp only [K₀, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range] at ht
      rcases ht with ⟨j, ⟨hj, hτ0⟩, ht_mem⟩
      refine lt_of_le_of_ne
        (by simpa [E, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm r t) fun heq ↦ ?_
      rcases abs_eq hE_pos.le |>.mp heq with hpos | hneg
      · simp [τ, show posAtt j from ⟨hj, t, ht_mem, hpos⟩] at hτ0
      · have hnj : negAtt j := ⟨hj, t, ht_mem, hneg⟩
        simp [τ, show ¬ posAtt j from fun hpj ↦ hnot_both j ⟨hpj, hnj⟩, hnj] at hτ0
    obtain ⟨M₀, hM₀_nonneg, hM₀_lt, hM₀_bound⟩ :
        ∃ M₀ : ℝ, 0 ≤ M₀ ∧ M₀ < E ∧ ∀ t ∈ K₀, |r t| ≤ M₀ := by
      by_cases hK₀_ne : K₀.Nonempty
      · obtain ⟨t_max, ht_max_mem, ht_max⟩ := hK₀_closed.isCompact.exists_isMaxOn hK₀_ne
          (continuous_abs.comp r.continuous).continuousOn
        exact ⟨|r t_max|, abs_nonneg _, hK₀_lt_E t_max ht_max_mem, fun t ht ↦ ht_max ht⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hK₀_ne
        exact ⟨0, le_rfl, hE_pos, fun t ht ↦ False.elim (by simp [hK₀_ne] at ht)⟩
    refine False.elim (not_bestOddError_of_sep_polynomial ha hmk f hp hE_pos
      hσ (by positivity : 0 < δ) hM₀_nonneg hM₀_lt hz_mem (fun t ↦ ?_) hopt)
    obtain ⟨j, hj, hj_mem⟩ := exists_subinterval_mem hab hN_pos t.2
    by_cases hτj : τ j = 0
    · left; apply hM₀_bound
      simp only [K₀, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range]
      exact ⟨j, ⟨hj, hτj⟩, hj_mem⟩
    · right
      obtain ⟨k, hk_sign, hk_gt, hk_le⟩ := hcov j hj hτj
      have hr_bounds : E / 2 < |r t| ∧ 0 < σ * (-1) ^ (k : ℕ) * r t := by
        by_cases hpj : posAtt j
        · simp only [τ, hpj, ↓reduceIte] at hk_sign; obtain ⟨_, u, hu, hru⟩ := hpj
          have hosc := hI_osc hu hj_mem; rw [hru] at hosc
          exact ⟨(by linarith [(abs_lt.mp hosc).2] : E / 2 < r t).trans_le (le_abs_self _),
            by rw [← hk_sign, one_mul]; linarith [(abs_lt.mp hosc).2]⟩
        · have hnj : negAtt j := by by_contra hnn; simp [τ, hpj, hnn] at hτj
          simp only [τ, hpj, hnj, ↓reduceIte] at hk_sign; obtain ⟨_, u, hu, hru⟩ := hnj
          have hosc := hI_osc hu hj_mem; rw [hru] at hosc
          have hrt : r t < -(E / 2) := by linarith [(abs_lt.mp hosc).1]
          exact ⟨by rw [abs_of_neg (by linarith)]; linarith,
            by rw [← hk_sign, neg_one_mul]; linarith⟩
      refine ⟨hr_bounds.1, k, hr_bounds.2, fun q hqk ↦ ?_, fun q hkq ↦ ?_⟩
      · have hy_le : y (sep q + 2) ≤ t.1 := (hy_mono.monotone (hk_gt q hqk)).trans hj_mem.1
        have hz_diff : y (sep q + 2) - z q = δ := by
          simp only [z, δ, y, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; ring
        linarith
      · have hy_ge : t.1 ≤ y (sep q + 1) :=
          hj_mem.2.trans (hy_mono.monotone (Nat.succ_le_succ (hk_le q hkq)))
        have hz_diff : z q - y (sep q + 1) = δ := by
          simp only [z, δ, y, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; ring
        linarith

end AlternationHelpers

/-! ### 2. Odd Chebyshev Alternation Theorem and Global Uniqueness -/

section AlternationAndUniqueness

/-- **Odd Chebyshev alternation theorem**: on a nondegenerate positive interval `Set.Icc a b`
(`0 < a < b`), `p ∈ oddDegreeLE d` attains `bestOddError a b d g` if and only if
`p` odd-equioscillates for `g` on `Set.Icc a b`. -/
theorem bestOddError_eq_norm_iff_isOddEquioscillatingOn {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (d : ℕ) (g : C(Set.Icc a b, ℝ)) {p : ℝ[X]} (hp : p ∈ oddDegreeLE d) :
    ‖g - p.toContinuousMapOn (Set.Icc a b)‖ = bestOddError a b d g ↔
      IsOddEquioscillatingOn a b d g p := by
  constructor
  · intro hopt
    rcases eq_or_lt_of_le (norm_nonneg (g - p.toContinuousMapOn (Set.Icc a b))) with hE0 | hE_pos
    · have hsub0 : g - p.toContinuousMapOn (Set.Icc a b) = 0 := norm_eq_zero.mp hE0.symm
      let x : Fin ((d + 1) / 2 + 1) → ℝ :=
        fun k ↦ a + (k : ℝ) / (((d + 1) / 2 : ℕ) + 1 : ℝ) * (b - a)
      have hden_pos : (0 : ℝ) < (((d + 1) / 2 : ℕ) + 1 : ℝ) := by positivity
      have hba : 0 < b - a := sub_pos.mpr hab
      have hx_mem : ∀ k : Fin ((d + 1) / 2 + 1), x k ∈ Set.Icc a b := fun k ↦ by
        refine ⟨?_, ?_⟩
        · have hk0 : 0 ≤ (k : ℝ) / (((d + 1) / 2 : ℕ) + 1 : ℝ) * (b - a) := by positivity
          dsimp only [x]; linarith
        · have hk_le : (k : ℝ) ≤ (((d + 1) / 2 : ℕ) + 1 : ℝ) := by
            exact_mod_cast k.isLt.le
          have hk1 : (k : ℝ) / (((d + 1) / 2 : ℕ) + 1 : ℝ) ≤ 1 := (div_le_one hden_pos).mpr hk_le
          dsimp only [x]; nlinarith
      have hx_mono : StrictMono x := fun i j hij ↦ by
        dsimp only [x]
        have hdiv := div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hden_pos
        nlinarith
      refine isOddEquioscillatingOn_iff.mpr ⟨hp, x, hx_mem, 1, hx_mono, Or.inl rfl, fun k ↦ ?_⟩
      have hval : (g - p.toContinuousMapOn (Set.Icc a b)) ⟨x k, hx_mem k⟩ = 0 := by
        rw [hsub0]; rfl
      rw [← hE0, mul_zero]; exact hval
    · exact isOddEquioscillatingOn_of_norm_eq_bestOddError_pos ha hab d g hp hopt hE_pos
  · intro hequiosc
    obtain ⟨_, x, hx, σ, hx_mono, hσ, halt⟩ := isOddEquioscillatingOn_iff.mp hequiosc
    set E := ‖g - p.toContinuousMapOn (Set.Icc a b)‖
    refine le_antisymm ?_ (bestOddError_le_of_mem_oddDegreeLE g hp)
    refine le_bestOddError_of_forall_le_alternating ha g hp hx_mono hx hσ fun k ↦ ?_
    rw [halt k]
    have heq_E : E = σ * (-1) ^ (k : ℕ) * (σ * (-1) ^ (k : ℕ) * E) := by
      calc E = (σ * (-1) ^ (k : ℕ)) ^ 2 * E := by rw [sign_mul_negOnePow_sq' hσ k, one_mul]
        _ = σ * (-1) ^ (k : ℕ) * (σ * (-1) ^ (k : ℕ) * E) := by ring
    exact heq_E.le

/-- Global uniqueness of best odd uniform polynomial approximants on `Set.Icc a b` (`0 < a < b`). -/
theorem eq_of_norm_sub_eq_bestOddError {a b : ℝ} (ha : 0 < a) (hab : a < b) {d : ℕ}
    {g : C(Set.Icc a b, ℝ)} {p₁ p₂ : ℝ[X]} (hp₁ : p₁ ∈ oddDegreeLE d) (hp₂ : p₂ ∈ oddDegreeLE d)
    (h₁ : ‖g - p₁.toContinuousMapOn (Set.Icc a b)‖ = bestOddError a b d g)
    (h₂ : ‖g - p₂.toContinuousMapOn (Set.Icc a b)‖ = bestOddError a b d g) :
    p₁ = p₂ := by
  set E := bestOddError a b d g
  let p_mid : ℝ[X] := (2⁻¹ : ℝ) • (p₁ + p₂)
  have hp_mid : p_mid ∈ oddDegreeLE d := Submodule.smul_mem _ (2⁻¹ : ℝ) (add_mem hp₁ hp₂)
  have hmid_eq : g - p_mid.toContinuousMapOn (Set.Icc a b) =
      (2⁻¹ : ℝ) • ((g - p₁.toContinuousMapOn (Set.Icc a b)) +
        (g - p₂.toContinuousMapOn (Set.Icc a b))) := by
    have hp_mid_map : p_mid.toContinuousMapOn (Set.Icc a b) =
        (2⁻¹ : ℝ) • (p₁.toContinuousMapOn (Set.Icc a b) + p₂.toContinuousMapOn (Set.Icc a b)) := by
      change Polynomial.toContinuousMapOnAlgHom (Set.Icc a b) ((2⁻¹ : ℝ) • (p₁ + p₂)) = _
      rw [map_smul, map_add]; rfl
    ext t; rw [hp_mid_map]
    simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.add_apply,
      smul_eq_mul]; ring
  have hmid_norm : ‖g - p_mid.toContinuousMapOn (Set.Icc a b)‖ = E := by
    refine le_antisymm ?_ (bestOddError_le_of_mem_oddDegreeLE g hp_mid)
    rw [hmid_eq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    have htri := norm_add_le (g - p₁.toContinuousMapOn (Set.Icc a b))
      (g - p₂.toContinuousMapOn (Set.Icc a b))
    rw [h₁, h₂] at htri; linarith
  obtain ⟨_, x, hx, σ, hx_mono, hσ, halt⟩ := isOddEquioscillatingOn_iff.mp
    ((bestOddError_eq_norm_iff_isOddEquioscillatingOn ha hab d g hp_mid).mp hmid_norm)
  rw [hmid_norm] at halt
  have heq_nodes : ∀ k : Fin ((d + 1) / 2 + 1), p₁.eval (x k) = p₂.eval (x k) := by
    intro k
    have hk := halt k
    have hp_mid_eval : p_mid.eval (x k) = 2⁻¹ * (p₁.eval (x k) + p₂.eval (x k)) := by
      rw [Polynomial.eval_smul, Polynomial.eval_add, smul_eq_mul]
    rw [hp_mid_eval] at hk
    have hle1 : σ * (-1) ^ (k : ℕ) * (g ⟨x k, hx k⟩ - p₁.eval (x k)) ≤ E :=
      h₁ ▸ signed_res_le_norm' hσ k g p₁ (x k) (hx k)
    have hle2 : σ * (-1) ^ (k : ℕ) * (g ⟨x k, hx k⟩ - p₂.eval (x k)) ≤ E :=
      h₂ ▸ signed_res_le_norm' hσ k g p₂ (x k) (hx k)
    have hsum_res : (g ⟨x k, hx k⟩ - p₁.eval (x k)) + (g ⟨x k, hx k⟩ - p₂.eval (x k)) =
        2 * (σ * (-1) ^ (k : ℕ) * E) := by linarith
    have hsum_signed : σ * (-1) ^ (k : ℕ) * (g ⟨x k, hx k⟩ - p₁.eval (x k)) +
        σ * (-1) ^ (k : ℕ) * (g ⟨x k, hx k⟩ - p₂.eval (x k)) = 2 * E := by
      calc _ = σ * (-1) ^ (k : ℕ) * (2 * (σ * (-1) ^ (k : ℕ) * E)) := by rw [← mul_add, hsum_res]
        _ = 2 * ((σ * (-1) ^ (k : ℕ)) ^ 2 * E) := by ring
        _ = 2 * E := by rw [sign_mul_negOnePow_sq' hσ k, one_mul]
    have hdiff0 : σ * (-1) ^ (k : ℕ) * (p₂.eval (x k) - p₁.eval (x k)) = 0 := by
      have hid : σ * (-1) ^ (k : ℕ) * (p₂.eval (x k) - p₁.eval (x k)) =
          σ * (-1) ^ (k : ℕ) * (g ⟨x k, hx k⟩ - p₁.eval (x k)) -
            σ * (-1) ^ (k : ℕ) * (g ⟨x k, hx k⟩ - p₂.eval (x k)) := by ring
      linarith
    linarith [(mul_eq_zero.mp hdiff0).resolve_left (sign_mul_negOnePow_ne_zero hσ k)]
  have hsub0 : p₁ - p₂ = 0 :=
    eq_zero_of_oddDegreeLE_of_eval_pos_eq_zero (sub_mem hp₁ hp₂)
      (fun j ↦ ha.trans_le (hx j.castSucc).1)
      (fun i j hij ↦ Fin.castSucc_injective _ (hx_mono.injective hij))
      (fun j ↦ by rw [Polynomial.eval_sub, heq_nodes j.castSucc, sub_self])
  exact sub_eq_zero.mp hsub0

/-- **Existence and uniqueness of the best odd uniform approximant** on `Set.Icc a b`
(`0 < a < b`). -/
theorem existsUnique_bestOddApproximant {a b : ℝ} (ha : 0 < a) (hab : a < b) (d : ℕ)
    (g : C(Set.Icc a b, ℝ)) :
    ∃! p : oddDegreeLE d, ‖g - p.1.toContinuousMapOn (Set.Icc a b)‖ = bestOddError a b d g := by
  obtain ⟨p, hp, hopt⟩ := exists_bestOddApproximant a b d g
  exact ⟨⟨p, hp⟩, hopt, fun ⟨q, hq⟩ hq_opt ↦
    Subtype.ext (eq_of_norm_sub_eq_bestOddError ha hab hq hp hq_opt hopt)⟩

/-- Canonical best uniform odd polynomial approximant in `oddDegreeLE d` to
`g : C(Set.Icc a b, ℝ)` (unique when `0 < a < b`). -/
noncomputable def bestOddApproximant (a b : ℝ) (d : ℕ) (g : C(Set.Icc a b, ℝ)) : ℝ[X] :=
  (exists_bestOddApproximant a b d g).choose

/-- Definitional unfolding of `bestOddApproximant`. -/
theorem bestOddApproximant_def (a b : ℝ) (d : ℕ) (g : C(Set.Icc a b, ℝ)) :
    bestOddApproximant a b d g = (exists_bestOddApproximant a b d g).choose := by rfl

/-- `bestOddApproximant a b d g` belongs to `oddDegreeLE d`. -/
theorem bestOddApproximant_mem (a b : ℝ) (d : ℕ) (g : C(Set.Icc a b, ℝ)) :
    bestOddApproximant a b d g ∈ oddDegreeLE d :=
  (exists_bestOddApproximant a b d g).choose_spec.1

/-- `bestOddApproximant a b d g` attains `bestOddError a b d g`. -/
@[simp, grind =]
theorem norm_sub_bestOddApproximant (a b : ℝ) (d : ℕ) (g : C(Set.Icc a b, ℝ)) :
    ‖g - (bestOddApproximant a b d g).toContinuousMapOn (Set.Icc a b)‖ =
      bestOddError a b d g :=
  (exists_bestOddApproximant a b d g).choose_spec.2

/-- Uniqueness characterization of `bestOddApproximant` on `Set.Icc a b` (`0 < a < b`). -/
theorem bestOddApproximant_eq_of_norm_eq {a b : ℝ} (ha : 0 < a) (hab : a < b) {d : ℕ}
    {g : C(Set.Icc a b, ℝ)} {p : ℝ[X]} (hp : p ∈ oddDegreeLE d)
    (herr : ‖g - p.toContinuousMapOn (Set.Icc a b)‖ = bestOddError a b d g) :
    p = bestOddApproximant a b d g :=
  eq_of_norm_sub_eq_bestOddError ha hab hp (bestOddApproximant_mem a b d g) herr
    (norm_sub_bestOddApproximant a b d g)

/-- Equioscillation characterization of `bestOddApproximant` on `Set.Icc a b` (`0 < a < b`). -/
theorem bestOddApproximant_eq_of_isOddEquioscillatingOn {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {d : ℕ} {g : C(Set.Icc a b, ℝ)} {p : ℝ[X]} (heq : IsOddEquioscillatingOn a b d g p) :
    p = bestOddApproximant a b d g :=
  have hp : p ∈ oddDegreeLE d := (isOddEquioscillatingOn_iff.mp heq).1
  bestOddApproximant_eq_of_norm_eq ha hab hp
    ((bestOddError_eq_norm_iff_isOddEquioscillatingOn ha hab d g hp).mpr heq)

end AlternationAndUniqueness

end Papers.arxiv_2507_09165
