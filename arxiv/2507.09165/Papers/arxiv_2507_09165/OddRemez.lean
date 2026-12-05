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

public import Papers.arxiv_2507_09165.OddAlternation

import PaperLib.NumericalAnalysis.Approximation.Equioscillation.Remez

/-!
# Odd Remez Reference System, Residual Roots, and Exchange Monotonicity

Formalization of the Remez algorithm building blocks on the odd-polynomial Haar space
`oddDegreeLE d` over a positive compact interval `Set.Icc a b` (`0 < a < b`), corresponding to
Appendix A (`\label{app:eq:minimax}`, `\label{app:alg:remez}`) of `arXiv:2507.09165`:
1. **Odd barycentric and convex weights**: `oddRemezBarycentricWeight`, `oddRemezConvexWeight`,
   sign alternation, positivity, normalization, and barycentric annihilation on `oddDegreeLE d`.
2. **Unique solvability of the odd Remez system**: `existsUnique_oddRemezSystem`,
   `oddRemezPolynomial`, `oddRemezLevel`, `oddRemezSystem_spec`, `oddRemezLevel_eq`,
   `oddRemezLevel_eq_sum_sub_eval`, and `abs_oddRemezLevel_le_bestOddError`.
3. **Residual roots, subinterval extrema, and Remez exchange monotonicity**:
   `exists_oddRemez_roots` (Step 2 of the Remez loop), `oddRemezSubinterval`,
   `abs_oddRemezLevel_le_of_multipoint_exchange`, `abs_oddRemezLevel_lt_of_multipoint_exchange`,
   `exists_oddRemezMultipointStep` (Step 3 subinterval signed-extremum selection),
   `exists_oddRemezExchange_lt_abs` (single-point exchange strict monotonicity), and optimality
   characterization `oddRemez_eq_bestOddApproximant_iff`.

## Main declarations

`Papers.arxiv_2507_09165.oddRemezBarycentricWeight`,
`Papers.arxiv_2507_09165.oddRemezConvexWeight`,
`Papers.arxiv_2507_09165.sum_oddRemezBarycentricWeight_mul_eval_eq_zero`,
`Papers.arxiv_2507_09165.existsUnique_oddRemezSystem`,
`Papers.arxiv_2507_09165.oddRemezPolynomial`, `Papers.arxiv_2507_09165.oddRemezLevel`,
`Papers.arxiv_2507_09165.oddRemezSystem_spec`, `Papers.arxiv_2507_09165.oddRemezLevel_eq`,
`Papers.arxiv_2507_09165.oddRemezLevel_eq_sum_sub_eval`,
`Papers.arxiv_2507_09165.abs_oddRemezLevel_le_bestOddError`,
`Papers.arxiv_2507_09165.exists_oddRemez_roots`,
`Papers.arxiv_2507_09165.oddRemezSubinterval`,
`Papers.arxiv_2507_09165.abs_oddRemezLevel_le_of_multipoint_exchange`,
`Papers.arxiv_2507_09165.abs_oddRemezLevel_lt_of_multipoint_exchange`,
`Papers.arxiv_2507_09165.exists_oddRemezMultipointStep`,
`Papers.arxiv_2507_09165.exists_oddRemezExchange_lt_abs`,
`Papers.arxiv_2507_09165.oddRemez_eq_bestOddApproximant_iff`.

## Source correspondence

Compiled TeX in `arXiv:2507.09165`:
- `sections/appendix.tex`: odd minimax formulation `\label{app:eq:minimax}` and Remez exchange
  steps 1–4 in Algorithm `\label{app:alg:remez}`.
- `sections/method_new.tex`: one-dimensional Remez subroutine `\label{eq:comp:remez-2}`.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2507_09165

/-! ### 1. Odd Barycentric Weights, Convex Weights, and Reference System -/

section OddWeights

private lemma negOnePow_mul_self (k : ℕ) : ((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k) = 1 := by
  rw [← mul_pow]; norm_num

private lemma abs_sign_mul_negOnePow'' {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ) :
    |σ * (-1) ^ k| = 1 := by
  rcases hσ with rfl | rfl <;> simp

private lemma sign_mul_negOnePow_cases' {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ) :
    σ * (-1) ^ k = 1 ∨ σ * (-1) ^ k = -1 := by
  rcases hσ with rfl | rfl <;> rcases neg_one_pow_eq_or ℝ k with h | h <;> simp [h]

private lemma opp_of_sign_ne' {s u : ℝ} (hs : s = 1 ∨ s = -1) (hu : u = 1 ∨ u = -1) (hne : s ≠ u) :
    s = -u := by
  rcases hs with rfl | rfl <;> rcases hu with rfl | rfl <;>
    first | exact absurd rfl hne | norm_num

private lemma sign_of_real_mul_self (y : ℝ) : (if 0 ≤ y then (1 : ℝ) else -1) * y = |y| := by
  split_ifs with h0
  · rw [one_mul, abs_of_nonneg h0]
  · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h0)]

private lemma sign_of_real_cases (y : ℝ) :
    (if 0 ≤ y then (1 : ℝ) else -1) = 1 ∨ (if 0 ≤ y then (1 : ℝ) else -1) = -1 := by
  split_ifs <;> simp

/-- Odd barycentric weight `(∏ j ≠ k, (t k ^ 2 - t j ^ 2)⁻¹) / t k` of an `(m + 1)`-point
reference tuple `t : Fin (m + 1) → ℝ`. -/
noncomputable def oddRemezBarycentricWeight {m : ℕ} (t : Fin (m + 1) → ℝ) (k : Fin (m + 1)) :
    ℝ :=
  (∏ j ∈ Finset.univ.erase k, (t k ^ 2 - t j ^ 2)⁻¹) / t k

/-- Definitional unfolding of `oddRemezBarycentricWeight`. -/
theorem oddRemezBarycentricWeight_def {m : ℕ} (t : Fin (m + 1) → ℝ) (k : Fin (m + 1)) :
    oddRemezBarycentricWeight t k = (∏ j ∈ Finset.univ.erase k, (t k ^ 2 - t j ^ 2)⁻¹) / t k := by
  rfl

/-- Normalized odd Remez convex weights `|ν_k| / ∑_j |ν_j|` of an `(m + 1)`-point reference
tuple `t : Fin (m + 1) → ℝ`. -/
noncomputable def oddRemezConvexWeight {m : ℕ} (t : Fin (m + 1) → ℝ) (k : Fin (m + 1)) : ℝ :=
  |oddRemezBarycentricWeight t k| / ∑ j, |oddRemezBarycentricWeight t j|

/-- Definitional unfolding of `oddRemezConvexWeight`. -/
theorem oddRemezConvexWeight_def {m : ℕ} (t : Fin (m + 1) → ℝ) (k : Fin (m + 1)) :
    oddRemezConvexWeight t k =
      |oddRemezBarycentricWeight t k| / ∑ j, |oddRemezBarycentricWeight t j| := by rfl

private lemma oddRemezBarycentricWeight_sign_and_pos {m : ℕ} {t : Fin (m + 1) → ℝ}
    (ht_pos : ∀ k, 0 < t k) (ht_mono : StrictMono t) (k : Fin (m + 1)) :
    (-1 : ℝ) ^ m * oddRemezBarycentricWeight t k =
        (-1) ^ (k : ℕ) * |oddRemezBarycentricWeight t k| ∧
      0 < |oddRemezBarycentricWeight t k| := by
  have hsq_mono : StrictMono (fun j ↦ t j ^ 2) := fun i j hij ↦
    (sq_lt_sq₀ (ht_pos i).le (ht_pos j).le).mpr (ht_mono hij)
  have hpos_abs : 0 < |oddRemezBarycentricWeight t k| := by
    rw [oddRemezBarycentricWeight_def, abs_div, abs_of_pos (ht_pos k), Finset.abs_prod]
    refine div_pos (Finset.prod_pos fun j hj ↦ abs_pos.mpr (inv_ne_zero (sub_ne_zero.mpr ?_)))
      (ht_pos k)
    exact hsq_mono.injective.ne (Finset.mem_erase.mp hj).1.symm
  refine ⟨?_, hpos_abs⟩
  let S₁ : Finset (Fin (m + 1)) := Finset.Iio k
  let S₂ : Finset (Fin (m + 1)) := Finset.Ioi k
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun j hj1 hj2 ↦
    lt_asymm (Finset.mem_Iio.mp hj1) (Finset.mem_Ioi.mp hj2)
  have hunion : S₁ ∪ S₂ = Finset.univ.erase k := by
    ext j
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioi, Finset.mem_erase,
      Finset.mem_univ, and_true, ne_eq]
    exact ⟨by rintro (h | h); exacts [h.ne, h.ne'], fun hne ↦ lt_or_gt_of_ne hne⟩
  have hcard1 : S₁.card = (k : ℕ) := Fin.card_Iio k
  have hcard2 : S₂.card = m - (k : ℕ) := by
    have hcard_erase : (Finset.univ.erase k).card = m := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]; omega
    have hu := Finset.card_union_of_disjoint hdisj
    rw [hunion, hcard_erase, hcard1] at hu; omega
  have hprod1 : ∏ j ∈ S₁, (t k ^ 2 - t j ^ 2)⁻¹ = ∏ j ∈ S₁, |(t k ^ 2 - t j ^ 2)⁻¹| :=
    Finset.prod_congr rfl fun j hj ↦
      (abs_of_pos (inv_pos.mpr (sub_pos.mpr (hsq_mono (Finset.mem_Iio.mp hj))))).symm
  have hprod2 : ∏ j ∈ S₂, (t k ^ 2 - t j ^ 2)⁻¹ =
      (-1) ^ (m - (k : ℕ)) * ∏ j ∈ S₂, |(t k ^ 2 - t j ^ 2)⁻¹| := by
    have htmp : ∏ j ∈ S₂, (t k ^ 2 - t j ^ 2)⁻¹ =
        ∏ j ∈ S₂, (-1 : ℝ) * |(t k ^ 2 - t j ^ 2)⁻¹| :=
      Finset.prod_congr rfl fun j hj ↦ by
        rw [abs_of_neg (inv_lt_zero.mpr (sub_neg.mpr (hsq_mono (Finset.mem_Ioi.mp hj))))]; ring
    rw [htmp, Finset.prod_mul_distrib, Finset.prod_const, hcard2]
  have hnu : oddRemezBarycentricWeight t k =
      (-1) ^ (m - (k : ℕ)) * |oddRemezBarycentricWeight t k| := by
    rw [oddRemezBarycentricWeight_def, abs_div, abs_of_pos (ht_pos k), Finset.abs_prod, ← hunion,
      Finset.prod_union hdisj, Finset.prod_union hdisj, hprod1, hprod2]
    ring
  have hpow : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - (k : ℕ)) = (-1 : ℝ) ^ (k : ℕ) := by
    have hkm : (k : ℕ) ≤ m := Nat.le_of_lt_succ k.isLt
    rw [← pow_add, show m + (m - (k : ℕ)) = 2 * (m - (k : ℕ)) + (k : ℕ) by omega,
      pow_add, pow_mul]
    norm_num
  calc (-1 : ℝ) ^ m * oddRemezBarycentricWeight t k
      = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - (k : ℕ))) * |oddRemezBarycentricWeight t k| := by
          nth_rewrite 1 [hnu]; ring
    _ = (-1) ^ (k : ℕ) * |oddRemezBarycentricWeight t k| := by rw [hpow]

/-- Each normalized odd Remez convex weight `oddRemezConvexWeight t k` is strictly positive for
strictly positive strictly increasing nodes `t`. -/
theorem oddRemezConvexWeight_pos {m : ℕ} {t : Fin (m + 1) → ℝ} (ht_pos : ∀ k, 0 < t k)
    (ht_mono : StrictMono t) (k : Fin (m + 1)) : 0 < oddRemezConvexWeight t k :=
  div_pos (oddRemezBarycentricWeight_sign_and_pos ht_pos ht_mono k).2
    (Finset.sum_pos (fun j _ ↦ (oddRemezBarycentricWeight_sign_and_pos ht_pos ht_mono j).2)
      Finset.univ_nonempty)

/-- The normalized odd Remez convex weights sum to `1`. -/
@[simp, grind =]
theorem sum_oddRemezConvexWeight {m : ℕ} {t : Fin (m + 1) → ℝ} (ht_pos : ∀ k, 0 < t k)
    (ht_mono : StrictMono t) : ∑ k : Fin (m + 1), oddRemezConvexWeight t k = 1 := by
  have hdenom_pos : 0 < ∑ j : Fin (m + 1), |oddRemezBarycentricWeight t j| :=
    Finset.sum_pos (fun j _ ↦ (oddRemezBarycentricWeight_sign_and_pos ht_pos ht_mono j).2)
      Finset.univ_nonempty
  simp_rw [oddRemezConvexWeight_def, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ hdenom_pos.ne'

private lemma degreeLT_mem_degreeLE_sub_one {m : ℕ} {q : ℝ[X]}
    (hq : q ∈ Polynomial.degreeLT ℝ m) : q ∈ Polynomial.degreeLE ℝ ((m - 1 : ℕ) : WithBot ℕ) := by
  rw [Polynomial.mem_degreeLE, Polynomial.degree_le_iff_coeff_zero]
  intro k hk
  rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero] at hq
  have hk_nat : m - 1 < k := by exact_mod_cast hk
  exact hq k (by omega)

private lemma oddBarycentric_eq_remezBarycentric_div {d n : ℕ}
    (hm : (d + 1) / 2 + 1 = n + 2) (t : Fin ((d + 1) / 2 + 1) → ℝ) (ht_pos : ∀ k, 0 < t k) :
    let e : Fin (n + 2) ≃o Fin ((d + 1) / 2 + 1) := Fin.castOrderIso hm.symm
    let u : Fin (n + 2) → ℝ := fun i ↦ t (e i) ^ 2
    ∀ i : Fin (n + 2),
      oddRemezBarycentricWeight t (e i) * t (e i) = Polynomial.remezBarycentricWeight u i := by
  intro e u i
  rw [oddRemezBarycentricWeight_def, div_mul_cancel₀ _ (ht_pos (e i)).ne',
    Polynomial.remezBarycentricWeight_def]
  refine (Finset.prod_bij (fun j _ ↦ e j) ?_ ?_ ?_ ?_).symm
  · intro j hj
    exact Finset.mem_erase.mpr ⟨e.injective.ne (Finset.mem_erase.mp hj).1, Finset.mem_univ _⟩
  · intro j₁ _ j₂ _ heq; exact e.injective heq
  · intro k hk
    refine ⟨e.symm k, Finset.mem_erase.mpr ⟨fun h0 ↦ ?_, Finset.mem_univ _⟩, e.apply_symm_apply k⟩
    exact (Finset.mem_erase.mp hk).1 (by rw [← h0, e.apply_symm_apply])
  · intro j _; rfl

/-- **Odd barycentric annihilation**: for `1 ≤ d`, `((d + 1) / 2 + 1)` strictly increasing positive
nodes `t`, the odd barycentric weights annihilate `p.eval (t k)` for every `p ∈ oddDegreeLE d`. -/
theorem sum_oddRemezBarycentricWeight_mul_eval_eq_zero {d : ℕ} (hd : 1 ≤ d)
    {t : Fin ((d + 1) / 2 + 1) → ℝ} (ht_pos : ∀ k, 0 < t k) (ht_mono : StrictMono t)
    {p : ℝ[X]} (hp : p ∈ oddDegreeLE d) :
    ∑ k : Fin ((d + 1) / 2 + 1), oddRemezBarycentricWeight t k * p.eval (t k) = 0 := by
  let n : ℕ := (d + 1) / 2 - 1
  have hm : (d + 1) / 2 + 1 = n + 2 := by omega
  let e : Fin (n + 2) ≃o Fin ((d + 1) / 2 + 1) := Fin.castOrderIso hm.symm
  let u : Fin (n + 2) → ℝ := fun i ↦ t (e i) ^ 2
  have hu_mono : StrictMono u := fun i j hij ↦
    (sq_lt_sq₀ (ht_pos (e i)).le (ht_pos (e j)).le).mpr (ht_mono (e.strictMono hij))
  let q := (oddDegreeLEEquivDegreeLT d).symm ⟨p, hp⟩
  have hpq : p = oddMulXCompSq q.1 := by
    have h := congrArg Subtype.val ((oddDegreeLEEquivDegreeLT d).apply_symm_apply ⟨p, hp⟩)
    simpa only [oddDegreeLEEquivDegreeLT_apply] using h.symm
  have hsum_u : ∑ i : Fin (n + 2), Polynomial.remezBarycentricWeight u i * q.1.eval (u i) = 0 :=
    Polynomial.sum_remezBarycentricWeight_mul_eval_eq_zero hu_mono
      (degreeLT_mem_degreeLE_sub_one q.2)
  have hwt := oddBarycentric_eq_remezBarycentric_div hm t ht_pos
  rw [← Equiv.sum_comp e.toEquiv]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hsum_u
  change oddRemezBarycentricWeight t (e i) * p.eval (t (e i)) = _
  rw [← hwt i, hpq, eval_oddMulXCompSq]; dsimp only [u]; ring

private lemma sum_oddRemezConvexWeight_mul_negOnePow_eval_eq_zero {d : ℕ} (hd : 1 ≤ d)
    {t : Fin ((d + 1) / 2 + 1) → ℝ} (ht_pos : ∀ k, 0 < t k) (ht_mono : StrictMono t)
    {p : ℝ[X]} (hp : p ∈ oddDegreeLE d) :
    ∑ k : Fin ((d + 1) / 2 + 1), oddRemezConvexWeight t k * (-1) ^ (k : ℕ) * p.eval (t k) = 0 := by
  have hterm : ∀ k : Fin ((d + 1) / 2 + 1),
      oddRemezConvexWeight t k * (-1) ^ (k : ℕ) * p.eval (t k) =
        ((-1 : ℝ) ^ ((d + 1) / 2) / ∑ j, |oddRemezBarycentricWeight t j|) *
          (oddRemezBarycentricWeight t k * p.eval (t k)) := fun k ↦ by
    rw [oddRemezConvexWeight_def]
    have hs := (oddRemezBarycentricWeight_sign_and_pos ht_pos ht_mono k).1
    calc |oddRemezBarycentricWeight t k| / (∑ j, |oddRemezBarycentricWeight t j|) *
          (-1) ^ (k : ℕ) * p.eval (t k)
        = ((-1) ^ (k : ℕ) * |oddRemezBarycentricWeight t k|) /
            (∑ j, |oddRemezBarycentricWeight t j|) * p.eval (t k) := by ring
      _ = ((-1 : ℝ) ^ ((d + 1) / 2) / ∑ j, |oddRemezBarycentricWeight t j|) *
            (oddRemezBarycentricWeight t k * p.eval (t k)) := by rw [← hs]; ring
  simp_rw [hterm, ← Finset.mul_sum,
    sum_oddRemezBarycentricWeight_mul_eval_eq_zero hd ht_pos ht_mono hp, mul_zero]

private lemma eq_sum_oddRemezConvexWeight_of_alt {a b : ℝ} (ha : 0 < a) (f : C(Set.Icc a b, ℝ))
    {d : ℕ} (hd : 1 ≤ d) {t : Fin ((d + 1) / 2 + 1) → ℝ} (ht_mono : StrictMono t)
    (ht : ∀ k, t k ∈ Set.Icc a b) {p : ℝ[X]} (hp : p ∈ oddDegreeLE d) {η : ℝ}
    (hsys : ∀ k : Fin ((d + 1) / 2 + 1), f ⟨t k, ht k⟩ - p.eval (t k) = (-1) ^ (k : ℕ) * η) :
    η = ∑ k : Fin ((d + 1) / 2 + 1),
      oddRemezConvexWeight t k * (-1) ^ (k : ℕ) * f ⟨t k, ht k⟩ := by
  have ht_pos : ∀ k, 0 < t k := fun k ↦ ha.trans_le (ht k).1
  have h1 : ∀ k : Fin ((d + 1) / 2 + 1),
      oddRemezConvexWeight t k * (-1) ^ (k : ℕ) * (f ⟨t k, ht k⟩ - p.eval (t k)) =
        oddRemezConvexWeight t k * η := fun k ↦ by
    rw [hsys k]
    calc oddRemezConvexWeight t k * (-1) ^ (k : ℕ) * ((-1) ^ (k : ℕ) * η)
        = oddRemezConvexWeight t k * (((-1) ^ (k : ℕ) * (-1) ^ (k : ℕ)) * η) := by ring
      _ = oddRemezConvexWeight t k * η := by rw [negOnePow_mul_self, one_mul]
  have hrhs : ∑ k : Fin ((d + 1) / 2 + 1),
      oddRemezConvexWeight t k * (-1) ^ (k : ℕ) * (f ⟨t k, ht k⟩ - p.eval (t k)) = η := by
    simp_rw [h1, ← Finset.sum_mul, sum_oddRemezConvexWeight ht_pos ht_mono, one_mul]
  rw [← hrhs]
  simp_rw [mul_sub, Finset.sum_sub_distrib,
    sum_oddRemezConvexWeight_mul_negOnePow_eval_eq_zero hd ht_pos ht_mono hp, sub_zero]

/-- **Unique solvability of the odd Remez reference system**: for `0 < a`, `1 ≤ d`, and
`(d + 1) / 2 + 1` strictly increasing nodes `t` in `Set.Icc a b`, there exists a unique pair
`(p_R, η_R) ∈ oddDegreeLE d × ℝ` solving `f(t_k) - p_R(t_k) = (-1)^k η_R` for all `k`. -/
theorem existsUnique_oddRemezSystem {a b : ℝ} (ha : 0 < a) (f : C(Set.Icc a b, ℝ)) {d : ℕ}
    (hd : 1 ≤ d) {t : Fin ((d + 1) / 2 + 1) → ℝ} (ht_mono : StrictMono t)
    (ht : ∀ k, t k ∈ Set.Icc a b) :
    ∃! pη : oddDegreeLE d × ℝ,
      ∀ k : Fin ((d + 1) / 2 + 1), f ⟨t k, ht k⟩ - pη.1.1.eval (t k) = (-1) ^ (k : ℕ) * pη.2 := by
  have ht_pos : ∀ k, 0 < t k := fun k ↦ ha.trans_le (ht k).1
  have hdenom_pos : 0 < ∑ j : Fin ((d + 1) / 2 + 1), |oddRemezBarycentricWeight t j| :=
    Finset.sum_pos (fun j _ ↦ (oddRemezBarycentricWeight_sign_and_pos ht_pos ht_mono j).2)
      Finset.univ_nonempty
  set η₀ : ℝ :=
    ∑ k : Fin ((d + 1) / 2 + 1), oddRemezConvexWeight t k * (-1) ^ (k : ℕ) * f ⟨t k, ht k⟩
  let r₀ : Fin ((d + 1) / 2 + 1) → ℝ := fun k ↦ (f ⟨t k, ht k⟩ - (-1) ^ (k : ℕ) * η₀) / t k
  let n : ℕ := (d + 1) / 2 - 1
  have hm : (d + 1) / 2 + 1 = n + 2 := by omega
  let e : Fin (n + 2) ≃o Fin ((d + 1) / 2 + 1) := Fin.castOrderIso hm.symm
  let u : Fin (n + 2) → ℝ := fun i ↦ t (e i) ^ 2
  have hu_mono : StrictMono u := fun i j hij ↦
    (sq_lt_sq₀ (ht_pos (e i)).le (ht_pos (e j)).le).mpr (ht_mono (e.strictMono hij))
  have hinjOn : Set.InjOn u (Finset.univ : Finset (Fin (n + 2))) := hu_mono.injective.injOn
  let q₀ : ℝ[X] := Lagrange.interpolate Finset.univ u (r₀ ∘ e)
  have hq₀_eval : ∀ i : Fin (n + 2), q₀.eval (u i) = r₀ (e i) := fun i ↦
    Lagrange.eval_interpolate_at_node (r₀ ∘ e) hinjOn (Finset.mem_univ i)
  have hq₀_deg_le_succ : q₀.degree ≤ ((n + 1 : ℕ) : WithBot ℕ) := by
    have hle := Lagrange.degree_interpolate_le (r₀ ∘ e) hinjOn
    rwa [Finset.card_univ, Fintype.card_fin] at hle
  have hq₀_coeff : q₀.coeff (n + 1) = 0 := by
    have hsum := Lagrange.coeff_eq_sum hinjOn (Lagrange.degree_interpolate_lt (r₀ ∘ e) hinjOn)
    rw [Finset.card_univ, Fintype.card_fin, show n + 2 - 1 = n + 1 by omega] at hsum
    have hwt := oddBarycentric_eq_remezBarycentric_div hm t ht_pos
    have hsum' : q₀.coeff (n + 1) = ∑ k : Fin ((d + 1) / 2 + 1),
        oddRemezBarycentricWeight t k * (f ⟨t k, ht k⟩ - (-1) ^ (k : ℕ) * η₀) := by
      rw [hsum, ← Equiv.sum_comp e.toEquiv]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change Polynomial.eval (u i) q₀ / ∏ j ∈ Finset.univ.erase i, (u i - u j) =
        oddRemezBarycentricWeight t (e i) * (f ⟨t (e i), ht (e i)⟩ - (-1) ^ (e i : ℕ) * η₀)
      have hi_wt := hwt i
      rw [Polynomial.remezBarycentricWeight_def, Finset.prod_inv_distrib] at hi_wt
      rw [hq₀_eval i, div_eq_mul_inv (r₀ (e i)), mul_comm (r₀ (e i)), ← hi_wt]
      simp only [r₀, mul_assoc]
      rw [mul_div_cancel₀ _ (ht_pos (e i)).ne']
    have hmul0 : (-1 : ℝ) ^ ((d + 1) / 2) * q₀.coeff (n + 1) = 0 := by
      rw [hsum', Finset.mul_sum]
      have hterm : ∀ k : Fin ((d + 1) / 2 + 1),
          (-1 : ℝ) ^ ((d + 1) / 2) *
            (oddRemezBarycentricWeight t k * (f ⟨t k, ht k⟩ - (-1) ^ (k : ℕ) * η₀)) =
          |oddRemezBarycentricWeight t k| * (-1) ^ (k : ℕ) * f ⟨t k, ht k⟩ -
            |oddRemezBarycentricWeight t k| * η₀ := fun k ↦ by
        calc (-1 : ℝ) ^ ((d + 1) / 2) *
              (oddRemezBarycentricWeight t k * (f ⟨t k, ht k⟩ - (-1) ^ (k : ℕ) * η₀))
            = ((-1) ^ (k : ℕ) * |oddRemezBarycentricWeight t k|) *
                (f ⟨t k, ht k⟩ - (-1) ^ (k : ℕ) * η₀) := by
                  rw [← mul_assoc, (oddRemezBarycentricWeight_sign_and_pos ht_pos ht_mono k).1]
          _ = |oddRemezBarycentricWeight t k| * (-1) ^ (k : ℕ) * f ⟨t k, ht k⟩ -
                |oddRemezBarycentricWeight t k| * (((-1) ^ (k : ℕ) * (-1) ^ (k : ℕ)) * η₀) := by
                  ring
          _ = |oddRemezBarycentricWeight t k| * (-1) ^ (k : ℕ) * f ⟨t k, ht k⟩ -
                |oddRemezBarycentricWeight t k| * η₀ := by rw [negOnePow_mul_self, one_mul]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hη_mul : (∑ k : Fin ((d + 1) / 2 + 1), |oddRemezBarycentricWeight t k|) * η₀ =
          ∑ k : Fin ((d + 1) / 2 + 1),
            |oddRemezBarycentricWeight t k| * (-1) ^ (k : ℕ) * f ⟨t k, ht k⟩ := by
        simp only [η₀, oddRemezConvexWeight_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by field_simp [hdenom_pos.ne']
      linarith
    exact (mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero _ (by norm_num))
  have hq₀_lt : q₀ ∈ Polynomial.degreeLT ℝ ((d + 1) / 2) := by
    rw [Polynomial.mem_degreeLT]; by_contra! hge
    have hm_eq : (d + 1) / 2 = n + 1 := by omega
    rw [hm_eq] at hge
    have hne0 : q₀ ≠ 0 :=
      Polynomial.degree_ne_bot.mp (ne_bot_of_le_ne_bot WithBot.coe_ne_bot hge)
    have hdeg_eq : q₀.degree = ((n + 1 : ℕ) : WithBot ℕ) := le_antisymm hq₀_deg_le_succ hge
    have hlc := Polynomial.leadingCoeff_ne_zero.mpr hne0
    rw [Polynomial.leadingCoeff, Polynomial.natDegree_eq_of_degree_eq_some hdeg_eq] at hlc
    exact hlc hq₀_coeff
  let p₀ : ℝ[X] := oddMulXCompSq q₀
  have hp₀_mem : p₀ ∈ oddDegreeLE d := oddMulXCompSq_mem_oddDegreeLE_iff.mpr hq₀_lt
  have hp₀_eval : ∀ k : Fin ((d + 1) / 2 + 1),
      f ⟨t k, ht k⟩ - p₀.eval (t k) = (-1) ^ (k : ℕ) * η₀ := fun k ↦ by
    have hk := hq₀_eval (e.symm k)
    rw [e.apply_symm_apply] at hk
    have hu_eq : u (e.symm k) = t k ^ 2 := by simp [u]
    dsimp only [p₀]
    rw [eval_oddMulXCompSq, ← hu_eq, hk]
    dsimp only [r₀]
    rw [mul_div_cancel₀ _ (ht_pos k).ne']; ring
  refine ⟨(⟨p₀, hp₀_mem⟩, η₀), hp₀_eval, ?_⟩
  rintro ⟨⟨p, hp⟩, η⟩ hsys
  have hη_eq : η = η₀ := eq_sum_oddRemezConvexWeight_of_alt ha f hd ht_mono ht hp hsys
  have hp_eq : p = p₀ := by
    refine sub_eq_zero.mp (eq_zero_of_oddDegreeLE_of_eval_pos_eq_zero (sub_mem hp hp₀_mem)
      (fun j ↦ ht_pos j.castSucc) (fun i j hij ↦ Fin.castSucc_injective _ (ht_mono.injective hij))
      fun j ↦ ?_)
    have h1 := hsys j.castSucc
    have h2 := hp₀_eval j.castSucc
    rw [hη_eq] at h1
    rw [Polynomial.eval_sub]; linarith
  ext1; · exact Subtype.ext hp_eq
  exact hη_eq

/-- The odd Remez reference polynomial `p_R ∈ oddDegreeLE d` solving the alternation system
on `t : Fin ((d + 1) / 2 + 1) → ℝ`. -/
noncomputable def oddRemezPolynomial (a b : ℝ) (ha : 0 < a) (f : C(Set.Icc a b, ℝ)) (d : ℕ)
    (hd : 1 ≤ d) (t : Fin ((d + 1) / 2 + 1) → ℝ) (ht_mono : StrictMono t)
    (ht : ∀ k, t k ∈ Set.Icc a b) : ℝ[X] :=
  (existsUnique_oddRemezSystem ha f hd ht_mono ht).choose.1.1

/-- Definitional unfolding of `oddRemezPolynomial`. -/
theorem oddRemezPolynomial_def (a b : ℝ) (ha : 0 < a) (f : C(Set.Icc a b, ℝ)) (d : ℕ)
    (hd : 1 ≤ d) (t : Fin ((d + 1) / 2 + 1) → ℝ) (ht_mono : StrictMono t)
    (ht : ∀ k, t k ∈ Set.Icc a b) :
    oddRemezPolynomial a b ha f d hd t ht_mono ht =
      (existsUnique_oddRemezSystem ha f hd ht_mono ht).choose.1.1 := by rfl

/-- `oddRemezPolynomial` lies in `oddDegreeLE d`. -/
theorem oddRemezPolynomial_mem (a b : ℝ) (ha : 0 < a) (f : C(Set.Icc a b, ℝ)) (d : ℕ) (hd : 1 ≤ d)
    (t : Fin ((d + 1) / 2 + 1) → ℝ) (ht_mono : StrictMono t) (ht : ∀ k, t k ∈ Set.Icc a b) :
    oddRemezPolynomial a b ha f d hd t ht_mono ht ∈ oddDegreeLE d :=
  (existsUnique_oddRemezSystem ha f hd ht_mono ht).choose.1.2

/-- The signed odd Remez reference level `η_R` associated with `f : C(Set.Icc a b, ℝ)` and
strictly increasing nodes `t : Fin ((d + 1) / 2 + 1) → ℝ`. -/
noncomputable def oddRemezLevel (a b : ℝ) (ha : 0 < a) (f : C(Set.Icc a b, ℝ)) (d : ℕ)
    (hd : 1 ≤ d) (t : Fin ((d + 1) / 2 + 1) → ℝ) (ht_mono : StrictMono t)
    (ht : ∀ k, t k ∈ Set.Icc a b) : ℝ :=
  (existsUnique_oddRemezSystem ha f hd ht_mono ht).choose.2

/-- Definitional unfolding of `oddRemezLevel`. -/
theorem oddRemezLevel_def (a b : ℝ) (ha : 0 < a) (f : C(Set.Icc a b, ℝ)) (d : ℕ) (hd : 1 ≤ d)
    (t : Fin ((d + 1) / 2 + 1) → ℝ) (ht_mono : StrictMono t) (ht : ∀ k, t k ∈ Set.Icc a b) :
    oddRemezLevel a b ha f d hd t ht_mono ht =
      (existsUnique_oddRemezSystem ha f hd ht_mono ht).choose.2 := by rfl

/-- Defining alternating residual equations of `(oddRemezPolynomial, oddRemezLevel)` on `t`. -/
@[simp]
theorem oddRemezSystem_spec (a b : ℝ) (ha : 0 < a) (f : C(Set.Icc a b, ℝ)) (d : ℕ) (hd : 1 ≤ d)
    (t : Fin ((d + 1) / 2 + 1) → ℝ) (ht_mono : StrictMono t) (ht : ∀ k, t k ∈ Set.Icc a b)
    (k : Fin ((d + 1) / 2 + 1)) :
    f ⟨t k, ht k⟩ - (oddRemezPolynomial a b ha f d hd t ht_mono ht).eval (t k) =
      (-1) ^ (k : ℕ) * oddRemezLevel a b ha f d hd t ht_mono ht :=
  (existsUnique_oddRemezSystem ha f hd ht_mono ht).choose_spec.1 k

/-- Explicit convex-combination formula for `oddRemezLevel`. -/
theorem oddRemezLevel_eq (a b : ℝ) (ha : 0 < a) (f : C(Set.Icc a b, ℝ)) (d : ℕ) (hd : 1 ≤ d)
    (t : Fin ((d + 1) / 2 + 1) → ℝ) (ht_mono : StrictMono t) (ht : ∀ k, t k ∈ Set.Icc a b) :
    oddRemezLevel a b ha f d hd t ht_mono ht =
      ∑ k : Fin ((d + 1) / 2 + 1),
        oddRemezConvexWeight t k * (-1) ^ (k : ℕ) * f ⟨t k, ht k⟩ :=
  eq_sum_oddRemezConvexWeight_of_alt ha f hd ht_mono ht
    (oddRemezPolynomial_mem a b ha f d hd t ht_mono ht)
    (oddRemezSystem_spec a b ha f d hd t ht_mono ht)

/-- For every odd polynomial `q ∈ oddDegreeLE d`, `oddRemezLevel` equals the signed convex
combination of the residual `f - q` at the reference nodes `t`. -/
theorem oddRemezLevel_eq_sum_sub_eval (a b : ℝ) (ha : 0 < a) (f : C(Set.Icc a b, ℝ)) (d : ℕ)
    (hd : 1 ≤ d) (t : Fin ((d + 1) / 2 + 1) → ℝ) (ht_mono : StrictMono t)
    (ht : ∀ k, t k ∈ Set.Icc a b) {q : ℝ[X]} (hq : q ∈ oddDegreeLE d) :
    oddRemezLevel a b ha f d hd t ht_mono ht = ∑ k : Fin ((d + 1) / 2 + 1),
      oddRemezConvexWeight t k * (-1) ^ (k : ℕ) * (f ⟨t k, ht k⟩ - q.eval (t k)) := by
  have ht_pos : ∀ k, 0 < t k := fun k ↦ ha.trans_le (ht k).1
  have hq_zero := sum_oddRemezConvexWeight_mul_negOnePow_eval_eq_zero hd ht_pos ht_mono hq
  simp_rw [mul_sub, Finset.sum_sub_distrib, hq_zero, sub_zero]
  exact oddRemezLevel_eq a b ha f d hd t ht_mono ht

/-- The magnitude `|oddRemezLevel|` bounds `bestOddError a b d f` from below. -/
theorem abs_oddRemezLevel_le_bestOddError (a b : ℝ) (ha : 0 < a) (f : C(Set.Icc a b, ℝ)) (d : ℕ)
    (hd : 1 ≤ d) (t : Fin ((d + 1) / 2 + 1) → ℝ) (ht_mono : StrictMono t)
    (ht : ∀ k, t k ∈ Set.Icc a b) :
    |oddRemezLevel a b ha f d hd t ht_mono ht| ≤ bestOddError a b d f := by
  classical
  set η := oddRemezLevel a b ha f d hd t ht_mono ht
  refine le_bestOddError_of_forall_le_alternating ha f
    (oddRemezPolynomial_mem a b ha f d hd t ht_mono ht) ht_mono ht (sign_of_real_cases η)
    fun k ↦ ?_
  rw [oddRemezSystem_spec a b ha f d hd t ht_mono ht k]
  have heq : (if 0 ≤ η then (1 : ℝ) else -1) * (-1) ^ (k : ℕ) * ((-1) ^ (k : ℕ) * η) = |η| := by
    calc (if 0 ≤ η then (1 : ℝ) else -1) * (-1) ^ (k : ℕ) * ((-1) ^ (k : ℕ) * η)
        = ((-1) ^ (k : ℕ) * (-1) ^ (k : ℕ)) * ((if 0 ≤ η then (1 : ℝ) else -1) * η) := by ring
      _ = |η| := by rw [negOnePow_mul_self, one_mul, sign_of_real_mul_self]
  exact heq.ge

end OddWeights

/-! ### 2. Residual Roots, Multipoint and Single-Point Exchange, and Optimality -/

section RemezExchange

/-- **Step 2 of the odd Remez loop**: whenever `oddRemezLevel ≠ 0`, the residual
`x ↦ f(x) - p_R(x)` has `(d + 1) / 2` strictly interlacing roots
`t_0 < z_0 < t_1 < z_1 < ⋯ < z_{m-1} < t_m` in `Set.Icc a b`. -/
theorem exists_oddRemez_roots {a b : ℝ} (ha : 0 < a) (f : C(Set.Icc a b, ℝ)) {d : ℕ}
    (hd : 1 ≤ d) {t : Fin ((d + 1) / 2 + 1) → ℝ} (ht_mono : StrictMono t)
    (ht : ∀ k, t k ∈ Set.Icc a b) (hη_ne : oddRemezLevel a b ha f d hd t ht_mono ht ≠ 0) :
    ∃ (z : Fin ((d + 1) / 2) → ℝ) (hz : ∀ j, z j ∈ Set.Icc a b),
      StrictMono z ∧ (∀ j : Fin ((d + 1) / 2), t j.castSucc < z j ∧ z j < t j.succ) ∧
        ∀ j : Fin ((d + 1) / 2),
          f ⟨z j, hz j⟩ - (oddRemezPolynomial a b ha f d hd t ht_mono ht).eval (z j) = 0 := by
  set pR := oddRemezPolynomial a b ha f d hd t ht_mono ht
  set ηR := oddRemezLevel a b ha f d hd t ht_mono ht
  let g : Set.Icc a b → ℝ := fun u ↦ f u - pR.eval u.1
  have hroots : ∀ j : Fin ((d + 1) / 2), ∃ z ∈ Set.Ioo (t j.castSucc) (t j.succ),
      ∃ hz : z ∈ Set.Icc a b, f ⟨z, hz⟩ - pR.eval z = 0 := by
    intro j
    have h0 := oddRemezSystem_spec a b ha f d hd t ht_mono ht j.castSucc
    have h1 := oddRemezSystem_spec a b ha f d hd t ht_mono ht j.succ
    rw [Fin.val_castSucc] at h0
    rw [Fin.val_succ, pow_succ] at h1
    have hmul : (f ⟨t j.castSucc, ht j.castSucc⟩ - pR.eval (t j.castSucc)) *
        (f ⟨t j.succ, ht j.succ⟩ - pR.eval (t j.succ)) < 0 := by
      rw [h0, h1]
      have hsq : ((-1 : ℝ) ^ (j : ℕ) * ηR) * (((-1 : ℝ) ^ (j : ℕ) * -1) * ηR) =
          -(((-1 : ℝ) ^ (j : ℕ) * (-1 : ℝ) ^ (j : ℕ)) * ηR ^ 2) := by ring
      rw [hsq, negOnePow_mul_self, one_mul]
      exact neg_lt_zero.mpr (sq_pos_of_ne_zero hη_ne)
    have hle : t j.castSucc ≤ t j.succ := (ht_mono j.castSucc_lt_succ).le
    let g' : ℝ → ℝ := fun x ↦ if hx : x ∈ Set.Icc a b then f ⟨x, hx⟩ - pR.eval x else 0
    have hsub : Set.Icc (t j.castSucc) (t j.succ) ⊆ Set.Icc a b :=
      fun x hx ↦ ⟨(ht j.castSucc).1.trans hx.1, hx.2.trans (ht j.succ).2⟩
    let φ : Set.Icc (t j.castSucc) (t j.succ) → Set.Icc a b := fun u ↦ ⟨u.1, hsub u.2⟩
    have hcont_sub : Continuous (fun u : Set.Icc (t j.castSucc) (t j.succ) ↦
        f (φ u) - pR.eval u.1) :=
      (f.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)).sub
        (pR.continuous.comp continuous_subtype_val)
    have hcont : ContinuousOn g' (Set.Icc (t j.castSucc) (t j.succ)) :=
      continuousOn_iff_continuous_domRestrict.mpr
        (hcont_sub.congr fun u ↦ by
          change f (φ u) - pR.eval u.1 = g' u.1
          dsimp only [g']
          split_ifs with hx
          · rfl
          · exact absurd (hsub u.2) hx)
    have hg'_val : ∀ {x : ℝ} (hx : x ∈ Set.Icc a b), g' x = f ⟨x, hx⟩ - pR.eval x :=
      fun hx ↦ dite_eq_left hx
    have hne0 : g' (t j.castSucc) ≠ 0 := by
      rw [hg'_val (ht j.castSucc)]
      intro hz; rw [hz, zero_mul] at hmul; exact lt_irrefl 0 hmul
    have hL := hg'_val (ht j.castSucc)
    have hR := hg'_val (ht j.succ)
    obtain ⟨z, hz_mem, hz_eq⟩ : ∃ z ∈ Set.Ioo (t j.castSucc) (t j.succ), g' z = 0 := by
      rcases lt_or_gt_of_ne hne0 with hneg | hpos
      · exact intermediate_value_Ioo hle hcont
          ⟨hneg, hR ▸ pos_of_mul_neg_right hmul (hL ▸ hneg.le)⟩
      · exact intermediate_value_Ioo' hle hcont
          ⟨hR ▸ neg_of_mul_neg_right hmul (hL ▸ hpos.le), hpos⟩
    have hz_Icc : z ∈ Set.Icc a b :=
      ⟨(ht j.castSucc).1.trans hz_mem.1.le, hz_mem.2.le.trans (ht j.succ).2⟩
    rw [hg'_val hz_Icc] at hz_eq
    exact ⟨z, hz_mem, hz_Icc, hz_eq⟩
  choose z hz_Ioo hz_Icc hz_eval using hroots
  refine ⟨z, hz_Icc, fun i j hij ↦ ?_, hz_Ioo, hz_eval⟩
  exact ((hz_Ioo i).2.trans_le (ht_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij))).trans
    (hz_Ioo j).1

/-- The `k`-th root-partitioned subinterval `[z_{k-1}, z_k]` (`z_{-1} := a`, `z_m := b`) of
`[a, b]` in Step 3 of the odd Remez algorithm (`sections/appendix.tex`, Algorithm 3). -/
def oddRemezSubinterval {m : ℕ} (a b : ℝ) (z : Fin m → ℝ) (k : Fin (m + 1)) : Set ℝ :=
  Set.Icc ((Fin.cons a z : Fin (m + 1) → ℝ) k) ((Fin.snoc z b : Fin (m + 1) → ℝ) k)

/-- Definitional unfolding of `oddRemezSubinterval`. -/
theorem oddRemezSubinterval_def {m : ℕ} (a b : ℝ) (z : Fin m → ℝ) (k : Fin (m + 1)) :
    oddRemezSubinterval a b z k =
      Set.Icc ((Fin.cons a z : Fin (m + 1) → ℝ) k) ((Fin.snoc z b : Fin (m + 1) → ℝ) k) := by rfl

/-- When all interior partition points `z j` lie in `Set.Icc a b`, the subintervals
`oddRemezSubinterval a b z k` cover `Set.Icc a b`. -/
theorem iUnion_oddRemezSubinterval {m : ℕ} {a b : ℝ} {z : Fin m → ℝ}
    (hz : ∀ j, z j ∈ Set.Icc a b) :
    (⋃ k : Fin (m + 1), oddRemezSubinterval a b z k) = Set.Icc a b := by
  let L : Fin (m + 1) → ℝ := Fin.cons a z
  let R : Fin (m + 1) → ℝ := Fin.snoc z b
  refine Set.Subset.antisymm (Set.iUnion_subset fun k x hx ↦ ?_) fun x hx ↦ ?_
  · rw [oddRemezSubinterval_def] at hx
    refine ⟨(?_ : a ≤ L k).trans hx.1, hx.2.trans (?_ : R k ≤ b)⟩
    · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
      · exact le_rfl
      · simpa only [L, Fin.cons_succ] using (hz j).1
    · rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
      · simpa only [R, Fin.snoc_castSucc] using (hz j).2
      · simp only [R, Fin.snoc_last, le_rfl]
  · let S : Finset (Fin (m + 1)) := Finset.univ.filter fun k ↦ L k ≤ x
    have h0 : (0 : Fin (m + 1)) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [L, Fin.cons_zero] using hx.1⟩
    let k₀ : Fin (m + 1) := S.max' ⟨0, h0⟩
    refine Set.mem_iUnion.mpr ⟨k₀, ?_⟩
    rw [oddRemezSubinterval_def]
    refine ⟨(Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0⟩)).2, ?_⟩
    rcases Fin.eq_castSucc_or_eq_last k₀ with ⟨j, hj⟩ | hlast
    · change x ≤ R k₀
      rw [hj]; simp only [R, Fin.snoc_castSucc]
      by_contra! hlt
      have hsucc : j.succ ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [L, Fin.cons_succ] using hlt.le⟩
      have hle : j.succ ≤ k₀ := Finset.le_max' S j.succ hsucc
      rw [hj] at hle
      exact not_le_of_gt j.castSucc_lt_succ hle
    · change x ≤ R k₀
      rw [hlast]; simpa only [R, Fin.snoc_last] using hx.2

private lemma mul_oddRemezLevel_eq_sum_signed {a b : ℝ} (ha : 0 < a) (f : C(Set.Icc a b, ℝ))
    {d : ℕ} (hd : 1 ≤ d) {t y : Fin ((d + 1) / 2 + 1) → ℝ} (ht_mono : StrictMono t)
    (ht : ∀ k, t k ∈ Set.Icc a b) (hy_mono : StrictMono y) (hy : ∀ k, y k ∈ Set.Icc a b)
    (σ : ℝ) :
    σ * oddRemezLevel a b ha f d hd y hy_mono hy = ∑ k : Fin ((d + 1) / 2 + 1),
      oddRemezConvexWeight y k * (σ * (-1) ^ (k : ℕ) *
        (f ⟨y k, hy k⟩ - (oddRemezPolynomial a b ha f d hd t ht_mono ht).eval (y k))) := by
  rw [oddRemezLevel_eq_sum_sub_eval a b ha f d hd y hy_mono hy
    (oddRemezPolynomial_mem a b ha f d hd t ht_mono ht), Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Weak multipoint odd Remez exchange monotonicity**: if `y` is any strictly increasing tuple of
`(d + 1) / 2 + 1` nodes in `Set.Icc a b` along which the residual `f - p_R` alternates with
signed magnitude at least `|η_R|`, then `|η_R(t)| ≤ |η_R(y)|`. -/
theorem abs_oddRemezLevel_le_of_multipoint_exchange {a b : ℝ} (ha : 0 < a)
    (f : C(Set.Icc a b, ℝ)) {d : ℕ} (hd : 1 ≤ d) {t : Fin ((d + 1) / 2 + 1) → ℝ}
    (ht_mono : StrictMono t) (ht : ∀ k, t k ∈ Set.Icc a b) {y : Fin ((d + 1) / 2 + 1) → ℝ}
    (hy_mono : StrictMono y) (hy : ∀ k, y k ∈ Set.Icc a b) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (halt : ∀ k : Fin ((d + 1) / 2 + 1),
      |oddRemezLevel a b ha f d hd t ht_mono ht| ≤
        σ * (-1) ^ (k : ℕ) *
          (f ⟨y k, hy k⟩ - (oddRemezPolynomial a b ha f d hd t ht_mono ht).eval (y k))) :
    |oddRemezLevel a b ha f d hd t ht_mono ht| ≤
      |oddRemezLevel a b ha f d hd y hy_mono hy| := by
  have hy_pos : ∀ k, 0 < y k := fun k ↦ ha.trans_le (hy k).1
  set ηR := oddRemezLevel a b ha f d hd t ht_mono ht
  have hsum_ge : |ηR| ≤ σ * oddRemezLevel a b ha f d hd y hy_mono hy := by
    rw [mul_oddRemezLevel_eq_sum_signed ha f hd ht_mono ht hy_mono hy σ,
      show |ηR| = ∑ k : Fin ((d + 1) / 2 + 1), oddRemezConvexWeight y k * |ηR| by
        rw [← Finset.sum_mul, sum_oddRemezConvexWeight hy_pos hy_mono, one_mul]]
    exact Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (halt k) (oddRemezConvexWeight_pos hy_pos hy_mono k).le
  have habs_σ : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  exact hsum_ge.trans ((le_abs_self _).trans_eq (by rw [abs_mul, habs_σ, one_mul]))

/-- **Strict multipoint odd Remez exchange monotonicity**: if `y` is any strictly increasing tuple
of `(d + 1) / 2 + 1` nodes in `Set.Icc a b` along which the residual `f - p_R` alternates with
signed magnitude at least `|η_R|` and strictly exceeds `|η_R|` at one node `k₀`, then the updated
odd Remez level satisfies `|η_R(t)| < |η_R(y)|`. -/
theorem abs_oddRemezLevel_lt_of_multipoint_exchange {a b : ℝ} (ha : 0 < a)
    (f : C(Set.Icc a b, ℝ)) {d : ℕ} (hd : 1 ≤ d) {t : Fin ((d + 1) / 2 + 1) → ℝ}
    (ht_mono : StrictMono t) (ht : ∀ k, t k ∈ Set.Icc a b) {y : Fin ((d + 1) / 2 + 1) → ℝ}
    (hy_mono : StrictMono y) (hy : ∀ k, y k ∈ Set.Icc a b) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (halt : ∀ k : Fin ((d + 1) / 2 + 1),
      |oddRemezLevel a b ha f d hd t ht_mono ht| ≤
        σ * (-1) ^ (k : ℕ) *
          (f ⟨y k, hy k⟩ - (oddRemezPolynomial a b ha f d hd t ht_mono ht).eval (y k)))
    {k₀ : Fin ((d + 1) / 2 + 1)}
    (hk₀ : |oddRemezLevel a b ha f d hd t ht_mono ht| <
      σ * (-1) ^ (k₀ : ℕ) *
        (f ⟨y k₀, hy k₀⟩ - (oddRemezPolynomial a b ha f d hd t ht_mono ht).eval (y k₀))) :
    |oddRemezLevel a b ha f d hd t ht_mono ht| <
      |oddRemezLevel a b ha f d hd y hy_mono hy| := by
  have hy_pos : ∀ k, 0 < y k := fun k ↦ ha.trans_le (hy k).1
  set ηR := oddRemezLevel a b ha f d hd t ht_mono ht
  have hsum_gt : |ηR| < σ * oddRemezLevel a b ha f d hd y hy_mono hy := by
    rw [mul_oddRemezLevel_eq_sum_signed ha f hd ht_mono ht hy_mono hy σ,
      show |ηR| = ∑ k : Fin ((d + 1) / 2 + 1), oddRemezConvexWeight y k * |ηR| by
        rw [← Finset.sum_mul, sum_oddRemezConvexWeight hy_pos hy_mono, one_mul]]
    refine Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_left (halt k)
        (oddRemezConvexWeight_pos hy_pos hy_mono k).le)
      ⟨k₀, Finset.mem_univ k₀,
        mul_lt_mul_of_pos_left hk₀ (oddRemezConvexWeight_pos hy_pos hy_mono k₀)⟩
  have habs_σ : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  exact hsum_gt.trans_le ((le_abs_self _).trans_eq (by rw [abs_mul, habs_σ, one_mul]))

/-- **Step 3 of the odd Remez loop (subinterval signed-extremum construction)**: given `η_R ≠ 0`
and interlacing residual roots `z` (`t_j < z_j < t_{j+1}`), maximizing the signed residual
`σ * (-1)^k * (f x - p_R(x))` on each compact subinterval `oddRemezSubinterval a b z k` produces a
strictly increasing node tuple `y` interlacing `z`, achieving signed residual at least `|η_R|` on
every subinterval, and non-decreasing (strictly increasing when some subinterval signed maximum
exceeds `|η_R|`) `|oddRemezLevel|`. -/
theorem exists_oddRemezMultipointStep {a b : ℝ} (ha : 0 < a) (f : C(Set.Icc a b, ℝ)) {d : ℕ}
    (hd : 1 ≤ d) {t : Fin ((d + 1) / 2 + 1) → ℝ} (ht_mono : StrictMono t)
    (ht : ∀ k, t k ∈ Set.Icc a b) (hη_ne : oddRemezLevel a b ha f d hd t ht_mono ht ≠ 0)
    {z : Fin ((d + 1) / 2) → ℝ} (hz : ∀ j, z j ∈ Set.Icc a b)
    (hz_inter : ∀ j : Fin ((d + 1) / 2), t j.castSucc < z j ∧ z j < t j.succ)
    (hz_root : ∀ j : Fin ((d + 1) / 2),
      f ⟨z j, hz j⟩ - (oddRemezPolynomial a b ha f d hd t ht_mono ht).eval (z j) = 0) :
    let pR := oddRemezPolynomial a b ha f d hd t ht_mono ht
    let ηR := oddRemezLevel a b ha f d hd t ht_mono ht
    let σ : ℝ := if 0 ≤ ηR then 1 else -1
    ∃ (y : Fin ((d + 1) / 2 + 1) → ℝ) (hy_mono : StrictMono y)
      (hy : ∀ k, y k ∈ Set.Icc a b),
      (∀ k, y k ∈ oddRemezSubinterval a b z k) ∧
      (∀ j : Fin ((d + 1) / 2), y j.castSucc < z j ∧ z j < y j.succ) ∧
      (∀ (k : Fin ((d + 1) / 2 + 1)) (x : Set.Icc a b),
        x.1 ∈ oddRemezSubinterval a b z k →
          σ * (-1) ^ (k : ℕ) * (f x - pR.eval x.1) ≤
            σ * (-1) ^ (k : ℕ) * (f ⟨y k, hy k⟩ - pR.eval (y k))) ∧
      (∀ k : Fin ((d + 1) / 2 + 1),
        |ηR| ≤ σ * (-1) ^ (k : ℕ) * (f ⟨y k, hy k⟩ - pR.eval (y k))) ∧
      |ηR| ≤ |oddRemezLevel a b ha f d hd y hy_mono hy| ∧
      ((∃ k : Fin ((d + 1) / 2 + 1),
          |ηR| < σ * (-1) ^ (k : ℕ) * (f ⟨y k, hy k⟩ - pR.eval (y k))) →
        |ηR| < |oddRemezLevel a b ha f d hd y hy_mono hy|) := by
  dsimp only
  set pR := oddRemezPolynomial a b ha f d hd t ht_mono ht
  set ηR := oddRemezLevel a b ha f d hd t ht_mono ht
  let σ : ℝ := if 0 ≤ ηR then 1 else -1
  have ht_sub : ∀ k : Fin ((d + 1) / 2 + 1), t k ∈ oddRemezSubinterval a b z k := fun k ↦ by
    rw [oddRemezSubinterval_def]
    refine ⟨?_, ?_⟩
    · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
      · simpa only [Fin.cons_zero] using (ht 0).1
      · simpa only [Fin.cons_succ] using (hz_inter j).2.le
    · rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
      · simpa only [Fin.snoc_castSucc] using (hz_inter j).1.le
      · simpa only [Fin.snoc_last] using (ht (Fin.last _)).2
  let φ : Fin ((d + 1) / 2 + 1) → Set.Icc a b → ℝ :=
    fun k u ↦ σ * (-1) ^ (k : ℕ) * (f u - pR.eval u.1)
  have hex_max : ∀ k : Fin ((d + 1) / 2 + 1), ∃ u : Set.Icc a b,
      u.1 ∈ oddRemezSubinterval a b z k ∧
      ∀ x : Set.Icc a b, x.1 ∈ oddRemezSubinterval a b z k → φ k x ≤ φ k u := fun k ↦ by
    let K : Set (Set.Icc a b) := Subtype.val ⁻¹' oddRemezSubinterval a b z k
    have hK_comp : IsCompact K := by
      dsimp only [K]; rw [oddRemezSubinterval_def]
      exact (isClosed_Icc.preimage continuous_subtype_val).isCompact
    have hK_ne : K.Nonempty := ⟨⟨t k, ht k⟩, ht_sub k⟩
    have hcont : Continuous (φ k) :=
      continuous_const.mul (f.continuous.sub (pR.continuous.comp continuous_subtype_val))
    obtain ⟨u, huK, humax⟩ := hK_comp.exists_isMaxOn hK_ne hcont.continuousOn
    exact ⟨u, huK, fun x hx ↦ humax hx⟩
  choose u hu_sub hu_max using hex_max
  let y : Fin ((d + 1) / 2 + 1) → ℝ := fun k ↦ (u k).1
  have hy : ∀ k, y k ∈ Set.Icc a b := fun k ↦ (u k).2
  have halt : ∀ k : Fin ((d + 1) / 2 + 1),
      |ηR| ≤ σ * (-1) ^ (k : ℕ) * (f ⟨y k, hy k⟩ - pR.eval (y k)) := fun k ↦ by
    have htk := hu_max k ⟨t k, ht k⟩ (ht_sub k)
    have heq_tk : φ k ⟨t k, ht k⟩ = |ηR| := by
      dsimp only [φ]
      rw [oddRemezSystem_spec a b ha f d hd t ht_mono ht k]
      calc σ * (-1) ^ (k : ℕ) * ((-1) ^ (k : ℕ) * ηR)
          = ((-1) ^ (k : ℕ) * (-1) ^ (k : ℕ)) * (σ * ηR) := by ring
        _ = |ηR| := by rw [negOnePow_mul_self, one_mul, sign_of_real_mul_self]
    simpa only [φ, y, heq_tk] using htk
  have hη_pos : 0 < |ηR| := abs_pos.mpr hη_ne
  have hy_inter : ∀ j : Fin ((d + 1) / 2), y j.castSucc < z j ∧ z j < y j.succ := fun j ↦ by
    have hleft_mem := hu_sub j.castSucc
    rw [oddRemezSubinterval_def] at hleft_mem
    have hright_mem := hu_sub j.succ
    rw [oddRemezSubinterval_def] at hright_mem
    refine ⟨lt_of_le_of_ne ?_ ?_, lt_of_le_of_ne ?_ ?_⟩
    · simpa only [Fin.snoc_castSucc] using hleft_mem.2
    · intro heq
      have hsub_eq : (⟨y j.castSucc, hy j.castSucc⟩ : Set.Icc a b) = ⟨z j, hz j⟩ :=
        Subtype.ext heq
      have h0 := halt j.castSucc
      rw [hsub_eq, heq, hz_root j, mul_zero] at h0
      exact not_lt_of_ge h0 hη_pos
    · simpa only [Fin.cons_succ] using hright_mem.1
    · intro heq
      have hsub_eq : (⟨y j.succ, hy j.succ⟩ : Set.Icc a b) = ⟨z j, hz j⟩ :=
        Subtype.ext heq.symm
      have h0 := halt j.succ
      rw [hsub_eq, ← heq, hz_root j, mul_zero] at h0
      exact not_lt_of_ge h0 hη_pos
  have hy_mono : StrictMono y :=
    Fin.strictMono_iff_lt_succ.mpr fun j ↦ (hy_inter j).1.trans (hy_inter j).2
  refine ⟨y, hy_mono, hy, hu_sub, hy_inter, fun k x hx ↦ hu_max k x hx, halt,
    abs_oddRemezLevel_le_of_multipoint_exchange ha f hd ht_mono ht hy_mono hy
      (sign_of_real_cases ηR) halt, ?_⟩
  rintro ⟨k₀, hk₀⟩
  exact abs_oddRemezLevel_lt_of_multipoint_exchange ha f hd ht_mono ht hy_mono hy
    (sign_of_real_cases ηR) halt hk₀

private lemma card_inter_image_of_erase' {m : ℕ} {t t' : Fin (m + 1) → ℝ}
    (ht_mono : StrictMono t) {tStar : ℝ} (htStar_not : ∀ k, tStar ≠ t k)
    (k_in k_out : Fin (m + 1)) (hk_in : t' k_in = tStar)
    (hmap : ∀ i ≠ k_in, ∃ j ≠ k_out, t' i = t j) (hsurj : ∀ j ≠ k_out, ∃ i, t' i = t j) :
    ((Finset.univ.image t') ∩ (Finset.univ.image t)).card = m := by
  have heq : (Finset.univ.image t') ∩ (Finset.univ.image t) =
      (Finset.univ.erase k_out).image t := by
    ext y; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
      true_and, and_true, ne_eq]
    refine ⟨?_, fun ⟨j, hj, hy⟩ ↦ by obtain ⟨i, hi⟩ := hsurj j hj; exact ⟨⟨i, hi.trans hy⟩, j, hy⟩⟩
    rintro ⟨⟨i, hi_eq⟩, ⟨j, rfl⟩⟩
    by_cases hi : i = k_in
    · subst hi; exact absurd (hk_in.symm.trans hi_eq) (htStar_not j)
    · obtain ⟨j', hj', htj⟩ := hmap i hi; exact ⟨j', hj', htj.symm.trans hi_eq⟩
  rw [heq, Finset.card_image_of_injOn ht_mono.injective.injOn,
    Finset.card_erase_of_mem (Finset.mem_univ k_out), Finset.card_univ, Fintype.card_fin]; omega

private lemma strictMono_update_of_lt_gt' {m : ℕ} {t : Fin m → ℝ} (ht_mono : StrictMono t)
    (k₀ : Fin m) (x : ℝ) (hleft : ∀ i < k₀, t i < x) (hright : ∀ i, k₀ < i → x < t i) :
    StrictMono (Function.update t k₀ x) := by
  intro i j hij
  by_cases hi : i = k₀
  · subst hi; rw [Function.update_self, Function.update_of_ne hij.ne']; exact hright j hij
  · by_cases hj : j = k₀
    · subst hj; rw [Function.update_of_ne hi, Function.update_self]; exact hleft i hij
    · rw [Function.update_of_ne hi, Function.update_of_ne hj]; exact ht_mono hij

private lemma exists_gap_index_of_between' {m : ℕ} {t : Fin (m + 1) → ℝ}
    {x : ℝ} (hx_not : ∀ k, x ≠ t k) (hgt0 : t 0 < x) (hlt_last : x < t (Fin.last m)) :
    ∃ j : Fin m, t j.castSucc < x ∧ x < t j.succ := by
  let S : Finset (Fin (m + 1)) := Finset.univ.filter fun k ↦ t k < x
  have h0_mem : (0 : Fin (m + 1)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt0⟩
  have hne_S : S.Nonempty := ⟨0, h0_mem⟩
  let k_max : Fin (m + 1) := S.max' hne_S
  have hk_lt_x : t k_max < x := (Finset.mem_filter.mp (Finset.max'_mem S hne_S)).2
  rcases Fin.eq_castSucc_or_eq_last k_max with ⟨j, hj_eq⟩ | hlast
  · refine ⟨j, hj_eq ▸ hk_lt_x, ?_⟩
    have hnot_lt : ¬ (t j.succ < x) := fun hlt ↦ by
      have hle : j.succ ≤ k_max :=
        Finset.le_max' S j.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      rw [hj_eq] at hle; exact not_le_of_gt j.castSucc_lt_succ hle
    exact lt_of_le_of_ne (le_of_not_gt hnot_lt) (hx_not j.succ)
  · rw [hlast] at hk_lt_x; exact absurd hk_lt_x (not_lt_of_gt hlt_last)

private lemma exists_singlePointExchange_nodes' {a b : ℝ} {m : ℕ} (hm : 1 ≤ m)
    {t : Fin (m + 1) → ℝ} (ht_mono : StrictMono t) (ht : ∀ k, t k ∈ Set.Icc a b)
    {tStar : ℝ} (htStar : tStar ∈ Set.Icc a b) {g : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hg_nodes : ∀ k : Fin (m + 1), σ * (-1) ^ (k : ℕ) * g (t k) = A)
    (hgt_star : A < |g tStar|) :
    ∃ (t' : Fin (m + 1) → ℝ) (σ' : ℝ) (k₀ : Fin (m + 1)),
      StrictMono t' ∧ (∀ k, t' k ∈ Set.Icc a b) ∧
      t' k₀ = tStar ∧
      ((Finset.univ.image t') ∩ (Finset.univ.image t)).card = m ∧
      (σ' = 1 ∨ σ' = -1) ∧
      (∀ k : Fin (m + 1), A ≤ σ' * (-1) ^ (k : ℕ) * g (t' k)) ∧
      σ' * (-1) ^ (k₀ : ℕ) * g (t' k₀) = |g tStar| := by
  classical
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have htStar_not : ∀ k : Fin ((m' + 1) + 1), tStar ≠ t k := fun k heq ↦ by
    have habs_k := congrArg abs (hg_nodes k)
    rw [abs_mul, abs_sign_mul_negOnePow'' hσ k, one_mul, abs_of_nonneg hA] at habs_k
    exact lt_irrefl A (by rwa [heq, habs_k] at hgt_star)
  let sStar : ℝ := if 0 ≤ g tStar then 1 else -1
  have hsStar : sStar = 1 ∨ sStar = -1 := sign_of_real_cases (g tStar)
  have hsStar_mul : sStar * g tStar = |g tStar| := sign_of_real_mul_self (g tStar)
  have hneg_σ : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
  have hex_update : ∀ (k₀ : Fin ((m' + 1) + 1)),
      (∀ i, i < k₀ → t i < tStar) → (∀ i, k₀ < i → tStar < t i) →
      sStar = σ * (-1) ^ (k₀ : ℕ) →
      ∃ (t' : Fin ((m' + 1) + 1) → ℝ) (σ' : ℝ) (k₁ : Fin ((m' + 1) + 1)),
        StrictMono t' ∧ (∀ k, t' k ∈ Set.Icc a b) ∧ t' k₁ = tStar ∧
        ((Finset.univ.image t') ∩ (Finset.univ.image t)).card = m' + 1 ∧ (σ' = 1 ∨ σ' = -1) ∧
        (∀ k : Fin ((m' + 1) + 1), A ≤ σ' * (-1) ^ (k : ℕ) * g (t' k)) ∧
        σ' * (-1) ^ (k₁ : ℕ) * g (t' k₁) = |g tStar| := by
    intro k₀ hL hR hmatch
    let t' := Function.update t k₀ tStar
    have ht'_mem : ∀ k, t' k ∈ Set.Icc a b := fun k ↦ by
      by_cases hk : k = k₀; · subst hk; simpa [t'] using htStar
      · simpa [t', hk] using ht k
    refine ⟨t', σ, k₀, strictMono_update_of_lt_gt' ht_mono k₀ tStar hL hR, ht'_mem, by simp [t'],
      card_inter_image_of_erase' ht_mono htStar_not k₀ k₀ (by simp [t'])
        (fun i hi ↦ ⟨i, hi, Function.update_of_ne hi _ _⟩)
        (fun j hj ↦ ⟨j, Function.update_of_ne hj _ _⟩), hσ, fun k ↦ ?_,
      by simp only [t', Function.update_self, ← hmatch, hsStar_mul]⟩
    by_cases hk : k = k₀
    · subst hk; simp only [t', Function.update_self, ← hmatch, hsStar_mul]; exact hgt_star.le
    · simp only [t', Function.update_of_ne hk, hg_nodes k, le_rfl]
  by_cases hlt0 : tStar < t 0
  · by_cases hmatch : sStar = σ * (-1) ^ ((0 : Fin ((m' + 1) + 1)) : ℕ)
    · exact hex_update 0 (fun i hi ↦ absurd hi (Fin.not_lt_zero i))
        (fun i hi ↦ hlt0.trans (ht_mono hi)) hmatch
    · have hsStar_opp : sStar = -σ := by
        simpa using opp_of_sign_ne' hsStar (sign_mul_negOnePow_cases' hσ 0) (by simpa using hmatch)
      let t' : Fin ((m' + 1) + 1) → ℝ := Fin.cons tStar (t ∘ Fin.castSucc)
      refine ⟨t', -σ, 0, ?_, ?_, by simp [t'], ?_, hneg_σ, fun k ↦ ?_,
        by simp only [t', Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, ← hsStar_opp, hsStar_mul]⟩
      · refine Fin.strictMono_iff_lt_succ.mpr fun k ↦ ?_
        rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
        · simpa [t'] using hlt0
        · simpa [t'] using ht_mono k'.castSucc_lt_succ
      · intro k; rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
        · simpa [t'] using htStar
        · simpa [t'] using ht k'.castSucc
      · refine card_inter_image_of_erase' ht_mono htStar_not 0 (Fin.last (m' + 1)) (by simp [t'])
          (fun i hi ↦ ?_) (fun j hj ↦ ?_)
        · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
          · exact absurd rfl hi
          · exact ⟨i'.castSucc, (Fin.castSucc_lt_last i').ne, rfl⟩
        · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
          · exact ⟨j'.succ, rfl⟩
          · exact absurd rfl hj
      · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
        · simpa [t', ← hsStar_opp, hsStar_mul] using hgt_star.le
        · simp only [t', Fin.cons_succ, Function.comp_apply, Fin.val_succ, pow_succ]
          rw [show -σ * ((-1 : ℝ) ^ (k' : ℕ) * -1) * g (t k'.castSucc) =
            σ * (-1) ^ (k'.castSucc : ℕ) * g (t k'.castSucc) by rw [Fin.val_castSucc]; ring,
            hg_nodes k'.castSucc]
  · by_cases hgt_last : t (Fin.last (m' + 1)) < tStar
    · by_cases hmatch : sStar = σ * (-1) ^ ((Fin.last (m' + 1)) : ℕ)
      · exact hex_update (Fin.last (m' + 1)) (fun i hi ↦ (ht_mono hi).trans hgt_last)
          (fun i hi ↦ absurd hi (not_lt_of_ge (Fin.le_last i))) hmatch
      · have hsStar_opp : sStar = -σ * (-1) ^ (m' + 1) := by
          linarith [opp_of_sign_ne' hsStar (sign_mul_negOnePow_cases' hσ (m' + 1))
            (by simpa using hmatch)]
        let t' : Fin ((m' + 1) + 1) → ℝ := Fin.snoc (t ∘ Fin.succ) tStar
        refine ⟨t', -σ, Fin.last (m' + 1), ?_, ?_, by simp [t'], ?_, hneg_σ, fun k ↦ ?_,
          by simp only [t', Fin.snoc_last, Fin.val_last, ← hsStar_opp, hsStar_mul]⟩
        · refine Fin.strictMono_iff_lt_succ.mpr fun k ↦ ?_
          rcases Fin.eq_castSucc_or_eq_last k with ⟨k', rfl⟩ | rfl
          · simp only [t', Fin.snoc_castSucc, Fin.succ_castSucc, Function.comp_apply]
            exact ht_mono (Fin.succ_lt_succ_iff.mpr k'.castSucc_lt_succ)
          · simp only [t', Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, Function.comp_apply]
            exact hgt_last
        · intro k; rcases Fin.eq_castSucc_or_eq_last k with ⟨k', rfl⟩ | rfl
          · simpa [t'] using ht k'.succ
          · simpa [t'] using htStar
        · refine card_inter_image_of_erase' ht_mono htStar_not (Fin.last (m' + 1)) 0 (by simp [t'])
            (fun i hi ↦ ?_) (fun j hj ↦ ?_)
          · rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
            · exact ⟨i'.succ, Fin.succ_ne_zero i', by simp [t']⟩
            · exact absurd rfl hi
          · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
            · exact absurd rfl hj
            · exact ⟨j'.castSucc, by simp [t']⟩
        · rcases Fin.eq_castSucc_or_eq_last k with ⟨k', rfl⟩ | rfl
          · simp only [t', Fin.snoc_castSucc, Function.comp_apply, Fin.val_castSucc]
            rw [show -σ * (-1 : ℝ) ^ (k' : ℕ) * g (t k'.succ) =
              σ * (-1) ^ (k'.succ : ℕ) * g (t k'.succ) by rw [Fin.val_succ, pow_succ]; ring,
              hg_nodes k'.succ]
          · simpa [t', ← hsStar_opp, hsStar_mul] using hgt_star.le
    · have hgt0 : t 0 < tStar := lt_of_le_of_ne (le_of_not_gt hlt0) (htStar_not 0).symm
      have hlt_last : tStar < t (Fin.last (m' + 1)) :=
        lt_of_le_of_ne (le_of_not_gt hgt_last) (htStar_not _)
      obtain ⟨j, hj_left, hj_right⟩ := exists_gap_index_of_between' htStar_not hgt0 hlt_last
      by_cases hmatch : sStar = σ * (-1) ^ (j.castSucc : ℕ)
      · exact hex_update j.castSucc (fun i hi ↦ (ht_mono hi).trans hj_left)
          (fun i hi ↦ hj_right.trans_le (ht_mono.monotone (Fin.castSucc_lt_iff_succ_le.mp hi)))
          hmatch
      · have hsStar_succ : sStar = σ * (-1) ^ (j.succ : ℕ) := by
          have hopp := opp_of_sign_ne' hsStar (sign_mul_negOnePow_cases' hσ j.castSucc) hmatch
          rw [Fin.val_succ, pow_succ, ← Fin.val_castSucc, hopp]; ring
        exact hex_update j.succ
          (fun i hi ↦ (ht_mono.monotone (Fin.le_castSucc_iff.mpr hi)).trans_lt hj_left)
          (fun i hi ↦ hj_right.trans (ht_mono hi)) hsStar_succ

/-- **Single-point odd Remez exchange strict monotonicity**: whenever `tStar ∈ Set.Icc a b` has
residual magnitude strictly above `|oddRemezLevel|`, replacing one node of `t` with `tStar`
yields a strictly increasing tuple `t'` with strictly larger `|oddRemezLevel|`. -/
theorem exists_oddRemezExchange_lt_abs {a b : ℝ} (ha : 0 < a) (f : C(Set.Icc a b, ℝ)) {d : ℕ}
    (hd : 1 ≤ d) {t : Fin ((d + 1) / 2 + 1) → ℝ} (ht_mono : StrictMono t)
    (ht : ∀ k, t k ∈ Set.Icc a b) {tStar : ℝ} (htStar : tStar ∈ Set.Icc a b)
    (hgt : |oddRemezLevel a b ha f d hd t ht_mono ht| <
      |f ⟨tStar, htStar⟩ - (oddRemezPolynomial a b ha f d hd t ht_mono ht).eval tStar|) :
    ∃ (t' : Fin ((d + 1) / 2 + 1) → ℝ) (ht'_mono : StrictMono t')
      (ht' : ∀ k, t' k ∈ Set.Icc a b),
      tStar ∈ Set.range t' ∧
      ((Finset.univ.image t') ∩ (Finset.univ.image t)).card = (d + 1) / 2 ∧
      |oddRemezLevel a b ha f d hd t ht_mono ht| <
        |oddRemezLevel a b ha f d hd t' ht'_mono ht'| := by
  classical
  let pR := oddRemezPolynomial a b ha f d hd t ht_mono ht
  let ηR := oddRemezLevel a b ha f d hd t ht_mono ht
  let g : ℝ → ℝ := fun x ↦ if hx : x ∈ Set.Icc a b then f ⟨x, hx⟩ - pR.eval x else 0
  have hg_mem : ∀ {x : ℝ} (hx : x ∈ Set.Icc a b), g x = f ⟨x, hx⟩ - pR.eval x := fun hx ↦
    dite_eq_left hx
  let σ : ℝ := if 0 ≤ ηR then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := sign_of_real_cases ηR
  have hg_nodes : ∀ k : Fin ((d + 1) / 2 + 1), σ * (-1) ^ (k : ℕ) * g (t k) = |ηR| := fun k ↦ by
    rw [hg_mem (ht k), show f ⟨t k, ht k⟩ - pR.eval (t k) = (-1) ^ (k : ℕ) * ηR from
      oddRemezSystem_spec a b ha f d hd t ht_mono ht k]
    calc σ * (-1) ^ (k : ℕ) * ((-1) ^ (k : ℕ) * ηR)
        = ((-1) ^ (k : ℕ) * (-1) ^ (k : ℕ)) * (σ * ηR) := by ring
      _ = |ηR| := by rw [negOnePow_mul_self, one_mul, sign_of_real_mul_self]
  have hgt_g : |ηR| < |g tStar| := by rwa [hg_mem htStar]
  obtain ⟨t', σ', k₀, ht'_mono, ht', ht'_k0, hcard, hσ', hge_all, heq_k0⟩ :=
    exists_singlePointExchange_nodes' (by omega) ht_mono ht htStar (abs_nonneg ηR) hσ
      hg_nodes hgt_g
  refine ⟨t', ht'_mono, ht', ⟨k₀, ht'_k0⟩, hcard, ?_⟩
  refine abs_oddRemezLevel_lt_of_multipoint_exchange ha f hd ht_mono ht ht'_mono ht' hσ' (k₀ := k₀)
    (fun k ↦ by rw [← hg_mem (ht' k)]; exact hge_all k) ?_
  rw [← hg_mem (ht' k₀), heq_k0]; exact hgt_g

/-- **Stopping criterion (Step 4 of Appendix A)**: if the residual `f - p_R` is bounded in
magnitude by `|η_R|` across `Set.Icc a b`, then `p_R = bestOddApproximant a b d f` and
`|η_R| = bestOddError a b d f`. -/
theorem oddRemezPolynomial_eq_bestOddApproximant_of_forall_le {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (f : C(Set.Icc a b, ℝ)) {d : ℕ} (hd : 1 ≤ d) {t : Fin ((d + 1) / 2 + 1) → ℝ}
    (ht_mono : StrictMono t) (ht : ∀ k, t k ∈ Set.Icc a b)
    (hbound : ∀ x : Set.Icc a b,
      |f x - (oddRemezPolynomial a b ha f d hd t ht_mono ht).eval x.1| ≤
        |oddRemezLevel a b ha f d hd t ht_mono ht|) :
    oddRemezPolynomial a b ha f d hd t ht_mono ht = bestOddApproximant a b d f ∧
      |oddRemezLevel a b ha f d hd t ht_mono ht| = bestOddError a b d f := by
  set pR := oddRemezPolynomial a b ha f d hd t ht_mono ht
  set ηR := oddRemezLevel a b ha f d hd t ht_mono ht
  have hpR_mem := oddRemezPolynomial_mem a b ha f d hd t ht_mono ht
  have hnorm_le : ‖f - pR.toContinuousMapOn (Set.Icc a b)‖ ≤ |ηR| := by
    refine (ContinuousMap.norm_le _ (abs_nonneg ηR)).mpr fun x ↦ ?_
    simpa only [ContinuousMap.sub_apply, Polynomial.toContinuousMapOn_apply,
      Polynomial.toContinuousMap_apply, Real.norm_eq_abs] using hbound x
  have hle_err := abs_oddRemezLevel_le_bestOddError a b ha f d hd t ht_mono ht
  have hnorm_eq : ‖f - pR.toContinuousMapOn (Set.Icc a b)‖ = bestOddError a b d f :=
    le_antisymm (hnorm_le.trans hle_err) (bestOddError_le_of_mem_oddDegreeLE f hpR_mem)
  exact ⟨bestOddApproximant_eq_of_norm_eq ha hab hpR_mem hnorm_eq,
    le_antisymm hle_err (hnorm_eq ▸ hnorm_le)⟩

/-- **Convergence / stopping biconditional (Appendix A)**: for `0 < a < b` and `1 ≤ d`, the odd
Remez pair `(p_R, η_R)` attains the minimax optimum `p_R = bestOddApproximant a b d f` with
`|η_R| = bestOddError a b d f` if and only if `|f(x) - p_R(x)| ≤ |η_R|` on `Set.Icc a b`. -/
theorem oddRemez_eq_bestOddApproximant_iff {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (f : C(Set.Icc a b, ℝ)) {d : ℕ} (hd : 1 ≤ d) {t : Fin ((d + 1) / 2 + 1) → ℝ}
    (ht_mono : StrictMono t) (ht : ∀ k, t k ∈ Set.Icc a b) :
    (oddRemezPolynomial a b ha f d hd t ht_mono ht = bestOddApproximant a b d f ∧
        |oddRemezLevel a b ha f d hd t ht_mono ht| = bestOddError a b d f) ↔
      ∀ x : Set.Icc a b,
        |f x - (oddRemezPolynomial a b ha f d hd t ht_mono ht).eval x.1| ≤
          |oddRemezLevel a b ha f d hd t ht_mono ht| := by
  refine ⟨fun ⟨heq, herr⟩ x ↦ ?_,
    fun h ↦ oddRemezPolynomial_eq_bestOddApproximant_of_forall_le ha hab f hd ht_mono ht h⟩
  have hcoe := ContinuousMap.norm_coe_le_norm
    (f - (oddRemezPolynomial a b ha f d hd t ht_mono ht).toContinuousMapOn (Set.Icc a b)) x
  rw [heq, norm_sub_bestOddApproximant, ← herr] at hcoe
  rw [heq]
  simpa only [ContinuousMap.sub_apply, Polynomial.toContinuousMapOn_apply,
    Polynomial.toContinuousMap_apply, Real.norm_eq_abs] using hcoe

/-- Concrete degree-`1` execution of Steps 1–3 of Algorithm 3 on `Set.Icc 1 3` from the
non-optimal nodes `t = ![1, 2]`: Step 1 yields `p_R = (2 / 3) • X` and `η_R = 1 / 3`, Step 2
(`exists_oddRemez_roots`) finds an interlacing root `z 0 ∈ (1, 2)`, and Step 3
(`exists_oddRemezMultipointStep`) constructs `y` interlacing `z` with strictly larger level
`1 / 3 < |oddRemezLevel 1 3 _ 1 1 _ y _ _|`. -/
theorem oddRemezMultipointStep_degOne_witness :
    let ha : (0 : ℝ) < 1 := by norm_num
    let f : C(Set.Icc (1 : ℝ) 3, ℝ) := 1
    let t : Fin ((1 + 1) / 2 + 1) → ℝ := ![1, 2]
    let ht_mono : StrictMono t := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [t] at hij ⊢
    let ht : ∀ k, t k ∈ Set.Icc (1 : ℝ) 3 := fun k ↦ by fin_cases k <;> simp [t]; norm_num
    oddRemezPolynomial 1 3 ha f 1 le_rfl t ht_mono ht = (2 / 3 : ℝ) • Polynomial.X ∧
      oddRemezLevel 1 3 ha f 1 le_rfl t ht_mono ht = 1 / 3 ∧
      ∃ (z : Fin 1 → ℝ) (y : Fin 2 → ℝ) (hy_mono : StrictMono y)
        (hy : ∀ k, y k ∈ Set.Icc (1 : ℝ) 3),
        1 < z 0 ∧ z 0 < 2 ∧ y 0 < z 0 ∧ z 0 < y 1 ∧
          (1 / 3 : ℝ) < |oddRemezLevel 1 3 ha f 1 le_rfl y hy_mono hy| := by
  dsimp only
  set ha : (0 : ℝ) < 1 := by norm_num
  let f : C(Set.Icc (1 : ℝ) 3, ℝ) := 1
  let t : Fin 2 → ℝ := ![1, 2]
  have ht_mono : StrictMono t := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [t] at hij ⊢
  have ht : ∀ k, t k ∈ Set.Icc (1 : ℝ) 3 := fun k ↦ by fin_cases k <;> simp [t]; norm_num
  let p₀ : ℝ[X] := (2 / 3 : ℝ) • Polynomial.X
  have hp₀ : p₀ ∈ oddDegreeLE 1 := mem_oddDegreeLE.mpr
    ⟨Polynomial.mem_degreeLE.mpr ((Polynomial.degree_smul_le _ _).trans Polynomial.degree_X_le),
      Polynomial.isOdd_X.smul _⟩
  have huniq := (existsUnique_oddRemezSystem ha f le_rfl ht_mono ht).choose_spec.2
    (⟨p₀, hp₀⟩, (1 / 3 : ℝ)) fun k ↦ by fin_cases k <;> simp [f, t, p₀] <;> norm_num
  have hpR : oddRemezPolynomial 1 3 ha f 1 le_rfl t ht_mono ht = p₀ := by
    rw [oddRemezPolynomial_def, ← huniq]
  have hηR : oddRemezLevel 1 3 ha f 1 le_rfl t ht_mono ht = 1 / 3 := by
    rw [oddRemezLevel_def, ← huniq]
  have hη_ne : oddRemezLevel 1 3 ha f 1 le_rfl t ht_mono ht ≠ 0 := by rw [hηR]; norm_num
  obtain ⟨z, hz, -, hz_inter, hz_root⟩ := exists_oddRemez_roots ha f le_rfl ht_mono ht hη_ne
  obtain ⟨y, hy_mono, hy, -, hy_inter, hu_max, -, -, hstrict⟩ :=
    exists_oddRemezMultipointStep ha f le_rfl ht_mono ht hη_ne hz hz_inter hz_root
  have hz0 := hz_inter 0
  have hy0 := hy_inter 0
  have hx3_mem : (3 : ℝ) ∈ oddRemezSubinterval 1 3 z 1 := by
    rw [oddRemezSubinterval_def]
    refine ⟨?_, ?_⟩
    · have hz2 : z 0 < 2 := by simpa [t] using hz0.2
      simpa only [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, Fin.cons_succ] using
        hz2.le.trans (by norm_num)
    · rw [show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  have hmax1 := hu_max 1 ⟨3, by norm_num⟩ hx3_mem
  have hgt1 : |oddRemezLevel 1 3 ha f 1 le_rfl t ht_mono ht| <
      (if 0 ≤ oddRemezLevel 1 3 ha f 1 le_rfl t ht_mono ht then (1 : ℝ) else -1) *
        (-1) ^ ((1 : Fin 2) : ℕ) *
        (f ⟨y 1, hy 1⟩ -
          (oddRemezPolynomial 1 3 ha f 1 le_rfl t ht_mono ht).eval (y 1)) := by
    refine lt_of_lt_of_le ?_ hmax1
    rw [hηR, hpR]
    simp [f, p₀]
    norm_num
  refine ⟨hpR, hηR, z, y, hy_mono, hy, by simpa [t] using hz0.1, by simpa [t] using hz0.2,
    hy0.1, hy0.2, ?_⟩
  have hlt := hstrict ⟨1, hgt1⟩
  rwa [hηR, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] at hlt

end RemezExchange

end Papers.arxiv_2507_09165
