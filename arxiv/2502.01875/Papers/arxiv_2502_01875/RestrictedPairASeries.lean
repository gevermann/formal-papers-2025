module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Mohamed El Bachraoui,
   "On a formula of the $q$-series $_{2k+4}\phi_{2k+3}$ and its applications", arXiv:2502.01875
   (v1), https://arxiv.org/abs/2502.01875. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01875.RestrictedPairA
public import Papers.arxiv_2502_01875.SingleSums

import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Generating Functions for $A'(n)$ and $A''(n)$ and Infinite-Product Evaluations

Analytic ($\lVert q \rVert < 1$) generating-function identities `\eqref{gen A'}` and
`\eqref{gen A''}` for the signed overpartition-pair counts $A'(n)$ and $A''(n)$, together with
their infinite-product evaluations via `\label{thm A'-1}` (`\eqref{A'-id}` and `\eqref{A''-id}`),
from George E. Andrews and Mohamed El Bachraoui, *On a formula of the $q$-series
${}_{2k+4}\phi_{2k+3}$ and its applications* (`main.tex`,
arXiv:2502.01875v1, lines 207--226).

## Main declarations

* Generating function for $A'(n)$ (`\eqref{gen A'}`):
  `Papers.arxiv_2502_01875.summable_norm_countA'`,
  `Papers.arxiv_2502_01875.hasSum_countA'`,
  `Papers.arxiv_2502_01875.tsum_countA'`,
  `Papers.arxiv_2502_01875.hasSum_countA'_eq_prod`, and
  `Papers.arxiv_2502_01875.tsum_countA'_eq_prod`.
* Generating function for $A''(n)$ (`\eqref{gen A''}`):
  `Papers.arxiv_2502_01875.summable_norm_countA''`,
  `Papers.arxiv_2502_01875.hasSum_countA''`,
  `Papers.arxiv_2502_01875.tsum_countA''`,
  `Papers.arxiv_2502_01875.hasSum_countA''_eq_prod`, and
  `Papers.arxiv_2502_01875.tsum_countA''_eq_prod`.

## Source correspondence

* `main.tex`, Section 1:
  - `\eqref{gen A'}` (lines 212--215): `Papers.arxiv_2502_01875.hasSum_countA'`,
    `Papers.arxiv_2502_01875.tsum_countA'`.
  - `\eqref{gen A''}` (lines 222--225): `Papers.arxiv_2502_01875.hasSum_countA''`,
    `Papers.arxiv_2502_01875.tsum_countA''`.
  - Connection to `\label{thm A'-1}` (lines 254--255):
    `Papers.arxiv_2502_01875.hasSum_countA'_eq_prod`,
    `Papers.arxiv_2502_01875.tsum_countA'_eq_prod`,
    `Papers.arxiv_2502_01875.hasSum_countA''_eq_prod`,
    `Papers.arxiv_2502_01875.tsum_countA''_eq_prod`.

## Formalization Notes

None in this module (the product evaluation of `\eqref{gen A'}` uses the repaired infinite-product
form from `Papers.arxiv_2502_01875.tsum_thmA'_1_a`).
-/

public section

namespace Papers.arxiv_2502_01875

open TauCeti (qPochhammer qPochhammerInf qPochhammer_def)

/-! ### Private Fubini and finite-product generating-function helpers -/

section Helpers

private lemma hasSum_cauchy_antidiagonal {𝕜 : Type*} [NormedCommRing 𝕜] [CompleteSpace 𝕜]
    {f g : ℕ → 𝕜} {A B : 𝕜} (hf_n : Summable fun n ↦ ‖f n‖) (hf : HasSum f A)
    (hg_n : Summable fun n ↦ ‖g n‖) (hg : HasSum g B) :
    (Summable fun n ↦ ‖∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2‖) ∧
      HasSum (fun n ↦ ∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2) (A * B) :=
  ⟨summable_norm_sum_mul_antidiagonal_of_summable_norm hf_n hg_n,
    hf.tsum_eq ▸ hg.tsum_eq ▸ (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_n hg_n
      ▸ (summable_norm_sum_mul_antidiagonal_of_summable_norm hf_n hg_n).of_norm.hasSum)⟩

private lemma prod_one_add_le_exp_geom {q : ℂ} (hq : ‖q‖ < 1) {e : ℕ → ℕ}
    (he : ∀ k : ℕ, k ≤ e k) (N : ℕ) :
    (∏ k ∈ Finset.range N, (1 + ‖q‖ ^ e k)) ≤ Real.exp (1 / (1 - ‖q‖)) := by
  have hq0 := norm_nonneg q
  have hsub : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  refine ((Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k _ ↦ by
    simpa [add_comm] using Real.add_one_le_exp (‖q‖ ^ e k)).trans_eq
    (Real.exp_sum _ _).symm).trans (Real.exp_le_exp.mpr <| ((Finset.sum_le_sum fun k _ ↦
      pow_le_pow_of_le_one hq0 hq.le (he k)).trans_eq (by
      rw [geom_sum_eq hq.ne N, ← neg_div_neg_eq, neg_sub, neg_sub])).trans
      (by gcongr; linarith [pow_nonneg hq0 N]))

private noncomputable def mulThreeWeight (m : ℕ) (ε : ℂ) (k : ℕ) : ℂ :=
  ∑ V ∈ mulThreeBoundedFinset m k, ε ^ V.card

private lemma hasSum_mulThreeWeight (m : ℕ) {ε : ℂ} (q : ℂ) :
    (Summable fun k : ℕ ↦ ‖mulThreeWeight m ε k * q ^ k‖) ∧
      HasSum (fun k : ℕ ↦ mulThreeWeight m ε k * q ^ k) (qPochhammer (-ε * q ^ 3) (q ^ 3) m) := by
  let M : ℕ := 3 * ∑ j ∈ Finset.Icc 1 m, j + 1
  have hzero : ∀ k ∉ Finset.range M, mulThreeWeight m ε k * q ^ k = 0 := fun k hk ↦ by
    have hk_ge : M ≤ k := by simpa [Finset.mem_range] using hk
    suffices mulThreeBoundedFinset m k = ∅ by simp [mulThreeWeight, this]
    exact Finset.eq_empty_iff_forall_notMem.mpr fun V hV ↦ by
      have := Finset.sum_le_sum_of_subset (f := fun j : ℕ ↦ j)
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1)
      have := (Finset.mem_filter.mp hV).2; dsimp [M] at hk_ge; omega
  refine ⟨(hasSum_sum_of_ne_finset_zero (s := Finset.range M) fun k hk ↦ by
    rw [hzero k hk, norm_zero]).summable, (show (∑ k ∈ Finset.range M, mulThreeWeight m ε k *
    q ^ k) = qPochhammer (-ε * q ^ 3) (q ^ 3) m from ?_) ▸ hasSum_sum_of_ne_finset_zero hzero⟩
  have h1 : (∑ k ∈ Finset.range M, mulThreeWeight m ε k * q ^ k) =
      ∑ V ∈ (Finset.Icc 1 m).powerset, ε ^ V.card * q ^ (3 * ∑ j ∈ V, j) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.Icc 1 m).powerset) (t := Finset.range M)
      (g := fun V : Finset ℕ ↦ 3 * ∑ j ∈ V, j) fun V hV ↦ Finset.mem_range.mpr <| by
        have := Finset.sum_le_sum_of_subset (f := fun j : ℕ ↦ j) (Finset.mem_powerset.mp hV)
        dsimp [M]; omega]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mulThreeWeight, mulThreeBoundedFinset_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun V hV ↦ by rw [(Finset.mem_filter.mp hV).2]
  have h2 : (∑ V ∈ (Finset.Icc 1 m).powerset, ε ^ V.card * q ^ (3 * ∑ j ∈ V, j)) =
      ∏ j ∈ Finset.Icc 1 m, (1 + ε * (q ^ 3) ^ j) := by
    rw [Finset.prod_one_add]
    exact Finset.sum_congr rfl fun V _ ↦ by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum, ← pow_mul]
  rw [h1, h2, qPochhammer_def]
  symm
  exact Finset.prod_bij (fun k _ ↦ k + 1)
    (fun _ hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
    (fun _ _ _ _ h ↦ by omega) (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr
      (by have := Finset.mem_Icc.mp hj; omega), by have := Finset.mem_Icc.mp hj; omega⟩)
    fun k _ ↦ by rw [pow_succ']; ring

private noncomputable def pieceA (ε₁ ε₂ ε₃ ε₄ q : ℂ) (m k : ℕ) : ℂ :=
  q ^ (m + 1) * ∑ ab ∈ Finset.antidiagonal k,
    (∑ cd ∈ Finset.antidiagonal ab.1, (distinctWithMinWeight (m + 2) ε₁ cd.1 * q ^ cd.1) *
      (distinctWithMinWeight (m + 1) ε₂ cd.2 * q ^ cd.2)) *
    (∑ ef ∈ Finset.antidiagonal ab.2, (distinctWithMinWeight (m + 2) ε₃ ef.1 * q ^ ef.1) *
      (mulThreeWeight m ε₄ ef.2 * q ^ ef.2))

private noncomputable def prodRhsA (ε₁ ε₂ ε₃ ε₄ q : ℂ) (m : ℕ) : ℂ :=
  q ^ (m + 1) * qPochhammerInf (-ε₁ * q ^ (m + 2)) q * qPochhammerInf (-ε₂ * q ^ (m + 1)) q *
    qPochhammerInf (-ε₃ * q ^ (m + 2)) q * qPochhammer (-ε₄ * q ^ 3) (q ^ 3) m

private lemma hasSum_pieceA_fiber (ε₁ ε₂ ε₃ ε₄ q : ℂ) (h1 : ‖ε₁‖ ≤ 1) (h2 : ‖ε₂‖ ≤ 1)
    (h3 : ‖ε₃‖ ≤ 1) (hq : ‖q‖ < 1) (m : ℕ) :
    (Summable fun k ↦ ‖pieceA ε₁ ε₂ ε₃ ε₄ q m k‖) ∧
      HasSum (pieceA ε₁ ε₂ ε₃ ε₄ q m) (prodRhsA ε₁ ε₂ ε₃ ε₄ q m) := by
  obtain ⟨hn12, ha12⟩ := hasSum_cauchy_antidiagonal (summable_norm_distinctWithMin_weight
    (r := m + 2) (by omega) h1 hq) (hasSum_distinctWithMin_weight (r := m + 2) (by omega) h1 hq)
    (summable_norm_distinctWithMin_weight (r := m + 1) (by omega) h2 hq)
    (hasSum_distinctWithMin_weight (r := m + 1) (by omega) h2 hq)
  obtain ⟨hs4, hg4⟩ := hasSum_mulThreeWeight (ε := ε₄) m q
  obtain ⟨hn34, ha34⟩ := hasSum_cauchy_antidiagonal (summable_norm_distinctWithMin_weight
    (r := m + 2) (by omega) h3 hq) (hasSum_distinctWithMin_weight (r := m + 2) (by omega) h3 hq)
    hs4 hg4
  obtain ⟨hn, ha⟩ := hasSum_cauchy_antidiagonal hn12 ha12 hn34 ha34
  exact ⟨(hn.mul_left ‖q ^ (m + 1)‖).congr fun k ↦ by rw [pieceA, norm_mul],
    (show q ^ (m + 1) * (qPochhammerInf (-ε₁ * q ^ (m + 2)) q * qPochhammerInf (-ε₂ * q ^ (m + 1))
      q * (qPochhammerInf (-ε₃ * q ^ (m + 2)) q * qPochhammer (-ε₄ * q ^ 3) (q ^ 3) m)) =
      prodRhsA ε₁ ε₂ ε₃ ε₄ q m by dsimp [prodRhsA]; ring) ▸
      (ha.mul_left (q ^ (m + 1))).congr_fun fun _ ↦ rfl⟩

private lemma norm_antidiag_mul_le (f₁ f₂ : ℕ → ℂ) (g₁ g₂ : ℕ → ℝ) (n : ℕ)
    (h1 : ∀ k, ‖f₁ k‖ ≤ g₁ k) (h2 : ∀ k, ‖f₂ k‖ ≤ g₂ k) :
    ‖∑ kl ∈ Finset.antidiagonal n, f₁ kl.1 * f₂ kl.2‖ ≤
      ∑ kl ∈ Finset.antidiagonal n, g₁ kl.1 * g₂ kl.2 :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun kl _ ↦ (norm_mul _ _).trans_le
    (mul_le_mul (h1 kl.1) (h2 kl.2) (norm_nonneg _) ((norm_nonneg _).trans (h1 kl.1))))

private lemma norm_distinctWithMinWeight_mul_pow_le {r : ℕ} {ε q : ℂ} (hε : ‖ε‖ ≤ 1) (k : ℕ) :
    ‖distinctWithMinWeight r ε k * q ^ k‖ ≤ ((distinctsGe r k).card : ℝ) * ‖q‖ ^ k :=
  (norm_mul _ _).trans_le (mul_le_mul (norm_distinctWithMinWeight_le hε k) (norm_pow q k).le
    (norm_nonneg _) (Nat.cast_nonneg _))

private lemma summable_prod_pieceA (ε₁ ε₂ ε₃ ε₄ q : ℂ) (h1 : ‖ε₁‖ ≤ 1) (h2 : ‖ε₂‖ ≤ 1)
    (h3 : ‖ε₃‖ ≤ 1) (h4 : ‖ε₄‖ ≤ 1) (hq : ‖q‖ < 1) :
    Summable fun mk : ℕ × ℕ ↦ ‖pieceA ε₁ ε₂ ε₃ ε₄ q mk.1 mk.2‖ := by
  let C : ℕ → ℕ → ℝ := fun m k ↦ ‖q‖ ^ (m + 1) * ∑ ab ∈ Finset.antidiagonal k,
    (∑ cd ∈ Finset.antidiagonal ab.1, (((distinctsGe (m + 2) cd.1).card : ℝ) * ‖q‖ ^ cd.1) *
      (((distinctsGe (m + 1) cd.2).card : ℝ) * ‖q‖ ^ cd.2)) *
    (∑ ef ∈ Finset.antidiagonal ab.2, (((distinctsGe (m + 2) ef.1).card : ℝ) * ‖q‖ ^ ef.1) *
      (((mulThreeBoundedFinset m ef.2).card : ℝ) * ‖q‖ ^ ef.2))
  have hle_m3 : ∀ m k : ℕ, ‖mulThreeWeight m ε₄ k * q ^ k‖ ≤
      ((mulThreeBoundedFinset m k).card : ℝ) * ‖q‖ ^ k := fun m k ↦ by
    rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans <|
      (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ norm_pow ε₄ _ ▸
        pow_le_one₀ (norm_nonneg ε₄) h4).trans_eq (by simp)) (by positivity)
  have hle : ∀ mk : ℕ × ℕ, ‖pieceA ε₁ ε₂ ε₃ ε₄ q mk.1 mk.2‖ ≤ C mk.1 mk.2 := fun ⟨m, k⟩ ↦ by
    rw [pieceA, norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun ab _ ↦ (norm_mul _ _).trans_le <| mul_le_mul
        (norm_antidiag_mul_le _ _ _ _ ab.1 (norm_distinctWithMinWeight_mul_pow_le h1)
          (norm_distinctWithMinWeight_mul_pow_le h2)) (norm_antidiag_mul_le _ _ _ _ ab.2
          (norm_distinctWithMinWeight_mul_pow_le h3) (hle_m3 m)) (norm_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ by positivity))) (by positivity)
  have hC_sum_m : ∀ m : ℕ, Summable (C m) ∧
      (∑' k : ℕ, C m k) ≤ ‖q‖ ^ (m + 1) * Real.exp (1 / (1 - ‖q‖)) ^ 4 := fun m ↦ by
    have hs1 := summable_distinctsGe_norm (r := m + 2) (by omega) hq
    have hs2 := summable_distinctsGe_norm (r := m + 1) (by omega) hq
    have hre : HasSum (fun k : ℕ ↦ ((mulThreeBoundedFinset m k).card : ℝ) * ‖q‖ ^ k)
        (∏ k ∈ Finset.range m, (1 + ‖q‖ ^ (3 * (k + 1)))) := Complex.hasSum_ofReal.mp <| by
      convert (hasSum_mulThreeWeight (ε := 1) m (‖q‖ : ℂ)).2 using 1
      · ext k; simp [mulThreeWeight]
      · rw [qPochhammer_def]; push_cast; exact Finset.prod_congr rfl fun k _ ↦ by
          rw [neg_one_mul, neg_mul, sub_neg_eq_add, ← pow_succ', ← pow_mul]
    obtain ⟨hn12, ha12⟩ := hasSum_cauchy_antidiagonal hs1.norm hs1.hasSum hs2.norm hs2.hasSum
    obtain ⟨hn34, ha34⟩ :=
      hasSum_cauchy_antidiagonal hs1.norm hs1.hasSum hre.summable.norm hre.summable.hasSum
    have hCm : HasSum (C m) _ := ((hasSum_cauchy_antidiagonal hn12 ha12 hn34 ha34).2.mul_left
      _).congr_fun fun _ ↦ by dsimp [C]
    have b3 := hre.tsum_eq.symm ▸ prod_one_add_le_exp_geom hq (fun k ↦ by omega) m
    have b1 := Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity)
      (sum_range_distinctsGe_le_exp (r := m + 2) (by omega) hq)
    have b2 := Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity)
      (sum_range_distinctsGe_le_exp (r := m + 1) (by omega) hq)
    have hE := (Real.exp_pos (1 / (1 - ‖q‖))).le
    refine ⟨hCm.summable, hCm.tsum_eq.symm ▸ (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul b1
      b2 (by positivity) hE) (mul_le_mul b1 b3 (by positivity) hE) (by positivity) (mul_nonneg hE
      hE)) (pow_nonneg (norm_nonneg q) _)).trans_eq (by ring)⟩
  have nn : ∀ r k : ℕ, 0 ≤ ((distinctsGe r k).card : ℝ) * ‖q‖ ^ k := fun r k ↦
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (norm_nonneg q) k)
  have hC_ge : ∀ m k : ℕ, 0 ≤ C m k := fun m k ↦ mul_nonneg (pow_nonneg (norm_nonneg q) _)
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (nn _ _) (nn _ _)) (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (nn _ _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (norm_nonneg q) _))))
  have hC_outer : Summable fun m : ℕ ↦ ∑' k : ℕ, C m k :=
    Summable.of_nonneg_of_le (fun m ↦ tsum_nonneg (hC_ge m)) (fun m ↦ (hC_sum_m m).2)
      ((((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖q‖).mul_right
        (Real.exp (1 / (1 - ‖q‖)) ^ 4)).congr fun m ↦ by rw [pow_succ']; ring)
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
    ((summable_prod_of_nonneg fun mk ↦ hC_ge mk.1 mk.2).mpr ⟨fun m ↦ (hC_sum_m m).1, hC_outer⟩)

private def sigmaFinEquivProd : (Σ N : ℕ, Fin (N + 1)) ≃ ℕ × ℕ where
  toFun p := (p.2.1, p.1 - p.2.1)
  invFun q := ⟨q.1 + q.2, ⟨q.1, Nat.lt_succ_of_le (Nat.le_add_right q.1 q.2)⟩⟩
  left_inv p := by
    obtain ⟨N, ⟨m, hm⟩⟩ := p
    exact Sigma.ext (by dsimp; omega) ((Fin.heq_ext_iff (by dsimp; omega)).mpr rfl)
  right_inv q := by obtain ⟨m, k⟩ := q; exact Prod.ext rfl (by dsimp; omega)

private noncomputable def weightA (ε₁ ε₂ ε₃ ε₄ : ℂ) (n : ℕ) : ℂ :=
  ∑ x ∈ pairsA n, ε₁ ^ (x.2.1.2.card - 1) * ε₂ ^ (x.2.1.1.parts - x.2.1.2.val).card *
    ε₃ ^ x.2.2.2.card * ε₄ ^ (x.2.2.1.parts - x.2.2.2.val).card

private lemma weightA_succ_eq_sum_pieceA (ε₁ ε₂ ε₃ ε₄ q : ℂ) (N : ℕ) :
    weightA ε₁ ε₂ ε₃ ε₄ (N + 1) * q ^ (N + 1) =
      ∑ m ∈ Finset.range (N + 1), pieceA ε₁ ε₂ ε₃ ε₄ q m (N - m) := by
  rw [weightA, sum_pairsA_succ_weight (R := ℂ), Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  rw [pieceA, show q ^ (N + 1) = q ^ (m + 1) * q ^ (N - m) from by rw [← pow_add]; congr 1; omega,
    ← mul_assoc, mul_comm _ (q ^ (m + 1)), mul_assoc, Finset.sum_mul]; congr 1
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  symm; rw [← Finset.mem_antidiagonal.mp hab, pow_add, ← mul_mul_mul_comm]; congr 1
  · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun cd hcd ↦ by
      rw [← distinctWithMinWeight_eq_sum_finset (by omega), ← distinctWithMinWeight_eq_sum_finset
        (by omega), ← Finset.mem_antidiagonal.mp hcd, pow_add]; ring
  · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun ef hef ↦ by
      rw [← distinctWithMinWeight_eq_sum_finset (by omega), ← mulThreeWeight,
        ← Finset.mem_antidiagonal.mp hef, pow_add]; ring

private lemma hasSum_weightA (ε₁ ε₂ ε₃ ε₄ q : ℂ) (h1 : ‖ε₁‖ ≤ 1) (h2 : ‖ε₂‖ ≤ 1)
    (h3 : ‖ε₃‖ ≤ 1) (h4 : ‖ε₄‖ ≤ 1) (hq : ‖q‖ < 1) :
    (Summable fun N : ℕ ↦ ‖weightA ε₁ ε₂ ε₃ ε₄ (N + 1) * q ^ (N + 1)‖) ∧
      HasSum (fun N : ℕ ↦ weightA ε₁ ε₂ ε₃ ε₄ (N + 1) * q ^ (N + 1))
        (∑' m : ℕ, prodRhsA ε₁ ε₂ ε₃ ε₄ q m) := by
  have hprod := summable_prod_pieceA ε₁ ε₂ ε₃ ε₄ q h1 h2 h3 h4 hq
  have hp := hprod.of_norm.hasSum
  have hsig : HasSum (fun p : Σ N : ℕ, Fin (N + 1) ↦ pieceA ε₁ ε₂ ε₃ ε₄ q p.2.1 (p.1 - p.2.1))
      (∑' m : ℕ, prodRhsA ε₁ ε₂ ε₃ ε₄ q m) :=
    (hp.prod_fiberwise fun m ↦ (hasSum_pieceA_fiber ε₁ ε₂ ε₃ ε₄ q h1 h2 h3 hq m).2).tsum_eq ▸
      (sigmaFinEquivProd.hasSum_iff.mpr hp).congr_fun fun _ ↦ rfl
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun N ↦
    (by rw [weightA_succ_eq_sum_pieceA, ← Fin.sum_univ_eq_sum_range]; exact norm_sum_le _ _ :
      _ ≤ ∑ m : Fin (N + 1), ‖pieceA ε₁ ε₂ ε₃ ε₄ q m.1 (N - m.1)‖).trans_eq
      (tsum_fintype _).symm) ((sigmaFinEquivProd.summable_iff.mpr hprod).sigma' fun _ ↦
      (hasSum_fintype _).summable), (hsig.sigma fun N ↦ hasSum_fintype _).congr_fun fun N ↦ by
      rw [weightA_succ_eq_sum_pieceA, ← Fin.sum_univ_eq_sum_range]⟩

private lemma weightA_countA' (n : ℕ) : weightA 1 (-1) 1 (-1) n = (countA' n : ℂ) := by
  rw [weightA, countA'_eq_sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [nonOverlinedCard_def, one_pow, one_mul, mul_one, ← pow_add]; push_cast; rfl

private lemma weightA_countA'' (n : ℕ) : weightA (-1) (-1) (-1) (-1) n = (countA'' n : ℂ) := by
  rw [weightA, countA''_eq_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [← pow_add, ← pow_add, ← pow_add, Int.cast_neg, Int.cast_pow, Int.cast_neg, Int.cast_one,
    ← mul_neg_one_pairA (mem_pairsA.mp hx), pow_succ]
  ring

end Helpers

/-! ### Generating Functions `\eqref{gen A'}`, `\eqref{gen A''}`, and Product Evaluations -/

section GeneratingSeriesA

/-- Absolute summability of `(countA' (n + 1) : ℂ) * q ^ (n + 1)` for `‖q‖ < 1`. -/
theorem summable_norm_countA' {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(countA' (n + 1) : ℂ) * q ^ (n + 1)‖ := by
  simpa only [weightA_countA'] using
    (hasSum_weightA 1 (-1) 1 (-1) q (by simp) (by simp) (by simp) (by simp) hq).1

/-- Analytic generating function (`HasSum` form) `\eqref{gen A'}` (`main.tex:214`) for `A'(n)`. -/
theorem hasSum_countA' {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (countA' (n + 1) : ℂ) * q ^ (n + 1))
      (∑' m : ℕ, q ^ (m + 1) * qPochhammerInf (q ^ (m + 1)) q *
        qPochhammerInf (-q ^ (m + 2)) q ^ 2 * qPochhammer (q ^ 3) (q ^ 3) m) := by
  have h := (hasSum_weightA 1 (-1) 1 (-1) q (by simp) (by simp) (by simp) (by simp) hq).2
  simp only [weightA_countA', prodRhsA, neg_one_mul, neg_neg, one_mul] at h
  convert h using 1
  exact tsum_congr fun m ↦ by ring

/-- Analytic generating function (`tsum` form) `\eqref{gen A'}` for `A'(n)`. -/
theorem tsum_countA' {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (countA' (n + 1) : ℂ) * q ^ (n + 1)) =
      ∑' m : ℕ, q ^ (m + 1) * qPochhammerInf (q ^ (m + 1)) q *
        qPochhammerInf (-q ^ (m + 2)) q ^ 2 * qPochhammer (q ^ 3) (q ^ 3) m :=
  (hasSum_countA' hq).tsum_eq

/-- Absolute summability of `(countA'' (n + 1) : ℂ) * q ^ (n + 1)` for `‖q‖ < 1`. -/
theorem summable_norm_countA'' {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(countA'' (n + 1) : ℂ) * q ^ (n + 1)‖ := by
  simpa only [weightA_countA''] using
    (hasSum_weightA (-1) (-1) (-1) (-1) q (by simp) (by simp) (by simp) (by simp) hq).1

/-- Analytic generating function (`HasSum` form) `\eqref{gen A''}` (`main.tex:224`)
for `A''(n)`. -/
theorem hasSum_countA'' {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (countA'' (n + 1) : ℂ) * q ^ (n + 1))
      (∑' m : ℕ, q ^ (m + 1) * qPochhammerInf (q ^ (m + 1)) q *
        qPochhammerInf (q ^ (m + 2)) q ^ 2 * qPochhammer (q ^ 3) (q ^ 3) m) := by
  have h := (hasSum_weightA (-1) (-1) (-1) (-1) q (by simp) (by simp) (by simp) (by simp) hq).2
  simp only [weightA_countA'', prodRhsA, neg_neg, one_mul] at h
  convert h using 1
  exact tsum_congr fun m ↦ by ring

/-- Analytic generating function (`tsum` form) `\eqref{gen A''}` for `A''(n)`. -/
theorem tsum_countA'' {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (countA'' (n + 1) : ℂ) * q ^ (n + 1)) =
      ∑' m : ℕ, q ^ (m + 1) * qPochhammerInf (q ^ (m + 1)) q *
        qPochhammerInf (q ^ (m + 2)) q ^ 2 * qPochhammer (q ^ 3) (q ^ 3) m :=
  (hasSum_countA'' hq).tsum_eq

/-- Infinite-product evaluation (`HasSum` form) of $\sum_{n=1}^\infty A'(n) q^n$ via
`\label{thm A'-1}` (`\eqref{A'-id}`). -/
theorem hasSum_countA'_eq_prod {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (countA' (n + 1) : ℂ) * q ^ (n + 1))
      (qPochhammerInf (q ^ 2) (q ^ 2) / qPochhammerInf q (q ^ 2) -
        qPochhammerInf (q ^ 3) (q ^ 3)) :=
  tsum_thmA'_1_a hq ▸ hasSum_countA' hq

/-- Infinite-product evaluation (`tsum` form) of $\sum_{n=1}^\infty A'(n) q^n$. -/
theorem tsum_countA'_eq_prod {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (countA' (n + 1) : ℂ) * q ^ (n + 1)) = qPochhammerInf (q ^ 2) (q ^ 2) /
      qPochhammerInf q (q ^ 2) - qPochhammerInf (q ^ 3) (q ^ 3) :=
  (hasSum_countA'_eq_prod hq).tsum_eq

/-- Infinite-product evaluation (`HasSum` form) of $\sum_{n=1}^\infty A''(n) q^n$ via
`\label{thm A'-1}` (`\eqref{A''-id}`). -/
theorem hasSum_countA''_eq_prod {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (countA'' (n + 1) : ℂ) * q ^ (n + 1))
      ((1 / 3) * (qPochhammerInf (q ^ 3) (q ^ 3) - qPochhammerInf q q ^ 3)) :=
  tsum_thmA'_1_b hq ▸ hasSum_countA'' hq

/-- Infinite-product evaluation (`tsum` form) of $\sum_{n=1}^\infty A''(n) q^n$. -/
theorem tsum_countA''_eq_prod {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (countA'' (n + 1) : ℂ) * q ^ (n + 1)) =
      (1 / 3) * (qPochhammerInf (q ^ 3) (q ^ 3) - qPochhammerInf q q ^ 3) :=
  (hasSum_countA''_eq_prod hq).tsum_eq

end GeneratingSeriesA

end Papers.arxiv_2502_01875
