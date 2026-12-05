module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadar Tal, Oron Sabag, "Optimal Online
   Bookmaking for Any Number of Outcomes", arXiv:2506.16253 (v1),
   https://arxiv.org/abs/2506.16253v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16253.SymmetricPoly
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Characteristic Polynomials of Optimal Online Bookmaking

This module formalizes the multivariate and univariate characteristic polynomials governing optimal
online bookmaking and proves their algebraic, recurrence, differential, and positivity identities
under standard Lean axioms:

1. **Polynomial definitions and shift evaluations**: the multivariate denominator polynomial
   $\mathcal{D}_{H,K}(v)$, numerator polynomial $\mathcal{N}_{H,K}(v) = H \mathcal{D}_{H-1,K}(v)$,
   the univariate opportunistic polynomial $\mathcal{F}_{H,s}(x) = \sum_{m=0}^K c_{H,m}(s) x^{K-m}$,
   the univariate standard cost polynomial $\mathcal{P}_{T,K}(x)$, and the evaluation identities
   $\mathcal{F}_{H,s}(x) = \mathcal{D}_{H,K}(x \cdot \mathbf{1}_K - s)$ and
   $\mathcal{P}_{T,K}(x) = \mathcal{D}_{T,K}(x \cdot \mathbf{1}_K)$.
2. **Deletion recurrences and partial derivatives**: single-coordinate and subset-deletion
   recurrences for $\mathcal{D}_{H,K}$, $C^\infty$ smoothness (`contDiff_denomVal`), first and
   arbitrary $m$-fold mixed partial derivatives `mixedPartialDeriv` over any subset
   $\mathfrak{I} \in \binom{[K]}{m}$, and vanishing of repeated single-variable derivatives of order
   $m > 1$.
3. **Strict positivity above the root locus and reduced sum identities**: monotonicity and strict
   positivity $\mathcal{D}_{H,K}(u) > 0$ for $u \succ v$ when $\mathcal{D}_{H,K}(v) = 0$ and all
   proper reduced polynomials at $v$ are positive, together with first- and second-order reduced
   denominator and numerator sum identities.

## Main declarations

- `Papers.arxiv_2506_16253.denomVal`, `Papers.arxiv_2506_16253.numVal`,
  `Papers.arxiv_2506_16253.biasedDenomCoeff`, `Papers.arxiv_2506_16253.biasedDenomPoly`,
  `Papers.arxiv_2506_16253.optimalCostPoly`.
- `Papers.arxiv_2506_16253.eval_biasedDenomPoly_eq_denomVal`,
  `Papers.arxiv_2506_16253.eval_optimalCostPoly_eq_denomVal`,
  `Papers.arxiv_2506_16253.biasedDenomPoly_zero_eq_optimalCostPoly`.
- `Papers.arxiv_2506_16253.denomVal_recurrence`,
  `Papers.arxiv_2506_16253.denomVal_deleteSet_recurrence`,
  `Papers.arxiv_2506_16253.contDiff_denomVal`,
  `Papers.arxiv_2506_16253.partialDeriv_denomVal`,
  `Papers.arxiv_2506_16253.mixedPartialDeriv`,
  `Papers.arxiv_2506_16253.mixedPartialDeriv_denomVal`,
  `Papers.arxiv_2506_16253.iteratedDeriv_denomVal_eq_zero`.
- `Papers.arxiv_2506_16253.denomVal_pos_of_gt`,
  `Papers.arxiv_2506_16253.sum_denomVal_deleteAt`,
  `Papers.arxiv_2506_16253.sum_denomVal_deleteAt_eq_sub`,
  `Papers.arxiv_2506_16253.denomVal_succ_deleteAt_eq`,
  `Papers.arxiv_2506_16253.numVal_succ_deleteAt_eq`.

## Source correspondence

Source file: `main.tex` (arXiv:2506.16253v1)

- Section 3.
- Section 4.2.
- Appendix C.
- Appendix D.3, Appendix E.3.1, Appendix E.3.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_16253

open Finset Polynomial

/-! ### 1. Polynomial Definitions and Shift Evaluations -/

/-- The multivariate denominator polynomial
$\mathcal{D}_{H,K}(v) = \sum_{m=0}^K (-H)^{\overline{K-m}} \sigma_m(v)$. -/
noncomputable def denomVal (H K : ℕ) (v : Fin K → ℝ) : ℝ :=
  ∑ m ∈ range (K + 1), risingFactorial (-(H : ℝ)) (K - m) * esp m v

theorem denomVal_def (H K : ℕ) (v : Fin K → ℝ) :
    denomVal H K v = ∑ m ∈ range (K + 1), risingFactorial (-(H : ℝ)) (K - m) * esp m v := by rfl

@[simp]
theorem denomVal_zero_right (H : ℕ) (v : Fin 0 → ℝ) : denomVal H 0 v = 1 := by simp [denomVal]

/-- Equivalent falling-factorial expansion of $\mathcal{D}_{H,K}(v)$:
$\mathcal{D}_{H,K}(v) = \sum_{m=0}^K (-1)^m H^{\underline{m}} \sigma_{K-m}(v)$. -/
theorem denomVal_eq_sum_fallingFactorial (H K : ℕ) (v : Fin K → ℝ) :
    denomVal H K v =
      ∑ m ∈ range (K + 1), (-1 : ℝ) ^ m * fallingFactorial (H : ℝ) m * esp (K - m) v := by
  rw [denomVal_def, ← sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  refine sum_congr rfl fun m hm ↦ ?_
  have hle : m ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hm)
  rw [Nat.sub_sub_self hle, risingFactorial_neg_eq_neg_one_pow_mul_fallingFactorial]

/-- At horizon $H = 0$, $\mathcal{D}_{0,K}(v) = \sigma_K(v) = \prod_{k=1}^K v(k)$. -/
@[simp]
theorem denomVal_zero_left (K : ℕ) (v : Fin K → ℝ) : denomVal 0 K v = esp K v := by
  rw [denomVal_eq_sum_fallingFactorial, sum_range_succ' _ K]
  simp only [Nat.cast_zero, pow_zero, fallingFactorial_zero, mul_one, one_mul, Nat.sub_zero]
  have h0 : ∑ k ∈ range K,
      (-1 : ℝ) ^ (k + 1) * fallingFactorial (0 : ℝ) (k + 1) * esp (K - (k + 1)) v = 0 := by
    refine sum_eq_zero fun k _ ↦ ?_
    have hff : fallingFactorial (0 : ℝ) (k + 1) = 0 := by
      simpa using fallingFactorial_natCast_eq_zero_of_lt (Nat.succ_pos k)
    rw [hff, mul_zero, zero_mul]
  rw [h0, zero_add]

/-- The multivariate numerator polynomial
$\mathcal{N}_{H,K}(v) = H \cdot \mathcal{D}_{H-1,K}(v)$. -/
noncomputable def numVal (H K : ℕ) (v : Fin K → ℝ) : ℝ := (H : ℝ) * denomVal (H - 1) K v

theorem numVal_def (H K : ℕ) (v : Fin K → ℝ) :
    numVal H K v = (H : ℝ) * denomVal (H - 1) K v := by rfl

@[simp]
theorem numVal_succ (H K : ℕ) (v : Fin K → ℝ) :
    numVal (H + 1) K v = ((H + 1 : ℕ) : ℝ) * denomVal H K v := by rfl

/-- Coefficient $c_{H,m}(s) = (-1)^m \sum_{n=0}^m H^{\underline{m-n}} \binom{K-n}{m-n} \sigma_n(s)$
of $x^{K-m}$ in $\mathcal{F}_{H,s}(x)$. -/
noncomputable def biasedDenomCoeff (H : ℕ) {K : ℕ} (s : Fin K → ℝ) (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m *
    ∑ n ∈ range (m + 1),
      fallingFactorial (H : ℝ) (m - n) * ((K - n).choose (m - n) : ℝ) * esp n s

theorem biasedDenomCoeff_def (H : ℕ) {K : ℕ} (s : Fin K → ℝ) (m : ℕ) :
    biasedDenomCoeff H s m =
      (-1 : ℝ) ^ m *
        ∑ n ∈ range (m + 1),
          fallingFactorial (H : ℝ) (m - n) * ((K - n).choose (m - n) : ℝ) * esp n s := by rfl

/-- The univariate opportunistic bookmaking polynomial
$\mathcal{F}_{H,s}(x) = \sum_{m=0}^K c_{H,m}(s) x^{K-m}$. -/
noncomputable def biasedDenomPoly (H : ℕ) {K : ℕ} (s : Fin K → ℝ) : ℝ[X] :=
  ∑ m ∈ range (K + 1), C (biasedDenomCoeff H s m) * X ^ (K - m)

theorem biasedDenomPoly_def (H : ℕ) {K : ℕ} (s : Fin K → ℝ) :
    biasedDenomPoly H s = ∑ m ∈ range (K + 1), C (biasedDenomCoeff H s m) * X ^ (K - m) := by rfl

/-- `biasedDenomPoly H s` is monic of degree $K$. -/
theorem monic_biasedDenomPoly (H : ℕ) {K : ℕ} (s : Fin K → ℝ) :
    (biasedDenomPoly H s).Monic ∧ (biasedDenomPoly H s).natDegree = K := by
  have hcoeff : ∀ d, (biasedDenomPoly H s).coeff d =
      if d ≤ K then biasedDenomCoeff H s (K - d) else 0 := by
    intro d
    rw [biasedDenomPoly_def, finsetSum_coeff]
    simp_rw [coeff_C_mul, coeff_X_pow]
    split_ifs with hd
    · rw [sum_eq_single (K - d)]
      · simp [Nat.sub_sub_self hd]
      · intro m hm hne
        have hmK : m ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hm)
        have hd_ne : ¬ (d = K - m) := fun heq ↦ hne (by omega)
        simp [hd_ne]
      · intro hnot
        exact False.elim (hnot (mem_range.mpr (by omega)))
    · refine sum_eq_zero fun m _ ↦ ?_
      have hd_ne : ¬ (d = K - m) := by omega
      simp [hd_ne]
  have hc0 : biasedDenomCoeff H s 0 = 1 := by simp [biasedDenomCoeff_def]
  have hdeg_le : (biasedDenomPoly H s).natDegree ≤ K := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro d hd; have hnot : ¬ d ≤ K := by omega
    simp [hcoeff d, hnot]
  have hlead_K : (biasedDenomPoly H s).coeff K = 1 := by
    simp [hcoeff K, hc0]
  have hdeg_eq : (biasedDenomPoly H s).natDegree = K :=
    le_antisymm hdeg_le (le_natDegree_of_ne_zero (by rw [hlead_K]; exact one_ne_zero))
  exact ⟨by rw [Monic, leadingCoeff, hdeg_eq, hlead_K], hdeg_eq⟩

/-- The univariate optimal bookmaking cost polynomial
$\mathcal{P}_{T,K}(x) = \sum_{m=0}^K \binom{K}{m} (-T)^{\overline{K-m}} x^m$. -/
noncomputable def optimalCostPoly (T K : ℕ) : ℝ[X] :=
  ∑ m ∈ range (K + 1), C ((K.choose m : ℝ) * risingFactorial (-(T : ℝ)) (K - m)) * X ^ m

theorem optimalCostPoly_def (T K : ℕ) :
    optimalCostPoly T K =
      ∑ m ∈ range (K + 1),
        C ((K.choose m : ℝ) * risingFactorial (-(T : ℝ)) (K - m)) * X ^ m := by rfl

/-- **Evaluation identity for $\mathcal{F}_{H,s}$**:
$\mathcal{F}_{H,s}(x) = \mathcal{D}_{H,K}(x \cdot \mathbf{1}_K - s)$ for all $x \in \mathbb{R}$. -/
theorem eval_biasedDenomPoly_eq_denomVal (H : ℕ) {K : ℕ} (s : Fin K → ℝ) (x : ℝ) :
    (biasedDenomPoly H s).eval x = denomVal H K (constVec K x - s) := by
  rw [biasedDenomPoly_def, eval_finsetSum]
  simp_rw [eval_C_mul, eval_pow, eval_X, biasedDenomCoeff_def, mul_sum, sum_mul]
  rw [denomVal_eq_sum_fallingFactorial]
  simp_rw [esp_constVec_sub, mul_sum]
  symm; rw [sum_sigma', sum_sigma']
  refine sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp; simp only [mem_sigma, mem_range] at hp ⊢; omega
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
    dsimp at heq
    rw [Sigma.mk.injEq, heq_eq_eq] at heq ⊢
    omega
  · rintro ⟨m, n⟩ hp; simp only [mem_sigma, mem_range] at hp
    refine ⟨⟨m - n, n⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_range]; omega
    · rw [Sigma.mk.injEq, heq_eq_eq]; dsimp; omega
  · rintro ⟨a, b⟩ hp; simp only [mem_sigma, mem_range] at hp
    have hsub1 : a + b - b = a := Nat.add_sub_cancel a b
    have hsub2 : K - a - b = K - (a + b) := Nat.sub_sub K a b
    have hchoose : (K - b).choose (K - (a + b)) = (K - b).choose a := by
      have hle : a ≤ K - b := by omega
      have hdiff : K - b - a = K - (a + b) := by omega
      rw [← hdiff]; exact Nat.choose_symm hle
    rw [hsub1, hsub2, hchoose, pow_add (-1 : ℝ) a b]; ring

/-- **Evaluation identity for $\mathcal{P}_{T,K}$**:
$\mathcal{P}_{T,K}(x) = \mathcal{D}_{T,K}(x \cdot \mathbf{1}_K)$ for all $x \in \mathbb{R}$. -/
theorem eval_optimalCostPoly_eq_denomVal (T K : ℕ) (x : ℝ) :
    (optimalCostPoly T K).eval x = denomVal T K (constVec K x) := by
  rw [optimalCostPoly_def, eval_finsetSum, denomVal_def]
  refine sum_congr rfl fun m _ ↦ ?_
  simp only [eval_C_mul, eval_pow, eval_X, esp_constVec]; ring

/-- At zero state $s = \mathbf{0}_K$, the biased denominator polynomial
$\mathcal{F}_{T,\mathbf{0}_K}$ equals $\mathcal{P}_{T,K}$. -/
theorem biasedDenomPoly_zero_eq_optimalCostPoly (T K : ℕ) :
    biasedDenomPoly T (0 : Fin K → ℝ) = optimalCostPoly T K := by
  ext d
  rw [biasedDenomPoly_def, optimalCostPoly_def, ← sum_range_reflect]
  simp only [Nat.add_sub_cancel, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  refine sum_congr rfl fun m hm ↦ ?_
  have hle : m ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hm)
  rw [Nat.sub_sub_self hle]
  split_ifs with hd
  · rw [biasedDenomCoeff_def, sum_range_succ' _ (K - m), esp_zero, mul_one]
    simp only [Nat.sub_zero]
    have hzero : ∑ k ∈ range (K - m),
        fallingFactorial (T : ℝ) (K - m - (k + 1)) *
          ((K - (k + 1)).choose (K - m - (k + 1)) : ℝ) * esp (k + 1) (0 : Fin K → ℝ) = 0 := by
      refine sum_eq_zero fun k _ ↦ ?_
      have hesp0 : esp (k + 1) (0 : Fin K → ℝ) = 0 := by
        rw [esp_def]; refine sum_eq_zero fun I hI ↦ ?_
        have hne : I.Nonempty := card_pos.mp (by rw [(mem_powersetCard.mp hI).2]; omega)
        rcases hne with ⟨i, hi⟩; exact prod_eq_zero hi rfl
      rw [hesp0, mul_zero]
    rw [hzero, zero_add, risingFactorial_neg_eq_neg_one_pow_mul_fallingFactorial,
      Nat.choose_symm hle]
    ring
  · ring

/-! ### 2. Deletion Recurrences and Partial Derivatives -/

private noncomputable def denomValOn (H : ℕ) {K : ℕ} (S : Finset (Fin K)) (v : Fin K → ℝ) : ℝ :=
  ∑ m ∈ range (S.card + 1),
    (-1 : ℝ) ^ m * fallingFactorial (H : ℝ) m *
      (∑ I ∈ S.powersetCard (S.card - m), ∏ i ∈ I, v i)

private lemma denomVal_eq_denomValOn_univ (H K : ℕ) (v : Fin K → ℝ) :
    denomVal H K v = denomValOn H univ v := by
  simp [denomVal_eq_sum_fallingFactorial, denomValOn, esp_def]

private lemma denomVal_deleteAt_eq_denomValOn (H : ℕ) {K : ℕ} (v : Fin K → ℝ) (k : Fin K) :
    denomVal H (K - 1) (deleteAt v k) = denomValOn H (univ.erase k) v := by
  have hcard : (univ.erase k).card = K - 1 := by simp
  rw [denomVal_eq_sum_fallingFactorial, denomValOn, hcard]
  exact sum_congr rfl fun m _ ↦ by rw [esp_deleteAt]

private lemma denomVal_deleteSet_eq_denomValOn (H : ℕ) {K : ℕ} (v : Fin K → ℝ)
    (S : Finset (Fin K)) :
    denomVal H (K - S.card) (deleteSet v S) = denomValOn H (univ \ S) v := by
  have hcard : (univ \ S).card = K - S.card := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]
  rw [denomVal_eq_sum_fallingFactorial, denomValOn, hcard]
  exact sum_congr rfl fun m _ ↦ by rw [esp_deleteSet]

theorem denomVal_deleteSet_empty (H K : ℕ) (v : Fin K → ℝ) :
    denomVal H (K - (∅ : Finset (Fin K)).card) (deleteSet v ∅) = denomVal H K v := by
  rw [denomVal_deleteSet_eq_denomValOn, sdiff_empty, ← denomVal_eq_denomValOn_univ]

theorem denomVal_deleteSet_singleton (H : ℕ) {K : ℕ} (v : Fin K → ℝ) (k : Fin K) :
    denomVal H (K - ({k} : Finset (Fin K)).card) (deleteSet v {k}) =
      denomVal H (K - 1) (deleteAt v k) := by
  rw [denomVal_deleteSet_eq_denomValOn, denomVal_deleteAt_eq_denomValOn,
    sdiff_singleton_eq_erase]

private lemma denomValOn_recurrence {H K : ℕ} (hH : 1 ≤ H) (A : Finset (Fin K)) {k : Fin K}
    (hk : k ∈ A) (v : Fin K → ℝ) :
    denomValOn H A v =
      v k * denomValOn H (A.erase k) v - (H : ℝ) * denomValOn (H - 1) (A.erase k) v := by
  obtain ⟨N, hN⟩ : ∃ N, A.card = N + 1 :=
    Nat.exists_eq_add_of_le' (card_pos.mpr ⟨k, hk⟩)
  have hcard_erase : (A.erase k).card = N := by
    rw [card_erase_of_mem hk, hN, Nat.add_sub_cancel]
  rw [denomValOn, denomValOn, denomValOn, hN, hcard_erase]
  rw [sum_range_succ _ (N + 1), Nat.sub_self, powersetCard_zero, sum_singleton, prod_empty,
    mul_one]
  have hsplit : ∀ m ∈ range (N + 1),
      (-1 : ℝ) ^ m * fallingFactorial (H : ℝ) m *
        (∑ I ∈ A.powersetCard (N + 1 - m), ∏ i ∈ I, v i) =
      v k * ((-1 : ℝ) ^ m * fallingFactorial (H : ℝ) m *
        (∑ I ∈ (A.erase k).powersetCard (N - m), ∏ i ∈ I, v i)) +
      (-1 : ℝ) ^ m * fallingFactorial (H : ℝ) m *
        (∑ I ∈ (A.erase k).powersetCard (N - m + 1), ∏ i ∈ I, v i) := by
    intro m hm
    have hmN : m ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have hsub : N + 1 - m = (N - m) + 1 := by omega
    rw [hsub, sum_powersetCard_succ_erase A hk (N - m) v]; ring
  rw [sum_congr rfl hsplit, sum_add_distrib, ← mul_sum]
  have hempty : (A.erase k).powersetCard (N + 1) = ∅ :=
    powersetCard_eq_empty.mpr (by rw [hcard_erase]; exact Nat.lt_succ_self N)
  have hH_mul :
      (H : ℝ) * ∑ m ∈ range (N + 1),
        (-1 : ℝ) ^ m * fallingFactorial ((H - 1 : ℕ) : ℝ) m *
          (∑ I ∈ (A.erase k).powersetCard (N - m), ∏ i ∈ I, v i) =
      ∑ m ∈ range (N + 1),
        (-1 : ℝ) ^ m * fallingFactorial (H : ℝ) (m + 1) *
          (∑ I ∈ (A.erase k).powersetCard (N - m), ∏ i ∈ I, v i) := by
    rw [mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    have hH1 : ((H - 1 : ℕ) : ℝ) = (H : ℝ) - 1 := by rw [Nat.cast_sub hH, Nat.cast_one]
    rw [hH1, fallingFactorial_succ_eq_mul_sub_one (H : ℝ) m]; ring
  rw [hH_mul, sum_range_succ (fun m ↦ (-1 : ℝ) ^ m * fallingFactorial (H : ℝ) (m + 1) *
    (∑ I ∈ (A.erase k).powersetCard (N - m), ∏ i ∈ I, v i)) N,
    Nat.sub_self, powersetCard_zero, sum_singleton, prod_empty, mul_one]
  have htele :
      (∑ x ∈ range (N + 1),
        (-1 : ℝ) ^ x * fallingFactorial (H : ℝ) x *
          (∑ I ∈ (A.erase k).powersetCard (N - x + 1), ∏ i ∈ I, v i)) +
      (∑ x ∈ range N,
        (-1 : ℝ) ^ x * fallingFactorial (H : ℝ) (x + 1) *
          (∑ I ∈ (A.erase k).powersetCard (N - x), ∏ i ∈ I, v i)) = 0 := by
    rw [sum_range_succ' (fun x ↦ (-1 : ℝ) ^ x * fallingFactorial (H : ℝ) x *
      (∑ I ∈ (A.erase k).powersetCard (N - x + 1), ∏ i ∈ I, v i)) N,
      Nat.sub_zero, hempty, sum_empty, mul_zero, add_zero, ← sum_add_distrib]
    refine sum_eq_zero fun x hx ↦ ?_
    have hxN : x + 1 ≤ N := mem_range.mp hx
    have hsub : N - (x + 1) + 1 = N - x := by omega
    rw [hsub, pow_succ (-1 : ℝ) x]; ring
  rw [pow_succ (-1 : ℝ) N]
  linarith

/-- **Recurrence relation for $\mathcal{D}_{H,K}$**: for $1 \le H$ and $k \in [K]$,
$\mathcal{D}_{H,K}(v) = v(k) \mathcal{D}_{H,K-1}(v^{\setminus k}) -
H \mathcal{D}_{H-1,K-1}(v^{\setminus k})$. -/
theorem denomVal_recurrence {H K : ℕ} (hH : 1 ≤ H) (v : Fin K → ℝ) (k : Fin K) :
    denomVal H K v =
      v k * denomVal H (K - 1) (deleteAt v k) -
        (H : ℝ) * denomVal (H - 1) (K - 1) (deleteAt v k) := by
  rw [denomVal_eq_denomValOn_univ, denomVal_deleteAt_eq_denomValOn,
    denomVal_deleteAt_eq_denomValOn]
  exact denomValOn_recurrence hH univ (mem_univ k) v

/-- **Recurrence relation for $\mathcal{D}_{H,K}$ in terms of $\mathcal{N}_{H,K-1}$**: for
$1 \le H$ and $k \in [K]$,
$\mathcal{D}_{H,K}(v) = v(k) \mathcal{D}_{H,K-1}(v^{\setminus k}) -
\mathcal{N}_{H,K-1}(v^{\setminus k})$. -/
theorem denomVal_recurrence_numVal {H K : ℕ} (hH : 1 ≤ H) (v : Fin K → ℝ) (k : Fin K) :
    denomVal H K v =
      v k * denomVal H (K - 1) (deleteAt v k) - numVal H (K - 1) (deleteAt v k) := by
  rw [numVal_def]
  exact denomVal_recurrence hH v k

/-- **Subset-deletion recurrence relation for $\mathcal{D}_{H,K-|S|}(v^{\setminus S})$**: for
$1 \le H$, $S \subseteq [K]$, and $k \notin S$,
$\mathcal{D}_{H,K-|S|}(v^{\setminus S}) =
v(k) \mathcal{D}_{H,K-|S \cup \{k\}|}(v^{\setminus (S \cup \{k\})}) -
H \mathcal{D}_{H-1,K-|S \cup \{k\}|}(v^{\setminus (S \cup \{k\})})$. -/
theorem denomVal_deleteSet_recurrence {H K : ℕ} (hH : 1 ≤ H) (v : Fin K → ℝ)
    (S : Finset (Fin K)) {k : Fin K} (hk : k ∉ S) :
    denomVal H (K - S.card) (deleteSet v S) =
      v k * denomVal H (K - (insert k S).card) (deleteSet v (insert k S)) -
        (H : ℝ) * denomVal (H - 1) (K - (insert k S).card) (deleteSet v (insert k S)) := by
  simp only [denomVal_deleteSet_eq_denomValOn]
  have hk_mem : k ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ k, hk⟩
  have herase : (univ \ S).erase k = univ \ insert k S := by ext i; simp
  rw [← herase]; exact denomValOn_recurrence hH (univ \ S) hk_mem v

/-- **Smoothness of $\mathcal{D}_{H,K}$**: $\mathcal{D}_{H,K} : \mathbb{R}^K \to \mathbb{R}$ is
$C^\infty$ (`ContDiff ℝ ⊤`). -/
theorem contDiff_denomVal (H K : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (denomVal H K) := by
  rw [funext (denomVal_def H K)]
  exact ContDiff.sum fun m _ ↦ contDiff_const.mul (contDiff_esp m K)

/-- Coordinate affinity of $\mathcal{D}_{H,K}$ for arbitrary $H \in \mathbb{N}$:
$\mathcal{D}_{H,K}(v[k \mapsto t]) - \mathcal{D}_{H,K}(v) =
(t - v(k)) \mathcal{D}_{H,K-1}(v^{\setminus k})$. -/
theorem denomVal_update_sub (H : ℕ) {K : ℕ} (v : Fin K → ℝ) (k : Fin K) (t : ℝ) :
    denomVal H K (Function.update v k t) - denomVal H K v =
      (t - v k) * denomVal H (K - 1) (deleteAt v k) := by
  cases H with
  | zero =>
    rw [denomVal_zero_left, denomVal_zero_left, denomVal_zero_left]
    have hK : 1 ≤ K := Fin.pos k
    have h1 := esp_recurrence hK (Function.update v k t) k
    have h2 := esp_recurrence hK v k
    have hzero2 : esp K (deleteAt v k) = 0 := esp_of_gt (by omega) _
    rw [Function.update_self, deleteAt_update_self, hzero2, add_zero] at h1
    rw [hzero2, add_zero] at h2
    rw [h1, h2]; ring
  | succ m =>
    have hH : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    have h1 := denomVal_recurrence hH (Function.update v k t) k
    have h2 := denomVal_recurrence hH v k
    rw [Function.update_self, deleteAt_update_self] at h1
    rw [h1, h2]; ring

/-- Pointwise coordinate update formula for $\mathcal{D}_{H,K}$: for $1 \le H$,
$\mathcal{D}_{H,K}(v[k \mapsto t]) = t \mathcal{D}_{H,K-1}(v^{\setminus k}) -
H \mathcal{D}_{H-1,K-1}(v^{\setminus k})$. -/
theorem denomVal_update {H K : ℕ} (hH : 1 ≤ H) (v : Fin K → ℝ) (k : Fin K) (t : ℝ) :
    denomVal H K (Function.update v k t) =
      t * denomVal H (K - 1) (deleteAt v k) -
        (H : ℝ) * denomVal (H - 1) (K - 1) (deleteAt v k) := by
  simpa using denomVal_recurrence hH (Function.update v k t) k

/-- **First partial derivative of $\mathcal{D}_{H,K}$**: for $1 \le H$ and $k \in [K]$,
$\frac{\partial \mathcal{D}_{H,K}}{\partial v(k)}(v) = \mathcal{D}_{H,K-1}(v^{\setminus k})$. -/
theorem partialDeriv_denomVal {H K : ℕ} (hH : 1 ≤ H) (v : Fin K → ℝ) (k : Fin K) :
    deriv (fun t : ℝ ↦ denomVal H K (Function.update v k t)) (v k) =
      denomVal H (K - 1) (deleteAt v k) := by
  rw [funext (denomVal_update hH v k)]
  have hd : HasDerivAt
      (fun t : ℝ ↦ t * denomVal H (K - 1) (deleteAt v k) -
        (H : ℝ) * denomVal (H - 1) (K - 1) (deleteAt v k))
      (denomVal H (K - 1) (deleteAt v k)) (v k) := by
    simpa using ((hasDerivAt_id (v k)).mul_const (denomVal H (K - 1) (deleteAt v k))).sub_const
      ((H : ℝ) * denomVal (H - 1) (K - 1) (deleteAt v k))
  exact hd.deriv

/-- Single partial derivative of $\mathcal{D}_{H,K-|S|}(v^{\setminus S})$ with respect to
$v(k)$ for $k \notin S$. -/
theorem partialDeriv_denomVal_deleteSet {H K : ℕ} (hH : 1 ≤ H) (v : Fin K → ℝ)
    (S : Finset (Fin K)) {k : Fin K} (hk : k ∉ S) :
    deriv (fun t : ℝ ↦ denomVal H (K - S.card) (deleteSet (Function.update v k t) S)) (v k) =
      denomVal H (K - (insert k S).card) (deleteSet v (insert k S)) := by
  have hfun : (fun t : ℝ ↦ denomVal H (K - S.card) (deleteSet (Function.update v k t) S)) =
      fun t : ℝ ↦ t * denomVal H (K - (insert k S).card) (deleteSet v (insert k S)) -
        (H : ℝ) * denomVal (H - 1) (K - (insert k S).card) (deleteSet v (insert k S)) := by
    ext t
    rw [denomVal_deleteSet_recurrence hH (Function.update v k t) S hk, Function.update_self,
      deleteSet_update_of_mem v (mem_insert_self k S) t]
  rw [hfun]
  have hd : HasDerivAt
      (fun t : ℝ ↦ t * denomVal H (K - (insert k S).card) (deleteSet v (insert k S)) -
        (H : ℝ) * denomVal (H - 1) (K - (insert k S).card) (deleteSet v (insert k S)))
      (denomVal H (K - (insert k S).card) (deleteSet v (insert k S))) (v k) := by
    simpa using ((hasDerivAt_id (v k)).mul_const
      (denomVal H (K - (insert k S).card) (deleteSet v (insert k S)))).sub_const
      ((H : ℝ) * denomVal (H - 1) (K - (insert k S).card) (deleteSet v (insert k S)))
  exact hd.deriv

/-- Iterated mixed partial derivative operator $\frac{\partial^m F}{\partial v(i_1) \cdots
\partial v(i_m)}(v)$ along a list of coordinate indices `ks : List (Fin K)`. -/
@[expose] noncomputable def mixedPartialDeriv {K : ℕ} :
    List (Fin K) → ((Fin K → ℝ) → ℝ) → (Fin K → ℝ) → ℝ
  | [], F, v => F v
  | k :: ks, F, v => deriv (fun t : ℝ ↦ mixedPartialDeriv ks F (Function.update v k t)) (v k)

@[simp]
theorem mixedPartialDeriv_nil {K : ℕ} (F : (Fin K → ℝ) → ℝ) (v : Fin K → ℝ) :
    mixedPartialDeriv [] F v = F v := rfl

@[simp]
theorem mixedPartialDeriv_cons {K : ℕ} (k : Fin K) (ks : List (Fin K))
    (F : (Fin K → ℝ) → ℝ) (v : Fin K → ℝ) :
    mixedPartialDeriv (k :: ks) F v =
      deriv (fun t : ℝ ↦ mixedPartialDeriv ks F (Function.update v k t)) (v k) := rfl

/-- **$m$-th mixed partial derivative of $\mathcal{D}_{H,K}$**: for $1 \le H$ and any duplicate-free
list `ks` enumerating an index subset $\mathfrak{I} \subseteq [K]$ of cardinality $m$,
$\frac{\partial^m \mathcal{D}_{H,K}}{\partial^m v_{\mathfrak{I}}}(v) =
\mathcal{D}_{H,K-m}(v^{\setminus \mathfrak{I}})$. -/
theorem mixedPartialDeriv_denomVal {H K : ℕ} (hH : 1 ≤ H) {ks : List (Fin K)}
    (hnd : ks.Nodup) {I : Finset (Fin K)} (hI : ks.toFinset = I) (v : Fin K → ℝ) :
    mixedPartialDeriv ks (denomVal H K) v = denomVal H (K - I.card) (deleteSet v I) := by
  induction ks generalizing I v with
  | nil =>
    subst hI
    rw [List.toFinset_nil, mixedPartialDeriv_nil, denomVal_deleteSet_empty]
  | cons k ks ih =>
    rw [List.nodup_cons] at hnd
    have hk_not : k ∉ ks.toFinset := by simpa using hnd.1
    have hfun : (fun t : ℝ ↦ mixedPartialDeriv ks (denomVal H K) (Function.update v k t)) =
        fun t : ℝ ↦ denomVal H (K - ks.toFinset.card)
          (deleteSet (Function.update v k t) ks.toFinset) :=
      funext fun t ↦ ih hnd.2 rfl (Function.update v k t)
    subst hI
    rw [mixedPartialDeriv_cons, hfun, List.toFinset_cons]
    exact partialDeriv_denomVal_deleteSet hH v ks.toFinset hk_not

/-- **Vanishing of higher single-variable partial derivatives of $\mathcal{D}_{H,K}$**: for any
$m > 1$ and $k \in [K]$,
$\frac{\partial^m \mathcal{D}_{H,K}}{\partial v(k)^m}(v) = 0$. -/
theorem iteratedDeriv_denomVal_eq_zero {H K : ℕ} (v : Fin K → ℝ) (k : Fin K) {m : ℕ}
    (hm : 1 < m) :
    iteratedDeriv m (fun t : ℝ ↦ denomVal H K (Function.update v k t)) (v k) = 0 := by
  have h_affine : ∃ A B : ℝ, ∀ t : ℝ, denomVal H K (Function.update v k t) = t * A + B := by
    refine ⟨∑ j ∈ range K, risingFactorial (-(H : ℝ)) (K - (j + 1)) * esp j (deleteAt v k),
      risingFactorial (-(H : ℝ)) K +
        ∑ j ∈ range K, risingFactorial (-(H : ℝ)) (K - (j + 1)) * esp (j + 1) (deleteAt v k),
      fun t ↦ ?_⟩
    rw [denomVal_def, sum_range_succ' _ K, Nat.sub_zero, esp_zero, mul_one]
    have hstep : ∀ j ∈ range K,
        risingFactorial (-(H : ℝ)) (K - (j + 1)) * esp (j + 1) (Function.update v k t) =
          t * (risingFactorial (-(H : ℝ)) (K - (j + 1)) * esp j (deleteAt v k)) +
            risingFactorial (-(H : ℝ)) (K - (j + 1)) * esp (j + 1) (deleteAt v k) := by
      intro j _
      rw [esp_succ_recurrence j (Function.update v k t) k, Function.update_self,
        deleteAt_update_self]; ring
    rw [sum_congr rfl hstep, sum_add_distrib, ← mul_sum]; ring
  rcases h_affine with ⟨A, B, hAB⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have hd1 : deriv (fun t : ℝ ↦ t * A + B) = fun _ : ℝ ↦ A := by
    ext t
    have hd : HasDerivAt (fun s : ℝ ↦ s * A + B) A t := by
      simpa using ((hasDerivAt_id t).mul_const A).add_const B
    exact hd.deriv
  rw [funext hAB, Nat.add_succ, iteratedDeriv_succ', hd1]
  simp [iteratedDeriv_const]

/-! ### 3. Strict Positivity Above the Root Locus and Reduced Sum Identities -/

private lemma denomVal_deleteSet_mono_of_nonempty_pos {H K : ℕ} (hH : 1 ≤ H)
    {v : Fin K → ℝ}
    (hpos : ∀ (I : Finset (Fin K)), I.Nonempty → 0 < denomVal H (K - I.card) (deleteSet v I)) :
    ∀ (A : Finset (Fin K)) (w : Fin K → ℝ),
      v ≤ w → (∀ j ∉ A, w j = v j) → ∀ (S : Finset (Fin K)),
        denomVal H (K - S.card) (deleteSet v S) ≤ denomVal H (K - S.card) (deleteSet w S) := by
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro w _ hw_eq S
    have hweq : w = v := funext fun j ↦ hw_eq j (notMem_empty j)
    rw [hweq]
  | @insert k A hk ih =>
    intro w hvw hw_eq S
    let w' : Fin K → ℝ := Function.update w k (v k)
    have hvw' : v ≤ w' := fun j ↦ by
      by_cases hjk : j = k
      · subst hjk; simp [w']
      · simp [w', hjk, hvw j]
    have hw'_eq : ∀ j ∉ A, w' j = v j := fun j hjA ↦ by
      by_cases hjk : j = k
      · subst hjk; simp [w']
      · simp [w', hjk, hw_eq j (by simp [hjk, hjA])]
    by_cases hkS : k ∈ S
    · rw [(deleteSet_update_of_mem w hkS (v k)).symm]
      exact ih w' hvw' hw'_eq S
    · have hrec_w := denomVal_deleteSet_recurrence hH w S hkS
      have hrec_w' := denomVal_deleteSet_recurrence hH w' S hkS
      have hdel_ins : deleteSet w' (insert k S) = deleteSet w (insert k S) :=
        deleteSet_update_of_mem w (mem_insert_self k S) (v k)
      have hw'k : w' k = v k := Function.update_self k (v k) w
      rw [hw'k, hdel_ins] at hrec_w'
      have h1 := ih w' hvw' hw'_eq S
      have h2 := hpos (insert k S) (insert_nonempty k S)
      have h3 : denomVal H (K - (insert k S).card) (deleteSet v (insert k S)) ≤
          denomVal H (K - (insert k S).card) (deleteSet w (insert k S)) := by
        rw [← hdel_ins]; exact ih w' hvw' hw'_eq (insert k S)
      have hnonneg : 0 ≤ (w k - v k) *
          denomVal H (K - (insert k S).card) (deleteSet w (insert k S)) :=
        mul_nonneg (sub_nonneg.mpr (hvw k)) (le_trans h2.le h3)
      linarith

/-- **Strict positivity of $\mathcal{D}_{H,K}(u)$ under strict coordinate dominance**: if
$1 \le H$, $\mathcal{D}_{H,K}(v) = 0$, $\mathcal{D}_{H,K-|I|}(v^{\setminus I}) > 0$ for every
nonempty index subset $I \subseteq [K]$, and $v \prec u$, then $\mathcal{D}_{H,K}(u) > 0$. -/
theorem denomVal_pos_of_gt {H K : ℕ} (hH : 1 ≤ H) {v u : Fin K → ℝ}
    (hv0 : denomVal H K v = 0)
    (hpos : ∀ (I : Finset (Fin K)), I.Nonempty → 0 < denomVal H (K - I.card) (deleteSet v I))
    (huv : v < u) :
    0 < denomVal H K u := by
  obtain ⟨hvu_le, k, hvk_lt⟩ := Pi.lt_def.mp huv
  let w' : Fin K → ℝ := Function.update u k (v k)
  have hvw'_le : v ≤ w' := fun j ↦ by
    by_cases hjk : j = k
    · subst hjk; simp [w']
    · simp [w', hjk, hvu_le j]
  have hrec_u := denomVal_recurrence hH u k
  have hrec_w' := denomVal_recurrence hH w' k
  have hdel : deleteAt w' k = deleteAt u k := deleteAt_update_self u k (v k)
  have hw'k : w' k = v k := Function.update_self k (v k) u
  rw [hw'k, hdel] at hrec_w'
  have hw'_ge : 0 ≤ denomVal H K w' := by
    have h0 := denomVal_deleteSet_mono_of_nonempty_pos hH hpos univ w' hvw'_le
      (fun _ h ↦ (h (mem_univ _)).elim) ∅
    rw [denomVal_deleteSet_empty, denomVal_deleteSet_empty, hv0] at h0
    exact h0
  have hdel_pos : 0 < denomVal H (K - 1) (deleteAt u k) := by
    rw [← denomVal_deleteSet_singleton]
    have hmono := denomVal_deleteSet_mono_of_nonempty_pos hH hpos univ u hvu_le
      (fun _ h ↦ (h (mem_univ _)).elim) {k}
    exact lt_of_lt_of_le (hpos {k} (singleton_nonempty k)) hmono
  have hmul_pos : 0 < (u k - v k) * denomVal H (K - 1) (deleteAt u k) :=
    mul_pos (sub_pos.mpr hvk_lt) hdel_pos
  linarith

/-- **Sum of reduced denominator polynomials**:
$\sum_{k=1}^K \mathcal{D}_{H,K-1}(v^{\setminus k}) =
\mathcal{D}_{H,K}(v) - \mathcal{D}_{H+1,K}(v)$. -/
theorem sum_denomVal_deleteAt (H K : ℕ) (v : Fin K → ℝ) :
    ∑ k : Fin K, denomVal H (K - 1) (deleteAt v k) =
      denomVal H K v - denomVal (H + 1) K v := by
  cases K with
  | zero => simp
  | succ K =>
    simp_rw [denomVal_eq_sum_fallingFactorial, Nat.add_sub_cancel]
    rw [sum_comm]
    conv_rhs =>
      rw [sum_range_succ' _ (K + 1), sum_range_succ' _ (K + 1)]
      simp only [pow_zero, fallingFactorial_zero, mul_one, one_mul, Nat.sub_zero]
    have hsub :
        (∑ k ∈ range (K + 1),
          (-1 : ℝ) ^ (k + 1) * fallingFactorial (H : ℝ) (k + 1) * esp (K + 1 - (k + 1)) v +
            esp (K + 1) v) -
        (∑ k ∈ range (K + 1),
          (-1 : ℝ) ^ (k + 1) * fallingFactorial ((H + 1 : ℕ) : ℝ) (k + 1) *
            esp (K + 1 - (k + 1)) v + esp (K + 1) v) =
        ∑ m ∈ range (K + 1),
          (-1 : ℝ) ^ m * (fallingFactorial ((H + 1 : ℕ) : ℝ) (m + 1) -
            fallingFactorial (H : ℝ) (m + 1)) * esp (K - m) v := by
      rw [add_sub_add_right_eq_sub, ← sum_sub_distrib]
      refine sum_congr rfl fun m _ ↦ ?_
      rw [Nat.add_sub_add_right, pow_succ (-1 : ℝ) m]; ring
    rw [hsub]
    refine sum_congr rfl fun m hm ↦ ?_
    have hmK : m ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hm)
    rw [← mul_sum, sum_esp_deleteAt (by omega : K - m ≤ K + 1), ← Nat.cast_sub (by omega)]
    have hsub_K : K + 1 - (K - m) = m + 1 := by omega
    have hcast : ((H + 1 : ℕ) : ℝ) = (H : ℝ) + 1 := by push_cast; rfl
    rw [hsub_K, hcast, ← fallingFactorial_succ_add_mul (H : ℝ) m]; ring

/-- **Sum of reduced denominator polynomials at $H - 1$**: for $1 \le H$,
$\sum_{k=1}^K \mathcal{D}_{H-1,K-1}(v^{\setminus k}) =
\mathcal{D}_{H-1,K}(v) - \mathcal{D}_{H,K}(v)$. -/
theorem sum_denomVal_deleteAt_eq_sub {H K : ℕ} (hH : 1 ≤ H) (v : Fin K → ℝ) :
    ∑ k : Fin K, denomVal (H - 1) (K - 1) (deleteAt v k) =
      denomVal (H - 1) K v - denomVal H K v := by
  have h := sum_denomVal_deleteAt (H - 1) K v
  rwa [Nat.sub_add_cancel hH] at h

/-- **Sum of reduced denominator polynomials when $\mathcal{D}_{H,K}(v) = 0$**: for $1 \le H$, if
$\mathcal{D}_{H,K}(v) = 0$, then
$\sum_{k=1}^K \mathcal{D}_{H-1,K-1}(v^{\setminus k}) = \mathcal{D}_{H-1,K}(v)$. -/
theorem sum_denomVal_deleteAt_eq_of_denomVal_eq_zero {H K : ℕ} (hH : 1 ≤ H) {v : Fin K → ℝ}
    (hv : denomVal H K v = 0) :
    ∑ k : Fin K, denomVal (H - 1) (K - 1) (deleteAt v k) = denomVal (H - 1) K v := by
  rw [sum_denomVal_deleteAt_eq_sub hH, hv, sub_zero]

/-- **Second-order reduced denominator identity**:
$\mathcal{D}_{H,K-1}(v^{\setminus k}) -
\sum_{i \in [K] \setminus \{k\}} \mathcal{D}_{H,K-2}(v^{\setminus \{i,k\}}) =
\mathcal{D}_{H+1,K-1}(v^{\setminus k})$. -/
theorem denomVal_succ_deleteAt_eq {H K : ℕ} (v : Fin K → ℝ) (k : Fin K) :
    denomVal H (K - 1) (deleteAt v k) -
        ∑ i ∈ univ.erase k,
          denomVal H (K - ({i, k} : Finset (Fin K)).card) (deleteSet v {i, k}) =
      denomVal (H + 1) (K - 1) (deleteAt v k) := by
  cases K with
  | zero => exact k.elim0
  | succ K =>
    have hsum := sum_denomVal_deleteAt H K (deleteAt v k)
    have hbij :
        ∑ i ∈ (univ : Finset (Fin (K + 1))).erase k,
          denomVal H (K + 1 - ({i, k} : Finset (Fin (K + 1))).card) (deleteSet v {i, k}) =
        ∑ j : Fin K, denomVal H (K - 1) (deleteAt (deleteAt v k) j) := by
      rw [← map_univ_succAboveEmb k, sum_map]
      refine sum_congr rfl fun j _ ↦ ?_
      have hcard : ({k.succAbove j, k} : Finset (Fin (K + 1))).card = 2 :=
        card_pair (k.succAbove_ne j)
      have hsub : K + 1 - 2 = K - 1 := by omega
      simp only [Fin.succAboveEmb_apply, denomVal_eq_sum_fallingFactorial, hcard, hsub]
      exact sum_congr rfl fun m _ ↦ by rw [Fin.succAboveEmb_apply, ← esp_deleteAt_deleteAt]
    change denomVal H K (deleteAt v k) - _ = denomVal (H + 1) K (deleteAt v k)
    rw [hbij, hsum]; ring

/-- **Second-order reduced numerator identity**: for $1 \le H$,
$\mathcal{D}_{H,K-1}(v^{\setminus k}) + \mathcal{N}_{H,K-1}(v^{\setminus k}) -
\sum_{i \in [K] \setminus \{k\}} \mathcal{N}_{H,K-2}(v^{\setminus \{i,k\}}) =
\mathcal{N}_{H+1,K-1}(v^{\setminus k})$. -/
theorem numVal_succ_deleteAt_eq {H K : ℕ} (hH : 1 ≤ H) (v : Fin K → ℝ) (k : Fin K) :
    denomVal H (K - 1) (deleteAt v k) + numVal H (K - 1) (deleteAt v k) -
        ∑ i ∈ univ.erase k,
          numVal H (K - ({i, k} : Finset (Fin K)).card) (deleteSet v {i, k}) =
      numVal (H + 1) (K - 1) (deleteAt v k) := by
  have hD := denomVal_succ_deleteAt_eq (H := H - 1) v k
  rw [Nat.sub_add_cancel hH] at hD
  simp only [numVal_def, ← mul_sum, Nat.add_sub_cancel]
  have hsum :
      (H : ℝ) * ∑ i ∈ univ.erase k,
        denomVal (H - 1) (K - ({i, k} : Finset (Fin K)).card) (deleteSet v {i, k}) =
      (H : ℝ) * (denomVal (H - 1) (K - 1) (deleteAt v k) -
        denomVal H (K - 1) (deleteAt v k)) := by congr 1; linarith
  rw [hsum]; push_cast; ring

end Papers.arxiv_2506_16253
