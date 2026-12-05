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

public import PaperLib.Combinatorics.Enumerative.Stirling
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2506_16253.Defs

/-!
# Falling and Rising Factorials, Stirling Numbers, and Elementary Symmetric Polynomials

This module formalizes the factorial, Stirling, and elementary symmetric polynomial (ESP)
identities underlying optimal online bookmaking under standard Lean axioms:

1. **Falling and rising factorials and Stirling numbers**: real falling and rising factorials
   $x^{\underline{m}}$ and $x^{\overline{m}}$, recurrence and sign-reflection identities, unsigned
   and signed Stirling numbers of the first kind via `Nat.stirlingFirst` and
   `Nat.signedStirlingFirst`, and polynomial expansions.
2. **Elementary symmetric polynomials (ESPs) and partial ESPs (`PESP`)**: the degree-$m$ ESP
   $\sigma_m(s)$ (bridged to `MvPolynomial.esymm`), smoothness, generating function, single-index
   deletion recurrence, explicit $K = 3$ formulas, sum of reduced ESPs, shifted ESP expansion,
   positivity on $\mathbb{R}^K_{++}$, and correctness of the partial ESP (`PESP`) matrix recurrence.

## Main declarations

- `Papers.arxiv_2506_16253.fallingFactorial`, `Papers.arxiv_2506_16253.risingFactorial`,
  `Papers.arxiv_2506_16253.unsignedStirlingFirst`,
  `Papers.arxiv_2506_16253.signedStirlingFirst`,
  `Papers.arxiv_2506_16253.risingFactorial_eq_sum_unsignedStirlingFirst`,
  `Papers.arxiv_2506_16253.fallingFactorial_eq_sum_signedStirlingFirst`.
- `Papers.arxiv_2506_16253.esp`, `Papers.arxiv_2506_16253.esp_eq_aeval_esymm`,
  `Papers.arxiv_2506_16253.contDiff_esp`, `Papers.arxiv_2506_16253.esp_generating_function`,
  `Papers.arxiv_2506_16253.esp_recurrence`, `Papers.arxiv_2506_16253.esp_fin_three`,
  `Papers.arxiv_2506_16253.sum_esp_deleteAt`, `Papers.arxiv_2506_16253.esp_constVec_sub`,
  `Papers.arxiv_2506_16253.esp_pos`, `Papers.arxiv_2506_16253.partialEspCol`,
  `Papers.arxiv_2506_16253.partialEspMatrix`,
  `Papers.arxiv_2506_16253.partialEspCol_eq_esp_deleteAt`,
  `Papers.arxiv_2506_16253.partialEspMatrix_apply`.

## Source correspondence

Source file: `main.tex` (arXiv:2506.16253v1)

- Section 2.1 (`\label{sec:preliminaries}`, Example 1).
- Appendix A.3.
- Appendix A.4.
- Appendix D.4, Appendix E.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_16253

open Finset Polynomial

/-! ### 1. Falling and Rising Factorials and Stirling Numbers -/

/-- The falling factorial $x^{\underline{m}} = \prod_{i=0}^{m-1} (x - i)$. -/
noncomputable def fallingFactorial (x : ℝ) (m : ℕ) : ℝ := (descPochhammer ℝ m).eval x

theorem fallingFactorial_def (x : ℝ) (m : ℕ) :
    fallingFactorial x m = (descPochhammer ℝ m).eval x := by rfl

/-- The rising factorial $x^{\overline{m}} = \prod_{i=0}^{m-1} (x + i)$. -/
noncomputable def risingFactorial (x : ℝ) (m : ℕ) : ℝ := (ascPochhammer ℝ m).eval x

theorem risingFactorial_def (x : ℝ) (m : ℕ) :
    risingFactorial x m = (ascPochhammer ℝ m).eval x := by rfl

@[simp, grind =]
theorem fallingFactorial_zero (x : ℝ) : fallingFactorial x 0 = 1 := by simp [fallingFactorial]

@[simp, grind =]
theorem risingFactorial_zero (x : ℝ) : risingFactorial x 0 = 1 := by simp [risingFactorial]

@[simp]
theorem fallingFactorial_one (x : ℝ) : fallingFactorial x 1 = x := by simp [fallingFactorial]

@[simp]
theorem risingFactorial_one (x : ℝ) : risingFactorial x 1 = x := by simp [risingFactorial]

theorem fallingFactorial_succ (x : ℝ) (m : ℕ) :
    fallingFactorial x (m + 1) = fallingFactorial x m * (x - m) := by
  exact descPochhammer_succ_eval m x

theorem risingFactorial_succ (x : ℝ) (m : ℕ) :
    risingFactorial x (m + 1) = risingFactorial x m * (x + m) := by
  exact ascPochhammer_succ_eval m x

/-- Product representation $x^{\underline{m}} = \prod_{i=0}^{m-1} (x - i)$. -/
theorem fallingFactorial_eq_prod (x : ℝ) (m : ℕ) :
    fallingFactorial x m = ∏ i ∈ range m, (x - i) := by
  exact descPochhammer_eval_eq_prod_range m x

/-- Product representation $x^{\overline{m}} = \prod_{i=0}^{m-1} (x + i)$. -/
theorem risingFactorial_eq_prod (x : ℝ) (m : ℕ) :
    risingFactorial x m = ∏ i ∈ range m, (x + i) := by
  induction m with
  | zero => simp
  | succ m ih => rw [risingFactorial_succ, ih, prod_range_succ]

theorem fallingFactorial_natCast (T m : ℕ) :
    fallingFactorial (T : ℝ) m = (T.descFactorial m : ℝ) := by
  exact descPochhammer_eval_eq_descFactorial ℝ T m

theorem fallingFactorial_natCast_eq_zero_of_lt {T m : ℕ} (h : T < m) :
    fallingFactorial (T : ℝ) m = 0 := by
  rw [fallingFactorial_natCast, Nat.descFactorial_eq_zero_iff_lt.mpr h, Nat.cast_zero]

/-- **Falling factorial shift recurrence**:
$x^{\underline{m+1}} = x \cdot (x - 1)^{\underline{m}}$. -/
theorem fallingFactorial_succ_eq_mul_sub_one (x : ℝ) (m : ℕ) :
    fallingFactorial x (m + 1) = x * fallingFactorial (x - 1) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [fallingFactorial_succ, ih, fallingFactorial_succ]; push_cast; ring

/-- **Falling factorial difference recurrence** (successor form):
$x^{\underline{m+1}} + (m + 1) x^{\underline{m}} = (x + 1)^{\underline{m+1}}$. -/
theorem fallingFactorial_succ_add_mul (x : ℝ) (m : ℕ) :
    fallingFactorial x (m + 1) + ((m + 1 : ℕ) : ℝ) * fallingFactorial x m =
      fallingFactorial (x + 1) (m + 1) := by
  rw [fallingFactorial_succ, fallingFactorial_succ_eq_mul_sub_one (x + 1) m, add_sub_cancel_right]
  push_cast; ring

/-- **Falling factorial difference recurrence**: for all $m \in \mathbb{N}$ and $x \in \mathbb{R}$,
$x^{\underline{m}} + m x^{\underline{m-1}} = (x + 1)^{\underline{m}}$. -/
theorem fallingFactorial_add_mul_sub_one (x : ℝ) (m : ℕ) :
    fallingFactorial x m + (m : ℝ) * fallingFactorial x (m - 1) =
      fallingFactorial (x + 1) m := by
  cases m with
  | zero => simp
  | succ k => simpa using fallingFactorial_succ_add_mul x k

/-- **Falling-to-rising factorial sign reflection**:
$x^{\underline{m}} = (-1)^m (-x)^{\overline{m}}$. -/
theorem fallingFactorial_eq_neg_one_pow_mul_risingFactorial (x : ℝ) (m : ℕ) :
    fallingFactorial x m = (-1 : ℝ) ^ m * risingFactorial (-x) m := by
  rw [risingFactorial, ascPochhammer_eval_neg_eq_descPochhammer, ← fallingFactorial, ← mul_assoc,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- **Rising-to-falling factorial sign reflection**:
$(-x)^{\overline{m}} = (-1)^m x^{\underline{m}}$. -/
theorem risingFactorial_neg_eq_neg_one_pow_mul_fallingFactorial (x : ℝ) (m : ℕ) :
    risingFactorial (-x) m = (-1 : ℝ) ^ m * fallingFactorial x m := by
  exact ascPochhammer_eval_neg_eq_descPochhammer ℝ x m

/-- The unsigned Stirling number of the first kind $\genfrac{[}{]}{0pt}{}{n}{k}$, equal to
Mathlib's `Nat.stirlingFirst`. -/
abbrev unsignedStirlingFirst (n k : ℕ) : ℕ := Nat.stirlingFirst n k

theorem unsignedStirlingFirst_def (n k : ℕ) :
    unsignedStirlingFirst n k = Nat.stirlingFirst n k := rfl

/-- The signed Stirling number of the first kind
$\mathrm{s}(n, k) = (-1)^{n-k} \genfrac{[}{]}{0pt}{}{n}{k}$, equal to
`Nat.signedStirlingFirst` from `PaperLib.Combinatorics.Enumerative.Stirling`. -/
abbrev signedStirlingFirst (n k : ℕ) : ℤ := Nat.signedStirlingFirst n k

theorem signedStirlingFirst_def (n k : ℕ) :
    signedStirlingFirst n k = (-1 : ℤ) ^ (n - k) * (Nat.stirlingFirst n k : ℤ) :=
  Nat.signedStirlingFirst_def n k

theorem signedStirlingFirst_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    signedStirlingFirst n k = 0 := Nat.signedStirlingFirst_eq_zero_of_lt h

/-- **Polynomial expansion of the rising factorial**:
$x^{\overline{n}} = \sum_{k=0}^n \genfrac{[}{]}{0pt}{}{n}{k} x^k$. -/
theorem risingFactorial_eq_sum_unsignedStirlingFirst (x : ℝ) (n : ℕ) :
    risingFactorial x n = ∑ k ∈ range (n + 1), (unsignedStirlingFirst n k : ℝ) * x ^ k := by
  rw [risingFactorial_def, ascPochhammer_eq_sum_C_stirlingFirst ℝ n, eval_finsetSum]
  exact sum_congr rfl fun k _ ↦ by simp

/-- **Polynomial expansion of the falling factorial**:
$x^{\underline{n}} = \sum_{k=0}^n \mathrm{s}(n, k) x^k$. -/
theorem fallingFactorial_eq_sum_signedStirlingFirst (x : ℝ) (n : ℕ) :
    fallingFactorial x n = ∑ k ∈ range (n + 1), (signedStirlingFirst n k : ℝ) * x ^ k := by
  rw [fallingFactorial_def, descPochhammer_eq_sum_C_signedStirlingFirst ℝ n, eval_finsetSum]
  exact sum_congr rfl fun k _ ↦ by simp

/-! ### 2. Elementary Symmetric Polynomials and Partial ESPs -/

/-- The elementary symmetric polynomial (ESP) of degree $m$ over $s \in \mathbb{R}^K$:
$\sigma_m(s) = \sum_{\mathfrak{I} \in \binom{[K]}{m}} \prod_{k \in \mathfrak{I}} s(k)$. -/
def esp (m : ℕ) {K : ℕ} (s : Fin K → ℝ) : ℝ :=
  ∑ I ∈ (univ : Finset (Fin K)).powersetCard m, ∏ k ∈ I, s k

theorem esp_def (m : ℕ) {K : ℕ} (s : Fin K → ℝ) :
    esp m s = ∑ I ∈ (univ : Finset (Fin K)).powersetCard m, ∏ k ∈ I, s k := by rfl

/-- Canonical bridge identifying `esp m s` with evaluation of Mathlib's `MvPolynomial.esymm`. -/
theorem esp_eq_aeval_esymm (m : ℕ) {K : ℕ} (s : Fin K → ℝ) :
    esp m s = MvPolynomial.aeval s (MvPolynomial.esymm (Fin K) ℝ m) := by
  simp [esp, MvPolynomial.esymm]

@[simp, grind =]
theorem esp_zero {K : ℕ} (s : Fin K → ℝ) : esp 0 s = 1 := by simp [esp]

theorem esp_of_gt {m K : ℕ} (h : K < m) (s : Fin K → ℝ) : esp m s = 0 := by
  have hemp : (univ : Finset (Fin K)).powersetCard m = ∅ :=
    powersetCard_eq_empty.mpr (by simpa using h)
  simp [esp, hemp]

@[simp]
theorem esp_constVec (m K : ℕ) (x : ℝ) :
    esp m (constVec K x) = (K.choose m : ℝ) * x ^ m := by
  rw [esp]
  have hterm : ∀ I ∈ (univ : Finset (Fin K)).powersetCard m,
      ∏ k ∈ I, constVec K x k = x ^ m := by
    intro I hI; rw [mem_powersetCard] at hI; simp [hI.2]
  rw [sum_congr rfl hterm, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem esp_self {K : ℕ} (s : Fin K → ℝ) : esp K s = ∏ k : Fin K, s k := by
  have hpow : (univ : Finset (Fin K)).powersetCard K = {univ} := by
    simpa using powersetCard_self (univ : Finset (Fin K))
  simp [esp, hpow]

/-- Smoothness of the elementary symmetric polynomial $\sigma_m : \mathbb{R}^K \to \mathbb{R}$. -/
theorem contDiff_esp (m K : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (esp m (K := K)) := by
  unfold esp; fun_prop

lemma sum_powersetCard_map {α β : Type*} (m : ℕ)
    (A : Finset α) (e : α ↪ β) (x : β → ℝ) :
    ∑ I ∈ A.powersetCard m, ∏ i ∈ I, x (e i) =
      ∑ J ∈ (A.map e).powersetCard m, ∏ j ∈ J, x j := by
  rw [powersetCard_map, sum_map]
  exact sum_congr rfl fun I _ ↦ (prod_map I e x).symm

lemma map_univ_succAboveEmb {K : ℕ} (k : Fin (K + 1)) :
    (univ : Finset (Fin K)).map k.succAboveEmb = univ.erase k := by
  ext i
  simp only [mem_map, mem_univ, true_and, Fin.succAboveEmb_apply, mem_erase, ne_eq, and_true]
  exact ⟨by rintro ⟨j, rfl⟩; exact k.succAbove_ne j, Fin.exists_succAbove_eq⟩

/-- Single-index deletion formula for ESPs:
$\sigma_m(x^{\setminus k}) = \sum_{\mathfrak{I} \in \binom{[K] \setminus \{k\}}{m}}
\prod_{i \in \mathfrak{I}} x(i)$. -/
theorem esp_deleteAt (m : ℕ) {K : ℕ} (x : Fin K → ℝ) (k : Fin K) :
    esp m (deleteAt x k) = ∑ I ∈ (univ.erase k).powersetCard m, ∏ i ∈ I, x i := by
  cases K with
  | zero => exact k.elim0
  | succ K =>
    rw [esp_def]
    have hfun : deleteAt x k = fun i : Fin K ↦ x (k.succAboveEmb i) := by
      ext i; simp [deleteAt_succ]
    rw [hfun, sum_powersetCard_map, map_univ_succAboveEmb]

/-- Subset deletion formula for ESPs:
$\sigma_m(x^{\setminus S}) = \sum_{\mathfrak{I} \in \binom{[K] \setminus S}{m}}
\prod_{i \in \mathfrak{I}} x(i)$. -/
theorem esp_deleteSet (m : ℕ) {K : ℕ} (x : Fin K → ℝ) (S : Finset (Fin K)) :
    esp m (deleteSet x S) = ∑ I ∈ (univ \ S).powersetCard m, ∏ i ∈ I, x i := by
  rw [esp_def, deleteSet_def, sum_powersetCard_map, map_univ_deleteSetEmb]

@[simp]
theorem esp_deleteSet_empty (m : ℕ) {K : ℕ} (x : Fin K → ℝ) :
    esp m (deleteSet x ∅) = esp m x := by
  rw [esp_deleteSet, sdiff_empty, esp_def]

theorem esp_deleteSet_singleton (m : ℕ) {K : ℕ} (x : Fin K → ℝ) (k : Fin K) :
    esp m (deleteSet x {k}) = esp m (deleteAt x k) := by
  rw [esp_deleteSet, esp_deleteAt, sdiff_singleton_eq_erase]

theorem esp_deleteAt_deleteAt (m : ℕ) {K : ℕ} (x : Fin (K + 1) → ℝ) (k : Fin (K + 1))
    (j : Fin K) :
    esp m (deleteAt (deleteAt x k) j) = esp m (deleteSet x {k.succAbove j, k}) := by
  rw [esp_deleteAt, esp_deleteSet]
  have hmap : ((univ : Finset (Fin K)).erase j).map k.succAboveEmb =
      (univ : Finset (Fin (K + 1))) \ {k.succAbove j, k} := by
    ext i
    simp only [mem_map, mem_erase, mem_univ, and_true, Fin.succAboveEmb_apply, mem_sdiff,
      mem_insert, mem_singleton, true_and, not_or]
    constructor
    · rintro ⟨a, haj, rfl⟩
      exact ⟨fun h ↦ haj (k.succAbove_right_injective h), k.succAbove_ne a⟩
    · rintro ⟨hi1, hi2⟩
      obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hi2
      exact ⟨a, fun h ↦ hi1 (by rw [h]), rfl⟩
  simp_rw [deleteAt_succ, ← Fin.succAboveEmb_apply]
  rw [sum_powersetCard_map, hmap, Fin.succAboveEmb_apply]

lemma sum_powersetCard_succ_erase {α : Type*} [DecidableEq α] (A : Finset α) {k : α}
    (hk : k ∈ A) (n : ℕ) (x : α → ℝ) :
    ∑ I ∈ A.powersetCard (n + 1), ∏ i ∈ I, x i =
      x k * (∑ I ∈ (A.erase k).powersetCard n, ∏ i ∈ I, x i) +
        ∑ I ∈ (A.erase k).powersetCard (n + 1), ∏ i ∈ I, x i := by
  have hA : A = insert k (A.erase k) := (insert_erase hk).symm
  have hk_not : k ∉ A.erase k := notMem_erase k A
  conv_lhs => rw [hA, powersetCard_succ_insert hk_not n]
  have hdisj : Disjoint ((A.erase k).powersetCard (n + 1))
      (((A.erase k).powersetCard n).image (insert k)) := by
    rw [disjoint_left]; intro I hI1 hI2
    rw [mem_powersetCard] at hI1; rw [mem_image] at hI2
    rcases hI2 with ⟨J, _, rfl⟩
    exact hk_not (hI1.1 (mem_insert_self k J))
  rw [sum_union hdisj, add_comm]
  congr 1; rw [sum_image, mul_sum]
  · refine sum_congr rfl fun J hJ ↦ ?_
    rw [mem_powersetCard] at hJ; rw [prod_insert (fun h ↦ hk_not (hJ.1 h))]
  · intro J₁ hJ₁ J₂ hJ₂ heq
    rw [mem_coe, mem_powersetCard] at hJ₁ hJ₂
    have hk₁ : k ∉ J₁ := fun h ↦ hk_not (hJ₁.1 h)
    have hk₂ : k ∉ J₂ := fun h ↦ hk_not (hJ₂.1 h)
    have := congrArg (fun S : Finset α ↦ S.erase k) heq
    simpa [erase_insert hk₁, erase_insert hk₂] using this

/-- **Generating function for elementary symmetric polynomials**:
$\sum_{m=0}^K \sigma_m(x) t^m = \prod_{k=1}^K (1 + x(k) t)$. -/
theorem esp_generating_function {K : ℕ} (x : Fin K → ℝ) (t : ℝ) :
    ∑ m ∈ range (K + 1), esp m x * t ^ m = ∏ k : Fin K, (1 + x k * t) := by
  rw [prod_one_add, powerset_card_biUnion,
    sum_biUnion (fun i _ j _ hij ↦ disjoint_powersetCard_of_ne hij _ _)]
  simp only [card_univ, Fintype.card_fin]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [esp, sum_mul]
  refine sum_congr rfl fun I hI ↦ ?_
  rw [mem_powersetCard] at hI; rw [prod_mul_distrib, prod_const, hI.2]

/-- **Recurrence relation for elementary symmetric polynomials** (successor form):
$\sigma_{m+1}(x) = x(k) \sigma_m(x^{\setminus k}) + \sigma_{m+1}(x^{\setminus k})$. -/
theorem esp_succ_recurrence (m : ℕ) {K : ℕ} (x : Fin K → ℝ) (k : Fin K) :
    esp (m + 1) x = x k * esp m (deleteAt x k) + esp (m + 1) (deleteAt x k) := by
  rw [esp, esp_deleteAt, esp_deleteAt]
  exact sum_powersetCard_succ_erase univ (mem_univ k) m x

/-- **Recurrence relation for elementary symmetric polynomials**: for $1 \le m$ and $k \in [K]$,
$\sigma_m(x) = x(k) \sigma_{m-1}(x^{\setminus k}) + \sigma_m(x^{\setminus k})$. -/
theorem esp_recurrence {m K : ℕ} (hm : 1 ≤ m) (x : Fin K → ℝ) (k : Fin K) :
    esp m x = x k * esp (m - 1) (deleteAt x k) + esp m (deleteAt x k) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simpa using esp_succ_recurrence n x k

/-- Explicit evaluations of $\sigma_0(s), \sigma_1(s), \sigma_2(s), \sigma_3(s)$ for
$s \in \mathbb{R}^3$. -/
theorem esp_fin_three (s : Fin 3 → ℝ) :
    esp 0 s = 1 ∧
      esp 1 s = s 0 + s 1 + s 2 ∧
      esp 2 s = s 0 * s 1 + s 0 * s 2 + s 1 * s 2 ∧
      esp 3 s = s 0 * s 1 * s 2 := by
  have h1 : ∀ u : Fin 2 → ℝ, esp 1 u = u 0 + u 1 := fun u ↦ by
    simp [esp, powersetCard_one, Fin.sum_univ_two]
  refine ⟨esp_zero s, ?_, ?_, ?_⟩
  · simp [esp, powersetCard_one, Fin.sum_univ_three]
  · rw [esp_succ_recurrence 1 s 0, h1, esp_self (deleteAt s 0), Fin.prod_univ_two]
    simp only [deleteAt_succ, Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    ring
  · rw [esp_self, Fin.prod_univ_three]

/-- **Summation of reduced elementary symmetric polynomials**: for $m \le K$,
$\sum_{i=1}^K \sigma_m(x^{\setminus i}) = (K - m) \sigma_m(x)$. -/
theorem sum_esp_deleteAt {m K : ℕ} (hm : m ≤ K) (x : Fin K → ℝ) :
    ∑ i : Fin K, esp m (deleteAt x i) = ((K : ℝ) - (m : ℝ)) * esp m x := by
  simp_rw [esp_deleteAt]
  have hrewrite : ∀ i : Fin K,
      ∑ I ∈ (univ.erase i).powersetCard m, ∏ k ∈ I, x k =
        ∑ I ∈ (univ : Finset (Fin K)).powersetCard m, if i ∉ I then ∏ k ∈ I, x k else 0 := by
    intro i; rw [← sum_filter]; refine sum_congr ?_ fun _ _ ↦ rfl
    ext I; simp [subset_erase, and_comm]
  simp_rw [hrewrite]; rw [sum_comm, esp, ← Nat.cast_sub hm, mul_sum]
  refine sum_congr rfl fun I hI ↦ ?_
  rw [mem_powersetCard] at hI
  have hfilter : (univ.filter fun i : Fin K ↦ i ∉ I) = univ \ I := by ext i; simp
  rw [← sum_filter, hfilter, sum_const, card_sdiff_of_subset hI.1, card_univ, Fintype.card_fin,
    hI.2, nsmul_eq_mul]

/-- **Shifted elementary symmetric polynomial expansion**: for $x \in \mathbb{R}^K$,
$t \in \mathbb{R}$, and $n \in \mathbb{N}$,
$\sigma_n(t \cdot \mathbf{1}_K - x) =
\sum_{i=0}^n (-1)^i \sigma_i(x) \binom{K - i}{n - i} t^{n - i}$. -/
theorem esp_constVec_sub {K : ℕ} (x : Fin K → ℝ) (t : ℝ) (n : ℕ) :
    esp n (constVec K t - x) =
      ∑ i ∈ range (n + 1),
        (-1 : ℝ) ^ i * esp i x * ((K - i).choose (n - i) : ℝ) * t ^ (n - i) := by
  rw [esp]
  have hinner : ∀ J ∈ (univ : Finset (Fin K)).powersetCard n,
      ∏ k ∈ J, (constVec K t - x) k =
        ∑ i ∈ range (n + 1), ∑ I ∈ J.powersetCard i,
          (-1 : ℝ) ^ i * (∏ k ∈ I, x k) * t ^ (n - i) := by
    intro J hJ
    have hJcard : J.card = n := (mem_powersetCard.mp hJ).2
    simp only [Pi.sub_apply, constVec_apply]
    rw [prod_sub, powerset_card_biUnion,
      sum_biUnion (fun i _ j _ hij ↦ disjoint_powersetCard_of_ne hij _ _), hJcard]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun I hI ↦ ?_
    rw [mem_powersetCard] at hI
    rw [prod_const, card_sdiff_of_subset hI.1, hJcard, hI.2]; ring
  rw [sum_congr rfl hinner, sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have h1 : ∀ J ∈ (univ : Finset (Fin K)).powersetCard n,
      J.powersetCard i =
        ((univ : Finset (Fin K)).powersetCard i).filter (fun I : Finset (Fin K) ↦ I ⊆ J) := by
    intro J hJ
    have hJsub : J ⊆ univ := (mem_powersetCard.mp hJ).1
    ext I; simp only [mem_powersetCard, mem_filter]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1.trans hJsub, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩⟩
  have hswap :
      ∑ J ∈ (univ : Finset (Fin K)).powersetCard n,
        ∑ I ∈ J.powersetCard i, (-1 : ℝ) ^ i * (∏ k ∈ I, x k) * t ^ (n - i) =
      ∑ I ∈ (univ : Finset (Fin K)).powersetCard i,
        ∑ J ∈ ((univ : Finset (Fin K)).powersetCard n).filter (fun J : Finset (Fin K) ↦ I ⊆ J),
          ((-1 : ℝ) ^ i * (∏ k ∈ I, x k) * t ^ (n - i)) := by
    have hstep1 : ∀ J ∈ (univ : Finset (Fin K)).powersetCard n,
        ∑ I ∈ J.powersetCard i, (-1 : ℝ) ^ i * (∏ k ∈ I, x k) * t ^ (n - i) =
          ∑ I ∈ (univ : Finset (Fin K)).powersetCard i,
            if I ⊆ J then (-1 : ℝ) ^ i * (∏ k ∈ I, x k) * t ^ (n - i) else 0 := by
      intro J hJ; rw [h1 J hJ, sum_filter]
    rw [sum_congr rfl hstep1, sum_comm]
    exact sum_congr rfl fun I _ ↦ (sum_filter _ _).symm
  rw [hswap]
  have hcard : ∀ I ∈ (univ : Finset (Fin K)).powersetCard i,
      (((univ : Finset (Fin K)).powersetCard n).filter
        (fun J : Finset (Fin K) ↦ I ⊆ J)).card = (K - i).choose (n - i) := by
    intro I hI; rw [mem_powersetCard] at hI
    have h := card_filter_powersetCard_subset I (univ : Finset (Fin K)) n hI.1 (hI.2.symm ▸ hin)
    rwa [card_univ, Fintype.card_fin, hI.2] at h
  have hlhs :
      ∑ I ∈ (univ : Finset (Fin K)).powersetCard i,
        ∑ J ∈ ((univ : Finset (Fin K)).powersetCard n).filter (fun J : Finset (Fin K) ↦ I ⊆ J),
          ((-1 : ℝ) ^ i * (∏ k ∈ I, x k) * t ^ (n - i)) =
      ∑ I ∈ (univ : Finset (Fin K)).powersetCard i,
        (-1 : ℝ) ^ i * (∏ k ∈ I, x k) * ((K - i).choose (n - i) : ℝ) * t ^ (n - i) := by
    refine sum_congr rfl fun I hI ↦ ?_
    rw [sum_const, hcard I hI, nsmul_eq_mul]; ring
  rw [hlhs, esp, mul_sum, sum_mul, sum_mul]

/-- If all coordinates of $v \in \mathbb{R}^K$ are strictly positive, then $\sigma_m(v) > 0$ for
every $m \le K$. -/
theorem esp_pos {m K : ℕ} (hm : m ≤ K) {v : Fin K → ℝ} (hv : ∀ k, 0 < v k) :
    0 < esp m v := by
  rw [esp_def]
  have hne : ((univ : Finset (Fin K)).powersetCard m).Nonempty :=
    powersetCard_nonempty.mpr (by simpa using hm)
  exact sum_pos (fun I _ ↦ prod_pos fun k _ ↦ hv k) hne

/-- Factorization $\sigma_K(v) = v(k) \sigma_{K-1}(v^{\setminus k})$ for every $v \in \mathbb{R}^K$
and $k \in [K]$. -/
theorem esp_self_eq_mul_esp_deleteAt {K : ℕ} (v : Fin K → ℝ) (k : Fin K) :
    esp K v = v k * esp (K - 1) (deleteAt v k) := by
  have hK : 1 ≤ K := Fin.pos k
  have hrec := esp_recurrence hK v k
  have hzero : esp K (deleteAt v k) = 0 := esp_of_gt (by omega) (deleteAt v k)
  linarith

/-- Column $m$ of the partial elementary symmetric polynomial (PESP) recurrence table for
$v \in \mathbb{R}^K$: $a_0 = \mathbf{1}_K$ and
$a_{m+1} = \sigma_{m+1}(v) \cdot \mathbf{1}_K - v \odot a_m$. -/
def partialEspCol {K : ℕ} (v : Fin K → ℝ) : ℕ → Fin K → ℝ
  | 0 => constVec K 1
  | m + 1 => constVec K (esp (m + 1) v) - vecMul v (partialEspCol v m)

@[simp, grind =]
theorem partialEspCol_zero {K : ℕ} (v : Fin K → ℝ) :
    partialEspCol v 0 = constVec K 1 := by rfl

@[simp, grind =]
theorem partialEspCol_succ {K : ℕ} (v : Fin K → ℝ) (m : ℕ) :
    partialEspCol v (m + 1) = constVec K (esp (m + 1) v) - vecMul v (partialEspCol v m) := by rfl

/-- The $K \times K$ partial ESP matrix $A \in \mathbb{R}^{K \times K}$ produced by the PESP
algorithm, with $(k, m)$-entry equal to `partialEspCol v m.1 k`. -/
def partialEspMatrix {K : ℕ} (v : Fin K → ℝ) (k m : Fin K) : ℝ := partialEspCol v m.1 k

theorem partialEspMatrix_def {K : ℕ} (v : Fin K → ℝ) (k m : Fin K) :
    partialEspMatrix v k m = partialEspCol v m.1 k := by rfl

/-- **Correctness of the partial ESP recurrence**: for every $v \in \mathbb{R}^K$,
$m \in \mathbb{N}$, and $k \in [K]$, `partialEspCol v m k = esp m (deleteAt v k)`. -/
theorem partialEspCol_eq_esp_deleteAt {K : ℕ} (v : Fin K → ℝ) (m : ℕ) (k : Fin K) :
    partialEspCol v m k = esp m (deleteAt v k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [partialEspCol_succ, Pi.sub_apply, constVec_apply, vecMul_apply, ih,
      esp_succ_recurrence m v k]
    ring

/-- **Correctness of the PESP matrix**: for all $k, m \in [K]$,
$A_{k,m} = \sigma_m(v^{\setminus k})$. -/
@[simp, grind =]
theorem partialEspMatrix_apply {K : ℕ} (v : Fin K → ℝ) (k m : Fin K) :
    partialEspMatrix v k m = esp m.1 (deleteAt v k) := by
  exact partialEspCol_eq_esp_deleteAt v m.1 k

end Papers.arxiv_2506_16253
