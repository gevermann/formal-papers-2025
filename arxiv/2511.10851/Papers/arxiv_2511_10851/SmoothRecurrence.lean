module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Umans, Siki Wang, "A number-theoretic
   conjecture implying faster algorithms for polynomial factorization and integer
   factorization", arXiv:2511.10851, https://arxiv.org/abs/2511.10851. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10851.AlgebraicComputation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2511_10851.FrobeniusBase
public import Papers.arxiv_2511_10851.TwoVarRecurrence

/-!
# Random Prime-Multiset Shrinking and Fair-Coin Subset Sampling

This module formalizes the randomized prime-factor multiset shrinking step from Section 4.2 of
Chris Umans and Siki Wang, `arXiv:2511.10851` (re-exporting the two-variable recurrence module
`Papers.arxiv_2511_10851.TwoVarRecurrence`), together with an explicit fair-coin partial
Fisher–Yates subset sampler in `Computability.AlgProg`, its dynamic bit-operation cost bounds, and
its fair-coin probability transfer bound, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_10851.shrinkProbParam`,
  `Papers.arxiv_2511_10851.one_half_le_shrinkProbParam`,
  `Papers.arxiv_2511_10851.shrinkProbParam_lt_one`,
  `Papers.arxiv_2511_10851.logb_one_div_shrinkProbParam_eq`: subsampling probability parameter
  `p = (1 / 2) ^ (1 / log₂ n)` and its base-change logarithm identity.
* `Papers.arxiv_2511_10851.subsetProd`,
  `Papers.arxiv_2511_10851.exists_subsetProd_eq_of_dvd_prod`: index-subset product over a prime
  list `R` realizing every positive divisor of `R.prod`.
* `Papers.arxiv_2511_10851.shrink_R_recursive_step_one_seventh`,
  `Papers.arxiv_2511_10851.shrink_R_recursive_step`: uniform `c'`-subset degree-extraction lower
  bounds `≥ 1 / 7` and `≥ 1 / 8`.
* `Papers.arxiv_2511_10851.bitsToNat`, `Papers.arxiv_2511_10851.sampleSubsetStep`,
  `Papers.arxiv_2511_10851.sampleSubsetCoins`,
  `Papers.arxiv_2511_10851.sampleSubsetCoinsProg`,
  `Papers.arxiv_2511_10851.sampleSubsetCoinsProg_eval`,
  `Papers.arxiv_2511_10851.sampleSubsetCoinsProg_bitCost_le`,
  `Papers.arxiv_2511_10851.sampleSubsetCoinsProg_bitCost_le_of_k_le`: fair-coin partial
  Fisher–Yates subset sampler, `Computability.AlgProg` realization, evaluation agreement, and
  quasi-linear dynamic bit-cost bounds.
* `Papers.arxiv_2511_10851.sampleSubsetCoins_subperm`,
  `Papers.arxiv_2511_10851.prod_sampleSubsetCoins_dvd`,
  `Papers.arxiv_2511_10851.length_sampleSubsetCoins`,
  `Papers.arxiv_2511_10851.sampleSubsetCoins_prob_transfer`,
  `Papers.arxiv_2511_10851.sampleSubsetCoins_prob_ge_one_eighth`: sub-multiset and product
  divisibility invariants, general fair-coin probability transfer, and fair-coin degree-extraction
  probability lower bound `≥ 1 / 8`.

## Source correspondence

* `distinct_degree_factor.tex` (`arXiv:2511.10851`):
  * Lemma 4.7 (`\label{lem:shrink-R-recursive-step}`, lines 340–352; fair-coin subset sampling in
    Theorem 4.8 lines 365, 371, 375):
    `shrinkProbParam`, `logb_one_div_shrinkProbParam_eq`, `subsetProd`,
    `exists_subsetProd_eq_of_dvd_prod`, `shrink_R_recursive_step_one_seventh`,
    `shrink_R_recursive_step`, `sampleSubsetCoins`, `sampleSubsetCoinsProg`,
    `sampleSubsetCoinsProg_eval`, `sampleSubsetCoinsProg_bitCost_le_of_k_le`,
    `sampleSubsetCoins_prob_ge_one_eighth`.

-/

public section

namespace Papers.arxiv_2511_10851

open Polynomial
open scoped BigOperators

/-! ### Uniform Random Prime-Multiset Shrinking -/

section UniformSubsetShrinking

/-- Subsampling probability parameter `(1 / 2) ^ (1 / log₂ n)` for degree bound `n`. -/
noncomputable def shrinkProbParam (n : ℕ) : ℝ :=
  ((1 : ℝ) / 2) ^ (1 / Real.logb 2 (n : ℝ))

/-- Unfolding identity for `shrinkProbParam`. -/
theorem shrinkProbParam_def (n : ℕ) :
    shrinkProbParam n = ((1 : ℝ) / 2) ^ (1 / Real.logb 2 (n : ℝ)) := by
  rfl

/-- For `2 ≤ n`, `1 / 2 ≤ shrinkProbParam n`. -/
theorem one_half_le_shrinkProbParam {n : ℕ} (hn : 2 ≤ n) :
    1 / 2 ≤ shrinkProbParam n := by
  have hL : 1 ≤ Real.logb 2 (n : ℝ) := by
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num)
      (show (2 : ℝ) ≤ n by exact_mod_cast hn)
    rwa [Real.logb_self_eq_one (by norm_num)] at this
  calc
    (1 / 2 : ℝ) = ((1 : ℝ) / 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ ((1 : ℝ) / 2) ^ (1 / Real.logb 2 (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
        (div_le_one_of_le₀ hL (by linarith))
    _ = shrinkProbParam n := by rfl

/-- For `2 ≤ n`, `shrinkProbParam n < 1`. -/
theorem shrinkProbParam_lt_one {n : ℕ} (hn : 2 ≤ n) :
    shrinkProbParam n < 1 := by
  have hL : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n by omega))
  calc
    shrinkProbParam n = ((1 : ℝ) / 2) ^ (1 / Real.logb 2 (n : ℝ)) := by rfl
    _ < ((1 : ℝ) / 2) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (one_div_pos.mpr hL)
    _ = 1 := Real.rpow_zero _

/-- Exact logarithm identity `log_{1 / shrinkProbParam n}(x) = log₂ n · log₂ x` for `2 ≤ n`. -/
theorem logb_one_div_shrinkProbParam_eq {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    Real.logb (1 / shrinkProbParam n) x = Real.logb 2 (n : ℝ) * Real.logb 2 x := by
  have hL : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n by omega))
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hinv : 1 / shrinkProbParam n = (2 : ℝ) ^ (1 / Real.logb 2 (n : ℝ)) := by
    rw [shrinkProbParam, one_div, ← Real.inv_rpow (by norm_num)]; norm_num
  rw [hinv, Real.logb, Real.logb, Real.logb, Real.log_rpow (by norm_num), one_div, inv_mul_eq_div]
  have hln_ne : Real.log (n : ℝ) ≠ 0 := by
    rw [Real.logb] at hL; exact fun h0 ↦ by simp [h0] at hL
  field_simp [hln_ne, hlog2]

/-- Product `∏ i ∈ S, R[i]` of the entries of `R : List ℕ` indexed by `S`. -/
def subsetProd (R : List ℕ) (S : Finset (Fin R.length)) : ℕ :=
  ∏ i ∈ S, R[i.val]

/-- Unfolding identity for `subsetProd`. -/
theorem subsetProd_def (R : List ℕ) (S : Finset (Fin R.length)) :
    subsetProd R S = ∏ i ∈ S, R[i.val] := by
  rfl

@[simp]
theorem subsetProd_empty (R : List ℕ) : subsetProd R ∅ = 1 := by
  rfl

/-- Every positive divisor `m` of the product `R.prod` of a list `R` of prime numbers is realized
as `subsetProd R I` for some index subset `I : Finset (Fin R.length)`. -/
theorem exists_subsetProd_eq_of_dvd_prod {R : List ℕ} (hR : ∀ r ∈ R, r.Prime) {m : ℕ}
    (hm_pos : 1 ≤ m) (hm_dvd : m ∣ R.prod) :
    ∃ I : Finset (Fin R.length), subsetProd R I = m := by
  induction R generalizing m with
  | nil => rw [List.prod_nil] at hm_dvd; exact ⟨∅, (Nat.eq_one_of_dvd_one hm_dvd).symm⟩
  | cons r tl ih =>
    have hr : r.Prime := hR r List.mem_cons_self
    have htl : ∀ x ∈ tl, x.Prime := fun x hx ↦ hR x (List.mem_cons_of_mem r hx)
    rw [List.prod_cons] at hm_dvd
    rcases hr.eq_one_or_self_of_dvd (Nat.gcd m r) (Nat.gcd_dvd_right m r) with hcop | hdvd_r
    · have hm_tl : m ∣ tl.prod :=
        (Nat.Coprime.symm (by rwa [Nat.Coprime, Nat.gcd_comm])).dvd_of_dvd_mul_left hm_dvd
      obtain ⟨I₀, hI₀⟩ := ih htl hm_pos hm_tl
      exact ⟨I₀.map (Fin.succEmb tl.length), by simpa [subsetProd] using hI₀⟩
    · obtain ⟨m', rfl⟩ := hdvd_r ▸ Nat.gcd_dvd_left m r
      have hm'_pos : 1 ≤ m' := by
        rcases Nat.eq_zero_or_pos m' with rfl | hpos
        · simp at hm_pos
        · exact hpos
      obtain ⟨I₀, hI₀⟩ := ih htl hm'_pos (Nat.dvd_of_mul_dvd_mul_left hr.pos hm_dvd)
      let I' : Finset (Fin (r :: tl).length) := I₀.map (Fin.succEmb tl.length)
      have h0_not : (0 : Fin (r :: tl).length) ∉ I' := by simp [I', Fin.succ_ne_zero]
      refine ⟨insert 0 I', ?_⟩
      rw [subsetProd, Finset.prod_insert h0_not,
        show (∏ i ∈ I', (r :: tl)[i.val]) = subsetProd tl I₀ by simp [I', subsetProd], hI₀]
      rfl

private lemma two_pow_card_le_prod {α : Type*} (s : Finset α) {f : α → ℕ}
    (hf : ∀ x ∈ s, 2 ≤ f x) : 2 ^ s.card ≤ ∏ x ∈ s, f x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    rw [Finset.card_cons, pow_succ', Finset.prod_cons]
    exact Nat.mul_le_mul (hf a (Finset.mem_cons_self a t))
      (ih fun x hx ↦ hf x (Finset.mem_cons_of_mem hx))

private lemma sub_pow_ge_pow_sub_mul {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) (ha1 : a ≤ 1)
    (m : ℕ) : a ^ m - (m : ℝ) * b ≤ (a - b) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hmul := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hba)
    have hakb : a ^ k * b ≤ b := by
      simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ (le_trans hb0 hba) ha1) hb0
    have hkab : (k : ℝ) * a * b ≤ (k : ℝ) * b := by
      have := mul_le_mul_of_nonneg_left ha1 (Nat.cast_nonneg (α := ℝ) k)
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right this hb0
    rw [pow_succ, pow_succ]; push_cast
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (mul_nonneg hb0 hb0),
      show (a ^ k - (k : ℝ) * b) * (a - b) =
        a ^ k * a - a ^ k * b - (k : ℝ) * a * b + (k : ℝ) * (b * b) by ring]

private lemma choose_sub_ratio_ge {c c' m : ℕ} (hm : m ≤ c') (hc' : c' ≤ c) :
    ((c' - m : ℕ) : ℝ) ^ m * (Nat.choose c c' : ℝ) ≤
      (c : ℝ) ^ m * (Nat.choose (c - m) (c' - m) : ℝ) := by
  induction m generalizing c c' with
  | zero => simp
  | succ k ih =>
    rcases c with _ | c₀; · omega
    rcases c' with _ | c'₀; · omega
    simp only [Nat.succ_sub_succ_eq_sub]
    have hch_nat : (c'₀ + 1) * Nat.choose (c₀ + 1) (c'₀ + 1) = (c₀ + 1) * Nat.choose c₀ c'₀ := by
      rw [mul_comm, ← Nat.add_one_mul_choose_eq]
    have hch : ((c'₀ + 1 : ℕ) : ℝ) * (Nat.choose (c₀ + 1) (c'₀ + 1) : ℝ) =
        ((c₀ + 1 : ℕ) : ℝ) * (Nat.choose c₀ c'₀ : ℝ) := by exact_mod_cast hch_nat
    have hstep1 : ((c'₀ - k : ℕ) : ℝ) ≤ ((c'₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have hstep2 := ih (c := c₀) (c' := c'₀) (by omega) (by omega)
    have hpow_c : (c₀ : ℝ) ^ k ≤ ((c₀ + 1 : ℕ) : ℝ) ^ k :=
      pow_le_pow_left₀ (Nat.cast_nonneg c₀) (by exact_mod_cast Nat.le_succ c₀) k
    calc
      ((c'₀ - k : ℕ) : ℝ) ^ (k + 1) * (Nat.choose (c₀ + 1) (c'₀ + 1) : ℝ)
          = ((c'₀ - k : ℕ) : ℝ) ^ k *
              (((c'₀ - k : ℕ) : ℝ) * (Nat.choose (c₀ + 1) (c'₀ + 1) : ℝ)) := by ring
      _ ≤ ((c'₀ - k : ℕ) : ℝ) ^ k *
            (((c'₀ + 1 : ℕ) : ℝ) * (Nat.choose (c₀ + 1) (c'₀ + 1) : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hstep1 (Nat.cast_nonneg _)) (by positivity)
      _ = ((c₀ + 1 : ℕ) : ℝ) * (((c'₀ - k : ℕ) : ℝ) ^ k * (Nat.choose c₀ c'₀ : ℝ)) := by
        rw [hch]; ring
      _ ≤ ((c₀ + 1 : ℕ) : ℝ) * ((c₀ : ℝ) ^ k * (Nat.choose (c₀ - k) (c'₀ - k) : ℝ)) :=
        mul_le_mul_of_nonneg_left hstep2 (Nat.cast_nonneg _)
      _ ≤ ((c₀ + 1 : ℕ) : ℝ) *
            (((c₀ + 1 : ℕ) : ℝ) ^ k * (Nat.choose (c₀ - k) (c'₀ - k) : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow_c (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      _ = ((c₀ + 1 : ℕ) : ℝ) ^ (k + 1) * (Nat.choose (c₀ - k) (c'₀ - k) : ℝ) := by ring

private lemma card_powersetCard_filter_subset {c c' : ℕ} (I : Finset (Fin c)) (hm : I.card ≤ c') :
    (((Finset.univ : Finset (Fin c)).powersetCard c').filter (fun S ↦ I ⊆ S)).card =
      Nat.choose (c - I.card) (c' - I.card) := by
  have hbij :
      (((Finset.univ : Finset (Fin c)).powersetCard c').filter (fun S ↦ I ⊆ S)).card =
        ((Finset.univ \ I).powersetCard (c' - I.card)).card := by
    refine Finset.card_bij (fun S _ ↦ S \ I) ?_ ?_ ?_
    · intro S hS
      obtain ⟨hSc, hIS⟩ := Finset.mem_filter.mp hS
      obtain ⟨_, hcardS⟩ := Finset.mem_powersetCard.mp hSc
      refine Finset.mem_powersetCard.mpr
        ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ S) le_rfl, ?_⟩
      have := Finset.card_sdiff_add_card_eq_card hIS; omega
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hS₁).2,
        ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hS₂).2, heq]
    · intro T hT
      obtain ⟨hTU, hcardT⟩ := Finset.mem_powersetCard.mp hT
      have hdisj : Disjoint T I :=
        Finset.disjoint_left.mpr fun x hxT hxI ↦ (Finset.mem_sdiff.mp (hTU hxT)).2 hxI
      refine ⟨T ∪ I, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩,
        Finset.union_sdiff_cancel_right hdisj⟩
      rw [Finset.card_union_of_disjoint hdisj, hcardT]; omega
  rw [hbij, Finset.card_powersetCard]
  have hU : (Finset.univ \ I).card = c - I.card := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
    rw [Finset.card_fin] at this; omega
  rw [hU]

/-- Strengthened `1 / 7` probability lower bound for uniform `c'`-subset prime-multiset
shrinking: when `4 (log₂ n)^2 ≤ |R|` and `c' = ⌈shrinkProbParam n · |R|⌉₊`, at least a `1 / 7`
fraction of `c'`-element index subsets `S` yield
`deg(monicGcd(X^(|F|^subsetProd R S) - X, w)) ≥ deg(w) / 8`. -/
theorem shrink_R_recursive_step_one_seventh {F : Type*} [Field F] [Fintype F]
    {n P : ℕ} (hn : 2 ≤ n) {R : List ℕ} (hR_prime : ∀ r ∈ R, r.Prime)
    (hR_prod : R.prod = P) {w : F[X]} (hw_mon : w.Monic) (hw_sq : Squarefree w)
    (hw_deg : w.natDegree ≤ n) (hw_dvd : ∀ u : F[X], Irreducible u → u ∣ w → u.natDegree ∣ P)
    (hR_len : 4 * (Real.logb 2 (n : ℝ)) ^ 2 ≤ (R.length : ℝ)) :
    let p := shrinkProbParam n
    let c' := ⌈p * (R.length : ℝ)⌉₊
    let Ω := Finset.powersetCard c' (Finset.univ : Finset (Fin R.length))
    Ω.Nonempty ∧
      1 / 7 ≤
        ((Ω.filter fun S ↦
          (w.natDegree : ℝ) / 8 ≤
            ((Computability.monicGcd (X ^ (Fintype.card F ^ subsetProd R S) - X) w).natDegree :
              ℝ)).card : ℝ) / (Ω.card : ℝ) := by
  classical
  intro p c' Ω
  set d := w.natDegree
  set L := Real.logb 2 (n : ℝ)
  have hL1 : 1 ≤ L := by
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num)
      (show (2 : ℝ) ≤ n by exact_mod_cast hn)
    rwa [Real.logb_self_eq_one (by norm_num)] at this
  have hp_lo : 1 / 2 ≤ p := one_half_le_shrinkProbParam hn
  have hp_hi : p < 1 := shrinkProbParam_lt_one hn
  have hc4 : (4 : ℝ) ≤ (R.length : ℝ) := by nlinarith
  have hc'_le_c : c' ≤ R.length := Nat.ceil_le.mpr (by nlinarith)
  have hΩ_card : Ω.card = Nat.choose R.length c' := by simp [Ω]
  have hch_pos : 0 < Nat.choose R.length c' := Nat.choose_pos hc'_le_c
  have hΩ_pos_nat : 0 < Ω.card := hΩ_card ▸ hch_pos
  have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) := by exact_mod_cast hΩ_pos_nat
  refine ⟨Finset.card_pos.mp hΩ_pos_nat, ?_⟩
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · have hfilt : (Ω.filter fun S ↦
        (d : ℝ) / 8 ≤
          ((Computability.monicGcd (X ^ (Fintype.card F ^ subsetProd R S) - X) w).natDegree : ℝ)) =
        Ω := by ext S; simp [hd0, Nat.cast_nonneg]
    rw [hfilt, div_self hΩ_pos.ne']; norm_num
  · set U := monicIrreducibleDivisors w
    have hd_sum : ∑ u ∈ U, u.natDegree = d := by
      have hdeg := congrArg Polynomial.natDegree (prod_monicIrreducibleDivisors hw_mon hw_sq)
      rwa [Polynomial.natDegree_prod_of_monic _ _
        (fun u hu ↦ (mem_monicIrreducibleDivisors_iff.mp hu).2.2.1)] at hdeg
    have hex_I : ∀ u ∈ U, ∃ I : Finset (Fin R.length), subsetProd R I = u.natDegree := by
      intro u hu
      obtain ⟨_, hu_irr, _, hu_dvd⟩ := mem_monicIrreducibleDivisors_iff.mp hu
      exact exists_subsetProd_eq_of_dvd_prod hR_prime hu_irr.natDegree_pos
        (hR_prod.symm ▸ hw_dvd u hu_irr hu_dvd)
    let idxOf : F[X] → Finset (Fin R.length) := fun u ↦
      if hu : u ∈ U then Classical.choose (hex_I u hu) else ∅
    have hidx_prod : ∀ u ∈ U, subsetProd R (idxOf u) = u.natDegree := by
      intro u hu; simp only [idxOf, hu, ↓reduceDIte]; exact Classical.choose_spec (hex_I u hu)
    have hprob_u : ∀ u ∈ U,
        (1 / 4 : ℝ) * (Ω.card : ℝ) ≤ ((Ω.filter fun S ↦ idxOf u ⊆ S).card : ℝ) := by
      intro u hu
      obtain ⟨_, hu_irr, _, hu_dvd⟩ := mem_monicIrreducibleDivisors_iff.mp hu
      set m := (idxOf u).card
      have h2m_nat : 2 ^ m ≤ n := by
        have h1 : 2 ^ m ≤ subsetProd R (idxOf u) :=
          two_pow_card_le_prod (idxOf u) fun i _ ↦
            (hR_prime _ (List.getElem_mem i.isLt)).two_le
        exact le_trans h1 ((hidx_prod u hu).trans_le
          ((Polynomial.natDegree_le_of_dvd hu_dvd hw_mon.ne_zero).trans hw_deg))
      have hm_le_L : (m : ℝ) ≤ L := by
        refine (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr ?_
        rw [Real.rpow_natCast]; exact_mod_cast h2m_nat
      have hc'_real : p * (R.length : ℝ) ≤ (c' : ℝ) := Nat.le_ceil _
      have hm_le_c' : m ≤ c' := by exact_mod_cast (show (m : ℝ) ≤ c' by nlinarith)
      have hcard_u : (Ω.filter fun S ↦ idxOf u ⊆ S).card = Nat.choose (R.length - m) (c' - m) :=
        card_powersetCard_filter_subset (idxOf u) hm_le_c'
      rw [hcard_u, hΩ_card]
      have hrat := choose_sub_ratio_ge hm_le_c' hc'_le_c
      have hc_pos : (0 : ℝ) < R.length := by linarith
      have hch_pos_r : (0 : ℝ) < (Nat.choose R.length c' : ℝ) := by exact_mod_cast hch_pos
      have hdiv1 : (((c' - m : ℕ) : ℝ) / R.length) ^ m ≤
          (Nat.choose (R.length - m) (c' - m) : ℝ) / (Nat.choose R.length c' : ℝ) := by
        rw [div_pow, div_le_div_iff₀ (pow_pos hc_pos m) hch_pos_r]; linarith
      have hmc_le : (m : ℝ) / R.length ≤ 1 / 4 := by
        rw [div_le_iff₀ hc_pos]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have hsub_le : p - (m : ℝ) / R.length ≤ ((c' - m : ℕ) : ℝ) / R.length := by
        rw [Nat.cast_sub hm_le_c', sub_div]
        have hp_le : p ≤ (c' : ℝ) / R.length := (le_div_iff₀ hc_pos).mpr hc'_real
        linarith
      have hpow_le : (p - (m : ℝ) / R.length) ^ m ≤ (((c' - m : ℕ) : ℝ) / R.length) ^ m :=
        pow_le_pow_left₀ (by linarith) hsub_le m
      have hbern := sub_pow_ge_pow_sub_mul (div_nonneg (Nat.cast_nonneg m) hc_pos.le)
        (by linarith) hp_hi.le m
      have hpm_ge : 1 / 2 ≤ p ^ m := by
        have hexp_le : (1 / L) * (m : ℝ) ≤ 1 := by
          rw [one_div_mul_eq_div]
          exact (div_le_one (by linarith)).mpr hm_le_L
        calc
          (1 / 2 : ℝ) = ((1 : ℝ) / 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ((1 : ℝ) / 2) ^ ((1 / L) * (m : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp_le
          _ = (((1 : ℝ) / 2) ^ (1 / L)) ^ (m : ℝ) := Real.rpow_mul (by norm_num) _ _
          _ = p ^ (m : ℝ) := by dsimp [p, L, shrinkProbParam]
          _ = p ^ m := Real.rpow_natCast p m
      have hm2_c : (m : ℝ) * ((m : ℝ) / R.length) ≤ 1 / 4 := by
        rw [← mul_div_assoc, div_le_iff₀ hc_pos]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have hquarter : (1 / 4 : ℝ) ≤
          (Nat.choose (R.length - m) (c' - m) : ℝ) / (Nat.choose R.length c' : ℝ) := by linarith
      exact (le_div_iff₀ hch_pos_r).mp hquarter
    let gDeg : Finset (Fin R.length) → ℕ := fun S ↦
      (Computability.monicGcd (X ^ (Fintype.card F ^ subsetProd R S) - X) w).natDegree
    have hgDeg_lo : ∀ S ∈ Ω, (∑ u ∈ U.filter (fun u ↦ idxOf u ⊆ S), u.natDegree) ≤ gDeg S := by
      intro S _; dsimp only [gDeg]
      rw [monicGcd_X_pow_card_pow_sub_X hw_mon hw_sq (subsetProd R S), dvdDegFactor_def,
        Polynomial.natDegree_prod_of_monic _ _ (fun u hu ↦
          (mem_monicIrreducibleDivisors_iff.mp (Finset.mem_filter.mp hu).1).2.2.1)]
      refine Finset.sum_le_sum_of_subset fun u hu ↦ ?_
      obtain ⟨huU, hsub⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨huU,
        hidx_prod u huU ▸ Finset.prod_dvd_prod_of_subset _ _ _ hsub⟩
    have hgDeg_hi : ∀ S ∈ Ω, gDeg S ≤ d := fun S _ ↦
      Polynomial.natDegree_le_of_dvd (Computability.monicGcd_dvd_right _ w) hw_mon.ne_zero
    have hsum_lo : (1 / 4 : ℝ) * (d : ℝ) * (Ω.card : ℝ) ≤ ∑ S ∈ Ω, (gDeg S : ℝ) := by
      have h1 : ∑ S ∈ Ω, (∑ u ∈ U.filter (fun u ↦ idxOf u ⊆ S), (u.natDegree : ℝ)) ≤
          ∑ S ∈ Ω, (gDeg S : ℝ) :=
        Finset.sum_le_sum fun S hS ↦ by exact_mod_cast hgDeg_lo S hS
      have hswap : ∑ S ∈ Ω, (∑ u ∈ U.filter (fun u ↦ idxOf u ⊆ S), (u.natDegree : ℝ)) =
          ∑ u ∈ U, (u.natDegree : ℝ) * ((Ω.filter fun S ↦ idxOf u ⊆ S).card : ℝ) := by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ ↦ by simp [Finset.sum_ite, mul_comm]
      have hstep : ∑ u ∈ U, (u.natDegree : ℝ) * ((1 / 4 : ℝ) * (Ω.card : ℝ)) ≤
          ∑ u ∈ U, (u.natDegree : ℝ) * ((Ω.filter fun S ↦ idxOf u ⊆ S).card : ℝ) :=
        Finset.sum_le_sum fun u hu ↦
          mul_le_mul_of_nonneg_left (hprob_u u hu) (Nat.cast_nonneg _)
      rw [← Finset.sum_mul, show ∑ u ∈ U, (u.natDegree : ℝ) = d by exact_mod_cast hd_sum] at hstep
      linarith
    set G := Ω.filter fun S ↦ (d : ℝ) / 8 ≤ (gDeg S : ℝ)
    have hsum_hi : ∑ S ∈ Ω, (gDeg S : ℝ) ≤
        (G.card : ℝ) * (d : ℝ) + ((Ω.card : ℝ) - (G.card : ℝ)) * ((d : ℝ) / 8) := by
      have hsplit : ∑ S ∈ Ω, (gDeg S : ℝ) =
          ∑ S ∈ G, (gDeg S : ℝ) + ∑ S ∈ Ω \ G, (gDeg S : ℝ) := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff),
          Finset.union_sdiff_of_subset (Finset.filter_subset _ Ω)]
      have hG_le : ∑ S ∈ G, (gDeg S : ℝ) ≤ (G.card : ℝ) * (d : ℝ) := by
        simpa using Finset.sum_le_card_nsmul G (fun S ↦ (gDeg S : ℝ)) (d : ℝ) fun S hS ↦
          by exact_mod_cast hgDeg_hi S (Finset.mem_filter.mp hS).1
      have hGc_le : ∑ S ∈ Ω \ G, (gDeg S : ℝ) ≤ ((Ω \ G).card : ℝ) * ((d : ℝ) / 8) := by
        simpa using Finset.sum_le_card_nsmul (Ω \ G) (fun S ↦ (gDeg S : ℝ)) ((d : ℝ) / 8)
          fun S hS ↦ by
            obtain ⟨hSΩ, hnotG⟩ := Finset.mem_sdiff.mp hS
            have : ¬ (d : ℝ) / 8 ≤ (gDeg S : ℝ) := fun h ↦ hnotG (Finset.mem_filter.mpr ⟨hSΩ, h⟩)
            linarith
      have hcard_sdiff : ((Ω \ G).card : ℝ) = (Ω.card : ℝ) - (G.card : ℝ) := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ Ω : G ⊆ Ω)
        have hcast : ((Ω \ G).card : ℝ) + (G.card : ℝ) = (Ω.card : ℝ) := by exact_mod_cast this
        linarith
      rw [hcard_sdiff] at hGc_le
      linarith
    have hd_real_pos : (0 : ℝ) < d := by exact_mod_cast hd_pos
    rw [le_div_iff₀ hΩ_pos]
    nlinarith

/-- Uniform `c'`-subset degree-extraction bound: under `2 ≤ n`, `R.prod = P` with all entries of
`R` prime, monic squarefree `w : F[X]` of degree `d ≤ n` whose irreducible factors all have
degrees dividing `P`, and `4 (log₂ n)^2 ≤ |R|`, at least a `1 / 8` fraction of `c'`-subsets `S`
satisfy `deg(monicGcd(X^(|F|^subsetProd R S) - X, w)) ≥ d / 8`. -/
theorem shrink_R_recursive_step {F : Type*} [Field F] [Fintype F]
    {n P : ℕ} (hn : 2 ≤ n) {R : List ℕ} (hR_prime : ∀ r ∈ R, r.Prime)
    (hR_prod : R.prod = P) {w : F[X]} (hw_mon : w.Monic) (hw_sq : Squarefree w)
    (hw_deg : w.natDegree ≤ n) (hw_dvd : ∀ u : F[X], Irreducible u → u ∣ w → u.natDegree ∣ P)
    (hR_len : 4 * (Real.logb 2 (n : ℝ)) ^ 2 ≤ (R.length : ℝ)) :
    let p := shrinkProbParam n
    let c' := ⌈p * (R.length : ℝ)⌉₊
    let Ω := Finset.powersetCard c' (Finset.univ : Finset (Fin R.length))
    Ω.Nonempty ∧
      1 / 8 ≤
        ((Ω.filter fun S ↦
          (w.natDegree : ℝ) / 8 ≤
            ((Computability.monicGcd (X ^ (Fintype.card F ^ subsetProd R S) - X) w).natDegree :
              ℝ)).card : ℝ) / (Ω.card : ℝ) := by
  obtain ⟨hne, h7⟩ := shrink_R_recursive_step_one_seventh hn hR_prime hR_prod hw_mon hw_sq
    hw_deg hw_dvd hR_len
  exact ⟨hne, by linarith⟩

end UniformSubsetShrinking

/-! ### Fair-Coin Partial Fisher–Yates Subset Sampler -/

section FairCoinSampler

universe u

/-- Decodes a Boolean bit list `bs` in big-endian binary order via `acc ↦ 2 * acc + b.toNat`. -/
def bitsToNat (bs : List Bool) : ℕ :=
  bs.foldl (fun acc b ↦ 2 * acc + cond b 1 0) 0

/-- Unfolding identity for `bitsToNat`. -/
theorem bitsToNat_def (bs : List Bool) :
    bitsToNat bs = bs.foldl (fun acc b ↦ 2 * acc + cond b 1 0) 0 := by
  rfl

@[simp]
theorem bitsToNat_nil : bitsToNat [] = 0 := by
  rfl

private lemma bitsToNat_foldl_eq (bs : List Bool) (a : ℕ) :
    bs.foldl (fun acc b ↦ 2 * acc + cond b 1 0) a = a * 2 ^ bs.length + bitsToNat bs := by
  induction bs generalizing a with
  | nil => simp [bitsToNat]
  | cons b tl ih =>
    simp only [bitsToNat, List.foldl_cons, List.length_cons] at ih ⊢
    rw [ih (2 * a + cond b 1 0), Nat.mul_zero, Nat.zero_add, ih (cond b 1 0), pow_succ]
    ring

/-- Head recursion identity for `bitsToNat (b :: tl)`. -/
theorem bitsToNat_cons (b : Bool) (tl : List Bool) :
    bitsToNat (b :: tl) = cond b 1 0 * 2 ^ tl.length + bitsToNat tl := by
  simpa [bitsToNat] using bitsToNat_foldl_eq tl (cond b 1 0)

/-- Every decoded bit string `bs` represents a natural number strictly below `2 ^ bs.length`. -/
theorem bitsToNat_lt_two_pow (bs : List Bool) : bitsToNat bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp
  | cons b tl ih => rw [bitsToNat_cons, List.length_cons, pow_succ]; cases b <;> simp <;> omega

/-- Single step of partial Fisher–Yates sampling reading `k` coin bits. -/
def sampleSubsetStep (k : ℕ) (st : (List ℕ × List ℕ) × List Bool) :
    (List ℕ × List ℕ) × List Bool :=
  let remR := st.1.1
  let chosen := st.1.2
  let remCoins := st.2
  if remR.length = 0 then st
  else
    let idx := bitsToNat (remCoins.take k) % remR.length
    ((remR.eraseIdx idx, remR.getD idx 0 :: chosen), remCoins.drop k)

/-- Fair-coin partial Fisher–Yates subset sampler drawing `min c' R.length` elements without
replacement from `R` using `k`-bit blocks from `coins`. -/
def sampleSubsetCoins (R : List ℕ) (c' k : ℕ) (coins : List Bool) : List ℕ :=
  (Computability.natIterVal c' ((R, ([] : List ℕ)), coins) (fun _ st ↦ sampleSubsetStep k st)).1.2

/-- Unfolding identity for `sampleSubsetCoins`. -/
theorem sampleSubsetCoins_def (R : List ℕ) (c' k : ℕ) (coins : List Bool) :
    sampleSubsetCoins R c' k coins =
      (Computability.natIterVal c' ((R, ([] : List ℕ)), coins)
        (fun _ st ↦ sampleSubsetStep k st)).1.2 := by
  rfl

/-- PHOAS subexpression decoding a Boolean list in big-endian binary order via `listFoldl`. -/
def bitsToNatExpr {V : Computability.ValTy → Type u}
    (bs : V (.list .bool)) : Computability.AlgExpr V .nat :=
  .letBind (.natLit 0) fun zero ↦
  .letBind (.natLit 1) fun one ↦
  .listFoldl bs zero fun acc b ↦
    .letBind (.natAdd acc acc) fun twice ↦
    .ite b (.natAdd twice one) (.var twice)

private def sampleSubsetStepExpr {V : Computability.ValTy → Type u}
    (k zero : V .nat) (st : V (.prod (.prod (.list .nat) (.list .nat)) (.list .bool))) :
    Computability.AlgExpr V (.prod (.prod (.list .nat) (.list .nat)) (.list .bool)) :=
  .letBind (.fst st) fun rc ↦
  .letBind (.fst rc) fun remR ↦
  .letBind (.snd rc) fun chosen ↦
  .letBind (.snd st) fun remCoins ↦
  .letBind (.listLength remR) fun len ↦
  .letBind (.natEq len zero) fun isEmpty ↦
  .ite isEmpty (.var st)
    (.letBind (.listTake k remCoins) fun chunk ↦
     .letBind (bitsToNatExpr chunk) fun val ↦
     .letBind (.natMod val len) fun idx ↦
     .letBind (.listGetD remR idx zero) fun x ↦
     .letBind (.listEraseIdx remR idx) fun remR' ↦
     .letBind (.cons x chosen) fun chosen' ↦
     .letBind (.listDrop k remCoins) fun remCoins' ↦
     .letBind (.pair remR' chosen') fun rc' ↦
     .pair rc' remCoins')

/-- Structured `Computability.AlgProg` computing `sampleSubsetCoins R c' k coins` on input
`(R, ((c', k), coins))`. -/
def sampleSubsetCoinsProg :
    Computability.AlgProg.{u}
      (.prod (.list .nat) (.prod (.prod .nat .nat) (.list .bool))) (.list .nat) where
  expr inp :=
    .letBind (.fst inp) fun rList ↦
    .letBind (.snd inp) fun rest ↦
    .letBind (.fst rest) fun ck ↦
    .letBind (.fst ck) fun c' ↦
    .letBind (.snd ck) fun k ↦
    .letBind (.snd rest) fun coins ↦
    .letBind .nil fun emptyNat ↦
    .letBind (.pair rList emptyNat) fun initRC ↦
    .letBind (.pair initRC coins) fun initSt ↦
    .letBind (.natLit 0) fun zero ↦
    .letBind (.natIter c' initSt fun _ st ↦ sampleSubsetStepExpr k zero st) fun finalSt ↦
    .letBind (.fst finalSt) fun finalRC ↦
    .snd finalRC

private lemma algProg_eval_eq (F : Type u) [Field F] {s t : Computability.ValTy}
    (P : Computability.AlgProg.{u} s t) {α : Type*} {β : Type*}
    [Computability.AlgType F s α] [Computability.AlgType F t β] (x : α) :
    P.eval F x =
      (Computability.AlgType.toSem (R := F) (t := t)).symm
        (Computability.evalExpr F
          (P.expr (Computability.AlgType.toSem (R := F) (t := s) x))) := by
  rfl

private lemma algProg_bitCost_eq (F : Type u) [Field F] (mc : ℕ → ℕ → ℕ)
    {s t : Computability.ValTy} (P : Computability.AlgProg.{u} s t) {α : Type*}
    [Computability.AlgType F s α] (x : α) :
    P.bitCost F mc x =
      Computability.bitCostExpr F mc
        (P.expr (Computability.AlgType.toSem (R := F) (t := s) x)) := by
  rfl

private lemma listFoldlCost_cons_eq {α : Type u} {β : Type u} (x : α) (tl : List α) (init : β)
    (f : β → α → β) (c : β → α → ℕ) :
    Computability.listFoldlCost (x :: tl) init f c =
      (1 + c init x) + Computability.listFoldlCost tl (f init x) f c := by
  rfl

private lemma foldl_bitsToNat_ulift (bs : List (ULift.{u} Bool)) (a : ℕ) :
    bs.foldl
      (fun (acc : ULift.{u} ℕ) (b : ULift.{u} Bool) ↦
        if b.down = true then ULift.up (acc.down + acc.down + 1)
        else ULift.up (acc.down + acc.down))
      (ULift.up a) =
      ULift.up ((bs.map ULift.down).foldl (fun acc b ↦ 2 * acc + cond b 1 0) a) := by
  induction bs generalizing a with
  | nil => rfl
  | cons b tl ih =>
    simp only [List.foldl_cons, List.map_cons]
    cases b.down <;> simp [two_mul, ih]

private lemma evalExpr_bitsToNatExpr (F : Type u) [Field F] (bs : List (ULift.{u} Bool)) :
    Computability.evalExpr F (bitsToNatExpr bs) = ULift.up (bitsToNat (bs.map ULift.down)) := by
  simpa [bitsToNatExpr, bitsToNat_def] using foldl_bitsToNat_ulift bs 0

private lemma natIterVal_succ_eq {α : Type*} (n : ℕ) (init : α) (f : ℕ → α → α) :
    Computability.natIterVal (n + 1) init f = f n (Computability.natIterVal n init f) := by
  rfl

private lemma evalExpr_sampleSubsetStepExpr (F : Type u) [Field F] (k : ℕ)
    (st : (List ℕ × List ℕ) × List Bool) :
    Computability.evalExpr F
      (sampleSubsetStepExpr (ULift.up k) (ULift.up 0)
        ((st.1.1.map ULift.up, st.1.2.map ULift.up), st.2.map ULift.up)) =
      (((sampleSubsetStep k st).1.1.map ULift.up,
        (sampleSubsetStep k st).1.2.map ULift.up),
        (sampleSubsetStep k st).2.map ULift.up) := by
  by_cases h0 : st.1.1.length = 0
  · simp [sampleSubsetStepExpr, sampleSubsetStep, h0]
  · simp [sampleSubsetStepExpr, sampleSubsetStep, evalExpr_bitsToNatExpr, h0,
      Function.comp_def, List.getD_eq_getElem?_getD, List.eraseIdx_map]

/-- Evaluating `sampleSubsetCoinsProg` over any field `F` agrees with `sampleSubsetCoins`. -/
@[simp]
theorem sampleSubsetCoinsProg_eval (F : Type u) [Field F] (R : List ℕ) (c' k : ℕ)
    (coins : List Bool) :
    sampleSubsetCoinsProg.eval F (R, ((c', k), coins)) = sampleSubsetCoins R c' k coins := by
  have hiter : ∀ n : ℕ,
      Computability.natIterVal n (((R.map ULift.up, []), coins.map ULift.up))
        (fun _ st ↦
          Computability.evalExpr F (sampleSubsetStepExpr (ULift.up k) (ULift.up 0) st)) =
        (((Computability.natIterVal n ((R, []), coins) (fun _ s ↦ sampleSubsetStep k s)).1.1.map
            ULift.up,
          (Computability.natIterVal n ((R, []), coins) (fun _ s ↦ sampleSubsetStep k s)).1.2.map
            ULift.up),
          (Computability.natIterVal n ((R, []), coins) (fun _ s ↦ sampleSubsetStep k s)).2.map
            ULift.up) := by
    intro n; induction n with
    | zero => rfl
    | succ m ih =>
      rw [natIterVal_succ_eq, natIterVal_succ_eq, ih]
      exact evalExpr_sampleSubsetStepExpr F k _
  rw [algProg_eval_eq]
  simp [sampleSubsetCoinsProg, hiter c', sampleSubsetCoins, Function.comp_def]

private lemma bitLen_le_of_lt_two_pow {n k : ℕ} (h : n < 2 ^ k) :
    Computability.bitLen n ≤ k + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · rw [Computability.bitLen_def]; have := Nat.log_lt_of_lt_pow hpos.ne' h; omega

private lemma bitCostExpr_bitsToNatExpr_le (F : Type u) [Field F] (mc : ℕ → ℕ → ℕ)
    (bs : List (ULift.{u} Bool)) {k : ℕ} (hlen : bs.length ≤ k) :
    Computability.bitCostExpr F mc (bitsToNatExpr bs) ≤ 3 * (k + 2) ^ 2 := by
  suffices hfold : ∀ (xs : List (ULift.{u} Bool)) (init : ℕ),
      (init + 1) * 2 ^ xs.length ≤ 2 ^ k →
        Computability.listFoldlCost xs (ULift.up init)
          (fun acc b ↦
            if b.down = true then ULift.up (acc.down + acc.down + 1)
            else ULift.up (acc.down + acc.down))
          (fun acc b ↦
            Computability.bitLen acc.down +
              (1 + if b.down = true then
                max (Computability.bitLen (acc.down + acc.down)) 1
              else 0)) ≤
          1 + xs.length * (2 * k + 5) by
    have h0 := hfold bs 0 (by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hlen)
    have hgoal : 1 + (1 + (1 + bs.length * (2 * k + 5))) ≤ 3 * (k + 2) ^ 2 := by nlinarith
    simpa [bitsToNatExpr] using
      le_trans (Nat.add_le_add_left (Nat.add_le_add_left h0 1) 1) hgoal
  intro xs; induction xs with
  | nil => intro _ _; simp
  | cons b tl ih =>
    intro init hbound
    rw [List.length_cons, pow_succ] at hbound
    have hpow_pos : 1 ≤ 2 ^ tl.length := Nat.one_le_pow _ 2 (by decide)
    have h2init : (init + 1) * 2 ≤ 2 ^ k := by nlinarith
    have hbl1 : Computability.bitLen init ≤ k + 1 := bitLen_le_of_lt_two_pow (by omega)
    have hbl2 : Computability.bitLen (init + init) ≤ k + 1 := bitLen_le_of_lt_two_pow (by omega)
    let next : ℕ := if b.down = true then init + init + 1 else init + init
    have hnext_bound : (next + 1) * 2 ^ tl.length ≤ 2 ^ k := by
      have : next + 1 ≤ (init + 1) * 2 := by dsimp [next]; split_ifs <;> omega
      nlinarith
    have hrec := ih next hnext_bound
    have hnext_eq :
        (if b.down = true then (ULift.up (init + init + 1) : ULift.{u} ℕ)
         else ULift.up (init + init)) = ULift.up next := by
      dsimp [next]; split_ifs <;> rfl
    rw [listFoldlCost_cons_eq, List.length_cons, hnext_eq]
    have hstep :
        Computability.bitLen init +
          (1 + if b.down = true then max (Computability.bitLen (init + init)) 1 else 0) ≤
          2 * k + 4 := by
      split_ifs <;> omega
    calc
      (1 + (Computability.bitLen init + _)) + Computability.listFoldlCost tl (ULift.up next) _ _
          ≤ (1 + (2 * k + 4)) + (1 + tl.length * (2 * k + 5)) :=
        Nat.add_le_add (Nat.add_le_add_left hstep 1) hrec
      _ = 1 + (tl.length + 1) * (2 * k + 5) := by ring

/-- Dynamic bit-cost upper bound for `sampleSubsetCoinsProg` over any field `F` and modular
composition schedule `mc`. -/
theorem sampleSubsetCoinsProg_bitCost_le (F : Type u) [Field F] (mc : ℕ → ℕ → ℕ)
    (R : List ℕ) (c' k : ℕ) (coins : List Bool) :
    sampleSubsetCoinsProg.bitCost F mc (R, ((c', k), coins)) ≤
      64 * (c' + 1) * (R.length + (k + 1) ^ 2 + 1) *
        (Computability.bitLen (R.length + k + 2)) ^ 2 := by
  let B := Computability.bitLen (R.length + k + 2)
  have hB1 : 1 ≤ B := Computability.bitLen_pos _
  have hB2 : 1 ≤ B ^ 2 := by nlinarith
  let M : ℕ := (R.length + (k + 1) ^ 2 + 1) * B ^ 2
  have hM1 : 1 ≤ M := Nat.mul_pos (by omega) hB2
  let stepCost : ℕ := 32 * M
  have hiter := Computability.natIter_invariant_and_bitCost_le F mc c' stepCost
    (((R.map ULift.up, []), coins.map ULift.up))
    (fun _ st ↦ sampleSubsetStepExpr (ULift.up k) (ULift.up 0) st)
    (fun _ st ↦ st.1.1.length ≤ R.length) (by simp) ?_
  · have hprog_eq : sampleSubsetCoinsProg.bitCost F mc (R, ((c', k), coins)) =
        1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (Computability.bitLen 0 +
          (Computability.bitCostExpr F mc
            (.natIter (ULift.up c') (((R.map ULift.up, []), coins.map ULift.up))
              (fun _ st ↦ sampleSubsetStepExpr (ULift.up k) (ULift.up 0) st)) +
            (1 + 1))))))))))) := by rfl
    have hc_iter := hiter.2
    have hcM : c' ≤ c' * M := Nat.le_mul_of_pos_right c' hM1
    have hrhs : 64 * (c' + 1) * (R.length + (k + 1) ^ 2 + 1) * B ^ 2 =
        64 * (c' * M) + 64 * M := by dsimp [M]; ring
    rw [hprog_eq, Computability.bitLen_zero, hrhs]
    dsimp only [stepCost] at hc_iter
    have hexp_iter : 1 + c' * (1 + 32 * M) = 1 + c' + 32 * (c' * M) := by ring
    rw [hexp_iter] at hc_iter
    omega
  · intro i _ acc hacc
    have hbl_len_le : Computability.bitLen acc.1.1.length ≤ R.length + 1 := by
      rw [Computability.bitLen_def]
      exact Nat.add_le_add_right (le_trans (Nat.log_le_self 2 _) hacc) 1
    have hmax_len : max (Computability.bitLen acc.1.1.length) 1 ≤ R.length + 1 :=
      max_le hbl_len_le (by omega)
    have hstep_def :
        Computability.bitCostExpr F mc
          (sampleSubsetStepExpr (ULift.up k) (ULift.up 0) acc) =
          1 + (1 + (1 + (1 + (1 + (max (Computability.bitLen acc.1.1.length)
            (Computability.bitLen 0) +
            (1 + if decide (acc.1.1.length = 0) then 0
              else (min k acc.2.length + 1) +
                (Computability.bitCostExpr F mc (bitsToNatExpr (acc.2.take k)) +
                  (Computability.fastIntOpCost
                    (Computability.evalExpr F (bitsToNatExpr (acc.2.take k))).down
                    acc.1.1.length +
                    (1 + ((acc.1.1.length + 1) +
                      (1 + ((min k acc.2.length + 1) + (1 + 1))))))))))))) := by rfl
    by_cases h0 : acc.1.1.length = 0
    · refine ⟨by simp [sampleSubsetStepExpr, h0], ?_⟩
      rw [hstep_def, decide_eq_true h0, h0, Computability.bitLen_zero, max_self]
      simp only [↓reduceIte]
      dsimp only [stepCost]
      omega
    · have hinv : (Computability.evalExpr F
          (sampleSubsetStepExpr (ULift.up k) (ULift.up 0) acc)).1.1.length ≤ R.length := by
        simpa [sampleSubsetStepExpr, evalExpr_bitsToNatExpr, h0] using
          le_trans (List.length_eraseIdx_le acc.1.1 _) hacc
      refine ⟨hinv, ?_⟩
      rw [hstep_def, decide_eq_false h0, Computability.bitLen_zero, evalExpr_bitsToNatExpr]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hmin : min k acc.2.length ≤ k := min_le_left k acc.2.length
      have htake_len : (acc.2.take k).length ≤ k := List.length_take_le k acc.2
      have hbits_cost := bitCostExpr_bitsToNatExpr_le F mc (acc.2.take k) htake_len
      set val := bitsToNat ((acc.2.take k).map ULift.down)
      have hval_lt : val < 2 ^ k := by
        refine lt_of_lt_of_le (bitsToNat_lt_two_pow _) ?_
        rw [List.length_map]; exact Nat.pow_le_pow_right (by decide) htake_len
      have hbl_val : Computability.bitLen val ≤ k + 1 := bitLen_le_of_lt_two_pow hval_lt
      have hmod_cost : Computability.fastIntOpCost val acc.1.1.length ≤
          (R.length + k + 2) * B ^ 2 := by
        rw [Computability.fastIntOpCost_def]
        set L := max (Computability.bitLen val) (Computability.bitLen acc.1.1.length)
        have hL_le : L ≤ R.length + k + 2 := max_le (by omega) (by omega)
        exact Nat.mul_le_mul hL_le (Nat.pow_le_pow_left (Computability.bitLen_mono hL_le) 2)
      have hsum_pre :
          16 + max (Computability.bitLen acc.1.1.length) 1 + 2 * k + acc.1.1.length +
            3 * (k + 2) ^ 2 ≤ 31 * (R.length + (k + 1) ^ 2 + 1) := by nlinarith
      have hsum_M : 31 * (R.length + (k + 1) ^ 2 + 1) ≤ 31 * M := by
        dsimp only [M]
        rw [show 31 * ((R.length + (k + 1) ^ 2 + 1) * B ^ 2) =
          (31 * (R.length + (k + 1) ^ 2 + 1)) * B ^ 2 by ring]
        exact Nat.le_mul_of_pos_right _ hB2
      have hmod_M : (R.length + k + 2) * B ^ 2 ≤ M :=
        Nat.mul_le_mul_right _ (by nlinarith)
      dsimp only [stepCost]
      omega

/-- Quasi-linear bit-cost bound `O((c' + 1) (|R| + k + 1) (bitLen(|R| + k + 2))^2)` for
`sampleSubsetCoinsProg` whenever `k ≤ 2 * bitLen |R| + 4`. -/
theorem sampleSubsetCoinsProg_bitCost_le_of_k_le (F : Type u) [Field F] (mc : ℕ → ℕ → ℕ)
    (R : List ℕ) (c' k : ℕ) (coins : List Bool)
    (hk : k ≤ 2 * Computability.bitLen R.length + 4) :
    sampleSubsetCoinsProg.bitCost F mc (R, ((c', k), coins)) ≤
      8320 * (c' + 1) * (R.length + k + 1) *
        (Computability.bitLen (R.length + k + 2)) ^ 2 := by
  have hlog_sq : (Nat.log 2 R.length) ^ 2 ≤ 4 * R.length := by
    set ℓ := Nat.log 2 R.length
    rcases Nat.eq_zero_or_pos R.length with h0 | hpos
    · simp [ℓ, h0]
    · have h2ℓ : 2 ^ ℓ ≤ R.length := Nat.pow_log_le_self 2 hpos.ne'
      suffices ∀ m : ℕ, m ^ 2 ≤ 4 * 2 ^ m from le_trans (this ℓ) (Nat.mul_le_mul_left 4 h2ℓ)
      intro m; induction m with
      | zero => simp
      | succ m ihm =>
        rcases lt_or_ge m 3 with hm3 | hm3
        · interval_cases m <;> norm_num
        · have hpow : 4 * 2 ^ (m + 1) = 2 * (4 * 2 ^ m) := by rw [pow_succ]; ring
          have h1 : 2 * m + 1 ≤ m ^ 2 := by nlinarith
          have h2 : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
          linarith
  have hk_sq_R : (k + 1) ^ 2 ≤ 128 * (R.length + 1) := by
    rw [Computability.bitLen_def] at hk
    set ℓ := Nat.log 2 R.length
    have h1 : k + 1 ≤ 2 * ℓ + 7 := by omega
    have h2 : (k + 1) ^ 2 ≤ (2 * ℓ + 7) ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : (2 * ℓ + 7) ^ 2 ≤ 32 * ℓ ^ 2 + 49 := by
      rcases Nat.eq_zero_or_pos ℓ with h0 | hℓ_pos
      · rw [h0]; norm_num
      · have hℓ_sq : ℓ ≤ ℓ ^ 2 := by nlinarith
        have hexp : (2 * ℓ + 7) ^ 2 = 4 * ℓ ^ 2 + 28 * ℓ + 49 := by ring
        linarith
    linarith
  have hR_bound : R.length + (k + 1) ^ 2 + 1 ≤ 129 * (R.length + k + 1) := by omega
  calc
    sampleSubsetCoinsProg.bitCost F mc (R, ((c', k), coins))
        ≤ 64 * (c' + 1) * (R.length + (k + 1) ^ 2 + 1) *
            (Computability.bitLen (R.length + k + 2)) ^ 2 :=
      sampleSubsetCoinsProg_bitCost_le F mc R c' k coins
    _ ≤ 64 * (c' + 1) * (129 * (R.length + k + 1)) *
          (Computability.bitLen (R.length + k + 2)) ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hR_bound)
    _ ≤ 8320 * (c' + 1) * (R.length + k + 1) *
          (Computability.bitLen (R.length + k + 2)) ^ 2 := by
      rw [show 64 * (c' + 1) * (129 * (R.length + k + 1)) =
        8256 * (c' + 1) * (R.length + k + 1) by ring]
      exact Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 8256 ≤ 8320)))

private lemma natIterVal_const_succ {α : Type*} (n : ℕ) (init : α) (g : α → α) :
    Computability.natIterVal (n + 1) init (fun _ x ↦ g x) =
      Computability.natIterVal n (g init) (fun _ x ↦ g x) := by
  induction n with
  | zero => rfl
  | succ m ih => rw [natIterVal_succ_eq, ih, ← natIterVal_succ_eq m (g init) (fun _ x ↦ g x)]

private lemma sampleSubsetCoins_aux_append (c' k : ℕ) :
    ∀ (R : List ℕ) (acc : List ℕ) (coins : List Bool),
      (Computability.natIterVal c' ((R, acc), coins) (fun _ st ↦ sampleSubsetStep k st)).1.2 =
        sampleSubsetCoins R c' k coins ++ acc := by
  induction c' with
  | zero => intro R acc coins; simp [sampleSubsetCoins]
  | succ m ih =>
    intro R acc coins
    rw [sampleSubsetCoins_def, natIterVal_const_succ, natIterVal_const_succ]
    have hstep_eq : sampleSubsetStep k ((R, acc), coins) =
        if R.length = 0 then ((R, acc), coins)
        else
          let idx := bitsToNat (coins.take k) % R.length
          ((R.eraseIdx idx, R.getD idx 0 :: acc), coins.drop k) := by rfl
    have hstep_nil : sampleSubsetStep k ((R, []), coins) =
        if R.length = 0 then ((R, []), coins)
        else
          let idx := bitsToNat (coins.take k) % R.length
          ((R.eraseIdx idx, [R.getD idx 0]), coins.drop k) := by rfl
    rw [hstep_eq, hstep_nil]
    split_ifs with h0
    · have hnil : ∀ t a,
          (Computability.natIterVal t ((R, a), coins) (fun _ st ↦ sampleSubsetStep k st)).1.2 =
            a := by
        intro t; induction t with
        | zero => intro a; rfl
        | succ t iht =>
          intro a
          rw [natIterVal_const_succ, show sampleSubsetStep k ((R, a), coins) = ((R, a), coins) by
            simp [sampleSubsetStep, h0], iht]
      rw [hnil m acc, hnil m []]; simp
    · set idx := bitsToNat (coins.take k) % R.length
      rw [ih (R.eraseIdx idx) (R.getD idx 0 :: acc) (coins.drop k),
        ih (R.eraseIdx idx) [R.getD idx 0] (coins.drop k)]
      simp [List.append_assoc]

@[simp]
theorem sampleSubsetCoins_zero (R : List ℕ) (k : ℕ) (coins : List Bool) :
    sampleSubsetCoins R 0 k coins = [] := by
  rfl

@[simp]
theorem sampleSubsetCoins_nil (c' k : ℕ) (coins : List Bool) :
    sampleSubsetCoins [] c' k coins = [] := by
  induction c' with
  | zero => rfl
  | succ m ih =>
    rw [sampleSubsetCoins_def, natIterVal_const_succ,
      show sampleSubsetStep k (([], ([] : List ℕ)), coins) = (([], []), coins) from rfl,
      ← sampleSubsetCoins_def]
    exact ih

/-- One-step recursion equation for `sampleSubsetCoins` on non-empty `R`. -/
theorem sampleSubsetCoins_succ_of_ne_nil {R : List ℕ} (hR : R ≠ []) (c' k : ℕ)
    (coins : List Bool) :
    sampleSubsetCoins R (c' + 1) k coins =
      sampleSubsetCoins (R.eraseIdx (bitsToNat (coins.take k) % R.length)) c' k
        (coins.drop k) ++
        [R[bitsToNat (coins.take k) % R.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hR))] := by
  set idx := bitsToNat (coins.take k) % R.length
  have hlen : R.length ≠ 0 := (List.length_pos_iff.mpr hR).ne'
  have hlt : idx < R.length := Nat.mod_lt _ (List.length_pos_iff.mpr hR)
  rw [sampleSubsetCoins_def, natIterVal_const_succ,
    show sampleSubsetStep k ((R, []), coins) =
      ((R.eraseIdx idx, [R.getD idx 0]), coins.drop k) by simp [sampleSubsetStep, hlen, idx],
    sampleSubsetCoins_aux_append]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, idx]

private lemma perm_getElem_cons_eraseIdx {α : Type*} (L : List α) {i : ℕ} (hi : i < L.length) :
    L.Perm (L[i] :: L.eraseIdx i) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a tl ih =>
    rcases i with _ | j
    · exact List.Perm.refl _
    · simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      simpa [List.eraseIdx_cons_succ] using (ih hi).cons a |>.trans (List.Perm.swap _ _ _)

private lemma perm_cons_append_singleton {α : Type*} (x : α) (xs : List α) :
    (x :: xs).Perm (xs ++ [x]) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y tl ih => exact (List.Perm.swap y x tl).trans (ih.cons y)

private lemma exists_perm_sampleSubsetCoins_append (R : List ℕ) (c' k : ℕ) (coins : List Bool) :
    ∃ rest : List ℕ, R.Perm (sampleSubsetCoins R c' k coins ++ rest) := by
  induction c' generalizing R coins with
  | zero => exact ⟨R, by simp⟩
  | succ m ih =>
    by_cases hR : R = []
    · subst hR; exact ⟨[], by simp⟩
    · set idx := bitsToNat (coins.take k) % R.length
      have hlt : idx < R.length := Nat.mod_lt _ (List.length_pos_iff.mpr hR)
      obtain ⟨rest, hperm⟩ := ih (R.eraseIdx idx) (coins.drop k)
      rw [sampleSubsetCoins_succ_of_ne_nil hR m k coins]
      refine ⟨rest, (perm_getElem_cons_eraseIdx R hlt).trans ((hperm.cons R[idx]).trans ?_)⟩
      simpa only [List.cons_append] using
        (perm_cons_append_singleton R[idx]
          (sampleSubsetCoins (R.eraseIdx idx) m k (coins.drop k))).append_right rest

/-- Every output of `sampleSubsetCoins R c' k coins` is a sub-multiset (`List.Subperm`) of `R`. -/
theorem sampleSubsetCoins_subperm (R : List ℕ) (c' k : ℕ) (coins : List Bool) :
    (sampleSubsetCoins R c' k coins).Subperm R := by
  obtain ⟨rest, hperm⟩ := exists_perm_sampleSubsetCoins_append R c' k coins
  exact (List.sublist_append_left _ rest).subperm.trans hperm.symm.subperm

/-- Every element of `sampleSubsetCoins R c' k coins` belongs to `R`. -/
theorem mem_of_mem_sampleSubsetCoins {R : List ℕ} {c' k : ℕ} {coins : List Bool} {x : ℕ}
    (hx : x ∈ sampleSubsetCoins R c' k coins) : x ∈ R :=
  (sampleSubsetCoins_subperm R c' k coins).subset hx

/-- The product of `sampleSubsetCoins R c' k coins` divides `R.prod`. -/
theorem prod_sampleSubsetCoins_dvd (R : List ℕ) (c' k : ℕ) (coins : List Bool) :
    (sampleSubsetCoins R c' k coins).prod ∣ R.prod := by
  obtain ⟨rest, hperm⟩ := exists_perm_sampleSubsetCoins_append R c' k coins
  rw [hperm.prod_eq, List.prod_append]; exact dvd_mul_right _ _

/-- `sampleSubsetCoins R c' k coins` has exact length `min c' R.length`. -/
@[simp]
theorem length_sampleSubsetCoins (R : List ℕ) (c' k : ℕ) (coins : List Bool) :
    (sampleSubsetCoins R c' k coins).length = min c' R.length := by
  induction c' generalizing R coins with
  | zero => simp
  | succ m ih =>
    by_cases hR : R = []
    · subst hR; simp
    · have hlt : bitsToNat (coins.take k) % R.length < R.length :=
        Nat.mod_lt _ (List.length_pos_iff.mpr hR)
      rw [sampleSubsetCoins_succ_of_ne_nil hR m k coins, List.length_append, ih,
        List.length_eraseIdx_of_lt hlt, List.length_singleton]
      have := List.length_pos_iff.mpr hR; omega

private def splitCoinsEquiv (c' k : ℕ) :
    ((Fin k → Bool) × (Fin (c' * k) → Bool)) ≃ (Fin ((c' + 1) * k) → Bool) where
  toFun ht i :=
    if hi : i.val < k then ht.1 ⟨i.val, hi⟩
    else ht.2 ⟨i.val - k, by
      have hmul : (c' + 1) * k = c' * k + k := by ring
      have := i.isLt; omega⟩
  invFun f :=
    (fun i ↦ f ⟨i.val, by
       have hmul : (c' + 1) * k = c' * k + k := by ring
       have := i.isLt; omega⟩,
     fun j ↦ f ⟨k + j.val, by
       have hmul : (c' + 1) * k = c' * k + k := by ring
       have := j.isLt; omega⟩)
  left_inv := by
    rintro ⟨h, t⟩; ext i
    · simp [i.isLt]
    · simp [show ¬ (k + i.val < k) by omega]
  right_inv := by
    intro f; ext i; dsimp only
    split_ifs with hi
    · rfl
    · congr 1; ext; dsimp; omega

private lemma take_ofFn_splitCoinsEquiv (c' k : ℕ) (ht : (Fin k → Bool) × (Fin (c' * k) → Bool)) :
    (List.ofFn (splitCoinsEquiv c' k ht)).take k = List.ofFn ht.1 := by
  refine List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_
  · have hmul : (c' + 1) * k = c' * k + k := by ring
    simp only [List.length_take, List.length_ofFn, hmul]; omega
  · have hik : i < k := by simpa using hi₂
    simp [splitCoinsEquiv, hik]

private lemma drop_ofFn_splitCoinsEquiv (c' k : ℕ) (ht : (Fin k → Bool) × (Fin (c' * k) → Bool)) :
    (List.ofFn (splitCoinsEquiv c' k ht)).drop k = List.ofFn ht.2 := by
  refine List.ext_getElem ?_ fun j hj₁ hj₂ ↦ ?_
  · have hmul : (c' + 1) * k = c' * k + k := by ring
    simp only [List.length_drop, List.length_ofFn, hmul]; omega
  · simp [splitCoinsEquiv, show ¬ (k + j < k) by omega]

private lemma bitsToNat_ofFn_injective (k : ℕ) :
    Function.Injective (fun f : Fin k → Bool ↦ bitsToNat (List.ofFn f)) := by
  induction k with
  | zero => intro _ _ _; exact funext fun i ↦ Fin.elim0 i
  | succ k ih =>
    intro f₁ f₂ heq
    dsimp only at heq
    rw [List.ofFn_succ, List.ofFn_succ, bitsToNat_cons, bitsToNat_cons, List.length_ofFn,
      List.length_ofFn] at heq
    have hlt₁ : bitsToNat (List.ofFn fun i : Fin k ↦ f₁ i.succ) < 2 ^ k := by
      simpa using bitsToNat_lt_two_pow (List.ofFn fun i : Fin k ↦ f₁ i.succ)
    have hlt₂ : bitsToNat (List.ofFn fun i : Fin k ↦ f₂ i.succ) < 2 ^ k := by
      simpa using bitsToNat_lt_two_pow (List.ofFn fun i : Fin k ↦ f₂ i.succ)
    have h0 : f₁ 0 = f₂ 0 := by
      cases h1 : f₁ 0 <;> cases h2 : f₂ 0 <;> simp [h1, h2] at heq ⊢ <;> omega
    have htl : (fun i : Fin k ↦ f₁ i.succ) = (fun i : Fin k ↦ f₂ i.succ) :=
      ih (by rw [h0] at heq; exact Nat.add_left_cancel heq)
    ext i; exact Fin.cases h0 (fun j ↦ congrFun htl j) i

private noncomputable def bitsToNatEquiv (k : ℕ) : (Fin k → Bool) ≃ Fin (2 ^ k) :=
  Equiv.ofBijective
    (fun f ↦ ⟨bitsToNat (List.ofFn f), by simpa using bitsToNat_lt_two_pow (List.ofFn f)⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun f₁ f₂ h ↦ bitsToNat_ofFn_injective k (congrArg Fin.val h), by simp⟩)

private lemma bitsToNatEquiv_val (k : ℕ) (f : Fin k → Bool) :
    (bitsToNatEquiv k f).val = bitsToNat (List.ofFn f) := by
  rfl

private lemma card_coins_mod_eq_ge (k : ℕ) {c : ℕ} (hc : 0 < c) (r : Fin c) :
    2 ^ k / c ≤
      (Finset.univ.filter fun f : Fin k → Bool ↦ bitsToNat (List.ofFn f) % c = r.val).card := by
  have hbij :
      (Finset.univ.filter fun f : Fin k → Bool ↦ bitsToNat (List.ofFn f) % c = r.val).card =
        (Finset.univ.filter fun v : Fin (2 ^ k) ↦ v.val % c = r.val).card := by
    refine Finset.card_bij (fun f _ ↦ bitsToNatEquiv k f) ?_ ?_ ?_
    · intro f hf; simpa [bitsToNatEquiv_val] using (Finset.mem_filter.mp hf).2
    · intro _ _ _ _ h; exact (bitsToNatEquiv k).injective h
    · intro v hv
      refine ⟨(bitsToNatEquiv k).symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        (bitsToNatEquiv k).apply_symm_apply v⟩
      rw [← bitsToNatEquiv_val, (bitsToNatEquiv k).apply_symm_apply]
      exact (Finset.mem_filter.mp hv).2
  rw [hbij]
  let emb : ℕ → Fin (2 ^ k) := fun q ↦
    if hq : c * q + r.val < 2 ^ k then ⟨c * q + r.val, hq⟩ else ⟨0, Nat.two_pow_pos k⟩
  have hsub : (Finset.range (2 ^ k / c)).image emb ⊆
      Finset.univ.filter fun v : Fin (2 ^ k) ↦ v.val % c = r.val := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨q, hq, rfl⟩
    have hq_lt : q < 2 ^ k / c := Finset.mem_range.mp hq
    have hlt : c * q + r.val < 2 ^ k := by
      nlinarith [Nat.div_mul_le_self (2 ^ k) c, r.isLt]
    simp [emb, hlt, Nat.mod_eq_of_lt r.isLt]
  have hinj : Set.InjOn emb (Finset.range (2 ^ k / c)) := by
    intro q₁ hq₁ q₂ hq₂ heq
    have hq₁_lt : q₁ < 2 ^ k / c := Finset.mem_range.mp hq₁
    have hq₂_lt : q₂ < 2 ^ k / c := Finset.mem_range.mp hq₂
    have hlt₁ : c * q₁ + r.val < 2 ^ k := by nlinarith [Nat.div_mul_le_self (2 ^ k) c, r.isLt]
    have hlt₂ : c * q₂ + r.val < 2 ^ k := by nlinarith [Nat.div_mul_le_self (2 ^ k) c, r.isLt]
    have hv := congrArg Fin.val heq
    simp only [emb, hlt₁, hlt₂, ↓reduceDIte] at hv; nlinarith
  calc
    2 ^ k / c = (Finset.range (2 ^ k / c)).card := (Finset.card_range _).symm
    _ = ((Finset.range (2 ^ k / c)).image emb).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := Finset.card_le_card hsub

private def liftEraseEmb {R : List ℕ} (idx : Fin R.length) :
    Fin (R.eraseIdx idx.val).length ↪ Fin R.length where
  toFun j :=
    ⟨if j.val < idx.val then j.val else j.val + 1, by
      have hj : j.val < R.length - 1 := List.length_eraseIdx_of_lt idx.isLt ▸ j.isLt
      have := idx.isLt; split_ifs <;> omega⟩
  inj' j₁ j₂ h := by
    have hv := congrArg Fin.val h; dsimp only at hv; ext; split_ifs at hv <;> omega

private lemma liftEraseEmb_val {R : List ℕ} (idx : Fin R.length)
    (j : Fin (R.eraseIdx idx.val).length) :
    (liftEraseEmb idx j).val = if j.val < idx.val then j.val else j.val + 1 := by
  rfl

private lemma sum_subsetGoodCount_eraseIdx (R : List ℕ) {c' : ℕ} (hc' : c' + 1 ≤ R.length)
    (Q : ℕ → Prop) [DecidablePred Q] :
    (∑ idx : Fin R.length,
        (((Finset.univ : Finset (Fin (R.eraseIdx idx.val).length)).powersetCard c').filter
          fun S' ↦ Q (subsetProd (R.eraseIdx idx.val) S' * R[idx.val])).card) =
      (c' + 1) *
        (((Finset.univ : Finset (Fin R.length)).powersetCard (c' + 1)).filter
          fun S ↦ Q (subsetProd R S)).card := by
  let Pairs := (Finset.univ : Finset (Fin R.length)).sigma fun idx ↦
    (((Finset.univ : Finset (Fin (R.eraseIdx idx.val).length)).powersetCard c').filter
      fun S' ↦ Q (subsetProd (R.eraseIdx idx.val) S' * R[idx.val]))
  let GoodS := (((Finset.univ : Finset (Fin R.length)).powersetCard (c' + 1)).filter
    fun S ↦ Q (subsetProd R S))
  let Pointed := GoodS.sigma fun S ↦ S
  have hPairs : Pairs.card = _ := Finset.card_sigma _ _
  have hPointed : Pointed.card = (c' + 1) * GoodS.card := by
    rw [Finset.card_sigma]
    have hconst : ∀ S ∈ GoodS, S.card = c' + 1 := fun S hS ↦
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have hnotMem : ∀ (idx : Fin R.length) (T : Finset (Fin (R.eraseIdx idx.val).length)),
      idx ∉ T.map (liftEraseEmb idx) := by
    intro idx T; simp only [Finset.mem_map, not_exists, not_and]
    intro j _ h; have hv := congrArg Fin.val h; rw [liftEraseEmb_val] at hv
    split_ifs at hv <;> omega
  have hprod_ins : ∀ (idx : Fin R.length) (T : Finset (Fin (R.eraseIdx idx.val).length)),
      subsetProd R (insert idx (T.map (liftEraseEmb idx))) =
        subsetProd (R.eraseIdx idx.val) T * R[idx.val] := by
    intro idx T
    rw [subsetProd_def, subsetProd_def, Finset.prod_insert (hnotMem idx T), Finset.prod_map,
      mul_comm]
    congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [liftEraseEmb_val, List.getElem_eraseIdx]; split_ifs <;> rfl
  rw [← hPairs, ← hPointed]
  refine Finset.card_bij (fun p _ ↦ ⟨insert p.1 (p.2.map (liftEraseEmb p.1)), p.1⟩) ?_ ?_ ?_
  · rintro ⟨idx, S'⟩ hp
    obtain ⟨_, hS'⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hS'_card, hQ⟩ := Finset.mem_filter.mp hS'
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, ?_⟩, (hprod_ins idx S').symm ▸ hQ⟩, Finset.mem_insert_self _ _⟩
    rw [Finset.card_insert_of_notMem (hnotMem idx S'), Finset.card_map,
      (Finset.mem_powersetCard.mp hS'_card).2]
  · rintro ⟨idx₁, S₁⟩ _ ⟨idx₂, S₂⟩ _ heq
    obtain ⟨hS_eq, hidx_heq⟩ := Sigma.mk.inj_iff.mp heq
    have hidx : idx₁ = idx₂ := eq_of_heq hidx_heq
    subst hidx
    have herase := congrArg (fun X ↦ X.erase idx₁) hS_eq
    rw [Finset.erase_insert (hnotMem idx₁ S₁), Finset.erase_insert (hnotMem idx₁ S₂),
      Finset.map_inj] at herase
    exact Sigma.ext rfl (heq_of_eq herase)
  · rintro ⟨S, idx⟩ hp
    obtain ⟨hS_good, hidx_mem⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hS_card, hQ⟩ := Finset.mem_filter.mp hS_good
    have hcardS : S.card = c' + 1 := (Finset.mem_powersetCard.mp hS_card).2
    let S' : Finset (Fin (R.eraseIdx idx.val).length) :=
      Finset.univ.filter fun j ↦ liftEraseEmb idx j ∈ S.erase idx
    have hmap_eq : S'.map (liftEraseEmb idx) = S.erase idx := by
      ext x; simp only [S', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨j, hj, hxj⟩ ↦ hxj ▸ hj, fun hx ↦ ?_⟩
      have hx_ne : x.val ≠ idx.val := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hx)
      have hx_lt := x.isLt
      have hidx_lt := idx.isLt
      let j : Fin (R.eraseIdx idx.val).length :=
        ⟨if x.val < idx.val then x.val else x.val - 1, by
          rw [List.length_eraseIdx_of_lt idx.isLt]; split_ifs <;> omega⟩
      have hjx : liftEraseEmb idx j = x := by
        ext; rw [liftEraseEmb_val]; dsimp only [j]; split_ifs <;> omega
      exact ⟨j, hjx.symm ▸ hx, hjx⟩
    have hins : insert idx (S'.map (liftEraseEmb idx)) = S := by
      rw [hmap_eq, Finset.insert_erase hidx_mem]
    have hcardS' : S'.card = c' := by
      have := congrArg Finset.card hmap_eq
      rw [Finset.card_map, Finset.card_erase_of_mem hidx_mem, hcardS] at this; omega
    refine ⟨⟨idx, S'⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ idx, Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcardS'⟩, ?_⟩⟩,
      Sigma.ext hins (HEq.refl idx)⟩
    rw [← hprod_ins idx S', hins]; exact hQ

private lemma coinGoodCount_ge_prod_choose (R : List ℕ) {c' : ℕ} (hc' : c' ≤ R.length) (k : ℕ)
    (Q : ℕ → Prop) [DecidablePred Q] :
    (∏ j ∈ Finset.range c', (2 ^ k / (R.length - j))) * Nat.factorial c' *
        (((Finset.univ : Finset (Fin R.length)).powersetCard c').filter
          fun S ↦ Q (subsetProd R S)).card ≤
      (Finset.univ.filter fun coins : Fin (c' * k) → Bool ↦
        Q (sampleSubsetCoins R c' k (List.ofFn coins)).prod).card := by
  induction c' generalizing R Q with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, Nat.factorial_zero, mul_one, one_mul,
      Nat.zero_mul, Finset.powersetCard_zero, sampleSubsetCoins_zero, List.prod_nil]
    by_cases hQ : Q 1
    · refine Nat.le_trans (m := 1) ((Finset.card_filter_le _ _).trans (by simp)) ?_
      exact Finset.card_pos.mpr ⟨fun _ ↦ false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ⟩⟩
    · convert Nat.zero_le _
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro S hS; rw [Finset.mem_singleton.mp hS, subsetProd_empty]; exact hQ
  | succ m ih =>
    have hR_pos : 0 < R.length := by omega
    have hR_ne : R ≠ [] := List.ne_nil_of_length_pos hR_pos
    have hcard_split :
        (Finset.univ.filter fun coins : Fin ((m + 1) * k) → Bool ↦
          Q (sampleSubsetCoins R (m + 1) k (List.ofFn coins)).prod).card =
        (Finset.univ.filter fun ht : (Fin k → Bool) × (Fin (m * k) → Bool) ↦
          Q (sampleSubsetCoins R (m + 1) k
            (List.ofFn (splitCoinsEquiv m k ht))).prod).card := by
      refine Finset.card_bij (fun coins _ ↦ (splitCoinsEquiv m k).symm coins) ?_ ?_ ?_
      · intro coins hc; simpa using (Finset.mem_filter.mp hc).2
      · intro _ _ _ _ h; exact (splitCoinsEquiv m k).symm.injective h
      · intro ht hht
        exact ⟨splitCoinsEquiv m k ht,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hht).2⟩,
          (splitCoinsEquiv m k).symm_apply_apply ht⟩
    rw [hcard_split]
    let S_all := Finset.univ.filter fun ht : (Fin k → Bool) × (Fin (m * k) → Bool) ↦
      Q (sampleSubsetCoins R (m + 1) k (List.ofFn (splitCoinsEquiv m k ht))).prod
    have hpart : S_all.card =
        ∑ idx : Fin R.length,
          (Finset.univ.filter fun h : Fin k → Bool ↦
            bitsToNat (List.ofFn h) % R.length = idx.val).card *
          (Finset.univ.filter fun t : Fin (m * k) → Bool ↦
            Q ((sampleSubsetCoins (R.eraseIdx idx.val) m k (List.ofFn t)).prod *
              R[idx.val])).card := by
      have hfib : S_all.card = ∑ idx : Fin R.length,
          (S_all.filter fun ht ↦ bitsToNat (List.ofFn ht.1) % R.length = idx.val).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext ht; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter,
            true_and]
          exact ⟨fun hmem ↦ ⟨⟨_, Nat.mod_lt _ hR_pos⟩, hmem, rfl⟩, fun ⟨_, hmem, _⟩ ↦ hmem⟩
        · intro i _ j _ hij; refine Finset.disjoint_left.mpr fun ht h₁ h₂ ↦ hij ?_
          ext; exact (Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2
      rw [hfib]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      have heq_set : (S_all.filter fun ht ↦ bitsToNat (List.ofFn ht.1) % R.length = idx.val) =
          (Finset.univ.filter fun h : Fin k → Bool ↦
            bitsToNat (List.ofFn h) % R.length = idx.val) ×ˢ
          (Finset.univ.filter fun t : Fin (m * k) → Bool ↦
            Q ((sampleSubsetCoins (R.eraseIdx idx.val) m k (List.ofFn t)).prod * R[idx.val])) := by
        ext ⟨h, t⟩
        simp only [S_all, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        rw [sampleSubsetCoins_succ_of_ne_nil hR_ne m k (List.ofFn (splitCoinsEquiv m k (h, t))),
          take_ofFn_splitCoinsEquiv, drop_ofFn_splitCoinsEquiv, List.prod_append,
          List.prod_singleton]
        exact ⟨fun ⟨hQ, hmod⟩ ↦ ⟨hmod, by simpa [hmod] using hQ⟩,
          fun ⟨hmod, hQ⟩ ↦ ⟨by simpa [hmod] using hQ, hmod⟩⟩
      rw [heq_set, Finset.card_product]
    change _ ≤ S_all.card
    rw [hpart]
    have hstep_sum :
        ∑ idx : Fin R.length,
          (2 ^ k / R.length) *
            ((∏ j ∈ Finset.range m, (2 ^ k / (R.length - 1 - j))) * Nat.factorial m *
              (((Finset.univ : Finset (Fin (R.eraseIdx idx.val).length)).powersetCard m).filter
                fun S' ↦ Q (subsetProd (R.eraseIdx idx.val) S' * R[idx.val])).card) ≤
        ∑ idx : Fin R.length,
          (Finset.univ.filter fun h : Fin k → Bool ↦
            bitsToNat (List.ofFn h) % R.length = idx.val).card *
          (Finset.univ.filter fun t : Fin (m * k) → Bool ↦
            Q ((sampleSubsetCoins (R.eraseIdx idx.val) m k (List.ofFn t)).prod *
              R[idx.val])).card := by
      refine Finset.sum_le_sum fun idx _ ↦ Nat.mul_le_mul (card_coins_mod_eq_ge k hR_pos idx) ?_
      have hlen_er : (R.eraseIdx idx.val).length = R.length - 1 :=
        List.length_eraseIdx_of_lt idx.isLt
      simpa [hlen_er] using ih (R.eraseIdx idx.val) (by omega) (fun P' ↦ Q (P' * R[idx.val]))
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_subsetGoodCount_eraseIdx R hc' Q] at hstep_sum
    have hprod_succ :
        (2 ^ k / R.length) * (∏ j ∈ Finset.range m, (2 ^ k / (R.length - 1 - j))) =
          ∏ j ∈ Finset.range (m + 1), (2 ^ k / (R.length - j)) := by
      rw [Finset.prod_range_succ', Nat.sub_zero, mul_comm]
      congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Nat.sub_sub, add_comm]
    have hlhs :
        (∏ j ∈ Finset.range (m + 1), (2 ^ k / (R.length - j))) * Nat.factorial (m + 1) *
          (((Finset.univ : Finset (Fin R.length)).powersetCard (m + 1)).filter
            fun S ↦ Q (subsetProd R S)).card =
        (2 ^ k / R.length) *
          ((∏ j ∈ Finset.range m, (2 ^ k / (R.length - 1 - j))) * Nat.factorial m *
            ((m + 1) * (((Finset.univ : Finset (Fin R.length)).powersetCard (m + 1)).filter
              fun S ↦ Q (subsetProd R S)).card)) := by
      rw [← hprod_succ, Nat.factorial_succ]; ring
    exact hlhs ▸ hstep_sum

private lemma prod_range_sub_eq_choose_mul_factorial (c c' : ℕ) (hc' : c' ≤ c) :
    ∏ j ∈ Finset.range c', (c - j) = Nat.choose c c' * Nat.factorial c' := by
  induction c' generalizing c with
  | zero => simp
  | succ m ih =>
    rcases c with _ | c₀; · omega
    rw [Finset.prod_range_succ', Nat.sub_zero,
      show (∏ j ∈ Finset.range m, (c₀ + 1 - (j + 1))) = ∏ j ∈ Finset.range m, (c₀ - j) from
        Finset.prod_congr rfl fun j _ ↦ Nat.succ_sub_succ_eq_sub c₀ j,
      ih c₀ (by omega)]
    calc
      c₀.choose m * m.factorial * (c₀ + 1) = ((c₀ + 1) * c₀.choose m) * m.factorial := by ring
      _ = ((c₀ + 1).choose (m + 1) * (m + 1)) * m.factorial := by rw [Nat.add_one_mul_choose_eq]
      _ = (c₀ + 1).choose (m + 1) * (m + 1).factorial := by rw [Nat.factorial_succ]; ring

/-- General fair-coin probability transfer lower bound: for any predicate `Q : ℕ → Prop` on the
sampled subset product, `c' ≤ R.length`, and `(R.length : ℝ) ≤ (2 : ℝ) ^ k`, the fair-coin
success probability of `sampleSubsetCoins R c' k` is at least `(1 - c' * |R| / 2^k)` times the
uniform `c'`-subset success probability. -/
theorem sampleSubsetCoins_prob_transfer (R : List ℕ) {c' k : ℕ} (hc' : c' ≤ R.length)
    (hk_ge : (R.length : ℝ) ≤ (2 : ℝ) ^ k) (Q : ℕ → Prop) [DecidablePred Q] :
    let Ω := Finset.powersetCard c' (Finset.univ : Finset (Fin R.length))
    (1 - (c' : ℝ) * (R.length : ℝ) / (2 : ℝ) ^ k) *
        (((Ω.filter fun S ↦ Q (subsetProd R S)).card : ℝ) / (Ω.card : ℝ)) ≤
      ((Finset.univ.filter fun coins : Fin (c' * k) → Bool ↦
        Q (sampleSubsetCoins R c' k (List.ofFn coins)).prod).card : ℝ) /
        (2 : ℝ) ^ (c' * k) := by
  intro Ω
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
  have hcount : ((∏ j ∈ Finset.range c', (2 ^ k / (R.length - j)) : ℕ) : ℝ) *
      (Nat.factorial c' : ℝ) * ((Ω.filter fun S ↦ Q (subsetProd R S)).card : ℝ) ≤
      ((Finset.univ.filter fun coins : Fin (c' * k) → Bool ↦
        Q (sampleSubsetCoins R c' k (List.ofFn coins)).prod).card : ℝ) := by
    exact_mod_cast coinGoodCount_ge_prod_choose R hc' k Q
  have hprod_ge :
      (1 - (R.length : ℝ) / (2 : ℝ) ^ k) ^ c' * ((2 : ℝ) ^ k) ^ c' ≤
        ((∏ j ∈ Finset.range c', (2 ^ k / (R.length - j)) : ℕ) : ℝ) *
          (∏ j ∈ Finset.range c', ((R.length - j : ℕ) : ℝ)) := by
    have hbase_nn : 0 ≤ (1 - (R.length : ℝ) / (2 : ℝ) ^ k) * (2 : ℝ) ^ k :=
      mul_nonneg (sub_nonneg.mpr ((div_le_one h2k_pos).mpr hk_ge)) h2k_pos.le
    suffices hind : ∀ t ≤ R.length,
        ((1 - (R.length : ℝ) / (2 : ℝ) ^ k) * (2 : ℝ) ^ k) ^ t ≤
          ∏ j ∈ Finset.range t,
            (((2 ^ k / (R.length - j) : ℕ) : ℝ) * ((R.length - j : ℕ) : ℝ)) by
      have ht := hind c' hc'
      rwa [mul_pow, Finset.prod_mul_distrib, ← Nat.cast_prod] at ht
    intro t; induction t with
    | zero => intro _; simp
    | succ t iht =>
      intro ht_le
      rw [pow_succ, Finset.prod_range_succ]
      set m := R.length - t
      have hm_le : m ≤ R.length := Nat.sub_le R.length t
      have hdiv_mod : (2 ^ k / m) * m + 2 ^ k % m = 2 ^ k := by
        rw [mul_comm]; exact Nat.div_add_mod (2 ^ k) m
      have hmod_lt : 2 ^ k % m < R.length := lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hm_le
      have hreal : (2 : ℝ) ^ k ≤ ((2 ^ k / m : ℕ) : ℝ) * (m : ℝ) + (R.length : ℝ) := by
        exact_mod_cast (show 2 ^ k ≤ (2 ^ k / m) * m + R.length by omega)
      have hfac : (1 - (R.length : ℝ) / (2 : ℝ) ^ k) * (2 : ℝ) ^ k ≤
          ((2 ^ k / m : ℕ) : ℝ) * (m : ℝ) := by
        have heq : (1 - (R.length : ℝ) / (2 : ℝ) ^ k) * (2 : ℝ) ^ k =
            (2 : ℝ) ^ k - (R.length : ℝ) := by field_simp [h2k_pos.ne']
        linarith
      exact mul_le_mul (iht (by omega)) hfac hbase_nn
        (Finset.prod_nonneg fun _ _ ↦ by positivity)
  have hchoose_prod : (∏ j ∈ Finset.range c', ((R.length - j : ℕ) : ℝ)) =
      (Ω.card : ℝ) * (Nat.factorial c' : ℝ) := by
    have := prod_range_sub_eq_choose_mul_factorial R.length c' hc'
    have hΩ : Ω.card = Nat.choose R.length c' := by simp [Ω]
    rw [hΩ]; exact_mod_cast this
  have hbern := sub_pow_ge_pow_sub_mul (a := 1) (b := (R.length : ℝ) / (2 : ℝ) ^ k)
    (div_nonneg (Nat.cast_nonneg _) h2k_pos.le) ((div_le_one h2k_pos).mpr hk_ge) le_rfl c'
  rw [one_pow, ← mul_div_assoc] at hbern
  have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) := by
    have : 0 < Ω.card := by
      rw [Finset.card_powersetCard, Finset.card_fin]; exact Nat.choose_pos hc'
    exact_mod_cast this
  have h2ck_pos : (0 : ℝ) < (2 : ℝ) ^ (c' * k) := pow_pos (by norm_num) _
  rw [show ((2 : ℝ) ^ k) ^ c' = (2 : ℝ) ^ (c' * k) by rw [← pow_mul, mul_comm],
    hchoose_prod] at hprod_ge
  have h1 := le_trans (mul_le_mul_of_nonneg_right hbern h2ck_pos.le) hprod_ge
  have h2 := mul_le_mul_of_nonneg_right h1
    (Nat.cast_nonneg (α := ℝ) (Ω.filter fun S ↦ Q (subsetProd R S)).card)
  have h3 := mul_le_mul_of_nonneg_left hcount hΩ_pos.le
  rw [mul_div_assoc', div_le_div_iff₀ hΩ_pos h2ck_pos]
  linarith [show ((∏ j ∈ Finset.range c', (2 ^ k / (R.length - j)) : ℕ) : ℝ) *
      ((Ω.card : ℝ) * (Nat.factorial c' : ℝ)) *
      ((Ω.filter fun S ↦ Q (subsetProd R S)).card : ℝ) =
      (Ω.card : ℝ) * (((∏ j ∈ Finset.range c', (2 ^ k / (R.length - j)) : ℕ) : ℝ) *
        (Nat.factorial c' : ℝ) * ((Ω.filter fun S ↦ Q (subsetProd R S)).card : ℝ)) by ring]

/-- Fair-coin subset-sampling degree-extraction bound: under the hypotheses of
`shrink_R_recursive_step`, for `k = 2 * Computability.bitLen R.length + 4` and `m = c' * k`, at
least a `1 / 8` fraction of fair-coin vectors `coins : Fin m → Bool` satisfy
`deg(monicGcd(X^(|F|^(sampleSubsetCoins R c' k (List.ofFn coins)).prod) - X, w)) ≥ d / 8`. -/
theorem sampleSubsetCoins_prob_ge_one_eighth {F : Type*} [Field F] [Fintype F]
    {n P : ℕ} (hn : 2 ≤ n) {R : List ℕ} (hR_prime : ∀ r ∈ R, r.Prime)
    (hR_prod : R.prod = P) {w : F[X]} (hw_mon : w.Monic) (hw_sq : Squarefree w)
    (hw_deg : w.natDegree ≤ n) (hw_dvd : ∀ u : F[X], Irreducible u → u ∣ w → u.natDegree ∣ P)
    (hR_len : 4 * (Real.logb 2 (n : ℝ)) ^ 2 ≤ (R.length : ℝ)) :
    let p := shrinkProbParam n
    let c' := ⌈p * (R.length : ℝ)⌉₊
    let k := 2 * Computability.bitLen R.length + 4
    let m := c' * k
    1 / 8 ≤
      ((Finset.univ.filter fun coins : Fin m → Bool ↦
        (w.natDegree : ℝ) / 8 ≤
          ((Computability.monicGcd
            (X ^ (Fintype.card F ^ (sampleSubsetCoins R c' k (List.ofFn coins)).prod) - X)
            w).natDegree : ℝ)).card : ℝ) /
        (2 : ℝ) ^ m := by
  classical
  intro p c' k m
  have hL1 : 1 ≤ Real.logb 2 (n : ℝ) := by
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num)
      (show (2 : ℝ) ≤ n by exact_mod_cast hn)
    rwa [Real.logb_self_eq_one (by norm_num)] at this
  have hp_hi : p < 1 := shrinkProbParam_lt_one hn
  have hc4 : (4 : ℝ) ≤ (R.length : ℝ) := by nlinarith
  have hc'_le : c' ≤ R.length := Nat.ceil_le.mpr (by nlinarith)
  have hc_lt_pow : R.length < 2 ^ Computability.bitLen R.length := by
    rw [Computability.bitLen_def]
    exact Nat.lt_pow_succ_log_self (by decide) R.length
  have h16c2 : 16 * R.length ^ 2 ≤ 2 ^ k := by
    have hpow_k : 2 ^ k = 16 * (2 ^ Computability.bitLen R.length) ^ 2 := by
      dsimp [k]; rw [pow_add, mul_comm 2 _, pow_mul]; ring
    rw [hpow_k]
    exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hc_lt_pow.le 2)
  have h16c2_real : 16 * (R.length : ℝ) ^ 2 ≤ (2 : ℝ) ^ k := by exact_mod_cast h16c2
  have hk_ge : (R.length : ℝ) ≤ (2 : ℝ) ^ k := by nlinarith
  let Q : ℕ → Prop := fun P' ↦
    (w.natDegree : ℝ) / 8 ≤
      ((Computability.monicGcd (X ^ (Fintype.card F ^ P') - X) w).natDegree : ℝ)
  have htrans := sampleSubsetCoins_prob_transfer R hc'_le hk_ge Q
  obtain ⟨_, h7⟩ := shrink_R_recursive_step_one_seventh hn hR_prime hR_prod hw_mon
    hw_sq hw_deg hw_dvd hR_len
  have hfactor : 15 / 16 ≤ 1 - (c' : ℝ) * (R.length : ℝ) / (2 : ℝ) ^ k := by
    have hc'_r : (c' : ℝ) ≤ R.length := by exact_mod_cast hc'_le
    have hcc' : (c' : ℝ) * (R.length : ℝ) ≤ (R.length : ℝ) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) R.length]
    have hdiv : (c' : ℝ) * (R.length : ℝ) / (2 : ℝ) ^ k ≤ 1 / 16 := by
      rw [div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) k)]; linarith
    linarith
  have hprod : (1 / 8 : ℝ) ≤
      (1 - (c' : ℝ) * (R.length : ℝ) / (2 : ℝ) ^ k) *
        ((((Finset.powersetCard c' (Finset.univ : Finset (Fin R.length))).filter
          fun S ↦ Q (subsetProd R S)).card : ℝ) /
          ((Finset.powersetCard c' (Finset.univ : Finset (Fin R.length))).card : ℝ)) := by
    exact le_trans (by norm_num : (1 / 8 : ℝ) ≤ (15 / 16 : ℝ) * (1 / 7 : ℝ))
      (mul_le_mul hfactor h7 (by norm_num) (by linarith))
  exact le_trans hprod htrans

end FairCoinSampler

end Papers.arxiv_2511_10851
