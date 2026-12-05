module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and Lajos Soukup, "Any fully graphic region of degree
sequences can be sampled rapidly", arXiv:2511.13564 (v1), https://arxiv.org/abs/2511.13564v1.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2511_13564/README.md. -/

public import Papers.arxiv_2511_13564.MainStability
public import Papers.arxiv_2511_13564.RegionDiscriminant
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strengthened Greenhill–Sfragara Region (Section 2.6)

Formalizes Section 2.6 (`\label{sec:apply}`, lines 1199–1224) of Erdős–Lippner–Nevo–Soukup
(`arXiv:2511.13564v1`) under standard Lean axioms: derives the exact upper bound
$n < \frac{1}{8(1 - \sqrt{1 - \varepsilon})^2} \le \frac{1}{2\varepsilon^2}$
for non-fully-graphic simple regions satisfying $2 \le c_2$ and
$3 \le c_1 \le \sqrt{(1 - \varepsilon)\Sigma}$ directly from `RegionDiscriminant` and
Erdős–Gallai failure of `legSeq`, deduces that the region $\mathbb{D}[\varphi_{GS+}]$ is fully
graphic and $P$-stable (Theorem 2.22), and gives a concrete `[Nontrivial]`
non-vacuity witness on `Fin 8`.

## Main declarations

* `Papers.arxiv_2511_13564.not_isFullyGraphic_greenhillSfragaraPlus_bound`: `\label{eq:main-gs2}`.
* `Papers.arxiv_2511_13564.isFullyGraphic_greenhillSfragaraPlus`,
  `Papers.arxiv_2511_13564.greenhillSfragaraPlusRegion`,
  `Papers.arxiv_2511_13564.isPStable_greenhillSfragaraPlus`: Theorem 2.22.
* `Papers.arxiv_2511_13564.greenhillSfragaraPlus_fin8_witness`: concrete `[Nontrivial]`
  non-vacuity witness on `Fin 8`.

## Source correspondence

`p-stable-final.tex` (`arXiv:2511.13564v1`, Section 2.6,
lines 1199–1224):
* Bound `\label{eq:main-gs2}` (lines 1213–1220): `not_isFullyGraphic_greenhillSfragaraPlus_bound`.
* Theorem 2.22 (`\label{th:SF+}`, lines 1203–1209): `isFullyGraphic_greenhillSfragaraPlus`,
  `greenhillSfragaraPlusRegion`, `isPStable_greenhillSfragaraPlus`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_13564

open Finset SimpleGraph

/-! ### Erdős–Gallai sum bound for non-graphical extremal sequences -/

section GreenhillSfragaraPlus

private lemma sum_val_lt_add_ge {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin n → M) (k : ℕ) :
    (∑ i : Fin n with i.1 < k, f i) + (∑ i : Fin n with k ≤ i.1, f i) = ∑ i : Fin n, f i := by
  have hfilter : (Finset.univ.filter fun i : Fin n ↦ k ≤ i.1) =
      (Finset.univ.filter fun i : Fin n ↦ ¬ i.1 < k) := by
    ext i; simp [not_lt]
  rw [hfilter]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < k) f

private lemma card_val_lt {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < k).card = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkn : k < n := by omega
    have hsplit : (Finset.univ.filter fun i : Fin n ↦ i.1 < k + 1) =
        insert ⟨k, hkn⟩ (Finset.univ.filter fun i : Fin n ↦ i.1 < k) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hsplit, Finset.card_insert_of_notMem (by simp), ih (by omega)]

private lemma card_val_ge {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ k ≤ i.1).card = n - k := by
  have htot := sum_val_lt_add_ge (fun _ : Fin n ↦ (1 : ℕ)) k
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at htot
  rw [card_val_lt hk] at htot
  omega

private lemma sum_min_legSeq_ge {n σ c₁ c₂ k : ℕ} (hc₁₂ : c₂ < c₁) (hc₂_lt_k : c₂ < k)
    (hk_le_q : k ≤ (σ - n * c₂) / (c₁ - c₂)) (hqn : (σ - n * c₂) / (c₁ - c₂) < n) :
    ∑ i : Fin n with k ≤ i.1, min k (legSeq n σ c₁ c₂ i) =
      ((σ - n * c₂) / (c₁ - c₂) - k) * min k c₁ +
        min k (c₂ + (σ - n * c₂) % (c₁ - c₂)) +
        (n - 1 - (σ - n * c₂) / (c₁ - c₂)) * c₂ := by
  set q := (σ - n * c₂) / (c₁ - c₂)
  set rem := (σ - n * c₂) % (c₁ - c₂)
  have hsub : (Finset.univ.filter fun i : Fin n ↦ k ≤ i.1) =
      ((Finset.univ.filter fun i : Fin n ↦ k ≤ i.1 ∧ i.1 < q) ∪ {⟨q, hqn⟩}) ∪
        (Finset.univ.filter fun i : Fin n ↦ q + 1 ≤ i.1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  have hd1 : Disjoint (Finset.univ.filter fun i : Fin n ↦ k ≤ i.1 ∧ i.1 < q) {⟨q, hqn⟩} := by
    simp
  have hd2 : Disjoint ((Finset.univ.filter fun i : Fin n ↦ k ≤ i.1 ∧ i.1 < q) ∪ {⟨q, hqn⟩})
      (Finset.univ.filter fun i : Fin n ↦ q + 1 ≤ i.1) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Fin.ext_iff] at hi1 hi2
    omega
  have hc1_card : (Finset.univ.filter fun i : Fin n ↦ k ≤ i.1 ∧ i.1 < q).card = q - k := by
    have hu : (Finset.univ.filter fun i : Fin n ↦ i.1 < q) =
        (Finset.univ.filter fun i : Fin n ↦ i.1 < k) ∪
          (Finset.univ.filter fun i : Fin n ↦ k ≤ i.1 ∧ i.1 < q) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
    have hd : Disjoint (Finset.univ.filter fun i : Fin n ↦ i.1 < k)
        (Finset.univ.filter fun i : Fin n ↦ k ≤ i.1 ∧ i.1 < q) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hcc := congrArg Finset.card hu
    rw [Finset.card_union_of_disjoint hd, card_val_lt (hk_le_q.trans hqn.le),
      card_val_lt hqn.le] at hcc
    omega
  have hc3_card : (Finset.univ.filter fun i : Fin n ↦ q + 1 ≤ i.1).card = n - 1 - q := by
    rw [card_val_ge (by omega)]; omega
  rw [hsub, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
  have hs1 : ∑ i : Fin n with k ≤ i.1 ∧ i.1 < q, min k (legSeq n σ c₁ c₂ i) =
      (q - k) * min k c₁ := by
    have hcon : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1 ∧ i.1 < q),
        min k (legSeq n σ c₁ c₂ i) = min k c₁ := fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [legSeq_apply_of_lt hc₁₂ i]
      change min k (if i.1 < q then c₁ else if i.1 = q then c₂ + rem else c₂) = min k c₁
      simp [hi.2]
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, hc1_card, smul_eq_mul]
  have hs2 : min k (legSeq n σ c₁ c₂ ⟨q, hqn⟩) = min k (c₂ + rem) := by
    rw [legSeq_apply_of_lt hc₁₂ ⟨q, hqn⟩]
    change min k (if q < q then c₁ else if q = q then c₂ + rem else c₂) = _
    simp
  have hs3 : ∑ i : Fin n with q + 1 ≤ i.1, min k (legSeq n σ c₁ c₂ i) = (n - 1 - q) * c₂ := by
    have hcon : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ q + 1 ≤ i.1),
        min k (legSeq n σ c₁ c₂ i) = c₂ := fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [legSeq_apply_of_lt hc₁₂ i]
      change min k (if i.1 < q then c₁ else if i.1 = q then c₂ + rem else c₂) = c₂
      have h1 : ¬ i.1 < q := by omega
      have h2 : i.1 ≠ q := by omega
      simp only [h1, ↓reduceIte, h2]
      exact Nat.min_eq_right hc₂_lt_k.le
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, hc3_card, smul_eq_mul]
  rw [hs1, hs2, hs3]

private lemma sigma_lt_sq_add_of_not_isErdosGallai_legSeq {n σ c₁ c₂ : ℕ}
    (hc₁₂ : c₂ < c₁) (hc₁ : c₁ < n) (hlow : n * c₂ ≤ σ) (hhigh : σ ≤ n * c₁)
    (hσ_even : Even σ) (hnleg : ¬ IsErdosGallai (legSeq n σ c₁ c₂)) :
    σ < c₁ ^ 2 + c₁ := by
  let L := legSeq n σ c₁ c₂
  have hL_anti : Antitone L := antitone_legSeq n σ c₁ c₂
  have hL_sum : ∑ i, L i = σ := sum_legSeq hc₁₂.le hlow hhigh
  have hL_bounds : ∀ i, c₂ ≤ L i ∧ L i ≤ c₁ := fun i ↦ legSeq_bounds n σ hc₁₂.le i
  rw [isErdosGallai_iff] at hnleg
  push Not at hnleg
  obtain ⟨k, hk1, hkn, hk_fail⟩ := hnleg hL_anti (hL_sum.symm ▸ hσ_even)
    fun i ↦ (hL_bounds i).2.trans_lt hc₁
  have hk_pref : ∑ i : Fin n with i.1 < k, L i ≤ k * c₁ := by
    calc ∑ i : Fin n with i.1 < k, L i ≤ ∑ i : Fin n with i.1 < k, c₁ :=
          Finset.sum_le_sum fun i _ ↦ (hL_bounds i).2
      _ = k * c₁ := by rw [Finset.sum_const, card_val_lt hkn, smul_eq_mul]
  have hk_le_c₁ : k ≤ c₁ := by
    by_contra hgt
    have hc₁_lt : c₁ + 1 ≤ k := by omega
    have hk_prod : k * c₁ ≤ k * (k - 1) := Nat.mul_le_mul_left k (by omega)
    exact not_le_of_gt hk_fail (hk_pref.trans (hk_prod.trans (Nat.le_add_right _ _)))
  have hc₂_lt_k : c₂ < k := by
    by_contra hle
    have hkc : k ≤ c₂ := by omega
    have hsuff : (n - k) * k ≤ ∑ i : Fin n with k ≤ i.1, min k (L i) := by
      calc (n - k) * k = ∑ i : Fin n with k ≤ i.1, k := by
            rw [Finset.sum_const, card_val_ge hkn, smul_eq_mul]
        _ ≤ ∑ i : Fin n with k ≤ i.1, min k (L i) := Finset.sum_le_sum fun i _ ↦
            le_min le_rfl (hkc.trans (hL_bounds i).1)
    have htot : k * c₁ ≤ k * (k - 1) + (n - k) * k := by
      have hc1_le : c₁ ≤ n - 1 := by omega
      have h1 : k * (k - 1) + (n - k) * k = k * (n - 1) := by
        zify [hk1, hkn, show 1 ≤ n by omega]; ring
      rw [h1]
      exact Nat.mul_le_mul_left k hc1_le
    dsimp only [L] at hk_pref hsuff
    exact not_le_of_gt hk_fail (hk_pref.trans (htot.trans (Nat.add_le_add_left hsuff _)))
  set q := (σ - n * c₂) / (c₁ - c₂)
  set rem := (σ - n * c₂) % (c₁ - c₂)
  have hrem_lt : rem < c₁ - c₂ := Nat.mod_lt _ (by omega)
  have hdiv : (c₁ - c₂) * q + rem = σ - n * c₂ := Nat.div_add_mod _ _
  have hqn : q < n := by
    by_contra hnq
    have hnq' : n ≤ q := by omega
    have hL_eq : ∀ i : Fin n, L i = c₁ := fun i ↦ by
      dsimp only [L]
      rw [legSeq_apply_of_lt hc₁₂ i]
      have hiq : i.1 < (σ - n * c₂) / (c₁ - c₂) := lt_of_lt_of_le i.2 hnq'
      change (if i.1 < (σ - n * c₂) / (c₁ - c₂) then c₁
        else if i.1 = (σ - n * c₂) / (c₁ - c₂) then c₂ + (σ - n * c₂) % (c₁ - c₂) else c₂) = c₁
      simp [hiq]
    have hp : ∑ i : Fin n with i.1 < k, L i = k * c₁ := by
      rw [Finset.sum_congr rfl fun i _ ↦ hL_eq i, Finset.sum_const, card_val_lt hkn, smul_eq_mul]
    have hs : ∑ i : Fin n with k ≤ i.1, min k (L i) = (n - k) * k := by
      have hcon : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1), min k (L i) = k :=
        fun i _ ↦ by rw [hL_eq i, Nat.min_eq_left hk_le_c₁]
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, card_val_ge hkn, smul_eq_mul]
    have htot : k * c₁ ≤ k * (k - 1) + (n - k) * k := by
      have h1 : k * (k - 1) + (n - k) * k = k * (n - 1) := by
        zify [hk1, hkn, show 1 ≤ n by omega]; ring
      rw [h1]
      exact Nat.mul_le_mul_left k (by omega)
    dsimp only [L] at hp hs
    rw [hp, hs] at hk_fail
    exact not_le_of_gt hk_fail htot
  by_cases hq_lt_k : q < k
  · have hsuff_eq : ∑ i : Fin n with k ≤ i.1, L i = (n - k) * c₂ := by
      have hcon : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1), L i = c₂ := fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        dsimp only [L]; rw [legSeq_apply_of_lt hc₁₂ i]
        change (if i.1 < q then c₁ else if i.1 = q then c₂ + rem else c₂) = c₂
        have h1 : ¬ i.1 < q := by omega
        have h2 : i.1 ≠ q := by omega
        simp [h1, h2]
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, card_val_ge hkn, smul_eq_mul]
    have hsuff_min : ∑ i : Fin n with k ≤ i.1, min k (L i) = (n - k) * c₂ := by
      have hcon : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1), min k (L i) = c₂ :=
        fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          dsimp only [L]; rw [legSeq_apply_of_lt hc₁₂ i]
          change min k (if i.1 < q then c₁ else if i.1 = q then c₂ + rem else c₂) = c₂
          have h1 : ¬ i.1 < q := by omega
          have h2 : i.1 ≠ q := by omega
          simp only [h1, ↓reduceIte, h2]
          exact Nat.min_eq_right hc₂_lt_k.le
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, card_val_ge hkn, smul_eq_mul]
    rw [hsuff_min] at hk_fail
    have hσ_eq : σ = (∑ i : Fin n with i.1 < k, L i) + (n - k) * c₂ := by
      rw [← hL_sum, ← hsuff_eq, sum_val_lt_add_ge L k]
    have hlt_z : (σ : ℤ) < (c₁ : ℤ) ^ 2 + c₁ := by
      have hfail_z : (k : ℤ) * ((k : ℤ) - 1) + ((n : ℤ) - k) * c₂ <
          (∑ i : Fin n with i.1 < k, (L i : ℤ)) := by
        have h := hk_fail
        have hc : ((k * (k - 1) + (n - k) * c₂ : ℕ) : ℤ) =
            (k : ℤ) * ((k : ℤ) - 1) + ((n : ℤ) - k) * c₂ := by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk1, Nat.cast_sub hkn]
          simp
        rw [← hc]
        exact_mod_cast h
      have hpref_z : (∑ i : Fin n with i.1 < k, (L i : ℤ)) ≤ (k : ℤ) * c₁ := by
        exact_mod_cast hk_pref
      have hσ_z : (σ : ℤ) = (∑ i : Fin n with i.1 < k, (L i : ℤ)) + ((n : ℤ) - k) * c₂ := by
        have h := hσ_eq
        rw [← Nat.cast_sub hkn]
        exact_mod_cast h
      nlinarith [show ((c₁ : ℤ) - k) ^ 2 ≥ 0 by positivity,
        show (k : ℤ) ≤ c₁ by exact_mod_cast hk_le_c₁]
    exact_mod_cast hlt_z
  · have hk_le_q : k ≤ q := by omega
    have hc₂_lt_q : c₂ < q := hc₂_lt_k.trans_le hk_le_q
    have hp_k : ∑ i : Fin n with i.1 < k, L i = k * c₁ := by
      have h := prefix_sum_legSeq_of_lt (n := n) (σ := σ) hc₁₂ hkn
      split_ifs at h with hk'
      · exact h
      · exact False.elim (hk' hk_le_q)
    have hp_q : ∑ i : Fin n with i.1 < q, L i = q * c₁ := by
      have h := prefix_sum_legSeq_of_lt (n := n) (σ := σ) hc₁₂ hqn.le
      split_ifs at h with hq'
      · exact h
      · exact False.elim (hq' le_rfl)
    have hq_fail : ¬ IsErdosGallaiPrefix L q := by
      intro hq_ok
      have h_q := hq_ok
      rw [isErdosGallaiPrefix_iff] at h_q
      have hq_le_c₁ : q ≤ c₁ := by
        by_contra hq_gt
        have hqc₁ : c₁ + 1 ≤ q := by omega
        have hk_rhs : ∑ i : Fin n with k ≤ i.1, min k (L i) =
            (q - k) * min k c₁ + min k (c₂ + rem) + (n - 1 - q) * c₂ :=
          sum_min_legSeq_ge hc₁₂ hc₂_lt_k hk_le_q hqn
        rw [Nat.min_eq_left hk_le_c₁] at hk_rhs
        have h_z : (k : ℤ) * c₁ ≤ (k : ℤ) * ((k : ℤ) - 1) + ((q : ℤ) - k) * k := by
          nlinarith [show (k : ℤ) ≤ c₁ by exact_mod_cast hk_le_c₁,
            show (c₁ : ℤ) + 1 ≤ q by exact_mod_cast hqc₁,
            show (1 : ℤ) ≤ k by exact_mod_cast hk1]
        have h_nat : k * c₁ ≤ k * (k - 1) + (q - k) * k := by
          have hle : ((k * c₁ : ℕ) : ℤ) ≤ ((k * (k - 1) + (q - k) * k : ℕ) : ℤ) := by
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
              Nat.cast_sub hk1, Nat.cast_sub hk_le_q]
            exact h_z
          exact_mod_cast hle
        dsimp only [L] at hk_fail hk_pref
        rw [hp_k, hk_rhs] at hk_fail
        omega
      have hk_rhs : ∑ i : Fin n with k ≤ i.1, min k (L i) =
          (q - k) * min k c₁ + min k (c₂ + rem) + (n - 1 - q) * c₂ :=
        sum_min_legSeq_ge hc₁₂ hc₂_lt_k hk_le_q hqn
      have hq_rhs : ∑ i : Fin n with q ≤ i.1, min q (L i) =
          min q (c₂ + rem) + (n - 1 - q) * c₂ := by
        have h : ∑ i : Fin n with q ≤ i.1, min q (L i) =
            (q - q) * min q c₁ + min q (c₂ + rem) + (n - 1 - q) * c₂ :=
          sum_min_legSeq_ge hc₁₂ hc₂_lt_q le_rfl hqn
        rwa [Nat.sub_self, zero_mul, zero_add] at h
      rw [Nat.min_eq_left hk_le_c₁] at hk_rhs
      dsimp only [L] at hk_fail h_q
      rw [hp_k, hk_rhs] at hk_fail
      rw [hp_q, hq_rhs] at h_q
      have hlip : min q (c₂ + rem) ≤ min k (c₂ + rem) + (q - k) := by omega
      have h_z : (q : ℤ) * ((q : ℤ) - 1) +
          ((min q (c₂ + rem) : ℕ) : ℤ) + (((n - 1 - q : ℕ) : ℤ)) * c₂ < (q : ℤ) * c₁ := by
        have h1 : (k : ℤ) * ((k : ℤ) - 1) + ((q : ℤ) - k) * k +
            ((min k (c₂ + rem) : ℕ) : ℤ) + ((n - 1 - q : ℕ) : ℤ) * c₂ < (k : ℤ) * c₁ := by
          have hk_cast : ((k * (k - 1) + ((q - k) * k + min k (c₂ + rem) + (n - 1 - q) * c₂) :
              ℕ) : ℤ) < ((k * c₁ : ℕ) : ℤ) := by
            have : k * (k - 1) + ((q - k) * k + min k (c₂ + rem) + (n - 1 - q) * c₂) <
                k * c₁ := by
              omega
            exact_mod_cast this
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
            Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk1, Nat.cast_sub hk_le_q,
            Nat.cast_one] at hk_cast
          linarith only [hk_cast]
        have h2 : ((min q (c₂ + rem) : ℕ) : ℤ) ≤
            ((min k (c₂ + rem) : ℕ) : ℤ) + ((q : ℤ) - k) := by
          have hcast : ((min q (c₂ + rem) : ℕ) : ℤ) ≤
              ((min k (c₂ + rem) + (q - k) : ℕ) : ℤ) := by exact_mod_cast hlip
          rw [Nat.cast_add, Nat.cast_sub hk_le_q] at hcast
          exact hcast
        have h3 : (0 : ℤ) ≤ ((q : ℤ) - k) * ((c₁ : ℤ) - q) :=
          mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hk_le_q))
            (sub_nonneg.mpr (by exact_mod_cast hq_le_c₁))
        have hid : (q : ℤ) * c₁ - (q * (q - 1) + (q - k)) -
            (k * c₁ - (k * (k - 1) + (q - k) * k)) =
            ((q : ℤ) - k) * ((c₁ : ℤ) - q) := by ring
        linarith only [h1, h2, h3, hid]
      have h_nat : q * (q - 1) + min q (c₂ + rem) + (n - 1 - q) * c₂ < q * c₁ := by
        have hle : ((q * (q - 1) + min q (c₂ + rem) + (n - 1 - q) * c₂ : ℕ) : ℤ) <
            ((q * c₁ : ℕ) : ℤ) := by
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
            Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
          exact h_z
        exact_mod_cast hle
      exact not_le_of_gt h_nat (by omega)
    have hq_rhs : ∑ i : Fin n with q ≤ i.1, min q (L i) =
        min q (c₂ + rem) + (n - 1 - q) * c₂ := by
      have h : ∑ i : Fin n with q ≤ i.1, min q (L i) =
          (q - q) * min q c₁ + min q (c₂ + rem) + (n - 1 - q) * c₂ :=
        sum_min_legSeq_ge hc₁₂ hc₂_lt_q le_rfl hqn
      rwa [Nat.sub_self, zero_mul, zero_add] at h
    rw [isErdosGallaiPrefix_iff, hp_q, hq_rhs, not_le] at hq_fail
    have hq_le_c₁ : q ≤ c₁ := by
      by_contra hgt
      have hqc₁ : c₁ + 1 ≤ q := by omega
      have hpos : q * c₁ ≤ q * (q - 1) := Nat.mul_le_mul_left q (by omega)
      omega
    have hσ_def : (σ : ℤ) = (q : ℤ) * c₁ + (c₂ + rem) + ((n : ℤ) - 1 - q) * c₂ := by
      have h1 : (c₁ - c₂ : ℤ) * q + rem = (σ : ℤ) - n * c₂ := by
        zify [hlow, hc₁₂.le] at hdiv; exact hdiv
      linarith
    have hq_ge1 : 1 ≤ q := by omega
    by_cases hcr : c₂ + rem ≤ q
    · rw [Nat.min_eq_right hcr] at hq_fail
      have hfail_z : (q : ℤ) * ((q : ℤ) - 1) + (c₂ + rem) + ((n : ℤ) - 1 - q) * c₂ <
          (q : ℤ) * c₁ := by
        zify [hq_ge1, show q ≤ n - 1 by omega, show 1 ≤ n by omega] at hq_fail
        linarith only [hq_fail]
      have hnonneg : (0 : ℤ) ≤ ((c₁ : ℤ) - q) * ((c₁ : ℤ) - q + 1) := by
        have hqc : (q : ℤ) ≤ c₁ := by exact_mod_cast hq_le_c₁
        exact mul_nonneg (sub_nonneg.mpr hqc) (by linarith only [hqc])
      have hid : (c₁ : ℤ) ^ 2 + c₁ - (2 * q * c₁ - q * (q - 1)) =
          (c₁ - q) * (c₁ - q + 1) := by ring
      have hlt_z : (σ : ℤ) < (c₁ : ℤ) ^ 2 + c₁ := by linarith only [hσ_def, hfail_z, hnonneg, hid]
      exact_mod_cast hlt_z
    · rw [Nat.min_eq_left (by omega)] at hq_fail
      have hfail_z : (q : ℤ) * ((q : ℤ) - 1) + q + ((n : ℤ) - 1 - q) * c₂ <
          (q : ℤ) * c₁ := by
        zify [hq_ge1, show q ≤ n - 1 by omega, show 1 ≤ n by omega] at hq_fail
        linarith only [hq_fail]
      have hrem_lt_z : (c₂ : ℤ) + rem < c₁ := by
        have : c₂ + rem < c₁ := by omega
        exact_mod_cast this
      have hsq_nn : (0 : ℤ) ≤ ((c₁ : ℤ) - q) ^ 2 := sq_nonneg _
      have hid : (c₁ : ℤ) ^ 2 + c₁ - (2 * q * c₁ - (q * (q - 1) + q) + c₁) =
          (c₁ - q) ^ 2 := by ring
      have hlt_z : (σ : ℤ) < (c₁ : ℤ) ^ 2 + c₁ := by
        linarith only [hσ_def, hfail_z, hrem_lt_z, hsq_nn, hid]
      exact_mod_cast hlt_z

/-- Exact upper bound for non-fully-graphic simple regions satisfying
$2 \le c_2$ and $3 \le c_1 \le \sqrt{(1 - \varepsilon) \Sigma}$:
$n < \frac{1}{8(1 - \sqrt{1 - \varepsilon})^2} \le \frac{1}{2\varepsilon^2}$. -/
theorem not_isFullyGraphic_greenhillSfragaraPlus_bound {n σ c₁ c₂ : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hc₂ : 2 ≤ c₂) (hc₁_ge : 3 ≤ c₁) (hc₁ : c₁ < n)
    (hc₁_sqrt : (c₁ : ℝ) ≤ Real.sqrt ((1 - ε) * (σ : ℝ)))
    (hnfg : ¬ IsFullyGraphic (simpleRegion n σ c₁ c₂)) :
    ε < 1 ∧
      (n : ℝ) < 1 / (8 * (1 - Real.sqrt (1 - ε)) ^ 2) ∧
      1 / (8 * (1 - Real.sqrt (1 - ε)) ^ 2) ≤ 1 / (2 * ε ^ 2) := by
  have hnfg_ex := hnfg
  rw [isFullyGraphic_iff] at hnfg_ex
  push Not at hnfg_ex
  obtain ⟨d₀, hd₀, _⟩ := hnfg_ex
  rw [mem_simpleRegion_iff] at hd₀
  have hσ_even : Even σ := hd₀.2.2 ▸ hd₀.1.even_sum
  have hc₁₂_le : c₂ ≤ c₁ := by
    have := hd₀.2.1 ⟨0, by omega⟩
    omega
  have hlow : n * c₂ ≤ σ := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (hd₀.2.1 i).1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hd₀.2.2] at h
    exact h
  have hhigh : σ ≤ n * c₁ := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (hd₀.2.1 i).2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hd₀.2.2] at h
    exact h
  have hbounds := not_isFullyGraphic_simpleRegion_bounds (by omega : 1 ≤ c₂) hc₁ hnfg
  have hc₁₂ : c₂ < c₁ := hbounds.1
  have hQ_pos : 0 < regionDiscriminant n c₁ c₂ := hbounds.2.1
  have hnleg : ¬ IsErdosGallai (legSeq n σ c₁ c₂) := fun heg ↦
    hnfg ((isFullyGraphic_simpleRegion_iff_isGraphical_legSeq
      (by omega : 1 ≤ c₂) hc₁₂_le hc₁ hσ_even hlow hhigh).mpr
      ((isErdosGallai_iff_isGraphical (antitone_legSeq n σ c₁ c₂)).mp heg))
  have hσ_lt : σ < c₁ ^ 2 + c₁ :=
    sigma_lt_sq_add_of_not_isErdosGallai_legSeq hc₁₂ hc₁ hlow hhigh hσ_even hnleg
  have h1mε_pos : 0 < (1 - ε) * (σ : ℝ) := by
    by_contra hle
    have hsqrt0 : Real.sqrt ((1 - ε) * (σ : ℝ)) = 0 := Real.sqrt_eq_zero_of_nonpos (not_lt.mp hle)
    rw [hsqrt0] at hc₁_sqrt
    have : (3 : ℝ) ≤ (c₁ : ℝ) := by exact_mod_cast hc₁_ge
    linarith
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := by
    have : 0 < σ := by nlinarith
    exact_mod_cast this
  have hε_lt1 : ε < 1 := by nlinarith
  have hc₁_sq : (c₁ : ℝ) ^ 2 ≤ (1 - ε) * (σ : ℝ) := by
    have hsq := sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _) |>.mpr hc₁_sqrt
    rwa [Real.sq_sqrt h1mε_pos.le] at hsq
  have hσ_lt_real : (σ : ℝ) < (c₁ : ℝ) ^ 2 + (c₁ : ℝ) := by
    exact_mod_cast hσ_lt
  have hc₁_lt_frac : (c₁ : ℝ) < (1 - ε) / ε := by
    have h1 : (c₁ : ℝ) ^ 2 < (1 - ε) * ((c₁ : ℝ) ^ 2 + (c₁ : ℝ)) := by
      have : (0 : ℝ) < 1 - ε := by linarith
      linarith [mul_lt_mul_of_pos_left hσ_lt_real this]
    have h2 : ε * (c₁ : ℝ) ^ 2 < (1 - ε) * (c₁ : ℝ) := by linarith
    have hc₁_pos : (0 : ℝ) < (c₁ : ℝ) := by exact_mod_cast (by omega : 0 < c₁)
    rw [lt_div_iff₀ hε]
    nlinarith
  have hε_lt_quarter : ε < 1 / 4 := by
    have h3 : (3 : ℝ) < (1 - ε) / ε :=
      (by exact_mod_cast hc₁_ge : (3 : ℝ) ≤ (c₁ : ℝ)).trans_lt hc₁_lt_frac
    rw [lt_div_iff₀ hε] at h3
    linarith
  have htwo_eps_lt_sqrt : 2 * ε < Real.sqrt (1 - ε) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * ε)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  have hsqrt_lt1 : Real.sqrt (1 - ε) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hden_pos : 0 < 1 - Real.sqrt (1 - ε) := by linarith
  have hconj : (1 + Real.sqrt (1 - ε)) * (1 - Real.sqrt (1 - ε)) = ε := by
    have : Real.sqrt (1 - ε) ^ 2 = 1 - ε := Real.sq_sqrt (by linarith)
    linarith [show (1 + Real.sqrt (1 - ε)) * (1 - Real.sqrt (1 - ε)) =
        1 - Real.sqrt (1 - ε) ^ 2 by ring]
  have hc₁_add3_lt : (c₁ : ℝ) + 3 < 1 / (1 - Real.sqrt (1 - ε)) := by
    have h1 : (1 - ε) / ε + 3 = (1 + 2 * ε) / ε := by field_simp; ring
    have h2 : (1 + 2 * ε) / ε < (1 + Real.sqrt (1 - ε)) / ε :=
      div_lt_div_of_pos_right (by linarith) hε
    have h3 : (1 + Real.sqrt (1 - ε)) / ε = 1 / (1 - Real.sqrt (1 - ε)) := by
      rw [div_eq_div_iff hε.ne' hden_pos.ne', one_mul, hconj]
    linarith
  have hQ_int : 4 * (n : ℝ) * (c₂ : ℝ) < ((c₁ : ℝ) + (c₂ : ℝ) + 1) ^ 2 := by
    rw [regionDiscriminant_eq_sum_sq] at hQ_pos
    have hQr : (0 : ℝ) < (((c₁ : ℤ) + c₂ + 1) ^ 2 - 4 * (n : ℤ) * c₂ : ℤ) := by
      exact_mod_cast hQ_pos
    push_cast at hQr
    linarith
  have hc₂_real : (2 : ℝ) ≤ (c₂ : ℝ) := by exact_mod_cast hc₂
  have hc₁₂_real : (c₂ : ℝ) ≤ (c₁ : ℝ) := by exact_mod_cast hc₁₂.le
  have hfac : 2 * ((c₁ : ℝ) + (c₂ : ℝ) + 1) ^ 2 ≤ ((c₁ : ℝ) + 3) ^ 2 * (c₂ : ℝ) := by
    have hsq_pos : 0 < (c₁ : ℝ) ^ 2 + 2 * (c₁ : ℝ) - 2 * (c₂ : ℝ) + 1 := by nlinarith
    have hid : ((c₁ : ℝ) + 3) ^ 2 * (c₂ : ℝ) - 2 * ((c₁ : ℝ) + (c₂ : ℝ) + 1) ^ 2 =
        ((c₂ : ℝ) - 2) * ((c₁ : ℝ) ^ 2 + 2 * (c₁ : ℝ) - 2 * (c₂ : ℝ) + 1) := by ring
    nlinarith [mul_nonneg (by linarith : 0 ≤ (c₂ : ℝ) - 2) hsq_pos.le]
  have hn_lt_c₁ : (n : ℝ) < ((c₁ : ℝ) + 3) ^ 2 / 8 := by
    have hc₂_pos : (0 : ℝ) < (c₂ : ℝ) := by linarith
    have h8 : 8 * (n : ℝ) * (c₂ : ℝ) < ((c₁ : ℝ) + 3) ^ 2 * (c₂ : ℝ) := by linarith
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    nlinarith
  have hsq_inv : ((c₁ : ℝ) + 3) ^ 2 / 8 < 1 / (8 * (1 - Real.sqrt (1 - ε)) ^ 2) := by
    have hsq_lt : ((c₁ : ℝ) + 3) ^ 2 < (1 / (1 - Real.sqrt (1 - ε))) ^ 2 :=
      pow_lt_pow_left₀ hc₁_add3_lt (by positivity) (by decide)
    rw [div_pow, one_pow] at hsq_lt
    have heq : (1 / (1 - Real.sqrt (1 - ε)) ^ 2) / 8 = 1 / (8 * (1 - Real.sqrt (1 - ε)) ^ 2) := by
      rw [div_div, mul_comm _ 8]
    rw [← heq]
    exact div_lt_div_of_pos_right hsq_lt (by norm_num)
  have hinv_le : 1 / (8 * (1 - Real.sqrt (1 - ε)) ^ 2) ≤ 1 / (2 * ε ^ 2) := by
    have h2le : 1 + Real.sqrt (1 - ε) ≤ 2 := by linarith
    have hmul : ε ≤ 2 * (1 - Real.sqrt (1 - ε)) := by
      calc ε = (1 + Real.sqrt (1 - ε)) * (1 - Real.sqrt (1 - ε)) := hconj.symm
        _ ≤ 2 * (1 - Real.sqrt (1 - ε)) := mul_le_mul_of_nonneg_right h2le hden_pos.le
    have hsq : ε ^ 2 ≤ 4 * (1 - Real.sqrt (1 - ε)) ^ 2 := by nlinarith
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  exact ⟨hε_lt1, hn_lt_c₁.trans hsq_inv, hinv_le⟩

/-- Theorem 2.22 (fully graphic part): for any `ε > 0`, every simple region
`simpleRegion n σ c₁ c₂` satisfying `(n : ℝ) ≥ 1 / (2 * ε ^ 2)`, `2 ≤ c₂`, `3 ≤ c₁`, and
`(c₁ : ℝ) ≤ Real.sqrt ((1 - ε) * σ)` is fully graphic. -/
theorem isFullyGraphic_greenhillSfragaraPlus {n σ c₁ c₂ : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hn : 1 / (2 * ε ^ 2) ≤ (n : ℝ)) (hc₂ : 2 ≤ c₂) (hc₁_ge : 3 ≤ c₁)
    (hc₁_sqrt : (c₁ : ℝ) ≤ Real.sqrt ((1 - ε) * (σ : ℝ))) :
    IsFullyGraphic (simpleRegion n σ c₁ c₂) := by
  by_contra hnfg
  have hnpos : 0 < n := by
    rcases n with _ | m
    · have hpos : (0 : ℝ) < 1 / (2 * ε ^ 2) := by positivity
      linarith
    · exact Nat.succ_pos m
  have hc₁ : c₁ < n := by
    by_contra hnc₁
    have hn_le : n ≤ c₁ := by omega
    have hnfg' := hnfg
    rw [isFullyGraphic_iff] at hnfg'
    push Not at hnfg'
    obtain ⟨d, hd, _⟩ := hnfg'
    rw [mem_simpleRegion_iff] at hd
    have h1mε_pos : 0 < (1 - ε) * (σ : ℝ) := by
      by_contra hle
      have hsqrt0 : Real.sqrt ((1 - ε) * (σ : ℝ)) = 0 := Real.sqrt_eq_zero_of_nonpos (not_lt.mp hle)
      rw [hsqrt0] at hc₁_sqrt
      have : (3 : ℝ) ≤ (c₁ : ℝ) := by exact_mod_cast hc₁_ge
      linarith
    have hσ_pos : (0 : ℝ) < (σ : ℝ) := by
      by_contra hle
      have hσ0 : σ = 0 := by
        rcases σ with _ | m
        · rfl
        · exfalso; apply hle; exact_mod_cast Nat.succ_pos m
      rw [hσ0, Nat.cast_zero, mul_zero] at h1mε_pos
      exact lt_irrefl 0 h1mε_pos
    have hε_lt1 : ε < 1 := by nlinarith
    have hc₁_sq_lt : (c₁ : ℝ) ^ 2 < (σ : ℝ) := by
      have hsq := sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _) |>.mpr hc₁_sqrt
      rw [Real.sq_sqrt h1mε_pos.le] at hsq
      nlinarith
    have hc₁_nat : c₁ ^ 2 < σ := by exact_mod_cast hc₁_sq_lt
    have hσ_sum : σ ≤ n * (n - 1) := by
      calc σ = ∑ i : Fin n, d i := hd.2.2.symm
        _ ≤ ∑ _i : Fin n, (n - 1) := Finset.sum_le_sum fun i _ ↦ Nat.le_pred_of_lt (hd.1.lt i)
        _ = n * (n - 1) := by simp
    have hlt_sq : n * (n - 1) < n * n := Nat.mul_lt_mul_of_pos_left (by omega) hnpos
    have hn_sq : n * n ≤ c₁ * c₁ := Nat.mul_le_mul hn_le hn_le
    rw [sq] at hc₁_nat
    omega
  obtain ⟨_, h1, h2⟩ :=
    not_isFullyGraphic_greenhillSfragaraPlus_bound hε hc₂ hc₁_ge hc₁ hc₁_sqrt hnfg
  linarith

/-- The strengthened Greenhill–Sfragara simple region family `\mathbb{D}[\varphi_{GS+}]`
parameterized by `ε > 0`. -/
def greenhillSfragaraPlusRegion (ε : ℝ) (n : ℕ) : Set (Fin n → ℕ) :=
  {d | ∃ σ c₁ c₂ : ℕ, 1 / (2 * ε ^ 2) ≤ (n : ℝ) ∧ 2 ≤ c₂ ∧ 3 ≤ c₁ ∧
    (c₁ : ℝ) ≤ Real.sqrt ((1 - ε) * (σ : ℝ)) ∧ d ∈ simpleRegion n σ c₁ c₂}

/-- Definitional equation for `greenhillSfragaraPlusRegion`. -/
theorem greenhillSfragaraPlusRegion_def (ε : ℝ) (n : ℕ) :
    greenhillSfragaraPlusRegion ε n =
      {d | ∃ σ c₁ c₂ : ℕ, 1 / (2 * ε ^ 2) ≤ (n : ℝ) ∧ 2 ≤ c₂ ∧ 3 ≤ c₁ ∧
        (c₁ : ℝ) ≤ Real.sqrt ((1 - ε) * (σ : ℝ)) ∧ d ∈ simpleRegion n σ c₁ c₂} := by rfl

/-- Membership characterization for `greenhillSfragaraPlusRegion`. -/
@[simp, grind =]
theorem mem_greenhillSfragaraPlusRegion_iff {ε : ℝ} {n : ℕ} {d : Fin n → ℕ} :
    d ∈ greenhillSfragaraPlusRegion ε n ↔
      ∃ σ c₁ c₂ : ℕ, 1 / (2 * ε ^ 2) ≤ (n : ℝ) ∧ 2 ≤ c₂ ∧ 3 ≤ c₁ ∧
        (c₁ : ℝ) ≤ Real.sqrt ((1 - ε) * (σ : ℝ)) ∧ d ∈ simpleRegion n σ c₁ c₂ := by rfl

/-- Theorem 2.22 (`$P$-stability` part): for every `ε > 0`, `greenhillSfragaraPlusRegion ε` is
contained in `maximalFullyGraphicSimpleRegion` and is therefore `$P$-stable`. -/
theorem isPStable_greenhillSfragaraPlus {ε : ℝ} (hε : 0 < ε) :
    IsPStable (greenhillSfragaraPlusRegion ε) := by
  refine isPStable_maximalFullyGraphicSimpleRegion.mono fun n d hd ↦ ?_
  obtain ⟨σ, c₁, c₂, hn, hc₂, hc₁_ge, hc₁_sqrt, hd_mem⟩ :=
    mem_greenhillSfragaraPlusRegion_iff.mp hd
  exact mem_maximalFullyGraphicSimpleRegion_iff.mpr
    ⟨σ, c₁, c₂, isFullyGraphic_greenhillSfragaraPlus hε hn hc₂ hc₁_ge hc₁_sqrt, hd_mem⟩

end GreenhillSfragaraPlus

/-! ### Concrete `[Nontrivial]` witness on `Fin 8` -/

section Witnesses

/-- Concrete `[Nontrivial]` non-vacuity witness on `Fin 8` for
`isFullyGraphic_greenhillSfragaraPlus` and `isPStable_greenhillSfragaraPlus` at `ε = 1 / 4`,
`n = 8`, `σ = 18`, `c₁ = 3`, `c₂ = 2`. -/
theorem greenhillSfragaraPlus_fin8_witness :
    Nontrivial (Fin 8) ∧
      (1 : ℝ) / (2 * (1 / 4 : ℝ) ^ 2) ≤ (8 : ℝ) ∧
      (3 : ℝ) ≤ Real.sqrt ((1 - (1 / 4 : ℝ)) * (18 : ℝ)) ∧
      IsFullyGraphic (simpleRegion 8 18 3 2) ∧
      (![3, 3, 2, 2, 2, 2, 2, 2] : Fin 8 → ℕ) ∈ greenhillSfragaraPlusRegion (1 / 4 : ℝ) 8 := by
  have hn : (1 : ℝ) / (2 * (1 / 4 : ℝ) ^ 2) ≤ (8 : ℝ) := by norm_num
  have hsqrt : (3 : ℝ) ≤ Real.sqrt ((1 - (1 / 4 : ℝ)) * (18 : ℝ)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hfg : IsFullyGraphic (simpleRegion 8 18 3 2) :=
    isFullyGraphic_greenhillSfragaraPlus (by norm_num) hn (by decide) (by decide) hsqrt
  have hmem : (![3, 3, 2, 2, 2, 2, 2, 2] : Fin 8 → ℕ) ∈ simpleRegion 8 18 3 2 := by
    rw [mem_simpleRegion_iff, isDegreeSeq_iff]
    exact ⟨⟨fun i ↦ by fin_cases i <;> decide, ⟨9, by decide⟩⟩,
      fun i ↦ by fin_cases i <;> decide, by decide⟩
  exact ⟨inferInstance, hn, hsqrt, hfg, ⟨18, 3, 2, hn, by decide, by decide, hsqrt, hmem⟩⟩

end Witnesses

end Papers.arxiv_2511_13564
