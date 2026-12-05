module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and Lajos Soukup, "Any fully graphic region of degree
sequences can be sampled rapidly", arXiv:2511.13564 (v1), https://arxiv.org/abs/2511.13564v1.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2511_13564/README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2511_13564.ExtremalSequence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discriminant Positivity and Degree-Sum Bounds for Non-Fully-Graphic Simple Regions

Formalizes the quadratic discriminant $Q = (c_1 - c_2 + 1)^2 - 4 c_2 (n - 1 - c_1)$ associated
with a simple degree sequence region $\mathbb{D}(n, \Sigma, c_1, c_2)$, the reduction of
Erdős–Gallai failure of $\mathrm{LEG}(n, \Sigma, c_1, c_2)$ to a negative quadratic value near
$\alpha = (\Sigma - n c_2)/(c_1 - c_2)$, and the resulting discriminant positivity and degree-sum
interval bounds satisfied whenever $\mathbb{D}(n, \Sigma, c_1, c_2)$ is not fully graphic, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_13564.regionDiscriminant`: the quadratic discriminant
  $Q = (c_1 - c_2 + 1)^2 - 4 c_2 (n - 1 - c_1)$, together with its real cast
  (`cast_regionDiscriminant_real`) and expanded form (`regionDiscriminant_eq_sum_sq`).
* `Papers.arxiv_2511_13564.exists_critical_index_of_not_isErdosGallai_legSeq`: if
  $\mathrm{LEG}(n, \Sigma, c_1, c_2)$ fails `SimpleGraph.IsErdosGallai`, there exists
  $k \in \mathbb{N}$ within distance $1$ of $\alpha$ such that
  $k^2 - (c_1 + c_2 + 1) k + n c_2 < 0$.
* `Papers.arxiv_2511_13564.not_isFullyGraphic_simpleRegion_bounds`: if
  $\mathbb{D}(n, \Sigma, c_1, c_2)$ is not fully graphic (with $1 \le c_2$ and $c_1 < n$), then
  $c_2 < c_1$, $Q > 0$, and
  $\left|\frac{\Sigma - n c_2}{(c_1 - c_2)/2} - (1 + c_1 + c_2)\right| \le \sqrt{Q} + 2$.
* `Papers.arxiv_2511_13564.not_isFullyGraphic_simpleRegion_fin4_witness`: concrete nontrivial
  witness on `Fin 4` verifying joint satisfiability of the hypotheses and conclusions.

## Source correspondence

`p-stable-final.tex` (`arXiv:2511.13564v1`):
* Discriminant $Q$ and Lemma 1.5 (`\label{lem:fully}`, lines 252–261; proof via
  `\label{eq:k=a3}` and `\label{eq:alpha2}`,
  lines 1249–1273): `regionDiscriminant`, `regionDiscriminant_eq_sum_sq`,
  `exists_critical_index_of_not_isErdosGallai_legSeq`,
  `not_isFullyGraphic_simpleRegion_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_13564

open Finset SimpleGraph

/-! ### Finite index prefix and suffix helpers -/

section FinFilters

private theorem filter_val_lt_succ {n k : ℕ} (hk : k < n) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin n ↦ i.1 < k) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

private theorem card_filter_val_lt {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < k).card = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkn : k < n := by omega
    rw [filter_val_lt_succ hkn, Finset.card_insert_of_notMem (by simp), ih (by omega)]

private theorem filter_val_ge_eq_insert {n k : ℕ} (hk : k < n) :
    (Finset.univ.filter fun i : Fin n ↦ k ≤ i.1) =
      insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin n ↦ k + 1 ≤ i.1) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

private theorem sum_val_lt_add_sum_val_ge {M : Type*} [AddCommMonoid M] {n : ℕ}
    (f : Fin n → M) (k : ℕ) :
    (∑ i : Fin n with i.1 < k, f i) + (∑ i : Fin n with k ≤ i.1, f i) = ∑ i : Fin n, f i := by
  have hfilter :
      (Finset.univ.filter fun i : Fin n ↦ k ≤ i.1) =
        (Finset.univ.filter fun i : Fin n ↦ ¬ i.1 < k) := by
    ext i
    simp [not_lt]
  rw [hfilter]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < k) f

private theorem card_filter_val_ge {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ k ≤ i.1).card = n - k := by
  have htot := sum_val_lt_add_sum_val_ge (fun _ : Fin n ↦ (1 : ℕ)) k
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at htot
  rw [card_filter_val_lt hk] at htot
  omega

end FinFilters

/-! ### Discriminant `Q` and bounds for non-fully-graphic simple regions -/

section Discriminant

/-- The region discriminant `Q = (c₁ - c₂ + 1)^2 - 4 * c₂ * (n - 1 - c₁)` associated with degree
bounds `[c₂, c₁]` on `n` vertices. -/
def regionDiscriminant (n c₁ c₂ : ℕ) : ℤ :=
  ((c₁ : ℤ) - c₂ + 1) ^ 2 - 4 * c₂ * ((n : ℤ) - 1 - c₁)

/-- Definitional equation for `regionDiscriminant`. -/
theorem regionDiscriminant_def (n c₁ c₂ : ℕ) :
    regionDiscriminant n c₁ c₂ = ((c₁ : ℤ) - c₂ + 1) ^ 2 - 4 * c₂ * ((n : ℤ) - 1 - c₁) := by rfl

/-- Real cast of `regionDiscriminant`. -/
@[simp, grind =]
theorem cast_regionDiscriminant_real (n c₁ c₂ : ℕ) :
    ((regionDiscriminant n c₁ c₂ : ℤ) : ℝ) =
      ((c₁ : ℝ) - c₂ + 1) ^ 2 - 4 * c₂ * ((n : ℝ) - 1 - c₁) := by
  rw [regionDiscriminant_def]
  push_cast
  ring

/-- Equivalent expanded quadratic discriminant form `(c₁ + c₂ + 1)^2 - 4 * n * c₂`. -/
theorem regionDiscriminant_eq_sum_sq (n c₁ c₂ : ℕ) :
    regionDiscriminant n c₁ c₂ = ((c₁ : ℤ) + c₂ + 1) ^ 2 - 4 * (n : ℤ) * c₂ := by
  rw [regionDiscriminant_def]
  ring

private def egMargin {n : ℕ} (d : Fin n → ℕ) (k : ℕ) : ℤ :=
  (k : ℤ) * ((k : ℤ) - 1) + (∑ i : Fin n with k ≤ i.1, ((min (d i) k : ℕ) : ℤ)) -
    (∑ i : Fin n with i.1 < k, (d i : ℤ))

private theorem egMargin_nonneg_iff {n : ℕ} (d : Fin n → ℕ) (k : ℕ) :
    0 ≤ egMargin d k ↔
      (∑ i : Fin n with i.1 < k, d i) ≤ k * (k - 1) + ∑ i : Fin n with k ≤ i.1, min (d i) k := by
  unfold egMargin
  have hmul : ((k * (k - 1) : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
    rcases k with _ | k'
    · simp
    · simp [Nat.cast_add]
  constructor
  · intro h
    have h' : ((∑ i : Fin n with i.1 < k, d i : ℕ) : ℤ) ≤
        ((k * (k - 1) + ∑ i : Fin n with k ≤ i.1, min (d i) k : ℕ) : ℤ) := by
      rw [Nat.cast_add, hmul, Nat.cast_sum, Nat.cast_sum]
      linarith
    exact Int.ofNat_le.mp h'
  · intro h
    have h' : ((∑ i : Fin n with i.1 < k, d i : ℕ) : ℤ) ≤
        ((k * (k - 1) + ∑ i : Fin n with k ≤ i.1, min (d i) k : ℕ) : ℤ) :=
      Int.ofNat_le.mpr h
    rw [Nat.cast_add, hmul, Nat.cast_sum, Nat.cast_sum] at h'
    linarith

private theorem egMargin_le_succ_of_antitone_of_le {n : ℕ} {d : Fin n → ℕ}
    (hd_anti : Antitone d) {k : ℕ} (hk : k < n) (hdk : d ⟨k, hk⟩ ≤ k) :
    egMargin d k ≤ egMargin d (k + 1) := by
  unfold egMargin
  rw [filter_val_lt_succ hk, Finset.sum_insert (by simp),
    filter_val_ge_eq_insert hk, Finset.sum_insert (by simp)]
  have hmin_k : min (d ⟨k, hk⟩) k = d ⟨k, hk⟩ := Nat.min_eq_left hdk
  have hsuff_eq :
      (∑ i : Fin n with k + 1 ≤ i.1, ((min (d i) (k + 1) : ℕ) : ℤ)) =
        (∑ i : Fin n with k + 1 ≤ i.1, ((min (d i) k : ℕ) : ℤ)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hdi : d i ≤ k := (hd_anti (show (⟨k, hk⟩ : Fin n) ≤ i by exact le_of_lt hi)).trans hdk
    rw [Nat.min_eq_left (by omega), Nat.min_eq_left hdi]
  rw [hmin_k, hsuff_eq, Nat.cast_add, Nat.cast_one]
  linarith

private theorem egMargin_mono_on_Icc {n : ℕ} {d : Fin n → ℕ} (hd_anti : Antitone d)
    {M k₀ : ℕ} (hMk₀ : M ≤ k₀) (hk₀n : k₀ ≤ n)
    (hle : ∀ k (hk : k < n), M ≤ k → d ⟨k, hk⟩ ≤ k) :
    egMargin d M ≤ egMargin d k₀ := by
  induction k₀ with
  | zero =>
    have hM0 : M = 0 := by omega
    subst hM0
    exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hMk₀ with rfl | hlt
    · exact le_rfl
    · have hkn : k < n := by omega
      exact (ih (by omega) hkn.le).trans
        (egMargin_le_succ_of_antitone_of_le hd_anti hkn (hle k hkn (by omega)))

private theorem egMargin_nonneg_of_le_c₂ {n c₁ c₂ k : ℕ} {d : Fin n → ℕ}
    (hc₁ : c₁ < n) (hb : ∀ i, c₂ ≤ d i ∧ d i ≤ c₁) (hk : k ≤ c₂) :
    0 ≤ egMargin d k := by
  have hc₁₂ : c₂ ≤ c₁ := by
    have := hb ⟨0, by omega⟩
    omega
  have hkn : k ≤ n := by omega
  unfold egMargin
  have hpref : (∑ i : Fin n with i.1 < k, (d i : ℤ)) ≤ (k : ℤ) * c₁ := by
    calc
      (∑ i : Fin n with i.1 < k, (d i : ℤ)) ≤ ∑ i : Fin n with i.1 < k, (c₁ : ℤ) :=
        Finset.sum_le_sum fun i _ ↦ Int.ofNat_le.mpr (hb i).2
      _ = (k : ℤ) * c₁ := by simp [card_filter_val_lt hkn]
  have hsuff : (∑ i : Fin n with k ≤ i.1, ((min (d i) k : ℕ) : ℤ)) = ((n - k : ℕ) : ℤ) * k := by
    have hconst : ∀ i ∈ (Finset.univ.filter fun i : Fin n ↦ k ≤ i.1),
        ((min (d i) k : ℕ) : ℤ) = k := by
      intro i _
      have := (hb i).1
      rw [Nat.min_eq_right (by omega)]
    rw [Finset.sum_congr rfl hconst]
    simp [card_filter_val_ge hkn]
  rw [hsuff, Nat.cast_sub hkn]
  have hn_sub : (0 : ℤ) ≤ (n : ℤ) - 1 - c₁ := by omega
  have hk_nonneg : (0 : ℤ) ≤ k := Nat.cast_nonneg k
  have hprod : (0 : ℤ) ≤ (k : ℤ) * ((n : ℤ) - 1 - c₁) := mul_nonneg hk_nonneg hn_sub
  have hident :
      (k : ℤ) * ((k : ℤ) - 1) + ((n : ℤ) - k) * k - (k : ℤ) * c₁ =
        (k : ℤ) * ((n : ℤ) - 1 - c₁) := by ring
  linarith only [hpref, hprod, hident]

private theorem legSeq_eq_c₂_of_gt_div {n σ c₁ c₂ : ℕ} (hc₁₂ : c₂ < c₁) {i : Fin n}
    (hi : (σ - n * c₂) / (c₁ - c₂) < i.1) :
    legSeq n σ c₁ c₂ i = c₂ := by
  rw [legSeq_apply_of_lt hc₁₂ i]
  have h1 : ¬ i.1 < (σ - n * c₂) / (c₁ - c₂) := by omega
  have h2 : i.1 ≠ (σ - n * c₂) / (c₁ - c₂) := by omega
  simp [h1, h2]

private theorem egMargin_legSeq_of_le_div {n σ c₁ c₂ k : ℕ} (hc₁₂ : c₂ < c₁)
    (hqn : (σ - n * c₂) / (c₁ - c₂) < n) (hck : c₂ ≤ k)
    (hkq : k ≤ (σ - n * c₂) / (c₁ - c₂)) :
    egMargin (legSeq n σ c₁ c₂) k =
      (k : ℤ) * ((k : ℤ) - 1) - (k : ℤ) * c₁ +
        (((σ - n * c₂) / (c₁ - c₂) - k : ℕ) : ℤ) * ((min c₁ k : ℕ) : ℤ) +
        ((min (c₂ + (σ - n * c₂) % (c₁ - c₂)) k : ℕ) : ℤ) +
        (((n - 1 - (σ - n * c₂) / (c₁ - c₂) : ℕ) : ℤ) * c₂) := by
  have hkn : k ≤ n := by omega
  unfold egMargin
  have hpref : (∑ i : Fin n with i.1 < k, (legSeq n σ c₁ c₂ i : ℤ)) = (k : ℤ) * c₁ := by
    have hp := prefix_sum_legSeq_of_lt (n := n) (σ := σ) hc₁₂ hkn
    simp only [hkq, ↓reduceIte] at hp
    exact_mod_cast hp
  set q := (σ - n * c₂) / (c₁ - c₂)
  set rem := (σ - n * c₂) % (c₁ - c₂)
  have hpart :
      (Finset.univ.filter fun i : Fin n ↦ k ≤ i.1) =
        ((Finset.univ.filter fun i : Fin n ↦ k ≤ i.1 ∧ i.1 < q) ∪ {⟨q, hqn⟩}) ∪
          (Finset.univ.filter fun i : Fin n ↦ q + 1 ≤ i.1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  have hdisj₁ : Disjoint (Finset.univ.filter fun i : Fin n ↦ k ≤ i.1 ∧ i.1 < q) {⟨q, hqn⟩} := by
    simp
  have hdisj₂ : Disjoint
      ((Finset.univ.filter fun i : Fin n ↦ k ≤ i.1 ∧ i.1 < q) ∪ {⟨q, hqn⟩})
      (Finset.univ.filter fun i : Fin n ↦ q + 1 ≤ i.1) := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Fin.ext_iff] at hi₁ hi₂
    omega
  have hcard₁ : (Finset.univ.filter fun i : Fin n ↦ k ≤ i.1 ∧ i.1 < q).card = q - k := by
    have hunion : (Finset.univ.filter fun i : Fin n ↦ i.1 < q) =
        (Finset.univ.filter fun i : Fin n ↦ i.1 < k) ∪
          (Finset.univ.filter fun i : Fin n ↦ k ≤ i.1 ∧ i.1 < q) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      omega
    have hd : Disjoint (Finset.univ.filter fun i : Fin n ↦ i.1 < k)
        (Finset.univ.filter fun i : Fin n ↦ k ≤ i.1 ∧ i.1 < q) := by
      rw [Finset.disjoint_left]
      intro i h₁ h₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      omega
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hd, card_filter_val_lt (by omega),
      card_filter_val_lt hkn] at hc
    omega
  have hcard₃ : (Finset.univ.filter fun i : Fin n ↦ q + 1 ≤ i.1).card = n - 1 - q := by
    rw [card_filter_val_ge (by omega)]
    omega
  have hsum₁ : (∑ i : Fin n with k ≤ i.1 ∧ i.1 < q, ((min (legSeq n σ c₁ c₂ i) k : ℕ) : ℤ)) =
      ((q - k : ℕ) : ℤ) * ((min c₁ k : ℕ) : ℤ) := by
    have hconst : ∀ i ∈ (Finset.univ.filter fun i : Fin n ↦ k ≤ i.1 ∧ i.1 < q),
        ((min (legSeq n σ c₁ c₂ i) k : ℕ) : ℤ) = ((min c₁ k : ℕ) : ℤ) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hLi : legSeq n σ c₁ c₂ i = c₁ := by
        rw [legSeq_apply_of_lt hc₁₂ i]
        change (if i.1 < q then c₁ else if i.1 = q then c₂ + rem else c₂) = c₁
        simp [hi.2]
      rw [hLi]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard₁, nsmul_eq_mul]
  have hsum₂ : ((min (legSeq n σ c₁ c₂ ⟨q, hqn⟩) k : ℕ) : ℤ) = ((min (c₂ + rem) k : ℕ) : ℤ) := by
    have hLq : legSeq n σ c₁ c₂ ⟨q, hqn⟩ = c₂ + rem := by
      rw [legSeq_apply_of_lt hc₁₂ ⟨q, hqn⟩]
      change (if q < q then c₁ else if q = q then c₂ + rem else c₂) = c₂ + rem
      simp
    rw [hLq]
  have hsum₃ : (∑ i : Fin n with q + 1 ≤ i.1, ((min (legSeq n σ c₁ c₂ i) k : ℕ) : ℤ)) =
      ((n - 1 - q : ℕ) : ℤ) * c₂ := by
    have hconst : ∀ i ∈ (Finset.univ.filter fun i : Fin n ↦ q + 1 ≤ i.1),
        ((min (legSeq n σ c₁ c₂ i) k : ℕ) : ℤ) = c₂ := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [legSeq_eq_c₂_of_gt_div hc₁₂ (by omega), Nat.min_eq_left hck]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard₃, nsmul_eq_mul]
  rw [hpref, hpart, Finset.sum_union hdisj₂, Finset.sum_union hdisj₁, Finset.sum_singleton,
    hsum₁, hsum₂, hsum₃]
  ring

private theorem quad_neg_of_egMargin_div_neg {n σ c₁ c₂ : ℕ} (hc₁₂ : c₂ < c₁)
    (hqn : (σ - n * c₂) / (c₁ - c₂) < n)
    (hcq : c₂ ≤ (σ - n * c₂) / (c₁ - c₂))
    (hmq : egMargin (legSeq n σ c₁ c₂) ((σ - n * c₂) / (c₁ - c₂)) < 0) :
    (((σ - n * c₂) / (c₁ - c₂) : ℕ) : ℤ) ^ 2 -
      ((c₁ : ℤ) + c₂ + 1) * (((σ - n * c₂) / (c₁ - c₂) : ℕ) : ℤ) + (n : ℤ) * c₂ < 0 := by
  set q := (σ - n * c₂) / (c₁ - c₂)
  set rem := (σ - n * c₂) % (c₁ - c₂)
  have hn_cast : (((n - 1 - q : ℕ) : ℤ)) = (n : ℤ) - 1 - q := by
    rw [Nat.cast_sub (by omega : q ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [egMargin_legSeq_of_le_div hc₁₂ hqn hcq le_rfl, Nat.sub_self, Nat.cast_zero, zero_mul,
    hn_cast] at hmq
  have hmin_ge : (c₂ : ℤ) ≤ ((min (c₂ + rem) q : ℕ) : ℤ) := by
    have : c₂ ≤ min (c₂ + rem) q := le_min (by omega) hcq
    exact_mod_cast this
  have hident : ((q : ℤ) ^ 2 - ((c₁ : ℤ) + c₂ + 1) * q + (n : ℤ) * c₂) -
      ((q : ℤ) * ((q : ℤ) - 1) - (q : ℤ) * c₁ + 0 +
        ((min (c₂ + rem) q : ℕ) : ℤ) + ((n : ℤ) - 1 - q) * c₂) =
      (c₂ : ℤ) - ((min (c₂ + rem) q : ℕ) : ℤ) := by ring
  linarith only [hmq, hmin_ge, hident]

private theorem egMargin_div_neg_of_le_div {n σ c₁ c₂ k₀ : ℕ} (hc₂ : 1 ≤ c₂) (hc₁₂ : c₂ < c₁)
    (hqn : (σ - n * c₂) / (c₁ - c₂) < n) (hc₂_lt_k₀ : c₂ < k₀)
    (hk₀_le_q : k₀ ≤ (σ - n * c₂) / (c₁ - c₂))
    (hmargin_k₀ : egMargin (legSeq n σ c₁ c₂) k₀ < 0) :
    egMargin (legSeq n σ c₁ c₂) ((σ - n * c₂) / (c₁ - c₂)) < 0 := by
  set q := (σ - n * c₂) / (c₁ - c₂)
  set rem := (σ - n * c₂) % (c₁ - c₂)
  have hn_cast : (((n - 1 - q : ℕ) : ℤ)) = (n : ℤ) - 1 - q := by
    rw [Nat.cast_sub (by omega : q ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hq_le_c₁ : q ≤ c₁ := by
    by_contra hq_gt
    have hq_ge : c₁ + 1 ≤ q := by omega
    have hpos : 0 < egMargin (legSeq n σ c₁ c₂) k₀ := by
      rw [egMargin_legSeq_of_le_div hc₁₂ hqn hc₂_lt_k₀.le hk₀_le_q, Nat.cast_sub hk₀_le_q,
        hn_cast]
      have hn_ge : (0 : ℤ) ≤ ((n : ℤ) - 1 - q) * c₂ := by apply mul_nonneg <;> omega
      have hmin2 : (1 : ℤ) ≤ ((min (c₂ + rem) k₀ : ℕ) : ℤ) := by
        have : 1 ≤ min (c₂ + rem) k₀ := by omega
        exact_mod_cast this
      by_cases hk₀_le_c₁ : k₀ ≤ c₁
      · rw [Nat.min_eq_right hk₀_le_c₁]
        have hlin : (0 : ℤ) ≤ (k₀ : ℤ) * ((q : ℤ) - 1 - c₁) := by apply mul_nonneg <;> omega
        have hident : (k₀ : ℤ) * ((k₀ : ℤ) - 1) - (k₀ : ℤ) * c₁ + ((q : ℤ) - k₀) * k₀ =
            (k₀ : ℤ) * ((q : ℤ) - 1 - c₁) := by ring
        linarith only [hlin, hmin2, hn_ge, hident]
      · rw [Nat.min_eq_left (by omega : c₁ ≤ k₀)]
        have hsq : (0 : ℤ) ≤ ((k₀ : ℤ) - c₁) * ((k₀ : ℤ) - c₁ - 1) := by
          apply mul_nonneg <;> omega
        have hlin : (0 : ℤ) ≤ (c₁ : ℤ) * ((q : ℤ) - c₁ - 1) := by apply mul_nonneg <;> omega
        have hident : (k₀ : ℤ) * ((k₀ : ℤ) - 1) - (k₀ : ℤ) * c₁ + ((q : ℤ) - k₀) * c₁ =
            ((k₀ : ℤ) - c₁) * ((k₀ : ℤ) - c₁ - 1) + (c₁ : ℤ) * ((q : ℤ) - c₁ - 1) := by ring
        linarith only [hsq, hlin, hmin2, hn_ge, hident]
    linarith only [hpos, hmargin_k₀]
  have hmq_le : egMargin (legSeq n σ c₁ c₂) q ≤ egMargin (legSeq n σ c₁ c₂) k₀ := by
    have hk₀_c₁ : k₀ ≤ c₁ := hk₀_le_q.trans hq_le_c₁
    have h1 := egMargin_legSeq_of_le_div (n := n) (σ := σ) hc₁₂ hqn hc₂_lt_k₀.le hk₀_le_q
    have h2 := egMargin_legSeq_of_le_div (n := n) (σ := σ) hc₁₂ hqn
      (hc₂_lt_k₀.le.trans hk₀_le_q) le_rfl
    rw [Nat.min_eq_right hk₀_c₁, Nat.cast_sub hk₀_le_q] at h1
    rw [Nat.min_eq_right hq_le_c₁, Nat.sub_self, Nat.cast_zero, zero_mul] at h2
    have hlip_nat : min (c₂ + rem) q ≤ min (c₂ + rem) k₀ + (q - k₀) := by omega
    have hlip : ((min (c₂ + rem) q : ℕ) : ℤ) - ((min (c₂ + rem) k₀ : ℕ) : ℤ) ≤
        (q : ℤ) - k₀ := by
      have hc := Int.ofNat_le.mpr hlip_nat
      rw [Nat.cast_add, Nat.cast_sub hk₀_le_q] at hc
      linarith only [hc]
    have hslope : (0 : ℤ) ≤ ((q : ℤ) - k₀) * ((c₁ : ℤ) - q) := by apply mul_nonneg <;> omega
    have hident :
        ((k₀ : ℤ) * ((k₀ : ℤ) - 1) - (k₀ : ℤ) * c₁ + ((q : ℤ) - k₀) * k₀) -
          ((q : ℤ) * ((q : ℤ) - 1) - (q : ℤ) * c₁ + 0) =
        ((q : ℤ) - k₀) * ((c₁ : ℤ) - q) + ((q : ℤ) - k₀) := by ring
    linarith only [h1, h2, hlip, hslope, hident]
  exact hmq_le.trans_lt hmargin_k₀

private theorem quad_neg_succ_div_of_egMargin_succ_div_neg {n σ c₁ c₂ : ℕ} (hc₁₂ : c₂ < c₁)
    (hqn : (σ - n * c₂) / (c₁ - c₂) < n)
    (hc₂_le : c₂ ≤ (σ - n * c₂) / (c₁ - c₂) + 1)
    (hM_neg : egMargin (legSeq n σ c₁ c₂) ((σ - n * c₂) / (c₁ - c₂) + 1) < 0) :
    (((σ - n * c₂) / (c₁ - c₂) + 1 : ℕ) : ℤ) ^ 2 -
      ((c₁ : ℤ) + c₂ + 1) * (((σ - n * c₂) / (c₁ - c₂) + 1 : ℕ) : ℤ) + (n : ℤ) * c₂ < 0 := by
  set L := legSeq n σ c₁ c₂
  set q := (σ - n * c₂) / (c₁ - c₂)
  set rem := (σ - n * c₂) % (c₁ - c₂)
  have hrem_lt : rem < c₁ - c₂ := Nat.mod_lt _ (by omega)
  have hdiv : (c₁ - c₂) * q + rem = σ - n * c₂ := Nat.div_add_mod _ _
  have hq1_le_n : q + 1 ≤ n := by omega
  unfold egMargin at hM_neg
  have hpref : (∑ i : Fin n with i.1 < q + 1, (L i : ℤ)) = (q : ℤ) * c₁ + c₂ + rem := by
    have hp := prefix_sum_legSeq_of_lt (n := n) (σ := σ) hc₁₂ hq1_le_n
    have hnot_le : ¬ q + 1 ≤ (σ - n * c₂) / (c₁ - c₂) := by omega
    simp only [hnot_le, ↓reduceIte] at hp
    have hp' : ∑ i : Fin n with i.1 < q + 1, L i = q * c₁ + c₂ + rem := by
      dsimp only [L]
      rw [hp, ← hdiv]
      zify [hc₁₂.le]
      ring
    exact_mod_cast hp'
  have hsuff : (∑ i : Fin n with q + 1 ≤ i.1, ((min (L i) (q + 1) : ℕ) : ℤ)) =
      (((n - (q + 1) : ℕ) : ℤ) * c₂) := by
    have hconst : ∀ i ∈ (Finset.univ.filter fun i : Fin n ↦ q + 1 ≤ i.1),
        ((min (L i) (q + 1) : ℕ) : ℤ) = c₂ := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      dsimp only [L]
      rw [legSeq_eq_c₂_of_gt_div hc₁₂ (by omega), Nat.min_eq_left hc₂_le]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_filter_val_ge hq1_le_n,
      nsmul_eq_mul]
  rw [hpref, hsuff, Nat.cast_sub hq1_le_n] at hM_neg
  have hrem_bound : (c₂ : ℤ) + rem < c₁ := by omega
  push_cast at hM_neg ⊢
  have hident :
      (((q : ℤ) + 1) ^ 2 - ((c₁ : ℤ) + c₂ + 1) * ((q : ℤ) + 1) + (n : ℤ) * c₂) -
        (((q : ℤ) + 1) * ((q : ℤ) + 1 - 1) + ((n : ℤ) - ((q : ℤ) + 1)) * c₂ -
          ((q : ℤ) * c₁ + c₂ + rem)) =
      (c₂ : ℤ) + rem - c₁ := by ring
  linarith only [hM_neg, hrem_bound, hident]

/-- If `legSeq n σ c₁ c₂` (with `1 ≤ c₂ < c₁ < n`, `n * c₂ ≤ σ < n * c₁`, and `σ` even) fails
`SimpleGraph.IsErdosGallai`, then there exists a critical index `k : ℕ` within distance `1` of
`α = (σ - n * c₂) / (c₁ - c₂)` satisfying `(k : ℤ) ^ 2 - (c₁ + c₂ + 1) * k + n * c₂ < 0`. -/
theorem exists_critical_index_of_not_isErdosGallai_legSeq {n σ c₁ c₂ : ℕ}
    (hc₂ : 1 ≤ c₂) (hc₁₂ : c₂ < c₁) (hc₁ : c₁ < n) (hlow : n * c₂ ≤ σ)
    (hhigh_lt : σ < n * c₁) (hσ_even : Even σ)
    (hnleg : ¬ IsErdosGallai (legSeq n σ c₁ c₂)) :
    ∃ k : ℕ,
      (k : ℤ) ^ 2 - ((c₁ : ℤ) + c₂ + 1) * k + (n : ℤ) * c₂ < 0 ∧
      |(((σ : ℝ) - n * c₂) / ((c₁ : ℝ) - c₂)) - (k : ℝ)| ≤ 1 := by
  set L := legSeq n σ c₁ c₂
  set q := (σ - n * c₂) / (c₁ - c₂)
  set rem := (σ - n * c₂) % (c₁ - c₂)
  have hqn : q < n := by
    refine Nat.div_lt_of_lt_mul ?_
    zify [hc₁₂.le, hlow]
    linarith
  have hrem_lt : rem < c₁ - c₂ := Nat.mod_lt _ (by omega)
  have hdiv : (c₁ - c₂) * q + rem = σ - n * c₂ := Nat.div_add_mod _ _
  have hL_sum : ∑ i, L i = σ := sum_legSeq hc₁₂.le hlow hhigh_lt.le
  rw [isErdosGallai_iff] at hnleg
  push Not at hnleg
  obtain ⟨k₀, _, hk₀n, hk₀_fail⟩ := hnleg (antitone_legSeq n σ c₁ c₂) (hL_sum.symm ▸ hσ_even)
    fun i ↦ (legSeq_bounds n σ hc₁₂.le i).2.trans_lt hc₁
  simp_rw [Nat.min_comm k₀] at hk₀_fail
  have hmargin_k₀ : egMargin L k₀ < 0 := by
    by_contra hge
    exact not_le_of_gt hk₀_fail ((egMargin_nonneg_iff L k₀).mp (not_lt.mp hge))
  have hc₂_lt_k₀ : c₂ < k₀ := by
    by_contra hle
    have hnn := egMargin_nonneg_of_le_c₂ (d := L) hc₁ (fun i ↦ legSeq_bounds n σ hc₁₂.le i)
      (not_lt.mp hle)
    linarith only [hmargin_k₀, hnn]
  have hα_bounds : (q : ℝ) ≤ ((σ : ℝ) - n * c₂) / ((c₁ : ℝ) - c₂) ∧
      ((σ : ℝ) - n * c₂) / ((c₁ : ℝ) - c₂) < (q : ℝ) + 1 ∧
      (rem = 0 → ((σ : ℝ) - n * c₂) / ((c₁ : ℝ) - c₂) = q) := by
    have hd_pos : (0 : ℝ) < (c₁ : ℝ) - c₂ := sub_pos.mpr (by exact_mod_cast hc₁₂)
    have hnum_eq : ((σ : ℝ) - n * c₂) = ((c₁ : ℝ) - c₂) * q + rem := by
      have hc := congrArg (Nat.cast (R := ℝ)) hdiv
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hc₁₂.le, Nat.cast_sub hlow, Nat.cast_mul] at hc
      linarith
    refine ⟨?_, ?_, fun hrem0 ↦ ?_⟩
    · rw [le_div_iff₀ hd_pos]
      have : (0 : ℝ) ≤ rem := Nat.cast_nonneg rem
      linarith
    · rw [div_lt_iff₀ hd_pos]
      have h1 : (rem : ℝ) < ((c₁ - c₂ : ℕ) : ℝ) := by exact_mod_cast hrem_lt
      rw [Nat.cast_sub hc₁₂.le] at h1
      linarith
    · rw [div_eq_iff hd_pos.ne']
      simp [hrem0] at hnum_eq
      linarith
  by_cases hk₀_le_q : k₀ ≤ q
  · have hmq_neg : egMargin L q < 0 :=
      egMargin_div_neg_of_le_div hc₂ hc₁₂ hqn hc₂_lt_k₀ hk₀_le_q hmargin_k₀
    refine ⟨q, quad_neg_of_egMargin_div_neg hc₁₂ hqn (hc₂_lt_k₀.le.trans hk₀_le_q) hmq_neg, ?_⟩
    rw [abs_le]
    exact ⟨by linarith only [hα_bounds.1], by linarith only [hα_bounds.2.1]⟩
  · have hq1_le_k₀ : q + 1 ≤ k₀ := by omega
    set M := max (q + 1) c₂
    have hmono : egMargin L M ≤ egMargin L k₀ := by
      refine egMargin_mono_on_Icc (antitone_legSeq n σ c₁ c₂)
        (max_le hq1_le_k₀ hc₂_lt_k₀.le) hk₀n fun k hkn hMk ↦ ?_
      have hLk : L ⟨k, hkn⟩ = c₂ := legSeq_eq_c₂_of_gt_div hc₁₂ (show q < k by omega)
      exact hLk.trans_le (by omega)
    have hM_neg : egMargin L M < 0 := hmono.trans_lt hmargin_k₀
    have hc₂_lt_q1 : c₂ < q + 1 := by
      by_contra hle
      rw [show M = c₂ from max_eq_right (not_lt.mp hle)] at hM_neg
      have hnn := egMargin_nonneg_of_le_c₂ (d := L) hc₁ (fun i ↦ legSeq_bounds n σ hc₁₂.le i)
        le_rfl
      linarith only [hM_neg, hnn]
    rw [show M = q + 1 from max_eq_left hc₂_lt_q1.le] at hM_neg
    by_cases hrem0 : rem = 0
    · have hcq : c₂ ≤ q := by omega
      have hLq_le : L ⟨q, hqn⟩ ≤ q := by
        dsimp only [L]
        rw [legSeq_apply_of_lt hc₁₂ ⟨q, hqn⟩]
        change (if q < q then c₁ else if q = q then c₂ + rem else c₂) ≤ q
        simp [hrem0, hcq]
      have hq_le_q1 : egMargin L q ≤ egMargin L (q + 1) :=
        egMargin_le_succ_of_antitone_of_le (antitone_legSeq n σ c₁ c₂) hqn hLq_le
      refine ⟨q, quad_neg_of_egMargin_div_neg hc₁₂ hqn hcq (hq_le_q1.trans_lt hM_neg), ?_⟩
      rw [hα_bounds.2.2 hrem0, sub_self, abs_zero]
      norm_num
    · refine ⟨q + 1, quad_neg_succ_div_of_egMargin_succ_div_neg hc₁₂ hqn hc₂_lt_q1.le hM_neg, ?_⟩
      rw [Nat.cast_add, Nat.cast_one, abs_le]
      exact ⟨by linarith only [hα_bounds.1], by linarith only [hα_bounds.2.1]⟩

private theorem isGraphical_const_of_even_mul {n c : ℕ} (heven : Even (n * c)) (hcn : c < n) :
    IsGraphical (fun _ : Fin n ↦ c) := by
  have hanti : Antitone (fun _ : Fin n ↦ c) := fun _ _ _ ↦ le_rfl
  rw [← isErdosGallai_iff_isGraphical hanti, isErdosGallai_iff]
  refine ⟨hanti, ?_, fun _ ↦ hcn, fun k hk1 hkn ↦ ?_⟩
  · simpa using heven
  · have hlhs : (∑ _i : Fin n with _i.1 < k, c) = k * c := by
      rw [Finset.sum_const, card_filter_val_lt hkn, smul_eq_mul]
    have hrhs : (∑ _i : Fin n with k ≤ _i.1, min k c) = (n - k) * min k c := by
      rw [Finset.sum_const, card_filter_val_ge hkn, smul_eq_mul]
    rw [hlhs, hrhs]
    by_cases hkc : k ≤ c
    · rw [Nat.min_eq_left hkc]
      have hc_le : c ≤ n - 1 := by omega
      have h1 : k * (k - 1) + (n - k) * k = k * (n - 1) := by
        zify [hk1, hkn, show 1 ≤ n by omega]
        ring
      rw [h1]
      exact Nat.mul_le_mul_left k hc_le
    · have hck : c ≤ k - 1 := by omega
      exact (Nat.mul_le_mul_left k hck).trans (Nat.le_add_right _ _)

/-- If a simple degree sequence region `simpleRegion n σ c₁ c₂` (with `1 ≤ c₂` and `c₁ < n`) is
not fully graphic, then `c₂ < c₁`, the discriminant `Q = regionDiscriminant n c₁ c₂` is strictly
positive, and `|((σ - n * c₂) / ((c₁ - c₂) / 2)) - (1 + c₁ + c₂)| ≤ √Q + 2`. -/
theorem not_isFullyGraphic_simpleRegion_bounds {n σ c₁ c₂ : ℕ}
    (hc₂ : 1 ≤ c₂) (hc₁ : c₁ < n)
    (hnfg : ¬ IsFullyGraphic (simpleRegion n σ c₁ c₂)) :
    c₂ < c₁ ∧
    0 < regionDiscriminant n c₁ c₂ ∧
    |((σ : ℝ) - n * c₂) / (((c₁ : ℝ) - c₂) / 2) - (1 + c₁ + c₂)| ≤
      Real.sqrt (regionDiscriminant n c₁ c₂) + 2 := by
  have hnfg_ex := hnfg
  rw [isFullyGraphic_iff] at hnfg_ex
  push Not at hnfg_ex
  obtain ⟨d₀, hd₀, _⟩ := hnfg_ex
  rw [mem_simpleRegion_iff] at hd₀
  have hn_pos : 0 < n := by omega
  have hc₁₂ : c₂ ≤ c₁ := by
    have hb0 := hd₀.2.1 ⟨0, hn_pos⟩
    omega
  have hσ_even : Even σ := hd₀.2.2 ▸ hd₀.1.even_sum
  have hlow : n * c₂ ≤ σ := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (hd₀.2.1 i).1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hd₀.2.2] at h
    exact h
  have hhigh : σ ≤ n * c₁ := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (hd₀.2.1 i).2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hd₀.2.2] at h
    exact h
  have hlow_lt : n * c₂ < σ := by
    refine lt_of_le_of_ne hlow fun h_eq ↦ hnfg ?_
    rw [isFullyGraphic_iff]
    intro d hd
    rw [mem_simpleRegion_iff] at hd
    have hsum_eq : ∑ i : Fin n, c₂ = ∑ i : Fin n, d i := by
      simp [hd.2.2, ← h_eq]
    have hall := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun i _ ↦ (hd.2.1 i).1).mp hsum_eq
    have hd_const : d = fun _ : Fin n ↦ c₂ := by
      ext i
      exact (hall i (Finset.mem_univ i)).symm
    rw [hd_const]
    exact isGraphical_const_of_even_mul (h_eq ▸ hσ_even) (hc₁₂.trans_lt hc₁)
  have hhigh_lt : σ < n * c₁ := by
    refine lt_of_le_of_ne hhigh fun h_eq ↦ hnfg ?_
    rw [isFullyGraphic_iff]
    intro d hd
    rw [mem_simpleRegion_iff] at hd
    have hsum_eq : ∑ i : Fin n, d i = ∑ i : Fin n, c₁ := by
      simp [hd.2.2, h_eq]
    have hall := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun i _ ↦ (hd.2.1 i).2).mp hsum_eq
    have hd_const : d = fun _ : Fin n ↦ c₁ := by
      ext i
      exact hall i (Finset.mem_univ i)
    rw [hd_const]
    exact isGraphical_const_of_even_mul (h_eq ▸ hσ_even) hc₁
  have hc_lt : c₂ < c₁ := by
    by_contra hge
    have heq : c₁ = c₂ := by omega
    subst heq
    omega
  have hnleg_gr : ¬ IsGraphical (legSeq n σ c₁ c₂) := fun hgr ↦
    hnfg ((isFullyGraphic_simpleRegion_iff_isGraphical_legSeq hc₂ hc₁₂ hc₁ hσ_even hlow hhigh).mpr
      hgr)
  have hnleg_eg : ¬ IsErdosGallai (legSeq n σ c₁ c₂) := fun heg ↦
    hnleg_gr ((isErdosGallai_iff_isGraphical (antitone_legSeq n σ c₁ c₂)).mp heg)
  obtain ⟨k, hquad, hdist⟩ :=
    exists_critical_index_of_not_isErdosGallai_legSeq hc₂ hc_lt hc₁ hlow hhigh_lt
      hσ_even hnleg_eg
  have hsq_lt_Q : (2 * (k : ℤ) - (1 + c₁ + c₂)) ^ 2 < regionDiscriminant n c₁ c₂ := by
    rw [regionDiscriminant_eq_sum_sq]
    have h4 : 4 * ((k : ℤ) ^ 2 - ((c₁ : ℤ) + c₂ + 1) * k + (n : ℤ) * c₂) < 0 := by linarith
    linarith [show (2 * (k : ℤ) - (1 + c₁ + c₂)) ^ 2 -
        (((c₁ : ℤ) + c₂ + 1) ^ 2 - 4 * (n : ℤ) * c₂) =
      4 * ((k : ℤ) ^ 2 - ((c₁ : ℤ) + c₂ + 1) * k + (n : ℤ) * c₂) by ring]
  have hQ_pos : 0 < regionDiscriminant n c₁ c₂ := by
    have hnn : 0 ≤ (2 * (k : ℤ) - (1 + c₁ + c₂)) ^ 2 := sq_nonneg _
    linarith
  refine ⟨hc_lt, hQ_pos, ?_⟩
  have hsq_real : (2 * (k : ℝ) - (1 + c₁ + c₂)) ^ 2 ≤ (regionDiscriminant n c₁ c₂ : ℝ) := by
    have hle_int : (2 * (k : ℤ) - (1 + c₁ + c₂)) ^ 2 ≤ regionDiscriminant n c₁ c₂ := hsq_lt_Q.le
    have hcast := Int.cast_le (R := ℝ).mpr hle_int
    push_cast at hcast
    exact hcast
  have habs_k : |2 * (k : ℝ) - (1 + c₁ + c₂)| ≤ Real.sqrt (regionDiscriminant n c₁ c₂) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq_real
  set α : ℝ := ((σ : ℝ) - n * c₂) / ((c₁ : ℝ) - c₂)
  have hd_ne : ((c₁ : ℝ) - c₂) ≠ 0 := (sub_pos.mpr (by exact_mod_cast hc_lt)).ne'
  have hratio : ((σ : ℝ) - n * c₂) / (((c₁ : ℝ) - c₂) / 2) = 2 * α := by
    dsimp [α]
    field_simp
  rw [hratio]
  have hsplit : 2 * α - (1 + c₁ + c₂) = 2 * (α - (k : ℝ)) + (2 * (k : ℝ) - (1 + c₁ + c₂)) := by
    ring
  calc
    |2 * α - (1 + c₁ + c₂)| = |2 * (α - (k : ℝ)) + (2 * (k : ℝ) - (1 + c₁ + c₂))| := by
      rw [hsplit]
    _ ≤ |2 * (α - (k : ℝ))| + |2 * (k : ℝ) - (1 + c₁ + c₂)| := abs_add_le _ _
    _ = 2 * |α - (k : ℝ)| + |2 * (k : ℝ) - (1 + c₁ + c₂)| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ 2 * 1 + Real.sqrt (regionDiscriminant n c₁ c₂) := by linarith
    _ = Real.sqrt (regionDiscriminant n c₁ c₂) + 2 := by ring

end Discriminant

/-! ### Concrete nontrivial negative witness -/

section Witness

private theorem not_isGraphical_fin4_3311 : ¬ IsGraphical (![3, 3, 1, 1] : Fin 4 → ℕ) := by
  intro hg
  have hpref := hg.isErdosGallaiPrefix 2
  rw [isErdosGallaiPrefix_iff] at hpref
  revert hpref
  decide

/-- Concrete nontrivial witness on `Fin 4` (`n = 4, σ = 8, c₁ = 3, c₂ = 1`):
`legSeq 4 8 3 1 = ![3, 3, 1, 1]`, `simpleRegion 4 8 3 1` is not fully graphic, and
`regionDiscriminant 4 3 1 = 9 > 0` with `|(8 - 4) / 1 - 5| = 1 ≤ √9 + 2 = 5`. -/
theorem not_isFullyGraphic_simpleRegion_fin4_witness :
    Nontrivial (Fin 4) ∧
    legSeq 4 8 3 1 = ![3, 3, 1, 1] ∧
    ¬ IsFullyGraphic (simpleRegion 4 8 3 1) ∧
    regionDiscriminant 4 3 1 = 9 ∧
    0 < regionDiscriminant 4 3 1 ∧
    |((8 : ℝ) - 4 * 1) / (((3 : ℝ) - 1) / 2) - (1 + 3 + 1)| ≤
      Real.sqrt (regionDiscriminant 4 3 1) + 2 := by
  have hleg : legSeq 4 8 3 1 = ![3, 3, 1, 1] := by
    ext i
    fin_cases i <;> simp
  have hnfg : ¬ IsFullyGraphic (simpleRegion 4 8 3 1) := by
    rw [isFullyGraphic_iff]
    intro hfg
    have hmem : legSeq 4 8 3 1 ∈ simpleRegion 4 8 3 1 :=
      legSeq_mem_simpleRegion (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)
    have hgr := hfg _ hmem
    rw [hleg] at hgr
    exact not_isGraphical_fin4_3311 hgr
  have hbounds := not_isFullyGraphic_simpleRegion_bounds (n := 4) (σ := 8) (c₁ := 3) (c₂ := 1)
    (by decide) (by decide) hnfg
  have hdisc : regionDiscriminant 4 3 1 = 9 := by rfl
  exact ⟨inferInstance, hleg, hnfg, hdisc, hbounds.2.1, by simpa using hbounds.2.2⟩

end Witness

end Papers.arxiv_2511_13564
