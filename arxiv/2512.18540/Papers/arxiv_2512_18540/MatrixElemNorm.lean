module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cao, Luca Furieri, "Distributed
   Control of Network Systems in the Space of Stabilizing Graph Neural Network Policies",
   arXiv:2512.18540 (v2), https://arxiv.org/abs/2512.18540. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Element-Wise Matrix $p$-Norm and Submultiplicativity

Formalizes the element-wise matrix $p$-norm `‖A‖_p = (∑ i, ∑ j, |A i j| ^ p) ^ (1 / p)`, its
basic norm and Lipschitz entrywise properties, submultiplicativity `‖A * B‖_p ≤ ‖A‖_p * ‖B‖_p`
for `1 ≤ p ≤ 2`, and the sharp `k ^ (1 - 2 / p)` inner-dimension growth bound for `2 < p` used in
`arXiv:2512.18540v2` (Section 3.2).

## Main declarations

- `elemNorm`, `elemNorm_def`, `elemNorm_nonneg`, `elemNorm_zero`, `elemNorm_neg`, `elemNorm_smul`,
  `elemNorm_add_le`, `elemNorm_sub_le`, `elemNorm_entrywise_le`, `elemNorm_map_le_of_abs_le`,
  `elemNorm_map_sub_le_of_lipschitz`: element-wise matrix $p$-norm and basic properties.
- `elemNorm_mul_le_of_le_two`, `elemNorm_mul_le_of_two_lt`: submultiplicativity for `1 ≤ p ≤ 2`
  and inner-dimension bound for `2 < p`.

## Source correspondence

- `arXiv:2512.18540v2`, Section 3.2 (Lemma 1 `lemma_1` and its proof): `elemNorm`,
  `elemNorm_mul_le_of_le_two`.
-/

@[expose] public section

namespace Papers.arxiv_2512_18540

open Finset Matrix

/-! ### Element-wise matrix p-norm and submultiplicativity -/

section ElemNorm

/-- The element-wise matrix $p$-norm `‖A‖_p = (∑ i, ∑ j, |A i j| ^ p) ^ (1 / p)`. -/
noncomputable def elemNorm {m n : Type*} [Fintype m] [Fintype n] (p : ℝ)
    (A : Matrix m n ℝ) : ℝ :=
  (∑ i : m, ∑ j : n, |A i j| ^ p) ^ (1 / p)

/-- Definitional equation for `elemNorm`. -/
theorem elemNorm_def {m n : Type*} [Fintype m] [Fintype n] (p : ℝ) (A : Matrix m n ℝ) :
    elemNorm p A = (∑ i : m, ∑ j : n, |A i j| ^ p) ^ (1 / p) := rfl

/-- The element-wise matrix $p$-norm is nonnegative for every exponent `p`. -/
theorem elemNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (p : ℝ) (A : Matrix m n ℝ) :
    0 ≤ elemNorm p A :=
  Real.rpow_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

/-- For `p ≠ 0`, the element-wise $p$-norm of the zero matrix is `0`. -/
@[simp]
theorem elemNorm_zero {m n : Type*} [Fintype m] [Fintype n] {p : ℝ} (hp : p ≠ 0) :
    elemNorm p (0 : Matrix m n ℝ) = 0 := by
  simp [elemNorm_def, hp]

/-- Negation preserves the element-wise matrix $p$-norm. -/
@[simp]
theorem elemNorm_neg {m n : Type*} [Fintype m] [Fintype n] (p : ℝ) (A : Matrix m n ℝ) :
    elemNorm p (-A) = elemNorm p A := by
  simp [elemNorm_def]

/-- Positive homogeneity `‖c • A‖_p = |c| * ‖A‖_p` for `p ≠ 0`. -/
theorem elemNorm_smul {m n : Type*} [Fintype m] [Fintype n] {p : ℝ} (hp : p ≠ 0)
    (c : ℝ) (A : Matrix m n ℝ) :
    elemNorm p (c • A) = |c| * elemNorm p A := by
  calc
    elemNorm p (c • A)
        = (∑ i : m, ∑ j : n, |c * A i j| ^ p) ^ (1 / p) := rfl
    _ = (|c| ^ p * ∑ i : m, ∑ j : n, |A i j| ^ p) ^ (1 / p) := by
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]
    _ = (|c| ^ p) ^ (1 / p) * (∑ i : m, ∑ j : n, |A i j| ^ p) ^ (1 / p) :=
      Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    _ = |c| * elemNorm p A := by
      rw [← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp, Real.rpow_one, elemNorm_def]

/-- Triangle inequality (Minkowski's inequality) for `elemNorm` when `1 ≤ p`. -/
theorem elemNorm_add_le {m n : Type*} [Fintype m] [Fintype n] {p : ℝ} (hp : 1 ≤ p)
    (A B : Matrix m n ℝ) :
    elemNorm p (A + B) ≤ elemNorm p A + elemNorm p B := by
  rw [elemNorm_def, elemNorm_def, elemNorm_def]
  have h1 : (∑ i : m, ∑ j : n, |(A + B) i j| ^ p) =
      ∑ x : m × n, |A x.1 x.2 + B x.1 x.2| ^ p :=
    (Fintype.sum_prod_type (fun x : m × n ↦ |A x.1 x.2 + B x.1 x.2| ^ p)).symm
  have h2 : (∑ i : m, ∑ j : n, |A i j| ^ p) = ∑ x : m × n, |A x.1 x.2| ^ p :=
    (Fintype.sum_prod_type (fun x : m × n ↦ |A x.1 x.2| ^ p)).symm
  have h3 : (∑ i : m, ∑ j : n, |B i j| ^ p) = ∑ x : m × n, |B x.1 x.2| ^ p :=
    (Fintype.sum_prod_type (fun x : m × n ↦ |B x.1 x.2| ^ p)).symm
  rw [h1, h2, h3]
  exact Real.Lp_add_le Finset.univ (fun x : m × n ↦ A x.1 x.2) (fun x : m × n ↦ B x.1 x.2) hp

/-- Subadditivity `‖A - B‖_p ≤ ‖A‖_p + ‖B‖_p` for `1 ≤ p`. -/
theorem elemNorm_sub_le {m n : Type*} [Fintype m] [Fintype n] {p : ℝ} (hp : 1 ≤ p)
    (A B : Matrix m n ℝ) :
    elemNorm p (A - B) ≤ elemNorm p A + elemNorm p B := by
  rw [sub_eq_add_neg, ← elemNorm_neg p B]
  exact elemNorm_add_le hp A (-B)

/-- Entrywise absolute dominance implies `‖A‖_p ≤ ‖B‖_p` for `0 ≤ p`. -/
theorem elemNorm_entrywise_le {m n : Type*} [Fintype m] [Fintype n] {p : ℝ} (hp : 0 ≤ p)
    {A B : Matrix m n ℝ} (h : ∀ i j, |A i j| ≤ |B i j|) :
    elemNorm p A ≤ elemNorm p B := by
  rw [elemNorm_def, elemNorm_def]
  refine Real.rpow_le_rpow
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      Real.rpow_le_rpow (abs_nonneg _) (h i j) hp)
    (one_div_nonneg.mpr hp)

/-- Pointwise linear growth `|σ x| ≤ L_σ * |x|` yields `‖A.map σ‖_p ≤ L_σ * ‖A‖_p`. -/
theorem elemNorm_map_le_of_abs_le {m n : Type*} [Fintype m] [Fintype n] {σ : ℝ → ℝ}
    {L_σ p : ℝ} (hσ : ∀ x, |σ x| ≤ L_σ * |x|) (hL : 0 ≤ L_σ) (hp : 0 < p)
    (A : Matrix m n ℝ) :
    elemNorm p (A.map σ) ≤ L_σ * elemNorm p A := by
  calc
    elemNorm p (A.map σ) ≤ elemNorm p (L_σ • A) := by
      refine elemNorm_entrywise_le hp.le fun i j ↦ ?_
      simp [abs_of_nonneg hL, hσ (A i j)]
    _ = L_σ * elemNorm p A := by
      rw [elemNorm_smul hp.ne', abs_of_nonneg hL]

/-- Global Lipschitz bound `|σ x - σ y| ≤ L_σ * |x - y|` yields
`‖A.map σ - B.map σ‖_p ≤ L_σ * ‖A - B‖_p`. -/
theorem elemNorm_map_sub_le_of_lipschitz {m n : Type*} [Fintype m] [Fintype n] {σ : ℝ → ℝ}
    {L_σ p : ℝ} (hσ : ∀ x y, |σ x - σ y| ≤ L_σ * |x - y|) (hL : 0 ≤ L_σ) (hp : 0 < p)
    (A B : Matrix m n ℝ) :
    elemNorm p (A.map σ - B.map σ) ≤ L_σ * elemNorm p (A - B) := by
  calc
    elemNorm p (A.map σ - B.map σ) ≤ elemNorm p (L_σ • (A - B)) := by
      refine elemNorm_entrywise_le hp.le fun i j ↦ ?_
      simp [abs_of_nonneg hL, hσ (A i j) (B i j)]
    _ = L_σ * elemNorm p (A - B) := by
      rw [elemNorm_smul hp.ne', abs_of_nonneg hL]

private theorem lq_norm_le_lp_norm {k : Type*} [Fintype k] {f : k → ℝ} (hf : ∀ r, 0 ≤ f r)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    (∑ r : k, f r ^ q) ^ (1 / q) ≤ (∑ r : k, f r ^ p) ^ (1 / p) := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  set S : ℝ := ∑ r : k, f r ^ p
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun r _ ↦ Real.rpow_nonneg (hf r) p
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hSpos
  · have hfr : ∀ r : k, f r = 0 := by
      intro r
      have hrp : f r ^ p = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ Real.rpow_nonneg (hf x) p).mp hS0.symm
          r (Finset.mem_univ r)
      exact (Real.rpow_eq_zero (hf r) hp.ne').mp hrp
    simp [← hS0, hfr, hq.ne', hp.ne']
  · set c : ℝ := S ^ (1 / p)
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hSpos _
    have hcp : c ^ p = S := by
      rw [← Real.rpow_mul hS_nonneg, one_div_mul_cancel hp.ne', Real.rpow_one]
    have hle : ∀ r : k, (f r / c) ^ q ≤ (f r / c) ^ p := by
      intro r
      rcases eq_or_lt_of_le (hf r) with hfr0 | hfrpos
      · simp [← hfr0, hq.ne', hp.ne']
      · have hfrc_pos : 0 < f r / c := div_pos hfrpos hc_pos
        have hfrc_le_one : f r / c ≤ 1 := by
          rw [div_le_one hc_pos]
          have hrp_le : f r ^ p ≤ c ^ p := by
            rw [hcp]
            exact Finset.single_le_sum (fun x _ ↦ Real.rpow_nonneg (hf x) p) (Finset.mem_univ r)
          have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (hf r) p) hrp_le
            (one_div_nonneg.mpr hp.le)
          rwa [← Real.rpow_mul (hf r), ← Real.rpow_mul hc_pos.le,
            mul_one_div_cancel hp.ne', Real.rpow_one, Real.rpow_one] at hrpow
        exact Real.rpow_le_rpow_of_exponent_ge hfrc_pos hfrc_le_one hpq
    have hsum_le : ∑ r : k, f r ^ q ≤ c ^ q := by
      have hdiv_sum : (∑ r : k, f r ^ q) / c ^ q ≤ 1 := by
        calc
          (∑ r : k, f r ^ q) / c ^ q = ∑ r : k, (f r / c) ^ q := by
            simp_rw [Real.div_rpow (hf _) hc_pos.le, ← Finset.sum_div]
          _ ≤ ∑ r : k, (f r / c) ^ p := Finset.sum_le_sum fun r _ ↦ hle r
          _ = S / c ^ p := by
            simp_rw [Real.div_rpow (hf _) hc_pos.le, ← Finset.sum_div, S]
          _ = 1 := by rw [hcp, div_self hSpos.ne']
      exact (div_le_one (Real.rpow_pos_of_pos hc_pos q)).mp hdiv_sum
    calc
      (∑ r : k, f r ^ q) ^ (1 / q) ≤ (c ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow
          (Finset.sum_nonneg fun r _ ↦ Real.rpow_nonneg (hf r) q) hsum_le (one_div_nonneg.mpr hq.le)
      _ = c := by rw [← Real.rpow_mul hc_pos.le, mul_one_div_cancel hq.ne', Real.rpow_one]

private theorem abs_mul_entry_rpow_le_of_le_two {m k n : Type*} [Fintype k]
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (A : Matrix m k ℝ) (B : Matrix k n ℝ) (i : m) (j : n) :
    |(A * B) i j| ^ p ≤ (∑ r : k, |A i r| ^ p) * (∑ r : k, |B r j| ^ p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have habs : |(A * B) i j| ≤ ∑ r : k, |A i r| * |B r j| := by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    rw [abs_mul]
  rcases eq_or_lt_of_le hp1 with rfl | hp_gt
  · simp only [Real.rpow_one] at habs ⊢
    refine habs.trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.single_le_sum
      (fun s _ ↦ mul_nonneg (abs_nonneg (A i r)) (abs_nonneg (B s j))) (Finset.mem_univ r)
  · set q : ℝ := p / (p - 1)
    have hpq_conj : Real.HolderConjugate p q := Real.HolderConjugate.conjExponent hp_gt
    have hp_le_q : p ≤ q := by
      rw [le_div_iff₀ (sub_pos.mpr hp_gt)]
      nlinarith
    have hholder := Real.inner_le_Lp_mul_Lq Finset.univ
      (fun r ↦ |A i r|) (fun r ↦ |B r j|) hpq_conj
    simp_rw [abs_abs] at hholder
    have hlq := lq_norm_le_lp_norm (fun r ↦ abs_nonneg (B r j)) hp_pos hp_le_q
    have hmul : |(A * B) i j| ≤
        (∑ r : k, |A i r| ^ p) ^ (1 / p) * (∑ r : k, |B r j| ^ p) ^ (1 / p) := by
      refine habs.trans (hholder.trans ?_)
      exact mul_le_mul_of_nonneg_left hlq
        (Real.rpow_nonneg (Finset.sum_nonneg fun r _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _)
    calc
      |(A * B) i j| ^ p ≤
          ((∑ r : k, |A i r| ^ p) ^ (1 / p) * (∑ r : k, |B r j| ^ p) ^ (1 / p)) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) hmul hp_pos.le
      _ = (∑ r : k, |A i r| ^ p) * (∑ r : k, |B r j| ^ p) := by
        have hA : 0 ≤ ∑ r : k, |A i r| ^ p :=
          Finset.sum_nonneg fun r _ ↦ Real.rpow_nonneg (abs_nonneg _) p
        have hB : 0 ≤ ∑ r : k, |B r j| ^ p :=
          Finset.sum_nonneg fun r _ ↦ Real.rpow_nonneg (abs_nonneg _) p
        rw [Real.mul_rpow (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _),
          ← Real.rpow_mul hA, ← Real.rpow_mul hB, one_div_mul_cancel hp_pos.ne']
        simp_rw [Real.rpow_one]

/-- Submultiplicativity `‖A * B‖_p ≤ ‖A‖_p * ‖B‖_p` of the element-wise $p$-norm for `1 ≤ p ≤ 2`
(in particular for `p = 1` and the Frobenius norm `p = 2`). -/
theorem elemNorm_mul_le_of_le_two {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (A : Matrix m k ℝ) (B : Matrix k n ℝ) :
    elemNorm p (A * B) ≤ elemNorm p A * elemNorm p B := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hsum : ∑ i : m, ∑ j : n, |(A * B) i j| ^ p ≤
      (∑ i : m, ∑ r : k, |A i r| ^ p) * (∑ r : k, ∑ j : n, |B r j| ^ p) := by
    calc
      ∑ i : m, ∑ j : n, |(A * B) i j| ^ p
          ≤ ∑ i : m, ∑ j : n, (∑ r : k, |A i r| ^ p) * (∑ r : k, |B r j| ^ p) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          abs_mul_entry_rpow_le_of_le_two hp1 hp2 A B i j
      _ = (∑ i : m, ∑ r : k, |A i r| ^ p) * (∑ j : n, ∑ r : k, |B r j| ^ p) := by
        rw [← Finset.sum_mul_sum]
      _ = (∑ i : m, ∑ r : k, |A i r| ^ p) * (∑ r : k, ∑ j : n, |B r j| ^ p) := by
        rw [Finset.sum_comm (f := fun j r ↦ |B r j| ^ p)]
  have hA : 0 ≤ ∑ i : m, ∑ r : k, |A i r| ^ p :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hB : 0 ≤ ∑ r : k, ∑ j : n, |B r j| ^ p :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  rw [elemNorm_def, elemNorm_def, elemNorm_def, ← Real.mul_rpow hA hB]
  exact Real.rpow_le_rpow
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    hsum (one_div_nonneg.mpr hp_pos.le)

private theorem lq_norm_le_card_mul_lp_norm {k : Type*} [Fintype k] {f : k → ℝ}
    (hf : ∀ r, 0 ≤ f r) {p : ℝ} (hp : 2 < p) :
    (∑ r : k, f r ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) ≤
      (Fintype.card k : ℝ) ^ (1 - 2 / p) * (∑ r : k, f r ^ p) ^ (1 / p) := by
  have hp1 : 1 < p := by linarith
  set q : ℝ := p / (p - 1)
  have hpq_conj : Real.HolderConjugate p q := Real.HolderConjugate.conjExponent hp1
  have hq_pos : 0 < q := hpq_conj.symm.pos
  have hq_lt_p : q < p := by
    rw [div_lt_iff₀ (sub_pos.mpr hp1)]
    nlinarith
  set r' : ℝ := p / q
  have hr'1 : 1 < r' := (one_lt_div hq_pos).mpr hq_lt_p
  set s' : ℝ := r' / (r' - 1)
  have hrs_conj : Real.HolderConjugate r' s' := Real.HolderConjugate.conjExponent hr'1
  have hholder := Real.inner_le_Lp_mul_Lq Finset.univ
    (fun x ↦ f x ^ q) (fun _ : k ↦ (1 : ℝ)) hrs_conj
  have hsum_q : ∑ x : k, f x ^ q ≤
      (∑ x : k, f x ^ p) ^ (1 / r') * (Fintype.card k : ℝ) ^ (1 / s') := by
    have h1 : (∑ x : k, |f x ^ q| ^ r') = ∑ x : k, f x ^ p := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [abs_of_nonneg (Real.rpow_nonneg (hf x) q), ← Real.rpow_mul (hf x)]
      simp [r', mul_div_cancel₀ _ hq_pos.ne']
    have h2 : (∑ _x : k, |(1 : ℝ)| ^ s') = (Fintype.card k : ℝ) := by simp
    have h3 : (∑ x : k, f x ^ q * 1) = ∑ x : k, f x ^ q := by simp
    rw [h1, h2, h3] at hholder
    exact hholder
  have hfp_nonneg : 0 ≤ ∑ x : k, f x ^ p :=
    Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (hf x) p
  have hcard_nonneg : 0 ≤ (Fintype.card k : ℝ) := Nat.cast_nonneg _
  calc
    (∑ x : k, f x ^ q) ^ (1 / q)
        ≤ ((∑ x : k, f x ^ p) ^ (1 / r') * (Fintype.card k : ℝ) ^ (1 / s')) ^ (1 / q) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (hf x) q) hsum_q
        (one_div_nonneg.mpr hq_pos.le)
    _ = (∑ x : k, f x ^ p) ^ ((1 / r') * (1 / q)) *
          (Fintype.card k : ℝ) ^ ((1 / s') * (1 / q)) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hfp_nonneg _) (Real.rpow_nonneg hcard_nonneg _),
        ← Real.rpow_mul hfp_nonneg, ← Real.rpow_mul hcard_nonneg]
    _ = (Fintype.card k : ℝ) ^ (1 - 2 / p) * (∑ x : k, f x ^ p) ^ (1 / p) := by
      have hexp1 : (1 / r') * (1 / q) = 1 / p := by
        simp only [r']
        field_simp
      have hexp2 : (1 / s') * (1 / q) = 1 - 2 / p := by
        have hs' : 1 / s' = 1 - 1 / r' := by
          simp only [one_div]
          exact eq_sub_of_add_eq' hrs_conj.inv_add_inv_eq_one
        rw [hs']
        simp only [r', q]
        field_simp
        ring
      rw [hexp1, hexp2, mul_comm]

/-- For `2 < p`, submultiplicativity of `elemNorm` carries the inner-dimension factor
`(Fintype.card k : ℝ) ^ (1 - 2 / p)`. -/
theorem elemNorm_mul_le_of_two_lt {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    {p : ℝ} (hp : 2 < p) (A : Matrix m k ℝ) (B : Matrix k n ℝ) :
    elemNorm p (A * B) ≤ (Fintype.card k : ℝ) ^ (1 - 2 / p) * elemNorm p A * elemNorm p B := by
  have hp1 : 1 < p := by linarith
  have hp_pos : 0 < p := by linarith
  set q : ℝ := p / (p - 1)
  have hpq_conj : Real.HolderConjugate p q := Real.HolderConjugate.conjExponent hp1
  set C : ℝ := (Fintype.card k : ℝ) ^ (1 - 2 / p)
  have hC_nonneg : 0 ≤ C := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hentry : ∀ i j, |(A * B) i j| ^ p ≤
      C ^ p * (∑ r : k, |A i r| ^ p) * (∑ r : k, |B r j| ^ p) := by
    intro i j
    have habs : |(A * B) i j| ≤ ∑ r : k, |A i r| * |B r j| := by
      rw [Matrix.mul_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
      rw [abs_mul]
    have hholder := Real.inner_le_Lp_mul_Lq Finset.univ
      (fun r ↦ |A i r|) (fun r ↦ |B r j|) hpq_conj
    simp_rw [abs_abs] at hholder
    have hlq := lq_norm_le_card_mul_lp_norm (fun r ↦ abs_nonneg (B r j)) hp
    have hA_nonneg : 0 ≤ ∑ r : k, |A i r| ^ p :=
      Finset.sum_nonneg fun r _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have hB_nonneg : 0 ≤ ∑ r : k, |B r j| ^ p :=
      Finset.sum_nonneg fun r _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have hmul : |(A * B) i j| ≤
        C * (∑ r : k, |A i r| ^ p) ^ (1 / p) * (∑ r : k, |B r j| ^ p) ^ (1 / p) := by
      calc
        |(A * B) i j| ≤
            (∑ r : k, |A i r| ^ p) ^ (1 / p) * (∑ r : k, |B r j| ^ q) ^ (1 / q) :=
          habs.trans hholder
        _ ≤ (∑ r : k, |A i r| ^ p) ^ (1 / p) * (C * (∑ r : k, |B r j| ^ p) ^ (1 / p)) :=
          mul_le_mul_of_nonneg_left hlq (Real.rpow_nonneg hA_nonneg _)
        _ = C * (∑ r : k, |A i r| ^ p) ^ (1 / p) * (∑ r : k, |B r j| ^ p) ^ (1 / p) := by ring
    calc
      |(A * B) i j| ^ p ≤
          (C * (∑ r : k, |A i r| ^ p) ^ (1 / p) * (∑ r : k, |B r j| ^ p) ^ (1 / p)) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) hmul hp_pos.le
      _ = C ^ p * (∑ r : k, |A i r| ^ p) * (∑ r : k, |B r j| ^ p) := by
        rw [Real.mul_rpow (mul_nonneg hC_nonneg (Real.rpow_nonneg hA_nonneg _))
            (Real.rpow_nonneg hB_nonneg _),
          Real.mul_rpow hC_nonneg (Real.rpow_nonneg hA_nonneg _),
          ← Real.rpow_mul hA_nonneg, ← Real.rpow_mul hB_nonneg,
          one_div_mul_cancel hp_pos.ne']
        simp_rw [Real.rpow_one]
  have hsum : ∑ i : m, ∑ j : n, |(A * B) i j| ^ p ≤
      C ^ p * (∑ i : m, ∑ r : k, |A i r| ^ p) * (∑ r : k, ∑ j : n, |B r j| ^ p) := by
    calc
      ∑ i : m, ∑ j : n, |(A * B) i j| ^ p
          ≤ ∑ i : m, ∑ j : n, C ^ p * (∑ r : k, |A i r| ^ p) * (∑ r : k, |B r j| ^ p) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
      _ = (∑ i : m, C ^ p * (∑ r : k, |A i r| ^ p)) * (∑ j : n, ∑ r : k, |B r j| ^ p) := by
        rw [← Finset.sum_mul_sum]
      _ = C ^ p * (∑ i : m, ∑ r : k, |A i r| ^ p) * (∑ r : k, ∑ j : n, |B r j| ^ p) := by
        rw [← Finset.mul_sum, Finset.sum_comm (f := fun j r ↦ |B r j| ^ p)]
  have hA : 0 ≤ ∑ i : m, ∑ r : k, |A i r| ^ p :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hB : 0 ≤ ∑ r : k, ∑ j : n, |B r j| ^ p :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  rw [elemNorm_def, elemNorm_def, elemNorm_def]
  calc
    (∑ i : m, ∑ j : n, |(A * B) i j| ^ p) ^ (1 / p)
        ≤ (C ^ p * (∑ i : m, ∑ r : k, |A i r| ^ p) * (∑ r : k, ∑ j : n, |B r j| ^ p)) ^ (1 / p) :=
      Real.rpow_le_rpow
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
        hsum (one_div_nonneg.mpr hp_pos.le)
    _ = C * (∑ i : m, ∑ r : k, |A i r| ^ p) ^ (1 / p) *
          (∑ r : k, ∑ j : n, |B r j| ^ p) ^ (1 / p) := by
      rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hC_nonneg p) hA) hB,
        Real.mul_rpow (Real.rpow_nonneg hC_nonneg p) hA,
        ← Real.rpow_mul hC_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

end ElemNorm

end Papers.arxiv_2512_18540
