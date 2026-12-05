module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Liu, "Descent sets of cyclic
   permutations in types B and D", arXiv:2508.02432, https://arxiv.org/abs/2508.02432. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2508_02432.CyclicPatterns
public import «Papers».arxiv_2508_02432.EulerianAndUniformCLT

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mean and Variance of Descent and Flag Major Index on Cyclic Permutations

This module proves Section 2.2 Lemmas 2.11 and 2.12 (`\label{thm:CLLSY}`, `\label{thm:CLLSY2}`) and
the general colored-permutation cyclic first-and-second moment equalities underlying Appendix B
(`\label{thm:coloredCLT}`) of Kevin Liu, *Descent sets of cyclic permutations in types B and D*
(`arXiv:2508.02432`), under standard Lean axioms:

1. **Quadratic closure of consecutive-descent affine forms (`5 ≤ n`)**: Any real-valued function on
   `Equiv.Perm (Fin n)` expressible as an affine combination of consecutive-descent indicators
   `consecDescInd k` satisfies `HasSameCyclicAvg n` together with its square.
2. **Product-fiber first and second moment transfer (`5 ≤ n`)**: Combining Fubini's theorem on
   finite products with `avg_linear_and_sq_signParity_eq` and `avg_linear_and_sq_colorVecsIn_eq`,
   any sum of 2-local sign/color terms that are consecutive-descent-affine in `ω` has the same first
   and second moments on `cyclicPerms n ×ˢ T` as on the full product group.
3. **Lemmas 2.11 and 2.12 (`\label{thm:CLLSY}`, `\label{thm:CLLSY2}`)**: For $n \ge 5$, both the
   expectation and the variance of `desStat` and `fmajStat` under the uniform measure on
   $\mathfrak{C}_{B, n}$, $\mathfrak{C}_{D, n}$, and $\overline{\mathfrak{C}_{D, n}}$ equal their
   expectation and variance under the uniform measure on $B_n$.
4. **Colored cyclic moment equalities (`5 ≤ n`)**: General and specialized first-and-second moment
   theorems on `cyclicPerms n ×ˢ colorVecsIn r n C` for any nonempty color subset
   $C \subseteq \mathbb{Z}_r$.

## Main declarations

- `Papers.«arxiv-2508.02432».consecDescInd`,
  `Papers.«arxiv-2508.02432».hasSameCyclicAvg_sum_affine_and_sq`: consecutive-descent indicator and
  quadratic `HasSameCyclicAvg` closure for $n \ge 5$.
- `Papers.«arxiv-2508.02432».cyclic_signParity_first_second_moment_eq`,
  `Papers.«arxiv-2508.02432».cyclic_colorVecsIn_first_second_moment_eq`: product-fiber first and
  second moment transfer theorems for parity-constrained sign vectors and $\mathbb{Z}_r$-color
  subsets.
- `Papers.«arxiv-2508.02432».mean_and_variance_desStat_cyclicSignedPerms`,
  `Papers.«arxiv-2508.02432».mean_and_variance_desStat_cyclicTypeDPerms`,
  `Papers.«arxiv-2508.02432».mean_and_variance_desStat_cyclicTypeDComplPerms`: Lemma 2.11
  (`\label{thm:CLLSY}`).
- `Papers.«arxiv-2508.02432».mean_and_variance_fmajStat_cyclicSignedPerms`,
  `Papers.«arxiv-2508.02432».mean_and_variance_fmajStat_cyclicTypeDPerms`,
  `Papers.«arxiv-2508.02432».mean_and_variance_fmajStat_cyclicTypeDComplPerms`: Lemma 2.12
  (`\label{thm:CLLSY2}`).
- `Papers.«arxiv-2508.02432».coloredPairDes`, `Papers.«arxiv-2508.02432».coloredPairFmaj`,
  `Papers.«arxiv-2508.02432».cyclic_colorVecsIn_coloredPairDes_moments_eq`,
  `Papers.«arxiv-2508.02432».cyclic_colorVecsIn_coloredPairFmaj_moments_eq`: colored descent and
  flag major index moment equalities on `cyclicPerms n ×ˢ colorVecsIn r n C`.

## Source correspondence

- `main.tex` (`arXiv:2508.02432`):
  - Section 2.2 (`\label{sec:background2}`), lines 262–275 (`\label{thm:CLLSY}`,
    `\label{thm:CLLSY2}`).
  - Appendix B (`\label{appendix:B}`), lines 1227–1231, 1262–1274 (`\label{thm:coloredCLT}`).
-/

public section

namespace Papers.arxiv_2508_02432

open Equiv MeasureTheory ProbabilityTheory

section ConsecutiveDescentQuadratic

/-- Real indicator of a consecutive descent $\omega(k + 1) < \omega(k)$ at $k \in \{0, \dots,
n - 2\}$ for $\omega \in S_n$. -/
def consecDescInd {n : ℕ} (k : Fin (n - 1)) (ω : Equiv.Perm (Fin n)) : ℝ :=
  if ω ⟨k.val + 1, by omega⟩ < ω ⟨k.val, by omega⟩ then 1 else 0

lemma consecDescInd_def {n : ℕ} (k : Fin (n - 1)) :
    consecDescInd k =
      fun ω : Equiv.Perm (Fin n) ↦
        if ω ⟨k.val + 1, by omega⟩ < ω ⟨k.val, by omega⟩ then (1 : ℝ) else 0 := by
  rfl

@[simp] lemma consecDescInd_apply {n : ℕ} (k : Fin (n - 1)) (ω : Equiv.Perm (Fin n)) :
    consecDescInd k ω =
      if ω ⟨k.val + 1, by omega⟩ < ω ⟨k.val, by omega⟩ then (1 : ℝ) else 0 := by
  rfl

/-- An ascending consecutive-pair indicator equals `1 - consecDescInd k ω`. -/
theorem consecAscInd_eq_one_sub_consecDescInd {n : ℕ} (k : Fin (n - 1))
    (ω : Equiv.Perm (Fin n)) :
    (if ω ⟨k.val, by omega⟩ < ω ⟨k.val + 1, by omega⟩ then (1 : ℝ) else 0) =
      1 - consecDescInd k ω := by
  let u : Fin n := ⟨k.val, by omega⟩
  let v : Fin n := ⟨k.val + 1, by omega⟩
  have hne : ω u ≠ ω v := ω.injective.ne fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [u, v] at hv; omega
  change (if ω u < ω v then (1 : ℝ) else 0) = 1 - (if ω v < ω u then (1 : ℝ) else 0)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp [hlt, not_lt_of_gt hlt]
  · simp [hgt, not_lt_of_gt hgt]

/-- Every single consecutive-descent indicator `consecDescInd k` has `HasSameCyclicAvg n` for
$n \ge 3$. -/
theorem hasSameCyclicAvg_consecDescInd {n : ℕ} (hn : 3 ≤ n) (k : Fin (n - 1)) :
    HasSameCyclicAvg n (consecDescInd k) :=
  hasSameCyclicAvg_pair_gt hn (by omega : k.val + 1 < n)

/-- For $n \ge 5$ and any $i, j \in \mathrm{Fin}(n - 1)$, the product
`ω ↦ consecDescInd i ω * consecDescInd j ω` has `HasSameCyclicAvg n`. -/
theorem hasSameCyclicAvg_consecDescInd_mul {n : ℕ} (hn : 5 ≤ n) (i j : Fin (n - 1)) :
    HasSameCyclicAvg n (fun ω ↦ consecDescInd i ω * consecDescInd j ω) := by
  have hprod_ite : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
      (if P then (1 : ℝ) else 0) * (if Q then (1 : ℝ) else 0) =
        if P ∧ Q then (1 : ℝ) else 0 := fun P Q _ _ ↦ by
    by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
  rcases Nat.lt_trichotomy i.val j.val with hij | hij | hji
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with hconsec | hdisj
    · have heq : (fun ω : Equiv.Perm (Fin n) ↦ consecDescInd i ω * consecDescInd j ω) =
          fun ω ↦ if ω ⟨i.val + 2, by omega⟩ < ω ⟨i.val + 1, by omega⟩ ∧
            ω ⟨i.val + 1, by omega⟩ < ω ⟨i.val, by omega⟩ then (1 : ℝ) else 0 := by
        ext ω
        simp only [consecDescInd_apply, hprod_ite]
        have hj1 : (⟨j.val + 1, by omega⟩ : Fin n) = ⟨i.val + 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hj0 : (⟨j.val, by omega⟩ : Fin n) = ⟨i.val + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hj1, hj0]
        exact if_congr and_comm rfl rfl
      rw [heq]
      exact hasSameCyclicAvg_triple_gt (by omega) (by omega)
    · have heq : (fun ω : Equiv.Perm (Fin n) ↦ consecDescInd i ω * consecDescInd j ω) =
          fun ω ↦ if ω ⟨i.val + 1, by omega⟩ < ω ⟨i.val, by omega⟩ ∧
            ω ⟨j.val + 1, by omega⟩ < ω ⟨j.val, by omega⟩ then (1 : ℝ) else 0 := by
        ext ω; simp only [consecDescInd_apply, hprod_ite]
      rw [heq]
      exact hasSameCyclicAvg_disjoint_gt hn hdisj (by omega)
  · have hij_fin : i = j := Fin.ext hij
    subst hij_fin
    have heq : (fun ω : Equiv.Perm (Fin n) ↦ consecDescInd i ω * consecDescInd i ω) =
        consecDescInd i := by
      ext ω; simp only [consecDescInd_apply]; split_ifs <;> ring
    rw [heq]
    exact hasSameCyclicAvg_consecDescInd (by omega) i
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hji) with hconsec | hdisj
    · have heq : (fun ω : Equiv.Perm (Fin n) ↦ consecDescInd i ω * consecDescInd j ω) =
          fun ω ↦ if ω ⟨j.val + 2, by omega⟩ < ω ⟨j.val + 1, by omega⟩ ∧
            ω ⟨j.val + 1, by omega⟩ < ω ⟨j.val, by omega⟩ then (1 : ℝ) else 0 := by
        ext ω
        simp only [consecDescInd_apply, hprod_ite]
        have hi1 : (⟨i.val + 1, by omega⟩ : Fin n) = ⟨j.val + 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hi0 : (⟨i.val, by omega⟩ : Fin n) = ⟨j.val + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hi1, hi0]
      rw [heq]
      exact hasSameCyclicAvg_triple_gt (by omega) (by omega)
    · have heq : (fun ω : Equiv.Perm (Fin n) ↦ consecDescInd i ω * consecDescInd j ω) =
          fun ω ↦ if ω ⟨j.val + 1, by omega⟩ < ω ⟨j.val, by omega⟩ ∧
            ω ⟨i.val + 1, by omega⟩ < ω ⟨i.val, by omega⟩ then (1 : ℝ) else 0 := by
        ext ω
        simp only [consecDescInd_apply, hprod_ite]
        exact if_congr and_comm rfl rfl
      rw [heq]
      exact hasSameCyclicAvg_disjoint_gt hn hdisj (by omega)

/-- For $n \ge 5$, any affine combination `ω ↦ c₀ + ∑ k, c k * consecDescInd k ω` of consecutive
descent indicators satisfies `HasSameCyclicAvg n` together with its square. -/
theorem hasSameCyclicAvg_affine_and_sq {n : ℕ} (hn : 5 ≤ n) (c₀ : ℝ) (c : Fin (n - 1) → ℝ) :
    HasSameCyclicAvg n (fun ω ↦ c₀ + ∑ k : Fin (n - 1), c k * consecDescInd k ω) ∧
      HasSameCyclicAvg n (fun ω ↦ (c₀ + ∑ k : Fin (n - 1), c k * consecDescInd k ω) ^ 2) := by
  have hlin : HasSameCyclicAvg n (fun ω ↦ ∑ k : Fin (n - 1), c k * consecDescInd k ω) :=
    HasSameCyclicAvg.sum Finset.univ _ fun k _ ↦
      (hasSameCyclicAvg_consecDescInd (by omega) k).const_mul (c k)
  have haff : HasSameCyclicAvg n (fun ω ↦ c₀ + ∑ k : Fin (n - 1), c k * consecDescInd k ω) :=
    (HasSameCyclicAvg.const (by omega) c₀).add hlin
  refine ⟨haff, ?_⟩
  have hquad : HasSameCyclicAvg n (fun ω ↦
      ∑ i : Fin (n - 1), ∑ j : Fin (n - 1),
        (c i * c j) * (consecDescInd i ω * consecDescInd j ω)) :=
    HasSameCyclicAvg.sum Finset.univ _ fun i _ ↦
      HasSameCyclicAvg.sum Finset.univ _ fun j _ ↦
        (hasSameCyclicAvg_consecDescInd_mul hn i j).const_mul (c i * c j)
  have hexpand : (fun ω : Equiv.Perm (Fin n) ↦
      (c₀ + ∑ k : Fin (n - 1), c k * consecDescInd k ω) ^ 2) =
      fun ω ↦ (c₀ ^ 2 + (2 * c₀) * ∑ k : Fin (n - 1), c k * consecDescInd k ω) +
        ∑ i : Fin (n - 1), ∑ j : Fin (n - 1),
          (c i * c j) * (consecDescInd i ω * consecDescInd j ω) := by
    ext ω
    have hsq_sum : (∑ k : Fin (n - 1), c k * consecDescInd k ω) ^ 2 =
        ∑ i : Fin (n - 1), ∑ j : Fin (n - 1),
          (c i * c j) * (consecDescInd i ω * consecDescInd j ω) := by
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    calc
      (c₀ + ∑ k : Fin (n - 1), c k * consecDescInd k ω) ^ 2
        = c₀ ^ 2 + (2 * c₀) * (∑ k : Fin (n - 1), c k * consecDescInd k ω) +
            (∑ k : Fin (n - 1), c k * consecDescInd k ω) ^ 2 := by ring
      _ = _ := by rw [hsq_sum]
  rw [hexpand]
  exact ((HasSameCyclicAvg.const (by omega) (c₀ ^ 2)).add (hlin.const_mul (2 * c₀))).add hquad

/-- For $n \ge 5$, a finite sum of consecutive-descent affine forms satisfies `HasSameCyclicAvg n`
together with its square. -/
theorem hasSameCyclicAvg_sum_affine_and_sq {n : ℕ} (hn : 5 ≤ n) {ι : Type*} (A : Finset ι)
    (c₀ : ι → ℝ) (c : ι → Fin (n - 1) → ℝ) :
    HasSameCyclicAvg n
        (fun ω ↦ ∑ a ∈ A, (c₀ a + ∑ k : Fin (n - 1), c a k * consecDescInd k ω)) ∧
      HasSameCyclicAvg n
        (fun ω ↦ (∑ a ∈ A, (c₀ a + ∑ k : Fin (n - 1), c a k * consecDescInd k ω)) ^ 2) := by
  have hcollect : ∀ ω : Equiv.Perm (Fin n),
      (∑ a ∈ A, (c₀ a + ∑ k : Fin (n - 1), c a k * consecDescInd k ω)) =
        (∑ a ∈ A, c₀ a) + ∑ k : Fin (n - 1), (∑ a ∈ A, c a k) * consecDescInd k ω := by
    intro ω
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul A (fun a ↦ c a k) (consecDescInd k ω)).symm
  simp_rw [hcollect]
  exact hasSameCyclicAvg_affine_and_sq hn (∑ a ∈ A, c₀ a) (fun k ↦ ∑ a ∈ A, c a k)

end ConsecutiveDescentQuadratic

section ProductFiberMoments

/-- Fubini double-averaging identity on `cyclicPerms n ×ˢ T`: if `Ψ (·, τ)` has the same cyclic
average as on $S_n$ for every $\tau \in T$, and `Ψ (ω, ·)` has the same average on $T$ as on all
`Fin n → α` for every $\omega \in S_n$, then `Ψ` has the same average on `cyclicPerms n ×ˢ T` as on
`Equiv.Perm (Fin n) × (Fin n → α)`. -/
private lemma avg_product_eq_of_cyclic_and_fiber {n : ℕ} {α : Type*} [Fintype α]
    (T : Finset (Fin n → α)) (Ψ : Equiv.Perm (Fin n) × (Fin n → α) → ℝ)
    (hcyc : ∀ τ ∈ T, HasSameCyclicAvg n (fun ω ↦ Ψ (ω, τ)))
    (hfib : ∀ ω : Equiv.Perm (Fin n),
      (∑ τ ∈ T, Ψ (ω, τ)) / (T.card : ℝ) =
        (∑ τ : Fin n → α, Ψ (ω, τ)) / (Fintype.card (Fin n → α) : ℝ)) :
    (∑ p ∈ cyclicPerms n ×ˢ T, Ψ p) / ((cyclicPerms n ×ˢ T).card : ℝ) =
      (∑ p : Equiv.Perm (Fin n) × (Fin n → α), Ψ p) /
        (Fintype.card (Equiv.Perm (Fin n) × (Fin n → α)) : ℝ) := by
  calc
    (∑ p ∈ cyclicPerms n ×ˢ T, Ψ p) / ((cyclicPerms n ×ˢ T).card : ℝ)
      = (∑ τ ∈ T, (∑ ω ∈ cyclicPerms n, Ψ (ω, τ)) / ((cyclicPerms n).card : ℝ)) /
          (T.card : ℝ) := by
          rw [Finset.sum_product, Finset.sum_comm, Finset.card_product, Nat.cast_mul,
            div_mul_eq_div_div, Finset.sum_div]
    _ = (∑ τ ∈ T, (∑ ω : Equiv.Perm (Fin n), Ψ (ω, τ)) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) / (T.card : ℝ) := by
          congr 1
          exact Finset.sum_congr rfl fun τ hτ ↦ (hasSameCyclicAvg_iff n _).mp (hcyc τ hτ)
    _ = (∑ ω : Equiv.Perm (Fin n), (∑ τ ∈ T, Ψ (ω, τ)) / (T.card : ℝ)) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
          rw [← Finset.sum_div, div_right_comm, Finset.sum_comm, Finset.sum_div]
    _ = (∑ ω : Equiv.Perm (Fin n), (∑ τ : Fin n → α, Ψ (ω, τ)) /
          (Fintype.card (Fin n → α) : ℝ)) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
          congr 1
          exact Finset.sum_congr rfl fun ω _ ↦ hfib ω
    _ = (∑ p : Equiv.Perm (Fin n) × (Fin n → α), Ψ p) /
          (Fintype.card (Equiv.Perm (Fin n) × (Fin n → α)) : ℝ) := by
          rw [← Finset.sum_div, ← div_mul_eq_div_div,
            mul_comm (Fintype.card (Fin n → α) : ℝ), ← Nat.cast_mul, ← Fintype.card_prod,
            Fintype.sum_prod_type]

/-- First and second moment equality on `cyclicPerms n ×ˢ Finset.univ` (`5 ≤ n`) for any sum of
consecutive-descent affine forms with `τ`-dependent coefficients. -/
theorem cyclic_univVecs_first_second_moment_eq {n : ℕ} (hn : 5 ≤ n) {α ι : Type*} [Fintype α]
    (A : Finset ι) (c₀ : ι → (Fin n → α) → ℝ) (c : ι → Fin (n - 1) → (Fin n → α) → ℝ) :
    let Φ : Equiv.Perm (Fin n) × (Fin n → α) → ℝ := fun p ↦
      ∑ a ∈ A, (c₀ a p.2 + ∑ k : Fin (n - 1), c a k p.2 * consecDescInd k p.1)
    (∑ p ∈ cyclicPerms n ×ˢ (Finset.univ : Finset (Fin n → α)), Φ p) /
        ((cyclicPerms n ×ˢ (Finset.univ : Finset (Fin n → α))).card : ℝ) =
      (∑ p : Equiv.Perm (Fin n) × (Fin n → α), Φ p) /
        (Fintype.card (Equiv.Perm (Fin n) × (Fin n → α)) : ℝ) ∧
    (∑ p ∈ cyclicPerms n ×ˢ (Finset.univ : Finset (Fin n → α)), Φ p ^ 2) /
        ((cyclicPerms n ×ˢ (Finset.univ : Finset (Fin n → α))).card : ℝ) =
      (∑ p : Equiv.Perm (Fin n) × (Fin n → α), Φ p ^ 2) /
        (Fintype.card (Equiv.Perm (Fin n) × (Fin n → α)) : ℝ) := by
  intro Φ
  refine ⟨avg_product_eq_of_cyclic_and_fiber Finset.univ Φ
      (fun τ _ ↦ (hasSameCyclicAvg_sum_affine_and_sq hn A (c₀ · τ) (fun a k ↦ c a k τ)).1)
      (fun _ ↦ by simp [Finset.card_univ]),
    avg_product_eq_of_cyclic_and_fiber Finset.univ (fun p ↦ Φ p ^ 2)
      (fun τ _ ↦ (hasSameCyclicAvg_sum_affine_and_sq hn A (c₀ · τ) (fun a k ↦ c a k τ)).2)
      (fun _ ↦ by simp [Finset.card_univ])⟩

/-- First and second moment equality on `cyclicPerms n ×ˢ evenSignVecs n` and
`cyclicPerms n ×ˢ oddSignVecs n` (`5 ≤ n`) for sums of 2-local consecutive-descent affine forms. -/
theorem cyclic_signParity_first_second_moment_eq {n : ℕ} (hn : 5 ≤ n) {ι : Type*} (A : Finset ι)
    (S : ι → Finset (Fin n)) (hS : ∀ a ∈ A, (S a).card ≤ 2)
    (c₀ : ι → (Fin n → Bool) → ℝ) (c : ι → Fin (n - 1) → (Fin n → Bool) → ℝ)
    (hc₀ : ∀ a ∈ A, ∀ s₁ s₂ : Fin n → Bool, (∀ k ∈ S a, s₁ k = s₂ k) → c₀ a s₁ = c₀ a s₂)
    (hc : ∀ a ∈ A, ∀ j : Fin (n - 1), ∀ s₁ s₂ : Fin n → Bool,
      (∀ k ∈ S a, s₁ k = s₂ k) → c a j s₁ = c a j s₂) :
    let Φ : Equiv.Perm (Fin n) × (Fin n → Bool) → ℝ := fun p ↦
      ∑ a ∈ A, (c₀ a p.2 + ∑ k : Fin (n - 1), c a k p.2 * consecDescInd k p.1)
    ((∑ p ∈ cyclicPerms n ×ˢ evenSignVecs n, Φ p) /
        ((cyclicPerms n ×ˢ evenSignVecs n).card : ℝ) =
      (∑ p : Equiv.Perm (Fin n) × (Fin n → Bool), Φ p) /
        (Fintype.card (Equiv.Perm (Fin n) × (Fin n → Bool)) : ℝ)) ∧
    ((∑ p ∈ cyclicPerms n ×ˢ evenSignVecs n, Φ p ^ 2) /
        ((cyclicPerms n ×ˢ evenSignVecs n).card : ℝ) =
      (∑ p : Equiv.Perm (Fin n) × (Fin n → Bool), Φ p ^ 2) /
        (Fintype.card (Equiv.Perm (Fin n) × (Fin n → Bool)) : ℝ)) ∧
    ((∑ p ∈ cyclicPerms n ×ˢ oddSignVecs n, Φ p) /
        ((cyclicPerms n ×ˢ oddSignVecs n).card : ℝ) =
      (∑ p : Equiv.Perm (Fin n) × (Fin n → Bool), Φ p) /
        (Fintype.card (Equiv.Perm (Fin n) × (Fin n → Bool)) : ℝ)) ∧
    ((∑ p ∈ cyclicPerms n ×ˢ oddSignVecs n, Φ p ^ 2) /
        ((cyclicPerms n ×ˢ oddSignVecs n).card : ℝ) =
      (∑ p : Equiv.Perm (Fin n) × (Fin n → Bool), Φ p ^ 2) /
        (Fintype.card (Equiv.Perm (Fin n) × (Fin n → Bool)) : ℝ)) := by
  intro Φ
  have hfib : ∀ ω : Equiv.Perm (Fin n),
      ((∑ s ∈ evenSignVecs n, Φ (ω, s)) / ((evenSignVecs n).card : ℝ) =
          (∑ s : Fin n → Bool, Φ (ω, s)) / (Fintype.card (Fin n → Bool) : ℝ)) ∧
        ((∑ s ∈ oddSignVecs n, Φ (ω, s)) / ((oddSignVecs n).card : ℝ) =
          (∑ s : Fin n → Bool, Φ (ω, s)) / (Fintype.card (Fin n → Bool) : ℝ)) ∧
        ((∑ s ∈ evenSignVecs n, Φ (ω, s) ^ 2) / ((evenSignVecs n).card : ℝ) =
          (∑ s : Fin n → Bool, Φ (ω, s) ^ 2) / (Fintype.card (Fin n → Bool) : ℝ)) ∧
        ((∑ s ∈ oddSignVecs n, Φ (ω, s) ^ 2) / ((oddSignVecs n).card : ℝ) =
          (∑ s : Fin n → Bool, Φ (ω, s) ^ 2) / (Fintype.card (Fin n → Bool) : ℝ)) := fun ω ↦
    avg_linear_and_sq_signParity_eq hn A S hS
      (fun a s ↦ c₀ a s + ∑ k : Fin (n - 1), c a k s * consecDescInd k ω)
      fun a ha s₁ s₂ hs ↦ by
        rw [hc₀ a ha s₁ s₂ hs]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hc a ha j s₁ s₂ hs]
  refine ⟨avg_product_eq_of_cyclic_and_fiber (evenSignVecs n) Φ
      (fun s _ ↦ (hasSameCyclicAvg_sum_affine_and_sq hn A (c₀ · s) (fun a k ↦ c a k s)).1)
      (fun ω ↦ (hfib ω).1),
    avg_product_eq_of_cyclic_and_fiber (evenSignVecs n) (fun p ↦ Φ p ^ 2)
      (fun s _ ↦ (hasSameCyclicAvg_sum_affine_and_sq hn A (c₀ · s) (fun a k ↦ c a k s)).2)
      (fun ω ↦ (hfib ω).2.2.1),
    avg_product_eq_of_cyclic_and_fiber (oddSignVecs n) Φ
      (fun s _ ↦ (hasSameCyclicAvg_sum_affine_and_sq hn A (c₀ · s) (fun a k ↦ c a k s)).1)
      (fun ω ↦ (hfib ω).2.1),
    avg_product_eq_of_cyclic_and_fiber (oddSignVecs n) (fun p ↦ Φ p ^ 2)
      (fun s _ ↦ (hasSameCyclicAvg_sum_affine_and_sq hn A (c₀ · s) (fun a k ↦ c a k s)).2)
      (fun ω ↦ (hfib ω).2.2.2)⟩

/-- First and second moment equality on `cyclicPerms n ×ˢ colorVecsIn r n C` (`5 ≤ n`,
`C.Nonempty`) for sums of 2-local consecutive-descent affine forms over $\mathbb{Z}_r$. -/
theorem cyclic_colorVecsIn_first_second_moment_eq {r n : ℕ} [NeZero r] (hn : 5 ≤ n)
    {C : Finset (ZMod r)} (hC : C.Nonempty) {ι : Type*} (A : Finset ι)
    (S : ι → Finset (Fin n)) (hS : ∀ a ∈ A, (S a).card ≤ 2)
    (c₀ : ι → (Fin n → ZMod r) → ℝ) (c : ι → Fin (n - 1) → (Fin n → ZMod r) → ℝ)
    (hc₀ : ∀ a ∈ A, ∀ τ₁ τ₂ : Fin n → ZMod r, (∀ k ∈ S a, τ₁ k = τ₂ k) → c₀ a τ₁ = c₀ a τ₂)
    (hc : ∀ a ∈ A, ∀ j : Fin (n - 1), ∀ τ₁ τ₂ : Fin n → ZMod r,
      (∀ k ∈ S a, τ₁ k = τ₂ k) → c a j τ₁ = c a j τ₂) :
    let Φ : Equiv.Perm (Fin n) × (Fin n → ZMod r) → ℝ := fun p ↦
      ∑ a ∈ A, (c₀ a p.2 + ∑ k : Fin (n - 1), c a k p.2 * consecDescInd k p.1)
    ((∑ p ∈ cyclicPerms n ×ˢ colorVecsIn r n C, Φ p) /
        ((cyclicPerms n ×ˢ colorVecsIn r n C).card : ℝ) =
      (∑ p : Equiv.Perm (Fin n) × (Fin n → ZMod r), Φ p) /
        (Fintype.card (Equiv.Perm (Fin n) × (Fin n → ZMod r)) : ℝ)) ∧
    ((∑ p ∈ cyclicPerms n ×ˢ colorVecsIn r n C, Φ p ^ 2) /
        ((cyclicPerms n ×ˢ colorVecsIn r n C).card : ℝ) =
      (∑ p : Equiv.Perm (Fin n) × (Fin n → ZMod r), Φ p ^ 2) /
        (Fintype.card (Equiv.Perm (Fin n) × (Fin n → ZMod r)) : ℝ)) := by
  intro Φ
  have hfib : ∀ ω : Equiv.Perm (Fin n),
      ((∑ τ ∈ colorVecsIn r n C, Φ (ω, τ)) / ((colorVecsIn r n C).card : ℝ) =
          (∑ τ : Fin n → ZMod r, Φ (ω, τ)) / (Fintype.card (Fin n → ZMod r) : ℝ)) ∧
        ((∑ τ ∈ colorVecsIn r n C, Φ (ω, τ) ^ 2) / ((colorVecsIn r n C).card : ℝ) =
          (∑ τ : Fin n → ZMod r, Φ (ω, τ) ^ 2) / (Fintype.card (Fin n → ZMod r) : ℝ)) := fun ω ↦
    avg_linear_and_sq_colorVecsIn_eq hn hC A S hS
      (fun a τ ↦ c₀ a τ + ∑ k : Fin (n - 1), c a k τ * consecDescInd k ω)
      fun a ha τ₁ τ₂ hτ ↦ by
        rw [hc₀ a ha τ₁ τ₂ hτ]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hc a ha j τ₁ τ₂ hτ]
  exact ⟨avg_product_eq_of_cyclic_and_fiber (colorVecsIn r n C) Φ
      (fun τ _ ↦ (hasSameCyclicAvg_sum_affine_and_sq hn A (c₀ · τ) (fun a k ↦ c a k τ)).1)
      (fun ω ↦ (hfib ω).1),
    avg_product_eq_of_cyclic_and_fiber (colorVecsIn r n C) (fun p ↦ Φ p ^ 2)
      (fun τ _ ↦ (hasSameCyclicAvg_sum_affine_and_sq hn A (c₀ · τ) (fun a k ↦ c a k τ)).2)
      (fun ω ↦ (hfib ω).2)⟩

/-- Equality of first and second finite-set averages implies equality of expectation and variance
between `uniformFinsetMeasure S` (`S.Nonempty`) and `uniformTypeMeasure β`. -/
theorem integral_and_variance_uniformFinsetMeasure_eq_of_moments {α β : Type*} [Fintype β]
    [Nonempty β] [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace β] {S : Finset α} (hS : S.Nonempty) (f : α → ℝ) (g : β → ℝ)
    (h1 : (∑ x ∈ S, f x) / (S.card : ℝ) = (∑ y : β, g y) / (Fintype.card β : ℝ))
    (h2 : (∑ x ∈ S, f x ^ 2) / (S.card : ℝ) = (∑ y : β, g y ^ 2) / (Fintype.card β : ℝ)) :
    ∫ x, f x ∂(uniformFinsetMeasure S) = ∫ y, g y ∂(uniformTypeMeasure β) ∧
      variance f (uniformFinsetMeasure S) = variance g (uniformTypeMeasure β) := by
  refine ⟨by rw [integral_uniformFinsetMeasure, integral_uniformTypeMeasure, h1], ?_⟩
  rw [variance_uniformFinsetMeasure_eq_sub hS, variance_uniformTypeMeasure_eq_sub, h1, h2]

end ProductFiberMoments

section SignedPermProductAndStatistics

/-- `σ.negCount` agrees with `signTrueCount σ.sign`. -/
theorem negCount_eq_signTrueCount {n : ℕ} (σ : SignedPerm n) :
    σ.negCount = signTrueCount σ.sign := by
  rw [SignedPerm.negCount_def, signTrueCount_def]
  rfl

private lemma mem_typeDSubgroup_iff_mem_evenSignVecs {n : ℕ} (σ : SignedPerm n) :
    σ ∈ SignedPerm.typeDSubgroup n ↔ σ.sign ∈ evenSignVecs n := by
  rw [SignedPerm.mem_typeDSubgroup_iff, mem_evenSignVecs_iff, negCount_eq_signTrueCount]

private lemma notMem_typeDSubgroup_iff_mem_oddSignVecs {n : ℕ} (σ : SignedPerm n) :
    σ ∉ SignedPerm.typeDSubgroup n ↔ σ.sign ∈ oddSignVecs n := by
  rw [SignedPerm.mem_typeDSubgroup_iff, mem_oddSignVecs_iff, negCount_eq_signTrueCount]

/-- `cyclicSignedPerms n` is the image of `cyclicPerms n ×ˢ Finset.univ` under
`(SignedPerm.equivProd n).symm`. -/
theorem cyclicSignedPerms_eq_map_product (n : ℕ) :
    cyclicSignedPerms n =
      (cyclicPerms n ×ˢ (Finset.univ : Finset (Fin n → Bool))).map
        (SignedPerm.equivProd n).symm.toEmbedding := by
  ext σ
  simp only [mem_cyclicSignedPerms_iff, isCyclicSignedPerm_iff, Finset.mem_map,
    Finset.mem_product, mem_cyclicPerms_iff, Finset.mem_univ, and_true, Equiv.coe_toEmbedding]
  exact ⟨fun h ↦ ⟨(σ.perm, σ.sign), h, rfl⟩,
    fun ⟨p, hp, heq⟩ ↦ by rw [← heq, SignedPerm.equivProd_symm_apply]; exact hp⟩

/-- `cyclicTypeDPerms n` is the image of `cyclicPerms n ×ˢ evenSignVecs n` under
`(SignedPerm.equivProd n).symm`. -/
theorem cyclicTypeDPerms_eq_map_product (n : ℕ) :
    cyclicTypeDPerms n =
      (cyclicPerms n ×ˢ evenSignVecs n).map (SignedPerm.equivProd n).symm.toEmbedding := by
  ext σ
  simp only [mem_cyclicTypeDPerms_iff, isCyclicSignedPerm_iff,
    mem_typeDSubgroup_iff_mem_evenSignVecs, Finset.mem_map, Finset.mem_product,
    mem_cyclicPerms_iff, Equiv.coe_toEmbedding]
  exact ⟨fun h ↦ ⟨(σ.perm, σ.sign), h, rfl⟩,
    fun ⟨p, hp, heq⟩ ↦ by rw [← heq, SignedPerm.equivProd_symm_apply]; exact hp⟩

/-- `cyclicTypeDComplPerms n` is the image of `cyclicPerms n ×ˢ oddSignVecs n` under
`(SignedPerm.equivProd n).symm`. -/
theorem cyclicTypeDComplPerms_eq_map_product (n : ℕ) :
    cyclicTypeDComplPerms n =
      (cyclicPerms n ×ˢ oddSignVecs n).map (SignedPerm.equivProd n).symm.toEmbedding := by
  ext σ
  simp only [mem_cyclicTypeDComplPerms_iff, isCyclicSignedPerm_iff,
    notMem_typeDSubgroup_iff_mem_oddSignVecs, Finset.mem_map, Finset.mem_product,
    mem_cyclicPerms_iff, Equiv.coe_toEmbedding]
  exact ⟨fun h ↦ ⟨(σ.perm, σ.sign), h, rfl⟩,
    fun ⟨p, hp, heq⟩ ↦ by rw [← heq, SignedPerm.equivProd_symm_apply]; exact hp⟩

/-- For $n \ge 1$, `cyclicSignedPerms n` is nonempty. -/
theorem cyclicSignedPerms_nonempty {n : ℕ} (hn : 1 ≤ n) : (cyclicSignedPerms n).Nonempty := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact Finset.card_pos.mp (by rw [card_cyclicSignedPerms_succ]; positivity)

/-- For $n \ge 1$, `cyclicTypeDPerms n` is nonempty. -/
theorem cyclicTypeDPerms_nonempty {n : ℕ} (hn : 1 ≤ n) : (cyclicTypeDPerms n).Nonempty := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact Finset.card_pos.mp (by rw [card_cyclicTypeDPerms_succ]; positivity)

/-- For $n \ge 1$, `cyclicTypeDComplPerms n` is nonempty. -/
theorem cyclicTypeDComplPerms_nonempty {n : ℕ} (hn : 1 ≤ n) :
    (cyclicTypeDComplPerms n).Nonempty := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact Finset.card_pos.mp (by rw [card_cyclicTypeDComplPerms_succ]; positivity)

private lemma avg_map_equivProd_symm {n : ℕ} (U : Finset (Equiv.Perm (Fin n) × (Fin n → Bool)))
    (f : SignedPerm n → ℝ) :
    (∑ σ ∈ U.map (SignedPerm.equivProd n).symm.toEmbedding, f σ) /
        ((U.map (SignedPerm.equivProd n).symm.toEmbedding).card : ℝ) =
      (∑ p ∈ U, f ⟨p.1, p.2⟩) / (U.card : ℝ) := by
  rw [Finset.sum_map, Finset.card_map]
  rfl

private lemma avg_univ_signedPerm_eq_prod {n : ℕ} (f : SignedPerm n → ℝ) :
    (∑ σ : SignedPerm n, f σ) / (Fintype.card (SignedPerm n) : ℝ) =
      (∑ p : Equiv.Perm (Fin n) × (Fin n → Bool), f ⟨p.1, p.2⟩) /
        (Fintype.card (Equiv.Perm (Fin n) × (Fin n → Bool)) : ℝ) := by
  rw [← Equiv.sum_comp (SignedPerm.equivProd n).symm,
    Fintype.card_congr (SignedPerm.equivProd n)]
  rfl

/-- Position $0$ lies in `descentSet ⟨ω, s⟩` iff `s ⟨0, hn⟩ = true` (for $n \ge 1$). -/
private lemma zero_mem_descentSet_mk_iff {n : ℕ} (hn : 1 ≤ n) (ω : Equiv.Perm (Fin n))
    (s : Fin n → Bool) :
    0 ∈ descentSet ⟨ω, s⟩ ↔ s ⟨0, hn⟩ = true := by
  rw [zero_mem_descentSet_iff hn, evalSigned_of_mem le_rfl hn,
    ← SignedPerm.isNegative_iff_signedVal_lt_zero, SignedPerm.isNegative_iff]

/-- Indicator of `k.val + 1 ∈ descentSet ⟨ω, s⟩` as a consecutive-descent affine form in `ω` with
coefficients depending only on `(s k, s (k + 1))`. -/
private lemma succ_mem_descentSet_mk_ind {n : ℕ} (k : Fin (n - 1)) (ω : Equiv.Perm (Fin n))
    (s : Fin n → Bool) :
    (if k.val + 1 ∈ descentSet ⟨ω, s⟩ then (1 : ℝ) else 0) =
      (if s ⟨k.val + 1, by omega⟩ then (1 : ℝ) else 0) +
        (if s ⟨k.val, by omega⟩ = s ⟨k.val + 1, by omega⟩
          then (if s ⟨k.val, by omega⟩ then (-1 : ℝ) else 1) else 0) *
          consecDescInd k ω := by
  let u : Fin n := ⟨k.val, by omega⟩
  let v : Fin n := ⟨k.val + 1, by omega⟩
  have hk1 : k.val + 1 < n := by omega
  have hmem : k.val + 1 ∈ descentSet ⟨ω, s⟩ ↔
      (⟨ω, s⟩ : SignedPerm n).signedVal v < (⟨ω, s⟩ : SignedPerm n).signedVal u := by
    rw [mem_descentSet_iff, evalSigned_of_mem (by omega) hk1, evalSigned_of_mem (by omega) hk1.le]
    simp only [hk1, true_and]
    have hv_eq : (⟨k.val + 1 + 1 - 1, by omega⟩ : Fin n) = v := Fin.ext (by dsimp [v])
    have hu_eq : (⟨k.val + 1 - 1, by omega⟩ : Fin n) = u := Fin.ext (by dsimp [u])
    rw [hv_eq, hu_eq]
  rw [if_congr hmem rfl rfl, SignedPerm.signedVal_def, SignedPerm.signedVal_def]
  change (if (if s v then (-1 : ℤ) else 1) * (((ω v).val : ℤ) + 1) <
      (if s u then (-1 : ℤ) else 1) * (((ω u).val : ℤ) + 1) then (1 : ℝ) else 0) =
    (if s v then (1 : ℝ) else 0) +
      (if s u = s v then (if s u then (-1 : ℝ) else 1) else 0) * consecDescInd k ω
  cases hsu : s u <;> cases hsv : s v <;>
    simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, one_mul, neg_one_mul]
  · have hiff : (((ω v).val : ℤ) + 1 < ((ω u).val : ℤ) + 1) ↔ ω v < ω u := by
      rw [Fin.lt_def]; omega
    rw [if_congr hiff rfl rfl, consecDescInd_apply]
    ring
  · have hlt : -(((ω v).val : ℤ) + 1) < ((ω u).val : ℤ) + 1 := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    ring
  · have hnot : ¬ (((ω v).val : ℤ) + 1 < -(((ω u).val : ℤ) + 1)) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    ring
  · have hiff : (-(((ω v).val : ℤ) + 1) < -(((ω u).val : ℤ) + 1)) ↔ ω u < ω v := by
      rw [Fin.lt_def]; omega
    rw [if_congr hiff rfl rfl]
    have hasc := consecAscInd_eq_one_sub_consecDescInd k ω
    change (if ω u < ω v then (1 : ℝ) else 0) = 1 - consecDescInd k ω at hasc
    rw [hasc]
    ring

/-- Support of index `i : Fin n` for Type-$B$ descent and flag major index terms (`≤ 2`
coordinates). -/
private def signedTermSupp {n : ℕ} (i : Fin n) : Finset (Fin n) :=
  if hi : i.val = 0 then {i} else {⟨i.val - 1, by omega⟩, i}

private lemma card_signedTermSupp_le_two {n : ℕ} (i : Fin n) :
    (signedTermSupp i).card ≤ 2 := by
  dsimp only [signedTermSupp]
  split_ifs with hi
  · simp
  · exact (Finset.card_insert_le _ _).trans (by simp)

/-- Constant coefficient in the consecutive-descent decomposition of `1_{i ∈ Des⟨ω, s⟩}`. -/
private def signedDesConst {n : ℕ} (i : Fin n) (s : Fin n → Bool) : ℝ :=
  if s i then 1 else 0

/-- Linear coefficient in the consecutive-descent decomposition of `1_{i ∈ Des⟨ω, s⟩}`. -/
private def signedDesLin {n : ℕ} (i : Fin n) (k : Fin (n - 1)) (s : Fin n → Bool) : ℝ :=
  if k.val + 1 = i.val then
    if s ⟨i.val - 1, by omega⟩ = s i then (if s ⟨i.val - 1, by omega⟩ then -1 else 1) else 0
  else 0

private lemma signedDesConst_supp {n : ℕ} (i : Fin n) {s₁ s₂ : Fin n → Bool}
    (hs : ∀ u ∈ signedTermSupp i, s₁ u = s₂ u) :
    signedDesConst i s₁ = signedDesConst i s₂ := by
  have hi_mem : i ∈ signedTermSupp i := by
    dsimp only [signedTermSupp]; split_ifs <;> simp
  simp only [signedDesConst, hs i hi_mem]

private lemma signedDesLin_supp {n : ℕ} (i : Fin n) (k : Fin (n - 1)) {s₁ s₂ : Fin n → Bool}
    (hs : ∀ u ∈ signedTermSupp i, s₁ u = s₂ u) :
    signedDesLin i k s₁ = signedDesLin i k s₂ := by
  dsimp only [signedDesLin]
  by_cases hki : k.val + 1 = i.val
  · have hi0 : i.val ≠ 0 := by omega
    have hprev : (⟨i.val - 1, by omega⟩ : Fin n) ∈ signedTermSupp i := by
      simp [signedTermSupp, hi0]
    have hcurr : i ∈ signedTermSupp i := by simp [signedTermSupp, hi0]
    simp only [hki, ↓reduceIte, hs _ hprev, hs _ hcurr]
  · simp [hki]

private lemma ind_mem_descentSet_eq_affine {n : ℕ} (i : Fin n) (ω : Equiv.Perm (Fin n))
    (s : Fin n → Bool) :
    (if i.val ∈ descentSet ⟨ω, s⟩ then (1 : ℝ) else 0) =
      signedDesConst i s + ∑ k : Fin (n - 1), signedDesLin i k s * consecDescInd k ω := by
  have hn : 1 ≤ n := Nat.one_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  rcases eq_or_ne i.val 0 with hi0 | hi_pos
  · have hi_eq : i = ⟨0, hn⟩ := Fin.ext hi0
    have hsum0 : (∑ k : Fin (n - 1), signedDesLin i k s * consecDescInd k ω) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [signedDesLin, hi0]
    rw [hsum0, add_zero, hi0, if_congr (zero_mem_descentSet_mk_iff hn ω s) rfl rfl]
    simp [signedDesConst, hi_eq]
  · let k₀ : Fin (n - 1) := ⟨i.val - 1, by omega⟩
    have hk₀_succ : k₀.val + 1 = i.val := by dsimp [k₀]; omega
    have hsum : (∑ k : Fin (n - 1), signedDesLin i k s * consecDescInd k ω) =
        signedDesLin i k₀ s * consecDescInd k₀ ω := by
      refine Finset.sum_eq_single k₀ (fun k _ hk ↦ ?_) (fun hk₀ ↦ absurd (Finset.mem_univ k₀) hk₀)
      have hne : k.val + 1 ≠ i.val := fun h ↦ hk (Fin.ext (by dsimp [k₀]; omega))
      simp [signedDesLin, hne]
    rw [hsum, ← hk₀_succ, succ_mem_descentSet_mk_ind k₀ ω s]
    have hprev_k₀ : (⟨k₀.val, by omega⟩ : Fin n) = ⟨i.val - 1, by omega⟩ := rfl
    simp only [signedDesConst, signedDesLin, hk₀_succ, ↓reduceIte, hprev_k₀]

/-- Real representation of `desStat ⟨ω, s⟩` as a sum over `Fin n` of 2-local consecutive-descent
affine forms. -/
private lemma desStat_mk_eq_sum_affine {n : ℕ} (ω : Equiv.Perm (Fin n)) (s : Fin n → Bool) :
    (desStat (⟨ω, s⟩ : SignedPerm n) : ℝ) =
      ∑ i : Fin n,
        (signedDesConst i s + ∑ k : Fin (n - 1), signedDesLin i k s * consecDescInd k ω) := by
  have hsub : descentSet ⟨ω, s⟩ ⊆ Finset.range n :=
    fun j hj ↦ Finset.mem_range.mpr ((mem_descentSet_iff _ j).mp hj).1
  have hfilt : (Finset.range n).filter (· ∈ descentSet ⟨ω, s⟩) = descentSet ⟨ω, s⟩ := by
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  have hcard : (desStat (⟨ω, s⟩ : SignedPerm n) : ℝ) =
      ∑ j ∈ Finset.range n, if j ∈ descentSet ⟨ω, s⟩ then (1 : ℝ) else 0 := by
    rw [desStat_def, Finset.sum_boole, hfilt]
  have hrange : (∑ j ∈ Finset.range n, if j ∈ descentSet ⟨ω, s⟩ then (1 : ℝ) else 0) =
      ∑ i : Fin n, if i.val ∈ descentSet ⟨ω, s⟩ then (1 : ℝ) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ if j ∈ descentSet ⟨ω, s⟩ then (1 : ℝ) else 0) n]
  rw [hcard, hrange]
  exact Finset.sum_congr rfl fun i _ ↦ ind_mem_descentSet_eq_affine i ω s

/-- Real representation of `fmajStat ⟨ω, s⟩` as a sum over `Fin n` of 2-local consecutive-descent
affine forms. -/
private lemma fmajStat_mk_eq_sum_affine {n : ℕ} (ω : Equiv.Perm (Fin n)) (s : Fin n → Bool) :
    (fmajStat (⟨ω, s⟩ : SignedPerm n) : ℝ) =
      ∑ i : Fin n,
        (((2 * (i.val : ℝ) + 1) * signedDesConst i s) +
          ∑ k : Fin (n - 1), (2 * (i.val : ℝ) * signedDesLin i k s) * consecDescInd k ω) := by
  have hsub : descentSet ⟨ω, s⟩ ⊆ Finset.range n :=
    fun j hj ↦ Finset.mem_range.mpr ((mem_descentSet_iff _ j).mp hj).1
  have hfilt : (Finset.range n).filter (· ∈ descentSet ⟨ω, s⟩) = descentSet ⟨ω, s⟩ := by
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  have hmaj_nat : majStat (⟨ω, s⟩ : SignedPerm n) =
      ∑ j ∈ Finset.range n, if j ∈ descentSet ⟨ω, s⟩ then j else 0 := by
    rw [majStat_def, ← Finset.sum_filter, hfilt]
  have hmaj : (majStat (⟨ω, s⟩ : SignedPerm n) : ℝ) =
      ∑ i : Fin n, (i.val : ℝ) * (if i.val ∈ descentSet ⟨ω, s⟩ then (1 : ℝ) else 0) := by
    rw [hmaj_nat, Nat.cast_sum,
      ← Fin.sum_univ_eq_sum_range (fun j ↦ ((if j ∈ descentSet ⟨ω, s⟩ then j else 0 : ℕ) : ℝ)) n]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> push_cast <;> ring
  have hneg : (negStat (⟨ω, s⟩ : SignedPerm n) : ℝ) = ∑ i : Fin n, signedDesConst i s := by
    rw [negStat_eq_negCount, negCount_eq_signTrueCount, signTrueCount_def, ← Finset.sum_boole]
    rfl
  rw [fmajStat_def, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hmaj, hneg, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ind_mem_descentSet_eq_affine i ω s, mul_add, Finset.mul_sum, mul_add, Finset.mul_sum]
  have hlin : (∑ x : Fin (n - 1),
      2 * ((i.val : ℝ) * (signedDesLin i x s * consecDescInd x ω))) =
      ∑ k : Fin (n - 1), (2 * (i.val : ℝ) * signedDesLin i k s) * consecDescInd k ω :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlin]
  ring

end SignedPermProductAndStatistics

section LemmasCLLSY

/-- Joint first and second finite-set moment equalities for any `SignedPerm n → ℝ` statistic whose
coordinate representation `(ω, s) ↦ f ⟨ω, s⟩` is a sum of 2-local consecutive-descent affine
forms (`5 ≤ n`). -/
private lemma signedPerm_all_cyclic_moments_eq {n : ℕ} (hn : 5 ≤ n) (f : SignedPerm n → ℝ)
    {ι : Type*} (A : Finset ι) (S : ι → Finset (Fin n)) (hS : ∀ a ∈ A, (S a).card ≤ 2)
    (c₀ : ι → (Fin n → Bool) → ℝ) (c : ι → Fin (n - 1) → (Fin n → Bool) → ℝ)
    (hc₀ : ∀ a ∈ A, ∀ s₁ s₂ : Fin n → Bool, (∀ k ∈ S a, s₁ k = s₂ k) → c₀ a s₁ = c₀ a s₂)
    (hc : ∀ a ∈ A, ∀ j : Fin (n - 1), ∀ s₁ s₂ : Fin n → Bool,
      (∀ k ∈ S a, s₁ k = s₂ k) → c a j s₁ = c a j s₂)
    (hf : ∀ (ω : Equiv.Perm (Fin n)) (s : Fin n → Bool),
      f ⟨ω, s⟩ = ∑ a ∈ A, (c₀ a s + ∑ k : Fin (n - 1), c a k s * consecDescInd k ω)) :
    (∫ π, f π ∂(uniformFinsetMeasure (cyclicSignedPerms n)) =
        ∫ σ, f σ ∂(uniformTypeMeasure (SignedPerm n)) ∧
      variance f (uniformFinsetMeasure (cyclicSignedPerms n)) =
        variance f (uniformTypeMeasure (SignedPerm n))) ∧
    (∫ π, f π ∂(uniformFinsetMeasure (cyclicTypeDPerms n)) =
        ∫ σ, f σ ∂(uniformTypeMeasure (SignedPerm n)) ∧
      variance f (uniformFinsetMeasure (cyclicTypeDPerms n)) =
        variance f (uniformTypeMeasure (SignedPerm n))) ∧
    (∫ π, f π ∂(uniformFinsetMeasure (cyclicTypeDComplPerms n)) =
        ∫ σ, f σ ∂(uniformTypeMeasure (SignedPerm n)) ∧
      variance f (uniformFinsetMeasure (cyclicTypeDComplPerms n)) =
        variance f (uniformTypeMeasure (SignedPerm n))) := by
  let Φ : Equiv.Perm (Fin n) × (Fin n → Bool) → ℝ := fun p ↦
    ∑ a ∈ A, (c₀ a p.2 + ∑ k : Fin (n - 1), c a k p.2 * consecDescInd k p.1)
  have hf_eq : ∀ p : Equiv.Perm (Fin n) × (Fin n → Bool), f ⟨p.1, p.2⟩ = Φ p :=
    fun p ↦ hf p.1 p.2
  have hf_sq : ∀ p : Equiv.Perm (Fin n) × (Fin n → Bool), f ⟨p.1, p.2⟩ ^ 2 = Φ p ^ 2 :=
    fun p ↦ by rw [hf_eq p]
  obtain ⟨hB1, hB2⟩ := cyclic_univVecs_first_second_moment_eq hn A c₀ c
  obtain ⟨hD1, hD2, hDC1, hDC2⟩ :=
    cyclic_signParity_first_second_moment_eq hn A S hS c₀ c hc₀ hc
  refine ⟨?_, ?_, ?_⟩
  · refine integral_and_variance_uniformFinsetMeasure_eq_of_moments
      (cyclicSignedPerms_nonempty (by omega)) f f ?_ ?_
    · rw [cyclicSignedPerms_eq_map_product, avg_map_equivProd_symm, avg_univ_signedPerm_eq_prod]
      simpa only [hf_eq] using hB1
    · rw [cyclicSignedPerms_eq_map_product,
        avg_map_equivProd_symm _ (fun σ ↦ f σ ^ 2),
        avg_univ_signedPerm_eq_prod (fun σ ↦ f σ ^ 2)]
      simpa only [hf_sq] using hB2
  · refine integral_and_variance_uniformFinsetMeasure_eq_of_moments
      (cyclicTypeDPerms_nonempty (by omega)) f f ?_ ?_
    · rw [cyclicTypeDPerms_eq_map_product, avg_map_equivProd_symm, avg_univ_signedPerm_eq_prod]
      simpa only [hf_eq] using hD1
    · rw [cyclicTypeDPerms_eq_map_product,
        avg_map_equivProd_symm _ (fun σ ↦ f σ ^ 2),
        avg_univ_signedPerm_eq_prod (fun σ ↦ f σ ^ 2)]
      simpa only [hf_sq] using hD2
  · refine integral_and_variance_uniformFinsetMeasure_eq_of_moments
      (cyclicTypeDComplPerms_nonempty (by omega)) f f ?_ ?_
    · rw [cyclicTypeDComplPerms_eq_map_product, avg_map_equivProd_symm, avg_univ_signedPerm_eq_prod]
      simpa only [hf_eq] using hDC1
    · rw [cyclicTypeDComplPerms_eq_map_product,
        avg_map_equivProd_symm _ (fun σ ↦ f σ ^ 2),
        avg_univ_signedPerm_eq_prod (fun σ ↦ f σ ^ 2)]
      simpa only [hf_sq] using hDC2

private lemma desStat_all_cyclic_moments {n : ℕ} (hn : 5 ≤ n) :
    (∫ π, (desStat π : ℝ) ∂(uniformFinsetMeasure (cyclicSignedPerms n)) =
        ∫ σ, (desStat σ : ℝ) ∂(uniformTypeMeasure (SignedPerm n)) ∧
      variance (fun π ↦ (desStat π : ℝ)) (uniformFinsetMeasure (cyclicSignedPerms n)) =
        variance (fun σ ↦ (desStat σ : ℝ)) (uniformTypeMeasure (SignedPerm n))) ∧
    (∫ π, (desStat π : ℝ) ∂(uniformFinsetMeasure (cyclicTypeDPerms n)) =
        ∫ σ, (desStat σ : ℝ) ∂(uniformTypeMeasure (SignedPerm n)) ∧
      variance (fun π ↦ (desStat π : ℝ)) (uniformFinsetMeasure (cyclicTypeDPerms n)) =
        variance (fun σ ↦ (desStat σ : ℝ)) (uniformTypeMeasure (SignedPerm n))) ∧
    (∫ π, (desStat π : ℝ) ∂(uniformFinsetMeasure (cyclicTypeDComplPerms n)) =
        ∫ σ, (desStat σ : ℝ) ∂(uniformTypeMeasure (SignedPerm n)) ∧
      variance (fun π ↦ (desStat π : ℝ)) (uniformFinsetMeasure (cyclicTypeDComplPerms n)) =
        variance (fun σ ↦ (desStat σ : ℝ)) (uniformTypeMeasure (SignedPerm n))) :=
  signedPerm_all_cyclic_moments_eq hn (fun σ ↦ (desStat σ : ℝ)) Finset.univ signedTermSupp
    (fun i _ ↦ card_signedTermSupp_le_two i) signedDesConst signedDesLin
    (fun i _ _ _ hs ↦ signedDesConst_supp i hs)
    (fun i _ k _ _ hs ↦ signedDesLin_supp i k hs)
    desStat_mk_eq_sum_affine

/-- **Lemma 2.11 (`\label{thm:CLLSY}`)** on $\mathfrak{C}_{B, n}$: for $n \ge 5$, the mean and
variance of `desStat` under `uniformFinsetMeasure (cyclicSignedPerms n)` equal its mean and
variance under `uniformTypeMeasure (SignedPerm n)`. -/
theorem mean_and_variance_desStat_cyclicSignedPerms {n : ℕ} (hn : 5 ≤ n) :
    ∫ π, (desStat π : ℝ) ∂(uniformFinsetMeasure (cyclicSignedPerms n)) =
        ∫ σ, (desStat σ : ℝ) ∂(uniformTypeMeasure (SignedPerm n)) ∧
      variance (fun π ↦ (desStat π : ℝ)) (uniformFinsetMeasure (cyclicSignedPerms n)) =
        variance (fun σ ↦ (desStat σ : ℝ)) (uniformTypeMeasure (SignedPerm n)) :=
  (desStat_all_cyclic_moments hn).1

/-- **Lemma 2.11 (`\label{thm:CLLSY}`)** on $\mathfrak{C}_{D, n}$: for $n \ge 5$, the mean and
variance of `desStat` under `uniformFinsetMeasure (cyclicTypeDPerms n)` equal its mean and
variance under `uniformTypeMeasure (SignedPerm n)`. -/
theorem mean_and_variance_desStat_cyclicTypeDPerms {n : ℕ} (hn : 5 ≤ n) :
    ∫ π, (desStat π : ℝ) ∂(uniformFinsetMeasure (cyclicTypeDPerms n)) =
        ∫ σ, (desStat σ : ℝ) ∂(uniformTypeMeasure (SignedPerm n)) ∧
      variance (fun π ↦ (desStat π : ℝ)) (uniformFinsetMeasure (cyclicTypeDPerms n)) =
        variance (fun σ ↦ (desStat σ : ℝ)) (uniformTypeMeasure (SignedPerm n)) :=
  (desStat_all_cyclic_moments hn).2.1

/-- **Lemma 2.11 (`\label{thm:CLLSY}`)** on $\overline{\mathfrak{C}_{D, n}}$: for $n \ge 5$, the
mean and variance of `desStat` under `uniformFinsetMeasure (cyclicTypeDComplPerms n)` equal its
mean and variance under `uniformTypeMeasure (SignedPerm n)`. -/
theorem mean_and_variance_desStat_cyclicTypeDComplPerms {n : ℕ} (hn : 5 ≤ n) :
    ∫ π, (desStat π : ℝ) ∂(uniformFinsetMeasure (cyclicTypeDComplPerms n)) =
        ∫ σ, (desStat σ : ℝ) ∂(uniformTypeMeasure (SignedPerm n)) ∧
      variance (fun π ↦ (desStat π : ℝ)) (uniformFinsetMeasure (cyclicTypeDComplPerms n)) =
        variance (fun σ ↦ (desStat σ : ℝ)) (uniformTypeMeasure (SignedPerm n)) :=
  (desStat_all_cyclic_moments hn).2.2

private lemma fmajStat_all_cyclic_moments {n : ℕ} (hn : 5 ≤ n) :
    (∫ π, (fmajStat π : ℝ) ∂(uniformFinsetMeasure (cyclicSignedPerms n)) =
        ∫ σ, (fmajStat σ : ℝ) ∂(uniformTypeMeasure (SignedPerm n)) ∧
      variance (fun π ↦ (fmajStat π : ℝ)) (uniformFinsetMeasure (cyclicSignedPerms n)) =
        variance (fun σ ↦ (fmajStat σ : ℝ)) (uniformTypeMeasure (SignedPerm n))) ∧
    (∫ π, (fmajStat π : ℝ) ∂(uniformFinsetMeasure (cyclicTypeDPerms n)) =
        ∫ σ, (fmajStat σ : ℝ) ∂(uniformTypeMeasure (SignedPerm n)) ∧
      variance (fun π ↦ (fmajStat π : ℝ)) (uniformFinsetMeasure (cyclicTypeDPerms n)) =
        variance (fun σ ↦ (fmajStat σ : ℝ)) (uniformTypeMeasure (SignedPerm n))) ∧
    (∫ π, (fmajStat π : ℝ) ∂(uniformFinsetMeasure (cyclicTypeDComplPerms n)) =
        ∫ σ, (fmajStat σ : ℝ) ∂(uniformTypeMeasure (SignedPerm n)) ∧
      variance (fun π ↦ (fmajStat π : ℝ)) (uniformFinsetMeasure (cyclicTypeDComplPerms n)) =
        variance (fun σ ↦ (fmajStat σ : ℝ)) (uniformTypeMeasure (SignedPerm n))) :=
  signedPerm_all_cyclic_moments_eq hn (fun σ ↦ (fmajStat σ : ℝ)) Finset.univ signedTermSupp
    (fun i _ ↦ card_signedTermSupp_le_two i)
    (fun i s ↦ (2 * (i.val : ℝ) + 1) * signedDesConst i s)
    (fun i k s ↦ 2 * (i.val : ℝ) * signedDesLin i k s)
    (fun i _ _ _ hs ↦ by rw [signedDesConst_supp i hs])
    (fun i _ k _ _ hs ↦ by rw [signedDesLin_supp i k hs])
    fmajStat_mk_eq_sum_affine

/-- **Lemma 2.12 (`\label{thm:CLLSY2}`)** on $\mathfrak{C}_{B, n}$: for $n \ge 5$, the mean and
variance of `fmajStat` under `uniformFinsetMeasure (cyclicSignedPerms n)` equal its mean and
variance under `uniformTypeMeasure (SignedPerm n)`. -/
theorem mean_and_variance_fmajStat_cyclicSignedPerms {n : ℕ} (hn : 5 ≤ n) :
    ∫ π, (fmajStat π : ℝ) ∂(uniformFinsetMeasure (cyclicSignedPerms n)) =
        ∫ σ, (fmajStat σ : ℝ) ∂(uniformTypeMeasure (SignedPerm n)) ∧
      variance (fun π ↦ (fmajStat π : ℝ)) (uniformFinsetMeasure (cyclicSignedPerms n)) =
        variance (fun σ ↦ (fmajStat σ : ℝ)) (uniformTypeMeasure (SignedPerm n)) :=
  (fmajStat_all_cyclic_moments hn).1

/-- **Lemma 2.12 (`\label{thm:CLLSY2}`)** on $\mathfrak{C}_{D, n}$: for $n \ge 5$, the mean and
variance of `fmajStat` under `uniformFinsetMeasure (cyclicTypeDPerms n)` equal its mean and
variance under `uniformTypeMeasure (SignedPerm n)`. -/
theorem mean_and_variance_fmajStat_cyclicTypeDPerms {n : ℕ} (hn : 5 ≤ n) :
    ∫ π, (fmajStat π : ℝ) ∂(uniformFinsetMeasure (cyclicTypeDPerms n)) =
        ∫ σ, (fmajStat σ : ℝ) ∂(uniformTypeMeasure (SignedPerm n)) ∧
      variance (fun π ↦ (fmajStat π : ℝ)) (uniformFinsetMeasure (cyclicTypeDPerms n)) =
        variance (fun σ ↦ (fmajStat σ : ℝ)) (uniformTypeMeasure (SignedPerm n)) :=
  (fmajStat_all_cyclic_moments hn).2.1

/-- **Lemma 2.12 (`\label{thm:CLLSY2}`)** on $\overline{\mathfrak{C}_{D, n}}$: for $n \ge 5$, the
mean and variance of `fmajStat` under `uniformFinsetMeasure (cyclicTypeDComplPerms n)` equal its
mean and variance under `uniformTypeMeasure (SignedPerm n)`. -/
theorem mean_and_variance_fmajStat_cyclicTypeDComplPerms {n : ℕ} (hn : 5 ≤ n) :
    ∫ π, (fmajStat π : ℝ) ∂(uniformFinsetMeasure (cyclicTypeDComplPerms n)) =
        ∫ σ, (fmajStat σ : ℝ) ∂(uniformTypeMeasure (SignedPerm n)) ∧
      variance (fun π ↦ (fmajStat π : ℝ)) (uniformFinsetMeasure (cyclicTypeDComplPerms n)) =
        variance (fun σ ↦ (fmajStat σ : ℝ)) (uniformTypeMeasure (SignedPerm n)) :=
  (fmajStat_all_cyclic_moments hn).2.2

end LemmasCLLSY

section ColoredCyclicMoments

/-- Predicate for a colored descent at 0-based index `i : Fin n` (1-based position `i.val + 1`) on
`(ω, τ) : Equiv.Perm (Fin n) × (Fin n → ZMod r)` under the Appendix B ordering (`n + 1` fixed of
color `0`). -/
def IsColoredPairDescentAt {r n : ℕ} (p : Equiv.Perm (Fin n) × (Fin n → ZMod r))
    (i : Fin n) : Prop :=
  if h : i.val + 1 < n then
    (p.2 ⟨i.val + 1, h⟩).val < (p.2 i).val ∨
      (p.2 i = p.2 ⟨i.val + 1, h⟩ ∧ p.1 ⟨i.val + 1, h⟩ < p.1 i)
  else 0 < (p.2 i).val

lemma isColoredPairDescentAt_def {r n : ℕ} (p : Equiv.Perm (Fin n) × (Fin n → ZMod r))
    (i : Fin n) :
    IsColoredPairDescentAt p i =
      if h : i.val + 1 < n then
        (p.2 ⟨i.val + 1, h⟩).val < (p.2 i).val ∨
          (p.2 i = p.2 ⟨i.val + 1, h⟩ ∧ p.1 ⟨i.val + 1, h⟩ < p.1 i)
      else 0 < (p.2 i).val := by
  rfl

instance instDecidableIsColoredPairDescentAt {r n : ℕ}
    (p : Equiv.Perm (Fin n) × (Fin n → ZMod r)) (i : Fin n) :
    Decidable (IsColoredPairDescentAt p i) := by
  rw [isColoredPairDescentAt_def]
  infer_instance

/-- Colored descent statistic $\mathrm{des}(\omega, \tau)$ on
`Equiv.Perm (Fin n) × (Fin n → ZMod r)` (`main.tex:1230-1231`). -/
def coloredPairDes {r n : ℕ} (p : Equiv.Perm (Fin n) × (Fin n → ZMod r)) : ℕ :=
  (Finset.univ.filter (IsColoredPairDescentAt p)).card

lemma coloredPairDes_def {r n : ℕ} (p : Equiv.Perm (Fin n) × (Fin n → ZMod r)) :
    coloredPairDes p = (Finset.univ.filter (IsColoredPairDescentAt p)).card := by rfl

/-- Colored flag major index statistic $\mathrm{fmaj}(\omega, \tau) = r \cdot \mathrm{maj}(\omega,
\tau) + \mathrm{col}(\omega, \tau)$ on `Equiv.Perm (Fin n) × (Fin n → ZMod r)`
(`main.tex:1264-1267`). -/
def coloredPairFmaj {r n : ℕ} (p : Equiv.Perm (Fin n) × (Fin n → ZMod r)) : ℕ :=
  r * (∑ k : Fin (n - 1),
      if IsColoredPairDescentAt p ⟨k.val, by omega⟩ then k.val + 1 else 0) +
    ∑ i : Fin n, (p.2 i).val

lemma coloredPairFmaj_def {r n : ℕ} (p : Equiv.Perm (Fin n) × (Fin n → ZMod r)) :
    coloredPairFmaj p =
      r * (∑ k : Fin (n - 1),
          if IsColoredPairDescentAt p ⟨k.val, by omega⟩ then k.val + 1 else 0) +
        ∑ i : Fin n, (p.2 i).val := by
  rfl

private def coloredTermSupp {n : ℕ} (i : Fin n) : Finset (Fin n) :=
  if h : i.val + 1 < n then {i, ⟨i.val + 1, h⟩} else {i}

private lemma card_coloredTermSupp_le_two {n : ℕ} (i : Fin n) :
    (coloredTermSupp i).card ≤ 2 := by
  dsimp only [coloredTermSupp]
  split_ifs
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · simp

private def coloredDesConst {r n : ℕ} (i : Fin n) (τ : Fin n → ZMod r) : ℝ :=
  if h : i.val + 1 < n then
    if (τ ⟨i.val + 1, h⟩).val < (τ i).val then 1 else 0
  else if 0 < (τ i).val then 1 else 0

private def coloredDesLin {r n : ℕ} (i : Fin n) (k : Fin (n - 1))
    (τ : Fin n → ZMod r) : ℝ :=
  if h : i.val + 1 < n then
    if k.val = i.val ∧ τ i = τ ⟨i.val + 1, h⟩ then 1 else 0
  else 0

private lemma coloredDesConst_supp {r n : ℕ} (i : Fin n) {τ₁ τ₂ : Fin n → ZMod r}
    (hτ : ∀ u ∈ coloredTermSupp i, τ₁ u = τ₂ u) :
    coloredDesConst i τ₁ = coloredDesConst i τ₂ := by
  by_cases h : i.val + 1 < n
  · have hi : i ∈ coloredTermSupp i := by simp [coloredTermSupp, h]
    have hi1 : ⟨i.val + 1, h⟩ ∈ coloredTermSupp i := by simp [coloredTermSupp, h]
    simp only [coloredDesConst, h, ↓reduceDIte, hτ i hi, hτ _ hi1]
  · have hi : i ∈ coloredTermSupp i := by simp [coloredTermSupp, h]
    simp only [coloredDesConst, h, ↓reduceDIte, hτ i hi]

private lemma coloredDesLin_supp {r n : ℕ} (i : Fin n) (k : Fin (n - 1))
    {τ₁ τ₂ : Fin n → ZMod r} (hτ : ∀ u ∈ coloredTermSupp i, τ₁ u = τ₂ u) :
    coloredDesLin i k τ₁ = coloredDesLin i k τ₂ := by
  by_cases h : i.val + 1 < n
  · have hi : i ∈ coloredTermSupp i := by simp [coloredTermSupp, h]
    have hi1 : ⟨i.val + 1, h⟩ ∈ coloredTermSupp i := by simp [coloredTermSupp, h]
    simp only [coloredDesLin, h, ↓reduceDIte, hτ i hi, hτ _ hi1]
  · simp [coloredDesLin, h]

private lemma ind_isColoredPairDescentAt_eq_affine {r n : ℕ} (i : Fin n)
    (ω : Equiv.Perm (Fin n)) (τ : Fin n → ZMod r) :
    (if IsColoredPairDescentAt (ω, τ) i then (1 : ℝ) else 0) =
      coloredDesConst i τ + ∑ k : Fin (n - 1), coloredDesLin i k τ * consecDescInd k ω := by
  rw [if_congr (Iff.of_eq (isColoredPairDescentAt_def (ω, τ) i)) rfl rfl]
  by_cases h : i.val + 1 < n
  · let k₀ : Fin (n - 1) := ⟨i.val, by omega⟩
    have hsum : (∑ k : Fin (n - 1), coloredDesLin i k τ * consecDescInd k ω) =
        coloredDesLin i k₀ τ * consecDescInd k₀ ω := by
      refine Finset.sum_eq_single k₀ (fun k _ hk ↦ ?_) (fun hk₀ ↦ absurd (Finset.mem_univ k₀) hk₀)
      have hne : k.val ≠ i.val := fun heq ↦ hk (Fin.ext heq)
      simp [coloredDesLin, h, hne]
    rw [hsum]
    simp only [h, ↓reduceDIte, coloredDesConst, coloredDesLin, k₀, true_and, consecDescInd_apply]
    by_cases heq : τ i = τ ⟨i.val + 1, h⟩
    · simp [heq]
    · simp [heq]
  · have hsum0 : (∑ k : Fin (n - 1), coloredDesLin i k τ * consecDescInd k ω) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [coloredDesLin, h]
    rw [hsum0, add_zero]
    simp [h, coloredDesConst]

/-- For $n \ge 5$ and any nonempty $C \subseteq \mathbb{Z}_r$, the colored descent statistic
`coloredPairDes` has the same first and second moments on `cyclicPerms n ×ˢ colorVecsIn r n C` as
on all of `Equiv.Perm (Fin n) × (Fin n → ZMod r)`. -/
theorem cyclic_colorVecsIn_coloredPairDes_moments_eq {r n : ℕ} [NeZero r] (hn : 5 ≤ n)
    {C : Finset (ZMod r)} (hC : C.Nonempty) :
    ((∑ p ∈ cyclicPerms n ×ˢ colorVecsIn r n C, (coloredPairDes p : ℝ)) /
        ((cyclicPerms n ×ˢ colorVecsIn r n C).card : ℝ) =
      (∑ p : Equiv.Perm (Fin n) × (Fin n → ZMod r), (coloredPairDes p : ℝ)) /
        (Fintype.card (Equiv.Perm (Fin n) × (Fin n → ZMod r)) : ℝ)) ∧
    ((∑ p ∈ cyclicPerms n ×ˢ colorVecsIn r n C, (coloredPairDes p : ℝ) ^ 2) /
        ((cyclicPerms n ×ˢ colorVecsIn r n C).card : ℝ) =
      (∑ p : Equiv.Perm (Fin n) × (Fin n → ZMod r), (coloredPairDes p : ℝ) ^ 2) /
        (Fintype.card (Equiv.Perm (Fin n) × (Fin n → ZMod r)) : ℝ)) := by
  have hrep : ∀ p : Equiv.Perm (Fin n) × (Fin n → ZMod r),
      (coloredPairDes p : ℝ) =
        ∑ i : Fin n,
          (coloredDesConst i p.2 +
            ∑ k : Fin (n - 1), coloredDesLin i k p.2 * consecDescInd k p.1) :=
    fun ⟨ω, τ⟩ ↦ by
      rw [coloredPairDes_def, ← Finset.sum_boole]
      exact Finset.sum_congr rfl fun i _ ↦ ind_isColoredPairDescentAt_eq_affine i ω τ
  have hrep_sq : ∀ p : Equiv.Perm (Fin n) × (Fin n → ZMod r),
      (coloredPairDes p : ℝ) ^ 2 =
        (∑ i : Fin n,
          (coloredDesConst i p.2 +
            ∑ k : Fin (n - 1), coloredDesLin i k p.2 * consecDescInd k p.1)) ^ 2 :=
    fun p ↦ by rw [hrep p]
  obtain ⟨h1, h2⟩ := cyclic_colorVecsIn_first_second_moment_eq hn hC Finset.univ coloredTermSupp
    (fun i _ ↦ card_coloredTermSupp_le_two i) coloredDesConst coloredDesLin
    (fun i _ _ _ hτ ↦ coloredDesConst_supp i hτ)
    (fun i _ k _ _ hτ ↦ coloredDesLin_supp i k hτ)
  simpa only [← hrep, ← hrep_sq] using And.intro h1 h2

/-- For $n \ge 5$ and any nonempty $C \subseteq \mathbb{Z}_r$, the colored flag major index
statistic `coloredPairFmaj` has the same first and second moments on
`cyclicPerms n ×ˢ colorVecsIn r n C` as on all of `Equiv.Perm (Fin n) × (Fin n → ZMod r)`. -/
theorem cyclic_colorVecsIn_coloredPairFmaj_moments_eq {r n : ℕ} [NeZero r] (hn : 5 ≤ n)
    {C : Finset (ZMod r)} (hC : C.Nonempty) :
    ((∑ p ∈ cyclicPerms n ×ˢ colorVecsIn r n C, (coloredPairFmaj p : ℝ)) /
        ((cyclicPerms n ×ˢ colorVecsIn r n C).card : ℝ) =
      (∑ p : Equiv.Perm (Fin n) × (Fin n → ZMod r), (coloredPairFmaj p : ℝ)) /
        (Fintype.card (Equiv.Perm (Fin n) × (Fin n → ZMod r)) : ℝ)) ∧
    ((∑ p ∈ cyclicPerms n ×ˢ colorVecsIn r n C, (coloredPairFmaj p : ℝ) ^ 2) /
        ((cyclicPerms n ×ˢ colorVecsIn r n C).card : ℝ) =
      (∑ p : Equiv.Perm (Fin n) × (Fin n → ZMod r), (coloredPairFmaj p : ℝ) ^ 2) /
        (Fintype.card (Equiv.Perm (Fin n) × (Fin n → ZMod r)) : ℝ)) := by
  let c₀ : Fin n → (Fin n → ZMod r) → ℝ := fun i τ ↦
    (if i.val + 1 < n then (r : ℝ) * ((i.val : ℝ) + 1) * coloredDesConst i τ else 0) +
      ((τ i).val : ℝ)
  let c : Fin n → Fin (n - 1) → (Fin n → ZMod r) → ℝ := fun i k τ ↦
    if i.val + 1 < n then (r : ℝ) * ((i.val : ℝ) + 1) * coloredDesLin i k τ else 0
  have hrep : ∀ p : Equiv.Perm (Fin n) × (Fin n → ZMod r),
      (coloredPairFmaj p : ℝ) =
        ∑ i : Fin n, (c₀ i p.2 + ∑ k : Fin (n - 1), c i k p.2 * consecDescInd k p.1) := by
    rintro ⟨ω, τ⟩
    rw [coloredPairFmaj_def, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_sum]
    have hmaj : (r : ℝ) * (∑ k : Fin (n - 1),
        ((if IsColoredPairDescentAt (ω, τ) ⟨k.val, by omega⟩ then k.val + 1 else 0 : ℕ) : ℝ)) =
        ∑ i : Fin n,
          if i.val + 1 < n then
            (r : ℝ) * ((i.val : ℝ) + 1) *
              (if IsColoredPairDescentAt (ω, τ) i then (1 : ℝ) else 0)
          else 0 := by
      rw [Finset.mul_sum]
      symm
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun i hi ↦ (⟨i.val, by
          have hlt := (Finset.mem_filter.mp hi).2; omega⟩ : Fin (n - 1)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ _ i₂ _ heq ↦ Fin.ext (congrArg (Fin.val (n := n - 1)) heq))
        (fun k _ ↦ ⟨⟨k.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext rfl⟩)
        (fun i _ ↦ ?_)
      have hi_eq : (⟨i.val, by omega⟩ : Fin n) = i := Fin.ext rfl
      rw [hi_eq]
      split_ifs <;> push_cast <;> ring
    rw [hmaj, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [c₀, c]
    by_cases hi : i.val + 1 < n
    · simp only [hi, ↓reduceIte, ind_isColoredPairDescentAt_eq_affine i ω τ]
      rw [mul_add, Finset.mul_sum]
      have hlin : (∑ x : Fin (n - 1),
          (r : ℝ) * ((i.val : ℝ) + 1) * (coloredDesLin i x τ * consecDescInd x ω)) =
          ∑ k : Fin (n - 1),
            ((r : ℝ) * ((i.val : ℝ) + 1) * coloredDesLin i k τ) * consecDescInd k ω :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith [hlin]
    · simp [hi]
  have hrep_sq : ∀ p : Equiv.Perm (Fin n) × (Fin n → ZMod r),
      (coloredPairFmaj p : ℝ) ^ 2 =
        (∑ i : Fin n, (c₀ i p.2 + ∑ k : Fin (n - 1), c i k p.2 * consecDescInd k p.1)) ^ 2 :=
    fun p ↦ by rw [hrep p]
  obtain ⟨h1, h2⟩ := cyclic_colorVecsIn_first_second_moment_eq hn hC Finset.univ coloredTermSupp
    (fun i _ ↦ card_coloredTermSupp_le_two i) c₀ c
    (fun i _ τ₁ τ₂ hτ ↦ by
      dsimp only [c₀]
      have hi_mem : i ∈ coloredTermSupp i := by
        dsimp only [coloredTermSupp]; split_ifs <;> simp
      rw [coloredDesConst_supp i hτ, hτ i hi_mem])
    (fun i _ k τ₁ τ₂ hτ ↦ by dsimp only [c]; rw [coloredDesLin_supp i k hτ])
  simpa only [← hrep, ← hrep_sq] using And.intro h1 h2

end ColoredCyclicMoments

end Papers.arxiv_2508_02432
