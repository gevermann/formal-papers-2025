module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vsevolod Lev, Máté Matolcsi, Péter Pál Pach,
   Dániel Varga, "On the density of Kravitz sets", arXiv:2510.16522,
   https://arxiv.org/abs/2510.16522. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.LiminfLimsup

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions, Extremal Bounds, and Explicit Refutation of Pontiveros's Conjecture

This module establishes the foundational definitions and Section 1 results from
*On the density of Kravitz sets* (`arXiv:2510.16522`):

1. Subset density `density` on `ZMod n`, Kravitz sumsets `kravitzSumset A = A + A - 2 • A`,
   and general sums of dilates `linearCombSumset`.
2. Pontiveros's conjecture (`PontiverosConjecture`) and its explicit refutation with pairwise
   distinct coefficients `(10, 12, 15, 20, 30, -87)` (`sixCoeff_sumset_eq_univ`,
   `not_pontiverosConjecture_sixCoeff`).
3. Extremal functions `maxAvoidCard` ($M_{a,b,c}(n)$) and `asymptoticAvoidDensity`
   ($m_{a,b,c}$), the lower-bound construction $\{1, \dots, \lfloor (p+1)/4 \rfloor\}$ giving
   `quarter_le_maxAvoidCard` and `quarter_le_asymptoticAvoidDensity`, and the trivial `1/3`
   upper bound proved both directly via difference sets
   (`three_mul_card_le_of_kravitzSumset_ne_univ`) and via Cauchy--Davenport
   (`cauchyDavenport_kravitzSumset_card`, `asymptoticAvoidDensity_le_third`).

## Main declarations

- `Papers.arxiv_2510_16522.density`
- `Papers.arxiv_2510_16522.kravitzSumset`
- `Papers.arxiv_2510_16522.linearCombSumset`
- `Papers.arxiv_2510_16522.PontiverosConjecture`
- `Papers.arxiv_2510_16522.sixCoeff_sumset_eq_univ`
- `Papers.arxiv_2510_16522.not_pontiverosConjecture_sixCoeff`
- `Papers.arxiv_2510_16522.maxAvoidCard`
- `Papers.arxiv_2510_16522.asymptoticAvoidDensity`
- `Papers.arxiv_2510_16522.extremalLowerSet`
- `Papers.arxiv_2510_16522.quarter_le_asymptoticAvoidDensity`
- `Papers.arxiv_2510_16522.three_mul_card_le_of_kravitzSumset_ne_univ`
- `Papers.arxiv_2510_16522.asymptoticAvoidDensity_le_third`

## Source correspondence

- `main.tex:153-162`: `kravitzSumset`, `linearCombSumset`
- `main.tex:169-174`: `PontiverosConjecture`
- `main.tex:188-199`: `sixCoeff_sumset_eq_univ`, `not_pontiverosConjecture_sixCoeff`
- `main.tex:203-212`: `density`, `maxAvoidCard`, `asymptoticAvoidDensity`
- `main.tex:217`: `extremalLowerSet`, `quarter_le_maxAvoidCard`,
  `quarter_le_asymptoticAvoidDensity`, `extremalLowerSetSharpConjecture`
- `main.tex:219`: `three_mul_card_le_of_kravitzSumset_ne_univ`,
  `cauchyDavenport_kravitzSumset_card`, `asymptoticAvoidDensity_le_third`

## Formalization Notes

- `main.tex:217` (`extremalLowerSetSharpConjecture`): the prose conjecture states
  `M_{1,1,2}(p) = ⌊(p + 1) / 4⌋` for all primes `p`, omitting `p > 2`; at `p = 2`, `{0} ⊆ ZMod 2`
  gives `1 ≤ maxAvoidCardInt 1 1 2 2` while `(2 + 1) / 4 = 0` (`erratum_sharp_conjecture_p_two`).
  Formalized with `2 < p` explicit, matching `main.tex:219`.
-/

public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_2510_16522

/-! ### 1. Density and Sumsets of Dilates -/

section DensityAndSumsets

/-- The density `|A| / n` of a finite subset `A ⊆ ZMod n`. -/
@[expose, nolint defsWithUnderscore] noncomputable def density {n : ℕ} (A : Finset (ZMod n)) : ℝ :=
  (#A : ℝ) / n

/-- Definitional unfolding of `density`. -/
theorem density_def {n : ℕ} (A : Finset (ZMod n)) : density A = (#A : ℝ) / n :=
  rfl

@[simp]
theorem density_empty (n : ℕ) : density (∅ : Finset (ZMod n)) = 0 := by
  simp [density]

theorem density_nonneg {n : ℕ} (A : Finset (ZMod n)) : 0 ≤ density A := by
  rw [density_def]
  positivity

theorem density_le_one {n : ℕ} [NeZero n] (A : Finset (ZMod n)) : density A ≤ 1 := by
  rw [density_def, div_le_one (Nat.cast_pos.mpr (NeZero.pos n))]
  exact_mod_cast (Finset.card_le_univ A).trans_eq (ZMod.card n)

@[simp]
theorem density_univ (n : ℕ) [NeZero n] : density (Finset.univ : Finset (ZMod n)) = 1 := by
  rw [density_def, Finset.card_univ, ZMod.card, div_self (Nat.cast_ne_zero.mpr (NeZero.ne n))]

@[simp]
theorem density_vadd {n : ℕ} (t : ZMod n) (A : Finset (ZMod n)) :
    density (t +ᵥ A) = density A := by
  simp [density_def]

@[simp]
theorem density_smul_unit {n : ℕ} (u : (ZMod n)ˣ) (A : Finset (ZMod n)) :
    density ((u : ZMod n) • A) = density A := by
  rw [density_def, density_def, Finset.smul_finset_def]
  have hinj : Function.Injective fun x : ZMod n ↦ (u : ZMod n) • x :=
    fun x y hxy ↦ by
      have := congrArg ((u⁻¹ : (ZMod n)ˣ) • ·) hxy
      simpa [smul_eq_mul, ← mul_assoc] using this
  rw [Finset.card_image_of_injective A hinj]

/-- The Kravitz sumset `A + A - 2 • A` of a finite subset `A ⊆ ZMod n`. -/
@[expose, nolint defsWithUnderscore]
def kravitzSumset {n : ℕ} (A : Finset (ZMod n)) : Finset (ZMod n) :=
  A + A - (2 : ZMod n) • A

/-- Definitional unfolding of `kravitzSumset`. -/
theorem kravitzSumset_def {n : ℕ} (A : Finset (ZMod n)) :
    kravitzSumset A = A + A - (2 : ZMod n) • A :=
  rfl

@[simp]
theorem mem_kravitzSumset {n : ℕ} {A : Finset (ZMod n)} {x : ZMod n} :
    x ∈ kravitzSumset A ↔ ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ a₃ ∈ A, a₁ + a₂ - 2 * a₃ = x := by
  rw [kravitzSumset_def, Finset.mem_sub]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    rw [Finset.mem_add] at hu
    rcases hu with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
    rw [Finset.mem_smul_finset] at hv
    rcases hv with ⟨a₃, ha₃, rfl⟩
    exact ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, rfl⟩
  · rintro ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, rfl⟩
    refine ⟨a₁ + a₂, Finset.add_mem_add ha₁ ha₂, 2 * a₃, ?_, rfl⟩
    exact Finset.smul_mem_smul_finset ha₃

/-- Every nonempty subset `A ⊆ ZMod n` has `0 ∈ kravitzSumset A`. -/
theorem zero_mem_kravitzSumset {n : ℕ} {A : Finset (ZMod n)} (hA : A.Nonempty) :
    (0 : ZMod n) ∈ kravitzSumset A := by
  rcases hA with ⟨a, ha⟩
  rw [mem_kravitzSumset]
  exact ⟨a, ha, a, ha, a, ha, by ring⟩

/-- Translating `A` preserves `kravitzSumset A`. -/
@[simp]
theorem kravitzSumset_vadd {n : ℕ} (t : ZMod n) (A : Finset (ZMod n)) :
    kravitzSumset (t +ᵥ A) = kravitzSumset A := by
  ext x
  simp only [mem_kravitzSumset, Finset.mem_vadd_finset, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨a₁, ha₁, rfl⟩, _, ⟨a₂, ha₂, rfl⟩, _, ⟨a₃, ha₃, rfl⟩, h⟩
    refine ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, ?_⟩
    linear_combination h
  · rintro ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, h⟩
    refine ⟨t + a₁, ⟨a₁, ha₁, rfl⟩, t + a₂, ⟨a₂, ha₂, rfl⟩, t + a₃, ⟨a₃, ha₃, rfl⟩, ?_⟩
    linear_combination h

/-- Dilating `A` by `c : ZMod n` scales `kravitzSumset A` by `c`. -/
theorem kravitzSumset_smul {n : ℕ} (c : ZMod n) (A : Finset (ZMod n)) :
    kravitzSumset (c • A) = c • kravitzSumset A := by
  ext x
  simp only [mem_kravitzSumset, Finset.mem_smul_finset, smul_eq_mul]
  constructor
  · rintro ⟨_, ⟨a₁, ha₁, rfl⟩, _, ⟨a₂, ha₂, rfl⟩, _, ⟨a₃, ha₃, rfl⟩, h⟩
    refine ⟨a₁ + a₂ - 2 * a₃, ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, rfl⟩, ?_⟩
    linear_combination h
  · rintro ⟨y, ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, rfl⟩, rfl⟩
    refine ⟨c * a₁, ⟨a₁, ha₁, rfl⟩, c * a₂, ⟨a₂, ha₂, rfl⟩, c * a₃, ⟨a₃, ha₃, rfl⟩, ?_⟩
    ring

/-- Dilation reduction for `kravitzSumset`: if `d : (ZMod n)ˣ` belongs to
`kravitzSumset ((((u⁻¹ : (ZMod n)ˣ) : ZMod n) * d) • A)` for every unit `u` of `ZMod n`, then
every unit of `ZMod n` belongs to `kravitzSumset A`. -/
theorem unit_mem_kravitzSumset_of_dilate {n : ℕ} {A : Finset (ZMod n)} (d : (ZMod n)ˣ)
    (hd : ∀ u : (ZMod n)ˣ, (d : ZMod n) ∈
      kravitzSumset ((((u⁻¹ : (ZMod n)ˣ) : ZMod n) * (d : ZMod n)) • A))
    (c : (ZMod n)ˣ) : (c : ZMod n) ∈ kravitzSumset A := by
  have hc := hd c
  rw [kravitzSumset_smul, Finset.mem_smul_finset] at hc
  rcases hc with ⟨y, hy, hyEq⟩
  have h1 : (((c⁻¹ : (ZMod n)ˣ) : ZMod n) * (d : ZMod n)) * y = (d : ZMod n) := by
    simpa [smul_eq_mul] using hyEq
  have hy_eq : y = (c : ZMod n) := by
    have hmul : (c : ZMod n) * ((d⁻¹ : (ZMod n)ˣ) : ZMod n) *
        ((((c⁻¹ : (ZMod n)ˣ) : ZMod n) * (d : ZMod n)) * y) =
        (c : ZMod n) * ((d⁻¹ : (ZMod n)ˣ) : ZMod n) * (d : ZMod n) :=
      congrArg ((c : ZMod n) * ((d⁻¹ : (ZMod n)ˣ) : ZMod n) * ·) h1
    have hc_inv : (c : ZMod n) * ((c⁻¹ : (ZMod n)ˣ) : ZMod n) = 1 := by
      exact_mod_cast c.mul_inv
    have hd_inv : ((d⁻¹ : (ZMod n)ˣ) : ZMod n) * (d : ZMod n) = 1 := by
      exact_mod_cast d.inv_mul
    calc
      y = ((c : ZMod n) * ((c⁻¹ : (ZMod n)ˣ) : ZMod n)) *
            (((d⁻¹ : (ZMod n)ˣ) : ZMod n) * (d : ZMod n)) * y := by
        rw [hc_inv, hd_inv, one_mul, one_mul]
      _ = (c : ZMod n) * ((d⁻¹ : (ZMod n)ˣ) : ZMod n) *
            ((((c⁻¹ : (ZMod n)ˣ) : ZMod n) * (d : ZMod n)) * y) := by ring
      _ = (c : ZMod n) * ((d⁻¹ : (ZMod n)ˣ) : ZMod n) * (d : ZMod n) := hmul
      _ = (c : ZMod n) * (((d⁻¹ : (ZMod n)ˣ) : ZMod n) * (d : ZMod n)) := by ring
      _ = (c : ZMod n) := by rw [hd_inv, mul_one]
  exact hy_eq ▸ hy

/-- Prime-field dilation reduction: if `p` is prime, `d ≠ 0` in `ZMod p`, `A` is nonempty, and
`d ∈ kravitzSumset B` for every `B` of the same cardinality as `A`, then
`kravitzSumset A = Finset.univ`. -/
theorem kravitzSumset_eq_univ_of_forall_card_mem {p : ℕ} [NeZero p] (hp : p.Prime)
    {A : Finset (ZMod p)} (hA : A.Nonempty) {d : ZMod p} (hd0 : d ≠ 0)
    (hmem : ∀ B : Finset (ZMod p), #B = #A → d ∈ kravitzSumset B) :
    kravitzSumset A = Finset.univ := by
  have : Fact p.Prime := ⟨hp⟩
  let du : (ZMod p)ˣ := Units.mk0 d hd0
  ext c
  simp only [Finset.mem_univ, iff_true]
  rcases eq_or_ne c 0 with rfl | hc0
  · exact zero_mem_kravitzSumset hA
  · let cu : (ZMod p)ˣ := Units.mk0 c hc0
    have hunit : (cu : ZMod p) ∈ kravitzSumset A := by
      refine unit_mem_kravitzSumset_of_dilate du (fun u ↦ hmem _ ?_) cu
      have hus : (((u⁻¹ : (ZMod p)ˣ) : ZMod p) * (du : ZMod p)) ≠ 0 :=
        mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
      rw [Finset.smul_finset_def]
      exact Finset.card_image_of_injective A fun x y hxy ↦
        mul_right_injective₀ hus (by simpa only [smul_eq_mul] using hxy)
    simpa [cu] using hunit

/-- General sum of dilates `∑ i, (lam i : ZMod n) • A` in `ZMod n`. -/
@[expose, nolint defsWithUnderscore]
def linearCombSumset {n k : ℕ} (lam : Fin k → ℤ) (A : Finset (ZMod n)) :
    Finset (ZMod n) :=
  ∑ i : Fin k, (lam i : ZMod n) • A

/-- Definitional unfolding of `linearCombSumset`. -/
theorem linearCombSumset_def {n k : ℕ} (lam : Fin k → ℤ) (A : Finset (ZMod n)) :
    linearCombSumset lam A = ∑ i : Fin k, (lam i : ZMod n) • A :=
  rfl

/-- Characterization of `linearCombSumset` at `lam = ![1, 1, -2]`. -/
theorem linearCombSumset_three_kravitz {n : ℕ} (A : Finset (ZMod n)) :
    linearCombSumset (![1, 1, -2] : Fin 3 → ℤ) A = kravitzSumset A := by
  rw [linearCombSumset_def, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, one_smul]
  rw [kravitzSumset_def, sub_eq_add_neg]
  congr 1
  ext x
  have hcast : ((![1, 1, -2] : Fin 3 → ℤ) 2 : ZMod n) = (-2 : ZMod n) := by norm_num
  rw [hcast, Finset.mem_smul_finset, Finset.mem_neg]
  constructor
  · rintro ⟨a, ha, haEq⟩
    refine ⟨(2 : ZMod n) * a, Finset.smul_mem_smul_finset ha, ?_⟩
    simp only [smul_eq_mul] at haEq
    linear_combination haEq
  · rintro ⟨y, hy, hyEq⟩
    rw [Finset.mem_smul_finset] at hy
    rcases hy with ⟨a, ha, rfl⟩
    refine ⟨a, ha, ?_⟩
    simp only [smul_eq_mul] at hyEq ⊢
    linear_combination hyEq

/-- Witnessing membership in `linearCombSumset lam A` by selecting one element of `A` per index. -/
theorem sum_mem_linearCombSumset {n k : ℕ} {lam : Fin k → ℤ} {A : Finset (ZMod n)}
    (a : Fin k → ZMod n) (ha : ∀ i, a i ∈ A) :
    (∑ i : Fin k, (lam i : ZMod n) * a i) ∈ linearCombSumset lam A := by
  rw [linearCombSumset_def]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    refine Finset.add_mem_add ?_ ?_
    · exact @ih (fun i ↦ lam i.castSucc) (fun i ↦ a i.castSucc) (fun i ↦ ha i.castSucc)
    · exact Finset.smul_mem_smul_finset (ha (Fin.last k))

end DensityAndSumsets

/-! ### 2. Pontiveros's Conjecture and Explicit Six-Coefficient Refutation -/

section PontiverosAndSixCoeff

/-- **Pontiveros's conjecture** (Conjecture 1, `main.tex:169`; Conjecture 1.3 of Pontiveros 2013):
for any `k ≥ 1`, nonzero integers `λ₁, …, λ_k`, and `ε > 0`, there exists `δ > 0` such that
every sufficiently large prime `p` admits a subset `A ⊆ ZMod p` with `|A| > (1/k - ε) p` and
`|λ₁ A + … + λ_k A| ≤ (1 - δ) p`. -/
@[expose, nolint defsWithUnderscore] def PontiverosConjecture : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (lam : Fin k → ℤ), (∀ i, lam i ≠ 0) →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ P : ℕ, ∀ p : ℕ, p.Prime → P ≤ p →
      ∃ A : Finset (ZMod p),
        (1 / (k : ℝ) - ε) * p < (#A : ℝ) ∧
          (#(linearCombSumset lam A) : ℝ) ≤ (1 - δ) * p

private lemma exists_diff_in_Icc_one_six {n : ℕ} [NeZero n] {A : Finset (ZMod n)}
    (hA : n < 7 * #A) :
    ∃ a ∈ A, ∃ j ∈ Finset.Icc (1 : ℕ) 6, a + (j : ZMod n) ∈ A := by
  by_contra! hno
  have hdisj : (Finset.Icc (0 : ℕ) 6 : Set ℕ).PairwiseDisjoint
      fun j : ℕ ↦ (j : ZMod n) +ᵥ A := by
    intro i hi j hj hij
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxi hxj
    rw [Finset.mem_vadd_finset] at hxi hxj
    simp only [vadd_eq_add] at hxi hxj
    rcases hxi with ⟨a₁, ha₁, rfl⟩
    rcases hxj with ⟨a₂, ha₂, hEq⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hjmem : j - i ∈ Finset.Icc 1 6 := by
        simp only [Finset.mem_coe, Finset.mem_Icc] at hi hj ⊢
        omega
      refine hno a₂ ha₂ (j - i) hjmem ?_
      have hcast : ((j - i : ℕ) : ZMod n) = (j : ZMod n) - (i : ZMod n) := by
        rw [Nat.cast_sub hlt.le]
      have ha1 : a₂ + ((j - i : ℕ) : ZMod n) = a₁ := by
        rw [hcast]
        linear_combination hEq
      rwa [ha1]
    · have himem : i - j ∈ Finset.Icc 1 6 := by
        simp only [Finset.mem_coe, Finset.mem_Icc] at hi hj ⊢
        omega
      refine hno a₁ ha₁ (i - j) himem ?_
      have hcast : ((i - j : ℕ) : ZMod n) = (i : ZMod n) - (j : ZMod n) := by
        rw [Nat.cast_sub hgt.le]
      have ha2 : a₁ + ((i - j : ℕ) : ZMod n) = a₂ := by
        rw [hcast]
        linear_combination -hEq
      rwa [ha2]
  have hcard : 7 * #A ≤ n := by
    calc
      7 * #A = ∑ _ ∈ Finset.Icc (0 : ℕ) 6, #A := by simp
      _ = ∑ j ∈ Finset.Icc (0 : ℕ) 6, #((j : ZMod n) +ᵥ A) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.card_vadd_finset]
      _ = #((Finset.Icc (0 : ℕ) 6).biUnion fun j : ℕ ↦ (j : ZMod n) +ᵥ A) :=
        (Finset.card_biUnion (fun i hi j hj hij ↦ hdisj hi hj hij)).symm
      _ ≤ Fintype.card (ZMod n) := Finset.card_le_univ _
      _ = n := ZMod.card n
  omega

/-- **Six-coefficient explicit counterexample**: for `λ = (10, 12, 15, 20, 30, -87)` and any
prime `p > 5` (in particular any prime `p > 7`), every `A ⊆ ZMod p` with `|A| > p / 7` satisfies
`10A + 12A + 15A + 20A + 30A - 87A = ZMod p`. -/
theorem sixCoeff_sumset_eq_univ {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 < p)
    {A : Finset (ZMod p)} (hA : p < 7 * #A) :
    linearCombSumset (![10, 12, 15, 20, 30, -87] : Fin 6 → ℤ) A = Finset.univ := by
  have : Fact p.Prime := ⟨hp⟩
  have hAne : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    subst h0
    simp at hA
  let lam6 : Fin 6 → ℤ := ![10, 12, 15, 20, 30, -87]
  have h60_in : ∀ B : Finset (ZMod p), p < 7 * #B →
      (60 : ZMod p) ∈ linearCombSumset lam6 B := by
    intro B hB
    obtain ⟨a, ha, j, hj, haj⟩ := exists_diff_in_Icc_one_six hB
    simp only [Finset.mem_Icc] at hj
    rcases hj with ⟨hj1, hj6⟩
    interval_cases j
    · have haj1 : a + 1 ∈ B := by simpa using haj
      have h := sum_mem_linearCombSumset (n := p) (k := 6) (lam := lam6)
        ![a + 1, a, a, a + 1, a + 1, a]
        (fun i ↦ by fin_cases i <;> assumption)
      convert h using 1
      simp only [lam6, Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      push_cast
      ring
    · have haj2 : a + 2 ∈ B := by simpa using haj
      have h := sum_mem_linearCombSumset (n := p) (k := 6) (lam := lam6)
        ![a, a, a, a, a + 2, a]
        (fun i ↦ by fin_cases i <;> assumption)
      convert h using 1
      simp only [lam6, Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      push_cast
      ring
    · have haj3 : a + 3 ∈ B := by simpa using haj
      have h := sum_mem_linearCombSumset (n := p) (k := 6) (lam := lam6)
        ![a, a, a, a + 3, a, a]
        (fun i ↦ by fin_cases i <;> assumption)
      convert h using 1
      simp only [lam6, Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      push_cast
      ring
    · have haj4 : a + 4 ∈ B := by simpa using haj
      have h := sum_mem_linearCombSumset (n := p) (k := 6) (lam := lam6)
        ![a, a, a + 4, a, a, a]
        (fun i ↦ by fin_cases i <;> assumption)
      convert h using 1
      simp only [lam6, Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      push_cast
      ring
    · have haj5 : a + 5 ∈ B := by simpa using haj
      have h := sum_mem_linearCombSumset (n := p) (k := 6) (lam := lam6)
        ![a, a + 5, a, a, a, a]
        (fun i ↦ by fin_cases i <;> assumption)
      convert h using 1
      simp only [lam6, Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      push_cast
      ring
    · have haj6 : a + 6 ∈ B := by simpa using haj
      have h := sum_mem_linearCombSumset (n := p) (k := 6) (lam := lam6)
        ![a + 6, a, a, a, a, a]
        (fun i ↦ by fin_cases i <;> assumption)
      convert h using 1
      simp only [lam6, Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      push_cast
      ring
  have h60ne : (60 : ZMod p) ≠ 0 := by
    intro hzero
    have hdvd : p ∣ 60 := by
      rw [← ZMod.natCast_eq_zero_iff]
      simpa using hzero
    have hle : p ≤ 5 := by
      have := hp.dvd_mul.mp (show p ∣ 12 * 5 from by simpa using hdvd)
      rcases this with h12 | h5
      · have := hp.dvd_mul.mp (show p ∣ 4 * 3 from by simpa using h12)
        rcases this with h4 | h3
        · have := hp.dvd_mul.mp (show p ∣ 2 * 2 from by simpa using h4)
          rcases this with h2 | h2 <;> exact (Nat.le_of_dvd (by norm_num) h2).trans (by norm_num)
        · exact (Nat.le_of_dvd (by norm_num) h3).trans (by norm_num)
      · exact Nat.le_of_dvd (by norm_num) h5
    omega
  ext c
  simp only [Finset.mem_univ, iff_true]
  rcases eq_or_ne c 0 with rfl | hc
  · rcases hAne with ⟨a₀, ha₀⟩
    have h := sum_mem_linearCombSumset (n := p) (k := 6) (lam := lam6)
      (fun _ ↦ a₀) (fun _ ↦ ha₀)
    convert h using 1
    simp only [lam6, Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast
    ring
  · set s : ZMod p := 60 * c⁻¹
    have hsne : s ≠ 0 := mul_ne_zero h60ne (inv_ne_zero hc)
    have hBcard : p < 7 * #(s • A) := by
      rw [Finset.smul_finset_def, Finset.card_image_of_injective A]
      · exact hA
      · exact fun x y hxy ↦ mul_right_injective₀ hsne (by simpa only [smul_eq_mul] using hxy)
    have h60 := h60_in (s • A) hBcard
    change (60 : ZMod p) ∈ linearCombSumset lam6 (s • A) at h60
    rw [linearCombSumset_def, Fin.sum_univ_six] at h60
    simp only [lam6, Finset.mem_add, Finset.mem_smul_finset, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h60
    rcases h60 with ⟨u₁, hu₁, _, ⟨a₆, ha₆, rfl⟩, h60⟩
    rcases hu₁ with ⟨u₂, hu₂, _, ⟨a₅, ha₅, rfl⟩, rfl⟩
    rcases hu₂ with ⟨u₃, hu₃, _, ⟨a₄, ha₄, rfl⟩, rfl⟩
    rcases hu₃ with ⟨u₄, hu₄, _, ⟨a₃, ha₃, rfl⟩, rfl⟩
    rcases hu₄ with ⟨_, ⟨a₁, ha₁, rfl⟩, _, ⟨a₂, ha₂, rfl⟩, rfl⟩
    rcases ha₁ with ⟨b₁, hb₁, rfl⟩
    rcases ha₂ with ⟨b₂, hb₂, rfl⟩
    rcases ha₃ with ⟨b₃, hb₃, rfl⟩
    rcases ha₄ with ⟨b₄, hb₄, rfl⟩
    rcases ha₅ with ⟨b₅, hb₅, rfl⟩
    rcases ha₆ with ⟨b₆, hb₆, rfl⟩
    have hcomb := sum_mem_linearCombSumset (n := p) (k := 6) (lam := lam6)
      ![b₁, b₂, b₃, b₄, b₅, b₆]
      (fun i ↦ by fin_cases i <;> assumption)
    have hfact : s * (∑ i : Fin 6,
        ((lam6 i : ℤ) : ZMod p) * ![b₁, b₂, b₃, b₄, b₅, b₆] i) = 60 := by
      simp only [lam6, Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      push_cast
      linear_combination h60
    have hc_eq : ∑ i : Fin 6,
        ((lam6 i : ℤ) : ZMod p) * ![b₁, b₂, b₃, b₄, b₅, b₆] i = c := by
      have h1 : (60 : ZMod p) * c⁻¹ *
          (∑ i : Fin 6, ((lam6 i : ℤ) : ZMod p) * ![b₁, b₂, b₃, b₄, b₅, b₆] i) = 60 := hfact
      have h2 := congrArg ((60 : ZMod p)⁻¹ * c * ·) h1
      have h60inv : (60 : ZMod p)⁻¹ * 60 = 1 := inv_mul_cancel₀ h60ne
      have hcinv : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
      calc
        ∑ i : Fin 6, ((lam6 i : ℤ) : ZMod p) * ![b₁, b₂, b₃, b₄, b₅, b₆] i
            = (c * c⁻¹) * ((60 : ZMod p)⁻¹ * 60) *
                (∑ i : Fin 6, ((lam6 i : ℤ) : ZMod p) *
                  ![b₁, b₂, b₃, b₄, b₅, b₆] i) := by rw [hcinv, h60inv, one_mul, one_mul]
        _ = (60 : ZMod p)⁻¹ * c * (60 * c⁻¹ *
                (∑ i : Fin 6, ((lam6 i : ℤ) : ZMod p) *
                  ![b₁, b₂, b₃, b₄, b₅, b₆] i)) := by ring
        _ = (60 : ZMod p)⁻¹ * c * 60 := by rw [h1]
        _ = ((60 : ZMod p)⁻¹ * 60) * c := by ring
        _ = c := by rw [h60inv, one_mul]
    exact hc_eq ▸ hcomb

/-- **Refutation of Pontiveros's conjecture via pairwise distinct coefficients**:
choosing `k = 6`, `λ = (10, 12, 15, 20, 30, -87)`, and `ε = 1/42` refutes
`PontiverosConjecture`. -/
theorem not_pontiverosConjecture_sixCoeff : ¬ PontiverosConjecture := by
  intro hconj
  let lam6 : Fin 6 → ℤ := ![10, 12, 15, 20, 30, -87]
  have hlam : ∀ i : Fin 6, lam6 i ≠ 0 := by
    intro i; fin_cases i <;> decide
  obtain ⟨δ, hδ, P, hP⟩ := hconj 6 (by norm_num) lam6 hlam (1 / 42) (by norm_num)
  obtain ⟨p, hple, hp⟩ := Nat.exists_infinite_primes (max P 30)
  have hpP : P ≤ p := (le_max_left P 30).trans hple
  have hp30 : 30 ≤ p := (le_max_right P 30).trans hple
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨A, hA1, hA2⟩ := hP p hp hpP
  have hA_nat : p < 7 * #A := by
    have hfrac : (1 / ((6 : ℕ) : ℝ) - 1 / 42) * p = (p : ℝ) / 7 := by norm_num; ring
    rw [hfrac] at hA1
    have h7 : (p : ℝ) < 7 * (#A : ℝ) := by linarith
    exact_mod_cast h7
  have huniv := sixCoeff_sumset_eq_univ hp (by omega) hA_nat
  change (#(linearCombSumset lam6 A) : ℝ) ≤ (1 - δ) * p at hA2
  rw [huniv, Finset.card_univ, ZMod.card] at hA2
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  nlinarith

end PontiverosAndSixCoeff

/-! ### 3. Extremal Functions, Lower-Bound Construction, and Trivial 1/3 Bound -/

section ExtremalBounds

/-- The maximal cardinality `M_{a,b,c}(n)` of a subset `A ⊆ ZMod n` (`n ≥ 1`) such that
`a A + b A - c A ≠ ZMod n`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def maxAvoidCard (a b c : ℤ) (n : ℕ) [NeZero n] : ℕ :=
  sSup { k : ℕ | ∃ A : Finset (ZMod n), #A = k ∧
    (a : ZMod n) • A + (b : ZMod n) • A - (c : ZMod n) • A ≠ Finset.univ }

/-- Definitional unfolding of `maxAvoidCard`. -/
theorem maxAvoidCard_def (a b c : ℤ) (n : ℕ) [NeZero n] :
    maxAvoidCard a b c n =
      sSup { k : ℕ | ∃ A : Finset (ZMod n), #A = k ∧
        (a : ZMod n) • A + (b : ZMod n) • A - (c : ZMod n) • A ≠ Finset.univ } :=
  rfl

private lemma avoidCardSet_bddAbove (a b c : ℤ) (n : ℕ) [NeZero n] :
    BddAbove { k : ℕ | ∃ A : Finset (ZMod n), #A = k ∧
      (a : ZMod n) • A + (b : ZMod n) • A - (c : ZMod n) • A ≠ Finset.univ } :=
  ⟨n, fun _ ⟨A, hA, _⟩ ↦ hA ▸ (Finset.card_le_univ A).trans_eq (ZMod.card n)⟩

private lemma avoidCardSet_nonempty (a b c : ℤ) (n : ℕ) [NeZero n] :
    { k : ℕ | ∃ A : Finset (ZMod n), #A = k ∧
      (a : ZMod n) • A + (b : ZMod n) • A - (c : ZMod n) • A ≠ Finset.univ }.Nonempty := by
  refine ⟨0, ∅, Finset.card_empty, ?_⟩
  simp only [Finset.smul_finset_empty, Finset.empty_add, Finset.empty_sub, ne_eq]
  intro h
  have : (0 : ZMod n) ∈ (∅ : Finset (ZMod n)) := by
    rw [h]
    exact Finset.mem_univ _
  simp at this

theorem card_le_maxAvoidCard {a b c : ℤ} {n : ℕ} [NeZero n] {A : Finset (ZMod n)}
    (hA : (a : ZMod n) • A + (b : ZMod n) • A - (c : ZMod n) • A ≠ Finset.univ) :
    #A ≤ maxAvoidCard a b c n :=
  le_csSup (avoidCardSet_bddAbove a b c n) ⟨A, rfl, hA⟩

theorem le_maxAvoidCard {a b c : ℤ} {n k : ℕ} [NeZero n] {A : Finset (ZMod n)}
    (hk : k ≤ #A)
    (hA : (a : ZMod n) • A + (b : ZMod n) • A - (c : ZMod n) • A ≠ Finset.univ) :
    k ≤ maxAvoidCard a b c n :=
  hk.trans (card_le_maxAvoidCard hA)

theorem maxAvoidCard_le {a b c : ℤ} {n M : ℕ} [NeZero n]
    (hM : ∀ A : Finset (ZMod n),
      (a : ZMod n) • A + (b : ZMod n) • A - (c : ZMod n) • A ≠ Finset.univ → #A ≤ M) :
    maxAvoidCard a b c n ≤ M :=
  csSup_le (avoidCardSet_nonempty a b c n) fun _ ⟨A, hAeq, hA⟩ ↦ hAeq ▸ hM A hA

/-- For `[NeZero n]`, `maxAvoidCard 1 1 2 n` simplifies to subsets avoiding `kravitzSumset A`. -/
theorem card_le_maxAvoidCard_kravitz {n : ℕ} [NeZero n] {A : Finset (ZMod n)}
    (hA : kravitzSumset A ≠ Finset.univ) :
    #A ≤ maxAvoidCard 1 1 2 n := by
  refine card_le_maxAvoidCard ?_
  simpa [kravitzSumset_def] using hA

/-- Totalized extremal cardinality `M_{a,b,c}(n)` for integer coefficients, returning `0` at
`n = 0`. -/
@[expose, nolint defsWithUnderscore] noncomputable def maxAvoidCardInt (a b c : ℤ) (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else
    let _ : NeZero n := ⟨h⟩
    maxAvoidCard a b c n

/-- Definitional unfolding of `maxAvoidCardInt`. -/
theorem maxAvoidCardInt_def (a b c : ℤ) (n : ℕ) :
    maxAvoidCardInt a b c n =
      if h : n = 0 then 0 else
        let _ : NeZero n := ⟨h⟩
        maxAvoidCard a b c n :=
  rfl

@[simp]
theorem maxAvoidCardInt_zero (a b c : ℤ) :
    maxAvoidCardInt a b c 0 = 0 := by
  simp [maxAvoidCardInt_def]

@[simp]
theorem maxAvoidCardInt_eq (a b c : ℤ) (n : ℕ) [NeZero n] :
    maxAvoidCardInt a b c n = maxAvoidCard a b c n := by
  simp [maxAvoidCardInt_def, NeZero.ne n]

/-- The filter of primes tending to infinity. -/
@[expose, nolint defsWithUnderscore] def primeFilter : Filter ℕ :=
  Filter.atTop ⊓ Filter.principal { p : ℕ | p.Prime }

/-- Definitional unfolding of `primeFilter`. -/
theorem primeFilter_def :
    primeFilter = Filter.atTop ⊓ Filter.principal { p : ℕ | p.Prime } :=
  rfl

instance instNeBotPrimeFilter : primeFilter.NeBot := by
  rw [primeFilter, Filter.inf_principal_neBot_iff]
  intro s hs
  rw [Filter.mem_atTop_sets] at hs
  rcases hs with ⟨N, hN⟩
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes N
  exact ⟨p, hN p hpN, hp⟩

/-- The asymptotic extremal density `m_{a,b,c} = limsup_{p → ∞} M_{a,b,c}(p) / p` over primes. -/
@[expose, nolint defsWithUnderscore] noncomputable def asymptoticAvoidDensity (a b c : ℤ) : ℝ :=
  Filter.limsup (fun p : ℕ ↦ (maxAvoidCardInt a b c p : ℝ) / p) primeFilter

/-- Definitional unfolding of `asymptoticAvoidDensity`. -/
theorem asymptoticAvoidDensity_def (a b c : ℤ) :
    asymptoticAvoidDensity a b c =
      Filter.limsup (fun p : ℕ ↦ (maxAvoidCardInt a b c p : ℝ) / p) primeFilter :=
  rfl

private lemma avoidDensity_bddAbove (a b c : ℤ) :
    Filter.IsBoundedUnder (· ≤ ·) primeFilter
      (fun p : ℕ ↦ (maxAvoidCardInt a b c p : ℝ) / p) := by
  refine ⟨1, ?_⟩
  rw [Filter.eventually_map, primeFilter, Filter.eventually_inf_principal]
  filter_upwards [Filter.eventually_ge_atTop 2] with p hp2 _
  have : NeZero p := ⟨by omega⟩
  rw [maxAvoidCardInt_eq]
  have hle : maxAvoidCard a b c p ≤ p := maxAvoidCard_le fun A _ ↦
    (Finset.card_le_univ A).trans_eq (ZMod.card p)
  rw [div_le_one (by exact_mod_cast (by omega : 0 < p))]
  exact_mod_cast hle

private lemma avoidDensity_bddBelow (a b c : ℤ) :
    Filter.IsCoboundedUnder (· ≤ ·) primeFilter
      (fun p : ℕ ↦ (maxAvoidCardInt a b c p : ℝ) / p) :=
  Filter.isCoboundedUnder_le_of_le primeFilter (x := 0) fun _ ↦ by positivity

theorem le_asymptoticAvoidDensity {a b c : ℤ} {c₀ : ℝ}
    (h : ∃ᶠ p in primeFilter, c₀ ≤ (maxAvoidCardInt a b c p : ℝ) / p) :
    c₀ ≤ asymptoticAvoidDensity a b c :=
  Filter.le_limsup_of_frequently_le h (avoidDensity_bddAbove a b c)

theorem asymptoticAvoidDensity_le {a b c : ℤ} {c₀ : ℝ}
    (h : ∀ᶠ p in primeFilter, (maxAvoidCardInt a b c p : ℝ) / p ≤ c₀) :
    asymptoticAvoidDensity a b c ≤ c₀ :=
  Filter.limsup_le_of_le (avoidDensity_bddBelow a b c) h

/-- The conjectured extremal subset `{1, …, ⌊(p + 1) / 4⌋} ⊆ ZMod p`. -/
@[expose, nolint defsWithUnderscore] def extremalLowerSet (p : ℕ) : Finset (ZMod p) :=
  (Finset.Icc 1 ((p + 1) / 4)).image ((↑) : ℕ → ZMod p)

/-- Definitional unfolding of `extremalLowerSet`. -/
theorem extremalLowerSet_def (p : ℕ) :
    extremalLowerSet p = (Finset.Icc 1 ((p + 1) / 4)).image ((↑) : ℕ → ZMod p) :=
  rfl

theorem card_extremalLowerSet {p : ℕ} (hp : 2 ≤ p) :
    #(extremalLowerSet p) = (p + 1) / 4 := by
  rw [extremalLowerSet_def, Finset.card_image_of_injOn]
  · simp
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy
    have hxp : x < p := by omega
    have hyp : y < p := by omega
    have hv := congrArg ZMod.val hxy
    rwa [ZMod.val_natCast_of_lt hxp, ZMod.val_natCast_of_lt hyp] at hv

/-- For every `p ≥ 1`, `extremalLowerSet p` satisfies `A + A - 2A ≠ ZMod p`. -/
theorem kravitzSumset_extremalLowerSet_ne_univ {p : ℕ} [NeZero p] :
    kravitzSumset (extremalLowerSet p) ≠ Finset.univ := by
  set m : ℕ := (p + 1) / 4
  intro huniv
  rcases eq_or_ne m 0 with hm0 | hmpos
  · have h0 : extremalLowerSet p = ∅ := by
      have hm_lt : (p + 1) / 4 = 0 := hm0
      simp [extremalLowerSet_def, hm_lt]
    rw [h0] at huniv
    have : (0 : ZMod p) ∈ kravitzSumset (∅ : Finset (ZMod p)) := by
      rw [huniv]
      exact Finset.mem_univ _
    simp at this
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hmpos
    have hmiss : ((2 * m - 1 : ℕ) : ZMod p) ∈ kravitzSumset (extremalLowerSet p) := by
      rw [huniv]
      exact Finset.mem_univ _
    rw [mem_kravitzSumset] at hmiss
    rcases hmiss with ⟨_, h1, _, h2, _, h3, hEq⟩
    simp only [extremalLowerSet_def, Finset.mem_image, Finset.mem_Icc] at h1 h2 h3
    rcases h1 with ⟨a₁, ha₁, rfl⟩
    rcases h2 with ⟨a₂, ha₂, rfl⟩
    rcases h3 with ⟨a₃, ha₃, rfl⟩
    have hzero : (((2 * (m : ℤ) - 1 - (a₁ + a₂ - 2 * a₃ : ℤ) : ℤ)) : ZMod p) = 0 := by
      have h2m : ((2 * m - 1 : ℕ) : ZMod p) = 2 * (m : ZMod p) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]
        push_cast
        rfl
      push_cast
      rw [← h2m, hEq]
      ring
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hzero
    have hlow : (1 : ℤ) ≤ 2 * (m : ℤ) - 1 - (a₁ + a₂ - 2 * a₃ : ℤ) := by omega
    have hhigh : 2 * (m : ℤ) - 1 - (a₁ + a₂ - 2 * a₃ : ℤ) ≤ (p : ℤ) - 2 := by omega
    have hp_le := Int.le_of_dvd (by omega) hzero
    omega

/-- Lower bound `⌊(p + 1) / 4⌋ ≤ M_{1,1,2}(p)` for every `p ≥ 2`. -/
theorem quarter_le_maxAvoidCard {p : ℕ} [NeZero p] (hp : 2 ≤ p) :
    (p + 1) / 4 ≤ maxAvoidCard 1 1 2 p := by
  refine le_maxAvoidCard (card_extremalLowerSet hp).ge ?_
  simpa [kravitzSumset_def] using kravitzSumset_extremalLowerSet_ne_univ

/-- Asymptotic lower bound `1 / 4 ≤ m_{1,1,2}`. -/
theorem quarter_le_asymptoticAvoidDensity :
    (1 / 4 : ℝ) ≤ asymptoticAvoidDensity 1 1 2 := by
  by_contra! hlt
  set c₀ : ℝ := (1 / 4 + asymptoticAvoidDensity 1 1 2) / 2 with hc₀_def
  have hc₀ : c₀ < 1 / 4 := by rw [hc₀_def]; linarith
  have hlt' : asymptoticAvoidDensity 1 1 2 < c₀ := by rw [hc₀_def]; linarith
  have hle : c₀ ≤ asymptoticAvoidDensity 1 1 2 := by
    refine le_asymptoticAvoidDensity ?_
    rw [primeFilter, Filter.frequently_inf_principal, Filter.frequently_atTop]
    intro N
    have hgap : 0 < 1 / 4 - c₀ := sub_pos.mpr hc₀
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / (2 * (1 / 4 - c₀)))
    obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (max N (max K 2))
    refine ⟨p, (le_max_left N _).trans hpN, hp, ?_⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    rw [maxAvoidCardInt_eq]
    have hp2 : 2 ≤ p := hp.two_le
    have hpK : K ≤ p := (le_max_left K 2).trans ((le_max_right N _).trans hpN)
    have hcard : (p + 1) / 4 ≤ maxAvoidCard 1 1 2 p := quarter_le_maxAvoidCard hp2
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hfour : (p : ℝ) - 2 ≤ 4 * (((p + 1) / 4 : ℕ) : ℝ) := by
      have : p ≤ 4 * ((p + 1) / 4) + 2 := by omega
      have hreal : (p : ℝ) ≤ 4 * (((p + 1) / 4 : ℕ) : ℝ) + 2 := by exact_mod_cast this
      linarith
    have hKp : (1 / (2 * (1 / 4 - c₀))) < p := lt_of_lt_of_le hK (by exact_mod_cast hpK)
    have h2p : 1 ≤ 2 * (1 / 4 - c₀) * p := by
      have := (div_lt_iff₀ (by positivity : 0 < 2 * (1 / 4 - c₀))).mp hKp
      linarith
    have hbound : c₀ * p ≤ ((p + 1) / 4 : ℕ) := by nlinarith
    have hreal : (((p + 1) / 4 : ℕ) : ℝ) ≤ (maxAvoidCard 1 1 2 p : ℝ) := by exact_mod_cast hcard
    rw [le_div_iff₀ hp_pos]
    linarith
  linarith

/-- Conjecture (`main.tex:217`): for every odd prime `p > 2`, `M_{1,1,2}(p) = ⌊(p + 1) / 4⌋`.
(The prose writes "for all values of `p`", omitting `2 < p`; see `erratum_sharp_conjecture_p_two`
and `README.md#formalization-notes`.) -/
@[expose, nolint defsWithUnderscore] def extremalLowerSetSharpConjecture : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → maxAvoidCardInt 1 1 2 p = (p + 1) / 4

/-- Definitional unfolding of `extremalLowerSetSharpConjecture`. -/
theorem extremalLowerSetSharpConjecture_def :
    extremalLowerSetSharpConjecture =
      (∀ p : ℕ, p.Prime → 2 < p → maxAvoidCardInt 1 1 2 p = (p + 1) / 4) :=
  rfl

/-- **Source erratum counterexample (`main.tex:217`)**: without the restriction `2 < p`, the
conjecture `M_{1,1,2}(p) = ⌊(p + 1) / 4⌋` fails at `p = 2` since `A = {0} ⊆ ZMod 2` gives
`A + A - 2A = {0} ≠ ZMod 2`, hence `maxAvoidCardInt 1 1 2 2 ≥ 1 > 0 = (2 + 1) / 4`. -/
theorem erratum_sharp_conjecture_p_two :
    Nat.Prime 2 ∧
      kravitzSumset ({0} : Finset (ZMod 2)) ≠ Finset.univ ∧
      1 ≤ maxAvoidCardInt 1 1 2 2 ∧
      (2 + 1) / 4 = 0 ∧
      ¬ (∀ p : ℕ, p.Prime → maxAvoidCardInt 1 1 2 p = (p + 1) / 4) := by
  have hne : kravitzSumset ({0} : Finset (ZMod 2)) ≠ Finset.univ := by decide
  have hcard : 1 ≤ maxAvoidCardInt 1 1 2 2 := by
    rw [maxAvoidCardInt_eq]
    simpa using card_le_maxAvoidCard_kravitz hne
  refine ⟨Nat.prime_two, hne, hcard, by norm_num, ?_⟩
  intro h
  have h2 := h 2 Nat.prime_two
  omega

/-- **Trivial `1/3` upper bound via difference-set avoidance**: for any prime `p > 2`, if
`kravitzSumset A ≠ ZMod p`, then `3 * |A| ≤ p`. -/
theorem three_mul_card_le_of_kravitzSumset_ne_univ {p : ℕ} [NeZero p] (hp : p.Prime)
    (hp2 : 2 < p) {A : Finset (ZMod p)} (hA : kravitzSumset A ≠ Finset.univ) :
    3 * #A ≤ p := by
  have : Fact p.Prime := ⟨hp⟩
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp
  · have huniv : ∃ c : ZMod p, c ∉ kravitzSumset A := by
      by_contra! hall
      exact hA (Finset.eq_univ_iff_forall.mpr hall)
    rcases huniv with ⟨c, hc⟩
    have hcne : c ≠ 0 := by
      intro hc0
      subst hc0
      exact hc (zero_mem_kravitzSumset hAne)
    set u : ZMod p := 2 * c⁻¹
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h20
      have hdvd : p ∣ 2 := by
        rw [← ZMod.natCast_eq_zero_iff]
        simpa using h20
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have hune : u ≠ 0 := mul_ne_zero h2ne (inv_ne_zero hcne)
    set B : Finset (ZMod p) := u • A
    have hBcard : #B = #A := by
      change #(u • A) = #A
      rw [Finset.smul_finset_def]
      exact Finset.card_image_of_injective A fun x y hxy ↦
        mul_right_injective₀ hune (by simpa only [smul_eq_mul] using hxy)
    have h2nmem : (2 : ZMod p) ∉ kravitzSumset B := by
      intro h2mem
      rw [kravitzSumset_smul, Finset.mem_smul_finset] at h2mem
      rcases h2mem with ⟨y, hy, hyEq⟩
      have hyc : y = c := by
        have h1 : 2 * c⁻¹ * y = 2 := by simpa [u, smul_eq_mul] using hyEq
        have h2' : c⁻¹ * y = 1 := mul_left_cancel₀ h2ne (by linear_combination h1)
        calc
          y = c * (c⁻¹ * y) := by rw [← mul_assoc, mul_inv_cancel₀ hcne, one_mul]
          _ = c := by rw [h2', mul_one]
      exact hc (hyc ▸ hy)
    have hno1 : ∀ b ∈ B, b + 1 ∉ B := by
      intro b hb hb1
      apply h2nmem
      rw [mem_kravitzSumset]
      exact ⟨b + 1, hb1, b + 1, hb1, b, hb, by ring⟩
    have hno2 : ∀ b ∈ B, b + 2 ∉ B := by
      intro b hb hb2
      apply h2nmem
      rw [mem_kravitzSumset]
      exact ⟨b + 2, hb2, b, hb, b, hb, by ring⟩
    have hd01 : Disjoint B ((1 : ZMod p) +ᵥ B) := by
      rw [Finset.disjoint_left]
      intro x hx hx1
      rw [Finset.mem_vadd_finset] at hx1
      rcases hx1 with ⟨b, hb, rfl⟩
      exact hno1 b hb (by simpa [vadd_eq_add, add_comm] using hx)
    have hd02 : Disjoint B ((2 : ZMod p) +ᵥ B) := by
      rw [Finset.disjoint_left]
      intro x hx hx2
      rw [Finset.mem_vadd_finset] at hx2
      rcases hx2 with ⟨b, hb, rfl⟩
      exact hno2 b hb (by simpa [vadd_eq_add, add_comm] using hx)
    have hd12 : Disjoint ((1 : ZMod p) +ᵥ B) ((2 : ZMod p) +ᵥ B) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_vadd_finset] at hx1 hx2
      rcases hx1 with ⟨b₁, hb₁, rfl⟩
      rcases hx2 with ⟨b₂, hb₂, hEq⟩
      have hb_eq : b₂ + 1 = b₁ := by
        simp only [vadd_eq_add] at hEq
        linear_combination hEq
      exact hno1 b₂ hb₂ (hb_eq ▸ hb₁)
    have hsum : #B + #((1 : ZMod p) +ᵥ B) + #((2 : ZMod p) +ᵥ B) ≤ p := by
      rw [← Finset.card_union_of_disjoint hd01,
        ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩)]
      exact (Finset.card_le_univ _).trans_eq (ZMod.card p)
    simp only [Finset.card_vadd_finset, hBcard] at hsum
    omega

/-- **Cauchy--Davenport bound on `kravitzSumset`**: for any prime `p` and nonempty `A ⊆ ZMod p`,
`min p (3 * |A| - 2) ≤ |A + A - 2A|`. -/
theorem cauchyDavenport_kravitzSumset_card {p : ℕ} (hp : p.Prime) {A : Finset (ZMod p)}
    (hA : A.Nonempty) :
    min p (3 * #A - 2) ≤ #(kravitzSumset A) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  rcases eq_or_ne (2 : ZMod p) 0 with h20 | h2ne
  · have hp2 : p = 2 := by
      have hdvd : p ∣ 2 := by
        rw [← ZMod.natCast_eq_zero_iff]
        simpa using h20
      exact ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left hp.ne_one
    subst hp2
    have hcard_le : #A ≤ 2 := (Finset.card_le_univ A).trans_eq (ZMod.card 2)
    have h1 : 1 ≤ #A := hA.card_pos
    rcases eq_or_ne #A 1 with hA1 | hA2
    · rw [hA1]
      have h0 : (0 : ZMod 2) ∈ kravitzSumset A := zero_mem_kravitzSumset hA
      have hpos : 1 ≤ #(kravitzSumset A) := Finset.card_pos.mpr ⟨0, h0⟩
      omega
    · have hAeq2 : #A = 2 := by omega
      have hAu : A = Finset.univ := Finset.eq_univ_of_card A (by rw [hAeq2, ZMod.card])
      have hku : kravitzSumset A = Finset.univ := by
        ext x
        rw [mem_kravitzSumset]
        refine ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ ?_⟩
        exact ⟨x, hAu ▸ Finset.mem_univ _, 0, hAu ▸ Finset.mem_univ _,
          0, hAu ▸ Finset.mem_univ _, by ring⟩
      rw [hku, Finset.card_univ, ZMod.card, hAeq2]
      omega
  · have hAA : min p (#A + #A - 1) ≤ #(A + A) := ZMod.cauchy_davenport hp hA hA
    have h2A : (-((2 : ZMod p) • A)).Nonempty :=
      (Finset.Nonempty.smul_finset hA).neg
    have h2Acard : #(-((2 : ZMod p) • A)) = #A := by
      rw [Finset.card_neg, Finset.smul_finset_def]
      exact Finset.card_image_of_injective A fun x y hxy ↦
        mul_right_injective₀ h2ne (by simpa only [smul_eq_mul] using hxy)
    have hCD := ZMod.cauchy_davenport hp (hA.add hA) h2A
    have hsub : kravitzSumset A = A + A + (-((2 : ZMod p) • A)) := by
      rw [kravitzSumset_def, sub_eq_add_neg]
    rw [← hsub, h2Acard] at hCD
    omega

/-- Trivial asymptotic upper bound `m_{1,1,2} ≤ 1 / 3`. -/
theorem asymptoticAvoidDensity_le_third :
    asymptoticAvoidDensity 1 1 2 ≤ 1 / 3 := by
  refine asymptoticAvoidDensity_le ?_
  rw [primeFilter, Filter.eventually_inf_principal]
  filter_upwards [Filter.eventually_ge_atTop 3] with p hp3 hpPrime
  have : NeZero p := ⟨by omega⟩
  rw [maxAvoidCardInt_eq]
  have hle : maxAvoidCard 1 1 2 p * 3 ≤ p := by
    have hcard := maxAvoidCard_le (a := 1) (b := 1) (c := 2) (n := p) (M := p / 3)
      fun A hA ↦ by
        have hkr : kravitzSumset A ≠ Finset.univ := by simpa [kravitzSumset_def] using hA
        have h3 := three_mul_card_le_of_kravitzSumset_ne_univ hpPrime hp3 hkr
        omega
    omega
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpPrime.pos
  rw [div_le_iff₀ hp_pos]
  have hreal : (maxAvoidCard 1 1 2 p : ℝ) * 3 ≤ p := by exact_mod_cast hle
  linarith

end ExtremalBounds

end Papers.arxiv_2510_16522
