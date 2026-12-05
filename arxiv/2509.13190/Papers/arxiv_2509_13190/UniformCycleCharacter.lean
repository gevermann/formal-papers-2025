module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Roichman, "A note on polynomials for
   character degrees", arXiv:2509.13190 (v1), https://arxiv.org/abs/2509.13190. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Symmetric.SkewCharacter
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2509_13190.Defs

import Papers.arxiv_2509_13190.InducedCharacter
import Papers.arxiv_2509_13190.SymmetricIdentity
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes

/-!
# Polynomiality of Symmetric Group Character Values on Uniform Cycle Types

This module formalizes the Rasala / Cohen--Zemel character degree polynomial and Yuval Roichman's
generalization to symmetric group character values on uniform cycle-type partitions
$r^{(n + k) / r} \vdash n + k$.

Given a fixed partition $\lambda = (\lambda_1, \dots, \lambda_t) \vdash k$, an integer
$n \ge \lambda_1$, and a positive divisor $r \mid n + k$, combining the outer-induction
decomposition of $\chi^{(n, \lambda)}$ with the cycle-type formula for Young subgroup induction
collapses the sub-partition sum for $\alpha = r^{(n + k) / r}$ to at most one term
$\beta = r^{(k - j) / r}$ for each $0 \le j \le t$ (occurring precisely when $r \mid k - j$).
Expressing the resulting binomial coefficients $\binom{(n + k) / r}{(k - j) / r}$ via binomial-ring
polynomials `Ring.choose` over $\mathbb{Q}[X]$ establishes that
$\chi^{(n, \lambda)}(r^{(n + k) / r})$ is given by a single rational polynomial in $n$ depending
only on $\lambda$ and $r$, recovering the Cohen--Zemel character degree polynomial at $r = 1$.

## Main declarations

* `Papers.«arxiv-2509.13190».cohenZemelDegreePoly`: the rational polynomial in $\mathbb{Q}[X]$
  interpolating the character degrees $f^{(n, \lambda)} = \chi^{(n, \lambda)}(1)$ for $n \ge
  \lambda_1$ via the Cohen--Zemel alternating binomial expansion.
* `Papers.«arxiv-2509.13190».eval_cohenZemelDegreePoly`,
  `Papers.«arxiv-2509.13190».eval_cohenZemelDegreePoly_eq_standardCount`,
  `Papers.«arxiv-2509.13190».exists_poly_spechtChar_prependPart_one`: evaluation identities and
  polynomiality of $\chi^{(n, \lambda)}(1)$ and $|\mathrm{SYT}(n, \lambda)|$ in $n$.
* `Papers.«arxiv-2509.13190».spechtCharValue_prependPart_uniformCyclePartition`,
  `Papers.«arxiv-2509.13190».spechtChar_prependPart_of_parts_eq_uniformCyclePartition`: alternating
  binomial expansion of $\chi^{(n, \lambda)}(r^{(n + k) / r})$ over indices
  $0 \le j \le \ell(\lambda)$ with $r \mid k - j$.
* `Papers.«arxiv-2509.13190».uniformCycleCharPoly`: the rational polynomial in $\mathbb{Q}[X]$
  interpolating $\chi^{(n, \lambda)}(r^{(n + k) / r})$ for all $n \ge \lambda_1$ with
  $r \mid n + k$.
* `Papers.«arxiv-2509.13190».eval_uniformCycleCharPoly`,
  `Papers.«arxiv-2509.13190».exists_poly_spechtCharValue_uniformCyclePartition`: evaluation
  identity and polynomiality in $n$ on uniform cycle types.
* `Papers.«arxiv-2509.13190».uniformCycleCharPoly_one`: specialization at $r = 1$ recovering
  `cohenZemelDegreePoly`.
* `Papers.«arxiv-2509.13190».uniformCycleChar_ones_two_two`: concrete verification for
  $\lambda = (1, 1) \vdash 2$, $r = 2$, and $n = 2$, evaluating $\chi^{(2, 1, 1)}(2^2) = -1$.

## Source correspondence

* Rasala / Cohen--Zemel character degree polynomial (`\label{thm:CZ}`):
  `Note_on_Rasala_polynomials_250915.tex`, lines 158--178
  (`arXiv:2509.13190v1`).
* Alternating binomial expansion and polynomiality of $\chi^{(n, \lambda)}_{r^{(n + k) / r}}$
  (Proposition 3.2, Eq. (3.1); note line 338 writes superscript $S_n$ as shorthand for
  $S_{n + k}$ on $\pi \in S_{n + k}$):
  `Note_on_Rasala_polynomials_250915.tex`, lines 316--356
  (`arXiv:2509.13190v1`).
-/

public section

namespace Papers.arxiv_2509_13190

open Finset Polynomial

/-! ### Rasala / Cohen--Zemel polynomial for character degrees -/

/-- The Rasala / Cohen--Zemel rational polynomial in $\mathbb{Q}[X]$ for the character degrees of
row-prepended partitions $(n, \lambda) \vdash n + k$:
$\sum_{j = 0}^{\ell(\lambda)} (-1)^j f^{\lambda / (1^j)} \binom{X + k}{k - j}$. -/
noncomputable def cohenZemelDegreePoly {k : ℕ} (lam : k.Partition) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (lam.parts.card + 1),
    Polynomial.C ((-1 : ℚ) ^ j *
      (YoungDiagram.skewSpechtChar
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones j))
        (YoungDiagram.ofPartition lam) 1 : ℚ)) *
      Ring.choose (Polynomial.X + Polynomial.C (k : ℚ)) (k - j)

/-- Explicit sum formula for `cohenZemelDegreePoly`. -/
theorem cohenZemelDegreePoly_def {k : ℕ} (lam : k.Partition) :
    cohenZemelDegreePoly lam =
      ∑ j ∈ Finset.range (lam.parts.card + 1),
        Polynomial.C ((-1 : ℚ) ^ j *
          (YoungDiagram.skewSpechtChar
            (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones j))
            (YoungDiagram.ofPartition lam) 1 : ℚ)) *
          Ring.choose (Polynomial.X + Polynomial.C (k : ℚ)) (k - j) :=
  (rfl)

private lemma eval_choose_X_add_C (n k m : ℕ) :
    (Ring.choose (Polynomial.X + Polynomial.C (k : ℚ)) m).eval (n : ℚ) =
      ((n + k).choose m : ℚ) := by
  rw [← Polynomial.coe_evalRingHom, Ring.map_choose, Polynomial.coe_evalRingHom,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, ← Nat.cast_add,
    Ring.choose_natCast]

/-- Evaluating `cohenZemelDegreePoly lam` at any integer $n \ge \lambda_1$ yields the symmetric
group character degree $\chi^{(n, \lambda)}(1)$. -/
theorem eval_cohenZemelDegreePoly {k : ℕ} (lam : k.Partition) (n : ℕ)
    (hn : (YoungDiagram.ofPartition lam).rowLen 0 ≤ n) :
    (cohenZemelDegreePoly lam).eval (n : ℚ) =
      (TauCeti.spechtChar (prependPart n lam hn) 1 : ℚ) := by
  rw [cohenZemelDegreePoly_def, ← Polynomial.coe_evalRingHom, map_sum,
    cohen_zemel_spechtChar_one, Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, eval_choose_X_add_C]
  push_cast
  ring

/-- Evaluating `cohenZemelDegreePoly lam` at $n \ge \lambda_1$ recovers the number of standard
Young tableaux of shape $(n, \lambda)$. -/
theorem eval_cohenZemelDegreePoly_eq_standardCount {k : ℕ} (lam : k.Partition) (n : ℕ)
    (hn : (YoungDiagram.ofPartition lam).rowLen 0 ≤ n) :
    (cohenZemelDegreePoly lam).eval (n : ℚ) =
      (TauCeti.standardCount (YoungDiagram.ofPartition (prependPart n lam hn)) : ℚ) := by
  have hstd :
      (TauCeti.standardCount (YoungDiagram.ofPartition (prependPart n lam hn)) : ℤ) =
        TauCeti.spechtChar (prependPart n lam hn) 1 := by
    rw [cohen_zemel_standardCount, cohen_zemel_spechtChar_one]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [YoungDiagram.skewSpechtChar_one]
  rw [eval_cohenZemelDegreePoly lam n hn, ← hstd, Int.cast_natCast]

/-- For every fixed partition $\lambda \vdash k$, there exists a rational polynomial $P \in
\mathbb{Q}[X]$ agreeing with the character degree $\chi^{(n, \lambda)}(1)$ for all $n \ge
\lambda_1$. -/
theorem exists_poly_spechtChar_prependPart_one {k : ℕ} (lam : k.Partition) :
    ∃ P : Polynomial ℚ, ∀ (n : ℕ) (hn : (YoungDiagram.ofPartition lam).rowLen 0 ≤ n),
      (TauCeti.spechtChar (prependPart n lam hn) 1 : ℚ) = P.eval (n : ℚ) :=
  ⟨cohenZemelDegreePoly lam, fun n hn ↦ (eval_cohenZemelDegreePoly lam n hn).symm⟩

/-! ### Character expansion on uniform cycle types $r^{(n + k) / r}$ -/

private lemma prod_choose_partMultiplicity_uniformCyclePartition {r N m : ℕ}
    (hr : 0 < r) (hdivN : r ∣ N) (hm : r ∣ m) (hmN : m ≤ N) :
    (∏ i ∈ Finset.Icc 1 N,
      (TauCeti.partMultiplicity (uniformCyclePartition r N hr hdivN) i).choose
        (TauCeti.partMultiplicity (uniformCyclePartition r m hr hm) i)) =
      (N / r).choose (m / r) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [Nat.zero_div, Nat.choose_zero_right]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have h0 : TauCeti.partMultiplicity (uniformCyclePartition r 0 hr hm) i = 0 := by
      simp
    rw [h0, Nat.choose_zero_right]
  · have hrN : r ∈ Finset.Icc 1 N :=
      Finset.mem_Icc.mpr ⟨hr, (Nat.le_of_dvd hm_pos hm).trans hmN⟩
    refine (Finset.prod_eq_single r (fun i _ hir ↦ ?_)
      (fun hnot ↦ absurd hrN hnot)).trans ?_
    · rw [partMultiplicity_uniformCyclePartition_of_ne r N hr hdivN hir,
        partMultiplicity_uniformCyclePartition_of_ne r m hr hm hir, Nat.choose_zero_right]
    · rw [partMultiplicity_uniformCyclePartition_self, partMultiplicity_uniformCyclePartition_self]

private lemma cast_uniformCyclePartition_eq {r m₁ m₂ : ℕ} (hr : 0 < r) (hm₁ : r ∣ m₁)
    (hm₂ : r ∣ m₂) (heq : m₁ = m₂) :
    Equiv.cast (congrArg Nat.Partition heq) (uniformCyclePartition r m₁ hr hm₁) =
      uniformCyclePartition r m₂ hr hm₂ := by
  apply Nat.Partition.ext
  rw [TauCeti.parts_equivCast heq, parts_uniformCyclePartition, parts_uniformCyclePartition, heq]

private lemma outerIndProd_skew_indiscrete_uniformCycle {k n j r : ℕ} (lam : k.Partition)
    (hr : 0 < r) (hdiv : r ∣ n + k)
    (π : Equiv.Perm (Fin (n + k)))
    (hπ : π.partition.parts = (uniformCyclePartition r (n + k) hr hdiv).parts)
    (hdeg : n + k =
      ((YoungDiagram.ofPartition lam).card -
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones j)).card) + (n + j)) :
    (TauCeti.ClassFunction.outerIndProd
        (YoungDiagram.skewSpechtClassFunction ℤ
          (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones j))
          (YoungDiagram.ofPartition lam))
        (TauCeti.ClassFunction.map (Int.castRingHom ℤ)
          (FDRep.intClassFunction
            (TauCeti.spechtModule (R := ℚ) (Nat.Partition.indiscrete (n + j)))))).1
        ((finCongr hdeg).permCongr π) =
      if hkj : r ∣ k - j then
        (((n + k) / r).choose ((k - j) / r) : ℤ) *
          YoungDiagram.skewSpechtCharValue
            (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones j))
            (YoungDiagram.ofPartition lam)
            (Equiv.cast (congrArg Nat.Partition (by simp))
              (uniformCyclePartition r (k - j) hr hkj))
      else 0 := by
  let inner := YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones j)
  let outer := YoungDiagram.ofPartition lam
  let m := outer.card - inner.card
  let d := n + j
  have hm_eq : m = k - j := by simp [m, outer, inner]
  have hmd : m + d = n + k := hdeg.symm
  have hdiv_md : r ∣ m + d := hmd.symm ▸ hdiv
  let α : (m + d).Partition := uniformCyclePartition r (m + d) hr hdiv_md
  have hπ' : ((finCongr hdeg).permCongr π).partition.parts = α.parts := by
    have hperm : ((finCongr hdeg).permCongr π).partition.parts = π.partition.parts := by simp
    rw [hperm, hπ, parts_uniformCyclePartition, parts_uniformCyclePartition, hmd]
  rw [outerIndProd_apply_of_parts_eq _ _ hπ']
  by_cases hkj : r ∣ k - j
  · rw [dite_eq_left hkj]
    have hm : r ∣ m := hm_eq.symm ▸ hkj
    let β₀ : m.Partition := uniformCyclePartition r m hr hm
    have hβ₀_le : β₀.parts ≤ α.parts :=
      (parts_le_uniformCyclePartition_iff hr hdiv_md β₀).mpr ⟨Nat.le_add_right m d, hm, rfl⟩
    refine (Finset.sum_eq_single β₀ (fun β _ hne ↦ ?_)
      (fun hnot ↦ absurd (Finset.mem_univ β₀) hnot)).trans ?_
    · refine dite_eq_right fun hle ↦ hne ?_
      obtain ⟨_, hm', rfl⟩ := (parts_le_uniformCyclePartition_iff hr hdiv_md β).mp hle
      exact Nat.Partition.ext rfl
    · rw [dite_eq_left hβ₀_le, evalCyclePartition_indiscrete_int, mul_one,
        evalCyclePartition_skewSpechtClassFunction_int, ← Nat.cast_prod,
        prod_choose_partMultiplicity_uniformCyclePartition hr hdiv_md hm (Nat.le_add_right m d),
        hmd, cast_uniformCyclePartition_eq hr hkj hm hm_eq.symm]
      congr 2
      rw [hm_eq]
  · rw [dite_eq_right hkj]
    refine Finset.sum_eq_zero fun β _ ↦ dite_eq_right fun hle ↦ ?_
    obtain ⟨_, hm, _⟩ := (parts_le_uniformCyclePartition_iff hr hdiv_md β).mp hle
    exact hkj (hm_eq ▸ hm)

/-- Alternating binomial expansion of $\chi^{(n, \lambda)}$ on the uniform cycle-type partition
$r^{(n + k) / r} \vdash n + k$: for every partition $\lambda \vdash k$, $n \ge \lambda_1$, and
positive divisor $r \mid n + k$,
$\chi^{(n, \lambda)}(r^{(n + k) / r}) = \sum_{j = 0,\, r \mid k - j}^{\ell(\lambda)}
(-1)^j \binom{(n + k) / r}{(k - j) / r} \chi^{\lambda / (1^j)}(r^{(k - j) / r})$. -/
theorem spechtCharValue_prependPart_uniformCyclePartition {k : ℕ} (lam : k.Partition)
    (n : ℕ) (hn : (YoungDiagram.ofPartition lam).rowLen 0 ≤ n)
    (r : ℕ) (hr : 0 < r) (hdiv : r ∣ n + k) :
    TauCeti.spechtCharValue (prependPart n lam hn)
        (uniformCyclePartition r (n + k) hr hdiv) =
      ∑ j ∈ Finset.range (lam.parts.card + 1),
        if hkj : r ∣ k - j then
          (-1 : ℤ) ^ j * (((n + k) / r).choose ((k - j) / r) : ℤ) *
            YoungDiagram.skewSpechtCharValue
              (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones j))
              (YoungDiagram.ofPartition lam)
              (Equiv.cast (congrArg Nat.Partition (by simp))
                (uniformCyclePartition r (k - j) hr hkj))
        else 0 := by
  obtain ⟨π, hmk⟩ :=
    ConjClasses.mk_surjective
      (TauCeti.partitionEquivConjClasses (n + k) (uniformCyclePartition r (n + k) hr hdiv))
  have hπ : π.partition.parts = (uniformCyclePartition r (n + k) hr hdiv).parts := by
    rw [← TauCeti.parts_partitionEquivConjClasses_symm_mk (n + k) π, hmk, Equiv.symm_apply_apply]
  rw [TauCeti.spechtCharValue_eq_spechtChar _ _ hmk,
    spechtChar_prependPart_eq_sum_swap lam n hn π,
    ← Finset.sum_attach (Finset.range (lam.parts.card + 1))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [outerIndProd_skew_indiscrete_uniformCycle lam hr hdiv π hπ]
  split_ifs with hkj
  · ring
  · simp

/-- Pointwise form of the uniform-cycle character expansion: for any permutation $\pi \in S_{n + k}$
whose cycle partition has parts $r^{(n + k) / r}$, $\chi^{(n, \lambda)}(\pi)$ equals the alternating
binomial sum over $0 \le j \le \ell(\lambda)$ with $r \mid k - j$. -/
theorem spechtChar_prependPart_of_parts_eq_uniformCyclePartition {k : ℕ} (lam : k.Partition)
    (n : ℕ) (hn : (YoungDiagram.ofPartition lam).rowLen 0 ≤ n)
    (r : ℕ) (hr : 0 < r) (hdiv : r ∣ n + k)
    {π : Equiv.Perm (Fin (n + k))}
    (hπ : π.partition.parts = (uniformCyclePartition r (n + k) hr hdiv).parts) :
    TauCeti.spechtChar (prependPart n lam hn) π =
      ∑ j ∈ Finset.range (lam.parts.card + 1),
        if hkj : r ∣ k - j then
          (-1 : ℤ) ^ j * (((n + k) / r).choose ((k - j) / r) : ℤ) *
            YoungDiagram.skewSpechtCharValue
              (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones j))
              (YoungDiagram.ofPartition lam)
              (Equiv.cast (congrArg Nat.Partition (by simp))
                (uniformCyclePartition r (k - j) hr hkj))
        else 0 := by
  have hmk :
      ConjClasses.mk π =
        TauCeti.partitionEquivConjClasses (n + k) (uniformCyclePartition r (n + k) hr hdiv) := by
    apply (TauCeti.partitionEquivConjClasses (n + k)).symm.injective
    rw [Equiv.symm_apply_apply]
    exact Nat.Partition.ext ((TauCeti.parts_partitionEquivConjClasses_symm_mk (n + k) π).trans hπ)
  rw [← TauCeti.spechtCharValue_eq_spechtChar _ _ hmk,
    spechtCharValue_prependPart_uniformCyclePartition]

/-! ### Polynomiality in $n$ on uniform cycle types -/

/-- The rational polynomial in $\mathbb{Q}[X]$ interpolating the character values
$\chi^{(n, \lambda)}(r^{(n + k) / r})$ for $n \ge \lambda_1$ with $r \mid n + k$:
$\sum_{j = 0,\, r \mid k - j}^{\ell(\lambda)} (-1)^j
\chi^{\lambda / (1^j)}(r^{(k - j) / r}) \binom{(X + k) / r}{(k - j) / r}$. -/
noncomputable def uniformCycleCharPoly {k : ℕ} (lam : k.Partition) (r : ℕ) (hr : 0 < r) :
    Polynomial ℚ :=
  ∑ j ∈ Finset.range (lam.parts.card + 1),
    if hkj : r ∣ k - j then
      Polynomial.C ((-1 : ℚ) ^ j *
        (YoungDiagram.skewSpechtCharValue
          (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones j))
          (YoungDiagram.ofPartition lam)
          (Equiv.cast (congrArg Nat.Partition (by simp))
            (uniformCyclePartition r (k - j) hr hkj)) : ℚ)) *
        Ring.choose ((Polynomial.X + Polynomial.C (k : ℚ)) * Polynomial.C (r : ℚ)⁻¹)
          ((k - j) / r)
    else 0

/-- Explicit sum formula for `uniformCycleCharPoly`. -/
theorem uniformCycleCharPoly_def {k : ℕ} (lam : k.Partition) (r : ℕ) (hr : 0 < r) :
    uniformCycleCharPoly lam r hr =
      ∑ j ∈ Finset.range (lam.parts.card + 1),
        if hkj : r ∣ k - j then
          Polynomial.C ((-1 : ℚ) ^ j *
            (YoungDiagram.skewSpechtCharValue
              (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones j))
              (YoungDiagram.ofPartition lam)
              (Equiv.cast (congrArg Nat.Partition (by simp))
                (uniformCyclePartition r (k - j) hr hkj)) : ℚ)) *
            Ring.choose ((Polynomial.X + Polynomial.C (k : ℚ)) * Polynomial.C (r : ℚ)⁻¹)
              ((k - j) / r)
        else 0 :=
  (rfl)

private lemma eval_choose_div_poly {r : ℕ} (hr : 0 < r) {n k : ℕ} (hdiv : r ∣ n + k) (m : ℕ) :
    (Ring.choose ((Polynomial.X + Polynomial.C (k : ℚ)) * Polynomial.C (r : ℚ)⁻¹) m).eval
        (n : ℚ) = (((n + k) / r).choose m : ℚ) := by
  have hr_ne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hmul : ((n : ℚ) + (k : ℚ)) * (r : ℚ)⁻¹ = (((n + k) / r : ℕ) : ℚ) := by
    have hnat : ((n + k) / r) * r = n + k := Nat.div_mul_cancel hdiv
    have hq : (((n + k) / r : ℕ) : ℚ) * (r : ℚ) = (n : ℚ) + (k : ℚ) := by
      exact_mod_cast hnat
    rw [← hq, mul_assoc, mul_inv_cancel₀ hr_ne, mul_one]
  rw [← Polynomial.coe_evalRingHom, Ring.map_choose, Polynomial.coe_evalRingHom,
    Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_C, hmul, Ring.choose_natCast]

/-- Evaluating `uniformCycleCharPoly lam r hr` at any integer $n \ge \lambda_1$ with $r \mid n + k$
recovers $\chi^{(n, \lambda)}(r^{(n + k) / r})$. -/
theorem eval_uniformCycleCharPoly {k : ℕ} (lam : k.Partition) (r : ℕ) (hr : 0 < r)
    (n : ℕ) (hn : (YoungDiagram.ofPartition lam).rowLen 0 ≤ n) (hdiv : r ∣ n + k) :
    (uniformCycleCharPoly lam r hr).eval (n : ℚ) =
      (TauCeti.spechtCharValue (prependPart n lam hn)
        (uniformCyclePartition r (n + k) hr hdiv) : ℚ) := by
  rw [uniformCycleCharPoly_def, ← Polynomial.coe_evalRingHom, map_sum,
    spechtCharValue_prependPart_uniformCyclePartition, Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.coe_evalRingHom]
  split_ifs with hkj
  · rw [Polynomial.eval_mul, Polynomial.eval_C, eval_choose_div_poly hr hdiv]
    push_cast
    ring
  · simp

/-- For every fixed partition $\lambda \vdash k$ and integer $r > 0$, there exists a rational
polynomial $P \in \mathbb{Q}[X]$ such that $\chi^{(n, \lambda)}(r^{(n + k) / r}) = P(n)$ for all
$n \ge \lambda_1$ satisfying $r \mid n + k$. -/
theorem exists_poly_spechtCharValue_uniformCyclePartition {k : ℕ} (lam : k.Partition)
    {r : ℕ} (hr : 0 < r) :
    ∃ P : Polynomial ℚ, ∀ (n : ℕ) (hn : (YoungDiagram.ofPartition lam).rowLen 0 ≤ n)
      (hdiv : r ∣ n + k),
      (TauCeti.spechtCharValue (prependPart n lam hn)
        (uniformCyclePartition r (n + k) hr hdiv) : ℚ) = P.eval (n : ℚ) :=
  ⟨uniformCycleCharPoly lam r hr,
    fun n hn hdiv ↦ (eval_uniformCycleCharPoly lam r hr n hn hdiv).symm⟩

/-- Specializing `uniformCycleCharPoly` to $r = 1$ recovers `cohenZemelDegreePoly`. -/
theorem uniformCycleCharPoly_one {k : ℕ} (lam : k.Partition) :
    uniformCycleCharPoly lam 1 Nat.one_pos = cohenZemelDegreePoly lam := by
  rw [uniformCycleCharPoly_def, cohenZemelDegreePoly_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dite_eq_left (one_dvd (k - j)), Nat.div_one]
  have hcast :
      Equiv.cast (congrArg Nat.Partition (by simp))
          (uniformCyclePartition 1 (k - j) Nat.one_pos (one_dvd (k - j))) =
        TauCeti.Nat.Partition.ones
          ((YoungDiagram.ofPartition lam).card -
            (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones j)).card) := by
    apply Nat.Partition.ext
    rw [TauCeti.parts_equivCast (by simp), uniformCyclePartition_one]
    simp
  rw [hcast, YoungDiagram.skewSpechtCharValue_ones]
  simp

/-! ### Non-vacuity witness at $r = 2$, $\lambda = (1, 1) \vdash 2$, and $n = 2$ -/

private lemma ofPartition_ones_zero_eq_bot :
    YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 0) = ⊥ := by
  apply eq_bot_iff.mpr (YoungDiagram.le_of_forall_rowLen_le fun i ↦ ?_)
  rw [rowLen_ofPartition_ones]
  simp

private lemma skewSpechtCharValue_self (μ : YoungDiagram) (ρ : (μ.card - μ.card).Partition) :
    YoungDiagram.skewSpechtCharValue μ μ ρ = 1 := by
  obtain ⟨σ, hmk⟩ :=
    ConjClasses.mk_surjective (TauCeti.partitionEquivConjClasses (μ.card - μ.card) ρ)
  have hσ : σ.partition.parts = ρ.parts := by
    rw [← TauCeti.parts_partitionEquivConjClasses_symm_mk (μ.card - μ.card) σ, hmk,
      Equiv.symm_apply_apply]
  rw [YoungDiagram.skewSpechtCharValue_eq_skewSpechtChar ρ hσ, YoungDiagram.skewSpechtChar_self]

private lemma skewSpechtCharValue_of_inner_eq_bot_aux {k m : ℕ} {inner : YoungDiagram}
    (hinner : inner = ⊥) (hm : k = m) (lam ρ : k.Partition) :
    ∑ ν : m.Partition,
        (Nat.card (TauCeti.LRTableau inner (YoungDiagram.ofPartition lam)
          (YoungDiagram.ofPartition ν)) : ℤ) *
          TauCeti.spechtCharValue ν (Equiv.cast (congrArg Nat.Partition hm) ρ) =
      TauCeti.spechtCharValue lam ρ := by
  subst hinner hm
  simp only [Equiv.cast_refl, Equiv.refl_apply, TauCeti.natCard_lrTableau_bot_left,
    YoungDiagram.ofPartition_injective.eq_iff]
  rw [Finset.sum_eq_single lam]
  · simp
  · intro ν _ hν
    simp [Ne.symm hν]
  · intro hnot
    exact absurd (Finset.mem_univ lam) hnot

private lemma skewSpechtCharValue_ones_zero_ones_two :
    YoungDiagram.skewSpechtCharValue
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 0))
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 2))
        (Equiv.cast (congrArg Nat.Partition (by simp))
          (uniformCyclePartition 2 (2 - 0) (by decide) (by decide))) = -1 := by
  rw [YoungDiagram.skewSpechtCharValue_eq_sum,
    skewSpechtCharValue_of_inner_eq_bot_aux ofPartition_ones_zero_eq_bot (by simp),
    TauCeti.spechtCharValue_ones]
  have hcard : (uniformCyclePartition 2 (2 - 0) (by decide) (by decide)).parts.card = 1 := by
    simp
  rw [hcard]
  decide

/-- Concrete verification at $r = 2$, $\lambda = (1, 1) \vdash 2$, and $n = 2$: the row-prepended
hook partition $(2, 1, 1) \vdash 4$ evaluated on the uniform cycle type $2^2 = (2, 2) \vdash 4$ has
character value $-1$, and `uniformCycleCharPoly ((1, 1)) 2` evaluates to $-1$ at $X = 2$. -/
theorem uniformCycleChar_ones_two_two :
    let lam := TauCeti.Nat.Partition.ones 2
    have hn : (YoungDiagram.ofPartition lam).rowLen 0 ≤ 2 := by
      rw [rowLen_ofPartition_ones]
      decide
    TauCeti.spechtCharValue (prependPart 2 lam hn)
        (uniformCyclePartition 2 (2 + 2) (by decide) (by decide)) = -1 ∧
      (uniformCycleCharPoly lam 2 (by decide)).eval 2 = -1 := by
  intro lam hn
  have hval :
      TauCeti.spechtCharValue (prependPart 2 lam hn)
          (uniformCyclePartition 2 (2 + 2) (by decide) (by decide)) = -1 := by
    have hparts : lam.parts.card = 2 := by simp [lam]
    rw [spechtCharValue_prependPart_uniformCyclePartition lam 2 hn 2 (by decide) (by decide),
      hparts]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hdvd0 : (2 : ℕ) ∣ 2 - 0 := by decide
    have hdvd1 : ¬ ((2 : ℕ) ∣ 2 - 1) := by decide
    have hdvd2 : (2 : ℕ) ∣ 2 - 2 := by decide
    rw [dite_eq_left hdvd0, dite_eq_right hdvd1, dite_eq_left hdvd2,
      skewSpechtCharValue_ones_zero_ones_two, skewSpechtCharValue_self]
    decide
  refine ⟨hval, ?_⟩
  have heval := eval_uniformCycleCharPoly lam 2 (by decide) 2 hn (by decide)
  rw [hval] at heval
  simpa using heval

end Papers.arxiv_2509_13190
