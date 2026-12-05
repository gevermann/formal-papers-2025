module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li, Zhenlu Wang, "Interpolated
   multiple $t$-values of general level with fixed weight, depth and height", arXiv:2504.14599,
   https://arxiv.org/abs/2504.14599. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Papers.arxiv_2504_14599.Indices

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic

/-!
# Multiple $t$-Values, Interpolated Multiple $t$-Values, and Generating Functions

This module defines level-$N$ multiple $t$-values $t_{N,a}(\mathbf{k})$, multiple $t$-star values
$t_{N,a}^\star(\mathbf{k})$, interpolated multiple $t$-values $t_{N,a}^r(\mathbf{k})$, level-$N$
multiple $t$-polylogarithms $\mathcal{L}_{N,a}(\mathbf{k}; z)$ and
$\mathcal{L}_{N,a}^r(\mathbf{k}; z)$, fixed-weight-depth-height sums $X_0^r(k, n, s)$,
$X^r(k, n, s; z)$, $X_0^r(k, n, s; z)$, and the generating functions $\Phi^r(u, v, w; z)$ and
$\Phi_0^r(u, v, w; z)$, following Zhonghua Li and Zhenlu Wang (`arXiv:2504.14599`, Sections 1–2).

## Main declarations

* `multipleTValue`, `multipleTStarValue`, `classicalMultipleT`, `classicalMultipleTStar`:
  level-$N$ multiple $t$-values, multiple $t$-star values, and Hoffman's odd variants.
* `multipleTValue_one_one`, `multipleTStarValue_one_one`, `multipleTValue_self`,
  `multipleTStarValue_self`, `multipleTValue_two_mul`,
  `classicalMultipleT_singleton_eq_mul_zeta`, `classicalMultipleT_two`: exact bridges to
  `MultipleZeta.multipleZeta`, `MultipleZeta.multipleZetaStar`, and $t(2) = \pi^2 / 8$.
* `interpolatedMultipleTValue`, `interpolatedMultipleTValue_zero`: interpolated multiple $t$-values
  over any commutative $\mathbb{R}$-algebra and specialization at $r = 0$.
* `multipleTLog`, `interpolatedMultipleTLog`: level-$N$ multiple $t$-polylogarithms.
* `sumInterpolatedT₀`, `sumInterpolatedTLog`, `sumInterpolatedTLog₀`, `genRadius`, `genFunc`,
  `genFunc₀`: fixed-weight-depth-height sums and generating functions.

## Source correspondence

Corresponds to `main.tex` (arXiv:2504.14599), Section 1
(lines 154–172) and Section 2 (lines 192–264).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_14599

open Finset

private lemma sum_fin_getElem (k : List ℕ) : (∑ i : Fin k.length, k[i]) = k.sum := by
  induction k with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons]
    change (∑ i : Fin (l.length + 1), (a :: l)[i]) = a + l.sum
    rw [Fin.sum_univ_succ]
    simp

/-! ### 1. Multiple $t$-Values and Bridges to `MultipleZeta` -/

/-- The multiple $t$-value of level $N$ and congruence class $a$:
$$t_{N,a}(k_1, \dots, k_n) = \sum_{\substack{m_1 > \cdots > m_n > 0 \\ m_i \equiv a \pmod N}}
  \frac{1}{m_1^{k_1} \cdots m_n^{k_n}}.$$ -/
noncomputable def multipleTValue (N a : ℕ) (k : List ℕ) : ℝ :=
  ∑' m : {m : Fin k.length → ℕ // StrictAnti m ∧ ∀ i, 0 < m i ∧ m i ≡ a [MOD N]},
    ∏ i : Fin k.length, 1 / ((m.1 i : ℝ) ^ k[i])

/-- Definitional expansion of `multipleTValue`. -/
theorem multipleTValue_def (N a : ℕ) (k : List ℕ) :
    multipleTValue N a k =
      ∑' m : {m : Fin k.length → ℕ // StrictAnti m ∧ ∀ i, 0 < m i ∧ m i ≡ a [MOD N]},
        ∏ i : Fin k.length, 1 / ((m.1 i : ℝ) ^ k[i]) := by rfl

/-- The multiple $t$-star value of level $N$ and congruence class $a$:
$$t_{N,a}^\star(k_1, \dots, k_n) =
  \sum_{\substack{m_1 \ge \cdots \ge m_n > 0 \\ m_i \equiv a \pmod N}}
  \frac{1}{m_1^{k_1} \cdots m_n^{k_n}}.$$ -/
noncomputable def multipleTStarValue (N a : ℕ) (k : List ℕ) : ℝ :=
  ∑' m : {m : Fin k.length → ℕ // Antitone m ∧ ∀ i, 0 < m i ∧ m i ≡ a [MOD N]},
    ∏ i : Fin k.length, 1 / ((m.1 i : ℝ) ^ k[i])

/-- Definitional expansion of `multipleTStarValue`. -/
theorem multipleTStarValue_def (N a : ℕ) (k : List ℕ) :
    multipleTStarValue N a k =
      ∑' m : {m : Fin k.length → ℕ // Antitone m ∧ ∀ i, 0 < m i ∧ m i ≡ a [MOD N]},
        ∏ i : Fin k.length, 1 / ((m.1 i : ℝ) ^ k[i]) := by rfl

/-- Classical multiple $t$-value $t(\mathbf{k}) = t_{2,1}(\mathbf{k})$ (Hoffman). -/
noncomputable def classicalMultipleT (k : List ℕ) : ℝ := multipleTValue 2 1 k

/-- Definitional expansion of `classicalMultipleT`. -/
theorem classicalMultipleT_def (k : List ℕ) :
    classicalMultipleT k = multipleTValue 2 1 k := by rfl

/-- Classical multiple $t$-star value $t^\star(\mathbf{k}) = t_{2,1}^\star(\mathbf{k})$
(Hoffman). -/
noncomputable def classicalMultipleTStar (k : List ℕ) : ℝ := multipleTStarValue 2 1 k

/-- Definitional expansion of `classicalMultipleTStar`. -/
theorem classicalMultipleTStar_def (k : List ℕ) :
    classicalMultipleTStar k = multipleTStarValue 2 1 k := by rfl

/-- Empty-index convention $t_{N,a}(\varnothing) = 1$. -/
@[simp] theorem multipleTValue_nil (N a : ℕ) : multipleTValue N a [] = 1 := by
  rw [multipleTValue_def]
  have huniq : Unique
      {m : Fin 0 → ℕ // StrictAnti m ∧ ∀ i, 0 < m i ∧ m i ≡ a [MOD N]} :=
    { default := ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
      uniq := fun x ↦ Subtype.ext (funext fun i ↦ i.elim0) }
  simp

/-- Empty-index convention $t_{N,a}^\star(\varnothing) = 1$. -/
@[simp] theorem multipleTStarValue_nil (N a : ℕ) : multipleTStarValue N a [] = 1 := by
  rw [multipleTStarValue_def]
  have huniq : Unique
      {m : Fin 0 → ℕ // Antitone m ∧ ∀ i, 0 < m i ∧ m i ≡ a [MOD N]} :=
    { default := ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
      uniq := fun x ↦ Subtype.ext (funext fun i ↦ i.elim0) }
  simp

/-- Shift reindexing of `multipleTValue` over strictly antitone tuples in `ℕ` for
$1 \le a \le N$. -/
theorem multipleTValue_eq_tsum_shift {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) (k : List ℕ) :
    multipleTValue N a k =
      ∑' q : {q : Fin k.length → ℕ // StrictAnti q},
        ∏ i : Fin k.length, 1 / (((q.1 i * N + a : ℕ) : ℝ) ^ k[i]) := by
  rw [multipleTValue_def,
    ← Equiv.tsum_eq (strictAntiModEquiv ha1 haN k.length)
      (fun m ↦ ∏ i : Fin k.length, 1 / ((m.1 i : ℝ) ^ k[i]))]
  simp only [strictAntiModEquiv_apply]

/-- Shift reindexing of `multipleTStarValue` over antitone tuples in `ℕ` for $1 \le a \le N$. -/
theorem multipleTStarValue_eq_tsum_shift {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) (k : List ℕ) :
    multipleTStarValue N a k =
      ∑' q : {q : Fin k.length → ℕ // Antitone q},
        ∏ i : Fin k.length, 1 / (((q.1 i * N + a : ℕ) : ℝ) ^ k[i]) := by
  rw [multipleTStarValue_def,
    ← Equiv.tsum_eq (antitoneModEquiv ha1 haN k.length)
      (fun m ↦ ∏ i : Fin k.length, 1 / ((m.1 i : ℝ) ^ k[i]))]
  simp only [antitoneModEquiv_apply]

/-- Depth-$1$ evaluation $t_{N,a}(s) = \sum_{q=0}^\infty (qN + a)^{-s}$ for $1 \le a \le N$. -/
theorem multipleTValue_singleton {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) (s : ℕ) :
    multipleTValue N a [s] = ∑' q : ℕ, 1 / (((q * N + a : ℕ) : ℝ) ^ s) := by
  rw [multipleTValue_eq_tsum_shift ha1 haN [s]]
  let f : {q : Fin 1 → ℕ // StrictAnti q} → ℝ :=
    fun q ↦ ∏ i : Fin 1, 1 / (((q.1 i * N + a : ℕ) : ℝ) ^ ([s] : List ℕ)[i])
  change ∑' q, f q = _
  rw [← Equiv.tsum_eq MultipleZeta.strictAntiFinOneEquiv.symm f]
  refine tsum_congr fun q ↦ ?_
  simp [f, MultipleZeta.strictAntiFinOneEquiv_symm_apply]

/-- Depth-$1$ star evaluation $t_{N,a}^\star(s) = t_{N,a}(s)$ for $1 \le a \le N$. -/
theorem multipleTStarValue_singleton {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) (s : ℕ) :
    multipleTStarValue N a [s] = multipleTValue N a [s] := by
  rw [multipleTStarValue_eq_tsum_shift ha1 haN [s], multipleTValue_singleton ha1 haN s]
  let f : {q : Fin 1 → ℕ // Antitone q} → ℝ :=
    fun q ↦ ∏ i : Fin 1, 1 / (((q.1 i * N + a : ℕ) : ℝ) ^ ([s] : List ℕ)[i])
  change ∑' q, f q = _
  rw [← Equiv.tsum_eq MultipleZeta.antitoneFinOneEquiv.symm f]
  refine tsum_congr fun q ↦ ?_
  simp [f, MultipleZeta.antitoneFinOneEquiv_symm_apply]

/-- Every multiple $t$-value is nonnegative. -/
theorem multipleTValue_nonneg (N a : ℕ) (k : List ℕ) : 0 ≤ multipleTValue N a k := by
  rw [multipleTValue_def]
  exact tsum_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity

/-- Every multiple $t$-star value is nonnegative. -/
theorem multipleTStarValue_nonneg (N a : ℕ) (k : List ℕ) : 0 ≤ multipleTStarValue N a k := by
  rw [multipleTStarValue_def]
  exact tsum_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity

/-- Level-$(1, 1)$ multiple $t$-values agree with canonical multiple zeta values:
$t_{1,1}(\mathbf{k}) = \zeta(\mathbf{k})$. -/
theorem multipleTValue_one_one (k : List ℕ) :
    multipleTValue 1 1 k = MultipleZeta.multipleZeta k := by
  rw [multipleTValue_eq_tsum_shift le_rfl le_rfl k, MultipleZeta.multipleZeta_def]
  refine tsum_congr fun q ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  simp

/-- Level-$(1, 1)$ multiple $t$-star values agree with canonical multiple zeta-star values:
$t_{1,1}^\star(\mathbf{k}) = \zeta^\star(\mathbf{k})$. -/
theorem multipleTStarValue_one_one (k : List ℕ) :
    multipleTStarValue 1 1 k = MultipleZeta.multipleZetaStar k := by
  rw [multipleTStarValue_eq_tsum_shift le_rfl le_rfl k, MultipleZeta.multipleZetaStar_def]
  refine tsum_congr fun q ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  simp

/-- Diagonal-level scaling $t_{N,N}(\mathbf{k}) = N^{-\mathrm{wt}(\mathbf{k})} \zeta(\mathbf{k})$
for $N \ge 1$. -/
theorem multipleTValue_self {N : ℕ} (hN : 1 ≤ N) (k : List ℕ) :
    multipleTValue N N k = (N : ℝ) ^ (-(indexWeight k : ℤ)) * MultipleZeta.multipleZeta k := by
  rw [multipleTValue_eq_tsum_shift hN le_rfl k, MultipleZeta.multipleZeta_def, ← tsum_mul_left]
  refine tsum_congr fun q ↦ ?_
  have hsum : (∑ i : Fin k.length, k[i]) = indexWeight k := by
    rw [indexWeight_def]; exact sum_fin_getElem k
  have hprod : ∏ i : Fin k.length, (1 / ((N : ℝ) ^ k[i])) = (N : ℝ) ^ (-(indexWeight k : ℤ)) := by
    rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow_eq_pow_sum, hsum,
      zpow_neg, zpow_natCast, one_div]
  rw [← hprod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hcast : ((q.1 i * N + N : ℕ) : ℝ) = (N : ℝ) * (q.1 i + 1 : ℝ) := by push_cast; ring
  rw [hcast, mul_pow]; ring

/-- Diagonal-level star scaling
$t_{N,N}^\star(\mathbf{k}) = N^{-\mathrm{wt}(\mathbf{k})} \zeta^\star(\mathbf{k})$ for $N \ge 1$. -/
theorem multipleTStarValue_self {N : ℕ} (hN : 1 ≤ N) (k : List ℕ) :
    multipleTStarValue N N k =
      (N : ℝ) ^ (-(indexWeight k : ℤ)) * MultipleZeta.multipleZetaStar k := by
  rw [multipleTStarValue_eq_tsum_shift hN le_rfl k, MultipleZeta.multipleZetaStar_def,
    ← tsum_mul_left]
  refine tsum_congr fun q ↦ ?_
  have hsum : (∑ i : Fin k.length, k[i]) = indexWeight k := by
    rw [indexWeight_def]; exact sum_fin_getElem k
  have hprod : ∏ i : Fin k.length, (1 / ((N : ℝ) ^ k[i])) = (N : ℝ) ^ (-(indexWeight k : ℤ)) := by
    rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow_eq_pow_sum, hsum,
      zpow_neg, zpow_natCast, one_div]
  rw [← hprod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hcast : ((q.1 i * N + N : ℕ) : ℝ) = (N : ℝ) * (q.1 i + 1 : ℝ) := by push_cast; ring
  rw [hcast, mul_pow]; ring

/-- Scaling of $t_{2a, a}$ relative to classical $t = t_{2, 1}$:
$t_{2a, a}(\mathbf{k}) = a^{-\mathrm{wt}(\mathbf{k})} t(\mathbf{k})$ for $a \ge 1$. -/
theorem multipleTValue_two_mul {a : ℕ} (ha : 1 ≤ a) (k : List ℕ) :
    multipleTValue (2 * a) a k = (a : ℝ) ^ (-(indexWeight k : ℤ)) * classicalMultipleT k := by
  rw [classicalMultipleT_def, multipleTValue_eq_tsum_shift ha (by omega) k,
    multipleTValue_eq_tsum_shift le_rfl (by omega) k, ← tsum_mul_left]
  refine tsum_congr fun q ↦ ?_
  have hsum : (∑ i : Fin k.length, k[i]) = indexWeight k := by
    rw [indexWeight_def]; exact sum_fin_getElem k
  have hprod : ∏ i : Fin k.length, (1 / ((a : ℝ) ^ k[i])) = (a : ℝ) ^ (-(indexWeight k : ℤ)) := by
    rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow_eq_pow_sum, hsum,
      zpow_neg, zpow_natCast, one_div]
  rw [← hprod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hcast : ((q.1 i * (2 * a) + a : ℕ) : ℝ) = (a : ℝ) * ((q.1 i * 2 + 1 : ℕ) : ℝ) := by
    push_cast; ring
  rw [hcast, mul_pow]; ring

/-- Depth-$1$ relation $t(n) = (1 - 2^{-n}) \zeta(n)$ for $n \ge 2$. -/
theorem classicalMultipleT_singleton_eq_mul_zeta {n : ℕ} (hn : 2 ≤ n) :
    classicalMultipleT [n] = (1 - (2 : ℝ) ^ (-(n : ℤ))) * MultipleZeta.multipleZeta [n] := by
  rw [classicalMultipleT_def, multipleTValue_singleton le_rfl (by omega) n,
    MultipleZeta.multipleZeta_singleton]
  let f : ℕ → ℝ := fun m ↦ 1 / ((m + 1 : ℝ) ^ n)
  have hsum : Summable f := by
    simpa [f, one_div] using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by omega : 1 < n))
  have hsum_even : Summable (fun q : ℕ ↦ f (2 * q)) :=
    hsum.comp_injective (fun _ _ h ↦ by omega)
  have hsum_odd : Summable (fun q : ℕ ↦ f (2 * q + 1)) :=
    hsum.comp_injective (fun _ _ h ↦ by omega)
  have hsplit : (∑' q : ℕ, f (2 * q)) + (∑' q : ℕ, f (2 * q + 1)) = ∑' m : ℕ, f m :=
    tsum_even_add_odd hsum_even hsum_odd
  have heven : ∑' q : ℕ, 1 / (((q * 2 + 1 : ℕ) : ℝ) ^ n) = ∑' q : ℕ, f (2 * q) :=
    tsum_congr fun q ↦ by
      have h : ((q * 2 + 1 : ℕ) : ℝ) = ((2 * q : ℕ) : ℝ) + 1 := by push_cast; ring
      simp only [f, h]
  have hodd : (∑' q : ℕ, f (2 * q + 1)) = (2 : ℝ) ^ (-(n : ℤ)) * ∑' m : ℕ, f m := by
    rw [← tsum_mul_left]
    refine tsum_congr fun q ↦ ?_
    have hcast : ((2 * q + 1 : ℕ) : ℝ) + 1 = 2 * ((q : ℝ) + 1) := by push_cast; ring
    simp only [f, hcast, mul_pow, zpow_neg, zpow_natCast]
    ring
  change (∑' q : ℕ, 1 / (((q * 2 + 1 : ℕ) : ℝ) ^ n)) = (1 - (2 : ℝ) ^ (-(n : ℤ))) * ∑' m : ℕ, f m
  rw [heven]
  linarith [hsplit, hodd]

/-- Complex depth-$1$ relation $(t(n) : \mathbb{C}) = (1 - 2^{-n}) \zeta(n)$ for $n \ge 2$. -/
theorem ofReal_classicalMultipleT_singleton {n : ℕ} (hn : 2 ≤ n) :
    (classicalMultipleT [n] : ℂ) = (1 - (2 : ℂ) ^ (-(n : ℤ))) * riemannZeta (n : ℂ) := by
  rw [classicalMultipleT_singleton_eq_mul_zeta hn]
  push_cast
  rw [MultipleZeta.multipleZeta_singleton_eq_riemannZeta hn]

/-- Exact evaluation $t(2) = \pi^2 / 8$. -/
theorem classicalMultipleT_two : classicalMultipleT [2] = Real.pi ^ 2 / 8 := by
  have hc : (classicalMultipleT [2] : ℂ) = ((Real.pi ^ 2 / 8 : ℝ) : ℂ) := by
    rw [ofReal_classicalMultipleT_singleton le_rfl]
    simp only [Nat.cast_ofNat, riemannZeta_two]
    push_cast
    norm_num
    ring
  exact Complex.ofReal_injective hc

/-! ### 2. Interpolated Multiple $t$-Values and Level-$N$ Polylogarithms -/

/-- The interpolated multiple $t$-value of level $N$,
$$t_{N,a}^r(k_1, \dots, k_n) = \sum_{\mathbf{p}} r^{n - \mathrm{dep}(\mathbf{p})}
  t_{N,a}(\mathbf{p}),$$
polymorphic over any commutative $\mathbb{R}$-algebra `R` (e.g. `ℝ`, `ℂ`, or `Polynomial ℝ`). -/
noncomputable def interpolatedMultipleTValue (N a : ℕ) {R : Type*} [CommSemiring R] [Algebra ℝ R]
    (r : R) (k : List ℕ) : R :=
  ((mergeChoices k).map fun p ↦
    r ^ (k.length - p.length) * algebraMap ℝ R (multipleTValue N a p)).sum

/-- Definitional expansion of `interpolatedMultipleTValue`. -/
theorem interpolatedMultipleTValue_def (N a : ℕ) {R : Type*} [CommSemiring R] [Algebra ℝ R]
    (r : R) (k : List ℕ) :
    interpolatedMultipleTValue N a r k =
      ((mergeChoices k).map fun p ↦
        r ^ (k.length - p.length) * algebraMap ℝ R (multipleTValue N a p)).sum := by rfl

@[simp] theorem interpolatedMultipleTValue_nil (N a : ℕ) {R : Type*} [CommSemiring R]
    [Algebra ℝ R] (r : R) : interpolatedMultipleTValue N a r [] = 1 := by
  simp [interpolatedMultipleTValue_def]

@[simp] theorem interpolatedMultipleTValue_singleton (N a : ℕ) {R : Type*} [CommSemiring R]
    [Algebra ℝ R] (r : R) (s : ℕ) :
    interpolatedMultipleTValue N a r [s] = algebraMap ℝ R (multipleTValue N a [s]) := by
  simp [interpolatedMultipleTValue_def]

/-- Commutation of $\mathbb{R}$-algebra homomorphisms with `interpolatedMultipleTValue`. -/
theorem map_interpolatedMultipleTValue {R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra ℝ R] [Algebra ℝ S] (f : R →ₐ[ℝ] S) (N a : ℕ) (r : R) (k : List ℕ) :
    f (interpolatedMultipleTValue N a r k) = interpolatedMultipleTValue N a (f r) k := by
  simp only [interpolatedMultipleTValue_def, map_list_sum, List.map_map]
  congr 1; apply List.map_congr_left
  intro p _; simp

/-- Cast compatibility `((t_{N,a}^r(k) : ℝ) : ℂ) = t_{N,a}^{(r : ℂ)}(k)` for real `r`. -/
@[simp] theorem ofReal_interpolatedMultipleTValue (N a : ℕ) (r : ℝ) (k : List ℕ) :
    ((interpolatedMultipleTValue N a r k : ℝ) : ℂ) = interpolatedMultipleTValue N a (r : ℂ) k := by
  simpa only [Algebra.ofId_apply, Complex.coe_algebraMap] using
    map_interpolatedMultipleTValue (Algebra.ofId ℝ ℂ) N a r k

/-- Specialization at $r = 0$: $t_{N,a}^0(\mathbf{k}) = t_{N,a}(\mathbf{k})$. -/
theorem interpolatedMultipleTValue_zero (N a : ℕ) {R : Type*} [CommSemiring R] [Algebra ℝ R]
    (k : List ℕ) :
    interpolatedMultipleTValue N a (0 : R) k = algebraMap ℝ R (multipleTValue N a k) := by
  rcases exists_tail_mergeChoices k with ⟨tail, hmc, hlt⟩
  rw [interpolatedMultipleTValue_def, hmc, List.map_cons, List.sum_cons]
  have htail : (tail.map fun p ↦
      (0 : R) ^ (k.length - p.length) * algebraMap ℝ R (multipleTValue N a p)).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨p, hp, rfl⟩
    have hpos : k.length - p.length ≠ 0 := by have := hlt p hp; omega
    rw [zero_pow hpos, zero_mul]
  rw [htail, add_zero, Nat.sub_self, pow_zero, one_mul]

/-- Scaling of $t_{2a, a}^r$ relative to $t_{2, 1}^r$:
$t_{2a, a}^r(\mathbf{k}) = a^{-\mathrm{wt}(\mathbf{k})} t_{2, 1}^r(\mathbf{k})$ for $a \ge 1$. -/
theorem interpolatedMultipleTValue_two_mul {a : ℕ} (ha : 1 ≤ a) {R : Type*} [CommSemiring R]
    [Algebra ℝ R] (r : R) (k : List ℕ) :
    interpolatedMultipleTValue (2 * a) a r k =
      algebraMap ℝ R ((a : ℝ) ^ (-(indexWeight k : ℤ))) *
        interpolatedMultipleTValue 2 1 r k := by
  simp only [interpolatedMultipleTValue_def]
  rw [← List.sum_map_mul_left]
  congr 1; apply List.map_congr_left
  intro p hp
  have hwt : indexWeight p = indexWeight k := by
    rw [indexWeight_def, indexWeight_def]; exact sum_eq_of_mem_mergeChoices hp
  rw [multipleTValue_two_mul ha p, classicalMultipleT_def, hwt, map_mul]
  ring

/-- The level-$N$ multiple $t$-polylogarithm $\mathcal{L}_{N,a}(\mathbf{k}; z)$. -/
noncomputable def multipleTLog (N a : ℕ) (k : List ℕ) (z : ℂ) : ℂ :=
  match k with
  | [] => 1
  | k₁ :: rest =>
    ∑' m : {m : Fin (k₁ :: rest).length → ℕ //
        StrictAnti m ∧ ∀ i, 0 < m i ∧ m i ≡ a [MOD N]},
      z ^ m.1 0 / ∏ i : Fin (k₁ :: rest).length, ((m.1 i : ℂ) ^ (k₁ :: rest)[i])

/-- Definitional expansion of `multipleTLog` on the empty index. -/
@[simp] theorem multipleTLog_nil (N a : ℕ) (z : ℂ) : multipleTLog N a [] z = 1 := by rfl

/-- Definitional expansion of `multipleTLog` on a nonempty index. -/
theorem multipleTLog_cons (N a : ℕ) (k₁ : ℕ) (rest : List ℕ) (z : ℂ) :
    multipleTLog N a (k₁ :: rest) z =
      ∑' m : {m : Fin (k₁ :: rest).length → ℕ //
          StrictAnti m ∧ ∀ i, 0 < m i ∧ m i ≡ a [MOD N]},
        z ^ m.1 0 / ∏ i : Fin (k₁ :: rest).length, ((m.1 i : ℂ) ^ (k₁ :: rest)[i]) := by rfl

/-- Origin vanishing $\mathcal{L}_{N,a}(\mathbf{k}; 0) = 0$ for nonempty indices. -/
@[simp] theorem multipleTLog_cons_zero (N a : ℕ) (k₁ : ℕ) (rest : List ℕ) :
    multipleTLog N a (k₁ :: rest) 0 = 0 := by
  rw [multipleTLog_cons]
  have hzero : (fun m : {m : Fin (k₁ :: rest).length → ℕ //
      StrictAnti m ∧ ∀ i, 0 < m i ∧ m i ≡ a [MOD N]} ↦
      (0 : ℂ) ^ m.1 0 / ∏ i : Fin (k₁ :: rest).length, ((m.1 i : ℂ) ^ (k₁ :: rest)[i])) =
      fun _ ↦ 0 := by
    funext m
    have hpos : m.1 0 ≠ 0 := Nat.ne_of_gt (m.2.2 0).1
    rw [zero_pow hpos, zero_div]
  rw [hzero, tsum_zero]

/-- The interpolated level-$N$ multiple $t$-polylogarithm
$\mathcal{L}_{N,a}^r(\mathbf{k}; z) = \sum_{\mathbf{p}} r^{n-\mathrm{dep}(\mathbf{p})}
\mathcal{L}_{N,a}(\mathbf{p}; z)$. -/
noncomputable def interpolatedMultipleTLog (N a : ℕ) (r : ℂ) (k : List ℕ) (z : ℂ) : ℂ :=
  ((mergeChoices k).map fun p ↦ r ^ (k.length - p.length) * multipleTLog N a p z).sum

/-- Definitional expansion of `interpolatedMultipleTLog`. -/
theorem interpolatedMultipleTLog_def (N a : ℕ) (r : ℂ) (k : List ℕ) (z : ℂ) :
    interpolatedMultipleTLog N a r k z =
      ((mergeChoices k).map fun p ↦ r ^ (k.length - p.length) * multipleTLog N a p z).sum := by
  rfl

@[simp] theorem interpolatedMultipleTLog_nil (N a : ℕ) (r z : ℂ) :
    interpolatedMultipleTLog N a r [] z = 1 := by
  simp [interpolatedMultipleTLog_def]

@[simp] theorem interpolatedMultipleTLog_singleton (N a : ℕ) (r : ℂ) (s : ℕ) (z : ℂ) :
    interpolatedMultipleTLog N a r [s] z = multipleTLog N a [s] z := by
  simp [interpolatedMultipleTLog_def]

@[simp] theorem interpolatedMultipleTLog_cons_zero (N a : ℕ) (r : ℂ) (k₁ : ℕ) (rest : List ℕ) :
    interpolatedMultipleTLog N a r (k₁ :: rest) 0 = 0 := by
  rw [interpolatedMultipleTLog_def]
  apply List.sum_eq_zero
  intro x hx
  rw [List.mem_map] at hx
  rcases hx with ⟨p, hp, rfl⟩
  have hne := ne_nil_of_mem_mergeChoices (List.cons_ne_nil k₁ rest) hp
  cases p with
  | nil => exact (hne rfl).elim
  | cons p₁ ps => simp

/-! ### 3. Fixed-Weight-Depth-Height Sums and Generating Functions -/

/-- Sum of interpolated multiple $t$-values with fixed weight `k`, depth `n`, and height `s`:
$X_0^r(k, n, s) = \sum_{\mathbf{k} \in I_0(k, n, s)} t_{N,a}^r(\mathbf{k})$. -/
noncomputable def sumInterpolatedT₀ (N a : ℕ) {R : Type*} [CommSemiring R] [Algebra ℝ R]
    (r : R) (k n s : ℕ) : R :=
  ∑ idx ∈ admissibleIndexSet k n s, interpolatedMultipleTValue N a r idx

/-- Definitional expansion of `sumInterpolatedT₀`. -/
theorem sumInterpolatedT₀_def (N a : ℕ) {R : Type*} [CommSemiring R] [Algebra ℝ R]
    (r : R) (k n s : ℕ) :
    sumInterpolatedT₀ N a r k n s =
      ∑ idx ∈ admissibleIndexSet k n s, interpolatedMultipleTValue N a r idx := by rfl

/-- Sum of interpolated level-$N$ multiple $t$-polylogarithms over all indices of weight `k`,
depth `n`, and height `s`: $X^r(k, n, s; z) = \sum_{\mathbf{k} \in I(k, n, s)}
\mathcal{L}_{N,a}^r(\mathbf{k}; z)$. -/
noncomputable def sumInterpolatedTLog (N a : ℕ) (r : ℂ) (k n s : ℕ) (z : ℂ) : ℂ :=
  ∑ idx ∈ indexSet k n s, interpolatedMultipleTLog N a r idx z

/-- Definitional expansion of `sumInterpolatedTLog`. -/
theorem sumInterpolatedTLog_def (N a : ℕ) (r : ℂ) (k n s : ℕ) (z : ℂ) :
    sumInterpolatedTLog N a r k n s z =
      ∑ idx ∈ indexSet k n s, interpolatedMultipleTLog N a r idx z := by rfl

@[simp] theorem sumInterpolatedTLog_zero (N a : ℕ) (r z : ℂ) :
    sumInterpolatedTLog N a r 0 0 0 z = 1 := by
  simp [sumInterpolatedTLog_def]

/-- Sum of interpolated level-$N$ multiple $t$-polylogarithms over admissible indices of weight `k`,
depth `n`, and height `s`: $X_0^r(k, n, s; z) = \sum_{\mathbf{k} \in I_0(k, n, s)}
\mathcal{L}_{N,a}^r(\mathbf{k}; z)$. -/
noncomputable def sumInterpolatedTLog₀ (N a : ℕ) (r : ℂ) (k n s : ℕ) (z : ℂ) : ℂ :=
  ∑ idx ∈ admissibleIndexSet k n s, interpolatedMultipleTLog N a r idx z

/-- Definitional expansion of `sumInterpolatedTLog₀`. -/
theorem sumInterpolatedTLog₀_def (N a : ℕ) (r : ℂ) (k n s : ℕ) (z : ℂ) :
    sumInterpolatedTLog₀ N a r k n s z =
      ∑ idx ∈ admissibleIndexSet k n s, interpolatedMultipleTLog N a r idx z := by rfl

/-- Explicit polydisk convergence radius `(8 * (1 + ‖r‖))⁻¹` for the generating functions. -/
noncomputable def genRadius (r : ℂ) : ℝ := (8 * (1 + ‖r‖))⁻¹

/-- Definitional expansion of `genRadius`. -/
theorem genRadius_def (r : ℂ) : genRadius r = (8 * (1 + ‖r‖))⁻¹ := by rfl

/-- The convergence radius `genRadius r` is strictly positive for every `r : ℂ`. -/
theorem genRadius_pos (r : ℂ) : 0 < genRadius r := by
  rw [genRadius_def]; positivity

/-- Generating function $\Phi^r(u, v, w; z) = \sum X^r(k, n, s; z) u^{k-n-s} v^{n-s} w^{2s}$. -/
noncomputable def genFunc (N a : ℕ) (r u v w z : ℂ) : ℂ :=
  ∑' t : {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ t.2.2 ≤ t.2.1},
    sumInterpolatedTLog N a r t.1.1 t.1.2.1 t.1.2.2 z *
      u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2)

/-- Definitional expansion of `genFunc`. -/
theorem genFunc_def (N a : ℕ) (r u v w z : ℂ) :
    genFunc N a r u v w z =
      ∑' t : {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ t.2.2 ≤ t.2.1},
        sumInterpolatedTLog N a r t.1.1 t.1.2.1 t.1.2.2 z *
          u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2) := by
  rfl

/-- Admissible generating function
$\Phi_0^r(u, v, w; z) = \sum_{k \ge n+s, n \ge s \ge 1} X_0^r(k, n, s; z)
u^{k-n-s} v^{n-s} w^{2s-2}$. -/
noncomputable def genFunc₀ (N a : ℕ) (r u v w z : ℂ) : ℂ :=
  ∑' t : {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ 1 ≤ t.2.2 ∧ t.2.2 ≤ t.2.1},
    sumInterpolatedTLog₀ N a r t.1.1 t.1.2.1 t.1.2.2 z *
      u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2 - 2)

/-- Definitional expansion of `genFunc₀`. -/
theorem genFunc₀_def (N a : ℕ) (r u v w z : ℂ) :
    genFunc₀ N a r u v w z =
      ∑' t : {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ 1 ≤ t.2.2 ∧ t.2.2 ≤ t.2.1},
        sumInterpolatedTLog₀ N a r t.1.1 t.1.2.1 t.1.2.2 z *
          u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2 - 2) := by
  rfl

end Papers.arxiv_2504_14599
