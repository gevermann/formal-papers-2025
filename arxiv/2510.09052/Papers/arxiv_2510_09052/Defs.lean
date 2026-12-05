module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Xu, "On the Proof of the Genčev-Rucki
   Conjecture for Multiple Apéry-Like Series", arXiv:2510.09052 (v1),
   https://arxiv.org/abs/2510.09052. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.Basic
public import PaperLib.NumberTheory.MultipleZeta.MultipleHarmonic
public import PaperLib.NumberTheory.MultipleZeta.MultiplePolylog
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Topology.UniformSpace.UniformConvergence

import PaperLib.NumberTheory.MultipleZeta.EulerSum
import PaperLib.NumberTheory.MultipleZeta.EvenTwoProduct
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Core Definitions and Analytic Helpers for Multiple Apéry-Like Series

This module defines the finite harmonic and zeta-type objects and analytic differentiation/summation
lemmas underlying Ce Xu's proof of the Genčev--Rucki conjecture (`arXiv:2510.09052v1`), proved in
standard Lean axioms:
* unsigned multiple harmonic sums $\zeta_n(k_1, \dots, k_r)$ (`unsignedHarmonic`), boundary and
  depth-$1$ reductions, nonnegativity, and upper bounds against `MultipleZeta.multipleZeta`;
* Hurwitz-type multiple harmonic sums $\zeta_n(\mathbf{k}; \alpha)$ (`hurwitzHarmonic`) and
  Hurwitz-type multiple harmonic star sums $\zeta_n^\star(\mathbf{k}; \alpha)$
  (`hurwitzHarmonicStar`), bridges at $\alpha = 1$, step recurrences on repeated-$1$ blocks
  $\{1\}_k$, and uniform logarithmic growth bounds $O((\log(n + 2))^k)$ on compact intervals
  disjoint from $\mathbb{Z}$;
* multiple $t$-harmonic sums $t_n(\mathbf{k})$ (`tHarmonic`) and multiple $t$-harmonic star sums
  $t_n^\star(\mathbf{k})$ (`tHarmonicStar`), together with their $\alpha = 1/2$ bridges to
  Hurwitz harmonic sums;
* classical harmonic numbers $H_n$ (`harmonicNum`), odd harmonic numbers $t_n$ (`oddHarmonicNum`),
  even-endpoint alternating harmonic numbers $\bar{H}_{2n}$ (`altHarmonicEven`), their
  logarithmic bounds, the integral representation
  $\int_0^1 \frac{t^{2n} - 1}{1 + t}\,dt = \bar{H}_{2n}$, and the multi-index Arakawa--Kaneko
  zeta function $\xi(s; \mathbf{k})$ (`arakawaKanekoMultiZeta`);
* Kaneko--Wang--Xu--Zhao $k$-th derivative identities for the rising Pochhammer polynomial
  $(a)_n$ and reciprocal rising Pochhammer $(1 - a)_n^{-1}$;
* algebraic summation-by-parts for alternating sums $\sum_{n=1}^N (-1)^{n-1} c_n$ and pointwise
  and uniform convergence criteria under bounded variation of $(c_n)$.

## Main declarations

- `Papers.arxiv_2510_09052.unsignedHarmonic`
- `Papers.arxiv_2510_09052.hurwitzHarmonic`, `Papers.arxiv_2510_09052.hurwitzHarmonicStar`
- `Papers.arxiv_2510_09052.exists_abs_hurwitzHarmonic_replicate_one_le`,
  `Papers.arxiv_2510_09052.exists_abs_hurwitzHarmonicStar_replicate_one_le`
- `Papers.arxiv_2510_09052.tHarmonic`, `Papers.arxiv_2510_09052.tHarmonicStar`
- `Papers.arxiv_2510_09052.harmonicNum`, `Papers.arxiv_2510_09052.oddHarmonicNum`,
  `Papers.arxiv_2510_09052.altHarmonicEven`, `Papers.arxiv_2510_09052.arakawaKanekoMultiZeta`
- `Papers.arxiv_2510_09052.integral_pow_sub_one_div_one_add`
- `Papers.arxiv_2510_09052.iteratedDeriv_ascPochhammer_eval`,
  `Papers.arxiv_2510_09052.iteratedDeriv_inv_ascPochhammer_eval_one_sub`
- `Papers.arxiv_2510_09052.two_smul_sum_Icc_neg_one_pow`,
  `Papers.arxiv_2510_09052.tendsto_sum_Icc_neg_one_pow_of_summable_diff`,
  `Papers.arxiv_2510_09052.tendstoUniformlyOn_sum_Icc_neg_one_pow_of_summable_diff`

## Source correspondence

Corresponds to `ConjectureGPAperySeries20251010.tex`
(`arXiv:2510.09052v1`):
- Section 1: unsigned multiple harmonic sums `unsignedHarmonic`
- Section 3: alternating harmonic numbers `altHarmonicEven`, harmonic numbers `harmonicNum`,
  odd harmonic numbers `oddHarmonicNum`, integral evaluation `integral_pow_sub_one_div_one_add`,
  and Arakawa--Kaneko multi-index zeta function `arakawaKanekoMultiZeta`
- Section 4: Hurwitz-type multiple harmonic and harmonic star sums `hurwitzHarmonic`,
  `hurwitzHarmonicStar`, multiple $t$-harmonic and $t$-harmonic star sums `tHarmonic`,
  `tHarmonicStar`, Pochhammer iterated-derivative identities `iteratedDeriv_ascPochhammer_eval`
  and `iteratedDeriv_inv_ascPochhammer_eval_one_sub`, and alternating series convergence helpers

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_09052

open Filter Finset MeasureTheory
open scoped Topology

@[instance_reducible]
private def strictAntiFinZeroUnique (α : Type*) [Preorder α] :
    Unique {k : Fin 0 → α // StrictAnti k} where
  default := ⟨Fin.elim0, fun i ↦ i.elim0⟩
  uniq _ := Subtype.ext (funext fun i ↦ i.elim0)

@[instance_reducible]
private def antitoneFinZeroUnique (α : Type*) [Preorder α] :
    Unique {k : Fin 0 → α // Antitone k} where
  default := ⟨Fin.elim0, fun i ↦ i.elim0⟩
  uniq _ := Subtype.ext (funext fun i ↦ i.elim0)

/-! ### Unsigned Multiple Harmonic Sums -/

section UnsignedHarmonic

/-- The finite unsigned multiple harmonic sum
$\zeta_n(s_1, \dots, s_r) = \sum_{n \ge k_1 > \cdots > k_r \ge 1}
  \prod_{j=1}^r \frac{1}{k_j^{s_j}},$
indexed over strictly antitone tuples $k : \mathrm{Fin}\,r \to \mathrm{Fin}\,n$ via
$k_j = k(j) + 1$. -/
noncomputable def unsignedHarmonic (n : ℕ) (s : List ℕ) : ℝ :=
  ∑ k : {k : Fin s.length → Fin n // StrictAnti k},
    ∏ i : Fin s.length, 1 / (((k.1 i : ℕ) + 1 : ℝ) ^ s[i])

/-- Explicit finite sum formula for `unsignedHarmonic`. -/
theorem unsignedHarmonic_def (n : ℕ) (s : List ℕ) :
    unsignedHarmonic n s =
      ∑ k : {k : Fin s.length → Fin n // StrictAnti k},
        ∏ i : Fin s.length, 1 / (((k.1 i : ℕ) + 1 : ℝ) ^ s[i]) :=
  rfl

/-- At empty index list, `unsignedHarmonic` evaluates to $1$. -/
@[simp, grind =]
theorem unsignedHarmonic_nil (n : ℕ) : unsignedHarmonic n [] = 1 := by
  rw [unsignedHarmonic_def]
  let := strictAntiFinZeroUnique (Fin n)
  rw [Fintype.sum_unique]
  simp only [List.length_nil, univ_eq_empty, prod_empty]

/-- When the summation bound $n$ is strictly less than the depth `s.length`, `unsignedHarmonic`
vanishes. -/
theorem unsignedHarmonic_of_lt_length {n : ℕ} {s : List ℕ} (h : n < s.length) :
    unsignedHarmonic n s = 0 := by
  rw [unsignedHarmonic_def]
  let : IsEmpty {k : Fin s.length → Fin n // StrictAnti k} :=
    ⟨fun k ↦ by
      have hle := Fintype.card_le_of_injective k.1 k.2.injective
      rw [Fintype.card_fin, Fintype.card_fin] at hle
      omega⟩
  exact Fintype.sum_empty _

/-- At $n = 0$, for any nonempty weight list $s$, `unsignedHarmonic` vanishes. -/
theorem unsignedHarmonic_zero_of_ne_nil {s : List ℕ} (hs : s ≠ []) :
    unsignedHarmonic 0 s = 0 :=
  unsignedHarmonic_of_lt_length (List.length_pos_of_ne_nil hs)

/-- At $n = 0$ and nonempty list $a :: s$, `unsignedHarmonic` vanishes. -/
@[simp, grind =]
theorem unsignedHarmonic_zero_cons (a : ℕ) (s : List ℕ) :
    unsignedHarmonic 0 (a :: s) = 0 :=
  unsignedHarmonic_of_lt_length (by simp)

/-- Every finite unsigned multiple harmonic sum is nonnegative. -/
theorem unsignedHarmonic_nonneg (n : ℕ) (s : List ℕ) : 0 ≤ unsignedHarmonic n s :=
  Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity

/-- In depth $1$, `unsignedHarmonic n [a]` equals $\sum_{k=1}^n \frac{1}{k^a}$. -/
@[simp, grind =]
theorem unsignedHarmonic_singleton (n a : ℕ) :
    unsignedHarmonic n [a] = ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) ^ a := by
  rw [unsignedHarmonic_def]
  dsimp only [List.length_cons, List.length_nil, Nat.zero_add]
  let e : {k : Fin 1 → Fin n // StrictAnti k} ≃ Finset.Icc 1 n :=
    { toFun := fun k ↦ ⟨(k.1 0 : ℕ) + 1, Finset.mem_Icc.mpr ⟨by omega, (k.1 0).2⟩⟩
      invFun := fun m ↦ ⟨fun _ ↦ ⟨m.1 - 1, by have := Finset.mem_Icc.mp m.2; omega⟩,
        fun i j hij ↦
          (lt_irrefl (0 : Fin 1) (by rwa [Fin.eq_zero i, Fin.eq_zero j] at hij)).elim⟩
      left_inv := fun k ↦ Subtype.ext (funext fun i ↦ by
        rw [Fin.eq_zero i]
        exact Fin.ext (Nat.add_sub_cancel _ 1))
      right_inv := fun m ↦ Subtype.ext (Nat.sub_add_cancel (Finset.mem_Icc.mp m.2).1) }
  rw [← e.symm.sum_comp, ← Finset.sum_coe_sort (Finset.Icc 1 n)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Fin.prod_univ_one]
  have hm1 : 1 ≤ m.1 := (Finset.mem_Icc.mp m.2).1
  simp [e, hm1]

/-- For any admissible weight list $s$ (positive entries with leading entry $\ge 2$ when nonempty),
the finite unsigned multiple harmonic sum is bounded above by `MultipleZeta.multipleZeta s`. -/
theorem unsignedHarmonic_le_multipleZeta {s : List ℕ} (hs : ∀ c ∈ s, 1 ≤ c)
    (hhead : ∀ hne : s ≠ [], 2 ≤ s.head hne) (n : ℕ) :
    unsignedHarmonic n s ≤ MultipleZeta.multipleZeta s := by
  rw [unsignedHarmonic_def, MultipleZeta.multipleZeta_def]
  let emb : {k : Fin s.length → Fin n // StrictAnti k} ↪
      {k : Fin s.length → ℕ // StrictAnti k} :=
    ⟨fun k ↦ ⟨fun i ↦ (k.1 i : ℕ), fun _ _ hij ↦ k.2 hij⟩,
      fun k₁ k₂ h ↦ Subtype.ext (funext fun i ↦
        Fin.ext (congrFun (Subtype.mk.inj h) i))⟩
  have heq : (∑ k : {k : Fin s.length → Fin n // StrictAnti k},
        ∏ i : Fin s.length, 1 / (((k.1 i : ℕ) + 1 : ℝ) ^ s[i])) =
      ∑ k ∈ Finset.univ.map emb,
        ∏ i : Fin s.length, 1 / ((k.1 i + 1 : ℝ) ^ s[i]) := by
    rw [Finset.sum_map]
    rfl
  rw [heq]
  exact (MultipleZeta.summable_multipleZeta hs hhead).sum_le_tsum
    (Finset.univ.map emb) (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)

/-- For any weight list $s$ with all entries at least $2$, `unsignedHarmonic n s` is bounded above
by `MultipleZeta.multipleZeta s`. -/
theorem unsignedHarmonic_of_two_le {s : List ℕ} (hs : ∀ c ∈ s, 2 ≤ c) (n : ℕ) :
    unsignedHarmonic n s ≤ MultipleZeta.multipleZeta s :=
  unsignedHarmonic_le_multipleZeta (fun c hc ↦ by have := hs c hc; omega)
    (fun hne ↦ hs (s.head hne) (List.head_mem hne)) n

/-- For every $n, r \in \mathbb{N}$, $\zeta_n(\{2\}_r) \le \zeta(\{2\}_r)$. -/
theorem unsignedHarmonic_replicate_le_multipleZeta (n r : ℕ) :
    unsignedHarmonic n (List.replicate r 2) ≤ MultipleZeta.multipleZeta (List.replicate r 2) :=
  unsignedHarmonic_of_two_le (fun c hc ↦ by rw [List.eq_of_mem_replicate hc]) n

/-- For every $n, r \in \mathbb{N}$, $\zeta_n(\{2\}_r) \le \frac{\pi^{2r}}{(2r + 1)!}$. -/
theorem unsignedHarmonic_replicate_le_pi_pow (n r : ℕ) :
    unsignedHarmonic n (List.replicate r 2) ≤ Real.pi ^ (2 * r) / (2 * r + 1).factorial :=
  (unsignedHarmonic_replicate_le_multipleZeta n r).trans_eq
    (MultipleZeta.multipleZeta_replicate_two r)

end UnsignedHarmonic

/-! ### Hurwitz-Type Multiple Harmonic and Harmonic Star Sums -/

section HurwitzHarmonic

/-- The Hurwitz-type finite multiple harmonic sum
$\zeta_n(s_1, \dots, s_r; \alpha) = \sum_{n \ge k_1 > \cdots > k_r \ge 1}
  \prod_{j=1}^r \frac{1}{(k_j + \alpha - 1)^{s_j}},$
indexed over strictly antitone tuples $k : \mathrm{Fin}\,r \to \mathrm{Fin}\,n$ via
$k_j = k(j) + 1$. -/
noncomputable def hurwitzHarmonic (n : ℕ) (s : List ℕ) (α : ℝ) : ℝ :=
  ∑ k : {k : Fin s.length → Fin n // StrictAnti k},
    ∏ i : Fin s.length, 1 / (((k.1 i : ℕ) : ℝ) + α) ^ s[i]

/-- Explicit finite sum formula for `hurwitzHarmonic`. -/
theorem hurwitzHarmonic_def (n : ℕ) (s : List ℕ) (α : ℝ) :
    hurwitzHarmonic n s α =
      ∑ k : {k : Fin s.length → Fin n // StrictAnti k},
        ∏ i : Fin s.length, 1 / (((k.1 i : ℕ) : ℝ) + α) ^ s[i] :=
  rfl

/-- The Hurwitz-type finite multiple harmonic star sum
$\zeta_n^\star(s_1, \dots, s_r; \alpha) = \sum_{n \ge k_1 \ge \cdots \ge k_r \ge 1}
  \prod_{j=1}^r \frac{1}{(k_j + \alpha - 1)^{s_j}},$
indexed over antitone tuples $k : \mathrm{Fin}\,r \to \mathrm{Fin}\,n$ via
$k_j = k(j) + 1$. -/
noncomputable def hurwitzHarmonicStar (n : ℕ) (s : List ℕ) (α : ℝ) : ℝ :=
  ∑ k : {k : Fin s.length → Fin n // Antitone k},
    ∏ i : Fin s.length, 1 / (((k.1 i : ℕ) : ℝ) + α) ^ s[i]

/-- Explicit finite sum formula for `hurwitzHarmonicStar`. -/
theorem hurwitzHarmonicStar_def (n : ℕ) (s : List ℕ) (α : ℝ) :
    hurwitzHarmonicStar n s α =
      ∑ k : {k : Fin s.length → Fin n // Antitone k},
        ∏ i : Fin s.length, 1 / (((k.1 i : ℕ) : ℝ) + α) ^ s[i] :=
  rfl

/-- At empty index list, `hurwitzHarmonic` evaluates to $1$. -/
@[simp, grind =]
theorem hurwitzHarmonic_nil (n : ℕ) (α : ℝ) : hurwitzHarmonic n [] α = 1 := by
  rw [hurwitzHarmonic_def]
  let := strictAntiFinZeroUnique (Fin n)
  rw [Fintype.sum_unique]
  simp only [List.length_nil, univ_eq_empty, prod_empty]

/-- At empty index list, `hurwitzHarmonicStar` evaluates to $1$. -/
@[simp, grind =]
theorem hurwitzHarmonicStar_nil (n : ℕ) (α : ℝ) : hurwitzHarmonicStar n [] α = 1 := by
  rw [hurwitzHarmonicStar_def]
  let := antitoneFinZeroUnique (Fin n)
  rw [Fintype.sum_unique]
  simp only [List.length_nil, univ_eq_empty, prod_empty]

/-- When $n < s.\mathrm{length}$, `hurwitzHarmonic n s α` vanishes. -/
theorem hurwitzHarmonic_of_lt_length {n : ℕ} {s : List ℕ} (h : n < s.length) (α : ℝ) :
    hurwitzHarmonic n s α = 0 := by
  rw [hurwitzHarmonic_def]
  let : IsEmpty {k : Fin s.length → Fin n // StrictAnti k} :=
    ⟨fun k ↦ by
      have hle := Fintype.card_le_of_injective k.1 k.2.injective
      rw [Fintype.card_fin, Fintype.card_fin] at hle
      omega⟩
  exact Fintype.sum_empty _

/-- At $n = 0$, for any nonempty weight list $s$, `hurwitzHarmonic 0 s α` vanishes. -/
theorem hurwitzHarmonic_zero_of_ne_nil {s : List ℕ} (hs : s ≠ []) (α : ℝ) :
    hurwitzHarmonic 0 s α = 0 :=
  hurwitzHarmonic_of_lt_length (List.length_pos_of_ne_nil hs) α

/-- At $n = 0$ and nonempty list $a :: s$, `hurwitzHarmonic` vanishes. -/
@[simp, grind =]
theorem hurwitzHarmonic_zero_cons (a : ℕ) (s : List ℕ) (α : ℝ) :
    hurwitzHarmonic 0 (a :: s) α = 0 :=
  hurwitzHarmonic_of_lt_length (by simp) α

/-- At $n = 0$, for any nonempty weight list $s$, `hurwitzHarmonicStar 0 s α` vanishes. -/
theorem hurwitzHarmonicStar_zero_of_ne_nil {s : List ℕ} (hs : s ≠ []) (α : ℝ) :
    hurwitzHarmonicStar 0 s α = 0 := by
  rw [hurwitzHarmonicStar_def]
  let : IsEmpty {k : Fin s.length → Fin 0 // Antitone k} :=
    ⟨fun k ↦ (k.1 ⟨0, List.length_pos_of_ne_nil hs⟩).elim0⟩
  exact Fintype.sum_empty _

/-- At $n = 0$ and nonempty list $a :: s$, `hurwitzHarmonicStar` vanishes. -/
@[simp, grind =]
theorem hurwitzHarmonicStar_zero_cons (a : ℕ) (s : List ℕ) (α : ℝ) :
    hurwitzHarmonicStar 0 (a :: s) α = 0 :=
  hurwitzHarmonicStar_zero_of_ne_nil (List.cons_ne_nil a s) α

/-- At $\alpha = 1$, `hurwitzHarmonic n s 1` agrees with `unsignedHarmonic n s`. -/
@[simp, grind =]
theorem hurwitzHarmonic_one_eq_unsignedHarmonic (n : ℕ) (s : List ℕ) :
    hurwitzHarmonic n s 1 = unsignedHarmonic n s :=
  rfl

/-- At $\alpha = 1$, `hurwitzHarmonicStar n s 1` agrees with
`MultipleZeta.unsignedHarmonicStar n s`. -/
@[simp, grind =]
theorem hurwitzHarmonicStar_one_eq_unsignedHarmonicStar (n : ℕ) (s : List ℕ) :
    hurwitzHarmonicStar n s 1 = MultipleZeta.unsignedHarmonicStar n s :=
  rfl

/-- In depth $1$, `hurwitzHarmonic n [a] α` equals $\sum_{k=0}^{n-1} \frac{1}{(k + \alpha)^a}$. -/
theorem hurwitzHarmonic_singleton (n a : ℕ) (α : ℝ) :
    hurwitzHarmonic n [a] α = ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + α) ^ a := by
  rw [hurwitzHarmonic_def]
  dsimp only [List.length_cons, List.length_nil, Nat.zero_add]
  let e : {k : Fin 1 → Fin n // StrictAnti k} ≃ Fin n :=
    { toFun := fun k ↦ k.1 0
      invFun := fun m ↦ ⟨fun _ ↦ m, fun i j hij ↦
        (lt_irrefl (0 : Fin 1) (by rwa [Fin.eq_zero i, Fin.eq_zero j] at hij)).elim⟩
      left_inv := fun k ↦ Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i])
      right_inv := fun _ ↦ rfl }
  rw [← e.symm.sum_comp]
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
    (Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ 1 / ((k : ℝ) + α) ^ a) n)
  rw [Fin.prod_univ_one]
  rfl

/-- In depth $1$, `hurwitzHarmonicStar n [a] α` equals
$\sum_{k=0}^{n-1} \frac{1}{(k + \alpha)^a}$. -/
theorem hurwitzHarmonicStar_singleton (n a : ℕ) (α : ℝ) :
    hurwitzHarmonicStar n [a] α = ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + α) ^ a := by
  rw [hurwitzHarmonicStar_def]
  dsimp only [List.length_cons, List.length_nil, Nat.zero_add]
  let e : {k : Fin 1 → Fin n // Antitone k} ≃ Fin n :=
    { toFun := fun k ↦ k.1 0
      invFun := fun m ↦ ⟨fun _ ↦ m, antitone_const⟩
      left_inv := fun k ↦ Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i])
      right_inv := fun _ ↦ rfl }
  rw [← e.symm.sum_comp]
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
    (Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ 1 / ((k : ℝ) + α) ^ a) n)
  rw [Fin.prod_univ_one]
  rfl

private lemma strictAnti_fin_cons {α : Type*} [Preorder α] {r : ℕ} {head : α} {tail : Fin r → α}
    (hhead : ∀ i : Fin r, tail i < head) (htail : StrictAnti tail) :
    StrictAnti (Fin.cons head tail) := fun i₁ i₂ ↦ by
  refine Fin.cases ?_ (fun i₁' ↦ ?_) i₁ <;> refine Fin.cases ?_ (fun i₂' ↦ ?_) i₂ <;> intro hi
  · exact (lt_irrefl _ hi).elim
  · simpa using hhead i₂'
  · exact (not_lt_of_ge (Fin.zero_le _) hi).elim
  · simpa using htail (Fin.succ_lt_succ_iff.mp hi)

private lemma antitone_fin_cons {α : Type*} [Preorder α] {r : ℕ} {head : α} {tail : Fin r → α}
    (hhead : ∀ i : Fin r, tail i ≤ head) (htail : Antitone tail) :
    Antitone (Fin.cons head tail) := fun i₁ i₂ ↦ by
  refine Fin.cases ?_ (fun i₁' ↦ ?_) i₁ <;> refine Fin.cases ?_ (fun i₂' ↦ ?_) i₂ <;> intro hi
  · exact le_rfl
  · simpa using hhead i₂'
  · exact (not_le_of_gt (Fin.succ_pos i₁') hi).elim
  · simpa using htail (Fin.succ_le_succ_iff.mp hi)

private def strictAntiFinSuccEquiv (n r : ℕ) :
    {k : Fin (r + 1) → Fin (n + 1) // StrictAnti k} ≃
      {k : Fin (r + 1) → Fin n // StrictAnti k} ⊕ {k : Fin r → Fin n // StrictAnti k} where
  toFun k :=
    if h : (k.1 0 : ℕ) < n then
      Sum.inl ⟨fun i ↦ ⟨(k.1 i : ℕ), lt_of_le_of_lt (k.2.antitone (Fin.zero_le i)) h⟩,
        fun _ _ hij ↦ k.2 hij⟩
    else
      Sum.inr ⟨fun i ↦ ⟨(k.1 i.succ : ℕ), by
          have hk0 := (k.1 0).2
          have hki := k.2 (Fin.succ_pos i)
          omega⟩,
        fun _ _ hij ↦ k.2 (Fin.succ_lt_succ_iff.mpr hij)⟩
  invFun
    | Sum.inl k => ⟨fun i ↦ ⟨(k.1 i : ℕ), Nat.lt_succ_of_lt (k.1 i).2⟩, fun _ _ hij ↦ k.2 hij⟩
    | Sum.inr k =>
      ⟨Fin.cons ⟨n, Nat.lt_succ_self n⟩ (fun i ↦ ⟨(k.1 i : ℕ), Nat.lt_succ_of_lt (k.1 i).2⟩),
        strictAnti_fin_cons (fun i ↦ (k.1 i).2) (fun _ _ hij ↦ k.2 hij)⟩
  left_inv k := by
    dsimp only
    split_ifs with h
    · rfl
    · have h0 : (k.1 0 : ℕ) = n := by
        have hk0 := (k.1 0).2
        omega
      exact Subtype.ext (funext fun i ↦ Fin.cases (Fin.ext h0.symm) (fun _ ↦ rfl) i)
  right_inv
    | Sum.inl k => by simp only [(k.1 0).2, ↓reduceDIte]
    | Sum.inr k => by simp

private def antitoneFinSuccEquiv (n r : ℕ) :
    {k : Fin (r + 1) → Fin (n + 1) // Antitone k} ≃
      {k : Fin (r + 1) → Fin n // Antitone k} ⊕ {k : Fin r → Fin (n + 1) // Antitone k} where
  toFun k :=
    if h : (k.1 0 : ℕ) < n then
      Sum.inl ⟨fun i ↦ ⟨(k.1 i : ℕ), lt_of_le_of_lt (k.2 (Fin.zero_le i)) h⟩,
        fun _ _ hij ↦ k.2 hij⟩
    else
      Sum.inr ⟨fun i ↦ k.1 i.succ, fun _ _ hij ↦ k.2 (Fin.succ_le_succ_iff.mpr hij)⟩
  invFun
    | Sum.inl k => ⟨fun i ↦ ⟨(k.1 i : ℕ), Nat.lt_succ_of_lt (k.1 i).2⟩, fun _ _ hij ↦ k.2 hij⟩
    | Sum.inr k =>
      ⟨Fin.cons ⟨n, Nat.lt_succ_self n⟩ k.1,
        antitone_fin_cons (fun i ↦ Nat.le_of_lt_succ (k.1 i).2) k.2⟩
  left_inv k := by
    dsimp only
    split_ifs with h
    · rfl
    · have h0 : (k.1 0 : ℕ) = n := by
        have hk0 := (k.1 0).2
        omega
      exact Subtype.ext (funext fun i ↦ Fin.cases (Fin.ext h0.symm) (fun _ ↦ rfl) i)
  right_inv
    | Sum.inl k => by simp only [(k.1 0).2, ↓reduceDIte]
    | Sum.inr k => by simp

/-- Step recurrence in the upper bound $n$ for `hurwitzHarmonic` on `c :: s`. -/
theorem hurwitzHarmonic_succ_cons (n c : ℕ) (s : List ℕ) (α : ℝ) :
    hurwitzHarmonic (n + 1) (c :: s) α =
      hurwitzHarmonic n (c :: s) α +
        (1 / ((n : ℝ) + α) ^ c) * hurwitzHarmonic n s α := by
  rw [hurwitzHarmonic_def, hurwitzHarmonic_def, hurwitzHarmonic_def]
  dsimp only [List.length_cons]
  rw [← (strictAntiFinSuccEquiv n s.length).symm.sum_comp, Fintype.sum_sum_type]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fin.prod_univ_succ]
  simp [strictAntiFinSuccEquiv]

/-- Step recurrence in the upper bound $n$ for `hurwitzHarmonicStar` on `c :: s`. -/
theorem hurwitzHarmonicStar_succ_cons (n c : ℕ) (s : List ℕ) (α : ℝ) :
    hurwitzHarmonicStar (n + 1) (c :: s) α =
      hurwitzHarmonicStar n (c :: s) α +
        (1 / ((n : ℝ) + α) ^ c) * hurwitzHarmonicStar (n + 1) s α := by
  rw [hurwitzHarmonicStar_def, hurwitzHarmonicStar_def, hurwitzHarmonicStar_def]
  dsimp only [List.length_cons]
  rw [← (antitoneFinSuccEquiv n s.length).symm.sum_comp, Fintype.sum_sum_type]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fin.prod_univ_succ]
  simp [antitoneFinSuccEquiv]

/-- Step recurrence in $n$ for `hurwitzHarmonic` on a repeated-$1$ block $\{1\}_k$ ($k \ge 1$). -/
theorem hurwitzHarmonic_succ_replicate_one (n : ℕ) {k : ℕ} (hk : 1 ≤ k) (α : ℝ) :
    hurwitzHarmonic (n + 1) (List.replicate k 1) α =
      hurwitzHarmonic n (List.replicate k 1) α +
        (1 / ((n : ℝ) + α)) * hurwitzHarmonic n (List.replicate (k - 1) 1) α := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, List.replicate_succ, hurwitzHarmonic_succ_cons, pow_one]

/-- Step recurrence in $n$ for `hurwitzHarmonicStar` on a repeated-$1$ block $\{1\}_k$
($k \ge 1$). -/
theorem hurwitzHarmonicStar_succ_replicate_one (n : ℕ) {k : ℕ} (hk : 1 ≤ k) (α : ℝ) :
    hurwitzHarmonicStar (n + 1) (List.replicate k 1) α =
      hurwitzHarmonicStar n (List.replicate k 1) α +
        (1 / ((n : ℝ) + α)) * hurwitzHarmonicStar (n + 1) (List.replicate (k - 1) 1) α := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, List.replicate_succ, hurwitzHarmonicStar_succ_cons, pow_one]

private lemma sum_range_succ_one_div_le (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), 1 / ((k : ℝ) + 1)) ≤ 1 + Real.log ((m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hpos1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hne : ((m : ℝ) + 1) / ((m : ℝ) + 2) ≠ 1 := by
      rw [ne_eq, div_eq_one_iff_eq hpos2.ne']
      linarith
    have hlog := Real.log_lt_sub_one_of_pos (div_pos hpos1 hpos2) hne
    have hfrac : ((m : ℝ) + 1) / ((m : ℝ) + 2) - 1 = -(1 / ((m : ℝ) + 2)) := by
      field_simp
      ring
    rw [Real.log_div hpos1.ne' hpos2.ne', hfrac] at hlog
    have hcast : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by
      push_cast
      ring
    rw [hcast]
    linarith

private lemma sum_range_one_div_nat_add_one_le (n : ℕ) :
    (∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1)) ≤ 1 + Real.log ((n : ℝ) + 1) := by
  cases n with
  | zero => simp
  | succ m =>
    have hlog : Real.log ((m : ℝ) + 1) ≤ Real.log ((m : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Nat.cast_succ]
    have hcast : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
    rw [hcast]
    linarith [sum_range_succ_one_div_le m]

private lemma exists_sum_range_inv_abs_add_le {u v : ℝ} (huv : u ≤ v)
    (hIcc : ∀ x ∈ Set.Icc u v, ∀ m : ℤ, x ≠ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Icc u v, ∀ n : ℕ,
      (∑ m ∈ Finset.range n, 1 / |(m : ℝ) + x|) ≤ C * Real.log ((n : ℝ) + 2) := by
  set M : ℤ := ⌊u⌋
  have hu_ne : u ≠ (M : ℝ) := hIcc u ⟨le_rfl, huv⟩ M
  have hMu : (M : ℝ) < u := lt_of_le_of_ne (Int.floor_le u) hu_ne.symm
  have hvM : v < (M : ℝ) + 1 := by
    by_contra hle
    push Not at hle
    have hmem : ((M + 1 : ℤ) : ℝ) ∈ Set.Icc u v := by
      push_cast
      exact ⟨(Int.lt_floor_add_one u).le, hle⟩
    exact hIcc ((M + 1 : ℤ) : ℝ) hmem (M + 1) rfl
  set δ : ℝ := min (u - (M : ℝ)) ((M : ℝ) + 1 - v)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hMu) (sub_pos.mpr hvM)
  have hδ_le : ∀ x ∈ Set.Icc u v, ∀ m : ℕ, δ ≤ |(m : ℝ) + x| := by
    intro x hx m
    rcases le_or_gt ((m : ℤ) + M) (-1) with hm | hm
    · have hm_real : (m : ℝ) + (M : ℝ) + 1 ≤ 0 := by
        exact_mod_cast (by omega : (m : ℤ) + M + 1 ≤ 0)
      have hδv : δ ≤ (M : ℝ) + 1 - v := min_le_right _ _
      have hneg : (m : ℝ) + x ≤ -δ := by linarith [hx.2]
      exact (le_neg.mpr hneg).trans (neg_le_abs _)
    · have hm_real : (0 : ℝ) ≤ (m : ℝ) + (M : ℝ) := by
        exact_mod_cast (by omega : (0 : ℤ) ≤ (m : ℤ) + M)
      have hδu : δ ≤ u - (M : ℝ) := min_le_left _ _
      have hpos : δ ≤ (m : ℝ) + x := by linarith [hx.1]
      exact hpos.trans (le_abs_self _)
  set N₀ : ℕ := M.natAbs + 1
  have hN₀_le : ∀ x ∈ Set.Icc u v, ∀ k : ℕ, ((k : ℝ) + 1) ≤ |((N₀ + k : ℕ) : ℝ) + x| := by
    intro x hx k
    have hM_abs : -(M.natAbs : ℤ) ≤ M := by omega
    have hk_int : ((k : ℕ) : ℤ) + 1 ≤ ((N₀ + k : ℕ) : ℤ) + M := by
      simp only [N₀, Nat.cast_add, Nat.cast_one]
      omega
    have hk_real : (k : ℝ) + 1 ≤ ((N₀ + k : ℕ) : ℝ) + (M : ℝ) := by exact_mod_cast hk_int
    have hpos : (k : ℝ) + 1 ≤ ((N₀ + k : ℕ) : ℝ) + x := by linarith [hx.1]
    exact hpos.trans (le_abs_self _)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨((N₀ : ℝ) / δ + 1) * (Real.log 2)⁻¹ + 1, by positivity, fun x hx n ↦ ?_⟩
  have hsub : (∑ m ∈ Finset.range n, 1 / |(m : ℝ) + x|) ≤
      ∑ m ∈ Finset.range (N₀ + n), 1 / |(m : ℝ) + x| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_left n N₀))
      fun _ _ _ ↦ by positivity
  rw [Finset.sum_range_add] at hsub
  have hhead : (∑ m ∈ Finset.range N₀, 1 / |(m : ℝ) + x|) ≤ (N₀ : ℝ) / δ := by
    calc
      (∑ m ∈ Finset.range N₀, 1 / |(m : ℝ) + x|) ≤ ∑ _m ∈ Finset.range N₀, 1 / δ :=
        Finset.sum_le_sum fun m _ ↦ one_div_le_one_div_of_le hδ (hδ_le x hx m)
      _ = (N₀ : ℝ) / δ := by simp [div_eq_mul_inv]
  have htail :
      (∑ k ∈ Finset.range n, 1 / |((N₀ + k : ℕ) : ℝ) + x|) ≤
        1 + Real.log ((n : ℝ) + 1) := by
    calc
      (∑ k ∈ Finset.range n, 1 / |((N₀ + k : ℕ) : ℝ) + x|) ≤
          ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1) :=
        Finset.sum_le_sum fun k _ ↦ one_div_le_one_div_of_le (by positivity) (hN₀_le x hx k)
      _ ≤ 1 + Real.log ((n : ℝ) + 1) := sum_range_one_div_nat_add_one_le n
  have hlog_ge : Real.log 2 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hlog_mono : Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have hone_le : 1 ≤ (Real.log 2)⁻¹ * Real.log ((n : ℝ) + 2) := by
    rw [inv_mul_eq_div, one_le_div hlog2]
    exact hlog_ge
  have hconst_le : (N₀ : ℝ) / δ + 1 ≤
      ((N₀ : ℝ) / δ + 1) * (Real.log 2)⁻¹ * Real.log ((n : ℝ) + 2) := by
    calc
      (N₀ : ℝ) / δ + 1 = ((N₀ : ℝ) / δ + 1) * 1 := (mul_one _).symm
      _ ≤ ((N₀ : ℝ) / δ + 1) * ((Real.log 2)⁻¹ * Real.log ((n : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left hone_le (by positivity)
      _ = ((N₀ : ℝ) / δ + 1) * (Real.log 2)⁻¹ * Real.log ((n : ℝ) + 2) := by ring
  linarith

/-- Uniform logarithmic growth bound for `hurwitzHarmonic n (List.replicate k 1) x` on any
compact interval $[u, v]$ disjoint from $\mathbb{Z}$. -/
theorem exists_abs_hurwitzHarmonic_replicate_one_le (u v : ℝ) (huv : u ≤ v)
    (hIcc : ∀ x ∈ Set.Icc u v, ∀ m : ℤ, x ≠ m) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Icc u v, ∀ n : ℕ,
      |hurwitzHarmonic n (List.replicate k 1) x| ≤ C * (Real.log ((n : ℝ) + 2)) ^ k := by
  obtain ⟨C₁, hC₁, hsum⟩ := exists_sum_range_inv_abs_add_le huv hIcc
  induction k with
  | zero =>
    refine ⟨1, zero_le_one, fun x _ n ↦ ?_⟩
    simp
  | succ k ih =>
    obtain ⟨C, hC, hk_bound⟩ := ih
    refine ⟨C * C₁, mul_nonneg hC hC₁, fun x hx n ↦ ?_⟩
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hind : ∀ m : ℕ, m ≤ n →
        |hurwitzHarmonic m (List.replicate (k + 1) 1) x| ≤
          (∑ j ∈ Finset.range m, 1 / |(j : ℝ) + x|) * (C * (Real.log ((n : ℝ) + 2)) ^ k) := by
      intro m
      induction m with
      | zero =>
        intro _
        rw [hurwitzHarmonic_zero_of_ne_nil (by simp)]
        simp
      | succ m ihm =>
        intro hmn
        have hstep := hurwitzHarmonic_succ_replicate_one m (Nat.succ_pos k) x
        rw [show (k + 1) - 1 = k from Nat.add_sub_cancel k 1] at hstep
        have htri : |hurwitzHarmonic (m + 1) (List.replicate (k + 1) 1) x| ≤
            |hurwitzHarmonic m (List.replicate (k + 1) 1) x| +
              (1 / |(m : ℝ) + x|) * |hurwitzHarmonic m (List.replicate k 1) x| := by
          rw [hstep]
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, one_div, abs_inv, one_div]
        have hlog_m_nn : 0 ≤ Real.log ((m : ℝ) + 2) :=
          Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])
        have hlog_mn : Real.log ((m : ℝ) + 2) ≤ Real.log ((n : ℝ) + 2) :=
          Real.log_le_log (by positivity) (by exact_mod_cast (by omega : m + 2 ≤ n + 2))
        have hk_m : |hurwitzHarmonic m (List.replicate k 1) x| ≤
            C * (Real.log ((n : ℝ) + 2)) ^ k :=
          (hk_bound x hx m).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_m_nn hlog_mn k) hC)
        have hmul_m : (1 / |(m : ℝ) + x|) * |hurwitzHarmonic m (List.replicate k 1) x| ≤
            (1 / |(m : ℝ) + x|) * (C * (Real.log ((n : ℝ) + 2)) ^ k) :=
          mul_le_mul_of_nonneg_left hk_m (by positivity)
        have hih_m := ihm (Nat.le_of_succ_le hmn)
        rw [Finset.sum_range_succ, add_mul]
        linarith
    calc
      |hurwitzHarmonic n (List.replicate (k + 1) 1) x| ≤
          (∑ j ∈ Finset.range n, 1 / |(j : ℝ) + x|) * (C * (Real.log ((n : ℝ) + 2)) ^ k) :=
        hind n le_rfl
      _ ≤ (C₁ * Real.log ((n : ℝ) + 2)) * (C * (Real.log ((n : ℝ) + 2)) ^ k) :=
        mul_le_mul_of_nonneg_right (hsum x hx n) (mul_nonneg hC (pow_nonneg hlog_nn k))
      _ = (C * C₁) * (Real.log ((n : ℝ) + 2)) ^ (k + 1) := by
        rw [pow_succ']
        ring

/-- Uniform logarithmic growth bound for `hurwitzHarmonicStar n (List.replicate k 1) x` on any
compact interval $[u, v]$ disjoint from $\mathbb{Z}$. -/
theorem exists_abs_hurwitzHarmonicStar_replicate_one_le (u v : ℝ) (huv : u ≤ v)
    (hIcc : ∀ x ∈ Set.Icc u v, ∀ m : ℤ, x ≠ m) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Icc u v, ∀ n : ℕ,
      |hurwitzHarmonicStar n (List.replicate k 1) x| ≤ C * (Real.log ((n : ℝ) + 2)) ^ k := by
  obtain ⟨C₁, hC₁, hsum⟩ := exists_sum_range_inv_abs_add_le huv hIcc
  induction k with
  | zero =>
    refine ⟨1, zero_le_one, fun x _ n ↦ ?_⟩
    simp
  | succ k ih =>
    obtain ⟨C, hC, hk_bound⟩ := ih
    refine ⟨C * C₁, mul_nonneg hC hC₁, fun x hx n ↦ ?_⟩
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hind : ∀ m : ℕ, m ≤ n →
        |hurwitzHarmonicStar m (List.replicate (k + 1) 1) x| ≤
          (∑ j ∈ Finset.range m, 1 / |(j : ℝ) + x|) * (C * (Real.log ((n : ℝ) + 2)) ^ k) := by
      intro m
      induction m with
      | zero =>
        intro _
        rw [hurwitzHarmonicStar_zero_of_ne_nil (by simp)]
        simp
      | succ m ihm =>
        intro hmn
        have hstep := hurwitzHarmonicStar_succ_replicate_one m (Nat.succ_pos k) x
        rw [show (k + 1) - 1 = k from Nat.add_sub_cancel k 1] at hstep
        have htri : |hurwitzHarmonicStar (m + 1) (List.replicate (k + 1) 1) x| ≤
            |hurwitzHarmonicStar m (List.replicate (k + 1) 1) x| +
              (1 / |(m : ℝ) + x|) * |hurwitzHarmonicStar (m + 1) (List.replicate k 1) x| := by
          rw [hstep]
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, one_div, abs_inv, one_div]
        have hlog_m_nn : 0 ≤ Real.log (((m + 1 : ℕ) : ℝ) + 2) :=
          Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (m + 1)])
        have hlog_mn : Real.log (((m + 1 : ℕ) : ℝ) + 2) ≤ Real.log ((n : ℝ) + 2) :=
          Real.log_le_log (by positivity) (by exact_mod_cast (by omega : m + 1 + 2 ≤ n + 2))
        have hk_m : |hurwitzHarmonicStar (m + 1) (List.replicate k 1) x| ≤
            C * (Real.log ((n : ℝ) + 2)) ^ k :=
          (hk_bound x hx (m + 1)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_m_nn hlog_mn k) hC)
        have hmul_m : (1 / |(m : ℝ) + x|) * |hurwitzHarmonicStar (m + 1) (List.replicate k 1) x| ≤
            (1 / |(m : ℝ) + x|) * (C * (Real.log ((n : ℝ) + 2)) ^ k) :=
          mul_le_mul_of_nonneg_left hk_m (by positivity)
        have hih_m := ihm (Nat.le_of_succ_le hmn)
        rw [Finset.sum_range_succ, add_mul]
        linarith
    calc
      |hurwitzHarmonicStar n (List.replicate (k + 1) 1) x| ≤
          (∑ j ∈ Finset.range n, 1 / |(j : ℝ) + x|) * (C * (Real.log ((n : ℝ) + 2)) ^ k) :=
        hind n le_rfl
      _ ≤ (C₁ * Real.log ((n : ℝ) + 2)) * (C * (Real.log ((n : ℝ) + 2)) ^ k) :=
        mul_le_mul_of_nonneg_right (hsum x hx n) (mul_nonneg hC (pow_nonneg hlog_nn k))
      _ = (C * C₁) * (Real.log ((n : ℝ) + 2)) ^ (k + 1) := by
        rw [pow_succ']
        ring

/-- Pointwise logarithmic growth bound for `hurwitzHarmonic n (List.replicate k 1) α` when
$\alpha \notin \mathbb{Z}$. -/
theorem exists_abs_hurwitzHarmonic_replicate_one_le_of_ne_int {α : ℝ}
    (hα : ∀ m : ℤ, α ≠ m) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |hurwitzHarmonic n (List.replicate k 1) α| ≤ C * (Real.log ((n : ℝ) + 2)) ^ k := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_hurwitzHarmonic_replicate_one_le α α le_rfl
    (fun x hx m ↦ (le_antisymm (Set.mem_Icc.mp hx).2 (Set.mem_Icc.mp hx).1) ▸ hα m) k
  exact ⟨C, hC, fun n ↦ hbound α (Set.left_mem_Icc.mpr le_rfl) n⟩

/-- Pointwise logarithmic growth bound for `hurwitzHarmonicStar n (List.replicate k 1) α` when
$\alpha \notin \mathbb{Z}$. -/
theorem exists_abs_hurwitzHarmonicStar_replicate_one_le_of_ne_int {α : ℝ}
    (hα : ∀ m : ℤ, α ≠ m) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |hurwitzHarmonicStar n (List.replicate k 1) α| ≤ C * (Real.log ((n : ℝ) + 2)) ^ k := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_hurwitzHarmonicStar_replicate_one_le α α le_rfl
    (fun x hx m ↦ (le_antisymm (Set.mem_Icc.mp hx).2 (Set.mem_Icc.mp hx).1) ▸ hα m) k
  exact ⟨C, hC, fun n ↦ hbound α (Set.left_mem_Icc.mpr le_rfl) n⟩

end HurwitzHarmonic

/-! ### Multiple $t$-Harmonic and Harmonic Star Sums -/

section THarmonic

/-- The finite multiple $t$-harmonic sum
$t_n(s_1, \dots, s_r) = \sum_{n \ge k_1 > \cdots > k_r \ge 1}
  \prod_{j=1}^r \frac{1}{(k_j - 1/2)^{s_j}},$
indexed over strictly antitone tuples $k : \mathrm{Fin}\,r \to \mathrm{Fin}\,n$ via
$k_j = k(j) + 1$. -/
noncomputable def tHarmonic (n : ℕ) (s : List ℕ) : ℝ :=
  ∑ k : {k : Fin s.length → Fin n // StrictAnti k},
    ∏ i : Fin s.length, 1 / ((((k.1 i : ℕ) + 1 : ℝ) - 1 / 2) ^ s[i])

/-- Explicit finite sum formula for `tHarmonic`. -/
theorem tHarmonic_def (n : ℕ) (s : List ℕ) :
    tHarmonic n s =
      ∑ k : {k : Fin s.length → Fin n // StrictAnti k},
        ∏ i : Fin s.length, 1 / ((((k.1 i : ℕ) + 1 : ℝ) - 1 / 2) ^ s[i]) :=
  rfl

/-- The finite multiple $t$-harmonic star sum
$t_n^\star(s_1, \dots, s_r) = \sum_{n \ge k_1 \ge \cdots \ge k_r \ge 1}
  \prod_{j=1}^r \frac{1}{(k_j - 1/2)^{s_j}},$
indexed over antitone tuples $k : \mathrm{Fin}\,r \to \mathrm{Fin}\,n$ via
$k_j = k(j) + 1$. -/
noncomputable def tHarmonicStar (n : ℕ) (s : List ℕ) : ℝ :=
  ∑ k : {k : Fin s.length → Fin n // Antitone k},
    ∏ i : Fin s.length, 1 / ((((k.1 i : ℕ) + 1 : ℝ) - 1 / 2) ^ s[i])

/-- Explicit finite sum formula for `tHarmonicStar`. -/
theorem tHarmonicStar_def (n : ℕ) (s : List ℕ) :
    tHarmonicStar n s =
      ∑ k : {k : Fin s.length → Fin n // Antitone k},
        ∏ i : Fin s.length, 1 / ((((k.1 i : ℕ) + 1 : ℝ) - 1 / 2) ^ s[i]) :=
  rfl

/-- Bridge identifying `tHarmonic n s` with `hurwitzHarmonic n s (1 / 2)`. -/
@[simp]
theorem tHarmonic_eq_hurwitzHarmonic (n : ℕ) (s : List ℕ) :
    tHarmonic n s = hurwitzHarmonic n s (1 / 2) := by
  rw [tHarmonic_def, hurwitzHarmonic_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  ring_nf

/-- Bridge identifying `tHarmonicStar n s` with `hurwitzHarmonicStar n s (1 / 2)`. -/
@[simp]
theorem tHarmonicStar_eq_hurwitzHarmonicStar (n : ℕ) (s : List ℕ) :
    tHarmonicStar n s = hurwitzHarmonicStar n s (1 / 2) := by
  rw [tHarmonicStar_def, hurwitzHarmonicStar_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  ring_nf

/-- At empty index list, `tHarmonic` evaluates to $1$. -/
@[grind =]
theorem tHarmonic_nil (n : ℕ) : tHarmonic n [] = 1 := by
  simp

/-- At empty index list, `tHarmonicStar` evaluates to $1$. -/
@[grind =]
theorem tHarmonicStar_nil (n : ℕ) : tHarmonicStar n [] = 1 := by
  simp

end THarmonic

/-! ### Harmonic Numbers, Alternating Harmonic Numbers, and Arakawa--Kaneko Zeta -/

section HarmonicAndArakawaKaneko

/-- The classical harmonic number $H_n = \sum_{k=1}^n \frac{1}{k}$. -/
noncomputable def harmonicNum (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)

/-- Explicit finite sum definition of `harmonicNum`. -/
theorem harmonicNum_def (n : ℕ) :
    harmonicNum n = ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) :=
  rfl

/-- At $n = 0$, $H_0 = 0$. -/
@[simp, grind =]
theorem harmonicNum_zero : harmonicNum 0 = 0 := by
  simp [harmonicNum_def]

/-- Step recurrence $H_{n+1} = H_n + \frac{1}{n + 1}$. -/
@[simp, grind =]
theorem harmonicNum_succ (n : ℕ) :
    harmonicNum (n + 1) = harmonicNum n + 1 / ((n : ℝ) + 1) := by
  rw [harmonicNum_def, harmonicNum_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
  push_cast
  ring

/-- The classical odd harmonic number $t_n = \sum_{k=1}^n \frac{1}{k - 1/2}$. -/
noncomputable def oddHarmonicNum (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) - 1 / 2)

/-- Explicit finite sum definition of `oddHarmonicNum`. -/
theorem oddHarmonicNum_def (n : ℕ) :
    oddHarmonicNum n = ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) - 1 / 2) :=
  rfl

/-- At $n = 0$, $t_0 = 0$. -/
@[simp, grind =]
theorem oddHarmonicNum_zero : oddHarmonicNum 0 = 0 := by
  simp [oddHarmonicNum_def]

/-- Step recurrence $t_{n+1} = t_n + \frac{1}{n + 1 - 1/2}$. -/
@[simp, grind =]
theorem oddHarmonicNum_succ (n : ℕ) :
    oddHarmonicNum (n + 1) = oddHarmonicNum n + 1 / (((n : ℝ) + 1) - 1 / 2) := by
  rw [oddHarmonicNum_def, oddHarmonicNum_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
  push_cast
  ring

/-- The even-endpoint alternating harmonic number
$\bar{H}_{2n} = \sum_{j=1}^{2n} \frac{(-1)^j}{j}$. -/
noncomputable def altHarmonicEven (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (2 * n), (-1 : ℝ) ^ j / (j : ℝ)

/-- Explicit finite sum definition of `altHarmonicEven`. -/
theorem altHarmonicEven_def (n : ℕ) :
    altHarmonicEven n = ∑ j ∈ Finset.Icc 1 (2 * n), (-1 : ℝ) ^ j / (j : ℝ) :=
  rfl

/-- At $n = 0$, $\bar{H}_0 = 0$. -/
@[simp, grind =]
theorem altHarmonicEven_zero : altHarmonicEven 0 = 0 := by
  simp [altHarmonicEven_def]

/-- Step recurrence $\bar{H}_{2(n+1)} = \bar{H}_{2n} + \frac{1}{2n + 2} - \frac{1}{2n + 1}$. -/
@[simp, grind =]
theorem altHarmonicEven_succ (n : ℕ) :
    altHarmonicEven (n + 1) =
      altHarmonicEven n + 1 / (2 * (n : ℝ) + 2) - 1 / (2 * (n : ℝ) + 1) := by
  rw [altHarmonicEven_def, altHarmonicEven_def,
    show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
    Finset.sum_Icc_succ_top (by omega : 1 ≤ (2 * n + 1) + 1),
    Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * n + 1)]
  have hodd : (-1 : ℝ) ^ (2 * n + 1) = -1 := by
    rw [pow_succ, (even_two_mul n).neg_one_pow]
    ring
  have heven : (-1 : ℝ) ^ (2 * n + 1 + 1) = 1 := by
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega]
    exact (even_two_mul (n + 1)).neg_one_pow
  rw [hodd, heven]
  push_cast
  ring

/-- Bridge identifying `oddHarmonicNum n` with `tHarmonic n [1]`. -/
theorem oddHarmonicNum_eq_tHarmonic (n : ℕ) : oddHarmonicNum n = tHarmonic n [1] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [oddHarmonicNum_succ, ih, tHarmonic_eq_hurwitzHarmonic, tHarmonic_eq_hurwitzHarmonic,
      show ([1] : List ℕ) = List.replicate 1 1 by rfl,
      hurwitzHarmonic_succ_replicate_one n le_rfl (1 / 2)]
    simp only [Nat.sub_self, List.replicate_zero, hurwitzHarmonic_nil, mul_one]
    ring_nf

/-- Bridge identifying `harmonicNum n` with `unsignedHarmonic n [1]`. -/
theorem harmonicNum_eq_unsignedHarmonic (n : ℕ) : harmonicNum n = unsignedHarmonic n [1] := by
  rw [harmonicNum_def, unsignedHarmonic_singleton]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_one]

/-- Parity identity $\bar{H}_{2n} = \frac{H_n - t_n}{2}$. -/
theorem altHarmonicEven_eq_sub_div_two (n : ℕ) :
    altHarmonicEven n = (harmonicNum n - oddHarmonicNum n) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [altHarmonicEven_succ, ih, harmonicNum_succ, oddHarmonicNum_succ,
      show ((n : ℝ) + 1) - 1 / 2 = (2 * (n : ℝ) + 1) / 2 by ring,
      show (n : ℝ) + 1 = (2 * (n : ℝ) + 2) / 2 by ring,
      one_div_div, one_div_div]
    ring

/-- Logarithmic upper bound $H_n \le 1 + \log(n + 1)$ for all $n \in \mathbb{N}$. -/
theorem harmonicNum_le_one_add_log (n : ℕ) :
    harmonicNum n ≤ 1 + Real.log ((n : ℝ) + 1) := by
  have heq : harmonicNum n = ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1) := by
    induction n with
    | zero => simp
    | succ n ih => rw [harmonicNum_succ, Finset.sum_range_succ, ih]
  rw [heq]
  exact sum_range_one_div_nat_add_one_le n

/-- Logarithmic upper bound $|\bar{H}_{2n}| \le 1 + \log(2n + 1)$ for all $n \in \mathbb{N}$. -/
theorem abs_altHarmonicEven_le (n : ℕ) :
    |altHarmonicEven n| ≤ 1 + Real.log (2 * (n : ℝ) + 1) := by
  have htri : |altHarmonicEven n| ≤ harmonicNum (2 * n) := by
    rw [altHarmonicEven_def, harmonicNum_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    rw [abs_div, abs_neg_one_pow, abs_of_pos hj_pos]
  have hlog := harmonicNum_le_one_add_log (2 * n)
  push_cast at hlog
  exact htri.trans hlog

/-- Logarithmic upper bound $|\bar{H}_{2n}| \le 2 \log(2n + 2)$ for all $n \in \mathbb{N}$. -/
theorem abs_altHarmonicEven_le_two_mul_log (n : ℕ) :
    |altHarmonicEven n| ≤ 2 * Real.log (2 * (n : ℝ) + 2) := by
  cases n with
  | zero =>
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    simp [hlog2]
  | succ n =>
    have h1 : (1 : ℝ) ≤ Real.log (2 * ((n + 1 : ℕ) : ℝ) + 2) := by
      have hexp : Real.exp 1 ≤ 2 * ((n + 1 : ℕ) : ℝ) + 2 := by
        have hlt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        linarith
      rw [← Real.exp_le_exp, Real.exp_log (by positivity)]
      exact hexp
    have hlog : Real.log (2 * ((n + 1 : ℕ) : ℝ) + 1) ≤
        Real.log (2 * ((n + 1 : ℕ) : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    exact (abs_altHarmonicEven_le (n + 1)).trans (by linarith)

private lemma pow_two_mul_sub_one_div_one_add (n : ℕ) {t : ℝ} (ht : 1 + t ≠ 0) :
    (t ^ (2 * n) - 1) / (1 + t) = ∑ j ∈ Finset.range n, (t ^ (2 * j + 1) - t ^ (2 * j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    field_simp [ht]
    rw [show 2 * (n + 1) = 2 * n + 2 by omega]
    ring

private lemma sum_range_one_div_two_mul_eq (n : ℕ) :
    (∑ j ∈ Finset.range n, (1 / (2 * (j : ℝ) + 2) - 1 / (2 * (j : ℝ) + 1))) =
      altHarmonicEven n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, altHarmonicEven_succ, ← add_sub_assoc]

/-- Integral representation $\int_0^1 \frac{t^{2n} - 1}{1 + t}\,dt = \bar{H}_{2n}$ for all
$n \in \mathbb{N}$. -/
theorem integral_pow_sub_one_div_one_add (n : ℕ) :
    (∫ t in (0 : ℝ)..1, (t ^ (2 * n) - 1) / (1 + t)) = altHarmonicEven n := by
  have hcongr : Set.EqOn (fun t : ℝ ↦ (t ^ (2 * n) - 1) / (1 + t))
      (fun t : ℝ ↦ ∑ j ∈ Finset.range n, (t ^ (2 * j + 1) - t ^ (2 * j)))
      (Set.uIcc (0 : ℝ) 1) := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact pow_two_mul_sub_one_div_one_add n (by linarith [ht.1])
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_finsetSum
    (fun j _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 1)]
  have hterm : ∀ j : ℕ,
      (∫ t in (0 : ℝ)..1, (t ^ (2 * j + 1) - t ^ (2 * j))) =
        1 / (2 * (j : ℝ) + 2) - 1 / (2 * (j : ℝ) + 1) := by
    intro j
    rw [intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
      integral_pow, integral_pow]
    simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, sub_zero]
    push_cast
    ring
  simp_rw [hterm]
  exact sum_range_one_div_two_mul_eq n

/-- The multi-index Arakawa--Kaneko zeta function
$\xi(s; k_1, \dots, k_r) = \frac{1}{\Gamma(s)} \int_0^\infty \frac{t^{s-1}}{e^t - 1}
  \mathrm{Li}_{k_1, \dots, k_r}(1 - e^{-t})\,dt.$ -/
noncomputable def arakawaKanekoMultiZeta (s : ℝ) (k : List ℕ) : ℝ :=
  (Real.Gamma s)⁻¹ * ∫ t in Set.Ioi (0 : ℝ),
    (t ^ (s - 1) / (Real.exp t - 1)) *
      (MultipleZeta.multiplePolylog k ((1 - Real.exp (-t) : ℝ) : ℂ)).re

/-- Explicit Mellin-integral definition of `arakawaKanekoMultiZeta`. -/
theorem arakawaKanekoMultiZeta_def (s : ℝ) (k : List ℕ) :
    arakawaKanekoMultiZeta s k =
      (Real.Gamma s)⁻¹ * ∫ t in Set.Ioi (0 : ℝ),
        (t ^ (s - 1) / (Real.exp t - 1)) *
          (MultipleZeta.multiplePolylog k ((1 - Real.exp (-t) : ℝ) : ℂ)).re :=
  rfl

end HarmonicAndArakawaKaneko

/-! ### Pochhammer Iterated-Derivative Identities -/

section PochhammerDerivatives

private lemma contDiff_ascPochhammer_eval (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ (ascPochhammer ℝ n).eval x) := by
  induction n with
  | zero =>
    simp only [ascPochhammer_zero, Polynomial.eval_one]
    exact contDiff_const
  | succ n ih =>
    simp_rw [ascPochhammer_succ_eval]
    exact ih.mul (contDiff_id.add contDiff_const)

private lemma contDiffAt_inv_ascPochhammer_one_sub (n : ℕ) {a : ℝ}
    (ha : (ascPochhammer ℝ n).eval (1 - a) ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ ((ascPochhammer ℝ n).eval (1 - x))⁻¹) a :=
  ((contDiff_ascPochhammer_eval n).comp (contDiff_const.sub contDiff_id)).contDiffAt.inv ha

private lemma iteratedDeriv_affine_zero (c d a : ℝ) :
    iteratedDeriv 0 (fun x : ℝ ↦ c * x + d) a = c * a + d :=
  rfl

private lemma iteratedDeriv_affine_one (c d a : ℝ) :
    iteratedDeriv 1 (fun x : ℝ ↦ c * x + d) a = c := by
  rw [iteratedDeriv_one, deriv_add_const, deriv_const_mul_field, deriv_id'', mul_one]

private lemma iteratedDeriv_affine_succ_succ (c d a : ℝ) (j : ℕ) :
    iteratedDeriv (j + 2) (fun x : ℝ ↦ c * x + d) a = 0 := by
  rw [iteratedDeriv_succ']
  have hderiv : deriv (fun x : ℝ ↦ c * x + d) = fun _ : ℝ ↦ c := by
    ext x
    rw [deriv_add_const, deriv_const_mul_field, deriv_id'', mul_one]
  rw [hderiv, iteratedDeriv_const]
  simp

private lemma iteratedDeriv_succ_mul_affine (f : ℝ → ℝ) (c d a : ℝ) (m : ℕ)
    (hf : ContDiffAt ℝ (m + 1) f a) :
    iteratedDeriv (m + 1) (fun x : ℝ ↦ f x * (c * x + d)) a =
      (c * a + d) * iteratedDeriv (m + 1) f a +
        ((m + 1 : ℕ) : ℝ) * c * iteratedDeriv m f a := by
  have hg : ContDiffAt ℝ (m + 1) (fun x : ℝ ↦ c * x + d) a :=
    ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffAt
  rw [iteratedDeriv_fun_mul hf hg, Finset.sum_range_succ, Finset.sum_range_succ]
  have hzero : (∑ x ∈ Finset.range m,
      ((m + 1).choose x : ℝ) * iteratedDeriv x f a *
        iteratedDeriv (m + 1 - x) (fun x : ℝ ↦ c * x + d) a) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hxm : x < m := Finset.mem_range.mp hx
    obtain ⟨j, hj⟩ : ∃ j : ℕ, m + 1 - x = j + 2 := ⟨m - 1 - x, by omega⟩
    rw [hj, iteratedDeriv_affine_succ_succ, mul_zero]
  have hchoose : (m + 1).choose m = m + 1 := by
    rw [← Nat.choose_symm (Nat.le_succ m), show m + 1 - m = 1 by omega, Nat.choose_one_right]
  rw [hzero, zero_add, Nat.sub_self, Nat.add_sub_cancel_left,
    Nat.choose_self, hchoose, iteratedDeriv_affine_zero, iteratedDeriv_affine_one]
  push_cast
  ring

private lemma ascPochhammer_eval_ne_zero_of_forall {n : ℕ} {a : ℝ}
    (ha : ∀ m : ℕ, m < n → a + (m : ℝ) ≠ 0) :
    (ascPochhammer ℝ n).eval a ≠ 0 := by
  rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨m, hm, hma⟩
  exact ha m hm (by linarith)

private lemma forall_add_ne_zero_of_ascPochhammer_ne_zero {n : ℕ} {a : ℝ}
    (ha : (ascPochhammer ℝ n).eval a ≠ 0) :
    ∀ m : ℕ, m < n → a + (m : ℝ) ≠ 0 := by
  intro m hm hzero
  apply ha
  rw [ascPochhammer_eval_eq_zero_iff]
  exact ⟨m, hm, by linarith⟩

/-- Kaneko--Wang--Xu--Zhao $k$-th derivative formula for the rising Pochhammer polynomial:
$\frac{d^k}{da^k} (a)_n = k!\,(a)_n\,\zeta_n(\{1\}_k; a)$ whenever $(a)_n \ne 0$. -/
theorem iteratedDeriv_ascPochhammer_eval (k n : ℕ) (a : ℝ)
    (ha : ∀ m : ℕ, m < n → a + (m : ℝ) ≠ 0) :
    iteratedDeriv k (fun x : ℝ ↦ (ascPochhammer ℝ n).eval x) a =
      (k.factorial : ℝ) * (ascPochhammer ℝ n).eval a *
        hurwitzHarmonic n (List.replicate k 1) a := by
  induction n generalizing k a with
  | zero =>
    simp only [ascPochhammer_zero, Polynomial.eval_one, mul_one]
    cases k with
    | zero => simp
    | succ k =>
      rw [iteratedDeriv_const, hurwitzHarmonic_of_lt_length (by simp)]
      simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ m =>
      have ha_n : ∀ j : ℕ, j < n → a + (j : ℝ) ≠ 0 :=
        fun j hj ↦ ha j (Nat.lt_succ_of_lt hj)
      have han : (n : ℝ) + a ≠ 0 := by
        have h := ha n (Nat.lt_succ_self n)
        intro h0
        apply h
        linarith
      have hfn : (fun x : ℝ ↦ (ascPochhammer ℝ (n + 1)).eval x) =
          fun x : ℝ ↦ (ascPochhammer ℝ n).eval x * (1 * x + (n : ℝ)) := by
        ext x
        rw [ascPochhammer_succ_eval, one_mul]
      have hf_cd : ContDiffAt ℝ (m + 1) (fun x : ℝ ↦ (ascPochhammer ℝ n).eval x) a :=
        ((contDiff_ascPochhammer_eval n).of_le (by exact_mod_cast le_top)).contDiffAt
      rw [hfn, iteratedDeriv_succ_mul_affine _ 1 (n : ℝ) a m hf_cd,
        ih (m + 1) a ha_n, ih m a ha_n, one_mul, mul_one]
      have hsucc : (ascPochhammer ℝ (n + 1)).eval a =
          (ascPochhammer ℝ n).eval a * ((n : ℝ) + a) := by
        rw [ascPochhammer_succ_eval, add_comm]
      have hrec := hurwitzHarmonic_succ_replicate_one n (Nat.succ_pos m) a
      rw [show (m + 1) - 1 = m from Nat.add_sub_cancel m 1] at hrec
      rw [hrec, hsucc, Nat.factorial_succ]
      push_cast
      field_simp [han]
      ring

/-- Kaneko--Wang--Xu--Zhao $k$-th derivative formula for $(a)_n$ under $(a)_n \ne 0$. -/
theorem iteratedDeriv_ascPochhammer_eval_of_ne_zero (k n : ℕ) (a : ℝ)
    (ha : (ascPochhammer ℝ n).eval a ≠ 0) :
    iteratedDeriv k (fun x : ℝ ↦ (ascPochhammer ℝ n).eval x) a =
      (k.factorial : ℝ) * (ascPochhammer ℝ n).eval a *
        hurwitzHarmonic n (List.replicate k 1) a :=
  iteratedDeriv_ascPochhammer_eval k n a (forall_add_ne_zero_of_ascPochhammer_ne_zero ha)

/-- Kaneko--Wang--Xu--Zhao $k$-th derivative formula for $(a)_n$ for any non-integer $a$. -/
theorem iteratedDeriv_ascPochhammer_eval_of_ne_int (k n : ℕ) (a : ℝ)
    (ha : ∀ m : ℤ, a ≠ m) :
    iteratedDeriv k (fun x : ℝ ↦ (ascPochhammer ℝ n).eval x) a =
      (k.factorial : ℝ) * (ascPochhammer ℝ n).eval a *
        hurwitzHarmonic n (List.replicate k 1) a := by
  refine iteratedDeriv_ascPochhammer_eval k n a fun m _ hzero ↦ ?_
  exact ha (-m) (by push_cast; linarith)

/-- Kaneko--Wang--Xu--Zhao $k$-th derivative formula for the reciprocal rising Pochhammer
polynomial:
$\frac{d^k}{da^k} \frac{1}{(1 - a)_n} = \frac{k!}{(1 - a)_n}\,\zeta_n^\star(\{1\}_k; 1 - a)$
whenever $(1 - a)_n \ne 0$. -/
theorem iteratedDeriv_inv_ascPochhammer_eval_one_sub (k n : ℕ) (a : ℝ)
    (ha : ∀ m : ℕ, m < n → (m : ℝ) + 1 - a ≠ 0) :
    iteratedDeriv k (fun x : ℝ ↦ ((ascPochhammer ℝ n).eval (1 - x))⁻¹) a =
      (k.factorial : ℝ) * ((ascPochhammer ℝ n).eval (1 - a))⁻¹ *
        hurwitzHarmonicStar n (List.replicate k 1) (1 - a) := by
  induction n generalizing k with
  | zero =>
    simp only [ascPochhammer_zero, Polynomial.eval_one, inv_one, mul_one]
    cases k with
    | zero => simp
    | succ k =>
      rw [iteratedDeriv_const, hurwitzHarmonicStar_zero_of_ne_nil (by simp)]
      simp
  | succ n ih =>
    have ha_n : ∀ j : ℕ, j < n → (j : ℝ) + 1 - a ≠ 0 :=
      fun j hj ↦ ha j (Nat.lt_succ_of_lt hj)
    have hna : (n : ℝ) + 1 - a ≠ 0 := ha n (Nat.lt_succ_self n)
    have hpoch_ne : (ascPochhammer ℝ (n + 1)).eval (1 - a) ≠ 0 := by
      refine ascPochhammer_eval_ne_zero_of_forall fun m hm ↦ ?_
      have hm' := ha m hm
      intro h0
      apply hm'
      linarith
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun x : ℝ ↦ ((ascPochhammer ℝ (n + 1)).eval (1 - x))⁻¹) a :=
      contDiffAt_inv_ascPochhammer_one_sub (n + 1) hpoch_ne
    have hev : (fun x : ℝ ↦
          ((ascPochhammer ℝ (n + 1)).eval (1 - x))⁻¹ * ((-1 : ℝ) * x + ((n : ℝ) + 1))) =ᶠ[𝓝 a]
        fun x : ℝ ↦ ((ascPochhammer ℝ n).eval (1 - x))⁻¹ := by
      have hopen : IsOpen {x : ℝ | (n : ℝ) + 1 - x ≠ 0} :=
        isOpen_ne.preimage (continuous_const.sub continuous_id)
      filter_upwards [hopen.mem_nhds hna] with x hx
      have hx' : (n : ℝ) + 1 - x ≠ 0 := hx
      rw [ascPochhammer_succ_eval, mul_inv]
      have hfac : 1 - x + (n : ℝ) = (-1 : ℝ) * x + ((n : ℝ) + 1) := by ring
      rw [hfac]
      have hfac_ne : (-1 : ℝ) * x + ((n : ℝ) + 1) ≠ 0 := by
        intro h0
        apply hx'
        linarith
      rw [mul_assoc, inv_mul_cancel₀ hfac_ne, mul_one]
    induction k with
    | zero => simp
    | succ m ihm =>
      have hderiv_eq : iteratedDeriv (m + 1)
          (fun x : ℝ ↦
            ((ascPochhammer ℝ (n + 1)).eval (1 - x))⁻¹ * ((-1 : ℝ) * x + ((n : ℝ) + 1))) a =
          iteratedDeriv (m + 1) (fun x : ℝ ↦ ((ascPochhammer ℝ n).eval (1 - x))⁻¹) a :=
        hev.iteratedDeriv_eq (m + 1)
      have hcd_m : ContDiffAt ℝ (m + 1)
          (fun x : ℝ ↦ ((ascPochhammer ℝ (n + 1)).eval (1 - x))⁻¹) a :=
        hcd.of_le (by exact_mod_cast le_top)
      rw [iteratedDeriv_succ_mul_affine _ (-1) ((n : ℝ) + 1) a m hcd_m,
        ih (m + 1) ha_n, ihm] at hderiv_eq
      have hinv_eq : ((ascPochhammer ℝ n).eval (1 - a))⁻¹ =
          ((ascPochhammer ℝ (n + 1)).eval (1 - a))⁻¹ * ((n : ℝ) + 1 - a) := by
        rw [ascPochhammer_succ_eval, mul_inv]
        have hfac : 1 - a + (n : ℝ) = (n : ℝ) + 1 - a := by ring
        rw [hfac, mul_assoc, inv_mul_cancel₀ hna, mul_one]
      have hrec := hurwitzHarmonicStar_succ_replicate_one n (Nat.succ_pos m) (1 - a)
      rw [show (m + 1) - 1 = m from Nat.add_sub_cancel m 1] at hrec
      apply mul_left_cancel₀ hna
      rw [hrec]
      have h1 : (-1 : ℝ) * a + ((n : ℝ) + 1) = (n : ℝ) + 1 - a := by ring
      have h2 : (n : ℝ) + (1 - a) = (n : ℝ) + 1 - a := by ring
      have hfac : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hm1_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_succ m
      rw [h1, hinv_eq, hfac, hm1_cast] at hderiv_eq
      rw [h2, hfac]
      have hderiv_eq' : ((n : ℝ) + 1 - a) *
          iteratedDeriv (m + 1) (fun x : ℝ ↦ ((ascPochhammer ℝ (n + 1)).eval (1 - x))⁻¹) a =
          ((m : ℝ) + 1) * (m.factorial : ℝ) *
            ((ascPochhammer ℝ (n + 1)).eval (1 - a))⁻¹ * ((n : ℝ) + 1 - a) *
            hurwitzHarmonicStar n (List.replicate (m + 1) 1) (1 - a) +
          ((m : ℝ) + 1) * (m.factorial : ℝ) *
            ((ascPochhammer ℝ (n + 1)).eval (1 - a))⁻¹ *
            hurwitzHarmonicStar (n + 1) (List.replicate m 1) (1 - a) := by
        linear_combination hderiv_eq
      rw [hderiv_eq']
      field_simp [hna]

/-- Kaneko--Wang--Xu--Zhao $k$-th derivative formula for $(1 - a)_n^{-1}$ under
$(1 - a)_n \ne 0$. -/
theorem iteratedDeriv_inv_ascPochhammer_eval_one_sub_of_ne_zero (k n : ℕ) (a : ℝ)
    (ha : (ascPochhammer ℝ n).eval (1 - a) ≠ 0) :
    iteratedDeriv k (fun x : ℝ ↦ ((ascPochhammer ℝ n).eval (1 - x))⁻¹) a =
      (k.factorial : ℝ) * ((ascPochhammer ℝ n).eval (1 - a))⁻¹ *
        hurwitzHarmonicStar n (List.replicate k 1) (1 - a) := by
  refine iteratedDeriv_inv_ascPochhammer_eval_one_sub k n a fun m hm hzero ↦ ?_
  exact forall_add_ne_zero_of_ascPochhammer_ne_zero ha m hm (by linarith)

/-- Kaneko--Wang--Xu--Zhao $k$-th derivative formula for $(1 - a)_n^{-1}$ for any non-integer
$a$. -/
theorem iteratedDeriv_inv_ascPochhammer_eval_one_sub_of_ne_int (k n : ℕ) (a : ℝ)
    (ha : ∀ m : ℤ, a ≠ m) :
    iteratedDeriv k (fun x : ℝ ↦ ((ascPochhammer ℝ n).eval (1 - x))⁻¹) a =
      (k.factorial : ℝ) * ((ascPochhammer ℝ n).eval (1 - a))⁻¹ *
        hurwitzHarmonicStar n (List.replicate k 1) (1 - a) := by
  refine iteratedDeriv_inv_ascPochhammer_eval_one_sub k n a fun m _ hzero ↦ ?_
  exact ha (m + 1) (by push_cast; linarith)

end PochhammerDerivatives

/-! ### Bounded-Variation Alternating Series Convergence Helpers -/

section AlternatingSeries

/-- Algebraic summation-by-parts identity for alternating partial sums:
$2 \sum_{n=1}^N (-1)^{n-1} c_n = c_1 - (-1)^N c_N + \sum_{n=1}^{N-1} (-1)^{n-1}(c_n - c_{n+1})$
for $N \ge 1$. -/
theorem two_smul_sum_Icc_neg_one_pow {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : ℕ → E) {N : ℕ} (hN : 1 ≤ N) :
    (2 : ℝ) • (∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n - 1) • c n) =
      c 1 - (-1 : ℝ) ^ N • c N +
        ∑ n ∈ Finset.Icc 1 (N - 1), (-1 : ℝ) ^ (n - 1) • (c n - c (n + 1)) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
  clear hN
  induction M with
  | zero =>
    rw [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self,
      Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, add_zero, pow_zero, one_smul,
      pow_one, neg_smul, sub_neg_eq_add, two_smul, one_smul]
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1 + 1), smul_add, ih]
    have hD : (∑ n ∈ Finset.Icc 1 (M + 1 + 1 - 1),
          (-1 : ℝ) ^ (n - 1) • (c n - c (n + 1))) =
        (∑ n ∈ Finset.Icc 1 (M + 1 - 1), (-1 : ℝ) ^ (n - 1) • (c n - c (n + 1))) +
          (-1 : ℝ) ^ M • (c (M + 1) - c (M + 1 + 1)) := by
      have h1 : M + 1 + 1 - 1 = M + 1 := by omega
      have h2 : M + 1 - 1 = M := by omega
      rw [h1, h2, Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1), Nat.add_sub_cancel]
    rw [hD, Nat.add_sub_cancel]
    have hpow1 : (-1 : ℝ) ^ (M + 1) = -((-1 : ℝ) ^ M) := by
      rw [pow_succ]
      ring
    have hpow2 : (-1 : ℝ) ^ (M + 1 + 1) = (-1 : ℝ) ^ M := by
      rw [pow_succ, pow_succ]
      ring
    have hsub : M + 1 + 1 - 1 = M + 1 := by omega
    rw [hsub, hpow1, hpow2]
    module

private lemma sum_Icc_neg_one_pow_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : ℕ → E) (M K : ℕ) :
    (∑ n ∈ Finset.Icc 1 (M + K), (-1 : ℝ) ^ (n - 1) • c n) -
        (∑ n ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (n - 1) • c n) =
      (-1 : ℝ) ^ M • ∑ k ∈ Finset.Icc 1 K, (-1 : ℝ) ^ (k - 1) • c (M + k) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [← add_assoc, Finset.sum_Icc_succ_top (by omega : 1 ≤ M + K + 1),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 1), smul_add, smul_smul, ← pow_add,
      Nat.add_sub_cancel, Nat.add_sub_cancel, add_sub_right_comm, ih, add_assoc M K 1]

private lemma sum_Icc_shift_eq_range_sub (b : ℕ → ℝ) (M : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    (∑ k ∈ Finset.Icc 1 (K - 1), b (M + k - 1)) =
      (∑ j ∈ Finset.range (M + K - 1), b j) - ∑ j ∈ Finset.range M, b j := by
  obtain ⟨K', rfl⟩ := Nat.exists_eq_add_of_le' hK
  clear hK
  induction K' with
  | zero => simp
  | succ K' ih =>
    have h1 : M + (K' + 1 + 1) - 1 = (M + (K' + 1) - 1) + 1 := by omega
    have h2 : K' + 1 + 1 - 1 = K' + 1 := by omega
    have h0 : K' + 1 - 1 = K' := by omega
    have h3 : M + (K' + 1) - 1 = M + K' := by omega
    rw [h0, h3] at ih
    rw [h1, h2, Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega : 1 ≤ K' + 1),
      h3, ih]
    ring

/-- Uniform bounded-variation Dirichlet/alternating series test: if $c_n(a) \to 0$ uniformly on $S$
and $\sup_{a \in S} \|c_{n+1}(a) - c_{n+2}(a)\| \le b_n$ for a summable sequence $(b_n)$, then
the partial sums $\sum_{n=1}^N (-1)^{n-1} c_n(a)$ converge uniformly on $S$. -/
theorem tendstoUniformlyOn_sum_Icc_neg_one_pow_of_summable_diff
    {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (c : ℕ → α → E) (S : Set α)
    (hc : TendstoUniformlyOn c 0 Filter.atTop S)
    (hdiff : ∃ b : ℕ → ℝ, Summable b ∧ ∀ n, ∀ a ∈ S, ‖c (n + 1) a - c (n + 2) a‖ ≤ b n) :
    ∃ L : α → E, TendstoUniformlyOn
      (fun N a ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n - 1) • c n a) L Filter.atTop S := by
  classical
  obtain ⟨b, hb_sum, hb_le⟩ := hdiff
  let F : ℕ → α → E := fun N a ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n - 1) • c n a
  have huc : UniformCauchySeqOn F Filter.atTop S := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hc (ε / 2) hε2)
    obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp (hb_sum.hasSum.tendsto_sum_nat).cauchySeq ε hε
    have hbound : ∀ M N : ℕ, max N₁ N₂ ≤ M → M ≤ N → ∀ a ∈ S, ‖F N a - F M a‖ < ε := by
      intro M N hMN_ge hMN a ha
      rcases eq_or_lt_of_le hMN with rfl | hlt
      · simpa using hε
      · obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_lt hlt
        have hK1 : 1 ≤ K + 1 := Nat.succ_pos K
        have hshift : F (M + (K + 1)) a - F M a =
            (-1 : ℝ) ^ M • ∑ k ∈ Finset.Icc 1 (K + 1), (-1 : ℝ) ^ (k - 1) • c (M + k) a :=
          sum_Icc_neg_one_pow_sub (fun n ↦ c n a) M (K + 1)
        have hsbp := two_smul_sum_Icc_neg_one_pow (fun k ↦ c (M + k) a) hK1
        have hsbp' : (2 : ℝ) • (∑ k ∈ Finset.Icc 1 (K + 1), (-1 : ℝ) ^ (k - 1) • c (M + k) a) =
            c (M + 1) a - (-1 : ℝ) ^ (K + 1) • c (M + (K + 1)) a +
              ∑ k ∈ Finset.Icc 1 K,
                (-1 : ℝ) ^ (k - 1) • (c (M + k) a - c (M + k + 1) a) := by
          simpa only [Nat.add_sub_cancel, add_assoc] using hsbp
        have hnorm_eq : 2 * ‖F (M + (K + 1)) a - F M a‖ =
            ‖c (M + 1) a - (-1 : ℝ) ^ (K + 1) • c (M + (K + 1)) a +
              ∑ k ∈ Finset.Icc 1 K,
                (-1 : ℝ) ^ (k - 1) • (c (M + k) a - c (M + k + 1) a)‖ := by
          rw [← hsbp', hshift, norm_smul, norm_smul, Real.norm_of_nonneg zero_le_two,
            Real.norm_eq_abs, abs_neg_one_pow, one_mul]
        have htri : ‖c (M + 1) a - (-1 : ℝ) ^ (K + 1) • c (M + (K + 1)) a +
              ∑ k ∈ Finset.Icc 1 K,
                (-1 : ℝ) ^ (k - 1) • (c (M + k) a - c (M + k + 1) a)‖ ≤
            ‖c (M + 1) a‖ + ‖c (M + (K + 1)) a‖ +
              ∑ k ∈ Finset.Icc 1 K, ‖c (M + k) a - c (M + k + 1) a‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · refine (norm_sub_le _ _).trans_eq ?_
            rw [norm_smul, Real.norm_eq_abs, abs_neg_one_pow, one_mul]
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
            rw [norm_smul, Real.norm_eq_abs, abs_neg_one_pow, one_mul]
        have hc1 : ‖c (M + 1) a‖ < ε / 2 := by
          have h := hN₁ (M + 1) (by omega) a ha
          simpa [dist_zero_left] using h
        have hc2 : ‖c (M + (K + 1)) a‖ < ε / 2 := by
          have h := hN₁ (M + (K + 1)) (by omega) a ha
          simpa [dist_zero_left] using h
        have hsum_le : (∑ k ∈ Finset.Icc 1 K, ‖c (M + k) a - c (M + k + 1) a‖) < ε := by
          have hN₂_inst := hN₂ (M + (K + 1) - 1) (by omega) M (by omega)
          rw [Real.dist_eq] at hN₂_inst
          calc
            (∑ k ∈ Finset.Icc 1 K, ‖c (M + k) a - c (M + k + 1) a‖) ≤
                ∑ k ∈ Finset.Icc 1 K, b (M + k - 1) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
              have hidx : c (M + k) a - c (M + k + 1) a =
                  c ((M + k - 1) + 1) a - c ((M + k - 1) + 2) a := by
                congr 2 <;> omega
              rw [hidx]
              exact hb_le (M + k - 1) a ha
            _ = (∑ j ∈ Finset.range (M + (K + 1) - 1), b j) - ∑ j ∈ Finset.range M, b j := by
              simpa [Nat.add_sub_cancel] using sum_Icc_shift_eq_range_sub b M hK1
            _ ≤ |(∑ j ∈ Finset.range (M + (K + 1) - 1), b j) - ∑ j ∈ Finset.range M, b j| :=
              le_abs_self _
            _ < ε := hN₂_inst
        have h2norm : 2 * ‖F (M + K + 1) a - F M a‖ < 2 * ε := by
          rw [add_assoc M K 1]
          linarith
        linarith
    refine ⟨max N₁ N₂, fun M hM N hN a ha ↦ ?_⟩
    rcases le_total M N with hMN | hNM
    · rw [dist_comm, dist_eq_norm]
      exact hbound M N hM hMN a ha
    · rw [dist_eq_norm]
      exact hbound N M hN hNM a ha
  have hpt : ∀ a ∈ S, ∃ l : E, Filter.Tendsto (fun N ↦ F N a) Filter.atTop (nhds l) :=
    fun a ha ↦ cauchySeq_tendsto_of_complete (huc.cauchySeq ha)
  let L : α → E := fun a ↦ if ha : a ∈ S then Classical.choose (hpt a ha) else 0
  refine ⟨L, huc.tendstoUniformlyOn_of_tendsto fun a ha ↦ ?_⟩
  simp only [L, dite_eq_left ha]
  exact Classical.choose_spec (hpt a ha)

/-- Pointwise bounded-variation Dirichlet/alternating series test: if $c_n \to 0$ and
$\sum_n \|c_{n+1} - c_{n+2}\| < \infty$, then $\sum_{n=1}^N (-1)^{n-1} c_n$ converges. -/
theorem tendsto_sum_Icc_neg_one_pow_of_summable_diff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (c : ℕ → E)
    (hc : Filter.Tendsto c Filter.atTop (nhds 0))
    (hdiff : Summable (fun n : ℕ ↦ ‖c (n + 1) - c (n + 2)‖)) :
    ∃ L : E, Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n - 1) • c n)
      Filter.atTop (nhds L) := by
  have hc_unif : TendstoUniformlyOn (fun n (_ : Unit) ↦ c n) 0 Filter.atTop Set.univ := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hc ε hε)] with n hn _ _
    simpa [dist_comm] using hn
  obtain ⟨L, hL⟩ := tendstoUniformlyOn_sum_Icc_neg_one_pow_of_summable_diff
    (fun n (_ : Unit) ↦ c n) Set.univ hc_unif ⟨_, hdiff, fun _ _ _ ↦ le_rfl⟩
  exact ⟨L (), hL.tendsto_at (Set.mem_univ ())⟩

end AlternatingSeries

end Papers.arxiv_2510_09052
