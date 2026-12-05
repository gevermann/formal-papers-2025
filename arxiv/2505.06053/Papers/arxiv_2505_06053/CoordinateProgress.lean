module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rustem Islamov, Yarden As, Ilyas Fatkhullin,
   "Safe-EF: Error Feedback for Nonsmooth Constrained Optimization", arXiv:2505.06053 (v1),
   https://arxiv.org/abs/2505.06053v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06053.AlgorithmDefs
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Coordinate Support Progression and Rand-K Sparsification

Formalization of coordinate support progression $\mathrm{prog}$ (Appendix E.1 of
`arXiv:2505.06053v1`) and the unscaled Rand-$K$ coordinate sparsification distribution wrapped
from `Optimization.randKMeasure` (`PaperLib.Optimization.Compression.RandK`), all inside
`namespace Papers.arxiv_2505_06053`:

1. **Coordinate support progression (`CoordSupportProg`)**: `coordSupportProg`,
   `coordSupportProgSet`, span/sum bounds, and
   `coordSupportProg_coordMaskCompressor_le_of_notMem`.
2. **Rand-$K$ compressor (`RandKCompressor`)**: `randKMeasure d K`,
   `randKMeasure_eq_optimization`, `isProbabilityMeasure_randKMeasure`,
   `randKMeasure_real_mem` ($K / d$), `randKMeasure_real_notMem`,
   `integral_ite_mem_randKMeasure`, `integral_norm_coordMaskCompressor_sub_self_sq_randKMeasure`,
   and `isRandContractiveCompressor_randK`.

## Formalization Notes
None.
-/

public section

open Finset BigOperators MeasureTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2505_06053

/-! ### 1. Coordinate support progression $\mathrm{prog}(x)$ and $\mathrm{prog}(S)$ -/

section CoordSupportProg

variable {d : ℕ}

/-- Coordinate support progression $\mathrm{prog}(x)$ on `EuclideanSpace ℝ (Fin d)`: `0` if
$x = 0$, else the largest 1-based index $j + 1$ with $x_j \neq 0$. -/
noncomputable def coordSupportProg (x : EuclideanSpace ℝ (Fin d)) : ℕ :=
  if x = 0 then 0 else (Finset.univ.filter fun j : Fin d ↦ x j ≠ 0).sup fun j ↦ j.1 + 1

/-- Definitional unfolding of `coordSupportProg`. -/
theorem coordSupportProg_def (x : EuclideanSpace ℝ (Fin d)) :
    coordSupportProg x =
      if x = 0 then 0 else (Finset.univ.filter fun j : Fin d ↦ x j ≠ 0).sup fun j ↦ j.1 + 1 := by
  unfold coordSupportProg; rfl

/-- `coordSupportProg x` equals the supremum of `j.1 + 1` over nonzero coordinates of `x`. -/
theorem coordSupportProg_eq_sup (x : EuclideanSpace ℝ (Fin d)) :
    coordSupportProg x = (Finset.univ.filter fun j : Fin d ↦ x j ≠ 0).sup fun j ↦ j.1 + 1 := by
  rw [coordSupportProg_def]; split_ifs with hx <;> [subst hx; rfl]; simp

@[simp, grind =] theorem coordSupportProg_zero :
    coordSupportProg (0 : EuclideanSpace ℝ (Fin d)) = 0 := by simp [coordSupportProg_def]

/-- `coordSupportProg x ≤ k` iff every nonzero coordinate `j` of `x` satisfies `j.1 + 1 ≤ k`. -/
theorem coordSupportProg_le_iff {x : EuclideanSpace ℝ (Fin d)} {k : ℕ} :
    coordSupportProg x ≤ k ↔ ∀ j : Fin d, x j ≠ 0 → j.1 + 1 ≤ k := by
  rw [coordSupportProg_eq_sup, Finset.sup_le_iff]; simp

/-- Any nonzero coordinate `j` of `x` satisfies `j.1 + 1 ≤ coordSupportProg x`. -/
theorem add_one_le_coordSupportProg_of_ne_zero {x : EuclideanSpace ℝ (Fin d)} {j : Fin d}
    (hj : x j ≠ 0) : j.1 + 1 ≤ coordSupportProg x :=
  coordSupportProg_le_iff.mp le_rfl j hj

/-- Any nonzero coordinate `j` of `x` satisfies `j.1 < coordSupportProg x`. -/
theorem lt_coordSupportProg_of_ne_zero {x : EuclideanSpace ℝ (Fin d)} {j : Fin d}
    (hj : x j ≠ 0) : j.1 < coordSupportProg x :=
  Nat.lt_of_succ_le (add_one_le_coordSupportProg_of_ne_zero hj)

/-- If `coordSupportProg x ≤ k` and `k ≤ j.1`, then `x j = 0`. -/
theorem eq_zero_of_coordSupportProg_le {x : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (hx : coordSupportProg x ≤ k) {j : Fin d} (hj : k ≤ j.1) : x j = 0 := by
  by_contra hne; have := coordSupportProg_le_iff.mp hx j hne; omega

/-- Coordinate support progression is bounded above by the ambient dimension `d`. -/
theorem coordSupportProg_le_dim (x : EuclideanSpace ℝ (Fin d)) : coordSupportProg x ≤ d :=
  coordSupportProg_le_iff.mpr fun j _ ↦ j.isLt

@[simp, grind =] theorem coordSupportProg_neg (x : EuclideanSpace ℝ (Fin d)) :
    coordSupportProg (-x) = coordSupportProg x := by
  apply le_antisymm <;> rw [coordSupportProg_le_iff] <;> intro j hj
  · exact add_one_le_coordSupportProg_of_ne_zero (by simpa using hj)
  · exact add_one_le_coordSupportProg_of_ne_zero (by simpa [neg_eq_zero] using hj)

/-- Scalar multiplication does not increase `coordSupportProg`. -/
theorem coordSupportProg_smul_le (a : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    coordSupportProg (a • x) ≤ coordSupportProg x :=
  coordSupportProg_le_iff.mpr fun _ hj ↦
    add_one_le_coordSupportProg_of_ne_zero fun h0 ↦ hj (by simp [PiLp.smul_apply, h0])

/-- Addition bound `coordSupportProg (x + y) ≤ max (coordSupportProg x) (coordSupportProg y)`. -/
theorem coordSupportProg_add_le (x y : EuclideanSpace ℝ (Fin d)) :
    coordSupportProg (x + y) ≤ max (coordSupportProg x) (coordSupportProg y) := by
  refine coordSupportProg_le_iff.mpr fun j hj ↦ ?_
  by_cases hx : x j = 0
  · exact le_max_of_le_right
      (add_one_le_coordSupportProg_of_ne_zero fun h0 ↦ hj (by simp [PiLp.add_apply, hx, h0]))
  · exact le_max_of_le_left (add_one_le_coordSupportProg_of_ne_zero hx)

/-- Subtraction bound for `coordSupportProg (x - y)`. -/
theorem coordSupportProg_sub_le (x y : EuclideanSpace ℝ (Fin d)) :
    coordSupportProg (x - y) ≤ max (coordSupportProg x) (coordSupportProg y) := by
  rw [sub_eq_add_neg]; simpa [coordSupportProg_neg] using coordSupportProg_add_le x (-y)

/-- Finite sums satisfy `coordSupportProg (∑ i ∈ s, f i) ≤ s.sup (coordSupportProg ∘ f)`. -/
theorem coordSupportProg_sum_le {ι : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin d)) :
    coordSupportProg (∑ i ∈ s, f i) ≤ s.sup fun i ↦ coordSupportProg (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (coordSupportProg_add_le (f a) (∑ i ∈ s, f i)).trans (max_le_max_left _ ih)

/-- Set-level coordinate support progression $\mathrm{prog}(S) = \sup_{x \in S} \mathrm{prog}(x)$
on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def coordSupportProgSet (S : Set (EuclideanSpace ℝ (Fin d))) : ℕ :=
  sSup (coordSupportProg '' S)

/-- Definitional unfolding of `coordSupportProgSet`. -/
theorem coordSupportProgSet_def (S : Set (EuclideanSpace ℝ (Fin d))) :
    coordSupportProgSet S = sSup (coordSupportProg '' S) := by
  unfold coordSupportProgSet; rfl

/-- The image of any set under `coordSupportProg` is bounded above by `d`. -/
theorem bddAbove_coordSupportProg_image (S : Set (EuclideanSpace ℝ (Fin d))) :
    BddAbove (coordSupportProg '' S) :=
  ⟨d, by rintro _ ⟨x, _, rfl⟩; exact coordSupportProg_le_dim x⟩

@[simp, grind =] theorem coordSupportProgSet_empty :
    coordSupportProgSet (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  simp [coordSupportProgSet_def]

@[simp, grind =] theorem coordSupportProgSet_singleton (x : EuclideanSpace ℝ (Fin d)) :
    coordSupportProgSet ({x} : Set (EuclideanSpace ℝ (Fin d))) = coordSupportProg x := by
  simp [coordSupportProgSet_def]

/-- Element bound `x ∈ S → coordSupportProg x ≤ coordSupportProgSet S`. -/
theorem le_coordSupportProgSet {S : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ S) : coordSupportProg x ≤ coordSupportProgSet S :=
  le_csSup (bddAbove_coordSupportProg_image S) ⟨x, hx, rfl⟩

/-- `coordSupportProgSet S ≤ k` iff every `x ∈ S` satisfies `coordSupportProg x ≤ k`. -/
theorem coordSupportProgSet_le_iff {S : Set (EuclideanSpace ℝ (Fin d))} {k : ℕ} :
    coordSupportProgSet S ≤ k ↔ ∀ x ∈ S, coordSupportProg x ≤ k := by
  refine ⟨fun h x hx ↦ (le_coordSupportProgSet hx).trans h, fun h ↦ ?_⟩
  by_cases hS : S.Nonempty
  · exact csSup_le (hS.image coordSupportProg) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)
  · simp [coordSupportProgSet_def, Set.not_nonempty_iff_eq_empty.mp hS]

/-- Set-level coordinate support progression is bounded above by `d`. -/
theorem coordSupportProgSet_le_dim (S : Set (EuclideanSpace ℝ (Fin d))) :
    coordSupportProgSet S ≤ d :=
  coordSupportProgSet_le_iff.mpr fun x _ ↦ coordSupportProg_le_dim x

/-- Monotonicity of `coordSupportProgSet` under set inclusion. -/
theorem coordSupportProgSet_mono {S T : Set (EuclideanSpace ℝ (Fin d))} (hST : S ⊆ T) :
    coordSupportProgSet S ≤ coordSupportProgSet T :=
  coordSupportProgSet_le_iff.mpr fun _ hx ↦ le_coordSupportProgSet (hST hx)

@[simp, grind =] theorem coordSupportProgSet_union (S T : Set (EuclideanSpace ℝ (Fin d))) :
    coordSupportProgSet (S ∪ T) = max (coordSupportProgSet S) (coordSupportProgSet T) :=
  le_antisymm (coordSupportProgSet_le_iff.mpr fun _ hx ↦ hx.elim
    (fun hS ↦ le_max_of_le_left (le_coordSupportProgSet hS))
    (fun hT ↦ le_max_of_le_right (le_coordSupportProgSet hT)))
    (max_le (coordSupportProgSet_mono Set.subset_union_left)
      (coordSupportProgSet_mono Set.subset_union_right))

/-- For a finite set `s`, `coordSupportProgSet (s : Set _)` equals `s.sup coordSupportProg`. -/
theorem coordSupportProgSet_finset_eq_sup (s : Finset (EuclideanSpace ℝ (Fin d))) :
    coordSupportProgSet (s : Set (EuclideanSpace ℝ (Fin d))) = s.sup coordSupportProg :=
  le_antisymm (coordSupportProgSet_le_iff.mpr fun _ hx ↦
      Finset.le_sup (f := coordSupportProg) (Finset.mem_coe.mp hx))
    (Finset.sup_le fun _ hx ↦ le_coordSupportProgSet (Finset.mem_coe.mpr hx))

/-- Linear span preserves the set-level coordinate support progression bound. -/
theorem coordSupportProg_span_le {S : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Submodule.span ℝ S) :
    coordSupportProg x ≤ coordSupportProgSet S := by
  induction hx using Submodule.span_induction with
  | mem _ hy => exact le_coordSupportProgSet hy
  | zero => simp
  | add _ _ _ _ hu hv => exact (coordSupportProg_add_le _ _).trans (max_le hu hv)
  | smul _ _ _ hu => exact (coordSupportProg_smul_le _ _).trans hu

/-- Coordinate-mask compression never increases `coordSupportProg`. -/
theorem coordSupportProg_coordMaskCompressor_le (S : Finset (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    coordSupportProg (coordMaskCompressor S x) ≤ coordSupportProg x := by
  refine coordSupportProg_le_iff.mpr fun j hj ↦ ?_
  rw [coordMaskCompressor_apply] at hj; split_ifs at hj
  · exact add_one_le_coordSupportProg_of_ne_zero hj
  · exact (hj rfl).elim

/-- If `coordSupportProg x ≤ k + 1` and `⟨k, hk⟩ ∉ S`, then
`coordSupportProg (coordMaskCompressor S x) ≤ k`. -/
theorem coordSupportProg_coordMaskCompressor_le_of_notMem {k : ℕ} {S : Finset (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hx : coordSupportProg x ≤ k + 1) (hk : k < d)
    (hnot : ⟨k, hk⟩ ∉ S) : coordSupportProg (coordMaskCompressor S x) ≤ k := by
  refine coordSupportProg_le_iff.mpr fun j hj ↦ ?_
  rw [coordMaskCompressor_apply] at hj; split_ifs at hj with hmem
  · have := coordSupportProg_le_iff.mp hx j hj
    have : j.1 ≠ k := fun heq ↦ hnot ((Fin.ext heq : j = ⟨k, hk⟩) ▸ hmem); omega
  · exact (hj rfl).elim

end CoordSupportProg

/-! ### 2. Rand-$K$ compression operator on `EuclideanSpace ℝ (Fin d)` -/

section RandKCompressor

/-- Uniform distribution `randKMeasure d K` over all `K`-element subsets of `Fin d` (wrapping
`Optimization.randKMeasure` when `K ≤ d`, and `0` otherwise). -/
noncomputable def randKMeasure (d K : ℕ) : Measure (Finset (Fin d)) :=
  if h : K ≤ d then Optimization.randKMeasure (Fin d) (k := K) (by simpa using h) else 0

/-- Definitional unfolding of `randKMeasure`. -/
theorem randKMeasure_def (d K : ℕ) :
    randKMeasure d K =
      if h : K ≤ d then Optimization.randKMeasure (Fin d) (k := K) (by simpa using h) else 0 := by
  unfold randKMeasure; rfl

/-- When `K ≤ d`, `randKMeasure d K` agrees with `Optimization.randKMeasure (Fin d)`. -/
theorem randKMeasure_eq_optimization {d K : ℕ} (hKd : K ≤ d) :
    randKMeasure d K = Optimization.randKMeasure (Fin d) (k := K) (by simpa using hKd) := by
  simp [randKMeasure_def, hKd]

/-- When `K ≤ d`, `randKMeasure d K` is a probability measure. -/
theorem isProbabilityMeasure_randKMeasure {d K : ℕ} (hKd : K ≤ d) :
    IsProbabilityMeasure (randKMeasure d K) := by
  rw [randKMeasure_eq_optimization hKd]
  exact Optimization.instIsProbabilityMeasureRandKMeasure (by simpa using hKd)

/-- For `K ≤ d`, `0 < d`, and `j : Fin d`, `(randKMeasure d K).real {S | j ∈ S} = K / d`. -/
theorem randKMeasure_real_mem {d K : ℕ} (hKd : K ≤ d) (hd : 0 < d) (j : Fin d) :
    (randKMeasure d K).real {S : Finset (Fin d) | j ∈ S} = (K : ℝ) / (d : ℝ) := by
  have : IsProbabilityMeasure (randKMeasure d K) := isProbabilityMeasure_randKMeasure hKd
  cases K with
  | zero =>
    have hzero : ∫ S : Finset (Fin d),
        ({T : Finset (Fin d) | j ∈ T} : Set (Finset (Fin d))).indicator (fun _ ↦ (1 : ℝ)) S
        ∂(Optimization.randKMeasure (Fin d) (k := 0) (by simp)) = 0 := by
      rw [Optimization.integral_randKMeasure]; simp
    rw [MeasureTheory.integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_one,
      ← randKMeasure_eq_optimization hKd] at hzero
    simpa using hzero
  | succ m =>
    let u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
    have hint := congrArg (EuclideanSpace.proj (𝕜 := ℝ) j)
      (Optimization.integral_randKApply (Nat.succ_pos m) (by simpa using hKd) u)
    rw [← (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm MeasureTheory.Integrable.of_finite]
      at hint
    have hpoint :
        (fun S : Finset (Fin d) ↦
          (EuclideanSpace.proj (𝕜 := ℝ) j) (Optimization.randKApply (Fin d) (m + 1) S u)) =
        fun S ↦ ((d : ℝ) / ((m + 1 : ℕ) : ℝ)) *
          ({T : Finset (Fin d) | j ∈ T} : Set (Finset (Fin d))).indicator (fun _ ↦ (1 : ℝ)) S := by
      ext S
      change Optimization.randKApply (Fin d) (m + 1) S u j = _
      rw [Optimization.randKApply_apply]
      by_cases hj : j ∈ S <;> simp [u, hj]
    rw [hpoint, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_one,
      ← randKMeasure_eq_optimization hKd] at hint
    have hrhs : (EuclideanSpace.proj (𝕜 := ℝ) j) u = 1 := by simp [u]
    have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    rw [hrhs] at hint
    field_simp [hm0, hd0] at hint ⊢
    linarith

/-- For `K ≤ d`, `0 < d`, and `j : Fin d`, `(randKMeasure d K).real {S | j ∉ S} = 1 - K / d`. -/
theorem randKMeasure_real_notMem {d K : ℕ} (hKd : K ≤ d) (hd : 0 < d) (j : Fin d) :
    (randKMeasure d K).real {S : Finset (Fin d) | j ∉ S} = 1 - (K : ℝ) / (d : ℝ) := by
  have : IsProbabilityMeasure (randKMeasure d K) := isProbabilityMeasure_randKMeasure hKd
  change (randKMeasure d K).real ({S : Finset (Fin d) | j ∈ S}ᶜ) = _
  rw [measureReal_compl MeasurableSet.of_discrete, randKMeasure_real_mem hKd hd j,
    Measure.real_def, measure_univ, ENNReal.toReal_one]

/-- Expectation of `if j ∈ S then a else b` under `randKMeasure d K`. -/
theorem integral_ite_mem_randKMeasure {d K : ℕ} (hKd : K ≤ d) (hd : 0 < d) (j : Fin d)
    (a b : ℝ) : (∫ S : Finset (Fin d), (if j ∈ S then a else b) ∂(randKMeasure d K)) =
      (K : ℝ) / (d : ℝ) * a + (1 - (K : ℝ) / (d : ℝ)) * b := by
  classical
  have : IsProbabilityMeasure (randKMeasure d K) := isProbabilityMeasure_randKMeasure hKd
  have hpoint : (fun S : Finset (Fin d) ↦ if j ∈ S then a else b) = fun S ↦
      ({T : Finset (Fin d) | j ∈ T} : Set (Finset (Fin d))).indicator (fun _ ↦ a) S +
        ({T : Finset (Fin d) | j ∉ T} : Set (Finset (Fin d))).indicator (fun _ ↦ b) S := by
    ext S; by_cases h : j ∈ S <;> simp [h]
  rw [hpoint, MeasureTheory.integral_add MeasureTheory.Integrable.of_finite
      MeasureTheory.Integrable.of_finite,
    MeasureTheory.integral_indicator_const a MeasurableSet.of_discrete,
    MeasureTheory.integral_indicator_const b MeasurableSet.of_discrete,
    smul_eq_mul, smul_eq_mul, randKMeasure_real_mem hKd hd j, randKMeasure_real_notMem hKd hd j]

/-- Expected squared compression error of `coordMaskCompressor · x` under `randKMeasure d K`:
$\mathbb{E}_S[\|\mathcal{C}_S(x) - x\|^2] = (1 - K / d)\|x\|^2$. -/
theorem integral_norm_coordMaskCompressor_sub_self_sq_randKMeasure {d K : ℕ}
    (hKd : K ≤ d) (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    (∫ S : Finset (Fin d), ‖coordMaskCompressor S x - x‖ ^ 2 ∂(randKMeasure d K)) =
      (1 - (K : ℝ) / (d : ℝ)) * ‖x‖ ^ 2 := by
  classical
  have : IsProbabilityMeasure (randKMeasure d K) := isProbabilityMeasure_randKMeasure hKd
  have hpoint : (fun S : Finset (Fin d) ↦ ‖coordMaskCompressor S x - x‖ ^ 2) =
      fun S ↦ ∑ j : Fin d, if j ∈ S then (0 : ℝ) else (x j) ^ 2 := by
    ext S; rw [norm_coordMaskCompressor_sub_self_sq]
    have hterm : (∑ j : Fin d, if j ∈ S then (0 : ℝ) else (x j) ^ 2) =
        ∑ j : Fin d, if j ∈ Sᶜ then (x j) ^ 2 else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j ∈ S <;> simp [hj]
    rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hpoint, MeasureTheory.integral_finsetSum Finset.univ
    (fun _ _ ↦ MeasureTheory.Integrable.of_finite)]
  have hsum : (∑ j : Fin d, ∫ S : Finset (Fin d),
        (if j ∈ S then (0 : ℝ) else (x j) ^ 2) ∂(randKMeasure d K)) =
      ∑ j : Fin d, (1 - (K : ℝ) / (d : ℝ)) * (x j) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_ite_mem_randKMeasure hKd hd j 0 ((x j) ^ 2), mul_zero, zero_add]
  rw [hsum, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- For `1 ≤ K ≤ d`, Rand-$K$ compression is a randomized $(K / d)$-contractive compressor. -/
theorem isRandContractiveCompressor_randK {d K : ℕ} (hK : 1 ≤ K) (hKd : K ≤ d) :
    IsRandContractiveCompressor ((K : ℝ) / (d : ℝ))
      (fun S : Finset (Fin d) ↦ coordMaskCompressor S) (randKMeasure d K) := by
  have hd : 0 < d := lt_of_lt_of_le Nat.zero_lt_one (hK.trans hKd)
  have : IsProbabilityMeasure (randKMeasure d K) := isProbabilityMeasure_randKMeasure hKd
  have hδ : (K : ℝ) / (d : ℝ) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hd)).mpr (Nat.cast_le.mpr hKd)⟩
  have hopt := Optimization.isContractiveCompressor_unscaled_randK (ι := Fin d) hK
    (by simpa using hKd)
  have heq :
      (fun (S : Finset (Fin d)) (u : EuclideanSpace ℝ (Fin d)) ↦
        ((K : ℝ) / (Fintype.card (Fin d) : ℝ)) • Optimization.randKApply (Fin d) K S u) =
      coordMaskCompressor := by
    funext S u
    rw [Optimization.unscaled_randKApply_eq hK (by simpa using hKd)]
    ext j
    simp [coordMaskCompressor_apply]
  have hopt' : Optimization.IsContractiveCompressor
      (fun S : Finset (Fin d) ↦ coordMaskCompressor S) (randKMeasure d K) ((K : ℝ) / (d : ℝ)) := by
    rw [randKMeasure_eq_optimization hKd, ← heq]
    simpa using hopt
  exact isRandContractiveCompressor_of_optimization hδ hopt'

end RandKCompressor

end Papers.arxiv_2505_06053
