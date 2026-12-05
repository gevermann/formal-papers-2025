module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheuk Yin Lee, Samy Tindel, "On the Fourier
   dimension of fractional Brownian graphs", arXiv:2510.09818, https://arxiv.org/abs/2510.09818v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09818.Defs
public import Papers.arxiv_2510_09818.SimplexDerivs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2510_09818.VarianceDerivatives

/-!
# Partial-Simplex Continuity and Coordinate Fubini Slicing

This module provides coordinate-wise Fubini slicing on `simplexDelta (N + 1) T` around any
coordinate `r : Fin (N + 1)` and partial-simplex smoothness of `fbmGaussianExp` needed for
inductive integration by parts on simplices (`arXiv:2510.09818v1`, `fourier-dim-4.tex`, Lemma
`lem:I[eps,G]`):

- `partialPositiveSimplex`, `continuousOn_iteratedPartialDeriv_fbmGaussianExp_slice`: continuity of
  iterated partial derivatives along a coordinate fiber.
- `simplexSliceLower`, `simplexSliceUpper`, `insertNth_mem_simplexDelta_iff`,
  `setIntegral_simplexDelta_succAbove`: coordinate-wise Fubini decomposition of
  `simplexDelta (N + 1) T`.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2510_09818

/-! ### 1. Partial-Simplex Continuity of Iterated Derivatives -/

section PartialSimplexContinuity

/-- Open region where coordinates `< pStar` are strictly positive and strictly ordered. -/
def partialPositiveSimplex (I pStar : ℕ) : Set (Fin I → ℝ) :=
  {s | (∀ i : Fin I, i.1 < pStar → 0 < s i) ∧
    (∀ i j : Fin I, i.1 < pStar → i < j → s i < s j)}

/-- Membership characterization for `partialPositiveSimplex I pStar`. -/
theorem mem_partialPositiveSimplex_iff {I pStar : ℕ} {s : Fin I → ℝ} :
    s ∈ partialPositiveSimplex I pStar ↔
      (∀ i : Fin I, i.1 < pStar → 0 < s i) ∧
        (∀ i j : Fin I, i.1 < pStar → i < j → s i < s j) := by
  rfl

private lemma isOpen_partialPositiveSimplex (I pStar : ℕ) :
    IsOpen (partialPositiveSimplex I pStar) := by
  have heq : partialPositiveSimplex I pStar =
      (⋂ i : {i : Fin I // i.1 < pStar}, {s : Fin I → ℝ | 0 < s i.1}) ∩
      (⋂ p : {p : Fin I × Fin I // p.1.1 < pStar ∧ p.1 < p.2},
        {s : Fin I → ℝ | s p.1.1 < s p.1.2}) := by
    ext s
    simp only [partialPositiveSimplex, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Subtype.forall, Prod.forall]
    exact ⟨fun ⟨h0, hm⟩ ↦ ⟨h0, fun i j hp ↦ hm i j hp.1 hp.2⟩,
      fun ⟨h0, hm⟩ ↦ ⟨h0, fun i j hp hij ↦ hm i j ⟨hp, hij⟩⟩⟩
  rw [heq]
  exact (isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i.1)).inter
    (isOpen_iInter_of_finite fun p ↦ isOpen_lt (continuous_apply p.1.1) (continuous_apply p.1.2))

private noncomputable def fbmVarKernelHead {I : ℕ} (H : ℝ) (a : Fin I → ℝ) (pStar : ℕ)
    (s : Fin I → ℝ) : ℝ :=
  -(∑ r, a r) *
      (∑ j ∈ Finset.univ.filter (fun j : Fin I ↦ j.1 < pStar), a j * (s j) ^ (2 * H)) +
    ∑ j ∈ Finset.univ.filter (fun j : Fin I ↦ j.1 < pStar), ∑ r : Fin I,
      if j < r then a j * a r * (s r - s j) ^ (2 * H) else 0

private noncomputable def fbmVarKernelTail {I : ℕ} (H : ℝ) (a : Fin I → ℝ) (pStar : ℕ)
    (s : Fin I → ℝ) : ℝ :=
  -(∑ r, a r) *
      (∑ j ∈ Finset.univ.filter (fun j : Fin I ↦ ¬ j.1 < pStar), a j * (s j) ^ (2 * H)) +
    ∑ j ∈ Finset.univ.filter (fun j : Fin I ↦ ¬ j.1 < pStar), ∑ r : Fin I,
      if j < r then a j * a r * (s r - s j) ^ (2 * H) else 0

private lemma fbmVarKernel_eq_head_add_tail {I : ℕ} {H : ℝ} (hH : H ≠ 0) (a : Fin I → ℝ)
    (pStar : ℕ) {s : Fin I → ℝ} (hs0 : ∀ i, 0 ≤ s i) (hsm : Monotone s) :
    fbmVarKernel H a s = fbmVarKernelHead H a pStar s + fbmVarKernelTail H a pStar s := by
  rw [fbmVarKernel_eq_of_nonneg hH a hs0 hsm]
  dsimp only [fbmVarKernelHead, fbmVarKernelTail]
  have h1 := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun j : Fin I ↦ j.1 < pStar) (f := fun j ↦ a j * (s j) ^ (2 * H))
  have h2 := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun j : Fin I ↦ j.1 < pStar)
    (f := fun j ↦ ∑ r : Fin I, if j < r then a j * a r * (s r - s j) ^ (2 * H) else 0)
  linear_combination (∑ r, a r) * h1 - h2

private lemma contDiffOn_fbmVarKernelHead {I : ℕ} (H : ℝ) (a : Fin I → ℝ) (pStar : ℕ) :
    ContDiffOn ℝ ⊤ (fbmVarKernelHead H a pStar) (partialPositiveSimplex I pStar) := by
  refine (contDiffOn_const.mul (ContDiffOn.sum fun j hj ↦ contDiffOn_const.mul ?_)).add
    (ContDiffOn.sum fun j hj ↦ ContDiffOn.sum fun r _ ↦ ?_)
  · exact (contDiff_apply ℝ (fun _ : Fin I ↦ ℝ) j).contDiffOn.rpow_const_of_ne
      fun s hs ↦ (hs.1 j (Finset.mem_filter.mp hj).2).ne'
  · by_cases hjr : j < r
    · simp only [hjr, ↓reduceIte]
      have hdiff : ContDiffOn ℝ ⊤ (fun s : Fin I → ℝ ↦ s r - s j)
          (partialPositiveSimplex I pStar) :=
        ((contDiff_apply ℝ (fun _ : Fin I ↦ ℝ) r).sub
          (contDiff_apply ℝ (fun _ : Fin I ↦ ℝ) j)).contDiffOn
      exact contDiffOn_const.mul
        (hdiff.rpow_const_of_ne fun s hs ↦
          (sub_pos.mpr (hs.2 j r (Finset.mem_filter.mp hj).2 hjr)).ne')
    · simp only [hjr, ↓reduceIte]; exact contDiffOn_const

private lemma contDiffOn_exp_fbmVarKernelHead {I : ℕ} (H : ℝ) (a : Fin I → ℝ) (pStar : ℕ) :
    ContDiffOn ℝ ⊤ (fun s ↦ Real.exp (2 * Real.pi ^ 2 * fbmVarKernelHead H a pStar s))
      (partialPositiveSimplex I pStar) :=
  (contDiffOn_const.mul (contDiffOn_fbmVarKernelHead H a pStar)).exp

private lemma continuous_fbmVarKernelTail {I : ℕ} {H : ℝ} (hH : 0 < H) (a : Fin I → ℝ)
    (pStar : ℕ) : Continuous (fbmVarKernelTail H a pStar) := by
  have h2H : 0 ≤ 2 * H := by linarith
  refine (continuous_const.mul (continuous_finsetSum _ fun j _ ↦ continuous_const.mul
    ((Real.continuous_rpow_const h2H).comp (continuous_apply j)))).add
    (continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun r _ ↦ ?_)
  by_cases hjr : j < r
  · simp only [hjr, ↓reduceIte]
    exact continuous_const.mul ((Real.continuous_rpow_const h2H).comp
      ((continuous_apply r).sub (continuous_apply j)))
  · simp only [hjr, ↓reduceIte]; exact continuous_const

private lemma iteratedPartialDeriv_fbmGaussianExp_partial {I : ℕ} {H : ℝ} (hH : 0 < H)
    (a : Fin I → ℝ) (pStar : ℕ) (L : List (Fin I)) (hL : ∀ k ∈ L, k.1 < pStar)
    {s₀ : Fin I → ℝ} (h0 : ∀ q : Fin I, pStar ≤ q.1 → 0 ≤ s₀ q)
    (hm : ∀ q₁ q₂ : Fin I, pStar ≤ q₁.1 → q₁ ≤ q₂ → s₀ q₁ ≤ s₀ q₂) :
    ∀ s ∈ partialPositiveSimplex I pStar ∩ {s | ∀ q : Fin I, pStar ≤ q.1 → s q = s₀ q},
      iteratedPartialDeriv L (fun y ↦ Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a y)) s =
        iteratedPartialDeriv L (fun y ↦ Real.exp (2 * Real.pi ^ 2 * fbmVarKernelHead H a pStar y))
          s * Real.exp (2 * Real.pi ^ 2 * fbmVarKernelTail H a pStar s₀) := by
  let S_slice := partialPositiveSimplex I pStar ∩ {s | ∀ q : Fin I, pStar ≤ q.1 → s q = s₀ q}
  have hslice_eq : ∀ y ∈ S_slice,
      Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a y) =
        Real.exp (2 * Real.pi ^ 2 * fbmVarKernelHead H a pStar y) *
          Real.exp (2 * Real.pi ^ 2 * fbmVarKernelTail H a pStar s₀) := fun y hy ↦ by
    have hy0 : ∀ i : Fin I, 0 ≤ y i := fun i ↦ by
      by_cases hi : i.1 < pStar
      · exact (hy.1.1 i hi).le
      · rw [hy.2 i (not_lt.mp hi)]; exact h0 i (not_lt.mp hi)
    have hym : Monotone y := fun i j hij ↦ by
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · by_cases hi : i.1 < pStar
        · exact (hy.1.2 i j hi hlt).le
        · have hj : pStar ≤ j.1 := by have := Fin.lt_def.mp hlt; omega
          rw [hy.2 i (not_lt.mp hi), hy.2 j hj]; exact hm i j (not_lt.mp hi) hij
    rw [fbmVarKernel_eq_head_add_tail hH.ne' a pStar hy0 hym, mul_add, Real.exp_add]
    congr 3; dsimp only [fbmVarKernelTail]
    refine congrArg₂ (· + · : ℝ → ℝ → ℝ)
      (congrArg (fun x : ℝ ↦ -(∑ r, a r) * x) (Finset.sum_congr rfl fun j hj ↦ ?_))
      (Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun r _ ↦ ?_)
    · rw [hy.2 j (not_lt.mp (Finset.mem_filter.mp hj).2)]
    · by_cases hjr : j < r
      · simp only [hjr, ↓reduceIte]
        have hj' : pStar ≤ j.1 := not_lt.mp (Finset.mem_filter.mp hj).2
        have hr' : pStar ≤ r.1 := by have := Fin.lt_def.mp hjr; omega
        rw [hy.2 j hj', hy.2 r hr']
      · simp [hjr]
  induction L with
  | nil => intro s hs; simpa [iteratedPartialDeriv_nil] using hslice_eq s hs
  | cons k L ih =>
    intro s hs
    have hk : k.1 < pStar := hL k (by simp)
    have hL' : ∀ r ∈ L, r.1 < pStar := fun r hr ↦ hL r (by simp [hr])
    have hev : ∀ᶠ t in 𝓝 (s k), Function.update s k t ∈ S_slice := by
      have hopen : ∀ᶠ t in 𝓝 (s k),
          Function.update s k t ∈ partialPositiveSimplex I pStar := by
        have hcont : ContinuousAt (fun t : ℝ ↦ Function.update s k t) (s k) :=
          (continuous_const.update k continuous_id).continuousAt
        exact hcont.preimage_mem_nhds ((isOpen_partialPositiveSimplex I pStar).mem_nhds
          (by simpa [Function.update_eq_self] using hs.1))
      filter_upwards [hopen] with t ht
      refine ⟨ht, fun q hq ↦ ?_⟩
      rw [Function.update_of_ne (fun h ↦ by subst h; omega), hs.2 q hq]
    have hderiv_eq : partialDeriv k
        (iteratedPartialDeriv L (fun y ↦ Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a y))) s =
        partialDeriv k
          (fun y ↦ iteratedPartialDeriv L
            (fun z ↦ Real.exp (2 * Real.pi ^ 2 * fbmVarKernelHead H a pStar z)) y *
              Real.exp (2 * Real.pi ^ 2 * fbmVarKernelTail H a pStar s₀)) s := by
      rw [partialDeriv_apply, partialDeriv_apply]
      exact Filter.EventuallyEq.deriv_eq (hev.mono fun t ht ↦ ih hL' _ ht)
    rw [iteratedPartialDeriv_cons, iteratedPartialDeriv_cons, hderiv_eq, partialDeriv_apply]
    have hdiff : DifferentiableAt ℝ
        (fun t : ℝ ↦ iteratedPartialDeriv L
          (fun z ↦ Real.exp (2 * Real.pi ^ 2 * fbmVarKernelHead H a pStar z))
          (Function.update s k t)) (s k) := by
      have hcd := contDiffOn_iteratedPartialDeriv_of_isOpen
        (isOpen_partialPositiveSimplex I pStar) (contDiffOn_exp_fbmVarKernelHead H a pStar) L
      have hd1 : DifferentiableAt ℝ (iteratedPartialDeriv L
          (fun z ↦ Real.exp (2 * Real.pi ^ 2 * fbmVarKernelHead H a pStar z)))
          (Function.update s k (s k)) := by
        rw [Function.update_eq_self]
        have hopen_nhds := (isOpen_partialPositiveSimplex I pStar).mem_nhds hs.1
        exact (hcd.contDiffAt hopen_nhds).differentiableAt (by simp)
      exact hd1.comp (s k) (hasDerivAt_update s k).differentiableAt
    rw [deriv_mul_const hdiff, partialDeriv_apply]

/-- Continuity of `iteratedPartialDeriv L (exp (2π² g_a))` on `partialPositiveSimplex I pStar`
intersected with nonnegative monotone tuples whenever `L` only differentiates indices `< pStar`. -/
theorem continuousOn_iteratedPartialDeriv_fbmGaussianExp_slice {I : ℕ} {H : ℝ} (hH : 0 < H)
    (a : Fin I → ℝ) (pStar : ℕ) (L : List (Fin I)) (hL : ∀ k ∈ L, k.1 < pStar) :
    ContinuousOn (iteratedPartialDeriv L (fun y ↦ Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a y)))
      (partialPositiveSimplex I pStar ∩ {s | (∀ i, 0 ≤ s i) ∧ Monotone s}) := by
  let g_cont : (Fin I → ℝ) → ℝ := fun s ↦
    iteratedPartialDeriv L (fun y ↦ Real.exp (2 * Real.pi ^ 2 * fbmVarKernelHead H a pStar y)) s *
      Real.exp (2 * Real.pi ^ 2 * fbmVarKernelTail H a pStar s)
  have hcont : ContinuousOn g_cont (partialPositiveSimplex I pStar) := by
    have h1 := (contDiffOn_iteratedPartialDeriv_of_isOpen
      (isOpen_partialPositiveSimplex I pStar)
      (contDiffOn_exp_fbmVarKernelHead H a pStar) L).continuousOn
    have h2 : Continuous (fun s : Fin I → ℝ ↦
        Real.exp (2 * Real.pi ^ 2 * fbmVarKernelTail H a pStar s)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_fbmVarKernelTail hH a pStar))
    exact h1.mul h2.continuousOn
  refine (hcont.mono Set.inter_subset_left).congr fun s hs ↦ ?_
  exact iteratedPartialDeriv_fbmGaussianExp_partial hH a pStar L hL
    (fun q _ ↦ hs.2.1 q) (fun q₁ q₂ _ hq ↦ hs.2.2 hq) s ⟨hs.1, fun _ _ ↦ rfl⟩

end PartialSimplexContinuity

/-! ### 2. Coordinate-Wise Fubini Slicing on `simplexDelta` -/

section SimplexFubini

/-- Lower slice endpoint `w_{r-1}` (or `0` when `r = 0`) for inserting coordinate `r`. -/
def simplexSliceLower {N : ℕ} (r : Fin (N + 1)) (w : Fin N → ℝ) : ℝ :=
  if _hr : 0 < r.1 then w ⟨r.1 - 1, by omega⟩ else 0

/-- Definitional unfolding lemma for `simplexSliceLower`. -/
theorem simplexSliceLower_def {N : ℕ} (r : Fin (N + 1)) (w : Fin N → ℝ) :
    simplexSliceLower r w = if _hr : 0 < r.1 then w ⟨r.1 - 1, by omega⟩ else 0 := by rfl

/-- Upper slice endpoint `w_r` (or `T` when `r = N`) for inserting coordinate `r`. -/
def simplexSliceUpper {N : ℕ} (r : Fin (N + 1)) (T : ℝ) (w : Fin N → ℝ) : ℝ :=
  if hr : r.1 < N then w ⟨r.1, hr⟩ else T

/-- Definitional unfolding lemma for `simplexSliceUpper`. -/
theorem simplexSliceUpper_def {N : ℕ} (r : Fin (N + 1)) (T : ℝ) (w : Fin N → ℝ) :
    simplexSliceUpper r T w = if hr : r.1 < N then w ⟨r.1, hr⟩ else T := by rfl

/-- Characterization of `Fin.insertNth r t w ∈ simplexDelta (N + 1) T`. -/
theorem insertNth_mem_simplexDelta_iff {N : ℕ} {T : ℝ} (r : Fin (N + 1))
    (w : Fin N → ℝ) (t : ℝ) :
    Fin.insertNth r t w ∈ simplexDelta (N + 1) T ↔
      w ∈ simplexDelta N T ∧ t ∈ Set.Ioo (simplexSliceLower r w) (simplexSliceUpper r T w) := by
  rw [mem_simplexDelta_iff, mem_simplexDelta_iff]
  refine ⟨fun ⟨h0, hT, hm⟩ ↦ ⟨⟨fun j ↦ ?_, fun j ↦ ?_, fun j₁ j₂ hj ↦ ?_⟩, ⟨?_, ?_⟩⟩,
    fun ⟨⟨hw0, hwT, hwm⟩, ⟨ht_lo, ht_hi⟩⟩ ↦ ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩⟩
  · simpa [Fin.insertNth_apply_succAbove] using h0 (r.succAbove j)
  · simpa [Fin.insertNth_apply_succAbove] using hT (r.succAbove j)
  · simpa [Fin.insertNth_apply_succAbove] using hm (r.succAbove_lt_succAbove_iff.mpr hj)
  · dsimp only [simplexSliceLower]; split_ifs with hr
    · let idx : Fin N := ⟨r.1 - 1, by omega⟩
      have hsucc : r.succAbove idx = ⟨r.1 - 1, by omega⟩ :=
        Fin.succAbove_of_castSucc_lt r (i := idx) (Fin.mk_lt_mk.mpr (by dsimp [idx]; omega))
      have hlt : r.succAbove idx < r := by rw [hsucc]; exact Fin.mk_lt_mk.mpr (by omega)
      have h1 := hm hlt
      rwa [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] at h1
    · simpa [Fin.insertNth_apply_same] using h0 r
  · dsimp only [simplexSliceUpper]; split_ifs with hr
    · let idx : Fin N := ⟨r.1, hr⟩
      have hsucc : r.succAbove idx = ⟨r.1 + 1, by omega⟩ :=
        Fin.succAbove_of_le_castSucc r (i := idx) (Fin.mk_le_mk.mpr le_rfl)
      have hlt : r < r.succAbove idx := by rw [hsucc]; exact Fin.mk_lt_mk.mpr (by omega)
      have h1 := hm hlt
      rwa [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at h1
    · simpa [Fin.insertNth_apply_same] using hT r
  · refine Fin.succAboveCases r ?_ (fun j ↦ ?_) i
    · rw [Fin.insertNth_apply_same]
      have hlo : 0 ≤ simplexSliceLower r w := by
        dsimp only [simplexSliceLower]; split_ifs; exacts [(hw0 _).le, le_rfl]
      exact hlo.trans_lt ht_lo
    · rw [Fin.insertNth_apply_succAbove]; exact hw0 j
  · refine Fin.succAboveCases r ?_ (fun j ↦ ?_) i
    · rw [Fin.insertNth_apply_same]
      have hhi : simplexSliceUpper r T w ≤ T := by
        dsimp only [simplexSliceUpper]; split_ifs; exacts [(hwT _).le, le_rfl]
      exact ht_hi.trans_le hhi
    · rw [Fin.insertNth_apply_succAbove]; exact hwT j
  · revert hij
    refine Fin.succAboveCases r ?_ (fun i' ↦ ?_) i
    · refine Fin.succAboveCases r (fun hij ↦ absurd hij (lt_irrefl r)) (fun j' hj ↦ ?_) j
      rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      have hrj : r.1 ≤ j'.1 := by
        by_contra hlt; push Not at hlt
        have heq := Fin.succAbove_of_castSucc_lt r (i := j') (Fin.mk_lt_mk.mpr hlt)
        rw [heq, Fin.lt_def] at hj; dsimp at hj; omega
      have hrN : r.1 < N := lt_of_le_of_lt hrj j'.2
      have hup : simplexSliceUpper r T w = w ⟨r.1, hrN⟩ := by simp [simplexSliceUpper, hrN]
      exact (ht_hi.trans_eq hup).trans_le (hwm.monotone (Fin.mk_le_mk.mpr hrj))
    · refine Fin.succAboveCases r (fun hi ↦ ?_) (fun j' hij ↦ ?_) j
      · rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
        have hir : i'.1 < r.1 := by
          by_contra hge; push Not at hge
          have heq := Fin.succAbove_of_le_castSucc r (i := i') (Fin.mk_le_mk.mpr hge)
          rw [heq, Fin.lt_def] at hi; dsimp at hi; omega
        have hr0 : 0 < r.1 := by omega
        have hlo : simplexSliceLower r w = w ⟨r.1 - 1, by omega⟩ := by simp [simplexSliceLower, hr0]
        exact (hwm.monotone (Fin.mk_le_mk.mpr (by omega))).trans_lt (hlo ▸ ht_lo)
      · rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
        exact hwm (Fin.succAbove_lt_succAbove_iff.mp hij)

/-- Coordinate-wise Fubini slicing of `simplexDelta (N + 1) T` around `r : Fin (N + 1)`. -/
theorem setIntegral_simplexDelta_succAbove {N : ℕ} (r : Fin (N + 1)) (T : ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : (Fin (N + 1) → ℝ) → E) (hh : IntegrableOn h (simplexDelta (N + 1) T) volume) :
    (∀ᵐ w ∂(volume.restrict (simplexDelta N T)),
      IntegrableOn (fun t ↦ h (Fin.insertNth r t w))
        (Set.Ioo (simplexSliceLower r w) (simplexSliceUpper r T w)) volume) ∧
    (∫ u in simplexDelta (N + 1) T, h u) =
      ∫ w in simplexDelta N T,
        ∫ t in Set.Ioo (simplexSliceLower r w) (simplexSliceUpper r T w),
          h (Fin.insertNth r t w) := by
  let pi := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) r
  have hpi := volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) r
  let f_pair : ℝ × (Fin N → ℝ) → E := fun p ↦
    (simplexDelta N T).indicator (fun w ↦
      (Set.Ioo (simplexSliceLower r w) (simplexSliceUpper r T w)).indicator
        (fun t ↦ h (Fin.insertNth r t w)) p.1) p.2
  have hpre : pi.symm ⁻¹' simplexDelta (N + 1) T =
      {p : ℝ × (Fin N → ℝ) | p.2 ∈ simplexDelta N T ∧
        p.1 ∈ Set.Ioo (simplexSliceLower r p.2) (simplexSliceUpper r T p.2)} := by
    ext ⟨t, w⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    exact insertNth_mem_simplexDelta_iff r w t
  have hf_eq : ∀ p : ℝ × (Fin N → ℝ),
      (pi.symm ⁻¹' simplexDelta (N + 1) T).indicator (fun q ↦ h (pi.symm q)) p = f_pair p := by
    rintro ⟨t, w⟩
    dsimp only [f_pair]
    by_cases hw : w ∈ simplexDelta N T
    · rw [Set.indicator_of_mem hw]
      by_cases ht : t ∈ Set.Ioo (simplexSliceLower r w) (simplexSliceUpper r T w)
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (by rw [hpre]; exact ⟨hw, ht⟩)]; rfl
      · rw [Set.indicator_of_notMem ht,
          Set.indicator_of_notMem (by rw [hpre]; exact fun h' ↦ ht h'.2)]
    · rw [Set.indicator_of_notMem hw,
        Set.indicator_of_notMem (by rw [hpre]; exact fun h' ↦ hw h'.1)]
  have h_ind1 : Integrable ((pi.symm ⁻¹' simplexDelta (N + 1) T).indicator (fun q ↦ h (pi.symm q)))
      volume := by
    rw [integrable_indicator_iff ((measurableSet_simplexDelta _ _).preimage pi.symm.measurable)]
    exact (hpi.symm.integrableOn_comp_preimage pi.symm.measurableEmbedding).mpr hh
  have hf_int : Integrable f_pair (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact h_ind1.congr (Filter.Eventually.of_forall hf_eq)
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_of_ae hf_int.prod_left_ae,
      ae_restrict_mem (measurableSet_simplexDelta N T)] with w hw_int hw_mem
    rw [← integrable_indicator_iff measurableSet_Ioo]
    simpa [f_pair, hw_mem] using hw_int
  · rw [← hpi.symm.setIntegral_preimage_emb pi.symm.measurableEmbedding h (simplexDelta (N + 1) T),
      ← integral_indicator ((measurableSet_simplexDelta _ _).preimage pi.symm.measurable),
      funext hf_eq, Measure.volume_eq_prod (α := ℝ) (β := Fin N → ℝ),
      MeasureTheory.integral_prod_symm f_pair hf_int,
      ← integral_indicator (measurableSet_simplexDelta N T)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only [f_pair]
    by_cases hw : w ∈ simplexDelta N T
    · simp only [Set.indicator_of_mem hw, integral_indicator measurableSet_Ioo]
    · simp only [Set.indicator_of_notMem hw, integral_zero]

end SimplexFubini

end Papers.arxiv_2510_09818
