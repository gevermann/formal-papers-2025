module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Narahari
   Kasagatta Ramesh, Alireza Aghasi, "Delay-Tolerant Augmented-Consensus-based Distributed
   Directed Optimization", arXiv:2510.02889 (v1), https://arxiv.org/abs/2510.02889. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Global and Average Distributed Objectives and Gradient-Step Contraction

Global sum and network-average objectives and gradients across `n` agents on
`EuclideanSpace ℝ (Fin m)`, together with universal gradient-step contraction bounds for all step
sizes `α ≥ 0`:

1. **Global and average objectives (`globalObj`, `avgObj`, `globalGrad`, `avgGrad`)**: finite sums
   and averages of `s`-strongly convex, `l`-smooth local objectives on `EuclideanSpace ℝ (Fin m)`,
   inheriting strong convexity, Lipschitz gradients, and unique global minimizers at which the
   global and average gradients vanish.
2. **Universal gradient-step contraction (`norm_gradStep_sub_le_max`)**: tight contraction/expansion
   bound `‖(z - α • g z) - (z' - α • g z')‖ ≤ max |1 - α * M| |1 - α * m| * ‖z - z'‖` for all
   step sizes `α ≥ 0`, specialized to `globalObj`, `avgGrad`, and positively scaled `avgGrad`.

## Main declarations

* `globalObj`, `avgObj`, `globalGrad`, `avgGrad`, `convexOn_globalObj`, `convexOn_avgObj`,
  `strongConvexOn_globalObj`, `strongConvexOn_avgObj`, `hasLipschitzGrad_globalObj`,
  `hasLipschitzGrad_avgObj`, `existsUnique_minimizer_globalObj`, `globalGrad_eq_zero_of_isMinOn`,
  `avgGrad_eq_zero_of_isMinOn`, `isMinOn_avgObj_iff_isMinOn_globalObj`,
  `existsUnique_minimizer_avgObj`.
* `max_abs_one_sub_mul_eq`, `norm_gradStep_sub_le_max`, `norm_gradStep_sub_le_globalObj`,
  `norm_gradStep_sub_minimizer_globalObj`, `norm_gradStep_sub_le_avgGrad`,
  `norm_gradStep_sub_le_smul_avgGrad`, `norm_gradStep_sub_minimizer_smul_avgGrad`.
-/

namespace Papers.arxiv_2510_02889

@[expose] public section

noncomputable section

open Filter Finset Set
open scoped InnerProductSpace

/-! ### 1. Global and average distributed objectives and gradients -/

section GlobalAndAverage

/-- Global sum objective `F(z) = ∑ i, f i z` across `n` agents on `EuclideanSpace ℝ (Fin m)`. -/
def globalObj {n m : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i : Fin n, f i z

/-- Definitional formula for `globalObj`. -/
theorem globalObj_def {n m : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ) :
    globalObj f = fun z ↦ ∑ i : Fin n, f i z := rfl

/-- Pointwise evaluation of `globalObj`. -/
@[simp, grind =]
theorem globalObj_apply {n m : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) : globalObj f z = ∑ i : Fin n, f i z := rfl

/-- Average objective `(1 / n) * ∑ i, f i z` across `n` agents on `EuclideanSpace ℝ (Fin m)`. -/
def avgObj {n m : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (n : ℝ)⁻¹ * globalObj f z

/-- Definitional formula for `avgObj`. -/
theorem avgObj_def {n m : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ) :
    avgObj f = fun z ↦ (n : ℝ)⁻¹ * globalObj f z := rfl

/-- Pointwise evaluation of `avgObj`. -/
@[simp, grind =]
theorem avgObj_apply {n m : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) : avgObj f z = (n : ℝ)⁻¹ * ∑ i : Fin n, f i z := rfl

/-- Global sum gradient `∑ i, g i z` across `n` agents on `EuclideanSpace ℝ (Fin m)`. -/
def globalGrad {n m : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  ∑ i : Fin n, g i z

/-- Definitional formula for `globalGrad`. -/
theorem globalGrad_def {n m : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    globalGrad g = fun z ↦ ∑ i : Fin n, g i z := rfl

/-- Pointwise evaluation of `globalGrad`. -/
@[simp, grind =]
theorem globalGrad_apply {n m : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin m)) : globalGrad g z = ∑ i : Fin n, g i z := rfl

/-- Average gradient `(1 / n) • ∑ i, g i z` across `n` agents on `EuclideanSpace ℝ (Fin m)`. -/
def avgGrad {n m : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  (n : ℝ)⁻¹ • globalGrad g z

/-- Definitional formula for `avgGrad`. -/
theorem avgGrad_def {n m : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    avgGrad g = fun z ↦ (n : ℝ)⁻¹ • globalGrad g z := rfl

/-- Pointwise evaluation of `avgGrad`. -/
@[simp, grind =]
theorem avgGrad_apply {n m : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin m)) : avgGrad g z = (n : ℝ)⁻¹ • ∑ i : Fin n, g i z := rfl

private lemma convexOn_sum_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ univ (f i)) :
    ConvexOn ℝ univ (fun z ↦ ∑ i ∈ s, f i z) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  simpa [smul_eq_mul] using (hf i hi).2 (mem_univ x) (mem_univ y) ha hb hab

private lemma strongConvexOn_const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c m : ℝ} {f : E → ℝ} (hc : 0 ≤ c) (hf : StrongConvexOn univ m f) :
    StrongConvexOn univ (c * m) (fun z ↦ c * f z) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h := mul_le_mul_of_nonneg_left (hf.2 (mem_univ x) (mem_univ y) ha hb hab) hc
  simp only [smul_eq_mul] at h ⊢
  linarith

private lemma hasLipschitzGrad_const_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c L : ℝ} {f : E → ℝ} {g : E → E}
    (hc : 0 ≤ c) (h : TauCeti.HasLipschitzGrad L f g) :
    TauCeti.HasLipschitzGrad (c * L) (fun z ↦ c * f z) (fun z ↦ c • g z) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨mul_nonneg hc h.nonneg, fun z ↦ ?_, fun x y ↦ ?_⟩
  · refine ((h.hasFDerivAt z).const_smul c).congr_fderiv ?_
    ext v
    simp [smul_eq_mul]
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.lipschitz x y) hc

/-- The global objective `globalObj f` is convex on `Set.univ` whenever each `f i` is convex. -/
theorem convexOn_globalObj {n m : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ∀ i, ConvexOn ℝ univ (f i)) : ConvexOn ℝ univ (globalObj f) :=
  convexOn_sum_univ Finset.univ fun i _ ↦ hf i

/-- The average objective `avgObj f` is convex on `Set.univ` whenever each `f i` is convex. -/
theorem convexOn_avgObj {n m : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ∀ i, ConvexOn ℝ univ (f i)) : ConvexOn ℝ univ (avgObj f) := by
  rw [avgObj_def]
  exact (convexOn_globalObj hf).smul (inv_nonneg.2 (Nat.cast_nonneg n))

/-- If each local objective `f i` is `s`-strongly convex on `Set.univ`, then `globalObj f` is
`(n * s)`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_globalObj {n m : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ} {s : ℝ}
    (hf : ∀ i, StrongConvexOn univ s (f i)) :
    StrongConvexOn univ ((n : ℝ) * s) (globalObj f) := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun z : EuclideanSpace ℝ (Fin m) ↦ globalObj f z - (n : ℝ) * s / 2 * ‖z‖ ^ 2) =
      fun z ↦ ∑ i : Fin n, (f i z - s / 2 * ‖z‖ ^ 2) := by
    ext z
    simp [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [heq]
  exact convexOn_sum_univ Finset.univ fun i _ ↦ strongConvexOn_iff_convex.1 (hf i)

/-- Under `[NeZero n]`, if each local objective `f i` is `s`-strongly convex on `Set.univ`, then
`avgObj f` is `s`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_avgObj {n m : ℕ} [NeZero n] {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    {s : ℝ} (hf : ∀ i, StrongConvexOn univ s (f i)) : StrongConvexOn univ s (avgObj f) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have h := strongConvexOn_const_mul (inv_nonneg.2 (Nat.cast_nonneg n))
    (strongConvexOn_globalObj hf)
  have hmul : (n : ℝ)⁻¹ * ((n : ℝ) * s) = s := by field_simp [hn]
  rwa [hmul] at h

/-- Under `[NeZero n]`, if each `f i` has `l`-Lipschitz gradient `g i`, then `globalObj f` has
`((n : ℝ) * l)`-Lipschitz gradient `globalGrad g`. -/
theorem hasLipschitzGrad_globalObj {n m : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {l : ℝ}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad l (f i) (g i)) :
    TauCeti.HasLipschitzGrad ((n : ℝ) * l) (globalObj f) (globalGrad g) := by
  have hl0 : 0 ≤ l := (hsmooth ⟨0, Nat.pos_of_neZero n⟩).nonneg
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨mul_nonneg (Nat.cast_nonneg n) hl0, fun z ↦ ?_, fun x y ↦ ?_⟩
  · have hsum := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin n))) fun i _ ↦
      (hsmooth i).hasFDerivAt z
    have hsum' : HasFDerivAt (globalObj f) (∑ i : Fin n, innerSL ℝ (g i z)) z := by
      convert hsum using 1
      ext z'
      simp [globalObj_apply]
    refine hsum'.congr_fderiv ?_
    ext v
    simp [globalGrad_apply]
  · rw [globalGrad_apply, globalGrad_apply, ← Finset.sum_sub_distrib]
    calc ‖∑ i : Fin n, (g i x - g i y)‖
        ≤ ∑ i : Fin n, ‖g i x - g i y‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, l * ‖x - y‖ :=
          Finset.sum_le_sum fun i _ ↦ (hsmooth i).lipschitz x y
      _ = (n : ℝ) * l * ‖x - y‖ := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Under `[NeZero n]`, if each `f i` has `l`-Lipschitz gradient `g i`, then `avgObj f` has
`l`-Lipschitz gradient `avgGrad g`. -/
theorem hasLipschitzGrad_avgObj {n m : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {l : ℝ}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad l (f i) (g i)) :
    TauCeti.HasLipschitzGrad l (avgObj f) (avgGrad g) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have h := hasLipschitzGrad_const_smul (inv_nonneg.2 (Nat.cast_nonneg n))
    (hasLipschitzGrad_globalObj hsmooth)
  have hmul : (n : ℝ)⁻¹ * ((n : ℝ) * l) = l := by field_simp [hn]
  rwa [hmul] at h

/-- Under `[NeZero n]` and `0 < s`, if each `f i` is `s`-strongly convex on `Set.univ`, then
`globalObj f` admits a unique global minimizer on `Set.univ`. -/
theorem existsUnique_minimizer_globalObj {n m : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ} {s : ℝ} (hs : 0 < s)
    (hconv : ∀ i, StrongConvexOn univ s (f i)) :
    ∃! zStar : EuclideanSpace ℝ (Fin m), IsMinOn (globalObj f) univ zStar :=
  PaperLib.Optimization.FirstOrder.existsUnique_isMinOn_of_strongConvexOn
    (mul_pos (Nat.cast_pos.2 (Nat.pos_of_neZero n)) hs) (strongConvexOn_globalObj hconv)

/-- At any global minimizer `zStar` of `globalObj f`, `globalGrad g zStar = 0`. -/
theorem globalGrad_eq_zero_of_isMinOn {n m : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {l : ℝ}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad l (f i) (g i))
    {zStar : EuclideanSpace ℝ (Fin m)} (hmin : IsMinOn (globalObj f) univ zStar) :
    globalGrad g zStar = 0 :=
  (hasLipschitzGrad_globalObj hsmooth).grad_eq_zero_of_isMin hmin

/-- At any global minimizer `zStar` of `globalObj f`, `avgGrad g zStar = 0`. -/
theorem avgGrad_eq_zero_of_isMinOn {n m : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {l : ℝ}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad l (f i) (g i))
    {zStar : EuclideanSpace ℝ (Fin m)} (hmin : IsMinOn (globalObj f) univ zStar) :
    avgGrad g zStar = 0 := by
  change (n : ℝ)⁻¹ • globalGrad g zStar = 0
  rw [globalGrad_eq_zero_of_isMinOn hsmooth hmin, smul_zero]

/-- Under `[NeZero n]`, minimizing `avgObj f` is equivalent to minimizing `globalObj f`. -/
theorem isMinOn_avgObj_iff_isMinOn_globalObj {n m : ℕ} [NeZero n]
    (f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (avgObj f) univ z ↔ IsMinOn (globalObj f) univ z := by
  have hn : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_neZero n))
  refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · exact le_of_mul_le_mul_left (h hy) hn
  · exact mul_le_mul_of_nonneg_left (h hy) hn.le

/-- Under `[NeZero n]` and `0 < s`, `avgObj f` admits a unique global minimizer on `Set.univ`. -/
theorem existsUnique_minimizer_avgObj {n m : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ} {s : ℝ} (hs : 0 < s)
    (hconv : ∀ i, StrongConvexOn univ s (f i)) :
    ∃! zStar : EuclideanSpace ℝ (Fin m), IsMinOn (avgObj f) univ zStar :=
  PaperLib.Optimization.FirstOrder.existsUnique_isMinOn_of_strongConvexOn hs
    (strongConvexOn_avgObj hconv)

end GlobalAndAverage

/-! ### 2. Universal gradient-step contraction for all step sizes -/

section GradStepContraction

/-- Exact value of `max |1 - α * M| |1 - α * m|` when `0 < m ≤ M` and `0 ≤ α`: it equals
`1 - α * m` for `α ≤ 2 / (m + M)` and `α * M - 1` for `2 / (m + M) < α`. -/
theorem max_abs_one_sub_mul_eq {m M α : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hα : 0 ≤ α) :
    max |1 - α * M| |1 - α * m| =
      if α ≤ 2 / (m + M) then 1 - α * m else α * M - 1 := by
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  have hsum : 0 < m + M := add_pos hm hM
  split_ifs with hle
  · have hα_mul : α * (m + M) ≤ 2 := (le_div_iff₀ hsum).1 hle
    have hmα : α * m ≤ 1 := by nlinarith
    have h1 : 1 - α * M ≤ 1 - α * m := by nlinarith
    have h2 : -(1 - α * m) ≤ 1 - α * M := by linarith
    rw [abs_of_nonneg (sub_nonneg.2 hmα), max_eq_right (abs_le.2 ⟨h2, h1⟩)]
  · push Not at hle
    have hα_mul : 2 < α * (m + M) := (div_lt_iff₀ hsum).1 hle
    have hMα : 1 < α * M := by nlinarith
    have h1 : 1 - α * m ≤ α * M - 1 := by linarith
    have h2 : -(α * M - 1) ≤ 1 - α * m := by nlinarith
    rw [abs_of_nonpos (sub_nonpos.2 hMα.le), neg_sub, max_eq_left (abs_le.2 ⟨h2, h1⟩)]

/-- **Universal gradient-step contraction/bound** for any `m`-strongly convex potential `f` with
`M`-Lipschitz gradient `g` (`0 < m ≤ M`) and any step size `α ≥ 0` on a real inner product space:
`‖(z - α • g z) - (z' - α • g z')‖ ≤ max |1 - α * M| |1 - α * m| * ‖z - z'‖`. -/
theorem norm_gradStep_sub_le_max {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m M α : ℝ} {f : E → ℝ} {g : E → E} (hm : 0 < m) (hmM : m ≤ M) (hα : 0 ≤ α)
    (hf : StrongConvexOn univ m f) (hsmooth : TauCeti.HasLipschitzGrad M f g) (z z' : E) :
    ‖(z - α • g z) - (z' - α • g z')‖ ≤ max |1 - α * M| |1 - α * m| * ‖z - z'‖ := by
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  have hsum : 0 < m + M := add_pos hm hM
  rw [max_abs_one_sub_mul_eq hm hmM hα]
  split_ifs with hle
  · have hα_mul : α * (m + M) ≤ 2 := (le_div_iff₀ hsum).1 hle
    have hmα : m * α ≤ 1 := by nlinarith
    simpa [mul_comm α m] using
      TauCeti.norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad
        hm hM hf hsmooth hα hle hmα z z'
  · push Not at hle
    have hα_mul : 2 < α * (m + M) := (div_lt_iff₀ hsum).1 hle
    have hMα : 1 < α * M := by nlinarith
    have hrhs_nn : 0 ≤ (α * M - 1) * ‖z - z'‖ :=
      mul_nonneg (sub_nonneg.2 hMα.le) (norm_nonneg _)
    refine (sq_le_sq₀ (norm_nonneg _) hrhs_nn).1 ?_
    rw [mul_pow]
    have hstep_eq : (z - α • g z) - (z' - α • g z') = (z - z') - α • (g z - g z') := by
      rw [smul_sub]
      abel
    have hexp : ‖(z - α • g z) - (z' - α • g z')‖ ^ 2 =
        ‖z - z'‖ ^ 2 - 2 * α * ⟪g z - g z', z - z'⟫_ℝ + α ^ 2 * ‖g z - g z'‖ ^ 2 := by
      rw [hstep_eq, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hα, real_inner_smul_right,
        real_inner_comm, mul_pow]
      ring
    rw [hexp]
    have hnest := TauCeti.nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad
      hm hM hf hsmooth z z'
    have hnest_mul : 0 ≤ (m + M) * ⟪g z - g z', z - z'⟫_ℝ -
        m * M * ‖z - z'‖ ^ 2 - ‖g z - g z'‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hnest hsum.le
      have hlhs : (m + M) * (m * M / (m + M) * ‖z - z'‖ ^ 2 +
          1 / (m + M) * ‖g z - g z'‖ ^ 2) =
          m * M * ‖z - z'‖ ^ 2 + ‖g z - g z'‖ ^ 2 := by
        field_simp [hsum.ne']
      linarith
    have hlip_sq : 0 ≤ M ^ 2 * ‖z - z'‖ ^ 2 - ‖g z - g z'‖ ^ 2 := by
      have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM.le (norm_nonneg _))).2
        (hsmooth.lipschitz z z')
      rw [mul_pow] at hsq
      linarith
    have hterm1 : 0 ≤ (2 * α / (m + M)) * ((m + M) * ⟪g z - g z', z - z'⟫_ℝ -
        m * M * ‖z - z'‖ ^ 2 - ‖g z - g z'‖ ^ 2) :=
      mul_nonneg (div_nonneg (by linarith) hsum.le) hnest_mul
    have hterm2 : 0 ≤ α * (α - 2 / (m + M)) * (M ^ 2 * ‖z - z'‖ ^ 2 - ‖g z - g z'‖ ^ 2) :=
      mul_nonneg (mul_nonneg hα (sub_nonneg.2 hle.le)) hlip_sq
    have hident : (α * M - 1) ^ 2 * ‖z - z'‖ ^ 2 -
        (‖z - z'‖ ^ 2 - 2 * α * ⟪g z - g z', z - z'⟫_ℝ + α ^ 2 * ‖g z - g z'‖ ^ 2) =
        (2 * α / (m + M)) * ((m + M) * ⟪g z - g z', z - z'⟫_ℝ -
          m * M * ‖z - z'‖ ^ 2 - ‖g z - g z'‖ ^ 2) +
          α * (α - 2 / (m + M)) * (M ^ 2 * ‖z - z'‖ ^ 2 - ‖g z - g z'‖ ^ 2) := by
      field_simp [hsum.ne']
      ring
    linarith

/-- Specialization of `norm_gradStep_sub_le_max` to `globalObj f` and `globalGrad g`. -/
theorem norm_gradStep_sub_le_globalObj {n m : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {s l α : ℝ} (hs : 0 < s) (hsl : s ≤ l) (hα : 0 ≤ α)
    (hconv : ∀ i, StrongConvexOn univ s (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad l (f i) (g i))
    (z z' : EuclideanSpace ℝ (Fin m)) :
    ‖(z - α • globalGrad g z) - (z' - α • globalGrad g z')‖ ≤
      max |1 - α * ((n : ℝ) * l)| |1 - α * ((n : ℝ) * s)| * ‖z - z'‖ :=
  norm_gradStep_sub_le_max
    (mul_pos (Nat.cast_pos.2 (Nat.pos_of_neZero n)) hs)
    (mul_le_mul_of_nonneg_left hsl (Nat.cast_nonneg n))
    hα (strongConvexOn_globalObj hconv) (hasLipschitzGrad_globalObj hsmooth) z z'

/-- Contraction toward the global minimizer `zStar` for a step along `globalGrad g`. -/
theorem norm_gradStep_sub_minimizer_globalObj {n m : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {s l α : ℝ} (hs : 0 < s) (hsl : s ≤ l) (hα : 0 ≤ α)
    (hconv : ∀ i, StrongConvexOn univ s (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad l (f i) (g i))
    {zStar : EuclideanSpace ℝ (Fin m)} (hmin : IsMinOn (globalObj f) univ zStar)
    (z : EuclideanSpace ℝ (Fin m)) :
    ‖(z - α • globalGrad g z) - zStar‖ ≤
      max |1 - α * ((n : ℝ) * l)| |1 - α * ((n : ℝ) * s)| * ‖z - zStar‖ := by
  have h := norm_gradStep_sub_le_globalObj hs hsl hα hconv hsmooth z zStar
  rwa [globalGrad_eq_zero_of_isMinOn hsmooth hmin, smul_zero, sub_zero] at h

/-- Specialization of `norm_gradStep_sub_le_max` to the average gradient `avgGrad g`. -/
theorem norm_gradStep_sub_le_avgGrad {n m : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {s l α : ℝ} (hs : 0 < s) (hsl : s ≤ l) (hα : 0 ≤ α)
    (hconv : ∀ i, StrongConvexOn univ s (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad l (f i) (g i))
    (z z' : EuclideanSpace ℝ (Fin m)) :
    ‖(z - α • avgGrad g z) - (z' - α • avgGrad g z')‖ ≤
      max |1 - α * l| |1 - α * s| * ‖z - z'‖ :=
  norm_gradStep_sub_le_max hs hsl hα (strongConvexOn_avgObj hconv)
    (hasLipschitzGrad_avgObj hsmooth) z z'

/-- Specialization of `norm_gradStep_sub_le_max` to a positively scaled average gradient step
`z - α • (p₀ • avgGrad g z)`. -/
theorem norm_gradStep_sub_le_smul_avgGrad {n m : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {s l p₀ α : ℝ} (hs : 0 < s) (hsl : s ≤ l) (hp₀ : 0 < p₀) (hα : 0 ≤ α)
    (hconv : ∀ i, StrongConvexOn univ s (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad l (f i) (g i))
    (z z' : EuclideanSpace ℝ (Fin m)) :
    ‖(z - α • (p₀ • avgGrad g z)) - (z' - α • (p₀ • avgGrad g z'))‖ ≤
      max |1 - α * p₀ * l| |1 - α * p₀ * s| * ‖z - z'‖ := by
  have h := norm_gradStep_sub_le_max (mul_pos hp₀ hs) (mul_le_mul_of_nonneg_left hsl hp₀.le) hα
    (strongConvexOn_const_mul hp₀.le (strongConvexOn_avgObj hconv))
    (hasLipschitzGrad_const_smul hp₀.le (hasLipschitzGrad_avgObj hsmooth)) z z'
  simpa only [mul_assoc] using h

/-- Contraction toward the global minimizer `zStar` for a positively scaled average gradient step
`z - α • (p₀ • avgGrad g z)`. -/
theorem norm_gradStep_sub_minimizer_smul_avgGrad {n m : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {s l p₀ α : ℝ} (hs : 0 < s) (hsl : s ≤ l) (hp₀ : 0 < p₀) (hα : 0 ≤ α)
    (hconv : ∀ i, StrongConvexOn univ s (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad l (f i) (g i))
    {zStar : EuclideanSpace ℝ (Fin m)} (hmin : IsMinOn (globalObj f) univ zStar)
    (z : EuclideanSpace ℝ (Fin m)) :
    ‖(z - α • (p₀ • avgGrad g z)) - zStar‖ ≤
      max |1 - α * p₀ * l| |1 - α * p₀ * s| * ‖z - zStar‖ := by
  have h := norm_gradStep_sub_le_smul_avgGrad hs hsl hp₀ hα hconv hsmooth z zStar
  rwa [avgGrad_eq_zero_of_isMinOn hsmooth hmin, smul_zero, smul_zero, sub_zero] at h

end GradStepContraction

end

end

end Papers.arxiv_2510_02889
