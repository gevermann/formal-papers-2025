module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunder Ram Krishnan, "Restricted
   Quasiconvexity Isometry Property for Symmetric $\alpha$-Stable Random Matrices",
   arXiv:2507.02649v1, https://arxiv.org/abs/2507.02649v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.RestrictedIsometry
public import TauCeti.Probability.Distributions.Stable.Moments

import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# $\ell_\alpha$ Quasi-Norm, $S\alpha S$ Moment Constant, and Restricted Quasiconvexity Isometry

Foundational definitions and deterministic inequalities for Sunder Ram Krishnan,
*Restricted Quasiconvexity Isometry Property for Symmetric $\alpha$-Stable Random Matrices*
(`arXiv:2507.02649`, Section 2):

1. The $\ell_\alpha$ quasi-norm $\|x\|_\alpha = \left(\sum_{j} |x_j|^\alpha\right)^{1/\alpha}$
   for $0 < \alpha < 1$, nonnegativity, homogeneity, coordinate domination, and the quasi-triangle
   inequality $\|x + y\|_\alpha \le 2^{1/\alpha - 1} (\|x\|_\alpha + \|y\|_\alpha)$.
2. The sparse $\ell_\alpha$ unit ball $\mathbb{B}_{\alpha,k}^N$ and unit sphere
   $\mathbb{B}_{\alpha,k}^N(1)$ built on `Matrix.IsSparseVec`.
3. The canonical $p$-th absolute moment constant $C_{\alpha,p} = \mathbb{E}[|Z|^p]$ for
   $Z \sim S\alpha S(1)$ (`TauCeti.Probability.stableMeasure α 0 1 0`) and $0 < p < \alpha$.
4. The $(\delta, k)$-Restricted Quasiconvexity Isometry Property (`IsRQIPFor` and `IsRQIP`),
   its scale invariance (reduction to the sparse $\ell_\alpha$ unit sphere), and non-vacuity
   witnesses.

## Main declarations

- `Papers.«arxiv-2507.02649».lpQuasiNorm`, `Papers.«arxiv-2507.02649».quasiTriangleConst`
- `Papers.«arxiv-2507.02649».lpQuasiNorm_add_le`
- `Papers.«arxiv-2507.02649».sparseLpBall`, `Papers.«arxiv-2507.02649».sparseLpSphere`
- `Papers.«arxiv-2507.02649».sasMomentConst`, `Papers.«arxiv-2507.02649».sasMomentConst_pos`
- `Papers.«arxiv-2507.02649».IsRQIPFor`, `Papers.«arxiv-2507.02649».IsRQIP`
- `Papers.«arxiv-2507.02649».isRQIPFor_iff_sphere`

## Source correspondence

- `sample.tex`: Definition 2.1 (lines 218–222), moment constant
  relation $\mathbb{E}[|y_i|^p] = C_{\alpha,p}(\gamma \|x\|_\alpha)^p$ (line 224), and the
  quasi-triangle inequality $\|x+y\|_\alpha \le 2^{1/\alpha - 1}(\|x\|_\alpha + \|y\|_\alpha)$
  (lines 361–367).
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set
open scoped BigOperators NNReal

namespace Papers.arxiv_2507_02649

/-! ### 1. The $\ell_\alpha$ quasi-norm and quasi-triangle inequality -/

section LpQuasiNorm

variable {J : Type*} [Fintype J]

/-- The $\ell_\alpha$ quasi-norm
$\|x\|_\alpha = \left(\sum_{j \in J} |x_j|^\alpha\right)^{1/\alpha}$
on finite-dimensional real vectors for $\alpha > 0$. -/
def lpQuasiNorm (α : ℝ) (x : J → ℝ) : ℝ :=
  (∑ j : J, |x j| ^ α) ^ (1 / α)

/-- Definitional unfolding of `lpQuasiNorm`. -/
lemma lpQuasiNorm_def (α : ℝ) (x : J → ℝ) :
    lpQuasiNorm α x = (∑ j : J, |x j| ^ α) ^ (1 / α) := rfl

/-- The quasi-triangle constant $C_\alpha = 2^{1/\alpha - 1}$ for $\ell_\alpha$
($0 < \alpha < 1$). -/
def quasiTriangleConst (α : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 / α - 1)

/-- Definitional unfolding of `quasiTriangleConst`. -/
lemma quasiTriangleConst_def (α : ℝ) :
    quasiTriangleConst α = (2 : ℝ) ^ (1 / α - 1) := rfl

lemma one_le_quasiTriangleConst {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    1 ≤ quasiTriangleConst α := by
  rw [quasiTriangleConst_def]
  exact Real.one_le_rpow (by norm_num) (sub_nonneg.mpr ((one_le_div hα0).mpr hα1))

lemma quasiTriangleConst_pos (α : ℝ) : 0 < quasiTriangleConst α :=
  Real.rpow_pos_of_pos (by norm_num) _

private lemma sum_abs_rpow_nonneg (α : ℝ) (x : J → ℝ) :
    0 ≤ ∑ j : J, |x j| ^ α :=
  Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg (x j)) α

lemma lpQuasiNorm_nonneg (α : ℝ) (x : J → ℝ) : 0 ≤ lpQuasiNorm α x :=
  Real.rpow_nonneg (sum_abs_rpow_nonneg α x) _

@[simp, grind =]
lemma lpQuasiNorm_zero {α : ℝ} (hα : α ≠ 0) : lpQuasiNorm α (0 : J → ℝ) = 0 := by
  simp [lpQuasiNorm_def, Real.zero_rpow hα, Real.zero_rpow (inv_ne_zero hα)]

lemma lpQuasiNorm_rpow {α : ℝ} (hα : α ≠ 0) (x : J → ℝ) :
    (lpQuasiNorm α x) ^ α = ∑ j : J, |x j| ^ α := by
  rw [lpQuasiNorm_def, ← Real.rpow_mul (sum_abs_rpow_nonneg α x), one_div_mul_cancel hα,
    Real.rpow_one]

@[simp, grind =]
lemma lpQuasiNorm_neg (α : ℝ) (x : J → ℝ) : lpQuasiNorm α (-x) = lpQuasiNorm α x := by
  simp [lpQuasiNorm_def]

@[simp, grind =]
lemma lpQuasiNorm_smul {α : ℝ} (hα : 0 < α) (c : ℝ) (x : J → ℝ) :
    lpQuasiNorm α (c • x) = |c| * lpQuasiNorm α x := by
  rw [lpQuasiNorm_def, lpQuasiNorm_def]
  have hsum : ∑ j : J, |(c • x) j| ^ α = |c| ^ α * ∑ j : J, |x j| ^ α := by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul,
      Real.mul_rpow (abs_nonneg c) (abs_nonneg _), ← Finset.mul_sum]
  rw [hsum, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) α) (sum_abs_rpow_nonneg α x),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hα.ne', Real.rpow_one]

@[simp, grind =]
lemma lpQuasiNorm_eq_zero_iff {α : ℝ} (hα : 0 < α) {x : J → ℝ} :
    lpQuasiNorm α x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ lpQuasiNorm_zero hα.ne'⟩
  have hsum : ∑ j : J, |x j| ^ α = 0 := by
    rw [← lpQuasiNorm_rpow hα.ne' x, h, Real.zero_rpow hα.ne']
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) α] at hsum
  ext j
  have hj := hsum j (Finset.mem_univ j)
  rw [Real.rpow_eq_zero (abs_nonneg _) hα.ne', abs_eq_zero] at hj
  exact hj

lemma abs_apply_le_lpQuasiNorm {α : ℝ} (hα : 0 < α) (x : J → ℝ) (j : J) :
    |x j| ≤ lpQuasiNorm α x := by
  have hle : |x j| ^ α ≤ (lpQuasiNorm α x) ^ α := by
    rw [lpQuasiNorm_rpow hα.ne' x]
    exact Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) α) (Finset.mem_univ j)
  exact (Real.rpow_le_rpow_iff (abs_nonneg _) (lpQuasiNorm_nonneg α x) hα).mp hle

private lemma add_rpow_le_rpow_add_rpow {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (a + b) ^ α ≤ a ^ α + b ^ α := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp [Real.zero_rpow hα0.ne']
  rcases hb.eq_or_lt with rfl | hb'
  · simp [Real.zero_rpow hα0.ne']
  have hab : 0 < a + b := add_pos ha' hb'
  have ha1 : a / (a + b) ≤ 1 := (div_le_one hab).mpr (by linarith)
  have hb1 : b / (a + b) ≤ 1 := (div_le_one hab).mpr (by linarith)
  have h1 : a / (a + b) ≤ (a / (a + b)) ^ α := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (div_pos ha' hab) ha1 hα1
  have h2 : b / (a + b) ≤ (b / (a + b)) ^ α := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (div_pos hb' hab) hb1 hα1
  have hsum : 1 ≤ (a / (a + b)) ^ α + (b / (a + b)) ^ α := by
    have : a / (a + b) + b / (a + b) = 1 := by field_simp [hab.ne']
    linarith
  rw [Real.div_rpow ha hab.le, Real.div_rpow hb hab.le, ← add_div,
    one_le_div (Real.rpow_pos_of_pos hab α)] at hsum
  exact hsum

private lemma add_rpow_le_two_rpow_mul {u v q : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hq : 1 ≤ q) :
    (u + v) ^ q ≤ (2 : ℝ) ^ (q - 1) * (u ^ q + v ^ q) := by
  have hconv := (convexOn_rpow hq).2 (Set.mem_Ici.mpr hu) (Set.mem_Ici.mpr hv)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hhalf : (1 / 2 : ℝ) * u + (1 / 2 : ℝ) * v = (u + v) / 2 := by ring
  rw [hhalf, Real.div_rpow (add_nonneg hu hv) (by norm_num),
    div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) q)] at hconv
  calc (u + v) ^ q ≤ ((1 / 2 : ℝ) * u ^ q + (1 / 2 : ℝ) * v ^ q) * (2 : ℝ) ^ q := hconv
    _ = ((2 : ℝ) ^ q / 2) * (u ^ q + v ^ q) := by ring
    _ = (2 : ℝ) ^ (q - 1) * (u ^ q + v ^ q) := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]

/-- Quasi-triangle inequality for $\ell_\alpha$ ($0 < \alpha \le 1$):
$\|x + y\|_\alpha \le 2^{1/\alpha - 1} (\|x\|_\alpha + \|y\|_\alpha)$. -/
theorem lpQuasiNorm_add_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (x y : J → ℝ) :
    lpQuasiNorm α (x + y) ≤ quasiTriangleConst α * (lpQuasiNorm α x + lpQuasiNorm α y) := by
  have hsum : ∑ j : J, |(x + y) j| ^ α ≤
      (lpQuasiNorm α x) ^ α + (lpQuasiNorm α y) ^ α := by
    rw [lpQuasiNorm_rpow hα0.ne' x, lpQuasiNorm_rpow hα0.ne' y, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    calc |(x + y) j| ^ α ≤ (|x j| + |y j|) ^ α :=
          Real.rpow_le_rpow (abs_nonneg _) (abs_add_le (x j) (y j)) hα0.le
      _ ≤ |x j| ^ α + |y j| ^ α :=
          add_rpow_le_rpow_add_rpow (abs_nonneg _) (abs_nonneg _) hα0 hα1
  have hq : 1 ≤ 1 / α := (one_le_div hα0).mpr hα1
  calc lpQuasiNorm α (x + y)
      = (∑ j : J, |(x + y) j| ^ α) ^ (1 / α) := rfl
    _ ≤ ((lpQuasiNorm α x) ^ α + (lpQuasiNorm α y) ^ α) ^ (1 / α) :=
        Real.rpow_le_rpow (sum_abs_rpow_nonneg α _) hsum (one_div_nonneg.mpr hα0.le)
    _ ≤ (2 : ℝ) ^ (1 / α - 1) *
          (((lpQuasiNorm α x) ^ α) ^ (1 / α) + ((lpQuasiNorm α y) ^ α) ^ (1 / α)) :=
        add_rpow_le_two_rpow_mul (Real.rpow_nonneg (lpQuasiNorm_nonneg α x) α)
          (Real.rpow_nonneg (lpQuasiNorm_nonneg α y) α) hq
    _ = quasiTriangleConst α * (lpQuasiNorm α x + lpQuasiNorm α y) := by
        rw [quasiTriangleConst_def, ← Real.rpow_mul (lpQuasiNorm_nonneg α x),
          ← Real.rpow_mul (lpQuasiNorm_nonneg α y), mul_one_div_cancel hα0.ne',
          Real.rpow_one, Real.rpow_one]

lemma lpQuasiNorm_sub_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (x y : J → ℝ) :
    lpQuasiNorm α (x - y) ≤ quasiTriangleConst α * (lpQuasiNorm α x + lpQuasiNorm α y) := by
  rw [sub_eq_add_neg]
  simpa only [lpQuasiNorm_neg] using lpQuasiNorm_add_le hα0 hα1 x (-y)

end LpQuasiNorm

/-! ### 2. Sparse $\ell_\alpha$ balls and spheres -/

section SparseSets

/-- The $\ell_\alpha$ ball of radius $r$ in $\mathbb{R}^k$:
$\mathbb{B}_\alpha^k(r) = \{x \in \mathbb{R}^k : \|x\|_\alpha \le r\}$. -/
def lpBall (α r : ℝ) (k : ℕ) : Set (Fin k → ℝ) :=
  {x | lpQuasiNorm α x ≤ r}

lemma mem_lpBall_iff {α r : ℝ} {k : ℕ} {x : Fin k → ℝ} :
    x ∈ lpBall α r k ↔ lpQuasiNorm α x ≤ r := Iff.rfl

/-- The sparse $\ell_\alpha$ unit ball
$\mathbb{B}_{\alpha,k}^N = \{x \in \mathbb{R}^N : \|x\|_\alpha \le 1,\ \|x\|_0 \le k\}$. -/
def sparseLpBall (α : ℝ) (k N : ℕ) : Set (Fin N → ℝ) :=
  {x | lpQuasiNorm α x ≤ 1 ∧ Matrix.IsSparseVec k x}

lemma mem_sparseLpBall_iff {α : ℝ} {k N : ℕ} {x : Fin N → ℝ} :
    x ∈ sparseLpBall α k N ↔ lpQuasiNorm α x ≤ 1 ∧ Matrix.IsSparseVec k x := Iff.rfl

/-- The sparse $\ell_\alpha$ unit sphere
$\mathbb{B}_{\alpha,k}^N(1) = \{x \in \mathbb{R}^N : \|x\|_\alpha = 1,\ \|x\|_0 \le k\}$. -/
def sparseLpSphere (α : ℝ) (k N : ℕ) : Set (Fin N → ℝ) :=
  {x | lpQuasiNorm α x = 1 ∧ Matrix.IsSparseVec k x}

lemma mem_sparseLpSphere_iff {α : ℝ} {k N : ℕ} {x : Fin N → ℝ} :
    x ∈ sparseLpSphere α k N ↔ lpQuasiNorm α x = 1 ∧ Matrix.IsSparseVec k x := Iff.rfl

lemma sparseLpSphere_subset_sparseLpBall {α : ℝ} {k N : ℕ} :
    sparseLpSphere α k N ⊆ sparseLpBall α k N :=
  fun _ hx ↦ ⟨hx.1.le, hx.2⟩

end SparseSets

/-! ### 3. Canonical $S\alpha S(1)$ moment constant and RQIP -/

section RQIP

/-- Canonical fractional absolute moment constant
$C_{\alpha,p} = \mathbb{E}[|Z|^p] = \frac{2^p \Gamma((p+1)/2) \Gamma(1 -
p/\alpha)}{\sqrt{\pi}\Gamma(1 - p/2)}$
for $Z \sim S\alpha S(1)$ and $0 < p < \alpha \le 2$. -/
def sasMomentConst (α p : ℝ) : ℝ :=
  2 ^ p * Real.Gamma ((p + 1) / 2) * Real.Gamma (1 - p / α) /
    (√Real.pi * Real.Gamma (1 - p / 2))

/-- Definitional unfolding of `sasMomentConst`. -/
lemma sasMomentConst_def (α p : ℝ) :
    sasMomentConst α p =
      2 ^ p * Real.Gamma ((p + 1) / 2) * Real.Gamma (1 - p / α) /
        (√Real.pi * Real.Gamma (1 - p / 2)) := rfl

lemma sasMomentConst_pos {α p : ℝ} (hp0 : 0 < p) (hpα : p < α) (hα2 : α ≤ 2) :
    0 < sasMomentConst α p := by
  rw [sasMomentConst_def]
  have h1 : 0 < (p + 1) / 2 := by positivity
  have h2 : 0 < 1 - p / α := sub_pos.mpr ((div_lt_one (hp0.trans hpα)).mpr hpα)
  have h3 : 0 < 1 - p / 2 := sub_pos.mpr ((div_lt_one (by norm_num)).mpr (hpα.trans_le hα2))
  have hpi : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hG1 : 0 < Real.Gamma ((p + 1) / 2) := Real.Gamma_pos_of_pos h1
  have hG2 : 0 < Real.Gamma (1 - p / α) := Real.Gamma_pos_of_pos h2
  have hG3 : 0 < Real.Gamma (1 - p / 2) := Real.Gamma_pos_of_pos h3
  positivity

lemma integral_abs_rpow_standardStableMeasure {α p : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hp0 : 0 < p) (hpα : p < α) :
    ∫ x : ℝ, |x| ^ p ∂TauCeti.Probability.stableMeasure α 0 1 0 = sasMomentConst α p := by
  simpa [sasMomentConst_def] using
    TauCeti.Probability.integral_abs_sub_rpow_stableMeasure ⟨hα0, hα2⟩ hp0 hpα 1 0

/-- Empirical fractional $p$-moment average $\frac{1}{M}\sum_{i=1}^M |(\Omega x)_i|^p$. -/
def empiricalFracMoment {M N : ℕ} (Ω : Matrix (Fin M) (Fin N) ℝ) (p : ℝ)
    (x : Fin N → ℝ) : ℝ :=
  (1 / (M : ℝ)) * ∑ i : Fin M, |(Ω.mulVec x) i| ^ p

lemma empiricalFracMoment_def {M N : ℕ} (Ω : Matrix (Fin M) (Fin N) ℝ) (p : ℝ)
    (x : Fin N → ℝ) :
    empiricalFracMoment Ω p x = (1 / (M : ℝ)) * ∑ i : Fin M, |(Ω.mulVec x) i| ^ p := rfl

lemma empiricalFracMoment_nonneg {M N : ℕ} (Ω : Matrix (Fin M) (Fin N) ℝ) (p : ℝ)
    (x : Fin N → ℝ) : 0 ≤ empiricalFracMoment Ω p x := by
  rw [empiricalFracMoment_def]
  exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg M))
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p)

@[simp, grind =]
lemma empiricalFracMoment_zero {M N : ℕ} (Ω : Matrix (Fin M) (Fin N) ℝ) {p : ℝ} (hp : p ≠ 0) :
    empiricalFracMoment Ω p 0 = 0 := by
  simp [empiricalFracMoment_def, Real.zero_rpow hp]

lemma empiricalFracMoment_smul {M N : ℕ} (Ω : Matrix (Fin M) (Fin N) ℝ) (p : ℝ)
    (c : ℝ) (x : Fin N → ℝ) :
    empiricalFracMoment Ω p (c • x) = |c| ^ p * empiricalFracMoment Ω p x := by
  rw [empiricalFracMoment_def, empiricalFracMoment_def]
  have hsum : ∑ i : Fin M, |(Ω.mulVec (c • x)) i| ^ p =
      |c| ^ p * ∑ i : Fin M, |(Ω.mulVec x) i| ^ p := by
    simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
      Real.mul_rpow (abs_nonneg c) (abs_nonneg _), ← Finset.mul_sum]
  rw [hsum]; ring

/-- Fixed-exponent $(\delta, k)$-Restricted Quasiconvexity Isometry Property (RQIP) for
$\Omega \in \mathbb{R}^{M \times N}$ with parameters $(\alpha, \gamma, p, \delta, k)$ and the
canonical $S\alpha S(1)$ moment constant $C_{\alpha,p} = \text{sasMomentConst }\alpha\ p$. -/
def IsRQIPFor {M N : ℕ} (Ω : Matrix (Fin M) (Fin N) ℝ) (α γ p δ : ℝ) (k : ℕ) : Prop :=
  ∀ x : Fin N → ℝ, Matrix.IsSparseVec k x →
    (1 - δ) * sasMomentConst α p * (γ * lpQuasiNorm α x) ^ p ≤ empiricalFracMoment Ω p x ∧
      empiricalFracMoment Ω p x ≤ (1 + δ) * sasMomentConst α p * (γ * lpQuasiNorm α x) ^ p

/-- Existential $(\delta, k)$-Restricted Quasiconvexity Isometry Property (Definition 2.1 of
`arXiv:2507.02649`): there exist $p \in (0, \alpha)$ and $C_{\alpha,p} > 0$ such that
$(1-\delta)C_{\alpha,p}(\gamma\|x\|_\alpha)^p \le \frac{1}{M}\sum_{i=1}^M |(\Omega x)_i|^p
\le (1+\delta)C_{\alpha,p}(\gamma\|x\|_\alpha)^p$ for all $k$-sparse $x \in \mathbb{R}^N$. -/
def IsRQIP {M N : ℕ} (Ω : Matrix (Fin M) (Fin N) ℝ) (α γ δ : ℝ) (k : ℕ) : Prop :=
  ∃ p ∈ Set.Ioo (0 : ℝ) α, ∃ C > 0, ∀ x : Fin N → ℝ, Matrix.IsSparseVec k x →
    (1 - δ) * C * (γ * lpQuasiNorm α x) ^ p ≤ empiricalFracMoment Ω p x ∧
      empiricalFracMoment Ω p x ≤ (1 + δ) * C * (γ * lpQuasiNorm α x) ^ p

lemma IsRQIPFor.isRQIP {M N : ℕ} {Ω : Matrix (Fin M) (Fin N) ℝ} {α γ p δ : ℝ} {k : ℕ}
    (hα2 : α ≤ 2) (hp : p ∈ Set.Ioo (0 : ℝ) α) (h : IsRQIPFor Ω α γ p δ k) :
    IsRQIP Ω α γ δ k :=
  ⟨p, hp, sasMomentConst α p, sasMomentConst_pos hp.1 hp.2 hα2, h⟩

/-- Homogeneity reduction of `IsRQIPFor` to the sparse $\ell_\alpha$ unit sphere
$\mathbb{B}_{\alpha,k}^N(1)$. -/
theorem isRQIPFor_iff_sphere {M N : ℕ} (Ω : Matrix (Fin M) (Fin N) ℝ) {α γ p δ : ℝ}
    (hα : 0 < α) (hγ : 0 ≤ γ) (hp : 0 < p) (k : ℕ) :
    IsRQIPFor Ω α γ p δ k ↔
      ∀ x ∈ sparseLpSphere α k N,
        |empiricalFracMoment Ω p x - sasMomentConst α p * γ ^ p| ≤
          δ * sasMomentConst α p * γ ^ p := by
  constructor
  · intro h x hx
    obtain ⟨hx1, hxk⟩ := hx
    obtain ⟨hlo, hhi⟩ := h x hxk
    rw [hx1, mul_one] at hlo hhi
    rw [abs_le]
    constructor <;> linarith
  · intro hsphere x hxk
    by_cases hx0 : x = 0
    · subst hx0
      simp [lpQuasiNorm_zero hα.ne', Real.zero_rpow hp.ne', empiricalFracMoment_zero Ω hp.ne']
    · set r : ℝ := lpQuasiNorm α x
      have hr : 0 < r := lt_of_le_of_ne (lpQuasiNorm_nonneg α x)
        (Ne.symm (mt (lpQuasiNorm_eq_zero_iff hα).mp hx0))
      set u : Fin N → ℝ := r⁻¹ • x
      have hu_norm : lpQuasiNorm α u = 1 := by
        rw [lpQuasiNorm_smul hα, abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
      have hdev := hsphere u ⟨hu_norm, hxk.smul r⁻¹⟩
      rw [abs_le] at hdev
      have hscale : empiricalFracMoment Ω p x = r ^ p * empiricalFracMoment Ω p u := by
        have hxu : x = r • u := by simp [u, smul_smul, mul_inv_cancel₀ hr.ne']
        rw [hxu, empiricalFracMoment_smul Ω p, abs_of_pos hr]
      have hrpow : (γ * r) ^ p = r ^ p * γ ^ p := by
        rw [mul_comm γ r, Real.mul_rpow hr.le hγ]
      have hrp_nonneg : 0 ≤ r ^ p := Real.rpow_nonneg hr.le p
      rw [hscale, hrpow]
      constructor
      · have : (1 - δ) * sasMomentConst α p * γ ^ p ≤ empiricalFracMoment Ω p u := by
          linarith [hdev.1]
        calc (1 - δ) * sasMomentConst α p * (r ^ p * γ ^ p)
            = r ^ p * ((1 - δ) * sasMomentConst α p * γ ^ p) := by ring
          _ ≤ r ^ p * empiricalFracMoment Ω p u := mul_le_mul_of_nonneg_left this hrp_nonneg
      · have : empiricalFracMoment Ω p u ≤ (1 + δ) * sasMomentConst α p * γ ^ p := by
          linarith [hdev.2]
        calc r ^ p * empiricalFracMoment Ω p u
            ≤ r ^ p * ((1 + δ) * sasMomentConst α p * γ ^ p) :=
              mul_le_mul_of_nonneg_left this hrp_nonneg
          _ = (1 + δ) * sasMomentConst α p * (r ^ p * γ ^ p) := by ring

/-- Intended-domain non-vacuity check: for any valid $(\alpha, \gamma, p, \delta)$ with
$0 < p < \alpha < 1$, there exists a $1 \times 1$ matrix satisfying `IsRQIPFor`, while the zero
matrix fails `IsRQIPFor`. -/
theorem exists_isRQIPFor_and_not_one {α γ p δ : ℝ} (hα1 : α < 1) (hγ : 0 < γ)
    (hp0 : 0 < p) (hpα : p < α) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (∃ Ω : Matrix (Fin 1) (Fin 1) ℝ, IsRQIPFor Ω α γ p δ 1) ∧
      ¬ IsRQIPFor (0 : Matrix (Fin 1) (Fin 1) ℝ) α γ p δ 1 := by
  have hα0 : 0 < α := hp0.trans hpα
  have hα2 : α ≤ 2 := by linarith
  have hC : 0 < sasMomentConst α p := sasMomentConst_pos hp0 hpα hα2
  refine ⟨⟨Matrix.of fun _ _ : Fin 1 ↦ (sasMomentConst α p) ^ (1 / p) * γ, ?_⟩, fun h0 ↦ ?_⟩
  · rw [isRQIPFor_iff_sphere _ hα0 hγ.le hp0]
    intro x hx
    have hnorm : |x default| = 1 := by
      have h1 := hx.1
      rw [lpQuasiNorm_def, Finset.univ_unique, Finset.sum_singleton,
        ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hα0.ne', Real.rpow_one] at h1
      exact h1
    have hem : empiricalFracMoment
        (Matrix.of fun _ _ : Fin 1 ↦ (sasMomentConst α p) ^ (1 / p) * γ) p x =
        sasMomentConst α p * γ ^ p := by
      rw [empiricalFracMoment_def, Finset.univ_unique, Finset.sum_singleton]
      simp only [Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true, div_self, one_mul,
        Matrix.mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton, Matrix.of_apply]
      rw [abs_mul, abs_mul, hnorm, mul_one,
        abs_of_pos (Real.rpow_pos_of_pos hC (1 / p)), abs_of_pos hγ,
        Real.mul_rpow (Real.rpow_nonneg hC.le _) hγ.le,
        ← Real.rpow_mul hC.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
    rw [hem, sub_self, abs_zero]
    positivity
  · obtain ⟨hlo, _⟩ :=
      h0 (fun _ ↦ 1) ⟨Finset.univ, by simp, fun j hj ↦ (hj (Finset.mem_univ j)).elim⟩
    have hnorm : lpQuasiNorm α (fun _ : Fin 1 ↦ (1 : ℝ)) = 1 := by
      simp [lpQuasiNorm_def]
    rw [hnorm, mul_one, empiricalFracMoment_def] at hlo
    simp only [Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true, div_self, one_mul,
      Matrix.zero_mulVec, Pi.zero_apply, abs_zero, Real.zero_rpow hp0.ne',
      Finset.sum_const_zero] at hlo
    have hpos : 0 < (1 - δ) * sasMomentConst α p * γ ^ p :=
      mul_pos (mul_pos (sub_pos.mpr hδ1) hC) (Real.rpow_pos_of_pos hγ p)
    linarith

end RQIP

end Papers.arxiv_2507_02649
