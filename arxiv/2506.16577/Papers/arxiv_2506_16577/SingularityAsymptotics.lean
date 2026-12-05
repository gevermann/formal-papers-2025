module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Heinrich Mora, Noah A. Rosenberg, "An
   nth-cousin mating model and the n-anacci numbers", arXiv:2506.16577 (v1),
   https://arxiv.org/abs/2506.16577v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.KBonacci.DominantRoot
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2506_16577.GeneratingFunction

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Minimum-Modulus Singularity of the $n$-anacci and Pedigree Generating Functions

This module formalizes the complex singularity structure of the $n$-anacci rational generating
function $F_n(z) = z / (1 - z - z^2 - \dots - z^n)$ and the pedigree generating function
$G_g(z) = (1 + z^g) / (1 - 2 z + z^g)$, together with Proposition 4
and its intermediate real-analytic steps from Elisa Heinrich Mora and Noah A. Rosenberg, *An
$n$th-cousin mating model and the $n$-anacci numbers* (`arXiv:2506.16577v1`), under standard Lean
axioms.

We define `nAnacciSingularities n` and `pedigreeSingularities g` directly as the loci in
$\mathbb{C}$ where the complex rational functions $F_n$ and $G_g$ fail to be
complex-differentiable, prove that every point in these loci is a non-removable pole coinciding
with the roots of $Q_n(z)$ and $1 - 2 z + z^g$ respectively, and define $c_n$ (`minSingularity n`)
as the infimum of complex moduli over `nAnacciSingularities n`. Using strict complex
minimum-modulus dominance on `kBonacciDenomPoly` together with the intermediate value and
logarithmic tail bounds of Section 5, we show that $c_n$ is attained uniquely at the positive real
singularity $z = c_n$, coincides with the smallest-modulus singularity of $G_{n+1}(z)$, strictly
decreases ($c_{n+1} < c_n$), and converges to $1 / 2$ as $n \to \infty$.

## Main declarations

* `Papers.arxiv_2506_16577.nAnacciSingularities`,
  `Papers.arxiv_2506_16577.mem_nAnacciSingularities_iff`,
  `Papers.arxiv_2506_16577.not_exists_tendsto_nhdsNE_of_mem_nAnacciSingularities`: complex
  singularities of $F_n(z)$, their characterization as the zero locus of $Q_n(z)$, and proof that
  none is removable.
* `Papers.arxiv_2506_16577.pedigreeRational`,
  `Papers.arxiv_2506_16577.pedigreeSingularities`,
  `Papers.arxiv_2506_16577.mem_pedigreeSingularities_iff`,
  `Papers.arxiv_2506_16577.pedigreeSingularities_succ_eq`: rational pedigree generating function,
  its non-removable singularity locus $\{z \in \mathbb{C} \mid 1 - 2 z + z^g = 0\}$, and the union
  decomposition $\{1\} \cup \mathrm{Sing}(F_n)$ for $g = n + 1$.
* `Papers.arxiv_2506_16577.minSingularity`,
  `Papers.arxiv_2506_16577.minSingularity_eq_geomSumRoot`,
  `Papers.arxiv_2506_16577.isLeast_norm_nAnacciSingularities`,
  `Papers.arxiv_2506_16577.minSingularity_lt_norm_of_mem`,
  `Papers.arxiv_2506_16577.isLeast_norm_pedigreeSingularities_succ`,
  `Papers.arxiv_2506_16577.minSingularity_lt_norm_of_mem_pedigreeSingularities`: smallest-modulus
  singularity $c_n$ of $F_n(z)$, its unique attainment at $z = c_n \in (1/2, 1]$, and unique
  equality with the smallest-modulus singularity of $G_{n+1}(z)$.
* `Papers.arxiv_2506_16577.minSingularity_one`,
  `Papers.arxiv_2506_16577.eval_nAnacciDenomPoly_succ_minSingularity`,
  `Papers.arxiv_2506_16577.exists_root_nAnacciDenomPoly_Ioo_half_minSingularity`,
  `Papers.arxiv_2506_16577.minSingularity_succ_lt`,
  `Papers.arxiv_2506_16577.eval_nAnacciDenomPoly_half_add_lt`,
  `Papers.arxiv_2506_16577.minSingularity_mem_Ioo_of_gt_neg_logb`,
  `Papers.arxiv_2506_16577.tendsto_minSingularity_atTop`: Proposition 4(i)--(ii) and all
  intermediate polynomial and intermediate-value steps.

## Source correspondence

* Section 4 and Section 5:
  `nAnacciSingularities`, `nAnacciSingularities_def`, `mem_nAnacciSingularities_iff`,
  `not_exists_tendsto_nhdsNE_of_mem_nAnacciSingularities`, `nAnacciSingularities_zero`,
  `nAnacciSingularities_nonempty`, `pedigreeRational`, `pedigreeRational_def`,
  `pedigreeRational_apply`, `pedigreeSingularities`, `pedigreeSingularities_def`,
  `mem_pedigreeSingularities_iff`, `pedigreeSingularities_succ_eq`, `minSingularity`,
  `minSingularity_def`, `minSingularity_eq_geomSumRoot`, `coe_minSingularity_mem`,
  `isLeast_norm_nAnacciSingularities`, `minSingularity_lt_norm_of_mem`,
  `isLeast_norm_pedigreeSingularities_succ`,
  `minSingularity_lt_norm_of_mem_pedigreeSingularities`.
* Section 5, Proposition 4:
  `minSingularity_one`, `eval_nAnacciDenomPoly_minSingularity`,
  `eval_nAnacciDenomPoly_succ_minSingularity`, `eval_nAnacciDenomPoly_half`,
  `eval_nAnacciDenomPoly_half_pos`, `eval_nAnacciDenomPoly_one_lt_zero`,
  `strictAntiOn_eval_nAnacciDenomPoly`, `exists_root_nAnacciDenomPoly_Ioo_half_minSingularity`,
  `minSingularity_succ_lt`, `strictAntiOn_minSingularity`, `eval_nAnacciDenomPoly_half_add_le`,
  `eval_nAnacciDenomPoly_half_add_lt`, `eval_nAnacciDenomPoly_half_add_neg_of_gt_neg_logb`,
  `minSingularity_mem_Ioo_of_gt_neg_logb`, `tendsto_minSingularity_atTop`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_16577

open Filter Polynomial Set Topology

/-! ### 1. Non-Removable Complex Singularities of $F_n(z)$ and $G_g(z)$ -/

private lemma eventually_eval_ne_zero_nhdsNE {P : ℂ[X]} (hP : P ≠ 0) (z₀ : ℂ) :
    ∀ᶠ w in 𝓝[≠] z₀, P.eval w ≠ 0 := by
  have hfin : ({w : ℂ | P.eval w = 0} \ {z₀}).Finite := by
    refine P.roots.toFinset.finite_toSet.subset fun w hw ↦ ?_
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hw.1)
  have hmem_nhds : ({w : ℂ | P.eval w = 0} \ {z₀})ᶜ ∈ 𝓝 z₀ :=
    hfin.isClosed.isOpen_compl.mem_nhds fun h ↦ h.2 rfl
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hmem_nhds] with w hw hw_ne
  intro hw0
  exact hw ⟨hw0, hw_ne⟩

private lemma not_exists_tendsto_div_eval_of_eval_eq_zero {N D : ℂ[X]} (hD : D ≠ 0) {z₀ : ℂ}
    (hDz₀ : D.eval z₀ = 0) (hNz₀ : N.eval z₀ ≠ 0) :
    ¬ ∃ L : ℂ, Tendsto (fun w : ℂ ↦ N.eval w / D.eval w) (𝓝[≠] z₀) (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hD_tendsto : Tendsto (fun w : ℂ ↦ D.eval w) (𝓝[≠] z₀) (𝓝 0) := by
    rw [← hDz₀]
    exact D.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (fun w : ℂ ↦ (N.eval w / D.eval w) * D.eval w) (𝓝[≠] z₀) (𝓝 (L * 0)) :=
    hL.mul hD_tendsto
  rw [mul_zero] at hmul
  have hcongr : (fun w : ℂ ↦ (N.eval w / D.eval w) * D.eval w) =ᶠ[𝓝[≠] z₀] fun w ↦ N.eval w := by
    filter_upwards [eventually_eval_ne_zero_nhdsNE hD z₀] with w hw
    exact div_mul_cancel₀ (N.eval w) hw
  have hN0 : Tendsto (fun w : ℂ ↦ N.eval w) (𝓝[≠] z₀) (𝓝 0) := hmul.congr' hcongr
  have hNz : Tendsto (fun w : ℂ ↦ N.eval w) (𝓝[≠] z₀) (𝓝 (N.eval z₀)) :=
    N.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hbot : (𝓝[≠] z₀).NeBot := NormedField.nhdsNE_neBot z₀
  exact hNz₀ (tendsto_nhds_unique hNz hN0)

/-- Complex singularity locus of the $n$-anacci generating function `nAnacciRational n`, defined as
the set of points `z : ℂ` where `nAnacciRational n` is not complex-differentiable. -/
def nAnacciSingularities (n : ℕ) : Set ℂ :=
  {z : ℂ | ¬ DifferentiableAt ℂ (nAnacciRational n) z}

/-- Explicit set-builder formula for `nAnacciSingularities`. -/
theorem nAnacciSingularities_def (n : ℕ) :
    nAnacciSingularities n = {z : ℂ | ¬ DifferentiableAt ℂ (nAnacciRational n) z} := by
  rfl

private lemma nAnacciDenomPoly_complex_ne_zero (n : ℕ) : nAnacciDenomPoly ℂ n ≠ 0 := by
  intro h
  have h0 := congrArg (fun P : ℂ[X] ↦ P.coeff 0) h
  rw [coeff_zero_nAnacciDenomPoly, coeff_zero] at h0
  exact one_ne_zero h0

/-- Every root of `nAnacciDenomPoly ℂ n` is a genuine non-removable singularity at which
`nAnacciRational n` has no finite punctured limit. -/
theorem not_exists_tendsto_nhdsNE_of_eval_nAnacciDenomPoly_eq_zero {n : ℕ} {z : ℂ}
    (hz : (nAnacciDenomPoly ℂ n).eval z = 0) :
    ¬ ∃ L : ℂ, Tendsto (nAnacciRational n) (𝓝[≠] z) (𝓝 L) := by
  have hz0 : (Polynomial.X : ℂ[X]).eval z ≠ 0 := by
    rw [eval_X]
    rintro rfl
    have h1 : (nAnacciDenomPoly ℂ n).eval 0 = 1 := by
      rw [← coeff_zero_eq_eval_zero, coeff_zero_nAnacciDenomPoly]
    exact one_ne_zero (h1.symm.trans hz)
  have hfun : (fun w : ℂ ↦ (Polynomial.X : ℂ[X]).eval w / (nAnacciDenomPoly ℂ n).eval w) =
      nAnacciRational n := by
    ext w
    rw [eval_X, nAnacciRational_eq_div_eval]
  rw [← hfun]
  exact not_exists_tendsto_div_eval_of_eval_eq_zero (nAnacciDenomPoly_complex_ne_zero n) hz hz0

/-- A complex number `z` belongs to `nAnacciSingularities n` if and only if it is a root of the
denominator polynomial `nAnacciDenomPoly ℂ n`. -/
@[simp, grind =]
theorem mem_nAnacciSingularities_iff {n : ℕ} {z : ℂ} :
    z ∈ nAnacciSingularities n ↔ (nAnacciDenomPoly ℂ n).eval z = 0 := by
  rw [nAnacciSingularities_def, mem_ofPred_eq]
  constructor
  · intro hnot
    by_contra hne
    apply hnot
    have hfun : nAnacciRational n = fun w : ℂ ↦ w / (nAnacciDenomPoly ℂ n).eval w := by
      ext w
      exact nAnacciRational_eq_div_eval n w
    rw [hfun]
    exact differentiableAt_id.div (nAnacciDenomPoly ℂ n).differentiableAt hne
  · intro hz hdiff
    exact not_exists_tendsto_nhdsNE_of_eval_nAnacciDenomPoly_eq_zero hz
      ⟨nAnacciRational n z, hdiff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩

/-- Every singularity in `nAnacciSingularities n` is non-removable. -/
theorem not_exists_tendsto_nhdsNE_of_mem_nAnacciSingularities {n : ℕ} {z : ℂ}
    (hz : z ∈ nAnacciSingularities n) :
    ¬ ∃ L : ℂ, Tendsto (nAnacciRational n) (𝓝[≠] z) (𝓝 L) :=
  not_exists_tendsto_nhdsNE_of_eval_nAnacciDenomPoly_eq_zero (mem_nAnacciSingularities_iff.mp hz)

/-- At order `n = 0`, `nAnacciRational 0` is entire (`z / 1 = z`), so `nAnacciSingularities 0 = ∅`.
-/
@[simp]
theorem nAnacciSingularities_zero : nAnacciSingularities 0 = ∅ := by
  ext z
  rw [mem_nAnacciSingularities_iff, eval_nAnacciDenomPoly]
  simp

/-- Rational closed form `(1 + z ^ g) / (1 - 2 * z + z ^ g)` of the pedigree ancestor generating
function over `ℂ`. -/
noncomputable def pedigreeRational (g : ℕ) (z : ℂ) : ℂ :=
  (1 + z ^ g) / (1 - 2 * z + z ^ g)

/-- Unapplied function definition of `pedigreeRational`. -/
theorem pedigreeRational_def :
    pedigreeRational = fun g z ↦ (1 + z ^ g) / (1 - 2 * z + z ^ g) := by
  rfl

/-- Pointwise evaluation formula for `pedigreeRational`. -/
@[simp, grind =]
theorem pedigreeRational_apply (g : ℕ) (z : ℂ) :
    pedigreeRational g z = (1 + z ^ g) / (1 - 2 * z + z ^ g) := by
  rfl

/-- Complex singularity locus of `pedigreeRational g`, defined as the set of points `z : ℂ` where
`pedigreeRational g` fails to be complex-differentiable. -/
def pedigreeSingularities (g : ℕ) : Set ℂ :=
  {z : ℂ | ¬ DifferentiableAt ℂ (pedigreeRational g) z}

/-- Explicit set-builder formula for `pedigreeSingularities`. -/
theorem pedigreeSingularities_def (g : ℕ) :
    pedigreeSingularities g = {z : ℂ | ¬ DifferentiableAt ℂ (pedigreeRational g) z} := by
  rfl

private lemma pedigreeDenomPoly_complex_ne_zero {g : ℕ} (hg : 1 ≤ g) :
    pedigreeDenomPoly ℂ g ≠ 0 := by
  intro h
  have h0 := congrArg (fun P : ℂ[X] ↦ P.coeff 0) h
  rw [coeff_zero_pedigreeDenomPoly hg, coeff_zero] at h0
  exact one_ne_zero h0

/-- For `1 ≤ g`, `z ∈ pedigreeSingularities g` if and only if `1 - 2 * z + z ^ g = 0` (every
denominator root is a genuine non-canceling pole). -/
@[simp, grind =]
theorem mem_pedigreeSingularities_iff {g : ℕ} (hg : 1 ≤ g) {z : ℂ} :
    z ∈ pedigreeSingularities g ↔ 1 - 2 * z + z ^ g = 0 := by
  rw [pedigreeSingularities_def, mem_ofPred_eq]
  constructor
  · intro hnot
    by_contra hne
    apply hnot
    have hfun : pedigreeRational g =
        fun w : ℂ ↦ ((1 + Polynomial.X ^ g : ℂ[X]).eval w) / (pedigreeDenomPoly ℂ g).eval w := by
      ext w
      simp [pedigreeRational_apply]
    rw [hfun]
    refine (1 + Polynomial.X ^ g : ℂ[X]).differentiableAt.div
      (pedigreeDenomPoly ℂ g).differentiableAt ?_
    rwa [eval_pedigreeDenomPoly]
  · intro hden hdiff
    have hnum_ne : (1 + Polynomial.X ^ g : ℂ[X]).eval z ≠ 0 := by
      rw [eval_add, eval_one, eval_pow, eval_X]
      intro hnum
      exact pedigreeDenom_ne_zero_of_one_add_pow_eq_zero hg hnum hden
    have hDz : (pedigreeDenomPoly ℂ g).eval z = 0 := by
      rwa [eval_pedigreeDenomPoly]
    have hfun : (fun w : ℂ ↦ (1 + Polynomial.X ^ g : ℂ[X]).eval w /
        (pedigreeDenomPoly ℂ g).eval w) = pedigreeRational g := by
      ext w
      simp [pedigreeRational_apply]
    refine not_exists_tendsto_div_eval_of_eval_eq_zero (pedigreeDenomPoly_complex_ne_zero hg)
      hDz hnum_ne ?_
    rw [hfun]
    exact ⟨pedigreeRational g z, hdiff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩

/-- For every `n : ℕ` (`g = n + 1`), the complex singularities of `pedigreeRational (n + 1)`
consist of `1` together with `nAnacciSingularities n` (in particular, `0` is not a singularity of
the factored expression). -/
theorem pedigreeSingularities_succ_eq (n : ℕ) :
    pedigreeSingularities (n + 1) = insert (1 : ℂ) (nAnacciSingularities n) := by
  ext z
  rw [mem_pedigreeSingularities_iff (Nat.le_add_left 1 n), one_sub_two_mul_add_pow_succ,
    mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℂ)), mem_insert_iff, mem_nAnacciSingularities_iff]

/-! ### 2. Smallest-Modulus Singularity $c_n$ and Shared Singularity with $G_{n+1}(z)$ -/

/-- Smallest complex modulus `c_n` among the singularities of the $n$-anacci generating function
`F_n(z)`. -/
noncomputable def minSingularity (n : ℕ) : ℝ :=
  sInf (norm '' nAnacciSingularities n)

/-- Explicit `sInf` formula for `minSingularity`. -/
theorem minSingularity_def (n : ℕ) :
    minSingularity n = sInf (norm '' nAnacciSingularities n) := by
  rfl

private lemma eval_nAnacciDenomPoly_eq_aeval {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (nAnacciDenomPoly R n).eval x = aeval x (PaperLib.Polynomial.kBonacciDenomPoly n) := by
  rw [eval_nAnacciDenomPoly, PaperLib.Polynomial.aeval_kBonacciDenomPoly]

/-- For `1 ≤ n`, `(Real.geomSumRoot n : ℂ)` is a singularity of `nAnacciRational n`. -/
theorem coe_geomSumRoot_mem_nAnacciSingularities {n : ℕ} (hn : 1 ≤ n) :
    (Real.geomSumRoot n : ℂ) ∈ nAnacciSingularities n := by
  rw [mem_nAnacciSingularities_iff, eval_nAnacciDenomPoly_eq_aeval]
  exact PaperLib.Polynomial.aeval_complex_geomSumRoot_kBonacciDenomPoly hn

/-- For `1 ≤ n`, the singularity set `nAnacciSingularities n` is nonempty. -/
theorem nAnacciSingularities_nonempty {n : ℕ} (hn : 1 ≤ n) :
    (nAnacciSingularities n).Nonempty :=
  ⟨(Real.geomSumRoot n : ℂ), coe_geomSumRoot_mem_nAnacciSingularities hn⟩

/-- The set of moduli of `nAnacciSingularities n` is bounded below by `0`. -/
theorem bddBelow_norm_nAnacciSingularities (n : ℕ) :
    BddBelow (norm '' nAnacciSingularities n) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨z, _, rfl⟩
  exact norm_nonneg z

/-- For `1 ≤ n`, `Real.geomSumRoot n` is the least element of `norm '' nAnacciSingularities n`. -/
theorem isLeast_geomSumRoot_norm_nAnacciSingularities {n : ℕ} (hn : 1 ≤ n) :
    IsLeast (norm '' nAnacciSingularities n) (Real.geomSumRoot n) := by
  refine ⟨⟨(Real.geomSumRoot n : ℂ), coe_geomSumRoot_mem_nAnacciSingularities hn, ?_⟩, ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.geomSumRoot_pos hn)]
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_nAnacciSingularities_iff, eval_nAnacciDenomPoly_eq_aeval] at hz
    exact PaperLib.Polynomial.geomSumRoot_le_norm_of_aeval_kBonacciDenomPoly_eq_zero hn hz

/-- Bridge to the canonical geometric-sum root: for `1 ≤ n`, `minSingularity n` equals
`Real.geomSumRoot n`. -/
theorem minSingularity_eq_geomSumRoot {n : ℕ} (hn : 1 ≤ n) :
    minSingularity n = Real.geomSumRoot n :=
  (isLeast_geomSumRoot_norm_nAnacciSingularities hn).csInf_eq

/-- For `1 ≤ n`, `minSingularity n` is attained as the least modulus among all complex
singularities of `F_n(z)`. -/
theorem isLeast_norm_nAnacciSingularities {n : ℕ} (hn : 1 ≤ n) :
    IsLeast (norm '' nAnacciSingularities n) (minSingularity n) := by
  rw [minSingularity_eq_geomSumRoot hn]
  exact isLeast_geomSumRoot_norm_nAnacciSingularities hn

/-- For `1 ≤ n`, the positive real point `(minSingularity n : ℂ)` itself belongs to
`nAnacciSingularities n`. -/
theorem coe_minSingularity_mem {n : ℕ} (hn : 1 ≤ n) :
    (minSingularity n : ℂ) ∈ nAnacciSingularities n := by
  rw [minSingularity_eq_geomSumRoot hn]
  exact coe_geomSumRoot_mem_nAnacciSingularities hn

/-- Strict minimum-modulus uniqueness: for `1 ≤ n`, every complex singularity `z` of `F_n(z)`
other than `(minSingularity n : ℂ)` has strictly larger modulus `minSingularity n < ‖z‖`. -/
theorem minSingularity_lt_norm_of_mem {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ nAnacciSingularities n) (hne : z ≠ (minSingularity n : ℂ)) :
    minSingularity n < ‖z‖ := by
  rw [minSingularity_eq_geomSumRoot hn] at hne ⊢
  rw [mem_nAnacciSingularities_iff, eval_nAnacciDenomPoly_eq_aeval] at hz
  exact PaperLib.Polynomial.geomSumRoot_lt_norm_of_aeval_kBonacciDenomPoly_eq_zero hn hz hne

/-- For `1 ≤ n`, `minSingularity n` is also the smallest modulus among all complex singularities of
the pedigree generating function `pedigreeRational (n + 1)`. -/
theorem isLeast_norm_pedigreeSingularities_succ {n : ℕ} (hn : 1 ≤ n) :
    IsLeast (norm '' pedigreeSingularities (n + 1)) (minSingularity n) := by
  have hleast := isLeast_norm_nAnacciSingularities hn
  rw [pedigreeSingularities_succ_eq, image_insert_eq]
  refine ⟨mem_insert_of_mem _ hleast.1, ?_⟩
  rintro x (rfl | hx)
  · rw [norm_one, minSingularity_eq_geomSumRoot hn]
    exact Real.geomSumRoot_le_one hn
  · exact hleast.2 hx

/-- Strict minimum-modulus uniqueness for `pedigreeRational (n + 1)`: for `1 ≤ n`, every complex
singularity `z` of `G_{n+1}(z)` other than `(minSingularity n : ℂ)` satisfies
`minSingularity n < ‖z‖`. -/
theorem minSingularity_lt_norm_of_mem_pedigreeSingularities {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ pedigreeSingularities (n + 1)) (hne : z ≠ (minSingularity n : ℂ)) :
    minSingularity n < ‖z‖ := by
  rw [pedigreeSingularities_succ_eq] at hz
  rcases hz with rfl | hz'
  · rw [norm_one]
    rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [minSingularity_eq_geomSumRoot le_rfl, Real.geomSumRoot_one, Complex.ofReal_one] at hne
      exact (hne rfl).elim
    · rw [minSingularity_eq_geomSumRoot hn]
      exact Real.geomSumRoot_lt_one hn2
  · exact minSingularity_lt_norm_of_mem hn hz' hne

/-! ### 3. Proposition 4: Strict Monotone Decrease and Convergence $c_n \to 1 / 2$ -/

/-- At `n = 1`, the smallest-modulus singularity of `F_1(z) = z / (1 - z)` is `c_1 = 1`. -/
@[simp]
theorem minSingularity_one : minSingularity 1 = 1 := by
  rw [minSingularity_eq_geomSumRoot le_rfl, Real.geomSumRoot_one]

/-- For `1 ≤ n`, `minSingularity n ∈ (1 / 2, 1]`. -/
theorem minSingularity_mem_Ioc {n : ℕ} (hn : 1 ≤ n) :
    minSingularity n ∈ Ioc (1 / 2 : ℝ) 1 := by
  rw [minSingularity_eq_geomSumRoot hn]
  exact Real.geomSumRoot_mem_Ioc hn

/-- For `2 ≤ n`, `minSingularity n ∈ (1 / 2, 1)`. -/
theorem minSingularity_mem_Ioo {n : ℕ} (hn : 2 ≤ n) :
    minSingularity n ∈ Ioo (1 / 2 : ℝ) 1 := by
  rw [minSingularity_eq_geomSumRoot (by omega)]
  exact Real.geomSumRoot_mem_Ioo hn

/-- For `1 ≤ n`, `minSingularity n` is a root of the real denominator polynomial
`Q_n(z) = 1 - z - ... - z^n`. -/
theorem eval_nAnacciDenomPoly_minSingularity {n : ℕ} (hn : 1 ≤ n) :
    (nAnacciDenomPoly ℝ n).eval (minSingularity n) = 0 := by
  rw [minSingularity_eq_geomSumRoot hn, eval_nAnacciDenomPoly_eq_aeval]
  exact PaperLib.Polynomial.aeval_geomSumRoot_kBonacciDenomPoly hn

/-- Evaluating `Q_{n+1}` at `c_n` yields `Q_{n+1}(c_n) = -c_n^{n+1} < 0` for `1 ≤ n`. -/
theorem eval_nAnacciDenomPoly_succ_minSingularity {n : ℕ} (hn : 1 ≤ n) :
    (nAnacciDenomPoly ℝ (n + 1)).eval (minSingularity n) = -(minSingularity n) ^ (n + 1) := by
  have hroot := eval_nAnacciDenomPoly_minSingularity hn
  rw [eval_nAnacciDenomPoly, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]
  rw [eval_nAnacciDenomPoly] at hroot
  linarith

/-- At `z = 1 / 2`, `Q_n(1 / 2) = 2^{-n}`. -/
theorem eval_nAnacciDenomPoly_half (n : ℕ) :
    (nAnacciDenomPoly ℝ n).eval (1 / 2) = (2 : ℝ)⁻¹ ^ n := by
  rw [eval_nAnacciDenomPoly, ← Real.geomSum_def, Real.geomSum_half, one_div]
  ring

/-- At `z = 1 / 2`, `Q_n(1 / 2) = 2^{-n} > 0` for every `n : ℕ`. -/
theorem eval_nAnacciDenomPoly_half_pos (n : ℕ) :
    0 < (nAnacciDenomPoly ℝ n).eval (1 / 2) := by
  rw [eval_nAnacciDenomPoly_half]
  positivity

/-- For `2 ≤ n`, `Q_n(1) = 1 - n < 0`. -/
theorem eval_nAnacciDenomPoly_one_lt_zero {n : ℕ} (hn : 2 ≤ n) :
    (nAnacciDenomPoly ℝ n).eval 1 < 0 := by
  rw [eval_nAnacciDenomPoly, ← Real.geomSum_def, Real.geomSum_one_arg]
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-- For `1 ≤ n`, `x ↦ Q_n(x)` is strictly decreasing on `[0, ∞)` (and hence on `(1 / 2, 1)`). -/
theorem strictAntiOn_eval_nAnacciDenomPoly {n : ℕ} (hn : 1 ≤ n) :
    StrictAntiOn (fun x : ℝ ↦ (nAnacciDenomPoly ℝ n).eval x) (Ici 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [eval_nAnacciDenomPoly, eval_nAnacciDenomPoly, ← Real.geomSum_def, ← Real.geomSum_def]
  linarith [Real.strictMonoOn_geomSum hn hx hy hxy]

/-- Intermediate value root localization: for `1 ≤ n`, since `Q_{n+1}(1 / 2) > 0` and
`Q_{n+1}(c_n) = -c_n^{n+1} < 0`, `Q_{n+1}` has a real root strictly inside `(1 / 2, c_n)`. -/
theorem exists_root_nAnacciDenomPoly_Ioo_half_minSingularity {n : ℕ} (hn : 1 ≤ n) :
    ∃ r ∈ Ioo (1 / 2 : ℝ) (minSingularity n), (nAnacciDenomPoly ℝ (n + 1)).eval r = 0 := by
  have hc_gt : (1 / 2 : ℝ) < minSingularity n := (minSingularity_mem_Ioc hn).1
  have hc_pos : 0 < minSingularity n := by linarith
  have hhalf_pos : 0 < (nAnacciDenomPoly ℝ (n + 1)).eval (1 / 2) :=
    eval_nAnacciDenomPoly_half_pos (n + 1)
  have hcn_neg : (nAnacciDenomPoly ℝ (n + 1)).eval (minSingularity n) < 0 := by
    rw [eval_nAnacciDenomPoly_succ_minSingularity hn]
    linarith [pow_pos hc_pos (n + 1)]
  have hcont : ContinuousOn (fun x : ℝ ↦ (nAnacciDenomPoly ℝ (n + 1)).eval x)
      (Icc (1 / 2) (minSingularity n)) :=
    (nAnacciDenomPoly ℝ (n + 1)).continuous.continuousOn
  have h0_mem : (0 : ℝ) ∈ Icc ((nAnacciDenomPoly ℝ (n + 1)).eval (minSingularity n))
      ((nAnacciDenomPoly ℝ (n + 1)).eval (1 / 2)) := ⟨hcn_neg.le, hhalf_pos.le⟩
  obtain ⟨r, hr_Icc, hr0⟩ := intermediate_value_Icc' hc_gt.le hcont h0_mem
  have hr_ne_left : r ≠ 1 / 2 := by
    rintro rfl
    exact hhalf_pos.ne' hr0
  have hr_ne_right : r ≠ minSingularity n := by
    rintro rfl
    exact hcn_neg.ne hr0
  exact ⟨r, ⟨lt_of_le_of_ne hr_Icc.1 hr_ne_left.symm, lt_of_le_of_ne hr_Icc.2 hr_ne_right⟩, hr0⟩

/-- For every `1 ≤ n`, the smallest-modulus singularity of `F_n(z)` strictly decreases with `n`,
`minSingularity (n + 1) < minSingularity n`. -/
theorem minSingularity_succ_lt {n : ℕ} (hn : 1 ≤ n) :
    minSingularity (n + 1) < minSingularity n := by
  obtain ⟨r, hr_Ioo, hr0⟩ := exists_root_nAnacciDenomPoly_Ioo_half_minSingularity hn
  have hr_pos : 0 < r := by linarith [hr_Ioo.1]
  have hr_mem : (r : ℂ) ∈ nAnacciSingularities (n + 1) := by
    rw [mem_nAnacciSingularities_iff, eval_nAnacciDenomPoly]
    rw [eval_nAnacciDenomPoly] at hr0
    exact_mod_cast hr0
  have hle : minSingularity (n + 1) ≤ ‖(r : ℂ)‖ :=
    (isLeast_norm_nAnacciSingularities (Nat.le_add_left 1 n)).2 ⟨(r : ℂ), hr_mem, rfl⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos] at hle
  exact hle.trans_lt hr_Ioo.2

/-- Strict antitone monotonicity of `minSingularity` on `{n : ℕ | 1 ≤ n}`. -/
theorem strictAntiOn_minSingularity : StrictAntiOn minSingularity (Ici 1) := by
  intro a ha b _ hab
  have ha1 : 1 ≤ a := ha
  suffices ∀ m, a < m → minSingularity m < minSingularity a from this b hab
  intro m hlt
  induction hlt with
  | refl => exact minSingularity_succ_lt ha1
  | @step k hle ih =>
    have hk : 1 ≤ k := ha1.trans (Nat.le_of_succ_le hle)
    exact (minSingularity_succ_lt hk).trans ih

/-- Non-strict upper bound `Q_n(1 / 2 + ε) ≤ 2^{-n} - ε` valid for all `1 ≤ n` and `0 ≤ ε`. -/
theorem eval_nAnacciDenomPoly_half_add_le {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) :
    (nAnacciDenomPoly ℝ n).eval (1 / 2 + ε) ≤ (2 : ℝ)⁻¹ ^ n - ε := by
  have hhalf := eval_nAnacciDenomPoly_half n
  rw [eval_nAnacciDenomPoly] at hhalf ⊢
  have hdiff : ε ≤ ∑ k ∈ Finset.Icc 1 n, ((1 / 2 + ε) ^ k - (1 / 2 : ℝ) ^ k) := by
    have h1_mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
    rw [← Finset.add_sum_erase _ _ h1_mem, pow_one, pow_one]
    have hrest : 0 ≤ ∑ k ∈ (Finset.Icc 1 n).erase 1, ((1 / 2 + ε) ^ k - (1 / 2 : ℝ) ^ k) := by
      refine Finset.sum_nonneg fun k _ ↦ sub_nonneg.mpr ?_
      exact pow_le_pow_left₀ (by norm_num) (by linarith) k
    linarith
  rw [Finset.sum_sub_distrib] at hdiff
  linarith

/-- Strict upper bound `Q_n(1 / 2 + ε) < 2^{-n} - ε` for `2 ≤ n` and `0 < ε`, reflecting that the
positive-coefficient increment polynomial `P_n(ε) = ∑_{k=1}^n ((1/2 + ε)^k - 2^{-k})` strictly
exceeds `ε`. -/
theorem eval_nAnacciDenomPoly_half_add_lt {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    (nAnacciDenomPoly ℝ n).eval (1 / 2 + ε) < (2 : ℝ)⁻¹ ^ n - ε := by
  have hhalf := eval_nAnacciDenomPoly_half n
  rw [eval_nAnacciDenomPoly] at hhalf ⊢
  have h12 : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 n := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk2
    · exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    · rw [Finset.mem_singleton.mp hk2]
      exact Finset.mem_Icc.mpr ⟨by omega, hn⟩
  have hnonneg : ∀ k ∈ Finset.Icc 1 n, 0 ≤ (1 / 2 + ε) ^ k - (1 / 2 : ℝ) ^ k := fun k _ ↦
    sub_nonneg.mpr (pow_le_pow_left₀ (by norm_num) (by linarith) k)
  have hsum_ge := Finset.sum_le_sum_of_subset_of_nonneg h12 fun k hk _ ↦ hnonneg k hk
  rw [Finset.sum_pair (by decide), pow_one, pow_one] at hsum_ge
  have hsq_pos : 0 < (1 / 2 + ε) ^ 2 - (1 / 2 : ℝ) ^ 2 := by nlinarith
  rw [Finset.sum_sub_distrib] at hsum_ge
  linarith

/-- Logarithmic tail threshold: for `0 < ε < 1 / 2` and `n > -log_2 ε`,
`Q_n(1 / 2 + ε) < 0`. -/
theorem eval_nAnacciDenomPoly_half_add_neg_of_gt_neg_logb {n : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hn : -Real.logb 2 ε < (n : ℝ)) :
    (nAnacciDenomPoly ℝ n).eval (1 / 2 + ε) < 0 := by
  have hlog_half : Real.logb 2 ε < -1 := by
    have hlt : Real.logb 2 ε < Real.logb 2 (1 / 2) :=
      (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) hε0 (by norm_num)).mpr hε1
    have h2 : Real.logb 2 (1 / 2 : ℝ) = -1 := by
      rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
    rwa [h2] at hlt
  have hn2 : 2 ≤ n := by
    have hn_gt_one : (1 : ℝ) < (n : ℝ) := by linarith
    have hn_nat : 1 < n := by exact_mod_cast hn_gt_one
    omega
  have hpow_lt : (2 : ℝ)⁻¹ ^ n < ε := by
    have hnot_le : ¬ Real.logb 2 ε ≤ -(n : ℝ) := by linarith
    rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hε0, not_le,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, ← inv_pow] at hnot_le
    exact hnot_le
  linarith [eval_nAnacciDenomPoly_half_add_lt hn2 hε0]

/-- Explicit `ε`-localization: for `0 < ε < 1 / 2` and `n > -log_2 ε`,
`minSingularity n ∈ (1 / 2, 1 / 2 + ε)`. -/
theorem minSingularity_mem_Ioo_of_gt_neg_logb {n : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hn : -Real.logb 2 ε < (n : ℝ)) :
    minSingularity n ∈ Ioo (1 / 2 : ℝ) (1 / 2 + ε) := by
  have hneg := eval_nAnacciDenomPoly_half_add_neg_of_gt_neg_logb hε0 hε1 hn
  have hn1 : 1 ≤ n := by
    rcases eq_zero_or_pos n with rfl | hpos
    · rw [eval_nAnacciDenomPoly] at hneg
      simp at hneg
      linarith
    · exact hpos
  refine ⟨(minSingularity_mem_Ioc hn1).1, ?_⟩
  by_contra hge
  have hle : 1 / 2 + ε ≤ minSingularity n := not_lt.mp hge
  have hanti := strictAntiOn_eval_nAnacciDenomPoly hn1
  have hval_le : (nAnacciDenomPoly ℝ n).eval (minSingularity n) ≤
      (nAnacciDenomPoly ℝ n).eval (1 / 2 + ε) :=
    hanti.antitoneOn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) hle
  rw [eval_nAnacciDenomPoly_minSingularity hn1] at hval_le
  linarith

/-- As `n → ∞`, the smallest-modulus singularity `minSingularity n` of `F_n(z)` converges to
`1 / 2`. -/
theorem tendsto_minSingularity_atTop :
    Tendsto minSingularity atTop (𝓝 (1 / 2 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set ε : ℝ := min (δ / 2) (1 / 4)
  have hε0 : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  have hε1 : ε < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hε_lt_δ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  obtain ⟨N, hN⟩ := exists_nat_gt (-Real.logb 2 ε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn_gt : -Real.logb 2 ε < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
  have hmem := minSingularity_mem_Ioo_of_gt_neg_logb hε0 hε1 hn_gt
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hmem.1)]
  linarith [hmem.2]

end Papers.arxiv_2506_16577
