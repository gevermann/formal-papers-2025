module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiran Rani, Rattan Lal, "Some Analytical
   Properties of Multivariate Fractal Functions in Lebesgue Spaces", arXiv:2504.06117 (v1),
   https://arxiv.org/abs/2504.06117v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Papers.arxiv_2504_06117.FractalOperator
public import TauCeti.Analysis.Normed.Module.Bases.Map

import PaperLib.Analysis.Fredholm.SemiWeylSpectra
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Normed.Module.Bases.Basic

/-!
# Schauder Bases of Fractal Functions, Concrete `[-1, 1]^2` Example, and Source Discrepancy
Witnesses

This module formalizes the final results and concrete illustration of Kiran Rani and Rattan Lal,
*"Some Analytical Properties of Multivariate Fractal Functions in Lebesgue Spaces"*,
`arXiv:2504.06117v1` (under standard Lean axioms), together with compiling counterexamples for
source discrepancies:
1. **Schauder Bases of Fractal Functions**:
   Given any Schauder basis `(hₙ)` of $L^q(G.\mathrm{Domain}, \mu_p)$ ($1 \le q \le \infty$) and
   any scaling $\alpha \in L^\infty(\mu_p)$ satisfying
   $\|\alpha\|_\infty < (1 + \|\mathrm{Id} - L\|)^{-1}$, the image family
   $h_n^\alpha = \mathcal{F}_{\Delta, L}^\alpha(h_n)$ forms a Schauder basis
   `GridIFS.fractalSchauderBasis` for $L^q(G.\mathrm{Domain}, \mu_p)$
   (`GridIFS.fractalSchauderBasis_apply`, `GridIFS.fractalSchauderBasis_expansion`,
   `GridIFS.fractalSchauderBasis_coord_unique`). In the Hilbert case $q = 2$, separability of
   $L^2(G.\mathrm{Domain}, \mu_p)$ combined with infinite-dimensionality
   (`GridIFS.not_finiteDimensional_Lp`) yields an explicit Schauder basis
   `GridIFS.exists_schauderBasis_L2` whenever $p_{\mathbf{j}} < 1$ for all $\mathbf{j}$.
2. **Concrete `[-1, 1]^2` Example**:
   Construction of `exampleGrid : GridIFS` on $[-1, 1]^2$ with $4 \times 4$ partition
   $\{-1, -0.5, 0, 0.5, 1\}$, continuous germ
   $f(x, y) = (x^2 + y^2)\sin(1/\sqrt{1 + x^2 + y^2})$ (`exampleGermCont`), base function
   $L_{\mathrm{fn}}(x, y) = (2 - x^2) y^2 f(x, y)$ (`exampleBaseCont`, matching `exampleGermCont`
   at all four corners `exampleBaseCont_corner_eq`), multiplication base operator `exampleBaseOp`
   (with `opNorm_id_sub_exampleBaseOp_le` showing $\|\mathrm{Id} - L\| \le 1$), and scaling factors
   $0.3, 0.5, 0.7, 0.9$, together with a joint non-vacuity witness `exampleGrid_joint_witness`
   inhabiting `GridIFS.fractalOpEquiv`, `GridIFS.not_isCompactOperator_fractalOp`,
   `GridIFS.isFredholm_fractalOp`, and `GridIFS.fractalSchauderBasis` at the Figure 1 scaling
   $\alpha = 0.3$.
3. **Compiling Source-Errata Counterexamples**:
   - Non-equivalence of fixed points when $\|\alpha\|_\infty \ne 0$ holds but $\alpha$ vanishes on
     a positive-measure subset (`erratum_thm3_part5_ae_counterexample`), showing necessity of
     $\alpha \ne 0$ $\mu_p$-a.e. in `GridIFS.isFixedPt_of_isFixedPt_fractalFn`.
   - Compactness of $\mathcal{F}_{\Delta, L}^\alpha$ for a degenerate Dirac weight
     $p_{\mathbf{j}_0} = 1$ (`erratum_thm3_part7_dirac_compact`), showing necessity of
     $p_{\mathbf{j}} < 1$ in `GridIFS.not_isCompactOperator_fractalOp`.
   - Swapped-index endpoint failure of the printed even-index $\beta_{k, j_k}$ formula in eq. (2)
     (`\eqref{D5}`, `erratum_eqD5_affineBeta_counterexample`).

## Main declarations

- `GridIFS.fractalSchauderBasis`, `GridIFS.fractalSchauderBasis_apply`,
  `GridIFS.fractalSchauderBasis_coord_apply`, `GridIFS.fractalSchauderBasis_expansion`,
  `GridIFS.fractalSchauderBasis_coord_unique`, `GridIFS.exists_schauderBasis_L2`,
  `GridIFS.exists_fractalSchauderBasis_L2`.
- `exampleGrid`, `exampleUniformWeights`, `exampleGermCont`, `exampleGermLp`, `exampleBaseCont`,
  `exampleBaseMultiplierCont`, `exampleBaseOp`, `exampleBaseOp_germ`,
  `exampleBaseCont_corner_eq`, `exampleAlphaConst`, `opNorm_id_sub_exampleBaseOp_le`,
  `exampleGrid_joint_witness`.
- `erratum_thm3_part5_ae_counterexample`, `erratum_thm3_part7_dirac_compact`,
  `erratum_eqD5_affineBeta_counterexample`.

## Source correspondence

- `SAPMFFLS.tex`:
  - Section 3.2 Concrete Example and Figures 1–4 (lines 450–479): `exampleGrid`,
    `exampleGermCont`, `exampleBaseCont`, `exampleBaseOp`, `exampleAlphaConst`,
    `exampleGrid_joint_witness`.
  - Section 3.2 Schauder Basis Theorem (lines 485–496): `GridIFS.fractalSchauderBasis`,
    `GridIFS.fractalSchauderBasis_apply`, `GridIFS.fractalSchauderBasis_expansion`,
    `GridIFS.fractalSchauderBasis_coord_unique`, `GridIFS.exists_schauderBasis_L2`,
    `GridIFS.exists_fractalSchauderBasis_L2`.

## Formalization Notes

- For Theorem `\label{thm3}` part (5) (line 325), $\|\alpha\|_\infty \ne 0$ does not guarantee
  $f^\alpha = f \implies Lf = f$ when $\alpha$ vanishes on a positive-measure subset; see
  `erratum_thm3_part5_ae_counterexample`.
- For Theorem `\label{thm3}` part (7) (line 327), non-compactness fails for degenerate Dirac
  weights $p_{\mathbf{j}_0} = 1$; see `erratum_thm3_part7_dirac_compact`.
- For eq. (2) (`\eqref{D5}`, line 219), the displayed even-index formula for $\beta_{k, j_k}$
  swaps $y_{k, j_k}$ and $y_{k, j_k - 1}$; see `erratum_eqD5_affineBeta_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2504_06117

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

/-! ### 1. Schauder Bases of $\alpha$-Fractal Functions -/

namespace GridIFS

section SchauderBasisSection

variable (G : GridIFS) (p : G.SubrectIndex → ℝ) (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
  (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- Transport a Schauder basis `(hₙ)` of $L^q(G.\mathrm{Domain}, \mu_p)$ along the topological
automorphism $\mathcal{F}_{\Delta, L}^\alpha$ to obtain the fractal Schauder basis
$(h_n^\alpha) = (\mathcal{F}_{\Delta, L}^\alpha(h_n))$. -/
noncomputable def fractalSchauderBasis (b : SchauderBasis ℝ (Lp ℝ q (G.invMeasure p)))
    (α : Lp ℝ ⊤ (G.invMeasure p))
    (L : Lp ℝ q (G.invMeasure p) →L[ℝ] Lp ℝ q (G.invMeasure p))
    (hcond : ‖α‖ < (1 + ‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L‖)⁻¹) :
    SchauderBasis ℝ (Lp ℝ q (G.invMeasure p)) :=
  b.map (G.fractalOpEquiv p hp0 hp1 q α L hcond)

/-- The $n$-th vector of `G.fractalSchauderBasis` equals $\mathcal{F}_{\Delta, L}^\alpha(h_n)$. -/
@[simp, grind =]
theorem fractalSchauderBasis_apply (b : SchauderBasis ℝ (Lp ℝ q (G.invMeasure p)))
    (α : Lp ℝ ⊤ (G.invMeasure p))
    (L : Lp ℝ q (G.invMeasure p) →L[ℝ] Lp ℝ q (G.invMeasure p))
    (hcond : ‖α‖ < (1 + ‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L‖)⁻¹) (n : ℕ) :
    G.fractalSchauderBasis p hp0 hp1 q b α L hcond n =
      G.fractalOp p hp0 hp1 q α
        (norm_lt_one_of_lt_inv_one_add_opNorm_sub G p q α L hcond) L (b n) := by
  simp [fractalSchauderBasis]

/-- The $n$-th coordinate functional of `G.fractalSchauderBasis` equals
$a_n \circ (\mathcal{F}_{\Delta, L}^\alpha)^{-1}$. -/
@[simp, grind =]
theorem fractalSchauderBasis_coord_apply (b : SchauderBasis ℝ (Lp ℝ q (G.invMeasure p)))
    (α : Lp ℝ ⊤ (G.invMeasure p))
    (L : Lp ℝ q (G.invMeasure p) →L[ℝ] Lp ℝ q (G.invMeasure p))
    (hcond : ‖α‖ < (1 + ‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L‖)⁻¹)
    (n : ℕ) (g : Lp ℝ q (G.invMeasure p)) :
    (G.fractalSchauderBasis p hp0 hp1 q b α L hcond).coord n g =
      b.coord n ((G.fractalOpEquiv p hp0 hp1 q α L hcond).symm g) := by
  simp [fractalSchauderBasis]

/-- Every $g \in L^q(G.\mathrm{Domain}, \mu_p)$ expands uniquely along the fractal Schauder basis
$(h_n^\alpha)$ with partial sums converging to $g$ in $L^q(\mu_p)$. -/
theorem fractalSchauderBasis_expansion (b : SchauderBasis ℝ (Lp ℝ q (G.invMeasure p)))
    (α : Lp ℝ ⊤ (G.invMeasure p))
    (L : Lp ℝ q (G.invMeasure p) →L[ℝ] Lp ℝ q (G.invMeasure p))
    (hcond : ‖α‖ < (1 + ‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L‖)⁻¹)
    (g : Lp ℝ q (G.invMeasure p)) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      b.coord n ((G.fractalOpEquiv p hp0 hp1 q α L hcond).symm g) •
        G.fractalOp p hp0 hp1 q α
          (norm_lt_one_of_lt_inv_one_add_opNorm_sub G p q α L hcond) L (b n))
      atTop (𝓝 g) := by
  have h := (G.fractalSchauderBasis p hp0 hp1 q b α L hcond).tendsto_proj g
  simpa [SchauderBasis.proj_apply] using h

/-- Uniqueness of the expansion coefficients in `G.fractalSchauderBasis`: if
$g = \sum_{n=0}^\infty c_n h_n^\alpha$ in $L^q(\mu_p)$, then
$c_n = a_n((\mathcal{F}_{\Delta, L}^\alpha)^{-1}(g))$ for every $n$. -/
theorem fractalSchauderBasis_coord_unique (b : SchauderBasis ℝ (Lp ℝ q (G.invMeasure p)))
    (α : Lp ℝ ⊤ (G.invMeasure p))
    (L : Lp ℝ q (G.invMeasure p) →L[ℝ] Lp ℝ q (G.invMeasure p))
    (hcond : ‖α‖ < (1 + ‖ContinuousLinearMap.id ℝ (Lp ℝ q (G.invMeasure p)) - L‖)⁻¹)
    {c : ℕ → ℝ} {g : Lp ℝ q (G.invMeasure p)}
    (hc : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      c n • G.fractalOp p hp0 hp1 q α
        (norm_lt_one_of_lt_inv_one_add_opNorm_sub G p q α L hcond) L (b n))
      atTop (𝓝 g))
    (n : ℕ) :
    c n = b.coord n ((G.fractalOpEquiv p hp0 hp1 q α L hcond).symm g) := by
  let b' := G.fractalSchauderBasis p hp0 hp1 q b α L hcond
  have hsum : HasSum (fun k ↦ c k • b' k) g (SummationFilter.conditional ℕ) := by
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
    simpa [b', Function.comp_def] using hc
  exact ((b'.coord_eq_of_hasSum hsum n).symm).trans
    (G.fractalSchauderBasis_coord_apply p hp0 hp1 q b α L hcond n g)

end SchauderBasisSection

section L2SchauderBasis

/-- For any non-degenerate probability vector ($p_{\mathbf{j}} < 1$ for all $\mathbf{j}$), the
separable infinite-dimensional Hilbert space $L^2(G.\mathrm{Domain}, \mu_p)$ admits a canonical
Schauder basis constructed from a countable Hilbert basis. -/
theorem exists_schauderBasis_L2 (G : GridIFS) (p : G.SubrectIndex → ℝ)
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (hplt : ∀ j, p j < 1) :
    Nonempty (SchauderBasis ℝ (Lp ℝ 2 (G.invMeasure p))) := by
  have _ : IsProbabilityMeasure (G.invMeasure p) := G.isProbabilityMeasure_invMeasure hp0 hp1
  have _ : SecondCountableTopology G.Domain := G.secondCountableTopology_domain
  have _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have _ : TopologicalSpace.SeparableSpace (Lp ℝ 2 (G.invMeasure p)) := inferInstance
  obtain ⟨hb⟩ := ContinuousLinearMap.exists_hilbertBasis_nat_of_separable_infinite (𝕜 := ℝ)
    (G.not_finiteDimensional_Lp hp0 hp1 hplt 2)
  exact ⟨hb.toSchauderBasis⟩

/-- Existence of a fractal Schauder basis in $L^2(G.\mathrm{Domain}, \mu_p)$ whenever all branch
weights satisfy $p_{\mathbf{j}} < 1$ and $\|\alpha\|_\infty < (1 + \|\mathrm{Id} - L\|)^{-1}$. -/
theorem exists_fractalSchauderBasis_L2 (G : GridIFS) (p : G.SubrectIndex → ℝ)
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (hplt : ∀ j, p j < 1)
    (α : Lp ℝ ⊤ (G.invMeasure p))
    (L : Lp ℝ 2 (G.invMeasure p) →L[ℝ] Lp ℝ 2 (G.invMeasure p))
    (hcond : ‖α‖ < (1 + ‖ContinuousLinearMap.id ℝ (Lp ℝ 2 (G.invMeasure p)) - L‖)⁻¹) :
    ∃ b₀ : SchauderBasis ℝ (Lp ℝ 2 (G.invMeasure p)),
      ∃ b : SchauderBasis ℝ (Lp ℝ 2 (G.invMeasure p)),
        ∀ n : ℕ, b n = G.fractalOp p hp0 hp1 2 α
          (norm_lt_one_of_lt_inv_one_add_opNorm_sub G p 2 α L hcond) L (b₀ n) := by
  obtain ⟨b₀⟩ := G.exists_schauderBasis_L2 p hp0 hp1 hplt
  exact ⟨b₀, G.fractalSchauderBasis p hp0 hp1 2 b₀ α L hcond,
    fun n ↦ G.fractalSchauderBasis_apply p hp0 hp1 2 b₀ α L hcond n⟩

end L2SchauderBasis

end GridIFS

/-! ### 2. Concrete `[-1, 1]^2` Example and Joint Non-Vacuity Witness -/

section ConcreteExample

/-- Grid nodes `[-1, -0.5, 0, 0.5, 1]` on `[-1, 1]` indexed by `Fin 5`. -/
def exampleNodes : Fin 5 → ℝ
  | ⟨0, _⟩ => -1
  | ⟨1, _⟩ => -0.5
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0.5
  | ⟨4, _⟩ => 1

lemma strictMono_exampleNodes : StrictMono exampleNodes := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [exampleNodes] <;> norm_num

/-- Concrete $2$-dimensional affine rectangular grid IFS on $[-1, 1]^2$ with $4 \times 4$
subdivisions given by `{-1, -0.5, 0, 0.5, 1}`. -/
noncomputable def exampleGrid : GridIFS :=
  GridIFS.ofAffine 2 le_rfl (fun _ ↦ 4) (fun _ ↦ by norm_num)
    (fun _ i ↦ exampleNodes i) (fun _ ↦ strictMono_exampleNodes)

lemma exampleGrid_n : exampleGrid.n = 2 := rfl

lemma exampleGrid_N (k : Fin exampleGrid.n) : exampleGrid.N k = 4 := rfl

lemma exampleGrid_y (k : Fin exampleGrid.n) (i : Fin (exampleGrid.N k + 1)) :
    exampleGrid.y k i = exampleNodes (Fin.cast (by rw [exampleGrid_N]) i) := by
  cases i; rfl

/-- Uniform probability weights $p_{\mathbf{j}} = 1/16$ on the $4 \times 4$ subrectangles of
`exampleGrid`. -/
noncomputable def exampleUniformWeights : exampleGrid.SubrectIndex → ℝ :=
  fun _ ↦ (1 / 16 : ℝ)

lemma exampleUniformWeights_pos (j : exampleGrid.SubrectIndex) :
    0 < exampleUniformWeights j := by
  dsimp [exampleUniformWeights]; norm_num

lemma exampleUniformWeights_nonneg (j : exampleGrid.SubrectIndex) :
    0 ≤ exampleUniformWeights j :=
  (exampleUniformWeights_pos j).le

lemma exampleUniformWeights_lt_one (j : exampleGrid.SubrectIndex) :
    exampleUniformWeights j < 1 := by
  dsimp [exampleUniformWeights]; norm_num

lemma sum_exampleUniformWeights : ∑ j : exampleGrid.SubrectIndex, exampleUniformWeights j = 1 := by
  have hcard : Fintype.card exampleGrid.SubrectIndex = 16 := by
    change Fintype.card (∀ k : Fin exampleGrid.n, Fin (exampleGrid.N k)) = 16
    rw [Fintype.card_pi, Finset.prod_congr rfl fun k _ ↦ by rw [exampleGrid_N k, Fintype.card_fin],
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, exampleGrid_n]
    norm_num
  dsimp [exampleUniformWeights]
  rw [Finset.sum_const, Finset.card_univ, hcard]
  norm_num

/-- First coordinate index in `Fin exampleGrid.n`. -/
def exampleCoord0 : Fin exampleGrid.n := ⟨0, by rw [exampleGrid_n]; decide⟩

/-- Second coordinate index in `Fin exampleGrid.n`. -/
def exampleCoord1 : Fin exampleGrid.n := ⟨1, by rw [exampleGrid_n]; decide⟩

lemma exampleGrid_coord_abs_le_one (p : exampleGrid.Domain) (k : Fin exampleGrid.n) :
    |p.1 k| ≤ 1 := by
  have hk := p.2 k
  rw [GridIFS.mem_coordInterval_iff, GridIFS.leftEnd_def, GridIFS.rightEnd_def,
    exampleGrid_y, exampleGrid_y] at hk
  have hL : exampleNodes (Fin.cast (by rw [exampleGrid_N]) (0 : Fin (exampleGrid.N k + 1))) =
      -1 := by simp [exampleNodes]
  have hR : exampleNodes (Fin.cast (by rw [exampleGrid_N])
      ⟨exampleGrid.N k, Nat.lt_succ_self _⟩) = 1 := by
    change exampleNodes ⟨4, by decide⟩ = 1
    simp [exampleNodes]
  rw [hL, hR] at hk
  exact abs_le.mpr hk

/-- Continuous germ function
$f(x, y) = (x^2 + y^2) \sin\!\left(\frac{1}{\sqrt{1 + x^2 + y^2}}\right)$ on
`exampleGrid.Domain`. -/
noncomputable def exampleGermCont : C(exampleGrid.Domain, ℝ) where
  toFun p :=
    ((p.1 exampleCoord0) ^ 2 + (p.1 exampleCoord1) ^ 2) *
      Real.sin (1 / Real.sqrt (1 + (p.1 exampleCoord0) ^ 2 + (p.1 exampleCoord1) ^ 2))
  continuous_toFun := by
    have h0 : Continuous (fun p : exampleGrid.Domain ↦ p.1 exampleCoord0) :=
      (PiLp.continuous_apply 2 _ exampleCoord0).comp continuous_subtype_val
    have h1 : Continuous (fun p : exampleGrid.Domain ↦ p.1 exampleCoord1) :=
      (PiLp.continuous_apply 2 _ exampleCoord1).comp continuous_subtype_val
    have hrad : Continuous (fun p : exampleGrid.Domain ↦
        Real.sqrt (1 + (p.1 exampleCoord0) ^ 2 + (p.1 exampleCoord1) ^ 2)) := by fun_prop
    have hden : ∀ p : exampleGrid.Domain,
        Real.sqrt (1 + (p.1 exampleCoord0) ^ 2 + (p.1 exampleCoord1) ^ 2) ≠ 0 := fun p ↦
      (Real.sqrt_pos.mpr (by positivity)).ne'
    exact ((h0.pow 2).add (h1.pow 2)).mul
      (Real.continuous_sin.comp (continuous_const.div hrad hden))

lemma exampleGermCont_apply (p : exampleGrid.Domain) :
    exampleGermCont p =
      ((p.1 exampleCoord0) ^ 2 + (p.1 exampleCoord1) ^ 2) *
        Real.sin (1 / Real.sqrt (1 + (p.1 exampleCoord0) ^ 2 + (p.1 exampleCoord1) ^ 2)) := rfl

/-- The concrete germ function `exampleGermCont` embedded in $L^q(\mu_{\mathrm{unif}})$. -/
noncomputable def exampleGermLp (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Lp ℝ q (exampleGrid.invMeasure exampleUniformWeights) :=
  let _ : IsProbabilityMeasure (exampleGrid.invMeasure exampleUniformWeights) :=
    exampleGrid.isProbabilityMeasure_invMeasure exampleUniformWeights_nonneg
      sum_exampleUniformWeights
  ContinuousMap.toLp q (exampleGrid.invMeasure exampleUniformWeights) ℝ exampleGermCont

/-- Continuous base multiplier $m(x, y) = (2 - x^2) y^2$ on `exampleGrid.Domain`. -/
noncomputable def exampleBaseMultiplierCont : C(exampleGrid.Domain, ℝ) where
  toFun p := (2 - (p.1 exampleCoord0) ^ 2) * (p.1 exampleCoord1) ^ 2
  continuous_toFun := by
    have h0 : Continuous (fun p : exampleGrid.Domain ↦ p.1 exampleCoord0) :=
      (PiLp.continuous_apply 2 _ exampleCoord0).comp continuous_subtype_val
    have h1 : Continuous (fun p : exampleGrid.Domain ↦ p.1 exampleCoord1) :=
      (PiLp.continuous_apply 2 _ exampleCoord1).comp continuous_subtype_val
    fun_prop

lemma exampleBaseMultiplierCont_apply (p : exampleGrid.Domain) :
    exampleBaseMultiplierCont p = (2 - (p.1 exampleCoord0) ^ 2) * (p.1 exampleCoord1) ^ 2 := rfl

/-- Concrete base function $L(x, y) = (2 - x^2) y^2 f(x, y)$ on `exampleGrid.Domain`. -/
noncomputable def exampleBaseCont : C(exampleGrid.Domain, ℝ) :=
  exampleBaseMultiplierCont * exampleGermCont

lemma exampleBaseCont_apply (p : exampleGrid.Domain) :
    exampleBaseCont p = exampleBaseMultiplierCont p * exampleGermCont p := rfl

/-- The paper's base function $L(x, y) = (2 - x^2) y^2 f(x, y)$ agrees with the germ $f(x, y)$
at all four extreme corner nodes $\{-1, 1\}^2 = \prod_{k=1}^2 \partial\Sigma_{N_k, 0}$. -/
theorem exampleBaseCont_corner_eq (m : exampleGrid.GridNodeIndex)
    (hm : ∀ k, (m k).1 = 0 ∨ (m k).1 = exampleGrid.N k) :
    exampleBaseCont (exampleGrid.gridNode m) = exampleGermCont (exampleGrid.gridNode m) := by
  have hsq : ∀ k : Fin exampleGrid.n, ((exampleGrid.gridNode m).1 k) ^ 2 = 1 := fun k ↦ by
    rw [GridIFS.gridNode_apply, exampleGrid_y]
    rcases hm k with h0 | hN
    · have hc : Fin.cast (by rw [exampleGrid_N]) (m k) = (0 : Fin 5) := Fin.ext h0
      rw [hc]
      simp [exampleNodes]
    · have hc : Fin.cast (by rw [exampleGrid_N]) (m k) = (4 : Fin 5) :=
        Fin.ext (hN.trans (exampleGrid_N k))
      rw [hc]
      simp [exampleNodes]
  rw [exampleBaseCont_apply, exampleBaseMultiplierCont_apply, hsq exampleCoord0, hsq exampleCoord1]
  norm_num

/-- Bounded linear multiplication base operator $g \mapsto (2 - x^2) y^2 g$ on
$L^q(\mu_{\mathrm{unif}})$ sending `exampleGermLp q` to `exampleBaseCont.toLp`. -/
noncomputable def exampleBaseOp (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Lp ℝ q (exampleGrid.invMeasure exampleUniformWeights) →L[ℝ]
      Lp ℝ q (exampleGrid.invMeasure exampleUniformWeights) :=
  let _ : IsProbabilityMeasure (exampleGrid.invMeasure exampleUniformWeights) :=
    exampleGrid.isProbabilityMeasure_invMeasure exampleUniformWeights_nonneg
      sum_exampleUniformWeights
  exampleGrid.mulLInfLp exampleUniformWeights q
    (ContinuousMap.toLp ⊤ (exampleGrid.invMeasure exampleUniformWeights) ℝ
      exampleBaseMultiplierCont)

/-- Applying `exampleBaseOp q` to the concrete germ `exampleGermLp q` recovers the continuous
base function `exampleBaseCont` in $L^q(\mu_{\mathrm{unif}})$. -/
theorem exampleBaseOp_germ (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    exampleBaseOp q (exampleGermLp q) =
      let _ : IsProbabilityMeasure (exampleGrid.invMeasure exampleUniformWeights) :=
        exampleGrid.isProbabilityMeasure_invMeasure exampleUniformWeights_nonneg
          sum_exampleUniformWeights
      ContinuousMap.toLp q (exampleGrid.invMeasure exampleUniformWeights) ℝ exampleBaseCont := by
  have _ : IsProbabilityMeasure (exampleGrid.invMeasure exampleUniformWeights) :=
    exampleGrid.isProbabilityMeasure_invMeasure exampleUniformWeights_nonneg
      sum_exampleUniformWeights
  refine Lp.ext ?_
  filter_upwards
    [exampleGrid.mulLInfLp_ae_eq exampleUniformWeights q
      (ContinuousMap.toLp ⊤ (exampleGrid.invMeasure exampleUniformWeights) ℝ
        exampleBaseMultiplierCont)
      (exampleGermLp q),
    ContinuousMap.coeFn_toLp (p := ⊤) (μ := exampleGrid.invMeasure exampleUniformWeights)
      (𝕜 := ℝ) exampleBaseMultiplierCont,
    ContinuousMap.coeFn_toLp (p := q) (μ := exampleGrid.invMeasure exampleUniformWeights)
      (𝕜 := ℝ) exampleGermCont,
    ContinuousMap.coeFn_toLp (p := q) (μ := exampleGrid.invMeasure exampleUniformWeights)
      (𝕜 := ℝ) exampleBaseCont] with y hy_mul hy_m hy_f hy_L
  dsimp only [exampleBaseOp, exampleGermLp] at hy_mul ⊢
  rw [hy_mul, hy_m, hy_f, hy_L]
  rfl

/-- Since $0 \le (2 - x^2) y^2 \le 2$ on $[-1, 1]^2$, we have $|1 - (2 - x^2) y^2| \le 1$, and
therefore $\|\mathrm{Id} - \mathrm{exampleBaseOp}\,q\| \le 1$. -/
theorem opNorm_id_sub_exampleBaseOp_le (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    ‖ContinuousLinearMap.id ℝ (Lp ℝ q (exampleGrid.invMeasure exampleUniformWeights)) -
        exampleBaseOp q‖ ≤ 1 := by
  have _ : IsProbabilityMeasure (exampleGrid.invMeasure exampleUniformWeights) :=
    exampleGrid.isProbabilityMeasure_invMeasure exampleUniformWeights_nonneg
      sum_exampleUniformWeights
  let m₁ : Lp ℝ ⊤ (exampleGrid.invMeasure exampleUniformWeights) :=
    ContinuousMap.toLp ⊤ (exampleGrid.invMeasure exampleUniformWeights) ℝ
      (ContinuousMap.const _ 1 - exampleBaseMultiplierCont)
  have hm₁_norm : ‖m₁‖ ≤ 1 := by
    have hm_bound : ∀ p : exampleGrid.Domain,
        |1 - exampleBaseMultiplierCont p| ≤ 1 := fun p ↦ by
      have hx0 : (p.1 exampleCoord0) ^ 2 ≤ 1 := by
        have h := abs_le.mp (exampleGrid_coord_abs_le_one p exampleCoord0)
        nlinarith [h.1, h.2]
      have hx1 : (p.1 exampleCoord1) ^ 2 ≤ 1 := by
        have h := abs_le.mp (exampleGrid_coord_abs_le_one p exampleCoord1)
        nlinarith [h.1, h.2]
      have h0le : 0 ≤ exampleBaseMultiplierCont p := by
        rw [exampleBaseMultiplierCont_apply]
        exact mul_nonneg (by linarith [sq_nonneg (p.1 exampleCoord0)]) (sq_nonneg _)
      have hle2 : exampleBaseMultiplierCont p ≤ 2 := by
        rw [exampleBaseMultiplierCont_apply]
        have h2x0 : 2 - (p.1 exampleCoord0) ^ 2 ≤ 2 := by linarith [sq_nonneg (p.1 exampleCoord0)]
        have hy2 : (p.1 exampleCoord1) ^ 2 ≤ 1 := hx1
        nlinarith [sq_nonneg (p.1 exampleCoord1)]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hae : ∀ᵐ y ∂(exampleGrid.invMeasure exampleUniformWeights), ‖(m₁ : _ → ℝ) y‖ ≤ 1 := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := ⊤)
        (μ := exampleGrid.invMeasure exampleUniformWeights) (𝕜 := ℝ)
        (ContinuousMap.const _ 1 - exampleBaseMultiplierCont)] with y hy
      rw [Real.norm_eq_abs]
      dsimp only [m₁]
      rw [hy, ContinuousMap.sub_apply, ContinuousMap.const_apply]
      exact hm_bound y
    simpa [ENNReal.toReal_top] using MeasureTheory.Lp.norm_le_of_ae_bound zero_le_one hae
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ ?_
  have heq : (ContinuousLinearMap.id ℝ (Lp ℝ q (exampleGrid.invMeasure exampleUniformWeights)) -
      exampleBaseOp q) g = exampleGrid.mulLInfLp exampleUniformWeights q m₁ g := by
    refine Lp.ext ?_
    filter_upwards
      [Lp.coeFn_sub g (exampleBaseOp q g),
       exampleGrid.mulLInfLp_ae_eq exampleUniformWeights q
         (ContinuousMap.toLp ⊤ (exampleGrid.invMeasure exampleUniformWeights) ℝ
           exampleBaseMultiplierCont) g,
       exampleGrid.mulLInfLp_ae_eq exampleUniformWeights q m₁ g,
       ContinuousMap.coeFn_toLp (p := ⊤) (μ := exampleGrid.invMeasure exampleUniformWeights)
         (𝕜 := ℝ) exampleBaseMultiplierCont,
       ContinuousMap.coeFn_toLp (p := ⊤) (μ := exampleGrid.invMeasure exampleUniformWeights)
         (𝕜 := ℝ) (ContinuousMap.const _ 1 - exampleBaseMultiplierCont)] with y
         hy_sub hy_b hy_m1 hy_mc hy_m1c
    rw [sub_apply, ContinuousLinearMap.id_apply, hy_sub, Pi.sub_apply]
    dsimp only [exampleBaseOp]
    rw [hy_b, hy_mc, hy_m1, hy_m1c]
    simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply]
    ring
  rw [heq, one_mul]
  calc ‖exampleGrid.mulLInfLp exampleUniformWeights q m₁ g‖
      ≤ ‖m₁‖ * ‖g‖ := exampleGrid.norm_mulLInfLp_le exampleUniformWeights q m₁ g
    _ ≤ 1 * ‖g‖ := mul_le_mul_of_nonneg_right hm₁_norm (norm_nonneg g)
    _ = ‖g‖ := one_mul _

/-- Constant $L^\infty(\mu_{\mathrm{unif}})$ scaling function $\alpha(x, y) = c$. -/
noncomputable def exampleAlphaConst (c : ℝ) :
    Lp ℝ ⊤ (exampleGrid.invMeasure exampleUniformWeights) :=
  let _ : IsProbabilityMeasure (exampleGrid.invMeasure exampleUniformWeights) :=
    exampleGrid.isProbabilityMeasure_invMeasure exampleUniformWeights_nonneg
      sum_exampleUniformWeights
  Lp.const ⊤ (exampleGrid.invMeasure exampleUniformWeights) c

lemma norm_exampleAlphaConst_le (c : ℝ) : ‖exampleAlphaConst c‖ ≤ |c| := by
  have _ : IsProbabilityMeasure (exampleGrid.invMeasure exampleUniformWeights) :=
    exampleGrid.isProbabilityMeasure_invMeasure exampleUniformWeights_nonneg
      sum_exampleUniformWeights
  simpa [exampleAlphaConst, Real.norm_eq_abs, ENNReal.toReal_top] using
    (MeasureTheory.Lp.norm_const_le (p := (⊤ : ℝ≥0∞))
      (μ := exampleGrid.invMeasure exampleUniformWeights) (c := c))

lemma norm_exampleAlphaConst_lt_one {c : ℝ} (hc : |c| < 1) :
    ‖exampleAlphaConst c‖ < 1 :=
  (norm_exampleAlphaConst_le c).trans_lt hc

lemma norm_exampleAlphaConst_pointthree_lt (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    ‖exampleAlphaConst (0.3 : ℝ)‖ <
      (1 + ‖ContinuousLinearMap.id ℝ
        (Lp ℝ q (exampleGrid.invMeasure exampleUniformWeights)) - exampleBaseOp q‖)⁻¹ := by
  have hnorm : ‖ContinuousLinearMap.id ℝ (Lp ℝ q (exampleGrid.invMeasure exampleUniformWeights)) -
      exampleBaseOp q‖ ≤ 1 := opNorm_id_sub_exampleBaseOp_le q
  have hle : 1 + ‖ContinuousLinearMap.id ℝ
      (Lp ℝ q (exampleGrid.invMeasure exampleUniformWeights)) - exampleBaseOp q‖ ≤ 2 := by
    linarith
  have hpos : (0 : ℝ) < 1 + ‖ContinuousLinearMap.id ℝ
      (Lp ℝ q (exampleGrid.invMeasure exampleUniformWeights)) - exampleBaseOp q‖ := by
    linarith [norm_nonneg (ContinuousLinearMap.id ℝ
      (Lp ℝ q (exampleGrid.invMeasure exampleUniformWeights)) - exampleBaseOp q)]
  have hinv : (1 / 2 : ℝ) ≤ (1 + ‖ContinuousLinearMap.id ℝ
      (Lp ℝ q (exampleGrid.invMeasure exampleUniformWeights)) - exampleBaseOp q‖)⁻¹ := by
    rw [one_div]
    exact inv_anti₀ hpos hle
  have h03 : ‖exampleAlphaConst (0.3 : ℝ)‖ ≤ 0.3 :=
    (norm_exampleAlphaConst_le (0.3 : ℝ)).trans (by norm_num)
  linarith

/-- Non-vacuity and joint satisfiability witness on `exampleGrid`: the infinite-dimensional Hilbert
space $L^2(\mathcal{I}^2, \mu_{\mathrm{unif}})$ simultaneously satisfies all hypotheses of
`GridIFS.not_isCompactOperator_fractalOp`, `GridIFS.isUnit_fractalOp`,
`GridIFS.isFredholm_fractalOp`, `GridIFS.index_fractalOp_eq_zero`, and
`GridIFS.fractalSchauderBasis` on `exampleBaseOp 2` and the paper's Figure 1 scaling
`exampleAlphaConst 0.3`, while housing all four cited scalings $0.3, 0.5, 0.7, 0.9$ as strict
contractions. -/
theorem exampleGrid_joint_witness :
    (¬ FiniteDimensional ℝ (Lp ℝ 2 (exampleGrid.invMeasure exampleUniformWeights))) ∧
    (∀ c ∈ ({(0.3 : ℝ), 0.5, 0.7, 0.9} : Finset ℝ), ‖exampleAlphaConst c‖ < 1) ∧
    (∃ hcond : ‖exampleAlphaConst (0.3 : ℝ)‖ < (1 + ‖ContinuousLinearMap.id ℝ
        (Lp ℝ 2 (exampleGrid.invMeasure exampleUniformWeights)) - exampleBaseOp 2‖)⁻¹,
       let hα := GridIFS.norm_lt_one_of_lt_inv_one_add_opNorm_sub
         exampleGrid exampleUniformWeights 2 (exampleAlphaConst 0.3) (exampleBaseOp 2) hcond
       let T := exampleGrid.fractalOp exampleUniformWeights exampleUniformWeights_nonneg
         sum_exampleUniformWeights 2 (exampleAlphaConst 0.3) hα (exampleBaseOp 2)
       IsUnit T ∧ T.IsFredholm ∧ T.index = 0 ∧ ¬ IsCompactOperator T ∧
         Nonempty (SchauderBasis ℝ (Lp ℝ 2 (exampleGrid.invMeasure exampleUniformWeights)))) := by
  have hnotfd := exampleGrid.not_finiteDimensional_Lp exampleUniformWeights_nonneg
    sum_exampleUniformWeights exampleUniformWeights_lt_one 2
  have hc_lt : ∀ c ∈ ({(0.3 : ℝ), 0.5, 0.7, 0.9} : Finset ℝ), ‖exampleAlphaConst c‖ < 1 := by
    intro c hc
    refine norm_exampleAlphaConst_lt_one ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> norm_num
  have hcond := norm_exampleAlphaConst_pointthree_lt 2
  have hα := GridIFS.norm_lt_one_of_lt_inv_one_add_opNorm_sub
    exampleGrid exampleUniformWeights 2 (exampleAlphaConst 0.3) (exampleBaseOp 2) hcond
  have hunit := exampleGrid.isUnit_fractalOp exampleUniformWeights exampleUniformWeights_nonneg
    sum_exampleUniformWeights 2 (exampleAlphaConst 0.3) (exampleBaseOp 2) hcond
  have hfred := exampleGrid.isFredholm_fractalOp exampleUniformWeights exampleUniformWeights_nonneg
    sum_exampleUniformWeights 2 (exampleAlphaConst 0.3) (exampleBaseOp 2) hcond
  have hidx := exampleGrid.index_fractalOp_eq_zero exampleUniformWeights
    exampleUniformWeights_nonneg sum_exampleUniformWeights 2 (exampleAlphaConst 0.3)
    (exampleBaseOp 2) hcond
  have hαL := GridIFS.mul_opNorm_lt_one_of_lt_inv_one_add_opNorm_sub
    exampleGrid exampleUniformWeights 2 (exampleAlphaConst 0.3) (exampleBaseOp 2) hcond
  have hnc := exampleGrid.not_isCompactOperator_fractalOp exampleUniformWeights
    exampleUniformWeights_nonneg sum_exampleUniformWeights 2 exampleUniformWeights_lt_one
    (exampleAlphaConst 0.3) hα (exampleBaseOp 2) hαL
  have hbasis := exampleGrid.exists_schauderBasis_L2 exampleUniformWeights
    exampleUniformWeights_nonneg sum_exampleUniformWeights exampleUniformWeights_lt_one
  exact ⟨hnotfd, hc_lt, hcond, hunit, hfred, hidx, hnc, hbasis⟩

end ConcreteExample

/-! ### 3. Compiling Source-Errata Counterexamples -/

section ErrataCounterexamples

/-- **Erratum witness (`thm3` part (5))**: on `exampleGrid` with `exampleUniformWeights`, taking
$\alpha = \frac{1}{2}\mathbf{1}_{C}$ on the cylinder $C = \mathrm{range}(\Theta_{j_0} \circ
\Theta_{j_0})$, $L = \frac{1}{2}\mathrm{Id} \ne 0$, and $f = \mathbf{1}_{R_{j_1}}$ for
$j_0 \ne j_1$ satisfies $\|\alpha\|_\infty = \frac{1}{2} \ne 0$,
$\|\alpha\|_\infty < \|L\|^{-1} = 2$, $\|\alpha\|_\infty < (1 + \|\mathrm{Id} - L\|)^{-1} = 2/3$,
and $\mathcal{F}_{\Delta, L}^\alpha(f) = f$, while $Lf = \frac{1}{2} f \ne f$. -/
theorem erratum_thm3_part5_ae_counterexample :
    ∃ (α : Lp ℝ ⊤ (exampleGrid.invMeasure exampleUniformWeights))
      (hα : ‖α‖ < 1)
      (L : Lp ℝ 2 (exampleGrid.invMeasure exampleUniformWeights) →L[ℝ]
        Lp ℝ 2 (exampleGrid.invMeasure exampleUniformWeights))
      (f : Lp ℝ 2 (exampleGrid.invMeasure exampleUniformWeights)),
      L ≠ 0 ∧ ‖α‖ ≠ 0 ∧ ‖α‖ < ‖L‖⁻¹ ∧
        exampleGrid.fractalOp exampleUniformWeights exampleUniformWeights_nonneg
          sum_exampleUniformWeights 2 α hα L f = f ∧ L f ≠ f := by
  let j₀ : exampleGrid.SubrectIndex := fun k ↦ ⟨0, by rw [exampleGrid_N k]; decide⟩
  let j₁ : exampleGrid.SubrectIndex := fun k ↦ ⟨1, by rw [exampleGrid_N k]; decide⟩
  have hj_ne : j₀ ≠ j₁ := fun h ↦ by
    have h0 := congrArg (fun g : exampleGrid.SubrectIndex ↦ (g exampleCoord0).1) h
    simp [j₀, j₁] at h0
  let C : Set exampleGrid.Domain := Set.range (Dynamics.wordMap exampleGrid.branchMap [j₀, j₀])
  have hC_meas : MeasurableSet C :=
    (isCompact_range (Dynamics.continuous_wordMap
      (fun i ↦ (exampleGrid.lipschitzWith_branchMap i).continuous) [j₀, j₀])).isClosed.measurableSet
  have _ : IsProbabilityMeasure (exampleGrid.invMeasure exampleUniformWeights) :=
    exampleGrid.isProbabilityMeasure_invMeasure exampleUniformWeights_nonneg
      sum_exampleUniformWeights
  have hC_pos : exampleGrid.invMeasure exampleUniformWeights C ≠ 0 := by
    rw [exampleGrid.invMeasure_cylinder exampleUniformWeights_nonneg sum_exampleUniformWeights]
    simp only [Dynamics.wordProd_cons, Dynamics.wordProd_nil, mul_one, exampleUniformWeights]
    positivity
  let α : Lp ℝ ⊤ (exampleGrid.invMeasure exampleUniformWeights) :=
    indicatorConstLp ⊤ hC_meas (measure_ne_top _ _) (1 / 2 : ℝ)
  have hα_norm : ‖α‖ = (1 / 2 : ℝ) := by
    rw [norm_indicatorConstLp_top hC_pos]
    norm_num
  have hα_lt : ‖α‖ < 1 := by rw [hα_norm]; norm_num
  have hα_ne : ‖α‖ ≠ 0 := by rw [hα_norm]; norm_num
  let L : Lp ℝ 2 (exampleGrid.invMeasure exampleUniformWeights) →L[ℝ]
      Lp ℝ 2 (exampleGrid.invMeasure exampleUniformWeights) :=
    (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ _
  have hnt : Nontrivial (Lp ℝ 2 (exampleGrid.invMeasure exampleUniformWeights)) := by
    refine ⟨⟨Lp.const 2 (exampleGrid.invMeasure exampleUniformWeights) (1 : ℝ), 0, fun h ↦ ?_⟩⟩
    have hnorm : ‖Lp.const 2 (exampleGrid.invMeasure exampleUniformWeights) (1 : ℝ)‖ = 1 := by
      rw [MeasureTheory.Lp.norm_const (p := (2 : ℝ≥0∞))
        (μ := exampleGrid.invMeasure exampleUniformWeights) (1 : ℝ) (by norm_num),
        Measure.real_def, measure_univ]
      norm_num
    rw [h, norm_zero] at hnorm
    norm_num at hnorm
  have hnormL : ‖L‖ = (1 / 2 : ℝ) := by
    dsimp [L]
    rw [norm_smul, ContinuousLinearMap.norm_id, Real.norm_eq_abs]
    norm_num
  have hL_ne : L ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hnormL
    norm_num at hnormL
  have hα_lt_inv : ‖α‖ < ‖L‖⁻¹ := by
    rw [hα_norm, hnormL]
    norm_num
  let f : Lp ℝ 2 (exampleGrid.invMeasure exampleUniformWeights) :=
    indicatorConstLp 2 (exampleGrid.isClosed_subrect j₁).measurableSet
      (measure_ne_top _ _) (1 : ℝ)
  have hf_ne : f ≠ 0 := by
    intro hf0
    have hfn : ‖f‖ = (exampleGrid.invMeasure exampleUniformWeights).real
        (exampleGrid.subrect j₁) ^ (1 / (2 : ℝ)) := by
      simpa [f, ENNReal.toReal_ofNat] using
        norm_indicatorConstLp (p := (2 : ℝ≥0∞)) (μ := exampleGrid.invMeasure exampleUniformWeights)
          (hs := (exampleGrid.isClosed_subrect j₁).measurableSet) (hμs := measure_ne_top _ _)
          (c := (1 : ℝ)) two_ne_zero ENNReal.ofNat_ne_top
    have hj₁_pos : 0 < (exampleGrid.invMeasure exampleUniformWeights).real
        (exampleGrid.subrect j₁) := by
      rw [Measure.real_def, exampleGrid.invMeasure_subrect exampleUniformWeights_nonneg
        sum_exampleUniformWeights j₁, ENNReal.toReal_ofReal (exampleUniformWeights_nonneg j₁)]
      exact exampleUniformWeights_pos j₁
    rw [hf0, norm_zero] at hfn
    have hrpow : 0 < (exampleGrid.invMeasure exampleUniformWeights).real
        (exampleGrid.subrect j₁) ^ (1 / (2 : ℝ)) := Real.rpow_pos_of_pos hj₁_pos _
    linarith
  have hLf_ne : L f ≠ f := by
    intro hLf
    have hsub : f - L f = (1 / 2 : ℝ) • f := by
      dsimp [L]
      rw [smul_apply, ContinuousLinearMap.id_apply]
      module
    have hzero : f - L f = 0 := sub_eq_zero.mpr hLf.symm
    rw [hzero] at hsub
    have h0 : f = 0 := (smul_eq_zero.mp hsub.symm).resolve_left (by norm_num)
    exact hf_ne h0
  have hf_sub_eq : f - L f = (1 / 2 : ℝ) • f := by
    dsimp [L]
    rw [smul_apply, ContinuousLinearMap.id_apply]
    module
  have hprod_zero : exampleGrid.mulLInfLp exampleUniformWeights 2 α
      (exampleGrid.subrectPullback exampleUniformWeights exampleUniformWeights_nonneg
        sum_exampleUniformWeights 2 (f - L f)) = 0 := by
    rw [hf_sub_eq]
    refine Lp.ext (exampleGrid.ae_of_restrict_subrect exampleUniformWeights_nonneg
      sum_exampleUniformWeights fun j ↦ ?_)
    have hmul := ae_restrict_of_ae (μ := exampleGrid.invMeasure exampleUniformWeights)
      (s := exampleGrid.subrect j) (exampleGrid.mulLInfLp_ae_eq exampleUniformWeights 2 α
        (exampleGrid.subrectPullback exampleUniformWeights exampleUniformWeights_nonneg
          sum_exampleUniformWeights 2 ((1 / 2 : ℝ) • f)))
    have hzero := ae_restrict_of_ae (μ := exampleGrid.invMeasure exampleUniformWeights)
      (s := exampleGrid.subrect j) (Lp.coeFn_zero ℝ 2
        (exampleGrid.invMeasure exampleUniformWeights))
    have hpull := ae_restrict_of_ae (μ := exampleGrid.invMeasure exampleUniformWeights)
      (s := exampleGrid.subrect j) (exampleGrid.subrectPullback_ae_eq exampleUniformWeights
        exampleUniformWeights_nonneg sum_exampleUniformWeights 2 ((1 / 2 : ℝ) • f) j)
    have hsmul_f := Lp.coeFn_smul (1 / 2 : ℝ) f
    have hmem := self_mem_ae_restrict (μ := exampleGrid.invMeasure exampleUniformWeights)
      (exampleGrid.isClosed_subrect j).measurableSet
    have hα_nC : ∀ᵐ y ∂(exampleGrid.invMeasure exampleUniformWeights), y ∉ C → (α : _ → ℝ) y = 0 :=
      indicatorConstLp_coeFn_notMem
    by_cases hj : j = j₀
    · subst hj
      have hf_nR1_base : ∀ᵐ x ∂(exampleGrid.invMeasure exampleUniformWeights),
          x ∉ exampleGrid.subrect j₁ → (f : _ → ℝ) x = 0 :=
        indicatorConstLp_coeFn_notMem
      have hf_nR1 : ∀ᵐ x ∂(exampleGrid.invMeasure exampleUniformWeights),
          x ∉ exampleGrid.subrect j₁ → ((1 / 2 : ℝ) • f : _ → ℝ) x = 0 := by
        filter_upwards [hsmul_f, hf_nR1_base] with x hx1 hx2 hxnR1
        rw [hx1, Pi.smul_apply, smul_eq_mul, hx2 hxnR1, mul_zero]
      have h_out : ∀ᵐ x ∂(exampleGrid.invMeasure exampleUniformWeights),
          x ∈ exampleGrid.subrect j₀ → x ∉ exampleGrid.subrect j₁ := by
        have hnull := exampleGrid.invMeasure_subrect_inter_eq_zero exampleUniformWeights_nonneg
          sum_exampleUniformWeights hj_ne
        filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx hx0 hx1
        exact hx ⟨hx0, hx1⟩
      have hcomp_out := exampleGrid.ae_restrict_comp_branchInv exampleUniformWeights_nonneg
        sum_exampleUniformWeights j₀ h_out
      have hcomp_f := exampleGrid.ae_restrict_comp_branchInv exampleUniformWeights_nonneg
        sum_exampleUniformWeights j₀ hf_nR1
      filter_upwards [hmul, hzero, hpull, hmem,
        ae_restrict_of_ae (μ := exampleGrid.invMeasure exampleUniformWeights)
          (s := exampleGrid.subrect j₀) hα_nC,
        hcomp_out, hcomp_f] with y hy_mul hy_0 hy_pull hy_R0 hy_nC hy_co hy_cf
      rw [hy_mul, hy_0, Pi.zero_apply]
      by_cases hyC : y ∈ C
      · obtain ⟨z, rfl⟩ := hyC
        rw [hy_pull hy_R0]
        simp only [Dynamics.wordMap_cons, Dynamics.wordMap_nil, Function.comp_apply,
          id_eq, GridIFS.branchInv_branchMap] at hy_co hy_cf ⊢
        rw [hy_cf (hy_co (exampleGrid.branchMap_mem_subrect j₀ z)), mul_zero]
      · rw [hy_nC hyC, zero_mul]
    · have hC_sub : C ⊆ exampleGrid.subrect j₀ := by
        rintro _ ⟨z, rfl⟩
        simp only [Dynamics.wordMap_cons, Function.comp_apply]
        exact exampleGrid.branchMap_mem_subrect j₀ _
      have h_not_C : ∀ᵐ y ∂((exampleGrid.invMeasure exampleUniformWeights).restrict
          (exampleGrid.subrect j)), y ∉ C := by
        have hnull : exampleGrid.invMeasure exampleUniformWeights
            (exampleGrid.subrect j ∩ exampleGrid.subrect j₀) = 0 :=
          exampleGrid.invMeasure_subrect_inter_eq_zero exampleUniformWeights_nonneg
            sum_exampleUniformWeights hj
        filter_upwards [ae_restrict_of_ae (μ := exampleGrid.invMeasure exampleUniformWeights)
          (s := exampleGrid.subrect j) (compl_mem_ae_iff.mpr hnull), hmem] with y hy hyj hyC
        exact hy ⟨hyj, hC_sub hyC⟩
      filter_upwards [hmul, hzero,
        ae_restrict_of_ae (μ := exampleGrid.invMeasure exampleUniformWeights)
          (s := exampleGrid.subrect j) hα_nC,
        h_not_C] with y hy_mul hy_0 hy_nC hy_nCy
      rw [hy_mul, hy_0, Pi.zero_apply, hy_nC hy_nCy, zero_mul]
  have hfix : exampleGrid.fractalOp exampleUniformWeights exampleUniformWeights_nonneg
      sum_exampleUniformWeights 2 α hα_lt L f = f := by
    rw [GridIFS.fractalOp_apply]
    symm
    refine exampleGrid.fractalFn_unique exampleUniformWeights exampleUniformWeights_nonneg
      sum_exampleUniformWeights 2 α hα_lt L ?_
    rw [GridIFS.rbOp_def, hprod_zero, add_zero]
  exact ⟨α, hα_lt, L, f, hL_ne, hα_ne, hα_lt_inv, hfix, hLf_ne⟩

/-- **Erratum witness (`thm3` part (7))**: for a degenerate vertex probability vector
$p_{\mathbf{j}_0} = 1$, $p_{\mathbf{j}} = 0$ ($\mathbf{j} \ne \mathbf{j}_0$), the space
$L^2(G.\mathrm{Domain}, \mu_p)$ is $1$-dimensional, so $\mathcal{F}_{\Delta, L}^\alpha$ **is** a
compact operator even when $L = \mathrm{Id} \ne 0$ and $\|\alpha\|_\infty < \|L\|^{-1}$. -/
theorem erratum_thm3_part7_dirac_compact :
    let j₀ : exampleGrid.SubrectIndex := fun k ↦ ⟨0, by rw [exampleGrid_N k]; decide⟩
    let p : exampleGrid.SubrectIndex → ℝ := fun j ↦ if j = j₀ then 1 else 0
    have hp0 : ∀ j, 0 ≤ p j := fun j ↦ by dsimp [p]; split_ifs <;> norm_num
    have hp1 : ∑ j, p j = 1 := by simp [p]
    let α : Lp ℝ ⊤ (exampleGrid.invMeasure p) :=
      have _ : IsProbabilityMeasure (exampleGrid.invMeasure p) :=
        exampleGrid.isProbabilityMeasure_invMeasure hp0 hp1
      Lp.const ⊤ (exampleGrid.invMeasure p) (1 / 2 : ℝ)
    let L := ContinuousLinearMap.id ℝ (Lp ℝ 2 (exampleGrid.invMeasure p))
    have hα : ‖α‖ < 1 := by
      have _ : IsProbabilityMeasure (exampleGrid.invMeasure p) :=
        exampleGrid.isProbabilityMeasure_invMeasure hp0 hp1
      exact (MeasureTheory.Lp.norm_const_le (p := (⊤ : ℝ≥0∞)) (μ := exampleGrid.invMeasure p)
        (c := (1 / 2 : ℝ))).trans_lt (by norm_num)
    L ≠ 0 ∧ ‖α‖ < ‖L‖⁻¹ ∧
      IsCompactOperator (exampleGrid.fractalOp p hp0 hp1 2 α hα L) := by
  let j₀ : exampleGrid.SubrectIndex := fun k ↦ ⟨0, by rw [exampleGrid_N k]; decide⟩
  let p : exampleGrid.SubrectIndex → ℝ := fun j ↦ if j = j₀ then 1 else 0
  have hp0 : ∀ j, 0 ≤ p j := fun j ↦ by dsimp [p]; split_ifs <;> norm_num
  have hp1 : ∑ j, p j = 1 := by simp [p]
  have _ : IsProbabilityMeasure (exampleGrid.invMeasure p) :=
    exampleGrid.isProbabilityMeasure_invMeasure hp0 hp1
  let α : Lp ℝ ⊤ (exampleGrid.invMeasure p) := Lp.const ⊤ (exampleGrid.invMeasure p) (1 / 2 : ℝ)
  let L := ContinuousLinearMap.id ℝ (Lp ℝ 2 (exampleGrid.invMeasure p))
  have hα : ‖α‖ < 1 :=
    (MeasureTheory.Lp.norm_const_le (p := (⊤ : ℝ≥0∞)) (μ := exampleGrid.invMeasure p)
      (c := (1 / 2 : ℝ))).trans_lt (by norm_num)
  have hnt : Nontrivial (Lp ℝ 2 (exampleGrid.invMeasure p)) := by
    refine ⟨⟨Lp.const 2 (exampleGrid.invMeasure p) (1 : ℝ), 0, fun h ↦ ?_⟩⟩
    have hnorm : ‖Lp.const 2 (exampleGrid.invMeasure p) (1 : ℝ)‖ = 1 := by
      rw [MeasureTheory.Lp.norm_const (p := (2 : ℝ≥0∞)) (μ := exampleGrid.invMeasure p) (1 : ℝ)
        (by norm_num), Measure.real_def, measure_univ]
      norm_num
    rw [h, norm_zero] at hnorm
    norm_num at hnorm
  have hnormL : ‖L‖ = 1 := ContinuousLinearMap.norm_id
  have hL_ne : L ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hnormL
    norm_num at hnormL
  have hfd : FiniteDimensional ℝ (Lp ℝ 2 (exampleGrid.invMeasure p)) :=
    exampleGrid.finiteDimensional_Lp_dirac j₀ 2
  have hproper : ProperSpace (Lp ℝ 2 (exampleGrid.invMeasure p)) :=
    FiniteDimensional.proper ℝ _
  refine ⟨hL_ne, ?_, isCompactOperator_of_locallyCompactSpace_dom _⟩
  rw [hnormL, inv_one]
  exact hα

/-- **Erratum witness (eq. `\eqref{D5}`)**: for the $2 \times 2$ partition $\{0, 1, 2\}$ of
`[0, 2]` (`GridIFS.canonicalUnitGrid`) and the $1$-based even subinterval index $j = 2$ ($0$-based
`j = 1`, where $\alpha = (y_1 - y_2)/(y_2 - y_0)$), the printed formula
$\beta_{\text{printed}} = \frac{y_1 y_2 - y_2 y_0}{y_2 - y_0}$ gives
$\alpha y_0 + \beta_{\text{printed}} = 1 \ne y_2 = 2$, violating eq. `\eqref{D1}`, whereas
`GridIFS.canonicalUnitGrid.v` yields $2$. -/
theorem erratum_eqD5_affineBeta_counterexample :
    let y : Fin 3 → ℝ := fun i ↦ (i : ℝ)
    let alphaEven : ℝ := (y 1 - y 2) / (y 2 - y 0)
    let betaPrinted : ℝ := (y 1 * y 2 - y 2 * y 0) / (y 2 - y 0)
    alphaEven * y 0 + betaPrinted ≠ y 2 ∧
      GridIFS.canonicalUnitGrid.v ⟨0, by decide⟩ ⟨1, by decide⟩ (y 0) = y 2 := by
  refine ⟨by norm_num, ?_⟩
  have hodd := GridIFS.canonicalUnitGrid.hv_even ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  simpa [GridIFS.canonicalUnitGrid_y] using hodd.1

end ErrataCounterexamples

end Papers.arxiv_2504_06117
