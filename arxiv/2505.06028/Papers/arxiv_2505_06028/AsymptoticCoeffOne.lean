module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Emma Caizergues, François Durand, Marc Noy,
Élie de Panafieu, and Vlady Ravelomanana, "Probability of a Condorcet Winner for Large
Electorates: An Analytic Combinatorics Approach", arXiv:2505.06028 (v1),
https://arxiv.org/abs/2505.06028. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Analytic.Multivariate.CumulantSmoothness
public import PaperLib.Combinatorics.Analytic.Multivariate.Defs
public import PaperLib.Combinatorics.Analytic.Multivariate.GaussianIntegrals
public import Papers.arxiv_2505_06028.AsymptoticCoeff
public import Papers.arxiv_2505_06028.AsymptoticExpansion
public import Papers.arxiv_2505_06028.AsymptoticTaylor
public import Papers.arxiv_2505_06028.AsymptoticTaylorOne
public import Papers.arxiv_2505_06028.BoundarySaddle
public import Papers.arxiv_2505_06028.CultureApplications
public import Papers.arxiv_2505_06028.Defs
public import Papers.arxiv_2505_06028.ImpartialProps
public import Papers.arxiv_2505_06028.SaddlePointExistence

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Explicit First-Order Coefficient $a_{1,n}$ and Source-Formula Disproofs (`arXiv:2505.06028`)

Formalizes Lemma `\label{th:compute_a1}` (`arxiv.tex`, Appendix A.4, lines 3461–3624), giving the
explicit orthant-Gaussian integral formula `asymptCoeff_one` for $a_{1,n}$ in the multivariate
boundary-saddle asymptotic expansion, together with explicit counterexample disproofs and
non-vacuity witnesses for the three remaining compiled discrepancies in `arXiv:2505.06028v1`:

1. **Leading coefficient $a_0$ (`arxiv.tex`, lines 3168–3171)**:
   disproof `asymptCoeff_zero_prose_formula_ne` showing that omitting the prefactor
   $A(\bm{\zeta})/\prod_{j \in \mathcal{S}}(1-\zeta_j)$ and the factor $1/2$ in the Gaussian
   exponent fails even on generic $3$-candidate Impartial Culture ($m = 3$, $A = 1$,
   $\bm{\tau} = \bm{0}$, $\bm{\zeta} = \bm{1}$), where $a_0 = 1/2$ vs.
   $\int_{(0,\infty)^2} e^{-\bm{u}^{\mathsf{T}} M \bm{u}}\,d\bm{u} / \sqrt{(2\pi)^2 \det H} = 1/4$.
2. **First-order $A$-gradient term (`arxiv.tex`, lines 3502 and 3520)**:
   disproof `asymptCoeff_one_prose_grad_formula_ne` showing that replacing
   $\mathrm{diag}(\bm{\zeta})\nabla_A(\bm{\zeta})$ by $\nabla_A(\bm{\zeta})$ fails on generic
   $3$-candidate Impartial Culture with $A(\bm{z}) = 1 + z_1$, $\bm{\lambda} = (1/4, 1/2)$
   ($\zeta_0 < 1$, $\zeta_1 = 1$), because $\zeta_0 \partial_0 A(\bm{\zeta}) \neq \partial_0
   A(\bm{\zeta})$.
3. **Vanishing cumulant gradient conclusion (`arxiv.tex`, lines 4422–4423)**: disproof
`cumulantGrad_eq_zero_prose_claim_false`
   showing that for any generic culture with $m \ge 2$ candidates (witnessed explicitly by
   `impartialCulture 2`), no $\bm{\tau} \in \mathbb{R}^{m-1}$ satisfies
   $\nabla K(\bm{\tau}) = \bm{0}$.

## Main declarations

- `asymptCoeff_one`: explicit integral formula for `asymptCoeff B A τ 1 dvec`.
- `asymptCoeff_zero_prose_formula_ne`: counterexample disproving the literal $a_0$ display in
  `arxiv.tex` lines 3168–3171.
- `asymptCoeff_one_prose_grad_formula_ne`: counterexample disproving the literal
  $\nabla_A(\bm{\zeta})$ term in `arxiv.tex` lines 3502 and 3520.
- `cumulantGrad_eq_zero_prose_claim_false`: counterexample disproving the literal
  $\nabla K(\bm{\tau}) = \bm{0}$ conclusion in `arxiv.tex` lines 4422–4423.

## Source correspondence

- `arxiv.tex`:
  - Appendix A.4 (`\label{th:asympt_expansion}`, lines 3168–3171; `\label{th:compute_a1}`,
    `\eqref{eq:replace_in_phi3t}`, lines 3461–3624).
  - Appendix B.1 (`\label{th_conditions-P-satisfied}`, lines 4403–4473).

## Formalization notes

- Logs and formally refutes the three compiled Appendix A.4 and Appendix B.1 discrepancies under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2505_06028

open Asymptotics Filter MeasureTheory MvPowerSeries
open scoped Matrix Topology

/-! ### 1. Explicit First-Order Asymptotic Coefficient $a_{1,n}$ -/

private lemma continuous_sum_finset {α E ι : Type*} [TopologicalSpace α] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_sum_finset {α E ι : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {α E ι : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma mul_three_le_sum_cube {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x * y * z ≤ x ^ 3 + y ^ 3 + z ^ 3 := by
  have h1 : 0 ≤ (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by positivity
  have h2 : 2 * (x ^ 3 + y ^ 3 + z ^ 3 - 3 * x * y * z) =
      (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by ring
  have h3 : 0 ≤ x * y * z := by positivity
  linarith

private lemma evalIPoly_eq_eval₂Hom {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (t : Fin d → ℂ) :
    evalIPoly P t = MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) (fun j ↦ Complex.I * t j) P := by
  rw [evalIPoly_def, MvPolynomial.coe_eval₂Hom]

private lemma evalIPoly_C_mul_X {d : ℕ} (c : ℝ) (j : Fin d) (t : Fin d → ℂ) :
    evalIPoly (MvPolynomial.C c * MvPolynomial.X j) t = Complex.I * ((c : ℂ) * t j) := by
  rw [evalIPoly_eq_eval₂Hom, map_mul, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
    MvPolynomial.eval₂_X]
  change (c : ℂ) * (Complex.I * t j) = _
  ring

private lemma evalIPoly_X_mul_X_mul_X {d : ℕ} (j k l : Fin d) (t : Fin d → ℂ) :
    evalIPoly (MvPolynomial.X j * MvPolynomial.X k * MvPolynomial.X l) t =
      -Complex.I * (t j * t k * t l) := by
  rw [evalIPoly_eq_eval₂Hom, map_mul, map_mul, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
    MvPolynomial.eval₂_X, MvPolynomial.eval₂_X]
  calc (Complex.I * t j) * (Complex.I * t k) * (Complex.I * t l)
      = Complex.I ^ 2 * Complex.I * (t j * t k * t l) := by ring
    _ = -Complex.I * (t j * t k * t l) := by rw [Complex.I_sq]; ring

private lemma evalIPoly_C_mul_X_mul_X_mul_X {d : ℕ} (c : ℝ) (j k l : Fin d)
    (t : Fin d → ℂ) :
    evalIPoly (MvPolynomial.C c * MvPolynomial.X j * MvPolynomial.X k * MvPolynomial.X l) t =
      -Complex.I * ((c : ℂ) * (t j * t k * t l)) := by
  rw [evalIPoly_eq_eval₂Hom, map_mul, map_mul, map_mul, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X]
  change (c : ℂ) * (Complex.I * t j) * (Complex.I * t k) * (Complex.I * t l) = _
  calc (c : ℂ) * (Complex.I * t j) * (Complex.I * t k) * (Complex.I * t l)
      = Complex.I ^ 2 * Complex.I * ((c : ℂ) * (t j * t k * t l)) := by ring
    _ = -Complex.I * ((c : ℂ) * (t j * t k * t l)) := by rw [Complex.I_sq]; ring

private lemma integrable_prod_abs_pow_mul_orthG {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) (C : Finset (Fin d)) (m : C →₀ ℕ) :
    Integrable (fun u : C → ℝ ↦
      (∏ i : C, |u i| ^ (m i)) *
        Real.exp (-(dotProduct u ((H⁻¹.submatrix Subtype.val Subtype.val).mulVec u)) / 2)) := by
  classical
  let M : Matrix C C ℝ := H⁻¹.submatrix Subtype.val Subtype.val
  have hM : M.PosDef := hH.inv.submatrix Subtype.coe_injective
  let e : C ≃ Fin (Fintype.card C) := Fintype.equivFin C
  let M' : Matrix (Fin (Fintype.card C)) (Fin (Fintype.card C)) ℝ := M.submatrix e.symm e.symm
  have hM' : M'.PosDef := hM.submatrix e.symm.injective
  let m' : Fin (Fintype.card C) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun a ↦ m (e.symm a))
  let pe : (C → ℝ) ≃ᵐ (Fin (Fintype.card C) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card C) ↦ ℝ) e
  have hpe : ∀ u : C → ℝ, ∀ a : Fin (Fintype.card C), pe u a = u (e.symm a) := fun u a ↦ by
    simp [pe, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have hdot_eq : ∀ u : C → ℝ,
      dotProduct u (M.mulVec u) = dotProduct (pe u) (M'.mulVec (pe u)) := fun u ↦ by
    simp only [dotProduct, Matrix.mulVec, M', Matrix.submatrix_apply, hpe]
    rw [← Equiv.sum_comp e.symm (fun i ↦ u i * ∑ j : C, M i j * u j)]
    exact Finset.sum_congr rfl fun a _ ↦ congr_arg _
      (Equiv.sum_comp e.symm (fun j ↦ M (e.symm a) j * u j)).symm
  have hprod_eq : ∀ u : C → ℝ,
      (∏ i : C, |u i| ^ (m i)) =
        ∏ a : Fin (Fintype.card C), ‖Complex.poleShift ∅ (pe u) a‖ ^ (m' a) := fun u ↦ by
    have hm' : ∀ a, m' a = m (e.symm a) := fun _ ↦ rfl
    simp_rw [Complex.poleShift_empty, Complex.norm_real, Real.norm_eq_abs, hpe, hm']
    exact (Equiv.prod_comp e.symm (fun i : C ↦ |u i| ^ (m i))).symm
  have hfn_eq : (fun u : C → ℝ ↦
      (∏ i : C, |u i| ^ (m i)) * Real.exp (-(dotProduct u (M.mulVec u)) / 2)) =
      fun u : C → ℝ ↦
        (∏ a : Fin (Fintype.card C), ‖Complex.poleShift ∅ (pe u) a‖ ^ (m' a)) *
          Real.exp (-(dotProduct (pe u) (M'.mulVec (pe u))) / 2) := by
    ext u
    rw [hprod_eq u, hdot_eq u]
  rw [hfn_eq]
  exact ((volume_measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card C) ↦ ℝ)
    e).integrable_comp_emb pe.measurableEmbedding).mpr
    (hM'.integrable_prod_norm_poleShift_pow_mul_exp ∅ m')

private lemma integrable_abs_coord_pow_mul_orthG {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) (C : Finset (Fin d)) (i : C) (k : ℕ) :
    Integrable (fun u : C → ℝ ↦
      |u i| ^ k *
        Real.exp (-(dotProduct u ((H⁻¹.submatrix Subtype.val Subtype.val).mulVec u)) / 2)) := by
  refine (integrable_prod_abs_pow_mul_orthG hH C (Finsupp.single i k)).congr
    (Eventually.of_forall fun u ↦ ?_)
  have hprod : (∏ j : C, |u j| ^ ((Finsupp.single i k : C →₀ ℕ) j)) = |u i| ^ k := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simp_rw [hprod]

private lemma continuous_orthG {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (C : Finset (Fin d)) :
    Continuous (fun u : C → ℝ ↦
      Real.exp (-(dotProduct u ((H⁻¹.submatrix Subtype.val Subtype.val).mulVec u)) / 2)) := by
  refine Real.continuous_exp.comp (Continuous.div_const (Continuous.neg ?_) 2)
  simp only [dotProduct, Matrix.mulVec]
  exact continuous_sum_finset Finset.univ fun a _ ↦
    (continuous_apply a).mul (continuous_sum_finset Finset.univ fun b _ ↦
      continuous_const.mul (continuous_apply b))

private lemma padFromCritical_mulVec_eq {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (τ : Fin d → ℝ) (u : MvPowerSeries.criticalSet τ → ℝ) (a : Fin d) :
    H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u) a =
      ∑ k : MvPowerSeries.criticalSet τ, H⁻¹ a k.1 * u k := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ (MvPowerSeries.criticalSet τ))
    (fun k _ hk ↦ by rw [MvPowerSeries.padFromCritical_of_notMem τ u hk, mul_zero]),
    ← Finset.sum_coe_sort (MvPowerSeries.criticalSet τ)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [MvPowerSeries.padFromCritical_of_mem τ u k.2]

private lemma continuous_padFromCritical_mulVec {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (τ : Fin d → ℝ) (a : Fin d) :
    Continuous (fun u : MvPowerSeries.criticalSet τ → ℝ ↦
      H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u) a) := by
  simp_rw [padFromCritical_mulVec_eq]
  exact continuous_sum_finset Finset.univ fun k _ ↦ continuous_const.mul (continuous_apply k)

private lemma abs_padFromCritical_mulVec_le {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (τ : Fin d → ℝ) (u : MvPowerSeries.criticalSet τ → ℝ) (a : Fin d) :
    |H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u) a| ≤
      ∑ k : MvPowerSeries.criticalSet τ, |H⁻¹ a k.1| * |u k| := by
  rw [padFromCritical_mulVec_eq]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ abs_mul _ _)

private lemma integrable_abs_padFromCritical_mulVec_mul_orthG {d : ℕ}
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) (τ : Fin d → ℝ) (a : Fin d) :
    Integrable (fun u : MvPowerSeries.criticalSet τ → ℝ ↦
      |H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u) a| *
        Real.exp (-(dotProduct u ((MvPowerSeries.criticalInvSubmatrix H τ).mulVec u)) / 2)) := by
  let C := MvPowerSeries.criticalSet τ
  let g : (C → ℝ) → ℝ := fun u ↦
    Real.exp (-(dotProduct u ((H⁻¹.submatrix Subtype.val Subtype.val).mulVec u)) / 2)
  have hmeas : AEStronglyMeasurable (fun u : C → ℝ ↦
      |H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u) a| *
        Real.exp (-(dotProduct u ((MvPowerSeries.criticalInvSubmatrix H τ).mulVec u)) / 2)) := by
    rw [MvPowerSeries.criticalInvSubmatrix_def]
    exact ((continuous_padFromCritical_mulVec H τ a).abs.mul
      (continuous_orthG H C)).aestronglyMeasurable
  have hdom : Integrable (fun u : C → ℝ ↦ ∑ k : C, |H⁻¹ a k.1| * (|u k| * g u)) :=
    integrable_sum_finset Finset.univ fun k _ ↦
      ((integrable_abs_coord_pow_mul_orthG hH C k 1).congr
        (Eventually.of_forall fun u ↦ by simp only [pow_one]; rfl)).const_mul |H⁻¹ a k.1|
  refine hdom.mono' hmeas (Eventually.of_forall fun u ↦ ?_)
  rw [MvPowerSeries.criticalInvSubmatrix_def, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (abs_nonneg _), abs_of_pos (Real.exp_pos _)]
  calc |H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u) a| * g u
      ≤ (∑ k : C, |H⁻¹ a k.1| * |u k|) * g u :=
        mul_le_mul_of_nonneg_right (abs_padFromCritical_mulVec_le H τ u a) (Real.exp_pos _).le
    _ = ∑ k : C, |H⁻¹ a k.1| * (|u k| * g u) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma integrable_abs_padFromCritical_mulVec_cube_mul_orthG {d : ℕ}
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) (τ : Fin d → ℝ) (a : Fin d) :
    Integrable (fun u : MvPowerSeries.criticalSet τ → ℝ ↦
      |H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u) a| ^ 3 *
        Real.exp (-(dotProduct u ((MvPowerSeries.criticalInvSubmatrix H τ).mulVec u)) / 2)) := by
  let C := MvPowerSeries.criticalSet τ
  let g : (C → ℝ) → ℝ := fun u ↦
    Real.exp (-(dotProduct u ((H⁻¹.submatrix Subtype.val Subtype.val).mulVec u)) / 2)
  have hmeas : AEStronglyMeasurable (fun u : C → ℝ ↦
      |H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u) a| ^ 3 *
        Real.exp (-(dotProduct u ((MvPowerSeries.criticalInvSubmatrix H τ).mulVec u)) / 2)) := by
    rw [MvPowerSeries.criticalInvSubmatrix_def]
    exact (((continuous_padFromCritical_mulVec H τ a).abs.pow 3).mul
      (continuous_orthG H C)).aestronglyMeasurable
  have hterm : ∀ k₁ k₂ k₃ : C, Integrable (fun u : C → ℝ ↦
      (|H⁻¹ a k₁.1| * |H⁻¹ a k₂.1| * |H⁻¹ a k₃.1|) *
        (|u k₁| ^ 3 * g u + |u k₂| ^ 3 * g u + |u k₃| ^ 3 * g u)) := fun k₁ k₂ k₃ ↦
    (((integrable_abs_coord_pow_mul_orthG hH C k₁ 3).add
      (integrable_abs_coord_pow_mul_orthG hH C k₂ 3)).add
      (integrable_abs_coord_pow_mul_orthG hH C k₃ 3)).const_mul _
  have hdom : Integrable (fun u : C → ℝ ↦
      ∑ k₁ : C, ∑ k₂ : C, ∑ k₃ : C,
        (|H⁻¹ a k₁.1| * |H⁻¹ a k₂.1| * |H⁻¹ a k₃.1|) *
          (|u k₁| ^ 3 * g u + |u k₂| ^ 3 * g u + |u k₃| ^ 3 * g u)) :=
    integrable_sum_finset Finset.univ fun k₁ _ ↦
      integrable_sum_finset Finset.univ fun k₂ _ ↦
        integrable_sum_finset Finset.univ fun k₃ _ ↦ hterm k₁ k₂ k₃
  refine hdom.mono' hmeas (Eventually.of_forall fun u ↦ ?_)
  rw [MvPowerSeries.criticalInvSubmatrix_def, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (pow_nonneg (abs_nonneg _) 3), abs_of_pos (Real.exp_pos _)]
  have hpow : |H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u) a| ^ 3 ≤
      (∑ k : C, |H⁻¹ a k.1| * |u k|) ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_padFromCritical_mulVec_le H τ u a) 3
  have hexp : (∑ k : C, |H⁻¹ a k.1| * |u k|) ^ 3 =
      ∑ k₁ : C, ∑ k₂ : C, ∑ k₃ : C,
        (|H⁻¹ a k₁.1| * |H⁻¹ a k₂.1| * |H⁻¹ a k₃.1|) * (|u k₁| * |u k₂| * |u k₃|) := by
    rw [pow_three]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦
      Finset.sum_congr rfl fun k₃ _ ↦ by ring
  have hcub : ∀ k₁ k₂ k₃ : C,
      (|H⁻¹ a k₁.1| * |H⁻¹ a k₂.1| * |H⁻¹ a k₃.1|) * (|u k₁| * |u k₂| * |u k₃|) ≤
        (|H⁻¹ a k₁.1| * |H⁻¹ a k₂.1| * |H⁻¹ a k₃.1|) *
          (|u k₁| ^ 3 + |u k₂| ^ 3 + |u k₃| ^ 3) := fun k₁ k₂ k₃ ↦
    mul_le_mul_of_nonneg_left
      (mul_three_le_sum_cube (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)) (by positivity)
  have hbound : |H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u) a| ^ 3 ≤
      ∑ k₁ : C, ∑ k₂ : C, ∑ k₃ : C,
        (|H⁻¹ a k₁.1| * |H⁻¹ a k₂.1| * |H⁻¹ a k₃.1|) *
          (|u k₁| ^ 3 + |u k₂| ^ 3 + |u k₃| ^ 3) :=
    hpow.trans (hexp ▸ Finset.sum_le_sum fun k₁ _ ↦ Finset.sum_le_sum fun k₂ _ ↦
      Finset.sum_le_sum fun k₃ _ ↦ hcub k₁ k₂ k₃)
  calc |H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u) a| ^ 3 * g u
      ≤ (∑ k₁ : C, ∑ k₂ : C, ∑ k₃ : C,
          (|H⁻¹ a k₁.1| * |H⁻¹ a k₂.1| * |H⁻¹ a k₃.1|) *
            (|u k₁| ^ 3 + |u k₂| ^ 3 + |u k₃| ^ 3)) * g u :=
        mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
    _ = ∑ k₁ : C, ∑ k₂ : C, ∑ k₃ : C,
          (|H⁻¹ a k₁.1| * |H⁻¹ a k₂.1| * |H⁻¹ a k₃.1|) *
            (|u k₁| ^ 3 * g u + |u k₂| ^ 3 * g u + |u k₃| ^ 3 * g u) := by
        simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦
          Finset.sum_congr rfl fun k₃ _ ↦ by ring

private lemma integrableOn_linear_orthG {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) (τ : Fin d → ℝ) (v : Fin d → ℝ) :
    IntegrableOn (fun u : MvPowerSeries.criticalSet τ → ℝ ↦
      dotProduct v (H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u)) *
        Real.exp (-(dotProduct u ((MvPowerSeries.criticalInvSubmatrix H τ).mulVec u)) / 2))
      (Set.pi Set.univ (fun _ : MvPowerSeries.criticalSet τ ↦ Set.Ioi (0 : ℝ))) := by
  let C := MvPowerSeries.criticalSet τ
  let g : (C → ℝ) → ℝ := fun u ↦
    Real.exp (-(dotProduct u ((MvPowerSeries.criticalInvSubmatrix H τ).mulVec u)) / 2)
  have hmeas : AEStronglyMeasurable (fun u : C → ℝ ↦
      dotProduct v (H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u)) * g u) := by
    have hcont : Continuous (fun u : C → ℝ ↦
        dotProduct v (H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u)) * g u) := by
      refine Continuous.mul (continuous_sum_finset Finset.univ fun j _ ↦
        continuous_const.mul (continuous_padFromCritical_mulVec H τ j)) ?_
      dsimp only [g]
      rw [MvPowerSeries.criticalInvSubmatrix_def]
      exact continuous_orthG H C
    exact hcont.aestronglyMeasurable
  have hdom : Integrable (fun u : C → ℝ ↦
      ∑ j : Fin d, |v j| * (|H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u) j| * g u)) :=
    integrable_sum_finset Finset.univ fun j _ ↦
      (integrable_abs_padFromCritical_mulVec_mul_orthG hH τ j).const_mul |v j|
  refine (hdom.mono' hmeas (Eventually.of_forall fun u ↦ ?_)).integrableOn
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hdp : |dotProduct v (H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u))| ≤
      ∑ j : Fin d, |v j| * |H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u) j| := by
    rw [dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    exact Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
  calc |dotProduct v (H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u))| * g u
      ≤ (∑ j : Fin d, |v j| * |H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u) j|) * g u :=
        mul_le_mul_of_nonneg_right hdp (Real.exp_pos _).le
    _ = ∑ j : Fin d, |v j| * (|H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u) j| * g u) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integrableOn_cubic_orthG {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) (τ : Fin d → ℝ) (j₀ k₀ l₀ : Fin d) :
    IntegrableOn (fun u : MvPowerSeries.criticalSet τ → ℝ ↦
      (let μ := H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u);
       -μ j₀ * μ k₀ * μ l₀ + (H⁻¹ k₀ l₀ * μ j₀ + H⁻¹ j₀ l₀ * μ k₀ + H⁻¹ j₀ k₀ * μ l₀)) *
        Real.exp (-(dotProduct u ((MvPowerSeries.criticalInvSubmatrix H τ).mulVec u)) / 2))
      (Set.pi Set.univ (fun _ : MvPowerSeries.criticalSet τ ↦ Set.Ioi (0 : ℝ))) := by
  let C := MvPowerSeries.criticalSet τ
  let μ : (C → ℝ) → Fin d → ℝ := fun u ↦ H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u)
  let g : (C → ℝ) → ℝ := fun u ↦
    Real.exp (-(dotProduct u ((MvPowerSeries.criticalInvSubmatrix H τ).mulVec u)) / 2)
  have hmeas : AEStronglyMeasurable (fun u : C → ℝ ↦
      (-μ u j₀ * μ u k₀ * μ u l₀ +
        (H⁻¹ k₀ l₀ * μ u j₀ + H⁻¹ j₀ l₀ * μ u k₀ + H⁻¹ j₀ k₀ * μ u l₀)) * g u) := by
    have hj := continuous_padFromCritical_mulVec H τ j₀
    have hk := continuous_padFromCritical_mulVec H τ k₀
    have hl := continuous_padFromCritical_mulVec H τ l₀
    have hg : Continuous g := by
      dsimp only [g]
      rw [MvPowerSeries.criticalInvSubmatrix_def]
      exact continuous_orthG H C
    exact ((((hj.neg.mul hk).mul hl).add
      (((continuous_const.mul hj).add (continuous_const.mul hk)).add
        (continuous_const.mul hl))).mul hg).aestronglyMeasurable
  have hint_c : ∀ a : Fin d, Integrable (fun u : C → ℝ ↦ |μ u a| ^ 3 * g u) :=
    integrable_abs_padFromCritical_mulVec_cube_mul_orthG hH τ
  have hint_l : ∀ a : Fin d, Integrable (fun u : C → ℝ ↦ |μ u a| * g u) :=
    integrable_abs_padFromCritical_mulVec_mul_orthG hH τ
  have hdom : Integrable (fun u : C → ℝ ↦
      (|μ u j₀| ^ 3 * g u + |μ u k₀| ^ 3 * g u + |μ u l₀| ^ 3 * g u) +
        (|H⁻¹ k₀ l₀| * (|μ u j₀| * g u) + |H⁻¹ j₀ l₀| * (|μ u k₀| * g u) +
          |H⁻¹ j₀ k₀| * (|μ u l₀| * g u))) :=
    (((hint_c j₀).add (hint_c k₀)).add (hint_c l₀)).add
      ((((hint_l j₀).const_mul _).add ((hint_l k₀).const_mul _)).add
        ((hint_l l₀).const_mul _))
  refine (hdom.mono' hmeas (Eventually.of_forall fun u ↦ ?_)).integrableOn
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hxyz : |-μ u j₀ * μ u k₀ * μ u l₀| ≤ |μ u j₀| ^ 3 + |μ u k₀| ^ 3 + |μ u l₀| ^ 3 := by
    rw [abs_mul, abs_mul, abs_neg]
    exact mul_three_le_sum_cube (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
  have hlin_bd : |H⁻¹ k₀ l₀ * μ u j₀ + H⁻¹ j₀ l₀ * μ u k₀ + H⁻¹ j₀ k₀ * μ u l₀| ≤
      |H⁻¹ k₀ l₀| * |μ u j₀| + |H⁻¹ j₀ l₀| * |μ u k₀| + |H⁻¹ j₀ k₀| * |μ u l₀| := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (le_of_eq (abs_mul _ _)) (le_of_eq (abs_mul _ _))))
      (le_of_eq (abs_mul _ _)))
  have htot : |-μ u j₀ * μ u k₀ * μ u l₀ +
      (H⁻¹ k₀ l₀ * μ u j₀ + H⁻¹ j₀ l₀ * μ u k₀ + H⁻¹ j₀ k₀ * μ u l₀)| ≤
      (|μ u j₀| ^ 3 + |μ u k₀| ^ 3 + |μ u l₀| ^ 3) +
        (|H⁻¹ k₀ l₀| * |μ u j₀| + |H⁻¹ j₀ l₀| * |μ u k₀| + |H⁻¹ j₀ k₀| * |μ u l₀|) :=
    (abs_add_le _ _).trans (add_le_add hxyz hlin_bd)
  calc |-μ u j₀ * μ u k₀ * μ u l₀ +
        (H⁻¹ k₀ l₀ * μ u j₀ + H⁻¹ j₀ l₀ * μ u k₀ + H⁻¹ j₀ k₀ * μ u l₀)| * g u
      ≤ ((|μ u j₀| ^ 3 + |μ u k₀| ^ 3 + |μ u l₀| ^ 3) +
          (|H⁻¹ k₀ l₀| * |μ u j₀| + |H⁻¹ j₀ l₀| * |μ u k₀| + |H⁻¹ j₀ k₀| * |μ u l₀|)) * g u :=
        mul_le_mul_of_nonneg_right htot (Real.exp_pos _).le
    _ = (|μ u j₀| ^ 3 * g u + |μ u k₀| ^ 3 * g u + |μ u l₀| ^ 3 * g u) +
          (|H⁻¹ k₀ l₀| * (|μ u j₀| * g u) + |H⁻¹ j₀ l₀| * (|μ u k₀| * g u) +
            |H⁻¹ j₀ k₀| * (|μ u l₀| * g u)) := by
        ring

private lemma asymptCoeff_one_dim_zero (B A : MvPowerSeries (Fin 0) ℝ) [B.HasNonnegCoeffs]
    (hrank : B.HasFullRank) {lam τ : Fin 0 → ℝ} (hτ_mem : τ ∈ B.logConvDomain)
    (hτ_grad : B.cumulantGrad τ = lam) (hζ_le : ∀ j : Fin 0, Real.exp (τ j) ≤ 1)
    (dvec : Fin 0 → ℝ) :
    asymptCoeff B A τ 1 dvec = 0 := by
  have hP0 : asymptTaylorPoly B A τ 1 dvec = 0 := by
    rw [asymptTaylorPoly_one hrank hτ_mem hτ_grad hζ_le dvec]
    simp [Finset.univ_eq_empty]
  rw [asymptCoeff_def]
  dsimp only
  rw [hP0]
  have hev0 : ∀ s : Fin 0 → ℝ,
      evalIPoly (0 : MvPolynomial (Fin 0) ℝ) (Complex.poleShift (criticalSet τ) s) = 0 :=
    fun s ↦ by rw [evalIPoly_def, MvPolynomial.eval₂_zero]
  simp_rw [hev0, zero_mul, zero_div]
  simp

private lemma asymptCoeff_one_integral_id {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) (τ : Fin d → ℝ) (cS cA : ℝ) (w : Fin d → ℝ)
    (T : Fin d → Fin d → Fin d → ℝ) :
    let C := MvPowerSeries.criticalSet τ
    let M := MvPowerSeries.criticalInvSubmatrix H τ
    (Complex.I ^ C.card / ((2 * Real.pi : ℂ) ^ d)) *
      (∫ s : Fin d → ℝ,
        ((cS : ℂ) * ((cA : ℂ) *
          (∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
            -Complex.I * ((T j k l : ℂ) *
              (Complex.poleShift C s j * Complex.poleShift C s k * Complex.poleShift C s l))) +
          Complex.I * ∑ j : Fin d, (w j : ℂ) * Complex.poleShift C s j)) *
        Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ l : Fin d,
          (H j l : ℂ) * Complex.poleShift C s j * Complex.poleShift C s l) /
        ∏ j ∈ C, ((s j : ℂ) + Complex.I)) =
    ((cS * (1 / Real.sqrt ((2 * Real.pi) ^ d * H.det)) *
      ∫ u : C → ℝ in Set.pi Set.univ (fun _ : C ↦ Set.Ioi (0 : ℝ)),
        (cA * (∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          (let μ := H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u);
           T j k l * (-μ j * μ k * μ l + (H⁻¹ k l * μ j + H⁻¹ j l * μ k + H⁻¹ j k * μ l)))) -
          dotProduct w (H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u))) *
        Real.exp (-(dotProduct u (M.mulVec u)) / 2) : ℝ) : ℂ) := by
  intro C M
  let ker : (Fin d → ℝ) → ℂ := fun s ↦
    Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ l : Fin d,
      (H j l : ℂ) * Complex.poleShift C s j * Complex.poleShift C s l) /
    ∏ j ∈ C, ((s j : ℂ) + Complex.I)
  let cubS : Fin d → Fin d → Fin d → (Fin d → ℝ) → ℂ := fun j k l s ↦
    Complex.poleShift C s j * Complex.poleShift C s k * Complex.poleShift C s l
  let linS : (Fin d → ℝ) → ℂ := fun s ↦ ∑ j : Fin d, (w j : ℂ) * Complex.poleShift C s j
  have hterm_cub_int : ∀ j k l : Fin d, Integrable (fun s : Fin d → ℝ ↦ cubS j k l s * ker s) :=
    fun j k l ↦ by
      have h0 := (integrable_evalIPoly_ker hH C
        (MvPolynomial.X j * MvPolynomial.X k * MvPolynomial.X l)).const_mul Complex.I
      refine h0.congr (Eventually.of_forall fun s ↦ ?_)
      dsimp only [ker, cubS]
      rw [evalIPoly_X_mul_X_mul_X]
      have hI : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
      calc Complex.I * ((-Complex.I *
              (Complex.poleShift C s j * Complex.poleShift C s k * Complex.poleShift C s l)) *
            Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ l : Fin d,
              (H j l : ℂ) * Complex.poleShift C s j * Complex.poleShift C s l) /
            ∏ j ∈ C, ((s j : ℂ) + Complex.I))
          = (Complex.I * -Complex.I) *
              ((Complex.poleShift C s j * Complex.poleShift C s k * Complex.poleShift C s l) *
                (Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ l : Fin d,
                  (H j l : ℂ) * Complex.poleShift C s j * Complex.poleShift C s l) /
                ∏ j ∈ C, ((s j : ℂ) + Complex.I))) := by ring
        _ = _ := by rw [hI, one_mul]
  have hterm_lin_int : Integrable (fun s : Fin d → ℝ ↦ linS s * ker s) := by
    let P : MvPolynomial (Fin d) ℝ := -∑ j : Fin d, MvPolynomial.C (w j) * MvPolynomial.X j
    have h0 := (integrable_evalIPoly_ker hH C P).const_mul Complex.I
    refine h0.congr (Eventually.of_forall fun s ↦ ?_)
    have hevP : evalIPoly P (Complex.poleShift C s) = -Complex.I * linS s := by
      dsimp only [P, linS]
      rw [evalIPoly_eq_eval₂Hom, map_neg, map_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← evalIPoly_eq_eval₂Hom, evalIPoly_C_mul_X]
      ring
    dsimp only [ker]
    rw [hevP]
    have hI : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
    calc Complex.I * ((-Complex.I * linS s) *
            Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ l : Fin d,
              (H j l : ℂ) * Complex.poleShift C s j * Complex.poleShift C s l) /
            ∏ j ∈ C, ((s j : ℂ) + Complex.I))
        = (Complex.I * -Complex.I) * (linS s *
            (Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ l : Fin d,
              (H j l : ℂ) * Complex.poleShift C s j * Complex.poleShift C s l) /
            ∏ j ∈ C, ((s j : ℂ) + Complex.I))) := by ring
      _ = _ := by rw [hI, one_mul]
  have hcub_term_int : ∀ j k l : Fin d,
      Integrable (fun s : Fin d → ℝ ↦ (-Complex.I * (T j k l : ℂ)) * (cubS j k l s * ker s)) :=
    fun j k l ↦ (hterm_cub_int j k l).const_mul _
  have hcub_sum_int : Integrable (fun s : Fin d → ℝ ↦
      ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        (-Complex.I * (T j k l : ℂ)) * (cubS j k l s * ker s)) :=
    integrable_sum_finset Finset.univ fun j _ ↦
      integrable_sum_finset Finset.univ fun k _ ↦
        integrable_sum_finset Finset.univ fun l _ ↦ hcub_term_int j k l
  have hsplit_int : (∫ s : Fin d → ℝ,
      ((cS : ℂ) * ((cA : ℂ) *
        (∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, -Complex.I * ((T j k l : ℂ) * cubS j k l s)) +
        Complex.I * linS s)) *
      Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ l : Fin d,
        (H j l : ℂ) * Complex.poleShift C s j * Complex.poleShift C s l) /
      ∏ j ∈ C, ((s j : ℂ) + Complex.I)) =
      (cS : ℂ) * ((cA : ℂ) * (∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        (-Complex.I * (T j k l : ℂ)) * ∫ s : Fin d → ℝ, cubS j k l s * ker s) +
        Complex.I * ∫ s : Fin d → ℝ, linS s * ker s) := by
    have hpt : (fun s : Fin d → ℝ ↦
        ((cS : ℂ) * ((cA : ℂ) *
          (∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, -Complex.I * ((T j k l : ℂ) * cubS j k l s)) +
          Complex.I * linS s)) *
        Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ l : Fin d,
          (H j l : ℂ) * Complex.poleShift C s j * Complex.poleShift C s l) /
        ∏ j ∈ C, ((s j : ℂ) + Complex.I)) =
        fun s : Fin d → ℝ ↦ (cS : ℂ) * ((cA : ℂ) *
          (∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
            (-Complex.I * (T j k l : ℂ)) * (cubS j k l s * ker s)) +
          Complex.I * (linS s * ker s)) := by
      ext s
      dsimp only [ker]
      rw [mul_div_assoc]
      set E : ℂ := Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ l : Fin d,
        (H j l : ℂ) * Complex.poleShift C s j * Complex.poleShift C s l) /
        ∏ j ∈ C, ((s j : ℂ) + Complex.I)
      simp only [add_mul, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    rw [hpt, integral_const_mul]
    congr 1
    rw [integral_add (hcub_sum_int.const_mul (cA : ℂ)) (hterm_lin_int.const_mul Complex.I),
      integral_const_mul, integral_const_mul]
    congr 2
    rw [integral_sum_finset Finset.univ fun j _ ↦
      integrable_sum_finset Finset.univ fun k _ ↦
        integrable_sum_finset Finset.univ fun l _ ↦ hcub_term_int j k l]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_sum_finset Finset.univ fun k _ ↦
      integrable_sum_finset Finset.univ fun l _ ↦ hcub_term_int j k l]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_sum_finset Finset.univ fun l _ ↦ hcub_term_int j k l]
    exact Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _
  rw [hsplit_int]
  let pre : ℂ := Complex.I ^ C.card / ((2 * Real.pi : ℂ) ^ d)
  let orthC : Set (C → ℝ) := Set.pi Set.univ fun _ : C ↦ Set.Ioi (0 : ℝ)
  let g_exp : (C → ℝ) → ℝ := fun u ↦ Real.exp (-(dotProduct u (M.mulVec u)) / 2)
  let prefH : ℝ := 1 / Real.sqrt ((2 * Real.pi) ^ d * H.det)
  let cubU : Fin d → Fin d → Fin d → (C → ℝ) → ℝ := fun j k l u ↦
    let μ := H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u)
    T j k l * (-μ j * μ k * μ l + (H⁻¹ k l * μ j + H⁻¹ j l * μ k + H⁻¹ j k * μ l))
  let linU : (C → ℝ) → ℝ := fun u ↦
    dotProduct w (H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u))
  have hpre_cub : ∀ j k l : Fin d,
      pre * ((-Complex.I * (T j k l : ℂ)) * ∫ s : Fin d → ℝ, cubS j k l s * ker s) =
      ((prefH * ∫ u : C → ℝ in orthC, cubU j k l u * g_exp u : ℝ) : ℂ) := fun j k l ↦ by
    have hid := hH.integral_cubic_mul_cexp_poleShift_div_prod C j k l
    have hid' : pre * ∫ s : Fin d → ℝ, cubS j k l s * ker s =
        Complex.I * ((prefH * ∫ u : C → ℝ in orthC,
          (let μ := H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u);
           -μ j * μ k * μ l + (H⁻¹ k l * μ j + H⁻¹ j l * μ k + H⁻¹ j k * μ l)) *
          g_exp u : ℝ) : ℂ) := by
      rw [show (∫ s : Fin d → ℝ, cubS j k l s * ker s) =
          ∫ s : Fin d → ℝ,
            (Complex.poleShift C s j * Complex.poleShift C s k * Complex.poleShift C s l) *
              Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d,
                (H j k : ℂ) * Complex.poleShift C s j * Complex.poleShift C s k) /
              (∏ j ∈ C, ((s j : ℂ) + Complex.I)) from
        integral_congr_ae (Eventually.of_forall fun s ↦ by dsimp only [ker, cubS]; ring), hid]
      congr 2
      dsimp only [prefH, orthC, g_exp, M, C]
      congr 1
      refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)
        fun u _ ↦ ?_
      rw [MvPowerSeries.criticalInvSubmatrix_def]
      congr 1
      refine congr_arg (fun μ : Fin d → ℝ ↦ -μ j * μ k * μ l +
        (H⁻¹ k l * μ j + H⁻¹ j l * μ k + H⁻¹ j k * μ l)) ?_
      exact congr_arg H⁻¹.mulVec (funext fun a ↦ (MvPowerSeries.padFromCritical_def τ u a).symm)
    rw [show pre * ((-Complex.I * (T j k l : ℂ)) * ∫ s : Fin d → ℝ, cubS j k l s * ker s) =
        (-Complex.I * (T j k l : ℂ)) * (pre * ∫ s : Fin d → ℝ, cubS j k l s * ker s) by ring,
      hid']
    set Rint : ℝ := prefH * ∫ u : C → ℝ in orthC,
      (let μ := H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u);
       -μ j * μ k * μ l + (H⁻¹ k l * μ j + H⁻¹ j l * μ k + H⁻¹ j k * μ l)) * g_exp u
    have hII : (-Complex.I * (T j k l : ℂ)) * (Complex.I * (Rint : ℂ)) =
        ((T j k l * Rint : ℝ) : ℂ) := by
      push_cast
      calc -Complex.I * (T j k l : ℂ) * (Complex.I * (Rint : ℂ))
          = -(Complex.I ^ 2) * ((T j k l : ℂ) * (Rint : ℂ)) := by ring
        _ = (T j k l : ℂ) * (Rint : ℂ) := by rw [Complex.I_sq]; ring
    rw [hII]
    congr 1
    dsimp only [Rint, cubU]
    rw [← mul_left_comm, ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) fun u _ ↦ ?_
    ring
  have hpre_lin :
      pre * (Complex.I * ∫ s : Fin d → ℝ, linS s * ker s) =
      -((prefH * ∫ u : C → ℝ in orthC, linU u * g_exp u : ℝ) : ℂ) := by
    have hid := hH.integral_linear_mul_cexp_poleShift_div_prod C w
    have hid' : pre * ∫ s : Fin d → ℝ, linS s * ker s =
        Complex.I * ((prefH * ∫ u : C → ℝ in orthC, linU u * g_exp u : ℝ) : ℂ) := by
      rw [show (∫ s : Fin d → ℝ, linS s * ker s) =
          ∫ s : Fin d → ℝ,
            (∑ j : Fin d, (w j : ℂ) * Complex.poleShift C s j) *
              Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d,
                (H j k : ℂ) * Complex.poleShift C s j * Complex.poleShift C s k) /
              (∏ j ∈ C, ((s j : ℂ) + Complex.I)) from
        integral_congr_ae (Eventually.of_forall fun s ↦ by dsimp only [ker, linS]; ring), hid]
      congr 2
      dsimp only [prefH, orthC, g_exp, linU, M, C]
      congr 1
      refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)
        fun u _ ↦ ?_
      rw [MvPowerSeries.criticalInvSubmatrix_def,
        congr_arg H⁻¹.mulVec (funext fun a ↦ (MvPowerSeries.padFromCritical_def τ u a).symm)]
    rw [← mul_assoc, mul_comm pre Complex.I, mul_assoc, hid']
    set Rlin : ℝ := prefH * ∫ u : C → ℝ in orthC, linU u * g_exp u
    calc Complex.I * (Complex.I * (Rlin : ℂ)) = Complex.I ^ 2 * (Rlin : ℂ) := by ring
      _ = -(Rlin : ℂ) := by rw [Complex.I_sq]; ring
  have hdist :
      pre * ((cS : ℂ) * ((cA : ℂ) * (∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        (-Complex.I * (T j k l : ℂ)) * ∫ s : Fin d → ℝ, cubS j k l s * ker s) +
        Complex.I * ∫ s : Fin d → ℝ, linS s * ker s)) =
      (cS : ℂ) * ((cA : ℂ) * (∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        pre * ((-Complex.I * (T j k l : ℂ)) * ∫ s : Fin d → ℝ, cubS j k l s * ker s)) +
        pre * (Complex.I * ∫ s : Fin d → ℝ, linS s * ker s)) := by
    have h1 : pre * ((cS : ℂ) * ((cA : ℂ) * (∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          (-Complex.I * (T j k l : ℂ)) * ∫ s : Fin d → ℝ, cubS j k l s * ker s) +
          Complex.I * ∫ s : Fin d → ℝ, linS s * ker s)) =
        (cS : ℂ) * (pre * ((cA : ℂ) * (∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          (-Complex.I * (T j k l : ℂ)) * ∫ s : Fin d → ℝ, cubS j k l s * ker s) +
          Complex.I * ∫ s : Fin d → ℝ, linS s * ker s)) := by ring
    rw [h1]
    congr 1
    rw [mul_add]
    congr 1
    rw [← mul_assoc, mul_comm pre (cA : ℂ), mul_assoc]
    simp_rw [Finset.mul_sum]
  rw [hdist]
  simp_rw [hpre_cub, hpre_lin]
  have hint_cub_jkl : ∀ j k l : Fin d,
      IntegrableOn (fun u : C → ℝ ↦ cubU j k l u * g_exp u) orthC := fun j k l ↦ by
    have hbase := (integrableOn_cubic_orthG hH τ j k l).const_mul (T j k l)
    exact IntegrableOn.congr_fun hbase (fun u _ ↦ by dsimp only [g_exp, cubU]; ring)
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)
  have hint_lin_w : IntegrableOn (fun u : C → ℝ ↦ linU u * g_exp u) orthC :=
    integrableOn_linear_orthG hH τ w
  have hint_cub_all : IntegrableOn (fun u : C → ℝ ↦
      (cA * (∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, cubU j k l u)) * g_exp u) orthC := by
    have hsum_fn : (fun u : C → ℝ ↦
        (cA * (∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, cubU j k l u)) * g_exp u) =
        fun u : C → ℝ ↦ ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          cA * (cubU j k l u * g_exp u) := by
      ext u
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hsum_fn]
    exact integrable_sum_finset Finset.univ fun j _ ↦
      integrable_sum_finset Finset.univ fun k _ ↦
        integrable_sum_finset Finset.univ fun l _ ↦ (hint_cub_jkl j k l).const_mul cA
  have hreal_final :
      cS * ((cA * ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          prefH * ∫ u : C → ℝ in orthC, cubU j k l u * g_exp u) +
        -(prefH * ∫ u : C → ℝ in orthC, linU u * g_exp u)) =
      cS * prefH * ∫ u : C → ℝ in orthC,
        (cA * (∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, cubU j k l u) - linU u) * g_exp u := by
    have hcub_int : (cA * ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          prefH * ∫ u : C → ℝ in orthC, cubU j k l u * g_exp u) =
        prefH * ∫ u : C → ℝ in orthC,
          (cA * (∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, cubU j k l u)) * g_exp u := by
      have h1 : ∀ j k : Fin d,
          (∑ l : Fin d, ∫ u : C → ℝ in orthC, cubU j k l u * g_exp u) =
          ∫ u : C → ℝ in orthC, ∑ l : Fin d, cubU j k l u * g_exp u := fun j k ↦
        (integral_sum_finset Finset.univ fun l _ ↦ hint_cub_jkl j k l).symm
      have h2 : ∀ j : Fin d,
          (∑ k : Fin d, ∫ u : C → ℝ in orthC, ∑ l : Fin d, cubU j k l u * g_exp u) =
          ∫ u : C → ℝ in orthC, ∑ k : Fin d, ∑ l : Fin d, cubU j k l u * g_exp u := fun j ↦
        (integral_sum_finset Finset.univ fun k _ ↦
          integrable_sum_finset Finset.univ fun l _ ↦ hint_cub_jkl j k l).symm
      have h3 :
          (∑ j : Fin d, ∫ u : C → ℝ in orthC, ∑ k : Fin d, ∑ l : Fin d, cubU j k l u * g_exp u) =
          ∫ u : C → ℝ in orthC,
            ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, cubU j k l u * g_exp u :=
        (integral_sum_finset Finset.univ fun j _ ↦
          integrable_sum_finset Finset.univ fun k _ ↦
            integrable_sum_finset Finset.univ fun l _ ↦ hint_cub_jkl j k l).symm
      simp_rw [← Finset.mul_sum]
      rw [mul_left_comm]
      simp_rw [h1]
      simp_rw [h2]
      rw [h3, ← integral_const_mul]
      congr 1
      refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)
        fun u _ ↦ ?_
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun l _ ↦ by ring
    have hint_lin_neg : IntegrableOn (fun u : C → ℝ ↦ -(linU u * g_exp u)) orthC :=
      hint_lin_w.neg
    rw [hcub_int, show -(prefH * ∫ u : C → ℝ in orthC, linU u * g_exp u) =
        prefH * -(∫ u : C → ℝ in orthC, linU u * g_exp u) by ring,
      ← mul_add, ← integral_neg, ← integral_add hint_cub_all hint_lin_neg, mul_assoc]
    congr 2
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) fun u _ ↦ ?_
    ring
  have hcomplex_final := congr_arg (Complex.ofReal : ℝ → ℂ) hreal_final
  simpa only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_sum]
    using hcomplex_final

/-- Explicit orthant-Gaussian integral formula for `asymptCoeff B A τ 1 dvec`
(`\label{th:compute_a1}`, `arxiv.tex` lines 3461–3510), retaining the coordinatewise $\zeta_j$
factor on `A.evalRealGrad ζ j` (`arxiv.tex` lines 3502 and 3520). -/
theorem asymptCoeff_one {d : ℕ} {B A : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs]
    (hrank : B.HasFullRank) {lam τ : Fin d → ℝ} (hτ_mem : τ ∈ B.logConvDomain)
    (hτ_grad : B.cumulantGrad τ = lam) (hζ_le : ∀ j : Fin d, Real.exp (τ j) ≤ 1)
    (dvec : Fin d → ℝ) :
    let ζ := Real.expVec τ
    let S := MvPowerSeries.subcriticalSet τ
    let C := MvPowerSeries.criticalSet τ
    let H := B.cumulantHessian τ
    let M := MvPowerSeries.criticalInvSubmatrix H τ
    let w : Fin d → ℝ := fun j ↦
      A.evalReal ζ * (singularityShiftVec τ j - dvec j) + ζ j * A.evalRealGrad ζ j
    asymptCoeff B A τ 1 dvec =
      (1 / ∏ j ∈ S, (1 - ζ j)) *
        (1 / Real.sqrt ((2 * Real.pi) ^ d * H.det)) *
        ∫ u : C → ℝ in Set.pi Set.univ (fun _ : C ↦ Set.Ioi (0 : ℝ)),
          (A.evalReal ζ * cubicWickTransform B τ u -
            dotProduct w (H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u))) *
          Real.exp (-(dotProduct u (M.mulVec u)) / 2) := by
  by_cases hd0 : d = 0
  · subst hd0
    intro ζ S C H M w
    have hC_isEmpty : IsEmpty C := ⟨fun x ↦ Fin.elim0 x.1⟩
    have hlhs : asymptCoeff B A τ 1 dvec = 0 :=
      asymptCoeff_one_dim_zero B A hrank hτ_mem hτ_grad hζ_le dvec
    have hrhs_int : (∫ u : C → ℝ in Set.pi Set.univ (fun _ : C ↦ Set.Ioi (0 : ℝ)),
        (A.evalReal ζ * cubicWickTransform B τ u -
          dotProduct w (H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u))) *
        Real.exp (-(dotProduct u (M.mulVec u)) / 2)) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun u _ ↦ ?_
      have hcw : cubicWickTransform B τ u = 0 := by
        rw [cubicWickTransform_def]; simp [Finset.univ_eq_empty]
      have hdp : dotProduct w (H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u)) = 0 := by
        simp [dotProduct, Finset.univ_eq_empty]
      rw [hcw, hdp, mul_zero, sub_zero, zero_mul]
    rw [hlhs, hrhs_int, mul_zero]
  · intro ζ S C H M w
    have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
    have hB : B ≠ 0 := ne_zero_of_hasFullRank hd hrank
    have hH : H.PosDef := posDef_cumulantHessian_of_hasFullRank_of_mem_logConvDomain hB hrank hτ_mem
    let cS : ℝ := 1 / ∏ j ∈ S, (1 - ζ j)
    let cA : ℝ := A.evalReal ζ
    have hpoly_eq : asymptTaylorPoly B A τ 1 dvec =
        MvPolynomial.C cS *
          (MvPolynomial.C cA *
            (∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
              MvPolynomial.C (B.cumulantThirdMoment τ j k l) *
                MvPolynomial.X j * MvPolynomial.X k * MvPolynomial.X l) +
           ∑ j : Fin d, MvPolynomial.C (w j) * MvPolynomial.X j) := by
      rw [asymptTaylorPoly_one hrank hτ_mem hτ_grad hζ_le dvec]
      dsimp only [cS, cA, ζ, S]
      congr 1
      have hlin : (MvPolynomial.C (A.evalReal (Real.expVec τ)) *
            ∑ j : Fin d, MvPolynomial.C (singularityShiftVec τ j - dvec j) * MvPolynomial.X j) +
          (∑ j : Fin d, MvPolynomial.C (Real.expVec τ j * A.evalRealGrad (Real.expVec τ) j) *
            MvPolynomial.X j) =
          ∑ j : Fin d, MvPolynomial.C (w j) * MvPolynomial.X j := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [w, ζ]
        rw [← mul_assoc, ← map_mul, ← add_mul, ← map_add]
      rw [mul_add, add_assoc, hlin]
    have hev : ∀ s : Fin d → ℝ,
        evalIPoly (asymptTaylorPoly B A τ 1 dvec) (Complex.poleShift C s) =
          (cS : ℂ) * ((cA : ℂ) *
            (∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
              -Complex.I * ((B.cumulantThirdMoment τ j k l : ℂ) *
                (Complex.poleShift C s j * Complex.poleShift C s k *
                  Complex.poleShift C s l))) +
            Complex.I * ∑ j : Fin d, (w j : ℂ) * Complex.poleShift C s j) := fun s ↦ by
      rw [hpoly_eq, evalIPoly_eq_eval₂Hom, map_mul, map_add, map_mul, map_sum]
      congr 1
      · rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]; rfl
      · congr 1
        · congr 1
          · rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]; rfl
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [map_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [← evalIPoly_eq_eval₂Hom, evalIPoly_C_mul_X_mul_X_mul_X]
        · rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← evalIPoly_eq_eval₂Hom, evalIPoly_C_mul_X]
    have hint_eq : (∫ s : Fin d → ℝ,
        evalIPoly (asymptTaylorPoly B A τ 1 dvec) (Complex.poleShift (criticalSet τ) s) *
          Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ l : Fin d,
            (B.cumulantHessian τ j l : ℂ) * Complex.poleShift (criticalSet τ) s j *
              Complex.poleShift (criticalSet τ) s l) /
          ∏ j ∈ MvPowerSeries.criticalSet τ, ((s j : ℂ) + Complex.I)) =
        ∫ s : Fin d → ℝ,
          ((cS : ℂ) * ((cA : ℂ) *
            (∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
              -Complex.I * ((B.cumulantThirdMoment τ j k l : ℂ) *
                (Complex.poleShift C s j * Complex.poleShift C s k *
                  Complex.poleShift C s l))) +
            Complex.I * ∑ j : Fin d, (w j : ℂ) * Complex.poleShift C s j)) *
          Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ l : Fin d,
            (H j l : ℂ) * Complex.poleShift C s j * Complex.poleShift C s l) /
          ∏ j ∈ C, ((s j : ℂ) + Complex.I) := by
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      dsimp only [C, H]
      rw [hev s]
    apply Complex.ofReal_injective
    rw [asymptCoeff_complex_eq_integral, hint_eq]
    have hid := asymptCoeff_one_integral_id hH τ cS cA w (B.cumulantThirdMoment τ)
    dsimp only [H] at hid
    simp_rw [← cubicWickTransform_def] at hid
    exact hid

/-! ### 2. Explicit Source-Formula Disproofs and Non-Vacuity Witnesses (`arXiv:2505.06028v1`) -/

/-- **Source-formula disproof (`arxiv.tex`, lines 3168–3171)**:
The literal display for $a_0$ omits the prefactor $A(\bm{\zeta}) / \prod_{j \in
\mathcal{S}}(1-\zeta_j)$
and the factor $1/2$ in the Gaussian exponent $\exp(-\bm{u}^{\mathsf{T}} M \bm{u} / 2)$. On the
generic $3$-candidate Impartial Culture ($m = 3$, $A = 1$, $\bm{\tau} = \bm{0}$, $\bm{\zeta} =
\bm{1}$,
where $\mathcal{S} = \emptyset$ and $\mathcal{C} = \{0, 1\}$), the true leading coefficient is
$a_0 = \frac{1}{4} + \frac{1}{2\pi}\arcsin(1/3) > 0$, whereas the literal formula
$(1 / \sqrt{(2\pi)^d \det H}) \int_{(0, \infty)^{|\mathcal{C}|}} e^{-\bm{u}^{\mathsf{T}} M
\bm{u}}\,d\bm{u}$
evaluates to $\frac{1}{2} a_0 \neq a_0$ (by scaling $\bm{u} = \bm{v}/\sqrt{2}$, Jacobian
$2^{-|\mathcal{C}|/2} = 1/2$). -/
theorem asymptCoeff_zero_prose_formula_ne :
    let B : MvPowerSeries (Fin 2) ℝ := (impartialCulture 3).charSeries
    let A : MvPowerSeries (Fin 2) ℝ := 1
    let τ : Fin 2 → ℝ := 0
    let H := B.cumulantHessian τ
    let M := MvPowerSeries.criticalInvSubmatrix H τ
    B.HasFullRank ∧ B.IsAperiodic ∧ τ ∈ B.logConvDomain ∧
      (∀ j : Fin 2, Real.exp (τ j) ≤ 1) ∧ A.ConvergesNear (Real.expVec τ) ∧
      asymptCoeff B A τ 0 0 ≠
        (1 / Real.sqrt ((2 * Real.pi) ^ 2 * H.det)) *
          ∫ u : MvPowerSeries.criticalSet τ → ℝ in
            Set.pi Set.univ (fun _ ↦ Set.Ioi (0 : ℝ)),
            Real.exp (-(dotProduct u (M.mulVec u))) := by
  intro B A τ H M
  have hnonneg : B.HasNonnegCoeffs := Culture.instHasNonnegCoeffsCharSeries (impartialCulture 3)
  have hrank : B.HasFullRank := (impartialCulture 3).hasFullRank_charSeries
  have haper : B.IsAperiodic := (impartialCulture 3).isAperiodic_charSeries
  have hτ_mem : τ ∈ B.logConvDomain := by
    dsimp only [B]
    rw [Culture.charSeries_def, MvPowerSeries.logConvDomain_coe_mvPolynomial]
    exact Set.mem_univ τ
  have hζ_le : ∀ j : Fin 2, Real.exp (τ j) ≤ 1 := fun j ↦ by simp [τ]
  have hA_conv : A.ConvergesNear (Real.expVec τ) := by
    rw [show A = ((1 : MvPolynomial (Fin 2) ℝ) : MvPowerSeries (Fin 2) ℝ) by simp [A]]
    exact MvPowerSeries.convergesNear_coe_mvPolynomial 1 _
  refine ⟨hrank, haper, hτ_mem, hζ_le, hA_conv, ?_⟩
  have hB_ne : B ≠ 0 := (impartialCulture 3).charSeries_ne_zero
  have hH_pos : H.PosDef :=
    posDef_cumulantHessian_of_hasFullRank_of_mem_logConvDomain hB_ne hrank hτ_mem
  have ha0 : asymptCoeff B A τ 0 0 =
      (1 / Real.sqrt ((2 * Real.pi) ^ 2 * H.det)) * MvPowerSeries.gaussianOrthantIntegral M := by
    rw [asymptCoeff_zero hH_pos 0]
    have hS : MvPowerSeries.subcriticalSet τ = ∅ := Finset.eq_empty_of_forall_notMem fun j hj ↦ by
      have := MvPowerSeries.mem_subcriticalSet_iff.mp hj
      simp [τ] at this
    have hA1 : A.evalReal (Real.expVec τ) = 1 := by
      rw [show A = ((1 : MvPolynomial (Fin 2) ℝ) : MvPowerSeries (Fin 2) ℝ) by simp [A],
        MvPowerSeries.evalReal_coe_mvPolynomial, map_one]
    simp [hS, hA1, H, M]
  have hG_pos : 0 < MvPowerSeries.gaussianOrthantIntegral M :=
    gaussianOrthantIntegral_pos (criticalInvSubmatrix_posDef hH_pos τ)
  have hdet_pos : 0 < Real.sqrt ((2 * Real.pi) ^ 2 * H.det) :=
    Real.sqrt_pos.mpr (mul_pos (pow_pos (mul_pos zero_lt_two Real.pi_pos) 2) hH_pos.det_pos)
  have hC_card : (MvPowerSeries.criticalSet τ).card = 2 := by
    have hC_univ : MvPowerSeries.criticalSet τ = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun j ↦ MvPowerSeries.mem_criticalSet_iff.mpr (by simp [τ])
    rw [hC_univ, Finset.card_univ, Fintype.card_fin]
  let orthC : Set (MvPowerSeries.criticalSet τ → ℝ) :=
    Set.pi Set.univ fun _ : MvPowerSeries.criticalSet τ ↦ Set.Ioi (0 : ℝ)
  have horth_meas : MeasurableSet orthC := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
  let L : (MvPowerSeries.criticalSet τ → ℝ) →L[ℝ] (MvPowerSeries.criticalSet τ → ℝ) :=
    (Real.sqrt 2)⁻¹ • ContinuousLinearMap.id ℝ (MvPowerSeries.criticalSet τ → ℝ)
  have hL_det : L.det = (Real.sqrt 2)⁻¹ ^ 2 := by
    change ((Real.sqrt 2)⁻¹ •
      LinearMap.id (R := ℝ) (M := MvPowerSeries.criticalSet τ → ℝ)).det = _
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, hC_card]
  have hinj : Set.InjOn L orthC := fun u _ v _ huv ↦ by
    have hne : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr zero_lt_two).ne'
    ext j
    exact mul_left_cancel₀ hne (congr_fun huv j)
  have himg : L '' orthC = orthC := by
    ext v
    simp only [orthC, L, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_const,
      FunLike.coe_smul, ContinuousLinearMap.coe_id', Pi.smul_apply, id_eq]
    refine ⟨fun ⟨u, hu, huv⟩ j ↦ by
      rw [← huv]; exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)) (hu j), fun hv ↦ ?_⟩
    refine ⟨fun j ↦ Real.sqrt 2 * v j, fun j ↦ mul_pos (Real.sqrt_pos.mpr zero_lt_two) (hv j),
      funext fun j ↦ ?_⟩
    exact inv_mul_cancel_left₀ (Real.sqrt_pos.mpr zero_lt_two).ne' (v j)
  have hscale : (∫ u : MvPowerSeries.criticalSet τ → ℝ in orthC,
        Real.exp (-(dotProduct u (M.mulVec u)))) =
      (1 / 2 : ℝ) * MvPowerSeries.gaussianOrthantIntegral M := by
    rw [← himg, integral_image_eq_integral_abs_det_fderiv_smul volume horth_meas
      (fun _ _ ↦ L.hasFDerivAt.hasFDerivWithinAt) hinj, hL_det]
    have habs : |(Real.sqrt 2)⁻¹ ^ 2| = (1 / 2 : ℝ) := by
      rw [abs_of_nonneg (sq_nonneg _), inv_pow, Real.sq_sqrt zero_lt_two.le, one_div]
    rw [habs]
    simp_rw [smul_eq_mul]
    rw [MeasureTheory.integral_const_mul, MvPowerSeries.gaussianOrthantIntegral_def]
    congr 1
    refine setIntegral_congr_fun horth_meas fun u _ ↦ ?_
    congr 1
    have hquad : dotProduct (L u) (M.mulVec (L u)) = (1 / 2 : ℝ) * dotProduct u (M.mulVec u) := by
      have hLu : (L u : MvPowerSeries.criticalSet τ → ℝ) = (Real.sqrt 2)⁻¹ • u := rfl
      rw [hLu, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt zero_lt_two.le, one_div]
    rw [hquad]
    ring
  rw [ha0]
  change (1 / Real.sqrt ((2 * Real.pi) ^ 2 * H.det)) * MvPowerSeries.gaussianOrthantIntegral M ≠
    (1 / Real.sqrt ((2 * Real.pi) ^ 2 * H.det)) *
      ∫ u : MvPowerSeries.criticalSet τ → ℝ in orthC, Real.exp (-(dotProduct u (M.mulVec u)))
  rw [hscale]
  intro heq
  have h1 : (1 / Real.sqrt ((2 * Real.pi) ^ 2 * H.det)) *
      MvPowerSeries.gaussianOrthantIntegral M > 0 :=
    mul_pos (one_div_pos.mpr hdet_pos) hG_pos
  linarith

/-- **Source-formula disproof (`arxiv.tex`, lines 3502 and 3520)**:
In the first-order Taylor expansion $A(\bm{\zeta} e^{i\bm{t}y}) = A(\bm{\zeta}) +
i \nabla_A(\bm{\zeta})^{\mathsf{T}} \bm{t} y + O(y^2)$ and the resulting formula for $a_{1,n}$, the
coordinatewise factor $\zeta_j$ on $\partial_j A(\bm{\zeta})$ is omitted: the true coefficient of
$i t_j y$ is $\zeta_j \partial_j A(\bm{\zeta})$, not $\partial_j A(\bm{\zeta})$. Taking
$B = (\mathrm{impartialCulture}\ 3).\mathrm{charSeries}$, $A(\bm{z}) = 1 + z_0$, and
$\bm{\tau} = (-1, 0)$ (so $\zeta_0 = e^{-1} < 1$, $\zeta_1 = 1$, $\mathcal{S} = \{0\}$,
$\mathcal{C} = \{1\}$, and $\bm{\lambda} = \nabla K(\bm{\tau}) \in (0, 1)^2$), we exhibit a
concrete generic instance where the literal $\nabla_A(\bm{\zeta})$ integrand vector disagrees with
the true integrand vector in `asymptCoeff_one` (and in `asymptTaylorPoly_one`) at $j = 0$, and
moreover the resulting `asymptCoeff` integral itself differs strictly from the omitted-$\zeta_j$
integral because $H_{0,1} = e^{-1} / (3(1 + e^{-1})^2) > 0$ implies
$H^{-1}_{0,1} = -H_{0,1} / \det(H) \neq 0$, coupling coordinate $0$ to the single critical
coordinate $1$. -/
theorem asymptCoeff_one_prose_grad_formula_ne :
    let B : MvPowerSeries (Fin 2) ℝ := (impartialCulture 3).charSeries
    let A : MvPowerSeries (Fin 2) ℝ :=
      ((1 + MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) : MvPowerSeries (Fin 2) ℝ)
    let τ : Fin 2 → ℝ := fun j ↦ if j = 0 then -1 else 0
    let _lam : Fin 2 → ℝ := B.cumulantGrad τ
    let ζ : Fin 2 → ℝ := Real.expVec τ
    let S : Finset (Fin 2) := MvPowerSeries.subcriticalSet τ
    let C : Finset (Fin 2) := MvPowerSeries.criticalSet τ
    let H : Matrix (Fin 2) (Fin 2) ℝ := B.cumulantHessian τ
    let M : Matrix C C ℝ := MvPowerSeries.criticalInvSubmatrix H τ
    let wProse : Fin 2 → ℝ := fun j ↦
      A.evalReal ζ * singularityShiftVec τ j + A.evalRealGrad ζ j
    B.HasFullRank ∧ B.IsAperiodic ∧ τ ∈ B.logConvDomain ∧
      (∀ j : Fin 2, Real.exp (τ j) ≤ 1) ∧ A.ConvergesNear ζ ∧
      ζ 0 * A.evalRealGrad ζ 0 ≠ A.evalRealGrad ζ 0 ∧
      asymptCoeff B A τ 1 0 ≠
        (1 / ∏ j ∈ S, (1 - ζ j)) *
          (1 / Real.sqrt ((2 * Real.pi) ^ 2 * H.det)) *
          ∫ u : C → ℝ in Set.pi Set.univ (fun _ : C ↦ Set.Ioi (0 : ℝ)),
            (A.evalReal ζ * cubicWickTransform B τ u -
              dotProduct wProse (H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u))) *
            Real.exp (-(dotProduct u (M.mulVec u)) / 2) := by
  intro B A τ _lam ζ S C H M wProse
  have hnonneg : B.HasNonnegCoeffs := Culture.instHasNonnegCoeffsCharSeries (impartialCulture 3)
  have hrank : B.HasFullRank := (impartialCulture 3).hasFullRank_charSeries
  have haper : B.IsAperiodic := (impartialCulture 3).isAperiodic_charSeries
  have hτ_mem : τ ∈ B.logConvDomain := by
    dsimp only [B]
    rw [Culture.charSeries_def, MvPowerSeries.logConvDomain_coe_mvPolynomial]
    exact Set.mem_univ τ
  have hB_ne : B ≠ 0 := (impartialCulture 3).charSeries_ne_zero
  have hH_pos : H.PosDef :=
    posDef_cumulantHessian_of_hasFullRank_of_mem_logConvDomain hB_ne hrank hτ_mem
  have hζ_le : ∀ j : Fin 2, Real.exp (τ j) ≤ 1 := fun j ↦ by
    fin_cases j <;> simp [τ, Real.exp_le_one_iff]
  have hA_conv : A.ConvergesNear ζ := MvPowerSeries.convergesNear_coe_mvPolynomial _ ζ
  have hgradA0 : A.evalRealGrad ζ 0 = 1 := by
    dsimp only [A]
    rw [MvPowerSeries.evalRealGrad_coe_mvPolynomial, map_add, MvPolynomial.pderiv_one,
      MvPolynomial.pderiv_X_self, zero_add, map_one]
  have hgradA1 : A.evalRealGrad ζ 1 = 0 := by
    dsimp only [A]
    rw [MvPowerSeries.evalRealGrad_coe_mvPolynomial, map_add, MvPolynomial.pderiv_one,
      MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, map_zero]
  have hζ0_ne : ζ 0 * A.evalRealGrad ζ 0 ≠ A.evalRealGrad ζ 0 := by
    rw [hgradA0, mul_one]
    simp [ζ, τ, Real.exp_eq_one_iff]
  refine ⟨hrank, haper, hτ_mem, hζ_le, hA_conv, hζ0_ne, ?_⟩
  have htrue := asymptCoeff_one (B := B) (A := A) hrank hτ_mem rfl hζ_le 0
  dsimp only at htrue
  rw [htrue]
  let wTrue : Fin 2 → ℝ := fun j ↦
    A.evalReal ζ * (singularityShiftVec τ j - (0 : Fin 2 → ℝ) j) + ζ j * A.evalRealGrad ζ j
  have hw_diff : wTrue - wProse = (ζ 0 - 1) • (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) := by
    ext j
    fin_cases j <;> dsimp
    · change (A.evalReal ζ * (singularityShiftVec τ 0 - 0) + ζ 0 * A.evalRealGrad ζ 0) -
          (A.evalReal ζ * singularityShiftVec τ 0 + A.evalRealGrad ζ 0) =
          (ζ 0 - 1) * (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) 0
      rw [hgradA0, Pi.single_eq_same]
      ring
    · change (A.evalReal ζ * (singularityShiftVec τ 1 - 0) + ζ 1 * A.evalRealGrad ζ 1) -
          (A.evalReal ζ * singularityShiftVec τ 1 + A.evalRealGrad ζ 1) =
          (ζ 0 - 1) * (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) 1
      rw [hgradA1, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      ring
  have hC_eq : C = {1} := by
    ext j
    fin_cases j
    · simp [C, τ, Real.exp_eq_one_iff]
    · simp [C, τ]
  have h1C : (1 : Fin 2) ∈ C := by rw [hC_eq]; exact Finset.mem_singleton_self 1
  have hS_eq : S = {0} := by
    ext j
    fin_cases j
    · simp [S, τ, Real.exp_lt_one_iff]
    · simp [S, τ]
  have hS_ne : (1 / ∏ j ∈ S, (1 - ζ j)) ≠ 0 := by
    rw [hS_eq, Finset.prod_singleton]
    have hlt : ζ 0 < 1 := by simp [ζ, τ, Real.exp_lt_one_iff]
    exact one_div_ne_zero (sub_ne_zero.mpr hlt.ne')
  have hpref_ne : (1 / Real.sqrt ((2 * Real.pi) ^ 2 * H.det)) ≠ 0 :=
    one_div_ne_zero (Real.sqrt_pos.mpr (mul_pos (pow_pos (mul_pos zero_lt_two Real.pi_pos) 2)
      hH_pos.det_pos)).ne'
  have hH01 : H 0 1 ≠ 0 := by
    have hsum_fin2 : ∀ f : Finset (Fin 2) → ℝ,
        (∑ X : Finset (Fin 2), f X) = f ∅ + f {0} + f {1} + f {0, 1} := fun f ↦ by
      have huniv : (Finset.univ : Finset (Finset (Fin 2))) =
          ({∅, {0}, {1}, {0, 1}} : Finset (Finset (Fin 2))) := by decide
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      ring
    have hsub : (impartialCulture 3).subsetProb ∅ = 1 / 3 ∧
        (impartialCulture 3).subsetProb {0} = 1 / 6 ∧
        (impartialCulture 3).subsetProb {1} = 1 / 6 ∧
        (impartialCulture 3).subsetProb {0, 1} = 1 / 3 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [impartialCulture_subsetProb_eq]; norm_num
      · rw [impartialCulture_subsetProb_eq]; norm_num
      · rw [impartialCulture_subsetProb_eq]; norm_num
      · rw [impartialCulture_subsetProb_eq]; norm_num
    rcases hsub with ⟨hp0, hp1, hp2, hp12⟩
    have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
    have hprod_empty : (∏ l ∈ (∅ : Finset (Fin 2)), Real.expVec τ l) = 1 := by simp
    have hprod_0 : (∏ l ∈ ({0} : Finset (Fin 2)), Real.expVec τ l) = Real.exp (-1) := by
      simp [τ]
    have hprod_1 : (∏ l ∈ ({1} : Finset (Fin 2)), Real.expVec τ l) = 1 := by
      simp [τ]
    have hprod_01 : (∏ l ∈ ({0, 1} : Finset (Fin 2)), Real.expVec τ l) = Real.exp (-1) := by
      rw [Finset.prod_insert h01, Finset.prod_singleton]
      simp [τ]
    set Z : ℝ := (impartialCulture 3).charSeries.evalReal (Real.expVec τ)
    have hZ_eq : Z = (1 / 2 : ℝ) * (1 + Real.exp (-1)) := by
      dsimp only [Z]
      rw [(impartialCulture 3).evalReal_charSeries_eq_sum_subsetProb, hsum_fin2]
      rw [hp0, hp1, hp2, hp12, hprod_empty, hprod_0, hprod_1, hprod_01]
      ring
    have hgrad_sum : ∀ j : Fin 2, B.cumulantGrad τ j =
        (∑ X : Finset (Fin 2),
          (impartialCulture 3).subsetProb X * (∏ l ∈ X, Real.expVec τ l) *
            (indicatorExponents X j : ℝ)) / Z := fun j ↦ by
      dsimp only [B, Z]
      rw [MvPowerSeries.cumulantGrad_apply]
      exact (impartialCulture 3).tsum_boltzmannProb_charSeries_mul τ (fun n ↦ (n j : ℝ))
    have hentry : ∀ j k : Fin 2, H j k =
        (∑ X : Finset (Fin 2),
          (impartialCulture 3).subsetProb X * (∏ l ∈ X, Real.expVec τ l) *
            (((indicatorExponents X j : ℝ) - B.cumulantGrad τ j) *
              ((indicatorExponents X k : ℝ) - B.cumulantGrad τ k))) / Z := fun j k ↦ by
      dsimp only [H, B, Z]
      rw [MvPowerSeries.cumulantHessian_apply]
      have hrw :
          (fun n : Fin 2 →₀ ℕ ↦
            (impartialCulture 3).charSeries.boltzmannProb τ n *
              ((n j : ℝ) - (impartialCulture 3).charSeries.cumulantGrad τ j) *
              ((n k : ℝ) - (impartialCulture 3).charSeries.cumulantGrad τ k)) =
          fun n : Fin 2 →₀ ℕ ↦
            (impartialCulture 3).charSeries.boltzmannProb τ n *
              (((n j : ℝ) - (impartialCulture 3).charSeries.cumulantGrad τ j) *
                ((n k : ℝ) - (impartialCulture 3).charSeries.cumulantGrad τ k)) := by
        ext n; ring
      rw [hrw]
      exact (impartialCulture 3).tsum_boltzmannProb_charSeries_mul τ _
    have h1e : (1 : ℝ) + Real.exp (-1) ≠ 0 := by positivity
    have hg0 : B.cumulantGrad τ 0 = Real.exp (-1) / (1 + Real.exp (-1)) := by
      rw [hgrad_sum 0, hsum_fin2, hZ_eq, hp0, hp1, hp2, hp12,
        hprod_empty, hprod_0, hprod_1, hprod_01]
      simp only [indicatorExponents_apply, Finset.notMem_empty,
        (by decide : (0 : Fin 2) ∈ ({0} : Finset (Fin 2))), h01,
        (by decide : (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2))), ↓reduceIte,
        Nat.cast_zero, Nat.cast_one]
      field_simp [h1e]; ring
    have hg1 : B.cumulantGrad τ 1 = (1 + 2 * Real.exp (-1)) / (3 * (1 + Real.exp (-1))) := by
      rw [hgrad_sum 1, hsum_fin2, hZ_eq, hp0, hp1, hp2, hp12,
        hprod_empty, hprod_0, hprod_1, hprod_01]
      simp only [indicatorExponents_apply, Finset.notMem_empty,
        (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2))),
        (by decide : (1 : Fin 2) ∈ ({1} : Finset (Fin 2))),
        (by decide : (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2))), ↓reduceIte,
        Nat.cast_zero, Nat.cast_one]
      field_simp [h1e]; ring
    rw [hentry 0 1, hsum_fin2, hZ_eq, hg0, hg1, hp0, hp1, hp2, hp12,
      hprod_empty, hprod_0, hprod_1, hprod_01]
    simp only [indicatorExponents_apply, Finset.notMem_empty,
      (by decide : (0 : Fin 2) ∈ ({0} : Finset (Fin 2))), h01,
      (by decide : (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2))),
      (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2))),
      (by decide : (1 : Fin 2) ∈ ({1} : Finset (Fin 2))),
      (by decide : (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2))), ↓reduceIte,
      Nat.cast_zero, Nat.cast_one]
    have hval :
        ((1 / 3 * 1 * ((0 - Real.exp (-1) / (1 + Real.exp (-1))) *
            (0 - (1 + 2 * Real.exp (-1)) / (3 * (1 + Real.exp (-1))))) +
          1 / 6 * Real.exp (-1) * ((1 - Real.exp (-1) / (1 + Real.exp (-1))) *
            (0 - (1 + 2 * Real.exp (-1)) / (3 * (1 + Real.exp (-1))))) +
          1 / 6 * 1 * ((0 - Real.exp (-1) / (1 + Real.exp (-1))) *
            (1 - (1 + 2 * Real.exp (-1)) / (3 * (1 + Real.exp (-1))))) +
          1 / 3 * Real.exp (-1) * ((1 - Real.exp (-1) / (1 + Real.exp (-1))) *
            (1 - (1 + 2 * Real.exp (-1)) / (3 * (1 + Real.exp (-1)))))) /
          (1 / 2 * (1 + Real.exp (-1)))) =
        Real.exp (-1) / (3 * (1 + Real.exp (-1)) ^ 2) := by
      field_simp [h1e]; ring
    rw [hval]
    positivity
  have hHinv01 : H⁻¹ 0 1 ≠ 0 := by
    have hinv_eq : H⁻¹ 0 1 = -H 0 1 / H.det := by
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
        Matrix.adjugate_fin_two]
      simp [div_eq_mul_inv, mul_comm]
    rw [hinv_eq]
    exact div_ne_zero (neg_ne_zero.mpr hH01) hH_pos.det_pos.ne'
  let orthC : Set (C → ℝ) := Set.pi Set.univ fun _ : C ↦ Set.Ioi (0 : ℝ)
  have horth_meas : MeasurableSet orthC := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
  let g_exp : (C → ℝ) → ℝ := fun u ↦ Real.exp (-(dotProduct u (M.mulVec u)) / 2)
  have hlin_true : IntegrableOn (fun u : C → ℝ ↦
      dotProduct wTrue (H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u)) * g_exp u) orthC :=
    integrableOn_linear_orthG hH_pos τ wTrue
  have hlin_prose : IntegrableOn (fun u : C → ℝ ↦
      dotProduct wProse (H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u)) * g_exp u) orthC :=
    integrableOn_linear_orthG hH_pos τ wProse
  have hcub_int : IntegrableOn (fun u : C → ℝ ↦
      (A.evalReal ζ * cubicWickTransform B τ u) * g_exp u) orthC := by
    have hsum_fn : (fun u : C → ℝ ↦ (A.evalReal ζ * cubicWickTransform B τ u) * g_exp u) =
        fun u : C → ℝ ↦ ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2, A.evalReal ζ *
          ((let μ := H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u);
            B.cumulantThirdMoment τ j k l *
              (-μ j * μ k * μ l + (H⁻¹ k l * μ j + H⁻¹ j l * μ k + H⁻¹ j k * μ l))) *
            g_exp u) := by
      ext u
      rw [cubicWickTransform_def]
      dsimp only [H, C]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hsum_fn]
    refine integrable_sum_finset Finset.univ fun j _ ↦
      integrable_sum_finset Finset.univ fun k _ ↦
        integrable_sum_finset Finset.univ fun l _ ↦ ?_
    exact IntegrableOn.congr_fun
      (((integrableOn_cubic_orthG hH_pos τ j k l).const_mul
        (B.cumulantThirdMoment τ j k l)).const_mul (A.evalReal ζ))
      (fun u _ ↦ by dsimp only [g_exp]; ring) horth_meas
  intro heq
  change (1 / ∏ j ∈ S, (1 - ζ j)) * (1 / Real.sqrt ((2 * Real.pi) ^ 2 * H.det)) *
      ∫ u : C → ℝ in orthC,
        (A.evalReal ζ * cubicWickTransform B τ u -
          dotProduct wTrue (H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u))) * g_exp u =
    (1 / ∏ j ∈ S, (1 - ζ j)) * (1 / Real.sqrt ((2 * Real.pi) ^ 2 * H.det)) *
      ∫ u : C → ℝ in orthC,
        (A.evalReal ζ * cubicWickTransform B τ u -
          dotProduct wProse (H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u))) * g_exp u at heq
  rw [mul_assoc, mul_assoc] at heq
  have heq1 := mul_left_cancel₀ hS_ne heq
  have heq2 := mul_left_cancel₀ hpref_ne heq1
  have hdiff_zero : (∫ u : C → ℝ in orthC,
      ((A.evalReal ζ * cubicWickTransform B τ u -
          dotProduct wTrue (H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u))) * g_exp u -
        (A.evalReal ζ * cubicWickTransform B τ u -
          dotProduct wProse (H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u))) * g_exp u)) = 0 := by
    have hsub_true : IntegrableOn (fun u : C → ℝ ↦
        (A.evalReal ζ * cubicWickTransform B τ u -
          dotProduct wTrue (H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u))) * g_exp u) orthC := by
      refine IntegrableOn.congr_fun (hcub_int.sub hlin_true)
        (fun u _ ↦ by simp only [Pi.sub_apply]; ring) horth_meas
    have hsub_prose : IntegrableOn (fun u : C → ℝ ↦
        (A.evalReal ζ * cubicWickTransform B τ u -
          dotProduct wProse (H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u))) * g_exp u) orthC := by
      refine IntegrableOn.congr_fun (hcub_int.sub hlin_prose)
        (fun u _ ↦ by simp only [Pi.sub_apply]; ring) horth_meas
    rw [integral_sub hsub_true hsub_prose, heq2, sub_self]
  have hpad_single : ∀ u : C → ℝ, MvPowerSeries.padFromCritical τ u =
      u ⟨1, h1C⟩ • (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) := fun u ↦ by
    ext j
    fin_cases j <;> dsimp
    · have h0C : (0 : Fin 2) ∉ C := by rw [hC_eq]; decide
      rw [MvPowerSeries.padFromCritical_of_notMem τ u h0C]
      simp
    · rw [MvPowerSeries.padFromCritical_of_mem τ u h1C]
      simp
  have hdiff_simp : (∫ u : C → ℝ in orthC,
      ((A.evalReal ζ * cubicWickTransform B τ u -
          dotProduct wTrue (H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u))) * g_exp u -
        (A.evalReal ζ * cubicWickTransform B τ u -
          dotProduct wProse (H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u))) * g_exp u)) =
      (-(ζ 0 - 1) * H⁻¹ 0 1) * ∫ u : C → ℝ in orthC, u ⟨1, h1C⟩ * g_exp u := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun horth_meas fun u _ ↦ ?_
    have hdot_diff :
        dotProduct wTrue (H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u)) -
          dotProduct wProse (H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u)) =
        (ζ 0 - 1) * H⁻¹ 0 1 * u ⟨1, h1C⟩ := by
      rw [← sub_dotProduct, hw_diff, hpad_single u, Matrix.mulVec_smul, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, smul_eq_mul]
      have h01_dot :
          dotProduct (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ)
            (H⁻¹.mulVec (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ)) = H⁻¹ 0 1 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      rw [h01_dot]
      ring
    calc ((A.evalReal ζ * cubicWickTransform B τ u -
            dotProduct wTrue (H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u))) * g_exp u -
          (A.evalReal ζ * cubicWickTransform B τ u -
            dotProduct wProse (H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u))) * g_exp u)
        = -(dotProduct wTrue (H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u)) -
            dotProduct wProse (H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u))) * g_exp u := by ring
      _ = (-(ζ 0 - 1) * H⁻¹ 0 1) * (u ⟨1, h1C⟩ * g_exp u) := by rw [hdot_diff]; ring
  rw [hdiff_simp] at hdiff_zero
  have hζ0_sub_ne : -(ζ 0 - 1) ≠ 0 := neg_ne_zero.mpr (by
    rw [hgradA0, mul_one] at hζ0_ne; exact sub_ne_zero.mpr hζ0_ne)
  have hint_pos : 0 < ∫ u : C → ℝ in orthC, u ⟨1, h1C⟩ * g_exp u := by
    have hM_pos : M.PosDef := criticalInvSubmatrix_posDef hH_pos τ
    let box : Set (C → ℝ) := Set.pi Set.univ fun _ : C ↦ Set.Ioc (1 : ℝ) 2
    have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
    have hbox_sub : box ⊆ orthC := fun u hu j hj ↦ zero_lt_one.trans (hu j hj).1
    have hvol_box : volume box = 1 := by
      simp [box, volume_pi, Measure.pi_pi, Real.volume_Ioc]
      norm_num
    have hlow : ∀ u ∈ box, (1 : ℝ) * Real.exp (-2 * M ⟨1, h1C⟩ ⟨1, h1C⟩) ≤ u ⟨1, h1C⟩ * g_exp u :=
      fun u hu ↦ by
        have hu1 : (1 : ℝ) < u ⟨1, h1C⟩ := (hu ⟨1, h1C⟩ trivial).1
        have hu2 : u ⟨1, h1C⟩ ≤ 2 := (hu ⟨1, h1C⟩ trivial).2
        have hdot : dotProduct u (M.mulVec u) = M ⟨1, h1C⟩ ⟨1, h1C⟩ * u ⟨1, h1C⟩ ^ 2 := by
          have hsub : (Finset.univ : Finset C) = {⟨1, h1C⟩} :=
            Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun x _ ↦
              Subtype.ext (by simpa [C, hC_eq] using x.2)⟩
          simp only [dotProduct, Matrix.mulVec, hsub, Finset.sum_singleton]
          ring
        have hM_nn : 0 ≤ M ⟨1, h1C⟩ ⟨1, h1C⟩ := hM_pos.posSemidef.diag_nonneg
        have hexp_le : Real.exp (-2 * M ⟨1, h1C⟩ ⟨1, h1C⟩) ≤ g_exp u := by
          dsimp only [g_exp]
          rw [hdot]
          refine Real.exp_le_exp.mpr ?_
          have hsq : u ⟨1, h1C⟩ ^ 2 ≤ 4 := by nlinarith
          nlinarith
        nlinarith [Real.exp_pos (-2 * M ⟨1, h1C⟩ ⟨1, h1C⟩)]
    have hint_u : IntegrableOn (fun u : C → ℝ ↦ u ⟨1, h1C⟩ * g_exp u) orthC := by
      have hlin_e1 := integrableOn_linear_orthG hH_pos τ
        (H.mulVec (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ))
      refine IntegrableOn.congr_fun hlin_e1 (fun u _ ↦ ?_) horth_meas
      dsimp only [g_exp]
      rw [hpad_single u]
      have hsym : Hᵀ = H := Matrix.isHermitian_iff_isSymm.mp hH_pos.isHermitian
      have hHunit : IsUnit H.det := isUnit_iff_ne_zero.mpr hH_pos.det_pos.ne'
      have hdot_eq :
          dotProduct (H.mulVec (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ))
            (H⁻¹.mulVec (u ⟨1, h1C⟩ • (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ))) = u ⟨1, h1C⟩ := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym,
          Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hHunit, Matrix.one_mulVec,
          smul_dotProduct, dotProduct_single, smul_eq_mul, Pi.single_eq_same, mul_one, mul_one]
      rw [hdot_eq]
    have hpos_box : 0 < ∫ u : C → ℝ in box, u ⟨1, h1C⟩ * g_exp u := by
      have h1 := setIntegral_mono_on
        (integrableOn_const (by rw [hvol_box]; exact ENNReal.one_ne_top))
        (hint_u.mono_set hbox_sub)
        hbox_meas hlow
      rw [setIntegral_const, Measure.real_def, hvol_box] at h1
      simp only [ENNReal.toReal_one, one_smul] at h1
      exact lt_of_lt_of_le (by positivity) h1
    have hnonneg : 0 ≤ᵐ[volume.restrict (orthC \ box)]
        fun u : C → ℝ ↦ u ⟨1, h1C⟩ * g_exp u := by
      rw [Filter.EventuallyLE, ae_restrict_iff' (horth_meas.diff hbox_meas)]
      exact Eventually.of_forall fun u hu ↦ mul_nonneg (hu.1 ⟨1, h1C⟩ trivial).le
        (Real.exp_pos _).le
    have hsplit_box := setIntegral_sdiff hbox_meas hint_u hbox_sub
    have hdiff_nn : 0 ≤ ∫ u : C → ℝ in orthC \ box, u ⟨1, h1C⟩ * g_exp u :=
      integral_nonneg_of_ae hnonneg
    linarith
  have hprod_ne : (-(ζ 0 - 1) * H⁻¹ 0 1) * ∫ u : C → ℝ in orthC, u ⟨1, h1C⟩ * g_exp u ≠ 0 :=
    mul_ne_zero (mul_ne_zero hζ0_sub_ne hHinv01) hint_pos.ne'
  exact hprod_ne hdiff_zero

/-- **Source-formula disproof (`arxiv.tex`, lines 4422–4423 and 4467–4472)**:
In Appendix B.1, Lemma `\label{th_conditions-P-satisfied}` proves coercivity of
$K(\bm{t}) - \bm{\lambda}^{\mathsf{T}} \bm{t}$ on $[-\infty, +\infty]^d$ for $\bm{\lambda} \in (0,
1)^d$,
and then concludes that there exists a unique $\bm{\tau} \in \mathbb{R}^d$ where $\nabla
K(\bm{\tau}) = \bm{0}$
(omitting $-\bm{\lambda}$). On the $2$-candidate Impartial Culture ($m = 2$, $d = 1$,
$P(x_0) = \frac{1}{2} + \frac{1}{2} x_0$), all hypotheses of
`\label{th_conditions-P-satisfied}` hold (including non-vacuity of
$\bm{\lambda} = 1/2 \in (0, 1)^1$), yet for every $\tau \in \mathbb{R}^1$,
$\partial_0 K(\tau) = \frac{e^\tau}{1 + e^\tau} > 0$, so $\nabla K(\tau) \neq \bm{0}$. -/
theorem cumulantGrad_eq_zero_prose_claim_false :
    let P : MvPolynomial (Fin 1) ℝ := (impartialCulture 2).charPoly
    let lam : Fin 1 → ℝ := condorcetThreshold 2
    (∀ X : Finset (Fin 1), 0 < P.coeff (indicatorExponents X)) ∧
      (∀ n : Fin 1 →₀ ℕ, n ∉ Set.range indicatorExponents → P.coeff n = 0) ∧
      (∀ j : Fin 1, lam j ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∃! τ : Fin 1 → ℝ, (P : MvPowerSeries (Fin 1) ℝ).cumulantGrad τ = lam) ∧
      (¬ ∃ τ : Fin 1 → ℝ, (P : MvPowerSeries (Fin 1) ℝ).cumulantGrad τ = 0) := by
  intro P lam
  have hpos : ∀ X : Finset (Fin 1), 0 < P.coeff (indicatorExponents X) := fun X ↦ by
    dsimp only [P]
    rw [Culture.coeff_charPoly_indicatorExponents]
    exact (impartialCulture 2).subsetProb_pos_of_isGeneric X
  have hzero : ∀ n : Fin 1 →₀ ℕ, n ∉ Set.range indicatorExponents → P.coeff n = 0 := fun n hn ↦ by
    dsimp only [P]
    rw [Culture.charPoly_def, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun X _ ↦ ?_
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
    intro hEq
    exact False.elim (hn ⟨X, hEq⟩)
  have hlam : ∀ j : Fin 1, lam j ∈ Set.Ioo (0 : ℝ) 1 := fun j ↦ by
    simp [lam, condorcetThreshold_apply]
    norm_num
  refine ⟨hpos, hzero, hlam,
    existsUnique_cumulantGrad_eq_of_subsetSupportedPos hpos hzero hlam, ?_⟩
  rintro ⟨τ, hτ⟩
  have hne := (impartialCulture 2).cumulantGrad_ne_zero (by decide : 2 ≤ 2) τ
  rw [Culture.cumulantGrad_def, Culture.charSeries_def] at hne
  exact hne hτ

end Papers.arxiv_2505_06028

end
