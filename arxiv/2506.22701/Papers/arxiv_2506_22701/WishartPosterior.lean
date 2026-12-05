module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi Jie Yu, "Lower bounds for trace
   estimation via Block Krylov and other methods", arXiv:2506.22701,
   https://arxiv.org/abs/2506.22701. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2506_22701.AdaptiveQuery
public import Papers.arxiv_2506_22701.WishartPrelims
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Congruence
public import TauCeti.Probability.Distributions.Wishart.Nonsingular

import PaperLib.Probability.RandomMatrix.GaussianComparison
import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import PaperLib.Probability.RandomMatrix.WishartExtremeEigenvalues
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2506_22701.WishartPosteriorCore
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Wishart.Congruence
import TauCeti.Probability.Distributions.Wishart.Diagonal

/-!
# Posterior Distribution of a Wishart Matrix Under Adaptive Matrix-Vector Queries

Proves Braverman et al. (2020) Lemma 3.4 (`\label{prop:wishart_posterior}`) in Shi Jie Yu,
*Lower bounds for trace estimation via Block Krylov and other methods* (`arXiv:2506.22701`),
under standard Lean axioms: for any `n < d`, scale `σ > 0`, and linearly independent adaptive
query protocol `P` on `W ~ W_d(d, σ I_d)`, there exist measurable maps `V, Y₁, Y₂` depending only
on the response transcript `P.responses W` and a residual symmetric matrix `Wtilde` such that `V`
is orthogonal, `V W Vᵀ = posteriorBlockMatrix hn Y₁ Y₂ Wtilde` a.e., and `(P.responses W, Wtilde)`
is distributed as the product of the law of `P.responses W` with `W_{d-n}(d-n, σ I_{d-n})`.

## Main declarations

- `Papers.«arxiv-2506.22701».WishartPosteriorDecomposition`
- `Papers.«arxiv-2506.22701».wishart_posterior_orthonormal`
- `Papers.«arxiv-2506.22701».wishart_posterior_linearlyIndependent`
- `Papers.«arxiv-2506.22701».wishart_posterior_unit`
- `Papers.«arxiv-2506.22701».wishart_posterior_normalized`
- `Papers.«arxiv-2506.22701».exists_adaptiveQueryProtocol_orthonormal_witness`
- `Papers.«arxiv-2506.22701».wishart_posterior_zero_query_counterexample`

## Source correspondence

- `main.tex` (`arXiv:2506.22701`, Section `\label{sec:wishart}`,
  `\label{prop:wishart_posterior}` / Braverman et al. 2020, Lemma 3.4):
  `wishart_posterior_linearlyIndependent`, `wishart_posterior_unit`,
  `wishart_posterior_normalized`.

## Formalization notes

- Proposition `\label{prop:wishart_posterior}` omits linear independence of the queries
  `v_1, ..., v_n` (equivalently non-degeneracy to an orthonormal adaptive basis);
  `wishart_posterior_zero_query_counterexample` shows the conclusion fails for `d = 2, n = 1`
  with the zero query `v_1 = 0`.
- When `W ~ W_d(d, d⁻¹ I_d)`, the posterior residual `Wtilde` has distribution
  `W_{d-n}(d-n, d⁻¹ I_{d-n})` with scale `d⁻¹` rather than `(d-n)⁻¹`; see
  `wishart_posterior_normalized`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2506_22701

private abbrev Mat (k : ℕ) := Matrix (Fin k) (Fin k) ℝ
private abbrev Sym (k : ℕ) := selfAdjoint.submodule ℝ (Mat k)

/-! ### 1. Gaussian Fubini Induction -/

section GaussianInduction

private def stackRow0 {m k : ℕ} (g₀ : Fin k → ℝ) (G : Matrix (Fin m) (Fin k) ℝ) :
    Matrix (Fin (m + 1)) (Fin k) ℝ :=
  Matrix.of fun i j ↦ Fin.cases (g₀ j) (fun i' ↦ G i' j) i

private def stackCol0 {m k : ℕ} (y₀ : Fin m → ℝ) (G : Matrix (Fin m) (Fin k) ℝ) :
    Matrix (Fin m) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.cases (y₀ i) (fun j' ↦ G i j') j

private lemma measurable_stackRow0 {m k : ℕ} :
    Measurable fun p : (Fin k → ℝ) × Matrix (Fin m) (Fin k) ℝ ↦ stackRow0 p.1 p.2 := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  cases i using Fin.cases with
  | zero => exact (measurable_pi_apply j).comp measurable_fst
  | succ i' => exact (Matrix.measurable_apply (i := i') (j := j)).comp measurable_snd

private lemma measurable_stackCol0 {m k : ℕ} :
    Measurable fun p : (Fin m → ℝ) × Matrix (Fin m) (Fin k) ℝ ↦ stackCol0 p.1 p.2 := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  cases j using Fin.cases with
  | zero => exact (measurable_pi_apply i).comp measurable_fst
  | succ j' => exact (Matrix.measurable_apply (i := i) (j := j')).comp measurable_snd

private lemma measurePreserving_stackRow0 {m k : ℕ} :
    MeasurePreserving (fun p : (Fin k → ℝ) × Matrix (Fin m) (Fin k) ℝ ↦ stackRow0 p.1 p.2)
      ((Measure.pi fun _ : Fin k ↦ gaussianReal 0 1).prod
        (TauCeti.Probability.stdGaussianMatrix m k))
      (TauCeti.Probability.stdGaussianMatrix (m + 1) k) := by
  refine ⟨measurable_stackRow0, ?_⟩
  rw [← map_splitRow0_stdGaussianMatrix.map_eq, Measure.map_map measurable_stackRow0
    map_splitRow0_stdGaussianMatrix.measurable]
  have hcomp : (fun p : (Fin k → ℝ) × Matrix (Fin m) (Fin k) ℝ ↦ stackRow0 p.1 p.2) ∘
      (fun G : Matrix (Fin (m + 1)) (Fin k) ℝ ↦ ((fun j ↦ G 0 j), G.submatrix Fin.succ id)) =
      id := by
    funext G; ext i j; cases i using Fin.cases <;> rfl
  rw [hcomp, Measure.map_id]

private lemma measurePreserving_stackCol0 {m k : ℕ} :
    MeasurePreserving (fun p : (Fin m → ℝ) × Matrix (Fin m) (Fin k) ℝ ↦ stackCol0 p.1 p.2)
      ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
        (TauCeti.Probability.stdGaussianMatrix m k))
      (TauCeti.Probability.stdGaussianMatrix m (k + 1)) := by
  refine ⟨measurable_stackCol0, ?_⟩
  rw [← map_splitCol0_stdGaussianMatrix.map_eq, Measure.map_map measurable_stackCol0
    map_splitCol0_stdGaussianMatrix.measurable]
  have hcomp : (fun p : (Fin m → ℝ) × Matrix (Fin m) (Fin k) ℝ ↦ stackCol0 p.1 p.2) ∘
      (fun G : Matrix (Fin m) (Fin (k + 1)) ℝ ↦ ((fun i ↦ G i 0), G.submatrix id Fin.succ)) =
      id := by
    funext G; ext i j; cases j using Fin.cases <;> rfl
  rw [hcomp, Measure.map_id]

private def vecNorm {k : ℕ} (v : Fin k → ℝ) : ℝ := Real.sqrt (v ⬝ᵥ v)

private def unitDir {m : ℕ} (v : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  if vecNorm v = 0 then Pi.single 0 1 else (vecNorm v)⁻¹ • v

private lemma vecNorm_pos_of_ne_zero {m : ℕ} {v : Fin (m + 1) → ℝ} (hv : v ≠ 0) :
    0 < vecNorm v := by
  have hpos : 0 < v ⬝ᵥ v := by
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
    have hnonneg : ∀ j : Fin (m + 1), 0 ≤ v j * v j := fun j ↦ mul_self_nonneg (v j)
    exact lt_of_lt_of_le (mul_self_pos.mpr hi)
      (Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i))
  exact Real.sqrt_pos.mpr hpos

private lemma measurable_vecNorm {k : ℕ} : Measurable (vecNorm (k := k)) := by
  unfold vecNorm
  refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).sqrt
  exact (measurable_pi_apply i).mul (measurable_pi_apply i)

private lemma measurable_unitDir {m : ℕ} : Measurable (unitDir (m := m)) := by
  unfold unitDir
  exact Measurable.ite (measurableSet_eq_fun measurable_vecNorm measurable_const) measurable_const
    (measurable_pi_iff.mpr fun i ↦ measurable_vecNorm.inv.mul (measurable_pi_apply i))

private lemma unitDir_dot_self {m : ℕ} (v : Fin (m + 1) → ℝ) :
    unitDir v ⬝ᵥ unitDir v = 1 := by
  unfold unitDir
  split_ifs with h0
  · simp [dotProduct, Fin.sum_univ_succ]
  · have hpos : 0 < vecNorm v := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
    have hnn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
    have hsq : (vecNorm v) ^ 2 = v ⬝ᵥ v := Real.sq_sqrt hnn
    calc ((vecNorm v)⁻¹ • v) ⬝ᵥ ((vecNorm v)⁻¹ • v)
        = (vecNorm v)⁻¹ * ((vecNorm v)⁻¹ * (v ⬝ᵥ v)) := by simp [dotProduct_smul, smul_dotProduct]
      _ = 1 := by rw [← hsq]; field_simp [hpos.ne']

private lemma ae_ne_zero_stdGaussianVec (m : ℕ) :
    ∀ᵐ g₀ : Fin (m + 1) → ℝ ∂(Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1), g₀ ≠ 0 := by
  have h0 : (gaussianReal 0 1 : Measure ℝ) {0} = 0 := by
    have h := gaussianReal_of_var_ne_zero (0 : ℝ) (one_ne_zero : (1 : ℝ≥0) ≠ 0)
    rw [h, withDensity_apply _ (measurableSet_singleton 0)]
    simp
  have hsub : {g₀ : Fin (m + 1) → ℝ | ¬g₀ ≠ 0} ⊆ {g₀ | g₀ 0 = 0} := by
    intro g hg; simp only [mem_ofPred_eq, not_not] at hg; simp [hg]
  rw [ae_iff]
  refine measure_mono_null hsub ?_
  have hmp := measurePreserving_eval (fun _ : Fin (m + 1) ↦ gaussianReal 0 1) (0 : Fin (m + 1))
  have hpre : {g₀ : Fin (m + 1) → ℝ | g₀ 0 = 0} = (fun g₀ ↦ g₀ 0) ⁻¹' {0} := rfl
  rw [hpre, ← Measure.map_apply hmp.measurable (measurableSet_singleton 0), hmp.map_eq, h0]

private lemma gramSym_stack_eq_block1 {m : ℕ} {g₀ : Fin (m + 1) → ℝ} (hg₀ : g₀ ≠ 0)
    (y₀ : Fin m → ℝ) (G_tilde : Matrix (Fin m) (Fin m) ℝ)
    {u₀ : Fin (m + 1) → ℝ} :
    let V₀ := orthToZero u₀
    let U := orthToZero (unitDir g₀)
    let G := V₀ᵀ * stackRow0 g₀ (stackCol0 y₀ G_tilde * U)
    V₀ * (TauCeti.Probability.gramSym G : Mat (m + 1)) * V₀ᵀ =
      block1Matrix (vecNorm g₀) y₀ (TauCeti.Probability.gramSym G_tilde : Mat m) := by
  intro V₀ U G
  have hV₀ : V₀ * V₀ᵀ = 1 := orthToZero_mul_transpose u₀
  have hU : U * Uᵀ = 1 := orthToZero_mul_transpose (unitDir g₀)
  have hUtU : Uᵀ * U = 1 := transpose_mul_orthToZero (unitDir g₀)
  have ha_pos : 0 < vecNorm g₀ := vecNorm_pos_of_ne_zero hg₀
  have hunit : unitDir g₀ = (vecNorm g₀)⁻¹ • g₀ := by
    simp only [unitDir, ite_eq_right_iff.mpr (fun h ↦ absurd h ha_pos.ne')]
  have hUg₀ : U *ᵥ g₀ = vecNorm g₀ • Pi.single 0 1 := by
    have hq : U *ᵥ unitDir g₀ = Pi.single 0 1 := by
      simpa [U, unitDir_dot_self g₀] using orthToZero_mulVec (unitDir g₀)
    calc U *ᵥ g₀ = U *ᵥ (vecNorm g₀ • unitDir g₀) := by
          rw [hunit, smul_smul, mul_inv_cancel₀ ha_pos.ne', one_smul]
      _ = vecNorm g₀ • (U *ᵥ unitDir g₀) := Matrix.mulVec_smul U (vecNorm g₀) (unitDir g₀)
      _ = vecNorm g₀ • Pi.single 0 1 := by rw [hq]
  set M := stackRow0 g₀ (stackCol0 y₀ G_tilde * U)
  have hstep1 : V₀ * (TauCeti.Probability.gramSym G : Mat (m + 1)) * V₀ᵀ =
      (M * Uᵀ) * (M * Uᵀ)ᵀ := by
    rw [TauCeti.Probability.coe_gramSym]
    calc V₀ * (V₀ᵀ * M * (V₀ᵀ * M)ᵀ) * V₀ᵀ
        = (V₀ * V₀ᵀ) * M * (Mᵀ * (V₀ * V₀ᵀ)) := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
      _ = M * Mᵀ := by rw [hV₀, Matrix.one_mul, Matrix.mul_one]
      _ = M * (Uᵀ * U) * Mᵀ := by rw [hUtU, Matrix.mul_one]
      _ = (M * Uᵀ) * (M * Uᵀ)ᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
  set B := M * Uᵀ
  have hB_0 : ∀ j : Fin (m + 1), B 0 j = Fin.cases (vecNorm g₀) (fun _ ↦ 0) j := fun j ↦ by
    have hrow : B 0 j = (U *ᵥ g₀) j := by
      simp [B, M, stackRow0, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
    rw [hrow, hUg₀]
    cases j using Fin.cases <;> simp
  have hB_s : ∀ (i : Fin m) (j : Fin (m + 1)),
      B i.succ j = Fin.cases (y₀ i) (fun j' ↦ G_tilde i j') j := fun i j ↦ by
    have hrow : B i.succ j = (stackCol0 y₀ G_tilde * U * Uᵀ) i j := by
      simp [B, M, stackRow0, Matrix.mul_apply]
    rw [hrow, Matrix.mul_assoc, hU, Matrix.mul_one]
    rfl
  rw [hstep1]
  change (B * Bᵀ) = block1Matrix (vecNorm g₀) y₀ (TauCeti.Probability.gramSym G_tilde : Mat m)
  ext i j
  rw [block1Matrix_apply, TauCeti.Probability.coe_gramSym]
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero =>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, hB_0, sq]
    | succ j' =>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, hB_0, hB_s]
  | succ i' =>
    cases j using Fin.cases with
    | zero =>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, hB_0, hB_s, mul_comm]
    | succ j' =>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, hB_s]

private def castSym {a b : ℕ} (h : a = b) (W : Sym a) : Sym b :=
  ⟨(W : Mat a).submatrix (Fin.cast h.symm) (Fin.cast h.symm),
    Matrix.isHermitian_iff_isSelfAdjoint.mp (by
      rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
      have hsymm : (W : Mat a)ᵀ = (W : Mat a) := by
        have h' := (Matrix.isHermitian_iff_isSelfAdjoint.mpr W.2).eq
        rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h'
      ext i j
      simpa [Matrix.transpose_apply] using
        congrFun (congrFun hsymm (Fin.cast h.symm i)) (Fin.cast h.symm j))⟩

private lemma measurable_castSym {a b : ℕ} (h : a = b) : Measurable (castSym h) := by
  refine Measurable.subtype_mk (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_)
  exact (Matrix.measurable_apply (i := Fin.cast h.symm i) (j := Fin.cast h.symm j)).comp
    measurable_subtype_coe

private lemma map_castSym_gramSym_stdGaussianMatrix {a b : ℕ} (h : a = b) :
    ((TauCeti.Probability.stdGaussianMatrix a a).map (TauCeti.Probability.gramSym)).map
      (castSym h) =
    (TauCeti.Probability.stdGaussianMatrix b b).map (TauCeti.Probability.gramSym) := by
  subst h
  have hid : castSym (rfl : a = a) = id := by
    funext W; apply Subtype.ext; ext i j; rfl
  rw [hid, Measure.map_id]

private lemma map_responses_postWtilde_stdGaussianMatrix :
    ∀ {n d : ℕ} (hn : n ≤ d) (P : AdaptiveQueryProtocol d n), P.IsOrthonormal →
      (TauCeti.Probability.stdGaussianMatrix d d).map
        (fun G ↦ (P.responses (TauCeti.Probability.gramSym G : Mat d),
          postWtilde hn P (TauCeti.Probability.gramSym G))) =
      ((TauCeti.Probability.stdGaussianMatrix d d).map
        (fun G ↦ P.responses (TauCeti.Probability.gramSym G : Mat d))).prod
        ((TauCeti.Probability.stdGaussianMatrix (d - n) (d - n)).map
          (TauCeti.Probability.gramSym))
  | 0, d, hn, P, _ => by
    have hresp_m : Measurable (fun G : Mat d ↦
        P.responses (TauCeti.Probability.gramSym G : Mat d)) :=
      P.measurable_responses.comp
        (measurable_subtype_coe.comp (TauCeti.Probability.measurable_gramSym d d))
    have hwt_m : Measurable (fun G : Mat d ↦ postWtilde hn P (TauCeti.Probability.gramSym G)) :=
      (measurable_postWtilde hn P).comp (TauCeti.Probability.measurable_gramSym d d)
    have hwt_eq : ∀ G : Mat d,
        postWtilde hn P (TauCeti.Probability.gramSym G) = TauCeti.Probability.gramSym G :=
      fun G ↦ postWtilde_zero hn P (TauCeti.Probability.gramSym G)
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.map_apply (hresp_m.prodMk hwt_m) hS, Measure.prod_apply hS]
    have hdef : ∀ G : Mat d, P.responses (TauCeti.Probability.gramSym G : Mat d) = Fin.elim0 :=
      fun _ ↦ funext fun i ↦ Fin.elim0 i
    have hS0 : MeasurableSet (Prod.mk (Fin.elim0 : Fin 0 → Fin d → ℝ) ⁻¹' S) :=
      hS.preimage (measurable_const.prodMk measurable_id)
    rw [lintegral_map (measurable_measure_prodMk_left hS) hresp_m]
    simp_rw [hdef]
    rw [lintegral_const, measure_univ, mul_one,
      Measure.map_apply (TauCeti.Probability.measurable_gramSym d d) hS0]
    congr 1
    ext G
    change (Fin.elim0, postWtilde hn P (TauCeti.Probability.gramSym G)) ∈ S ↔
      (Fin.elim0, TauCeti.Probability.gramSym G) ∈ S
    rw [hwt_eq G]
  | n + 1, 0, hn, _, _ => absurd hn (by omega)
  | n + 1, m + 1, hn, P, hP => by
    have hhn : n ≤ m := Nat.le_of_succ_le_succ hn
    let u₀ := P.query 0 Fin.elim0
    let V₀ := orthToZero u₀
    have hu₀ : u₀ ⬝ᵥ u₀ = 1 := ((AdaptiveQueryProtocol.isOrthonormal_iff P).mp hP 0 Fin.elim0).1
    have hVtV : V₀ᵀ * V₀ = 1 := transpose_mul_orthToZero u₀
    let μg : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1
    let μy : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
    let μG : Measure (Mat m) := TauCeti.Probability.stdGaussianMatrix m m
    let μouter : Measure ((Fin (m + 1) → ℝ) × (Fin m → ℝ)) := μg.prod μy
    let Φ : ((Fin (m + 1) → ℝ) × (Fin m → ℝ)) × Mat m → Mat (m + 1) :=
      fun z ↦ V₀ᵀ * stackRow0 z.1.1 (stackCol0 z.1.2 z.2 * orthToZero (unitDir z.1.1))
    have hΦ_mp : MeasurePreserving Φ (μouter.prod μG)
        (TauCeti.Probability.stdGaussianMatrix (m + 1) (m + 1)) := by
      let m1 : MeasurePreserving
          (fun z : ((Fin (m + 1) → ℝ) × (Fin m → ℝ)) × Mat m ↦ (z.1.1, (z.1.2, z.2)))
          (μouter.prod μG) (μg.prod (μy.prod μG)) :=
        MeasureTheory.measurePreserving_prodAssoc μg μy μG
      let m2 : MeasurePreserving
          (fun p : (Fin (m + 1) → ℝ) × ((Fin m → ℝ) × Mat m) ↦ (p.1, stackCol0 p.2.1 p.2.2))
          (μg.prod (μy.prod μG)) (μg.prod (TauCeti.Probability.stdGaussianMatrix m (m + 1))) :=
        (MeasurePreserving.id μg).prod measurePreserving_stackCol0
      let m3 : MeasurePreserving
          (fun p : (Fin (m + 1) → ℝ) × Matrix (Fin m) (Fin (m + 1)) ℝ ↦
            (p.1, p.2 * orthToZero (unitDir p.1)))
          (μg.prod (TauCeti.Probability.stdGaussianMatrix m (m + 1)))
          (μg.prod (TauCeti.Probability.stdGaussianMatrix m (m + 1))) :=
        measurePreserving_prod_rightOrth_stdGaussianMatrix μg
          (fun g₀ ↦ orthToZero (unitDir g₀))
          (measurable_orthToZero.comp measurable_unitDir)
          (fun g₀ ↦ orthToZero_mul_transpose (unitDir g₀))
      let m4 : MeasurePreserving
          (fun p : (Fin (m + 1) → ℝ) × Matrix (Fin m) (Fin (m + 1)) ℝ ↦ stackRow0 p.1 p.2)
          (μg.prod (TauCeti.Probability.stdGaussianMatrix m (m + 1)))
          (TauCeti.Probability.stdGaussianMatrix (m + 1) (m + 1)) :=
        measurePreserving_stackRow0
      let m5 : MeasurePreserving (fun G : Mat (m + 1) ↦ V₀ᵀ * G)
          (TauCeti.Probability.stdGaussianMatrix (m + 1) (m + 1))
          (TauCeti.Probability.stdGaussianMatrix (m + 1) (m + 1)) :=
        measurePreserving_mul_left_stdGaussianMatrix' (by simpa using hVtV)
      exact m5.comp (m4.comp (m3.comp (m2.comp m1)))
    have hresp_m : Measurable (fun G : Mat (m + 1) ↦
        P.responses (TauCeti.Probability.gramSym G : Mat (m + 1))) :=
      P.measurable_responses.comp
        (measurable_subtype_coe.comp (TauCeti.Probability.measurable_gramSym (m + 1) (m + 1)))
    have hwt_m : Measurable (fun G : Mat (m + 1) ↦
        postWtilde hn P (TauCeti.Probability.gramSym G)) :=
      (measurable_postWtilde hn P).comp (TauCeti.Probability.measurable_gramSym (m + 1) (m + 1))
    set ν_out := (TauCeti.Probability.stdGaussianMatrix (m + 1 - (n + 1)) (m + 1 - (n + 1))).map
      (TauCeti.Probability.gramSym)
    set ν_rem := (TauCeti.Probability.stdGaussianMatrix (m - n) (m - n)).map
      (TauCeti.Probability.gramSym)
    have hν_cast : ν_rem.map (castSym (Nat.succ_sub_succ m n).symm) = ν_out :=
      map_castSym_gramSym_stdGaussianMatrix (Nat.succ_sub_succ m n).symm
    refine Measure.ext fun S hS ↦ ?_
    let φ : (Fin (n + 1) → Fin (m + 1) → ℝ) → ℝ≥0∞ := fun t ↦ ν_out (Prod.mk t ⁻¹' S)
    have hφ_m : Measurable φ := measurable_measure_prodMk_left hS
    rw [← hΦ_mp.map_eq, Measure.map_map (hresp_m.prodMk hwt_m) hΦ_mp.measurable,
      Measure.map_map hresp_m hΦ_mp.measurable,
      Measure.map_apply ((hresp_m.prodMk hwt_m).comp hΦ_mp.measurable) hS,
      Measure.prod_apply hS, lintegral_map hφ_m (hresp_m.comp hΦ_mp.measurable)]
    have hlhs : (μouter.prod μG)
        (((fun G ↦ (P.responses (TauCeti.Probability.gramSym G : Mat (m + 1)),
          postWtilde hn P (TauCeti.Probability.gramSym G))) ∘ Φ) ⁻¹' S) =
        ∫⁻ p, (∫⁻ G_tilde,
          S.indicator (fun _ ↦ (1 : ℝ≥0∞))
            (P.responses (TauCeti.Probability.gramSym (Φ (p, G_tilde)) : Mat (m + 1)),
             postWtilde hn P (TauCeti.Probability.gramSym (Φ (p, G_tilde)))) ∂μG) ∂μouter := by
      rw [← lintegral_indicator_one (hS.preimage ((hresp_m.prodMk hwt_m).comp hΦ_mp.measurable))]
      have hind : ∀ z : ((Fin (m + 1) → ℝ) × (Fin m → ℝ)) × Mat m,
          ((((fun G ↦ (P.responses (TauCeti.Probability.gramSym G : Mat (m + 1)),
            postWtilde hn P (TauCeti.Probability.gramSym G))) ∘ Φ) ⁻¹' S).indicator
              (1 : (((Fin (m + 1) → ℝ) × (Fin m → ℝ)) × Mat m) → ℝ≥0∞) z) =
          S.indicator (fun _ ↦ (1 : ℝ≥0∞))
            (P.responses (TauCeti.Probability.gramSym (Φ z) : Mat (m + 1)),
             postWtilde hn P (TauCeti.Probability.gramSym (Φ z))) := fun z ↦ by
        by_cases hz : (P.responses (TauCeti.Probability.gramSym (Φ z) : Mat (m + 1)),
          postWtilde hn P (TauCeti.Probability.gramSym (Φ z))) ∈ S
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (show z ∈ _ from hz)]; rfl
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (show z ∉ _ from hz)]
      simp_rw [hind]
      exact lintegral_prod _ (((measurable_const.indicator hS).comp
        ((hresp_m.prodMk hwt_m).comp hΦ_mp.measurable)).aemeasurable)
    have hrhs : ∫⁻ z,
          φ (((fun G ↦ P.responses (TauCeti.Probability.gramSym G : Mat (m + 1))) ∘ Φ) z)
          ∂(μouter.prod μG) =
        ∫⁻ p, (∫⁻ G_tilde,
          φ (P.responses (TauCeti.Probability.gramSym (Φ (p, G_tilde)) : Mat (m + 1))) ∂μG)
          ∂μouter :=
      lintegral_prod _ ((hφ_m.comp (hresp_m.comp hΦ_mp.measurable)).aemeasurable)
    rw [hlhs, hrhs]
    have hae_outer : ∀ᵐ p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ∂μouter, p.1 ≠ 0 :=
      (MeasureTheory.measurePreserving_fst (μ := μg) (ν := μy)).quasiMeasurePreserving.ae
        (ae_ne_zero_stdGaussianVec m)
    refine lintegral_congr_ae (hae_outer.mono fun p hp ↦ ?_)
    obtain ⟨g₀, y₀⟩ := p
    have ha₀_pos : 0 < vecNorm g₀ := vecNorm_pos_of_ne_zero hp
    let P_rem := inducedSubProtocol u₀ (vecNorm g₀) y₀ P
    have hP_rem : P_rem.IsOrthonormal :=
      inducedSubProtocol_isOrthonormal hu₀ (vecNorm g₀) y₀ rfl hP
    have hih := map_responses_postWtilde_stdGaussianMatrix hhn P_rem hP_rem
    let liftp : (Fin n → Fin m → ℝ) → (Fin (n + 1) → Fin (m + 1) → ℝ) :=
      inducedSubLift P V₀ (vecNorm g₀) y₀ n le_rfl
    have hliftp_m : Measurable liftp :=
      measurable_inducedSubLift (fun _ : Fin n → Fin m → ℝ ↦ P)
        (fun k ↦ (P.measurable_query k).comp measurable_snd)
        measurable_const measurable_const measurable_const n le_rfl measurable_id
    have hblock : ∀ G_tilde : Mat m,
        V₀ * (TauCeti.Probability.gramSym (Φ ((g₀, y₀), G_tilde)) : Mat (m + 1)) * V₀ᵀ =
          block1Matrix (vecNorm g₀) y₀ (TauCeti.Probability.gramSym G_tilde : Mat m) :=
      fun G_tilde ↦ gramSym_stack_eq_block1 hp y₀ G_tilde
    have hF1 : ∀ G_tilde : Mat m,
        P.responses (TauCeti.Probability.gramSym (Φ ((g₀, y₀), G_tilde)) : Mat (m + 1)) =
          liftp (P_rem.responses (TauCeti.Probability.gramSym G_tilde : Mat m)) := fun G_tilde ↦
      inducedSubLift_responsesUpTo hn P hP (hblock G_tilde) n le_rfl
    have hF2 : ∀ G_tilde : Mat m,
        postWtilde hn P (TauCeti.Probability.gramSym (Φ ((g₀, y₀), G_tilde))) =
          castSym (Nat.succ_sub_succ m n).symm
            (postWtilde hhn P_rem (TauCeti.Probability.gramSym G_tilde)) := fun G_tilde ↦ by
      apply Subtype.ext; ext i j
      exact postWtilde_succ_apply hn P hP ha₀_pos (hblock G_tilde) i j
    have hrem_resp_m : Measurable (fun G_tilde : Mat m ↦
        P_rem.responses (TauCeti.Probability.gramSym G_tilde : Mat m)) :=
      P_rem.measurable_responses.comp
        (measurable_subtype_coe.comp (TauCeti.Probability.measurable_gramSym m m))
    have hrem_wt_m : Measurable (fun G_tilde : Mat m ↦
        postWtilde hhn P_rem (TauCeti.Probability.gramSym G_tilde)) :=
      (measurable_postWtilde hhn P_rem).comp (TauCeti.Probability.measurable_gramSym m m)
    have hmap_prod :
        μG.map (fun G_tilde ↦
          (liftp (P_rem.responses (TauCeti.Probability.gramSym G_tilde : Mat m)),
           castSym (Nat.succ_sub_succ m n).symm
             (postWtilde hhn P_rem (TauCeti.Probability.gramSym G_tilde)))) =
        (μG.map (fun G_tilde ↦
          liftp (P_rem.responses (TauCeti.Probability.gramSym G_tilde : Mat m)))).prod ν_out := by
      have h1 := congrArg (Measure.map (Prod.map liftp (castSym (Nat.succ_sub_succ m n).symm))) hih
      rw [Measure.map_map (hliftp_m.prodMap (measurable_castSym _)) (hrem_resp_m.prodMk hrem_wt_m),
        ← Measure.map_prod_map _ _ hliftp_m (measurable_castSym _),
        Measure.map_map hliftp_m hrem_resp_m, hν_cast] at h1
      exact h1
    simp_rw [hF1, hF2]
    have hlhs_p : ∫⁻ G_tilde, S.indicator (fun _ ↦ (1 : ℝ≥0∞))
          (liftp (P_rem.responses (TauCeti.Probability.gramSym G_tilde : Mat m)),
           castSym (Nat.succ_sub_succ m n).symm
             (postWtilde hhn P_rem (TauCeti.Probability.gramSym G_tilde))) ∂μG =
        (μG.map (fun G_tilde ↦
          (liftp (P_rem.responses (TauCeti.Probability.gramSym G_tilde : Mat m)),
           castSym (Nat.succ_sub_succ m n).symm
             (postWtilde hhn P_rem (TauCeti.Probability.gramSym G_tilde))))) S := by
      rw [← lintegral_indicator_one hS]
      exact (lintegral_map (measurable_const.indicator hS)
        ((hliftp_m.comp hrem_resp_m).prodMk ((measurable_castSym _).comp hrem_wt_m))).symm
    rw [hlhs_p, hmap_prod, Measure.prod_apply hS]
    exact lintegral_map hφ_m (hliftp_m.comp hrem_resp_m)

end GaussianInduction

/-! ### 2. Scaling Reduction and Orthonormal / Linearly Independent Posterior Theorems -/

section PosteriorTheorems

private def scaleProtocol {d n : ℕ} (σ : ℝ) (P : AdaptiveQueryProtocol d n) :
    AdaptiveQueryProtocol d n where
  query k hist := P.query k (fun i ↦ σ • hist i)
  measurable_query k := (P.measurable_query k).comp
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun r ↦
      measurable_const.mul ((measurable_pi_apply r).comp (measurable_pi_apply i)))

private lemma scaleProtocol_isOrthonormal {d n : ℕ} (σ : ℝ)
    {P : AdaptiveQueryProtocol d n} (hP : P.IsOrthonormal) :
    (scaleProtocol σ P).IsOrthonormal := by
  rw [AdaptiveQueryProtocol.isOrthonormal_iff] at hP ⊢
  intro k hist
  simpa [scaleProtocol] using hP k (fun i ↦ σ • hist i)

private lemma responsesUpTo_smul {d n : ℕ} (σ : ℝ) (P : AdaptiveQueryProtocol d n)
    (W : Mat d) :
    ∀ (k : ℕ) (hk : k ≤ n),
      P.responsesUpTo (σ • W) k hk =
        fun i ↦ σ • (scaleProtocol σ P).responsesUpTo W k hk i
  | 0, _ => funext fun i ↦ Fin.elim0 i
  | k + 1, hk => by
    have hih := responsesUpTo_smul σ P W k (Nat.le_of_succ_le hk)
    funext i
    induction i using Fin.lastCases with
    | last =>
      change (Fin.snoc (α := fun _ : Fin (k + 1) ↦ Fin d → ℝ)
        (P.responsesUpTo (σ • W) k (Nat.le_of_succ_le hk))
        ((σ • W) *ᵥ P.query ⟨k, hk⟩ (P.responsesUpTo (σ • W) k (Nat.le_of_succ_le hk))))
          (Fin.last k) =
        σ • (Fin.snoc (α := fun _ : Fin (k + 1) ↦ Fin d → ℝ)
          ((scaleProtocol σ P).responsesUpTo W k (Nat.le_of_succ_le hk))
          (W *ᵥ (scaleProtocol σ P).query ⟨k, hk⟩
            ((scaleProtocol σ P).responsesUpTo W k (Nat.le_of_succ_le hk)))) (Fin.last k)
      rw [Fin.snoc_last, Fin.snoc_last, hih, Matrix.smul_mulVec]
      rfl
    | cast j =>
      change (Fin.snoc (α := fun _ : Fin (k + 1) ↦ Fin d → ℝ)
        (P.responsesUpTo (σ • W) k (Nat.le_of_succ_le hk)) _) j.castSucc =
        σ • (Fin.snoc (α := fun _ : Fin (k + 1) ↦ Fin d → ℝ)
          ((scaleProtocol σ P).responsesUpTo W k (Nat.le_of_succ_le hk)) _) j.castSucc
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact congrFun hih j

private lemma responses_smul {d n : ℕ} (σ : ℝ) (P : AdaptiveQueryProtocol d n) (W : Mat d) :
    P.responses (σ • W) = fun i ↦ σ • (scaleProtocol σ P).responses W i :=
  responsesUpTo_smul σ P W n le_rfl

/-- Conclusion of Braverman et al. (2020) Lemma 3.4 (`\label{prop:wishart_posterior}`) at scale
`σ`: there exist measurable transcript-dependent maps `V, Y₁, Y₂` and a residual symmetric matrix
`Wt` such that `V` is orthogonal, `V W Vᵀ = posteriorBlockMatrix hn Y₁ Y₂ Wt` a.e. under
`W ~ W_d(d, σ I_d)`, and `(P.responses W, Wt W)` is distributed as the product of the law of
`P.responses W` with `W_{d-n}(d-n, σ I_{d-n})`. -/
def WishartPosteriorDecomposition {d n : ℕ} (hn : n < d) (σ : ℝ)
    (P : AdaptiveQueryProtocol d n) : Prop :=
  let μ := TauCeti.Probability.nonsingularWishartMeasure (d : ℝ)
    (σ • (1 : Matrix (Fin d) (Fin d) ℝ))
  ∃ (V : (Fin n → Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (Y₁ : (Fin n → Fin d → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (Y₂ : (Fin n → Fin d → ℝ) → Matrix (Fin (d - n)) (Fin n) ℝ)
    (Wt : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) →
      selfAdjoint.submodule ℝ (Matrix (Fin (d - n)) (Fin (d - n)) ℝ)),
    Measurable V ∧ Measurable Y₁ ∧ Measurable Y₂ ∧ Measurable Wt ∧
    (∀ t, V t * (V t)ᵀ = 1) ∧
    (∀ᵐ W ∂μ,
      (Wt W : Matrix (Fin (d - n)) (Fin (d - n)) ℝ).PosDef ∧
      Matrix.symmetricCongruenceLinearMap (V (P.responses (W : Matrix (Fin d) (Fin d) ℝ))) W =
        posteriorBlockMatrix hn (Y₁ (P.responses (W : Matrix (Fin d) (Fin d) ℝ)))
          (Y₂ (P.responses (W : Matrix (Fin d) (Fin d) ℝ))) (Wt W)) ∧
    μ.map (fun W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
        (P.responses (W : Matrix (Fin d) (Fin d) ℝ), Wt W)) =
      (μ.map (fun W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
        P.responses (W : Matrix (Fin d) (Fin d) ℝ))).prod
        (TauCeti.Probability.nonsingularWishartMeasure ((d - n : ℕ) : ℝ)
          (σ • (1 : Matrix (Fin (d - n)) (Fin (d - n)) ℝ)))

/-- Characterization lemma unfolding `WishartPosteriorDecomposition`. -/
theorem wishartPosteriorDecomposition_iff {d n : ℕ} (hn : n < d) (σ : ℝ)
    (P : AdaptiveQueryProtocol d n) :
    WishartPosteriorDecomposition hn σ P ↔
      let μ := TauCeti.Probability.nonsingularWishartMeasure (d : ℝ)
        (σ • (1 : Matrix (Fin d) (Fin d) ℝ))
      ∃ (V : (Fin n → Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
        (Y₁ : (Fin n → Fin d → ℝ) → Matrix (Fin n) (Fin n) ℝ)
        (Y₂ : (Fin n → Fin d → ℝ) → Matrix (Fin (d - n)) (Fin n) ℝ)
        (Wt : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) →
          selfAdjoint.submodule ℝ (Matrix (Fin (d - n)) (Fin (d - n)) ℝ)),
        Measurable V ∧ Measurable Y₁ ∧ Measurable Y₂ ∧ Measurable Wt ∧
        (∀ t, V t * (V t)ᵀ = 1) ∧
        (∀ᵐ W ∂μ,
          (Wt W : Matrix (Fin (d - n)) (Fin (d - n)) ℝ).PosDef ∧
          Matrix.symmetricCongruenceLinearMap (V (P.responses (W : Matrix (Fin d) (Fin d) ℝ))) W =
            posteriorBlockMatrix hn (Y₁ (P.responses (W : Matrix (Fin d) (Fin d) ℝ)))
              (Y₂ (P.responses (W : Matrix (Fin d) (Fin d) ℝ))) (Wt W)) ∧
        μ.map (fun W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
            (P.responses (W : Matrix (Fin d) (Fin d) ℝ), Wt W)) =
          (μ.map (fun W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
            P.responses (W : Matrix (Fin d) (Fin d) ℝ))).prod
            (TauCeti.Probability.nonsingularWishartMeasure ((d - n : ℕ) : ℝ)
              (σ • (1 : Matrix (Fin (d - n)) (Fin (d - n)) ℝ))) := by
  unfold WishartPosteriorDecomposition; rfl

/-- Posterior decomposition of `W ~ W_d(d, σ I_d)` under an orthonormal adaptive query protocol
(`n < d`, `σ > 0`). -/
theorem wishart_posterior_orthonormal {d n : ℕ} (hn : n < d) {σ : ℝ} (hσ : 0 < σ)
    (P : AdaptiveQueryProtocol d n) (hP : P.IsOrthonormal) :
    WishartPosteriorDecomposition hn σ P := by
  rw [wishartPosteriorDecomposition_iff]
  intro μ
  let P₀ := scaleProtocol σ P
  have hP₀ : P₀.IsOrthonormal := scaleProtocol_isOrthonormal σ hP
  let unscaleT : (Fin n → Fin d → ℝ) → (Fin n → Fin d → ℝ) := fun t k ↦ σ⁻¹ • t k
  let scaleT : (Fin n → Fin d → ℝ) → (Fin n → Fin d → ℝ) := fun t k ↦ σ • t k
  have hunscaleT_m : Measurable unscaleT := measurable_pi_iff.mpr fun k ↦
    measurable_pi_iff.mpr fun r ↦
      measurable_const.mul ((measurable_pi_apply r).comp (measurable_pi_apply k))
  have hscaleT_m : Measurable scaleT := measurable_pi_iff.mpr fun k ↦
    measurable_pi_iff.mpr fun r ↦
      measurable_const.mul ((measurable_pi_apply r).comp (measurable_pi_apply k))
  let V : (Fin n → Fin d → ℝ) → Mat d := fun t ↦ postV hn.le P₀ (unscaleT t)
  let Y₁ : (Fin n → Fin d → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
    fun t ↦ Real.sqrt σ • postY1 hn.le P₀ (unscaleT t)
  let Y₂ : (Fin n → Fin d → ℝ) → Matrix (Fin (d - n)) (Fin n) ℝ :=
    fun t ↦ Real.sqrt σ • postY2 hn.le P₀ (unscaleT t)
  let Wt : Sym d → Sym (d - n) := fun W ↦ σ • postWtilde hn.le P₀ (σ⁻¹ • W)
  have hV_m : Measurable V := (measurable_postV hn.le P₀).comp hunscaleT_m
  have hY₁_m : Measurable Y₁ :=
    (measurable_const_smul (Real.sqrt σ)).comp ((measurable_postY1 hn.le P₀).comp hunscaleT_m)
  have hY₂_m : Measurable Y₂ :=
    (measurable_const_smul (Real.sqrt σ)).comp ((measurable_postY2 hn.le P₀).comp hunscaleT_m)
  have hWt_m : Measurable Wt :=
    (measurable_const_smul σ).comp
      ((measurable_postWtilde hn.le P₀).comp (measurable_const_smul σ⁻¹))
  refine ⟨V, Y₁, Y₂, Wt, hV_m, hY₁_m, hY₂_m, hWt_m,
    fun t ↦ postV_mul_transpose hn.le P₀ (unscaleT t), ?_, ?_⟩
  · have hμ_pd : ∀ᵐ (W : Sym d) ∂μ, (W : Mat d).PosDef :=
      TauCeti.Probability.ae_posDef_nonsingularWishartMeasure _ _
    refine hμ_pd.mono fun W hW ↦ ?_
    have hW0_pd : ((σ⁻¹ • W : Sym d) : Mat d).PosDef := by
      simpa using hW.smul (inv_pos.mpr hσ)
    have ht_eq : unscaleT (P.responses (W : Mat d)) = P₀.responses ((σ⁻¹ • W : Sym d) : Mat d) := by
      have hsm : (W : Mat d) = σ • ((σ⁻¹ • W : Sym d) : Mat d) := by
        simp [smul_smul, mul_inv_cancel₀ hσ.ne']
      rw [hsm, responses_smul]
      funext k
      simp only [unscaleT, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]
      rfl
    obtain ⟨hWt0_pd, hblock0⟩ := postData_block_eq hn.le P₀ hP₀ (σ⁻¹ • W) hW0_pd
    refine ⟨by simpa [Wt] using hWt0_pd.smul hσ, ?_⟩
    apply Subtype.ext
    rw [Matrix.coe_symmetricCongruenceLinearMap_apply, coe_posteriorBlockMatrix]
    have hW_eq : (W : Mat d) = σ • ((σ⁻¹ • W : Sym d) : Mat d) := by
      simp [smul_smul, mul_inv_cancel₀ hσ.ne']
    have hLHS : V (P.responses (W : Mat d)) * (W : Mat d) * (V (P.responses (W : Mat d)))ᵀ =
        σ • (postV hn.le P₀ (P₀.responses ((σ⁻¹ • W : Sym d) : Mat d)) *
          ((σ⁻¹ • W : Sym d) : Mat d) *
          (postV hn.le P₀ (P₀.responses ((σ⁻¹ • W : Sym d) : Mat d)))ᵀ) := by
      dsimp only [V]
      rw [ht_eq]
      conv_lhs => rw [hW_eq]
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [hLHS, hblock0, splitAddEquiv_def]
    ext i j
    simp only [Y₁, Y₂, Wt, ht_eq, Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hσ.le,
      Submodule.coe_smul, smul_eq_mul]
    rcases (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn.le))).symm i with il | ir <;>
      rcases (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn.le))).symm j with jl | jr <;>
      simp [mul_add]
  · set μ₁ := TauCeti.Probability.nonsingularWishartMeasure (d : ℝ) (1 : Mat d)
    set μ_rem₁ := TauCeti.Probability.nonsingularWishartMeasure ((d - n : ℕ) : ℝ) (1 : Mat (d - n))
    have hμ₁_eq : (TauCeti.Probability.stdGaussianMatrix d d).map (TauCeti.Probability.gramSym) =
        μ₁ :=
      TauCeti.Probability.map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure le_rfl
    have hμrem₁_eq :
        (TauCeti.Probability.stdGaussianMatrix (d - n) (d - n)).map (TauCeti.Probability.gramSym) =
          μ_rem₁ :=
      TauCeti.Probability.map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure le_rfl
    have : IsProbabilityMeasure μ₁ :=
      TauCeti.Probability.isProbabilityMeasure_nonsingularWishartMeasure Matrix.PosDef.one
        (by linarith)
    have : IsProbabilityMeasure μ_rem₁ :=
      TauCeti.Probability.isProbabilityMeasure_nonsingularWishartMeasure Matrix.PosDef.one
        (by linarith)
    have hbase := map_responses_postWtilde_stdGaussianMatrix hn.le P₀ hP₀
    have hresp0_m : Measurable (fun W : Sym d ↦ P₀.responses (W : Mat d)) :=
      P₀.measurable_responses.comp measurable_subtype_coe
    have hwt0_m : Measurable (postWtilde hn.le P₀) := measurable_postWtilde hn.le P₀
    have hgram_m := TauCeti.Probability.measurable_gramSym d d
    have hunit : μ₁.map (fun W : Sym d ↦ (P₀.responses (W : Mat d), postWtilde hn.le P₀ W)) =
        (μ₁.map (fun W : Sym d ↦ P₀.responses (W : Mat d))).prod μ_rem₁ := by
      rw [← hμ₁_eq, ← hμrem₁_eq, Measure.map_map (hresp0_m.prodMk hwt0_m) hgram_m,
        Measure.map_map hresp0_m hgram_m]
      exact hbase
    have hμ_eq : μ = μ₁.map (fun W : Sym d ↦ σ • W) := nonsingularWishartMeasure_smul_one _ hσ
    have hμrem_eq : TauCeti.Probability.nonsingularWishartMeasure ((d - n : ℕ) : ℝ)
        (σ • (1 : Mat (d - n))) = μ_rem₁.map (fun W : Sym (d - n) ↦ σ • W) :=
      nonsingularWishartMeasure_smul_one _ hσ
    have hsmul_d_m : Measurable (fun W : Sym d ↦ σ • W) := measurable_const_smul σ
    have hsmul_rem_m : Measurable (fun W : Sym (d - n) ↦ σ • W) := measurable_const_smul σ
    have hresp_m : Measurable (fun W : Sym d ↦ P.responses (W : Mat d)) :=
      P.measurable_responses.comp measurable_subtype_coe
    have hcomp_both : (fun W : Sym d ↦ (P.responses (W : Mat d), Wt W)) ∘ (fun W ↦ σ • W) =
        Prod.map scaleT (fun W : Sym (d - n) ↦ σ • W) ∘
          (fun W : Sym d ↦ (P₀.responses (W : Mat d), postWtilde hn.le P₀ W)) := by
      funext W
      refine Prod.ext ?_ ?_
      · exact responses_smul σ P (W : Mat d)
      · simp only [Function.comp_apply, Prod.map_apply, Wt, smul_smul, inv_mul_cancel₀ hσ.ne',
          one_smul]
    have hcomp_resp : (fun W : Sym d ↦ P.responses (W : Mat d)) ∘ (fun W ↦ σ • W) =
        scaleT ∘ (fun W : Sym d ↦ P₀.responses (W : Mat d)) := by
      funext W; exact responses_smul σ P (W : Mat d)
    rw [hμ_eq, hμrem_eq, Measure.map_map (hresp_m.prodMk hWt_m) hsmul_d_m,
      Measure.map_map hresp_m hsmul_d_m, hcomp_both, hcomp_resp,
      ← Measure.map_map (hscaleT_m.prodMap hsmul_rem_m) (hresp0_m.prodMk hwt0_m),
      ← Measure.map_map hscaleT_m hresp0_m, hunit,
      ← Measure.map_prod_map _ _ hscaleT_m hsmul_rem_m]

/-- Braverman et al. (2020) Lemma 3.4 (`\label{prop:wishart_posterior}`) for any linearly
independent adaptive query protocol `P` and scale `σ > 0`. -/
theorem wishart_posterior_linearlyIndependent {d n : ℕ} (hn : n < d) {σ : ℝ} (hσ : 0 < σ)
    (P : AdaptiveQueryProtocol d n) (hP : P.IsLinearlyIndependent) :
    WishartPosteriorDecomposition hn σ P := by
  rw [wishartPosteriorDecomposition_iff]
  intro μ
  obtain ⟨Q, fromQ, toQ, hQ_orth, hfromQ_m, htoQ_m, hfromQ_eq, htoQ_eq⟩ :=
    P.exists_orthonormal_equiv hn.le hP
  obtain ⟨Vq, Y1q, Y2q, Wt, hVq_m, hY1q_m, hY2q_m, hWt_m, hVq_orth, hblock_q, hprod_q⟩ :=
    (wishartPosteriorDecomposition_iff hn σ Q).mp (wishart_posterior_orthonormal hn hσ Q hQ_orth)
  refine ⟨Vq ∘ toQ, Y1q ∘ toQ, Y2q ∘ toQ, Wt,
    hVq_m.comp htoQ_m, hY1q_m.comp htoQ_m, hY2q_m.comp htoQ_m, hWt_m,
    fun t ↦ hVq_orth (toQ t), ?_, ?_⟩
  · refine hblock_q.mono fun W hW ↦ ?_
    simpa [Function.comp_apply, htoQ_eq (W : Mat d)] using hW
  · have hQ_resp_m : Measurable (fun W : Sym d ↦ Q.responses (W : Mat d)) :=
      Q.measurable_responses.comp measurable_subtype_coe
    have hcomp_both : (fun W : Sym d ↦ (P.responses (W : Mat d), Wt W)) =
        Prod.map fromQ id ∘ (fun W : Sym d ↦ (Q.responses (W : Mat d), Wt W)) := by
      funext W; exact Prod.ext (hfromQ_eq (W : Mat d)).symm rfl
    have hcomp_resp : (fun W : Sym d ↦ P.responses (W : Mat d)) =
        fromQ ∘ (fun W : Sym d ↦ Q.responses (W : Mat d)) := by
      funext W; exact (hfromQ_eq (W : Mat d)).symm
    have : IsProbabilityMeasure μ :=
      TauCeti.Probability.isProbabilityMeasure_nonsingularWishartMeasure
        (Matrix.PosDef.one.smul hσ) (by linarith)
    have : IsProbabilityMeasure
        (TauCeti.Probability.nonsingularWishartMeasure ((d - n : ℕ) : ℝ)
          (σ • (1 : Matrix (Fin (d - n)) (Fin (d - n)) ℝ))) :=
      TauCeti.Probability.isProbabilityMeasure_nonsingularWishartMeasure
        (Matrix.PosDef.one.smul hσ) (by linarith)
    rw [hcomp_both, hcomp_resp,
      ← Measure.map_map (hfromQ_m.prodMap measurable_id) (hQ_resp_m.prodMk hWt_m),
      ← Measure.map_map hfromQ_m hQ_resp_m, hprod_q,
      ← Measure.map_prod_map _ _ hfromQ_m measurable_id, Measure.map_id]

/-- Unit-scale specialization of `wishart_posterior_linearlyIndependent` (`W ~ W_d(d, I_d)`). -/
theorem wishart_posterior_unit {d n : ℕ} (hn : n < d)
    (P : AdaptiveQueryProtocol d n) (hP : P.IsLinearlyIndependent) :
    WishartPosteriorDecomposition hn 1 P :=
  wishart_posterior_linearlyIndependent hn zero_lt_one P hP

/-- Normalized-Wishart specialization of `wishart_posterior_linearlyIndependent`:
for `W ~ W_d(d, d⁻¹ I_d)`, the residual `Wtilde` has law `W_{d-n}(d-n, d⁻¹ I_{d-n})`. -/
theorem wishart_posterior_normalized {d n : ℕ} (hn : n < d)
    (P : AdaptiveQueryProtocol d n) (hP : P.IsLinearlyIndependent) :
    WishartPosteriorDecomposition hn (d : ℝ)⁻¹ P := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  exact wishart_posterior_linearlyIndependent hn (inv_pos.mpr hd_pos) P hP

/-- Non-vacuity witness: an orthonormal (hence linearly independent) 1-query protocol in `ℝ²`. -/
theorem exists_adaptiveQueryProtocol_orthonormal_witness :
    ∃ P : AdaptiveQueryProtocol 2 1, P.IsOrthonormal ∧ P.IsLinearlyIndependent := by
  let P : AdaptiveQueryProtocol 2 1 :=
    { query := fun _ _ ↦ Pi.single 0 1
      measurable_query := fun _ ↦ measurable_const }
  have hO : P.IsOrthonormal := by
    rw [AdaptiveQueryProtocol.isOrthonormal_iff]
    intro k _
    refine ⟨by simp [P, dotProduct], fun j ↦ ?_⟩
    have hk : k.1 = 0 := by omega
    have hj : j.1 < 0 := hk ▸ j.2
    exact absurd hj (Nat.not_lt_zero _)
  exact ⟨P, hO, hO.isLinearlyIndependent⟩

/-- Counterexample showing that linear independence cannot be omitted in
`\label{prop:wishart_posterior}`: for `d = 2, n = 1` and the constant zero query `v₁ = 0`, no
transcript-dependent `(V, Y₁, Y₂)` and residual `Wt` can satisfy `V W Vᵀ = posteriorBlockMatrix`
a.e. under `W ~ W_2(2, I_2)`. -/
theorem wishart_posterior_zero_query_counterexample :
    ∃ P : AdaptiveQueryProtocol 2 1,
      ¬ ∃ (V : (Fin 1 → Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
          (Y₁ : (Fin 1 → Fin 2 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ)
          (Y₂ : (Fin 1 → Fin 2 → ℝ) → Matrix (Fin (2 - 1)) (Fin 1) ℝ)
          (Wt : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) →
            selfAdjoint.submodule ℝ (Matrix (Fin (2 - 1)) (Fin (2 - 1)) ℝ)),
        (∀ t, V t * (V t)ᵀ = 1) ∧
        (∀ᵐ (W : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ))
          ∂(TauCeti.Probability.nonsingularWishartMeasure (2 : ℝ)
            (1 : Matrix (Fin 2) (Fin 2) ℝ)),
          Matrix.symmetricCongruenceLinearMap (V (P.responses (W : Matrix (Fin 2) (Fin 2) ℝ))) W =
            posteriorBlockMatrix (by omega : 1 < 2)
              (Y₁ (P.responses (W : Matrix (Fin 2) (Fin 2) ℝ)))
              (Y₂ (P.responses (W : Matrix (Fin 2) (Fin 2) ℝ))) (Wt W)) := by
  let P : AdaptiveQueryProtocol 2 1 :=
    { query := fun _ _ ↦ 0
      measurable_query := fun _ ↦ measurable_const }
  refine ⟨P, ?_⟩
  rintro ⟨V, Y₁, Y₂, Wt, hV_orth, hae⟩
  set μ := TauCeti.Probability.nonsingularWishartMeasure (2 : ℝ) (1 : Mat 2)
  have hP_zero : ∀ W : Mat 2, P.responses W = 0 := fun W ↦ by
    funext k; fin_cases k
    rw [P.responses_apply]
    exact Matrix.mulVec_zero W
  set V₀ := V 0
  set c : ℝ := (Y₁ 0 * (Y₁ 0)ᵀ) 0 0
  have hdet : V₀.det ≠ 0 := by
    have h1 := congrArg Matrix.det (hV_orth 0)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  have hcong : μ.map (Matrix.symmetricCongruenceLinearMap V₀) = μ := by
    have h :=
      TauCeti.Probability.map_symmetricCongruenceLinearMap_nonsingularWishartMeasure_of_det_ne_zero
        (2 : ℝ) (1 : Mat 2) hdet
    simpa [μ, V₀, Matrix.mul_one, hV_orth 0] using h
  have hdiag :
      μ.map (fun W : Sym 2 ↦ (W : Mat 2) 0 0) = TauCeti.Probability.chiSquaredMeasure 2 := by
    have h := TauCeti.Probability.map_coe_apply_nonsingularWishartMeasure
      (S := (1 : Mat 2)) Matrix.PosDef.one (by norm_num : ((2 : ℕ) : ℝ) - 1 < 2) (0 : Fin 2)
    have h1 : (fun x : ℝ ↦ (1 : Mat 2) 0 0 * x) = id := funext fun x ↦ by simp
    simpa [μ, h1, Measure.map_id] using h
  have hcoord : μ.map (fun W : Sym 2 ↦
      (Matrix.symmetricCongruenceLinearMap V₀ W : Mat 2) 0 0) =
      TauCeti.Probability.chiSquaredMeasure 2 := by
    have hm1 : Measurable (fun W : Sym 2 ↦ (W : Mat 2) 0 0) :=
      (Matrix.measurable_apply (i := 0) (j := 0)).comp measurable_subtype_coe
    have hm2 : Measurable (Matrix.symmetricCongruenceLinearMap V₀) :=
      (Matrix.symmetricCongruenceLinearMap V₀).continuous_of_finiteDimensional.measurable
    calc μ.map (fun W : Sym 2 ↦ (Matrix.symmetricCongruenceLinearMap V₀ W : Mat 2) 0 0)
        = (μ.map (Matrix.symmetricCongruenceLinearMap V₀)).map (fun W : Sym 2 ↦ (W : Mat 2) 0 0) :=
          (Measure.map_map hm1 hm2).symm
      _ = μ.map (fun W : Sym 2 ↦ (W : Mat 2) 0 0) := by rw [hcong]
      _ = TauCeti.Probability.chiSquaredMeasure 2 := hdiag
  have hae_c : ∀ᵐ W ∂μ, (Matrix.symmetricCongruenceLinearMap V₀ W : Mat 2) 0 0 = c := by
    refine hae.mono fun W hW ↦ ?_
    have h00 := congrFun (congrFun (congrArg Subtype.val hW) 0) 0
    rw [hP_zero (W : Mat 2), coe_posteriorBlockMatrix] at h00
    have hfs0 : finSumFinEquiv.symm (0 : Fin (1 + (2 - 1))) = Sum.inl 0 := by
      apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; rfl
    simpa [V₀, c, Matrix.reindex_apply, Matrix.submatrix_apply, hfs0] using h00
  have hprob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_nonsingularWishartMeasure Matrix.PosDef.one
      (by norm_num)
  have hm : Measurable (fun W : Sym 2 ↦ (Matrix.symmetricCongruenceLinearMap V₀ W : Mat 2) 0 0) :=
    ((Matrix.measurable_apply (i := 0) (j := 0)).comp measurable_subtype_coe).comp
      (Matrix.symmetricCongruenceLinearMap V₀).continuous_of_finiteDimensional.measurable
  have h1 : TauCeti.Probability.chiSquaredMeasure 2 {c} = 1 := by
    rw [← hcoord, Measure.map_apply hm (measurableSet_singleton c)]
    have hcompl : μ ({W | (Matrix.symmetricCongruenceLinearMap V₀ W : Mat 2) 0 0 = c}ᶜ) = 0 :=
      ae_iff.mp hae_c
    have hpre : (fun W : Sym 2 ↦ (Matrix.symmetricCongruenceLinearMap V₀ W : Mat 2) 0 0) ⁻¹' {c} =
        {W | (Matrix.symmetricCongruenceLinearMap V₀ W : Mat 2) 0 0 = c} := rfl
    rw [hpre]
    have hadd := measure_add_measure_compl
      (s := {W : Sym 2 | (Matrix.symmetricCongruenceLinearMap V₀ W : Mat 2) 0 0 = c})
      (μ := μ) (measurableSet_eq_fun hm measurable_const)
    rw [hcompl, add_zero, measure_univ] at hadd
    exact hadd
  have h0 : TauCeti.Probability.chiSquaredMeasure 2 {c} = 0 :=
    TauCeti.Probability.chiSquaredMeasure_singleton (by norm_num : (0 : ℝ) < 2) c
  exact one_ne_zero (h1.symm.trans h0)

end PosteriorTheorems

end Papers.arxiv_2506_22701
