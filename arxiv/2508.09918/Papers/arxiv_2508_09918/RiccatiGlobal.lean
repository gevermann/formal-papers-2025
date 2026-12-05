module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Huerta, Pablo Monzón,
   "Detectability via observability in a nonuniform framework: dual relationship with
   controllability and stabilizability", arXiv:2508.09918v1, https://arxiv.org/abs/2508.09918.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_09918.RiccatiFiniteHorizon
public import Papers.arxiv_2508_09918.RiccatiIkeda

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Global Infinite-Horizon Positive-Semidefinite Riccati Solution

Monotone convergence `S_{\mathcal{L}}(t) = \lim_{T \to +\infty} \Pi(t, T)` of the finite-horizon
differential Riccati family under forward controllability, symmetry, positive semidefiniteness,
Ikeda two-sided Loewner bounds on `S_{\mathcal{L}}(t)`, and the global Carathéodory Riccati
solution theorem on `ℝ`.

## Main declarations

- `globalPosSemidefRiccati`, `globalPosSemidefRiccati_def`, `tendsto_finiteHorizonRiccati`
- `transpose_globalPosSemidefRiccati`, `posSemidef_globalPosSemidefRiccati`
- `globalPosSemidefRiccati_upper_bound`, `globalPosSemidefRiccati_lower_bound`
- `isRiccatiSolution_globalPosSemidefRiccati`

## Source correspondence

Establishes the global infinite-horizon Carathéodory solution `S_{\mathcal{L}}(t) =
\lim_{T \to +\infty} \Pi(t, T)` and two-sided Loewner bounds for the differential Riccati
equation (6.1) in Section 6.1 of Huerta & Monzón (`arXiv:2508.09918v1`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2508_09918

open Filter MeasureTheory Set intervalIntegral
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator NNReal Topology

/-! ### Global Infinite-Horizon Positive-Semidefinite Riccati Solution -/

section GlobalRiccati

/-- Global infinite-horizon positive-semidefinite Carathéodory Riccati solution
`S_ℒ(t) = lim_{T → +∞} Π(t, T)`. -/
@[expose]
noncomputable def globalPosSemidefRiccati {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (ℒ t : ℝ) : Matrix ι ι ℝ :=
  limUnder atTop (fun T : ℝ ↦ finiteHorizonRiccati A B ℒ T t)

/-- Definitional unfolding of `globalPosSemidefRiccati`. -/
theorem globalPosSemidefRiccati_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (ℒ t : ℝ) :
    globalPosSemidefRiccati A B ℒ t =
      limUnder atTop (fun T : ℝ ↦ finiteHorizonRiccati A B ℒ T t) :=
  rfl

private lemma continuous_riccatiRHS {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (ℒ s : ℝ) :
    Continuous (riccatiRHS A B ℒ s) := by
  have h1 : Continuous (fun P : Matrix ι ι ℝ ↦ (A s + ℒ • 1)ᵀ * P) :=
    continuous_const.mul continuous_id
  have h2 : Continuous (fun P : Matrix ι ι ℝ ↦ P * (A s + ℒ • 1)) :=
    continuous_id.mul continuous_const
  have h3 : Continuous (fun P : Matrix ι ι ℝ ↦ P * B s * (B s)ᵀ * P) := by
    have h : (fun P : Matrix ι ι ℝ ↦ P * B s * (B s)ᵀ * P) =
        fun P ↦ P * (B s * (B s)ᵀ * P) := by
      funext P; simp only [Matrix.mul_assoc]
    rw [h]
    exact continuous_id.mul (continuous_const.mul continuous_id)
  have hrhs : riccatiRHS A B ℒ s =
      fun P ↦ -((A s + ℒ • 1)ᵀ * P + P * (A s + ℒ • 1) - P * B s * (B s)ᵀ * P + 1) := by
    funext P; exact riccatiRHS_apply A B ℒ s P
  rw [hrhs]
  exact (((h1.add h2).sub h3).add continuous_const).neg

private lemma continuous_inner_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) :
    Continuous (fun M : Matrix ι ι ℝ ↦ inner ℝ x (M.toEuclideanLin x)) := by
  have h : (fun M : Matrix ι ι ℝ ↦ inner ℝ x (M.toEuclideanLin x)) =
      fun M ↦ inner ℝ x ((EuclideanSpace.equiv ι ℝ).symm (M *ᵥ x.ofLp)) := rfl
  rw [h]
  exact continuous_const.inner ((mulVecBilin (ι := ι) (κ := ι)).continuous.comp
    (continuous_id.prodMk continuous_const))

/-- Monotone convergence of finite-horizon Riccati matrices `Π(t, T) → S_ℒ(t)` as `T → +∞`
whenever `(A + ℒ I, B)` is controllable on some forward window `[t, t + σ]`. -/
theorem tendsto_finiteHorizonRiccati {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    (ℒ t : ℝ)
    (hW_ex : ∃ σ > 0, (ctrlGramian (fun r ↦ A r + ℒ • 1) B t (t + σ)).PosDef) :
    Tendsto (fun T : ℝ ↦ finiteHorizonRiccati A B ℒ T t) atTop
      (𝓝 (globalPosSemidefRiccati A B ℒ t)) := by
  by_cases hne : Nonempty ι
  · let : Nonempty ι := hne
    obtain ⟨σ, hσ, hW⟩ := hW_ex
    set E := ikedaUpperMat A B ℒ t σ
    have hupper : ∀ T : ℝ, t + σ ≤ T → finiteHorizonRiccati A B ℒ T t ≤ E := by
      intro T hT
      have htT : t ≤ T := by linarith
      have hsol := (isRiccatiSolutionOn_finiteHorizonRiccati hA hB ℒ t T htT).mono
        hA hB (le_add_of_nonneg_right hσ.le) (Icc_subset_Icc_right hT)
      have hsym : ∀ r ∈ Icc t (t + σ),
          (finiteHorizonRiccati A B ℒ T r)ᵀ = finiteHorizonRiccati A B ℒ T r :=
        fun r hr ↦ transpose_finiteHorizonRiccati hA hB ℒ T r (hr.2.trans hT)
      exact ikeda_riccati_upper_bound hA hB hsol hsym hσ hW
    let q : EuclideanSpace ℝ ι → ℝ → ℝ :=
      fun v T ↦ inner ℝ v ((finiteHorizonRiccati A B ℒ T t).toEuclideanLin v)
    have hq_tendsto : ∀ v : EuclideanSpace ℝ ι,
        ∃ l : ℝ, Tendsto (q v) atTop (𝓝 l) := by
      intro v
      let Sset : Set ℝ := q v '' Ici (t + σ)
      have hne_set : Sset.Nonempty := ⟨q v (t + σ), t + σ, le_rfl, rfl⟩
      have hbdd_set : BddAbove Sset := by
        refine ⟨inner ℝ v (E.toEuclideanLin v), ?_⟩
        rintro _ ⟨T, hT, rfl⟩
        have hT' : t + σ ≤ T := mem_Ici.mp hT
        have htT : t ≤ T := by linarith
        exact (loewner_le_iff_inner_toEuclideanLin
          (transpose_finiteHorizonRiccati hA hB ℒ T t htT)
          (transpose_ikedaUpperMat hW.isHermitian)).mp (hupper T hT') v
      refine ⟨sSup Sset, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
      obtain ⟨_, ⟨T₀, hT₀, rfl⟩, hlt⟩ :=
        exists_lt_of_lt_csSup hne_set (sub_lt_self (sSup Sset) hε)
      have hT₀' : t + σ ≤ T₀ := mem_Ici.mp hT₀
      refine ⟨T₀, fun T hT ↦ ?_⟩
      have hT_ge : t + σ ≤ T := hT₀'.trans hT
      have hle_sup : q v T ≤ sSup Sset := le_csSup hbdd_set ⟨T, hT_ge, rfl⟩
      have hmono_q : q v T₀ ≤ q v T :=
        (loewner_le_iff_inner_toEuclideanLin
          (transpose_finiteHorizonRiccati hA hB ℒ T₀ t (by linarith))
          (transpose_finiteHorizonRiccati hA hB ℒ T t (by linarith))).mp
          (finiteHorizonRiccati_mono hA hB ℒ t T₀ T (by linarith) hT) v
      exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    choose l hl using hq_tendsto
    let e : ι → EuclideanSpace ℝ ι := fun i ↦ (EuclideanSpace.equiv ι ℝ).symm (Pi.single i (1 : ℝ))
    let S_lim : Matrix ι ι ℝ :=
      Matrix.of fun i j ↦ (1 / 2 : ℝ) * (l (e i + e j) - l (e i) - l (e j))
    have hS_pi : Tendsto (fun T : ℝ ↦ (fun i j ↦ finiteHorizonRiccati A B ℒ T t i j))
        atTop (𝓝 (fun i j ↦ S_lim i j)) := by
      rw [tendsto_pi_nhds]
      intro i
      rw [tendsto_pi_nhds]
      intro j
      have hpol : ∀ᶠ T in atTop,
          finiteHorizonRiccati A B ℒ T t i j =
            (1 / 2 : ℝ) * (q (e i + e j) T - q (e i) T - q (e j) T) := by
        refine eventually_atTop.mpr ⟨t, fun T hT ↦ ?_⟩
        set M := finiteHorizonRiccati A B ℒ T t
        have hM_sym : Mᵀ = M := transpose_finiteHorizonRiccati hA hB ℒ T t hT
        have hij : M i j = inner ℝ (e i) (M.toEuclideanLin (e j)) := by
          rw [inner_toEuclideanLin_dotProduct]
          simp [e]
        have hsym_inner : inner ℝ (e j) (M.toEuclideanLin (e i)) =
            inner ℝ (e i) (M.toEuclideanLin (e j)) := by
          rw [real_inner_comm, inner_toEuclideanLin_transpose_left, hM_sym]
        have hexp : q (e i + e j) T =
            q (e i) T + 2 * inner ℝ (e i) (M.toEuclideanLin (e j)) + q (e j) T := by
          simp only [q, map_add, inner_add_left, inner_add_right]
          linarith
        rw [hij, hexp]
        ring
      have hlim_ij : Tendsto
          (fun T ↦ (1 / 2 : ℝ) * (q (e i + e j) T - q (e i) T - q (e j) T))
          atTop (𝓝 (S_lim i j)) :=
        (((hl (e i + e j)).sub (hl (e i))).sub (hl (e j))).const_mul (1 / 2 : ℝ)
      exact hlim_ij.congr' (hpol.mono fun _ h ↦ h.symm)
    let L_of : (ι → ι → ℝ) →ₗ[ℝ] Matrix ι ι ℝ :=
      { toFun := Matrix.of
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hS_tendsto : Tendsto (fun T : ℝ ↦ finiteHorizonRiccati A B ℒ T t) atTop (𝓝 S_lim) :=
      ((LinearMap.continuous_of_finiteDimensional L_of).tendsto (fun i j ↦ S_lim i j)).comp hS_pi
    rw [globalPosSemidefRiccati_def, hS_tendsto.limUnder_eq]
    exact hS_tendsto
  · rw [not_nonempty_iff] at hne
    have h0 : (fun T : ℝ ↦ finiteHorizonRiccati A B ℒ T t) = fun _ ↦ 0 := by
      funext T; exact Subsingleton.elim _ _
    rw [globalPosSemidefRiccati_def, h0, tendsto_const_nhds.limUnder_eq]
    exact tendsto_const_nhds

/-- Symmetry of `globalPosSemidefRiccati`: `(S_ℒ(t))ᵀ = S_ℒ(t)`. -/
@[simp, grind =]
theorem transpose_globalPosSemidefRiccati {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    (ℒ t : ℝ)
    (hW_ex : ∃ σ > 0, (ctrlGramian (fun r ↦ A r + ℒ • 1) B t (t + σ)).PosDef) :
    (globalPosSemidefRiccati A B ℒ t)ᵀ = globalPosSemidefRiccati A B ℒ t := by
  have htend := tendsto_finiteHorizonRiccati hA hB ℒ t hW_ex
  let L_trans : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ :=
    { toFun := Matrix.transpose
      map_add' := Matrix.transpose_add
      map_smul' := fun c M ↦ Matrix.transpose_smul c M }
  have htendT : Tendsto (fun T : ℝ ↦ (finiteHorizonRiccati A B ℒ T t)ᵀ) atTop
      (𝓝 (globalPosSemidefRiccati A B ℒ t)ᵀ) :=
    ((LinearMap.continuous_of_finiteDimensional L_trans).tendsto _).comp htend
  have hev : (fun T : ℝ ↦ (finiteHorizonRiccati A B ℒ T t)ᵀ) =ᶠ[atTop]
      fun T : ℝ ↦ finiteHorizonRiccati A B ℒ T t :=
    eventually_atTop.mpr ⟨t, fun T hT ↦ transpose_finiteHorizonRiccati hA hB ℒ T t hT⟩
  exact tendsto_nhds_unique (htendT.congr' hev) htend

/-- Positive semidefiniteness of `globalPosSemidefRiccati A B ℒ t`. -/
theorem posSemidef_globalPosSemidefRiccati {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    (ℒ t : ℝ)
    (hW_ex : ∃ σ > 0, (ctrlGramian (fun r ↦ A r + ℒ • 1) B t (t + σ)).PosDef) :
    (globalPosSemidefRiccati A B ℒ t).PosSemidef := by
  rw [posSemidef_iff_inner_toEuclideanLin]
  refine ⟨transpose_globalPosSemidefRiccati hA hB ℒ t hW_ex, fun x ↦ ?_⟩
  have htend := tendsto_finiteHorizonRiccati hA hB ℒ t hW_ex
  have htend_q := ((continuous_inner_toEuclideanLin x).tendsto _).comp htend
  have hev : ∀ᶠ T in atTop, 0 ≤ inner ℝ x ((finiteHorizonRiccati A B ℒ T t).toEuclideanLin x) :=
    eventually_atTop.mpr ⟨t, fun T hT ↦
      inner_nonneg_of_posSemidef (posSemidef_finiteHorizonRiccati hA hB ℒ T t hT) x⟩
  exact ge_of_tendsto htend_q hev

/-- Ikeda upper Loewner bound for `globalPosSemidefRiccati`:
`globalPosSemidefRiccati A B ℒ t ≤ ikedaUpperMat A B ℒ t σ`. -/
theorem globalPosSemidefRiccati_upper_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    (ℒ t σ : ℝ) (hσ : 0 < σ)
    (hW : (ctrlGramian (fun r ↦ A r + ℒ • 1) B t (t + σ)).PosDef) :
    globalPosSemidefRiccati A B ℒ t ≤ ikedaUpperMat A B ℒ t σ := by
  have hE_sym : (ikedaUpperMat A B ℒ t σ)ᵀ = ikedaUpperMat A B ℒ t σ :=
    transpose_ikedaUpperMat hW.isHermitian
  rw [loewner_le_iff_inner_toEuclideanLin
    (transpose_globalPosSemidefRiccati hA hB ℒ t ⟨σ, hσ, hW⟩) hE_sym]
  intro x
  have htend := tendsto_finiteHorizonRiccati hA hB ℒ t ⟨σ, hσ, hW⟩
  have htend_q := ((continuous_inner_toEuclideanLin x).tendsto _).comp htend
  have hev : ∀ᶠ T in atTop,
      inner ℝ x ((finiteHorizonRiccati A B ℒ T t).toEuclideanLin x) ≤
        inner ℝ x ((ikedaUpperMat A B ℒ t σ).toEuclideanLin x) := by
    refine eventually_atTop.mpr ⟨t + σ, fun T hT ↦ ?_⟩
    have htT : t ≤ T := by linarith
    have hsol := (isRiccatiSolutionOn_finiteHorizonRiccati hA hB ℒ t T htT).mono
      hA hB (le_add_of_nonneg_right hσ.le) (Icc_subset_Icc_right hT)
    have hle := ikeda_riccati_upper_bound hA hB hsol
      (fun r hr ↦ transpose_finiteHorizonRiccati hA hB ℒ T r (hr.2.trans hT)) hσ hW
    exact (loewner_le_iff_inner_toEuclideanLin
      (transpose_finiteHorizonRiccati hA hB ℒ T t htT) hE_sym).mp hle x
  exact le_of_tendsto htend_q hev

/-- Ikeda lower Loewner bound for `globalPosSemidefRiccati`:
`(ikedaLowerScalar A B ℒ t σ)⁻¹ • 1 ≤ globalPosSemidefRiccati A B ℒ t`. -/
theorem globalPosSemidefRiccati_lower_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    (ℒ t σ : ℝ) (hσ : 0 < σ)
    (hW : (ctrlGramian (fun r ↦ A r + ℒ • 1) B t (t + σ)).PosDef) :
    (ikedaLowerScalar A B ℒ t σ)⁻¹ • (1 : Matrix ι ι ℝ) ≤ globalPosSemidefRiccati A B ℒ t := by
  have hL_sym : ((ikedaLowerScalar A B ℒ t σ)⁻¹ • (1 : Matrix ι ι ℝ))ᵀ =
      (ikedaLowerScalar A B ℒ t σ)⁻¹ • (1 : Matrix ι ι ℝ) := by
    rw [Matrix.transpose_smul, Matrix.transpose_one]
  rw [loewner_le_iff_inner_toEuclideanLin hL_sym
    (transpose_globalPosSemidefRiccati hA hB ℒ t ⟨σ, hσ, hW⟩)]
  intro x
  have htend := tendsto_finiteHorizonRiccati hA hB ℒ t ⟨σ, hσ, hW⟩
  have htend_q := ((continuous_inner_toEuclideanLin x).tendsto _).comp htend
  have hev : ∀ᶠ T in atTop,
      inner ℝ x (((ikedaLowerScalar A B ℒ t σ)⁻¹ • (1 : Matrix ι ι ℝ)).toEuclideanLin x) ≤
        inner ℝ x ((finiteHorizonRiccati A B ℒ T t).toEuclideanLin x) := by
    refine eventually_atTop.mpr ⟨t + σ, fun T hT ↦ ?_⟩
    have htT : t ≤ T := by linarith
    have hsol := (isRiccatiSolutionOn_finiteHorizonRiccati hA hB ℒ t T htT).mono
      hA hB (le_add_of_nonneg_right hσ.le) (Icc_subset_Icc_right hT)
    have hle := ikeda_riccati_lower_bound hA hB hsol
      (fun r hr ↦ transpose_finiteHorizonRiccati hA hB ℒ T r (hr.2.trans hT))
      (posSemidef_finiteHorizonRiccati hA hB ℒ T (t + σ) hT) hσ
    exact (loewner_le_iff_inner_toEuclideanLin hL_sym
      (transpose_finiteHorizonRiccati hA hB ℒ T t htT)).mp hle x
  exact ge_of_tendsto htend_q hev

/-- **Global infinite-horizon Riccati solution theorem**: if `(A + ℒ I, B)` is controllable on some
forward interval `[t, t + σ]` at every `t ∈ ℝ`, then `globalPosSemidefRiccati A B ℒ` is a global
Carathéodory solution of the differential Riccati equation on `ℝ`. -/
theorem isRiccatiSolution_globalPosSemidefRiccati {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    (ℒ : ℝ)
    (hW : ∀ t : ℝ, ∃ σ > 0, (ctrlGramian (fun r ↦ A r + ℒ • 1) B t (t + σ)).PosDef) :
    IsRiccatiSolution A B ℒ (globalPosSemidefRiccati A B ℒ) := by
  intro a b hab
  by_cases hne : Nonempty ι
  · let : Nonempty ι := hne
    set S := globalPosSemidefRiccati A B ℒ
    obtain ⟨σb, hσb, hWb⟩ := hW b
    set T₀ : ℝ := b + σb
    set Eb := ikedaUpperMat A B ℒ b σb
    let Aℒ : ℝ → Matrix ι ι ℝ := fun s ↦ A s + ℒ • 1
    have hAℒ : IsLocallyBoundedMeasurable Aℒ := hA.add (isLocallyBoundedMeasurable_const _)
    obtain ⟨MΦ₀, hMΦ₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuous_transitionMatrix_right hAℒ b).continuousOn
    set MΦ : ℝ := max MΦ₀ 0
    obtain ⟨KA₀, hKA₀⟩ := hAℒ.exists_bound_Icc a b hab
    obtain ⟨KB₀, hKB₀⟩ := hB.exists_bound_Icc a b hab
    set KA : ℝ := max KA₀ 0
    set KB : ℝ := max KB₀ 0
    have hKA : ∀ᵐ s ∂volume.restrict (Icc a b), ‖Aℒ s‖ ≤ KA := by
      filter_upwards [hKA₀] with s hs; exact hs.trans (le_max_left _ _)
    have hKB : ∀ᵐ s ∂volume.restrict (Icc a b), ‖B s‖ ≤ KB := by
      filter_upwards [hKB₀] with s hs; exact hs.trans (le_max_left _ _)
    set CY : ℝ := (b - a) * Real.exp (2 * KA * (b - a))
    set MS : ℝ := MΦ ^ 2 * ‖Eb‖ + CY
    have hMS_nn : 0 ≤ MS := by
      have h1 : 0 ≤ CY := mul_nonneg (sub_nonneg.mpr hab) (Real.exp_nonneg _)
      positivity
    have hEb_sym : Ebᵀ = Eb := transpose_ikedaUpperMat hWb.isHermitian
    have hnorm_bound : ∀ T : ℝ, T₀ ≤ T → ∀ s ∈ Icc a b,
        ‖finiteHorizonRiccati A B ℒ T s‖ ≤ MS := by
      intro T hT s hs
      have hsT : s ≤ T := by linarith [hs.2]
      have hbT : b ≤ T := by linarith
      have hS_psd := posSemidef_finiteHorizonRiccati hA hB ℒ T s hsT
      rw [hS_psd.l2_opNorm_eq_eigenvalues₀_zero]
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
      let idx := e ⟨0, Fintype.card_pos⟩
      let v : EuclideanSpace ℝ ι := hS_psd.isHermitian.eigenvectorBasis idx
      have hv : ‖v‖ = 1 := hS_psd.isHermitian.eigenvectorBasis.norm_eq_one idx
      have heig : (finiteHorizonRiccati A B ℒ T s).toEuclideanLin v =
          (hS_psd.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) • v := by
        have h0 : hS_psd.isHermitian.eigenvalues idx =
            hS_psd.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
          simp [Matrix.IsHermitian.eigenvalues, idx, e]
        rw [← h0]
        apply WithLp.ofLp_injective 2
        simpa only [Matrix.toLpLin_apply, WithLp.ofLp_smul, v] using
          hS_psd.isHermitian.mulVec_eigenvectorBasis idx
      have hinner_v : inner ℝ v ((finiteHorizonRiccati A B ℒ T s).toEuclideanLin v) =
          hS_psd.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
        rw [heig, real_inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one]
      have hsol_sb := (isRiccatiSolutionOn_finiteHorizonRiccati hA hB ℒ s T hsT).mono
        hA hB hs.2 (Icc_subset_Icc_right hbT)
      have hle_sb := inner_toEuclideanLin_le_of_isRiccatiSolutionOn hs.2 hA hB hsol_sb
        (fun r hr ↦ transpose_finiteHorizonRiccati hA hB ℒ T r (hr.2.trans hbT))
        (left_mem_Icc.mpr hs.2) v
      have hsol_b := (isRiccatiSolutionOn_finiteHorizonRiccati hA hB ℒ b T hbT).mono
        hA hB (le_add_of_nonneg_right hσb.le) (Icc_subset_Icc_right hT)
      have hPb_le : finiteHorizonRiccati A B ℒ T b ≤ Eb :=
        ikeda_riccati_upper_bound hA hB hsol_b
          (fun r hr ↦ transpose_finiteHorizonRiccati hA hB ℒ T r (hr.2.trans hT)) hσb hWb
      set w : EuclideanSpace ℝ ι :=
        (EuclideanSpace.equiv ι ℝ).symm (transitionMatrix Aℒ b s *ᵥ v.ofLp)
      have hw_norm : ‖w‖ ≤ MΦ := by
        calc ‖w‖ ≤ ‖transitionMatrix Aℒ b s‖ * ‖v‖ := Matrix.l2_opNorm_mulVec _ v
          _ ≤ MΦ * 1 := mul_le_mul ((hMΦ₀ s hs).trans (le_max_left _ _)) hv.le
              (norm_nonneg v) (le_max_right _ _)
          _ = MΦ := mul_one _
      have hterm1 : inner ℝ w ((finiteHorizonRiccati A B ℒ T b).toEuclideanLin w) ≤
          MΦ ^ 2 * ‖Eb‖ := by
        have h1 : inner ℝ w ((finiteHorizonRiccati A B ℒ T b).toEuclideanLin w) ≤
            inner ℝ w (Eb.toEuclideanLin w) :=
          (loewner_le_iff_inner_toEuclideanLin
            (transpose_finiteHorizonRiccati hA hB ℒ T b hbT) hEb_sym).mp hPb_le w
        calc inner ℝ w ((finiteHorizonRiccati A B ℒ T b).toEuclideanLin w)
            ≤ inner ℝ w (Eb.toEuclideanLin w) := h1
          _ ≤ ‖w‖ * ‖Eb.toEuclideanLin w‖ := real_inner_le_norm _ _
          _ ≤ ‖w‖ * (‖Eb‖ * ‖w‖) :=
              mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec Eb w) (norm_nonneg w)
          _ ≤ MΦ * (‖Eb‖ * MΦ) := by gcongr
          _ = MΦ ^ 2 * ‖Eb‖ := by ring
      have hterm2 : inner ℝ v ((stateEnergyGramian A ℒ s b).toEuclideanLin v) ≤ CY := by
        have hY := norm_stateEnergyGramian_le_of_bound hA ℒ (le_max_right _ _) hKA s hs
        calc inner ℝ v ((stateEnergyGramian A ℒ s b).toEuclideanLin v)
            ≤ ‖v‖ * ‖(stateEnergyGramian A ℒ s b).toEuclideanLin v‖ := real_inner_le_norm _ _
          _ ≤ ‖v‖ * (‖stateEnergyGramian A ℒ s b‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec _ v) (norm_nonneg v)
          _ = ‖stateEnergyGramian A ℒ s b‖ := by rw [hv]; ring
          _ ≤ CY := hY
      change hS_psd.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ MΦ ^ 2 * ‖Eb‖ + CY
      linarith
    set Brhs : ℝ :=
      2 * KA * ((Fintype.card ι : ℝ) * MS) + ((Fintype.card ι : ℝ) * MS) ^ 2 * KB ^ 2 + 1
    have hS_meas : AEStronglyMeasurable S (volume.restrict (Icc a b)) := by
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun n : ℕ ↦ fun s : ℝ ↦ finiteHorizonRiccati A B ℒ (T₀ + n) s) ?_ ?_
      · intro n
        have hn : a ≤ T₀ + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
        exact ((isRiccatiSolutionOn_finiteHorizonRiccati hA hB ℒ a (T₀ + n) hn).1.mono
          (Icc_subset_Icc_right (by linarith [Nat.cast_nonneg (α := ℝ) n]))).aestronglyMeasurable
          measurableSet_Icc
      · refine ae_restrict_of_forall_mem measurableSet_Icc fun s _ ↦ ?_
        exact (tendsto_finiteHorizonRiccati hA hB ℒ s (hW s)).comp
          (tendsto_atTop_add_const_left atTop T₀ tendsto_natCast_atTop_atTop)
    have hS_bound : ∀ s ∈ Icc a b, ‖S s‖ ≤ MS := by
      intro s hs
      exact le_of_tendsto (tendsto_finiteHorizonRiccati hA hB ℒ s (hW s)).norm
        (eventually_atTop.mpr ⟨T₀, fun T hT ↦ hnorm_bound T hT s hs⟩)
    let S_ind : ℝ → Matrix ι ι ℝ := indicator (Icc a b) S
    have hS_ind_loc : IsLocallyBoundedMeasurable S_ind := by
      refine ⟨(aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr hS_meas, fun c d _ ↦
        ⟨MS, Eventually.of_forall fun s ↦ ?_⟩⟩
      by_cases hs : s ∈ Icc a b
      · simp only [S_ind, indicator_of_mem hs]; exact hS_bound s hs
      · simp only [S_ind, indicator_of_notMem hs, norm_zero]; exact hMS_nn
    have hrhs_int : IntegrableOn (fun s ↦ riccatiRHS A B ℒ s (S s)) (Icc a b) := by
      refine ((isLocallyBoundedMeasurable_riccatiRHS hA hB hS_ind_loc ℒ).integrableOn_Icc
        a b).congr_fun (fun s hs ↦ ?_) measurableSet_Icc
      simp only [S_ind, indicator_of_mem hs]
    have hint_eq : ∀ t ∈ Icc a b,
        S t = S b - ∫ s in t..b, riccatiRHS A B ℒ s (S s) := by
      intro t ht
      have hsub_tb : uIoc t b ⊆ Icc a b := by
        rw [uIoc_of_le ht.2]
        exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht.1)
      have htend_int : Tendsto
          (fun T : ℝ ↦ ∫ s in t..b, riccatiRHS A B ℒ s (finiteHorizonRiccati A B ℒ T s))
          atTop (𝓝 (∫ s in t..b, riccatiRHS A B ℒ s (S s))) := by
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (fun _ : ℝ ↦ Brhs) ?_ ?_ intervalIntegrable_const ?_
        · refine eventually_atTop.mpr ⟨T₀, fun T hT ↦ ?_⟩
          have haT : a ≤ T := by linarith
          obtain ⟨ST_ext, hST_ext, hST_eq⟩ := integrableOn_Icc_of_continuousOn haT
            (isRiccatiSolutionOn_finiteHorizonRiccati hA hB ℒ a T haT).1
          have hsub_aT : Icc a b ⊆ Icc a T := Icc_subset_Icc_right (by linarith)
          have haesm := ((isLocallyBoundedMeasurable_riccatiRHS hA hB hST_ext ℒ).integrableOn_Icc
            a b |>.congr_fun (fun s hs ↦ by rw [← hST_eq (hsub_aT hs)])
            measurableSet_Icc).aestronglyMeasurable
          exact haesm.mono_measure (Measure.restrict_mono hsub_tb le_rfl)
        · refine eventually_atTop.mpr ⟨T₀, fun T hT ↦ ?_⟩
          filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hKA.and hKB)] with s hs hs_tb
          have hs_ab : s ∈ Icc a b := hsub_tb hs_tb
          obtain ⟨hsA, hsB⟩ := hs hs_ab
          have hclamp : clampMatrix MS (finiteHorizonRiccati A B ℒ T s) =
              finiteHorizonRiccati A B ℒ T s :=
            clampMatrix_eq_self (hnorm_bound T hT s hs_ab)
          rw [← hclamp]
          exact norm_riccatiRHS_clampMatrix_le hMS_nn (le_max_right _ _) (le_max_right _ _)
            hsA hsB (finiteHorizonRiccati A B ℒ T s)
        · refine Eventually.of_forall fun s _ ↦ ?_
          exact (continuous_riccatiRHS A B ℒ s).tendsto _ |>.comp
            (tendsto_finiteHorizonRiccati hA hB ℒ s (hW s))
      have htend_rhs : Tendsto
          (fun T : ℝ ↦ finiteHorizonRiccati A B ℒ T b -
            ∫ s in t..b, riccatiRHS A B ℒ s (finiteHorizonRiccati A B ℒ T s))
          atTop (𝓝 (S b - ∫ s in t..b, riccatiRHS A B ℒ s (S s))) :=
        (tendsto_finiteHorizonRiccati hA hB ℒ b (hW b)).sub htend_int
      have hev_eq : (fun T : ℝ ↦ finiteHorizonRiccati A B ℒ T t) =ᶠ[atTop]
          fun T : ℝ ↦ finiteHorizonRiccati A B ℒ T b -
            ∫ s in t..b, riccatiRHS A B ℒ s (finiteHorizonRiccati A B ℒ T s) := by
        refine eventually_atTop.mpr ⟨T₀, fun T hT ↦ ?_⟩
        have haT : a ≤ T := by linarith
        have hsol := (isRiccatiSolutionOn_finiteHorizonRiccati hA hB ℒ a T haT).mono
          hA hB hab (Icc_subset_Icc_right (by linarith))
        exact hsol.2 t ht
      exact tendsto_nhds_unique (tendsto_finiteHorizonRiccati hA hB ℒ t (hW t))
        (htend_rhs.congr' hev_eq.symm)
    have hcont : ContinuousOn S (Icc a b) := by
      have hint_uIcc : IntegrableOn (fun s ↦ riccatiRHS A B ℒ s (S s)) (uIcc a b) volume := by
        rw [uIcc_of_le hab]; exact hrhs_int
      have hprim := intervalIntegral.continuousOn_primitive_interval hint_uIcc
      rw [uIcc_of_le hab] at hprim
      refine ((continuousOn_const
          (c := S b - ∫ s in a..b, riccatiRHS A B ℒ s (S s))).add hprim).congr fun t ht ↦ ?_
      have hi₁ : IntervalIntegrable (fun s ↦ riccatiRHS A B ℒ s (S s)) volume a t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hrhs_int.mono_set (Icc_subset_Icc le_rfl ht.2))
      have hi₂ : IntervalIntegrable (fun s ↦ riccatiRHS A B ℒ s (S s)) volume t b :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
          (hrhs_int.mono_set (Icc_subset_Icc ht.1 le_rfl))
      dsimp only [Pi.add_apply]
      rw [hint_eq t ht, ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
      abel
    exact ⟨hcont, hint_eq⟩
  · rw [not_nonempty_iff] at hne
    refine ⟨(continuous_const (y := (0 : Matrix ι ι ℝ))).continuousOn.congr
        fun _ _ ↦ Subsingleton.elim _ _,
      fun _ _ ↦ Subsingleton.elim _ _⟩

end GlobalRiccati

end Papers.arxiv_2508_09918
