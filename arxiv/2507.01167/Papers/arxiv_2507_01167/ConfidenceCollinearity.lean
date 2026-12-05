/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Inoue, Òscar JordÃ, Guido M.
   Kuersteiner, "Uniform Validity of the Subset Anderson-Rubin Test under Heteroskedasticity and
   Nonlinearity", arXiv:2507.01167 (v1), https://arxiv.org/abs/2507.01167. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01167.Examples
public import Papers.arxiv_2507_01167.AsymptoticLemmas

/-!
# Coordinate Reparametrization and Instrument Non-Collinearity (`eq:Prob_za`)

Formalizes the Section 4.3 coordinate projection reparametrization identities (`splitCoordParam`,
`mergeCoordParam`, `cueCriterion_mergeCoordParam_eq`) and the Section 3 instrument non-collinearity
equivalence `eq:Prob_za` (L540–553) for `arXiv:2507.01167v1` under standard Lean axioms.

## Main declarations

* `splitCoordParam`, `mergeCoordParam`, `splitCoordParam_mergeCoordParam`,
  `mergeCoordParam_splitCoordParam`, `cueCriterion_mergeCoordParam_eq`: nuisance reparametrization
  equivalences around any coordinate `j : Fin (k_β + 1)` (`Section 4.3`, L1132–1154).
* `posDef_expected_outer_of_prob_dot_lt_one`, `posDef_avg_expected_outer_of_sup_prob_dot_lt_one`,
  `not_holdsOmegaConv_of_collinear_instruments`: positive-definiteness of `E[z z']` under
  `sup_t P(z_t' a = 0) < 1` (`eq:Prob_za`) and failure of `HoldsOmegaConv` under collinearity.

## Source correspondence

* `AR_CUE_Uniform_July_01_2025_Final.tex` (`arXiv:2507.01167v1`):
  * Section 3, `eq:Prob_za` (L540–553): `posDef_expected_outer_of_prob_dot_lt_one`,
    `posDef_avg_expected_outer_of_sup_prob_dot_lt_one`,
    `not_holdsOmegaConv_of_collinear_instruments`.
  * Section 4.3 (L1132–1154): `splitCoordParam`, `mergeCoordParam`,
    `cueCriterion_mergeCoordParam_eq`.

## Formalization notes

* The Section 2 confidence region (`CI`, L373) and Section 4.3 projection confidence interval
  (`L1115–1154`) asymptotic coverage claims depend on rank-unrestricted Theorem 1 (`thm:AsySz`),
  which is refuted without full column rank in `Refutations.lean`, and are therefore omitted as
  strictly dependent on the refuted theorem rather than narrowed with unstated full-rank hypotheses.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Kronecker Matrix.Norms.L2Operator MatrixOrder NNReal

namespace Papers.arxiv_2507_01167

/-! ### 1. Multi-Parameter (`d_β > 1`) Coordinate Projection Reparametrization (Section 4.3) -/

section CoordinateReparametrization

variable {Ω : Type*} {d : ℕ}

/-- Reparametrize `((β : Fin (k + 1) → ℝ), γ)` around coordinate `j : Fin (k + 1)` into
`((fun _ : Fin 1 ↦ β j), (β_{-j}, γ)) : (Fin 1 → ℝ) × (Fin (k + d_γ) → ℝ)` via
`j.succAbove` and `Fin.append`. -/
def splitCoordParam {k d_γ : ℕ} (j : Fin (k + 1)) (θ : (Fin (k + 1) → ℝ) × (Fin d_γ → ℝ)) :
    (Fin 1 → ℝ) × (Fin (k + d_γ) → ℝ) :=
  (fun _ ↦ θ.1 j, Fin.append (fun r : Fin k ↦ θ.1 (j.succAbove r)) θ.2)

/-- Inverse reparametrization merging `(b₁ : Fin 1 → ℝ)` and `(η : Fin (k + d_γ) → ℝ)` back into
`(\beta, \gamma)` with `\beta j = b₁ 0`. -/
def mergeCoordParam {k d_γ : ℕ} (j : Fin (k + 1))
    (p : (Fin 1 → ℝ) × (Fin (k + d_γ) → ℝ)) : (Fin (k + 1) → ℝ) × (Fin d_γ → ℝ) :=
  (j.insertNth (p.1 0) fun r : Fin k ↦ p.2 ⟨r.1, by omega⟩,
    fun l : Fin d_γ ↦ p.2 ⟨k + l.1, by omega⟩)

theorem splitCoordParam_mergeCoordParam {k d_γ : ℕ} (j : Fin (k + 1))
    (p : (Fin 1 → ℝ) × (Fin (k + d_γ) → ℝ)) :
    splitCoordParam j (mergeCoordParam j p) = p := by
  ext i
  · rw [Subsingleton.elim i 0]
    simp [splitCoordParam, mergeCoordParam]
  · simp only [splitCoordParam, mergeCoordParam]
    by_cases hi : i.1 < k
    · have hi' : i = Fin.castAdd d_γ ⟨i.1, hi⟩ := Fin.ext rfl
      rw [hi', Fin.append_left]
      simp [Fin.insertNth_apply_succAbove]
    · have hik : i.1 - k < d_γ := by have := i.isLt; omega
      have hi' : i = Fin.natAdd k ⟨i.1 - k, hik⟩ := Fin.ext (by simp; omega)
      rw [hi', Fin.append_right]
      simp

theorem mergeCoordParam_splitCoordParam {k d_γ : ℕ} (j : Fin (k + 1))
    (θ : (Fin (k + 1) → ℝ) × (Fin d_γ → ℝ)) :
    mergeCoordParam j (splitCoordParam j θ) = θ := by
  ext i
  · simp only [mergeCoordParam, splitCoordParam]
    induction i using j.succAboveCases with
    | x => simp
    | p r =>
      have hr : (⟨(r : ℕ), by omega⟩ : Fin (k + d_γ)) = Fin.castAdd d_γ r := Fin.ext rfl
      rw [Fin.insertNth_apply_succAbove]
      simp [hr]
  · simp only [mergeCoordParam, splitCoordParam]
    have hi : (⟨k + i.1, by omega⟩ : Fin (k + d_γ)) = Fin.natAdd k i := Fin.ext rfl
    rw [hi, Fin.append_right]

theorem cueCriterion_mergeCoordParam_eq {k_β d_γ : ℕ} {k : ℝ → ℝ} {a : ℕ → ℝ}
    {g : ℕ → ℕ → (Fin (k_β + 1) → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ}
    (j : Fin (k_β + 1)) (n : ℕ) (b₁ : Fin 1 → ℝ) (η : Fin (k_β + d_γ) → ℝ) (ω : Ω) :
    cueCriterion k a (fun n t b₁' η' ω' ↦
        g n t (mergeCoordParam j (b₁', η')).1 (mergeCoordParam j (b₁', η')).2 ω') n b₁ η ω =
      cueCriterion k a g n (mergeCoordParam j (b₁, η)).1 (mergeCoordParam j (b₁, η)).2 ω :=
  rfl

end CoordinateReparametrization

/-! ### 2. Instrument Non-Collinearity and `eq:Prob_za` (`L540–553`) -/

section InstrumentCollinearity

variable {Ω : Type*}

/-- Non-collinearity condition `eq:Prob_za` (L552): if `P(z' a = 0) < 1` for every unit vector
`a \in \mathbb{R}^{d_z}`, then `E[z z']` is positive definite (`\lambda_{\min}(E[z z']) > 0`). -/
theorem posDef_expected_outer_of_prob_dot_lt_one [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d_z : ℕ} (z : Ω → Fin d_z → ℝ)
    (hz_Lp : ∀ i : Fin d_z, MemLp (fun ω ↦ z ω i) 2 P)
    (hnoncol : ∀ a : Fin d_z → ℝ, ‖a‖ = 1 → P.real {ω | z ω ⬝ᵥ a = 0} < 1) :
    (Matrix.of fun i j : Fin d_z ↦ ∫ ω, z ω i * z ω j ∂P).PosDef := by
  let M : Matrix (Fin d_z) (Fin d_z) ℝ := Matrix.of fun i j ↦ ∫ ω, z ω i * z ω j ∂P
  have hM_herm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; simp only [Matrix.transpose_apply, M, Matrix.of_apply, mul_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hM_herm fun a ha ↦ ?_
  have hnorm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  let u : Fin d_z → ℝ := ‖a‖⁻¹ • a
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hset_eq : {ω | z ω ⬝ᵥ a = 0} = {ω | z ω ⬝ᵥ u = 0} := by
    ext ω; simp only [Set.mem_ofPred_eq, u, dotProduct_smul, smul_eq_mul, mul_eq_zero,
      inv_eq_zero, hnorm_pos.ne', false_or]
  have hprob_lt : P.real {ω | z ω ⬝ᵥ a = 0} < 1 := by
    rw [hset_eq]; exact hnoncol u hu_norm
  have hint_ij : ∀ i j : Fin d_z, Integrable (fun ω ↦ z ω i * z ω j) P :=
    fun i j ↦ (hz_Lp i).integrable_mul (hz_Lp j)
  have hf_int : Integrable (fun ω ↦ (z ω ⬝ᵥ a) ^ 2) P := by
    have hfun : (fun ω ↦ (z ω ⬝ᵥ a) ^ 2) =
        fun ω ↦ ∑ i : Fin d_z, a i * ∑ j : Fin d_z, (z ω i * z ω j) * a j := by
      ext ω; simp only [sq, dotProduct, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfun]
    exact MeasureTheory.integrable_finsetSum _ fun i _ ↦
      (MeasureTheory.integrable_finsetSum _ fun j _ ↦
        (hint_ij i j).mul_const (a j)).const_mul (a i)
  have hquad : star a ⬝ᵥ (M *ᵥ a) = ∫ ω, (z ω ⬝ᵥ a) ^ 2 ∂P := by
    have hsum : ∑ i : Fin d_z, a i * ∑ j : Fin d_z, (∫ ω, z ω i * z ω j ∂P) * a j =
        ∫ ω, (∑ i : Fin d_z, a i * ∑ j : Fin d_z, (z ω i * z ω j) * a j) ∂P := by
      rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
        (MeasureTheory.integrable_finsetSum _ fun j _ ↦
          (hint_ij i j).mul_const (a j)).const_mul (a i)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_finsetSum _ fun j _ ↦ (hint_ij i j).mul_const (a j)]
      refine congrArg (a i * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [MeasureTheory.integral_mul_const]
    have hpt : (fun ω ↦ ∑ i : Fin d_z, a i * ∑ j : Fin d_z, (z ω i * z ω j) * a j) =
        fun ω ↦ (z ω ⬝ᵥ a) ^ 2 := by
      ext ω; simp only [sq, dotProduct, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [star_trivial]
    change (∑ i : Fin d_z, a i * ∑ j : Fin d_z, (∫ ω, z ω i * z ω j ∂P) * a j) =
      ∫ ω, (z ω ⬝ᵥ a) ^ 2 ∂P
    rw [hsum, hpt]
  rw [hquad]
  have hint_nn : 0 ≤ ∫ ω, (z ω ⬝ᵥ a) ^ 2 ∂P :=
    MeasureTheory.integral_nonneg fun ω ↦ sq_nonneg _
  by_contra! hle
  have hint0 : ∫ ω, (z ω ⬝ᵥ a) ^ 2 ∂P = 0 := le_antisymm hle hint_nn
  have hEm_zero : ∀ m : ℕ, P {ω | 1 / ((m : ℝ) + 1) ≤ (z ω ⬝ᵥ a) ^ 2} = 0 := fun m ↦ by
    have hm := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun ω ↦ sq_nonneg (z ω ⬝ᵥ a)) hf_int (1 / ((m : ℝ) + 1))
    rw [hint0] at hm
    have hpos : 0 < 1 / ((m : ℝ) + 1) := by positivity
    have hreal0 : P.real {ω | 1 / ((m : ℝ) + 1) ≤ (z ω ⬝ᵥ a) ^ 2} = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hm hpos) measureReal_nonneg
    exact (measureReal_eq_zero_iff (measure_ne_top P _)).mp hreal0
  have hsub : {ω | z ω ⬝ᵥ a ≠ 0} ⊆ ⋃ m : ℕ, {ω | 1 / ((m : ℝ) + 1) ≤ (z ω ⬝ᵥ a) ^ 2} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
    have hpos : 0 < (z ω ⬝ᵥ a) ^ 2 := sq_pos_of_ne_zero hω
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / (z ω ⬝ᵥ a) ^ 2)
    refine ⟨m, ?_⟩
    rw [one_div]
    rw [one_div] at hm
    exact inv_le_of_inv_le₀ hpos (hm.le.trans (by linarith : (m : ℝ) ≤ (m : ℝ) + 1))
  have hne_null : P {ω | z ω ⬝ᵥ a ≠ 0} = 0 :=
    measure_mono_null hsub (measure_iUnion_null hEm_zero)
  have hne_real : P.real {ω | z ω ⬝ᵥ a ≠ 0} = 0 := by
    rw [measureReal_def, hne_null, ENNReal.toReal_zero]
  have huniv : {ω | z ω ⬝ᵥ a = 0} ∪ {ω | z ω ⬝ᵥ a ≠ 0} = Set.univ := by
    ext ω; simp [eq_or_ne]
  have hprob := measureReal_union_le (μ := P) {ω | z ω ⬝ᵥ a = 0} {ω | z ω ⬝ᵥ a ≠ 0}
  rw [huniv, probReal_univ, hne_real, add_zero] at hprob
  linarith

/-- Sample-average non-collinearity (`eq:Prob_za`, L553): if `\sup_t P(z_{n,t}' a = 0) < 1` for
all unit vectors `a \in \mathbb{R}^{d_z}`, then `n^{-1} \sum_{t=1}^n E[z_{n,t} z_{n,t}']` is
positive definite (`\lambda_{\min} > 0`) for every `n \ge 1`. -/
theorem posDef_avg_expected_outer_of_sup_prob_dot_lt_one [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d_z n : ℕ} (hn : 1 ≤ n) (z : ℕ → Ω → Fin d_z → ℝ)
    (hz_Lp : ∀ t ∈ Finset.Icc 1 n, ∀ i : Fin d_z, MemLp (fun ω ↦ z t ω i) 2 P)
    (hsup : ∀ a : Fin d_z → ℝ, ‖a‖ = 1 → (⨆ t : ℕ, P.real {ω | z t ω ⬝ᵥ a = 0}) < 1) :
    (Matrix.of fun i j : Fin d_z ↦
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, ∫ ω, z t ω i * z t ω j ∂P).PosDef := by
  let M : Matrix (Fin d_z) (Fin d_z) ℝ :=
    Matrix.of fun i j ↦ (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, ∫ ω, z t ω i * z t ω j ∂P
  have hM_herm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; simp only [Matrix.transpose_apply, M, Matrix.of_apply, mul_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hM_herm fun a ha ↦ ?_
  have hMt : ∀ t ∈ Finset.Icc 1 n,
      (Matrix.of fun i j : Fin d_z ↦ ∫ ω, z t ω i * z t ω j ∂P).PosDef := fun t ht ↦
    posDef_expected_outer_of_prob_dot_lt_one P (z t) (hz_Lp t ht) fun u hu ↦
      (le_ciSup ⟨1, by rintro _ ⟨s, rfl⟩; exact measureReal_le_one⟩ t).trans_lt (hsup u hu)
  have hquad : star a ⬝ᵥ (M *ᵥ a) = (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n,
      (star a ⬝ᵥ ((Matrix.of fun i j : Fin d_z ↦ ∫ ω, z t ω i * z t ω j ∂P) *ᵥ a)) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, M, Matrix.of_apply, Finset.mul_sum,
      Finset.sum_mul]
    symm
    calc ∑ t ∈ Finset.Icc 1 n, ∑ i : Fin d_z, ∑ j : Fin d_z,
          (n : ℝ)⁻¹ * (a i * ((∫ ω, z t ω i * z t ω j ∂P) * a j))
        = ∑ x : Fin d_z, ∑ i ∈ Finset.Icc 1 n, ∑ x_1 : Fin d_z,
            (n : ℝ)⁻¹ * (a x * ((∫ ω, z i ω x * z i ω x_1 ∂P) * a x_1)) := Finset.sum_comm
      _ = ∑ x : Fin d_z, ∑ x_1 : Fin d_z, ∑ i ∈ Finset.Icc 1 n,
            a x * ((n : ℝ)⁻¹ * (∫ ω, z i ω x * z i ω x_1 ∂P) * a x_1) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
            (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [hquad]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  exact mul_pos (inv_pos.mpr hn_pos)
    (Finset.sum_pos (fun t ht ↦ (hMt t ht).dotProduct_mulVec_pos ha) hne)

/-- Collinearity failure (`eq:Prob_za`, L548–552): if `z_{n,t}' v = 0` almost surely for all
`n, t` for some unit vector `v \in \mathbb{R}^{d_z}`, then Kronecker-instrument moments
`g_{n,t}(\beta, \gamma) = u_{n,t}(\beta, \gamma) \otimes z_{n,t}` cannot satisfy `HoldsOmegaConv`
because `\Omega(\theta_0)` is singular (`v_0' \Omega(\theta_0) v_0 = 0`). -/
theorem not_holdsOmegaConv_of_collinear_instruments [MeasurableSpace Ω] (P : ℕ → Measure Ω)
    {d_q d_z d_β d_γ : ℕ} [NeZero d_q] [NeZero d_z]
    {Θ : Set ((Fin d_β → ℝ) × (Fin d_γ → ℝ))} {k : ℝ → ℝ} {a : ℕ → ℝ}
    {u : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d_q → ℝ}
    {z : ℕ → ℕ → Ω → Fin d_z → ℝ}
    {β₀ : ℕ → Fin d_β → ℝ} {γ₀ : ℕ → Fin d_γ → ℝ} {subseq : ℕ → ℕ}
    {βLim : Fin d_β → ℝ} {γLim : Fin d_γ → ℝ}
    {ΩLim : (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Matrix (Fin (d_q * d_z)) (Fin (d_q * d_z)) ℝ}
    (hsub : StrictMono subseq) (hmem : (βLim, γLim) ∈ Θ)
    (hg_Lp : ∀ n t : ℕ, 1 ≤ n → t ∈ Finset.Icc 1 n → ∀ idx : Fin (d_q * d_z),
      MemLp (fun ω ↦
        u n t (β₀ n) (γ₀ n) ω (finProdFinEquiv.symm idx).1 *
          z n t ω (finProdFinEquiv.symm idx).2) 2 (P n))
    (hcol : ∃ v : Fin d_z → ℝ, ‖v‖ = 1 ∧
      ∀ n t : ℕ, 1 ≤ n → t ∈ Finset.Icc 1 n → ∀ᵐ ω ∂P n, z n t ω ⬝ᵥ v = 0) :
    ¬ HoldsOmegaConv P Θ k a
      (fun n t β γ ω idx ↦
        u n t β γ ω (finProdFinEquiv.symm idx).1 *
          z n t ω (finProdFinEquiv.symm idx).2)
      β₀ γ₀ subseq βLim γLim ΩLim := by
  intro hΩ
  let g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin (d_q * d_z) → ℝ :=
    fun n t β γ ω idx ↦
      u n t β γ ω (finProdFinEquiv.symm idx).1 * z n t ω (finProdFinEquiv.symm idx).2
  have hΩ₀ := omega_posDef_of_holdsOmegaConv hmem hΩ
  obtain ⟨v, hv_norm, hv_ae⟩ := hcol
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv_norm
  obtain ⟨l₀, hl₀⟩ : ∃ l₀ : Fin d_z, v l₀ ≠ 0 := by
    by_contra! hall; exact hv_ne (funext hall)
  let q₀ : Fin d_q := ⟨0, NeZero.pos d_q⟩
  let w : Fin (d_q * d_z) → ℝ := fun idx ↦
    if (finProdFinEquiv.symm idx).1 = q₀ then v (finProdFinEquiv.symm idx).2 else 0
  have hw_ne : w ≠ 0 := fun h0 ↦ hl₀ <| by
    have hidx := congrFun h0 (finProdFinEquiv (q₀, l₀))
    simpa only [w, Equiv.symm_apply_apply, ↓reduceIte, Pi.zero_apply] using hidx
  have hw_dot : ∀ n t : ℕ, 1 ≤ n → t ∈ Finset.Icc 1 n →
      ∀ᵐ ω ∂P n, w ⬝ᵥ g n t (β₀ n) (γ₀ n) ω = 0 := fun n t hn ht ↦ by
    filter_upwards [hv_ae n t hn ht] with ω hω
    have hreindex : (∑ idx : Fin (d_q * d_z), w idx * g n t (β₀ n) (γ₀ n) ω idx) =
        ∑ p : Fin d_q × Fin d_z,
          (if p.1 = q₀ then v p.2 else 0) * (u n t (β₀ n) (γ₀ n) ω p.1 * z n t ω p.2) := by
      refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun idx ↦ ?_
      simp [w, g]
    rw [dotProduct, hreindex, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single q₀ (fun q _ hq ↦ by simp [hq]) (by simp)]
    simp only [↓reduceIte]
    have hfactor : (∑ l : Fin d_z, v l * (u n t (β₀ n) (γ₀ n) ω q₀ * z n t ω l)) =
        u n t (β₀ n) (γ₀ n) ω q₀ * (z n t ω ⬝ᵥ v) := by
      rw [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hfactor, hω, mul_zero]
  have hpop_zero : ∀ m : ℕ, 1 ≤ m →
      star w ⬝ᵥ
        (popLongRunVar (P (subseq m)) g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) *ᵥ w) =
        0 := fun m hm ↦ by
    have hn : 1 ≤ subseq m := hm.trans (hsub.id_le m)
    have hts : ∀ t ∈ Finset.Icc 1 (subseq m), ∀ s ∈ Finset.Icc 1 (subseq m),
        (∑ i : Fin (d_q * d_z), w i *
          ∑ j : Fin (d_q * d_z),
            (∫ ω, g (subseq m) t (β₀ (subseq m)) (γ₀ (subseq m)) ω i *
              g (subseq m) s (β₀ (subseq m)) (γ₀ (subseq m)) ω j ∂P (subseq m)) * w j) = 0 := by
      intro t ht s hs
      have hint_ij : ∀ i j, Integrable (fun ω ↦
          g (subseq m) t (β₀ (subseq m)) (γ₀ (subseq m)) ω i *
            g (subseq m) s (β₀ (subseq m)) (γ₀ (subseq m)) ω j) (P (subseq m)) := fun i j ↦
        (hg_Lp (subseq m) t hn ht i).integrable_mul (hg_Lp (subseq m) s hn hs j)
      have hcomm : ∑ i : Fin (d_q * d_z), w i * ∑ j : Fin (d_q * d_z),
            (∫ ω, g (subseq m) t (β₀ (subseq m)) (γ₀ (subseq m)) ω i *
              g (subseq m) s (β₀ (subseq m)) (γ₀ (subseq m)) ω j ∂P (subseq m)) * w j =
          ∫ ω, (w ⬝ᵥ g (subseq m) t (β₀ (subseq m)) (γ₀ (subseq m)) ω) *
            (w ⬝ᵥ g (subseq m) s (β₀ (subseq m)) (γ₀ (subseq m)) ω) ∂P (subseq m) := by
        have hpt_eq : (fun ω ↦ ∑ i : Fin (d_q * d_z), w i *
            ∑ j : Fin (d_q * d_z), (g (subseq m) t (β₀ (subseq m)) (γ₀ (subseq m)) ω i *
              g (subseq m) s (β₀ (subseq m)) (γ₀ (subseq m)) ω j) * w j) =
            fun ω ↦ (w ⬝ᵥ g (subseq m) t (β₀ (subseq m)) (γ₀ (subseq m)) ω) *
              (w ⬝ᵥ g (subseq m) s (β₀ (subseq m)) (γ₀ (subseq m)) ω) := by
          ext ω; simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
        rw [← hpt_eq, MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
          (MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
            (hint_ij i j).mul_const (w j)).const_mul (w i)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦
          (hint_ij i j).mul_const (w j)]
        refine congrArg (w i * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
        rw [MeasureTheory.integral_mul_const]
      have hae0 : (fun ω ↦ (w ⬝ᵥ g (subseq m) t (β₀ (subseq m)) (γ₀ (subseq m)) ω) *
          (w ⬝ᵥ g (subseq m) s (β₀ (subseq m)) (γ₀ (subseq m)) ω)) =ᵐ[P (subseq m)] 0 := by
        filter_upwards [hw_dot (subseq m) t hn ht] with ω hω
        simp [hω]
      rw [hcomm, MeasureTheory.integral_eq_zero_of_ae hae0]
    simp only [star_trivial, dotProduct, Matrix.mulVec, popLongRunVar_apply]
    calc ∑ i : Fin (d_q * d_z), w i * ∑ j : Fin (d_q * d_z),
          ((subseq m : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 (subseq m), ∑ s ∈ Finset.Icc 1 (subseq m),
            ∫ ω, g (subseq m) t (β₀ (subseq m)) (γ₀ (subseq m)) ω i *
              g (subseq m) s (β₀ (subseq m)) (γ₀ (subseq m)) ω j ∂P (subseq m)) * w j
        = (subseq m : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 (subseq m), ∑ s ∈ Finset.Icc 1 (subseq m),
            ∑ i : Fin (d_q * d_z), w i * ∑ j : Fin (d_q * d_z),
              (∫ ω, g (subseq m) t (β₀ (subseq m)) (γ₀ (subseq m)) ω i *
                g (subseq m) s (β₀ (subseq m)) (γ₀ (subseq m)) ω j ∂P (subseq m)) * w j := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          calc ∑ i : Fin (d_q * d_z), ∑ j : Fin (d_q * d_z),
                ∑ t ∈ Finset.Icc 1 (subseq m), ∑ s ∈ Finset.Icc 1 (subseq m),
                  w i * ((subseq m : ℝ)⁻¹ *
                    (∫ ω, g (subseq m) t (β₀ (subseq m)) (γ₀ (subseq m)) ω i *
                      g (subseq m) s (β₀ (subseq m)) (γ₀ (subseq m)) ω j ∂P (subseq m)) * w j)
              = ∑ i : Fin (d_q * d_z), ∑ t ∈ Finset.Icc 1 (subseq m), ∑ j : Fin (d_q * d_z),
                  ∑ s ∈ Finset.Icc 1 (subseq m),
                    w i * ((subseq m : ℝ)⁻¹ *
                      (∫ ω, g (subseq m) t (β₀ (subseq m)) (γ₀ (subseq m)) ω i *
                        g (subseq m) s (β₀ (subseq m)) (γ₀ (subseq m)) ω j ∂P (subseq m)) *
                      w j) :=
                Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
            _ = ∑ t ∈ Finset.Icc 1 (subseq m), ∑ i : Fin (d_q * d_z), ∑ j : Fin (d_q * d_z),
                  ∑ s ∈ Finset.Icc 1 (subseq m),
                    w i * ((subseq m : ℝ)⁻¹ *
                      (∫ ω, g (subseq m) t (β₀ (subseq m)) (γ₀ (subseq m)) ω i *
                        g (subseq m) s (β₀ (subseq m)) (γ₀ (subseq m)) ω j ∂P (subseq m)) *
                      w j) := Finset.sum_comm
            _ = ∑ t ∈ Finset.Icc 1 (subseq m), ∑ i : Fin (d_q * d_z),
                  ∑ s ∈ Finset.Icc 1 (subseq m), ∑ j : Fin (d_q * d_z),
                    w i * ((subseq m : ℝ)⁻¹ *
                      (∫ ω, g (subseq m) t (β₀ (subseq m)) (γ₀ (subseq m)) ω i *
                        g (subseq m) s (β₀ (subseq m)) (γ₀ (subseq m)) ω j ∂P (subseq m)) *
                      w j) := Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦
                        Finset.sum_comm
            _ = ∑ t ∈ Finset.Icc 1 (subseq m), ∑ s ∈ Finset.Icc 1 (subseq m),
                  ∑ i : Fin (d_q * d_z), ∑ j : Fin (d_q * d_z),
                    (subseq m : ℝ)⁻¹ * (w i *
                      ((∫ ω, g (subseq m) t (β₀ (subseq m)) (γ₀ (subseq m)) ω i *
                        g (subseq m) s (β₀ (subseq m)) (γ₀ (subseq m)) ω j ∂P (subseq m)) *
                      w j)) := by
                refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_comm.trans ?_
                exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦
                  Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (subseq m : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 (subseq m), ∑ s ∈ Finset.Icc 1 (subseq m),
            (0 : ℝ) := by
          refine congrArg ((subseq m : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun t ht ↦
            Finset.sum_congr rfl fun s hs ↦ hts t ht s hs)
      _ = 0 := by simp
  have hpop_conv := hΩ.choose_spec.2.2.2.1
  have hquad_cont : Continuous (fun M : Matrix (Fin (d_q * d_z)) (Fin (d_q * d_z)) ℝ ↦
      star w ⬝ᵥ (M *ᵥ w)) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec]
    exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul
      (continuous_finsetSum _ fun j _ ↦ (continuous_apply_apply i j).mul continuous_const)
  have hlim_zero : star w ⬝ᵥ (ΩLim βLim γLim *ᵥ w) = 0 :=
    tendsto_nhds_unique (hquad_cont.continuousAt.tendsto.comp hpop_conv)
      (tendsto_const_nhds.congr'
        ((Filter.eventually_ge_atTop 1).mono fun m hm ↦ (hpop_zero m hm).symm))
  exact (hΩ₀.dotProduct_mulVec_pos hw_ne).ne' hlim_zero

end InstrumentCollinearity

end Papers.arxiv_2507_01167
