module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilijas Farah, "Games in the matrix:
   Director's cut", arXiv:2511.07456 (v1), https://arxiv.org/abs/2511.07456v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07456.MatrixGames
public import Papers.arxiv_2511_07456.UltraproductFactors

import PaperLib.Analysis.Matrix.HermitianSpectralCount
import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Equivalence of Question 2.4 (`Q1`), Cauchy Convergence, and Question 4.1 (`QII1`)

This module proves the equivalence between Question 2.4 (`Question24`) and
asymptotic convergence of continuous tracial matrix sentences `m ↦ σ.evalMatrix m`
(`games-in-the-matrix.tex` line 396), together with the resulting equivalences with elementary
equivalence of all nonprincipal tracial matrix ultraproducts (line 482), the unconditional
implication `¬ Question24 → ¬ Question41` (line 439), and the Continuum Hypothesis equivalence
`Question24 ↔ Question41` (line 488) from Ilijas Farah, *Games in the matrix: Director's cut*
(`arXiv:2511.07456v1`).

## Main declarations

- `question24_iff_cauchySeq_evalMatrix`: `Question24` holds if and only if `m ↦ σ.evalMatrix m`
  is Cauchy for every `σ : TracialMatrixSentence`.
- `question24_iff_forall_tracialElemEquiv`: `Question24` holds if and only if all nonprincipal
  tracial matrix ultraproducts are elementarily equivalent.
- `not_question41_of_not_question24`: `¬ Question24 → ¬ Question41`.
- `continuumHypothesis_imp_question24_iff_question41`: under `Cardinal.ContinuumHypothesis`,
  `Question24 ↔ Question41`.
-/

public section

noncomputable section

open Filter CStarAlgebra
open scoped Topology Matrix ComplexOrder CStarAlgebra

namespace Papers.arxiv_2511_07456

/-! ### 1. Matrix Norm Helpers and Game Strategy Calculus -/

section NormAndStrategyHelpers

private lemma opNorm_nonneg' {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) : 0 ≤ opNorm A := by
  rw [opNorm_def]; open scoped Matrix.Norms.L2Operator in exact norm_nonneg A

private lemma opNorm_zero' {m : ℕ} : opNorm (0 : Matrix (Fin m) (Fin m) ℂ) = 0 := by
  rw [opNorm_def]; open scoped Matrix.Norms.L2Operator in exact norm_zero

private lemma opNorm_neg' {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) : opNorm (-A) = opNorm A := by
  rw [opNorm_def, opNorm_def]; open scoped Matrix.Norms.L2Operator in exact norm_neg A

private lemma opNorm_add_le' {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    opNorm (A + B) ≤ opNorm A + opNorm B := by
  rw [opNorm_def, opNorm_def, opNorm_def]
  open scoped Matrix.Norms.L2Operator in exact norm_add_le A B

private lemma opNorm_smul' {m : ℕ} (c : ℂ) (A : Matrix (Fin m) (Fin m) ℂ) :
    opNorm (c • A) = ‖c‖ * opNorm A := by
  rw [opNorm_def, opNorm_def]; open scoped Matrix.Norms.L2Operator in exact norm_smul c A

private lemma opNorm_mul_le' {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    opNorm (A * B) ≤ opNorm A * opNorm B := by
  rw [opNorm_def, opNorm_def, opNorm_def]
  open scoped Matrix.Norms.L2Operator in exact Matrix.l2_opNorm_mul A B

private lemma opNorm_conjTranspose' {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    opNorm Aᴴ = opNorm A := by
  rw [opNorm_def, opNorm_def]
  open scoped Matrix.Norms.L2Operator in exact Matrix.l2_opNorm_conjTranspose A

private lemma hsNorm_nonneg' {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) : 0 ≤ hsNorm A := by
  rw [hsNorm_eq_sqrt_sum]; exact Real.sqrt_nonneg _

private lemma hsNorm_zero' {m : ℕ} : hsNorm (0 : Matrix (Fin m) (Fin m) ℂ) = 0 := by
  rw [hsNorm_eq_sqrt_sum]; simp

private lemma hsNorm_neg' {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) : hsNorm (-A) = hsNorm A := by
  simpa using hsNorm_smul (-1 : ℂ) A

private lemma hsNorm_sub_comm' {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    hsNorm (A - B) = hsNorm (B - A) := by rw [← hsNorm_neg', neg_sub]

private lemma hsNorm_sub_le' {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    hsNorm (A - B) ≤ hsNorm A + hsNorm B := by
  rw [sub_eq_add_neg]; exact (hsNorm_add_le A (-B)).trans_eq (by rw [hsNorm_neg'])

private lemma abs_hsNorm_sub_le' {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    |hsNorm A - hsNorm B| ≤ hsNorm (A - B) := by
  rw [abs_sub_le_iff]; constructor
  · have h := hsNorm_add_le (A - B) B; rw [sub_add_cancel] at h; linarith
  · have h := hsNorm_add_le (B - A) A; rw [sub_add_cancel, hsNorm_sub_comm'] at h; linarith

private lemma opNorm_fin_snoc_le_one {m n : ℕ}
    {v : Fin n → Matrix (Fin m) (Fin m) ℂ} {x : Matrix (Fin m) (Fin m) ℂ}
    (hv : ∀ i, opNorm (v i) ≤ 1) (hx : opNorm x ≤ 1) (i : Fin (n + 1)) :
    opNorm (Fin.snoc (α := fun _ ↦ Matrix (Fin m) (Fin m) ℂ) v x i) ≤ 1 := by
  obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i <;> simp [hv, hx]

private lemma opNorm_fin_cons_le_one {m n : ℕ}
    {x : Matrix (Fin m) (Fin m) ℂ} {v : Fin n → Matrix (Fin m) (Fin m) ℂ}
    (hx : opNorm x ≤ 1) (hv : ∀ i, opNorm (v i) ≤ 1) (i : Fin (n + 1)) :
    opNorm (Fin.cons (α := fun _ ↦ Matrix (Fin m) (Fin m) ℂ) x v i) ≤ 1 := by
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i <;> simp [hx, hv]

private lemma payoff_mono_eps {ν : (d : ℕ) → Matrix (Fin d) (Fin d) ℂ → ℝ} {l m r : ℕ}
    {a : Fin r → Matrix (Fin l) (Fin l) ℂ} {b : Fin r → Matrix (Fin m) (Fin m) ℂ}
    {ε₁ ε₂ : ℝ} (hle : ε₁ ≤ ε₂) (h : MatrixNormPayoff ν a b ε₁) :
    MatrixNormPayoff ν a b ε₂ :=
  ⟨fun i ↦ (h.1 i).trans hle, fun i j k ↦ (h.2.1 i j k).trans hle,
    fun i j k y z hyz ↦ (h.2.2.1 i j k y z hyz).trans hle, fun i j ↦ (h.2.2.2 i j).trans hle⟩

private def strategyMonoEps {ν : (d : ℕ) → Matrix (Fin d) (Fin d) ℂ → ℝ} {l m : ℕ}
    {ε₁ ε₂ : ℝ} (hle : ε₁ ≤ ε₂) :
    ∀ {k r : ℕ} {a : Fin r → Matrix (Fin l) (Fin l) ℂ}
      {b : Fin r → Matrix (Fin m) (Fin m) ℂ},
      MatrixNormDuplicatorStrategy ν l m ε₁ k a b →
        MatrixNormDuplicatorStrategy ν l m ε₂ k a b
  | 0, _, _, _, .zero h => .zero (payoff_mono_eps hle h)
  | _ + 1, _, _, _, .succ forth back hforth hback fcont bcont =>
    .succ forth back hforth hback
      (fun x hx ↦ strategyMonoEps hle (fcont x hx))
      (fun y hy ↦ strategyMonoEps hle (bcont y hy))

private def snocMap {r r' : ℕ} (f : Fin r → Fin r') : Fin (r + 1) → Fin (r' + 1) :=
  Fin.lastCases (Fin.last r') fun i ↦ (f i).castSucc

private lemma snoc_comp_snocMap {r r' : ℕ} {α : Type*} (f : Fin r → Fin r')
    (g : Fin r' → α) (x : α) : (Fin.snoc g x) ∘ snocMap f = Fin.snoc (g ∘ f) x := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [snocMap]

private def restrictStrategy {ν : (d : ℕ) → Matrix (Fin d) (Fin d) ℂ → ℝ} {l m : ℕ} {ε : ℝ} :
    ∀ {k r r' : ℕ} (f : Fin r → Fin r')
      {a : Fin r' → Matrix (Fin l) (Fin l) ℂ} {b : Fin r' → Matrix (Fin m) (Fin m) ℂ},
      MatrixNormDuplicatorStrategy ν l m ε k a b →
        MatrixNormDuplicatorStrategy ν l m ε k (a ∘ f) (b ∘ f)
  | 0, _, _, f, _, _, .zero h =>
    .zero ⟨fun i ↦ h.1 (f i), fun i j k ↦ h.2.1 (f i) (f j) (f k),
      fun i j k y z hyz ↦ h.2.2.1 (f i) (f j) (f k) y z hyz, fun i j ↦ h.2.2.2 (f i) (f j)⟩
  | _ + 1, _, _, f, _, _, .succ forth back hforth hback fcont bcont =>
    .succ forth back hforth hback
      (fun x hx ↦ by
        rw [← snoc_comp_snocMap f, ← snoc_comp_snocMap f]
        exact restrictStrategy (snocMap f) (fcont x hx))
      (fun y hy ↦ by
        rw [← snoc_comp_snocMap f, ← snoc_comp_snocMap f]
        exact restrictStrategy (snocMap f) (bcont y hy))

private def dropOneRound {ν : (d : ℕ) → Matrix (Fin d) (Fin d) ℂ → ℝ} {l m k r : ℕ} {ε : ℝ}
    {a : Fin r → Matrix (Fin l) (Fin l) ℂ} {b : Fin r → Matrix (Fin m) (Fin m) ℂ}
    (s : MatrixNormDuplicatorStrategy ν l m ε (k + 1) a b) :
    MatrixNormDuplicatorStrategy ν l m ε k a b :=
  match s with
  | .succ _ _ _ _ fcont _ =>
    have h0 : opNorm (0 : Matrix (Fin l) (Fin l) ℂ) ≤ 1 := by
      rw [opNorm_zero']; exact zero_le_one
    have ha : Fin.snoc a 0 ∘ Fin.castSucc = a := by ext i; simp
    have hb : Fin.snoc b _ ∘ Fin.castSucc = b := by ext i; simp
    by have s' := restrictStrategy Fin.castSucc (fcont 0 h0); rwa [ha, hb] at s'

private def takeRounds {ν : (d : ℕ) → Matrix (Fin d) (Fin d) ℂ → ℝ} {l m : ℕ} {ε : ℝ} :
    ∀ {k₁ k₂ r : ℕ} {a : Fin r → Matrix (Fin l) (Fin l) ℂ}
      {b : Fin r → Matrix (Fin m) (Fin m) ℂ},
      k₁ ≤ k₂ → MatrixNormDuplicatorStrategy ν l m ε k₂ a b →
        MatrixNormDuplicatorStrategy ν l m ε k₁ a b
  | _, 0, _, _, _, h, s => (Nat.eq_zero_of_le_zero h) ▸ s
  | k₁, k + 1, _, _, _, h, s =>
    if hEq : k₁ = k + 1 then hEq ▸ s
    else takeRounds (Nat.le_of_lt_succ (lt_of_le_of_ne h hEq)) (dropOneRound s)

private def castRounds {ν : (d : ℕ) → Matrix (Fin d) (Fin d) ℂ → ℝ} {l m : ℕ} {ε : ℝ}
    {k₁ k₂ r : ℕ} (h : k₁ = k₂) {a : Fin r → Matrix (Fin l) (Fin l) ℂ}
    {b : Fin r → Matrix (Fin m) (Fin m) ℂ}
    (s : MatrixNormDuplicatorStrategy ν l m ε k₁ a b) :
    MatrixNormDuplicatorStrategy ν l m ε k₂ a b := h ▸ s

private lemma zeroPayoff {ν : (d : ℕ) → Matrix (Fin d) (Fin d) ℂ → ℝ} {l m k r : ℕ} {ε : ℝ}
    {a : Fin r → Matrix (Fin l) (Fin l) ℂ} {b : Fin r → Matrix (Fin m) (Fin m) ℂ}
    (s : MatrixNormDuplicatorStrategy ν l m ε k a b) : MatrixNormPayoff ν a b ε :=
  match takeRounds (Nat.zero_le k) s with
  | .zero h => h

end NormAndStrategyHelpers

/-! ### 2. Hilbert–Schmidt Stability of `1` Near Hermitian Idempotents -/

section OneStability

private lemma hsNorm_unitary_conj_diagonal_sq {m : ℕ}
    (U : Matrix.unitaryGroup (Fin (m + 1)) ℂ) (f : Fin (m + 1) → ℝ) :
    hsNorm ((U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
        Matrix.diagonal (fun i ↦ (f i : ℂ)) *
        (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ) ^ 2 =
      ((m + 1 : ℝ)⁻¹) * ∑ i : Fin (m + 1), f i ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  have hfrob :
      ‖(U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) * Matrix.diagonal (fun i ↦ (f i : ℂ)) *
          (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ‖ ^ 2 = ∑ i : Fin (m + 1), f i ^ 2 := by
    rw [Matrix.frobenius_norm_unitary_conj U, Matrix.frobenius_norm_sq_eq_sum_normSq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [Complex.normSq_ofReal, sq]
    · intro j _ hj; simp [Matrix.diagonal_apply_ne _ hj.symm]
    · intro h; exact (h (Finset.mem_univ i)).elim
  open scoped Matrix.Norms.Frobenius in
  rw [hsNorm_def, div_pow, Real.sq_sqrt (by positivity), hfrob, Nat.cast_add, Nat.cast_one,
    div_eq_inv_mul]

private lemma scalar_idem_bound {t : ℝ} (ht : |t| ≤ 1) :
    (1 - t) ^ 2 ≤ 6 * ((1 - t ^ 2) + t ^ 2 * (1 - t) ^ 2) := by
  have hhi : t ≤ 1 := (abs_le.mp ht).2
  have hpoly : 0 ≤ 5 + 7 * t + 6 * t ^ 2 - 6 * t ^ 3 := by
    rcases le_or_gt 0 t with ht0 | ht0
    · linarith [show 0 ≤ 6 * t ^ 2 * (1 - t) by positivity]
    · let s : ℝ := -t
      have hs0 : 0 ≤ s := by dsimp [s]; linarith
      have hnonneg : 0 ≤ 5 * (1 - s) ^ 2 + 3 * s + s ^ 2 + 6 * s ^ 3 := by positivity
      linarith [show 5 + 7 * t + 6 * t ^ 2 - 6 * t ^ 3 =
        5 * (1 - s) ^ 2 + 3 * s + s ^ 2 + 6 * s ^ 3 by dsimp [s]; ring]
  have hdiff : 6 * ((1 - t ^ 2) + t ^ 2 * (1 - t) ^ 2) - (1 - t) ^ 2 =
      (1 - t) * (5 + 7 * t + 6 * t ^ 2 - 6 * t ^ 3) := by ring
  nlinarith [sub_nonneg.mpr hhi, hdiff]

private lemma hsNorm_sub_one_le_of_near_idem_hermitian {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (m : ℕ) (y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ),
      opNorm y ≤ 1 → hsNorm (yᴴ - y) ≤ δ → hsNorm (y * y - y) ≤ δ → 1 - δ ≤ hsNorm y →
      hsNorm (1 - y) ≤ ε := by
  let δ : ℝ := min (1 / 2) (min (ε / 2) ((ε / 2) ^ 2 / 42))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (by linarith) (by positivity))
  refine ⟨δ, hδ_pos, fun m y hy_op hy_herm hy_idem hy_norm ↦ ?_⟩
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_eps : δ ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_sq : 42 * δ ≤ (ε / 2) ^ 2 := by
    have h : δ ≤ (ε / 2) ^ 2 / 42 := (min_le_right _ _).trans (min_le_right _ _); linarith
  let h : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := (1 / 2 : ℂ) • (y + yᴴ)
  have hH : h.IsHermitian := by change hᴴ = h; ext i j; simp [h]; ring
  have h_sub_y_eq : h - y = (1 / 2 : ℂ) • (yᴴ - y) := by ext i j; simp [h]; ring
  have h_sub_y : hsNorm (h - y) ≤ δ / 2 := by
    rw [h_sub_y_eq, hsNorm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; linarith
  have h_op : opNorm h ≤ 1 := by
    dsimp [h]; rw [opNorm_smul', show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    linarith [opNorm_add_le' y yᴴ, opNorm_conjTranspose' y]
  have hs_h_le : hsNorm h ≤ 1 := (hsNorm_le_opNorm h).trans h_op
  have hs_h_ge : 1 - 3 * δ / 2 ≤ hsNorm h := by
    have htri := hsNorm_add_le h (y - h); rw [add_sub_cancel, hsNorm_sub_comm'] at htri; linarith
  have h_one_sub_sq : 1 - hsNorm h ^ 2 ≤ 3 * δ := by
    have hs0 : 0 ≤ hsNorm h := hsNorm_nonneg' h
    nlinarith [hs0, show 1 - hsNorm h ^ 2 = (1 - hsNorm h) * (1 + hsNorm h) by ring]
  have h_idem_h : hsNorm (h * h - h) ≤ 5 / 2 * δ := by
    have hsp : h * h - h = (h - y) * h + y * (h - y) + (y * y - y) - (h - y) := by
      rw [Matrix.sub_mul, Matrix.mul_sub]; abel
    have h1 : hsNorm ((h - y) * h) ≤ δ / 2 := (hsNorm_mul_right_le _ _).trans
      (mul_le_mul h_sub_y h_op (opNorm_nonneg' h) (by linarith) |>.trans_eq (mul_one _))
    have h2 : hsNorm (y * (h - y)) ≤ δ / 2 := (hsNorm_mul_left_le _ _).trans
      (mul_le_mul hy_op h_sub_y (hsNorm_nonneg' _) zero_le_one |>.trans_eq (one_mul _))
    have htri1 := hsNorm_sub_le' ((h - y) * h + y * (h - y) + (y * y - y)) (h - y)
    rw [← hsp] at htri1
    linarith [hsNorm_add_le ((h - y) * h + y * (h - y)) (y * y - y),
      hsNorm_add_le ((h - y) * h) (y * (h - y))]
  let U := hH.eigenvectorUnitary
  let Um : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := U
  have hUm_mul : Um * Umᴴ = 1 := by
    simpa [Um, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self U
  have hUm_star : Umᴴ * Um = 1 := by
    simpa [Um, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  have hspec : h = Um * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Umᴴ := by
    simpa [Um, U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hH.spectral_theorem
  have h1_sub_h_eq : 1 - h =
      Um * Matrix.diagonal (fun i ↦ ((1 - hH.eigenvalues i : ℝ) : ℂ)) * Umᴴ := by
    have h1 : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) =
        Um * Matrix.diagonal (fun _ ↦ (1 : ℂ)) * Umᴴ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hUm_mul]
    rw [congrArg₂ (· - ·) h1 hspec, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have h_idem_eq : h * h - h =
      Um * Matrix.diagonal (fun i ↦ ((hH.eigenvalues i ^ 2 - hH.eigenvalues i : ℝ) : ℂ)) * Umᴴ := by
    have hhh : h * h = Um * Matrix.diagonal (fun i ↦ ((hH.eigenvalues i ^ 2 : ℝ) : ℂ)) * Umᴴ := by
      conv_lhs => rw [hspec]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Umᴴ, hUm_star, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _),
        Matrix.diagonal_mul_diagonal]
      congr 2; ext i; simp [sq]
    rw [congrArg₂ (· - ·) hhh hspec, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have heig_bd : ∀ i : Fin (m + 1), |hH.eigenvalues i| ≤ 1 := fun i ↦ by
    have hnorm : opNorm h = ‖hH.eigenvalues‖ := by
      rw [opNorm_def]; open scoped Matrix.Norms.L2Operator in exact hH.l2_opNorm_eq_norm_eigenvalues
    rw [hnorm] at h_op
    exact (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm hH.eigenvalues i).trans h_op)
  have h1_sq : hsNorm (1 - h) ^ 2 =
      ((m + 1 : ℝ)⁻¹) * ∑ i : Fin (m + 1), (1 - hH.eigenvalues i) ^ 2 := by
    rw [h1_sub_h_eq, hsNorm_unitary_conj_diagonal_sq]
  have hh_sq : hsNorm h ^ 2 = ((m + 1 : ℝ)⁻¹) * ∑ i : Fin (m + 1), hH.eigenvalues i ^ 2 := by
    conv_lhs => rw [hspec]; rw [hsNorm_unitary_conj_diagonal_sq]
  have hidem_sq : hsNorm (h * h - h) ^ 2 =
      ((m + 1 : ℝ)⁻¹) * ∑ i : Fin (m + 1), (hH.eigenvalues i ^ 2 - hH.eigenvalues i) ^ 2 := by
    rw [h_idem_eq, hsNorm_unitary_conj_diagonal_sq]
  have h1_eq : (1 : ℝ) = ((m + 1 : ℝ)⁻¹) * ∑ _ : Fin (m + 1), (1 : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_add, Nat.cast_one]
    rw [inv_mul_cancel₀ (by positivity)]
  have h_one_sub_hh : 1 - hsNorm h ^ 2 =
      ((m + 1 : ℝ)⁻¹) * ∑ i : Fin (m + 1), (1 - hH.eigenvalues i ^ 2) := by
    rw [congrArg₂ (· - ·) h1_eq hh_sq, ← mul_sub, Finset.sum_sub_distrib]
  have h_spec_ineq : hsNorm (1 - h) ^ 2 ≤ 6 * ((1 - hsNorm h ^ 2) + hsNorm (h * h - h) ^ 2) := by
    rw [h1_sq, h_one_sub_hh, hidem_sq, ← mul_add, ← mul_left_comm, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsc := scalar_idem_bound (heig_bd i)
    rwa [show (hH.eigenvalues i ^ 2 - hH.eigenvalues i) ^ 2 =
      hH.eigenvalues i ^ 2 * (1 - hH.eigenvalues i) ^ 2 by ring]
  have h_idem_sq_le : hsNorm (h * h - h) ^ 2 ≤ 4 * δ := by
    have hsq := pow_le_pow_left₀ (hsNorm_nonneg' _) h_idem_h 2; nlinarith
  have h1h_sq : hsNorm (1 - h) ^ 2 ≤ (ε / 2) ^ 2 := h_spec_ineq.trans (by linarith)
  have h1h_le : hsNorm (1 - h) ≤ ε / 2 := by nlinarith [hsNorm_nonneg' (1 - h), h1h_sq]
  have htri : hsNorm (1 - y) ≤ hsNorm (1 - h) + hsNorm (h - y) := by
    rw [show (1 - y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) = (1 - h) + (h - y) by abel]
    exact hsNorm_add_le _ _
  linarith

end OneStability

/-! ### 3. Forward Direction (`→`): `Question24 → CauchySeq` of Continuous Sentences -/

section ForwardDirection

private def evalTermMat (m : ℕ) {r : ℕ}
    (a : Fin r → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    CStarTerm r → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ
  | .var k => a k
  | .zero => 0
  | .one => 1
  | .add t₁ t₂ => evalTermMat m a t₁ + evalTermMat m a t₂
  | .neg t => -evalTermMat m a t
  | .mul t₁ t₂ => evalTermMat m a t₁ * evalTermMat m a t₂
  | .star t => (evalTermMat m a t)ᴴ
  | .smul c t => c • evalTermMat m a t

private lemma cstarMatrix_eval_eq_ofMatrix (m : ℕ) {r : ℕ}
    (a : Fin r → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (t : CStarTerm r) :
    t.eval (CStarMatrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (fun k ↦ CStarMatrix.ofMatrix (a k)) =
      CStarMatrix.ofMatrix (evalTermMat m a t) := by
  let Φ := CStarMatrix.ofMatrixStarAlgEquiv (n := Fin (m + 1)) (A := ℂ)
  induction t with
  | var _ => rfl
  | zero => exact (map_zero Φ).symm
  | one => exact (map_one Φ).symm
  | add _ _ ih₁ ih₂ => rw [CStarTerm.eval_add, ih₁, ih₂]; exact (map_add Φ _ _).symm
  | neg _ ih => rw [CStarTerm.eval_neg, ih]; exact (map_neg Φ _).symm
  | mul _ _ ih₁ ih₂ => rw [CStarTerm.eval_mul, ih₁, ih₂]; exact (map_mul Φ _ _).symm
  | star _ ih => rw [CStarTerm.eval_star, ih]; exact (map_star Φ _).symm
  | smul c _ ih => rw [CStarTerm.eval_smul, ih]; exact (map_smul Φ c _).symm

private lemma evalMatrix_hsNorm_eq (m : ℕ) {r : ℕ} (t : CStarTerm r)
    (a : Fin r → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    (TracialMatrixFormula.hsNorm t).evalMatrix m a = hsNorm (evalTermMat m a t) := by
  rw [TracialMatrixFormula.evalMatrix_hsNorm, cstarMatrix_eval_eq_ofMatrix, Equiv.symm_apply_apply]

private def termScale : {r : ℕ} → CStarTerm r → ℝ
  | _, .var _ | _, .zero | _, .one => 1
  | _, .add t₁ t₂ => termScale t₁ + termScale t₂
  | _, .neg t | _, .star t => termScale t
  | _, .mul t₁ t₂ => termScale t₁ * termScale t₂
  | _, .smul c t => (‖c‖ + 1) * termScale t

private lemma one_le_termScale {r : ℕ} (t : CStarTerm r) : 1 ≤ termScale t := by
  induction t with
  | var _ | zero | one => simp only [termScale, le_refl]
  | add _ _ ih₁ ih₂ => simp only [termScale]; linarith
  | neg _ ih | star _ ih => simpa only [termScale] using ih
  | mul _ _ ih₁ ih₂ => simp only [termScale]; exact one_le_mul_of_one_le_of_one_le ih₁ ih₂
  | smul c _ ih =>
    simp only [termScale]; exact one_le_mul_of_one_le_of_one_le (by linarith [norm_nonneg c]) ih

private lemma opNorm_evalTermMat_le_termScale (m : ℕ) {r : ℕ}
    {a : Fin r → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} (ha : ∀ i, opNorm (a i) ≤ 1)
    (t : CStarTerm r) : opNorm (evalTermMat m a t) ≤ termScale t := by
  induction t with
  | var i => simpa only [evalTermMat, termScale] using ha i
  | zero => simp only [evalTermMat, termScale, opNorm_zero']; exact zero_le_one
  | one => simp only [evalTermMat, termScale, opNorm_one (Nat.succ_pos m), le_refl]
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [evalTermMat, termScale]; exact (opNorm_add_le' _ _).trans (add_le_add ih₁ ih₂)
  | neg t ih => simpa only [evalTermMat, termScale, opNorm_neg'] using ih
  | mul t₁ t₂ ih₁ ih₂ =>
    simp only [evalTermMat, termScale]
    exact (opNorm_mul_le' _ _).trans (mul_le_mul ih₁ ih₂ (opNorm_nonneg' _)
      (by linarith [one_le_termScale t₁]))
  | star t ih => simpa only [evalTermMat, termScale, opNorm_conjTranspose'] using ih
  | smul c t ih =>
    simp only [evalTermMat, opNorm_smul', termScale]
    exact mul_le_mul (by linarith) ih (opNorm_nonneg' _) (by linarith [norm_nonneg c])

private lemma hsNorm_evalTermMat_le_bound (m : ℕ) {r : ℕ}
    {a : Fin r → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} (ha : ∀ i, opNorm (a i) ≤ 1)
    (t : CStarTerm r) : hsNorm (evalTermMat m a t) ≤ t.bound := by
  refine (hsNorm_le_opNorm _).trans ?_
  rw [opNorm_eq_cstarMatrix, ← cstarMatrix_eval_eq_ofMatrix]
  exact t.norm_eval_le_bound (CStarMatrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    fun k ↦ by rw [← opNorm_eq_cstarMatrix]; exact ha k

private lemma appendTermStep {c k l m n' : ℕ} {δ : ℝ} {k_tot : ℕ} (hk : k_tot = k + 1)
    {a₀ : Fin c → Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ}
    {b₀ : Fin c → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    {a₁ : Fin (c + k) → Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ}
    {b₁ : Fin (c + k) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (ha₁ : ∀ i, opNorm (a₁ i) ≤ 1) (hb₁ : ∀ i, opNorm (b₁ i) ≤ 1)
    (hagr : ∀ j : Fin c, a₁ (Fin.castAdd k j) = a₀ j ∧ b₁ (Fin.castAdd k j) = b₀ j)
    (strat : MatrixHSDuplicatorStrategy (l + 1) (m + 1) δ (1 + n') a₁ b₁)
    (x : Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ) (hx : opNorm x ≤ 1) :
    ∃ (a' : Fin (c + k_tot) → Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ)
      (b' : Fin (c + k_tot) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
      (idx : Fin (c + k_tot)) (y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ),
      (∀ i, opNorm (a' i) ≤ 1) ∧ (∀ i, opNorm (b' i) ≤ 1) ∧
      (∀ j : Fin c, a' (Fin.castAdd k_tot j) = a₀ j ∧ b' (Fin.castAdd k_tot j) = b₀ j) ∧
      Nonempty (MatrixHSDuplicatorStrategy (l + 1) (m + 1) δ n' a' b') ∧
      a' idx = x ∧ b' idx = y ∧
      MatrixNormPayoff (fun _ ↦ hsNorm) (Fin.snoc a₁ x) (Fin.snoc b₁ y) δ := by
  rcases castRounds (Nat.add_comm 1 n') strat with
    ⟨_, _, _, _, _, _⟩ | ⟨forth, _, hforth, _, fcont, _⟩
  let e : Fin (c + k_tot) → Fin ((c + k) + 1) := Fin.cast (by omega)
  let a' := Fin.snoc a₁ x ∘ e
  let b' := Fin.snoc b₁ (forth x) ∘ e
  let idx : Fin (c + k_tot) := Fin.cast (by omega) (Fin.last (c + k))
  have he_last : e idx = Fin.last (c + k) := Fin.ext rfl
  refine ⟨a', b', idx, forth x, fun i ↦ opNorm_fin_snoc_le_one ha₁ hx (e i),
    fun i ↦ opNorm_fin_snoc_le_one hb₁ (hforth x hx) (e i), fun j ↦ ?_,
    ⟨restrictStrategy e (fcont x hx)⟩, ?_, ?_, zeroPayoff (fcont x hx)⟩
  · have he : e (Fin.castAdd k_tot j) = (Fin.castAdd k j).castSucc := Fin.ext rfl
    simp only [a', b', Function.comp_apply, he, Fin.snoc_castSucc]
    exact hagr j
  · simp only [a', Function.comp_apply, he_last, Fin.snoc_last]
  · simp only [b', Function.comp_apply, he_last, Fin.snoc_last]

private def TermSimProp {r : ℕ} (t : CStarTerm r) (k : ℕ) (δ₀ η : ℝ) : Prop :=
  ∀ (c l m n' : ℕ) (f : Fin r → Fin c) {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
    ∀ (a : Fin c → Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ)
      (b : Fin c → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ),
      (∀ i, opNorm (a i) ≤ 1) → (∀ i, opNorm (b i) ≤ 1) →
      Nonempty (MatrixHSDuplicatorStrategy (l + 1) (m + 1) δ (k + n') a b) →
      ∃ (a' : Fin (c + k) → Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ)
        (b' : Fin (c + k) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
        (idx : Fin (c + k)),
        (∀ i, opNorm (a' i) ≤ 1) ∧ (∀ i, opNorm (b' i) ≤ 1) ∧
        (∀ i : Fin c, a' (Fin.castAdd k i) = a i ∧ b' (Fin.castAdd k i) = b i) ∧
        Nonempty (MatrixHSDuplicatorStrategy (l + 1) (m + 1) δ n' a' b') ∧
        a' idx = ((termScale t)⁻¹ : ℝ) • evalTermMat l (a ∘ f) t ∧
        hsNorm (b' idx - ((termScale t)⁻¹ : ℝ) • evalTermMat m (b ∘ f) t) ≤ η

private lemma binarySimPrefix {r c l m n' k₁ k₂ : ℕ} {δ₁ δ₂ η₁ η₂ δ : ℝ}
    {t₁ t₂ : CStarTerm r} (f : Fin r → Fin c) (hδpos : 0 < δ)
    (hδ₁ : δ ≤ δ₁) (hδ₂ : δ ≤ δ₂)
    (hsim₁ : TermSimProp t₁ k₁ δ₁ η₁) (hsim₂ : TermSimProp t₂ k₂ δ₂ η₂)
    {a : Fin c → Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ}
    {b : Fin c → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (ha : ∀ i, opNorm (a i) ≤ 1) (hb : ∀ i, opNorm (b i) ≤ 1)
    (strat : MatrixHSDuplicatorStrategy (l + 1) (m + 1) δ ((k₁ + k₂ + 1) + n') a b) :
    ∃ (a₂ : Fin (c + (k₁ + k₂)) → Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ)
      (b₂ : Fin (c + (k₁ + k₂)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
      (idx₁ idx₂ : Fin (c + (k₁ + k₂))),
      (∀ i, opNorm (a₂ i) ≤ 1) ∧ (∀ i, opNorm (b₂ i) ≤ 1) ∧
      (∀ j : Fin c, a₂ (Fin.castAdd (k₁ + k₂) j) = a j ∧ b₂ (Fin.castAdd (k₁ + k₂) j) = b j) ∧
      Nonempty (MatrixHSDuplicatorStrategy (l + 1) (m + 1) δ (1 + n') a₂ b₂) ∧
      a₂ idx₁ = ((termScale t₁)⁻¹ : ℝ) • evalTermMat l (a ∘ f) t₁ ∧
      a₂ idx₂ = ((termScale t₂)⁻¹ : ℝ) • evalTermMat l (a ∘ f) t₂ ∧
      hsNorm (b₂ idx₁ - ((termScale t₁)⁻¹ : ℝ) • evalTermMat m (b ∘ f) t₁) ≤ η₁ ∧
      hsNorm (b₂ idx₂ - ((termScale t₂)⁻¹ : ℝ) • evalTermMat m (b ∘ f) t₂) ≤ η₂ := by
  obtain ⟨a₁, b₁, i₁, ha₁, hb₁, hagr₁, ⟨strat₁⟩, ha_eq₁, hb_err₁⟩ :=
    hsim₁ c l m (k₂ + 1 + n') f hδpos hδ₁ a b ha hb ⟨castRounds (by omega) strat⟩
  obtain ⟨a₂, b₂, i₂, ha₂, hb₂, hagr₂, ⟨strat₂⟩, ha_eq₂, hb_err₂⟩ :=
    hsim₂ (c + k₁) l m (1 + n') (Fin.castAdd k₁ ∘ f) hδpos hδ₂ a₁ b₁ ha₁ hb₁
      ⟨castRounds (by omega) strat₁⟩
  let e₁₂ : Fin (c + (k₁ + k₂)) → Fin ((c + k₁) + k₂) := Fin.cast (Nat.add_assoc c k₁ k₂).symm
  let idx₁ : Fin (c + (k₁ + k₂)) := Fin.cast (Nat.add_assoc c k₁ k₂) (Fin.castAdd k₂ i₁)
  let idx₂ : Fin (c + (k₁ + k₂)) := Fin.cast (Nat.add_assoc c k₁ k₂) i₂
  have he₁ : e₁₂ idx₁ = Fin.castAdd k₂ i₁ := Fin.ext rfl
  have he₂ : e₁₂ idx₂ = i₂ := Fin.ext rfl
  have ha₁_comp : a₁ ∘ (Fin.castAdd k₁ ∘ f) = a ∘ f := funext fun i ↦ (hagr₁ (f i)).1
  have hb₁_comp : b₁ ∘ (Fin.castAdd k₁ ∘ f) = b ∘ f := funext fun i ↦ (hagr₁ (f i)).2
  rw [ha₁_comp] at ha_eq₂; rw [hb₁_comp] at hb_err₂
  refine ⟨a₂ ∘ e₁₂, b₂ ∘ e₁₂, idx₁, idx₂, fun i ↦ ha₂ (e₁₂ i), fun i ↦ hb₂ (e₁₂ i),
    fun j ↦ ?_, ⟨restrictStrategy e₁₂ strat₂⟩, ?_, ?_, ?_, ?_⟩
  · have he : e₁₂ (Fin.castAdd (k₁ + k₂) j) = Fin.castAdd k₂ (Fin.castAdd k₁ j) := Fin.ext rfl
    simp only [Function.comp_apply, he]
    exact ⟨(hagr₂ _).1.trans (hagr₁ j).1, (hagr₂ _).2.trans (hagr₁ j).2⟩
  · simp only [Function.comp_apply, he₁, (hagr₂ i₁).1, ha_eq₁]
  · simp only [Function.comp_apply, he₂, ha_eq₂]
  · simp only [Function.comp_apply, he₁, (hagr₂ i₁).2, hb_err₁]
  · simp only [Function.comp_apply, he₂, hb_err₂]

private lemma term_duplicator_sim {r : ℕ} (t : CStarTerm r) {η : ℝ} (hη : 0 < η) :
    ∃ (k : ℕ) (δ₀ : ℝ), 0 < δ₀ ∧ TermSimProp t k δ₀ η := by
  induction t generalizing η with
  | var i =>
    refine ⟨0, 1, zero_lt_one, fun c l m n' f {δ} _ _ a b ha hb ⟨strat⟩ ↦
      ⟨a, b, f i, ha, hb, fun _ ↦ ⟨rfl, rfl⟩, ⟨castRounds (Nat.zero_add n') strat⟩,
        by simp [termScale, evalTermMat], ?_⟩⟩
    simp only [termScale, inv_one, one_smul, evalTermMat, Function.comp_apply, sub_self,
      hsNorm_zero']
    exact hη.le
  | zero =>
    refine ⟨1, η, hη, fun c l m n' f {δ} _ hδ a b ha hb ⟨strat⟩ ↦ ?_⟩
    have h0 : opNorm (0 : Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ) ≤ 1 := by
      rw [opNorm_zero']; exact zero_le_one
    obtain ⟨a', b', idx, y, ha', hb', hagr, hst, ha_eq, hb_eq, hpay⟩ :=
      appendTermStep (k := 0) rfl ha hb (fun _ ↦ ⟨rfl, rfl⟩) strat 0 h0
    have hy : hsNorm y ≤ δ := by
      have h1 := hpay.1 (Fin.last (c + 0))
      dsimp only at h1
      simp only [Fin.snoc_last, hsNorm_zero', zero_sub, abs_neg,
        abs_of_nonneg (hsNorm_nonneg' _)] at h1
      exact h1
    refine ⟨a', b', idx, ha', hb', hagr, hst, ?_, ?_⟩
    · simp [ha_eq, termScale, evalTermMat]
    · simp only [hb_eq, termScale, evalTermMat, smul_zero, sub_zero]; exact hy.trans hδ
  | one =>
    obtain ⟨δ₁, hδ₁, hstab⟩ := hsNorm_sub_one_le_of_near_idem_hermitian hη
    refine ⟨1, δ₁, hδ₁, fun c l m n' f {δ} _ hδ a b ha hb ⟨strat⟩ ↦ ?_⟩
    have h1l : opNorm (1 : Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ) ≤ 1 := by
      rw [opNorm_one (Nat.succ_pos l)]
    obtain ⟨a', b', idx, y, ha', hb', hagr, hst, ha_eq, hb_eq, hpay⟩ :=
      appendTermStep (k := 0) rfl ha hb (fun _ ↦ ⟨rfl, rfl⟩) strat 1 h1l
    have hy_op : opNorm y ≤ 1 := by have hidx := hb' idx; rwa [hb_eq] at hidx
    have h_herm : hsNorm (yᴴ - y) ≤ δ₁ := by
      have h := hpay.2.2.2 (Fin.last (c + 0)) (Fin.last (c + 0)); dsimp only at h
      simp only [Fin.snoc_last, Matrix.conjTranspose_one, sub_self, hsNorm_zero', zero_sub,
        abs_neg, abs_of_nonneg (hsNorm_nonneg' _)] at h
      exact h.trans hδ
    have h_idem : hsNorm (y * y - y) ≤ δ₁ := by
      have h := hpay.2.1 (Fin.last (c + 0)) (Fin.last (c + 0)) (Fin.last (c + 0)); dsimp only at h
      simp only [Fin.snoc_last, Matrix.mul_one, sub_self, hsNorm_zero', zero_sub, abs_neg,
        abs_of_nonneg (hsNorm_nonneg' _)] at h
      exact h.trans hδ
    have h_norm : 1 - δ₁ ≤ hsNorm y := by
      have h := hpay.1 (Fin.last (c + 0)); dsimp only at h
      simp only [Fin.snoc_last, hsNorm_one (Nat.succ_pos l)] at h
      linarith [(abs_le.mp h).2]
    refine ⟨a', b', idx, ha', hb', hagr, hst, ?_, ?_⟩
    · simp [ha_eq, termScale, evalTermMat]
    · simp only [hb_eq, termScale, inv_one, one_smul, evalTermMat]
      rw [hsNorm_sub_comm']; exact hstab m y hy_op h_herm h_idem h_norm
  | neg t ih =>
    obtain ⟨k₁, δ₁, hδ₁, hsim₁⟩ := ih (half_pos hη)
    refine ⟨k₁ + 1, min δ₁ (η / 2), lt_min hδ₁ (half_pos hη),
      fun c l m n' f {δ} hδpos hδ a b ha hb ⟨strat⟩ ↦ ?_⟩
    obtain ⟨a₁, b₁, idx₁, ha₁, hb₁, hagr₁, ⟨strat₁⟩, ha_eq₁, hb_err₁⟩ :=
      hsim₁ c l m (1 + n') f hδpos (hδ.trans (min_le_left _ _)) a b ha hb
        ⟨castRounds (Nat.add_assoc k₁ 1 n') strat⟩
    have hx : opNorm (-a₁ idx₁) ≤ 1 := by rw [opNorm_neg']; exact ha₁ idx₁
    obtain ⟨a', b', idx, y, ha', hb', hagr, hst, ha_eq, hb_eq, hpay⟩ :=
      appendTermStep rfl ha₁ hb₁ hagr₁ strat₁ (-a₁ idx₁) hx
    have hlast : hsNorm (y - -b₁ idx₁) ≤ δ := by
      have h := hpay.2.2.1 idx₁.castSucc idx₁.castSucc (Fin.last (c + k₁)) (-1) 0 (by simp)
      dsimp only at h
      simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_smul, add_zero, neg_smul, one_smul,
        sub_self, hsNorm_zero', zero_sub, abs_neg, abs_of_nonneg (hsNorm_nonneg' _)] at h
      rwa [hsNorm_sub_comm']
    refine ⟨a', b', idx, ha', hb', hagr, hst, by simp [ha_eq, ha_eq₁, termScale, evalTermMat],
      ?_⟩
    simp only [hb_eq, termScale, evalTermMat, smul_neg]
    have hsp : y - -(((termScale t)⁻¹ : ℝ) • evalTermMat m (b ∘ f) t) =
        (y - -b₁ idx₁) + -(b₁ idx₁ - ((termScale t)⁻¹ : ℝ) • evalTermMat m (b ∘ f) t) := by abel
    have htri := hsNorm_add_le (y - -b₁ idx₁)
      (-(b₁ idx₁ - ((termScale t)⁻¹ : ℝ) • evalTermMat m (b ∘ f) t))
    rw [← hsp, hsNorm_neg'] at htri; linarith [hδ.trans (min_le_right _ _)]
  | star t ih =>
    obtain ⟨k₁, δ₁, hδ₁, hsim₁⟩ := ih (half_pos hη)
    refine ⟨k₁ + 1, min δ₁ (η / 2), lt_min hδ₁ (half_pos hη),
      fun c l m n' f {δ} hδpos hδ a b ha hb ⟨strat⟩ ↦ ?_⟩
    obtain ⟨a₁, b₁, idx₁, ha₁, hb₁, hagr₁, ⟨strat₁⟩, ha_eq₁, hb_err₁⟩ :=
      hsim₁ c l m (1 + n') f hδpos (hδ.trans (min_le_left _ _)) a b ha hb
        ⟨castRounds (Nat.add_assoc k₁ 1 n') strat⟩
    have hx : opNorm (a₁ idx₁)ᴴ ≤ 1 := by rw [opNorm_conjTranspose']; exact ha₁ idx₁
    obtain ⟨a', b', idx, y, ha', hb', hagr, hst, ha_eq, hb_eq, hpay⟩ :=
      appendTermStep rfl ha₁ hb₁ hagr₁ strat₁ (a₁ idx₁)ᴴ hx
    have hlast : hsNorm (y - (b₁ idx₁)ᴴ) ≤ δ := by
      have h := hpay.2.2.2 idx₁.castSucc (Fin.last (c + k₁)); dsimp only at h
      simp only [Fin.snoc_castSucc, Fin.snoc_last, sub_self, hsNorm_zero', zero_sub, abs_neg,
        abs_of_nonneg (hsNorm_nonneg' _)] at h
      rwa [hsNorm_sub_comm']
    refine ⟨a', b', idx, ha', hb', hagr, hst,
      by simp only [ha_eq, ha_eq₁, termScale, evalTermMat, Matrix.conjTranspose_smul, star_trivial],
      ?_⟩
    simp only [hb_eq, termScale, evalTermMat]
    have hconj : ((termScale t)⁻¹ : ℝ) • (evalTermMat m (b ∘ f) t)ᴴ =
        (((termScale t)⁻¹ : ℝ) • evalTermMat m (b ∘ f) t)ᴴ := by simp [Matrix.conjTranspose_smul]
    have hsp : y - ((termScale t)⁻¹ : ℝ) • (evalTermMat m (b ∘ f) t)ᴴ =
        (y - (b₁ idx₁)ᴴ) + (b₁ idx₁ - ((termScale t)⁻¹ : ℝ) • evalTermMat m (b ∘ f) t)ᴴ := by
      rw [hconj, Matrix.conjTranspose_sub]; abel
    have htri := hsNorm_add_le (y - (b₁ idx₁)ᴴ)
      ((b₁ idx₁ - ((termScale t)⁻¹ : ℝ) • evalTermMat m (b ∘ f) t)ᴴ)
    rw [← hsp, hsNorm_star] at htri; linarith [hδ.trans (min_le_right _ _)]
  | smul sc t ih =>
    obtain ⟨k₁, δ₁, hδ₁, hsim₁⟩ := ih (half_pos hη)
    refine ⟨k₁ + 1, min δ₁ (η / 2), lt_min hδ₁ (half_pos hη),
      fun c l m n' f {δ} hδpos hδ a b ha hb ⟨strat⟩ ↦ ?_⟩
    obtain ⟨a₁, b₁, idx₁, ha₁, hb₁, hagr₁, ⟨strat₁⟩, ha_eq₁, hb_err₁⟩ :=
      hsim₁ c l m (1 + n') f hδpos (hδ.trans (min_le_left _ _)) a b ha hb
        ⟨castRounds (Nat.add_assoc k₁ 1 n') strat⟩
    let R : ℝ := ‖sc‖ + 1
    have hR_pos : 0 < R := by dsimp [R]; linarith [norm_nonneg sc]
    let c' : ℂ := sc / (R : ℂ)
    have hc'_norm : ‖c'‖ ≤ 1 := by
      dsimp [c', R]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
      exact (div_le_one hR_pos).mpr (by linarith)
    have hx : opNorm (c' • a₁ idx₁) ≤ 1 := by
      rw [opNorm_smul']
      exact (mul_le_mul hc'_norm (ha₁ idx₁) (opNorm_nonneg' _) zero_le_one).trans_eq (one_mul _)
    obtain ⟨a', b', idx, y, ha', hb', hagr, hst, ha_eq, hb_eq, hpay⟩ :=
      appendTermStep rfl ha₁ hb₁ hagr₁ strat₁ (c' • a₁ idx₁) hx
    have hlast : hsNorm (y - c' • b₁ idx₁) ≤ δ := by
      have h := hpay.2.2.1 idx₁.castSucc idx₁.castSucc (Fin.last (c + k₁)) c' 0
        (max_le hc'_norm (by simp))
      dsimp only at h
      simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_smul, add_zero, sub_self, hsNorm_zero',
        zero_sub, abs_neg, abs_of_nonneg (hsNorm_nonneg' _)] at h
      rwa [hsNorm_sub_comm']
    have hsm_mul : c' * (((termScale t)⁻¹ : ℝ) : ℂ) = (((R * termScale t)⁻¹ : ℝ) : ℂ) * sc := by
      dsimp [c']; push_cast; rw [mul_inv]; ring
    refine ⟨a', b', idx, ha', hb', hagr, hst, ?_, ?_⟩
    · simp only [ha_eq, ha_eq₁, termScale, evalTermMat]
      rw [← algebraMap_smul ℂ ((termScale t)⁻¹), ← algebraMap_smul ℂ ((R * termScale t)⁻¹)]
      simp only [Complex.coe_algebraMap, R, smul_smul, hsm_mul]
    · simp only [hb_eq, termScale, evalTermMat]
      have hsm_eq : ((R * termScale t)⁻¹ : ℝ) • (sc • evalTermMat m (b ∘ f) t) =
          c' • (((termScale t)⁻¹ : ℝ) • evalTermMat m (b ∘ f) t) := by
        rw [← algebraMap_smul ℂ ((R * termScale t)⁻¹), ← algebraMap_smul ℂ ((termScale t)⁻¹)]
        simp only [Complex.coe_algebraMap, smul_smul, hsm_mul]
      have hsp : y - ((R * termScale t)⁻¹ : ℝ) • (sc • evalTermMat m (b ∘ f) t) =
          (y - c' • b₁ idx₁) +
            c' • (b₁ idx₁ - ((termScale t)⁻¹ : ℝ) • evalTermMat m (b ∘ f) t) := by
        rw [hsm_eq, smul_sub]; abel
      have htri := hsNorm_add_le (y - c' • b₁ idx₁)
        (c' • (b₁ idx₁ - ((termScale t)⁻¹ : ℝ) • evalTermMat m (b ∘ f) t))
      rw [← hsp, hsNorm_smul] at htri
      have hmul := (mul_le_mul hc'_norm hb_err₁ (hsNorm_nonneg' _) zero_le_one).trans_eq (one_mul _)
      linarith [hδ.trans (min_le_right _ _)]
  | add t₁ t₂ ih₁ ih₂ =>
    obtain ⟨k₁, δ₁, hδ₁, hsim₁⟩ := ih₁ (η := η / 3) (by positivity)
    obtain ⟨k₂, δ₂, hδ₂, hsim₂⟩ := ih₂ (η := η / 3) (by positivity)
    refine ⟨k₁ + k₂ + 1, min δ₁ (min δ₂ (η / 3)),
      lt_min hδ₁ (lt_min hδ₂ (by positivity)),
      fun c l m n' f {δ} hδpos hδ a b ha hb ⟨strat⟩ ↦ ?_⟩
    have hδη : δ ≤ η / 3 := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨a₂, b₂, idx₁, idx₂, ha₂, hb₂, hagr₁₂, ⟨strat₂⟩, ha_eq₁, ha_eq₂, hb_err₁, hb_err₂⟩ :=
      binarySimPrefix f hδpos (hδ.trans (min_le_left _ _))
        (hδ.trans ((min_le_right _ _).trans (min_le_left _ _)))
        hsim₁ hsim₂ ha hb strat
    let s₁ := termScale t₁
    let s₂ := termScale t₂
    have hs₁ : 1 ≤ s₁ := one_le_termScale t₁
    have hs₂ : 1 ≤ s₂ := one_le_termScale t₂
    let w₁ : ℂ := ((s₁ / (s₁ + s₂) : ℝ) : ℂ)
    let w₂ : ℂ := ((s₂ / (s₁ + s₂) : ℝ) : ℂ)
    have hw₁ : ‖w₁‖ ≤ 1 := by
      dsimp [w₁]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact (div_le_one (by linarith)).mpr (by linarith)
    have hw₂ : ‖w₂‖ ≤ 1 := by
      dsimp [w₂]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact (div_le_one (by linarith)).mpr (by linarith)
    let x := w₁ • a₂ idx₁ + w₂ • a₂ idx₂
    have hx : opNorm x ≤ 1 := by
      have h1 : opNorm (w₁ • a₂ idx₁) ≤ s₁ / (s₁ + s₂) := by
        rw [opNorm_smul', show ‖w₁‖ = s₁ / (s₁ + s₂) by
          dsimp [w₁]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
        exact mul_le_of_le_one_right (by positivity) (ha₂ idx₁)
      have h2 : opNorm (w₂ • a₂ idx₂) ≤ s₂ / (s₁ + s₂) := by
        rw [opNorm_smul', show ‖w₂‖ = s₂ / (s₁ + s₂) by
          dsimp [w₂]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
        exact mul_le_of_le_one_right (by positivity) (ha₂ idx₂)
      have hsum1 : s₁ / (s₁ + s₂) + s₂ / (s₁ + s₂) = 1 := by rw [← add_div, div_self (by linarith)]
      linarith [opNorm_add_le' (w₁ • a₂ idx₁) (w₂ • a₂ idx₂)]
    obtain ⟨a', b', idx, y, ha', hb', hagr, hst, ha_eq, hb_eq, hpay⟩ :=
      appendTermStep rfl ha₂ hb₂ hagr₁₂ strat₂ x hx
    have hlast : hsNorm (y - (w₁ • b₂ idx₁ + w₂ • b₂ idx₂)) ≤ δ := by
      have h := hpay.2.2.1 idx₁.castSucc idx₂.castSucc (Fin.last (c + (k₁ + k₂))) w₁ w₂
        (max_le hw₁ hw₂)
      dsimp only at h
      simp only [Fin.snoc_castSucc, Fin.snoc_last, x, sub_self, hsNorm_zero', zero_sub, abs_neg,
        abs_of_nonneg (hsNorm_nonneg' _)] at h
      rwa [hsNorm_sub_comm']
    have hs1 : s₁ ≠ 0 := by linarith
    have hs2 : s₂ ≠ 0 := by linarith
    have hs12 : s₁ + s₂ ≠ 0 := by linarith
    have hc1 : w₁ * ((s₁⁻¹ : ℝ) : ℂ) = (((s₁ + s₂)⁻¹ : ℝ) : ℂ) := by
      dsimp [w₁]; exact_mod_cast (by field_simp [hs1, hs12] : s₁ / (s₁ + s₂) * s₁⁻¹ = (s₁ + s₂)⁻¹)
    have hc2 : w₂ * ((s₂⁻¹ : ℝ) : ℂ) = (((s₁ + s₂)⁻¹ : ℝ) : ℂ) := by
      dsimp [w₂]; exact_mod_cast (by field_simp [hs2, hs12] : s₂ / (s₁ + s₂) * s₂⁻¹ = (s₁ + s₂)⁻¹)
    refine ⟨a', b', idx, ha', hb', hagr, hst, ?_, ?_⟩
    · simp only [ha_eq, x, ha_eq₁, ha_eq₂, termScale, evalTermMat]
      rw [← algebraMap_smul ℂ s₁⁻¹, ← algebraMap_smul ℂ s₂⁻¹, ← algebraMap_smul ℂ (s₁ + s₂)⁻¹]
      simp only [Complex.coe_algebraMap, smul_smul, smul_add, hc1, hc2]
    · simp only [hb_eq, termScale, evalTermMat]
      have hrhs : ((s₁ + s₂)⁻¹ : ℝ) • (evalTermMat m (b ∘ f) t₁ + evalTermMat m (b ∘ f) t₂) =
          w₁ • ((s₁⁻¹ : ℝ) • evalTermMat m (b ∘ f) t₁) +
            w₂ • ((s₂⁻¹ : ℝ) • evalTermMat m (b ∘ f) t₂) := by
        rw [← algebraMap_smul ℂ s₁⁻¹, ← algebraMap_smul ℂ s₂⁻¹, ← algebraMap_smul ℂ (s₁ + s₂)⁻¹]
        simp only [Complex.coe_algebraMap, smul_smul, smul_add, hc1, hc2]
      have hsp : y - ((s₁ + s₂)⁻¹ : ℝ) • (evalTermMat m (b ∘ f) t₁ + evalTermMat m (b ∘ f) t₂) =
          (y - (w₁ • b₂ idx₁ + w₂ • b₂ idx₂)) +
            (w₁ • (b₂ idx₁ - (s₁⁻¹ : ℝ) • evalTermMat m (b ∘ f) t₁) +
              w₂ • (b₂ idx₂ - (s₂⁻¹ : ℝ) • evalTermMat m (b ∘ f) t₂)) := by
        rw [hrhs, smul_sub, smul_sub]; abel
      rw [hsp]
      have htri1 := hsNorm_add_le (y - (w₁ • b₂ idx₁ + w₂ • b₂ idx₂))
        (w₁ • (b₂ idx₁ - (s₁⁻¹ : ℝ) • evalTermMat m (b ∘ f) t₁) +
          w₂ • (b₂ idx₂ - (s₂⁻¹ : ℝ) • evalTermMat m (b ∘ f) t₂))
      have htri2 := hsNorm_add_le (w₁ • (b₂ idx₁ - (s₁⁻¹ : ℝ) • evalTermMat m (b ∘ f) t₁))
        (w₂ • (b₂ idx₂ - (s₂⁻¹ : ℝ) • evalTermMat m (b ∘ f) t₂))
      rw [hsNorm_smul, hsNorm_smul] at htri2
      have hm1 := (mul_le_mul hw₁ hb_err₁ (hsNorm_nonneg' _) zero_le_one).trans_eq (one_mul _)
      have hm2 := (mul_le_mul hw₂ hb_err₂ (hsNorm_nonneg' _) zero_le_one).trans_eq (one_mul _)
      linarith
  | mul t₁ t₂ ih₁ ih₂ =>
    obtain ⟨k₁, δ₁, hδ₁, hsim₁⟩ := ih₁ (η := η / 3) (by positivity)
    obtain ⟨k₂, δ₂, hδ₂, hsim₂⟩ := ih₂ (η := η / 3) (by positivity)
    refine ⟨k₁ + k₂ + 1, min δ₁ (min δ₂ (η / 3)),
      lt_min hδ₁ (lt_min hδ₂ (by positivity)),
      fun c l m n' f {δ} hδpos hδ a b ha hb ⟨strat⟩ ↦ ?_⟩
    have hδη : δ ≤ η / 3 := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨a₂, b₂, idx₁, idx₂, ha₂, hb₂, hagr₁₂, ⟨strat₂⟩, ha_eq₁, ha_eq₂, hb_err₁, hb_err₂⟩ :=
      binarySimPrefix f hδpos (hδ.trans (min_le_left _ _))
        (hδ.trans ((min_le_right _ _).trans (min_le_left _ _)))
        hsim₁ hsim₂ ha hb strat
    let s₁ := termScale t₁
    let s₂ := termScale t₂
    have _hs₁ : 1 ≤ s₁ := one_le_termScale t₁
    have hs₂ : 1 ≤ s₂ := one_le_termScale t₂
    let x := a₂ idx₁ * a₂ idx₂
    have hx : opNorm x ≤ 1 := (opNorm_mul_le' _ _).trans
      ((mul_le_mul (ha₂ idx₁) (ha₂ idx₂) (opNorm_nonneg' _) zero_le_one).trans_eq (one_mul _))
    obtain ⟨a', b', idx, y, ha', hb', hagr, hst, ha_eq, hb_eq, hpay⟩ :=
      appendTermStep rfl ha₂ hb₂ hagr₁₂ strat₂ x hx
    have hlast : hsNorm (y - b₂ idx₁ * b₂ idx₂) ≤ δ := by
      have h := hpay.2.1 idx₁.castSucc idx₂.castSucc (Fin.last (c + (k₁ + k₂)))
      dsimp only at h
      simp only [Fin.snoc_castSucc, Fin.snoc_last, x, sub_self, hsNorm_zero', zero_sub, abs_neg,
        abs_of_nonneg (hsNorm_nonneg' _)] at h
      rwa [hsNorm_sub_comm']
    refine ⟨a', b', idx, ha', hb', hagr, hst, ?_, ?_⟩
    · simp only [ha_eq, x, ha_eq₁, ha_eq₂, termScale, evalTermMat]
      rw [← algebraMap_smul ℂ s₁⁻¹, ← algebraMap_smul ℂ s₂⁻¹, ← algebraMap_smul ℂ (s₁ * s₂)⁻¹]
      simp only [Complex.coe_algebraMap, smul_mul_smul_comm]
      congr 1; exact_mod_cast (by rw [mul_inv, mul_comm] : s₁⁻¹ * s₂⁻¹ = (s₁ * s₂)⁻¹)
    · simp only [hb_eq, termScale, evalTermMat]
      let u₀ := (s₁⁻¹ : ℝ) • evalTermMat m (b ∘ f) t₁
      let v₀ := (s₂⁻¹ : ℝ) • evalTermMat m (b ∘ f) t₂
      have huv₀ : ((s₁ * s₂)⁻¹ : ℝ) • (evalTermMat m (b ∘ f) t₁ * evalTermMat m (b ∘ f) t₂) =
          u₀ * v₀ := by
        dsimp only [u₀, v₀]
        rw [← algebraMap_smul ℂ s₁⁻¹, ← algebraMap_smul ℂ s₂⁻¹, ← algebraMap_smul ℂ (s₁ * s₂)⁻¹]
        simp only [Complex.coe_algebraMap, smul_mul_smul_comm]
        congr 1; exact_mod_cast (by rw [mul_inv, mul_comm] : (s₁ * s₂)⁻¹ = s₁⁻¹ * s₂⁻¹)
      have hv₀_op : opNorm v₀ ≤ 1 := by
        dsimp [v₀]
        rw [← algebraMap_smul ℂ s₂⁻¹, Complex.coe_algebraMap,
          opNorm_smul', Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hbd := opNorm_evalTermMat_le_termScale m (fun i ↦ hb (f i)) t₂
        calc s₂⁻¹ * opNorm (evalTermMat m (b ∘ f) t₂) ≤ s₂⁻¹ * s₂ :=
              mul_le_mul_of_nonneg_left hbd (by positivity)
          _ = 1 := inv_mul_cancel₀ (by linarith)
      have hsp : y - u₀ * v₀ =
          (y - b₂ idx₁ * b₂ idx₂) + (b₂ idx₁ * (b₂ idx₂ - v₀) + (b₂ idx₁ - u₀) * v₀) := by
        rw [Matrix.mul_sub, Matrix.sub_mul]; abel
      rw [huv₀, hsp]
      have h1 : hsNorm (b₂ idx₁ * (b₂ idx₂ - v₀)) ≤ η / 3 := (hsNorm_mul_left_le _ _).trans
        ((mul_le_mul (hb₂ idx₁) hb_err₂ (hsNorm_nonneg' _) zero_le_one).trans_eq (one_mul _))
      have h2 : hsNorm ((b₂ idx₁ - u₀) * v₀) ≤ η / 3 := (hsNorm_mul_right_le _ _).trans
        ((mul_le_mul hb_err₁ hv₀_op (opNorm_nonneg' _) (by linarith)).trans_eq (mul_one _))
      linarith [hsNorm_add_le (y - b₂ idx₁ * b₂ idx₂)
        (b₂ idx₁ * (b₂ idx₂ - v₀) + (b₂ idx₁ - u₀) * v₀),
        hsNorm_add_le (b₂ idx₁ * (b₂ idx₂ - v₀)) ((b₂ idx₁ - u₀) * v₀)]

private def consToSnocEquiv (r : ℕ) : Fin (r + 1) ≃ Fin (r + 1) where
  toFun := Fin.lastCases 0 Fin.succ
  invFun := Fin.cases (Fin.last r) Fin.castSucc
  left_inv := Fin.lastCases (by simp) (fun i ↦ by simp)
  right_inv := Fin.cases (by simp) (fun i ↦ by simp)

private lemma snoc_comp_consToSnocEquiv_symm {r : ℕ} {α : Type*} (a : Fin r → α) (x : α) :
    Fin.snoc a x ∘ (consToSnocEquiv r).symm = Fin.cons x a := by
  ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [consToSnocEquiv]

private def restrictToCons {l m k r : ℕ} {ε : ℝ}
    {a : Fin r → Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ}
    {b : Fin r → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    {x : Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ}
    {y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (s : MatrixHSDuplicatorStrategy (l + 1) (m + 1) ε k (Fin.snoc a x) (Fin.snoc b y)) :
    MatrixHSDuplicatorStrategy (l + 1) (m + 1) ε k (Fin.cons x a) (Fin.cons y b) := by
  rw [← snoc_comp_consToSnocEquiv_symm a x, ← snoc_comp_consToSnocEquiv_symm b y]
  exact restrictStrategy (consToSnocEquiv r).symm s

private lemma evalBall_ne {r : ℕ} (ψ : TracialMatrixFormula (r + 1)) (d : ℕ)
    (ρ : Fin r → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) :
    ((fun x ↦ ψ.evalMatrix d (Fin.cons x ρ)) '' {x | opNorm x ≤ 1}).Nonempty :=
  ⟨_, 0, by rw [Set.mem_ofPred_eq, opNorm_zero']; exact zero_le_one, rfl⟩

private lemma bddAbove_evalMatrix_unitBall {r : ℕ} (ψ : TracialMatrixFormula (r + 1))
    (d : ℕ) {ρ : Fin r → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hρ : ∀ i, opNorm (ρ i) ≤ 1) :
    BddAbove ((fun x ↦ ψ.evalMatrix d (Fin.cons x ρ)) '' {x | opNorm x ≤ 1}) :=
  ⟨ψ.evalBound, by rintro _ ⟨x, hx, rfl⟩; exact (abs_le.mp
    (ψ.abs_evalMatrix_le_evalBound d (opNorm_fin_cons_le_one hx hρ))).2⟩

private lemma bddBelow_evalMatrix_unitBall {r : ℕ} (ψ : TracialMatrixFormula (r + 1))
    (d : ℕ) {ρ : Fin r → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hρ : ∀ i, opNorm (ρ i) ≤ 1) :
    BddBelow ((fun x ↦ ψ.evalMatrix d (Fin.cons x ρ)) '' {x | opNorm x ≤ 1}) :=
  ⟨-ψ.evalBound, by rintro _ ⟨x, hx, rfl⟩; exact (abs_le.mp
    (ψ.abs_evalMatrix_le_evalBound d (opNorm_fin_cons_le_one hx hρ))).1⟩

private lemma formula_duplicator_close :
    ∀ {r : ℕ} (φ : TracialMatrixFormula r) {ε : ℝ}, 0 < ε →
      ∃ (k : ℕ) (δ : ℝ), 0 < δ ∧
        ∀ (l m : ℕ) (a : Fin r → Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ)
          (b : Fin r → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ),
          (∀ i, opNorm (a i) ≤ 1) → (∀ i, opNorm (b i) ≤ 1) →
          Nonempty (MatrixHSDuplicatorStrategy (l + 1) (m + 1) δ k a b) →
          |φ.evalMatrix l a - φ.evalMatrix m b| ≤ ε
  | r, .hsNorm t, ε, hε => by
    let s := termScale t
    have hs : 1 ≤ s := one_le_termScale t
    let η := ε / (2 * s)
    have hη : 0 < η := div_pos hε (by linarith)
    obtain ⟨k, δ₀, hδ₀, hsim⟩ := term_duplicator_sim t hη
    let δ := min δ₀ η
    have hδ : 0 < δ := lt_min hδ₀ hη
    refine ⟨k, δ, hδ, fun l m a b ha hb ⟨strat⟩ ↦ ?_⟩
    obtain ⟨a', b', idx, _, _, _, ⟨strat'⟩, ha_eq, hb_err⟩ :=
      hsim r l m 0 id hδ (min_le_left _ _) a b ha hb ⟨strat⟩
    have h1 := (zeroPayoff strat').1 idx
    dsimp only at h1
    have ha_id : a' idx = (s⁻¹ : ℝ) • evalTermMat l a t := by
      simpa [s, Function.comp_id] using ha_eq
    have hb_err' : hsNorm (b' idx - (s⁻¹ : ℝ) • evalTermMat m b t) ≤ η := by
      simpa [s, Function.comp_id] using hb_err
    have h2 : |hsNorm (b' idx) - hsNorm ((s⁻¹ : ℝ) • evalTermMat m b t)| ≤ η :=
      (abs_hsNorm_sub_le' _ _).trans hb_err'
    have h_scaled : |hsNorm ((s⁻¹ : ℝ) • evalTermMat l a t) -
        hsNorm ((s⁻¹ : ℝ) • evalTermMat m b t)| ≤ 2 * η := by
      rw [← ha_id]
      have htri := abs_sub_le (hsNorm (a' idx)) (hsNorm (b' idx))
        (hsNorm ((s⁻¹ : ℝ) • evalTermMat m b t))
      have hδ_le : δ ≤ η := min_le_right _ _
      linarith
    rw [← algebraMap_smul ℂ s⁻¹, ← algebraMap_smul ℂ s⁻¹, Complex.coe_algebraMap,
      hsNorm_smul, hsNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < s⁻¹)] at h_scaled
    rw [evalMatrix_hsNorm_eq, evalMatrix_hsNorm_eq]
    calc |hsNorm (evalTermMat l a t) - hsNorm (evalTermMat m b t)|
        = s * (s⁻¹ * |hsNorm (evalTermMat l a t) - hsNorm (evalTermMat m b t)|) := by
          rw [← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul]
      _ ≤ s * (2 * η) := mul_le_mul_of_nonneg_left h_scaled (by linarith)
      _ = ε := by dsimp [η]; field_simp [show s ≠ 0 by linarith]
  | _, .connective (m := c) f hf ψ, ε, hε => by
    by_cases hc : c = 0
    · subst hc
      refine ⟨0, 1, zero_lt_one, fun l m a b _ _ _ ↦ ?_⟩
      simp only [TracialMatrixFormula.evalMatrix_connective]
      rw [Subsingleton.elim (fun i : Fin 0 ↦ (ψ i).evalMatrix l a)
        (fun i : Fin 0 ↦ (ψ i).evalMatrix m b), sub_self, abs_zero]
      exact hε.le
    · have hne : (Finset.univ : Finset (Fin c)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hc⟩⟩
      let K : Set (Fin c → ℝ) :=
        Set.pi Set.univ fun i ↦ Set.Icc (-(ψ i).evalBound) (ψ i).evalBound
      have huc : UniformContinuousOn f K :=
        (isCompact_univ_pi fun _ ↦ isCompact_Icc).uniformContinuousOn_of_continuous hf.continuousOn
      obtain ⟨η, hη, hη_spec⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
      have hsub : ∀ i : Fin c, ∃ (k_i : ℕ) (δ_i : ℝ), 0 < δ_i ∧
          ∀ (l m : ℕ) (a : Fin _ → _) (b : Fin _ → _),
            (∀ j, opNorm (a j) ≤ 1) → (∀ j, opNorm (b j) ≤ 1) →
            Nonempty (MatrixHSDuplicatorStrategy (l + 1) (m + 1) δ_i k_i a b) →
            |(ψ i).evalMatrix l a - (ψ i).evalMatrix m b| ≤ η / 2 :=
        fun i ↦ formula_duplicator_close (ψ i) (half_pos hη)
      choose ki δi hδi_pos hspec using hsub
      let k := Finset.univ.sup ki
      let δ := Finset.univ.inf' hne δi
      refine ⟨k, δ, (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hδi_pos i,
        fun l m a b ha hb ⟨strat⟩ ↦ ?_⟩
      simp only [TracialMatrixFormula.evalMatrix_connective]
      rw [← Real.dist_eq]
      refine (hη_spec _ (fun i _ ↦ abs_le.mp ((ψ i).abs_evalMatrix_le_evalBound l ha))
        _ (fun i _ ↦ abs_le.mp ((ψ i).abs_evalMatrix_le_evalBound m hb)) ?_).le
      rw [dist_pi_lt_iff hη]; intro i; rw [Real.dist_eq]
      have hstrat_i := strategyMonoEps (Finset.inf'_le δi (Finset.mem_univ i))
        (takeRounds (Finset.le_sup (f := ki) (Finset.mem_univ i)) strat)
      exact (hspec i l m a b ha hb ⟨hstrat_i⟩).trans_lt (half_lt_self hη)
  | r, .sSup ψ, ε, hε => by
    obtain ⟨k₁, δ₁, hδ₁, hspec⟩ := formula_duplicator_close ψ hε
    refine ⟨k₁ + 1, δ₁, hδ₁, fun l m a b ha hb ⟨strat⟩ ↦ ?_⟩
    rcases strat with ⟨_, _, _, _, _, _⟩ | ⟨forth, back, hforth, hback, fcont, bcont⟩
    have h1 : (TracialMatrixFormula.sSup ψ).evalMatrix l a ≤
        (TracialMatrixFormula.sSup ψ).evalMatrix m b + ε := by
      rw [TracialMatrixFormula.evalMatrix_sSup, TracialMatrixFormula.evalMatrix_sSup]
      refine csSup_le (evalBall_ne ψ l a) ?_; rintro _ ⟨x, hx, rfl⟩
      have hclose := hspec l m (Fin.cons x a) (Fin.cons (forth x) b)
        (opNorm_fin_cons_le_one hx ha) (opNorm_fin_cons_le_one (hforth x hx) hb)
        ⟨restrictToCons (fcont x hx)⟩
      have hsup := le_csSup (bddAbove_evalMatrix_unitBall ψ m hb)
        (Set.mem_image_of_mem _ (hforth x hx))
      linarith [(abs_le.mp hclose).2]
    have h2 : (TracialMatrixFormula.sSup ψ).evalMatrix m b ≤
        (TracialMatrixFormula.sSup ψ).evalMatrix l a + ε := by
      rw [TracialMatrixFormula.evalMatrix_sSup, TracialMatrixFormula.evalMatrix_sSup]
      refine csSup_le (evalBall_ne ψ m b) ?_; rintro _ ⟨y, hy, rfl⟩
      have hclose := hspec l m (Fin.cons (back y) a) (Fin.cons y b)
        (opNorm_fin_cons_le_one (hback y hy) ha) (opNorm_fin_cons_le_one hy hb)
        ⟨restrictToCons (bcont y hy)⟩
      have hsup := le_csSup (bddAbove_evalMatrix_unitBall ψ l ha)
        (Set.mem_image_of_mem _ (hback y hy))
      linarith [(abs_le.mp hclose).1]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  | r, .sInf ψ, ε, hε => by
    obtain ⟨k₁, δ₁, hδ₁, hspec⟩ := formula_duplicator_close ψ hε
    refine ⟨k₁ + 1, δ₁, hδ₁, fun l m a b ha hb ⟨strat⟩ ↦ ?_⟩
    rcases strat with ⟨_, _, _, _, _, _⟩ | ⟨forth, back, hforth, hback, fcont, bcont⟩
    have h1 : (TracialMatrixFormula.sInf ψ).evalMatrix l a ≤
        (TracialMatrixFormula.sInf ψ).evalMatrix m b + ε := by
      rw [TracialMatrixFormula.evalMatrix_sInf, TracialMatrixFormula.evalMatrix_sInf,
        ← sub_le_iff_le_add]
      refine le_csInf (evalBall_ne ψ m b) ?_; rintro _ ⟨y, hy, rfl⟩
      have hclose := hspec l m (Fin.cons (back y) a) (Fin.cons y b)
        (opNorm_fin_cons_le_one (hback y hy) ha) (opNorm_fin_cons_le_one hy hb)
        ⟨restrictToCons (bcont y hy)⟩
      have hinf := csInf_le (bddBelow_evalMatrix_unitBall ψ l ha)
        (Set.mem_image_of_mem _ (hback y hy))
      linarith [(abs_le.mp hclose).2]
    have h2 : (TracialMatrixFormula.sInf ψ).evalMatrix m b ≤
        (TracialMatrixFormula.sInf ψ).evalMatrix l a + ε := by
      rw [TracialMatrixFormula.evalMatrix_sInf, TracialMatrixFormula.evalMatrix_sInf,
        ← sub_le_iff_le_add]
      refine le_csInf (evalBall_ne ψ l a) ?_; rintro _ ⟨x, hx, rfl⟩
      have hclose := hspec l m (Fin.cons x a) (Fin.cons (forth x) b)
        (opNorm_fin_cons_le_one hx ha) (opNorm_fin_cons_le_one (hforth x hx) hb)
        ⟨restrictToCons (fcont x hx)⟩
      have hinf := csInf_le (bddBelow_evalMatrix_unitBall ψ m hb)
        (Set.mem_image_of_mem _ (hforth x hx))
      linarith [(abs_le.mp hclose).1]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma cauchySeq_evalMatrix_of_question24 (hq : Question24) :
    ∀ (σ : TracialMatrixSentence) (ε : ℝ), 0 < ε →
      ∃ M : ℕ, ∀ m l : ℕ, M ≤ min m l → |σ.evalMatrix m - σ.evalMatrix l| ≤ ε := by
  intro σ ε hε
  obtain ⟨k, δ, hδ, hclose⟩ := formula_duplicator_close σ hε
  obtain ⟨M, hM⟩ := hq k hδ
  refine ⟨M, fun m l hml ↦ ?_⟩
  have hwin := hM l m (le_trans hml (min_comm m l).le)
  have hres : |TracialMatrixFormula.evalMatrix σ m Fin.elim0 -
      TracialMatrixFormula.evalMatrix σ l Fin.elim0| ≤ ε :=
    hclose m l Fin.elim0 Fin.elim0 (fun i ↦ i.elim0) (fun i ↦ i.elim0) (by
      rw [Subsingleton.elim (Fin.elim0 : Fin 0 → _) ![],
        Subsingleton.elim (Fin.elim0 : Fin 0 → _) ![]]
      exact hwin)
  exact hres

end ForwardDirection

/-! ### 4. Backward Direction (`←`): `CauchySeq` of Continuous Sentences `→ Question24` -/

section BackwardDirection

private lemma finCons_rev_eq_snoc_rev {r : ℕ} {α : Type*} (a : Fin r → α) (x : α) :
    Fin.cons x (a ∘ Fin.rev) = (Fin.snoc a x) ∘ Fin.rev := by
  ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [Fin.rev_zero, Fin.rev_succ]

private def listPi : ∀ (m : ℕ), (Fin m → List ℝ) → List (Fin m → ℝ)
  | 0, _ => [Fin.elim0]
  | m + 1, L =>
    (L 0).flatMap fun x ↦ (listPi m (fun j ↦ L j.succ)).map fun xs ↦ Fin.cons x xs

private lemma listPi_nonempty : ∀ (m : ℕ) (L : Fin m → List ℝ),
    (∀ j, L j ≠ []) → listPi m L ≠ []
  | 0, _, _ => by simp [listPi]
  | m + 1, L, hL => by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil (L 0) (hL 0)
    obtain ⟨xs, hxs⟩ := List.exists_mem_of_ne_nil (listPi m (fun j ↦ L j.succ))
      (listPi_nonempty m (fun j ↦ L j.succ) fun j ↦ hL j.succ)
    exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨xs, hxs, rfl⟩⟩)

private lemma listPi_cover : ∀ (m : ℕ) (L : Fin m → List ℝ) (v : Fin m → ℝ) {δ : ℝ},
    (∀ j : Fin m, ∃ x ∈ L j, |v j - x| ≤ δ) →
    ∃ p ∈ listPi m L, ∀ j : Fin m, |v j - p j| ≤ δ
  | 0, _, _, _, _ => ⟨Fin.elim0, by simp [listPi], fun j ↦ j.elim0⟩
  | m + 1, L, v, δ, hv => by
    obtain ⟨x, hx, hv0⟩ := hv 0
    obtain ⟨xs, hxs, hvs⟩ := listPi_cover m (fun j ↦ L j.succ) (fun j ↦ v j.succ)
      (fun j ↦ hv j.succ)
    refine ⟨Fin.cons x xs, List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨xs, hxs, rfl⟩⟩,
      fun j ↦ Fin.cases hv0 hvs j⟩

private def gridReal (B step : ℝ) : List ℝ :=
  (List.range (Nat.ceil (B / step) + 1)).map fun k : ℕ ↦ (k : ℝ) * step

private lemma gridReal_ne_nil (B step : ℝ) : gridReal B step ≠ [] := by
  simp [gridReal, List.range_succ]

private lemma gridReal_cover {B step v : ℝ} (hstep : 0 < step) (hv0 : 0 ≤ v) (hvB : v ≤ B) :
    ∃ x ∈ gridReal B step, |v - x| ≤ step := by
  let q := Nat.floor (v / step)
  have hq_lt : q < Nat.ceil (B / step) + 1 :=
    Nat.lt_succ_of_le ((Nat.floor_le_floor (div_le_div_of_nonneg_right hvB hstep.le)).trans
      (Nat.floor_le_ceil _))
  refine ⟨(q : ℝ) * step, ?_, ?_⟩
  · dsimp only [gridReal]; exact List.mem_map.mpr ⟨q, List.mem_range.mpr hq_lt, rfl⟩
  · have h1 : (q : ℝ) ≤ v / step := Nat.floor_le (div_nonneg hv0 hstep.le)
    have h2 : v / step < (q : ℝ) + 1 := Nat.lt_floor_add_one _
    have hle1 : (q : ℝ) * step ≤ v := (le_div_iff₀ hstep).mp h1
    have hlt2 : v < (q : ℝ) * step + step := by have := (div_lt_iff₀ hstep).mp h2; linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private def gridComplex (ε : ℝ) : List ℂ :=
  let N : ℕ := Nat.ceil (32 / ε) + 1
  let xs : List ℤ := (List.range (2 * N + 1)).map fun k : ℕ ↦ (k : ℤ) - (N : ℤ)
  xs.flatMap fun p : ℤ ↦ xs.map fun q : ℤ ↦
    ((p : ℂ) / (N : ℂ) + Complex.I * ((q : ℂ) / (N : ℂ)))

private lemma gridComplex_cover {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∃ c ∈ gridComplex ε, ‖z - c‖ ≤ ε / 16 := by
  let N : ℕ := Nat.ceil (32 / ε) + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN_ge : 32 / ε ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have h2N : (1 : ℝ) / N + (1 : ℝ) / N ≤ ε / 16 := by
    rw [← add_div, one_add_one_eq_two, div_le_div_iff₀ hN_pos (by norm_num)]
    have := (div_le_iff₀ hε).mp hN_ge; linarith
  let xs : List ℤ := (List.range (2 * N + 1)).map fun k : ℕ ↦ (k : ℤ) - (N : ℤ)
  have h_axis : ∀ x : ℝ, |x| ≤ 1 → ∃ p ∈ xs, |x - (p : ℝ) / N| ≤ 1 / N := fun x hx ↦ by
    have hlo : -(N : ℝ) ≤ x * N := by nlinarith [(abs_le.mp hx).1]
    have hhi : x * N ≤ (N : ℝ) := by nlinarith [(abs_le.mp hx).2]
    let p := Int.floor (x * N)
    have hp_lo : -(N : ℤ) ≤ p := Int.le_floor.mpr (by exact_mod_cast hlo)
    have hp_hi : p ≤ (N : ℤ) := by
      have hfl : (p : ℝ) ≤ x * N := Int.floor_le (x * N)
      exact_mod_cast hfl.trans hhi
    let k : ℕ := Int.toNat (p + N)
    have hk_lt : k < 2 * N + 1 := by omega
    have hk_eq : (k : ℤ) - (N : ℤ) = p := by omega
    refine ⟨p, ?_, ?_⟩
    · dsimp only [xs]; exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk_lt, hk_eq⟩
    · have h1 : (p : ℝ) ≤ x * N := Int.floor_le (x * N)
      have h2 : x * N < (p : ℝ) + 1 := Int.lt_floor_add_one (x * N)
      have hle1 : (p : ℝ) / N ≤ x := (div_le_iff₀ hN_pos).mpr h1
      have hlt2 : x < (p : ℝ) / N + 1 / N := by rw [← add_div, lt_div_iff₀ hN_pos]; exact h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨p, hp, hpre⟩ := h_axis z.re ((Complex.abs_re_le_norm z).trans hz)
  obtain ⟨q, hq, hqim⟩ := h_axis z.im ((Complex.abs_im_le_norm z).trans hz)
  let c : ℂ := ((p : ℂ) / (N : ℂ) + Complex.I * ((q : ℂ) / (N : ℂ)))
  refine ⟨c, ?_, ?_⟩
  · dsimp only [gridComplex]
    exact List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨q, hq, rfl⟩⟩
  · have hc_eq : c = (((p : ℝ) / (N : ℝ) : ℝ) : ℂ) + Complex.I * (((q : ℝ) / (N : ℝ) : ℝ) : ℂ) := by
      dsimp [c]; push_cast; rfl
    have hc_re : c.re = (p : ℝ) / N := by rw [hc_eq]; simp
    have hc_im : c.im = (q : ℝ) / N := by rw [hc_eq]; simp
    have hre : |(z - c).re| ≤ 1 / N := by simpa [Complex.sub_re, hc_re] using hpre
    have him : |(z - c).im| ≤ 1 / N := by simpa [Complex.sub_im, hc_im] using hqim
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

private def formulaListMax {r : ℕ} : List (TracialMatrixFormula r) → TracialMatrixFormula r
  | [] => .connective (m := 0) (fun _ ↦ 0) continuous_const Fin.elim0
  | [φ] => φ
  | φ :: ψ :: rest =>
    .connective (m := 2) (fun x ↦ Max.max (x 0) (x 1))
      ((continuous_apply 0).max (continuous_apply 1)) ![φ, formulaListMax (ψ :: rest)]

private def formulaListMin {r : ℕ} : List (TracialMatrixFormula r) → TracialMatrixFormula r
  | [] => .connective (m := 0) (fun _ ↦ 0) continuous_const Fin.elim0
  | [φ] => φ
  | φ :: ψ :: rest =>
    .connective (m := 2) (fun x ↦ Min.min (x 0) (x 1))
      ((continuous_apply 0).min (continuous_apply 1)) ![φ, formulaListMin (ψ :: rest)]

private lemma formulaListMax_nil_eval {r d : ℕ}
    (ρ : Fin r → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) :
    (formulaListMax ([] : List (TracialMatrixFormula r))).evalMatrix d ρ = 0 := rfl

private lemma formulaListMax_eval_le_iff {r d : ℕ}
    (ρ : Fin r → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (B : ℝ) :
    ∀ (L : List (TracialMatrixFormula r)), L ≠ [] →
      ((formulaListMax L).evalMatrix d ρ ≤ B ↔ ∀ φ ∈ L, φ.evalMatrix d ρ ≤ B)
  | [], h => absurd rfl h
  | [φ], _ => by simp [formulaListMax]
  | φ :: ψ :: rest, _ => by
    simp only [formulaListMax, TracialMatrixFormula.evalMatrix_connective, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, max_le_iff,
      formulaListMax_eval_le_iff ρ B (ψ :: rest) (List.cons_ne_nil ψ rest)]
    exact ⟨fun ⟨h1, h2⟩ χ hχ ↦ (List.mem_cons.mp hχ).elim (fun h ↦ h ▸ h1) (h2 χ),
      fun h ↦ ⟨h φ List.mem_cons_self, fun χ hχ ↦ h χ (List.mem_cons_of_mem φ hχ)⟩⟩

private lemma formulaListMin_eval_le_iff {r d : ℕ}
    (ρ : Fin r → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (B : ℝ) :
    ∀ (L : List (TracialMatrixFormula r)), L ≠ [] →
      ((formulaListMin L).evalMatrix d ρ ≤ B ↔ ∃ φ ∈ L, φ.evalMatrix d ρ ≤ B)
  | [], h => absurd rfl h
  | [φ], _ => by simp [formulaListMin]
  | φ :: ψ :: rest, _ => by
    simp only [formulaListMin, TracialMatrixFormula.evalMatrix_connective, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, min_le_iff,
      formulaListMin_eval_le_iff ρ B (ψ :: rest) (List.cons_ne_nil ψ rest)]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨φ, List.mem_cons_self, h1⟩)
        (fun ⟨χ, hχ, h2⟩ ↦ ⟨χ, List.mem_cons_of_mem φ hχ, h2⟩),
      fun ⟨χ, hχ, h⟩ ↦ (List.mem_cons.mp hχ).elim (fun e ↦ Or.inl (e ▸ h))
        (fun hmem ↦ Or.inr ⟨χ, hmem, h⟩)⟩

private def termDiffAbs {r : ℕ} (t : CStarTerm r) (c : ℝ) : TracialMatrixFormula r :=
  .connective (m := 1) (fun x ↦ |x 0 - c|)
    (continuous_abs.comp ((continuous_apply 0).sub continuous_const)) ![.hsNorm t]

private lemma termDiffAbs_evalMatrix {r d : ℕ} (t : CStarTerm r) (c : ℝ)
    (ρ : Fin r → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) :
    (termDiffAbs t c).evalMatrix d ρ = |hsNorm (evalTermMat d ρ t) - c| := by
  simp only [termDiffAbs, TracialMatrixFormula.evalMatrix_connective, Matrix.cons_val_zero,
    evalMatrix_hsNorm_eq]

private def hintikkaTerms (n : ℕ) (ε : ℝ) : List (CStarTerm n) :=
  let idxs := List.finRange n
  let grid := gridComplex ε
  let t1 := idxs.map CStarTerm.var
  let t2 := idxs.flatMap fun i ↦ idxs.flatMap fun j ↦ idxs.map fun k ↦
    CStarTerm.add (.mul (.var i) (.var j)) (.neg (.var k))
  let t3 := grid.flatMap fun y₀ ↦ grid.flatMap fun z₀ ↦ idxs.flatMap fun i ↦
    idxs.flatMap fun j ↦ idxs.map fun k ↦
      CStarTerm.add (.add (.smul y₀ (.var i)) (.smul z₀ (.var j))) (.neg (.var k))
  let t4 := idxs.flatMap fun i ↦ idxs.map fun j ↦
    CStarTerm.add (.star (.var i)) (.neg (.var j))
  t1 ++ t2 ++ t3 ++ t4

private lemma hintikkaBase (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Types : List (TracialMatrixFormula n)) (α β : ℝ),
      Types ≠ [] ∧ 0 < α ∧ α < β ∧
      (∀ (d : ℕ) (a : Fin n → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ),
        (∀ i, opNorm (a i) ≤ 1) →
        ∃ φ ∈ Types, φ.evalMatrix d (a ∘ Fin.rev) ≤ α) ∧
      (∀ (l m : ℕ) (a : Fin n → Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ)
        (b : Fin n → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ),
        (∀ i, opNorm (a i) ≤ 1) → (∀ i, opNorm (b i) ≤ 1) →
        (∃ φ ∈ Types, φ.evalMatrix l (a ∘ Fin.rev) ≤ β ∧
          φ.evalMatrix m (b ∘ Fin.rev) ≤ β) →
        Nonempty (MatrixHSDuplicatorStrategy (l + 1) (m + 1) ε 0 a b)) := by
  let T₀ := hintikkaTerms n ε
  let L : Fin T₀.length → List ℝ := fun j ↦ gridReal T₀[j.1].bound (ε / 8)
  let P : List (Fin T₀.length → ℝ) := listPi T₀.length L
  have hP_ne : P ≠ [] := listPi_nonempty T₀.length L fun j ↦ gridReal_ne_nil _ _
  let mkFormula : (Fin T₀.length → ℝ) → TracialMatrixFormula n := fun p ↦
    formulaListMax ((List.finRange T₀.length).map fun j ↦ termDiffAbs T₀[j.1] (p j))
  let Types := P.map mkFormula
  have hTypes_ne : Types ≠ [] := mt List.map_eq_nil_iff.mp hP_ne
  refine ⟨Types, ε / 8, ε / 4, hTypes_ne, by linarith, by linarith, ?_, ?_⟩
  · intro d a ha
    let v : Fin T₀.length → ℝ := fun j ↦ hsNorm (evalTermMat d (a ∘ Fin.rev) T₀[j.1])
    have hv_cov : ∀ j : Fin T₀.length, ∃ x ∈ L j, |v j - x| ≤ ε / 8 := fun j ↦
      gridReal_cover (by linarith) (hsNorm_nonneg' _)
        (hsNorm_evalTermMat_le_bound d (fun i ↦ ha i.rev) T₀[j.1])
    obtain ⟨p, hp_mem, hp_close⟩ := listPi_cover T₀.length L v hv_cov
    refine ⟨mkFormula p, List.mem_map.mpr ⟨p, hp_mem, rfl⟩, ?_⟩
    by_cases hlen : T₀.length = 0
    · have hLnil : (List.finRange T₀.length).map (fun j ↦ termDiffAbs T₀[j.1] (p j)) = [] := by
        simp [hlen]
      dsimp only [mkFormula]; rw [hLnil, formulaListMax_nil_eval]; linarith
    · have hmap_ne : (List.finRange T₀.length).map (fun j ↦ termDiffAbs T₀[j.1] (p j)) ≠ [] := by
        simp [List.finRange_eq_nil_iff, hlen]
      dsimp only [mkFormula]; rw [formulaListMax_eval_le_iff _ _ _ hmap_ne]
      intro ψ hψ; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hψ
      rw [termDiffAbs_evalMatrix]; exact hp_close j
  · intro l m a b ha hb ⟨φ, hφ_mem, hφl, hφm⟩
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hφ_mem
    have hclose : ∀ t ∈ T₀,
        |hsNorm (evalTermMat l (a ∘ Fin.rev) t) - hsNorm (evalTermMat m (b ∘ Fin.rev) t)| ≤
          ε / 2 := by
      intro t ht; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
      let jF : Fin T₀.length := ⟨j, hj⟩
      have hmap_ne : (List.finRange T₀.length).map (fun i ↦ termDiffAbs T₀[i.1] (p i)) ≠ [] := by
        intro h; have := congrArg List.length h
        simp only [List.length_map, List.length_finRange, List.length_nil] at this; omega
      have hl_j := (formulaListMax_eval_le_iff _ _ _ hmap_ne).mp hφl
        (termDiffAbs T₀[jF.1] (p jF)) (List.mem_map.mpr ⟨jF, List.mem_finRange jF, rfl⟩)
      have hm_j := (formulaListMax_eval_le_iff _ _ _ hmap_ne).mp hφm
        (termDiffAbs T₀[jF.1] (p jF)) (List.mem_map.mpr ⟨jF, List.mem_finRange jF, rfl⟩)
      rw [termDiffAbs_evalMatrix] at hl_j hm_j
      have htri := abs_sub_le (hsNorm (evalTermMat l (a ∘ Fin.rev) T₀[jF.1])) (p jF)
        (hsNorm (evalTermMat m (b ∘ Fin.rev) T₀[jF.1]))
      rw [abs_sub_comm (p jF)] at htri; linarith
    refine ⟨.zero ⟨fun i ↦ ?_, fun i j k ↦ ?_, fun i j k y z hyz ↦ ?_, fun i j ↦ ?_⟩⟩
    · have h := hclose (.var i.rev) (by
        simp only [T₀, hintikkaTerms, List.mem_append, List.mem_map, List.mem_finRange, true_and]
        left; left; left; exact ⟨i.rev, rfl⟩)
      simp only [evalTermMat, Function.comp_apply, Fin.rev_rev] at h; exact h.trans (by linarith)
    · have h := hclose (.add (.mul (.var i.rev) (.var j.rev)) (.neg (.var k.rev))) (by
        simp only [T₀, hintikkaTerms, List.mem_append, List.mem_flatMap, List.mem_map,
          List.mem_finRange, true_and]
        left; left; right; exact ⟨i.rev, j.rev, k.rev, rfl⟩)
      simp only [evalTermMat, Function.comp_apply, Fin.rev_rev, ← sub_eq_add_neg] at h
      exact h.trans (by linarith)
    · obtain ⟨y₀, hy₀_mem, hy₀⟩ := gridComplex_cover hε ((le_max_left _ _).trans hyz)
      obtain ⟨z₀, hz₀_mem, hz₀⟩ := gridComplex_cover hε ((le_max_right _ _).trans hyz)
      have h0 := hclose (.add (.add (.smul y₀ (.var i.rev)) (.smul z₀ (.var j.rev)))
          (.neg (.var k.rev))) (by
        simp only [T₀, hintikkaTerms, List.mem_append, List.mem_flatMap, List.mem_map,
          List.mem_finRange, true_and]
        left; right; exact ⟨y₀, hy₀_mem, z₀, hz₀_mem, i.rev, j.rev, k.rev, rfl⟩)
      simp only [evalTermMat, Function.comp_apply, Fin.rev_rev, ← sub_eq_add_neg] at h0
      have h_lip : ∀ {d : ℕ} (u : Fin n → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ),
          (∀ r, opNorm (u r) ≤ 1) →
          |hsNorm (y • u i + z • u j - u k) - hsNorm (y₀ • u i + z₀ • u j - u k)| ≤ ε / 8 := by
        intro d u hu
        have hdiff : (y • u i + z • u j - u k) - (y₀ • u i + z₀ • u j - u k) =
            (y - y₀) • u i + (z - z₀) • u j := by rw [sub_smul, sub_smul]; abel
        refine (abs_hsNorm_sub_le' _ _).trans ?_; rw [hdiff]
        have htri := hsNorm_add_le ((y - y₀) • u i) ((z - z₀) • u j)
        rw [hsNorm_smul, hsNorm_smul] at htri
        have h1 : ‖y - y₀‖ * hsNorm (u i) ≤ (ε / 16) * 1 :=
          mul_le_mul hy₀ ((hsNorm_le_opNorm _).trans (hu i)) (hsNorm_nonneg' _) (by linarith)
        have h2 : ‖z - z₀‖ * hsNorm (u j) ≤ (ε / 16) * 1 :=
          mul_le_mul hz₀ ((hsNorm_le_opNorm _).trans (hu j)) (hsNorm_nonneg' _) (by linarith)
        linarith
      have htri2 := abs_sub_le (hsNorm (y₀ • a i + z₀ • a j - a k))
        (hsNorm (y₀ • b i + z₀ • b j - b k)) (hsNorm (y • b i + z • b j - b k))
      rw [abs_sub_comm (hsNorm (y₀ • b i + z₀ • b j - b k))] at htri2
      linarith [h_lip a ha, h_lip b hb, abs_sub_le (hsNorm (y • a i + z • a j - a k))
        (hsNorm (y₀ • a i + z₀ • a j - a k)) (hsNorm (y • b i + z • b j - b k))]
    · have h := hclose (.add (.star (.var i.rev)) (.neg (.var j.rev))) (by
        simp only [T₀, hintikkaTerms, List.mem_append, List.mem_flatMap, List.mem_map,
          List.mem_finRange, true_and]
        right; exact ⟨i.rev, j.rev, rfl⟩)
      simp only [evalTermMat, Function.comp_apply, Fin.rev_rev, ← sub_eq_add_neg] at h
      exact h.trans (by linarith)

private lemma hintikkaStep {r k : ℕ} {ε : ℝ} (Types' : List (TracialMatrixFormula (r + 1)))
    (hne : Types' ≠ []) {α β : ℝ} (_hα : 0 < α) (hαβ : α < β)
    (hcov : ∀ (d : ℕ) (a : Fin (r + 1) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ),
      (∀ i, opNorm (a i) ≤ 1) → ∃ φ ∈ Types', φ.evalMatrix d (a ∘ Fin.rev) ≤ α)
    (hsound : ∀ (l m : ℕ) (a : Fin (r + 1) → Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ)
      (b : Fin (r + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ),
      (∀ i, opNorm (a i) ≤ 1) → (∀ i, opNorm (b i) ≤ 1) →
      (∃ φ ∈ Types', φ.evalMatrix l (a ∘ Fin.rev) ≤ β ∧
        φ.evalMatrix m (b ∘ Fin.rev) ≤ β) →
      Nonempty (MatrixHSDuplicatorStrategy (l + 1) (m + 1) ε k a b)) :
    ∃ (Types : List (TracialMatrixFormula r)) (β' : ℝ),
      Types ≠ [] ∧ α < β' ∧ β' < β ∧
      (∀ (d : ℕ) (a : Fin r → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ),
        (∀ i, opNorm (a i) ≤ 1) → ∃ φ ∈ Types, φ.evalMatrix d (a ∘ Fin.rev) ≤ α) ∧
      (∀ (l m : ℕ) (a : Fin r → Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ)
        (b : Fin r → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ),
        (∀ i, opNorm (a i) ≤ 1) → (∀ i, opNorm (b i) ≤ 1) →
        (∃ φ ∈ Types, φ.evalMatrix l (a ∘ Fin.rev) ≤ β' ∧
          φ.evalMatrix m (b ∘ Fin.rev) ≤ β') →
        Nonempty (MatrixHSDuplicatorStrategy (l + 1) (m + 1) ε (k + 1) a b)) := by
  classical
  let i₀ : Fin Types'.length := ⟨0, List.length_pos_of_ne_nil hne⟩
  let allNonempty : Finset (Finset (Fin Types'.length)) := Finset.univ.filter Finset.Nonempty
  have hall_ne : allNonempty.Nonempty := ⟨{i₀}, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ⟨i₀, Finset.mem_singleton_self _⟩⟩⟩
  let listOfS : Finset (Fin Types'.length) → List (TracialMatrixFormula (r + 1)) :=
    fun S ↦ S.toList.map fun i ↦ Types'[i.1]
  have hlist_ne : ∀ S ∈ allNonempty, listOfS S ≠ [] := fun S hS ↦ by
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hS).2
    exact List.ne_nil_of_mem (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩)
  let theta : Finset (Fin Types'.length) → TracialMatrixFormula r := fun S ↦
    .connective (m := 2) (fun x ↦ Max.max (x 0) (x 1))
      ((continuous_apply 0).max (continuous_apply 1))
      ![formulaListMax ((listOfS S).map .sInf), .sSup (formulaListMin (listOfS S))]
  let Types := allNonempty.toList.map theta
  have hTypes_ne : Types ≠ [] := by
    obtain ⟨S, hS⟩ := hall_ne
    exact List.ne_nil_of_mem (List.mem_map.mpr ⟨S, Finset.mem_toList.mpr hS, rfl⟩)
  let β' := α + (β - α) / 2
  refine ⟨Types, β', hTypes_ne, by dsimp only [β']; linarith, by dsimp only [β']; linarith, ?_, ?_⟩
  · intro d a ha
    let ρ := a ∘ Fin.rev
    have hρ : ∀ i, opNorm (ρ i) ≤ 1 := fun i ↦ ha i.rev
    let S : Finset (Fin Types'.length) := Finset.univ.filter fun i ↦
      (TracialMatrixFormula.sInf Types'[i.1]).evalMatrix d ρ ≤ α
    have hS_ne : S.Nonempty := by
      have h0 : opNorm (0 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) ≤ 1 := by
        rw [opNorm_zero']; exact zero_le_one
      obtain ⟨φ, hφ_mem, hφ_le⟩ := hcov d (Fin.snoc a 0) (opNorm_fin_snoc_le_one ha h0)
      obtain ⟨i, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hφ_mem
      refine ⟨⟨i, hi_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [← finCons_rev_eq_snoc_rev] at hφ_le; rw [TracialMatrixFormula.evalMatrix_sInf]
      exact (csInf_le (bddBelow_evalMatrix_unitBall _ d hρ)
        (Set.mem_image_of_mem _ h0)).trans hφ_le
    have hS_mem : S ∈ allNonempty := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_ne⟩
    refine ⟨theta S, List.mem_map.mpr ⟨S, Finset.mem_toList.mpr hS_mem, rfl⟩, ?_⟩
    simp only [theta, TracialMatrixFormula.evalMatrix_connective, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, max_le_iff]
    constructor
    · have hmap_ne : (listOfS S).map TracialMatrixFormula.sInf ≠ [] :=
        mt List.map_eq_nil_iff.mp (hlist_ne S hS_mem)
      rw [formulaListMax_eval_le_iff _ _ _ hmap_ne]
      intro ψ hψ; obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp hψ
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hχ
      exact (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
    · rw [TracialMatrixFormula.evalMatrix_sSup]
      refine csSup_le (evalBall_ne _ d ρ) ?_; rintro _ ⟨x, hx, rfl⟩
      obtain ⟨φ, hφ_mem, hφ_le⟩ := hcov d (Fin.snoc a x) (opNorm_fin_snoc_le_one ha hx)
      obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hφ_mem
      rw [← finCons_rev_eq_snoc_rev] at hφ_le
      have hjS : (⟨j, hj_lt⟩ : Fin Types'.length) ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [TracialMatrixFormula.evalMatrix_sInf]
        exact (csInf_le (bddBelow_evalMatrix_unitBall _ d hρ)
          (Set.mem_image_of_mem _ hx)).trans hφ_le
      rw [formulaListMin_eval_le_iff _ _ _ (hlist_ne S hS_mem)]
      exact ⟨Types'[j], List.mem_map.mpr ⟨⟨j, hj_lt⟩, Finset.mem_toList.mpr hjS, rfl⟩, hφ_le⟩
  · intro l m a b ha hb ⟨φ, hφ_mem, hφl, hφm⟩
    obtain ⟨S, hS_mem, rfl⟩ := List.mem_map.mp hφ_mem
    have hS_ne_list : listOfS S ≠ [] := hlist_ne S (Finset.mem_toList.mp hS_mem)
    have hmap_ne : (listOfS S).map TracialMatrixFormula.sInf ≠ [] :=
      mt List.map_eq_nil_iff.mp hS_ne_list
    simp only [theta, TracialMatrixFormula.evalMatrix_connective, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, max_le_iff] at hφl hφm
    have hβ'_lt : β' < β := by dsimp [β']; linarith
    have hl_sInf : ∀ ψ ∈ listOfS S, (TracialMatrixFormula.sInf ψ).evalMatrix l (a ∘ Fin.rev) ≤ β' :=
      fun ψ hψ ↦ (formulaListMax_eval_le_iff _ _ _ hmap_ne).mp hφl.1 (.sInf ψ)
        (List.mem_map.mpr ⟨ψ, hψ, rfl⟩)
    have hm_sInf : ∀ ψ ∈ listOfS S, (TracialMatrixFormula.sInf ψ).evalMatrix m (b ∘ Fin.rev) ≤ β' :=
      fun ψ hψ ↦ (formulaListMax_eval_le_iff _ _ _ hmap_ne).mp hφm.1 (.sInf ψ)
        (List.mem_map.mpr ⟨ψ, hψ, rfl⟩)
    have hstep_ex : ∀ {d₁ d₂ : ℕ} (u : Fin r → Matrix (Fin (d₁ + 1)) (Fin (d₁ + 1)) ℂ)
        (v : Fin r → Matrix (Fin (d₂ + 1)) (Fin (d₂ + 1)) ℂ),
        (∀ i, opNorm (u i) ≤ 1) → (∀ i, opNorm (v i) ≤ 1) →
        (TracialMatrixFormula.sSup (formulaListMin (listOfS S))).evalMatrix d₁ (u ∘ Fin.rev) ≤ β' →
        (∀ ψ ∈ listOfS S, (TracialMatrixFormula.sInf ψ).evalMatrix d₂ (v ∘ Fin.rev) ≤ β') →
        ∀ x : Matrix (Fin (d₁ + 1)) (Fin (d₁ + 1)) ℂ, opNorm x ≤ 1 →
          ∃ y : Matrix (Fin (d₂ + 1)) (Fin (d₂ + 1)) ℂ, opNorm y ≤ 1 ∧
            ∃ φ ∈ Types', φ.evalMatrix d₁ (Fin.snoc u x ∘ Fin.rev) ≤ β ∧
              φ.evalMatrix d₂ (Fin.snoc v y ∘ Fin.rev) ≤ β := by
      intro d₁ d₂ u v hu _hv hu_sup hv_inf x hx
      rw [TracialMatrixFormula.evalMatrix_sSup] at hu_sup
      have hmin_le : (formulaListMin (listOfS S)).evalMatrix d₁ (Fin.cons x (u ∘ Fin.rev)) ≤ β' :=
        (le_csSup (bddAbove_evalMatrix_unitBall _ d₁ fun i ↦ hu i.rev)
          (Set.mem_image_of_mem _ hx)).trans hu_sup
      obtain ⟨ψ, hψ_mem, hψ_le⟩ := (formulaListMin_eval_le_iff _ _ _ hS_ne_list).mp hmin_le
      have hv_lt : (TracialMatrixFormula.sInf ψ).evalMatrix d₂ (v ∘ Fin.rev) < β :=
        (hv_inf ψ hψ_mem).trans_lt hβ'_lt
      rw [TracialMatrixFormula.evalMatrix_sInf] at hv_lt
      obtain ⟨_, ⟨y, hy, rfl⟩, hy_lt⟩ :=
        exists_lt_of_csInf_lt (evalBall_ne ψ d₂ (v ∘ Fin.rev)) hv_lt
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hψ_mem
      dsimp only at hy_lt
      rw [finCons_rev_eq_snoc_rev] at hψ_le hy_lt
      exact ⟨y, hy, Types'[i.1], List.getElem_mem i.isLt, hψ_le.trans hβ'_lt.le, hy_lt.le⟩
    have hforth_ex : ∀ x : Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ, opNorm x ≤ 1 →
        ∃ y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ, opNorm y ≤ 1 ∧
          Nonempty (MatrixHSDuplicatorStrategy (l + 1) (m + 1) ε k
            (Fin.snoc a x) (Fin.snoc b y)) := fun x hx ↦ by
      obtain ⟨y, hy, hφ⟩ := hstep_ex a b ha hb hφl.2 hm_sInf x hx
      exact ⟨y, hy, hsound l m (Fin.snoc a x) (Fin.snoc b y)
        (opNorm_fin_snoc_le_one ha hx) (opNorm_fin_snoc_le_one hb hy) hφ⟩
    have hback_ex : ∀ y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ, opNorm y ≤ 1 →
        ∃ x : Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ, opNorm x ≤ 1 ∧
          Nonempty (MatrixHSDuplicatorStrategy (l + 1) (m + 1) ε k
            (Fin.snoc a x) (Fin.snoc b y)) := fun y hy ↦ by
      obtain ⟨x, hx, φ, hφ_mem, hφm', hφl'⟩ := hstep_ex b a hb ha hφm.2 hl_sInf y hy
      exact ⟨x, hx, hsound l m (Fin.snoc a x) (Fin.snoc b y)
        (opNorm_fin_snoc_le_one ha hx) (opNorm_fin_snoc_le_one hb hy)
        ⟨φ, hφ_mem, hφl', hφm'⟩⟩
    exact ⟨.succ (fun x ↦ if hx : opNorm x ≤ 1 then (hforth_ex x hx).choose else 0)
      (fun y ↦ if hy : opNorm y ≤ 1 then (hback_ex y hy).choose else 0)
      (fun x hx ↦ by rw [dite_eq_left hx]; exact (hforth_ex x hx).choose_spec.1)
      (fun y hy ↦ by rw [dite_eq_left hy]; exact (hback_ex y hy).choose_spec.1)
      (fun x hx ↦ by rw [dite_eq_left hx]; exact Classical.choice (hforth_ex x hx).choose_spec.2)
      (fun y hy ↦ by rw [dite_eq_left hy]; exact Classical.choice (hback_ex y hy).choose_spec.2)⟩

private lemma hintikkaDescent : ∀ (r k : ℕ) {ε : ℝ}
    (Types' : List (TracialMatrixFormula r)), Types' ≠ [] → ∀ {α β : ℝ}, 0 < α → α < β →
    (∀ (d : ℕ) (a : Fin r → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ),
      (∀ i, opNorm (a i) ≤ 1) → ∃ φ ∈ Types', φ.evalMatrix d (a ∘ Fin.rev) ≤ α) →
    (∀ (l m : ℕ) (a : Fin r → Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ)
      (b : Fin r → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ),
      (∀ i, opNorm (a i) ≤ 1) → (∀ i, opNorm (b i) ≤ 1) →
      (∃ φ ∈ Types', φ.evalMatrix l (a ∘ Fin.rev) ≤ β ∧
        φ.evalMatrix m (b ∘ Fin.rev) ≤ β) →
      Nonempty (MatrixHSDuplicatorStrategy (l + 1) (m + 1) ε k a b)) →
    ∃ (Types₀ : List TracialMatrixSentence) (α₀ β₀ : ℝ),
      Types₀ ≠ [] ∧ 0 < α₀ ∧ α₀ < β₀ ∧
      (∀ d : ℕ, ∃ σ ∈ Types₀, σ.evalMatrix d ≤ α₀) ∧
      (∀ l m : ℕ, (∃ σ ∈ Types₀, σ.evalMatrix l ≤ β₀ ∧ σ.evalMatrix m ≤ β₀) →
        MatrixHSDuplicatorWins (l + 1) (m + 1) (r + k) ε)
  | 0, k, ε, Types', hne, α, β, hα, hαβ, hcov, hsound => by
    refine ⟨Types', α, β, hne, hα, hαβ, fun d ↦ ?_, fun l m h ↦ ?_⟩
    · obtain ⟨σ, hσ_mem, hσ_le⟩ := hcov d Fin.elim0 (fun i ↦ i.elim0)
      rw [Subsingleton.elim (Fin.elim0 ∘ Fin.rev) Fin.elim0] at hσ_le
      exact ⟨σ, hσ_mem, hσ_le⟩
    · obtain ⟨σ, hσ_mem, hσl, hσm⟩ := h
      have hσl' : TracialMatrixFormula.evalMatrix σ l Fin.elim0 ≤ β := hσl
      have hσm' : TracialMatrixFormula.evalMatrix σ m Fin.elim0 ≤ β := hσm
      rw [Nat.zero_add]
      exact hsound l m ![] ![] (fun i ↦ i.elim0) (fun i ↦ i.elim0)
        ⟨σ, hσ_mem, by simpa [Subsingleton.elim (![] ∘ Fin.rev) Fin.elim0] using hσl',
          by simpa [Subsingleton.elim (![] ∘ Fin.rev) Fin.elim0] using hσm'⟩
  | r + 1, k, ε, Types', hne, α, β, hα, hαβ, hcov, hsound => by
    obtain ⟨Types, β', hTypes_ne, hαβ', _, hcov', hsound'⟩ :=
      hintikkaStep Types' hne hα hαβ hcov hsound
    obtain ⟨Types₀, α₀, β₀, h0_ne, hα₀, hαβ₀, hcov₀, hsound₀⟩ :=
      hintikkaDescent r (k + 1) Types hTypes_ne hα hαβ' hcov' hsound'
    refine ⟨Types₀, α₀, β₀, h0_ne, hα₀, hαβ₀, hcov₀, fun l m h ↦ ?_⟩
    simpa only [show r + (k + 1) = (r + 1) + k by omega] using hsound₀ l m h

private lemma question24_of_cauchySeq_evalMatrix
    (hcauchy : ∀ (σ : TracialMatrixSentence) (ε : ℝ), 0 < ε →
      ∃ M : ℕ, ∀ m l : ℕ, M ≤ min m l → |σ.evalMatrix m - σ.evalMatrix l| ≤ ε) :
    Question24 := by
  intro n ε hε
  obtain ⟨Types_n, α_n, β_n, hne_n, hα_n, hαβ_n, hcov_n, hsound_n⟩ := hintikkaBase n hε
  obtain ⟨Types₀, α₀, β₀, _, _, hαβ₀, hcov₀, hsound₀⟩ :=
    hintikkaDescent n 0 Types_n hne_n hα_n hαβ_n hcov_n hsound_n
  choose M_of hM_spec using
    fun (σ : TracialMatrixSentence) (_ : σ ∈ Types₀) ↦ hcauchy σ ((β₀ - α₀) / 2) (by linarith)
  let M : ℕ := (List.finRange Types₀.length).foldr
    (fun i acc ↦ max (M_of Types₀[i.1] (List.getElem_mem i.isLt)) acc) 0
  have hM_ge : ∀ (i : Fin Types₀.length), M_of Types₀[i.1] (List.getElem_mem i.isLt) ≤ M := by
    intro i
    have hfold : ∀ (L : List (Fin Types₀.length)), i ∈ L →
        M_of Types₀[i.1] (List.getElem_mem i.isLt) ≤
          L.foldr (fun j acc ↦ max (M_of Types₀[j.1] (List.getElem_mem j.isLt)) acc) 0 := by
      intro L hL; induction L with
      | nil => cases hL
      | cons hd tl ih =>
        rcases List.mem_cons.mp hL with rfl | htl
        · exact le_max_left _ _
        · exact (ih htl).trans (le_max_right _ _)
    exact hfold (List.finRange Types₀.length) (List.mem_finRange i)
  refine ⟨M, fun m l hml ↦ ?_⟩
  obtain ⟨σ, hσ_mem, hσl⟩ := hcov₀ l
  obtain ⟨i, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hσ_mem
  have hdiff := hM_spec Types₀[i] (List.getElem_mem hi_lt) l m
    (le_trans (hM_ge ⟨i, hi_lt⟩) (le_trans hml (min_comm m l).le))
  have hσm : Types₀[i].evalMatrix m ≤ β₀ := by linarith [(abs_le.mp hdiff).1]
  simpa only [Nat.add_zero] using hsound₀ l m ⟨Types₀[i], List.getElem_mem hi_lt, by linarith, hσm⟩

end BackwardDirection

/-! ### 5. Main Equivalences (`Question24`, `TracialElemEquiv`, and `Question41`) -/

section MainTheorems

/-- **Question 2.4 Characterization (`games-in-the-matrix.tex`, line 396)**:
Duplicator wins `Γ_HS(M_{l+1}, M_{m+1}, n, ε)` for all sufficiently large `m, l` (for every
`n` and `ε > 0`) if and only if `m ↦ σ.evalMatrix m` is Cauchy for every continuous tracial
matrix sentence `σ`. -/
theorem question24_iff_cauchySeq_evalMatrix :
    Question24 ↔
      ∀ (σ : TracialMatrixSentence) (ε : ℝ), 0 < ε →
        ∃ M : ℕ, ∀ m l : ℕ, M ≤ min m l → |σ.evalMatrix m - σ.evalMatrix l| ≤ ε :=
  ⟨cauchySeq_evalMatrix_of_question24, question24_of_cauchySeq_evalMatrix⟩

/-- **Question 2.4 and Elementary Equivalence of Tracial Ultraproducts
(`games-in-the-matrix.tex`, line 482)**: `Question24` holds if and only if all nonprincipal
tracial matrix ultraproducts `TracialMatrixUltraproduct U` are elementarily equivalent. -/
theorem question24_iff_forall_tracialElemEquiv :
    Question24 ↔
      ∀ U V : Ultrafilter ℕ, IsNonprincipal U → IsNonprincipal V → TracialElemEquiv U V :=
  question24_iff_cauchySeq_evalMatrix.trans cauchySeq_evalMatrix_iff_forall_tracialElemEquiv

/-- **Unconditional Implication (`games-in-the-matrix.tex`, line 439)**: a negative answer to
Question 2.4 (`¬ Question24`) implies a negative answer to Question 4.1 (`¬ Question41`). -/
theorem not_question41_of_not_question24 (h : ¬ Question24) : ¬ Question41 :=
  not_question41_of_not_forall_tracialElemEquiv
    (fun heq ↦ h (question24_iff_forall_tracialElemEquiv.mpr heq))

/-- **Continuum Hypothesis Equivalence (`games-in-the-matrix.tex`, line 488)**: assuming
`Cardinal.ContinuumHypothesis`, Question 2.4 and Question 4.1 have the same answer
(`Question24 ↔ Question41`). -/
theorem continuumHypothesis_imp_question24_iff_question41
    (hCH : Cardinal.ContinuumHypothesis) :
    Question24 ↔ Question41 :=
  question24_iff_forall_tracialElemEquiv.trans
    (continuumHypothesis_imp_forall_tracialElemEquiv_iff_question41 hCH)

end MainTheorems

end Papers.arxiv_2511_07456
