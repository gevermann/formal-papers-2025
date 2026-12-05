module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Santos Gutierrez, Niccolo Zagli,
   Giulia Carigi, "Markov matrix perturbations to optimize dynamical and entropy functionals",
   arXiv:2507.14040, https://arxiv.org/abs/2507.14040. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.BanachAlgebra.ExponentialLogarithm
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2507_14040.UlamDriftReconstruction

import TauCeti.Analysis.Normed.Algebra.Basic
/-!
# Perturbative Matrix-Logarithm Expansion and Drift Reconstruction

Formalization of Remark 5 (`\label{eq:drift_recons}`, lines 799–805) and Appendix A
(`\label{app:finite_difference}`, lines 1183–1210, `\eqref{eq:exp_derivation}`) of
`revised_arxiv.tex` (`arXiv:2507.14040v2`), proved under standard
Lean axioms:

1. Neumann inverse expansion `M⁻¹ = 2 - M + O(‖1 - M‖²)` and its `M = 1 + τ • H` specialization
   `M⁻¹ = I - τ H + O(τ²)` (`norm_inv_sub_two_sub_le`,
   `norm_inv_one_add_smul_sub_one_sub_smul_le`).
2. Perturbative matrix-logarithm difference expansion `log (M + ε P) - log M = ε P + O(ε τ)`
   and its generator-level specialization (`norm_log_add_smul_sub_log_sub_smul_le`,
   `norm_log_one_add_smul_add_smul_sub_log_le`,
   `norm_generatorLog_add_smul_sub_generatorLog_sub_le`).
3. Appendix A Eq. `\eqref{eq:exp_derivation}` and Remark 5 Eq. `\eqref{eq:drift_recons}`
   perturbative drift-reconstruction error bounds (`reconstructDrift_generatorLog_pert_sub_norm_le`,
   `reconstructDrift_generatorLog_pert_div_eps_norm_le`) and non-degenerate `Fin 2` witness
   (`finTwoPerturbedLogDriftWitness`).

## Main declarations

* `norm_inv_sub_two_sub_le`, `norm_inv_one_add_smul_sub_one_sub_smul_le`
* `norm_log_add_smul_sub_log_sub_smul_le`, `norm_log_one_add_smul_add_smul_sub_log_le`,
  `norm_generatorLog_add_smul_sub_generatorLog_sub_le`
* `reconstructDrift_generatorLog_pert_sub_norm_le`,
  `reconstructDrift_generatorLog_pert_div_eps_norm_le`, `finTwoPerturbedLogDriftWitness`

## Source correspondence

Corresponds to `arXiv:2507.14040v2` (`revised_arxiv.tex`):
* Remark 5 (`\label{eq:drift_recons}`, lines 799–805): finite-difference drift reconstruction for
  perturbed Markov matrices.
* Appendix A (`\label{app:finite_difference}`, lines 1183–1210, `\eqref{eq:exp_derivation}`):
  perturbative Neumann inverse expansion, matrix-logarithm difference expansion, and
  drift-reconstruction remainder bounds.
-/
public section
namespace Papers.arxiv_2507_14040
open scoped BigOperators Matrix NNReal
section PerturbativeLogExpansion
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private lemma pow_sub_pow_eq_sum {R : Type*} [Ring R] (A B : R) :
    ∀ n : ℕ, B ^ n - A ^ n = ∑ j ∈ Finset.range n, B ^ j * (B - A) * A ^ (n - 1 - j)
  | 0 => by simp
  | n + 1 => by
    have ih := pow_sub_pow_eq_sum A B n
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hsplit : B ^ (n + 1) - A ^ (n + 1) = (B ^ n - A ^ n) * A + B ^ n * (B - A) := by
      rw [pow_succ, pow_succ, sub_mul, mul_sub, add_comm, sub_add_sub_cancel]
    rw [hsplit, ih, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hlt : j < n := Finset.mem_range.mp hj
    rw [show n - j = (n - 1 - j) + 1 by omega, pow_succ, mul_assoc]
private lemma norm_pow_mul_mul_pow_le {R : Type*} [NormedRing R] {A B X : R} {r : ℝ}
    (hA : ‖A‖ ≤ r) (hB : ‖B‖ ≤ r) (j m : ℕ) :
    ‖B ^ j * X * A ^ m‖ ≤ r ^ (j + m) * ‖X‖ := by
  have hr : 0 ≤ r := le_trans (norm_nonneg A) hA
  rcases j with _ | j <;> rcases m with _ | m
  · simp
  · rw [pow_zero, one_mul, zero_add]
    exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_pow_le' A (Nat.succ_pos m)).trans (pow_le_pow_left₀ (norm_nonneg _) hA _))
      (norm_nonneg _))).trans_eq (mul_comm _ _)
  · rw [pow_zero, mul_one, add_zero]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_pow_le' B (Nat.succ_pos j)).trans (pow_le_pow_left₀ (norm_nonneg _) hB _))
      (norm_nonneg _))
  · have hBpow : ‖B ^ (j + 1)‖ ≤ r ^ (j + 1) :=
      (norm_pow_le' B (Nat.succ_pos j)).trans (pow_le_pow_left₀ (norm_nonneg _) hB _)
    have hApow : ‖A ^ (m + 1)‖ ≤ r ^ (m + 1) :=
      (norm_pow_le' A (Nat.succ_pos m)).trans (pow_le_pow_left₀ (norm_nonneg _) hA _)
    exact (((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right hBpow (norm_nonneg _)) hApow
        (norm_nonneg _) (mul_nonneg (pow_nonneg hr _) (norm_nonneg _)))).trans_eq
      (by ring)
private lemma norm_pow_sub_pow_le {R : Type*} [NormedRing R] {A B : R} {r : ℝ}
    (hA : ‖A‖ ≤ r) (hB : ‖B‖ ≤ r) {n : ℕ} (hn : 1 ≤ n) :
    ‖B ^ n - A ^ n‖ ≤ (n : ℝ) * r ^ (n - 1) * ‖B - A‖ := by
  rw [pow_sub_pow_eq_sum]
  refine (norm_sum_le _ _).trans
    ((Finset.sum_le_sum (g := fun _ => r ^ (n - 1) * ‖B - A‖) fun j hj => ?_).trans_eq ?_)
  · have hlt : j < n := Finset.mem_range.mp hj
    have hadd : j + (n - 1 - j) = n - 1 := by omega
    simpa [hadd] using norm_pow_mul_mul_pow_le hA hB (X := B - A) j (n - 1 - j)
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
/-- Neumann inverse expansion: if `‖1 - M‖ < 1`, then `M` is invertible and
`‖M⁻¹ - (2 - M)‖ ≤ ‖1 - M‖ ^ 2 / (1 - ‖1 - M‖)`. -/
theorem norm_inv_sub_two_sub_le {M : Matrix ι ι ℝ}
    (hM : let _ := Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℝ); ‖1 - M‖ < 1) :
    let _ := Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℝ)
    IsUnit M ∧ ‖M⁻¹ - (2 - M)‖ ≤ ‖1 - M‖ ^ 2 / (1 - ‖1 - M‖) := by
  open scoped Matrix.Norms.Operator in
  set A : Matrix ι ι ℝ := 1 - M
  have hs1 : Summable fun k : ℕ => A ^ (k + 1) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg A) hM).mul_left ‖A‖)
      fun k => (norm_pow_le' A (Nat.succ_pos k)).trans_eq (pow_succ' ‖A‖ k)
  have hs : Summable fun k : ℕ => A ^ k :=
    (summable_nat_add_iff (f := fun k : ℕ => A ^ k) 1).mp hs1
  have hs2 : Summable fun k : ℕ => A ^ (k + 2) :=
    (summable_nat_add_iff (f := fun k : ℕ => A ^ k) 2).mpr hs
  set S : Matrix ι ι ℝ := ∑' k : ℕ, A ^ k
  have hMS : M * S = 1 := by
    let mulL : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ :=
      ⟨⟨fun X => A * X, fun X Y => mul_add A X Y⟩, fun r X => Matrix.mul_smul A r X⟩
    have hAS : A * S = ∑' k : ℕ, A ^ (k + 1) := by
      change mulL.toAddMonoidHom (∑' k : ℕ, A ^ k) = _
      rw [hs.map_tsum mulL.toAddMonoidHom mulL.continuous_of_finiteDimensional]
      exact tsum_congr fun k => (pow_succ' A k).symm
    have hS_eq : S = 1 + A * S := by rw [hAS]; simpa [S, pow_zero] using hs.tsum_eq_zero_add
    rw [show M = 1 - A from (sub_sub_cancel 1 M).symm, sub_mul, one_mul]
    exact sub_eq_iff_eq_add.mpr hS_eq
  have hSM : S * M = 1 := by
    let mulR : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ :=
      ⟨⟨fun X => X * A, fun X Y => add_mul X Y A⟩, fun r X => Matrix.smul_mul r X A⟩
    have hSA : S * A = ∑' k : ℕ, A ^ (k + 1) := by
      change mulR.toAddMonoidHom (∑' k : ℕ, A ^ k) = _
      rw [hs.map_tsum mulR.toAddMonoidHom mulR.continuous_of_finiteDimensional]
      exact tsum_congr fun k => (pow_succ A k).symm
    have hS_eq : S = 1 + S * A := by rw [hSA]; simpa [S, pow_zero] using hs.tsum_eq_zero_add
    rw [show M = 1 - A from (sub_sub_cancel 1 M).symm, mul_sub, mul_one]
    exact sub_eq_iff_eq_add.mpr hS_eq
  refine ⟨⟨⟨M, S, hMS, hSM⟩, rfl⟩, ?_⟩
  have hdiff : M⁻¹ - (2 - M) = ∑' k : ℕ, A ^ (k + 2) := by
    have hS2 : S = 1 + A + ∑' k : ℕ, A ^ (k + 2) := by
      rw [show S = A ^ 0 + ∑' k : ℕ, A ^ (k + 1) from hs.tsum_eq_zero_add, pow_zero,
        hs1.tsum_eq_zero_add, pow_one, add_assoc]
    have h1A : (1 : Matrix ι ι ℝ) + A = 2 - M := by
      rw [show A = 1 - M from rfl, ← add_sub_assoc, one_add_one_eq_two]
    rw [Matrix.inv_eq_right_inv hMS, hS2, h1A, add_sub_cancel_left]
  rw [hdiff]
  have hterm (k : ℕ) : ‖A ^ (k + 2)‖ ≤ ‖A‖ ^ 2 * ‖A‖ ^ k :=
    (norm_pow_le' A (by omega)).trans_eq (by rw [pow_add, mul_comm])
  exact (norm_tsum_le_tsum_norm hs2.norm).trans
    ((Summable.tsum_le_tsum hterm hs2.norm
      ((summable_geometric_of_lt_one (norm_nonneg A) hM).mul_left _)).trans_eq
      (by rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg A) hM, div_eq_mul_inv]))
/-- Perturbative inverse expansion `(1 + τ • H)⁻¹ = 1 - τ • H + O((τ ‖H‖)²)` when
`0 ≤ τ` and `τ * ‖H‖ < 1`. -/
theorem norm_inv_one_add_smul_sub_one_sub_smul_le {H : Matrix ι ι ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hH : let _ := Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℝ); τ * ‖H‖ < 1) :
    let _ := Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℝ)
    IsUnit (1 + τ • H) ∧ ‖(1 + τ • H)⁻¹ - (1 - τ • H)‖ ≤ (τ * ‖H‖) ^ 2 / (1 - τ * ‖H‖) := by
  open scoped Matrix.Norms.Operator in
  dsimp only
  have hnorm : ‖1 - (1 + τ • H)‖ = τ * ‖H‖ := by
    rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hτ]
  have htwo : (2 : Matrix ι ι ℝ) - (1 + τ • H) = 1 - τ • H := by
    rw [← one_add_one_eq_two, add_sub_add_left_eq_sub]
  have hmain := norm_inv_sub_two_sub_le (M := 1 + τ • H) (by dsimp only; rwa [hnorm])
  dsimp only at hmain
  rwa [hnorm, htwo] at hmain
/-- Perturbative matrix-logarithm difference bound: for `r = ‖1 - M‖ + |ε| * ‖P‖ < 1`,
`‖log (M + ε • P) - log M - ε • P‖ ≤ (r / (1 - r)) * (|ε| * ‖P‖)`. -/
theorem norm_log_add_smul_sub_log_sub_smul_le {M P : Matrix ι ι ℝ} {ε : ℝ}
    (hr : let _ := Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℝ);
      ‖1 - M‖ + |ε| * ‖P‖ < 1) :
    let _ := Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℝ)
    let r := ‖1 - M‖ + |ε| * ‖P‖
    ‖NormedSpace.log (M + ε • P) - NormedSpace.log M - ε • P‖ ≤ (r / (1 - r)) * (|ε| * ‖P‖) := by
  open scoped Matrix.Norms.Operator in
  let _ := TauCeti.normedAlgebraRatOfReal (R := Matrix ι ι ℝ)
  dsimp only
  set r : ℝ := ‖1 - M‖ + |ε| * ‖P‖
  set A : Matrix ι ι ℝ := 1 - M
  set B : Matrix ι ι ℝ := 1 - (M + ε • P)
  have hr0 : 0 ≤ r := add_nonneg (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  have hA_le : ‖A‖ ≤ r := le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  have hBA : B - A = -(ε • P) := by
    rw [show B = 1 - (M + ε • P) from rfl, show A = 1 - M from rfl,
      sub_sub_sub_cancel_left, sub_add_cancel_left]
  have hB_le : ‖B‖ ≤ r := by
    rw [show B = A - ε • P from sub_add_eq_sub_sub 1 M (ε • P)]
    exact (norm_sub_le A (ε • P)).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
  have hBA_norm : ‖B - A‖ = |ε| * ‖P‖ := by rw [hBA, norm_neg, norm_smul, Real.norm_eq_abs]
  have hsA : Summable fun k : ℕ => ((k + 1 : ℚ)⁻¹) • A ^ (k + 1) :=
    NormedSpace.summable_inv_add_one_smul_one_sub_pow (lt_of_le_of_lt hA_le hr)
  have hsB : Summable fun k : ℕ => ((k + 1 : ℚ)⁻¹) • B ^ (k + 1) :=
    NormedSpace.summable_inv_add_one_smul_one_sub_pow (lt_of_le_of_lt hB_le hr)
  let f : ℕ → Matrix ι ι ℝ := fun k => ((k + 1 : ℚ)⁻¹) • (B ^ (k + 1) - A ^ (k + 1))
  have hsf : Summable f := (hsB.sub hsA).congr fun k => (smul_sub _ _ _).symm
  have hsf_shift : Summable fun k : ℕ => f (k + 1) :=
    (summable_nat_add_iff (f := f) 1).mpr hsf
  have hdiff : NormedSpace.log (M + ε • P) - NormedSpace.log M - ε • P =
      -∑' k : ℕ, f (k + 1) := by
    have hlog_sub : NormedSpace.log (M + ε • P) - NormedSpace.log M = -∑' k : ℕ, f k := by
      rw [NormedSpace.log_eq_neg_tsum_inv_mul_one_sub_pow,
        NormedSpace.log_eq_neg_tsum_inv_mul_one_sub_pow, sub_neg_eq_add, ← sub_eq_neg_add,
        ← neg_sub, ← hsB.tsum_sub hsA]
      congr 1; exact tsum_congr fun k => (smul_sub _ _ _).symm
    have hf0 : f 0 = -(ε • P) := by simp [f, hBA]
    rw [hlog_sub, hsf.tsum_eq_zero_add, hf0, neg_add, neg_neg, add_sub_cancel_left]
  rw [hdiff, norm_neg]
  have hterm (k : ℕ) : ‖f (k + 1)‖ ≤ (r * (|ε| * ‖P‖)) * r ^ k := by
    dsimp only [f]
    rw [← Rat.cast_smul_eq_qsmul ℝ, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hpow := norm_pow_sub_pow_le hA_le hB_le (n := k + 2) (by omega)
    rw [hBA_norm] at hpow
    have hcast : (((((k + 1 : ℕ) : ℚ) + 1)⁻¹ : ℚ) : ℝ) = ((k + 2 : ℕ) : ℝ)⁻¹ := by
      push_cast; rw [add_assoc, one_add_one_eq_two]
    have hne : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hcast]
    exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (by
      have hsub : k + 2 - 1 = k + 1 := rfl
      rw [hsub]; field_simp [hne]; ring)
  exact (norm_tsum_le_tsum_norm hsf_shift.norm).trans
    ((Summable.tsum_le_tsum hterm hsf_shift.norm
      ((summable_geometric_of_lt_one hr0 hr).mul_left _)).trans_eq
      (by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr, div_eq_mul_inv, mul_right_comm]))
/-- Specialization of the perturbative matrix-logarithm difference bound to `M = 1 + τ • H`. -/
theorem norm_log_one_add_smul_add_smul_sub_log_le {H P : Matrix ι ι ℝ} {τ ε : ℝ} (hτ : 0 ≤ τ)
    (hr : let _ := Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℝ);
      τ * ‖H‖ + |ε| * ‖P‖ < 1) :
    let _ := Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℝ)
    ‖NormedSpace.log (1 + τ • H + ε • P) - NormedSpace.log (1 + τ • H) - ε • P‖ ≤
      ((τ * ‖H‖ + |ε| * ‖P‖) / (1 - (τ * ‖H‖ + |ε| * ‖P‖))) * (|ε| * ‖P‖) := by
  open scoped Matrix.Norms.Operator in
  dsimp only
  have hnorm : ‖1 - (1 + τ • H)‖ = τ * ‖H‖ := by
    rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hτ]
  have hmain := norm_log_add_smul_sub_log_sub_smul_le (M := 1 + τ • H) (P := P) (ε := ε)
    (by dsimp only; rwa [hnorm])
  dsimp only at hmain
  simpa only [hnorm] using hmain
/-- Generator-level perturbative difference bound for `generatorLog (M + ε • P) τ`. -/
theorem norm_generatorLog_add_smul_sub_generatorLog_sub_le {M P : Matrix ι ι ℝ} {τ ε : ℝ}
    (hτ : 0 < τ)
    (hr : let _ := Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℝ);
      ‖1 - M‖ + |ε| * ‖P‖ < 1) :
    let _ := Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℝ)
    let r := ‖1 - M‖ + |ε| * ‖P‖
    ‖generatorLog (M + ε • P) τ - generatorLog M τ - (ε / τ) • P‖ ≤
      (1 / τ) * (r / (1 - r)) * (|ε| * ‖P‖) := by
  open scoped Matrix.Norms.Operator in
  dsimp only
  have hfactor : generatorLog (M + ε • P) τ - generatorLog M τ - (ε / τ) • P =
      (1 / τ) • (NormedSpace.log (M + ε • P) - NormedSpace.log M - ε • P) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, generatorLog_apply,
      mul_sub, ← mul_assoc, one_div_mul_eq_div]
  rw [hfactor, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hτ.le), mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_log_add_smul_sub_log_sub_smul_le hr)
    (one_div_nonneg.mpr hτ.le)
/-- Appendix A perturbative drift-reconstruction error bound:
`‖τ • (reconstructDrift (generatorLog (M + ε • P) τ) c i - reconstructDrift (generatorLog M τ) c i)`
`- ε • reconstructDrift P c i‖ ≤ |ι| * (r / (1 - r)) * (|ε| * ‖P‖) * max_j ‖c j - c i‖`. -/
theorem reconstructDrift_generatorLog_pert_sub_norm_le {V : Type*} [Nonempty ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {M P : Matrix ι ι ℝ} {τ ε : ℝ} (hτ : 0 < τ)
    (hr : let _ := Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℝ);
      ‖1 - M‖ + |ε| * ‖P‖ < 1)
    (c : ι → V) (i : ι) :
    let _ := Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℝ)
    let r := ‖1 - M‖ + |ε| * ‖P‖
    ‖τ • (reconstructDrift (generatorLog (M + ε • P) τ) c i -
        reconstructDrift (generatorLog M τ) c i) - ε • reconstructDrift P c i‖ ≤
      (Fintype.card ι : ℝ) * ((r / (1 - r)) * (|ε| * ‖P‖)) *
        (Finset.univ.sup' Finset.univ_nonempty fun j => ‖c j - c i‖) := by
  let _ := Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℝ)
  dsimp only
  have hlog : τ • (generatorLog (M + ε • P) τ - generatorLog M τ) =
      NormedSpace.log (M + ε • P) - NormedSpace.log M := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, generatorLog_apply,
      mul_sub, ← mul_assoc, mul_one_div_cancel hτ.ne', one_mul]
  rw [← reconstructDrift_sub_left, ← reconstructDrift_smul_left, hlog, ← reconstructDrift_smul_left]
  set D : Matrix ι ι ℝ := NormedSpace.log (M + ε • P) - NormedSpace.log M - ε • P
  have hcol : ∑ j : ι, |(NormedSpace.log (M + ε • P) - NormedSpace.log M) j i - (ε • P) j i| ≤
      (Fintype.card ι : ℝ) * ‖D‖ := by
    have hle (j : ι) :
        |(NormedSpace.log (M + ε • P) - NormedSpace.log M) j i - (ε • P) j i| ≤ ‖D‖ := by
      rw [← Matrix.sub_apply, ← Real.norm_eq_abs]
      change ((‖D j i‖₊ : ℝ≥0) : ℝ) ≤ _
      rw [Matrix.linfty_opNorm_def, NNReal.coe_le_coe]
      exact (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun j => ∑ k : ι, ‖D j k‖₊) (Finset.mem_univ j))
    exact (Finset.sum_le_sum fun j _ => hle j).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  have hsup : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun j => ‖c j - c i‖ :=
    le_trans (norm_nonneg _) (Finset.le_sup' (fun j => ‖c j - c i‖) (Finset.mem_univ i))
  exact (reconstructDrift_sub_norm_le _ _ c i).trans
    ((mul_le_mul_of_nonneg_right hcol hsup).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (norm_log_add_smul_sub_log_sub_smul_le hr) (Nat.cast_nonneg (Fintype.card ι))) hsup))
/-- Divided-by-`ε` perturbative drift-reconstruction error bound for `ε ≠ 0`. -/
theorem reconstructDrift_generatorLog_pert_div_eps_norm_le {V : Type*} [Nonempty ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {M P : Matrix ι ι ℝ} {τ ε : ℝ} (hτ : 0 < τ)
    (hε : ε ≠ 0)
    (hr : let _ := Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℝ);
      ‖1 - M‖ + |ε| * ‖P‖ < 1)
    (c : ι → V) (i : ι) :
    let _ := Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℝ)
    let r := ‖1 - M‖ + |ε| * ‖P‖
    ‖(τ / ε) • (reconstructDrift (generatorLog (M + ε • P) τ) c i -
        reconstructDrift (generatorLog M τ) c i) - reconstructDrift P c i‖ ≤
      (Fintype.card ι : ℝ) * ((r / (1 - r)) * ‖P‖) *
        (Finset.univ.sup' Finset.univ_nonempty fun j => ‖c j - c i‖) := by
  let _ := Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℝ)
  dsimp only
  have hscale : (τ / ε) • (reconstructDrift (generatorLog (M + ε • P) τ) c i -
        reconstructDrift (generatorLog M τ) c i) - reconstructDrift P c i =
      ε⁻¹ • (τ • (reconstructDrift (generatorLog (M + ε • P) τ) c i -
        reconstructDrift (generatorLog M τ) c i) - ε • reconstructDrift P c i) := by
    rw [smul_sub ε⁻¹, smul_smul, smul_smul, inv_mul_cancel₀ hε, one_smul, div_eq_inv_mul]
  rw [hscale, norm_smul, Real.norm_eq_abs, abs_inv]
  have habs : |ε| ≠ 0 := abs_ne_zero.mpr hε
  exact (mul_le_mul_of_nonneg_left (reconstructDrift_generatorLog_pert_sub_norm_le hτ hr c i)
    (inv_nonneg.mpr (abs_nonneg ε))).trans_eq (by
    rw [← mul_assoc |ε|⁻¹, mul_left_comm |ε|⁻¹ (Fintype.card ι : ℝ),
      mul_left_comm |ε|⁻¹, inv_mul_cancel_left₀ habs])
/-- Concrete non-degenerate `Fin 2` witness instantiating the Neumann inverse expansion,
perturbative matrix-logarithm difference bound, and drift-reconstruction bound. -/
theorem finTwoPerturbedLogDriftWitness :
    let _ := Matrix.linftyOpNormedAddCommGroup (m := Fin 2) (n := Fin 2) (α := ℝ)
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), 1], ![1, -1]]
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), 0], ![1, 0]]
    let τ : ℝ := 1 / 10
    let ε : ℝ := 1 / 20
    let c : Fin 2 → ℝ := ![1, 3]
    let r : ℝ := ‖1 - (1 + τ • H)‖ + |ε| * ‖P‖
    H ≠ 0 ∧ P ≠ 0 ∧ 0 < τ ∧ 0 < ε ∧ reconstructDrift P c 0 ≠ 0 ∧
      IsUnit (1 + τ • H) ∧
      ‖(1 + τ • H)⁻¹ - (1 - τ • H)‖ ≤ (τ * ‖H‖) ^ 2 / (1 - τ * ‖H‖) ∧
      ‖NormedSpace.log (1 + τ • H + ε • P) - NormedSpace.log (1 + τ • H) - ε • P‖ ≤
        ((τ * ‖H‖ + |ε| * ‖P‖) / (1 - (τ * ‖H‖ + |ε| * ‖P‖))) * (|ε| * ‖P‖) ∧
      ‖τ • (reconstructDrift (generatorLog (1 + τ • H + ε • P) τ) c 0 -
          reconstructDrift (generatorLog (1 + τ • H) τ) c 0) - ε • reconstructDrift P c 0‖ ≤
        (Fintype.card (Fin 2) : ℝ) * ((r / (1 - r)) * (|ε| * ‖P‖)) *
          (Finset.univ.sup' Finset.univ_nonempty fun j => ‖c j - c 0‖) := by
  open scoped Matrix.Norms.Operator in
  dsimp only
  set H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), 1], ![1, -1]]
  set P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), 0], ![1, 0]]
  set τ : ℝ := 1 / 10
  set ε : ℝ := 1 / 20
  set c : Fin 2 → ℝ := ![1, 3]
  have hH_ne : H ≠ 0 := fun h => by
    have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 0) h; simp [H] at h00
  have hP_ne : P ≠ 0 := fun h => by
    have h10 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 1 0) h; simp [P] at h10
  have hτ : 0 < τ := by norm_num [τ]
  have hε : 0 < ε := by norm_num [ε]
  have hdrift_ne : reconstructDrift P c 0 ≠ 0 := by
    simp [reconstructDrift_apply, P, c, Fin.sum_univ_two]; norm_num
  have hH_norm : ‖H‖ ≤ 2 := by
    rw [Matrix.linfty_opNorm_def]
    change ((Finset.univ.sup fun i => ∑ j : Fin 2, ‖H i j‖₊ : ℝ≥0) : ℝ) ≤ (2 : ℝ≥0)
    rw [NNReal.coe_le_coe]
    refine Finset.sup_le fun i _ => ?_
    rw [← NNReal.coe_le_coe]
    fin_cases i <;> simp [H, Fin.sum_univ_two] <;> norm_num
  have hP_norm : ‖P‖ ≤ 1 := by
    rw [Matrix.linfty_opNorm_def]
    change ((Finset.univ.sup fun i => ∑ j : Fin 2, ‖P i j‖₊ : ℝ≥0) : ℝ) ≤ (1 : ℝ≥0)
    rw [NNReal.coe_le_coe]
    refine Finset.sup_le fun i _ => ?_
    rw [← NNReal.coe_le_coe]
    fin_cases i <;> simp [P, Fin.sum_univ_two]
  have hτH : τ * ‖H‖ < 1 :=
    (mul_le_mul_of_nonneg_left hH_norm hτ.le).trans_lt (by norm_num [τ])
  have hτHεP : τ * ‖H‖ + |ε| * ‖P‖ < 1 := by
    have h1 : τ * ‖H‖ ≤ (1 / 10 : ℝ) * 2 := mul_le_mul_of_nonneg_left hH_norm hτ.le
    have h2 : |ε| * ‖P‖ ≤ (1 / 20 : ℝ) * 1 := by
      rw [abs_of_pos hε]; exact mul_le_mul_of_nonneg_left hP_norm hε.le
    exact (add_le_add h1 h2).trans_lt (by norm_num)
  have hr : ‖1 - (1 + τ • H)‖ + |ε| * ‖P‖ < 1 := by
    rwa [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hτ.le]
  have hinv := norm_inv_one_add_smul_sub_one_sub_smul_le hτ.le hτH
  have hlog := norm_log_one_add_smul_add_smul_sub_log_le hτ.le hτHεP
  have hpert := reconstructDrift_generatorLog_pert_sub_norm_le hτ hr c 0
  exact ⟨hH_ne, hP_ne, hτ, hε, hdrift_ne, hinv.1, hinv.2, hlog, hpert⟩
end PerturbativeLogExpansion
end Papers.arxiv_2507_14040
