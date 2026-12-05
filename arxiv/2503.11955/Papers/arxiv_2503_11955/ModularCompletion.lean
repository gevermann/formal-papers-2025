module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Shibukawa, S. Tsuchimi, "A
   generalization of Zwegers' multivariable $\mu$-function", arXiv:2503.11955,
   https://arxiv.org/abs/2503.11955v1. Original paper copyright (c) 2025 G. Shibukawa and
   S. Tsuchimi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11955.MultivariableMu
public import Papers.arxiv_2503_11955.ThetaAndR

import PaperLib.NumberTheory.ModularForms.MordellIntegral
import PaperLib.NumberTheory.ModularForms.WeierstrassZeta
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.Normed.Group.Bounded
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair

/-!
# Modular Transformations and Completion of $M_N$

Formalization of Theorem 3 (`thm: MN modular`, eqs. (1.37)--(1.38)) and Theorem 4
(`thm: modular completion`, eqs. (1.39)--(1.42)) from G. Shibukawa and S. Tsuchimi,
*"A generalization of Zwegers' multivariable $\mu$-function"* (`arXiv:2503.11955`),
proved strictly under standard Lean axioms.

## Main declarations

* Discrete Fourier orthogonality: `fourierMatrix_mul_conjFourierMatrix`,
  `conjFourierMatrix_mul_fourierMatrix`.
* Holomorphy in $u_0$: `differentiableAt_multiMu_update`, `differentiableAt_vecMu_update`.
* Auxiliary one-variable holomorphic comparison and vector Mordell integral:
  `sliceVec`, `tildeH`, `tildeH1`, `tildeH_eq_tildeH1`, `differentiable_tildeH1`,
  `tildeH1_add_N_tau`, `tildeH1_add_N`, `vecH`, `vecH_add_N_tau`, `vecH_add_N`,
  `tildeH1_eq_vecH`.
* Theorem 3 (`thm: MN modular`): `vecMu_T_smul` (1.37), `vecMu_S_smul` (1.38).
* Theorem 4 (`thm: modular completion`): `vecMuCompletion_add_one` (1.39),
  `vecMuCompletion_add_tau` (1.40), `vecMuCompletion_T_smul` (1.41),
  `vecMuCompletion_S_smul` (1.42).

## Source correspondence

* `main.tex` (`arXiv:2503.11955v1`):
  - Section 1, Theorem 3 (`thm: MN modular`, `L627-643`, eqs. (1.37)--(1.38)).
  - Section 1, Theorem 4 (`thm: modular completion`, `L647-677`, eqs. (1.39)--(1.42)).
  - Section 3, proofs (`L1527-1704`).

## Formalization Notes

None (in the proof of Theorem 3 at `main.tex:1559`, the printed sign/factor $-2(-i)^N$ on
$H_N(u+N\tau) - (-1)^N e^{2\pi i u} q^{N/2} H_N(u)$ is $2(-i)^{N-1} = 2i(-i)^N$; and in the
proof of Theorem 4 at `main.tex:1695`, $R(\cdot; N\tau)$ inside the $S$-transform stands for
$R(\cdot; -1/(N\tau))$).
-/

namespace Papers.arxiv_2503_11955

open Complex Filter Matrix Metric Set Topology
open scoped UpperHalfPlane Real

public section

/-! ### 1. Private Lattice, Exponential, Square-Root, and Matrix Helpers -/

private lemma coe_modular_T_smul (τ : ℍ) : ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
  rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]; push_cast; ring

private lemma coe_modular_S_smul (τ : ℍ) : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
  rw [UpperHalfPlane.modular_S_smul]; simp [neg_div]

private lemma div_mem_lattice_S_smul_iff (τ : ℍ) (z : ℂ) :
    z / (τ : ℂ) ∈ (ModularGroup.S • τ).periodPair.lattice ↔ z ∈ τ.periodPair.lattice := by
  have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  rw [PeriodPair.mem_lattice, PeriodPair.mem_lattice]
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_modular_S_smul]
  constructor
  · rintro ⟨m, n, hmn⟩; refine ⟨n, -m, ?_⟩
    have hmul := congrArg (· * (τ : ℂ)) hmn; field_simp [hτ] at hmul
    push_cast; linear_combination hmul
  · rintro ⟨m, n, rfl⟩; refine ⟨-n, m, ?_⟩; push_cast; field_simp [hτ]; ring

private lemma notMem_lattice_add_int_mul_tau {τ : ℍ} {w : ℂ} (hw : w ∉ τ.periodPair.lattice)
    (m : ℤ) : w + (m : ℂ) * (τ : ℂ) ∉ τ.periodPair.lattice := fun h ↦ hw <|
  (τ.periodPair.lattice.add_mem_iff_left (by
    simpa using UpperHalfPlane.intCast_mul_add_intCast_mem_lattice_periodPair τ m 0)).mp h

private lemma notMem_lattice_sub_left {τ : ℍ} {z w : ℂ}
    (h : z - w ∉ τ.periodPair.lattice) : w - z ∉ τ.periodPair.lattice := fun hm ↦
  h (by rw [show z - w = -(w - z) by ring]; exact τ.periodPair.lattice.neg_mem hm)

private lemma notMem_lattice_of_im_gt_zero_lt {τ : ℍ} {z : ℂ}
    (h0 : 0 < z.im) (h1 : z.im < τ.im) : z ∉ τ.periodPair.lattice := by
  intro hz; obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hz
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂] at hmn
  have him : (m : ℝ) * τ.im = z.im := by
    simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im hmn
  rcases le_or_gt m 0 with hm | hm
  · have : (m : ℝ) ≤ 0 := Int.cast_nonpos.mpr hm; nlinarith [τ.im_pos]
  · have : (1 : ℝ) ≤ (m : ℝ) := Int.cast_one_le_of_pos hm; nlinarith [τ.im_pos]

private lemma notMem_lattice_one_div_two (τ : ℍ) : (1 / 2 : ℂ) ∉ τ.periodPair.lattice := by
  simpa [UpperHalfPlane.periodPair_ω₂] using τ.periodPair.ω₂_div_two_notMem_lattice

private lemma third_tau_notMem_lattice (τ : ℍ) : (τ : ℂ) / 3 ∉ τ.periodPair.lattice :=
  notMem_lattice_of_im_gt_zero_lt (by simp; linarith [τ.im_pos]) (by simp; linarith [τ.im_pos])

private lemma third_tau_shift_notMem_lattice {N : ℕ} (τ : ℍ) :
    (τ : ℂ) / 3 + 1 / (2 * (N : ℂ)) ∉ τ.periodPair.lattice :=
  notMem_lattice_of_im_gt_zero_lt (by simp; linarith [τ.im_pos]) (by simp; linarith [τ.im_pos])

private lemma eq_zero_of_continuous_notMem_slice {N : ℕ} (τ : ℍ) {g : ℂ → ℂ} (hg : Continuous g)
    (z₀ : ℂ) (hg_off : ∀ z : ℂ, z - (N : ℂ) * z₀ ∉ τ.periodPair.lattice → g z = 0)
    (w : ℂ) : g w = 0 := by
  have hcont_t : Tendsto (fun z : ℂ ↦ z - (N : ℂ) * z₀) (𝓝[≠] w) (𝓝[≠] (w - (N : ℂ) * z₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_id.sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun z hz ↦ mem_compl_singleton_iff.mpr
        fun h ↦ mem_compl_singleton_iff.mp hz (by linear_combination h)))
  exact tendsto_nhds_unique (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' ((hcont_t.eventually
      (τ.periodPair.eventually_notMem_lattice (w - (N : ℂ) * z₀))).mono fun z hz ↦
      (hg_off z hz).symm))

private lemma update_add_apply {α : Type*} [DecidableEq α] {u : α → ℂ} (r : α) (c : ℂ) (j : α) :
    Function.update u r (u r + c) j = u j + if j = r then c else 0 := by
  by_cases hj : j = r <;> simp [hj]

private lemma sumVec_update_add {N : ℕ} (u : Fin (N + 1) → ℂ) (r : Fin (N + 1)) (c : ℂ) :
    sumVec (Function.update u r (u r + c)) = sumVec u + c := by
  rw [sumVec_def, sumVec_def, Finset.sum_update_of_mem (Finset.mem_univ r),
    Finset.sdiff_singleton_eq_erase, Finset.sum_erase_eq_sub (Finset.mem_univ r)]; ring

private lemma sumVec_update_sub_add {N : ℕ} (u : Fin (N + 1) → ℂ) {r s : Fin (N + 1)}
    (hrs : r ≠ s) (z : ℂ) :
    sumVec (Function.update (Function.update u r (u r - z)) s (u s + z)) = sumVec u := by
  rw [show u s + z = Function.update u r (u r - z) s + z by rw [Function.update_of_ne hrs.symm],
    sumVec_update_add, show u r - z = u r + (-z) by ring, sumVec_update_add]; ring

private lemma neg_one_pow_sq (n : ℕ) : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

private lemma neg_one_pow_three (n : ℕ) :
    (-1 : ℂ) ^ n * (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = (-1 : ℂ) ^ n := by rw [neg_one_pow_sq, one_mul]

private lemma zetaRoot_two_mul_sq {N : ℕ} (hN0 : (N : ℂ) ≠ 0) (k : Fin N) :
    zetaRoot (2 * N) ^ (k.1 ^ 2) = cexp (π * I * (k : ℂ) ^ 2 / (N : ℂ)) := by
  rw [zetaRoot_pow_nat]; congr 1; push_cast; field_simp [hN0]

private lemma cexp_neg_two_pi_I_mul_nat (k : ℕ) : cexp (-2 * π * I * (k : ℂ)) = 1 := by
  have h := Complex.exp_int_mul_two_pi_mul_I (-(k : ℤ))
  rwa [show (((-(k : ℤ) : ℤ) : ℂ) * (2 * π * I)) = -2 * π * I * (k : ℂ) by push_cast; ring] at h

private lemma cexp_pi_mul_I_mul_nat (n : ℕ) : cexp (π * I * (n : ℂ) / 2) = I ^ n := by
  have hI : I = cexp (π * I / 2) := by
    rw [show π * I / 2 = (π / 2 : ℝ) * I by push_cast; ring, Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  nth_rw 2 [hI]; rw [← Complex.exp_nat_mul]; congr 1; ring

private lemma cexp_neg_pi_mul_I_mul_nat (n : ℕ) : cexp (-(π * I * (n : ℂ) / 2)) = (-I) ^ n := by
  rw [Complex.exp_neg, cexp_pi_mul_I_mul_nat, ← inv_pow, inv_I]

private lemma cexp_pi_mul_I_nat (n : ℕ) : cexp (π * I * (n : ℂ)) = (-1 : ℂ) ^ n := by
  rw [show π * I * (n : ℂ) = (n : ℂ) * (π * I) by ring, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

private lemma nat_cpow_half_sq (N : ℕ) : ((N : ℂ) ^ (1 / 2 : ℂ)) ^ 2 = (N : ℂ) := by
  rw [show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num]
  exact Complex.cpow_nat_inv_pow _ (by norm_num)

private lemma cpow_half_mulUpperHalfPlane {N : ℕ} (hN : 0 < N) (τ : ℍ) :
    (-I * ((mulUpperHalfPlane hN τ : ℍ) : ℂ)) ^ (1 / 2 : ℂ) =
      (N : ℂ) ^ (1 / 2 : ℂ) * (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : ((N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hx_ne : -I * (τ : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (UpperHalfPlane.ne_zero τ)
  rw [coe_mulUpperHalfPlane, show -I * ((N : ℂ) * (τ : ℂ)) = ((N : ℝ) : ℂ) * (-I * (τ : ℂ)) by
    push_cast; ring, Complex.cpow_def_of_ne_zero (mul_ne_zero hN_ne hx_ne),
    Complex.log_ofReal_mul hN_pos hx_ne, Complex.ofReal_log hN_pos.le, add_mul, Complex.exp_add,
    ← Complex.cpow_def_of_ne_zero hN_ne, ← Complex.cpow_def_of_ne_zero hx_ne]; simp

private lemma neg_I_tau_cpow_half_ne_zero (τ : ℍ) : (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := by
  rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
  exact Or.inl (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (UpperHalfPlane.ne_zero τ))

private lemma vecR_apply_eq {N : ℕ} (hN : 0 < N) (u : ℂ) (τ : ℍ) (k : Fin N) :
    vecR hN u τ k = (-1 : ℂ) ^ (k : ℕ) * cexp (-2 * π * I * (k : ℂ) * u / (N : ℂ)) *
      cexp (-π * I * (k : ℂ) ^ 2 * (τ : ℂ) / (N : ℂ)) *
      ModularForm.zwegersR (u + (k : ℂ) * (τ : ℂ) + ((N : ℂ) + 1) / 2)
        (mulUpperHalfPlane hN τ) := by
  rw [vecR_apply]; congr 2; exact UpperHalfPlane.ext (coe_mulUpperHalfPlane hN τ).symm

/-- Discrete Fourier orthogonality $Z_N Z_N^* = N I_N$. -/
theorem fourierMatrix_mul_conjFourierMatrix (N : ℕ) :
    fourierMatrix N * conjFourierMatrix N = (N : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Subsingleton.elim _ _
  ext j l; rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hterm (k : Fin N) : fourierMatrix N j k * conjFourierMatrix N k l =
      (zetaRoot N ^ ((l.1 : ℤ) - (j.1 : ℤ))) ^ k.1 := by
    rw [fourierMatrix_apply, conjFourierMatrix_apply, ← zpow_natCast (zetaRoot N) (k.1 * l.1),
      ← zpow_add₀ (zetaRoot_ne_zero N), ← zpow_natCast, ← _root_.zpow_mul]
    congr 1; push_cast; ring
  simp_rw [hterm, Fin.sum_univ_eq_sum_range]
  by_cases hjl : j = l
  · subst hjl; simp
  · simp only [hjl, ↓reduceIte, mul_zero]; set r : ℂ := zetaRoot N ^ ((l.1 : ℤ) - (j.1 : ℤ))
    have hr_ne : r ≠ 1 := fun hr1 ↦ by
      dsimp only [r] at hr1; rw [zetaRoot_pow, Complex.exp_eq_one_iff] at hr1
      obtain ⟨m, hm⟩ := hr1
      have hdiv : (((l.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℂ) / (N : ℂ) = (m : ℂ) :=
        mul_left_cancel₀ (by simp [Real.pi_ne_zero, I_ne_zero] : (2 * π * I : ℂ) ≠ 0)
          (by linear_combination hm)
      have hint : (l.1 : ℤ) - (j.1 : ℤ) = m * (N : ℤ) := by
        exact_mod_cast (div_eq_iff (Nat.cast_ne_zero.mpr hN.ne')).mp hdiv
      have hm0 : m = 0 := by nlinarith [j.isLt, l.isLt]
      rw [hm0, zero_mul, sub_eq_zero] at hint; exact hjl (Fin.ext (by omega))
    have hrN : r ^ N = 1 := by
      dsimp only [r]; rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul,
        zpow_natCast, zetaRoot_pow_eq_one, _root_.one_zpow]
    rw [geom_sum_eq hr_ne N, hrN, sub_self, zero_div]

/-- Conjugate discrete Fourier orthogonality $Z_N^* Z_N = N I_N$. -/
theorem conjFourierMatrix_mul_fourierMatrix (N : ℕ) :
    conjFourierMatrix N * fourierMatrix N = (N : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext j l; have hjl := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M l j)
    (fourierMatrix_mul_conjFourierMatrix N)
  have hswap : (l = j) ↔ (j = l) := eq_comm
  simp only [Matrix.mul_apply, fourierMatrix_apply, conjFourierMatrix_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hswap] at hjl ⊢
  refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans hjl
  rw [mul_comm, Nat.mul_comm j.1 x.1, Nat.mul_comm x.1 l.1]

/-! ### 2. Holomorphy of `multiMu` and `vecMu` in $u_0$ -/

private lemma summable_prod_fin_int_of_nonneg {N : ℕ} {g : Fin N → ℤ → ℝ}
    (hg_nn : ∀ j m, 0 ≤ g j m) (hg : ∀ j : Fin N, Summable (g j)) :
    Summable fun n : Fin N → ℤ ↦ ∏ j : Fin N, g j (n j) := by
  induction N with
  | zero => exact Summable.of_finite
  | succ N ih =>
    let e : ℤ × (Fin N → ℤ) ≃ (Fin (N + 1) → ℤ) :=
      { toFun := fun p ↦ Fin.cons (α := fun _ ↦ ℤ) p.1 p.2
        invFun := fun n ↦ (n 0, Fin.tail n)
        left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
        right_inv := fun n ↦ by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i }
    rw [← e.summable_iff, show ((fun n ↦ ∏ j : Fin (N + 1), g j (n j)) ∘ e) =
        fun p ↦ g 0 p.1 * ∏ j : Fin N, g (Fin.succ j) (p.2 j) from by
      ext ⟨m, r⟩; exact Fin.prod_univ_succ fun j ↦ g j (Fin.cons (α := fun _ ↦ ℤ) m r j)]
    exact (summable_prod_of_nonneg fun ⟨m, r⟩ ↦ mul_nonneg (hg_nn 0 m)
      (Finset.prod_nonneg fun j _ ↦ hg_nn (Fin.succ j) (r j))).mpr
      ⟨fun m ↦ (ih (fun j ↦ hg_nn (Fin.succ j)) (fun j ↦ hg (Fin.succ j))).mul_left (g 0 m),
       by simp_rw [tsum_mul_left]; exact (hg 0).mul_right _⟩

private lemma summable_norm_multiMu_tail {N : ℕ} (u : Fin (N + 1) → ℂ) (τ : ℍ) :
    Summable fun n : Fin N → ℤ ↦
      ‖∏ j : Fin N, ((-1 : ℂ) ^ (n j) * cexp (-2 * π * I * (n j : ℂ) * u (Fin.succ j)) *
        qParam τ ^ ((n j) * (n j + 1) / 2) / τ.jacobiOddTheta (u (Fin.succ j)))‖ := by
  let g : Fin N → ℤ → ℝ := fun j m ↦
    ‖(-1 : ℂ) ^ m * cexp (-2 * π * I * (m : ℂ) * u (Fin.succ j)) *
      qParam τ ^ (m * (m + 1) / 2) / τ.jacobiOddTheta (u (Fin.succ j))‖
  have hg (j : Fin N) : Summable (g j) := by
    have hq := (QCalculus.summable_norm_qThetaSeries (norm_qParam_lt_one τ)
      (neg_ne_zero.mpr (xCoord_ne_zero (u (Fin.succ j))))).comp_injective neg_injective
    refine (hq.div_const ‖τ.jacobiOddTheta (u (Fin.succ j))‖).congr fun m ↦ ?_
    dsimp only [Function.comp_apply, g]
    simp only [norm_div, norm_mul, norm_zpow, norm_neg, norm_one, _root_.one_zpow, one_mul]
    rw [xCoord_def, ← norm_zpow, ← Complex.exp_int_mul,
      show (-m) * ((-m) - 1) / 2 = m * (m + 1) / 2 by congr 1; ring,
      show ((-m : ℤ) : ℂ) * (2 * π * I * u (Fin.succ j)) =
        -2 * π * I * (m : ℂ) * u (Fin.succ j) by push_cast; ring]
  exact (summable_prod_fin_int_of_nonneg (fun _ _ ↦ norm_nonneg _) hg).congr
    fun n ↦ (norm_prod _ _).symm

/-- Holomorphy of `w ↦ multiMu (Function.update u 0 w) τ` at any `w₀ ∉ τ.periodPair.lattice`. -/
theorem differentiableAt_multiMu_update {N : ℕ} (u : Fin (N + 1) → ℂ) (τ : ℍ) {w₀ : ℂ}
    (hw₀ : w₀ ∉ τ.periodPair.lattice) :
    DifferentiableAt ℂ (fun w ↦ multiMu (Function.update u 0 w) τ) w₀ := by
  obtain ⟨ε, hε_pos, hε⟩ := Metric.isOpen_iff.mp τ.periodPair.isClosed_lattice.isOpen_compl w₀ hw₀
  set r : ℝ := ε / 2; have hr : 0 < r := half_pos hε_pos; set K : Set ℂ := closedBall w₀ r
  have hK_sub : K ⊆ (τ.periodPair.lattice)ᶜ := fun w hw ↦
    hε (mem_ball.mpr ((mem_closedBall.mp hw).trans_lt (half_lt_self hε_pos)))
  set M : ℝ := ‖w₀‖ + r; set A₁ : ℝ := Real.exp (2 * π * M)
  set A₀ : ℝ := Real.exp (-2 * π * M); set B₀ : ℝ := Real.exp (π * M)
  have hw_norm (w : ℂ) (hw : w ∈ K) : ‖w‖ ≤ M := by
    have hd : ‖w - w₀‖ ≤ r := dist_eq_norm w w₀ ▸ mem_closedBall.mp hw
    linarith [norm_sub_norm_le w w₀]
  have hx_bound (w : ℂ) (hw : w ∈ K) : A₀ ≤ ‖xCoord w‖ ∧ ‖xCoord w‖ ≤ A₁ := by
    obtain ⟨h1, h2⟩ := abs_le.mp ((Complex.abs_im_le_norm w).trans (hw_norm w hw))
    rw [xCoord_def, Complex.norm_exp,
      show (2 * π * I * w).re = -2 * π * w.im by simp [Complex.mul_re]]
    exact ⟨Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos]),
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])⟩
  have hq_pos : 0 < ‖qParam τ‖ := norm_pos_iff.mpr (qParam_ne_zero τ)
  have hq_lt : ‖qParam τ‖ < 1 := norm_qParam_lt_one τ
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp (by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by simpa using hq_lt)).const_mul A₁ :
    Tendsto (fun m : ℕ ↦ A₁ * ‖qParam τ‖ ^ m) atTop (𝓝 0)) (1 / 2) (by norm_num)
  obtain ⟨M₂, hM₂⟩ := Filter.tendsto_atTop_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ hq_pos).mpr hq_lt)).const_mul_atTop
      (Real.exp_pos _)) 2
  set M₀ : ℤ := ↑(max M₁ M₂)
  have htail_bound (s : ℤ) (hs : s ∉ Finset.Icc (-M₀) M₀) (w : ℂ) (hw : w ∈ K) :
      ‖(1 - xCoord w * qParam τ ^ s)⁻¹‖ ≤ 2 := by
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hs
    have hnorm_ge : (1 / 2 : ℝ) ≤ ‖1 - xCoord w * qParam τ ^ s‖ := by
      rcases hs with hlt | hgt
      · obtain ⟨m, rfl, hm⟩ : ∃ m : ℕ, s = -(m : ℤ) ∧ M₂ ≤ m := ⟨(-s).toNat, by omega, by omega⟩
        rw [_root_.zpow_neg, zpow_natCast]
        have hxq : 2 ≤ ‖xCoord w‖ * (‖qParam τ‖⁻¹) ^ m :=
          (hM₂ m hm).trans (mul_le_mul_of_nonneg_right (hx_bound w hw).1 (by positivity))
        have htri := norm_sub_norm_le (xCoord w * (qParam τ ^ m)⁻¹) (1 : ℂ)
        rw [norm_sub_rev, norm_one, norm_mul, norm_inv, norm_pow, ← inv_pow] at htri; linarith
      · obtain ⟨m, rfl, hm⟩ : ∃ m : ℕ, s = (m : ℤ) ∧ M₁ ≤ m := ⟨s.toNat, by omega, by omega⟩
        rw [zpow_natCast]
        have hd := hM₁ m hm; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
        have hxq : ‖xCoord w‖ * ‖qParam τ‖ ^ m ≤ 1 / 2 :=
          (mul_le_mul_of_nonneg_right (hx_bound w hw).2 (by positivity)).trans hd.le
        have htri := norm_sub_norm_le (1 : ℂ) (xCoord w * qParam τ ^ m)
        rw [norm_one, norm_mul, norm_pow] at htri; linarith
    rw [norm_inv]; exact (inv_le_inv₀ (by linarith) (by norm_num)).mpr hnorm_ge |>.trans_eq
      (by norm_num)
  have hx_cont : Continuous xCoord := by
    rw [show xCoord = fun w ↦ cexp (2 * π * I * w) from funext xCoord_def]; fun_prop
  have hfin_bound : ∀ S : Finset ℤ, ∃ C_fin : ℝ,
      0 ≤ C_fin ∧ ∀ s ∈ S, ∀ w ∈ K, ‖(1 - xCoord w * qParam τ ^ s)⁻¹‖ ≤ C_fin := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, le_rfl, by simp⟩
    | @insert s S _ ih =>
      obtain ⟨C_S, hC_S, hS⟩ := ih
      obtain ⟨C_s, hC_s⟩ := (isCompact_closedBall w₀ r).exists_bound_of_continuousOn
        (ContinuousOn.inv₀ (continuousOn_const.sub (hx_cont.continuousOn.mul continuousOn_const))
          fun w hw ↦ sub_ne_zero.mpr (xCoord_mul_qParam_zpow_ne_one (hK_sub hw) s).symm)
      refine ⟨max C_s C_S, le_trans hC_S (le_max_right _ _), fun t ht w hw ↦ ?_⟩
      rcases Finset.mem_insert.mp ht with rfl | htS
      · exact (hC_s w hw).trans (le_max_left _ _)
      · exact (hS t htS w hw).trans (le_max_right _ _)
  obtain ⟨C_fin, _, hC_fin⟩ := hfin_bound (Finset.Icc (-M₀) M₀); set C : ℝ := max 2 C_fin
  have hinv_bound (s : ℤ) (w : ℂ) (hw : w ∈ K) : ‖(1 - xCoord w * qParam τ ^ s)⁻¹‖ ≤ C := by
    by_cases hs : s ∈ Finset.Icc (-M₀) M₀
    · exact (hC_fin s hs w hw).trans (le_max_right _ _)
    · exact (htail_bound s hs w hw).trans (le_max_left _ _)
  let P : (Fin N → ℤ) → ℂ := fun n ↦
    ∏ j : Fin N, ((-1 : ℂ) ^ (n j) * cexp (-2 * π * I * (n j : ℂ) * u (Fin.succ j)) *
      qParam τ ^ ((n j) * (n j + 1) / 2) / τ.jacobiOddTheta (u (Fin.succ j)))
  let F : (Fin N → ℤ) → ℂ → ℂ := fun n w ↦
    (cexp (π * I * w) / (1 - xCoord w * qParam τ ^ intSum n)) * P n
  have hF_eq (w : ℂ) : multiMu (Function.update u 0 w) τ = ∑' n, F n w := by
    rw [multiMu_def]; exact tsum_congr fun n ↦ by
      simp only [F, P, Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _)]
  have hF_diff (n : Fin N → ℤ) : DifferentiableOn ℂ (F n) (ball w₀ r) := fun w hw ↦ by
    have hne : 1 - xCoord w * qParam τ ^ intSum n ≠ 0 :=
      sub_ne_zero.mpr (xCoord_mul_qParam_zpow_ne_one (hK_sub (ball_subset_closedBall hw)) _).symm
    have hx : DifferentiableAt ℂ xCoord w := by
      rw [show xCoord = fun z ↦ cexp (2 * π * I * z) from funext xCoord_def]; fun_prop
    exact (((((differentiable_id.const_mul (π * I)).cexp w).div ((differentiableAt_const 1).sub
      (hx.mul_const _)) hne).mul_const (P n))).differentiableWithinAt
  have hF_le (n : Fin N → ℤ) (w : ℂ) (hw : w ∈ ball w₀ r) : ‖F n w‖ ≤ B₀ * C * ‖P n‖ := by
    have hwK : w ∈ K := ball_subset_closedBall hw
    have hexp_le : ‖cexp (π * I * w)‖ ≤ B₀ := by
      rw [Complex.norm_exp, show (π * I * w).re = -π * w.im by simp [Complex.mul_re]]
      exact Real.exp_le_exp.mpr (by
        nlinarith [Real.pi_pos, (abs_le.mp ((Complex.abs_im_le_norm w).trans (hw_norm w hwK))).1])
    dsimp only [F]; rw [norm_mul, div_eq_mul_inv, norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hexp_le (hinv_bound _ w hwK)
      (norm_nonneg _) (Real.exp_pos _).le) (norm_nonneg _)
  exact (((Complex.differentiableOn_tsum_of_summable_norm
    ((summable_norm_multiMu_tail u τ).mul_left (B₀ * C)) hF_diff isOpen_ball hF_le) w₀
    (mem_ball_self hr)).differentiableAt (ball_mem_nhds w₀ hr)).congr_of_eventuallyEq
    (Eventually.of_forall hF_eq)

/-- Holomorphy of `w ↦ vecMu (Function.update u 0 w) τ k` at any `w₀ ∉ τ.periodPair.lattice`. -/
theorem differentiableAt_vecMu_update {N : ℕ} (u : Fin (N + 1) → ℂ) (τ : ℍ) {w₀ : ℂ}
    (hw₀ : w₀ ∉ τ.periodPair.lattice) (k : Fin N) :
    DifferentiableAt ℂ (fun w ↦ vecMu (Function.update u 0 w) τ k) w₀ := by
  have hsum_aff (w : ℂ) : sumVec (Function.update u 0 w) = w + (sumVec u - u 0) := by
    rw [show w = u 0 + (w - u 0) by ring, sumVec_update_add]; ring
  have hupd_eq (w : ℂ) : Function.update (Function.update u 0 w) 0
      (Function.update u 0 w 0 + (k : ℂ) * (τ : ℂ)) =
        Function.update u 0 (w + (k : ℂ) * (τ : ℂ)) := by
    ext j; by_cases hj : j = 0 <;> simp [hj]
  rw [show (fun w ↦ vecMu (Function.update u 0 w) τ k) = fun w ↦ (-1 : ℂ) ^ (k : ℕ) *
      cexp (-2 * π * I * (k : ℂ) * (w + (sumVec u - u 0)) / (N : ℂ) -
        π * I * (k : ℂ) ^ 2 * (τ : ℂ) / (N : ℂ)) *
      multiMu (Function.update u 0 (w + (k : ℂ) * (τ : ℂ))) τ from by
    ext w; rw [vecMu_apply, hsum_aff w, hupd_eq w]]
  have hpre : DifferentiableAt ℂ (fun w : ℂ ↦ (-1 : ℂ) ^ (k : ℕ) *
      cexp (-2 * π * I * (k : ℂ) * (w + (sumVec u - u 0)) / (N : ℂ) -
        π * I * (k : ℂ) ^ 2 * (τ : ℂ) / (N : ℂ))) w₀ := by fun_prop
  have hk_notMem : w₀ + (k : ℂ) * (τ : ℂ) ∉ τ.periodPair.lattice := by
    simpa only [Int.cast_natCast] using notMem_lattice_add_int_mul_tau hw₀ (k : ℤ)
  exact hpre.mul ((differentiableAt_multiMu_update u τ hk_notMem).comp w₀
    ((differentiable_id.add_const _) w₀))

/-! ### 3. Theorem 3 (1.37): $T$-Transformation of $M_N$ -/

private lemma multiMu_T_smul_shift {N : ℕ} (u : Fin (N + 1) → ℂ) (τ : ℍ) (k : ℕ) :
    multiMu (Function.update u 0 (u 0 + (k : ℂ) * ((ModularGroup.T • τ : ℍ) : ℂ)))
        (ModularGroup.T • τ) =
      (-1 : ℂ) ^ k * cexp (-π * I * (N : ℂ) / 4) *
        multiMu (Function.update u 0 (u 0 + (k : ℂ) * (τ : ℂ))) τ := by
  have hT : ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := coe_modular_T_smul τ
  rw [multiMu_def, multiMu_def, ← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
  simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _)]
  have h0 : u 0 + (k : ℂ) * ((ModularGroup.T • τ : ℍ) : ℂ) =
      (u 0 + (k : ℂ) * (τ : ℂ)) + (k : ℂ) := by rw [hT]; ring
  have hexp0 : cexp (π * I * (u 0 + (k : ℂ) * ((ModularGroup.T • τ : ℍ) : ℂ))) =
      (-1 : ℂ) ^ k * cexp (π * I * (u 0 + (k : ℂ) * (τ : ℂ))) := by
    rw [h0, mul_add, Complex.exp_add, cexp_pi_mul_I_nat]; ring
  have hx0 : xCoord (u 0 + (k : ℂ) * ((ModularGroup.T • τ : ℍ) : ℂ)) =
      xCoord (u 0 + (k : ℂ) * (τ : ℂ)) := by
    rw [h0, xCoord_def, xCoord_def, mul_add, Complex.exp_add,
      show 2 * π * I * (k : ℂ) = ((k : ℕ) : ℂ) * (2 * π * I) by ring,
      Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
  have hprod :
      (∏ j : Fin N, ((-1 : ℂ) ^ (n j) * cexp (-2 * π * I * (n j : ℂ) * u (Fin.succ j)) *
          qParam (ModularGroup.T • τ) ^ ((n j) * (n j + 1) / 2) /
          (ModularGroup.T • τ).jacobiOddTheta (u (Fin.succ j)))) =
        cexp (-π * I * (N : ℂ) / 4) *
          ∏ j : Fin N, ((-1 : ℂ) ^ (n j) * cexp (-2 * π * I * (n j : ℂ) * u (Fin.succ j)) *
            qParam τ ^ ((n j) * (n j + 1) / 2) / τ.jacobiOddTheta (u (Fin.succ j))) := by
    rw [show cexp (-π * I * (N : ℂ) / 4) = ∏ _j : Fin N, cexp (-π * I / 4) by
        rw [Finset.prod_const, Finset.card_fin, ← Complex.exp_nat_mul]; congr 1; ring,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [qParam_add_one, UpperHalfPlane.jacobiOddTheta_add_one_tau,
      show cexp (-π * I / 4) = (cexp (π * I / 4))⁻¹ by rw [← Complex.exp_neg]; congr 1; ring]
    simp only [div_eq_mul_inv, mul_inv]; ring
  rw [hexp0, hx0, hprod, qParam_add_one]; ring

/-- Theorem 3 (`thm: MN modular`, (1.37), `main.tex:631-633`): modular $T$-transformation of
$M_N(u_0, \dots, u_N; \tau)$. -/
theorem vecMu_T_smul {N : ℕ} (u : Fin (N + 1) → ℂ) (τ : ℍ) :
    vecMu u τ =
      cexp (π * I * (N : ℂ) / 4) • (diagTMatrix N *ᵥ vecMu u (ModularGroup.T • τ)) := by
  funext k; have hN0 : (N : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by rintro rfl; exact k.elim0)).ne'
  simp only [Pi.smul_apply, smul_eq_mul, diagTMatrix_mulVec, vecMu_apply, multiMu_T_smul_shift]
  have hexp : cexp (π * I * (N : ℂ) / 4) * cexp (π * I * (k : ℂ) ^ 2 / (N : ℂ)) *
        cexp (-2 * π * I * (k : ℂ) * sumVec u / (N : ℂ) -
          π * I * (k : ℂ) ^ 2 * ((ModularGroup.T • τ : ℍ) : ℂ) / (N : ℂ)) *
        cexp (-π * I * (N : ℂ) / 4) =
      cexp (-2 * π * I * (k : ℂ) * sumVec u / (N : ℂ) -
        π * I * (k : ℂ) ^ 2 * (τ : ℂ) / (N : ℂ)) := by
    rw [coe_modular_T_smul]; simp_rw [← Complex.exp_add]; congr 1; ring
  rw [zetaRoot_two_mul_sq hN0 k]; conv_lhs => rw [← neg_one_pow_three k.1]
  rw [← hexp]; ring

/-! ### 4. Two-Slice Holomorphic Reduction $\widetilde{H}_N$ -/

/-- One-parameter slice `(w - N z₀, z₀, ..., z₀)` with coordinate sum `w`. -/
def sliceVec {N : ℕ} (w z₀ : ℂ) : Fin (N + 1) → ℂ :=
  fun j ↦ if j = 0 then w - (N : ℂ) * z₀ else z₀

@[simp]
lemma sliceVec_apply {N : ℕ} (w z₀ : ℂ) (j : Fin (N + 1)) :
    sliceVec (N := N) w z₀ j = if j = 0 then w - (N : ℂ) * z₀ else z₀ := by rw [sliceVec]

private lemma sumVec_sliceVec {N : ℕ} (w z₀ : ℂ) : sumVec (sliceVec (N := N) w z₀) = w := by
  rw [sumVec_def, Fin.sum_univ_succ]; simp [sliceVec_apply]

private lemma sliceVec_notMem_lattice {N : ℕ} {τ : ℍ} {w z₀ : ℂ}
    (hw : w - (N : ℂ) * z₀ ∉ τ.periodPair.lattice) (hz₀ : z₀ ∉ τ.periodPair.lattice)
    (j : Fin (N + 1)) : sliceVec (N := N) w z₀ j ∉ τ.periodPair.lattice := by
  by_cases hj : j = 0 <;> simp [sliceVec_apply, hj, hw, hz₀]

private lemma sliceVec_update_zero {N : ℕ} (w z₀ c : ℂ) :
    Function.update (sliceVec (N := N) w z₀) 0 (sliceVec (N := N) w z₀ 0 + c) =
      sliceVec (N := N) (w + c) z₀ := by
  ext j; by_cases hj : j = 0 <;> simp [sliceVec_apply, hj]; ring

/-- Auxiliary modular defect $\widetilde{H}_N(u_0, \dots, u_N; \tau)$ (`main.tex:1535`). -/
noncomputable def tildeH {N : ℕ} (u : Fin (N + 1) → ℂ) (τ : ℍ) : Fin N → ℂ :=
  ((-I) ^ (N + 1) * cexp (π * I * sumVec u ^ 2 / ((N : ℂ) * (τ : ℂ))) /
      ((N : ℂ) ^ (1 / 2 : ℂ) * (-I * (τ : ℂ)) ^ (1 / 2 : ℂ))) •
    (fourierMatrix N *ᵥ vecMu (fun j ↦ u j / (τ : ℂ)) (ModularGroup.S • τ)) - vecMu u τ

lemma tildeH_def {N : ℕ} (u : Fin (N + 1) → ℂ) (τ : ℍ) :
    tildeH u τ =
      ((-I) ^ (N + 1) * cexp (π * I * sumVec u ^ 2 / ((N : ℂ) * (τ : ℂ))) /
          ((N : ℂ) ^ (1 / 2 : ℂ) * (-I * (τ : ℂ)) ^ (1 / 2 : ℂ))) •
        (fourierMatrix N *ᵥ vecMu (fun j ↦ u j / (τ : ℂ)) (ModularGroup.S • τ)) -
        vecMu u τ := by rw [tildeH]

/-- Two-slice extension $\widetilde{H}_N(w; \tau)$ defined on all $w \in \mathbb{C}$. -/
noncomputable def tildeH1 {N : ℕ} (w : ℂ) (τ : ℍ) : Fin N → ℂ :=
  @ite _ (w - (N : ℂ) * ((τ : ℂ) / 3) ∉ τ.periodPair.lattice) (Classical.propDecidable _)
    (tildeH (sliceVec w ((τ : ℂ) / 3)) τ)
    (tildeH (sliceVec w ((τ : ℂ) / 3 + 1 / (2 * (N : ℂ)))) τ)

lemma tildeH1_def {N : ℕ} (w : ℂ) (τ : ℍ) :
    tildeH1 (N := N) w τ =
      @ite _ (w - (N : ℂ) * ((τ : ℂ) / 3) ∉ τ.periodPair.lattice) (Classical.propDecidable _)
        (tildeH (sliceVec w ((τ : ℂ) / 3)) τ)
        (tildeH (sliceVec w ((τ : ℂ) / 3 + 1 / (2 * (N : ℂ)))) τ) := by rw [tildeH1]

private lemma tildeH_perm {N : ℕ} (u : Fin (N + 1) → ℂ) (τ : ℍ)
    (hu : ∀ j : Fin (N + 1), u j ∉ τ.periodPair.lattice) (σ : Equiv.Perm (Fin (N + 1))) :
    tildeH (u ∘ σ) τ = tildeH u τ := by
  have hsum : sumVec (u ∘ σ) = sumVec u := by
    rw [sumVec_def, sumVec_def]; exact Equiv.sum_comp σ u
  have huS : ∀ j : Fin (N + 1), u j / (τ : ℂ) ∉ (ModularGroup.S • τ).periodPair.lattice :=
    fun j ↦ mt (div_mem_lattice_S_smul_iff τ (u j)).mp (hu j)
  rw [tildeH_def, tildeH_def, hsum,
    show (fun j ↦ (u ∘ σ) j / (τ : ℂ)) = (fun j ↦ u j / (τ : ℂ)) ∘ σ from rfl,
    vecMu_perm (fun j ↦ u j / (τ : ℂ)) (ModularGroup.S • τ) huS σ, vecMu_perm u τ hu σ]

private lemma tildeH_sub_add {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (z : ℂ) (τ : ℍ)
    (hu : ∀ j : Fin (N + 1), u j ∉ τ.periodPair.lattice)
    (hzu0 : z - u 0 ∉ τ.periodPair.lattice) (hzu1 : z + u ⟨1, by omega⟩ ∉ τ.periodPair.lattice) :
    tildeH (Function.update (Function.update u 0 (u 0 - z)) ⟨1, by omega⟩
        (u ⟨1, by omega⟩ + z)) τ = tildeH u τ := by
  have h10 : (⟨1, by omega⟩ : Fin (N + 1)) ≠ 0 := Fin.ne_of_val_ne (by simp)
  let u' := Function.update (Function.update u 0 (u 0 - z)) ⟨1, by omega⟩ (u ⟨1, by omega⟩ + z)
  have hu_S : ∀ j, u j / (τ : ℂ) ∉ (ModularGroup.S • τ).periodPair.lattice :=
    fun j ↦ mt (div_mem_lattice_S_smul_iff τ (u j)).mp (hu j)
  have hzu0_S : z / (τ : ℂ) - u 0 / (τ : ℂ) ∉ (ModularGroup.S • τ).periodPair.lattice := by
    rw [← sub_div]; exact mt (div_mem_lattice_S_smul_iff τ (z - u 0)).mp hzu0
  have hzu1_S : z / (τ : ℂ) + u ⟨1, by omega⟩ / (τ : ℂ) ∉
      (ModularGroup.S • τ).periodPair.lattice := by
    rw [← add_div]; exact mt (div_mem_lattice_S_smul_iff τ (z + u ⟨1, by omega⟩)).mp hzu1
  have hu'_div : (fun j ↦ u' j / (τ : ℂ)) =
      Function.update (Function.update (fun j ↦ u j / (τ : ℂ)) 0 (u 0 / (τ : ℂ) - z / (τ : ℂ)))
        ⟨1, by omega⟩ (u ⟨1, by omega⟩ / (τ : ℂ) + z / (τ : ℂ)) := by
    ext j; dsimp only [u']
    by_cases hj1 : j = ⟨1, by omega⟩ <;> by_cases hj0 : j = 0 <;>
      simp [hj1, hj0, add_div, sub_div]
  have hsub1 := vecMu_sub_add hN u z τ hu hzu0 hzu1
  have hsub2 := vecMu_sub_add hN (fun j ↦ u j / (τ : ℂ)) (z / (τ : ℂ)) (ModularGroup.S • τ)
    hu_S hzu0_S hzu1_S
  rw [← hu'_div] at hsub2
  set E := cexp (π * I * sumVec u ^ 2 / ((N : ℂ) * (τ : ℂ)))
  set E' := cexp (-π * I * sumVec u ^ 2 / ((N : ℂ) * (τ : ℂ)))
  set R := (N : ℂ) ^ (1 / 2 : ℂ); set T := (-I * (τ : ℂ)) ^ (1 / 2 : ℂ)
  set C := (-I) ^ (N + 1) * E / (R * T)
  have hexp : E * E' = 1 := by
    dsimp only [E, E']; rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
  have hscal : C * ((T / ((-I) ^ (N + 1) * R)) * E') = 1 / (N : ℂ) := by
    dsimp only [C]; rw [show ((-I) ^ (N + 1) * E / (R * T)) *
        ((T / ((-I) ^ (N + 1) * R)) * E') = (((-I) ^ (N + 1) / (-I) ^ (N + 1)) * (T / T) *
        (E * E')) / R ^ 2 by ring, div_self (pow_ne_zero _ (neg_ne_zero.mpr I_ne_zero)),
      div_self (neg_I_tau_cpow_half_ne_zero τ), hexp,
      show R ^ 2 = (N : ℂ) from nat_cpow_half_sq N]; ring
  have hfour : C • (fourierMatrix N *ᵥ
      phiVec hN (fun j ↦ u j / (τ : ℂ)) (z / (τ : ℂ)) (ModularGroup.S • τ)) =
      phiVec hN u z τ := by
    rw [phiVec_S_smul hN u z τ, Matrix.mulVec_smul, smul_smul, hscal, Matrix.mulVec_mulVec,
      fourierMatrix_mul_conjFourierMatrix, smul_mulVec, Matrix.one_mulVec, smul_smul,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hN.ne'), one_smul]
  have hdiff (a b x y : Fin N → ℂ) : (a - x) - (b - y) = (a - b) - (x - y) := by abel
  apply sub_eq_zero.mp
  rw [tildeH_def, tildeH_def, sumVec_update_sub_add u h10.symm z, hdiff, ← smul_sub,
    ← Matrix.mulVec_sub, hsub2, hsub1, hfour, sub_self]

private lemma tildeH_pair_shift {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (z : ℂ) (τ : ℍ)
    (r : Fin (N + 1)) (hr0 : r ≠ 0) (hu : ∀ j : Fin (N + 1), u j ∉ τ.periodPair.lattice)
    (hzu0 : z - u 0 ∉ τ.periodPair.lattice) (hzur : z + u r ∉ τ.periodPair.lattice) :
    tildeH (Function.update (Function.update u 0 (u 0 - z)) r (u r + z)) τ = tildeH u τ := by
  let i₁ : Fin (N + 1) := ⟨1, by omega⟩; let σ : Equiv.Perm (Fin (N + 1)) := Equiv.swap i₁ r
  have h10 : i₁ ≠ 0 := Fin.ne_of_val_ne (by simp [i₁])
  have hσ0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne h10.symm hr0.symm
  have hσ1 : σ i₁ = r := Equiv.swap_apply_left i₁ r
  have hsub := tildeH_sub_add hN (u ∘ σ) z τ (fun j ↦ hu (σ j))
    (by rw [Function.comp_apply, hσ0]; exact hzu0)
    (by change z + u (σ i₁) ∉ τ.periodPair.lattice; rw [hσ1]; exact hzur)
  have hupd : (Function.update (Function.update u 0 (u 0 - z)) r (u r + z)) ∘ σ =
      Function.update (Function.update (u ∘ σ) 0 ((u ∘ σ) 0 - z)) i₁ ((u ∘ σ) i₁ + z) := by
    simp only [Function.update_comp_equiv, σ.symm_apply_eq.mpr hσ0.symm,
      σ.symm_apply_eq.mpr hσ1.symm, Function.comp_apply, hσ0, hσ1]
  have hu'_notMem (j : Fin (N + 1)) :
      (Function.update (Function.update u 0 (u 0 - z)) r (u r + z)) j ∉ τ.periodPair.lattice := by
    rcases eq_or_ne j r with rfl | hjr
    · rw [Function.update_self, add_comm]; exact hzur
    · rw [Function.update_of_ne hjr]; rcases eq_or_ne j 0 with rfl | hj0
      · rw [Function.update_self]; exact notMem_lattice_sub_left hzu0
      · rw [Function.update_of_ne hj0]; exact hu j
  rw [← tildeH_perm _ τ hu'_notMem σ, hupd, hsub, tildeH_perm u τ hu σ]

private def stepVec {N : ℕ} (u : Fin (N + 1) → ℂ) (z : ℂ) (m : ℕ) : Fin (N + 1) → ℂ :=
  fun j ↦ Fin.cases (u 0 + ∑ i : Fin N, if i.1 < m then u (Fin.succ i) - z else 0)
    (fun i ↦ if i.1 < m then z else u (Fin.succ i)) j

private lemma stepVec_zero {N : ℕ} (u : Fin (N + 1) → ℂ) (z : ℂ) : stepVec u z 0 = u := by
  ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [stepVec]

private lemma stepVec_N {N : ℕ} (u : Fin (N + 1) → ℂ) (z : ℂ) :
    stepVec u z N = sliceVec (sumVec u) z := by
  ext j; refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp [stepVec, sliceVec_apply, sumVec_def, Fin.sum_univ_succ, Finset.sum_sub_distrib]; ring
  · simp [stepVec, sliceVec_apply]

private lemma stepVec_succ {N : ℕ} (u : Fin (N + 1) → ℂ) (z : ℂ) {m : ℕ} (hm : m < N) :
    stepVec u z (m + 1) =
      Function.update
        (Function.update (stepVec u z m) 0 ((stepVec u z m) 0 - (z - u (Fin.succ ⟨m, hm⟩))))
        (Fin.succ ⟨m, hm⟩) ((stepVec u z m) (Fin.succ ⟨m, hm⟩) + (z - u (Fin.succ ⟨m, hm⟩))) := by
  have hiff (i : Fin N) (hi : i ≠ ⟨m, hm⟩) : i.1 < m + 1 ↔ i.1 < m := by
    have : i.1 ≠ m := fun e ↦ hi (Fin.ext e); omega
  ext j; refine Fin.cases ?_ (fun i ↦ ?_) j
  · have hite (i : Fin N) : (if i.1 < m + 1 then u (Fin.succ i) - z else 0) =
        (if i.1 < m then u (Fin.succ i) - z else 0) +
          (if i = ⟨m, hm⟩ then u (Fin.succ i) - z else 0) := by
      by_cases h1 : i = ⟨m, hm⟩
      · simp [h1]
      · simp [h1, hiff i h1]
    simp only [stepVec, Fin.cases_zero]
    rw [Function.update_of_ne (Fin.succ_ne_zero _).symm, Function.update_self]
    simp_rw [hite, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
  · by_cases hi : i = ⟨m, hm⟩
    · subst hi; simp [stepVec]
    · simp only [stepVec, Fin.cases_succ]
      rw [Function.update_of_ne (fun e ↦ hi (Fin.succ_inj.mp e)),
        Function.update_of_ne (Fin.succ_ne_zero i)]
      simp only [stepVec, Fin.cases_succ, hiff i hi]

private lemma exists_good_slice_param {N : ℕ} (hN : 0 < N) (u v : Fin (N + 1) → ℂ) (τ : ℍ) :
    ∃ z : ℂ, z ∉ τ.periodPair.lattice ∧
      (∀ m ∈ Finset.Icc 1 N, stepVec u z m 0 ∉ τ.periodPair.lattice) ∧
      (∀ m ∈ Finset.Icc 1 N, stepVec v z m 0 ∉ τ.periodPair.lattice) := by
  have hstep_cnt (w : Fin (N + 1) → ℂ) (m : ℕ) (hm : 1 ≤ m) :
      {z : ℂ | stepVec w z m 0 ∈ τ.periodPair.lattice}.Countable := by
    let c : ℂ := w 0 + ∑ i : Fin N, if i.1 < m then w (Fin.succ i) else 0
    let k : ℕ := (Finset.univ.filter fun i : Fin N ↦ i.1 < m).card
    have hk_pos : 0 < k := Finset.card_pos.mpr
      ⟨⟨0, hN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
    have hstep_eq (z : ℂ) : stepVec w z m 0 = c - (k : ℂ) * z := by
      simp only [stepVec, Fin.cases_zero, c, k, ← Finset.sum_filter, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul]; ring
    exact τ.periodPair.countable_lattice.preimage fun a b hab ↦ by
      rw [hstep_eq, hstep_eq] at hab
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hk_pos.ne') (by linear_combination -hab)
  let S : Set ℂ := (τ.periodPair.lattice : Set ℂ) ∪
    (⋃ m ∈ Finset.Icc 1 N, {z : ℂ | stepVec u z m 0 ∈ τ.periodPair.lattice}) ∪
    (⋃ m ∈ Finset.Icc 1 N, {z : ℂ | stepVec v z m 0 ∈ τ.periodPair.lattice})
  have hS : S.Countable := (τ.periodPair.countable_lattice.union
    ((Finset.Icc 1 N).countable_toSet.biUnion fun m hm ↦
      hstep_cnt u m (Finset.mem_Icc.mp hm).1)).union
    ((Finset.Icc 1 N).countable_toSet.biUnion fun m hm ↦ hstep_cnt v m (Finset.mem_Icc.mp hm).1)
  obtain ⟨z, hz⟩ : Sᶜ.Nonempty := by_contra fun h ↦
    not_countable_complex ((compl_empty_iff.mp (not_nonempty_iff_eq_empty.mp h)) ▸ hS)
  simp only [S, mem_compl_iff, mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists] at hz
  exact ⟨z, hz.1.1, fun m hm ↦ hz.1.2 m hm, fun m hm ↦ hz.2 m hm⟩

private lemma tildeH_eq_sliceVec {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (τ : ℍ) (z : ℂ)
    (hu : ∀ j : Fin (N + 1), u j ∉ τ.periodPair.lattice) (hz : z ∉ τ.periodPair.lattice)
    (hstep : ∀ m ∈ Finset.Icc 1 N, stepVec u z m 0 ∉ τ.periodPair.lattice) :
    tildeH (sliceVec (sumVec u) z) τ = tildeH u τ := by
  have hinv : ∀ m ≤ N, tildeH (stepVec u z m) τ = tildeH u τ := fun m hm ↦ by
    induction m with
    | zero => rw [stepVec_zero]
    | succ m ih =>
      have hm_lt : m < N := Nat.lt_of_succ_le hm
      have h_all : ∀ j, stepVec u z m j ∉ τ.periodPair.lattice := fun j ↦ by
        refine Fin.cases ?_ (fun i ↦ ?_) j
        · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
          · simpa [stepVec_zero] using hu 0
          · exact hstep m (Finset.mem_Icc.mpr ⟨hm_pos, hm_lt.le⟩)
        · dsimp only [stepVec, Fin.cases_succ]; split_ifs <;> [exact hz; exact hu (Fin.succ i)]
      have hzu0 : (z - u (Fin.succ ⟨m, hm_lt⟩)) - stepVec u z m 0 ∉ τ.periodPair.lattice := by
        have hs := congrFun (stepVec_succ u z hm_lt) 0
        rw [Function.update_of_ne (Fin.succ_ne_zero _).symm, Function.update_self] at hs
        rw [show (z - u (Fin.succ ⟨m, hm_lt⟩)) - stepVec u z m 0 =
          -(stepVec u z (m + 1) 0) by rw [hs]; ring]
        exact fun hmem ↦ hstep (m + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos m, hm⟩)
          (by simpa using τ.periodPair.lattice.neg_mem hmem)
      have hzur : (z - u (Fin.succ ⟨m, hm_lt⟩)) + stepVec u z m (Fin.succ ⟨m, hm_lt⟩) ∉
          τ.periodPair.lattice := by
        simpa [stepVec] using hz
      rw [stepVec_succ u z hm_lt, tildeH_pair_shift hN (stepVec u z m)
        (z - u (Fin.succ ⟨m, hm_lt⟩)) τ (Fin.succ ⟨m, hm_lt⟩) (Fin.succ_ne_zero _)
        h_all hzu0 hzur, ih hm_lt.le]
  rw [← stepVec_N, hinv N le_rfl]

/-- If `∀ j, u j ∉ τ.periodPair.lattice`, then `tildeH u τ` depends only on `sumVec u` and equals
`tildeH1 (sumVec u) τ`. -/
theorem tildeH_eq_tildeH1 {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (τ : ℍ)
    (hu : ∀ j : Fin (N + 1), u j ∉ τ.periodPair.lattice) :
    tildeH u τ = tildeH1 (N := N) (sumVec u) τ := by
  let z₁ : ℂ := (τ : ℂ) / 3; let z₂ : ℂ := (τ : ℂ) / 3 + 1 / (2 * (N : ℂ))
  have hdisj : sumVec u - (N : ℂ) * z₁ ∉ τ.periodPair.lattice ∨
      sumVec u - (N : ℂ) * z₂ ∉ τ.periodPair.lattice := by
    by_contra h; rw [not_or, not_not, not_not] at h
    have h12 : (sumVec u - (N : ℂ) * z₁) - (sumVec u - (N : ℂ) * z₂) = (1 / 2 : ℂ) := by
      dsimp only [z₁, z₂]; field_simp [Nat.cast_ne_zero.mpr hN.ne']; ring
    exact notMem_lattice_one_div_two τ (h12 ▸ τ.periodPair.lattice.sub_mem h.1 h.2)
  have htransfer (z₀ : ℂ) (hz₀ : z₀ ∉ τ.periodPair.lattice)
      (h0 : sumVec u - (N : ℂ) * z₀ ∉ τ.periodPair.lattice) :
      tildeH u τ = tildeH (sliceVec (sumVec u) z₀) τ := by
    let v : Fin (N + 1) → ℂ := sliceVec (sumVec u) z₀
    obtain ⟨z, hz, hstep_u, hstep_v⟩ := exists_good_slice_param hN u v τ
    have hv_eq := tildeH_eq_sliceVec hN v τ z (sliceVec_notMem_lattice h0 hz₀) hz hstep_v
    rw [show sumVec v = sumVec u from sumVec_sliceVec (sumVec u) z₀] at hv_eq
    exact (tildeH_eq_sliceVec hN u τ z hu hz hstep_u).symm.trans hv_eq
  rw [tildeH1_def]; by_cases h1 : sumVec u - (N : ℂ) * ((τ : ℂ) / 3) ∉ τ.periodPair.lattice
  · simp only [h1]; exact htransfer z₁ (third_tau_notMem_lattice τ) h1
  · simp only [h1]; exact htransfer z₂ (third_tau_shift_notMem_lattice τ) (hdisj.resolve_left h1)

/-- Each component `w ↦ tildeH1 w τ k` is entire on `ℂ`. -/
theorem differentiable_tildeH1 {N : ℕ} (hN : 0 < N) (τ : ℍ) (k : Fin N) :
    Differentiable ℂ (fun w ↦ tildeH1 (N := N) w τ k) := by
  let z₁ : ℂ := (τ : ℂ) / 3; let z₂ : ℂ := (τ : ℂ) / 3 + 1 / (2 * (N : ℂ))
  have hslice_diff (z₀ w₀ : ℂ) (hw₀ : w₀ - (N : ℂ) * z₀ ∉ τ.periodPair.lattice) :
      DifferentiableAt ℂ (fun w ↦ tildeH (sliceVec (N := N) w z₀) τ k) w₀ := by
    have hslice_eq (w : ℂ) : sliceVec (N := N) w z₀ =
        Function.update (fun _ ↦ z₀) 0 (w - (N : ℂ) * z₀) := by
      ext j; by_cases hj : j = 0 <;> simp [sliceVec_apply, hj]
    have hslice_div (w : ℂ) : (fun j ↦ sliceVec (N := N) w z₀ j / (τ : ℂ)) =
        Function.update (fun _ ↦ z₀ / (τ : ℂ)) 0 ((w - (N : ℂ) * z₀) / (τ : ℂ)) := by
      ext j; by_cases hj : j = 0 <;> simp [sliceVec_apply, hj]
    have h1 : DifferentiableAt ℂ (fun w ↦ vecMu (sliceVec (N := N) w z₀) τ k) w₀ := by
      simp_rw [hslice_eq]
      exact (differentiableAt_vecMu_update _ τ hw₀ k).comp w₀ ((differentiable_id.sub_const _) w₀)
    have h2 (j : Fin N) : DifferentiableAt ℂ (fun w ↦
        vecMu (fun i ↦ sliceVec (N := N) w z₀ i / (τ : ℂ)) (ModularGroup.S • τ) j) w₀ := by
      simp_rw [hslice_div]
      have hw₀S : (w₀ - (N : ℂ) * z₀) / (τ : ℂ) ∉ (ModularGroup.S • τ).periodPair.lattice := by
        rw [div_mem_lattice_S_smul_iff]; exact hw₀
      exact (differentiableAt_vecMu_update _ _ hw₀S j).comp w₀
        (((differentiable_id.sub_const _).div_const _) w₀)
    have hmv : DifferentiableAt ℂ (fun w ↦ (fourierMatrix N *ᵥ
        vecMu (fun i ↦ sliceVec (N := N) w z₀ i / (τ : ℂ)) (ModularGroup.S • τ)) k) w₀ := by
      simp_rw [Matrix.mulVec, dotProduct]
      exact DifferentiableAt.fun_sum fun j _ ↦ (differentiableAt_const _).mul (h2 j)
    have hpre : DifferentiableAt ℂ (fun w ↦ (-I) ^ (N + 1) *
        cexp (π * I * sumVec (sliceVec (N := N) w z₀) ^ 2 / ((N : ℂ) * (τ : ℂ))) /
        ((N : ℂ) ^ (1 / 2 : ℂ) * (-I * (τ : ℂ)) ^ (1 / 2 : ℂ))) w₀ := by
      simp_rw [sumVec_sliceVec]; fun_prop
    simp_rw [tildeH_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact (hpre.mul hmv).sub h1
  intro w₀
  have hnhds_mem (z₀ w₀ : ℂ) (hw : w₀ - (N : ℂ) * z₀ ∉ τ.periodPair.lattice) :
      {w : ℂ | w - (N : ℂ) * z₀ ∉ τ.periodPair.lattice} ∈ 𝓝 w₀ :=
    ((τ.periodPair.isClosed_lattice.isOpen_compl).preimage
      (continuous_id.sub continuous_const)).mem_nhds hw
  by_cases h1 : w₀ - (N : ℂ) * z₁ ∉ τ.periodPair.lattice
  · refine (hslice_diff z₁ w₀ h1).congr_of_eventuallyEq ?_
    filter_upwards [hnhds_mem z₁ w₀ h1] with w hw; simp [tildeH1_def, z₁, hw]
  · have h2 : w₀ - (N : ℂ) * z₂ ∉ τ.periodPair.lattice := fun hmem ↦ h1 <| by
      have hdiff : (w₀ - (N : ℂ) * z₁) - (w₀ - (N : ℂ) * z₂) = (1 / 2 : ℂ) := by
        dsimp only [z₁, z₂]; field_simp [Nat.cast_ne_zero.mpr hN.ne']; ring
      rw [not_not] at h1
      exact False.elim (notMem_lattice_one_div_two τ
        (hdiff ▸ τ.periodPair.lattice.sub_mem h1 hmem))
    refine (hslice_diff z₂ w₀ h2).congr_of_eventuallyEq ?_
    filter_upwards [hnhds_mem z₂ w₀ h2] with w hw
    have htrans := tildeH_eq_tildeH1 hN (sliceVec (N := N) w z₂) τ
      (sliceVec_notMem_lattice hw (third_tau_shift_notMem_lattice τ))
    rw [sumVec_sliceVec] at htrans; exact congrFun htrans.symm k

private lemma multiMu_add_nat_one {N : ℕ} (m : ℕ) (u : Fin (N + 1) → ℂ) (τ : ℍ) :
    multiMu (Function.update u 0 (u 0 + (m : ℂ))) τ = (-1 : ℂ) ^ m * multiMu u τ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hupd : Function.update u 0 (u 0 + ((m + 1 : ℕ) : ℂ)) =
        Function.update (Function.update u 0 (u 0 + (m : ℂ))) 0
          (Function.update u 0 (u 0 + (m : ℂ)) 0 + 1) := by
      ext j; rw [update_add_apply, update_add_apply, update_add_apply]
      split_ifs <;> push_cast <;> ring
    rw [hupd, multiMu_add_one, ih, pow_succ]; ring

private lemma vecMu_add_N_one {N : ℕ} (u : Fin (N + 1) → ℂ) (τ : ℍ) :
    vecMu (Function.update u 0 (u 0 + (N : ℂ))) τ = (-1 : ℂ) ^ N • vecMu u τ := by
  funext k; have hN0 : (N : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by rintro rfl; exact k.elim0)).ne'
  have hupd : Function.update (Function.update u 0 (u 0 + (N : ℂ))) 0
      (Function.update u 0 (u 0 + (N : ℂ)) 0 + (k : ℂ) * (τ : ℂ)) =
      Function.update (Function.update u 0 (u 0 + (k : ℂ) * (τ : ℂ))) 0
        (Function.update u 0 (u 0 + (k : ℂ) * (τ : ℂ)) 0 + (N : ℂ)) := by
    ext j; rw [update_add_apply, update_add_apply, update_add_apply, update_add_apply]; ring
  have hexp : cexp (-2 * π * I * (k : ℂ) * (sumVec u + (N : ℂ)) / (N : ℂ) -
        π * I * (k : ℂ) ^ 2 * (τ : ℂ) / (N : ℂ)) =
      cexp (-2 * π * I * (k : ℂ) * sumVec u / (N : ℂ) -
        π * I * (k : ℂ) ^ 2 * (τ : ℂ) / (N : ℂ)) := by
    rw [show -2 * π * I * (k : ℂ) * (sumVec u + (N : ℂ)) / (N : ℂ) -
        π * I * (k : ℂ) ^ 2 * (τ : ℂ) / (N : ℂ) = (-2 * π * I * (k : ℂ)) +
        (-2 * π * I * (k : ℂ) * sumVec u / (N : ℂ) - π * I * (k : ℂ) ^ 2 * (τ : ℂ) / (N : ℂ))
        by field_simp [hN0]; ring, Complex.exp_add, cexp_neg_two_pi_I_mul_nat, one_mul]
  simp only [Pi.smul_apply, smul_eq_mul, vecMu_apply, sumVec_update_add, hupd,
    multiMu_add_nat_one]; rw [hexp]; ring

private lemma tildeH_add_N_tau {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (τ : ℍ)
    (hu : ∀ j : Fin (N + 1), u j ∉ τ.periodPair.lattice) :
    tildeH (Function.update u 0 (u 0 + (N : ℂ) * (τ : ℂ))) τ -
        ((-1 : ℂ) ^ N * cexp (2 * π * I * sumVec u) * cexp (π * I * (N : ℂ) * (τ : ℂ))) •
          tildeH u τ =
      fun k : Fin N ↦ -I ^ N * cexp (π * I * sumVec u) *
        cexp (3 * π * I * (N : ℂ) * (τ : ℂ) / 4) * (-1 : ℂ) ^ (k : ℕ) *
        cexp (-2 * π * I * (k : ℂ) * sumVec u / (N : ℂ)) *
        cexp (-π * I * (k : ℂ) * ((k : ℂ) + (N : ℂ)) * (τ : ℂ) / (N : ℂ)) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hτ0 : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  let u' := Function.update u 0 (u 0 + (N : ℂ) * (τ : ℂ))
  have hsum_u' : sumVec u' = sumVec u + (N : ℂ) * (τ : ℂ) := sumVec_update_add u 0 _
  have hu'_div : (fun j ↦ u' j / (τ : ℂ)) =
      Function.update (fun j ↦ u j / (τ : ℂ)) 0 ((u 0 / (τ : ℂ)) + (N : ℂ)) := by
    ext j; dsimp only [u']
    by_cases hj : j = 0 <;> simp [hj, add_div, mul_div_cancel_right₀ _ hτ0]
  have hS_part :
      ((-I) ^ (N + 1) * cexp (π * I * sumVec u' ^ 2 / ((N : ℂ) * (τ : ℂ))) /
          ((N : ℂ) ^ (1 / 2 : ℂ) * (-I * (τ : ℂ)) ^ (1 / 2 : ℂ))) •
        (fourierMatrix N *ᵥ vecMu (fun j ↦ u' j / (τ : ℂ)) (ModularGroup.S • τ)) =
      ((-1 : ℂ) ^ N * cexp (2 * π * I * sumVec u) * cexp (π * I * (N : ℂ) * (τ : ℂ))) •
        (((-I) ^ (N + 1) * cexp (π * I * sumVec u ^ 2 / ((N : ℂ) * (τ : ℂ))) /
            ((N : ℂ) ^ (1 / 2 : ℂ) * (-I * (τ : ℂ)) ^ (1 / 2 : ℂ))) •
          (fourierMatrix N *ᵥ vecMu (fun j ↦ u j / (τ : ℂ)) (ModularGroup.S • τ))) := by
    rw [hu'_div, vecMu_add_N_one, Matrix.mulVec_smul, smul_smul, smul_smul, hsum_u']; congr 1
    rw [show cexp (π * I * (sumVec u + (N : ℂ) * (τ : ℂ)) ^ 2 / ((N : ℂ) * (τ : ℂ))) =
        cexp (2 * π * I * sumVec u) * cexp (π * I * (N : ℂ) * (τ : ℂ)) *
          cexp (π * I * sumVec u ^ 2 / ((N : ℂ) * (τ : ℂ))) from by
      simp_rw [← Complex.exp_add]; congr 1; field_simp [hN0, hτ0]; ring]; ring
  funext k; have hS_k := congrFun hS_part k
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, tildeH_def] at hS_k ⊢
  rw [hS_k, show ∀ A B C D : ℂ, A * B - C - A * (B - D) = A * D - C from fun _ _ _ _ ↦ by ring]
  let u_k := Function.update u 0 (u 0 + (k : ℂ) * (τ : ℂ))
  have hu_k0 : u_k 0 ∉ τ.periodPair.lattice := by
    simpa [u_k] using notMem_lattice_add_int_mul_tau (hu 0) k
  have hu_kj (j : Fin N) : u_k (Fin.succ j) ∉ τ.periodPair.lattice := by
    simpa [u_k, Fin.succ_ne_zero j] using hu (Fin.succ j)
  have hupd_k : Function.update u' 0 (u' 0 + (k : ℂ) * (τ : ℂ)) =
      Function.update u_k 0 (u_k 0 + (N : ℂ) * (τ : ℂ)) := by
    ext j; rw [update_add_apply]; dsimp only [u', u_k]
    rw [update_add_apply, update_add_apply, update_add_apply]; ring
  have hmu := multiMu_add_N_tau u_k τ hu_k0 hu_kj; rw [sumVec_update_add] at hmu
  have hexp1 : cexp (-2 * π * I * (k : ℂ) * (sumVec u + (N : ℂ) * (τ : ℂ)) / (N : ℂ) -
        π * I * (k : ℂ) ^ 2 * (τ : ℂ) / (N : ℂ)) * (cexp (2 * π * I * (sumVec u + (k : ℂ) *
        (τ : ℂ))) * cexp (π * I * (N : ℂ) * (τ : ℂ))) = cexp (2 * π * I * sumVec u) *
      cexp (π * I * (N : ℂ) * (τ : ℂ)) * cexp (-2 * π * I * (k : ℂ) * sumVec u / (N : ℂ) -
        π * I * (k : ℂ) ^ 2 * (τ : ℂ) / (N : ℂ)) := by
    simp_rw [← Complex.exp_add]; congr 1; field_simp [hN0]; ring
  have hexp2 : cexp (-2 * π * I * (k : ℂ) * (sumVec u + (N : ℂ) * (τ : ℂ)) / (N : ℂ) -
        π * I * (k : ℂ) ^ 2 * (τ : ℂ) / (N : ℂ)) * (cexp (π * I * (sumVec u + (k : ℂ) *
        (τ : ℂ))) * cexp (3 * π * I * (N : ℂ) * (τ : ℂ) / 4)) = cexp (π * I * sumVec u) *
      cexp (3 * π * I * (N : ℂ) * (τ : ℂ) / 4) * cexp (-2 * π * I * (k : ℂ) * sumVec u /
        (N : ℂ)) * cexp (-π * I * (k : ℂ) * ((k : ℂ) + (N : ℂ)) * (τ : ℂ) / (N : ℂ)) := by
    simp_rw [← Complex.exp_add]; congr 1; field_simp [hN0]; ring
  have hu'_eq : Function.update u 0 (u 0 + (N : ℂ) * (τ : ℂ)) = u' := rfl
  simp only [vecMu_apply]; rw [hu'_eq, hupd_k, hmu, hsum_u']; dsimp only [u_k] at hexp1 hexp2 ⊢
  linear_combination -((-1 : ℂ) ^ N * (-1 : ℂ) ^ (k : ℕ) * multiMu u_k τ) * hexp1 -
    ((-1 : ℂ) ^ (k : ℕ) * I ^ N) * hexp2

/-- First functional equation of `tildeH1` under $w \mapsto w + N\tau$ (`main.tex:1544-1545`). -/
theorem tildeH1_add_N_tau {N : ℕ} (hN : 0 < N) (w : ℂ) (τ : ℍ) :
    tildeH1 (N := N) (w + (N : ℂ) * (τ : ℂ)) τ -
        ((-1 : ℂ) ^ N * cexp (2 * π * I * w) * cexp (π * I * (N : ℂ) * (τ : ℂ))) •
          tildeH1 (N := N) w τ =
      fun k : Fin N ↦ -I ^ N * cexp (π * I * w) * cexp (3 * π * I * (N : ℂ) * (τ : ℂ) / 4) *
        (-1 : ℂ) ^ (k : ℕ) * cexp (-2 * π * I * (k : ℂ) * w / (N : ℂ)) *
        cexp (-π * I * (k : ℂ) * ((k : ℂ) + (N : ℂ)) * (τ : ℂ) / (N : ℂ)) := by
  let z₁ : ℂ := (τ : ℂ) / 3; funext k
  let g : ℂ → ℂ := fun z ↦ tildeH1 (N := N) (z + (N : ℂ) * (τ : ℂ)) τ k -
    (-1 : ℂ) ^ N * cexp (2 * π * I * z) * cexp (π * I * (N : ℂ) * (τ : ℂ)) *
      tildeH1 (N := N) z τ k -
    (-I ^ N * cexp (π * I * z) * cexp (3 * π * I * (N : ℂ) * (τ : ℂ) / 4) * (-1 : ℂ) ^ (k : ℕ) *
      cexp (-2 * π * I * (k : ℂ) * z / (N : ℂ)) *
      cexp (-π * I * (k : ℂ) * ((k : ℂ) + (N : ℂ)) * (τ : ℂ) / (N : ℂ)))
  have hd := differentiable_tildeH1 hN τ k
  have hg_diff : Differentiable ℂ g :=
    ((hd.comp (differentiable_id.add_const _)).sub (Differentiable.mul (by fun_prop) hd)).sub
      (by fun_prop)
  have hg_off : ∀ z : ℂ, z - (N : ℂ) * z₁ ∉ τ.periodPair.lattice → g z = 0 := fun z hz ↦ by
    have hz_shift : (z + (N : ℂ) * (τ : ℂ)) - (N : ℂ) * z₁ ∉ τ.periodPair.lattice := by
      rw [show (z + (N : ℂ) * (τ : ℂ)) - (N : ℂ) * z₁ = (z - (N : ℂ) * z₁) + (N : ℂ) * (τ : ℂ) by
        ring]; simpa using notMem_lattice_add_int_mul_tau hz (N : ℤ)
    have hsub := congrFun (tildeH_add_N_tau hN (sliceVec z z₁) τ
      (sliceVec_notMem_lattice hz (third_tau_notMem_lattice τ))) k
    rw [sliceVec_update_zero, sumVec_sliceVec] at hsub
    dsimp only [g]; rw [tildeH1_def, tildeH1_def]; simp only [z₁] at hz hz_shift
    simp only [hz_shift, hz, not_false_eq_true, ite_true]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsub; linear_combination hsub
  exact sub_eq_zero.mp
    (eq_zero_of_continuous_notMem_slice (N := N) τ hg_diff.continuous z₁ hg_off w)

private lemma tildeH_add_N {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (τ : ℍ)
    (hu : ∀ j : Fin (N + 1), u j ∉ τ.periodPair.lattice) :
    tildeH (Function.update u 0 (u 0 + (N : ℂ))) τ - (-1 : ℂ) ^ N • tildeH u τ =
      (((-1 : ℂ) ^ N * I) / ((N : ℂ) ^ (1 / 2 : ℂ) * (-I * (τ : ℂ)) ^ (1 / 2 : ℂ))) •
        (fourierMatrix N *ᵥ fun j : Fin N ↦
          (-1 : ℂ) ^ (j : ℕ) *
            cexp (π * I * (sumVec u - (j : ℂ) + (N : ℂ) / 2) ^ 2 / ((N : ℂ) * (τ : ℂ)))) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hτ0 : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  let u' := Function.update u 0 (u 0 + (N : ℂ)); let τ' : ℍ := ModularGroup.S • τ
  let v : Fin (N + 1) → ℂ := fun j ↦ u j / (τ : ℂ)
  let v' : Fin (N + 1) → ℂ := fun j ↦ u' j / (τ : ℂ)
  have hS : (τ' : ℂ) = -1 / (τ : ℂ) := coe_modular_S_smul τ
  have hsum_u' : sumVec u' = sumVec u + (N : ℂ) := sumVec_update_add u 0 (N : ℂ)
  have hsum_v : sumVec v = sumVec u / (τ : ℂ) := by simp [v, sumVec_def, Finset.sum_div]
  have hsum_v' : sumVec v' = sumVec v - (N : ℂ) * (τ' : ℂ) := by
    rw [show sumVec v' = sumVec u' / (τ : ℂ) by simp [v', sumVec_def, Finset.sum_div],
      hsum_u', hsum_v, hS]; field_simp [hτ0]; ring
  have hv_notMem (j : Fin (N + 1)) : v j ∉ τ'.periodPair.lattice :=
    mt (div_mem_lattice_S_smul_iff τ (u j)).mp (hu j)
  have hv'_eq : v' = Function.update v 0 (v 0 - (N : ℂ) * (τ' : ℂ)) := by
    ext j; dsimp only [v', v, u']; by_cases hj : j = 0
    · subst hj; rw [Function.update_self, Function.update_self, hS]; field_simp [hτ0]; ring
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  have hmu_vec :
      cexp (π * I * sumVec u' ^ 2 / ((N : ℂ) * (τ : ℂ))) • vecMu v' τ' -
          ((-1 : ℂ) ^ N * cexp (π * I * sumVec u ^ 2 / ((N : ℂ) * (τ : ℂ)))) • vecMu v τ' =
        (-(-1 : ℂ) ^ N * I ^ N) • fun j : Fin N ↦ (-1 : ℂ) ^ (j : ℕ) *
          cexp (π * I * (sumVec u - (j : ℂ) + (N : ℂ) / 2) ^ 2 / ((N : ℂ) * (τ : ℂ))) := by
    funext j
    have hE_ratio : cexp (π * I * sumVec u' ^ 2 / ((N : ℂ) * (τ : ℂ))) =
        cexp (π * I * sumVec u ^ 2 / ((N : ℂ) * (τ : ℂ))) *
          cexp (2 * π * I * sumVec v - π * I * (N : ℂ) * (τ' : ℂ)) := by
      rw [hsum_u', hsum_v, hS, ← Complex.exp_add]; congr 1; field_simp [hN0, hτ0]; ring
    let v'_j := Function.update v' 0 (v' 0 + (j : ℂ) * (τ' : ℂ))
    have hv'_j_notMem0 : v'_j 0 ∉ τ'.periodPair.lattice := by
      dsimp only [v'_j]; rw [Function.update_self, hv'_eq, Function.update_self,
        show v 0 - (N : ℂ) * (τ' : ℂ) + (j : ℂ) * (τ' : ℂ) =
          v 0 + (((j : ℤ) - (N : ℤ) : ℤ) : ℂ) * (τ' : ℂ) by push_cast; ring]
      exact notMem_lattice_add_int_mul_tau (hv_notMem 0) _
    have hv'_j_notMem_tail (i : Fin N) : v'_j (Fin.succ i) ∉ τ'.periodPair.lattice := by
      simpa [v'_j, hv'_eq, Fin.succ_ne_zero i] using hv_notMem (Fin.succ i)
    have hupd_N : Function.update v'_j 0 (v'_j 0 + (N : ℂ) * (τ' : ℂ)) =
        Function.update v 0 (v 0 + (j : ℂ) * (τ' : ℂ)) := by
      ext r; dsimp only [v'_j]; rw [hv'_eq]; by_cases hr : r = 0 <;> simp [hr]; ring
    have hmu := multiMu_add_N_tau v'_j τ' hv'_j_notMem0 hv'_j_notMem_tail
    rw [hupd_N, show sumVec v'_j = sumVec v - (N : ℂ) * (τ' : ℂ) + (j : ℂ) * (τ' : ℂ) by
      dsimp only [v'_j]; rw [sumVec_update_add, hsum_v']] at hmu
    set A := cexp (π * I * sumVec u ^ 2 / ((N : ℂ) * (τ : ℂ)))
    set B := cexp (-2 * π * I * (j : ℂ) * sumVec v / (N : ℂ) -
      π * I * (j : ℂ) ^ 2 * (τ' : ℂ) / (N : ℂ))
    set B' := cexp (-2 * π * I * (j : ℂ) * (sumVec v - (N : ℂ) * (τ' : ℂ)) / (N : ℂ) -
      π * I * (j : ℂ) ^ 2 * (τ' : ℂ) / (N : ℂ))
    set E12 := cexp (2 * π * I * (sumVec v - (N : ℂ) * (τ' : ℂ) + (j : ℂ) * (τ' : ℂ))) *
      cexp (π * I * (N : ℂ) * (τ' : ℂ))
    set E34 := cexp (π * I * (sumVec v - (N : ℂ) * (τ' : ℂ) + (j : ℂ) * (τ' : ℂ))) *
      cexp (3 * π * I * (N : ℂ) * (τ' : ℂ) / 4)
    have hexp_main : cexp (2 * π * I * sumVec v - π * I * (N : ℂ) * (τ' : ℂ)) * B' = B * E12 := by
      dsimp only [B, B', E12]; simp_rw [← Complex.exp_add]; congr 1; field_simp [hN0]; ring
    have hexp_err : A * B * E34 =
        cexp (π * I * (sumVec u - (j : ℂ) + (N : ℂ) / 2) ^ 2 / ((N : ℂ) * (τ : ℂ))) := by
      dsimp only [A, B, E34]; rw [hsum_v, hS]; simp_rw [← Complex.exp_add]; congr 1
      field_simp [hN0, hτ0]; ring
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vecMu_apply]
    rw [hE_ratio, show sumVec v' = sumVec v - (N : ℂ) * (τ' : ℂ) from hsum_v',
      show Function.update v' 0 (v' 0 + (j : ℂ) * (τ' : ℂ)) = v'_j from rfl, hmu]
    dsimp only [A, B, B', E12, E34] at hexp_main hexp_err
    linear_combination ((-1 : ℂ) ^ (j : ℕ) * A * multiMu v'_j τ') * hexp_main -
      ((-1 : ℂ) ^ (j : ℕ) * A * B * E12 * multiMu v'_j τ') * neg_one_pow_sq N -
      ((-1 : ℂ) ^ N * (-1 : ℂ) ^ (j : ℕ) * I ^ N) * hexp_err
  have hI_pow : (-I : ℂ) ^ (N + 1) * (-(-1 : ℂ) ^ N * I ^ N) = (-1 : ℂ) ^ N * I := by
    rw [show (-I : ℂ) ^ (N + 1) = (-1 : ℂ) ^ (N + 1) * I ^ (N + 1) by rw [← mul_pow]; ring,
      show (-1 : ℂ) ^ (N + 1) * I ^ (N + 1) * (-(-1 : ℂ) ^ N * I ^ N) =
        -(((-1 : ℂ) ^ (N + 1) * (-1 : ℂ) ^ N) * (I ^ (N + 1) * I ^ N)) by ring, ← pow_add,
      ← pow_add, show N + 1 + N = 2 * N + 1 by ring, pow_add, pow_add, pow_mul, pow_mul, I_sq]
    norm_num
  set D : ℂ := (N : ℂ) ^ (1 / 2 : ℂ) * (-I * (τ : ℂ)) ^ (1 / 2 : ℂ)
  have hrearr :
      tildeH (Function.update u 0 (u 0 + (N : ℂ))) τ - (-1 : ℂ) ^ N • tildeH u τ =
        ((-I) ^ (N + 1) / D) • (fourierMatrix N *ᵥ
          (cexp (π * I * sumVec u' ^ 2 / ((N : ℂ) * (τ : ℂ))) • vecMu v' τ' -
            ((-1 : ℂ) ^ N * cexp (π * I * sumVec u ^ 2 / ((N : ℂ) * (τ : ℂ)))) •
              vecMu v τ')) := by
    rw [tildeH_def, tildeH_def, show (fun j ↦ Function.update u 0 (u 0 + (N : ℂ)) j / (τ : ℂ)) =
        v' from rfl, show (fun j ↦ u j / (τ : ℂ)) = v from rfl, vecMu_add_N_one]
    ext m; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_sub,
      Matrix.mulVec_smul]; dsimp only [D]; ring
  rw [hrearr, hmu_vec, Matrix.mulVec_smul, smul_smul, div_mul_eq_mul_div, hI_pow]

/-- Second functional equation of `tildeH1` under $w \mapsto w + N$ (`main.tex:1547-1548`). -/
theorem tildeH1_add_N {N : ℕ} (hN : 0 < N) (w : ℂ) (τ : ℍ) :
    tildeH1 (N := N) (w + (N : ℂ)) τ - (-1 : ℂ) ^ N • tildeH1 (N := N) w τ =
      (((-1 : ℂ) ^ N * I) / ((N : ℂ) ^ (1 / 2 : ℂ) * (-I * (τ : ℂ)) ^ (1 / 2 : ℂ))) •
        (fourierMatrix N *ᵥ fun j : Fin N ↦
          (-1 : ℂ) ^ (j : ℕ) *
            cexp (π * I * (w - (j : ℂ) + (N : ℂ) / 2) ^ 2 / ((N : ℂ) * (τ : ℂ)))) := by
  let z₁ : ℂ := (τ : ℂ) / 3; funext k
  let rhs : ℂ → ℂ := fun z ↦
    ((-1 : ℂ) ^ N * I / ((N : ℂ) ^ (1 / 2 : ℂ) * (-I * (τ : ℂ)) ^ (1 / 2 : ℂ))) *
      (fourierMatrix N *ᵥ fun j : Fin N ↦ (-1 : ℂ) ^ (j : ℕ) *
        cexp (π * I * (z - (j : ℂ) + (N : ℂ) / 2) ^ 2 / ((N : ℂ) * (τ : ℂ)))) k
  let g : ℂ → ℂ := fun z ↦
    tildeH1 (N := N) (z + (N : ℂ)) τ k - (-1 : ℂ) ^ N * tildeH1 (N := N) z τ k - rhs z
  have hd := differentiable_tildeH1 hN τ k
  have h3 : Differentiable ℂ rhs := by
    dsimp only [rhs]; simp_rw [Matrix.mulVec, dotProduct]; fun_prop
  have hg_cont : Continuous g :=
    (((hd.comp (differentiable_id.add_const _)).sub (hd.const_mul _)).sub h3).continuous
  have hg_off : ∀ z : ℂ, z - (N : ℂ) * z₁ ∉ τ.periodPair.lattice → g z = 0 := fun z hz ↦ by
    have hz_shift : (z + (N : ℂ)) - (N : ℂ) * z₁ ∉ τ.periodPair.lattice := fun h ↦ hz <|
      (τ.periodPair.lattice.add_mem_iff_left (by
        simpa using UpperHalfPlane.intCast_mul_add_intCast_mem_lattice_periodPair τ 0 N)).mp
        (by convert h using 1; ring)
    have hsub := congrFun (tildeH_add_N hN (sliceVec z z₁) τ
      (sliceVec_notMem_lattice hz (third_tau_notMem_lattice τ))) k
    rw [sliceVec_update_zero, sumVec_sliceVec] at hsub
    dsimp only [g, rhs]; rw [tildeH1_def, tildeH1_def]; simp only [z₁] at hz hz_shift
    simp only [hz_shift, hz, not_false_eq_true, ite_true]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsub; linear_combination hsub
  exact sub_eq_zero.mp (eq_zero_of_continuous_notMem_slice (N := N) τ hg_cont z₁ hg_off w)

/-! ### 5. Vector Mordell Integral $H_N$ and Theorem 3 (1.38) -/

/-- Vector-valued Mordell integral $H_N(w; \tau)$ (`main.tex:1554`). -/
noncomputable def vecH {N : ℕ} (hN : 0 < N) (w : ℂ) (τ : ℍ) : Fin N → ℂ :=
  fun k ↦ (-1 : ℂ) ^ (k : ℕ) * cexp (-2 * π * I * (k : ℂ) * w / (N : ℂ)) *
    cexp (-π * I * (k : ℂ) ^ 2 * (τ : ℂ) / (N : ℂ)) *
    ModularForm.mordellIntegral (w + (k : ℂ) * (τ : ℂ) - ((N : ℂ) - 1) / 2)
      (mulUpperHalfPlane hN τ)

@[simp]
lemma vecH_apply {N : ℕ} (hN : 0 < N) (w : ℂ) (τ : ℍ) (k : Fin N) :
    vecH hN w τ k = (-1 : ℂ) ^ (k : ℕ) * cexp (-2 * π * I * (k : ℂ) * w / (N : ℂ)) *
      cexp (-π * I * (k : ℂ) ^ 2 * (τ : ℂ) / (N : ℂ)) *
      ModularForm.mordellIntegral (w + (k : ℂ) * (τ : ℂ) - ((N : ℂ) - 1) / 2)
        (mulUpperHalfPlane hN τ) := by rw [vecH]

/-- First functional equation of `vecH` under $w \mapsto w + N\tau$ (`main.tex:1559`,
with corrected factor $2i(-i)^N = 2(-i)^{N-1}$). -/
theorem vecH_add_N_tau {N : ℕ} (hN : 0 < N) (w : ℂ) (τ : ℍ) :
    vecH hN (w + (N : ℂ) * (τ : ℂ)) τ -
        ((-1 : ℂ) ^ N * cexp (2 * π * I * w) * cexp (π * I * (N : ℂ) * (τ : ℂ))) •
          vecH hN w τ =
      fun k : Fin N ↦ 2 * I * (-I) ^ N * cexp (π * I * w) *
        cexp (3 * π * I * (N : ℂ) * (τ : ℂ) / 4) * (-1 : ℂ) ^ (k : ℕ) *
        cexp (-2 * π * I * (k : ℂ) * w / (N : ℂ)) *
        cexp (-π * I * (k : ℂ) * ((k : ℂ) + (N : ℂ)) * (τ : ℂ) / (N : ℂ)) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; funext k
  let τN : ℍ := mulUpperHalfPlane hN τ; set uk := w + (k : ℂ) * (τ : ℂ) - ((N : ℂ) - 1) / 2
  have hmord : ModularForm.mordellIntegral (uk + (τN : ℂ)) τN =
      -cexp (2 * π * I * uk + π * I * (τN : ℂ)) * ModularForm.mordellIntegral uk τN +
        2 * cexp (π * I * uk + 3 * π * I * (τN : ℂ) / 4) := by
    have hm := congrArg (cexp (2 * π * I * uk + π * I * (τN : ℂ)) * ·) (h_add_tau uk τN)
    rw [mul_add, ← mul_assoc, show cexp (2 * π * I * uk + π * I * (τN : ℂ)) *
        cexp (-2 * π * I * uk - π * I * (τN : ℂ)) = 1 by rw [← Complex.exp_add]; simp,
      one_mul, mul_left_comm _ 2 _, ← Complex.exp_add,
      show 2 * π * I * uk + π * I * (τN : ℂ) + (-π * I * uk - π * I * (τN : ℂ) / 4) =
        π * I * uk + 3 * π * I * (τN : ℂ) / 4 by ring] at hm; linear_combination hm
  have harg : (w + (N : ℂ) * (τ : ℂ)) + (k : ℂ) * (τ : ℂ) - ((N : ℂ) - 1) / 2 =
      uk + (τN : ℂ) := by dsimp only [uk, τN]; rw [coe_mulUpperHalfPlane]; ring
  set E_s := cexp (-2 * π * I * (k : ℂ) * (w + (N : ℂ) * (τ : ℂ)) / (N : ℂ)) *
    cexp (-π * I * (k : ℂ) ^ 2 * (τ : ℂ) / (N : ℂ))
  set E_b := cexp (-2 * π * I * (k : ℂ) * w / (N : ℂ)) *
    cexp (-π * I * (k : ℂ) ^ 2 * (τ : ℂ) / (N : ℂ))
  have hexp1 : E_s * (-cexp (2 * π * I * uk + π * I * (τN : ℂ))) =
      (-1 : ℂ) ^ N * cexp (2 * π * I * w) * cexp (π * I * (N : ℂ) * (τ : ℂ)) * E_b := by
    have hm1 : (-1 : ℂ) ^ N = -cexp (-π * I * ((N : ℂ) - 1)) := by
      rw [show -π * I * ((N : ℂ) - 1) = -(π * I * ((N - 1 : ℕ) : ℂ)) by
          rw [Nat.cast_sub hN, Nat.cast_one]; ring,
        Complex.exp_neg, cexp_pi_mul_I_nat, ← inv_pow, inv_neg, inv_one]
      (conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ]); ring
    rw [hm1]; dsimp only [E_s, E_b]; simp only [mul_neg, neg_mul, neg_inj]
    simp_rw [← Complex.exp_add]; congr 1
    dsimp only [uk, τN]; rw [coe_mulUpperHalfPlane]; field_simp [hN0]; ring
  have hexp2 : 2 * (E_s * cexp (π * I * uk + 3 * π * I * (τN : ℂ) / 4)) =
      2 * I * (-I) ^ N * cexp (π * I * w) * cexp (3 * π * I * (N : ℂ) * (τ : ℂ) / 4) *
        cexp (-2 * π * I * (k : ℂ) * w / (N : ℂ)) *
        cexp (-π * I * (k : ℂ) * ((k : ℂ) + (N : ℂ)) * (τ : ℂ) / (N : ℂ)) := by
    have hI : cexp (-(π * I * ((N - 1 : ℕ) : ℂ) / 2)) = I * (-I) ^ N := by
      rw [cexp_neg_pi_mul_I_mul_nat]; (conv_rhs => rw [← Nat.sub_add_cancel hN, pow_succ'])
      rw [← mul_assoc, show I * (-I : ℂ) = 1 by simp, one_mul]
    have hexp_sp : E_s * cexp (π * I * uk + 3 * π * I * (τN : ℂ) / 4) =
        cexp (-(π * I * ((N - 1 : ℕ) : ℂ) / 2)) * (cexp (π * I * w) *
          cexp (3 * π * I * (N : ℂ) * (τ : ℂ) / 4) * cexp (-2 * π * I * (k : ℂ) * w / (N : ℂ)) *
          cexp (-π * I * (k : ℂ) * ((k : ℂ) + (N : ℂ)) * (τ : ℂ) / (N : ℂ))) := by
      dsimp only [E_s]; simp_rw [← Complex.exp_add]; congr 1; dsimp only [uk, τN]
      rw [coe_mulUpperHalfPlane, Nat.cast_sub hN, Nat.cast_one]; field_simp [hN0]; ring
    rw [hexp_sp, hI]; ring
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vecH_apply, harg]; rw [hmord]
  dsimp only [E_s, E_b] at hexp1 hexp2
  linear_combination ((-1 : ℂ) ^ (k : ℕ) * ModularForm.mordellIntegral uk τN) * hexp1 +
    ((-1 : ℂ) ^ (k : ℕ)) * hexp2

/-- Second functional equation of `vecH` under $w \mapsto w + N$ (`main.tex:1561`). -/
theorem vecH_add_N {N : ℕ} (hN : 0 < N) (w : ℂ) (τ : ℍ) :
    vecH hN (w + (N : ℂ)) τ - (-1 : ℂ) ^ N • vecH hN w τ =
      (2 / ((N : ℂ) ^ (1 / 2 : ℂ) * (-I * (τ : ℂ)) ^ (1 / 2 : ℂ))) •
        (fourierMatrix N *ᵥ fun j : Fin N ↦
          (-1 : ℂ) ^ (j : ℕ) *
            cexp (π * I * (w - (j : ℂ) + (N : ℂ) / 2) ^ 2 / ((N : ℂ) * (τ : ℂ)))) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; funext k
  set τN := mulUpperHalfPlane hN τ; set uk := w + (k : ℂ) * (τ : ℂ) - ((N : ℂ) - 1) / 2
  set D := (N : ℂ) ^ (1 / 2 : ℂ) * (-I * (τ : ℂ)) ^ (1 / 2 : ℂ)
  have hteles (f : ℕ → ℂ) : f N - (-1 : ℂ) ^ N * f 0 =
      ∑ r ∈ Finset.range N, (-1 : ℂ) ^ (N - 1 - r) * (f (r + 1) + f r) := by
    have hs : ∀ r ∈ Finset.range N, (-1 : ℂ) ^ (N - 1 - r) * (f (r + 1) + f r) =
        (-1 : ℂ) ^ (N - (r + 1)) * f (r + 1) - (-1 : ℂ) ^ (N - r) * f r := fun r hr ↦ by
      have : r < N := Finset.mem_range.mp hr
      rw [show N - r = (N - 1 - r) + 1 by omega, show N - (r + 1) = N - 1 - r by omega, pow_succ]
      ring
    rw [Finset.sum_congr rfl hs, Finset.sum_range_sub (fun r ↦ (-1 : ℂ) ^ (N - r) * f r) N]; simp
  have hmord_diff : ModularForm.mordellIntegral (uk + (N : ℂ)) τN -
        (-1 : ℂ) ^ N * ModularForm.mordellIntegral uk τN =
      (2 / (-I * (τN : ℂ)) ^ (1 / 2 : ℂ)) * ∑ j : Fin N, (-1 : ℂ) ^ (j : ℕ) *
        cexp (π * I / (τN : ℂ) * (uk + ((N - 1 - j.1 : ℕ) : ℂ) + 1 / 2) ^ 2) := by
    rw [show uk + (N : ℂ) = uk + ((N : ℕ) : ℂ) by simp,
      show ModularForm.mordellIntegral uk τN =
        ModularForm.mordellIntegral (uk + ((0 : ℕ) : ℂ)) τN by simp,
      hteles (fun r ↦ ModularForm.mordellIntegral (uk + (r : ℂ)) τN)]
    have hadd (r : ℕ) : ModularForm.mordellIntegral (uk + ((r + 1 : ℕ) : ℂ)) τN +
        ModularForm.mordellIntegral (uk + (r : ℂ)) τN = (2 / (-I * (τN : ℂ)) ^ (1 / 2 : ℂ)) *
          cexp (π * I / (τN : ℂ) * (uk + (r : ℂ) + 1 / 2) ^ 2) := by
      rw [add_comm, show uk + ((r + 1 : ℕ) : ℂ) = (uk + (r : ℂ)) + 1 by push_cast; ring]
      exact h_add_one (uk + (r : ℂ)) τN
    simp_rw [hadd, ← mul_assoc, mul_comm _ (2 / (-I * (τN : ℂ)) ^ (1 / 2 : ℂ)), mul_assoc,
      ← Finset.mul_sum]; congr 1; rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_bij (fun j _ ↦ ⟨N - 1 - j.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun a b _ _ h ↦ by ext; have := congrArg Fin.val h; dsimp at this; omega)
      (fun b _ ↦ ⟨⟨N - 1 - b.1, by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩)
      fun j _ ↦ by dsimp; rw [show N - 1 - (N - 1 - j.1) = j.1 by omega]
  have hexp_N : cexp (-2 * π * I * (k : ℂ) * (w + (N : ℂ)) / (N : ℂ)) =
      cexp (-2 * π * I * (k : ℂ) * w / (N : ℂ)) := by
    rw [show -2 * π * I * (k : ℂ) * (w + (N : ℂ)) / (N : ℂ) = (-2 * π * I * (k : ℂ)) +
        (-2 * π * I * (k : ℂ) * w / (N : ℂ)) by field_simp [hN0]; ring,
      Complex.exp_add, cexp_neg_two_pi_I_mul_nat, one_mul]
  have harg : (w + (N : ℂ)) + (k : ℂ) * (τ : ℂ) - ((N : ℂ) - 1) / 2 = uk + (N : ℂ) := by
    dsimp only [uk]; ring
  set E_k := cexp (-2 * π * I * (k : ℂ) * w / (N : ℂ)) *
    cexp (-π * I * (k : ℂ) ^ 2 * (τ : ℂ) / (N : ℂ))
  have hE_k : (-1 : ℂ) ^ (k : ℕ) * cexp (-2 * π * I * (k : ℂ) * w / (N : ℂ)) *
      cexp (-π * I * (k : ℂ) ^ 2 * (τ : ℂ) / (N : ℂ)) = (-1 : ℂ) ^ (k : ℕ) * E_k := by
    dsimp only [E_k]; ring
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vecH_apply, harg, hexp_N]
  rw [hE_k, show (-1 : ℂ) ^ (k : ℕ) * E_k * ModularForm.mordellIntegral (uk + (N : ℂ)) τN -
      (-1 : ℂ) ^ N * ((-1 : ℂ) ^ (k : ℕ) * E_k * ModularForm.mordellIntegral uk τN) =
    ((-1 : ℂ) ^ (k : ℕ) * E_k) * (ModularForm.mordellIntegral (uk + (N : ℂ)) τN -
      (-1 : ℂ) ^ N * ModularForm.mordellIntegral uk τN) by ring,
    hmord_diff, cpow_half_mulUpperHalfPlane hN τ, Matrix.mulVec, dotProduct]
  simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_cast : ((N - 1 - j.1 : ℕ) : ℂ) = (N : ℂ) - 1 - (j : ℂ) := by
    rw [Nat.cast_sub (by omega : j.1 ≤ N - 1), Nat.cast_sub hN, Nat.cast_one]
  have hterm_exp :
      E_k * cexp (π * I / (τN : ℂ) * (uk + ((N - 1 - j.1 : ℕ) : ℂ) + 1 / 2) ^ 2) =
        (-1 : ℂ) ^ (k : ℕ) * zetaRoot N ^ (-((k.1 * j.1 : ℕ) : ℤ)) *
          cexp (π * I * (w - (j : ℂ) + (N : ℂ) / 2) ^ 2 / ((N : ℂ) * (τ : ℂ))) := by
    rw [← cexp_pi_mul_I_nat k.1, zetaRoot_pow]; dsimp only [E_k]; simp_rw [← Complex.exp_add]
    congr 1; dsimp only [uk, τN]; rw [coe_mulUpperHalfPlane, hj_cast]; push_cast
    field_simp [hN0, UpperHalfPlane.ne_zero τ]; ring
  have hD : (N : ℂ) ^ (1 / 2 : ℂ) * (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) = D := rfl
  rw [fourierMatrix_apply, hD, show (-1 : ℂ) ^ (k : ℕ) * E_k * (2 / D * ((-1 : ℂ) ^ (j : ℕ) *
        cexp (π * I / (τN : ℂ) * (uk + ((N - 1 - j.1 : ℕ) : ℂ) + 1 / 2) ^ 2))) =
      2 / D * ((-1 : ℂ) ^ (j : ℕ) * ((-1 : ℂ) ^ (k : ℕ) * (E_k * cexp (π * I / (τN : ℂ) *
        (uk + ((N - 1 - j.1 : ℕ) : ℂ) + 1 / 2) ^ 2)))) by ring, hterm_exp]
  linear_combination (2 / D * (-1 : ℂ) ^ (j : ℕ) * zetaRoot N ^ (-((k.1 * j.1 : ℕ) : ℤ)) *
    cexp (π * I * (w - (j : ℂ) + (N : ℂ) / 2) ^ 2 / ((N : ℂ) * (τ : ℂ)))) * neg_one_pow_sq k.1

/-- Uniqueness identification $\widetilde{H}_N(w; \tau) = \frac{(-1)^N i}{2} H_N(w; \tau)$ on all
$w \in \mathbb{C}$ (`main.tex:1566`). -/
theorem tildeH1_eq_vecH {N : ℕ} (hN : 0 < N) (w : ℂ) (τ : ℍ) :
    tildeH1 (N := N) w τ = ((-1 : ℂ) ^ N * I / 2) • vecH hN w τ := by
  funext k; let c : ℂ := (-1 : ℂ) ^ N * I / 2
  let g : ℂ → ℂ := fun z ↦ tildeH1 (N := N) z τ k - c * vecH hN z τ k
  have hg_diff : Differentiable ℂ g := by
    refine (differentiable_tildeH1 hN τ k).sub (Differentiable.const_mul ?_ c)
    simp only [vecH_apply]
    exact Differentiable.mul (by fun_prop) ((ModularForm.differentiable_mordellIntegral _).comp
      ((differentiable_id.add_const _).sub_const _))
  have h1 (z : ℂ) : g (z + (N : ℂ)) = (-1 : ℂ) ^ N * g z := by
    have ht := congrFun (tildeH1_add_N hN z τ) k; have hv := congrFun (vecH_add_N hN z τ) k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ht hv; dsimp only [g, c]
    linear_combination ht - c * hv
  have h2 (z : ℂ) : g (z + (N : ℂ) * (τ : ℂ)) =
      (-1 : ℂ) ^ N * cexp (2 * π * I * z + π * I * (N : ℂ) * (τ : ℂ)) * g z := by
    have ht := congrFun (tildeH1_add_N_tau hN z τ) k
    have hv := congrFun (vecH_add_N_tau hN z τ) k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ht hv
    have hI_rel : (-1 : ℂ) ^ N * I / 2 * (2 * I * (-I) ^ N) = -I ^ N := by
      rw [show (-I : ℂ) ^ N = (-1 : ℂ) ^ N * I ^ N by rw [← mul_pow]; ring]
      linear_combination (I * I * I ^ N) * neg_one_pow_sq N + I ^ N * Complex.I_mul_I
    dsimp only [g, c]; rw [Complex.exp_add]; linear_combination ht - c * hv -
      (cexp (π * I * z) * cexp (3 * π * I * (N : ℂ) * (τ : ℂ) / 4) * (-1 : ℂ) ^ (k : ℕ) *
        cexp (-2 * π * I * (k : ℂ) * z / (N : ℂ)) *
        cexp (-π * I * (k : ℂ) * ((k : ℂ) + (N : ℂ)) * (τ : ℂ) / (N : ℂ))) * hI_rel
  have hε₁ : ((-1 : ℂ) ^ N) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  exact sub_eq_zero.mp (ModularForm.eq_zero_of_differentiable_quasiperiodic_scale hN (ω := τ)
    hε₁ (pow_ne_zero _ (by norm_num)) hg_diff h1 h2 w)

/-- Theorem 3 (`thm: MN modular`, (1.38), `main.tex:635-641`): modular $S$-transformation of
$M_N(u_0, \dots, u_N; \tau)$. -/
theorem vecMu_S_smul {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (τ : ℍ)
    (hu : ∀ j : Fin (N + 1), u j ∉ τ.periodPair.lattice) :
    vecMu u τ =
      ((-I) ^ (N + 1) * cexp (π * I * sumVec u ^ 2 / ((N : ℂ) * (τ : ℂ))) /
          ((N : ℂ) ^ (1 / 2 : ℂ) * (-I * (τ : ℂ)) ^ (1 / 2 : ℂ))) •
        (fourierMatrix N *ᵥ vecMu (fun j ↦ u j / (τ : ℂ)) (ModularGroup.S • τ)) -
      ((-1 : ℂ) ^ N * I / 2) • vecH hN (sumVec u) τ := by
  have h := (tildeH_eq_tildeH1 hN u τ hu).trans (tildeH1_eq_vecH hN (sumVec u) τ)
  rw [tildeH_def] at h; linear_combination -h

/-! ### 6. Theorem 4: Modular Completion $\widetilde{M}_N$ -/

private lemma vecR_add_one {N : ℕ} (hN : 0 < N) (w : ℂ) (τ : ℍ) :
    diagZetaMatrix N *ᵥ vecR hN (w + 1) τ = -vecR hN w τ := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; funext k
  simp only [Pi.neg_apply, diagZetaMatrix_mulVec, vecR_apply_eq hN]
  have hzeta : zetaRoot N ^ (k : ℕ) * cexp (-2 * π * I * (k : ℂ) * (w + 1) / (N : ℂ)) =
      cexp (-2 * π * I * (k : ℂ) * w / (N : ℂ)) := by
    rw [zetaRoot_pow_nat, ← Complex.exp_add]; congr 1; field_simp [hN0]; ring
  rw [show (w + 1) + (k : ℂ) * (τ : ℂ) + ((N : ℂ) + 1) / 2 =
      (w + (k : ℂ) * (τ : ℂ) + ((N : ℂ) + 1) / 2) + 1 by ring, zwegersR_add_one]
  linear_combination ((-1 : ℂ) ^ (k : ℕ) * cexp (-π * I * (k : ℂ) ^ 2 * (τ : ℂ) / (N : ℂ)) *
    (-ModularForm.zwegersR (w + (k : ℂ) * (τ : ℂ) + ((N : ℂ) + 1) / 2)
      (mulUpperHalfPlane hN τ))) * hzeta

/-- Theorem 4 (`thm: modular completion`, (1.39), `main.tex:658-659`): quasi-periodicity of
$\widetilde{M}_N$ under $u_0 \mapsto u_0 + 1$. -/
theorem vecMuCompletion_add_one {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (τ : ℍ) :
    -(diagZetaMatrix N *ᵥ vecMuCompletion hN (Function.update u 0 (u 0 + 1)) τ) =
      vecMuCompletion hN u τ := by
  funext k; have h1 := congrFun (vecMu_add_one u τ) k
  have h2 := congrFun (vecR_add_one hN (sumVec u) τ) k
  simp only [Pi.neg_apply, diagZetaMatrix_mulVec] at h1 h2
  simp only [Pi.neg_apply, diagZetaMatrix_mulVec, vecMuCompletion_apply, sumVec_update_add]
  linear_combination -h1 - (I / 2) * h2

private lemma vecR_add_tau {N : ℕ} (hN : 0 < N) (w : ℂ) (τ : ℍ) :
    (cexp (-2 * π * I * w / (N : ℂ)) * cexp (-π * I * (τ : ℂ) / (N : ℂ))) •
        (cyclicShiftMatrix N *ᵥ vecR hN (w + (τ : ℂ)) τ) =
      -vecR hN w τ +
        (2 * (-1 : ℂ) ^ (N - 1) * I ^ (N + 1) *
          cexp (-π * I * w) * cexp (-π * I * (N : ℂ) * (τ : ℂ) / 4)) •
          Pi.single (⟨0, hN⟩ : Fin N) 1 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; funext j
  set k₀ : Fin N := ⟨(j.1 + N - 1) % N, Nat.mod_lt _ hN⟩
  simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, cyclicShiftMatrix_mulVec hN,
    vecR_apply_eq hN]
  by_cases hj0 : j = ⟨0, hN⟩
  · subst hj0
    have hk_mod : (0 + N - 1) % N = N - 1 := by rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
    have hk_cast : ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
    set τN := mulUpperHalfPlane hN τ; set z0 := w + ((N : ℂ) + 1) / 2
    have hz_arg : (w + (τ : ℂ)) + ((N : ℂ) - 1) * (τ : ℂ) + ((N : ℂ) + 1) / 2 =
        z0 + (τN : ℂ) := by dsimp only [z0, τN]; rw [coe_mulUpperHalfPlane]; ring
    have hsign_N : (-1 : ℂ) ^ (N + 1) = (-1 : ℂ) ^ (N - 1) := by
      rw [show N + 1 = (N - 1) + 2 by omega, pow_add]; norm_num
    set E_pre := cexp (-2 * π * I * w / (N : ℂ)) * cexp (-π * I * (τ : ℂ) / (N : ℂ)) *
      cexp (-2 * π * I * ((N : ℂ) - 1) * (w + (τ : ℂ)) / (N : ℂ)) *
      cexp (-π * I * ((N : ℂ) - 1) ^ 2 * (τ : ℂ) / (N : ℂ))
    have hexp_pre : E_pre = cexp (-2 * π * I * w - π * I * (N : ℂ) * (τ : ℂ)) := by
      dsimp only [E_pre]; simp_rw [← Complex.exp_add]; congr 1; field_simp [hN0]; ring
    have hexp1 : E_pre * (-cexp (2 * π * I * z0 + π * I * (τN : ℂ))) = -((-1 : ℂ) ^ (N - 1)) := by
      rw [hexp_pre, mul_neg, ← Complex.exp_add,
        show (-2 * π * I * w - π * I * (N : ℂ) * (τ : ℂ)) +
            (2 * π * I * z0 + π * I * (τN : ℂ)) = π * I * ((N + 1 : ℕ) : ℂ) by
          dsimp only [z0, τN]; rw [coe_mulUpperHalfPlane]; push_cast; ring,
        cexp_pi_mul_I_nat, hsign_N]
    have hexp2 : E_pre * (2 * cexp (π * I * z0 + 3 * π * I * (τN : ℂ) / 4)) =
        2 * I ^ (N + 1) * cexp (-π * I * w) * cexp (-π * I * (N : ℂ) * (τ : ℂ) / 4) := by
      rw [hexp_pre, mul_left_comm, ← Complex.exp_add,
        show (-2 * π * I * w - π * I * (N : ℂ) * (τ : ℂ)) +
            (π * I * z0 + 3 * π * I * (τN : ℂ) / 4) =
          (π * I * ((N + 1 : ℕ) : ℂ) / 2) + ((-π * I * w) + (-π * I * (N : ℂ) * (τ : ℂ) / 4)) by
          dsimp only [z0, τN]; rw [coe_mulUpperHalfPlane]; push_cast; ring,
        Complex.exp_add, Complex.exp_add, cexp_pi_mul_I_mul_nat]; ring
    rw [Fin.val_mk, hk_mod, hk_cast, hz_arg, zwegersR_add_tau z0 τN, Pi.single_eq_same, mul_one]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, zero_pow two_ne_zero, add_zero,
      Complex.exp_zero, pow_zero, one_mul, mul_one]; dsimp only [E_pre] at hexp1 hexp2
    linear_combination ((-1 : ℂ) ^ (N - 1) * ModularForm.zwegersR z0 τN) * hexp1 +
      ((-1 : ℂ) ^ (N - 1)) * hexp2 - (ModularForm.zwegersR z0 τN) * neg_one_pow_sq (N - 1)
  · have hj_succ : j.1 = k₀.1 + 1 := by
      have : 0 < j.1 := Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h)
      dsimp only [k₀]; rw [show j.1 + N - 1 = (j.1 - 1) + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : j.1 - 1 < N)]; omega
    have hj_cast : (j : ℂ) = (k₀ : ℂ) + 1 := by exact_mod_cast hj_succ
    have hsign : (-1 : ℂ) ^ k₀.1 = -((-1 : ℂ) ^ j.1) := by rw [hj_succ, pow_succ]; ring
    have hexp_j : cexp (-2 * π * I * w / (N : ℂ)) * cexp (-π * I * (τ : ℂ) / (N : ℂ)) *
          cexp (-2 * π * I * (k₀ : ℂ) * (w + (τ : ℂ)) / (N : ℂ)) *
          cexp (-π * I * (k₀ : ℂ) ^ 2 * (τ : ℂ) / (N : ℂ)) =
        cexp (-2 * π * I * (j : ℂ) * w / (N : ℂ)) *
          cexp (-π * I * (j : ℂ) ^ 2 * (τ : ℂ) / (N : ℂ)) := by
      simp_rw [← Complex.exp_add]; rw [hj_cast]; congr 1; field_simp [hN0]; ring
    rw [Pi.single_eq_of_ne hj0, mul_zero, add_zero,
      show (w + (τ : ℂ)) + (k₀ : ℂ) * (τ : ℂ) + ((N : ℂ) + 1) / 2 =
        w + (j : ℂ) * (τ : ℂ) + ((N : ℂ) + 1) / 2 by rw [hj_cast]; ring]
    set Rj := ModularForm.zwegersR (w + (j : ℂ) * (τ : ℂ) + ((N : ℂ) + 1) / 2)
      (mulUpperHalfPlane hN τ)
    linear_combination ((-1 : ℂ) ^ k₀.1 * Rj) * hexp_j +
      (cexp (-2 * π * I * (j : ℂ) * w / (N : ℂ)) *
        cexp (-π * I * (j : ℂ) ^ 2 * (τ : ℂ) / (N : ℂ)) * Rj) * hsign

/-- Theorem 4 (`thm: modular completion`, (1.40), `main.tex:661-669`): quasi-periodicity of
$\widetilde{M}_N$ under $u_0 \mapsto u_0 + \tau$. -/
theorem vecMuCompletion_add_tau {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (τ : ℍ)
    (hu : ∀ j : Fin (N + 1), u j ∉ τ.periodPair.lattice) :
    -(cexp (-2 * π * I * sumVec u / (N : ℂ)) * cexp (-π * I * (τ : ℂ) / (N : ℂ))) •
        (cyclicShiftMatrix N *ᵥ vecMuCompletion hN (Function.update u 0 (u 0 + (τ : ℂ))) τ) =
      vecMuCompletion hN u τ := by
  funext j; have h1 := congrFun (vecMu_add_tau hN u τ (hu 0) (fun i ↦ hu (Fin.succ i))) j
  have h2 := congrFun (vecR_add_tau hN (sumVec u) τ) j
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul] at h1 h2
  have hI_cancel : (-I) ^ N - (I / 2) * (2 * (-1 : ℂ) ^ (N - 1) * I ^ (N + 1)) = 0 := by
    have h1 : (-1 : ℂ) ^ (N - 1) = -((-1 : ℂ) ^ N) := by
      (conv_rhs => rw [← Nat.sub_add_cancel hN, pow_succ]); ring
    have h2 : I * I ^ (N + 1) = -I ^ N := by
      rw [pow_succ, ← mul_assoc, mul_comm I (I ^ N), mul_assoc, Complex.I_mul_I]; ring
    rw [show (-I : ℂ) ^ N = (-1 : ℂ) ^ N * I ^ N by rw [← mul_pow]; ring, h1]
    linear_combination ((-1 : ℂ) ^ N) * h2
  have hrw : vecMuCompletion hN (Function.update u 0 (u 0 + (τ : ℂ))) τ =
      vecMu (Function.update u 0 (u 0 + (τ : ℂ))) τ +
        (I / 2) • vecR hN (sumVec u + (τ : ℂ)) τ := by
    ext k; simp [vecMuCompletion_apply, sumVec_update_add]
  simp only [Pi.smul_apply, smul_eq_mul, vecMuCompletion_apply]
  rw [hrw, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -h1 - (I / 2) * h2 + (cexp (-π * I * sumVec u) *
    cexp (-π * I * (N : ℂ) * (τ : ℂ) / 4) * (Pi.single (M := fun _ : Fin N ↦ ℂ) ⟨0, hN⟩ 1 j)) *
    hI_cancel

private lemma zwegersR_add_nat (z : ℂ) (ω : ℍ) (m : ℕ) :
    ModularForm.zwegersR (z + (m : ℂ)) ω = (-1 : ℂ) ^ m * ModularForm.zwegersR z ω := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, zwegersR_add_one, ih, pow_succ]; ring

private lemma zwegersR_add_nat_tau (z : ℂ) (ω : ℍ) (m : ℕ) (hω : 0 < ((ω : ℂ) + (m : ℂ)).im) :
    ModularForm.zwegersR z ⟨(ω : ℂ) + (m : ℂ), hω⟩ =
      cexp (-π * I * (m : ℂ) / 4) * ModularForm.zwegersR z ω := by
  induction m with
  | zero =>
    rw [show (⟨(ω : ℂ) + ((0 : ℕ) : ℂ), hω⟩ : ℍ) = ω from UpperHalfPlane.ext (by simp)]; simp
  | succ m ih =>
    have hm_im : 0 < ((ω : ℂ) + (m : ℂ)).im := by simpa [Complex.add_im] using ω.im_pos
    have hstep := ModularForm.zwegersR_mk_add_one z ⟨(ω : ℂ) + (m : ℂ), hm_im⟩
      (by simpa [Complex.add_im] using ω.im_pos)
    have h_eq : (⟨(ω : ℂ) + ((m + 1 : ℕ) : ℂ), hω⟩ : ℍ) =
        ⟨(⟨(ω : ℂ) + (m : ℂ), hm_im⟩ : ℍ) + 1, by simpa [Complex.add_im] using ω.im_pos⟩ :=
      UpperHalfPlane.ext (by push_cast; ring)
    rw [h_eq, hstep, ih hm_im, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

private lemma vecR_T_smul {N : ℕ} (hN : 0 < N) (w : ℂ) (τ : ℍ) :
    cexp (π * I * (N : ℂ) / 4) • (diagTMatrix N *ᵥ vecR hN w (ModularGroup.T • τ)) =
      vecR hN w τ := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; funext k
  have hT : ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := coe_modular_T_smul τ
  have harg : w + (k : ℂ) * ((ModularGroup.T • τ : ℍ) : ℂ) + ((N : ℂ) + 1) / 2 =
      (w + (k : ℂ) * (τ : ℂ) + ((N : ℂ) + 1) / 2) + (k.1 : ℂ) := by rw [hT]; ring
  have hτ_im : 0 < (((mulUpperHalfPlane hN τ : ℍ) : ℂ) + (N : ℂ)).im := by
    simpa [Complex.add_im] using (mulUpperHalfPlane hN τ).im_pos
  have hτ_eq : mulUpperHalfPlane hN (ModularGroup.T • τ) =
      ⟨((mulUpperHalfPlane hN τ : ℍ) : ℂ) + (N : ℂ), hτ_im⟩ :=
    UpperHalfPlane.ext (by simp only [coe_mulUpperHalfPlane, hT]; ring)
  have hexp : cexp (π * I * (N : ℂ) / 4) * cexp (π * I * (k : ℂ) ^ 2 / (N : ℂ)) *
        cexp (-π * I * (k : ℂ) ^ 2 * ((ModularGroup.T • τ : ℍ) : ℂ) / (N : ℂ)) *
        cexp (-π * I * (N : ℂ) / 4) = cexp (-π * I * (k : ℂ) ^ 2 * (τ : ℂ) / (N : ℂ)) := by
    rw [hT]; simp_rw [← Complex.exp_add]; congr 1; ring
  simp only [Pi.smul_apply, smul_eq_mul, diagTMatrix_mulVec, vecR_apply_eq hN]
  rw [harg, hτ_eq, zwegersR_add_nat, zwegersR_add_nat_tau _ _ N hτ_im, zetaRoot_two_mul_sq hN0 k]
  calc _ = ((-1 : ℂ) ^ (k : ℕ) * (-1 : ℂ) ^ (k : ℕ) * (-1 : ℂ) ^ (k : ℕ)) *
          cexp (-2 * π * I * (k : ℂ) * w / (N : ℂ)) * (cexp (π * I * (N : ℂ) / 4) *
            cexp (π * I * (k : ℂ) ^ 2 / (N : ℂ)) *
            cexp (-π * I * (k : ℂ) ^ 2 * ((ModularGroup.T • τ : ℍ) : ℂ) / (N : ℂ)) *
            cexp (-π * I * (N : ℂ) / 4)) * ModularForm.zwegersR
          (w + (k : ℂ) * (τ : ℂ) + ((N : ℂ) + 1) / 2) (mulUpperHalfPlane hN τ) := by ring
    _ = _ := by rw [neg_one_pow_three, hexp]

/-- Theorem 4 (`thm: modular completion`, (1.41), `main.tex:671-672`): modular
$T$-transformation of $\widetilde{M}_N$. -/
theorem vecMuCompletion_T_smul {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (τ : ℍ) :
    cexp (π * I * (N : ℂ) / 4) •
        (diagTMatrix N *ᵥ vecMuCompletion hN u (ModularGroup.T • τ)) =
      vecMuCompletion hN u τ := by
  funext k; have h1 := congrFun (vecMu_T_smul u τ) k
  have h2 := congrFun (vecR_T_smul hN (sumVec u) τ) k
  simp only [Pi.smul_apply, smul_eq_mul, diagTMatrix_mulVec] at h1 h2
  simp only [Pi.smul_apply, smul_eq_mul, diagTMatrix_mulVec, vecMuCompletion_apply]
  linear_combination -h1 + (I / 2) * h2

private lemma vecR_sub_vecH_S_smul {N : ℕ} (hN : 0 < N) (w : ℂ) (τ : ℍ) :
    ((-I) ^ (N + 1) * cexp (π * I * w ^ 2 / ((N : ℂ) * (τ : ℂ))) /
        ((N : ℂ) ^ (1 / 2 : ℂ) * (-I * (τ : ℂ)) ^ (1 / 2 : ℂ))) •
      (fourierMatrix N *ᵥ vecR hN (w / (τ : ℂ)) (ModularGroup.S • τ)) =
      vecR hN w τ - (-1 : ℂ) ^ N • vecH hN w τ := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hτ0 : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  have hS : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := coe_modular_S_smul τ
  set τN := mulUpperHalfPlane hN τ; set D := (N : ℂ) ^ (1 / 2 : ℂ) * (-I * (τ : ℂ)) ^ (1 / 2 : ℂ)
  have hdiv_S : divUpperHalfPlane hN (ModularGroup.S • τ) = ModularGroup.S • τN :=
    UpperHalfPlane.ext (by rw [coe_divUpperHalfPlane, coe_modular_S_smul,
      coe_modular_S_smul, coe_mulUpperHalfPlane]; ring)
  funext k; set zk := w + (k : ℂ) * (τ : ℂ) - ((N : ℂ) - 1) / 2; set u0 := zk / (τN : ℂ)
  have hR_shift : ModularForm.zwegersR (w + (k : ℂ) * (τ : ℂ) + ((N : ℂ) + 1) / 2) τN =
      (-1 : ℂ) ^ N * ModularForm.zwegersR zk τN := by
    rw [show w + (k : ℂ) * (τ : ℂ) + ((N : ℂ) + 1) / 2 = zk + (N : ℂ) by
      dsimp only [zk]; ring, zwegersR_add_nat]
  have hR_div := zwegersR_div_relation hN u0 (ModularGroup.S • τ); rw [hdiv_S] at hR_div
  have hI_cancel : (-I) ^ (N + 1) * I ^ (N + 1) = 1 := by
    rw [← mul_pow, neg_mul, Complex.I_mul_I, neg_neg, one_pow]
  have hI_match : -(-1 : ℂ) ^ N * I ^ (N + 1) = (-I : ℂ) ^ (N + 1) := by
    rw [show (-I : ℂ) ^ (N + 1) = (-1 : ℂ) ^ (N + 1) * I ^ (N + 1) by rw [← mul_pow]; ring,
      pow_succ]; ring
  set P_div := cexp (π * I * ((N : ℂ) - 1) * u0) *
    cexp (-π * I * ((N : ℂ) - 1) ^ 2 * ((ModularGroup.S • τ : ℍ) : ℂ) / (4 * (N : ℂ)))
  have hsum_div := congrArg (I ^ (N + 1) * P_div * ·) hR_div
  have hpref : I ^ (N + 1) * P_div * ((-I) ^ (N + 1) * cexp (-π * I * ((N : ℂ) - 1) * u0) *
      cexp (π * I * ((N : ℂ) - 1) ^ 2 * ((ModularGroup.S • τ : ℍ) : ℂ) /
        (4 * (N : ℂ)))) = 1 := by
    have hexp1 : P_div * (cexp (-π * I * ((N : ℂ) - 1) * u0) * cexp (π * I * ((N : ℂ) - 1) ^ 2 *
        ((ModularGroup.S • τ : ℍ) : ℂ) / (4 * (N : ℂ)))) = 1 := by
      dsimp only [P_div]; simp_rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
    linear_combination (P_div * cexp (-π * I * ((N : ℂ) - 1) * u0) *
      cexp (π * I * ((N : ℂ) - 1) ^ 2 * ((ModularGroup.S • τ : ℍ) : ℂ) /
        (4 * (N : ℂ)))) * hI_cancel + hexp1
  rw [← mul_assoc _ _ (ModularForm.zwegersR u0 _), hpref, one_mul] at hsum_div
  have hsum_rw (j : Fin N) : ModularForm.zwegersR ((N : ℂ) * u0 + (j : ℂ) *
      ((ModularGroup.S • τ : ℍ) : ℂ) - ((N : ℂ) - 1) / 2 * ((ModularGroup.S • τ : ℍ) : ℂ) +
      ((N : ℂ) + 1) / 2) (mulUpperHalfPlane hN (ModularGroup.S • τ)) = (-1 : ℂ) ^ (k : ℕ) *
      ModularForm.zwegersR (w / (τ : ℂ) + (j : ℂ) * ((ModularGroup.S • τ : ℍ) : ℂ) +
        ((N : ℂ) + 1) / 2) (mulUpperHalfPlane hN (ModularGroup.S • τ)) := by
    rw [show (N : ℂ) * u0 + (j : ℂ) * ((ModularGroup.S • τ : ℍ) : ℂ) - ((N : ℂ) - 1) / 2 *
          ((ModularGroup.S • τ : ℍ) : ℂ) + ((N : ℂ) + 1) / 2 =
        (w / (τ : ℂ) + (j : ℂ) * ((ModularGroup.S • τ : ℍ) : ℂ) + ((N : ℂ) + 1) / 2) +
          (k.1 : ℂ) by
        dsimp only [u0, zk, τN]; rw [coe_mulUpperHalfPlane, hS]; field_simp [hN0, hτ0]; ring,
      zwegersR_add_nat]
  simp_rw [hsum_rw] at hsum_div
  have hsolve : ModularForm.zwegersR (w + (k : ℂ) * (τ : ℂ) + ((N : ℂ) + 1) / 2) τN -
        (-1 : ℂ) ^ N * ModularForm.mordellIntegral zk τN =
      -(-1 : ℂ) ^ N * (cexp (π * I * zk ^ 2 / (τN : ℂ)) / D) *
        ModularForm.zwegersR u0 (ModularGroup.S • τN) := by
    rw [hR_shift, ← mul_sub, show ModularForm.zwegersR zk τN - ModularForm.mordellIntegral zk τN =
      -(-ModularForm.zwegersR zk τN + ModularForm.mordellIntegral zk τN) by ring,
      ← zwegersR_S_transform zk τN, cpow_half_mulUpperHalfPlane hN τ]; dsimp only [u0, D]; ring
  set E_k := cexp (-2 * π * I * (k : ℂ) * w / (N : ℂ)) *
    cexp (-π * I * (k : ℂ) ^ 2 * (τ : ℂ) / (N : ℂ))
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    vecR_apply_eq hN, vecH_apply, fourierMatrix_apply]
  have hE_k : (-1 : ℂ) ^ (k : ℕ) * cexp (-2 * π * I * (k : ℂ) * w / (N : ℂ)) *
      cexp (-π * I * (k : ℂ) ^ 2 * (τ : ℂ) / (N : ℂ)) = (-1 : ℂ) ^ (k : ℕ) * E_k := by
    dsimp only [E_k]; ring
  rw [hE_k, show mulUpperHalfPlane hN τ = τN from rfl,
    show w + (k : ℂ) * (τ : ℂ) - ((N : ℂ) - 1) / 2 = zk from rfl,
    show (-1 : ℂ) ^ (k : ℕ) * E_k *
        ModularForm.zwegersR (w + (k : ℂ) * (τ : ℂ) + ((N : ℂ) + 1) / 2) τN -
      (-1 : ℂ) ^ N * ((-1 : ℂ) ^ (k : ℕ) * E_k * ModularForm.mordellIntegral zk τN) =
    (-1 : ℂ) ^ (k : ℕ) * E_k * (ModularForm.zwegersR (w + (k : ℂ) * (τ : ℂ) +
      ((N : ℂ) + 1) / 2) τN - (-1 : ℂ) ^ N * ModularForm.mordellIntegral zk τN) by ring,
    hsolve, hsum_div]; simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp_j : E_k * cexp (π * I * zk ^ 2 / (τN : ℂ)) * P_div *
        cexp (-2 * π * I * (j : ℂ) * u0) * cexp (-π * I * (j : ℂ) * ((j : ℂ) - (N : ℂ) + 1) *
          ((ModularGroup.S • τ : ℍ) : ℂ) / (N : ℂ)) =
      cexp (π * I * w ^ 2 / ((N : ℂ) * (τ : ℂ))) * zetaRoot N ^ (-((k.1 * j.1 : ℕ) : ℤ)) *
        cexp (-2 * π * I * (j : ℂ) * (w / (τ : ℂ)) / (N : ℂ)) *
        cexp (-π * I * (j : ℂ) ^ 2 * ((ModularGroup.S • τ : ℍ) : ℂ) / (N : ℂ)) := by
    rw [zetaRoot_pow]; dsimp only [E_k, P_div]; simp_rw [← Complex.exp_add]; congr 1
    dsimp only [u0, zk, τN]; rw [coe_mulUpperHalfPlane, hS]; push_cast
    field_simp [hN0, hτ0]; ring
  set Rj := ModularForm.zwegersR (w / (τ : ℂ) + (j : ℂ) * ((ModularGroup.S • τ : ℍ) : ℂ) +
    ((N : ℂ) + 1) / 2) (mulUpperHalfPlane hN (ModularGroup.S • τ))
  have hmul_lhs :
      ((-I) ^ (N + 1) * cexp (π * I * w ^ 2 / ((N : ℂ) * (τ : ℂ))) / D) *
        (zetaRoot N ^ (-((k.1 * j.1 : ℕ) : ℤ)) * ((-1 : ℂ) ^ (j : ℕ) *
          cexp (-2 * π * I * (j : ℂ) * (w / (τ : ℂ)) / (N : ℂ)) *
          cexp (-π * I * (j : ℂ) ^ 2 * ((ModularGroup.S • τ : ℍ) : ℂ) / (N : ℂ)) * Rj)) =
      ((-1 : ℂ) ^ (k : ℕ) * (-1 : ℂ) ^ (k : ℕ)) * ((-I) ^ (N + 1) * (-1 : ℂ) ^ (j : ℕ) / D) *
        (cexp (π * I * w ^ 2 / ((N : ℂ) * (τ : ℂ))) * zetaRoot N ^ (-((k.1 * j.1 : ℕ) : ℤ)) *
          cexp (-2 * π * I * (j : ℂ) * (w / (τ : ℂ)) / (N : ℂ)) *
          cexp (-π * I * (j : ℂ) ^ 2 * ((ModularGroup.S • τ : ℍ) : ℂ) / (N : ℂ))) * Rj := by
    rw [neg_one_pow_sq, one_mul]; ring
  dsimp only [D] at hmul_lhs ⊢; rw [hmul_lhs, ← hexp_j, ← hI_match]; ring

/-- Theorem 4 (`thm: modular completion`, (1.42), `main.tex:674-675`): modular
$S$-transformation of $\widetilde{M}_N$. -/
theorem vecMuCompletion_S_smul {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (τ : ℍ)
    (hu : ∀ j : Fin (N + 1), u j ∉ τ.periodPair.lattice) :
    ((-I) ^ (N + 1) * cexp (π * I * sumVec u ^ 2 / ((N : ℂ) * (τ : ℂ))) /
        ((N : ℂ) ^ (1 / 2 : ℂ) * (-I * (τ : ℂ)) ^ (1 / 2 : ℂ))) •
      (fourierMatrix N *ᵥ
        vecMuCompletion hN (fun j ↦ u j / (τ : ℂ)) (ModularGroup.S • τ)) =
      vecMuCompletion hN u τ := by
  have hsum_div : sumVec (fun j ↦ u j / (τ : ℂ)) = sumVec u / (τ : ℂ) := by
    simp [sumVec_def, Finset.sum_div]
  have hcomp : vecMuCompletion hN (fun j ↦ u j / (τ : ℂ)) (ModularGroup.S • τ) =
      vecMu (fun j ↦ u j / (τ : ℂ)) (ModularGroup.S • τ) +
        (I / 2) • vecR hN (sumVec u / (τ : ℂ)) (ModularGroup.S • τ) := by
    ext k; simp [vecMuCompletion_apply, hsum_div]
  rw [hcomp, Matrix.mulVec_add, Matrix.mulVec_smul, smul_add, smul_comm _ (I / 2),
    vecR_sub_vecH_S_smul hN (sumVec u) τ]
  ext k; have hmuk := congrFun (vecMu_S_smul hN u τ hu) k
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    vecMuCompletion_apply] at hmuk ⊢
  linear_combination -hmuk

end

end Papers.arxiv_2503_11955
