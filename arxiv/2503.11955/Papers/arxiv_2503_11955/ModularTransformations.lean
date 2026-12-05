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

public import Papers.arxiv_2503_11955.ModularCompletion

import PaperLib.NumberTheory.GaussSum.LandsbergSchaar
import PaperLib.NumberTheory.ModularForms.MordellIntegral
import PaperLib.NumberTheory.ModularForms.WeierstrassZeta
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Modular Transformations of the Multivariable $\mu$-Function

Formalization of Section 4 of G. Shibukawa and S. Tsuchimi, *"A generalization of Zwegers'
multivariable $\mu$-function"* (`arXiv:2503.11955v1`), covering the general
$S T^k S$-transformation (4.3) for $\widetilde{M}_N$, the odd-level modular transformations of
$\widetilde{\mu}_N$ and $\mu_N$ (Corollaries 3--4, eqs. (4.1)--(4.5)), and the even-level modular
transformations of $\widetilde{\mu}_N$ and $\mu_N$ (Corollaries 5--6, eqs. (4.8)--(4.12) with
Erratum 5 repaired), proved strictly under standard Lean axioms.

## Main declarations

* General `SL(2, ℤ)` congruence, `cpow`, and (4.3) helpers: `diagTPow`, `diagTPow_mulVec`,
  `I_cpow_eq`, `sl2_congr_smul`, `coe_sl2_congr_smul`, `sl2_congr_smul_eq`,
  `div_congr_mem_lattice_iff`, `cpow_half_neg_I_mul_mul`, `vecMuCompletion_T_zpow`,
  `vecMu_T_zpow`, `vecMuCompletion_S_T_pow_S`.
* Half-period quadratic Gauss sum evaluations via `GaussSum.halfPeriodGaussSum_landsberg_schaar`:
  `altQuadGaussSum_eq`, `evenQuadGaussSum_eq`.
* Subsection 4.1 (odd $N$, Corollaries 3--4): `multiMuCompletion_T_pow_odd` (4.1),
  `multiMuCompletion_congr_odd` (4.2), `multiMu_T_pow_odd` (4.4), `multiMu_congr_odd` (4.5).
* Subsection 4.2 (even $N$, Corollaries 5--6): `multiMuCompletion_T_pow_even` (4.8),
  `multiMuCompletion_congr_even` (4.9), `multiMu_T_pow_even` (4.10), `multiMu_congr_even` (4.12).

## Source correspondence

* `main.tex` (`arXiv:2503.11955v1`):
  - Section 4.1 (`L1709-1822`): Corollaries 3--4, eqs. (4.1)--(4.5).
  - Section 4.2 (`L1838-1915`): Corollaries 5--6, eqs. (4.8)--(4.12).

## Formalization Notes

In Corollary 6 (`main.tex:1888`, eq. (4.12)), the prefactor of the Mordell-integral sum is
printed as $\frac{i^{-\frac{1}{2} - N}}{2\sqrt{2m}}$, which differs by a factor of $i$ from
the identity forced by the functional equations at `main.tex:1902-1913`; the repaired prefactor
is $\frac{i^{\frac{1}{2} - N}}{2\sqrt{2m}}$. (And inside the commented sketch at
`main.tex:1911`, $(u + \frac{2j-1}{2m})^2$ stands for $(u + \frac{2j-1}{4m})^2$.)
-/

namespace Papers.arxiv_2503_11955

open Complex Filter Matrix Metric Set Topology
open scoped UpperHalfPlane Real

public section

/-! ### 1. General $T^k$, $S T^k S$, Square-Root, and Lattice Helpers -/

private lemma coe_modular_T_zpow_smul (k : ℤ) (τ : ℍ) :
    ((ModularGroup.T ^ k • τ : ℍ) : ℂ) = (τ : ℂ) + (k : ℂ) := by
  rw [UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.coe_vadd]; push_cast; ring

private lemma coe_modular_S_smul (τ : ℍ) : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
  rw [UpperHalfPlane.modular_S_smul]; simp [neg_div]

private lemma congr_denom_ne_zero (k : ℤ) (τ : ℍ) : (k : ℂ) * (τ : ℂ) - 1 ≠ 0 := by
  intro h
  have him : ((k : ℂ) * (τ : ℂ) - 1).im = 0 := by rw [h]; simp
  simp only [Complex.sub_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    UpperHalfPlane.coe_im, zero_mul, add_zero, Complex.one_im, sub_zero] at him
  rcases mul_eq_zero.mp him with hk | hτ
  · have hk0 : k = 0 := Int.cast_eq_zero.mp hk
    rw [hk0, Int.cast_zero, zero_mul, zero_sub, neg_eq_zero] at h
    exact one_ne_zero h
  · exact τ.im_ne_zero hτ

private lemma cexp_pi_mul_I_nat (n : ℕ) : cexp (π * I * (n : ℂ)) = (-1 : ℂ) ^ n := by
  rw [show π * I * (n : ℂ) = (n : ℂ) * (π * I) by ring, Complex.exp_nat_mul,
    Complex.exp_pi_mul_I]

private lemma neg_one_pow_eq_cexp_neg (n : ℕ) : (-1 : ℂ) ^ n = cexp (-(π * I * (n : ℂ))) := by
  rw [Complex.exp_neg, cexp_pi_mul_I_nat, ← inv_pow]; norm_num

private lemma cexp_pi_mul_I_int (n : ℤ) : cexp (π * I * (n : ℂ)) = (-1 : ℂ) ^ n := by
  rw [show π * I * (n : ℂ) = (n : ℂ) * (π * I) by ring, Complex.exp_int_mul,
    Complex.exp_pi_mul_I]

private lemma I_eq_cexp_pi_div_two : I = cexp (π * I / 2) := by
  rw [show π * I / 2 = (π / 2 : ℝ) * I by push_cast; ring, Complex.exp_mul_I]
  simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]

private lemma neg_I_mul_re_pos (τ : ℍ) : 0 < (-I * (τ : ℂ)).re := by
  simpa [Complex.mul_re] using τ.im_pos

private lemma mem_lattice_T_zpow_smul_iff (k : ℤ) (τ : ℍ) (z : ℂ) :
    z ∈ (ModularGroup.T ^ k • τ).periodPair.lattice ↔ z ∈ τ.periodPair.lattice := by
  rw [PeriodPair.mem_lattice, PeriodPair.mem_lattice]
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂,
    coe_modular_T_zpow_smul]
  constructor
  · rintro ⟨a, b, rfl⟩; refine ⟨a, a * k + b, ?_⟩; push_cast; ring
  · rintro ⟨a, b, rfl⟩; refine ⟨a, b - a * k, ?_⟩; push_cast; ring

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

private lemma notMem_lattice_add_int {τ : ℍ} {w : ℂ} (hw : w ∉ τ.periodPair.lattice)
    (n : ℤ) : w + (n : ℂ) ∉ τ.periodPair.lattice := fun h ↦ hw <|
  (τ.periodPair.lattice.add_mem_iff_left (by
    simpa using UpperHalfPlane.intCast_mul_add_intCast_mem_lattice_periodPair τ 0 n)).mp h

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

private lemma sliceVec_notMem_lattice {N : ℕ} {τ : ℍ} {w z₀ : ℂ}
    (hw : w - (N : ℂ) * z₀ ∉ τ.periodPair.lattice) (hz₀ : z₀ ∉ τ.periodPair.lattice)
    (j : Fin (N + 1)) : sliceVec (N := N) w z₀ j ∉ τ.periodPair.lattice := by
  by_cases hj : j = 0 <;> simp [sliceVec_apply, hj, hw, hz₀]

private lemma sumVec_sliceVec {N : ℕ} (w z₀ : ℂ) : sumVec (sliceVec (N := N) w z₀) = w := by
  rw [sumVec_def, Fin.sum_univ_succ]; simp [sliceVec_apply]

private lemma sliceVec_update_zero {N : ℕ} (w z₀ c : ℂ) :
    Function.update (sliceVec (N := N) w z₀) 0 (sliceVec (N := N) w z₀ 0 + c) =
      sliceVec (N := N) (w + c) z₀ := by
  ext j; by_cases hj : j = 0 <;> simp [sliceVec_apply, hj]; ring

private lemma sumVec_update_add {N : ℕ} (u : Fin (N + 1) → ℂ) (r : Fin (N + 1)) (c : ℂ) :
    sumVec (Function.update u r (u r + c)) = sumVec u + c := by
  rw [sumVec_def, sumVec_def, Finset.sum_update_of_mem (Finset.mem_univ r),
    Finset.sdiff_singleton_eq_erase, Finset.sum_erase_eq_sub (Finset.mem_univ r)]; ring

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

private lemma vecMuCompletion_zero {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (τ : ℍ) :
    vecMuCompletion hN u τ ⟨0, hN⟩ = multiMuCompletion hN u τ := by
  simp [vecMuCompletion_apply, vecMu_apply, vecR_apply, multiMuCompletion_def]

/-- Integer powers $W_N^k = \mathrm{diag}\big(((-1)^j \zeta_{2N}^{j^2})^k\big)_{j=0}^{N-1}$
of the modular $T$-matrix (`main.tex:1734, 1740`). -/
noncomputable def diagTPow (N : ℕ) (k : ℤ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun j : Fin N ↦
    ((-1 : ℂ) ^ (j : ℕ) * zetaRoot (2 * N) ^ ((j : ℕ) ^ 2)) ^ k

@[simp]
lemma diagTPow_mulVec (N : ℕ) (k : ℤ) (v : Fin N → ℂ) (j : Fin N) :
    (diagTPow N k *ᵥ v) j =
      ((-1 : ℂ) ^ (j : ℕ) * zetaRoot (2 * N) ^ ((j : ℕ) ^ 2)) ^ k * v j := by
  rw [diagTPow, Matrix.mulVec_diagonal]

private lemma diagTPow_diag_ne_zero (N : ℕ) (j : Fin N) :
    (-1 : ℂ) ^ (j : ℕ) * zetaRoot (2 * N) ^ ((j : ℕ) ^ 2) ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (zetaRoot_ne_zero _))

private lemma neg_one_pow_add_sq_of_odd {N : ℕ} (hN_odd : Odd N) (j : ℕ) :
    (-1 : ℂ) ^ (j * N + j ^ 2) = 1 := by
  obtain ⟨r, rfl⟩ := hN_odd
  have heven : ∃ t : ℕ, j * (2 * r + 1) + j ^ 2 = 2 * t := by
    rcases Nat.even_or_odd j with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · exact ⟨s * (2 * r + 1) + 2 * s ^ 2, by ring⟩
    · exact ⟨2 * s * r + 2 * s + r + 2 * s ^ 2 + s + 1, by ring⟩
  obtain ⟨t, ht⟩ := heven; rw [ht, pow_mul]; norm_num

private lemma diagTPow_mul_N_eq_one_of_odd {N : ℕ} (hN : 0 < N) (hN_odd : Odd N) (m : ℤ) :
    diagTPow N (m * (N : ℤ)) = 1 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  ext j l; by_cases hjl : j = l
  · subst hjl; simp only [diagTPow, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    have hpowN : ((-1 : ℂ) ^ (j : ℕ) * zetaRoot (2 * N) ^ ((j : ℕ) ^ 2)) ^ N = 1 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, zetaRoot_pow_nat,
        show 2 * π * I * (((j : ℕ) ^ 2 * N : ℕ) : ℂ) / ((2 * N : ℕ) : ℂ) =
          π * I * (((j : ℕ) ^ 2 : ℕ) : ℂ) by push_cast; field_simp [hN0],
        cexp_pi_mul_I_nat, ← pow_add, neg_one_pow_add_sq_of_odd hN_odd]
    rw [mul_comm m (N : ℤ), _root_.zpow_mul, zpow_natCast, hpowN, _root_.one_zpow]
  · simp [diagTPow, hjl]

private lemma diagTPow_two_mul_N_eq_one (N : ℕ) (m : ℤ) :
    diagTPow N (2 * m * (N : ℤ)) = 1 := by
  ext j l; by_cases hjl : j = l
  · subst hjl; simp only [diagTPow, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    have h1 : ((-1 : ℂ) ^ (j : ℕ)) ^ (2 * N) = 1 := by rw [pow_right_comm, pow_mul]; norm_num
    have h2 : (zetaRoot (2 * N) ^ ((j : ℕ) ^ 2)) ^ (2 * N) = 1 := by
      rw [pow_right_comm, zetaRoot_pow_eq_one, one_pow]
    rw [show (2 * m * (N : ℤ) : ℤ) = ((2 * N : ℕ) : ℤ) * m by push_cast; ring,
      _root_.zpow_mul, zpow_natCast, mul_pow, h1, h2, mul_one, _root_.one_zpow]
  · simp [diagTPow, hjl]

/-- Principal branch formula for $i^c = e^{\pi i c / 2}$. -/
theorem I_cpow_eq (c : ℂ) : (I : ℂ) ^ c = cexp (π * I * c / 2) := by
  rw [Complex.cpow_def_of_ne_zero I_ne_zero, Complex.log_I]; ring_nf

/-- The modular congruence action $S T^k S \cdot \tau = -\frac{\tau}{k\tau - 1}$ on
$\mathbb{H}$. -/
noncomputable def sl2_congr_smul (k : ℤ) (τ : ℍ) : ℍ :=
  ⟨-(τ : ℂ) / ((k : ℂ) * (τ : ℂ) - 1), by
    have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
    have hden : (k : ℂ) * (τ : ℂ) - 1 ≠ 0 := congr_denom_ne_zero k τ
    have heq : ((ModularGroup.S • (ModularGroup.T ^ k • (ModularGroup.S • τ)) : ℍ) : ℂ) =
        -(τ : ℂ) / ((k : ℂ) * (τ : ℂ) - 1) := by
      rw [coe_modular_S_smul, coe_modular_T_zpow_smul, coe_modular_S_smul]
      field_simp [hτ, hden]; ring
    rw [← heq]; exact (ModularGroup.S • (ModularGroup.T ^ k • (ModularGroup.S • τ))).im_pos⟩

@[simp]
lemma coe_sl2_congr_smul (k : ℤ) (τ : ℍ) :
    ((sl2_congr_smul k τ : ℍ) : ℂ) = -(τ : ℂ) / ((k : ℂ) * (τ : ℂ) - 1) := by
  rw [sl2_congr_smul]

/-- Identification of `sl2_congr_smul k τ` with
`(ModularGroup.S * (ModularGroup.T ^ k * ModularGroup.S)) • τ`. -/
theorem sl2_congr_smul_eq (k : ℤ) (τ : ℍ) :
    sl2_congr_smul k τ = (ModularGroup.S * (ModularGroup.T ^ k * ModularGroup.S)) • τ := by
  have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  have hden : (k : ℂ) * (τ : ℂ) - 1 ≠ 0 := congr_denom_ne_zero k τ
  apply UpperHalfPlane.ext
  rw [coe_sl2_congr_smul, mul_smul, mul_smul, coe_modular_S_smul, coe_modular_T_zpow_smul,
    coe_modular_S_smul]
  field_simp [hτ, hden]; ring

/-- Lattice equivalence under division by `k * τ - 1` (`sl2_congr_smul`). -/
theorem div_congr_mem_lattice_iff (k : ℤ) (τ : ℍ) (z : ℂ) :
    z / ((k : ℂ) * (τ : ℂ) - 1) ∈ (sl2_congr_smul k τ).periodPair.lattice ↔
      z ∈ τ.periodPair.lattice := by
  have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  have hden : (k : ℂ) * (τ : ℂ) - 1 ≠ 0 := congr_denom_ne_zero k τ
  have hdiv : z / ((k : ℂ) * (τ : ℂ) - 1) =
      (z / (τ : ℂ)) / ((ModularGroup.T ^ k • (ModularGroup.S • τ) : ℍ) : ℂ) := by
    rw [coe_modular_T_zpow_smul, coe_modular_S_smul,
      show -1 / (τ : ℂ) + (k : ℂ) = ((k : ℂ) * (τ : ℂ) - 1) / (τ : ℂ) by
        field_simp [hτ]; ring]
    field_simp [hτ, hden]
  rw [sl2_congr_smul_eq, mul_smul, mul_smul, hdiv, div_mem_lattice_S_smul_iff,
    mem_lattice_T_zpow_smul_iff, div_mem_lattice_S_smul_iff]

/-- Principal square-root product
$(-i\tau)^{1/2} (-i(k - 1/\tau))^{1/2} = (-k\tau + 1)^{1/2}$. -/
theorem cpow_half_neg_I_mul_mul (k : ℤ) (τ : ℍ) :
    (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
        (-I * (((ModularGroup.T ^ k • (ModularGroup.S • τ) : ℍ) : ℂ))) ^ (1 / 2 : ℂ) =
      (-(k : ℂ) * (τ : ℂ) + 1) ^ (1 / 2 : ℂ) := by
  have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  rw [← TauCeti.mul_cpow_of_re_pos (neg_I_mul_re_pos τ) (neg_I_mul_re_pos _)]
  congr 1; rw [coe_modular_T_zpow_smul, coe_modular_S_smul]
  calc (-I * (τ : ℂ)) * (-I * (-1 / (τ : ℂ) + (k : ℂ)))
      = I ^ 2 * ((τ : ℂ) * (-1 / (τ : ℂ) + (k : ℂ))) := by ring
    _ = -(k : ℂ) * (τ : ℂ) + 1 := by rw [Complex.I_sq]; field_simp [hτ]; ring

private lemma vec_T_zpow_of_step {N : ℕ} (f : ℍ → Fin N → ℂ)
    (hstep : ∀ τ : ℍ,
      cexp (π * I * (N : ℂ) / 4) • (diagTMatrix N *ᵥ f (ModularGroup.T • τ)) = f τ)
    (k : ℤ) (τ : ℍ) :
    cexp (π * I * (k : ℂ) * (N : ℂ) / 4) •
        (diagTPow N k *ᵥ f (ModularGroup.T ^ k • τ)) = f τ := by
  let d (j : Fin N) : ℂ := (-1 : ℂ) ^ (j : ℕ) * zetaRoot (2 * N) ^ ((j : ℕ) ^ 2)
  have hT (τ₀ : ℍ) (j : Fin N) :
      cexp (π * I * (N : ℂ) / 4) * (d j * f (ModularGroup.T • τ₀) j) = f τ₀ j := by
    simpa [d, Pi.smul_apply, smul_eq_mul, diagTMatrix_mulVec] using congrFun (hstep τ₀) j
  induction k using Int.induction_on with
  | zero => ext j; simp
  | succ n ih =>
    have hsmul : ModularGroup.T ^ ((n : ℤ) + 1) • τ =
        ModularGroup.T • (ModularGroup.T ^ (n : ℤ) • τ) := by
      rw [← mul_smul, ← _root_.zpow_one_add, add_comm]
    funext j; have hih := congrFun ih j
    simp only [Pi.smul_apply, smul_eq_mul, diagTPow_mulVec] at hih ⊢
    have hexp : cexp (π * I * (((n : ℤ) + 1 : ℤ) : ℂ) * (N : ℂ) / 4) =
        cexp (π * I * ((n : ℤ) : ℂ) * (N : ℂ) / 4) * cexp (π * I * (N : ℂ) / 4) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hsmul, zpow_add₀ (diagTPow_diag_ne_zero N j), zpow_one, hexp]
    linear_combination (cexp (π * I * ((n : ℤ) : ℂ) * (N : ℂ) / 4) * d j ^ (n : ℤ)) *
      hT (ModularGroup.T ^ (n : ℤ) • τ) j + hih
  | pred n ih =>
    have hsmul : ModularGroup.T ^ (-(n : ℤ)) • τ =
        ModularGroup.T • (ModularGroup.T ^ (-(n : ℤ) - 1) • τ) := by
      rw [← mul_smul, ← _root_.zpow_one_add, add_sub_cancel]
    funext j; have hih := congrFun ih j
    simp only [Pi.smul_apply, smul_eq_mul, diagTPow_mulVec] at hih ⊢
    have hj := hT (ModularGroup.T ^ (-(n : ℤ) - 1) • τ) j; rw [← hsmul] at hj
    have hd_pow : d j ^ (-(n : ℤ) - 1) * d j = d j ^ (-(n : ℤ)) := by
      simpa using (zpow_add_one₀ (diagTPow_diag_ne_zero N j) (-(n : ℤ) - 1)).symm
    have hexp : cexp (π * I * ((-(n : ℤ) - 1 : ℤ) : ℂ) * (N : ℂ) / 4) *
        cexp (π * I * (N : ℂ) / 4) = cexp (π * I * (-(n : ℤ) : ℂ) * (N : ℂ) / 4) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← hj, show cexp (π * I * ((-(n : ℤ) - 1 : ℤ) : ℂ) * (N : ℂ) / 4) *
          (d j ^ (-(n : ℤ) - 1) * (cexp (π * I * (N : ℂ) / 4) *
            (d j * f (ModularGroup.T ^ (-(n : ℤ)) • τ) j))) =
        (cexp (π * I * ((-(n : ℤ) - 1 : ℤ) : ℂ) * (N : ℂ) / 4) * cexp (π * I * (N : ℂ) / 4)) *
          ((d j ^ (-(n : ℤ) - 1) * d j) * f (ModularGroup.T ^ (-(n : ℤ)) • τ) j) by ring,
      hexp, hd_pow]
    simpa [d, Int.cast_neg] using hih

/-- Modular $T^k$-transformation of $\widetilde{M}_N$ for all $k \in \mathbb{Z}$. -/
theorem vecMuCompletion_T_zpow {N : ℕ} (hN : 0 < N) (k : ℤ) (u : Fin (N + 1) → ℂ) (τ : ℍ) :
    cexp (π * I * (k : ℂ) * (N : ℂ) / 4) •
        (diagTPow N k *ᵥ vecMuCompletion hN u (ModularGroup.T ^ k • τ)) =
      vecMuCompletion hN u τ :=
  vec_T_zpow_of_step (fun ω ↦ vecMuCompletion hN u ω) (fun ω ↦ vecMuCompletion_T_smul hN u ω) k τ

/-- Modular $T^k$-transformation of $M_N$ for all $k \in \mathbb{Z}$. -/
theorem vecMu_T_zpow {N : ℕ} (k : ℤ) (u : Fin (N + 1) → ℂ) (τ : ℍ) :
    vecMu u τ =
      cexp (π * I * (k : ℂ) * (N : ℂ) / 4) •
        (diagTPow N k *ᵥ vecMu u (ModularGroup.T ^ k • τ)) :=
  (vec_T_zpow_of_step (fun ω ↦ vecMu u ω) (fun ω ↦ (vecMu_T_smul u ω).symm) k τ).symm

/-- Equation (4.3) (`main.tex:1740`, `eq: modular STS`): general $S T^k S$-transformation of
$\widetilde{M}_N$ valid for all $N > 0$ and $k \in \mathbb{Z}$. -/
theorem vecMuCompletion_S_T_pow_S {N : ℕ} (hN : 0 < N) (k : ℤ) (u : Fin (N + 1) → ℂ) (τ : ℍ)
    (hu : ∀ j : Fin (N + 1), u j ∉ τ.periodPair.lattice) :
    ((-1 : ℂ) ^ (N + 1) * cexp (π * I * (k : ℂ) * (N : ℂ) / 4) *
        cexp (π * I * (k : ℂ) * sumVec u ^ 2 / ((N : ℂ) * ((k : ℂ) * (τ : ℂ) - 1))) /
        ((N : ℂ) * (-(k : ℂ) * (τ : ℂ) + 1) ^ (1 / 2 : ℂ))) •
      (fourierMatrix N *ᵥ (diagTPow N k *ᵥ (fourierMatrix N *ᵥ
        vecMuCompletion hN (fun j ↦ u j / ((k : ℂ) * (τ : ℂ) - 1)) (sl2_congr_smul k τ)))) =
      vecMuCompletion hN u τ := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hτ0 : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  have hden : (k : ℂ) * (τ : ℂ) - 1 ≠ 0 := congr_denom_ne_zero k τ
  let τ₁ : ℍ := ModularGroup.S • τ
  let τ₂ : ℍ := ModularGroup.T ^ k • τ₁
  let u₁ : Fin (N + 1) → ℂ := fun j ↦ u j / (τ : ℂ)
  have hu₁ : ∀ j, u₁ j ∉ τ₁.periodPair.lattice := fun j ↦
    mt (div_mem_lattice_S_smul_iff τ (u j)).mp (hu j)
  have hu₂ : ∀ j, u₁ j ∉ τ₂.periodPair.lattice := fun j ↦
    mt (mem_lattice_T_zpow_smul_iff k τ₁ (u₁ j)).mp (hu₁ j)
  have hτ₂_coe : (τ₂ : ℂ) = ((k : ℂ) * (τ : ℂ) - 1) / (τ : ℂ) := by
    dsimp only [τ₂, τ₁]; rw [coe_modular_T_zpow_smul, coe_modular_S_smul]; field_simp [hτ0]; ring
  have hS_τ₂ : ModularGroup.S • τ₂ = sl2_congr_smul k τ := by
    rw [sl2_congr_smul_eq, mul_smul, mul_smul]
  have hu₁_div : (fun j ↦ u₁ j / (τ₂ : ℂ)) = fun j ↦ u j / ((k : ℂ) * (τ : ℂ) - 1) := by
    ext j; dsimp only [u₁]; rw [hτ₂_coe]; field_simp [hτ0, hden]
  have hsum_u₁ : sumVec u₁ = sumVec u / (τ : ℂ) := by simp [u₁, sumVec_def, Finset.sum_div]
  have hS2 := vecMuCompletion_S_smul hN u₁ τ₂ hu₂
  rw [hS_τ₂, hu₁_div] at hS2
  rw [← vecMuCompletion_S_smul hN u τ hu, ← vecMuCompletion_T_zpow hN k u₁ τ₁, ← hS2]
  simp_rw [Matrix.mulVec_smul, smul_smul]; congr 1
  have hI_sq : (-I : ℂ) ^ (N + 1) * (-I : ℂ) ^ (N + 1) = (-1 : ℂ) ^ (N + 1) := by
    rw [← mul_pow, show (-I : ℂ) * (-I : ℂ) = -1 by rw [neg_mul_neg, Complex.I_mul_I]]
  have hN_sq : (N : ℂ) ^ (1 / 2 : ℂ) * (N : ℂ) ^ (1 / 2 : ℂ) = (N : ℂ) := by
    rw [← sq, show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num,
      Complex.cpow_nat_inv_pow _ (by norm_num)]
  have hexp : cexp (π * I * sumVec u ^ 2 / ((N : ℂ) * (τ : ℂ))) *
      cexp (π * I * sumVec u₁ ^ 2 / ((N : ℂ) * (τ₂ : ℂ))) =
      cexp (π * I * (k : ℂ) * sumVec u ^ 2 / ((N : ℂ) * ((k : ℂ) * (τ : ℂ) - 1))) := by
    rw [← Complex.exp_add, hsum_u₁, hτ₂_coe]; congr 1
    set D : ℂ := (k : ℂ) * (τ : ℂ) - 1
    field_simp [hN0, hτ0, hden]; dsimp only [D]; ring
  have hsqrt := cpow_half_neg_I_mul_mul k τ
  change (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) * (-I * (τ₂ : ℂ)) ^ (1 / 2 : ℂ) =
    (-(k : ℂ) * (τ : ℂ) + 1) ^ (1 / 2 : ℂ) at hsqrt
  rw [show ((-1 : ℂ) ^ (N + 1) * cexp (π * I * (k : ℂ) * (N : ℂ) / 4) *
        cexp (π * I * (k : ℂ) * sumVec u ^ 2 / ((N : ℂ) * ((k : ℂ) * (τ : ℂ) - 1))) /
        ((N : ℂ) * (-(k : ℂ) * (τ : ℂ) + 1) ^ (1 / 2 : ℂ))) =
      ((-I) ^ (N + 1) * (-I) ^ (N + 1)) * cexp (π * I * (k : ℂ) * (N : ℂ) / 4) *
        (cexp (π * I * sumVec u ^ 2 / ((N : ℂ) * (τ : ℂ))) *
          cexp (π * I * sumVec u₁ ^ 2 / ((N : ℂ) * (τ₂ : ℂ)))) /
        (((N : ℂ) ^ (1 / 2 : ℂ) * (N : ℂ) ^ (1 / 2 : ℂ)) *
          ((-I * (τ : ℂ)) ^ (1 / 2 : ℂ) * (-I * (τ₂ : ℂ)) ^ (1 / 2 : ℂ))) by
    rw [hI_sq, hN_sq, hexp, hsqrt]]
  simp only [div_eq_mul_inv, mul_inv]; ring

private lemma fourier_sq_mulVec_zero {N : ℕ} (hN : 0 < N) (v : Fin N → ℂ) :
    (fourierMatrix N *ᵥ (fourierMatrix N *ᵥ v)) ⟨0, hN⟩ = (N : ℂ) * v ⟨0, hN⟩ := by
  simp only [Matrix.mulVec, dotProduct, fourierMatrix_apply, zero_mul, Nat.cast_zero, neg_zero,
    zpow_zero, one_mul]
  rw [Finset.sum_comm]
  have hcol (r : Fin N) : ∑ l : Fin N, zetaRoot N ^ (-((l.1 * r.1 : ℕ) : ℤ)) * v r =
      if r = ⟨0, hN⟩ then (N : ℂ) * v ⟨0, hN⟩ else 0 := by
    rw [← Finset.sum_mul]
    by_cases hr : r = ⟨0, hN⟩
    · subst hr; simp
    · simp only [hr, ↓reduceIte]
      have hr_pos : 0 < r.1 := Nat.pos_of_ne_zero fun h ↦ hr (Fin.ext h)
      set ζ : ℂ := zetaRoot N ^ (-(r.1 : ℤ))
      have hterm (l : Fin N) : zetaRoot N ^ (-((l.1 * r.1 : ℕ) : ℤ)) = ζ ^ l.1 := by
        dsimp only [ζ]; rw [← zpow_natCast, ← _root_.zpow_mul]; congr 1; push_cast; ring
      have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
        dsimp only [ζ] at h1; rw [zetaRoot_pow, Complex.exp_eq_one_iff] at h1
        obtain ⟨m, hm⟩ := h1; push_cast at hm
        have hdiv : -(r.1 : ℂ) / (N : ℂ) = (m : ℂ) := mul_left_cancel₀
          (by simp [Real.pi_ne_zero, I_ne_zero] : (2 * π * I : ℂ) ≠ 0) (by linear_combination hm)
        have hint : -(r.1 : ℤ) = m * (N : ℤ) := by
          exact_mod_cast (div_eq_iff (Nat.cast_ne_zero.mpr hN.ne')).mp hdiv
        rcases le_or_gt m (-1) with hm1 | hm0 <;> nlinarith [r.isLt]
      have hζN : ζ ^ N = 1 := by
        dsimp only [ζ]; rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul,
          zpow_natCast, zetaRoot_pow_eq_one, _root_.one_zpow]
      simp_rw [hterm, Fin.sum_univ_eq_sum_range]
      rw [geom_sum_eq hζ_ne N, hζN, sub_self, zero_div, zero_mul]
  simp_rw [hcol, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-! ### 2. Half-Period Quadratic Gauss Sums via Landsberg--Schaar Reciprocity -/

/-- Alternating quadratic Gauss sum via `GaussSum.halfPeriodGaussSum_landsberg_schaar`:
$\sum_{r=0}^{m-1} (-1)^r e^{\pi i r^2 / m} = \sqrt{m}\,e^{-\pi i (m - 1) / 4}$ for $m > 0$. -/
theorem altQuadGaussSum_eq {m : ℕ} (hm : 0 < m) :
    ∑ r ∈ Finset.range m, (-1 : ℂ) ^ r * cexp (π * I * (r : ℂ) ^ 2 / (m : ℂ)) =
      (Real.sqrt m : ℂ) * cexp (-(π * I * ((m : ℂ) - 1) / 4)) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hls := GaussSum.halfPeriodGaussSum_landsberg_schaar one_pos hm (B := (m : ℤ))
    ⟨(m : ℤ), by ring⟩
  have hLHS : GaussSum.halfPeriodGaussSum 1 (m : ℤ) m =
      ∑ r ∈ Finset.range m, (-1 : ℂ) ^ r * cexp (π * I * (r : ℂ) ^ 2 / (m : ℂ)) := by
    rw [GaussSum.halfPeriodGaussSum_def]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show π * I * (((1 : ℤ) * (r : ℤ) ^ 2 + (m : ℤ) * (r : ℤ) : ℤ) : ℂ) / (m : ℂ) =
        π * I * (r : ℂ) + π * I * (r : ℂ) ^ 2 / (m : ℂ) by push_cast; field_simp [hm0]; ring,
      Complex.exp_add, cexp_pi_mul_I_nat]
  rw [Nat.cast_one, hLHS, GaussSum.halfPeriodGaussSum_one_right, mul_one,
    Nat.cast_one, div_one] at hls
  rw [hls, mul_assoc, ← Complex.exp_add]; congr 2; push_cast; field_simp [hm0]; ring

/-- Even-modulus quadratic Gauss sum via `GaussSum.halfPeriodGaussSum_landsberg_schaar`:
$\sum_{r=0}^{2m-1} e^{\pi i r^2 / (2m)} = \sqrt{2m}\,e^{\pi i / 4}$ for $m > 0$. -/
theorem evenQuadGaussSum_eq {m : ℕ} (hm : 0 < m) :
    ∑ r ∈ Finset.range (2 * m), cexp (π * I * (r : ℂ) ^ 2 / (2 * (m : ℂ))) =
      (Real.sqrt (2 * m) : ℂ) * cexp (π * I / 4) := by
  have hls := GaussSum.halfPeriodGaussSum_landsberg_schaar one_pos (Nat.mul_pos two_pos hm)
    (B := 0) ⟨(m : ℤ), by push_cast; ring⟩
  have hLHS : GaussSum.halfPeriodGaussSum 1 0 (2 * m) =
      ∑ r ∈ Finset.range (2 * m), cexp (π * I * (r : ℂ) ^ 2 / (2 * (m : ℂ))) := by
    rw [GaussSum.halfPeriodGaussSum_def]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1; push_cast; ring
  rw [Nat.cast_one, hLHS, GaussSum.halfPeriodGaussSum_one_right, mul_one,
    Nat.cast_one, div_one] at hls
  rw [hls]; simp [Nat.cast_mul]

/-! ### 3. Unified Two-Slice & Weighted Mordell Sum Machinery -/

private noncomputable def congrUpper (N M : ℕ) (hN : 0 < N) (τ : ℍ) : ℍ :=
  ⟨(N : ℂ) * (τ : ℂ) - 1 / (M : ℂ), by
    simpa [Complex.sub_im, Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hN) τ.im_pos⟩

private lemma coe_congrUpper (N M : ℕ) (hN : 0 < N) (τ : ℍ) :
    ((congrUpper N M hN τ : ℍ) : ℂ) = (N : ℂ) * (τ : ℂ) - 1 / (M : ℂ) := by
  rw [congrUpper]

private lemma cpow_half_neg_I_congrUpper {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (τ : ℍ) :
    (-I * ((congrUpper N M hN τ : ℍ) : ℂ)) ^ (1 / 2 : ℂ) =
      (cexp (π * I / 4) / (Real.sqrt M : ℂ)) *
        (-((M : ℂ) * (N : ℂ) * (τ : ℂ)) + 1) ^ (1 / 2 : ℂ) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  let x : ℂ := I / (M : ℂ)
  let y : ℂ := -((M : ℂ) * (N : ℂ) * (τ : ℂ)) + 1
  have hxy : -I * ((congrUpper N M hN τ : ℍ) : ℂ) = x * y := by
    dsimp only [x, y]; rw [coe_congrUpper]; field_simp [hM0]; ring
  have hx_arg : x.arg = π / 2 := by
    rw [show x = (((M : ℝ)⁻¹ : ℝ) : ℂ) * I by dsimp [x]; push_cast; ring,
      Complex.arg_real_mul _ (inv_pos.mpr hM_pos), Complex.arg_I]
  have hy_im : y.im < 0 := by
    have h1 : y.im = -((M : ℝ) * (N : ℝ) * τ.im) := by
      dsimp only [y]; simp [Complex.add_im, Complex.mul_im]
    rw [h1]; nlinarith [mul_pos hM_pos (Nat.cast_pos.mpr hN), τ.im_pos]
  have harg_mem : x.arg + y.arg ∈ Set.Ioc (-π) π :=
    ⟨by linarith [Complex.neg_pi_lt_arg y, Real.pi_pos],
      by linarith [Complex.arg_neg_iff.mpr hy_im, Real.pi_pos]⟩
  have hx_cpow : x ^ (1 / 2 : ℂ) = cexp (π * I / 4) / (Real.sqrt M : ℂ) := by
    rw [show x = (((M : ℝ)⁻¹ : ℝ) : ℂ) * I by dsimp [x]; push_cast; ring,
      TauCeti.ofReal_mul_cpow (inv_pos.mpr hM_pos).le, I_cpow_eq,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (inv_pos.mpr hM_pos).le,
      show ((M : ℝ)⁻¹) ^ (1 / 2 : ℝ) = (Real.sqrt M)⁻¹ by rw [← Real.sqrt_eq_rpow, Real.sqrt_inv],
      Complex.ofReal_inv, show π * I * ((1 / 2 : ℝ) : ℂ) / 2 = π * I / 4 by push_cast; ring]
    ring
  rw [hxy, TauCeti.mul_cpow_of_arg_add_mem harg_mem, hx_cpow]

private lemma mordellIntegral_add_nat_tau (M : ℕ) (z : ℂ) (ω : ℍ) :
    ModularForm.mordellIntegral (z + (M : ℂ) * (ω : ℂ)) ω =
      (-1 : ℂ) ^ M * cexp (2 * π * I * (M : ℂ) * z + π * I * (M : ℂ) ^ 2 * (ω : ℂ)) *
        ModularForm.mordellIntegral z ω +
      2 * ∑ r ∈ Finset.range M, (-1 : ℂ) ^ r *
        cexp (π * I * (2 * (r : ℂ) + 1) * z +
          π * I * (2 * (r : ℂ) + 1) * (4 * (M : ℂ) - 2 * (r : ℂ) - 1) * (ω : ℂ) / 4) := by
  induction M with
  | zero => simp
  | succ M ih =>
    let E := cexp (2 * π * I * (z + (M : ℂ) * (ω : ℂ)) + π * I * (ω : ℂ))
    let F (k r : ℕ) := cexp (π * I * (2 * (r : ℂ) + 1) * z +
      π * I * (2 * (r : ℂ) + 1) * (4 * (k : ℂ) - 2 * (r : ℂ) - 1) * (ω : ℂ) / 4)
    have hstep : ModularForm.mordellIntegral (z + ((M + 1 : ℕ) : ℂ) * (ω : ℂ)) ω =
        -E * ModularForm.mordellIntegral (z + (M : ℂ) * (ω : ℂ)) ω +
          2 * cexp (π * I * (z + (M : ℂ) * (ω : ℂ)) + 3 * π * I * (ω : ℂ) / 4) := by
      have hm := congrArg (E * ·) (h_add_tau (z + (M : ℂ) * (ω : ℂ)) ω)
      rw [mul_add, ← mul_assoc] at hm
      have hE0 : E * cexp (-2 * π * I * (z + (M : ℂ) * (ω : ℂ)) - π * I * (ω : ℂ)) = 1 := by
        dsimp only [E]; rw [← Complex.exp_add]; convert Complex.exp_zero; ring
      have hE1 : E * (2 * cexp (-π * I * (z + (M : ℂ) * (ω : ℂ)) - π * I * (ω : ℂ) / 4)) =
          2 * cexp (π * I * (z + (M : ℂ) * (ω : ℂ)) + 3 * π * I * (ω : ℂ) / 4) := by
        rw [mul_left_comm _ 2 _]; dsimp only [E]; rw [← Complex.exp_add]; congr 2; ring
      rw [hE0, one_mul, hE1, show z + (M : ℂ) * (ω : ℂ) + (ω : ℂ) =
        z + ((M + 1 : ℕ) : ℂ) * (ω : ℂ) by push_cast; ring] at hm
      linear_combination hm
    rw [hstep, ih, mul_add]
    have hmain : -E * ((-1 : ℂ) ^ M *
          cexp (2 * π * I * (M : ℂ) * z + π * I * (M : ℂ) ^ 2 * (ω : ℂ)) *
          ModularForm.mordellIntegral z ω) = (-1 : ℂ) ^ (M + 1) *
        cexp (2 * π * I * ((M + 1 : ℕ) : ℂ) * z + π * I * ((M + 1 : ℕ) : ℂ) ^ 2 * (ω : ℂ)) *
        ModularForm.mordellIntegral z ω := by
      have hexp : E * cexp (2 * π * I * (M : ℂ) * z + π * I * (M : ℂ) ^ 2 * (ω : ℂ)) =
          cexp (2 * π * I * ((M + 1 : ℕ) : ℂ) * z +
            π * I * ((M + 1 : ℕ) : ℂ) ^ 2 * (ω : ℂ)) := by
        dsimp only [E]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [pow_succ (-1 : ℂ) M]
      linear_combination -((-1 : ℂ) ^ M * ModularForm.mordellIntegral z ω) * hexp
    have hshift : -E * (2 * ∑ r ∈ Finset.range M, (-1 : ℂ) ^ r * F M r) =
        2 * ∑ r ∈ Finset.range M, (-1 : ℂ) ^ (r + 1) * F (M + 1) (r + 1) := by
      rw [mul_left_comm _ 2 _, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hexp : E * F M r = F (M + 1) (r + 1) := by
        dsimp only [E, F]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [pow_succ (-1 : ℂ) r]; linear_combination -((-1 : ℂ) ^ r) * hexp
    have hr0 : 2 * cexp (π * I * (z + (M : ℂ) * (ω : ℂ)) + 3 * π * I * (ω : ℂ) / 4) =
        2 * ((-1 : ℂ) ^ 0 * F (M + 1) 0) := by
      dsimp only [F]; congr 1; simp only [pow_zero, one_mul, Nat.cast_zero]
      congr 1; push_cast; ring
    change _ = _ + 2 * ∑ r ∈ Finset.range (M + 1), (-1 : ℂ) ^ r * F (M + 1) r
    rw [Finset.sum_range_succ', hmain, hshift, hr0]; ring

private noncomputable def weightedMordellSum (N M : ℕ) (hN : 0 < N) (τ : ℍ) (ε : ℕ → ℂ)
    (w : ℂ) : ℂ :=
  ∑ j ∈ Finset.Icc 1 M, ε j * cexp (π * I * (2 * (j : ℂ) - 1) ^ 2 / (4 * (M : ℂ))) *
    ModularForm.mordellIntegral (w + (2 * (j : ℂ) - 1) / (2 * (M : ℂ)) - 1 / 2)
      (congrUpper N M hN τ)

private lemma differentiable_weightedMordellSum (N M : ℕ) (hN : 0 < N) (τ : ℍ) (ε : ℕ → ℂ) :
    Differentiable ℂ (weightedMordellSum N M hN τ ε) := by
  unfold weightedMordellSum
  exact Differentiable.fun_sum fun j _ ↦ (differentiable_const _).mul
    ((ModularForm.differentiable_mordellIntegral _).comp
      ((differentiable_id.add_const _).sub_const _))

private lemma weightedMordellSum_add_one {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (τ : ℍ)
    (ε : ℕ → ℂ) (w : ℂ) :
    weightedMordellSum N M hN τ ε (w + 1) + weightedMordellSum N M hN τ ε w =
      (2 * (Real.sqrt M : ℂ) * cexp (-π * I / 4) /
          (-((M : ℂ) * (N : ℂ) * (τ : ℂ)) + 1) ^ (1 / 2 : ℂ)) *
        ∑ j ∈ Finset.Icc 1 M, ε j *
          cexp (π * I * (2 * (j : ℂ) - 1) ^ 2 / (4 * (M : ℂ)) +
            π * I * (M : ℂ) / ((M : ℂ) * (N : ℂ) * (τ : ℂ) - 1) *
              (w + (2 * (j : ℂ) - 1) / (2 * (M : ℂ))) ^ 2) := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hD : (M : ℂ) * (N : ℂ) * (τ : ℂ) - 1 ≠ 0 := by
    simpa [Int.cast_mul, Int.cast_natCast] using congr_denom_ne_zero ((M : ℤ) * (N : ℤ)) τ
  have hsqrt_ne : (Real.sqrt M : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hM))
  have hcpow_inv :
      2 / (-I * ((congrUpper N M hN τ : ℍ) : ℂ)) ^ (1 / 2 : ℂ) =
        2 * (Real.sqrt M : ℂ) * cexp (-π * I / 4) /
          (-((M : ℂ) * (N : ℂ) * (τ : ℂ)) + 1) ^ (1 / 2 : ℂ) := by
    rw [cpow_half_neg_I_congrUpper hN hM τ,
      show cexp (-π * I / 4) = (cexp (π * I / 4))⁻¹ by rw [← Complex.exp_neg]; ring_nf]
    field_simp [Complex.exp_ne_zero _, hsqrt_ne]
  simp only [weightedMordellSum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set zj : ℂ := w + (2 * (j : ℂ) - 1) / (2 * (M : ℂ)) - 1 / 2
  have hz1 : w + 1 + (2 * (j : ℂ) - 1) / (2 * (M : ℂ)) - 1 / 2 = zj + 1 := by dsimp [zj]; ring
  have hz_half : zj + 1 / 2 = w + (2 * (j : ℂ) - 1) / (2 * (M : ℂ)) := by dsimp [zj]; ring
  have hexp :
      cexp (π * I * (2 * (j : ℂ) - 1) ^ 2 / (4 * (M : ℂ))) *
          cexp (π * I / ((congrUpper N M hN τ : ℍ) : ℂ) * (zj + 1 / 2) ^ 2) =
        cexp (π * I * (2 * (j : ℂ) - 1) ^ 2 / (4 * (M : ℂ)) +
          π * I * (M : ℂ) / ((M : ℂ) * (N : ℂ) * (τ : ℂ) - 1) *
            (w + (2 * (j : ℂ) - 1) / (2 * (M : ℂ))) ^ 2) := by
    rw [← Complex.exp_add, hz_half, coe_congrUpper]; congr 1; field_simp [hM0, hD]
  rw [hz1, ← mul_add, add_comm (ModularForm.mordellIntegral (zj + 1) _),
    h_add_one zj (congrUpper N M hN τ), hcpow_inv]
  linear_combination (ε j * (2 * (Real.sqrt M : ℂ) * cexp (-π * I / 4) /
    (-((M : ℂ) * (N : ℂ) * (τ : ℂ)) + 1) ^ (1 / 2 : ℂ))) * hexp

private lemma sum_Icc_shift_of_periodic {M : ℕ} (hM : 0 < M) (r : ℕ) {f : ℕ → ℂ}
    (hf : ∀ n : ℕ, f (n + M) = f n) :
    ∑ j ∈ Finset.Icc 1 M, f (j + r) = ∑ s ∈ Finset.range M, f s := by
  have : NeZero M := ⟨hM.ne'⟩
  have hper : ∀ n : ℕ, f (n % M) = f n := fun n ↦ by
    have hq (q a : ℕ) : f (a + M * q) = f a := by
      induction q with
      | zero => simp
      | succ q ih => rw [mul_add, mul_one, ← add_assoc, hf, ih]
    (conv_rhs => rw [← Nat.mod_add_div n M]); exact (hq (n / M) (n % M)).symm
  refine Finset.sum_bij (fun j _ ↦ (j + r) % M)
    (fun j _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hM)) ?_ ?_ (fun j _ ↦ (hper (j + r)).symm)
  · intro j₁ hj₁ j₂ hj₂ hmod
    simp only [Finset.mem_Icc] at hj₁ hj₂
    have hjm : j₁ % M = j₂ % M := (ZMod.natCast_eq_natCast_iff' j₁ j₂ M).mp <| add_right_cancel
      (by rw [← Nat.cast_add, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff']; exact hmod)
    rcases lt_or_eq_of_le hj₁.2 with h₁ | rfl <;> rcases lt_or_eq_of_le hj₂.2 with h₂ | rfl
    · rwa [Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at hjm
    · rw [Nat.mod_eq_of_lt h₁, Nat.mod_self] at hjm; omega
    · rw [Nat.mod_self, Nat.mod_eq_of_lt h₂] at hjm; omega
    · rfl
  · intro b hb; rw [Finset.mem_range] at hb
    let c : ℕ := (M + b - r % M) % M
    let j : ℕ := if c = 0 then M else c
    have hj_mem : j ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr <| by
      dsimp only [j]; split_ifs with hc0
      · exact ⟨hM, le_rfl⟩
      · exact ⟨Nat.pos_of_ne_zero hc0, (Nat.mod_lt _ hM).le⟩
    refine ⟨j, hj_mem, ?_⟩
    have hjc : (j : ZMod M) = (c : ZMod M) := by dsimp only [j]; split_ifs with hc0 <;> simp [hc0]
    have hcb : ((j + r : ℕ) : ZMod M) = (b : ZMod M) := by
      rw [Nat.cast_add, hjc, ZMod.natCast_mod,
        Nat.cast_sub (le_trans (Nat.mod_lt _ hM).le (Nat.le_add_right M b)),
        Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_mod, sub_add_cancel]
    rw [← ZMod.val_natCast_of_lt hb, ← hcb, ZMod.val_natCast]

private lemma weightedMordellSum_add_period_aux {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (τ : ℍ)
    (ε : ℕ → ℂ) (G : ℕ → ℂ)
    (hG : ∀ r ∈ Finset.range M,
      ∑ j ∈ Finset.Icc 1 M, ε j * cexp (π * I * ((j + r : ℕ) : ℂ) ^ 2 / (M : ℂ)) = G r)
    (w : ℂ) :
    weightedMordellSum N M hN τ ε (w + (M : ℂ) * (N : ℂ) * (τ : ℂ) - 1) +
        (-1 : ℂ) ^ M * cexp (2 * π * I * (M : ℂ) * w + π * I * (M : ℂ) ^ 2 * (N : ℂ) * (τ : ℂ)) *
          weightedMordellSum N M hN τ ε w =
      2 * I * ∑ r ∈ Finset.range M, G r *
        cexp (π * I * (2 * (r : ℂ) + 1) * w +
          π * I * (N : ℂ) * (2 * (r : ℂ) + 1) *
            (4 * (M : ℂ) - 2 * (r : ℂ) - 1) * (τ : ℂ) / 4) := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  let ω : ℍ := congrUpper N M hN τ
  let A : ℂ := (-1 : ℂ) ^ M * cexp (2 * π * I * (M : ℂ) * w +
    π * I * (M : ℂ) ^ 2 * (N : ℂ) * (τ : ℂ))
  let zj (j : ℕ) : ℂ := w + (2 * (j : ℂ) - 1) / (2 * (M : ℂ)) - 1 / 2
  let E₀ (j : ℕ) : ℂ := cexp (π * I * (2 * (j : ℂ) - 1) ^ 2 / (4 * (M : ℂ)))
  let B (j r : ℕ) : ℂ := cexp (π * I * (2 * (r : ℂ) + 1) * zj j +
    π * I * (2 * (r : ℂ) + 1) * (4 * (M : ℂ) - 2 * (r : ℂ) - 1) * (ω : ℂ) / 4)
  let C (r : ℕ) : ℂ := cexp (π * I * (2 * (r : ℂ) + 1) * w +
    π * I * (N : ℂ) * (2 * (r : ℂ) + 1) * (4 * (M : ℂ) - 2 * (r : ℂ) - 1) * (τ : ℂ) / 4)
  have harg (j : ℕ) :
      (w + (M : ℂ) * (N : ℂ) * (τ : ℂ) - 1) + (2 * (j : ℂ) - 1) / (2 * (M : ℂ)) - 1 / 2 =
        zj j + (M : ℂ) * (ω : ℂ) := by
    dsimp only [ω, zj]; rw [coe_congrUpper]; field_simp [hM0]; ring
  have hmain_coeff (j : ℕ) :
      (-1 : ℂ) ^ M * cexp (2 * π * I * (M : ℂ) * zj j + π * I * (M : ℂ) ^ 2 * (ω : ℂ)) = -A := by
    have hexp : cexp (2 * π * I * (M : ℂ) * zj j + π * I * (M : ℂ) ^ 2 * (ω : ℂ)) =
        cexp (π * I * (((2 * j : ℤ) - 1 - 2 * (M : ℤ) : ℤ) : ℂ)) *
          cexp (2 * π * I * (M : ℂ) * w + π * I * (M : ℂ) ^ 2 * (N : ℂ) * (τ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; dsimp only [ω, zj]; rw [coe_congrUpper]
      push_cast; field_simp [hM0]; ring
    have hsign : cexp (π * I * (((2 * j : ℤ) - 1 - 2 * (M : ℤ) : ℤ) : ℂ)) = -1 := by
      rw [cexp_pi_mul_I_int, show (2 * (j : ℤ) - 1 - 2 * (M : ℤ)) =
          2 * ((j : ℤ) - (M : ℤ) - 1) + 1 by ring, zpow_add₀ (by norm_num),
        _root_.zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, _root_.one_zpow,
        one_mul, zpow_one]
    dsimp only [A]; rw [hexp, hsign]; ring
  simp only [weightedMordellSum, show congrUpper N M hN τ = ω from rfl, harg,
    mordellIntegral_add_nat_tau, hmain_coeff]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hcomb (j : ℕ) :
      ε j * E₀ j * (-A * ModularForm.mordellIntegral (zj j) ω +
          2 * ∑ r ∈ Finset.range M, (-1 : ℂ) ^ r * B j r) +
        A * (ε j * E₀ j * ModularForm.mordellIntegral (zj j) ω) =
      2 * ∑ r ∈ Finset.range M, ε j * (-1 : ℂ) ^ r * (E₀ j * B j r) := by
    set mj := ModularForm.mordellIntegral (zj j) ω
    rw [mul_add, ← mul_assoc (ε j * E₀ j) (-A) mj, mul_neg, neg_mul, mul_comm (ε j * E₀ j) A,
      mul_assoc A (ε j * E₀ j) mj, neg_add_cancel_comm, mul_left_comm (ε j * E₀ j) 2,
      Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun r _ ↦ by ring
  change ∑ j ∈ Finset.Icc 1 M, (ε j * E₀ j * (-A * ModularForm.mordellIntegral (zj j) ω +
      2 * ∑ r ∈ Finset.range M, (-1 : ℂ) ^ r * B j r) +
    A * (ε j * E₀ j * ModularForm.mordellIntegral (zj j) ω)) =
      2 * I * ∑ r ∈ Finset.range M, G r * C r
  simp_rw [hcomb, ← Finset.mul_sum]
  rw [Finset.sum_comm, mul_assoc (2 : ℂ) I]; congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hI_sgn : (-1 : ℂ) ^ r * cexp (π * I * (-(2 * (r : ℂ) + 1) / 2 - (2 * (r : ℂ) + 1))) =
      I := by
    rw [show π * I * (-(2 * (r : ℂ) + 1) / 2 - (2 * (r : ℂ) + 1)) =
        (-(2 * π * I) + π * I / 2) + -(π * I * ((3 * r : ℕ) : ℂ)) by push_cast; ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one,
      one_mul, ← I_eq_cexp_pi_div_two, ← neg_one_pow_eq_cexp_neg,
      show 3 * r = 2 * r + r by ring, pow_add, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num,
      one_pow, one_mul, mul_left_comm, ← pow_add, ← two_mul, pow_mul]; norm_num
  have hterm (j : ℕ) : ε j * (-1 : ℂ) ^ r * (E₀ j * B j r) =
      (I * C r) * (ε j * cexp (π * I * ((j + r : ℕ) : ℂ) ^ 2 / (M : ℂ))) := by
    have hexp : E₀ j * B j r =
        cexp (π * I * (-(2 * (r : ℂ) + 1) / 2 - (2 * (r : ℂ) + 1))) * C r *
          cexp (π * I * ((j + r : ℕ) : ℂ) ^ 2 / (M : ℂ)) := by
      dsimp only [E₀, B, C, zj]; simp_rw [← Complex.exp_add]; congr 1; dsimp only [ω]
      rw [coe_congrUpper]; push_cast; field_simp [hM0]; ring
    rw [hexp]
    linear_combination (ε j * C r * cexp (π * I * ((j + r : ℕ) : ℂ) ^ 2 / (M : ℂ))) * hI_sgn
  simp_rw [hterm, ← Finset.mul_sum, hG r hr]; ring

private lemma Icc_range_shift_sum {M : ℕ} (g : ℕ → ℂ) :
    ∑ r ∈ Finset.range M, g (r + 1) = ∑ j ∈ Finset.Icc 1 M, g j :=
  Finset.sum_bij (fun r _ ↦ r + 1)
    (fun _ hr ↦ Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hr⟩)
    (fun _ _ _ _ h ↦ by omega) (fun b hb ↦ ⟨b - 1, Finset.mem_range.mpr (by
      have := Finset.mem_Icc.mp hb; omega), by have := Finset.mem_Icc.mp hb; omega⟩)
    fun _ _ ↦ rfl

private noncomputable def tildePhiVec {N K : ℕ} (α : ℂ) (u : Fin (N + 1) → ℂ) (τ : ℍ) : ℂ :=
  let D := (K : ℂ) * (N : ℂ) * (τ : ℂ) - 1
  (α * cexp (π * I * (K : ℂ) * sumVec u ^ 2 / D) / (-D) ^ (1 / 2 : ℂ)) *
    multiMu (fun j ↦ u j / D) (sl2_congr_smul ((K : ℤ) * (N : ℤ)) τ) -
    multiMu u τ

private noncomputable def tildePhiSlice (N : ℕ) {K : ℕ} (α w : ℂ) (τ : ℍ) : ℂ :=
  @ite _ (w - (N : ℂ) * ((τ : ℂ) / 3) ∉ τ.periodPair.lattice) (Classical.propDecidable _)
    (tildePhiVec (N := N) (K := K) α (sliceVec (N := N) w ((τ : ℂ) / 3)) τ)
    (tildePhiVec (N := N) (K := K) α (sliceVec (N := N) w ((τ : ℂ) / 3 + 1 / (2 * (N : ℂ)))) τ)

private lemma tildePhiVec_eq_tildePhiSlice {N K : ℕ} (hN : 0 < N) (α : ℂ) (τ : ℍ)
    {rDiff : ℂ → ℂ}
    (hr : ∀ u : Fin (N + 1) → ℂ, (∀ j, u j ∉ τ.periodPair.lattice) →
      tildePhiVec (K := K) α u τ = rDiff (sumVec u))
    (u : Fin (N + 1) → ℂ) (hu : ∀ j : Fin (N + 1), u j ∉ τ.periodPair.lattice) :
    tildePhiVec (K := K) α u τ = tildePhiSlice N (K := K) α (sumVec u) τ := by
  let z₁ : ℂ := (τ : ℂ) / 3
  let z₂ : ℂ := (τ : ℂ) / 3 + 1 / (2 * (N : ℂ))
  have hdisj : sumVec u - (N : ℂ) * z₁ ∉ τ.periodPair.lattice ∨
      sumVec u - (N : ℂ) * z₂ ∉ τ.periodPair.lattice := by
    by_contra h; rw [not_or, not_not, not_not] at h
    have h12 : (sumVec u - (N : ℂ) * z₁) - (sumVec u - (N : ℂ) * z₂) = (1 / 2 : ℂ) := by
      dsimp only [z₁, z₂]; field_simp [Nat.cast_ne_zero.mpr hN.ne']; ring
    exact notMem_lattice_one_div_two τ (h12 ▸ τ.periodPair.lattice.sub_mem h.1 h.2)
  by_cases h1 : sumVec u - (N : ℂ) * z₁ ∉ τ.periodPair.lattice
  · rw [tildePhiSlice, ite_eq_left_of_eq_true _ _ (eq_true h1), hr u hu,
      hr _ (sliceVec_notMem_lattice h1 (third_tau_notMem_lattice τ)), sumVec_sliceVec]
  · have h2 : sumVec u - (N : ℂ) * z₂ ∉ τ.periodPair.lattice := hdisj.resolve_left h1
    rw [tildePhiSlice, ite_eq_right_of_eq_false _ _ (eq_false h1), hr u hu,
      hr _ (sliceVec_notMem_lattice h2 (third_tau_shift_notMem_lattice τ)), sumVec_sliceVec]

private lemma differentiable_tildePhiSlice {N K : ℕ} (hN : 0 < N) (α : ℂ) (τ : ℍ)
    {rDiff : ℂ → ℂ}
    (hr : ∀ u : Fin (N + 1) → ℂ, (∀ j, u j ∉ τ.periodPair.lattice) →
      tildePhiVec (K := K) α u τ = rDiff (sumVec u)) :
    Differentiable ℂ (fun w ↦ tildePhiSlice N (K := K) α w τ) := by
  let z₁ : ℂ := (τ : ℂ) / 3
  let z₂ : ℂ := (τ : ℂ) / 3 + 1 / (2 * (N : ℂ))
  let D : ℂ := (K : ℂ) * (N : ℂ) * (τ : ℂ) - 1
  let τ' : ℍ := sl2_congr_smul ((K : ℤ) * (N : ℤ)) τ
  have hD_cast : (((K : ℤ) * (N : ℤ) : ℤ) : ℂ) * (τ : ℂ) - 1 = D := by push_cast; ring
  have hslice_diff (z₀ w₀ : ℂ) (hw₀ : w₀ - (N : ℂ) * z₀ ∉ τ.periodPair.lattice) :
      DifferentiableAt ℂ
        (fun w ↦ tildePhiVec (N := N) (K := K) α (sliceVec (N := N) w z₀) τ) w₀ := by
    have hslice_eq (w : ℂ) : sliceVec (N := N) w z₀ =
        Function.update (fun _ ↦ z₀) 0 (w - (N : ℂ) * z₀) := by
      ext j; by_cases hj : j = 0 <;> simp [sliceVec_apply, hj]
    have hslice_div (w : ℂ) : (fun j ↦ sliceVec (N := N) w z₀ j / D) =
        Function.update (fun _ ↦ z₀ / D) 0 ((w - (N : ℂ) * z₀) / D) := by
      ext j; by_cases hj : j = 0 <;> simp [sliceVec_apply, hj]
    have h1 : DifferentiableAt ℂ (fun w ↦ multiMu (sliceVec (N := N) w z₀) τ) w₀ := by
      simp_rw [hslice_eq]
      exact (differentiableAt_multiMu_update _ τ hw₀).comp w₀ ((differentiable_id.sub_const _) w₀)
    have h2 : DifferentiableAt ℂ
        (fun w ↦ multiMu (fun j ↦ sliceVec (N := N) w z₀ j / D) τ') w₀ := by
      simp_rw [hslice_div]
      have hw₀' : (w₀ - (N : ℂ) * z₀) / D ∉ τ'.periodPair.lattice := by
        rw [← hD_cast]; exact mt (div_congr_mem_lattice_iff ((K : ℤ) * (N : ℤ)) τ _).mp hw₀
      exact (differentiableAt_multiMu_update _ τ' hw₀').comp w₀
        (((differentiable_id.sub_const _).div_const _) w₀)
    have hpre : DifferentiableAt ℂ (fun w ↦ α *
        cexp (π * I * (K : ℂ) * sumVec (sliceVec (N := N) w z₀) ^ 2 / D) / (-D) ^ (1 / 2 : ℂ))
        w₀ := by simp_rw [sumVec_sliceVec]; fun_prop
    simp only [tildePhiVec]; exact (hpre.mul h2).sub h1
  intro w₀
  have hnhds_mem (z₀ : ℂ) (hw : w₀ - (N : ℂ) * z₀ ∉ τ.periodPair.lattice) :
      {w : ℂ | w - (N : ℂ) * z₀ ∉ τ.periodPair.lattice} ∈ 𝓝 w₀ :=
    ((τ.periodPair.isClosed_lattice.isOpen_compl).preimage
      (continuous_id.sub continuous_const)).mem_nhds hw
  by_cases h1 : w₀ - (N : ℂ) * z₁ ∉ τ.periodPair.lattice
  · refine (hslice_diff z₁ w₀ h1).congr_of_eventuallyEq ?_
    filter_upwards [hnhds_mem z₁ h1] with w hw; simp [tildePhiSlice, z₁, hw]
  · have h2 : w₀ - (N : ℂ) * z₂ ∉ τ.periodPair.lattice := fun hmem ↦ h1 <| by
      have hdiff : (w₀ - (N : ℂ) * z₁) - (w₀ - (N : ℂ) * z₂) = (1 / 2 : ℂ) := by
        dsimp only [z₁, z₂]; field_simp [Nat.cast_ne_zero.mpr hN.ne']; ring
      rw [not_not] at h1
      exact False.elim (notMem_lattice_one_div_two τ
        (hdiff ▸ τ.periodPair.lattice.sub_mem h1 hmem))
    refine (hslice_diff z₂ w₀ h2).congr_of_eventuallyEq ?_
    filter_upwards [hnhds_mem z₂ h2] with w hw
    have htrans := tildePhiVec_eq_tildePhiSlice (K := K) hN α τ hr (sliceVec w z₂)
      (sliceVec_notMem_lattice hw (third_tau_shift_notMem_lattice τ))
    rw [sumVec_sliceVec] at htrans; exact htrans.symm

private lemma tildePhiVec_add_one {N K : ℕ} (hK : 0 < K)
    (hKN_even : 2 ∣ K * (N + 1)) (α : ℂ) (τ : ℍ) (u : Fin (N + 1) → ℂ)
    (hu : ∀ j : Fin (N + 1), u j ∉ τ.periodPair.lattice) :
    tildePhiVec (K := K) α (Function.update u 0 (u 0 + 1)) τ +
        tildePhiVec (K := K) α u τ =
      (α / (-((K : ℂ) * (N : ℂ) * (τ : ℂ) - 1)) ^ (1 / 2 : ℂ)) *
        ∑ k ∈ Finset.Icc 1 K,
          cexp (π * I * ((2 * (k : ℂ) - 1) * (N : ℂ) / 2)) *
            cexp (π * I * (2 * (k : ℂ) - 1) ^ 2 / (4 * (K : ℂ)) +
              π * I * (K : ℂ) / ((K : ℂ) * (N : ℂ) * (τ : ℂ) - 1) *
                (sumVec u + (2 * (k : ℂ) - 1) / (2 * (K : ℂ))) ^ 2) := by
  let D : ℂ := (K : ℂ) * (N : ℂ) * (τ : ℂ) - 1
  let τ' : ℍ := sl2_congr_smul ((K : ℤ) * (N : ℤ)) τ
  let v : Fin (N + 1) → ℂ := fun j ↦ u j / D
  let u' : Fin (N + 1) → ℂ := Function.update u 0 (u 0 + 1)
  let v₁ : Fin (N + 1) → ℂ := Function.update v 0 (v 0 - (K : ℂ) * (N : ℂ) * (τ' : ℂ))
  have hK0 : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hD : D ≠ 0 := by simpa [D] using congr_denom_ne_zero ((K : ℤ) * (N : ℤ)) τ
  have hD_cast : (((K : ℤ) * (N : ℤ) : ℤ) : ℂ) * (τ : ℂ) - 1 = D := by push_cast; ring
  have hv_notMem (j : Fin (N + 1)) : v j ∉ τ'.periodPair.lattice := by
    dsimp only [v, τ']; rw [← hD_cast]; exact mt (div_congr_mem_lattice_iff _ τ _).mp (hu j)
  have hτ'_KN : (K : ℂ) * (N : ℂ) * (τ' : ℂ) = -1 - 1 / D := by
    dsimp only [τ', D] at hD ⊢; rw [coe_sl2_congr_smul]; push_cast; field_simp [hD]; ring
  have hv'_upd : Function.update (fun j ↦ u' j / D) 0 (u' 0 / D + 1) = v₁ := by
    ext j; dsimp only [v₁, v, u']; by_cases hj : j = 0
    · subst hj; simp only [Function.update_self]; rw [add_div]; linear_combination hτ'_KN
    · simp only [Function.update_of_ne hj]
  have hmu_u' : multiMu u' τ = -multiMu u τ := multiMu_add_one u τ
  have hmu_v' : multiMu (fun j ↦ u' j / D) τ' = -multiMu v₁ τ' := by
    have h := multiMu_add_one (fun j ↦ u' j / D) τ'; rw [hv'_upd] at h; linear_combination h
  have hsub := multiMu_sub_nat_tau K v τ' (hv_notMem 0) (fun j ↦ hv_notMem (Fin.succ j))
  have hsum_v : sumVec v = sumVec u / D := by simp [v, sumVec_def, Finset.sum_div]
  have hmain_cancel :
      cexp (π * I * (K : ℂ) * (sumVec u + 1) ^ 2 / D) *
          (-((-1 : ℂ) ^ (K * N) * cexp (-2 * π * I * (K : ℂ) * sumVec v) *
            cexp (π * I * (K : ℂ) ^ 2 * (N : ℂ) * (τ' : ℂ)))) +
        cexp (π * I * (K : ℂ) * sumVec u ^ 2 / D) = 0 := by
    obtain ⟨t, ht⟩ := hKN_even
    have hpar : (-1 : ℂ) ^ (K * N) * (-1 : ℂ) ^ K = 1 := by
      rw [← pow_add, show K * N + K = K * (N + 1) by ring, ht, pow_mul]; norm_num
    have hexp : cexp (π * I * (K : ℂ) * (sumVec u + 1) ^ 2 / D) *
        cexp (-2 * π * I * (K : ℂ) * sumVec v) *
        cexp (π * I * (K : ℂ) ^ 2 * (N : ℂ) * (τ' : ℂ)) =
        cexp (π * I * (K : ℂ) * sumVec u ^ 2 / D) * (-1 : ℂ) ^ K := by
      rw [neg_one_pow_eq_cexp_neg K, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; rw [hsum_v, show π * I * (K : ℂ) ^ 2 * (N : ℂ) * (τ' : ℂ) =
          π * I * (K : ℂ) * ((K : ℂ) * (N : ℂ) * (τ' : ℂ)) by ring, hτ'_KN]
      field_simp [hD]; ring
    linear_combination -((-1 : ℂ) ^ (K * N)) * hexp -
      cexp (π * I * (K : ℂ) * sumVec u ^ 2 / D) * hpar
  simp only [tildePhiVec, show Function.update u 0 (u 0 + 1) = u' from rfl,
    show sumVec u' = sumVec u + 1 from sumVec_update_add u 0 1]
  rw [hmu_u', hmu_v', show v₁ = Function.update v 0 (v 0 - (K : ℂ) * (N : ℂ) * (τ' : ℂ)) from rfl,
    hsub]
  set E₁ := cexp (π * I * (K : ℂ) * (sumVec u + 1) ^ 2 / D)
  let T₁ (j : ℕ) : ℂ := cexp (-π * I * (2 * (j : ℂ) - 1) * (sumVec v + (N : ℂ) / 2)) *
    cexp (π * I * (N : ℂ) * (2 * (j : ℂ) - 1) * (4 * (K : ℂ) - 2 * (j : ℂ) + 1) * (τ' : ℂ) / 4)
  have hsum_eq : (α * E₁ / (-D) ^ (1 / 2 : ℂ)) * ∑ j ∈ Finset.Icc 1 K, T₁ j =
      (α / (-D) ^ (1 / 2 : ℂ)) * ∑ j ∈ Finset.Icc 1 K, E₁ * T₁ j := by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  trans (α / (-D) ^ (1 / 2 : ℂ)) * ∑ j ∈ Finset.Icc 1 K, E₁ * T₁ j
  · dsimp only [T₁]; rw [← hsum_eq]
    linear_combination (α * multiMu v τ' / (-D) ^ (1 / 2 : ℂ)) * hmain_cancel
  congr 1; refine Finset.sum_bij (fun j _ ↦ K + 1 - j)
    (fun j hj ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega))
    (fun _ ha _ hb h ↦ by
      have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
    (fun k hk ↦ ⟨K + 1 - k, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hk; omega),
      by have := Finset.mem_Icc.mp hk; omega⟩)
    fun j hj ↦ ?_
  have ⟨_, hjK⟩ := Finset.mem_Icc.mp hj
  have hcast : ((K + 1 - j : ℕ) : ℂ) = (K : ℂ) + 1 - (j : ℂ) := by
    rw [Nat.cast_sub (by omega : j ≤ K + 1), Nat.cast_add, Nat.cast_one]
  obtain ⟨t, ht⟩ := hKN_even
  have hKN_even_exp : cexp (-(π * I * ((K * (N + 1) : ℕ) : ℂ))) = 1 := by
    rw [← neg_one_pow_eq_cexp_neg, ht, pow_mul]; norm_num
  dsimp only [E₁, T₁]; rw [← Complex.exp_add, ← Complex.exp_add, ← add_assoc]
  have harg : (π * I * (K : ℂ) * (sumVec u + 1) ^ 2 / D +
      -π * I * (2 * (j : ℂ) - 1) * (sumVec v + (N : ℂ) / 2) +
      π * I * (N : ℂ) * (2 * (j : ℂ) - 1) * (4 * (K : ℂ) - 2 * (j : ℂ) + 1) * (τ' : ℂ) / 4) =
      -(π * I * ((K * (N + 1) : ℕ) : ℂ)) +
        (π * I * ((2 * ((K + 1 - j : ℕ) : ℂ) - 1) * (N : ℂ) / 2) +
          (π * I * (2 * ((K + 1 - j : ℕ) : ℂ) - 1) ^ 2 / (4 * (K : ℂ)) +
            π * I * (K : ℂ) / D *
              (sumVec u + (2 * ((K + 1 - j : ℕ) : ℂ) - 1) / (2 * (K : ℂ))) ^ 2)) := by
    rw [hcast, hsum_v,
      show π * I * (N : ℂ) * (2 * (j : ℂ) - 1) * (4 * (K : ℂ) - 2 * (j : ℂ) + 1) * (τ' : ℂ) / 4 =
        π * I * ((2 * (j : ℂ) - 1) * (4 * (K : ℂ) - 2 * (j : ℂ) + 1) / (4 * (K : ℂ))) *
          ((K : ℂ) * (N : ℂ) * (τ' : ℂ)) by field_simp [hK0], hτ'_KN]
    push_cast; field_simp [hK0, hD]; ring
  rw [harg, Complex.exp_add, Complex.exp_add, hKN_even_exp, one_mul]

private lemma tildePhiVec_add_period {N K : ℕ} (hKN_even : 2 ∣ K * (N + 1))
    (α : ℂ) (τ : ℍ) (u : Fin (N + 1) → ℂ)
    (hu : ∀ j : Fin (N + 1), u j ∉ τ.periodPair.lattice) :
    tildePhiVec (K := K) α (Function.update u 0 (u 0 + ((K : ℂ) * (N : ℂ) * (τ : ℂ) - 1))) τ +
        (-1 : ℂ) ^ K * cexp (2 * π * I * (K : ℂ) * sumVec u +
          π * I * (K : ℂ) ^ 2 * (N : ℂ) * (τ : ℂ)) * tildePhiVec (K := K) α u τ =
      ∑ j ∈ Finset.Icc 1 K,
        cexp (π * I * (2 * (j : ℂ) - 1) * (sumVec u + (N : ℂ) / 2)) *
          cexp (π * I * (N : ℂ) * (2 * (j : ℂ) - 1) *
            (4 * (K : ℂ) - 2 * (j : ℂ) + 1) * (τ : ℂ) / 4) := by
  let D : ℂ := (K : ℂ) * (N : ℂ) * (τ : ℂ) - 1
  let u'' : Fin (N + 1) → ℂ := Function.update u 0 (u 0 + D)
  let u₁ : Fin (N + 1) → ℂ := Function.update u 0 (u 0 + (K : ℂ) * (N : ℂ) * (τ : ℂ))
  have hD : D ≠ 0 := by simpa [D] using congr_denom_ne_zero ((K : ℤ) * (N : ℤ)) τ
  have hu₁_upd : Function.update u'' 0 (u'' 0 + 1) = u₁ := by
    ext j; dsimp only [u'', u₁, D]; by_cases hj : j = 0 <;> simp [hj]; ring
  have hv''_upd : (fun j ↦ u'' j / D) =
      Function.update (fun j ↦ u j / D) 0 (u 0 / D + 1) := by
    ext j; dsimp only [u'']; by_cases hj : j = 0 <;> simp [hj, add_div, div_self hD]
  have hmu_u'' : multiMu u'' τ = -multiMu u₁ τ := by rw [← hu₁_upd, multiMu_add_one, neg_neg]
  have hmu_v'' : multiMu (fun j ↦ u'' j / D) (sl2_congr_smul ((K : ℤ) * (N : ℤ)) τ) =
      -multiMu (fun j ↦ u j / D) (sl2_congr_smul ((K : ℤ) * (N : ℤ)) τ) := by
    rw [hv''_upd, multiMu_add_one]
  have hadd := multiMu_add_nat_tau K u τ (hu 0) (fun j ↦ hu (Fin.succ j))
  have hpar : (-1 : ℂ) ^ (K * N) = (-1 : ℂ) ^ K := by
    obtain ⟨t, ht⟩ := hKN_even
    have h1 : (-1 : ℂ) ^ (K * N) * (-1 : ℂ) ^ K = 1 := by
      rw [← pow_add, show K * N + K = K * (N + 1) by ring, ht, pow_mul]; norm_num
    have hK2 : (-1 : ℂ) ^ K * (-1 : ℂ) ^ K = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-1 : ℂ) ^ K * h1 - (-1 : ℂ) ^ (K * N) * hK2
  have hexp_pre :
      cexp (π * I * (K : ℂ) * (sumVec u + D) ^ 2 / D) =
        (-1 : ℂ) ^ K * cexp (2 * π * I * (K : ℂ) * sumVec u +
            π * I * (K : ℂ) ^ 2 * (N : ℂ) * (τ : ℂ)) *
          cexp (π * I * (K : ℂ) * sumVec u ^ 2 / D) := by
    rw [neg_one_pow_eq_cexp_neg K, ← Complex.exp_add, ← Complex.exp_add]; congr 1
    rw [show π * I * (K : ℂ) ^ 2 * (N : ℂ) * (τ : ℂ) =
        π * I * (K : ℂ) * ((K : ℂ) * (N : ℂ) * (τ : ℂ)) by ring,
      show (K : ℂ) * (N : ℂ) * (τ : ℂ) = D + 1 by dsimp [D]; ring]; field_simp [hD]; ring
  simp only [tildePhiVec, show Function.update u 0 (u 0 + ((K : ℂ) * (N : ℂ) * (τ : ℂ) - 1)) =
    u'' from rfl, show sumVec u'' = sumVec u + D from sumVec_update_add u 0 D]
  rw [show (K : ℂ) * (N : ℂ) * (τ : ℂ) - 1 = D from rfl, hmu_v'', hmu_u'',
    show u₁ = Function.update u 0 (u 0 + (K : ℂ) * (N : ℂ) * (τ : ℂ)) from rfl, hadd, hpar,
    hexp_pre, Complex.exp_add]; ring

private lemma tildePhiSlice_add_one {N K : ℕ} (hN : 0 < N) (hK : 0 < K)
    (hKN_even : 2 ∣ K * (N + 1)) (α : ℂ) (τ : ℍ)
    {rDiff : ℂ → ℂ}
    (hr : ∀ u : Fin (N + 1) → ℂ, (∀ j, u j ∉ τ.periodPair.lattice) →
      tildePhiVec (K := K) α u τ = rDiff (sumVec u))
    (w : ℂ) :
    tildePhiSlice N (K := K) α (w + 1) τ + tildePhiSlice N (K := K) α w τ =
      (α / (-((K : ℂ) * (N : ℂ) * (τ : ℂ) - 1)) ^ (1 / 2 : ℂ)) *
        ∑ k ∈ Finset.Icc 1 K,
          cexp (π * I * ((2 * (k : ℂ) - 1) * (N : ℂ) / 2)) *
            cexp (π * I * (2 * (k : ℂ) - 1) ^ 2 / (4 * (K : ℂ)) +
              π * I * (K : ℂ) / ((K : ℂ) * (N : ℂ) * (τ : ℂ) - 1) *
                (w + (2 * (k : ℂ) - 1) / (2 * (K : ℂ))) ^ 2) := by
  let z₁ : ℂ := (τ : ℂ) / 3
  let g : ℂ → ℂ := fun z ↦ tildePhiSlice N (K := K) α (z + 1) τ + tildePhiSlice N (K := K) α z τ -
    (α / (-((K : ℂ) * (N : ℂ) * (τ : ℂ) - 1)) ^ (1 / 2 : ℂ)) *
      ∑ k ∈ Finset.Icc 1 K, cexp (π * I * ((2 * (k : ℂ) - 1) * (N : ℂ) / 2)) *
        cexp (π * I * (2 * (k : ℂ) - 1) ^ 2 / (4 * (K : ℂ)) +
          π * I * (K : ℂ) / ((K : ℂ) * (N : ℂ) * (τ : ℂ) - 1) *
            (z + (2 * (k : ℂ) - 1) / (2 * (K : ℂ))) ^ 2)
  have hd := differentiable_tildePhiSlice (K := K) hN α τ hr
  have hg_cont : Continuous g :=
    (((hd.comp (differentiable_id.add_const _)).add hd).sub (by fun_prop)).continuous
  have hg_off : ∀ z : ℂ, z - (N : ℂ) * z₁ ∉ τ.periodPair.lattice → g z = 0 := fun z hz ↦ by
    have hz1 : (z + 1) - (N : ℂ) * z₁ ∉ τ.periodPair.lattice := by
      rw [show (z + 1) - (N : ℂ) * z₁ = (z - (N : ℂ) * z₁) + ((1 : ℤ) : ℂ) by push_cast; ring]
      exact notMem_lattice_add_int hz 1
    have hsub := tildePhiVec_add_one hK hKN_even α τ (sliceVec z z₁)
      (sliceVec_notMem_lattice hz (third_tau_notMem_lattice τ))
    rw [sliceVec_update_zero, sumVec_sliceVec] at hsub
    dsimp only [g]; rw [tildePhiSlice, tildePhiSlice]; simp only [z₁] at hz hz1
    simp only [hz1, hz, not_false_eq_true, ite_true]; linear_combination hsub
  exact sub_eq_zero.mp (eq_zero_of_continuous_notMem_slice (N := N) τ hg_cont z₁ hg_off w)

private lemma tildePhiSlice_add_period {N K : ℕ} (hN : 0 < N) (hKN_even : 2 ∣ K * (N + 1))
    (α : ℂ) (τ : ℍ)
    {rDiff : ℂ → ℂ}
    (hr : ∀ u : Fin (N + 1) → ℂ, (∀ j, u j ∉ τ.periodPair.lattice) →
      tildePhiVec (K := K) α u τ = rDiff (sumVec u))
    (w : ℂ) :
    tildePhiSlice N (K := K) α (w + (K : ℂ) * (N : ℂ) * (τ : ℂ) - 1) τ +
        (-1 : ℂ) ^ K * cexp (2 * π * I * (K : ℂ) * w +
          π * I * (K : ℂ) ^ 2 * (N : ℂ) * (τ : ℂ)) * tildePhiSlice N (K := K) α w τ =
      ∑ j ∈ Finset.Icc 1 K,
        cexp (π * I * (2 * (j : ℂ) - 1) * (w + (N : ℂ) / 2)) *
          cexp (π * I * (N : ℂ) * (2 * (j : ℂ) - 1) *
            (4 * (K : ℂ) - 2 * (j : ℂ) + 1) * (τ : ℂ) / 4) := by
  let z₁ : ℂ := (τ : ℂ) / 3
  let D : ℂ := (K : ℂ) * (N : ℂ) * (τ : ℂ) - 1
  let g : ℂ → ℂ := fun z ↦ tildePhiSlice N (K := K) α (z + D) τ +
    (-1 : ℂ) ^ K * cexp (2 * π * I * (K : ℂ) * z + π * I * (K : ℂ) ^ 2 * (N : ℂ) * (τ : ℂ)) *
      tildePhiSlice N (K := K) α z τ - ∑ j ∈ Finset.Icc 1 K,
        cexp (π * I * (2 * (j : ℂ) - 1) * (z + (N : ℂ) / 2)) *
          cexp (π * I * (N : ℂ) * (2 * (j : ℂ) - 1) *
            (4 * (K : ℂ) - 2 * (j : ℂ) + 1) * (τ : ℂ) / 4)
  have hd := differentiable_tildePhiSlice (K := K) hN α τ hr
  have hg_cont : Continuous g :=
    (((hd.comp (differentiable_id.add_const _)).add
      ((by fun_prop : Differentiable ℂ _).mul hd)).sub (by fun_prop)).continuous
  have hg_off : ∀ z : ℂ, z - (N : ℂ) * z₁ ∉ τ.periodPair.lattice → g z = 0 := fun z hz ↦ by
    have hzD : (z + D) - (N : ℂ) * z₁ ∉ τ.periodPair.lattice := fun hmem ↦ hz <| by
      have hD_mem : D ∈ τ.periodPair.lattice := by
        simpa [D, sub_eq_add_neg] using
          UpperHalfPlane.intCast_mul_add_intCast_mem_lattice_periodPair τ (K * N : ℤ) (-1)
      exact (τ.periodPair.lattice.add_mem_iff_left hD_mem).mp (by convert hmem using 1; ring)
    have hsub := tildePhiVec_add_period hKN_even α τ (sliceVec z z₁)
      (sliceVec_notMem_lattice hz (third_tau_notMem_lattice τ))
    rw [sliceVec_update_zero, sumVec_sliceVec] at hsub
    dsimp only [g]; rw [tildePhiSlice, tildePhiSlice]; simp only [z₁] at hz hzD
    simp only [hzD, hz, not_false_eq_true, ite_true]; linear_combination hsub
  rw [show w + (K : ℂ) * (N : ℂ) * (τ : ℂ) - 1 = w + D by dsimp only [D]; ring]
  exact sub_eq_zero.mp (eq_zero_of_continuous_notMem_slice (N := N) τ hg_cont z₁ hg_off w)

private lemma tildePhiVec_eq_weightedMordellSum {N K : ℕ} (hN : 0 < N) (hK : 0 < K)
    (hKN_even : 2 ∣ K * (N + 1)) (s α c : ℂ) (ε G : ℕ → ℂ) (τ : ℍ)
    {rDiff : ℂ → ℂ}
    (hr : ∀ v : Fin (N + 1) → ℂ, (∀ j, v j ∉ τ.periodPair.lattice) →
      tildePhiVec (K := K) α v τ = rDiff (sumVec v))
    (h1_match : ∀ k ∈ Finset.Icc 1 K,
      s * (α * cexp (π * I * ((2 * (k : ℂ) - 1) * (N : ℂ) / 2))) =
        c * (2 * (Real.sqrt K : ℂ) * cexp (-π * I / 4) * ε k))
    (hG : ∀ r ∈ Finset.range K,
      ∑ j ∈ Finset.Icc 1 K, ε j * cexp (π * I * ((j + r : ℕ) : ℂ) ^ 2 / (K : ℂ)) = G r)
    (hω_match : ∀ r ∈ Finset.range K,
      s * cexp (π * I * (2 * ((r + 1 : ℕ) : ℂ) - 1) * (N : ℂ) / 2) = c * (2 * I * G r))
    (u : Fin (N + 1) → ℂ) (hu : ∀ j : Fin (N + 1), u j ∉ τ.periodPair.lattice) :
    s * tildePhiVec (K := K) α u τ = c * weightedMordellSum N K hN τ ε (sumVec u) := by
  let g : ℂ → ℂ := fun w ↦
    s * tildePhiSlice N (K := K) α w τ - c * weightedMordellSum N K hN τ ε w
  have hg_diff : Differentiable ℂ g :=
    ((differentiable_tildePhiSlice (K := K) hN α τ hr).const_mul s).sub
      ((differentiable_weightedMordellSum N K hN τ ε).const_mul c)
  have hg_1 : ∀ w : ℂ, g (w + 1) = (-1 : ℂ) * g w := fun w ↦ by
    have ht1 := tildePhiSlice_add_one hN hK hKN_even α τ hr w
    have hm1 := weightedMordellSum_add_one hN hK τ ε w
    let Dneg := (-((K : ℂ) * (N : ℂ) * (τ : ℂ)) + 1) ^ (1 / 2 : ℂ)
    let E : ℕ → ℂ := fun k ↦ cexp (π * I * (2 * (k : ℂ) - 1) ^ 2 / (4 * (K : ℂ)) +
      π * I * (K : ℂ) / ((K : ℂ) * (N : ℂ) * (τ : ℂ) - 1) *
        (w + (2 * (k : ℂ) - 1) / (2 * (K : ℂ))) ^ 2)
    have hsum : s * ((α / (-((K : ℂ) * (N : ℂ) * (τ : ℂ) - 1)) ^ (1 / 2 : ℂ)) *
          ∑ k ∈ Finset.Icc 1 K, cexp (π * I * ((2 * (k : ℂ) - 1) * (N : ℂ) / 2)) * E k) =
        c * ((2 * (Real.sqrt K : ℂ) * cexp (-π * I / 4) / Dneg) *
          ∑ j ∈ Finset.Icc 1 K, ε j * E j) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [show -((K : ℂ) * (N : ℂ) * (τ : ℂ) - 1) = -((K : ℂ) * (N : ℂ) * (τ : ℂ)) + 1 by ring]
      linear_combination (E k / Dneg) * h1_match k hk
    dsimp only [E, Dneg] at hsum; dsimp only [g]; linear_combination s * ht1 - c * hm1 + hsum
  let ω : ℍ := ⟨(K : ℂ) * (N : ℂ) * (τ : ℂ) - 1, by
    simpa [Complex.sub_im, Complex.mul_im] using
      mul_pos (mul_pos (Nat.cast_pos.mpr hK) (Nat.cast_pos.mpr hN)) τ.im_pos⟩
  have hg_ω : ∀ w : ℂ, g (w + (ω : ℂ)) =
      (-(-1 : ℂ) ^ K) * cexp (2 * π * I * (K : ℂ) * w + π * I * (K : ℂ) ^ 2 * (N : ℂ) * (τ : ℂ)) *
        g w := fun w ↦ by
    have ht_ω := tildePhiSlice_add_period hN hKN_even α τ hr w
    have hm_ω := weightedMordellSum_add_period_aux hN hK τ ε G hG w
    let F : ℕ → ℂ := fun r ↦ cexp (π * I * (2 * (r : ℂ) + 1) * w +
      π * I * (N : ℂ) * (2 * (r : ℂ) + 1) * (4 * (K : ℂ) - 2 * (r : ℂ) - 1) * (τ : ℂ) / 4)
    have hsum_ω :
        s * ∑ j ∈ Finset.Icc 1 K, cexp (π * I * (2 * (j : ℂ) - 1) * (w + (N : ℂ) / 2)) *
            cexp (π * I * (N : ℂ) * (2 * (j : ℂ) - 1) *
              (4 * (K : ℂ) - 2 * (j : ℂ) + 1) * (τ : ℂ) / 4) =
          c * (2 * I * ∑ r ∈ Finset.range K, G r * F r) := by
      rw [← Icc_range_shift_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr_mem ↦ ?_
      have hexp_r : cexp (π * I * (2 * ((r + 1 : ℕ) : ℂ) - 1) * (w + (N : ℂ) / 2)) *
            cexp (π * I * (N : ℂ) * (2 * ((r + 1 : ℕ) : ℂ) - 1) *
              (4 * (K : ℂ) - 2 * ((r + 1 : ℕ) : ℂ) + 1) * (τ : ℂ) / 4) =
          cexp (π * I * (2 * ((r + 1 : ℕ) : ℂ) - 1) * (N : ℂ) / 2) * F r := by
        dsimp only [F]; simp_rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp_r]; linear_combination F r * hω_match r hr_mem
    dsimp only [F] at hsum_ω; dsimp only [g, ω]
    rw [show w + ((K : ℂ) * (N : ℂ) * (τ : ℂ) - 1) = w + (K : ℂ) * (N : ℂ) * (τ : ℂ) - 1 by ring]
    linear_combination s * ht_ω - c * hm_ω + hsum_ω
  have hg0 := ModularForm.eq_zero_of_differentiable_quasiperiodic_pow hK (ε₁ := -1)
    (c₂ := -(-1 : ℂ) ^ K) (b := π * I * (K : ℂ) ^ 2 * (N : ℂ) * (τ : ℂ))
    (by norm_num) (neg_ne_zero.mpr (pow_ne_zero _ (by norm_num))) hg_diff hg_1 hg_ω (sumVec u)
  rw [tildePhiVec_eq_tildePhiSlice (K := K) hN α τ hr u hu]; exact sub_eq_zero.mp hg0

private lemma tildePhiVec_exists_rDiff {N K : ℕ} (hN : 0 < N) (α : ℂ) (τ : ℍ)
    (hcomp : ∀ v : Fin (N + 1) → ℂ, (∀ j, v j ∉ τ.periodPair.lattice) →
      let D := (K : ℂ) * (N : ℂ) * (τ : ℂ) - 1
      (α * cexp (π * I * (K : ℂ) * sumVec v ^ 2 / D) / (-D) ^ (1 / 2 : ℂ)) *
        multiMuCompletion hN (fun j ↦ v j / D) (sl2_congr_smul ((K : ℤ) * (N : ℤ)) τ) =
        multiMuCompletion hN v τ) :
    ∃ rDiff : ℂ → ℂ, ∀ v : Fin (N + 1) → ℂ, (∀ j, v j ∉ τ.periodPair.lattice) →
      tildePhiVec (K := K) α v τ = rDiff (sumVec v) := by
  let D : ℂ := (K : ℂ) * (N : ℂ) * (τ : ℂ) - 1
  let τ' : ℍ := sl2_congr_smul ((K : ℤ) * (N : ℤ)) τ
  let hNτ (ω : ℍ) : ℍ := ⟨(N : ℂ) * (ω : ℂ), by
    simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hN) ω.im_pos⟩
  refine ⟨fun w ↦ (I / 2) * (ModularForm.zwegersR (w + ((N : ℂ) + 1) / 2) (hNτ τ) -
      (α * cexp (π * I * (K : ℂ) * w ^ 2 / D) / (-D) ^ (1 / 2 : ℂ)) *
        ModularForm.zwegersR (w / D + ((N : ℂ) + 1) / 2) (hNτ τ')), fun v hv ↦ ?_⟩
  have hc := hcomp v hv
  have hsum : sumVec (fun j ↦ v j / D) = sumVec v / D := by simp [sumVec_def, Finset.sum_div]
  simp only [multiMuCompletion_def] at hc
  dsimp only [tildePhiVec, D, τ', hNτ] at hsum ⊢
  rw [hsum] at hc; linear_combination hc

/-! ### 4. Subsection 4.1: The Case of Odd $N$ (Corollaries 3--4) -/

/-- Corollary 3 (`coro: odd`, (4.1), `main.tex:1721-1723`): $T^m$-transformation of
$\widetilde{\mu}_N$ for all $m \in \mathbb{Z}$ (generalized to all $N > 0$). -/
theorem multiMuCompletion_T_pow_odd {N : ℕ} (hN : 0 < N) (m : ℤ) (u : Fin (N + 1) → ℂ) (τ : ℍ) :
    cexp (π * I * (m : ℂ) * (N : ℂ) / 4) *
        multiMuCompletion hN u (ModularGroup.T ^ m • τ) =
      multiMuCompletion hN u τ :=
  by simpa [vecMuCompletion_apply, vecMu_apply, vecR_apply, multiMuCompletion_def] using
    congrFun (vecMuCompletion_T_zpow hN m u τ) ⟨0, hN⟩

/-- Corollary 3 (`coro: odd`, (4.2), `main.tex:1726-1729`): congruence modular transformation of
$\widetilde{\mu}_N$ for odd $N > 0$ and $m \in \mathbb{Z}$. -/
theorem multiMuCompletion_congr_odd {N : ℕ} (hN : 0 < N) (hN_odd : Odd N) (m : ℤ)
    (u : Fin (N + 1) → ℂ) (τ : ℍ) (hu : ∀ j : Fin (N + 1), u j ∉ τ.periodPair.lattice) :
    ((I : ℂ) ^ ((m : ℂ) / 2) *
        cexp (π * I * (m : ℂ) * sumVec u ^ 2 / ((m : ℂ) * (N : ℂ) * (τ : ℂ) - 1)) /
        (-(m : ℂ) * (N : ℂ) * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) *
      multiMuCompletion hN (fun j ↦ u j / ((m : ℂ) * (N : ℂ) * (τ : ℂ) - 1))
        (sl2_congr_smul (m * (N : ℤ)) τ) =
      multiMuCompletion hN u τ := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hD : (m : ℂ) * (N : ℂ) * (τ : ℂ) - 1 ≠ 0 := by
    simpa [Int.cast_mul, Int.cast_natCast] using congr_denom_ne_zero (m * (N : ℤ)) τ
  have hS := congrFun (vecMuCompletion_S_T_pow_S hN (m * (N : ℤ)) u τ hu) ⟨0, hN⟩
  simp only [Pi.smul_apply, smul_eq_mul, diagTPow_mul_N_eq_one_of_odd hN hN_odd m,
    Matrix.one_mulVec, fourier_sq_mulVec_zero hN, vecMuCompletion_zero] at hS
  have hsign : (-1 : ℂ) ^ (N + 1) = 1 := by
    obtain ⟨r, rfl⟩ := hN_odd; rw [show 2 * r + 1 + 1 = 2 * (r + 1) by ring, pow_mul]; norm_num
  have hI_exp : cexp (π * I * ((m * (N : ℤ) : ℤ) : ℂ) * (N : ℂ) / 4) =
      (I : ℂ) ^ ((m : ℂ) / 2) := by
    obtain ⟨r, rfl⟩ := hN_odd; obtain ⟨t, ht⟩ := Nat.even_mul_succ_self r
    rw [Int.cast_mul, Int.cast_natCast, show π * I * ((m : ℂ) * ↑(2 * r + 1)) * ↑(2 * r + 1) / 4 =
        π * I * ((m : ℂ) / 2) / 2 + ((m * (t : ℤ) : ℤ) : ℂ) * (2 * π * I) by
      push_cast; linear_combination (π * I * (m : ℂ)) *
        (by exact_mod_cast ht : (r : ℂ) * ((r : ℂ) + 1) = (t : ℂ) + (t : ℂ)),
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, I_cpow_eq]
  have hexp_u :
      cexp (π * I * ((m * (N : ℤ) : ℤ) : ℂ) * sumVec u ^ 2 /
          ((N : ℂ) * (((m * (N : ℤ) : ℤ) : ℂ) * (τ : ℂ) - 1))) =
        cexp (π * I * (m : ℂ) * sumVec u ^ 2 / ((m : ℂ) * (N : ℂ) * (τ : ℂ) - 1)) := by
    congr 1; push_cast; field_simp [hN0, hD]
  rw [hsign, one_mul, hI_exp, hexp_u] at hS
  simp only [Int.cast_mul, Int.cast_natCast] at hS
  rw [show -((m : ℂ) * (N : ℂ)) * (τ : ℂ) + 1 = -(m : ℂ) * (N : ℂ) * (τ : ℂ) + 1 by ring] at hS
  rw [← hS]; field_simp [hN0]

/-- Corollary 4 (`coro: odd 2`, (4.4), `main.tex:1762-1764`): $T^m$-transformation of $\mu_N$
(generalized to all $N \in \mathbb{N}$ and $m \in \mathbb{Z}$). -/
theorem multiMu_T_pow_odd {N : ℕ} (m : ℤ) (u : Fin (N + 1) → ℂ) (τ : ℍ) :
    multiMu u τ = cexp (π * I * (m : ℂ) * (N : ℂ) / 4) * multiMu u (ModularGroup.T ^ m • τ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hstep (τ₀ : ℍ) : multiMu u τ₀ = multiMu u (ModularGroup.T • τ₀) := by
      rw [multiMu_def, multiMu_def]; refine tsum_congr fun n ↦ ?_; rw [qParam_add_one]; simp
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [show ModularGroup.T ^ ((k : ℤ) + 1) • τ =
          ModularGroup.T • (ModularGroup.T ^ (k : ℤ) • τ) by
        rw [← mul_smul, ← _root_.zpow_one_add, add_comm], ← hstep, ih]; simp
    | pred k ih =>
      rw [show ModularGroup.T ^ (-(k : ℤ)) • τ =
          ModularGroup.T • (ModularGroup.T ^ (-(k : ℤ) - 1) • τ) by
        rw [← mul_smul, ← _root_.zpow_one_add, add_sub_cancel], ← hstep] at ih; simpa using ih
  · simpa [vecMu_apply] using congrFun (vecMu_T_zpow m u τ) ⟨0, hN⟩

/-- Corollary 4 (`coro: odd 2`, (4.5), `main.tex:1766-1771`): congruence modular transformation of
$\mu_N$ for odd $N > 0$ and $m > 0$. -/
theorem multiMu_congr_odd {N : ℕ} (hN : 0 < N) (hN_odd : Odd N) {m : ℕ} (hm : 0 < m)
    (u : Fin (N + 1) → ℂ) (τ : ℍ) (hu : ∀ j : Fin (N + 1), u j ∉ τ.periodPair.lattice) :
    multiMu u τ =
      ((I : ℂ) ^ ((m : ℂ) / 2) *
          cexp (π * I * (m : ℂ) * sumVec u ^ 2 / ((m : ℂ) * (N : ℂ) * (τ : ℂ) - 1)) /
          (-(m : ℂ) * (N : ℂ) * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) *
        multiMu (fun j ↦ u j / ((m : ℂ) * (N : ℂ) * (τ : ℂ) - 1))
          (sl2_congr_smul ((m : ℤ) * (N : ℤ)) τ) -
      ((I : ℂ) ^ (((m : ℂ) + 1) / 2 - (N : ℂ)) / (2 * (Real.sqrt m : ℂ))) *
        ∑ j ∈ Finset.Icc 1 m, (-1 : ℂ) ^ j *
          cexp (π * I * (2 * (j : ℂ) - 1) ^ 2 / (4 * (m : ℂ))) *
          ModularForm.mordellIntegral (sumVec u + (2 * (j : ℂ) - 1) / (2 * (m : ℂ)) - 1 / 2)
            ⟨(N : ℂ) * (τ : ℂ) - 1 / (m : ℂ),
              by simpa [Complex.sub_im, Complex.mul_im] using
                mul_pos (Nat.cast_pos.mpr hN) τ.im_pos⟩ := by
  let α : ℂ := (I : ℂ) ^ ((m : ℂ) / 2)
  let c : ℂ := (I : ℂ) ^ (((m : ℂ) + 1) / 2 - (N : ℂ)) / (2 * (Real.sqrt m : ℂ))
  let ε : ℕ → ℂ := fun j ↦ (-1 : ℂ) ^ j
  let G : ℕ → ℂ := fun r ↦
    (-1 : ℂ) ^ r * ((Real.sqrt m : ℂ) * cexp (-(π * I * ((m : ℂ) - 1) / 4)))
  have hKN_even : 2 ∣ m * (N + 1) := by obtain ⟨r, rfl⟩ := hN_odd; exact ⟨m * (r + 1), by ring⟩
  have ⟨rDiff, hr⟩ := tildePhiVec_exists_rDiff (K := m) hN α τ fun v hv ↦ by
    dsimp only
    have hc := multiMuCompletion_congr_odd hN hN_odd (m : ℤ) v τ hv
    simp only [Int.cast_natCast] at hc
    rwa [show -((m : ℂ) * (N : ℂ) * (τ : ℂ) - 1) = -(m : ℂ) * (N : ℂ) * (τ : ℂ) + 1 by ring]
  have hm_sqrt_ne : (Real.sqrt m : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hm))
  have h1_match (k : ℕ) (_ : k ∈ Finset.Icc 1 m) :
      (1 : ℂ) * (α * cexp (π * I * ((2 * (k : ℂ) - 1) * (N : ℂ) / 2))) =
        c * (2 * (Real.sqrt m : ℂ) * cexp (-π * I / 4) * ε k) := by
    have hodd : cexp (π * I * ((2 * (k : ℂ) - 1) * (N : ℂ) / 2)) =
        cexp (-(π * I * (N : ℂ) / 2)) * (-1 : ℂ) ^ k := by
      obtain ⟨r, rfl⟩ := hN_odd
      rw [show π * I * ((2 * (k : ℂ) - 1) * ((2 * r + 1 : ℕ) : ℂ) / 2) =
          -(π * I * ((2 * r + 1 : ℕ) : ℂ) / 2) + π * I * ((k : ℕ) : ℂ) +
            ((k * r : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
        Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
        cexp_pi_mul_I_nat]
    have hc_prod : c * (2 * (Real.sqrt m : ℂ) * cexp (-π * I / 4)) =
        α * cexp (-(π * I * (N : ℂ) / 2)) := by
      dsimp only [c, α]; rw [I_cpow_eq, I_cpow_eq]; field_simp [hm_sqrt_ne]
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    rw [hodd, one_mul]; dsimp only [ε]; linear_combination -((-1 : ℂ) ^ k) * hc_prod
  have hG (r : ℕ) (_ : r ∈ Finset.range m) :
      ∑ j ∈ Finset.Icc 1 m, ε j * cexp (π * I * ((j + r : ℕ) : ℂ) ^ 2 / (m : ℂ)) = G r := by
    let f : ℕ → ℂ := fun s ↦ (-1 : ℂ) ^ s * cexp (π * I * (s : ℂ) ^ 2 / (m : ℂ))
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hf_per (s : ℕ) : f (s + m) = f s := by
      dsimp only [f]
      rw [show π * I * ((s + m : ℕ) : ℂ) ^ 2 / (m : ℂ) =
          π * I * (m : ℂ) + π * I * (s : ℂ) ^ 2 / (m : ℂ) + ((s : ℤ) : ℂ) * (2 * π * I) by
        push_cast; field_simp [hm0]; ring, Complex.exp_add, Complex.exp_add,
        Complex.exp_int_mul_two_pi_mul_I, mul_one, cexp_pi_mul_I_nat, pow_add,
        show (-1 : ℂ) ^ s * (-1 : ℂ) ^ m * ((-1 : ℂ) ^ m * cexp _) =
          ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * ((-1 : ℂ) ^ s * cexp _) by ring,
        show (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 by rw [← mul_pow]; norm_num, one_mul]
    have hterm (j : ℕ) : ε j * cexp (π * I * ((j + r : ℕ) : ℂ) ^ 2 / (m : ℂ)) =
        (-1 : ℂ) ^ r * f (j + r) := by
      have hr2 : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by rw [← mul_pow]; norm_num
      dsimp only [ε, f]; rw [pow_add]
      linear_combination -(cexp (π * I * ((j + r : ℕ) : ℂ) ^ 2 / (m : ℂ)) * (-1 : ℂ) ^ j) * hr2
    simp_rw [hterm, ← Finset.mul_sum]; rw [sum_Icc_shift_of_periodic hm r hf_per]
    exact congrArg ((-1 : ℂ) ^ r * ·) (altQuadGaussSum_eq hm)
  have hω_match (r : ℕ) (_ : r ∈ Finset.range m) :
      (1 : ℂ) * cexp (π * I * (2 * ((r + 1 : ℕ) : ℂ) - 1) * (N : ℂ) / 2) = c * (2 * I * G r) := by
    have hcoeff : c * (2 * I * ((Real.sqrt m : ℂ) * cexp (-(π * I * ((m : ℂ) - 1) / 4))) *
        cexp (-(π * I * (N : ℂ) / 2))) = 1 := by
      obtain ⟨s, rfl⟩ := hN_odd
      dsimp only [c]; rw [I_cpow_eq, show (2 : ℂ) * I = 2 * cexp (π * I / 2) from
        congrArg (2 * ·) I_eq_cexp_pi_div_two]
      field_simp [hm_sqrt_ne]; rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      convert Complex.exp_int_mul_two_pi_mul_I (-s) using 2; push_cast; ring
    have hrN : cexp (π * I * (2 * ((r + 1 : ℕ) : ℂ) - 1) * (N : ℂ) / 2) =
        (-1 : ℂ) ^ r * cexp (π * I * (N : ℂ) / 2) := by
      obtain ⟨s, rfl⟩ := hN_odd
      rw [show π * I * (2 * ((r + 1 : ℕ) : ℂ) - 1) * ((2 * s + 1 : ℕ) : ℂ) / 2 =
          π * I * ((r : ℕ) : ℂ) + π * I * ((2 * s + 1 : ℕ) : ℂ) / 2 +
            ((r * s : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
        Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
        cexp_pi_mul_I_nat]
    have hN_inv : cexp (π * I * (N : ℂ) / 2) * cexp (-(π * I * (N : ℂ) / 2)) = 1 := by
      rw [Complex.exp_neg, mul_inv_cancel₀ (Complex.exp_ne_zero _)]
    rw [one_mul, hrN]; dsimp only [G]
    linear_combination -((-1 : ℂ) ^ r * cexp (π * I * (N : ℂ) / 2)) * hcoeff +
      (c * (2 * I * ((-1 : ℂ) ^ r *
        ((Real.sqrt m : ℂ) * cexp (-(π * I * ((m : ℂ) - 1) / 4)))))) * hN_inv
  have hdiff := tildePhiVec_eq_weightedMordellSum hN hm hKN_even 1 α c ε G τ hr h1_match hG
    hω_match u hu
  dsimp only [tildePhiVec, α, c, weightedMordellSum, ε] at hdiff
  rw [one_mul, show congrUpper N m hN τ = ⟨(N : ℂ) * (τ : ℂ) - 1 / (m : ℂ), _⟩ from rfl,
    show -((m : ℂ) * (N : ℂ) * (τ : ℂ) - 1) = -(m : ℂ) * (N : ℂ) * (τ : ℂ) + 1 by ring] at hdiff
  linear_combination -hdiff

/-! ### 5. Subsection 4.2: The Case of Even $N$ (Corollaries 5--6) -/

/-- Corollary 5 (`coro: even`, (4.8), `main.tex:1846-1847`): $T^m$-transformation of
$\widetilde{\mu}_N$ for all $m \in \mathbb{Z}$ (generalized to all $N > 0$). -/
theorem multiMuCompletion_T_pow_even {N : ℕ} (hN : 0 < N) (m : ℤ) (u : Fin (N + 1) → ℂ)
    (τ : ℍ) :
    multiMuCompletion hN u τ =
      cexp (π * I * (m : ℂ) * (N : ℂ) / 4) *
        multiMuCompletion hN u (ModularGroup.T ^ m • τ) :=
  (multiMuCompletion_T_pow_odd hN m u τ).symm

/-- Corollary 5 (`coro: even`, (4.9), `main.tex:1850-1852`): congruence modular transformation of
$\widetilde{\mu}_N$ for even $N > 0$ and $m \in \mathbb{Z}$. -/
theorem multiMuCompletion_congr_even {N : ℕ} (hN : 0 < N) (hN_even : Even N) (m : ℤ)
    (u : Fin (N + 1) → ℂ) (τ : ℍ) (hu : ∀ j : Fin (N + 1), u j ∉ τ.periodPair.lattice) :
    multiMuCompletion hN u τ =
      -(cexp (2 * π * I * (m : ℂ) * sumVec u ^ 2 / (2 * (m : ℂ) * (N : ℂ) * (τ : ℂ) - 1)) /
          (-(2 : ℂ) * (m : ℂ) * (N : ℂ) * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) *
        multiMuCompletion hN (fun j ↦ u j / (2 * (m : ℂ) * (N : ℂ) * (τ : ℂ) - 1))
          (sl2_congr_smul (2 * m * (N : ℤ)) τ) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hD : 2 * (m : ℂ) * (N : ℂ) * (τ : ℂ) - 1 ≠ 0 := by
    simpa [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using
      congr_denom_ne_zero (2 * m * (N : ℤ)) τ
  have hS := congrFun (vecMuCompletion_S_T_pow_S hN (2 * m * (N : ℤ)) u τ hu) ⟨0, hN⟩
  simp only [Pi.smul_apply, smul_eq_mul, diagTPow_two_mul_N_eq_one N m,
    Matrix.one_mulVec, fourier_sq_mulVec_zero hN, vecMuCompletion_zero] at hS
  have hsign : (-1 : ℂ) ^ (N + 1) = -1 := by
    obtain ⟨n, rfl⟩ := hN_even
    rw [show n + n + 1 = 2 * n + 1 by ring, pow_add, pow_mul]; norm_num
  have h_exp_one : cexp (π * I * ((2 * m * (N : ℤ) : ℤ) : ℂ) * (N : ℂ) / 4) = 1 := by
    obtain ⟨n, rfl⟩ := hN_even
    rw [show π * I * ((2 * m * ((n + n : ℕ) : ℤ) : ℤ) : ℂ) * ((n + n : ℕ) : ℂ) / 4 =
        ((m * (n : ℤ) * (n : ℤ) : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  have hexp_u :
      cexp (π * I * ((2 * m * (N : ℤ) : ℤ) : ℂ) * sumVec u ^ 2 /
          ((N : ℂ) * (((2 * m * (N : ℤ) : ℤ) : ℂ) * (τ : ℂ) - 1))) =
        cexp (2 * π * I * (m : ℂ) * sumVec u ^ 2 / (2 * (m : ℂ) * (N : ℂ) * (τ : ℂ) - 1)) := by
    congr 1; push_cast; field_simp [hN0, hD]
  rw [hsign, h_exp_one, mul_one, hexp_u] at hS
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] at hS
  rw [show -(2 * (m : ℂ) * (N : ℂ)) * (τ : ℂ) + 1 =
      -(2 : ℂ) * (m : ℂ) * (N : ℂ) * (τ : ℂ) + 1 by ring] at hS
  rw [← hS]; field_simp [hN0]

/-- Corollary 6 (`coro: even 2`, (4.10), `main.tex:1878-1880`): $T^m$-transformation of $\mu_N$
(generalized to all $N \in \mathbb{N}$ and $m \in \mathbb{Z}$). -/
theorem multiMu_T_pow_even {N : ℕ} (m : ℤ) (u : Fin (N + 1) → ℂ) (τ : ℍ) :
    multiMu u τ = cexp (π * I * (m : ℂ) * (N : ℂ) / 4) * multiMu u (ModularGroup.T ^ m • τ) :=
  multiMu_T_pow_odd m u τ

/-- Corollary 6 (`coro: even 2`, (4.12), `main.tex:1882-1889`, Erratum 5 repaired): congruence
modular transformation of $\mu_N$ for even $N > 0$ and $m > 0$, with repaired prefactor
$i^{\frac{1}{2} - N} / (2\sqrt{2m})$ instead of the paper's misprinted
$i^{-\frac{1}{2} - N} / (2\sqrt{2m})$. -/
theorem multiMu_congr_even {N : ℕ} (hN : 0 < N) (hN_even : Even N) {m : ℕ} (hm : 0 < m)
    (u : Fin (N + 1) → ℂ) (τ : ℍ) (hu : ∀ j : Fin (N + 1), u j ∉ τ.periodPair.lattice) :
    multiMu u τ =
      -(cexp (2 * π * I * (m : ℂ) * sumVec u ^ 2 / (2 * (m : ℂ) * (N : ℂ) * (τ : ℂ) - 1)) /
          (-(2 : ℂ) * (m : ℂ) * (N : ℂ) * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) *
        multiMu (fun j ↦ u j / (2 * (m : ℂ) * (N : ℂ) * (τ : ℂ) - 1))
          (sl2_congr_smul (2 * (m : ℤ) * (N : ℤ)) τ) +
      ((I : ℂ) ^ ((1 / 2 : ℂ) - (N : ℂ)) / (2 * (Real.sqrt (2 * m) : ℂ))) *
        ∑ j ∈ Finset.Icc 1 (2 * m),
          cexp (π * I * (2 * (j : ℂ) - 1) ^ 2 / (8 * (m : ℂ))) *
          ModularForm.mordellIntegral (sumVec u + (2 * (j : ℂ) - 1) / (4 * (m : ℂ)) - 1 / 2)
            ⟨(N : ℂ) * (τ : ℂ) - 1 / (2 * (m : ℂ)),
              by simpa [Complex.sub_im, Complex.mul_im] using
                mul_pos (Nat.cast_pos.mpr hN) τ.im_pos⟩ := by
  let M : ℕ := 2 * m
  have hM : 0 < M := Nat.mul_pos two_pos hm
  let c : ℂ := (I : ℂ) ^ ((1 / 2 : ℂ) - (N : ℂ)) / (2 * (Real.sqrt (2 * m) : ℂ))
  let ε : ℕ → ℂ := fun _ ↦ 1
  let G : ℕ → ℂ := fun _ ↦ (Real.sqrt (2 * m) : ℂ) * cexp (π * I / 4)
  have hKN_even : 2 ∣ M * (N + 1) := ⟨m * (N + 1), by dsimp only [M]; ring⟩
  have hτ'_eq : sl2_congr_smul ((M : ℤ) * (N : ℤ)) τ =
      sl2_congr_smul (2 * (m : ℤ) * (N : ℤ)) τ := by dsimp only [M]; push_cast; rfl
  have ⟨rDiff, hr⟩ := tildePhiVec_exists_rDiff (K := M) hN (-1) τ fun v hv ↦ by
    dsimp only
    have hc := multiMuCompletion_congr_even hN hN_even (m : ℤ) v τ hv
    simp only [Int.cast_natCast] at hc
    dsimp only [M]; push_cast
    rw [show -((2 * (m : ℂ) * (N : ℂ) * (τ : ℂ) - 1)) =
        -(2 : ℂ) * (m : ℂ) * (N : ℂ) * (τ : ℂ) + 1 by ring,
      show π * I * (2 * (m : ℂ)) * sumVec v ^ 2 = 2 * π * I * (m : ℂ) * sumVec v ^ 2 by ring,
      hc]; ring
  have hM_sqrt_eq : (Real.sqrt (2 * m) : ℂ) = (Real.sqrt M : ℂ) := by dsimp [M]; push_cast; rfl
  have hM_sqrt_ne : (Real.sqrt M : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hM))
  have h1_match (k : ℕ) (_ : k ∈ Finset.Icc 1 M) :
      (-1 : ℂ) * ((-1 : ℂ) * cexp (π * I * ((2 * (k : ℂ) - 1) * (N : ℂ) / 2))) =
        c * (2 * (Real.sqrt M : ℂ) * cexp (-π * I / 4) * ε k) := by
    have heven : cexp (π * I * ((2 * (k : ℂ) - 1) * (N : ℂ) / 2)) =
        cexp (-(π * I * (N : ℂ) / 2)) := by
      obtain ⟨n, rfl⟩ := hN_even
      rw [show π * I * ((2 * (k : ℂ) - 1) * ((n + n : ℕ) : ℂ) / 2) =
          -(π * I * ((n + n : ℕ) : ℂ) / 2) + ((k * n : ℤ) : ℂ) * (2 * π * I) by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hc_prod : c * (2 * (Real.sqrt M : ℂ) * cexp (-π * I / 4)) =
        cexp (-(π * I * (N : ℂ) / 2)) := by
      dsimp only [c]; rw [I_cpow_eq, hM_sqrt_eq]; field_simp [hM_sqrt_ne]
      rw [← Complex.exp_add]; congr 1; ring
    rw [heven]; dsimp only [ε]; rw [mul_one, ← hc_prod]; ring
  have hG (r : ℕ) (_ : r ∈ Finset.range M) :
      ∑ j ∈ Finset.Icc 1 M, ε j * cexp (π * I * ((j + r : ℕ) : ℂ) ^ 2 / (M : ℂ)) = G r := by
    let f : ℕ → ℂ := fun s ↦ cexp (π * I * (s : ℂ) ^ 2 / (M : ℂ))
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hf_per (s : ℕ) : f (s + M) = f s := by
      dsimp only [f]
      rw [show π * I * ((s + M : ℕ) : ℂ) ^ 2 / (M : ℂ) =
          π * I * (s : ℂ) ^ 2 / (M : ℂ) + ((s + m : ℤ) : ℂ) * (2 * π * I) by
        dsimp only [M]; push_cast; field_simp [hm0]; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp_rw [show ∀ j, ε j * cexp (π * I * ((j + r : ℕ) : ℂ) ^ 2 / (M : ℂ)) = f (j + r) from
      fun _ ↦ one_mul _, sum_Icc_shift_of_periodic hM r hf_per]
    dsimp only [M, f, G]; push_cast; exact evenQuadGaussSum_eq hm
  have hω_match (r : ℕ) (_ : r ∈ Finset.range M) :
      (-1 : ℂ) * cexp (π * I * (2 * ((r + 1 : ℕ) : ℂ) - 1) * (N : ℂ) / 2) =
        c * (2 * I * G r) := by
    have hcoeff : c * (2 * I * ((Real.sqrt (2 * m) : ℂ) * cexp (π * I / 4)) *
        cexp (-(π * I * (N : ℂ) / 2))) = -1 := by
      obtain ⟨n, rfl⟩ := hN_even
      dsimp only [c]; rw [I_cpow_eq, hM_sqrt_eq, show (2 : ℂ) * I = 2 * cexp (π * I / 2) from
        congrArg (2 * ·) I_eq_cexp_pi_div_two]
      field_simp [hM_sqrt_ne]; rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      rw [show π * I * (1 - 2 * ((n + n : ℕ) : ℂ)) / 2 ^ 2 + π * I / 2 + π * I / 4 +
          -(π * I * ((n + n : ℕ) : ℂ) / 2) = π * I + ((-n : ℤ) : ℂ) * (2 * π * I) by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
        Complex.exp_pi_mul_I]
    have hrN : cexp (π * I * (2 * ((r + 1 : ℕ) : ℂ) - 1) * (N : ℂ) / 2) =
        cexp (π * I * (N : ℂ) / 2) := by
      obtain ⟨n, rfl⟩ := hN_even
      rw [show π * I * (2 * ((r + 1 : ℕ) : ℂ) - 1) * ((n + n : ℕ) : ℂ) / 2 =
          ((r * n : ℤ) : ℂ) * (2 * π * I) + π * I * ((n + n : ℕ) : ℂ) / 2 by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
    have hN_inv : cexp (π * I * (N : ℂ) / 2) * cexp (-(π * I * (N : ℂ) / 2)) = 1 := by
      rw [Complex.exp_neg, mul_inv_cancel₀ (Complex.exp_ne_zero _)]
    rw [hrN]; dsimp only [G]
    linear_combination -cexp (π * I * (N : ℂ) / 2) * hcoeff +
      (c * (2 * I * ((Real.sqrt (2 * m) : ℂ) * cexp (π * I / 4)))) * hN_inv
  have hdiff := tildePhiVec_eq_weightedMordellSum hN hM hKN_even (-1) (-1) c ε G τ hr h1_match hG
    hω_match u hu
  dsimp only [tildePhiVec, c, weightedMordellSum, ε] at hdiff
  have hcongr_eq : congrUpper N M hN τ = ⟨(N : ℂ) * (τ : ℂ) - 1 / (2 * (m : ℂ)), by
      simpa [Complex.sub_im, Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hN) τ.im_pos⟩ :=
    UpperHalfPlane.ext (by rw [coe_congrUpper]; dsimp only [M]; push_cast; rfl)
  rw [hτ'_eq, hcongr_eq] at hdiff; dsimp only [M] at hdiff; push_cast at hdiff
  simp only [one_mul] at hdiff
  rw [show (4 : ℂ) * (2 * (m : ℂ)) = 8 * (m : ℂ) by ring,
    show (2 : ℂ) * (2 * (m : ℂ)) = 4 * (m : ℂ) by ring,
    show π * I * (2 * (m : ℂ)) * sumVec u ^ 2 = 2 * π * I * (m : ℂ) * sumVec u ^ 2 by ring,
    show -((2 : ℂ) * (m : ℂ) * (N : ℂ) * (τ : ℂ) - 1) =
      -(2 : ℂ) * (m : ℂ) * (N : ℂ) * (τ : ℂ) + 1 by ring] at hdiff
  linear_combination hdiff

end

end Papers.arxiv_2503_11955
